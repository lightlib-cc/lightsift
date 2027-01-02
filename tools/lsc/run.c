/*
 * run.c — the reference interpreter (ROADMAP 1.4).
 *
 * lsc_run is docs/language.md read directly, over the syntax tree: the
 * language's definition in executable form, which the engine must agree
 * with on every input (docs/testing.md, The oracle). It has no tables and
 * no window. It recurses in C as the grammar nests, and finds things by
 * walking for them. It is slow on purpose, so that each part of it can be
 * checked against the reference by reading the two side by side.
 *
 * It builds every value in the C layout lsc_layout gave its type, as the
 * engine will, so tests can compare the two field by field. Records it
 * builds even where the value is dropped, since their lets and checks read
 * their fields.
 *
 * Of lsc_analyze it reads what can start each term, what can follow it and
 * whether it can match nothing: the sets the reference defines decisions
 * by. It makes the decisions itself, from those sets and the literal bytes
 * alternatives start with, without the dispatches lsc builds for the engine.
 *
 * The input can be a prefix of what's to come. Nothing here decides on a
 * byte it hasn't seen: where it needs one it doesn't have, it stops with
 * NEED_INPUT. So a run over a prefix gives a prefix of the events a run
 * over the whole gives, which is how tests check that splitting the input
 * changes nothing (docs/guarantees.md, G4).
 */

#include "lsc.h"

#define NONE UINT32_MAX
#define FAR  UINT64_MAX         /* no end, or no bound */

typedef enum { RUN_OK, RUN_ERROR, RUN_NEED, RUN_INTERNAL } run_status;

static const char out_of_memory[] = "out of memory: lsc ran out of the memory it was given for the run";

/* --- Values ---------------------------------------------------------------------- */

/* A value an expression has: an integer or a bool by itself, a span by its
 * bytes, and anything else by where its C value is. */
typedef struct {
    const lsc_type *type;
    uint8_t         kind;       /* lsc_type_kind */
    bool            is_signed;  /* INT */
    bool            has;        /* OPTIONAL: whether it's present */
    uint64_t        u;          /* INT: its bits; BOOL: 0 or 1; FLOAT: its bits */
    const uint8_t  *data;       /* SPAN: its bytes; RECORD, VARIANT, LIST: its C value; OPTIONAL: its element's */
    uint64_t        length;     /* SPAN */
} value;

/* Where a term's value goes: nowhere (discard), at `at`, or, when
 * `by_pointer`, at memory of its own whose address goes at `at`. For an
 * optional held by a record's field, `has` is the field's has_, and the
 * rest says where its element goes. */
typedef struct {
    uint8_t *at;
    uint8_t *has;
    bool     by_pointer;
} dest;

static const dest discard = { 0 };

/* --- Regions ------------------------------------------------------------------- */

typedef enum {
    R_LIMIT,    /* a unit's start plus its limit: needing a byte past it is LIMIT */
    R_INPUT,    /* a unit lsc_run parses alone: the input, known to end once it has */
    R_LENGTH,   /* sized, in[n], bytes[n] and let v = in[n] u */
    R_DELIM,    /* in until, in a unit: its end found before it's read */
    R_AS,       /* s as t: s's bytes, which positions inside index */
    R_RUN,      /* run until, data until and skip until: its end found as bytes come */
} region_kind;

typedef struct region {
    struct region *up;
    uint8_t        kind;          /* region_kind */
    bool           has_end;       /* end is known: R_RUN once its delimiter is found, R_INPUT once the input ends */
    uint64_t       start, end;
    const uint8_t *base;          /* R_AS: the span's bytes */
    const uint8_t *delim;         /* R_RUN */
    uint32_t       delim_length;
    uint64_t       checked;       /* R_RUN: no position before it starts the delimiter */
    uint64_t       seen;          /* R_RUN: past the last byte its search looked at */
} region;

/* What's at a position: a byte, the end of a region or of the input, the
 * limit of the unit, or nothing known yet. Or a byte missing: the input
 * ended inside a region that goes on past it, so the position holds
 * neither a byte nor an end, and needing it is TRUNCATED. */
typedef enum { T_BYTE, T_END, T_LIMIT, T_NEED, T_MISSING } token_kind;

typedef struct {
    uint8_t       kind;        /* token_kind */
    uint8_t       byte;
    uint8_t       reason;      /* T_END: needing a byte there is REGION, or TRUNCATED at an input's end */
    const region *region;      /* T_END: the region that ends there, or NULL for the input */
} token;

/* --- Scopes -------------------------------------------------------------------- */

typedef enum { F_RECORD, F_ELEMENT, F_FOLD } frame_kind;

/* A record being parsed, or a where's element, or a fold's step: what the
 * names inside it see first. */
typedef struct frame {
    struct frame   *up;
    uint8_t         kind;      /* frame_kind */
    uint32_t        level;     /* RECORD: the as parses open around it */
    const lsc_type *type;      /* RECORD: its type, NULL with no fields or lets; ELEMENT: the element's */
    uint8_t        *data;      /* RECORD: its C value; ELEMENT: the element's */
    uint64_t        start;     /* RECORD: where it starts */
    value           it, acc;   /* ELEMENT: it; FOLD: it and acc */
    uint64_t        index;     /* FOLD */
} frame;

/* A unit a protocol bound with let, or a protocol's var. */
typedef struct binding {
    struct binding *up;
    lsc_bytes       name;
    bool            is_var;
    bool            delivered;
    const lsc_decl *unit;
    uint8_t        *data;      /* the unit's value, in its C layout */
    value           var;
    uint64_t        serial;
    uint64_t        bytes;     /* the unit's, which stay in the window while it's held */
} binding;

/* A rule, unit or protocol being run: its arguments, and the scopes in it. */
typedef struct call {
    struct call    *up;
    const lsc_decl *decl;
    value          *args;      /* by parameter, in order */
    frame          *frames;    /* the innermost first */
    binding        *bindings;  /* a protocol's, the latest first */
} call;

/* An as parse open: where the parse around it was. */
typedef struct as_context {
    struct as_context *up;
    uint32_t           level;  /* the as parses open inside it, this one included */
    uint64_t           pos;    /* the position around it */
    const uint8_t     *base;   /* and the bytes positions index there */
} as_context;

/* --- Decisions ----------------------------------------------------------------- */

/* An alternative of a | or a choice, as it decides: the literal bytes it
 * starts with, through sequences and the plain items of records, and then
 * what can start the rest of it, or whether the rest can be nothing. */
typedef struct {
    const lsc_term *term;
    uint8_t        *bytes;
    uint8_t        *other;     /* each byte's other case for i"...", or itself */
    uint32_t        length;
    lsc_tokens      rest;
    bool            open;
} alternative;

typedef struct {
    const lsc_term *key;
    alternative    *alts;
    uint32_t        count;
    uint32_t       *alive;
} decision;

/* --- The run ------------------------------------------------------------------- */

typedef struct {
    const lsc_program *program;
    lsc_memory        *memory;
    const lsc_events  *events;
    lsc_fault         *fault;
    uint8_t            status;        /* run_status */

    const uint8_t     *input;
    uint64_t           available;
    bool               ended;

    region            *top;           /* the innermost region */
    const uint8_t     *base;          /* the bytes positions index: the input, or an as's span */
    uint64_t           pos;
    call              *call;

    const lsc_decl    *unit;          /* the unit being parsed */
    const lsc_decl    *rule;          /* the innermost rule being parsed */
    uint64_t           depth;         /* rules nested in the unit */
    uint64_t           max_depth;     /* the unit's depth, or FAR */

    lsc_bytes          check;         /* the check or let being evaluated */
    bool               unnamed, let;
    lsc_pos            check_pos;
    as_context        *as;
    uint32_t           as_level;
    uint64_t           serial;

    decision         **decisions;     /* by term, open addressing */
    uint32_t           decision_mask;
    uint32_t           decision_count;

    /* What the run uses, counted as docs/vm.md's Memory says (lsc_counts):
     * not what lsc_run allocates, which is more. */
    uint64_t           out, cons;     /* the output area and the construction stack */
    uint64_t           memory_peak;
    uint64_t           pinned;        /* bytes of the units the protocol holds */
    uint64_t           unit_start;    /* the unit being parsed's first byte, or FAR */
    uint64_t           window_peak;
    uint8_t           *examined;      /* by byte of the input, or NULL */
    uint32_t           expressions;   /* being evaluated, inside one another */
} rt;

/* --- Failing ------------------------------------------------------------------- */

/* The parse fails with `reason`, found at `offset`. An error inside an as
 * parse is found where the as is, in the input, since the bytes it reads
 * may be no input's. Only the first failure counts. */
static bool fail(rt *r, uint8_t reason, uint64_t offset, lsc_pos pos) {
    if (r->status != RUN_OK) {
        return false;
    }
    r->status = RUN_ERROR;
    lsc_fault *f = r->fault;
    *f = (lsc_fault){ .reason = reason, .offset = offset, .unit = r->unit, .rule = r->rule, .pos = pos };
    for (as_context *a = r->as; a != NULL; a = a->up) {
        f->offset = a->pos;
    }
    if (reason == LSC_REASON_CHECK) {
        f->check = r->check;
        f->unnamed = r->unnamed;
        f->let = r->let;
        f->check_pos = r->check_pos;
        if (r->unnamed) {
            f->pos = r->check_pos;
        }
    }
    return false;
}

static bool need_input(rt *r) {
    if (r->status == RUN_OK) {
        r->status = RUN_NEED;
    }
    return false;
}

static bool internal(rt *r, const char *why) {
    if (r->status == RUN_OK || r->status == RUN_NEED) {
        r->status = RUN_INTERNAL;
        r->fault->internal = why;
    }
    return false;
}

static void *allocate(rt *r, uint64_t size) {
    void *p = size > SIZE_MAX ? NULL : lsc_allocate(r->memory, size == 0 ? 1 : (size_t)size);
    if (p == NULL) {
        internal(r, out_of_memory);
    }
    return p;
}

static void copy(uint8_t *to, const uint8_t *from, uint64_t n) {
    for (uint64_t i = 0; i < n; i++) to[i] = from[i];
}

/* --- Counting ------------------------------------------------------------------ */

/* The engine gives each value it holds a multiple of 8 bytes. */
static uint64_t rounded(uint64_t n) {
    return (n + 7) & ~(uint64_t)7;
}

/* The memory in use now, and `extra` for a copy on its way. */
static void count_memory(rt *r, uint64_t extra) {
    uint64_t level = r->out + r->cons + extra;
    if (level > r->memory_peak) r->memory_peak = level;
}

/* A look at input byte `p`: the window holds the units held, and the bytes
 * from the unit's start, or outside one from the first not passed on. */
static void count_window(rt *r, uint64_t p) {
    uint64_t base = r->unit_start != FAR ? r->unit_start : r->pos;
    if (p < base) return;
    uint64_t level = r->pinned + (p + 1 - base);
    if (level > r->window_peak) r->window_peak = level;
}

/* One more examination of each byte from `from` to before `to`. */
static void count_examined(rt *r, uint64_t from, uint64_t to) {
    if (r->examined == NULL) return;
    if (to > r->available) to = r->available;
    for (uint64_t x = from; x < to; x++) {
        if (r->examined[x] < UINT8_MAX) r->examined[x]++;
    }
}

static void emit(rt *r, lsc_event e) {
    if (r->events != NULL && r->events->event != NULL) {
        r->events->event(r->events->context, &e);
    }
}

/* --- Bytes and positions ----------------------------------------------------- */

static token byte_token(uint8_t b) {
    return (token){ .kind = T_BYTE, .byte = b };
}

static token end_token(uint8_t reason, const region *g) {
    return (token){ .kind = T_END, .reason = reason, .region = g };
}

static token missing(void) {
    return (token){ .kind = T_MISSING, .reason = LSC_REASON_TRUNCATED };
}

static token probe_from(rt *r, region *g, uint64_t p, bool inside);

/* A position in a region that ends where its delimiter first occurs, found
 * as the bytes come: the delimiter must be whole inside what's around the
 * region. Each position is looked at once. Until the delimiter is found,
 * the region goes on: an end before it leaves bytes missing. */
static token probe_run(rt *r, region *g, uint64_t p) {
    while (!g->has_end && g->checked <= p) {
        uint64_t x = g->checked;
        token t = probe_from(r, g->up, x, false);
        if (t.kind == T_NEED) {
            return t;
        }
        if (t.kind != T_BYTE) {
            return missing();
        }
        if (x + 1 > g->seen) g->seen = x + 1;
        bool occurs = t.byte == g->delim[0];
        for (uint32_t k = 1; occurs && k < g->delim_length; k++) {
            token u = probe_from(r, g->up, x + k, false);
            if (u.kind == T_NEED) {
                return u;
            }
            occurs = u.kind == T_BYTE && u.byte == g->delim[k];
            if (u.kind == T_BYTE && x + k + 1 > g->seen) g->seen = x + k + 1;
        }
        if (occurs) {
            g->has_end = true;
            g->end = x;
        } else {
            g->checked = x + 1;
        }
    }
    if (g->has_end && p >= g->end) {
        return end_token(LSC_REASON_TRUNCATED, g);   /* for what runs inside, its input ends there */
    }
    return probe_from(r, g->up, p, true);
}

/* What's at position `p`, seen from inside region `g`. An end of the input
 * is an end only where no region inside it goes on past `p`: `inside` says
 * one does. */
static token probe_from(rt *r, region *g, uint64_t p, bool inside) {
    for (; g != NULL; g = g->up) {
        switch ((region_kind)g->kind) {
        case R_LENGTH:
        case R_DELIM:
            if (p >= g->end) return end_token(LSC_REASON_REGION, g);
            inside = true;
            break;
        case R_INPUT:
            if (g->has_end && p >= g->end) return inside ? missing() : end_token(LSC_REASON_TRUNCATED, g);
            break;
        case R_AS:
            if (p >= g->end) return end_token(LSC_REASON_REGION, g);
            return byte_token(g->base[p]);
        case R_LIMIT:
            if (p >= g->end) return (token){ .kind = T_LIMIT };
            break;
        case R_RUN:
            return probe_run(r, g, p);
        }
    }
    if (p < r->available) {
        count_window(r, p);
        return byte_token(r->input[p]);
    }
    if (!r->ended) {
        count_window(r, p);
        return (token){ .kind = T_NEED };
    }
    return inside ? missing() : end_token(LSC_REASON_TRUNCATED, NULL);
}

static token probe(rt *r, uint64_t p) {
    return probe_from(r, r->top, p, false);
}

/* The byte at `p`, which the parse needs: past the end of a region that's
 * REGION; of the input, TRUNCATED; of the unit's limit, LIMIT. */
static bool byte_at(rt *r, uint64_t p, uint8_t *b, lsc_pos pos) {
    token t = probe(r, p);
    switch ((token_kind)t.kind) {
    case T_BYTE:    *b = t.byte; return true;
    case T_END:
    case T_MISSING: return fail(r, t.reason, p, pos);
    case T_LIMIT:   return fail(r, LSC_REASON_LIMIT, p, pos);
    case T_NEED:    break;
    }
    return need_input(r);
}

/* The token a decision at `p` looks at: a byte, or the end of a region. */
static bool token_at(rt *r, uint64_t p, uint32_t *tok, token *t, lsc_pos pos) {
    *t = probe(r, p);
    switch ((token_kind)t->kind) {
    case T_BYTE:    *tok = t->byte; return true;
    case T_END:     *tok = LSC_TOKEN_END; return true;
    case T_MISSING: return fail(r, t->reason, p, pos);
    case T_LIMIT:   return fail(r, LSC_REASON_LIMIT, p, pos);
    case T_NEED:    break;
    }
    return need_input(r);
}

/* A decision found nothing to take `t` at `p`. */
static bool no_match(rt *r, const token *t, uint64_t p, lsc_pos pos) {
    return fail(r, t->kind == T_END ? t->reason : LSC_REASON_MISMATCH, p, pos);
}

/* Rule 1 of docs/language.md's Regions: a length of `n` from here must fit
 * in the region around it, or the unit's limit. An input's end isn't
 * checked: reaching it is TRUNCATED, whenever the input ends. */
static bool fits(rt *r, uint64_t n, lsc_pos pos) {
    for (region *g = r->top; g != NULL; g = g->up) {
        switch ((region_kind)g->kind) {
        case R_LENGTH:
        case R_DELIM:
        case R_AS:
            return n <= g->end - r->pos || fail(r, LSC_REASON_REGION, r->pos, pos);
        case R_LIMIT:
            return n <= g->end - r->pos || fail(r, LSC_REASON_LIMIT, r->pos, pos);
        case R_INPUT:
            break;
        case R_RUN:
            return true;
        }
    }
    return true;
}

/* Where the current region ends, for bytes, left and end: known from the
 * start, or, for a unit parsed alone, once the input has ended. */
static bool region_end(rt *r, uint64_t *end) {
    for (region *g = r->top; g != NULL; g = g->up) {
        switch ((region_kind)g->kind) {
        case R_LENGTH:
        case R_DELIM:
        case R_AS:
            *end = g->end;
            return true;
        case R_INPUT:
            if (!g->has_end) return need_input(r);
            *end = g->end;
            return true;
        default:
            return internal(r, "bytes, left or end in a region with no end: lsc_analyze should have refused it");
        }
    }
    return internal(r, "bytes, left or end outside a unit");
}

static uint64_t add_far(uint64_t a, uint64_t b) {
    return a > FAR - b ? FAR : a + b;
}

/* --- C values ------------------------------------------------------------------ */

/* How many bytes a value of `t` takes held whole. */
static uint32_t size_of(const lsc_type *t) {
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_BOOL:  return 1;
    case LSC_TY_INT:
    case LSC_TY_FLOAT: return t->width == 3 ? 4 : t->width;
    case LSC_TY_SPAN:
    case LSC_TY_LIST:  return 16;
    default:           return t->size;
    }
}

static uint64_t read_int(const uint8_t *p, uint32_t size, bool is_signed) {
    switch (size) {
    case 1: { uint8_t x;  __builtin_memcpy(&x, p, 1); return is_signed ? (uint64_t)(int64_t)(int8_t)x : x; }
    case 2: { uint16_t x; __builtin_memcpy(&x, p, 2); return is_signed ? (uint64_t)(int64_t)(int16_t)x : x; }
    case 4: { uint32_t x; __builtin_memcpy(&x, p, 4); return is_signed ? (uint64_t)(int64_t)(int32_t)x : x; }
    default: { uint64_t x; __builtin_memcpy(&x, p, 8); return x; }
    }
}

static void write_int(uint8_t *p, uint32_t size, uint64_t v) {
    switch (size) {
    case 1: { uint8_t x = (uint8_t)v;   __builtin_memcpy(p, &x, 1); return; }
    case 2: { uint16_t x = (uint16_t)v; __builtin_memcpy(p, &x, 2); return; }
    case 4: { uint32_t x = (uint32_t)v; __builtin_memcpy(p, &x, 4); return; }
    default: __builtin_memcpy(p, &v, 8); return;
    }
}

static const uint8_t *deref(const uint8_t *p) {
    const uint8_t *q;
    __builtin_memcpy(&q, p, sizeof q);
    return q;
}

static void write_pointer(uint8_t *p, const void *q) {
    __builtin_memcpy(p, &q, sizeof q);
}

/* The value of type `t` whose C value is at `p`. */
static value load(const lsc_type *t, const uint8_t *p) {
    value v = { .type = t, .kind = t->kind };
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_BOOL:
        v.u = p[0] != 0;
        break;
    case LSC_TY_INT:
        v.is_signed = t->is_signed;
        v.u = read_int(p, size_of(t), t->is_signed);
        break;
    case LSC_TY_FLOAT:
        v.u = read_int(p, t->width, false);
        break;
    case LSC_TY_SPAN:
        v.data = deref(p);
        v.length = read_int(p + 8, 8, false);
        break;
    case LSC_TY_RECORD:
    case LSC_TY_VARIANT:
    case LSC_TY_LIST:
        v.data = p;
        break;
    case LSC_TY_OPTIONAL:
        v.has = p[0] != 0;
        v.data = p + t->value_offset;
        if (t->by_pointer) v.data = v.has ? deref(v.data) : NULL;
        break;
    }
    return v;
}

/* A member's value: an optional field of a record is its has_ and its
 * element; anything else, its type's C value. */
static value member_value(const lsc_type *owner, const lsc_member *m, const uint8_t *base) {
    const uint8_t *at = base + m->offset;
    if (owner->kind == LSC_TY_RECORD && m->type->kind == LSC_TY_OPTIONAL) {
        value v = { .type = m->type, .kind = LSC_TY_OPTIONAL };
        v.has = base[m->offset - m->pad_before - 1] != 0;
        v.data = m->by_pointer ? (v.has ? deref(at) : NULL) : at;
        return v;
    }
    return load(m->type, m->by_pointer ? deref(at) : at);
}

static dest whole(uint8_t *at) {
    return (dest){ at, NULL, false };
}

static dest member_dest(const lsc_type *owner, const lsc_member *m, uint8_t *base) {
    dest d = { base + m->offset, NULL, m->by_pointer };
    if (owner->kind == LSC_TY_RECORD && m->type->kind == LSC_TY_OPTIONAL) {
        d.has = base + m->offset - m->pad_before - 1;
    }
    return d;
}

static bool discarding(dest d) {
    return d.at == NULL && d.has == NULL;
}

/* Where a value of `t` goes for `d`: NULL to drop it, or after a failure. */
static uint8_t *place(rt *r, dest d, const lsc_type *t) {
    if (d.at == NULL) {
        return NULL;
    }
    if (!d.by_pointer) {
        return d.at;
    }
    uint8_t *p = allocate(r, size_of(t));
    if (p != NULL) {
        write_pointer(d.at, p);
        r->out += rounded(size_of(t));
        count_memory(r, 0);
    }
    return p;
}

/* An optional's presence flag and where its element goes, for `d`. */
static bool open_optional(rt *r, dest d, const lsc_type *t, uint8_t **has, dest *element) {
    if (d.has != NULL) {
        *has = d.has;
        *element = (dest){ d.at, NULL, d.by_pointer };
        return true;
    }
    uint8_t *p = place(r, d, t);
    if (p == NULL) {
        *has = NULL;
        *element = discard;
        return r->status == RUN_OK;
    }
    *has = p;
    *element = (dest){ p + t->value_offset, NULL, t->by_pointer };
    return true;
}

/* Write `v`, of type `t`, for `d`. */
static bool put(rt *r, dest d, const lsc_type *t, const value *v) {
    if (discarding(d)) {
        return true;
    }
    if (t->kind == LSC_TY_OPTIONAL) {
        uint8_t *has;
        dest e;
        if (!open_optional(r, d, t, &has, &e)) return false;
        if (has != NULL) *has = v->has;
        if (!v->has) return true;
        value inner = load(t->element, v->data);
        return put(r, e, t->element, &inner);
    }
    uint8_t *p = place(r, d, t);
    if (p == NULL) {
        return r->status == RUN_OK;
    }
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_BOOL:
        p[0] = v->u != 0;
        break;
    case LSC_TY_INT:
        write_int(p, size_of(t), v->u);
        break;
    case LSC_TY_FLOAT:
        write_int(p, t->width, v->u);
        break;
    case LSC_TY_SPAN:
        write_pointer(p, v->data);
        write_int(p + 8, 8, v->length);
        break;
    case LSC_TY_RECORD:
    case LSC_TY_VARIANT:
        copy(p, v->data, t->size);
        break;
    case LSC_TY_LIST:
        copy(p, v->data, 16);
        break;
    case LSC_TY_OPTIONAL:
        break;
    }
    return true;
}

static value int_value(const lsc_type *t, uint64_t u) {
    return (value){ .type = t, .kind = LSC_TY_INT, .is_signed = t != NULL && t->is_signed, .u = u };
}

static value bool_value(const lsc_type *t, bool b) {
    return (value){ .type = t, .kind = LSC_TY_BOOL, .u = b };
}

static value span_value(const lsc_type *t, const uint8_t *data, uint64_t length) {
    return (value){ .type = t, .kind = LSC_TY_SPAN, .data = data, .length = length };
}

static bool put_span(rt *r, dest d, const lsc_type *t, const uint8_t *data, uint64_t length) {
    value v = span_value(t, data, length);
    return put(r, d, t, &v);
}

static const lsc_member *nth_member(const lsc_type *t, uint32_t i) {
    const lsc_member *m = t->members;
    while (m != NULL && i-- > 0) m = m->next;
    return m;
}

static uint32_t member_index(const lsc_type *t, const lsc_member *m) {
    uint32_t i = 0;
    for (const lsc_member *k = t->members; k != NULL; k = k->next, i++) {
        if (k == m) return i;
    }
    return NONE;
}

static bool same_name(lsc_bytes a, lsc_bytes b) {
    if (a.length != b.length) return false;
    for (uint32_t i = 0; i < a.length; i++) {
        if (a.data[i] != b.data[i]) return false;
    }
    return true;
}

static const lsc_member *member_named(const lsc_type *t, lsc_bytes name) {
    for (const lsc_member *m = t->members; m != NULL; m = m->next) {
        if (same_name(m->name, name)) return m;
    }
    return NULL;
}

static uint8_t lower(uint8_t b) {
    return b >= 'A' && b <= 'Z' ? (uint8_t)(b + 32) : b;
}

static unsigned other_case(unsigned b) {
    if (b >= 'a' && b <= 'z') return b - 32;
    if (b >= 'A' && b <= 'Z') return b + 32;
    return b;
}

static bool same_bytes(const value *a, const value *b, bool icase) {
    if (a->length != b->length) return false;
    for (uint64_t i = 0; i < a->length; i++) {
        uint8_t x = a->data[i], y = b->data[i];
        if (icase ? lower(x) != lower(y) : x != y) return false;
    }
    return true;
}

/* == between two values of one type: integers, bools or spans. */
static bool equal(const value *a, const value *b) {
    if (a->kind == LSC_TY_SPAN) {
        return same_bytes(a, b, false);
    }
    return a->u == b->u;
}

/* A list's items and how many. */
static const uint8_t *list_items(const value *l, uint64_t *count) {
    *count = read_int(l->data + 8, 4, false);
    return deref(l->data);
}

/* --- Expressions --------------------------------------------------------------- */

static bool eval(rt *r, const lsc_expr *e, value *v);
static bool term(rt *r, const lsc_term *t, dest d);

/* A check or let being evaluated, which a CHECK error names. */
typedef struct {
    lsc_bytes check;
    bool      unnamed, let;
    lsc_pos   check_pos;
} check_context;

static check_context enter_check(rt *r, lsc_bytes name, bool unnamed, lsc_pos pos) {
    check_context saved = { r->check, r->unnamed, r->let, r->check_pos };
    r->check = name;
    r->unnamed = unnamed;
    r->let = false;
    r->check_pos = pos;
    return saved;
}

static void leave_check(rt *r, check_context saved) {
    r->check = saved.check;
    r->unnamed = saved.unnamed;
    r->let = saved.let;
    r->check_pos = saved.check_pos;
}

static const lsc_byteset *class_of(const lsc_expr *e) {
    return e->kind == LSC_E_CLASS ? &e->class : &e->decl->set;
}

static frame *innermost_query(rt *r) {
    for (frame *f = r->call->frames; f != NULL; f = f->up) {
        if (f->kind == F_ELEMENT || f->kind == F_FOLD) return f;
    }
    return NULL;
}

static bool name_value(rt *r, const lsc_expr *e, value *v) {
    if (e->member != NULL) {
        for (frame *f = r->call->frames; f != NULL; f = f->up) {
            if (f->kind != F_FOLD && f->type != NULL && f->type->kind == LSC_TY_RECORD &&
                member_index(f->type, e->member) != NONE) {
                *v = member_value(f->type, e->member, f->data);
                return true;
            }
        }
        return internal(r, "a field with no record around it");
    }
    if (e->param != NULL) {
        uint32_t i = 0;
        for (const lsc_param *p = r->call->decl->params; p != NULL; p = p->next, i++) {
            if (p == e->param) {
                *v = r->call->args[i];
                return true;
            }
        }
        return internal(r, "a parameter of another declaration");
    }
    if (e->decl != NULL) {
        if (e->decl->kind == LSC_D_CONST) {
            return eval(r, e->decl->expr, v);
        }
        return internal(r, "a name that isn't a value");
    }
    for (binding *b = r->call->bindings; b != NULL; b = b->up) {
        if (same_name(b->name, e->name)) {
            *v = b->is_var ? b->var : load(b->unit->type, b->data);
            return true;
        }
    }
    return internal(r, "a name lsc_check didn't resolve");
}

static bool arith(rt *r, const lsc_expr *e) {
    return fail(r, LSC_REASON_ARITH, r->pos, e->pos);
}

static bool binary(rt *r, const lsc_expr *e, value *v) {
    value a, b;
    if (e->op == LSC_OP_OR || e->op == LSC_OP_AND) {
        if (!eval(r, e->a, &a)) return false;
        if ((e->op == LSC_OP_OR) == (a.u != 0)) {
            *v = bool_value(e->type, a.u != 0);
            return true;
        }
        if (!eval(r, e->b, &b)) return false;
        *v = bool_value(e->type, b.u != 0);
        return true;
    }
    if (!eval(r, e->a, &a) || !eval(r, e->b, &b)) {
        return false;
    }
    bool is_signed = e->a->type != NULL && e->a->type->kind == LSC_TY_INT && e->a->type->is_signed;
    int64_t x = (int64_t)a.u, y = (int64_t)b.u, z;
    uint64_t w;
    switch ((lsc_op)e->op) {
    case LSC_OP_EQ: *v = bool_value(e->type, equal(&a, &b)); return true;
    case LSC_OP_NE: *v = bool_value(e->type, !equal(&a, &b)); return true;
    case LSC_OP_IEQ: *v = bool_value(e->type, same_bytes(&a, &b, true)); return true;
    case LSC_OP_LT: *v = bool_value(e->type, is_signed ? x < y : a.u < b.u); return true;
    case LSC_OP_LE: *v = bool_value(e->type, is_signed ? x <= y : a.u <= b.u); return true;
    case LSC_OP_GT: *v = bool_value(e->type, is_signed ? x > y : a.u > b.u); return true;
    case LSC_OP_GE: *v = bool_value(e->type, is_signed ? x >= y : a.u >= b.u); return true;
    case LSC_OP_ADD:
        if (is_signed ? __builtin_add_overflow(x, y, &z) : __builtin_add_overflow(a.u, b.u, &w)) return arith(r, e);
        *v = int_value(e->type, is_signed ? (uint64_t)z : w);
        return true;
    case LSC_OP_SUB:
        if (is_signed ? __builtin_sub_overflow(x, y, &z) : __builtin_sub_overflow(a.u, b.u, &w)) return arith(r, e);
        *v = int_value(e->type, is_signed ? (uint64_t)z : w);
        return true;
    case LSC_OP_MUL:
        if (is_signed ? __builtin_mul_overflow(x, y, &z) : __builtin_mul_overflow(a.u, b.u, &w)) return arith(r, e);
        *v = int_value(e->type, is_signed ? (uint64_t)z : w);
        return true;
    case LSC_OP_DIV:
        if (b.u == 0 || (is_signed && x == INT64_MIN && y == -1)) return arith(r, e);
        *v = int_value(e->type, is_signed ? (uint64_t)(x / y) : a.u / b.u);
        return true;
    case LSC_OP_MOD:
        if (b.u == 0) return arith(r, e);
        *v = int_value(e->type, is_signed ? (y == -1 ? 0 : (uint64_t)(x % y)) : a.u % b.u);
        return true;
    case LSC_OP_AND_BITS:
        *v = int_value(e->type, a.u & b.u);
        return true;
    case LSC_OP_SHL:
        if (b.u >= 64 || ((a.u << b.u) >> b.u) != a.u) return arith(r, e);
        *v = int_value(e->type, a.u << b.u);
        return true;
    case LSC_OP_SHR:
        if (b.u >= 64) return arith(r, e);
        *v = int_value(e->type, a.u >> b.u);
        return true;
    default:
        return internal(r, "an operator lsc_check should have folded or refused");
    }
}

/* A where's predicate on each element in turn: `on` is called with whether
 * the element satisfies it, and stops the walk by returning false. */
typedef struct {
    uint64_t count;       /* that satisfy it */
    bool     found;
    value    first;       /* the first that does */
} query_result;

static bool query(rt *r, const lsc_expr_list *arg, const value *list, bool stop_at_first, query_result *q) {
    uint64_t count;
    const uint8_t *items = list_items(list, &count);
    const lsc_type *element = list->type->element;
    uint32_t size = size_of(element);
    *q = (query_result){ 0 };
    for (uint64_t i = 0; i < count; i++) {
        const uint8_t *at = items + i * size;
        value it = load(element, at);
        bool yes = true;
        if (arg->where != NULL) {
            frame f = { .up = r->call->frames, .kind = F_ELEMENT, .type = element, .data = (uint8_t *)at, .it = it };
            value p;
            r->call->frames = &f;
            bool ok = eval(r, arg->where, &p);
            r->call->frames = f.up;
            if (!ok) return false;
            yes = p.u != 0;
        }
        if (yes) {
            if (!q->found) {
                q->found = true;
                q->first = it;
            }
            q->count++;
            if (stop_at_first) break;
        }
    }
    return true;
}

static uint64_t reflect(uint64_t x, uint32_t bits) {
    uint64_t y = 0;
    for (uint32_t i = 0; i < bits; i++) {
        y = (y << 1) | ((x >> i) & 1);
    }
    return y;
}

/* A CRC in the Rocksoft model, a bit at a time. */
static uint64_t crc(const value *s, uint64_t width, uint64_t poly, uint64_t init, bool reflect_in,
                    bool reflect_out, uint64_t xor_out) {
    uint64_t mask = width == 64 ? UINT64_MAX : ((uint64_t)1 << width) - 1;
    uint64_t top = (uint64_t)1 << (width - 1);
    uint64_t reg = init & mask;
    for (uint64_t i = 0; i < s->length; i++) {
        uint8_t b = s->data[i];
        if (reflect_in) b = (uint8_t)reflect(b, 8);
        for (int k = 7; k >= 0; k--) {
            bool bit = ((reg & top) != 0) != (((b >> k) & 1) != 0);
            reg = (reg << 1) & mask;
            if (bit) reg ^= poly;
        }
    }
    if (reflect_out) reg = reflect(reg, (uint32_t)width);
    return (reg ^ xor_out) & mask;
}

static bool same_text(lsc_bytes a, const char *b) {
    uint32_t i = 0;
    for (; i < a.length && b[i] != '\0'; i++) {
        if (a.data[i] != (uint8_t)b[i]) return false;
    }
    return i == a.length && b[i] == '\0';
}

static bool key_of(rt *r, const lsc_expr *key, const lsc_type *element, const uint8_t *at, value *k) {
    if (key->kind == LSC_E_IT) {
        *k = load(element, at);
        return true;
    }
    const lsc_member *m = member_named(element, key->name);
    if (m == NULL) return internal(r, "a key that isn't a field of the elements");
    *k = member_value(element, m, at);
    return true;
}

/* The order unique sorts keys in: integers by value, spans byte by byte,
 * the shorter first when one starts the other, letters in one case. */
static int key_order(const value *a, const value *b, bool icase) {
    if (a->kind != LSC_TY_SPAN) return a->u < b->u ? -1 : a->u > b->u;
    for (uint64_t i = 0; i < a->length && i < b->length; i++) {
        uint8_t x = icase ? lower(a->data[i]) : a->data[i], y = icase ? lower(b->data[i]) : b->data[i];
        if (x != y) return x < y ? -1 : 1;
    }
    return a->length < b->length ? -1 : a->length > b->length;
}

/* Sort keys[0..n) with `spare` as room for as many: a merge sort, so that
 * unique takes n log n comparisons, not n squared. */
static void sort_keys(value *keys, value *spare, uint64_t n, bool icase) {
    for (uint64_t width = 1; width < n; width *= 2) {
        for (uint64_t lo = 0; lo < n; lo += 2 * width) {
            uint64_t mid = lo + width < n ? lo + width : n, hi = lo + 2 * width < n ? lo + 2 * width : n;
            uint64_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) spare[k++] = key_order(&keys[j], &keys[i], icase) < 0 ? keys[j++] : keys[i++];
            while (i < mid) spare[k++] = keys[i++];
            while (j < hi) spare[k++] = keys[j++];
        }
        for (uint64_t k = 0; k < n; k++) keys[k] = spare[k];
    }
}

static bool builtin(rt *r, const lsc_expr *e, value *v) {
    lsc_bytes name = e->name;
    const lsc_expr_list *args[8] = { 0 };
    uint32_t n = 0;
    for (const lsc_expr_list *a = e->args; a != NULL && n < 8; a = a->next) args[n++] = a;
    value a0, a1, a2;

    if (same_text(name, "count") || same_text(name, "any") || same_text(name, "all") || same_text(name, "find")) {
        if (!eval(r, args[0]->expr, &a0)) return false;
        query_result q;
        bool all = same_text(name, "all");
        if (all) {
            uint64_t count;
            list_items(&a0, &count);
            if (!query(r, args[0], &a0, false, &q)) return false;
            *v = bool_value(e->type, q.count == count);
            return true;
        }
        bool first_only = !same_text(name, "count");
        if (!query(r, args[0], &a0, first_only, &q)) return false;
        if (same_text(name, "count")) {
            *v = int_value(e->type, q.count);
        } else if (same_text(name, "any")) {
            *v = bool_value(e->type, q.found);
        } else {
            if (!q.found) return fail(r, LSC_REASON_CHECK, r->pos, e->pos);
            *v = q.first;
            v->type = e->type;
        }
        return true;
    }
    if (same_text(name, "length")) {
        if (!eval(r, args[0]->expr, &a0)) return false;
        *v = int_value(e->type, a0.length);
        return true;
    }
    if (same_text(name, "first") || same_text(name, "last")) {
        if (!eval(r, args[0]->expr, &a0)) return false;
        uint64_t count;
        const uint8_t *items = list_items(&a0, &count);
        if (count == 0) return fail(r, LSC_REASON_CHECK, r->pos, e->pos);
        const lsc_type *element = a0.type->element;
        uint64_t i = same_text(name, "first") ? 0 : count - 1;
        *v = load(element, items + i * size_of(element));
        v->type = e->type;
        return true;
    }
    if (same_text(name, "unique") || same_text(name, "iunique")) {
        if (!eval(r, args[0]->expr, &a0)) return false;
        bool icase = same_text(name, "iunique");
        uint64_t count;
        const uint8_t *items = list_items(&a0, &count);
        const lsc_type *element = a0.type->element;
        uint32_t size = size_of(element);
        value *keys = count == 0 ? NULL : allocate(r, 2 * count * sizeof *keys);
        if (count > 0 && keys == NULL) return false;
        for (uint64_t i = 0; i < count; i++) {
            if (!key_of(r, args[1]->expr, element, items + i * size, &keys[i])) return false;
        }
        if (count > 1) sort_keys(keys, keys + count, count, icase);   /* with none, keys is NULL */
        bool distinct = true;
        for (uint64_t i = 1; i < count && distinct; i++) distinct = key_order(&keys[i - 1], &keys[i], icase) != 0;
        *v = bool_value(e->type, distinct);
        return true;
    }
    if (same_text(name, "ltrim") || same_text(name, "rtrim")) {
        if (!eval(r, args[0]->expr, &a0)) return false;
        const lsc_byteset *set = class_of(args[1]->expr);
        const uint8_t *data = a0.data;
        uint64_t length = a0.length;
        if (same_text(name, "ltrim")) {
            while (length > 0 && lsc_byteset_has(set, data[0])) {
                data++;
                length--;
            }
        } else {
            while (length > 0 && lsc_byteset_has(set, data[length - 1])) length--;
        }
        *v = span_value(e->type, data, length);
        return true;
    }
    if (same_text(name, "fold")) {
        if (!eval(r, args[0]->expr, &a0) || !eval(r, args[1]->expr, &a1)) return false;
        frame f = { .up = r->call->frames, .kind = F_FOLD, .acc = a1 };
        for (uint64_t i = 0; i < a0.length; i++) {
            f.it = int_value(NULL, a0.data[i]);
            f.index = i;
            r->call->frames = &f;
            bool ok = eval(r, args[2]->expr, &a2);
            r->call->frames = f.up;
            if (!ok) return false;
            f.acc = a2;
        }
        *v = f.acc;
        v->type = e->type;
        return true;
    }
    if (same_text(name, "crc")) {
        value k[7];
        for (uint32_t i = 0; i < 7; i++) {
            if (!eval(r, args[i]->expr, &k[i])) return false;
        }
        *v = int_value(e->type, crc(&k[0], k[1].u, k[2].u, k[3].u, k[4].u != 0, k[5].u != 0, k[6].u));
        return true;
    }
    if (same_text(name, "has")) {
        if (!eval(r, args[0]->expr, &a0)) return false;
        *v = bool_value(e->type, a0.has);
        return true;
    }
    if (same_text(name, "min") || same_text(name, "max")) {
        if (!eval(r, args[0]->expr, &a0) || !eval(r, args[1]->expr, &a1)) return false;
        bool is_signed = e->type->is_signed;
        bool less = is_signed ? (int64_t)a0.u < (int64_t)a1.u : a0.u < a1.u;
        *v = int_value(e->type, (less == same_text(name, "min")) ? a0.u : a1.u);
        return true;
    }
    if (same_text(name, "signed") || same_text(name, "unsigned")) {
        if (!eval(r, args[0]->expr, &a0)) return false;
        if ((int64_t)a0.u < 0) return arith(r, e);     /* over 2^63-1, or below 0 */
        *v = int_value(e->type, a0.u);
        return true;
    }
    return internal(r, "a built-in lsc doesn't know");
}

static bool evaluate(rt *r, const lsc_expr *e, value *v);

/* Evaluate `e`. The frames its as parses hold on the construction stack
 * are given back once the outermost expression is done. */
static bool eval(rt *r, const lsc_expr *e, value *v) {
    uint64_t cons = r->cons;
    bool outermost = r->expressions++ == 0;
    bool ok = evaluate(r, e, v);
    r->expressions--;
    if (outermost) r->cons = cons;
    return ok;
}

static bool evaluate(rt *r, const lsc_expr *e, value *v) {
    if (r->status != RUN_OK) {
        return false;
    }
    if (e->is_const && e->type != NULL && (e->type->kind == LSC_TY_INT || e->type->kind == LSC_TY_BOOL)) {
        *v = e->type->kind == LSC_TY_INT ? int_value(e->type, e->folded) : bool_value(e->type, e->folded != 0);
        return true;
    }
    value a, b;
    switch ((lsc_expr_kind)e->kind) {
    case LSC_E_INT:
        *v = int_value(e->type, e->value);
        return true;
    case LSC_E_BOOL:
        *v = bool_value(e->type, e->value != 0);
        return true;
    case LSC_E_STRING:
        *v = span_value(e->type, e->bytes.data, e->bytes.length);
        return true;
    case LSC_E_NAME:
        if (!name_value(r, e, v)) return false;
        if (v->kind == LSC_TY_INT || v->kind == LSC_TY_BOOL || v->kind == LSC_TY_SPAN) v->type = e->type;
        return true;
    case LSC_E_IT:
    case LSC_E_ACC:
    case LSC_E_INDEX: {
        frame *f = innermost_query(r);
        if (f == NULL) return internal(r, "it, acc or index outside a where or fold");
        if (e->kind == LSC_E_IT) {
            *v = f->it;
        } else if (e->kind == LSC_E_ACC) {
            *v = f->acc;
        } else {
            *v = int_value(e->type, f->index);
        }
        if (v->kind == LSC_TY_INT || v->kind == LSC_TY_BOOL || v->kind == LSC_TY_SPAN) v->type = e->type;
        return true;
    }
    case LSC_E_MATCHED:
        for (frame *f = r->call->frames; f != NULL; f = f->up) {
            if (f->kind == F_RECORD) {
                /* where the parse is at the record's level of as parses */
                uint64_t at = r->pos;
                const uint8_t *base = r->base;
                for (as_context *a = r->as; a != NULL && a->level > f->level; a = a->up) {
                    at = a->pos;
                    base = a->base;
                }
                *v = span_value(e->type, base + f->start, at - f->start);
                return true;
            }
        }
        return internal(r, "matched outside a record");
    case LSC_E_LEFT: {
        uint64_t end;
        if (!region_end(r, &end)) return false;
        *v = int_value(e->type, end - r->pos);
        return true;
    }
    case LSC_E_MORE: {
        token t = probe(r, r->pos);
        if (t.kind == T_NEED) return need_input(r);
        *v = bool_value(e->type, t.kind == T_BYTE);
        return true;
    }
    case LSC_E_CLASS:
        return internal(r, "a class as a value");
    case LSC_E_UNARY:
        if (!eval(r, e->a, &a)) return false;
        if (e->op == LSC_OP_NOT) {
            *v = bool_value(e->type, a.u == 0);
            return true;
        }
        if (e->type->is_signed ? a.u == (uint64_t)INT64_MIN : a.u != 0) return arith(r, e);
        *v = int_value(e->type, (uint64_t)0 - a.u);
        return true;
    case LSC_E_BINARY:
        return binary(r, e, v);
    case LSC_E_IF:
        if (!eval(r, e->a, &a)) return false;
        if (!eval(r, a.u != 0 ? e->b : e->c, v)) return false;
        if (v->kind == LSC_TY_INT || v->kind == LSC_TY_BOOL || v->kind == LSC_TY_SPAN) v->type = e->type;
        return true;
    case LSC_E_CALL:
        return builtin(r, e, v);
    case LSC_E_FIELD: {
        if (!eval(r, e->a, &a)) return false;
        const lsc_type *t = a.type;
        if (t->kind == LSC_TY_OPTIONAL) {
            if (!a.has) return fail(r, LSC_REASON_CHECK, r->pos, e->pos);
            a = load(t->element, a.data);
            t = t->element;
        }
        if (t->kind == LSC_TY_RECORD) {
            *v = member_value(t, e->member, a.data);
        } else {
            uint32_t tag = (uint32_t)read_int(a.data, 4, false);
            if (tag != member_index(t, e->member)) return fail(r, LSC_REASON_CHECK, r->pos, e->pos);
            const uint8_t *at = a.data + e->member->offset;
            *v = load(e->member->type, e->member->by_pointer ? deref(at) : at);
        }
        if (v->kind == LSC_TY_INT || v->kind == LSC_TY_BOOL || v->kind == LSC_TY_SPAN) v->type = e->type;
        return true;
    }
    case LSC_E_SUBSCRIPT:
        if (!eval(r, e->a, &a) || !eval(r, e->b, &b)) return false;
        if (a.kind == LSC_TY_SPAN) {
            if (b.u >= a.length) return fail(r, LSC_REASON_CHECK, r->pos, e->pos);
            *v = int_value(e->type, a.data[b.u]);
            return true;
        } else {
            uint64_t count;
            const uint8_t *items = list_items(&a, &count);
            if (b.u >= count) return fail(r, LSC_REASON_CHECK, r->pos, e->pos);
            const lsc_type *element = a.type->element;
            *v = load(element, items + b.u * size_of(element));
            if (v->kind == LSC_TY_INT || v->kind == LSC_TY_BOOL || v->kind == LSC_TY_SPAN) v->type = e->type;
            return true;
        }
    case LSC_E_AS: {
        if (!eval(r, e->a, &a)) return false;
        const lsc_type *t = e->term->type;
        uint8_t *out = allocate(r, size_of(t));
        if (out == NULL) return false;
        if (t->kind == LSC_TY_RECORD || t->kind == LSC_TY_VARIANT || t->kind == LSC_TY_OPTIONAL) {
            r->cons += rounded(size_of(t));     /* a frame, as long as the expression */
            count_memory(r, 0);
        }
        uint32_t expressions = r->expressions;
        r->expressions = 0;                     /* the term's own are expressions of their own */
        region g = { .up = r->top, .kind = R_AS, .has_end = true, .start = 0, .end = a.length, .base = a.data };
        as_context ac = { .up = r->as, .level = r->as_level + 1, .pos = r->pos, .base = r->base };
        region *top = r->top;
        const uint8_t *base = r->base;
        check_context saved = enter_check(r, (lsc_bytes){ 0 }, false, e->pos);
        r->as = &ac;
        r->as_level++;
        r->top = &g;
        r->base = a.data;
        r->pos = 0;
        bool ok = term(r, e->term, whole(out)) && (r->pos == a.length || fail(r, LSC_REASON_REGION, r->pos, e->pos));
        r->expressions = expressions;
        r->pos = ac.pos;
        r->base = base;
        r->top = top;
        r->as_level--;
        r->as = ac.up;
        leave_check(r, saved);
        if (!ok) return false;
        *v = load(t, out);
        if (v->kind == LSC_TY_INT || v->kind == LSC_TY_BOOL || v->kind == LSC_TY_SPAN) v->type = e->type;
        return true;
    }
    case LSC_E_IS: {
        if (!eval(r, e->a, &a)) return false;
        const lsc_member *m = member_named(a.type, e->name);
        uint32_t tag = (uint32_t)read_int(a.data, 4, false);
        *v = bool_value(e->type, m != NULL && tag == member_index(a.type, m));
        return true;
    }
    case LSC_E_IN:
        if (!eval(r, e->a, &a)) return false;
        *v = bool_value(e->type, a.u < 256 && lsc_byteset_has(class_of(e->b), (unsigned)a.u));
        return true;
    }
    return internal(r, "an expression lsc doesn't know");
}

/* A u64 an expression in a term gives: a count, a length, a bound. */
static bool eval_u64(rt *r, const lsc_expr *e, uint64_t *n) {
    value v;
    if (!eval(r, e, &v)) return false;
    *n = v.u;
    return true;
}

/* The delimiter of an until(...): its parts joined, 1 to 256 bytes. */
static bool delimiter(rt *r, const lsc_expr_list *parts, lsc_pos pos, const uint8_t **bytes, uint32_t *length) {
    uint64_t total = 0;
    for (const lsc_expr_list *p = parts; p != NULL; p = p->next) {
        value v;
        if (!eval(r, p->expr, &v)) return false;
        total += v.length;
    }
    if (total == 0 || total > 256) {
        return fail(r, LSC_REASON_CHECK, r->pos, pos);
    }
    uint8_t *d = allocate(r, total);
    if (d == NULL) return false;
    uint64_t at = 0;
    for (const lsc_expr_list *p = parts; p != NULL; p = p->next) {
        value v;
        if (!eval(r, p->expr, &v)) return false;
        copy(d + at, v.data, v.length);
        at += v.length;
    }
    *bytes = d;
    *length = (uint32_t)total;
    return true;
}

/* --- Decisions ----------------------------------------------------------------- */

static void unite(lsc_tokens *into, const lsc_tokens *from) {
    for (int i = 0; i < 4; i++) into->bytes.bits[i] |= from->bytes.bits[i];
    into->end = into->end || from->end;
}

static void rest_after(const lsc_term *e, alternative *a) {
    for (; e != NULL && a->open; e = e->next) {
        unite(&a->rest, &e->first);
        a->open = e->nullable;
    }
}

static void rest_after_items(const lsc_item *i, alternative *a) {
    for (; i != NULL && a->open; i = i->next) {
        if (i->term != NULL) {
            unite(&a->rest, &i->term->first);
            a->open = i->term->nullable;
        }
    }
}

/* The literal bytes `t` starts with, through sequences and the plain items
 * of records, as docs/language.md's left-factoring reads them; then what
 * can start the rest. True when all of `t` is literal. */
static bool lead(const lsc_term *t, alternative *a, bool fill) {
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_STRING:
        for (uint32_t k = 0; k < t->bytes.length; k++) {
            if (fill) {
                uint8_t b = t->bytes.data[k];
                a->bytes[a->length] = b;
                a->other[a->length] = t->icase ? (uint8_t)other_case(b) : b;
            }
            a->length++;
        }
        return true;
    case LSC_T_SEQ:
        for (const lsc_term *e = t->terms; e != NULL; e = e->next) {
            if (!lead(e, a, fill)) {
                rest_after(e->next, a);
                return false;
            }
        }
        return true;
    case LSC_T_RECORD:
        for (const lsc_item *i = t->items; i != NULL; i = i->next) {
            if (i->kind == LSC_I_TERM) {
                if (lead(i->term, a, fill)) continue;
            } else if (i->term != NULL) {
                a->rest = i->term->first;
                a->open = i->term->nullable;
            } else {
                a->rest = (lsc_tokens){ 0 };
                a->open = true;
            }
            rest_after_items(i->next, a);
            return false;
        }
        return true;
    default:
        a->rest = t->first;
        a->open = t->nullable;
        return false;
    }
}

static uint32_t hash_pointer(const void *p) {
    uint64_t x = (uint64_t)(uintptr_t)p;
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return (uint32_t)x;
}

static bool insert_decision(rt *r, decision *d) {
    uint32_t i = hash_pointer(d->key) & r->decision_mask;
    while (r->decisions[i] != NULL) i = (i + 1) & r->decision_mask;
    r->decisions[i] = d;
    return true;
}

/* How `t`, a | or a choice, decides: worked out once per run. */
static decision *decision_of(rt *r, const lsc_term *t) {
    if (r->decisions != NULL) {
        for (uint32_t i = hash_pointer(t) & r->decision_mask; r->decisions[i] != NULL; i = (i + 1) & r->decision_mask) {
            if (r->decisions[i]->key == t) return r->decisions[i];
        }
    }
    if ((uint64_t)(r->decision_count + 1) * 2 > (uint64_t)r->decision_mask + 1 || r->decisions == NULL) {
        uint32_t size = r->decisions == NULL ? 64 : (r->decision_mask + 1) * 2;
        decision **old = r->decisions;
        uint32_t old_size = old == NULL ? 0 : r->decision_mask + 1;
        if ((r->decisions = allocate(r, (uint64_t)size * sizeof *r->decisions)) == NULL) return NULL;
        r->decision_mask = size - 1;
        for (uint32_t i = 0; i < old_size; i++) {
            if (old[i] != NULL) insert_decision(r, old[i]);
        }
    }
    bool arms = t->kind == LSC_T_CHOICE;
    uint32_t n = 0;
    if (arms) {
        for (const lsc_arm *m = t->arms; m != NULL; m = m->next) n++;
    } else {
        for (const lsc_term *e = t->terms; e != NULL; e = e->next) n++;
    }
    decision *d = allocate(r, sizeof *d);
    if (d == NULL || (d->alts = allocate(r, (uint64_t)n * sizeof *d->alts)) == NULL ||
        (d->alive = allocate(r, (uint64_t)n * sizeof *d->alive)) == NULL) {
        return NULL;
    }
    d->key = t;
    d->count = n;
    const lsc_arm *m = arms ? t->arms : NULL;
    const lsc_term *e = arms ? NULL : t->terms;
    for (uint32_t i = 0; i < n; i++) {
        alternative *a = &d->alts[i];
        a->term = arms ? m->term : e;
        if (arms) m = m->next; else e = e->next;
        a->open = true;
        lead(a->term, a, false);
        if ((a->bytes = allocate(r, a->length)) == NULL || (a->other = allocate(r, a->length)) == NULL) {
            return NULL;
        }
        a->length = 0;
        a->rest = (lsc_tokens){ 0 };
        a->open = true;
        lead(a->term, a, true);
    }
    insert_decision(r, d);
    r->decision_count++;
    return d;
}

/* Which alternative of `t` the input takes (docs/language.md, Repetition,
 * choice and determinism): while more than one goes on with its literal,
 * the next byte; then the one whose literal, or what comes after it, starts
 * with the next token; if none does, the one that can be nothing there. */
static bool decide(rt *r, const lsc_term *t, uint32_t *chosen) {
    decision *d = decision_of(r, t);
    if (d == NULL) {
        return false;
    }
    uint32_t alive = d->count;
    for (uint32_t i = 0; i < alive; i++) d->alive[i] = i;
    for (uint64_t depth = 0;; depth++) {
        uint32_t open = NONE;
        for (uint32_t j = 0; j < alive; j++) {
            const alternative *a = &d->alts[d->alive[j]];
            if (depth >= a->length && a->open) open = d->alive[j];
        }
        uint32_t tok;
        token tk;
        if (!token_at(r, r->pos + depth, &tok, &tk, t->pos)) {
            return false;
        }
        uint32_t k = 0;
        bool past = false;
        for (uint32_t j = 0; j < alive; j++) {
            uint32_t i = d->alive[j];
            const alternative *a = &d->alts[i];
            bool claims;
            if (depth < a->length) {
                claims = tok != LSC_TOKEN_END && (a->bytes[depth] == tok || a->other[depth] == tok);
            } else {
                claims = lsc_tokens_has(&a->rest, tok);
                past = past || claims;
            }
            if (claims) d->alive[k++] = i;
        }
        if (k == 1) {
            *chosen = d->alive[0];
            return true;
        }
        if (k == 0) {
            if (open != NONE) {
                *chosen = open;
                return true;
            }
            return no_match(r, &tk, r->pos + depth, t->pos);
        }
        if (past) {
            return internal(r, "two alternatives take one token: lsc_analyze should have refused it");
        }
        alive = k;
    }
}

/* At its most elements, a repetition whose element could start with the
 * next byte, where what follows it couldn't, fails with COUNT. Where no
 * byte is both, it doesn't look. */
static bool count_check(rt *r, const lsc_tokens *first, const lsc_term *t) {
    bool any = first->end && !t->follow.end;
    for (int i = 0; i < 4 && !any; i++) {
        any = (first->bytes.bits[i] & ~t->follow.bytes.bits[i]) != 0;
    }
    if (!any) {
        return true;
    }
    uint32_t tok;
    token tk;
    if (!token_at(r, r->pos, &tok, &tk, t->pos)) {
        return false;
    }
    if (lsc_tokens_has(first, tok) && !lsc_tokens_has(&t->follow, tok)) {
        return fail(r, LSC_REASON_COUNT, r->pos, t->pos);
    }
    return true;
}

/* Whether the next token can start `first`: a repetition goes on. */
static bool goes_on(rt *r, const lsc_tokens *first, lsc_pos pos, bool *yes) {
    uint32_t tok;
    token tk;
    if (!token_at(r, r->pos, &tok, &tk, pos)) {
        return false;
    }
    *yes = lsc_tokens_has(first, tok);
    return true;
}

/* A quantifier's bounds, its expressions evaluated. */
static bool bounds(rt *r, const lsc_quant *q, bool sep, uint64_t *lo, uint64_t *hi) {
    switch ((lsc_quant_kind)q->kind) {
    case LSC_Q_NONE:     *lo = 1; *hi = sep ? FAR : 1; return true;
    case LSC_Q_OPTIONAL: *lo = 0; *hi = 1; return true;
    case LSC_Q_STAR:     *lo = 0; *hi = FAR; return true;
    case LSC_Q_PLUS:     *lo = 1; *hi = FAR; return true;
    case LSC_Q_RANGE:
        if (!eval_u64(r, q->min, lo)) return false;
        *hi = FAR;
        return q->max == NULL || eval_u64(r, q->max, hi);
    case LSC_Q_EXACT:
        if (!eval_u64(r, q->min, lo)) return false;
        *hi = *lo;
        return true;
    }
    return internal(r, "a quantifier lsc doesn't know");
}

/* --- Terms --------------------------------------------------------------------- */

static bool one_of(rt *r, const lsc_byteset *set, lsc_pos pos) {
    uint8_t b;
    if (!byte_at(r, r->pos, &b, pos)) return false;
    if (!lsc_byteset_has(set, b)) return fail(r, LSC_REASON_MISMATCH, r->pos, pos);
    r->pos++;
    return true;
}

static bool literal(rt *r, const lsc_term *t) {
    for (uint32_t k = 0; k < t->bytes.length; k++) {
        uint8_t b, want = t->bytes.data[k];
        if (!byte_at(r, r->pos, &b, t->pos)) return false;
        if (b != want && !(t->icase && b == other_case(want))) {
            return fail(r, LSC_REASON_MISMATCH, r->pos, t->pos);
        }
        r->pos++;
    }
    return true;
}

static bool eval_args(rt *r, const lsc_decl *callee, const lsc_expr_list *list, value **args) {
    uint32_t n = 0;
    for (const lsc_param *p = callee->params; p != NULL; p = p->next) n++;
    *args = NULL;
    if (n == 0) return true;
    if ((*args = allocate(r, (uint64_t)n * sizeof **args)) == NULL) return false;
    uint32_t i = 0;
    for (const lsc_expr_list *a = list; a != NULL && i < n; a = a->next, i++) {
        if (!eval(r, a->expr, &(*args)[i])) return false;
    }
    return true;
}

static bool reference(rt *r, const lsc_term *t, dest d) {
    const lsc_decl *decl = t->decl;
    if (decl->kind == LSC_D_CLASS) {
        return one_of(r, &decl->set, t->pos);
    }
    if (decl->kind != LSC_D_RULE) {
        return internal(r, "a term that names neither a rule nor a class");
    }
    value *args;
    if (!eval_args(r, decl, t->args, &args)) return false;
    const lsc_decl *rule = r->rule;
    r->rule = decl;
    if (r->max_depth != FAR && r->depth + 1 > r->max_depth) {
        return fail(r, LSC_REASON_DEPTH, r->pos, t->pos);
    }
    call c = { .up = r->call, .decl = decl, .args = args };
    r->call = &c;
    r->depth++;
    bool ok = term(r, decl->term, d);
    r->depth--;
    r->call = c.up;
    r->rule = rule;
    return ok;
}

/* Read a number of `n` from the input: the bits, unsigned, at its width. */
static bool read_number(rt *r, lsc_number n, const lsc_expr *order, lsc_pos pos, uint64_t *x) {
    uint8_t o = n.order;
    if (o == LSC_ORDER_RUNTIME) {
        uint64_t v;
        if (!eval_u64(r, order, &v)) return false;
        if (v != 1 && v != 2) {
            return fail(r, LSC_REASON_CHECK, r->pos, pos);    /* order.little is 1, order.big 2 */
        }
        o = v == 1 ? LSC_ORDER_LITTLE : LSC_ORDER_BIG;
    }
    uint64_t bits = 0;
    for (uint32_t k = 0; k < n.width; k++) {
        uint8_t b;
        if (!byte_at(r, r->pos, &b, pos)) return false;
        if (o == LSC_ORDER_LITTLE) {
            bits |= (uint64_t)b << (8 * k);
        } else {
            bits = (bits << 8) | b;
        }
        r->pos++;
    }
    *x = bits;
    return true;
}

static bool number(rt *r, const lsc_term *t, dest d) {
    uint64_t x;
    if (!read_number(r, t->number, t->expr, t->pos, &x)) return false;
    value v = { .type = t->type, .kind = t->type->kind, .is_signed = t->type->is_signed, .u = x };
    return put(r, d, t->type, &v);
}

static lsc_byteset digit_set(uint8_t digits) {
    lsc_byteset s = { 0 };
    unsigned top = digits == LSC_DIGITS_OCT ? '7' : '9';
    for (unsigned b = '0'; b <= top; b++) s.bits[b >> 6] |= (uint64_t)1 << (b & 63);
    if (digits == LSC_DIGITS_HEX) {
        for (unsigned b = 0; b < 6; b++) {
            s.bits[('a' + b) >> 6] |= (uint64_t)1 << (('a' + b) & 63);
            s.bits[('A' + b) >> 6] |= (uint64_t)1 << (('A' + b) & 63);
        }
    }
    return s;
}

static unsigned digit_value(uint8_t b) {
    if (b >= '0' && b <= '9') return b - '0';
    return lower(b) - 'a' + 10;
}

/* dec, hex and oct: digits decided like a class's, and a number, which is
 * ARITH past 2^64-1 wherever it is, kept or not. */
static bool digits(rt *r, const lsc_term *t, dest d) {
    uint64_t lo, hi;
    if (!bounds(r, &t->quant, false, &lo, &hi)) return false;
    lsc_tokens set = { digit_set(t->digits), false };
    uint64_t base = t->digits == LSC_DIGITS_DEC ? 10 : t->digits == LSC_DIGITS_HEX ? 16 : 8;
    uint64_t x = 0;
    for (uint64_t count = 0;; count++) {
        if (count == hi) {
            if (!count_check(r, &set, t)) return false;
            break;
        }
        uint8_t b;
        if (count >= lo) {
            bool yes;
            if (!goes_on(r, &set, t->pos, &yes)) return false;
            if (!yes) break;
        }
        if (!byte_at(r, r->pos, &b, t->pos)) return false;
        if (!lsc_byteset_has(&set.bytes, b)) return fail(r, LSC_REASON_MISMATCH, r->pos, t->pos);
        if (__builtin_mul_overflow(x, base, &x) || __builtin_add_overflow(x, digit_value(b), &x)) {
            return fail(r, LSC_REASON_ARITH, r->pos, t->pos);
        }
        r->pos++;
    }
    value v = int_value(t->type, x);
    return put(r, d, t->type, &v);
}

/* Read the next `n` bytes, each of which must be there. */
static bool read_bytes(rt *r, uint64_t n, lsc_pos pos) {
    for (uint64_t k = 0; k < n; k++) {
        uint8_t b;
        if (!byte_at(r, r->pos, &b, pos)) return false;
        r->pos++;
    }
    return true;
}

/* An until(...) in a unit: the region ends where the delimiter first
 * occurs, whole, inside what's around it. It's found before anything in it
 * is read, and not finding it fails with what's around it: REGION at its
 * end, LIMIT at the unit's limit, TRUNCATED at the input's end. */
static bool search(rt *r, const uint8_t *d, uint32_t length, lsc_pos pos, uint64_t *at, uint64_t *seen) {
    for (uint64_t x = r->pos;; x++) {
        token t = probe(r, x);
        if (t.kind == T_NEED) return need_input(r);
        if (t.kind == T_LIMIT) return fail(r, LSC_REASON_LIMIT, x, pos);
        if (t.kind == T_END || t.kind == T_MISSING) return fail(r, t.reason, x, pos);
        *seen = x + 1;
        bool occurs = t.byte == d[0];
        for (uint32_t k = 1; occurs && k < length; k++) {
            token u = probe(r, x + k);
            if (u.kind == T_NEED) return need_input(r);
            occurs = u.kind == T_BYTE && u.byte == d[k];
            if (occurs) *seen = x + k + 1;
        }
        if (occurs) {
            *at = x;
            return true;
        }
    }
}

/* The search looks at each byte it reaches once, as the engine's does,
 * found or not: through the delimiter, or to where it failed. */
static bool find(rt *r, const uint8_t *d, uint32_t length, lsc_pos pos, uint64_t *at) {
    uint64_t seen = r->pos;
    bool ok = search(r, d, length, pos, at, &seen);
    count_examined(r, r->pos, seen);
    return ok;
}

static bool bytes_term(rt *r, const lsc_term *t, dest d) {
    uint64_t start = r->pos, end;
    if (t->count != NULL) {
        uint64_t n;
        if (!eval_u64(r, t->count, &n) || !fits(r, n, t->pos)) return false;
        end = start + n;
    } else if (t->delims != NULL) {
        const uint8_t *delim;
        uint32_t length;
        if (!delimiter(r, t->delims, t->pos, &delim, &length) || !find(r, delim, length, t->pos, &end)) return false;
    } else if (!region_end(r, &end)) {
        return false;
    }
    if (!read_bytes(r, end - start, t->pos)) return false;
    return put_span(r, d, t->type, r->base + start, end - start);
}

static bool record(rt *r, const lsc_term *t, dest d) {
    const lsc_type *type = t->type;
    uint8_t *data = NULL;
    bool framed = false;               /* dropped: built in a frame, and given back */
    uint64_t out = r->out;
    if (type != NULL && type->kind == LSC_TY_RECORD) {
        data = place(r, d, type);
        if (data == NULL) {
            if (r->status != RUN_OK || (data = allocate(r, type->size)) == NULL) return false;
            framed = true;
            r->cons += rounded(type->size);
            count_memory(r, 0);
        }
    } else {
        type = NULL;
    }
    frame f = { .up = r->call->frames, .kind = F_RECORD, .level = r->as_level, .type = type, .data = data, .start = r->pos };
    r->call->frames = &f;
    bool ok = true;
    for (const lsc_item *i = t->items; i != NULL && ok; i = i->next) {
        switch ((lsc_item_kind)i->kind) {
        case LSC_I_FIELD:
            ok = term(r, i->term, member_dest(type, i->member, data));
            break;
        case LSC_I_TERM:
            ok = term(r, i->term, discard);
            break;
        case LSC_I_LET: {
            value v;
            check_context saved = enter_check(r, i->name, false, i->pos);
            r->let = true;
            ok = eval(r, i->expr, &v);
            leave_check(r, saved);
            ok = ok && put(r, member_dest(type, i->member, data), i->member->type, &v);
            break;
        }
        case LSC_I_CHECK: {
            value v;
            check_context saved = enter_check(r, i->name, i->name.length == 0, i->pos);
            ok = eval(r, i->expr, &v) && (v.u != 0 || fail(r, LSC_REASON_CHECK, r->pos, i->expr->pos));
            leave_check(r, saved);
            break;
        }
        }
    }
    r->call->frames = f.up;
    if (framed) {
        r->cons -= rounded(type->size);
        r->out = out;
    }
    return ok;
}

static bool sequence(rt *r, const lsc_term *t, dest d) {
    bool given = false;
    for (const lsc_term *e = t->terms; e != NULL; e = e->next) {
        bool this_one = !given && (t->value_kind == LSC_KIND_VALUE || t->value_kind == LSC_KIND_PRESENCE) &&
                        e->value_kind == t->value_kind;
        given = given || this_one;
        if (!term(r, e, this_one ? d : discard)) return false;
    }
    return true;
}

static const lsc_term *nth_term(const lsc_term *t, uint32_t i) {
    while (t != NULL && i-- > 0) t = t->next;
    return t;
}

static const lsc_arm *nth_arm(const lsc_arm *a, uint32_t i) {
    while (a != NULL && i-- > 0) a = a->next;
    return a;
}

static bool alternation(rt *r, const lsc_term *t, dest d) {
    uint32_t i;
    if (!decide(r, t, &i)) return false;
    const lsc_term *e = nth_term(t->terms, i);
    return term(r, e, t->value_kind == LSC_KIND_VALUE ? d : discard);
}

/* A list's elements, built where they end up: room for one more is made
 * before each is parsed, so the records being parsed never move. */
typedef struct {
    uint8_t *items;
    uint64_t count, room;
    uint32_t size;
    uint64_t held;      /* counted: the elements' slots on the construction stack */
} builder;

static uint8_t *next_slot(rt *r, builder *b) {
    if (b->count == b->room) {
        uint64_t room = b->room == 0 ? 4 : b->room * 2;
        uint8_t *items = allocate(r, room * b->size);
        if (items == NULL) return NULL;
        copy(items, b->items, b->count * b->size);
        b->items = items;
        b->room = room;
    }
    uint64_t held = rounded((b->count + 1) * b->size);
    r->cons += held - b->held;
    b->held = held;
    count_memory(r, 0);
    return b->items + b->count * b->size;
}

/* The elements are copied from the construction stack to the output area,
 * both copies held as they move. */
static bool finish_list(rt *r, dest d, const lsc_type *t, builder *b) {
    uint64_t bytes = rounded(b->count * b->size);
    count_memory(r, bytes);
    r->out += bytes;
    r->cons -= b->held;
    b->held = 0;
    uint8_t list[16] = { 0 };
    write_pointer(list, b->items);
    write_int(list + 8, 4, b->count);
    value v = { .type = t, .kind = LSC_TY_LIST, .data = list };
    return put(r, d, t, &v);
}

/* What a repetition builds: a list, an optional, a presence, or nothing,
 * for text or where it's dropped. */
typedef enum { B_NOTHING, B_LIST, B_OPTIONAL, B_PRESENCE } building_kind;

typedef struct {
    uint8_t  kind;      /* building_kind */
    builder  list;
    uint8_t *has;
    dest     element;
} building;

static bool start_building(rt *r, const lsc_term *t, dest d, building *b) {
    *b = (building){ .kind = B_NOTHING };
    if (discarding(d) || t->type == NULL) return true;
    if (t->value_kind == LSC_KIND_PRESENCE || (t->kind == LSC_T_IF && t->body->type == NULL)) {
        b->kind = B_PRESENCE;           /* an if over a void body holds whether it ran, a bool */
        b->has = place(r, d, t->type);
        return r->status == RUN_OK;
    }
    if (t->value_kind != LSC_KIND_VALUE) return true;
    if (t->type->kind == LSC_TY_OPTIONAL) {
        b->kind = B_OPTIONAL;
        return open_optional(r, d, t->type, &b->has, &b->element);
    }
    b->kind = B_LIST;
    b->list.size = size_of(t->type->element);
    return true;
}

/* Where the next element goes. */
static bool element_dest(rt *r, building *b, dest *e) {
    switch ((building_kind)b->kind) {
    case B_LIST: {
        uint8_t *slot = next_slot(r, &b->list);
        if (slot == NULL) return false;
        *e = whole(slot);
        return true;
    }
    case B_OPTIONAL:
        *e = b->element;
        return true;
    default:
        *e = discard;
        return true;
    }
}

static bool finish_building(rt *r, const lsc_term *t, dest d, building *b, uint64_t count) {
    switch ((building_kind)b->kind) {
    case B_LIST:
        return finish_list(r, d, t->type, &b->list);
    case B_OPTIONAL:
    case B_PRESENCE:
        if (b->has != NULL) *b->has = count > 0;
        return true;
    default:
        return true;
    }
}

static bool repeat(rt *r, const lsc_term *t, dest d) {
    uint64_t lo, hi, count = 0;
    building b;
    if (!bounds(r, &t->quant, false, &lo, &hi) || !start_building(r, t, d, &b)) return false;
    for (;; count++) {
        if (count == hi) {
            if (!count_check(r, &t->body->first, t)) return false;
            break;
        }
        if (count >= lo) {
            bool yes;
            if (!goes_on(r, &t->body->first, t->pos, &yes)) return false;
            if (!yes) break;
        }
        dest e;
        if (!element_dest(r, &b, &e) || !term(r, t->body, e)) return false;
        if (b.kind == B_LIST) b.list.count++;
    }
    return finish_building(r, t, d, &b, count);
}

static bool list(rt *r, const lsc_term *t, dest d) {
    uint64_t lo, hi, count = 0;
    building b;
    if (!bounds(r, &t->quant, true, &lo, &hi) || !start_building(r, t, d, &b)) return false;
    lsc_tokens again = t->sep->first;
    if (t->sep->nullable) unite(&again, &t->body->first);
    for (;; count++) {
        const lsc_tokens *next = count == 0 ? &t->body->first : &again;
        if (count == hi) {
            if (!count_check(r, next, t)) return false;
            break;
        }
        if (count >= lo) {
            bool yes;
            if (!goes_on(r, next, t->pos, &yes)) return false;
            if (!yes) break;
        }
        dest e;
        if (count > 0 && !term(r, t->sep, discard)) return false;
        if (!element_dest(r, &b, &e) || !term(r, t->body, e)) return false;
        if (b.kind == B_LIST) b.list.count++;
    }
    return finish_building(r, t, d, &b, count);
}

/* The arm `i` of a choice or match: its tag, and its term's value in it. */
static bool arm(rt *r, const lsc_term *t, const lsc_arm *a, uint32_t i, dest d) {
    const lsc_type *type = t->type;
    uint8_t *data = place(r, d, type);
    if (data == NULL && r->status != RUN_OK) return false;
    const lsc_member *m = nth_member(type, i);
    dest e = discard;
    if (data != NULL) {
        write_int(data, 4, i);
        if (m != NULL && m->type != NULL) e = member_dest(type, m, data);
    }
    return term(r, a->term, e);
}

static bool choice(rt *r, const lsc_term *t, dest d) {
    uint32_t i;
    if (!decide(r, t, &i)) return false;
    return arm(r, t, nth_arm(t->arms, i), i, d);
}

static bool match(rt *r, const lsc_term *t, dest d) {
    value s;
    if (!eval(r, t->expr, &s)) return false;
    const lsc_arm *other = NULL;
    uint32_t i = 0, other_i = 0;
    for (const lsc_arm *a = t->arms; a != NULL; a = a->next, i++) {
        if (a->keys == NULL) {
            other = a;
            other_i = i;
            continue;
        }
        for (const lsc_expr_list *k = a->keys; k != NULL; k = k->next) {
            value key;
            if (!eval(r, k->expr, &key)) return false;
            if (equal(&s, &key)) return arm(r, t, a, i, d);
        }
    }
    if (other == NULL) {
        return fail(r, LSC_REASON_MISMATCH, r->pos, t->pos);
    }
    return arm(r, t, other, other_i, d);
}

static bool if_term(rt *r, const lsc_term *t, dest d) {
    value c;
    if (!eval(r, t->expr, &c)) return false;
    building b;
    if (!start_building(r, t, d, &b)) return false;
    if (c.u != 0) {
        dest e;
        if (!element_dest(r, &b, &e) || !term(r, t->body, e)) return false;
    }
    return finish_building(r, t, d, &b, c.u != 0);
}

/* A region of `n` bytes from here, with `t` inside: rule 1, then t, then
 * rule 2 of docs/language.md's Regions. */
static bool inside(rt *r, const lsc_term *body, region *g, dest d, lsc_pos pos) {
    g->up = r->top;
    r->top = g;
    bool ok = term(r, body, d) && (r->pos == g->end || fail(r, LSC_REASON_REGION, r->pos, pos));
    r->top = g->up;
    return ok;
}

static bool sized(rt *r, const lsc_term *t, dest d) {
    uint64_t n, lo, hi;
    lsc_number number = t->number;
    number.format = LSC_NUMBER_UNSIGNED;
    if (!read_number(r, number, t->expr, t->pos, &n)) return false;
    if (t->min != NULL) {
        if (!eval_u64(r, t->min, &lo) || !eval_u64(r, t->max, &hi)) return false;
        if (n < lo || n > hi) return fail(r, LSC_REASON_REGION, r->pos, t->pos);
    }
    if (!fits(r, n, t->pos)) return false;
    region g = { .kind = R_LENGTH, .has_end = true, .start = r->pos, .end = r->pos + n };
    return inside(r, t->body, &g, d, t->pos);
}

static bool in_term(rt *r, const lsc_term *t, dest d) {
    region g = { .kind = R_LENGTH, .has_end = true, .start = r->pos };
    if (t->count != NULL) {
        uint64_t n;
        if (!eval_u64(r, t->count, &n) || !fits(r, n, t->pos)) return false;
        g.end = r->pos + n;
    } else {
        const uint8_t *delim;
        uint32_t length;
        if (!delimiter(r, t->delims, t->pos, &delim, &length) || !find(r, delim, length, t->pos, &g.end)) return false;
        g.kind = R_DELIM;
    }
    return inside(r, t->body, &g, d, t->pos);
}

static bool pad(rt *r, const lsc_term *t) {
    uint64_t n;
    if (!eval_u64(r, t->count, &n)) return false;
    if (n == 0) return fail(r, LSC_REASON_ARITH, r->pos, t->pos);
    uint64_t start = r->top != NULL ? r->top->start : 0;
    uint64_t k = (n - (r->pos - start) % n) % n;
    for (uint64_t i = 0; i < k; i++) {
        uint8_t b;
        if (!byte_at(r, r->pos, &b, t->pos)) return false;
        if (!t->pad_any && b != t->bytes.data[0]) return fail(r, LSC_REASON_MISMATCH, r->pos, t->pos);
        r->pos++;
    }
    return true;
}

static bool end_term(rt *r, const lsc_term *t) {
    uint32_t tok;
    token tk;
    if (!token_at(r, r->pos, &tok, &tk, t->pos)) return false;
    return tok == LSC_TOKEN_END || fail(r, LSC_REASON_MISMATCH, r->pos, t->pos);
}

static bool structural(rt *r, const lsc_term *t, dest d) {
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_STRING: return literal(r, t);
    case LSC_T_CLASS:  return one_of(r, &t->class, t->pos);
    case LSC_T_REF:    return reference(r, t, d);
    case LSC_T_NUMBER: return number(r, t, d);
    case LSC_T_DIGITS: return digits(r, t, d);
    case LSC_T_BYTES:  return bytes_term(r, t, d);
    case LSC_T_RECORD: return record(r, t, d);
    case LSC_T_SEQ:    return sequence(r, t, d);
    case LSC_T_ALT:    return alternation(r, t, d);
    case LSC_T_REPEAT: return repeat(r, t, d);
    case LSC_T_SEP:    return list(r, t, d);
    case LSC_T_CHOICE: return choice(r, t, d);
    case LSC_T_MATCH:  return match(r, t, d);
    case LSC_T_IF:     return if_term(r, t, d);
    case LSC_T_SIZED:  return sized(r, t, d);
    case LSC_T_IN:     return in_term(r, t, d);
    case LSC_T_SPAN: {
        uint64_t start = r->pos;
        return term(r, t->body, discard) && put_span(r, d, t->type, r->base + start, r->pos - start);
    }
    case LSC_T_SKIP:   return term(r, t->body, discard);
    case LSC_T_PAD:    return pad(r, t);
    case LSC_T_END:    return end_term(r, t);
    case LSC_T_EMPTY:  return true;
    }
    return internal(r, "a term lsc doesn't know");
}

/* Parse `t`, putting its value where `d` says. A text term's value is the
 * span of all it matched, whatever is inside it. */
static bool term(rt *r, const lsc_term *t, dest d) {
    if (r->status != RUN_OK) {
        return false;
    }
    if (t->value_kind == LSC_KIND_TEXT && !discarding(d)) {
        uint64_t start = r->pos;
        return structural(r, t, discard) && put_span(r, d, t->type, r->base + start, r->pos - start);
    }
    return structural(r, t, d);
}

/* --- Units --------------------------------------------------------------------- */

typedef struct {
    const lsc_decl *unit, *rule;
    uint64_t        depth, max_depth;
    check_context   check;
} unit_context;

static unit_context enter_unit(rt *r, const lsc_decl *u) {
    unit_context saved = { r->unit, r->rule, r->depth, r->max_depth, enter_check(r, (lsc_bytes){ 0 }, false, u->pos) };
    r->unit = u;
    r->rule = NULL;
    r->depth = 0;
    r->max_depth = u->depth != NULL ? u->depth->folded : FAR;
    return saved;
}

static void leave_unit(rt *r, unit_context saved) {
    r->unit = saved.unit;
    r->rule = saved.rule;
    r->depth = saved.depth;
    r->max_depth = saved.max_depth;
    leave_check(r, saved.check);
}

/* Parse unit `u` from here, in the stream, at most its limit: within `n`
 * bytes exactly when `n` isn't FAR. Its value goes in *out, unless out is
 * NULL. */
static bool parse_unit(rt *r, const lsc_decl *u, value *args, uint64_t n, lsc_pos pos, uint8_t **out) {
    if (n != FAR && n > u->expr->folded) {
        unit_context saved = enter_unit(r, u);     /* rule 1, against the unit's limit */
        fail(r, LSC_REASON_LIMIT, r->pos, pos);
        leave_unit(r, saved);
        return false;
    }
    uint8_t *data = NULL;
    if (out != NULL && u->type != NULL) {
        if ((data = allocate(r, size_of(u->type))) == NULL) return false;
        r->out += rounded(size_of(u->type));    /* in the output area from the start, built in place */
        count_memory(r, 0);
    }
    region limit = { .up = r->top, .kind = R_LIMIT, .has_end = true, .start = r->pos,
                     .end = add_far(r->pos, u->expr->folded) };
    region length = { .up = &limit, .kind = R_LENGTH, .has_end = true, .start = r->pos, .end = add_far(r->pos, n) };
    region *top = r->top;
    r->top = n != FAR ? &length : &limit;
    unit_context saved = enter_unit(r, u);
    call c = { .up = r->call, .decl = u, .args = args };
    r->call = &c;
    uint64_t start = r->pos, outer = r->unit_start;
    r->unit_start = start;
    bool ok = term(r, u->term, data != NULL ? whole(data) : discard) &&
              (n == FAR || r->pos == length.end || fail(r, LSC_REASON_REGION, r->pos, pos));
    r->unit_start = outer;
    count_examined(r, start, r->pos);           /* the bytes the unit read */
    r->call = c.up;
    leave_unit(r, saved);
    r->top = top;
    if (out != NULL) *out = data;
    return ok;
}

/* --- Protocols ----------------------------------------------------------------- */

static bool block(rt *r, const lsc_stmt *s, bool *broke);

/* End the bindings made since `mark`: the delivered ones are released, the
 * latest first. */
static void release(rt *r, binding *mark) {
    for (binding *b = r->call->bindings; b != mark && b != NULL; b = b->up) {
        if (b->delivered) {
            emit(r, (lsc_event){ .kind = LSC_EV_RELEASE, .unit = b->unit, .value = b->data, .serial = b->serial });
        }
        r->pinned -= b->bytes;
    }
    r->call->bindings = mark;
}

static binding *find_binding(rt *r, lsc_bytes name) {
    for (binding *b = r->call->bindings; b != NULL; b = b->up) {
        if (same_name(b->name, name)) return b;
    }
    return NULL;
}

/* Pass the next `n` bytes on, as data when `as_data`. */
static bool pass(rt *r, uint64_t n, bool as_data, lsc_pos pos) {
    uint64_t start = r->pos;
    token t = { .kind = T_BYTE };
    while (r->pos - start < n && (t = probe(r, r->pos)).kind == T_BYTE) {
        r->pos++;
    }
    if (as_data && r->pos > start) {
        emit(r, (lsc_event){ .kind = LSC_EV_DATA, .offset = start, .length = r->pos - start });
    }
    if (r->pos - start == n) return true;
    if (t.kind == T_NEED) return need_input(r);
    return fail(r, t.kind == T_LIMIT ? LSC_REASON_LIMIT : t.reason, r->pos, pos);
}

/* Pass on the bytes before the first occurrence of `delim`, found as they
 * come, or every byte to the input's end when `delim` is NULL. */
static bool pass_until(rt *r, const uint8_t *delim, uint32_t length, bool as_data, lsc_pos pos) {
    uint64_t start = r->pos;
    region g = { .up = r->top, .kind = R_RUN, .start = r->pos, .delim = delim, .delim_length = length, .checked = r->pos };
    if (delim != NULL) r->top = &g;
    token t;
    while ((t = probe(r, r->pos)).kind == T_BYTE) {
        r->pos++;
    }
    if (delim != NULL) {
        r->top = g.up;
        count_examined(r, g.start, g.seen);
    }
    if (as_data && r->pos > start) {
        emit(r, (lsc_event){ .kind = LSC_EV_DATA, .offset = start, .length = r->pos - start });
    }
    if (t.kind == T_NEED) return need_input(r);
    if (delim == NULL || t.region == &g) return true;
    return fail(r, t.reason, r->pos, pos);    /* the input ended first */
}

/* A protocol's depth caps how many runs of it may be open at once, the
 * first included, whichever protocol the program started. */
static bool run_protocol(rt *r, const lsc_stmt *s) {
    const lsc_decl *p = s->decl;
    value *args;
    if (!eval_args(r, p, s->args, &args)) return false;
    if (p->depth != NULL) {
        uint64_t open = 0;
        for (const call *c = r->call; c != NULL; c = c->up) open += c->decl == p;
        if (open + 1 > p->depth->folded) return fail(r, LSC_REASON_DEPTH, r->pos, s->pos);
    }
    region g = { .up = r->top, .kind = R_RUN, .start = r->pos, .checked = r->pos };
    if (s->delims != NULL) {
        if (!delimiter(r, s->delims, s->pos, &g.delim, &g.delim_length)) return false;
        r->top = &g;
    }
    call c = { .up = r->call, .decl = p, .args = args };
    r->call = &c;
    bool broke = false;
    bool ok = block(r, p->body, &broke);
    r->call = c.up;
    if (ok && s->delims != NULL) {
        /* For p, the input ended where the delimiter starts: it must be here. */
        token t = probe(r, r->pos);
        if (t.kind == T_NEED) {
            ok = need_input(r);
        } else if (t.kind == T_BYTE) {
            ok = fail(r, LSC_REASON_MISMATCH, r->pos, s->pos);
        } else if (t.region != &g) {
            ok = fail(r, t.reason, r->pos, s->pos);
        }
    }
    if (s->delims != NULL) count_examined(r, g.start, g.seen);   /* the delimiter's bytes too */
    r->top = g.up;
    return ok;
}

static bool statement(rt *r, const lsc_stmt *s, bool *broke) {
    value v;
    switch ((lsc_stmt_kind)s->kind) {
    case LSC_S_LET:
    case LSC_S_SKIP: {
        value *args;
        uint64_t n = FAR;
        if (!eval_args(r, s->decl, s->args, &args)) return false;
        if (s->count != NULL && !eval_u64(r, s->count, &n)) return false;
        if (s->kind == LSC_S_SKIP) {
            uint64_t out = r->out;
            bool ok = parse_unit(r, s->decl, args, n, s->pos, NULL);
            r->out = out;              /* nothing of a dropped unit is kept */
            return ok;
        }
        binding *b = allocate(r, sizeof *b);
        uint64_t start = r->pos;
        if (b == NULL || !parse_unit(r, s->decl, args, n, s->pos, &b->data)) return false;
        b->bytes = r->pos - start;
        r->pinned += b->bytes;
        b->name = s->name;
        b->unit = s->decl;
        b->serial = ++r->serial;
        b->up = r->call->bindings;
        r->call->bindings = b;
        return true;
    }
    case LSC_S_DELIVER: {
        binding *b = find_binding(r, s->name);
        if (b == NULL || b->is_var) return internal(r, "deliver of what isn't a unit");
        b->delivered = true;
        emit(r, (lsc_event){ .kind = LSC_EV_VALUE, .unit = b->unit, .value = b->data, .serial = b->serial });
        return true;
    }
    case LSC_S_DATA: {
        uint64_t n;
        return eval_u64(r, s->expr, &n) && pass(r, n, true, s->pos);
    }
    case LSC_S_DATA_UNTIL:
    case LSC_S_SKIP_UNTIL: {
        const uint8_t *delim;
        uint32_t length;
        return delimiter(r, s->delims, s->pos, &delim, &length) &&
               pass_until(r, delim, length, s->kind == LSC_S_DATA_UNTIL, s->pos);
    }
    case LSC_S_DATA_TO_END:
    case LSC_S_SKIP_TO_END:
        return pass_until(r, NULL, 0, s->kind == LSC_S_DATA_TO_END, s->pos);
    case LSC_S_RUN:
        return run_protocol(r, s);
    case LSC_S_SIGNAL:
        emit(r, (lsc_event){ .kind = LSC_EV_SIGNAL, .signal = s->name });
        return true;
    case LSC_S_ALIGN: {
        uint64_t n;
        if (!eval_u64(r, s->expr, &n)) return false;
        if (n == 0) return fail(r, LSC_REASON_ARITH, r->pos, s->pos);
        uint64_t k = (n - r->pos % n) % n;
        for (uint64_t i = 0; i < k; i++) {
            uint8_t b;
            if (!byte_at(r, r->pos, &b, s->pos)) return false;
            count_examined(r, r->pos, r->pos + 1);
            if (!s->pad_any && b != s->bytes.data[0]) return fail(r, LSC_REASON_MISMATCH, r->pos, s->pos);
            r->pos++;
        }
        return true;
    }
    case LSC_S_CHECK: {
        check_context saved = enter_check(r, s->name, s->name.length == 0, s->pos);
        bool ok = eval(r, s->expr, &v) && (v.u != 0 || fail(r, LSC_REASON_CHECK, r->pos, s->expr->pos));
        leave_check(r, saved);
        return ok;
    }
    case LSC_S_VAR: {
        binding *b = allocate(r, sizeof *b);
        if (b == NULL || !eval(r, s->expr, &b->var)) return false;
        b->name = s->name;
        b->is_var = true;
        b->up = r->call->bindings;
        r->call->bindings = b;
        return true;
    }
    case LSC_S_ASSIGN: {
        binding *b = find_binding(r, s->name);
        if (b == NULL || !b->is_var) return internal(r, "an assignment to what isn't a var");
        return eval(r, s->expr, &b->var);
    }
    case LSC_S_IF:
        if (!eval(r, s->expr, &v)) return false;
        if (v.u != 0) return block(r, s->body, broke);
        return s->orelse == NULL || block(r, s->orelse, broke);
    case LSC_S_LOOP:
        for (;;) {
            bool out = false;
            if (!block(r, s->body, &out)) return false;
            if (out) return true;
        }
    case LSC_S_WHILE:
        for (;;) {
            if (!eval(r, s->expr, &v)) return false;
            if (v.u == 0) return true;
            bool out = false;
            if (!block(r, s->body, &out)) return false;
            if (out) return true;
        }
    case LSC_S_BREAK:
        *broke = true;
        return true;
    case LSC_S_END: {
        token t = probe(r, r->pos);
        if (t.kind == T_NEED) return need_input(r);
        return t.kind != T_BYTE || fail(r, LSC_REASON_MISMATCH, r->pos, s->pos);
    }
    }
    return internal(r, "a statement lsc doesn't know");
}

/* A block: its statements until one breaks, then the end of its bindings. */
static bool block(rt *r, const lsc_stmt *s, bool *broke) {
    binding *mark = r->call->bindings;
    uint64_t out = r->out;
    for (; s != NULL && !*broke; s = s->next) {
        if (!statement(r, s, broke)) return false;
    }
    release(r, mark);
    r->out = out;              /* the output area goes back to where the block began */
    return true;
}

/* --- Running ------------------------------------------------------------------- */

static bool start_unit(rt *r, const lsc_decl *u, value *args) {
    uint8_t *data = NULL;
    if (u->type != NULL) {
        if ((data = allocate(r, size_of(u->type))) == NULL) return false;
        r->out += rounded(size_of(u->type));
        count_memory(r, 0);
    }
    region limit = { .kind = R_LIMIT, .has_end = true, .start = 0, .end = u->expr->folded };
    region all = { .up = &limit, .kind = R_INPUT, .has_end = r->ended, .start = 0, .end = r->available };
    r->top = &all;
    unit_context saved = enter_unit(r, u);
    call c = { .decl = u, .args = args };
    r->call = &c;
    /* All the bytes it's given: a byte after it is one it doesn't allow. */
    r->unit_start = 0;
    bool ok = term(r, u->term, data != NULL ? whole(data) : discard) &&
              (r->pos == r->available || fail(r, LSC_REASON_MISMATCH, r->pos, u->pos)) &&
              (r->ended || need_input(r));
    count_examined(r, 0, r->pos);
    r->unit_start = FAR;
    leave_unit(r, saved);
    r->top = NULL;
    if (!ok) return false;
    emit(r, (lsc_event){ .kind = LSC_EV_VALUE, .unit = u, .value = data, .serial = ++r->serial });
    return true;
}

static bool start_protocol(rt *r, const lsc_decl *p, value *args) {
    call c = { .decl = p, .args = args };
    r->call = &c;
    bool broke = false;
    if (!block(r, p->body, &broke)) return false;
    /* A protocol that reaches its end ends the input. */
    token t = probe(r, r->pos);
    if (t.kind == T_NEED) return need_input(r);
    return t.kind != T_BYTE || fail(r, LSC_REASON_MISMATCH, r->pos, p->pos);
}

/* Start `start` with its arguments, and end with DONE, ERROR or NEED_INPUT. */
static uint8_t run(rt *r, const lsc_decl *start, const lsc_arg *args, uint32_t arg_count) {
    lsc_fault *fault = r->fault;
    if (start->kind != LSC_D_UNIT && start->kind != LSC_D_PROTOCOL) {
        fault->internal = "what's started is neither a unit nor a protocol";
        return 0;
    }
    uint32_t n = 0;
    for (const lsc_param *p = start->params; p != NULL; p = p->next) n++;
    if (n != arg_count) {
        fault->internal = "the arguments don't match the parameters";
        return 0;
    }
    value *values = n == 0 ? NULL : allocate(r, (uint64_t)n * sizeof *values);
    if (n > 0 && values == NULL) {
        return 0;
    }
    uint32_t i = 0;
    for (const lsc_param *p = start->params; p != NULL; p = p->next, i++) {
        if (args[i].type != p->type) {
            fault->internal = "the arguments don't match the parameters";
            return 0;
        }
        switch ((lsc_param_type)p->type) {
        case LSC_TYPE_U64:
        case LSC_TYPE_I64:  values[i] = int_value(p->value_type, args[i].value); break;
        case LSC_TYPE_BOOL: values[i] = bool_value(p->value_type, args[i].value != 0); break;
        case LSC_TYPE_SPAN: values[i] = span_value(p->value_type, args[i].bytes.data, args[i].bytes.length); break;
        }
    }
    bool ok = start->kind == LSC_D_UNIT ? start_unit(r, start, values) : start_protocol(r, start, values);
    if (ok) {
        emit(r, (lsc_event){ .kind = LSC_EV_DONE });
        return LSC_EV_DONE;
    }
    switch ((run_status)r->status) {
    case RUN_ERROR:
        emit(r, (lsc_event){ .kind = LSC_EV_ERROR });
        return LSC_EV_ERROR;
    case RUN_NEED:
        emit(r, (lsc_event){ .kind = LSC_EV_NEED_INPUT });
        return LSC_EV_NEED_INPUT;
    default:
        if (fault->internal == NULL) fault->internal = "a failure with no reason";
        return 0;
    }
}

uint8_t lsc_run(const lsc_program *program, const lsc_decl *start,
                const lsc_arg *args, uint32_t arg_count,
                const uint8_t *input, size_t length, bool ended,
                lsc_memory *memory, const lsc_events *events, lsc_fault *fault, lsc_counts *counts) {
    *fault = (lsc_fault){ 0 };
    rt r = {
        .program = program, .memory = memory, .events = events, .fault = fault,
        .input = input, .available = length, .ended = ended, .base = input, .max_depth = FAR,
        .unit_start = FAR,
    };
    if (counts != NULL) {
        *counts = (lsc_counts){ 0 };
        if (length > 0 && (r.examined = allocate(&r, length)) == NULL) return 0;
    }
    uint8_t kind = run(&r, start, args, arg_count);
    if (counts != NULL) {
        counts->memory = r.memory_peak;
        counts->window = r.window_peak;
        for (size_t i = 0; i < length; i++) {
            if (r.examined[i] > counts->examined) counts->examined = r.examined[i];
        }
    }
    return kind;
}

/* --- Writing events ------------------------------------------------------------ */

typedef struct {
    const lsc_sink *out;
    const uint8_t  *input;
    size_t          length;
} printer;

static void print_text(printer *p, const char *text) {
    size_t n = 0;
    while (text[n] != '\0') n++;
    p->out->write(p->out->context, (const uint8_t *)text, n);
}

static void print_name(printer *p, lsc_bytes name) {
    p->out->write(p->out->context, name.data, name.length);
}

static void print_u64(printer *p, uint64_t v) {
    char text[21];
    int i = 20;
    text[i] = '\0';
    do {
        text[--i] = (char)('0' + v % 10);
        v /= 10;
    } while (v != 0);
    print_text(p, text + i);
}

static void print_hex(printer *p, uint64_t v, uint32_t digits) {
    char text[19] = "0x";
    for (uint32_t i = 0; i < digits; i++) {
        text[2 + i] = "0123456789abcdef"[(v >> (4 * (digits - 1 - i))) & 15];
    }
    text[2 + digits] = '\0';
    print_text(p, text);
}

static void print_indent(printer *p, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) print_text(p, " ");
}

static void print_span(printer *p, const uint8_t *data, uint64_t length) {
    print_text(p, "\"");
    for (uint64_t i = 0; i < length; i++) {
        uint8_t b = data[i];
        char text[5] = { (char)b, '\0' };
        if (b == '"' || b == '\\') {
            text[0] = '\\';
            text[1] = (char)b;
            text[2] = '\0';
        } else if (b == '\r' || b == '\n' || b == '\t') {
            text[0] = '\\';
            text[1] = b == '\r' ? 'r' : b == '\n' ? 'n' : 't';
            text[2] = '\0';
        } else if (b < 0x20 || b > 0x7e) {
            text[0] = '\\';
            text[1] = 'x';
            text[2] = "0123456789abcdef"[b >> 4];
            text[3] = "0123456789abcdef"[b & 15];
            text[4] = '\0';
        }
        print_text(p, text);
    }
    print_text(p, "\"");
    if (data != NULL && data >= p->input && (uint64_t)(data - p->input) + length <= p->length) {
        print_text(p, "@");
        print_u64(p, (uint64_t)(data - p->input));
    }
}

static void print_value(printer *p, const lsc_type *t, const uint8_t *at, uint32_t indent);

static void print_element(printer *p, const lsc_type *t, const uint8_t *at, bool has, uint32_t indent) {
    if (!has) {
        print_text(p, "none");
    } else {
        print_value(p, t, at, indent);
    }
}

static void print_value(printer *p, const lsc_type *t, const uint8_t *at, uint32_t indent) {
    value v = load(t, at);
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_BOOL:
        print_text(p, v.u != 0 ? "true" : "false");
        return;
    case LSC_TY_INT:
        if (t->is_signed && (int64_t)v.u < 0) {
            print_text(p, "-");
            print_u64(p, (uint64_t)0 - v.u);
        } else {
            print_u64(p, v.u);
        }
        return;
    case LSC_TY_FLOAT:
        print_text(p, t->width == 4 ? "f32 " : "f64 ");
        print_hex(p, v.u, t->width * 2);
        return;
    case LSC_TY_SPAN:
        print_span(p, v.data, v.length);
        return;
    case LSC_TY_RECORD:
        print_text(p, "{\n");
        for (const lsc_member *m = t->members; m != NULL; m = m->next) {
            value f = member_value(t, m, at);
            print_indent(p, indent + 2);
            print_name(p, m->name);
            print_text(p, ": ");
            if (m->type->kind == LSC_TY_OPTIONAL) {
                print_element(p, m->type->element, f.data, f.has, indent + 2);
            } else {
                print_value(p, m->type, m->by_pointer ? deref(at + m->offset) : at + m->offset, indent + 2);
            }
            print_text(p, "\n");
        }
        print_indent(p, indent);
        print_text(p, "}");
        return;
    case LSC_TY_VARIANT: {
        uint32_t tag = (uint32_t)read_int(at, 4, false);
        const lsc_member *m = nth_member(t, tag);
        if (m == NULL) {
            print_text(p, "<no tag ");
            print_u64(p, tag);
            print_text(p, ">");
            return;
        }
        print_name(p, m->name);
        if (m->type != NULL) {
            print_text(p, " ");
            print_value(p, m->type, m->by_pointer ? deref(at + m->offset) : at + m->offset, indent);
        }
        return;
    }
    case LSC_TY_LIST: {
        uint64_t count;
        const uint8_t *items = list_items(&v, &count);
        if (count == 0) {
            print_text(p, "[]");
            return;
        }
        print_text(p, "[\n");
        uint32_t size = size_of(t->element);
        for (uint64_t i = 0; i < count; i++) {
            print_indent(p, indent + 2);
            print_value(p, t->element, items + i * size, indent + 2);
            print_text(p, "\n");
        }
        print_indent(p, indent);
        print_text(p, "]");
        return;
    }
    case LSC_TY_OPTIONAL:
        print_element(p, t->element, v.data, v.has, indent);
        return;
    }
}

const char *lsc_reason_name(uint8_t reason) {
    static const char *const names[] = {
        "?", "MISMATCH", "TRUNCATED", "LIMIT", "COUNT", "REGION", "CHECK", "ARITH", "DEPTH", "MEMORY",
    };
    return reason < sizeof names / sizeof names[0] ? names[reason] : "?";
}

void lsc_dump_event(const lsc_event *event, const uint8_t *input, size_t length, const lsc_sink *out) {
    printer p = { out, input, length };
    switch ((lsc_event_kind)event->kind) {
    case LSC_EV_NEED_INPUT:
        print_text(&p, "need-input\n");
        return;
    case LSC_EV_VALUE:
    case LSC_EV_RELEASE:
        print_text(&p, event->kind == LSC_EV_VALUE ? "value #" : "release #");
        print_u64(&p, event->serial);
        print_text(&p, " ");
        print_name(&p, event->unit->name);
        if (event->kind == LSC_EV_VALUE && event->unit->type != NULL) {
            print_text(&p, " ");
            print_value(&p, event->unit->type, event->value, 0);
        }
        print_text(&p, "\n");
        return;
    case LSC_EV_DATA:
        print_text(&p, "data @");
        print_u64(&p, event->offset);
        print_text(&p, "+");
        print_u64(&p, event->length);
        print_text(&p, "\n");
        return;
    case LSC_EV_SIGNAL:
        print_text(&p, "signal ");
        print_name(&p, event->signal);
        print_text(&p, "\n");
        return;
    case LSC_EV_DONE:
        print_text(&p, "done\n");
        return;
    case LSC_EV_ERROR:
        print_text(&p, "error\n");
        return;
    }
}
