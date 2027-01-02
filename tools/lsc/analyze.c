/*
 * analyze.c — the analysis of a format's grammar: ROADMAP 1.3.
 *
 * After lsc_check has resolved every name, this gives every term:
 *   - first: the tokens it can start with, each a byte or the end of the
 *     region it's in;
 *   - nullable: whether it can match nothing, whatever comes next;
 *   - fewest: the fewest bytes it consumes, as the verifier's rule 6 computes
 *     it (docs/vm.md), or LSC_NEVER;
 *   - reads_end: whether it needs the end of its own region known;
 *   - follow: the tokens that can come right after it.
 *
 * Then it checks every decision the engine makes by the next token
 * (docs/language.md, Repetition, choice and determinism): an optional term
 * or a repetition against what follows it, and the alternatives of a `|`
 * or a choice against each other, after the literal bytes they share. It
 * builds each alternation's dispatch, the table the engine decides by. It
 * also refuses repetitions and protocol loops that can go round without
 * consuming a byte; `bytes`, `left` and `end` in a region with no known
 * end; and rules, regions and units that can never match.
 *
 * Rules are taken by the strongly connected components of their
 * references: callees first for first, nullable and fewest, callers first for
 * follow. A component that refers to itself is iterated until nothing
 * changes: first and follow grow from nothing and fewest shrinks from
 * LSC_NEVER, so fewest is the length of the shortest way through a rule.
 *
 * A conflict names the token and both paths to it: the rules each side goes
 * through and the term that starts with it, where the note points.
 */

#include "lsc.h"

/* --- The analyzer ---------------------------------------------------------------- */

#define NONE UINT32_MAX

/* The rules a witness went through, from where it started to the term it
 * found. */
#define PATH_RULES 6

typedef struct {
    lsc_bytes rules[PATH_RULES];
    uint32_t  count;
    bool      more;               /* it went through more than it keeps */
} path;

/* Text for a message, in lsc's memory, cut short past its room. */
typedef struct {
    char    *data;
    uint32_t length, room;
} text;

/* What a rule's term matches, as references to the rule see it: apart from
 * the term, which is recomputed from nothing on each pass. */
typedef struct {
    lsc_tokens first;
    bool       nullable, reads_end;
    uint64_t   fewest;
} summary;

typedef struct {
    lsc_program *program;
    lsc_memory  *memory;
    lsc_error   *error;
    bool         failed;
    uint32_t     n;               /* declarations */

    /* By declaration index. */
    uint32_t    *component;       /* a rule's component, in the order components are made */
    bool        *cyclic;          /* a rule whose component refers to itself */
    summary     *rule;            /* a rule's, as far as it's known */
    lsc_tokens  *follow;          /* a rule's: what can come after it, wherever it's used */
    lsc_stmt   **stream;          /* a unit's first statement that parses it from the stream */
    lsc_decl   **stream_in;       /* that statement's protocol */
    uint32_t    *call_count;      /* references to a rule, `as` included */
    lsc_term  ***calls;
    uint32_t    *callee_count;    /* references a rule makes to rules */
    uint32_t   **callees;
    bool        *on_path;         /* rules a witness is inside */
    bool        *left;            /* rules a witness of what follows has gone out of */

    /* The rules, callees first: component c is order[start[c]] up to
     * order[start[c + 1]]. */
    uint32_t    *order;
    uint32_t    *start;
    uint32_t     components;

    /* Linking. */
    bool         filling;         /* the second walk: fill what the first counted */
    lsc_decl    *owner;
    uint32_t     terms;

    /* The elements of the sequences being walked, back to front. */
    lsc_term   **stack;
    uint32_t     stack_top;

    uint32_t     current;         /* the component whose follows are being iterated */
    bool         changed;
    uint32_t     budget;          /* steps a witness may still take */
} analyzer;

static const char out_of_memory[] = "out of memory: lsc ran out of the memory it was given here";

static bool fail(analyzer *a, lsc_pos pos, uint32_t length, const char *message) {
    if (!a->failed) {
        a->failed = true;
        *a->error = (lsc_error){ .pos = pos, .length = length, .message = message };
    }
    return false;
}

static bool fail_note(analyzer *a, lsc_pos pos, uint32_t length, const char *message,
                      lsc_pos note_pos, uint32_t note_length, const char *note) {
    if (!a->failed) {
        fail(a, pos, length, message);
        if (note_pos.file != LSC_NO_FILE) {
            a->error->note_pos = note_pos;
            a->error->note_length = note_length;
            a->error->note = note;
        }
    }
    return false;
}

static void *allocate(analyzer *a, lsc_pos pos, size_t size) {
    void *p = lsc_allocate(a->memory, size);
    if (p == NULL) {
        fail(a, pos, 0, out_of_memory);
    }
    return p;
}

/* --- Tokens and bounds ------------------------------------------------------------- */

/* Add `from` to `into`: whether that added any. */
static bool unite(lsc_tokens *into, const lsc_tokens *from) {
    bool changed = from->end && !into->end;
    into->end = into->end || from->end;
    for (int i = 0; i < 4; i++) {
        uint64_t added = from->bytes.bits[i] & ~into->bytes.bits[i];
        changed = changed || added != 0;
        into->bytes.bits[i] |= added;
    }
    return changed;
}

static bool same_tokens(const lsc_tokens *x, const lsc_tokens *y) {
    for (int i = 0; i < 4; i++) {
        if (x->bytes.bits[i] != y->bytes.bits[i]) return false;
    }
    return x->end == y->end;
}

/* The first token in both, or NONE. */
static uint32_t common(const lsc_tokens *x, const lsc_tokens *y) {
    for (int i = 0; i < 4; i++) {
        uint64_t both = x->bytes.bits[i] & y->bytes.bits[i];
        if (both != 0) {
            return (uint32_t)i * 64 + (uint32_t)__builtin_ctzll(both);
        }
    }
    return x->end && y->end ? LSC_TOKEN_END : NONE;
}

static lsc_tokens every_byte(void) {
    lsc_tokens t = { 0 };
    for (int i = 0; i < 4; i++) t.bytes.bits[i] = UINT64_MAX;
    return t;
}

static lsc_tokens only_end(void) {
    lsc_tokens t = { 0 };
    t.end = true;
    return t;
}

/* Sums and products of byte counts: LSC_NEVER stays, and the rest stops
 * short of it. */
static uint64_t plus(uint64_t x, uint64_t y) {
    if (x == LSC_NEVER || y == LSC_NEVER) return LSC_NEVER;
    return x > LSC_NEVER - 1 - y ? LSC_NEVER - 1 : x + y;
}

static uint64_t times(uint64_t count, uint64_t each) {
    if (count == 0) return 0;
    if (each == LSC_NEVER) return LSC_NEVER;
    if (each != 0 && count > (LSC_NEVER - 1) / each) return LSC_NEVER - 1;
    return count * each;
}

static uint64_t least(uint64_t x, uint64_t y) {
    return x < y ? x : y;
}

static bool constant(const lsc_expr *e, uint64_t *value) {
    if (e == NULL || !e->is_const) return false;
    *value = e->folded;
    return true;
}

/* A quantifier's bounds: `lo` the least count it allows, 0 if that's only
 * known at run time; `hi` the most, UINT64_MAX when unbounded or only known
 * at run time; `exact` when the count isn't decided by the next token. */
static void bounds(const lsc_quant *q, uint64_t *lo, uint64_t *hi, bool *exact) {
    uint64_t v;
    *exact = false;
    switch ((lsc_quant_kind)q->kind) {
    case LSC_Q_NONE:     *lo = 1; *hi = 1; *exact = true; return;
    case LSC_Q_OPTIONAL: *lo = 0; *hi = 1; return;
    case LSC_Q_STAR:     *lo = 0; *hi = UINT64_MAX; return;
    case LSC_Q_PLUS:     *lo = 1; *hi = UINT64_MAX; return;
    case LSC_Q_RANGE:
        *lo = constant(q->min, &v) ? v : 0;
        *hi = q->max == NULL ? UINT64_MAX : constant(q->max, &v) ? v : UINT64_MAX;
        *exact = constant(q->min, &v) && q->max != NULL && constant(q->max, &v) && *lo == *hi;
        return;
    case LSC_Q_EXACT:
        *lo = constant(q->min, &v) ? v : 0;
        *hi = constant(q->min, &v) ? v : UINT64_MAX;
        *exact = true;
        return;
    }
}

/* A list's: sep(t, s) with no count is t (s t)*. */
static void sep_bounds(const lsc_quant *q, uint64_t *lo, uint64_t *hi, bool *exact) {
    if (q->kind == LSC_Q_NONE) {
        *lo = 1;
        *hi = UINT64_MAX;
        *exact = false;
        return;
    }
    bounds(q, lo, hi, exact);
}

static lsc_byteset digit_set(uint8_t digits) {
    lsc_byteset s = { 0 };
    unsigned top = digits == LSC_DIGITS_OCT ? '7' : '9';
    for (unsigned b = '0'; b <= top; b++) lsc_byteset_add(&s, b);
    if (digits == LSC_DIGITS_HEX) {
        for (unsigned b = 0; b < 6; b++) {
            lsc_byteset_add(&s, 'a' + b);
            lsc_byteset_add(&s, 'A' + b);
        }
    }
    return s;
}

static unsigned other_case(unsigned b) {
    if (b >= 'a' && b <= 'z') return b - 32;
    if (b >= 'A' && b <= 'Z') return b + 32;
    return b;
}

static bool is_rule(const lsc_term *t) {
    return t->kind == LSC_T_REF && t->decl != NULL && t->decl->kind == LSC_D_RULE;
}

/* --- Walking expressions ------------------------------------------------------------- */

typedef void (*term_fn)(analyzer *a, lsc_term *t);

/* Calls fn on every term an `as` in `e` parses with. */
static void as_terms(analyzer *a, lsc_expr *e, term_fn fn) {
    if (e == NULL || a->failed) return;
    as_terms(a, e->a, fn);
    as_terms(a, e->b, fn);
    as_terms(a, e->c, fn);
    for (lsc_expr_list *l = e->args; l != NULL; l = l->next) {
        as_terms(a, l->expr, fn);
        as_terms(a, l->where, fn);
    }
    if (e->kind == LSC_E_AS && e->term != NULL) {
        fn(a, e->term);
    }
}

static void list_as_terms(analyzer *a, lsc_expr_list *l, term_fn fn) {
    for (; l != NULL; l = l->next) {
        as_terms(a, l->expr, fn);
        as_terms(a, l->where, fn);
    }
}

/* Calls fn on every `as` term in the expressions `t` holds itself: not in
 * the terms inside it. */
static void term_as_terms(analyzer *a, lsc_term *t, term_fn fn) {
    as_terms(a, t->expr, fn);
    as_terms(a, t->count, fn);
    as_terms(a, t->min, fn);
    as_terms(a, t->max, fn);
    as_terms(a, t->quant.min, fn);
    as_terms(a, t->quant.max, fn);
    list_as_terms(a, t->args, fn);
    list_as_terms(a, t->delims, fn);
    for (lsc_item *i = t->kind == LSC_T_RECORD ? t->items : NULL; i != NULL; i = i->next) {
        as_terms(a, i->expr, fn);
    }
    for (lsc_arm *m = t->kind == LSC_T_MATCH ? t->arms : NULL; m != NULL; m = m->next) {
        list_as_terms(a, m->keys, fn);
    }
}

/* Where `left` is used in `e`, outside the terms its `as` parse with. */
static lsc_expr *left_in(lsc_expr *e) {
    if (e == NULL) return NULL;
    if (e->kind == LSC_E_LEFT) return e;
    lsc_expr *found = left_in(e->a);
    if (found == NULL && e->kind != LSC_E_AS) {
        found = left_in(e->b);
        if (found == NULL) found = left_in(e->c);
    }
    for (lsc_expr_list *l = e->args; l != NULL && found == NULL; l = l->next) {
        found = left_in(l->expr);
        if (found == NULL) found = left_in(l->where);
    }
    return found;
}

static lsc_expr *left_in_list(lsc_expr_list *l) {
    lsc_expr *found = NULL;
    for (; l != NULL && found == NULL; l = l->next) {
        found = left_in(l->expr);
        if (found == NULL) found = left_in(l->where);
    }
    return found;
}

/* Where `left` is used in the expressions `t` holds itself, which all read
 * the region `t` is in. */
static lsc_expr *term_left(lsc_term *t) {
    lsc_expr *found = left_in(t->expr);
    if (found == NULL) found = left_in(t->count);
    if (found == NULL) found = left_in(t->quant.min);
    if (found == NULL) found = left_in(t->quant.max);
    if (found == NULL) found = left_in_list(t->args);
    if (found == NULL) found = left_in_list(t->delims);
    for (lsc_item *i = t->kind == LSC_T_RECORD ? t->items : NULL; i != NULL && found == NULL; i = i->next) {
        found = left_in(i->expr);
    }
    return found;
}

/* --- Linking ----------------------------------------------------------------------- */

static void link_term(analyzer *a, lsc_term *t, lsc_term *parent);

static void link_as(analyzer *a, lsc_term *t) {
    link_term(a, t, NULL);
}

/* Every term's parent and owner, and the references between rules: counted
 * on the first walk, filled in on the second. */
static void link_term(analyzer *a, lsc_term *t, lsc_term *parent) {
    if (a->failed) return;
    if (!a->filling) {
        t->parent = parent;
        t->owner = a->owner;
        a->terms++;
    }
    if (is_rule(t)) {
        uint32_t callee = t->decl->index;
        if (!a->filling) {
            a->call_count[callee]++;
            if (a->owner->kind == LSC_D_RULE) a->callee_count[a->owner->index]++;
        } else {
            a->calls[callee][a->call_count[callee]++] = t;
            if (a->owner->kind == LSC_D_RULE) {
                uint32_t o = a->owner->index;
                a->callees[o][a->callee_count[o]++] = callee;
            }
        }
    }
    term_as_terms(a, t, link_as);
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_SEQ:
    case LSC_T_ALT:
        for (lsc_term *e = t->terms; e != NULL; e = e->next) link_term(a, e, t);
        break;
    case LSC_T_RECORD:
        for (lsc_item *i = t->items; i != NULL; i = i->next) {
            if (i->term != NULL) link_term(a, i->term, t);
        }
        break;
    case LSC_T_CHOICE:
    case LSC_T_MATCH:
        for (lsc_arm *m = t->arms; m != NULL; m = m->next) link_term(a, m->term, t);
        break;
    case LSC_T_SEP:
        link_term(a, t->body, t);
        link_term(a, t->sep, t);
        break;
    case LSC_T_REPEAT:
    case LSC_T_IF:
    case LSC_T_SIZED:
    case LSC_T_IN:
    case LSC_T_SPAN:
    case LSC_T_SKIP:
        link_term(a, t->body, t);
        break;
    default:
        break;
    }
}

static bool has_term(const lsc_decl *d) {
    return (d->kind == LSC_D_RULE || d->kind == LSC_D_UNIT) && d->pos.file != LSC_NO_FILE && d->term != NULL;
}

/* The units protocols parse from the stream, not inside in[...]. */
static void find_streams(analyzer *a, lsc_decl *protocol, lsc_stmt *s) {
    for (; s != NULL; s = s->next) {
        if ((s->kind == LSC_S_LET && s->count == NULL) || s->kind == LSC_S_SKIP) {
            if (s->decl != NULL && s->decl->kind == LSC_D_UNIT && a->stream[s->decl->index] == NULL) {
                a->stream[s->decl->index] = s;
                a->stream_in[s->decl->index] = protocol;
            }
        }
        find_streams(a, protocol, s->body);
        find_streams(a, protocol, s->orelse);
    }
}

static bool link_all(analyzer *a) {
    lsc_pos none = { LSC_NO_FILE, 0 };
    size_t n = a->n;
    if ((a->component = allocate(a, none, n * sizeof *a->component)) == NULL ||
        (a->cyclic = allocate(a, none, n * sizeof *a->cyclic)) == NULL ||
        (a->rule = allocate(a, none, n * sizeof *a->rule)) == NULL ||
        (a->follow = allocate(a, none, n * sizeof *a->follow)) == NULL ||
        (a->stream = allocate(a, none, n * sizeof *a->stream)) == NULL ||
        (a->stream_in = allocate(a, none, n * sizeof *a->stream_in)) == NULL ||
        (a->call_count = allocate(a, none, n * sizeof *a->call_count)) == NULL ||
        (a->calls = allocate(a, none, n * sizeof *a->calls)) == NULL ||
        (a->callee_count = allocate(a, none, n * sizeof *a->callee_count)) == NULL ||
        (a->callees = allocate(a, none, n * sizeof *a->callees)) == NULL ||
        (a->on_path = allocate(a, none, n * sizeof *a->on_path)) == NULL ||
        (a->left = allocate(a, none, n * sizeof *a->left)) == NULL) {
        return false;
    }
    for (int pass = 0; pass < 2; pass++) {
        a->filling = pass == 1;
        for (uint32_t i = 0; i < a->n; i++) {
            lsc_decl *d = a->program->decls[i];
            if (has_term(d)) {
                a->owner = d;
                link_term(a, d->term, NULL);
            }
        }
        if (a->failed) return false;
        if (pass == 0) {
            for (uint32_t i = 0; i < a->n; i++) {
                if (a->call_count[i] > 0 &&
                    (a->calls[i] = allocate(a, none, a->call_count[i] * sizeof **a->calls)) == NULL) {
                    return false;
                }
                if (a->callee_count[i] > 0 &&
                    (a->callees[i] = allocate(a, none, a->callee_count[i] * sizeof **a->callees)) == NULL) {
                    return false;
                }
                a->call_count[i] = a->callee_count[i] = 0;
            }
        }
    }
    if ((a->stack = allocate(a, none, ((size_t)a->terms + 1) * sizeof *a->stack)) == NULL) {
        return false;
    }
    for (uint32_t i = 0; i < a->n; i++) {
        lsc_decl *d = a->program->decls[i];
        if (d->kind == LSC_D_PROTOCOL && d->pos.file != LSC_NO_FILE) {
            find_streams(a, d, d->body);
        }
    }
    return true;
}

/* --- The order of the rules ------------------------------------------------------------ */

/* Tarjan's algorithm over the rules' references, without recursion: the
 * components come out callees first. */
static bool order_rules(analyzer *a) {
    lsc_pos none = { LSC_NO_FILE, 0 };
    size_t n = a->n;
    uint32_t *index, *low, *stack, *frame_node, *frame_edge;
    bool *on_stack;
    if ((index = allocate(a, none, n * sizeof *index)) == NULL ||
        (low = allocate(a, none, n * sizeof *low)) == NULL ||
        (stack = allocate(a, none, n * sizeof *stack)) == NULL ||
        (frame_node = allocate(a, none, n * sizeof *frame_node)) == NULL ||
        (frame_edge = allocate(a, none, n * sizeof *frame_edge)) == NULL ||
        (on_stack = allocate(a, none, n * sizeof *on_stack)) == NULL ||
        (a->order = allocate(a, none, n * sizeof *a->order)) == NULL ||
        (a->start = allocate(a, none, (n + 1) * sizeof *a->start)) == NULL) {
        return false;
    }
    for (uint32_t i = 0; i < n; i++) {
        index[i] = NONE;
        a->component[i] = NONE;
    }
    uint32_t next_index = 0, top = 0, frames = 0, placed = 0;
    for (uint32_t root = 0; root < n; root++) {
        lsc_decl *d = a->program->decls[root];
        if (d->kind != LSC_D_RULE || !has_term(d) || index[root] != NONE) continue;
        index[root] = low[root] = next_index++;
        stack[top++] = root;
        on_stack[root] = true;
        frame_node[frames] = root;
        frame_edge[frames++] = 0;
        while (frames > 0) {
            uint32_t v = frame_node[frames - 1];
            if (frame_edge[frames - 1] < a->callee_count[v]) {
                uint32_t w = a->callees[v][frame_edge[frames - 1]++];
                if (index[w] == NONE) {
                    index[w] = low[w] = next_index++;
                    stack[top++] = w;
                    on_stack[w] = true;
                    frame_node[frames] = w;
                    frame_edge[frames++] = 0;
                } else if (on_stack[w] && index[w] < low[v]) {
                    low[v] = index[w];
                }
                continue;
            }
            if (low[v] == index[v]) {
                a->start[a->components] = placed;
                uint32_t w, size = 0;
                bool self = false;
                do {
                    w = stack[--top];
                    on_stack[w] = false;
                    a->component[w] = a->components;
                    a->order[placed++] = w;
                    size++;
                } while (w != v);
                for (uint32_t e = 0; e < a->callee_count[v] && !self; e++) {
                    self = a->callees[v][e] == v;
                }
                for (uint32_t k = a->start[a->components]; k < placed; k++) {
                    a->cyclic[a->order[k]] = size > 1 || self;
                }
                a->components++;
            }
            frames--;
            if (frames > 0) {
                uint32_t u = frame_node[frames - 1];
                if (low[v] < low[u]) low[u] = low[v];
            }
        }
    }
    a->start[a->components] = placed;
    return true;
}

/* --- First, nullable and min ------------------------------------------------------------- */

static void compute(analyzer *a, lsc_term *t);

/* Adds an element of a sequence to what's known of the sequence so far. */
static void sequence_add(lsc_term *s, const lsc_term *e, bool *open) {
    if (*open) unite(&s->first, &e->first);
    *open = *open && e->nullable;
    s->fewest = plus(s->fewest, e->fewest);
    s->reads_end = s->reads_end || e->reads_end;
}

static void alternative_add(lsc_term *s, const lsc_term *e) {
    unite(&s->first, &e->first);
    s->nullable = s->nullable || e->nullable;
    s->fewest = least(s->fewest, e->fewest);
    s->reads_end = s->reads_end || e->reads_end;
}

static void compute(analyzer *a, lsc_term *t) {
    if (a->failed) return;
    term_as_terms(a, t, compute);
    t->first = (lsc_tokens){ 0 };
    t->nullable = false;
    t->fewest = 0;
    t->reads_end = term_left(t) != NULL;
    uint64_t lo, hi, v;
    bool exact, open = true;

    switch ((lsc_term_kind)t->kind) {
    case LSC_T_STRING:
        if (t->bytes.length > 0) {
            lsc_byteset_add(&t->first.bytes, t->bytes.data[0]);
            if (t->icase) lsc_byteset_add(&t->first.bytes, other_case(t->bytes.data[0]));
        }
        t->nullable = t->bytes.length == 0;
        t->fewest = t->bytes.length;
        break;
    case LSC_T_CLASS:
        t->first.bytes = t->class;
        t->fewest = 1;
        break;
    case LSC_T_REF:
        if (t->decl == NULL) break;
        if (t->decl->kind == LSC_D_CLASS) {
            t->first.bytes = t->decl->set;
            t->fewest = 1;
        } else if (t->decl->term != NULL) {
            const summary *r = &a->rule[t->decl->index];
            t->first = r->first;
            t->nullable = r->nullable;
            t->fewest = r->fewest;
            t->reads_end = t->reads_end || r->reads_end;
        }
        break;
    case LSC_T_NUMBER:
        t->first = every_byte();
        t->fewest = t->number.width;
        break;
    case LSC_T_DIGITS:
        bounds(&t->quant, &lo, &hi, &exact);
        if (hi > 0) t->first.bytes = digit_set(t->digits);
        t->nullable = lo == 0;
        t->fewest = lo;
        break;
    case LSC_T_BYTES:
        t->first = every_byte();
        if (t->count != NULL) {
            t->fewest = constant(t->count, &v) ? v : 0;
            t->nullable = t->fewest == 0;
        } else if (t->delims != NULL) {
            t->nullable = true;
        } else {
            t->first.end = true;    /* the rest of the region: empty only at its end */
            t->reads_end = true;
        }
        break;
    case LSC_T_SEQ:
        t->nullable = true;
        for (lsc_term *e = t->terms; e != NULL; e = e->next) {
            compute(a, e);
            sequence_add(t, e, &open);
        }
        t->nullable = open;
        break;
    case LSC_T_RECORD:
        for (lsc_item *i = t->items; i != NULL; i = i->next) {
            if (i->term != NULL) {
                compute(a, i->term);
                sequence_add(t, i->term, &open);
            }
        }
        t->nullable = open;
        break;
    case LSC_T_ALT:
        t->fewest = LSC_NEVER;
        for (lsc_term *e = t->terms; e != NULL; e = e->next) {
            compute(a, e);
            alternative_add(t, e);
        }
        break;
    case LSC_T_CHOICE:
    case LSC_T_MATCH:
        t->fewest = LSC_NEVER;
        for (lsc_arm *m = t->arms; m != NULL; m = m->next) {
            compute(a, m->term);
            alternative_add(t, m->term);
        }
        break;
    case LSC_T_REPEAT:
        compute(a, t->body);
        bounds(&t->quant, &lo, &hi, &exact);
        if (hi > 0) t->first = t->body->first;
        t->nullable = lo == 0 || t->body->nullable;
        t->fewest = times(lo, t->body->fewest);
        t->reads_end = t->reads_end || t->body->reads_end;
        break;
    case LSC_T_SEP:
        compute(a, t->body);
        compute(a, t->sep);
        sep_bounds(&t->quant, &lo, &hi, &exact);
        if (hi > 0) {
            t->first = t->body->first;
            if (t->body->nullable && hi > 1) unite(&t->first, &t->sep->first);
        }
        t->nullable = lo == 0 || (t->body->nullable && (lo == 1 || t->sep->nullable));
        t->fewest = lo == 0 ? 0 : plus(times(lo, t->body->fewest), times(lo - 1, t->sep->fewest));
        t->reads_end = t->reads_end || t->body->reads_end || t->sep->reads_end;
        break;
    case LSC_T_IF:
        compute(a, t->body);
        t->first = t->body->first;
        t->nullable = true;
        t->reads_end = t->reads_end || t->body->reads_end;
        break;
    case LSC_T_SIZED: {
        compute(a, t->body);
        t->first = every_byte();
        uint64_t inside = t->body->fewest;
        if (constant(t->min, &v) && inside != LSC_NEVER && v > inside) inside = v;
        if (constant(t->max, &v) && inside != LSC_NEVER && inside > v) inside = LSC_NEVER;
        t->fewest = plus(t->number.width, inside);
        break;
    }
    case LSC_T_IN:
        compute(a, t->body);
        t->first.bytes = t->body->first.bytes;
        if (t->count != NULL && constant(t->count, &v)) {
            t->fewest = t->body->fewest == LSC_NEVER || t->body->fewest > v ? LSC_NEVER : v;
            t->nullable = v == 0;
        } else {
            t->fewest = t->body->fewest;
            t->nullable = t->body->nullable || t->body->first.end;
        }
        break;
    case LSC_T_SPAN:
    case LSC_T_SKIP:
        compute(a, t->body);
        t->first = t->body->first;
        t->nullable = t->body->nullable;
        t->fewest = t->body->fewest;
        t->reads_end = t->reads_end || t->body->reads_end;
        break;
    case LSC_T_PAD:
        if (t->pad_any) t->first = every_byte();
        else if (t->bytes.length > 0) lsc_byteset_add(&t->first.bytes, t->bytes.data[0]);
        t->nullable = true;
        break;
    case LSC_T_END:
        t->first.end = true;
        t->reads_end = true;
        break;
    case LSC_T_EMPTY:
        t->nullable = true;
        break;
    }
}

static summary summary_of(const lsc_term *t) {
    return (summary){ t->first, t->nullable, t->reads_end, t->fewest };
}

static bool same_summary(const summary *x, const summary *y) {
    return same_tokens(&x->first, &y->first) && x->nullable == y->nullable &&
           x->reads_end == y->reads_end && x->fewest == y->fewest;
}

static void compute_all(analyzer *a) {
    for (uint32_t c = 0; c < a->components && !a->failed; c++) {
        uint32_t from = a->start[c], to = a->start[c + 1];
        bool cyclic = a->cyclic[a->order[from]];
        for (uint32_t k = from; k < to; k++) {
            a->rule[a->order[k]] = (summary){ .fewest = LSC_NEVER };
        }
        bool changed;
        do {
            changed = false;
            for (uint32_t k = from; k < to && !a->failed; k++) {
                uint32_t r = a->order[k];
                compute(a, a->program->decls[r]->term);
                summary now = summary_of(a->program->decls[r]->term);
                changed = changed || !same_summary(&a->rule[r], &now);
                a->rule[r] = now;
            }
        } while (changed && cyclic && !a->failed);
    }
    for (uint32_t i = 0; i < a->n && !a->failed; i++) {
        lsc_decl *d = a->program->decls[i];
        if (d->kind == LSC_D_UNIT && has_term(d)) {
            compute(a, d->term);
        }
    }
}

/* --- Follow -------------------------------------------------------------------------- */

static void follow_walk(analyzer *a, lsc_term *t, const lsc_tokens *follow);

static void follow_as(analyzer *a, lsc_term *t) {
    lsc_tokens end = only_end();
    follow_walk(a, t, &end);
}

/* The elements on the stack from `base` up, back to front: each is
 * followed by what can start the ones after it. */
static void follow_sequence(analyzer *a, uint32_t base, const lsc_tokens *follow) {
    lsc_tokens after = *follow;
    for (uint32_t k = a->stack_top; k-- > base;) {
        lsc_term *e = a->stack[k];
        follow_walk(a, e, &after);
        lsc_tokens before = e->first;
        if (e->nullable) unite(&before, &after);
        after = before;
    }
    a->stack_top = base;
}

static void follow_walk(analyzer *a, lsc_term *t, const lsc_tokens *follow) {
    if (a->failed) return;
    t->follow = *follow;
    term_as_terms(a, t, follow_as);
    uint64_t lo, hi;
    bool exact;
    lsc_tokens end = only_end();
    uint32_t base = a->stack_top;

    switch ((lsc_term_kind)t->kind) {
    case LSC_T_SEQ:
        for (lsc_term *e = t->terms; e != NULL; e = e->next) a->stack[a->stack_top++] = e;
        follow_sequence(a, base, follow);
        break;
    case LSC_T_RECORD:
        for (lsc_item *i = t->items; i != NULL; i = i->next) {
            if (i->term != NULL) a->stack[a->stack_top++] = i->term;
        }
        follow_sequence(a, base, follow);
        break;
    case LSC_T_ALT:
        for (lsc_term *e = t->terms; e != NULL; e = e->next) follow_walk(a, e, follow);
        break;
    case LSC_T_CHOICE:
    case LSC_T_MATCH:
        for (lsc_arm *m = t->arms; m != NULL; m = m->next) follow_walk(a, m->term, follow);
        break;
    case LSC_T_REPEAT: {
        bounds(&t->quant, &lo, &hi, &exact);
        lsc_tokens inside = *follow;
        if (hi > 1) unite(&inside, &t->body->first);
        follow_walk(a, t->body, &inside);
        break;
    }
    case LSC_T_SEP: {
        sep_bounds(&t->quant, &lo, &hi, &exact);
        lsc_tokens element = *follow;
        if (hi > 1) {
            lsc_tokens again = t->sep->first;
            if (t->sep->nullable) unite(&again, &t->body->first);
            unite(&element, &again);
        }
        follow_walk(a, t->body, &element);
        lsc_tokens separator = t->body->first;
        if (t->body->nullable) unite(&separator, &element);
        follow_walk(a, t->sep, &separator);
        break;
    }
    case LSC_T_IF:
    case LSC_T_SPAN:
    case LSC_T_SKIP:
        follow_walk(a, t->body, follow);
        break;
    case LSC_T_SIZED:
    case LSC_T_IN:
        follow_walk(a, t->body, &end);
        break;
    case LSC_T_REF:
        if (is_rule(t) && unite(&a->follow[t->decl->index], follow) &&
            a->component[t->decl->index] == a->current) {
            a->changed = true;
        }
        break;
    default:
        break;
    }
}

static void follow_all(analyzer *a) {
    a->current = NONE;
    for (uint32_t i = 0; i < a->n && !a->failed; i++) {
        lsc_decl *d = a->program->decls[i];
        if (d->kind == LSC_D_UNIT && has_term(d)) {
            lsc_tokens follow = a->stream[i] != NULL ? every_byte() : (lsc_tokens){ 0 };
            follow.end = true;
            follow_walk(a, d->term, &follow);
        }
    }
    for (uint32_t c = a->components; c-- > 0 && !a->failed;) {
        a->current = c;
        do {
            a->changed = false;
            for (uint32_t k = a->start[c]; k < a->start[c + 1] && !a->failed; k++) {
                lsc_decl *d = a->program->decls[a->order[k]];
                follow_walk(a, d->term, &a->follow[d->index]);
            }
        } while (a->changed && !a->failed);
    }
}

/* --- Messages -------------------------------------------------------------------------- */

static bool text_start(analyzer *a, text *t, lsc_pos pos) {
    t->room = 1024;
    t->length = 0;
    t->data = allocate(a, pos, t->room);
    return t->data != NULL;
}

static void put_char(text *t, char c) {
    if (t->length + 1 < t->room) t->data[t->length++] = c;
    t->data[t->length] = '\0';
}

static void put(text *t, const char *s) {
    for (; *s != '\0'; s++) put_char(t, *s);
}

static void put_name(text *t, lsc_bytes name) {
    for (uint32_t i = 0; i < name.length; i++) put_char(t, (char)name.data[i]);
}

static void put_number(text *t, uint64_t v) {
    char digits[20];
    int k = 0;
    do {
        digits[k++] = (char)('0' + v % 10);
        v /= 10;
    } while (v != 0);
    while (k > 0) put_char(t, digits[--k]);
}

static void put_hex(text *t, unsigned b) {
    static const char hex[] = "0123456789abcdef";
    put_char(t, hex[(b >> 4) & 15]);
    put_char(t, hex[b & 15]);
}

/* A token, as a message names it: 'a', 0x0d, or the end of the region. */
static void put_token(text *t, uint32_t token) {
    if (token == LSC_TOKEN_END) {
        put(t, "the end of the region");
    } else if (token >= 0x20 && token <= 0x7e) {
        put_char(t, '\'');
        if (token == '\'' || token == '\\') put_char(t, '\\');
        put_char(t, (char)token);
        put_char(t, '\'');
    } else {
        put(t, "0x");
        put_hex(t, token);
    }
}

/* A byte inside a string or a class, escaped as LSS writes it. */
static void put_escaped(text *t, unsigned b, const char *special) {
    bool plain = b >= 0x20 && b <= 0x7e && b != '\\';
    for (const char *s = special; *s != '\0' && plain; s++) plain = (unsigned char)*s != b;
    if (plain) {
        put_char(t, (char)b);
    } else if (b == '\t' || b == '\n' || b == '\r' || b == 0) {
        put_char(t, '\\');
        put_char(t, b == '\t' ? 't' : b == '\n' ? 'n' : b == '\r' ? 'r' : '0');
    } else if (b == '\\' || (b >= 0x20 && b <= 0x7e)) {
        put_char(t, '\\');
        put_char(t, (char)b);
    } else {
        put(t, "\\x");
        put_hex(t, b);
    }
}

static void put_string(text *t, const uint8_t *bytes, uint32_t length, bool icase) {
    if (icase) put_char(t, 'i');
    put_char(t, '"');
    for (uint32_t i = 0; i < length && i < 24; i++) put_escaped(t, bytes[i], "\"");
    if (length > 24) put(t, "...");
    put_char(t, '"');
}

static void put_set(text *t, const lsc_byteset *set) {
    unsigned count = 0;
    for (unsigned b = 0; b < 256; b++) count += lsc_byteset_has(set, b);
    if (count == 256) {
        put(t, "any");
        return;
    }
    bool negate = count > 128;
    put_char(t, '[');
    if (negate) put_char(t, '^');
    for (unsigned b = 0; b < 256;) {
        if (lsc_byteset_has(set, b) == negate) {
            b++;
            continue;
        }
        unsigned end = b;
        while (end + 1 < 256 && lsc_byteset_has(set, end + 1) != negate) end++;
        put_escaped(t, b, "]^-");
        if (end > b + 1) put_char(t, '-');
        if (end > b) put_escaped(t, end, "]^-");
        b = end + 1;
    }
    put_char(t, ']');
}

static void put_number_type(text *t, lsc_number n) {
    put_char(t, n.format == LSC_NUMBER_SIGNED ? 'i' : n.format == LSC_NUMBER_FLOAT ? 'f' : 'u');
    put_number(t, (uint64_t)n.width * 8);
    put(t, n.order == LSC_ORDER_BIG ? "be" : n.order == LSC_ORDER_LITTLE ? "le" :
           n.order == LSC_ORDER_RUNTIME ? "(o)" : "");
}

/* The term a witness ends at, as the source writes it, or near enough. */
static void put_term(text *t, const lsc_term *term) {
    switch ((lsc_term_kind)term->kind) {
    case LSC_T_STRING: put_string(t, term->bytes.data, term->bytes.length, term->icase); break;
    case LSC_T_CLASS:  put_set(t, &term->class); break;
    case LSC_T_REF:    put_name(t, term->name); break;
    case LSC_T_NUMBER: put_number_type(t, term->number); break;
    case LSC_T_DIGITS:
        put(t, term->digits == LSC_DIGITS_DEC ? "dec" : term->digits == LSC_DIGITS_HEX ? "hex" : "oct");
        break;
    case LSC_T_BYTES:
        put(t, term->count != NULL ? "bytes[...]" : term->delims != NULL ? "bytes until(...)" : "bytes");
        break;
    case LSC_T_PAD:    put(t, "pad(...)"); break;
    case LSC_T_END:    put(t, "end"); break;
    case LSC_T_SIZED:
        put(t, "sized<");
        put_number_type(t, term->number);
        put_char(t, '>');
        break;
    default:           put(t, "this"); break;
    }
}

static void put_path(text *t, const path *p, const lsc_term *leaf) {
    for (uint32_t i = 0; i < p->count; i++) {
        put_name(t, p->rules[i]);
        put(t, " > ");
    }
    if (p->more) put(t, "... > ");
    put_term(t, leaf);
}

/* --- Witnesses ------------------------------------------------------------------------- */

static void path_push(path *p, lsc_bytes rule) {
    if (p->count < PATH_RULES) {
        p->rules[p->count++] = rule;
    } else {
        p->more = true;
    }
}

/* The term through which `t` can start with `token`, with the rules on the
 * way added to `p`: NULL if `t` can't, or if every way loops or takes more
 * steps than the budget has left. */
static lsc_term *witness_first(analyzer *a, lsc_term *t, uint32_t token, path *p) {
    if (a->budget == 0 || !lsc_tokens_has(&t->first, token)) return NULL;
    a->budget--;
    lsc_term *found = NULL;
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_REF:
        if (is_rule(t)) {
            uint32_t r = t->decl->index;
            if (a->on_path[r]) return NULL;
            a->on_path[r] = true;
            path saved = *p;
            path_push(p, t->name);
            found = witness_first(a, t->decl->term, token, p);
            a->on_path[r] = false;
            if (found == NULL) *p = saved;
            return found;
        }
        return t;
    case LSC_T_SEQ:
        for (lsc_term *e = t->terms; e != NULL && found == NULL; e = e->next) {
            found = witness_first(a, e, token, p);
            if (!e->nullable) break;
        }
        return found;
    case LSC_T_RECORD:
        for (lsc_item *i = t->items; i != NULL && found == NULL; i = i->next) {
            if (i->term == NULL) continue;
            found = witness_first(a, i->term, token, p);
            if (!i->term->nullable) break;
        }
        return found;
    case LSC_T_ALT:
        for (lsc_term *e = t->terms; e != NULL && found == NULL; e = e->next) {
            found = witness_first(a, e, token, p);
        }
        return found;
    case LSC_T_CHOICE:
    case LSC_T_MATCH:
        for (lsc_arm *m = t->arms; m != NULL && found == NULL; m = m->next) {
            found = witness_first(a, m->term, token, p);
        }
        return found;
    case LSC_T_SEP:
        found = witness_first(a, t->body, token, p);
        if (found == NULL && t->body->nullable) found = witness_first(a, t->sep, token, p);
        return found;
    case LSC_T_REPEAT:
    case LSC_T_IF:
    case LSC_T_IN:
    case LSC_T_SPAN:
    case LSC_T_SKIP:
        return witness_first(a, t->body, token, p);
    default:
        return t;
    }
}

/* Where what comes after `t` can start with `token`, as a clause of a
 * message ("and what follows through ..."), and the note for it. It goes
 * out through the terms around `t` to the one after it, and at the top of
 * a rule, to a place the rule is used. */
static void follow_clause(analyzer *a, lsc_term *t, uint32_t token, text *m, lsc_pos *note_pos,
                          const char **note) {
    for (uint32_t i = 0; i < a->n; i++) a->left[i] = false;
    *note_pos = (lsc_pos){ LSC_NO_FILE, 0 };
    lsc_term *cur = t;
    uint64_t lo, hi;
    bool exact;
    while (a->budget > 0) {
        a->budget--;
        lsc_term *p = cur->parent, *next = NULL;
        if (p == NULL) {
            lsc_decl *d = cur->owner;
            if (d != NULL && d->term == cur && d->kind == LSC_D_RULE) {
                lsc_term *use = NULL;
                a->left[d->index] = true;
                for (uint32_t k = 0; k < a->call_count[d->index]; k++) {
                    lsc_term *r = a->calls[d->index][k];
                    if (lsc_tokens_has(&r->follow, token) && (use == NULL || !a->left[r->owner->index])) {
                        use = r;
                        if (!a->left[r->owner->index]) break;
                    }
                }
                if (use == NULL) break;
                cur = use;
                continue;
            }
            if (d != NULL && d->term == cur && d->kind == LSC_D_UNIT) {
                if (token == LSC_TOKEN_END || a->stream[d->index] == NULL) {
                    put(m, "and the end of unit ");
                    put_name(m, d->name);
                    return;
                }
                put(m, "and what protocol ");
                put_name(m, a->stream_in[d->index]->name);
                put(m, " parses after unit ");
                put_name(m, d->name);
                put(m, ", which can start with any byte: a unit read from the stream must end without looking past its last byte");
                *note_pos = a->stream[d->index]->pos;
                *note = "the protocol parses it from the stream here";
                return;
            }
            put(m, "and the end of the span `as` parses");
            *note_pos = cur->pos;
            *note = "the span is parsed with this";
            return;
        }
        switch ((lsc_term_kind)p->kind) {
        case LSC_T_SEQ:
            for (lsc_term *s = cur->next; s != NULL && next == NULL; s = s->next) {
                if (lsc_tokens_has(&s->first, token)) next = s;
                else if (!s->nullable) break;
            }
            break;
        case LSC_T_RECORD: {
            lsc_item *i = p->items;
            while (i != NULL && i->term != cur) i = i->next;
            for (i = i != NULL ? i->next : NULL; i != NULL && next == NULL; i = i->next) {
                if (i->term == NULL) continue;
                if (lsc_tokens_has(&i->term->first, token)) next = i->term;
                else if (!i->term->nullable) break;
            }
            break;
        }
        case LSC_T_REPEAT:
            bounds(&p->quant, &lo, &hi, &exact);
            if (hi > 1 && lsc_tokens_has(&p->body->first, token)) next = p->body;
            break;
        case LSC_T_SEP:
            if (cur == p->body && lsc_tokens_has(&p->sep->first, token)) next = p->sep;
            else if (lsc_tokens_has(&p->body->first, token) && (cur == p->sep || p->sep->nullable)) next = p->body;
            break;
        case LSC_T_SIZED:
        case LSC_T_IN:
            put(m, "and the end of the region it's in");
            *note_pos = p->pos;
            *note = "the region is here";
            return;
        default:
            break;
        }
        if (next != NULL) {
            path where = { 0 };
            lsc_term *leaf = witness_first(a, next, token, &where);
            if (leaf == NULL) break;
            put(m, "and what follows through ");
            put_path(m, &where, leaf);
            *note_pos = leaf->pos;
            *note = "what follows can start with it here";
            return;
        }
        cur = p;
    }
    put(m, "and what follows it");
}

/* --- Optional terms and repetitions ------------------------------------------------------ */

typedef enum {
    STOP_OPTIONAL,      /* t? */
    STOP_REPEAT,        /* t*, t+, t{m,n} */
    STOP_DIGITS,        /* dec{m,n} */
    STOP_LIST_FIRST,    /* sep(t, s) that can be empty */
    STOP_LIST_AGAIN,    /* sep(t, s): another separator */
} stop_kind;

/* A decision between going on, with tokens `go` through `body`, and
 * stopping for what follows `t`: a conflict when they share a token. */
static void decide_stop(analyzer *a, lsc_term *t, stop_kind kind, const lsc_tokens *go, lsc_term *body) {
    uint32_t token = common(go, &t->follow);
    if (token == NONE || a->failed) return;
    static const char *const leads[] = {
        "an optional term and what follows it can both start with ",
        "a repetition's element and what follows it can both start with ",
        "a count of digits that can go on, and what follows it, can both start with ",
        "a list that can be empty, and what follows it, can both start with ",
        "a list's separator and what follows the list can both start with ",
    };
    static const char *const sides[] = { "the term", "the element", "a digit", "its first element", "the separator" };
    text m;
    if (!text_start(a, &m, t->pos)) return;
    a->budget = 4096;
    put(&m, leads[kind]);
    put_token(&m, token);
    put(&m, ": ");
    put(&m, sides[kind]);
    if (kind != STOP_DIGITS) {
        path way = { 0 };
        lsc_term *leaf = witness_first(a, body, token, &way);
        if (leaf == NULL && kind == STOP_LIST_AGAIN) leaf = witness_first(a, t->body, token, &way);
        if (leaf != NULL) {
            put(&m, " through ");
            put_path(&m, &way, leaf);
        }
    }
    put(&m, ", ");
    lsc_pos note_pos;
    const char *note = NULL;
    follow_clause(a, t, token, &m, &note_pos, &note);
    fail_note(a, t->pos, 1, m.data, note_pos, 1, note);
}

/* --- Alternations and choices ---------------------------------------------------------- */

typedef struct {
    lsc_term  *term;
    lsc_bytes  tag;         /* a choice's arm's; none in a `|` */
    uint8_t   *bytes;       /* the literal bytes it starts with */
    uint8_t   *other;       /* each one's other case, for i"...", or itself */
    uint32_t   length;
    lsc_tokens rest;        /* what can start what comes after those bytes */
    bool       open;        /* that can be nothing, so what follows the decision comes next */
} alternative;

static void rest_after(lsc_term *e, alternative *alt) {
    for (; e != NULL && alt->open; e = e->next) {
        unite(&alt->rest, &e->first);
        alt->open = e->nullable;
    }
}

static void rest_after_items(lsc_item *i, alternative *alt) {
    for (; i != NULL && alt->open; i = i->next) {
        if (i->term != NULL) {
            unite(&alt->rest, &i->term->first);
            alt->open = i->term->nullable;
        }
    }
}

/* The literal bytes `t` starts with, appended to `alt` (only counted, while
 * alt->bytes is NULL), through sequences and the plain items of records:
 * left-factoring goes no further, into rules or classes. True when all of
 * `t` is literal; otherwise alt->rest and alt->open say what can start the
 * part of `t` after the literal. */
static bool prefix(lsc_term *t, alternative *alt) {
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_STRING:
        for (uint32_t k = 0; k < t->bytes.length; k++) {
            if (alt->bytes != NULL) {
                alt->bytes[alt->length] = t->bytes.data[k];
                alt->other[alt->length] = t->icase ? (uint8_t)other_case(t->bytes.data[k]) : t->bytes.data[k];
            }
            alt->length++;
        }
        return true;
    case LSC_T_SEQ:
        for (lsc_term *e = t->terms; e != NULL; e = e->next) {
            if (!prefix(e, alt)) {
                rest_after(e->next, alt);
                return false;
            }
        }
        return true;
    case LSC_T_RECORD:
        for (lsc_item *i = t->items; i != NULL; i = i->next) {
            if (i->kind == LSC_I_TERM) {
                if (prefix(i->term, alt)) continue;
            } else if (i->term != NULL) {
                alt->rest = i->term->first;
                alt->open = i->term->nullable;
            } else {
                alt->rest = (lsc_tokens){ 0 };
                alt->open = true;
            }
            rest_after_items(i->next, alt);
            return false;
        }
        return true;
    default:
        alt->rest = t->first;
        alt->open = t->nullable;
        return false;
    }
}

typedef enum { IN_PREFIX, IN_REST, STOPPED } rest_state;

/* The term through which the part of `t` after its literal prefix starts
 * with `token`, walking `t` as prefix() does. */
static lsc_term *rest_witness(analyzer *a, lsc_term *t, uint32_t token, rest_state *state, path *p) {
    if (*state == STOPPED) return NULL;
    if (*state == IN_REST) {
        lsc_term *found = witness_first(a, t, token, p);
        if (found == NULL && !t->nullable) *state = STOPPED;
        return found;
    }
    lsc_term *found = NULL;
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_STRING:
        return NULL;
    case LSC_T_SEQ:
        for (lsc_term *e = t->terms; e != NULL && found == NULL && *state != STOPPED; e = e->next) {
            found = rest_witness(a, e, token, state, p);
        }
        return found;
    case LSC_T_RECORD:
        for (lsc_item *i = t->items; i != NULL && found == NULL && *state != STOPPED; i = i->next) {
            if (i->kind != LSC_I_TERM && *state == IN_PREFIX) *state = IN_REST;
            if (i->term != NULL) found = rest_witness(a, i->term, token, state, p);
        }
        return found;
    default:
        *state = IN_REST;
        return rest_witness(a, t, token, state, p);
    }
}

/* What a message says of how alternative `alt` gets to `token` at `depth`,
 * and where its note would point. */
static void describe_claim(analyzer *a, const alternative *alt, uint32_t depth, uint32_t token, lsc_term *decision,
                           text *m, lsc_pos *note_pos, const char **note) {
    *note_pos = alt->term->pos;
    *note = "the other is here";
    if (depth < alt->length) {
        put(m, "with ");
        put_string(m, alt->bytes, alt->length, false);
        return;
    }
    if (lsc_tokens_has(&alt->rest, token)) {
        path way = { 0 };
        rest_state state = IN_PREFIX;
        lsc_term *leaf = rest_witness(a, alt->term, token, &state, &way);
        if (alt->length > 0) {
            put(m, "with ");
            put_string(m, alt->bytes, alt->length, false);
            put(m, " then");
        }
        if (leaf != NULL) {
            put(m, alt->length > 0 ? " " : "through ");
            put_path(m, &way, leaf);
            *note_pos = leaf->pos;
            *note = "the other starts with it here";
        }
        return;
    }
    put(m, alt->length > 0 ? "with nothing after " : "with nothing, ");
    if (alt->length > 0) {
        put_string(m, alt->bytes, alt->length, false);
        put(m, ", ");
    }
    follow_clause(a, decision, token, m, note_pos, note);
}

static void put_alternative(text *m, const alternative *alt, bool this_one) {
    if (alt->tag.length > 0) {
        put(m, "arm ");
        put_name(m, alt->tag);
    } else {
        put(m, this_one ? "this one" : "the other");
    }
}

/* The start of a dispatch conflict's message: after the bytes in common. */
static void put_lead(text *m, const alternative *alt, uint32_t depth, bool arms) {
    if (depth > 0) {
        put(m, "after ");
        put_string(m, alt->bytes, depth, false);
        put(m, ", ");
    }
    put(m, arms ? "two arms can " : "two alternatives can ");
}

static void dispatch_conflict(analyzer *a, lsc_term *t, const alternative *alts, uint32_t depth,
                              uint32_t one, uint32_t two, uint32_t token, bool arms) {
    const alternative *this_one = &alts[one > two ? one : two], *other = &alts[one > two ? two : one];
    text m;
    if (!text_start(a, &m, this_one->term->pos)) return;
    a->budget = 4096;
    put_lead(&m, this_one, depth, arms);
    put(&m, depth > 0 ? "go on with " : "start with ");
    put_token(&m, token);
    put(&m, ": ");
    put_alternative(&m, this_one, true);
    put(&m, " ");
    lsc_pos ignored;
    const char *ignored_note;
    describe_claim(a, this_one, depth, token, t, &m, &ignored, &ignored_note);
    put(&m, "; ");
    put_alternative(&m, other, false);
    put(&m, " ");
    lsc_pos note_pos;
    const char *note;
    describe_claim(a, other, depth, token, t, &m, &note_pos, &note);
    fail_note(a, this_one->term->pos, 1, m.data, note_pos, 1, note);
}

static void both_empty(analyzer *a, const alternative *alts, uint32_t depth, uint32_t one, uint32_t two, bool arms) {
    const alternative *this_one = &alts[two], *other = &alts[one];
    text m;
    if (!text_start(a, &m, this_one->term->pos)) return;
    put_lead(&m, this_one, depth, arms);
    put(&m, depth > 0 ? "both end there: at most one can" : "both match nothing: at most one can");
    fail_note(a, this_one->term->pos, 1, m.data, other->term->pos, 1, "the other is here");
}

/* A node of a dispatch being built. What it does depends only on its depth
 * and the alternatives still possible, so two ways there with the same of
 * both share it. */
typedef struct building {
    struct building  *next;
    uint32_t          index;
    uint32_t         *alive;    /* the alternatives still possible here, in order */
    uint32_t          count;
    lsc_dispatch_node node;
} building;

/* Build the dispatch of `t`, an alternation or a choice: node by node, the
 * alternatives each token can start, or go on with after the literal bytes
 * matched so far. A token two alternatives can take is a conflict, unless
 * all of them take it as the next byte of their literals: then it leads to
 * a node one byte deeper. */
static void build_dispatch(analyzer *a, lsc_term *t) {
    bool arms = t->kind == LSC_T_CHOICE;
    uint32_t n = 0;
    if (arms) {
        for (lsc_arm *m = t->arms; m != NULL; m = m->next) n++;
    } else {
        for (lsc_term *e = t->terms; e != NULL; e = e->next) n++;
    }
    alternative *alts = allocate(a, t->pos, (size_t)n * sizeof *alts);
    uint32_t *claim = allocate(a, t->pos, (size_t)n * sizeof *claim);
    building *root = allocate(a, t->pos, sizeof *root);
    if (alts == NULL || claim == NULL || root == NULL || (root->alive = allocate(a, t->pos, (size_t)n * sizeof *root->alive)) == NULL) {
        return;
    }
    lsc_arm *m = arms ? t->arms : NULL;
    lsc_term *e = arms ? NULL : t->terms;
    for (uint32_t i = 0; i < n; i++) {
        alternative *alt = &alts[i];
        alt->term = arms ? m->term : e;
        alt->tag = arms ? m->tag : (lsc_bytes){ 0 };
        if (arms) m = m->next; else e = e->next;
        alt->rest = (lsc_tokens){ 0 };
        alt->open = true;
        prefix(alt->term, alt);
        if (alt->length > 0) {
            if ((alt->bytes = allocate(a, alt->term->pos, alt->length)) == NULL ||
                (alt->other = allocate(a, alt->term->pos, alt->length)) == NULL) {
                return;
            }
            alt->length = 0;
            alt->rest = (lsc_tokens){ 0 };
            alt->open = true;
            prefix(alt->term, alt);
        }
        root->alive[i] = i;
    }
    root->count = n;
    root->index = 0;
    root->node.depth = 0;

    /* Nodes are made a depth at a time, so those one byte deeper than the
     * node being filled are the last ones, from `deeper` on. */
    building *last = root, *deeper = NULL;
    uint32_t nodes = 1;
    for (building *b = root; b != NULL && !a->failed; b = b->next) {
        uint32_t depth = b->node.depth, open = NONE;
        for (uint32_t j = 0; j < b->count; j++) {
            const alternative *alt = &alts[b->alive[j]];
            if (depth >= alt->length && alt->open) {
                if (open != NONE) {
                    both_empty(a, alts, depth, open, b->alive[j], arms);
                    return;
                }
                open = b->alive[j];
            }
        }
        for (uint32_t token = 0; token <= LSC_TOKEN_END; token++) {
            uint32_t k = 0, unliteral = NONE;
            for (uint32_t j = 0; j < b->count; j++) {
                uint32_t i = b->alive[j];
                const alternative *alt = &alts[i];
                bool claims;
                if (depth < alt->length) {
                    claims = token < LSC_TOKEN_END && (alt->bytes[depth] == token || alt->other[depth] == token);
                } else {
                    claims = lsc_tokens_has(&alt->rest, token) || (alt->open && lsc_tokens_has(&t->follow, token));
                    if (claims && unliteral == NONE) unliteral = i;
                }
                if (claims) claim[k++] = i;
            }
            if (k == 0) {
                /* A token none claims goes to the one that can be nothing,
                 * if there is one: what comes after the decision then meets
                 * it, and fails where it is, as the reference says. */
                b->node.next[token] = open != NONE ? open : LSC_DISPATCH_NONE;
                continue;
            }
            if (k == 1) {
                b->node.next[token] = claim[0];
                continue;
            }
            if (unliteral != NONE) {
                dispatch_conflict(a, t, alts, depth, unliteral, claim[0] != unliteral ? claim[0] : claim[1], token, arms);
                return;
            }
            /* All of them go on with their literals: the node one byte on. */
            building *c = deeper != NULL && deeper->node.depth == depth + 1 ? deeper : NULL;
            for (; c != NULL; c = c->next) {
                bool same = c->count == k;
                for (uint32_t j = 0; j < k && same; j++) same = c->alive[j] == claim[j];
                if (same) break;
            }
            if (c == NULL) {
                if ((c = allocate(a, t->pos, sizeof *c)) == NULL ||
                    (c->alive = allocate(a, t->pos, (size_t)k * sizeof *c->alive)) == NULL) {
                    return;
                }
                for (uint32_t j = 0; j < k; j++) c->alive[j] = claim[j];
                c->count = k;
                c->index = nodes++;
                c->node.depth = depth + 1;
                last->next = c;
                last = c;
                if (deeper == NULL || deeper->node.depth != depth + 1) deeper = c;
            }
            b->node.next[token] = LSC_DISPATCH_NODE | c->index;
        }
    }
    if (a->failed) return;
    lsc_dispatch *d = allocate(a, t->pos, sizeof *d);
    if (d == NULL || (d->nodes = allocate(a, t->pos, (size_t)nodes * sizeof *d->nodes)) == NULL) {
        return;
    }
    d->count = nodes;
    uint32_t k = 0;
    for (building *b = root; b != NULL; b = b->next) d->nodes[k++] = b->node;
    t->dispatch = d;
}

/* --- Checking ------------------------------------------------------------------------- */

static void check_term(analyzer *a, lsc_term *t);

static void check_children(analyzer *a, lsc_term *t) {
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_SEQ:
    case LSC_T_ALT:
        for (lsc_term *e = t->terms; e != NULL; e = e->next) check_term(a, e);
        break;
    case LSC_T_RECORD:
        for (lsc_item *i = t->items; i != NULL; i = i->next) {
            if (i->term != NULL) check_term(a, i->term);
        }
        break;
    case LSC_T_CHOICE:
    case LSC_T_MATCH:
        for (lsc_arm *m = t->arms; m != NULL; m = m->next) check_term(a, m->term);
        break;
    case LSC_T_SEP:
        check_term(a, t->body);
        check_term(a, t->sep);
        break;
    case LSC_T_REPEAT:
    case LSC_T_IF:
    case LSC_T_SIZED:
    case LSC_T_IN:
    case LSC_T_SPAN:
    case LSC_T_SKIP:
        check_term(a, t->body);
        break;
    default:
        break;
    }
}

static void too_small(analyzer *a, lsc_term *t, const char *lead, uint64_t room) {
    text m;
    if (!text_start(a, &m, t->pos)) return;
    put(&m, lead);
    put_number(&m, room);
    put(&m, room == 1 ? " byte" : " bytes");
    put(&m, ", and what's in it needs at least ");
    put_number(&m, t->body->fewest);
    fail(a, t->pos, 1, m.data);
}

/* What's wrong with the shape of `t` itself, before what's inside it: a
 * repetition that can go round without consuming, or an optional of
 * something that can be nothing. */
static void check_shape(analyzer *a, lsc_term *t) {
    uint64_t lo, hi;
    bool exact;
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_REPEAT:
        bounds(&t->quant, &lo, &hi, &exact);
        if (lo == 0 && hi == 1 && !exact && t->body->nullable) {
            fail(a, t->pos, 1, "an optional term that can itself match nothing: whether it's there "
                               "would be ambiguous");
        } else if (hi > 1 && t->body->fewest == 0) {
            fail(a, t->pos, 1, "a repetition whose element can consume nothing: every pass must consume "
                               "at least one byte, or it could go round forever");
        }
        return;
    case LSC_T_SEP:
        sep_bounds(&t->quant, &lo, &hi, &exact);
        if (hi > 1 && plus(t->body->fewest, t->sep->fewest) == 0) {
            fail(a, t->pos, 3, "a list whose element and separator together can consume nothing: every "
                               "pass must consume at least one byte, or it could go round forever");
        } else if (lo == 0 && hi > 0 && t->body->nullable) {
            fail(a, t->pos, 3, "a list that can be empty, of elements that can match nothing: no element "
                               "and one empty element would look the same");
        }
        return;
    default:
        return;
    }
}

/* The decisions `t` makes by the next token, after those inside it. */
static void check_decisions(analyzer *a, lsc_term *t) {
    uint64_t lo, hi, v;
    bool exact;
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_REPEAT:
        bounds(&t->quant, &lo, &hi, &exact);
        if (!exact && hi > 0) {
            decide_stop(a, t, hi == 1 ? STOP_OPTIONAL : STOP_REPEAT, &t->body->first, t->body);
        }
        return;
    case LSC_T_DIGITS:
        bounds(&t->quant, &lo, &hi, &exact);
        if (!exact && lo < hi) {
            lsc_tokens digits = { digit_set(t->digits), false };
            decide_stop(a, t, STOP_DIGITS, &digits, NULL);
        }
        return;
    case LSC_T_SEP:
        sep_bounds(&t->quant, &lo, &hi, &exact);
        if (!exact && lo == 0 && hi > 0) decide_stop(a, t, STOP_LIST_FIRST, &t->body->first, t->body);
        if (!exact && hi > 1) {
            lsc_tokens again = t->sep->first;
            if (t->sep->nullable) unite(&again, &t->body->first);
            decide_stop(a, t, STOP_LIST_AGAIN, &again, t->sep);
        }
        return;
    case LSC_T_ALT:
    case LSC_T_CHOICE:
        build_dispatch(a, t);
        return;
    case LSC_T_SIZED:
        if (t->fewest == LSC_NEVER && t->body->fewest != LSC_NEVER && constant(t->max, &v)) {
            too_small(a, t, "a length of at most ", v);
        }
        return;
    case LSC_T_IN:
        if (t->fewest == LSC_NEVER && t->body->fewest != LSC_NEVER && constant(t->count, &v)) {
            too_small(a, t, "a region of ", v);
        }
        return;
    default:
        return;
    }
}

static void check_term(analyzer *a, lsc_term *t) {
    if (a->failed) return;
    check_shape(a, t);
    term_as_terms(a, t, check_term);
    check_children(a, t);
    if (!a->failed) check_decisions(a, t);
}

/* The `bytes`, `end` or `left` that makes `t` need its region's end. */
static bool find_reads_end(analyzer *a, lsc_term *t, lsc_pos *pos, uint32_t *length, const char **what) {
    if (!t->reads_end || a->budget == 0) return false;
    a->budget--;
    lsc_expr *e = term_left(t);
    if (e != NULL) {
        *pos = e->pos;
        *length = 4;
        *what = "left, the bytes left in its region,";
        return true;
    }
    bool found = false;
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_BYTES:
        *pos = t->pos;
        *length = 5;
        *what = "bytes, which reads to the end of its region,";
        return true;
    case LSC_T_END:
        *pos = t->pos;
        *length = 3;
        *what = "end, which matches only at the end of its region,";
        return true;
    case LSC_T_REF:
        if (is_rule(t) && !a->on_path[t->decl->index]) {
            a->on_path[t->decl->index] = true;
            found = find_reads_end(a, t->decl->term, pos, length, what);
            a->on_path[t->decl->index] = false;
        }
        return found;
    case LSC_T_SEQ:
    case LSC_T_ALT:
        for (lsc_term *s = t->terms; s != NULL && !found; s = s->next) found = find_reads_end(a, s, pos, length, what);
        return found;
    case LSC_T_RECORD:
        for (lsc_item *i = t->items; i != NULL && !found; i = i->next) {
            if (i->term != NULL) found = find_reads_end(a, i->term, pos, length, what);
        }
        return found;
    case LSC_T_CHOICE:
    case LSC_T_MATCH:
        for (lsc_arm *m = t->arms; m != NULL && !found; m = m->next) found = find_reads_end(a, m->term, pos, length, what);
        return found;
    case LSC_T_SEP:
        return find_reads_end(a, t->body, pos, length, what) || find_reads_end(a, t->sep, pos, length, what);
    case LSC_T_REPEAT:
    case LSC_T_IF:
    case LSC_T_SPAN:
    case LSC_T_SKIP:
        return find_reads_end(a, t->body, pos, length, what);
    default:
        return false;
    }
}

static void check_unit(analyzer *a, lsc_decl *d) {
    uint64_t limit;
    if (d->term->fewest != LSC_NEVER && constant(d->expr, &limit) && d->term->fewest > limit) {
        text m;
        if (!text_start(a, &m, d->pos)) return;
        put(&m, "unit ");
        put_name(&m, d->name);
        put(&m, " needs at least ");
        put_number(&m, d->term->fewest);
        put(&m, " bytes, more than its limit of ");
        put_number(&m, limit);
        fail(a, d->expr->pos, 1, m.data);
        return;
    }
    lsc_stmt *s = a->stream[d->index];
    if (s != NULL && d->term->reads_end) {
        lsc_pos pos = d->pos;
        uint32_t length = 1;
        const char *what = "bytes, end or left";
        a->budget = 4096;
        find_reads_end(a, d->term, &pos, &length, &what);
        text m;
        if (!text_start(a, &m, pos)) return;
        put(&m, what);
        put(&m, " is in unit ");
        put_name(&m, d->name);
        put(&m, "'s own region, and protocol ");
        put_name(&m, a->stream_in[d->index]->name);
        put(&m, " parses it from the stream, where that region's end isn't known");
        fail_note(a, pos, length, m.data, s->pos, 1, "parsed from the stream here: in[n] would give it an end");
    }
}

/* --- Protocol loops ------------------------------------------------------------------- */

/* Going through a block of statements: whether it can get to its end, and
 * whether every way there consumed a byte since the loop around it began. */
typedef struct {
    bool reaches_end;
    bool progress;
} flow;

/* A loop's breaks: whether there's one, and whether every one comes after a
 * byte consumed since the loop began. */
typedef struct {
    bool any;
    bool progress;
} breaks;

static flow walk_block(analyzer *a, lsc_stmt *s, bool progress, breaks *out);

static flow walk_loop(analyzer *a, lsc_stmt *s, flow f) {
    breaks inner = { false, false };
    flow body = walk_block(a, s->body, false, &inner);
    if (a->failed) return f;
    if (body.reaches_end && !body.progress) {
        fail(a, s->pos, s->kind == LSC_S_LOOP ? 4 : 5,
             "a loop that can go round without consuming a byte: every pass must parse a unit that consumes at "
             "least one, and data, skip until and run can consume none");
        return f;
    }
    if (s->kind == LSC_S_LOOP) {
        f.reaches_end = inner.any;
        f.progress = f.progress || inner.progress;
    }
    return f;
}

static flow walk_block(analyzer *a, lsc_stmt *s, bool progress, breaks *out) {
    flow f = { true, progress };
    for (; s != NULL && f.reaches_end && !a->failed; s = s->next) {
        switch ((lsc_stmt_kind)s->kind) {
        case LSC_S_LET:
        case LSC_S_SKIP: {
            /* A unit that consumes a byte, or any unit in[n] with n a
             * constant of at least 1. */
            uint64_t n;
            if ((s->decl != NULL && s->decl->term != NULL && s->decl->term->fewest > 0) ||
                (s->decl != NULL && constant(s->count, &n) && n > 0)) {
                f.progress = true;
            }
            break;
        }
        case LSC_S_BREAK:
            if (out != NULL) {
                out->progress = out->any ? out->progress && f.progress : f.progress;
                out->any = true;
            }
            f.reaches_end = false;
            break;
        case LSC_S_IF: {
            flow then = walk_block(a, s->body, f.progress, out);
            flow orelse = s->orelse != NULL ? walk_block(a, s->orelse, f.progress, out) : f;
            f.reaches_end = then.reaches_end || orelse.reaches_end;
            f.progress = (!then.reaches_end || then.progress) && (!orelse.reaches_end || orelse.progress);
            break;
        }
        case LSC_S_LOOP:
        case LSC_S_WHILE:
            f = walk_loop(a, s, f);
            break;
        default:
            break;
        }
    }
    return f;
}

/* --- The analysis --------------------------------------------------------------------- */

static void check_all(analyzer *a) {
    for (uint32_t i = 0; i < a->n && !a->failed; i++) {
        lsc_decl *d = a->program->decls[i];
        if (d->pos.file == LSC_NO_FILE) continue;
        if (d->kind == LSC_D_RULE && has_term(d)) {
            check_term(a, d->term);
            if (!a->failed && a->cyclic[i] && d->term->fewest == LSC_NEVER) {
                text m;
                if (!text_start(a, &m, d->pos)) return;
                put(&m, "rule ");
                put_name(&m, d->name);
                put(&m, " never matches: every way through it uses it again before it can end");
                fail(a, d->pos, d->name.length, m.data);
            }
        } else if (d->kind == LSC_D_UNIT && has_term(d)) {
            check_term(a, d->term);
            if (!a->failed) check_unit(a, d);
        } else if (d->kind == LSC_D_PROTOCOL) {
            walk_block(a, d->body, false, NULL);
        }
    }
}

bool lsc_analyze(lsc_program *program, lsc_memory *memory, lsc_error *error) {
    analyzer a = { .program = program, .memory = memory, .error = error, .n = program->decl_count };
    if (!link_all(&a) || !order_rules(&a)) {
        return false;
    }
    compute_all(&a);
    if (!a.failed) follow_all(&a);
    if (!a.failed) check_all(&a);
    return !a.failed;
}
