/*
 * engine.c — the engine (docs/vm.md, Running and Memory; ROADMAP 3.1, 3.2).
 *
 * ls_format_load runs the verifier over a compiled format and keeps what
 * the engine needs of it; ls_parse runs a unit's code over bytes in memory,
 * and ls_start and ls_step run a protocol's, or a unit's, over a stream.
 * The interpreter is one loop over the instructions, structured as the code
 * is: a body is entered at its first instruction, and its END does what its
 * construct does next, from an entry of the block stack. Nothing recurses
 * in C: CALL and AS push a frame on the engine's own stack, and RET pops it.
 * All the state is in one struct, `engine`, and the memory the caller gives,
 * so a parse stops at any instruction and goes on later: an instruction
 * short of input, or that has an event to give, stops the loop with `pc` at
 * itself, and runs again from the start when ls_step resumes it. What it
 * did before stopping is undone or kept where running it again finds it:
 * pops wait until it succeeds, a scan's and a search's progress is kept in
 * `part`, and a block's END releases the units it bound one per step.
 *
 * The memory is laid out once, before the parse starts:
 *
 *   [ engine | frames | slots | marks | regions | delims | levels | blocks | units ][ output area → ← construction stack ]
 *     each stack sized by rule 8 of the verifier                                    the rest, shared from both ends
 *
 * Values are built where they stay: a unit's value and a value held by
 * pointer in the output area, from the bottom; a record nothing keeps, an
 * as's record and a list's elements on the construction stack, from the
 * top. A list's elements lie there one below the other, each in a slot the
 * size of the element, and LIST_END copies them up to the output area in
 * order. Every allocation checks the room between the two ends first, and
 * running out fails with MEMORY.
 *
 * What the engine trusts, and why. The verifier (src/verify.c) ran over the
 * whole format before ls_format_load accepted it, so these accesses are
 * made unchecked; every other one is checked at run time:
 *
 *   Access                                         Rule that makes it safe
 *   ---------------------------------------------  -------------------------------------------
 *   an instruction's operands, the next one, and   3: every instruction decodes inside its
 *     a body's start and END                          function, every body ends on its END
 *   a class, literal, table, key list, type,       1 and 3: every operand names a record that
 *     field, check, function or parameter            exists, inside its section; LIT's bytes
 *                                                    and NAME's lie inside them
 *   ALT's branch number, from a table entry        1: every entry names a branch the ALT has
 *   SWITCH's binary search                         1: every key list is strictly increasing
 *   a popped value's kind (span, list, pointer,    4: each instruction finds the types it pops,
 *     optional, integer) and the stack's depth        every path leaves the same shapes
 *   GET n's level, MATCHED n's mark, IT's QUERY    4: they name what's open in the function
 *   SET, TAG, PRESENT and INTO into the current    2 and 5: fields lie inside their types, and
 *     record: offset, width, arm                     each write is to the current record's
 *   an optional's value FIELD, after its presence; 2: the shapes of optional, variant, list
 *     an arm's, after its tag; a list's element,      and frame types
 *     its TYPE's first; a frame's params
 *   a pointer field read                           5: set only by INTO, which places it; the
 *                                                    engine zeroes what it allocates, so one
 *                                                    never placed is NULL, and every read of
 *                                                    one checks for NULL
 *   a push onto any of the nine stacks             8: the most entries of each, which the
 *                                                    memory is sized for before the parse,
 *                                                    a protocol's frames times its depth, and
 *                                                    a search's region while it passes data;
 *                                                    checked again in builds without NDEBUG
 *   a protocol's variables, VGET and VSET's slot   1 and 8: they follow its parameters in
 *                                                    the slots enter() pushes; the index is
 *                                                    inside its vars TYPE
 *   DELIVER and UREF's binding, found on the       10: the var was bound by a UNIT in the
 *     units stack                                    call running, in a scope still open
 *   a search's delimiter, by the index its region  4: DELIM pushes it before the search, and
 *     keeps                                          it's popped only with the region
 *   RUN's depth                                    7: counted at run time against the
 *                                                    protocol's, as CALL's against the unit's
 *   an AS's frame, kept until the expression ends  9: no instruction but an expression's runs
 *                                                    while a value in one is held; of those
 *                                                    that do, only SET reads one, and SET
 *                                                    allocates nothing
 *   a REP body that consumes nothing               6: none that can run twice; checked anyway
 *   CALL's depth                                   7: counted at run time against the unit's
 *
 * Checked at run time, always: every read of input against the region, the
 * unit's limit and the bytes given (`lim`), the byte an ALT looks at
 * `depth` ahead, which no rule bounds, among them; every length against
 * its region; every allocation; all arithmetic; every list and span index;
 * variants' tags, optionals' presence and pointers' NULL. In a stream,
 * every byte read is in the window, below `length`, which ls_commit keeps
 * at most `size`; a slide moves only bytes below `length`, and positions,
 * regions and searches move down with them, so none points past it; and
 * the stream's offset (`origin`) is checked before it grows. A stream
 * waits only with room for a byte, wherever the instruction stopped: the
 * end of ls_step slides, or with a full window and nothing to slide out
 * fails with LIMIT, so no caller waits on an empty ls_input.
 *
 * Its own C stack use is bounded and small: nothing recurses but store,
 * once, and ls_parse or ls_step with all it calls takes under 1 KiB at
 * -O2 and 2.5 KiB at -O0 (gcc 14, -fstack-usage). It calls nothing but the memset,
 * memcpy and memmove a compiler may emit, which liblightc.a (or the C
 * library) defines.
 */

#include <lightsift/lightsift.h>
#include "verify.h"
#include "../tools/lsc/lsf.h"

_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "the format's integers and the values' are read as they lie");
_Static_assert(LS_FORMAT_WORK(1) == LS_VERIFY_WORK(1) && LS_FORMAT_WORK(1 << 24) == LS_VERIFY_WORK(1 << 24),
               "the header promises what the verifier needs");

/* A check that a verified format never fails: a trap in builds without
 * NDEBUG, so tests and the fuzzers see a broken promise, and nothing in
 * release builds, whose bounds the verifier proved. */
#ifdef NDEBUG
#define PROVEN(cond) ((void)0)
#else
#define PROVEN(cond) do { if (!(cond)) __builtin_trap(); } while (0)
#endif

/* --- The format, as ls_format_load keeps it --------------------------------------- */

#define SEAL 0x6c73666dU   /* set only once the verifier has accepted the bytes */

typedef struct {
    const uint8_t   *bytes;
    uint32_t         seal;
    uint32_t         off[LSF_SECTIONS + 1];     /* each section's offset */
    uint32_t         count[LSF_SECTIONS + 1];   /* and its records */
    ls_verify_stacks most;                      /* rule 8: the most entries of each stack anything uses */
    uint64_t         spare;                     /* twice the largest TYPE: see ls_unit_needs */
} format;

_Static_assert(sizeof(format) <= sizeof(ls_format) && _Alignof(format) <= _Alignof(ls_format),
               "ls_format holds the format's private part");

/* Each section's record size. */
static const uint16_t record_size[LSF_SECTIONS + 1] = { 0, 1, 24, 40, 32, 20, 12, 32, 12, 256, 8, 20, 1 };

/* A FIELD kind's width in a record; INLINE's is its type's. */
static const uint8_t kind_width[LSF_K_OPTIONAL + 1] = { 0, 1, 2, 4, 8, 1, 2, 4, 8, 4, 8, 1, 16, 16, 0, 8, 4, 1, 16 };

/* --- The stacks ---------------------------------------------------------------------- */

/* An expression value, and a parameter: 16 bytes, as rule 8 counts them. */
typedef union {
    uint64_t u;                 /* an integer, a float's bits, a bool's 0 or 1 */
    struct {
        const uint8_t *p;       /* a span's or a list's bytes; a record's or variant's place; an optional's holder */
        uint64_t       n;       /* a span's length; a list's count, its TYPE in the upper half; a record's or
                                 * variant's TYPE; an optional's presence FIELD, in its holder */
    };
} slot;

/* A call: a function running. An AS's also keeps the parse around it. */
typedef struct {
    uint32_t       func, ret;       /* the FUNC; where in CODE the caller goes on */
    uint32_t       params, levels;  /* its first parameter's slot; its first level */
    uint8_t       *pend;            /* the construction stack before the as frames its expression holds, or NULL */
    uint8_t       *built;           /* AS of a record, variant or optional: the frame it builds in */
    const uint8_t *base;            /* AS: what positions index around it, and the position there */
    uint64_t       pos;
} frame;

enum { R_INPUT = 1, R_LIMIT, R_LENGTH, R_AS, R_RUN, R_DEAD };

/* A region: the input, at the bottom; a unit's limit; a length (in, sized,
 * bytes until); an as's span; or one whose end a search finds as bytes come
 * (run until, data until, skip until). A search's region keeps where it
 * looks next in `start`, how much of delimiter `d` the bytes before matched
 * in `q`, and the end once found; R_DEAD is one whose search reached an end
 * around it first, so nothing from `start` on is in it. */
typedef struct {
    uint64_t start, end;
    uint16_t kind, q;
    uint32_t d;
} region;

/* A delimiter and its Knuth–Morris–Pratt table: next[i] is the longest
 * proper prefix of bytes[0..i] that is also its suffix. */
typedef struct {
    uint8_t  bytes[256];
    uint16_t next[256];
    uint32_t length;
} delim;

enum { L_PLACE = 1, L_FRAME, L_INTO, L_ELEM, L_ENTRY, L_LIST };

/* A record being built, or a list. */
typedef struct {
    uint8_t *p;      /* the record; a LIST: the place its first element ends */
    uint8_t *cons;   /* FRAME, LIST: the construction stack before it */
    uint64_t n;      /* LIST: its elements so far */
    uint32_t type, kind;
} level;

/* A body open: what its END does next. */
typedef struct {
    uint8_t  op, kind;      /* the construct; QUERY's kind */
    uint16_t go, more;      /* REP's classes */
    uint32_t start, after;  /* the body's first instruction; the one after the construct */
    uint64_t n, min, max;   /* REP: passes so far and its bounds; QUERY, FOLD: the element or byte at, and how many */
    uint64_t from;          /* REP: where the pass started; QUERY: the elements that held; LOOP: the offset
                             * in the stream its pass started at */
    slot     a, b;          /* QUERY: the list, the element found; FOLD: the span, the accumulator */
    uint8_t *cons;          /* QUERY, FOLD: the construction stack before it: each pass gives back its as frames;
                             * SCOPE, LOOP: the output area before it, and `n` the units bound */
} block;

/* A unit a protocol bound with `let`: its value, and the pinned window
 * before it, which its release gives back. */
typedef struct {
    uint8_t *value;
    uint64_t low, gaps;     /* the pinned bytes' end and the gaps among them, before it */
    uint32_t unit;
    uint8_t  var, delivered;
} binding;

/* --- The engine ---------------------------------------------------------------------- */

typedef struct {
    const format  *f;
    const uint8_t *b, *code;

    /* The input, `length` bytes of it there, ended or not. Positions index
     * `base`: the window, or inside an as the span it parses. Every byte
     * before `lim` is there to read, and needs no check; at `lim` and past
     * it, token() says what's there. `have` is where the bytes there to
     * read end outside an as: the window's, or the first a search hasn't
     * cleared. */
    const uint8_t *base;
    uint64_t       length, pos, lim, have;
    uint64_t       as_pos;          /* where the outermost as is in the input, which its errors name */
    uint32_t       as_depth, at;    /* the as functions running; the instruction running, in CODE */
    bool           ended, stream, protocol;

    /* A stream's window (docs/vm.md, Memory): `size` bytes at `window`, the
     * stream's byte `origin` at its first. The bytes of the units bound end
     * at `pinned`, `gaps` of them passed bytes between units. `bound` is
     * the window lsc's bound says the protocol needs, and `most` the
     * largest limit of a unit started. `ustart` is where the unit running
     * started, or UINT64_MAX outside one, and `umark` the output area there. */
    uint8_t       *window;
    uint64_t       size, origin, pinned, gaps, bound, most, ustart;
    uint8_t       *umark;

    /* The stacks, and how many entries each holds. */
    frame    *fr;
    slot     *sl;
    uint64_t *mk;
    region   *rg;
    delim    *dl;
    level    *lv;
    block    *bk;
    binding  *un;
    uint32_t  nfr, nsl, nmk, nrg, ndl, nlv, nbk, nun;
    uint32_t  room[LS_STACKS];      /* rule 8's counts, for PROVEN */

    /* The values: the output area grows up to `cons`, the construction stack down to `out`. */
    uint8_t  *out, *cons, *value;

    /* Where a stream stopped: the instruction it goes on at, what that one
     * had done (a run's bytes and value, a search's place and match), the
     * event, and why it stopped. `endrg` is the region whose end token()
     * last found, or LS_NONE for the input's. */
    uint32_t  pc, endrg;
    uint64_t  part[2];
    ls_event  event;
    bool      waiting, done;

    uint32_t  unit, depth, max_depth;
    bool      failed;
    ls_error  error;
} engine;

/* What each stack's entry takes, in the order of rule 8's counts. */
static const uint32_t entry_size[LS_STACKS] = {
    sizeof(frame), sizeof(slot), sizeof(uint64_t), sizeof(region), sizeof(delim), sizeof(level), sizeof(block),
    sizeof(binding),
};

/* Not a reason a parse fails: it waits for input (token's -WAIT). */
#define WAIT 16

/* --- Reading the format ---------------------------------------------------------- */

static uint32_t r16(const uint8_t *p) { return (uint32_t)p[0] | (uint32_t)p[1] << 8; }
static uint32_t r32(const uint8_t *p) { return r16(p) | r16(p + 2) << 16; }
static uint64_t r64(const uint8_t *p) { return r32(p) | (uint64_t)r32(p + 4) << 32; }

static const uint8_t *rec(const engine *e, uint32_t section, uint32_t i) {
    return e->b + e->f->off[section] + (size_t)i * record_size[section];
}

static uint32_t foff(const engine *e, uint32_t i)  { return r32(rec(e, LSF_FIELD, i)); }
static uint8_t  fkind(const engine *e, uint32_t i) { return rec(e, LSF_FIELD, i)[4]; }
static uint32_t ftype(const engine *e, uint32_t i) { return r16(rec(e, LSF_FIELD, i) + 6); }
static uint8_t  tkind(const engine *e, uint32_t t) { return rec(e, LSF_TYPE, t)[0]; }
static uint32_t tsize(const engine *e, uint32_t t) { return r32(rec(e, LSF_TYPE, t) + 4); }
static uint32_t tfirst(const engine *e, uint32_t t) { return r32(rec(e, LSF_TYPE, t) + 8); }

/* How many bytes field i takes. */
static uint32_t fwidth(const engine *e, uint32_t i) {
    uint8_t k = fkind(e, i);
    return k == LSF_K_INLINE ? tsize(e, ftype(e, i)) : kind_width[k];
}

static bool has(const uint8_t *class, uint32_t b) { return class[b >> 3] >> (b & 7) & 1; }

static bool empty(const uint8_t *class) {
    return (r64(class) | r64(class + 8) | r64(class + 16) | r64(class + 24)) == 0;
}

static const uint8_t *class_of(const engine *e, uint32_t c) { return rec(e, LSF_CLASS, c); }

static uint8_t lower(uint8_t b) { return b >= 'A' && b <= 'Z' ? (uint8_t)(b + 32) : b; }

static uint64_t round8(uint64_t n) { return (n + 7) & ~(uint64_t)7; }

/* --- Failing ----------------------------------------------------------------------- */

/* The parse fails, with the first reason only (docs/language.md, Errors):
 * inside an as, where the as is; the innermost rule running; and for CHECK,
 * the check, let or query whose code it was. ls_error's _reserved keeps
 * which CHECK record that is, plus 1, for ls_error_describe. WAIT isn't a
 * failure: the stream stops for input, and the instruction runs again. */
static bool fail(engine *e, uint32_t reason, uint64_t offset) {
    if (e->failed) return false;
    if (reason == WAIT) {               /* what fails stops the instruction, so nothing fails after */
        e->waiting = true;
        return false;
    }
    e->failed = true;
    ls_error *x = &e->error;
    x->error = reason == LS_REASON_MEMORY ? LC_ERR_NOMEM
             : reason == LS_REASON_LIMIT || reason == LS_REASON_COUNT ? LC_ERR_MSGSIZE : LC_ERR_BADMSG;
    x->reason = reason;
    x->offset = e->origin + (e->as_depth > 0 ? e->as_pos : offset);
    x->unit = e->unit;
    x->rule = x->check = LS_NONE;
    x->_reserved = 0;
    for (uint32_t i = e->nfr; i-- > 0;) {
        const uint8_t *g = rec(e, LSF_FUNC, e->fr[i].func);
        if (g[18] == LSF_FN_RULE) {
            x->rule = r16(g + 16);
            break;
        }
    }
    /* The innermost range of code that holds the failing instruction. */
    uint32_t best = LS_NONE, span = UINT32_MAX;
    for (uint32_t c = 0; reason == LS_REASON_CHECK && c < e->f->count[LSF_CHECK]; c++) {
        const uint8_t *k = rec(e, LSF_CHECK, c);
        uint32_t from = r32(k + 12), to = r32(k + 16);
        if (e->at >= from && e->at < to && to - from < span) {
            best = c;
            span = to - from;
        }
    }
    if (best != LS_NONE) {
        uint32_t id = r16(rec(e, LSF_CHECK, best) + 2);
        x->check = id == LSF_NONE16 ? LS_NONE : id;
        x->_reserved = best + 1;
    }
    return false;
}

/* --- Input ------------------------------------------------------------------------- */

/* Where the bytes there to read end: the innermost region's end, and at the
 * input's level `have`. Every region inside a unit lies inside its limit,
 * and inside the region around it: REGION, SIZED and AS check that before
 * they open one, and REGION_UNTIL ends at a byte it read. */
static void limits(engine *e) {
    uint64_t lim = e->rg[e->nrg - 1].end;
    if (e->as_depth == 0 && lim > e->have) lim = e->have;
    e->lim = lim;
}

/* In a stream, each search open looks at the bytes it can, outermost first
 * (docs/vm.md, Memory): each byte once, matching its delimiter as
 * Knuth–Morris–Pratt does, so it never looks back. A search clears the
 * bytes before a partial match, finds its end at a whole one, or dies
 * where what's around it ends first. `have` becomes where the bytes
 * cleared end. */
static void refresh(engine *e) {
    uint64_t have = e->length;
    bool hard = e->ended;               /* `have` is an end, not where bytes still to come start */
    for (uint32_t i = 1; i < e->nrg && e->rg[i].kind >= R_RUN; i++) {
        region *g = &e->rg[i];
        const delim *d = &e->dl[g->d];
        while (g->kind == R_RUN && g->end == UINT64_MAX && g->start < have) {
            uint8_t b = e->window[g->start++];
            uint32_t q = g->q;
            while (q > 0 && d->bytes[q] != b) q = d->next[q - 1];
            q += d->bytes[q] == b;
            if (q == d->length) {
                g->end = g->start - q;
                q = 0;
            }
            g->q = (uint16_t)q;
        }
        if (g->end != UINT64_MAX) {
            have = g->end;
            hard = true;
        } else if (g->kind == R_DEAD || hard) {
            g->kind = R_DEAD;
            g->q = 0;
            hard = true;
        } else {
            have = g->start - g->q;
        }
    }
    e->have = have;
    limits(e);
}

static int probe(engine *e, uint64_t p, uint32_t *why);

/* What's at position p: a byte, 0 to 255; a region's end, 256, with *why
 * what needing a byte there fails with, REGION or TRUNCATED; or no token:
 * minus the reason, TRUNCATED where the input ends inside a region that
 * says its bytes exist, LIMIT past the unit's limit or the window, WAIT
 * where what's there isn't known until more bytes come. */
static int token(engine *e, uint64_t p, uint32_t *why) {
    *why = LS_REASON_REGION;
    if (p < e->lim) return e->base[p];
    return probe(e, p, why);
}

/* token() past `lim`: the regions, innermost first, as docs/language.md's
 * Regions and tools/lsc/run.c's probe have them. */
[[gnu::noinline]] static int probe(engine *e, uint64_t p, uint32_t *why) {
    bool inside = false;                /* a region around p says its bytes exist */
    if (e->stream && e->as_depth == 0) {
        refresh(e);
        if (p < e->lim) return e->base[p];
    }
    for (uint32_t i = e->nrg; i-- > 0;) {
        const region *g = &e->rg[i];
        e->endrg = i;
        switch (g->kind) {
        case R_AS:
            return p < g->end ? e->base[p] : 256;
        case R_LENGTH:
            if (p >= g->end) return 256;
            inside = true;
            break;
        case R_LIMIT:                   /* a unit parsed alone sees its input's end first */
            if (p >= g->end && (e->protocol || p < e->length)) return -LS_REASON_LIMIT;
            break;
        case R_RUN:
        case R_DEAD:
            if (p >= g->end) {
                *why = LS_REASON_TRUNCATED;
                return 256;
            }
            if (g->end == UINT64_MAX && p >= g->start - g->q) return g->kind == R_DEAD ? -LS_REASON_TRUNCATED : -WAIT;
            inside = true;
            break;
        default:
            break;
        }
    }
    e->endrg = LS_NONE;
    *why = LS_REASON_TRUNCATED;
    if (p < e->length) return e->base[p];
    if (e->ended) return inside ? -LS_REASON_TRUNCATED : 256;
    if (p < e->size) return -WAIT;
    if (e->ustart != UINT64_MAX || p - (e->pos - e->pinned) >= e->size) return -LS_REASON_LIMIT;
    return -WAIT;                       /* ls_step's end slides the bytes passed out to make room */
}

/* Whether the byte at p is there to read; if it isn't, the parse fails as
 * needing it does, or waits for it. */
static bool there(engine *e, uint64_t p) {
    uint32_t why;
    int t = token(e, p, &why);
    return (t >= 0 && t < 256) || fail(e, t < 0 ? (uint32_t)-t : why, p);
}

/* The parse needs the next n bytes. It reads none until all are there, so
 * a stream waits, and it fails where the first missing one is. */
static bool need(engine *e, uint64_t n) {
    while (n > e->lim - e->pos) {
        if (!there(e, e->lim)) return false;
    }
    return true;
}

/* In a stream, the next n bytes must be there, or what's there instead
 * known, before a literal reads them: so it reads each once. */
static bool ready(engine *e, uint64_t n) {
    uint32_t why;
    int t = 0;
    while (n > e->lim - e->pos && t >= 0 && t < 256) t = token(e, e->lim, &why);
    return t != -WAIT || fail(e, WAIT, e->lim);
}

/* The next n bytes must be the literal w, ASCII case-insensitive when
 * `icase`, or with w NULL each the byte `fill`, or any byte for
 * LSF_ANY_BYTE. A wrong byte is MISMATCH where it is. A stream waits
 * where the bytes run out, with those before read: PAD and ALIGN work out
 * from the position what's left. */
static bool expect(engine *e, const uint8_t *w, uint64_t n, uint32_t fill, bool icase) {
    for (uint64_t done = 0;;) {
        uint64_t have = e->lim - e->pos, k = n - done < have ? n - done : have;
        for (uint64_t i = 0; i < k; i++) {
            uint8_t b = e->base[e->pos + i], want = w != NULL ? w[done + i] : (uint8_t)fill;
            if (b != want && (w != NULL || fill != LSF_ANY_BYTE) && !(icase && lower(b) == lower(want))) {
                e->pos += i;
                return fail(e, LS_REASON_MISMATCH, e->pos);
            }
        }
        e->pos += k;
        done += k;
        if (done == n) return true;
        if (!there(e, e->pos)) return false;
    }
}

/* An unsigned integer of w bytes, little-endian or not. */
static uint64_t read_uint(engine *e, uint32_t w, bool little) {
    uint64_t v = 0;
    for (uint32_t i = 0; i < w; i++) {
        uint8_t b = e->base[e->pos + i];
        v = little ? v | (uint64_t)b << (8 * i) : v << 8 | b;
    }
    e->pos += w;
    return v;
}

/* A repetition at its most: with the next byte in `more`, one that could
 * start another but not what follows, COUNT. With `more` empty, nothing is
 * looked at. */
static bool at_most(engine *e, const uint8_t *more) {
    uint32_t why;
    if (empty(more)) return true;
    int t = token(e, e->pos, &why);
    if (t < 0) return fail(e, (uint32_t)-t, e->pos);
    return t == 256 || !has(more, (uint32_t)t) || fail(e, LS_REASON_COUNT, e->pos);
}

static uint32_t digit(uint32_t b) {
    return b - '0' < 10 ? b - '0' : (b | 32) - 'a' < 6 ? (b | 32) - 'a' + 10 : 99;
}

/* SCAN and NUM: min to max bytes of `class`, or with `base` digits whose
 * value goes in *value: past 2^64-1 at the digit that overflows, ARITH.
 * Below min, the next byte must be one; from min on, the run stops at any
 * other, or at the region's end. It goes on from n bytes, of value *value,
 * that it read before a stream waited, and keeps them in `part` when it
 * waits again. */
static bool run_of(engine *e, const uint8_t *class, uint32_t base, const uint8_t *more, uint64_t min, uint64_t max,
                   uint64_t n, uint64_t *value) {
    uint64_t x = *value;
    uint32_t why, d;
    int t;
    do {
        if (class != NULL) {
            while (n < max && e->pos < e->lim && has(class, e->base[e->pos])) {
                e->pos++;
                n++;
            }
        } else {
            while (n < max && e->pos < e->lim && (d = digit(e->base[e->pos])) < base) {
                if (__builtin_mul_overflow(x, base, &x) || __builtin_add_overflow(x, d, &x)) {
                    return fail(e, LS_REASON_ARITH, e->pos);
                }
                e->pos++;
                n++;
            }
        }
        t = n == max ? 0 : token(e, e->pos, &why);    /* past `lim`, more bytes may have come */
    } while (n < max && t >= 0 && t < 256 && (class != NULL ? has(class, (uint32_t)t) : digit((uint32_t)t) < base));
    *value = x;
    bool ok = n == max ? at_most(e, more)
            : (n >= min && t >= 0) || fail(e, t < 0 ? (uint32_t)-t : t == 256 ? why : LS_REASON_MISMATCH, e->pos);
    if (!ok) {
        e->part[0] = n;
        e->part[1] = x;
    }
    return ok;
}

/* A count's or bound's operand: LSF_NONE32 is none. */
static uint64_t bound(uint32_t v) { return v == LSF_NONE32 ? UINT64_MAX : v; }

/* A length of n from here must fit in the innermost region: past a
 * length's end it's REGION, past the unit's limit LIMIT, at its start. */
static bool fits(engine *e, uint64_t n) {
    const region *g = &e->rg[e->nrg - 1];
    if (n <= g->end - e->pos) return true;
    return fail(e, g->kind == R_LIMIT ? LS_REASON_LIMIT : LS_REASON_REGION, e->pos);
}

/* Where the innermost region ends, for REST and LEFT: a length's or an
 * as's end, or at a unit's own level, the input's, which a unit parsed
 * alone waits for until it ends or fills the window. lsc puts neither at
 * a unit's own level in a protocol, where it's REGION. */
static bool region_end(engine *e, uint64_t *end) {
    const region *g = &e->rg[e->nrg - 1];
    *end = g->kind != R_LIMIT ? g->end : e->length;
    if (g->kind != R_LIMIT || e->ended || (!e->protocol && e->length >= e->size)) return true;
    return fail(e, e->protocol ? LS_REASON_REGION : WAIT, e->pos);
}

static void push_region(engine *e, uint64_t start, uint64_t end, uint32_t kind) {
    PROVEN(e->nrg < e->room[LS_STACK_REGIONS]);
    e->rg[e->nrg++] = (region){ .start = start, .end = end, .kind = (uint16_t)kind };
    limits(e);
}

/* The first place the delimiter on top of the matcher stack occurs, from
 * x bytes on with q of it matched, whole, inside what's around: each byte
 * looked at once. Where a stream's bytes run out, it keeps x and q in
 * `part` and waits; reaching the end first fails as needing a byte there
 * does. */
static bool search(engine *e, uint64_t x, uint32_t q, uint64_t *found) {
    const delim *d = &e->dl[e->ndl - 1];
    for (x += e->pos;; x++) {
        if (x >= e->lim && !there(e, x)) {
            e->part[0] = x - e->pos;
            e->part[1] = q;
            return false;
        }
        uint8_t b = e->base[x];
        while (q > 0 && d->bytes[q] != b) q = d->next[q - 1];
        if (d->bytes[q] == b) q++;
        if (q == d->length) {
            *found = x + 1 - d->length;
            return true;
        }
    }
}

/* --- Values -------------------------------------------------------------------------- */

/* Push field i of the record at `base` as the expression stack holds it:
 * an integer widened by its sign, a float's bits, a span or a list, a
 * pointer to a record or variant with its TYPE, an optional as its holder
 * and presence FIELD. A frame's field is a slot already. */
static slot load(const engine *e, const uint8_t *base, uint32_t i) {
    const uint8_t *at = base + foff(e, i);
    uint32_t t = ftype(e, i);
    slot s = { 0 };
    switch (fkind(e, i)) {
    case LSF_K_U8:   s.u = at[0]; break;
    case LSF_K_U16:  s.u = r16(at); break;
    case LSF_K_U32:
    case LSF_K_F32:  s.u = r32(at); break;
    case LSF_K_U64:
    case LSF_K_I64:
    case LSF_K_F64:  s.u = r64(at); break;
    case LSF_K_I8:   s.u = (uint64_t)(int64_t)(int8_t)at[0]; break;
    case LSF_K_I16:  s.u = (uint64_t)(int64_t)(int16_t)r16(at); break;
    case LSF_K_I32:  s.u = (uint64_t)(int64_t)(int32_t)r32(at); break;
    case LSF_K_BOOL: s.u = at[0] != 0; break;
    case LSF_K_LIST:
        __builtin_memcpy(&s, at, 16);
        s.n = (uint32_t)s.n | (uint64_t)t << 32;
        break;
    case LSF_K_SPAN:
    case LSF_K_OPTIONAL: __builtin_memcpy(&s, at, 16); break;
    case LSF_K_POINTER:
        __builtin_memcpy(&s.p, at, sizeof s.p);
        s.n = t;
        break;
    case LSF_K_INLINE:
        s.p = at;
        s.n = tkind(e, t) == LSF_T_OPTIONAL ? tfirst(e, t) : t;
        break;
    case LSF_K_PRESENCE:
        s.p = base;
        s.n = i;
        break;
    default:
        break;
    }
    return s;
}

/* Write `s` into field i of the record at `base`, as SET does: an integer
 * at its width, a list without its TYPE, a record or variant held whole
 * copied with memmove's semantics, an optional's presence and, when
 * present, its value. Rule 5 says `s` has the field's kind and type, and
 * that a pointer field is never SET. */
static void store(const engine *e, uint8_t *base, uint32_t i, slot s) {
    uint8_t *at = base + foff(e, i);
    uint8_t k = fkind(e, i);
    uint32_t t = ftype(e, i);
    if (k == LSF_K_INLINE && tkind(e, t) == LSF_T_OPTIONAL) {
        k = LSF_K_PRESENCE;
        base = at;
        i = tfirst(e, t);
        at = base + foff(e, i);
    }
    switch (k) {
    case LSF_K_PRESENCE: {
        /* Its value is a value kind, not an optional (rule 2, and rule 4
         * pushes none of an optional's optional), so this goes one deep. */
        bool present = s.p[foff(e, (uint32_t)s.n)] != 0;
        *at = present;
        if (present) store(e, base, i + 1, load(e, s.p, (uint32_t)s.n + 1));
        return;
    }
    case LSF_K_INLINE:  __builtin_memmove(at, s.p, tsize(e, t)); return;
    case LSF_K_LIST:
        s.n = (uint32_t)s.n;    /* the count, without the TYPE the stack keeps */
        __builtin_memcpy(at, &s, 16);
        return;
    case LSF_K_SPAN:    __builtin_memcpy(at, &s, 16); return;
    case LSF_K_BOOL:    *at = s.u != 0; return;
    default:            __builtin_memcpy(at, &s.u, kind_width[k]); return;
    }
}

/* Room for `size` bytes, zeroed: in the output area, or on the
 * construction stack, 8-aligned and a multiple of 8 either way. */
static uint8_t *above(engine *e, uint64_t size) {
    uint64_t n = round8(size);
    if (n > (uint64_t)(e->cons - e->out)) return fail(e, LS_REASON_MEMORY, e->pos), NULL;
    uint8_t *p = e->out;
    e->out += n;
    __builtin_memset(p, 0, n);
    return p;
}

static uint8_t *below(engine *e, uint64_t size) {
    uint8_t *top = e->cons - ((uintptr_t)e->cons & 7);
    uint64_t n = round8(size);
    if (n > (uint64_t)(top - e->out)) return fail(e, LS_REASON_MEMORY, e->pos), NULL;
    e->cons = top - n;
    __builtin_memset(e->cons, 0, n);
    return e->cons;
}

static void push_level(engine *e, uint8_t *p, uint8_t *cons, uint32_t type, uint32_t kind) {
    PROVEN(e->nlv < e->room[LS_STACK_LEVELS]);
    e->lv[e->nlv++] = (level){ p, cons, 0, type, kind };
}

/* A list's element i, as the expression stack holds it. */
static slot element(const engine *e, slot list, uint64_t i) {
    uint32_t field = tfirst(e, (uint32_t)(list.n >> 32));
    return load(e, list.p + i * fwidth(e, field), field);
}

/* The key UNIQUE compares element i by: the element, or its field `key`. */
static slot key_of(const engine *e, slot list, uint64_t i, uint32_t key) {
    slot s = element(e, list, i);
    return key == LSF_IT ? s : load(e, s.p, key);
}

static int compare(slot a, slot b, bool span, bool icase) {
    if (!span) return a.u < b.u ? -1 : a.u > b.u;
    for (uint64_t i = 0; i < a.n && i < b.n; i++) {
        uint8_t x = icase ? lower(a.p[i]) : a.p[i], y = icase ? lower(b.p[i]) : b.p[i];
        if (x != y) return x < y ? -1 : 1;
    }
    return a.n < b.n ? -1 : a.n > b.n;
}

/* UNIQUE: whether no two elements share a key. It heap-sorts the
 * elements' numbers in the room between the output area and the
 * construction stack, 4 bytes an element, so it takes n log n comparisons
 * and nothing that stays; lsc's bound doesn't count that room, so without
 * it, it compares each pair. */
static bool unique(engine *e, slot list, uint32_t key, bool icase, bool *distinct) {
    uint64_t n = (uint32_t)list.n;
    uint32_t field = tfirst(e, (uint32_t)(list.n >> 32));
    *distinct = true;
    if (n < 2) return true;
    bool pointer = fkind(e, field) == LSF_K_POINTER, span = fkind(e, key == LSF_IT ? field : key) == LSF_K_SPAN;
    for (uint64_t i = 0; pointer && i < n; i++) {
        if (element(e, list, i).p == NULL) return fail(e, LS_REASON_CHECK, e->pos);
    }
    for (uint64_t i = 0; n * 4 > (uint64_t)(e->cons - e->out) && i < n && *distinct; i++) {
        for (uint64_t j = i + 1; j < n && *distinct; j++) {
            *distinct = compare(key_of(e, list, i, key), key_of(e, list, j, key), span, icase) != 0;
        }
    }
    if (n * 4 > (uint64_t)(e->cons - e->out)) return true;
    uint32_t *at = (uint32_t *)(void *)e->out;
    for (uint64_t i = 0; i < n; i++) at[i] = (uint32_t)i;
    for (uint64_t end = n, k = n / 2;;) {
        if (k > 0) {
            k--;                        /* building the heap */
        } else if (--end > 0) {
            uint32_t top = at[0];       /* the largest goes last */
            at[0] = at[end];
            at[end] = top;
        } else {
            break;
        }
        for (uint64_t i = k, c; (c = 2 * i + 1) < end; i = c) {
            bool right = c + 1 < end;
            if (right && compare(key_of(e, list, at[c], key), key_of(e, list, at[c + 1], key), span, icase) < 0) c++;
            if (compare(key_of(e, list, at[i], key), key_of(e, list, at[c], key), span, icase) >= 0) break;
            uint32_t x = at[i];
            at[i] = at[c];
            at[c] = x;
        }
    }
    for (uint64_t i = 1; i < n && *distinct; i++) {
        *distinct = compare(key_of(e, list, at[i - 1], key), key_of(e, list, at[i], key), span, icase) != 0;
    }
    return true;
}

static uint64_t reflect(uint64_t x, uint32_t bits) {
    uint64_t y = 0;
    for (uint32_t i = 0; i < bits; i++) y = y << 1 | (x >> i & 1);
    return y;
}

/* CRC by the model at TABLE record t: its constants, then 256 entries,
 * the register after a byte fed to a register of 0, reflected and
 * right-aligned for a reflected input, else left-aligned in 64 bits. */
static uint64_t crc(const engine *e, uint32_t t, slot s) {
    const uint8_t *m = rec(e, LSF_TABLE, t), *table = m + LSF_TABLE_SIZE;
    uint32_t width = m[0];
    uint64_t mask = width == 64 ? UINT64_MAX : ((uint64_t)1 << width) - 1, init = r64(m + 8) & mask, reg;
    if (m[1]) {
        reg = reflect(init, width);
        for (uint64_t i = 0; i < s.n; i++) reg = reg >> 8 ^ r64(table + 8 * ((reg ^ s.p[i]) & 0xff));
        if (!m[2]) reg = reflect(reg, width);
    } else {
        reg = init << (64 - width);
        for (uint64_t i = 0; i < s.n; i++) reg = reg << 8 ^ r64(table + 8 * ((reg >> 56 ^ s.p[i]) & 0xff));
        reg >>= 64 - width;
        if (m[2]) reg = reflect(reg, width);
    }
    return (reg ^ r64(m + 16)) & mask;
}

/* --- Control ----------------------------------------------------------------------- */

static block *push_block(engine *e, uint8_t op, uint32_t start, uint32_t after) {
    PROVEN(e->nbk < e->room[LS_STACK_BLOCKS]);
    block *k = &e->bk[e->nbk++];
    *k = (block){ .op = op, .start = start, .after = after };
    return k;
}

/* Where a REP goes after n passes: its body, or past it once the
 * repetition ends. From `min` passes on, it goes on while the next byte is
 * in its class `go`; at `max` it ends, checking `more`. It changes nothing
 * when it fails or waits, so the instruction can run again. */
static uint32_t repeat(engine *e, block *k, uint64_t n) {
    uint32_t why;
    if (n == k->max) {
        if (!at_most(e, class_of(e, k->more))) return 0;
        e->nbk--;
        return k->after;
    }
    if (n >= k->min) {
        int t = token(e, e->pos, &why);
        if (t < 0) return fail(e, (uint32_t)-t, e->pos), 0;
        if (t == 256 || !has(class_of(e, k->go), (uint32_t)t)) {
            e->nbk--;
            return k->after;
        }
    }
    k->n = n;
    k->from = e->pos;
    return k->start;
}

/* Body `i` of the `n` whose lengths are at `lens`: where it starts, and
 * where the construct ends. */
static uint32_t body(const engine *e, uint32_t lens, uint32_t n, uint32_t i, uint32_t *after) {
    uint32_t at = lens + 4 * n, start = 0;
    for (uint32_t j = 0; j < n; j++) {
        if (j == i) start = at;
        at += r32(e->code + lens + 4 * j);
    }
    *after = at;
    return start;
}

/* The innermost QUERY or FOLD, whose element, byte, accumulator or index
 * IT, ACC and INDEX push. Rule 4: there is one in the function. */
static block *query(engine *e) {
    uint32_t i = e->nbk;
    while (e->bk[--i].op != LSF_OP_QUERY && e->bk[i].op != LSF_OP_FOLD) continue;
    return &e->bk[i];
}

/* Whether an instruction is an expression's: those don't end the
 * expression, so the as frames it holds stay (rule 9). */
static bool expression(uint8_t op) {
    return op == LSF_OP_END || op == LSF_OP_PARAM || op == LSF_OP_IF || op == LSF_OP_AS || op == LSF_OP_GET ||
           op == LSF_OP_MATCHED || op == LSF_OP_LEFT || (op >= LSF_OP_CONST && op <= LSF_OP_VALUE_OF);
}

/* How many parameters the function of FUNC record r takes: its frame's fields. */
static uint32_t params_of(const engine *e, const uint8_t *r) {
    uint32_t t = r16(r + 12);
    return t == LSF_NONE16 ? 0 : r32(rec(e, LSF_TYPE, t) + 12);
}

/* CALL and AS: function g starts, its arguments the top of the expression
 * stack, and builds in the current record, or in `built`. */
static void call(engine *e, uint32_t g, uint32_t ret, uint8_t *built) {
    const uint8_t *r = rec(e, LSF_FUNC, g);
    uint32_t n = params_of(e, r);
    PROVEN(e->nfr < e->room[LS_STACK_FRAMES]);
    e->fr[e->nfr++] = (frame){ .func = g, .ret = ret, .params = e->nsl - n, .levels = e->nlv, .built = built,
                               .base = e->base, .pos = e->pos };
    if (built != NULL) {
        push_level(e, built, NULL, r16(r + 14), L_ENTRY);
    } else if (r[19] == LSF_RESULT_CURRENT || r[19] == LSF_RESULT_OPTIONAL) {
        level top = e->lv[e->nlv - 1];
        push_level(e, top.p, NULL, top.type, L_ENTRY);
    }
}

/* --- Streams ------------------------------------------------------------------------- */

/* The stream stops with an event, and goes on from e->pc at the next step. */
static bool emit(engine *e, uint32_t kind, uint32_t id, const void *value, const uint8_t *data, uint64_t length) {
    e->event = (ls_event){ .kind = kind, .id = id, .value = value, .data = { data, (size_t)length } };
    return false;
}

/* The output area goes back to `mark`. What it held is filled with 0xCC in
 * builds without NDEBUG, so that a value used after its release shows (G8). */
static void give_back(engine *e, uint8_t *mark) {
#ifndef NDEBUG
    __builtin_memset(mark, 0xCC, (size_t)(e->out - mark));
#endif
    e->out = mark;
}

/* Ends the blocks from k up, as k's END or a BREAK out of it does: the
 * units bound since k began are released, the latest first, and each
 * delivered one stops the stream with LS_RELEASE, the instruction to run
 * again for the rest; then the output area goes back to where k began. */
static bool unwind(engine *e, block *k) {
    while (e->nun > k->n) {
        binding *b = &e->un[--e->nun];
        e->pinned = b->low;
        e->gaps = b->gaps;
        if (b->delivered) return emit(e, LS_RELEASE, b->unit, b->value, NULL, 0);
    }
    give_back(e, k->cons);
    e->nbk = (uint32_t)(k - e->bk);
    return true;
}

/* Moves the unread bytes down to the end of the pinned ones, outside a
 * unit, so the window has room after them (docs/vm.md, Memory). An offset
 * in the stream that would pass 2^64 - 1 fails with LIMIT. */
static bool slide(engine *e) {
    uint64_t k = e->pos - e->pinned;
    if (k > UINT64_MAX - e->size - e->origin) return fail(e, LS_REASON_LIMIT, e->pos);
    __builtin_memmove(e->window + e->pinned, e->window + e->pos, (size_t)(e->length - e->pos));
    e->origin += k;
    e->pos -= k;
    e->length -= k;
    for (uint32_t i = 1; i < e->nrg; i++) {     /* searches' regions, above the input's */
        e->rg[i].start -= k;
        if (e->rg[i].end != UINT64_MAX) e->rg[i].end -= k;
    }
    refresh(e);
    return true;
}

/* Before a unit of `limit` starts in a protocol, the bytes passed since the
 * pinned ones end (the gap) slide out when they're as many as the unread,
 * which copies no more than was passed, or when they're more than half of
 * what the window spares for gaps, which a let pins below it. The window
 * spares what it holds beyond lsc's bound for the bytes in use, at least
 * the room lsc adds, which is at least the largest limit of a unit
 * started; so the gaps fit, and each byte is copied a bounded number of
 * times (G2). */
static bool make_room(engine *e, uint64_t limit) {
    uint64_t gap = e->pos - e->pinned, room;
    if (limit > e->most) e->most = limit;
    room = e->most > UINT64_MAX - e->size ? UINT64_MAX : e->size + e->most;
    room = room > e->bound ? room - e->bound : 0;
    return gap == 0 || (gap < e->length - e->pos && gap <= (room - e->gaps) / 2) || slide(e);
}

/* RUN and RUN_UNTIL at `at`, or the start at 0: protocol p runs, its
 * arguments on the expression stack and its variables after them, 0 until
 * set. Gives where its code starts. */
static uint32_t enter(engine *e, uint32_t p, uint32_t at) {
    const uint8_t *r = rec(e, LSF_PROTO, p);
    uint32_t g = r32(r), vars = r32(r + 4);
    call(e, g, at, NULL);
    for (uint32_t i = vars == LSF_NONE32 ? 0 : r32(rec(e, LSF_TYPE, vars) + 12); i > 0; i--) {
        PROVEN(e->nsl < e->room[LS_STACK_SLOTS]);
        e->sl[e->nsl++] = (slot){ .u = 0 };
    }
    return r32(rec(e, LSF_FUNC, g));
}

/* The unit a protocol bound as `var`, the latest: rule 10 says the call
 * running bound it, and units its callees bound are released at their
 * scopes' ends. */
static binding *binding_of(engine *e, uint32_t var) {
    uint32_t i = e->nun;
    while (i-- > 0 && e->un[i].var != var) continue;
    PROVEN(i < e->nun);
    return &e->un[i];
}

/* What ends a protocol called by RUN or RUN_UNTIL at `at`, and data until
 * and skip until: for run until and the untils, the end of the search's
 * own region, the innermost, which is where its delimiter starts. */
static bool at_own_end(engine *e) {
    uint32_t why;
    int t = token(e, e->pos, &why);
    if (t == 256 && e->endrg == e->nrg - 1) return true;
    return fail(e, t < 0 ? (uint32_t)-t : t == 256 ? why : LS_REASON_MISMATCH, e->pos);
}

/* No byte follows: where a protocol started ends, and `end`. */
static bool at_input_end(engine *e) {
    uint32_t why;
    int t = token(e, e->pos, &why);
    return t == 256 || (t < 0 && t != -WAIT) || fail(e, t == -WAIT ? WAIT : LS_REASON_MISMATCH, e->pos);
}

/* A unit that UNIT or DISCARD at `at` ran has returned to the protocol:
 * `in`'s region must end where it does, and its limit closes. A let binds
 * the value and pins its bytes; a skip gives back its output area. Gives
 * the instruction after, or 0 when it fails. */
static uint32_t unit_done(engine *e, uint32_t at) {
    bool discard = e->code[at] == LSF_OP_DISCARD;
    if (e->code[at + 4 - discard] != 0) {
        if (e->pos != e->rg[e->nrg - 1].end) return fail(e, LS_REASON_REGION, e->pos), 0;
        e->nrg--;
    }
    e->nrg--;
    if (discard) {
        give_back(e, e->umark);
    } else {
        PROVEN(e->nun < e->room[LS_STACK_UNITS]);
        e->un[e->nun++] = (binding){ .value = e->value, .low = e->pinned, .gaps = e->gaps, .unit = e->unit,
                                     .var = e->code[at + 3] };
        e->gaps += e->ustart - e->pinned;
        e->pinned = e->pos;
    }
    e->unit = LS_NONE;
    e->ustart = UINT64_MAX;
    e->depth = e->max_depth = 0;
    limits(e);
    return at + 5 - discard;
}

/* --- The loop ------------------------------------------------------------------------ */

/* Each instruction's size, its opcode and operands (lsf.h's LSF_OPS); 0
 * for those with bodies, which say where to go next themselves. */
static const uint8_t op_size[LSF_OPCODES] = {
    1, 3, 2, 1, 0, 0, 0, 0, 0, 2, 3, 3, 13, 12, 2, 1,
    1, 1, 1, 1, 7, 1, 1, 18, 1, 3, 2, 1, 1, 3, 3, 3,
    4, 5, 3, 3, 1, 3, 1, 1, 1, 10, 1, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 3, 3, 3,
    2, 2, 1, 1, 1, 1, 1, 1, 3, 0, 1, 4, 3, 3, 0, 1,
    1, 3, 2, 1, 3, 3, 1, 1, 0, 5, 4, 2, 2, 1, 1, 1,
    1, 1, 3, 0, 3, 1, 7, 2, 2, 1, 15,
};

#define POP()  (e->sl[--e->nsl])
#define TOP(i) (e->sl[e->nsl - 1 - (i)])
#define PUSH(v) do {                                    \
        slot pushed_ = (v);                             \
        PROVEN(e->nsl < e->room[LS_STACK_SLOTS]);       \
        e->sl[e->nsl++] = pushed_;                      \
    } while (0)
#define OK(x)  do { if (!(x)) goto stop; } while (0)
#define U8(o)  (code[at + (o)])
#define U16(o) r16(code + at + (o))
#define U32(o) r32(code + at + (o))
#define U64(o) r64(code + at + (o))

static slot number(uint64_t u) { return (slot){ .u = u }; }

static slot span(const uint8_t *p, uint64_t n) {
    slot s;
    s.p = p;
    s.n = n;
    return s;
}

/* Runs the code from `pc` until the function started returns, the parse
 * fails, or a stream stops: for input, at an input instruction, which runs
 * again with what it had done in `part`; or with an event. Every
 * instruction that can stop either changes nothing first, or keeps what it
 * did where it runs again from: popped values are popped once it's done. */
static void run(engine *e, uint32_t pc) {
    const uint8_t *code = e->code;
    uint64_t part0 = e->part[0], part1 = e->part[1];
    e->part[0] = e->part[1] = 0;
    for (;;) {
        uint32_t at = pc;
        uint8_t op = code[at];
        e->at = at;
        pc = at + op_size[op];          /* the next instruction, unless the construct says otherwise */
        frame *fr = &e->fr[e->nfr - 1];
        if (fr->pend != NULL && !expression(op)) {
            e->cons = fr->pend;         /* the expression is done: its as frames go */
            fr->pend = NULL;
        }
        switch (op) {

        /* --- control --- */

        case LSF_OP_END: {
            block *k = &e->bk[e->nbk - 1];
            switch (k->op) {
            case LSF_OP_REP:
                if (k->n + 1 < k->max && e->pos == k->from) OK(fail(e, LS_REASON_COUNT, e->pos));
                OK(pc = repeat(e, k, k->n + 1));
                continue;
            case LSF_OP_SCOPE:
                pc = at;
                OK(unwind(e, k));
                pc = k->after;
                continue;
            case LSF_OP_LOOP:           /* rule 6 says each pass reads a byte; checked anyway */
                OK(e->origin + e->pos != k->from || fail(e, LS_REASON_COUNT, e->pos));
                k->from = e->origin + e->pos;
                pc = k->start;
                continue;
            case LSF_OP_RUN_UNTIL: {    /* the delimiter is worked out: its region, and the run */
                uint32_t run_at = k->start - 7;
                e->nbk--;
                push_region(e, e->pos, UINT64_MAX, R_RUN);
                e->rg[e->nrg - 1].d = e->ndl - 1;
                refresh(e);
                pc = enter(e, r16(code + run_at + 1), run_at);
                continue;
            }
            case LSF_OP_QUERY: {
                bool yes = POP().u != 0;
                e->cons = k->cons;
                if (fr->pend != NULL && fr->pend <= k->cons) fr->pend = NULL;
                k->from += yes;
                if (yes && k->kind == LSF_Q_ANY) {
                    k->n = k->max;
                } else if (yes && k->kind == LSF_Q_FIND) {
                    k->b = element(e, k->a, k->n);
                    k->n = k->max;
                    k->from = 1;
                } else {
                    k->n++;
                }
                if (k->n < k->max) {
                    pc = k->start;
                    continue;
                }
                e->nbk--;
                if (k->kind == LSF_Q_FIND && k->from == 0) OK(fail(e, LS_REASON_CHECK, e->pos));
                PUSH(k->kind == LSF_Q_COUNT ? number(k->from) : k->kind == LSF_Q_FIND ? k->b
                     : number(k->kind == LSF_Q_ANY ? k->from > 0 : k->from == k->max));
                pc = k->after;
                continue;
            }
            case LSF_OP_FOLD:
                k->b = POP();
                e->cons = k->cons;
                if (fr->pend != NULL && fr->pend <= k->cons) fr->pend = NULL;
                if (++k->n < k->max) {
                    pc = k->start;
                    continue;
                }
                e->nbk--;
                PUSH(k->b);
                pc = k->after;
                continue;
            default:                    /* ALT, IF, SWITCH: past the bodies */
                e->nbk--;
                pc = k->after;
                continue;
            }
        }
        case LSF_OP_CALL: {
            uint32_t g = U16(1);
            if (rec(e, LSF_FUNC, g)[18] == LSF_FN_RULE) {
                if (e->max_depth != 0 && e->depth + 1 > e->max_depth) {
                    fail(e, LS_REASON_DEPTH, e->pos);
                    e->error.rule = r16(rec(e, LSF_FUNC, g) + 16);
                    goto stop;
                }
                e->depth++;
            }
            call(e, g, at + 3, NULL);
            pc = r32(rec(e, LSF_FUNC, g));
            continue;
        }
        case LSF_OP_AS: {
            uint32_t g = U16(1);
            const uint8_t *r = rec(e, LSF_FUNC, g);
            uint32_t n = params_of(e, r);
            slot s = TOP(n);            /* the span, below the arguments, which move down over it */
            __builtin_memmove(&TOP(n), &TOP(n - 1), (size_t)n * sizeof(slot));
            e->nsl--;
            uint8_t *built = NULL;
            if (r[19] == LSF_RESULT_CURRENT) {
                uint8_t *before = e->cons;
                OK(built = below(e, tsize(e, r16(r + 14))));
                if (fr->pend == NULL) fr->pend = before;
            }
            call(e, g, at + 3, built);
            if (e->as_depth++ == 0) e->as_pos = e->pos;
            e->base = s.p != NULL ? s.p : (const uint8_t *)"";    /* an unset span is {NULL, 0} */
            e->pos = 0;
            push_region(e, 0, s.n, R_AS);
            pc = r32(r);
            continue;
        }
        case LSF_OP_PARAM: PUSH(e->sl[fr->params + U8(1)]); continue;
        case LSF_OP_RET: {
            const uint8_t *r = rec(e, LSF_FUNC, fr->func);
            uint32_t ret = fr->ret;
            bool called = e->nfr > 1 && (r[18] == LSF_FN_UNIT || r[18] == LSF_FN_PROTOCOL);    /* by a protocol */
            if (e->nfr == 1 && r[18] == LSF_FN_UNIT) {
                /* All the bytes it's given: a byte after it is one it doesn't allow. */
                OK((e->pos == e->length || fail(e, LS_REASON_MISMATCH, e->pos)) && (e->ended || fail(e, WAIT, e->pos)));
            }
            if (e->nfr == 1 && r[18] == LSF_FN_PROTOCOL) OK(at_input_end(e));
            if (called && code[ret] == LSF_OP_RUN_UNTIL) OK(at_own_end(e));
            if (r[18] == LSF_FN_AS) {
                OK(e->pos == e->rg[e->nrg - 1].end || fail(e, LS_REASON_REGION, e->pos));
                e->nrg--;
                e->as_depth--;
                e->base = fr->base;
                e->pos = fr->pos;
                limits(e);
            }
            if (r[19] == LSF_RESULT_PUSH) {
                e->sl[fr->params] = TOP(0);
                e->nsl = fr->params + 1;
            } else {
                e->nsl = fr->params;
            }
            e->nlv = fr->levels;
            e->depth -= r[18] == LSF_FN_RULE;
            pc = ret;
            if (fr->built != NULL) {
                uint32_t t = r16(r + 14);
                slot s = span(fr->built, tkind(e, t) == LSF_T_OPTIONAL ? tfirst(e, t) : t);
                e->nfr--;
                PUSH(s);
                continue;
            }
            if (--e->nfr == 0) {        /* what was started is done: a unit read alone gives its value */
                e->done = true;
                if (e->stream && r[18] == LSF_FN_UNIT) emit(e, LS_VALUE, e->unit, e->value, NULL, 0);
                return;
            }
            if (called && r[18] == LSF_FN_UNIT) {
                OK(pc = unit_done(e, ret));
            } else if (called && code[ret] == LSF_OP_RUN_UNTIL) {
                e->nrg--;               /* the run's region, and its delimiter */
                e->ndl--;
                refresh(e);
                pc = ret + 7 + r32(code + ret + 3);
            } else if (called) {
                pc = ret + 3;
            }
            continue;
        }
        case LSF_OP_REP: {
            uint32_t min = U32(5);
            block *k = push_block(e, op, at + 17, at + 17 + U32(13));
            k->go = (uint16_t)U16(1);
            k->more = (uint16_t)U16(3);
            k->min = k->max = min == LSF_COUNT_POP ? TOP(0).u : min;
            if (min != LSF_COUNT_POP) k->max = bound(U32(9));
            if ((pc = repeat(e, k, 0)) == 0) {
                e->nbk -= e->waiting;   /* to push it again */
                goto stop;
            }
            e->nsl -= min == LSF_COUNT_POP;
            continue;
        }
        case LSF_OP_ALT: {
            uint32_t why, after, depth = U16(5);
            uint64_t p = e->pos + depth;
            int t = token(e, p, &why);
            if (t < 0) OK(fail(e, (uint32_t)-t, p));
            uint32_t k = t == 256 ? U8(4) : rec(e, LSF_TABLE, U16(1))[t];
            if (k == 0xff) OK(fail(e, t == 256 ? why : LS_REASON_MISMATCH, p));
            pc = body(e, at + 7, U8(3), k, &after);
            push_block(e, op, pc, after);
            continue;
        }
        case LSF_OP_SWITCH: {
            uint64_t v = POP().u;
            uint32_t keys = U32(1), n = U16(5), lo = 0, hi = n, after;
            while (lo < hi) {           /* the first key not below v */
                uint32_t mid = lo + (hi - lo) / 2;
                if (r64(rec(e, LSF_KEYS, keys + 1 + mid)) < v) lo = mid + 1; else hi = mid;
            }
            if (lo == n || r64(rec(e, LSF_KEYS, keys + 1 + lo)) != v) {
                if (U8(7) == 0) OK(fail(e, LS_REASON_MISMATCH, e->pos));
                lo = n;
            }
            pc = body(e, at + 8, n + 1, lo, &after);
            push_block(e, op, pc, after);
            continue;
        }
        case LSF_OP_IF: {
            uint32_t then = at + 9, otherwise = then + U32(1);
            push_block(e, op, then, otherwise + U32(5));
            pc = POP().u != 0 ? then : otherwise;
            continue;
        }
        case LSF_OP_CHECK: OK(POP().u != 0 || fail(e, LS_REASON_CHECK, e->pos)); continue;

        /* --- input --- */

        case LSF_OP_LIT: {
            const uint8_t *r = rec(e, LSF_LIT, U16(1));
            OK(ready(e, r32(r + 4)) &&
               expect(e, e->b + e->f->off[LSF_LIT] + r32(r), r32(r + 4), 0, r32(r + 8) & LSF_LIT_ICASE));
            continue;
        }
        case LSF_OP_SCAN:
        case LSF_OP_SCAN_SET:
        case LSF_OP_NUM: {
            bool num = op == LSF_OP_NUM;
            uint64_t n = part0, x = part1, start = e->pos - n, min = U32(5 - num), max = bound(U32(9 - num));
            part0 = part1 = 0;
            if (min == LSF_COUNT_POP) min = max = TOP(0).u;
            OK(run_of(e, num ? NULL : class_of(e, U16(1)), num ? U8(1) : 0, class_of(e, U16(3 - num)), min, max, n, &x));
            e->nsl -= U32(5 - num) == LSF_COUNT_POP;
            if (op == LSF_OP_SCAN_SET) store(e, e->lv[e->nlv - 1].p, U16(13), span(e->base + start, e->pos - start));
            if (num) PUSH(number(x));
            continue;
        }
        case LSF_OP_INT: {
            uint32_t kind = U8(1), w = kind & 15, order = kind >> 6;
            uint64_t v = order == LSF_ORDER_POP ? TOP(0).u : 0;
            if (order == LSF_ORDER_POP) {
                OK(v == 1 || v == 2 || fail(e, LS_REASON_CHECK, e->pos));
                order = v == 1 ? LSF_ORDER_LITTLE : LSF_ORDER_BIG;
            }
            OK(need(e, w));
            e->nsl -= v != 0;
            PUSH(number(read_uint(e, w, order == LSF_ORDER_LITTLE)));
            continue;
        }
        case LSF_OP_BYTES:
        case LSF_OP_SKIP: {
            uint64_t n = TOP(0).u, start = e->pos;
            OK(fits(e, n) && need(e, n));
            e->pos += n;
            e->nsl--;
            if (op == LSF_OP_BYTES) PUSH(span(e->base + start, n));
            continue;
        }
        case LSF_OP_REST: {
            uint64_t start = e->pos, end;
            OK(region_end(e, &end) && need(e, end - start));
            e->pos = end;
            PUSH(span(e->base + start, end - start));
            continue;
        }
        case LSF_OP_MARK:
            PROVEN(e->nmk < e->room[LS_STACK_MARKS]);
            e->mk[e->nmk++] = e->pos;
            continue;
        case LSF_OP_SPAN: {
            uint64_t m = e->mk[--e->nmk];
            PUSH(span(e->base + m, e->pos - m));
            continue;
        }
        case LSF_OP_PAD:
        case LSF_OP_ALIGN: {            /* a multiple from the region's start, or the stream's */
            uint64_t n = U32(1), from = op == LSF_OP_PAD ? e->pos - e->rg[e->nrg - 1].start : e->origin + e->pos;
            if (n == 0) {
                n = TOP(0).u;
                OK(n != 0 || fail(e, LS_REASON_ARITH, e->pos));
            }
            OK(expect(e, NULL, (n - from % n) % n, U16(5), false));
            e->nsl -= U32(1) == 0;
            continue;
        }
        case LSF_OP_REGION:
        case LSF_OP_SIZED: {
            uint64_t n;
            if (op == LSF_OP_REGION) {
                n = POP().u;
            } else {
                uint32_t w = U8(1) & 15;
                OK(need(e, w));
                n = read_uint(e, w, U8(1) >> 6 == LSF_ORDER_LITTLE);
                OK((n >= U64(2) && n <= U64(10)) || fail(e, LS_REASON_REGION, e->pos));
            }
            OK(fits(e, n));
            push_region(e, e->pos, e->pos + n, R_LENGTH);
            continue;
        }
        case LSF_OP_REGION_END:
            OK(e->pos == e->rg[e->nrg - 1].end || fail(e, LS_REASON_REGION, e->pos));
            e->nrg--;
            limits(e);
            continue;
        case LSF_OP_AT_END: {
            uint32_t why;
            int t = token(e, e->pos, &why);
            OK(t == 256 || fail(e, t < 0 ? (uint32_t)-t : LS_REASON_MISMATCH, e->pos));
            continue;
        }
        case LSF_OP_DELIM: {
            uint32_t n = U8(1);
            uint64_t total = 0;
            for (uint32_t i = 0; i < n; i++) total += TOP(i).n < 257 ? TOP(i).n : 257;
            OK((total >= 1 && total <= 256) || fail(e, LS_REASON_CHECK, e->pos));
            PROVEN(e->ndl < e->room[LS_STACK_DELIMS]);
            delim *d = &e->dl[e->ndl++];
            d->length = 0;
            for (uint32_t i = n; i-- > 0;) {
                if (TOP(i).n > 0) __builtin_memcpy(d->bytes + d->length, TOP(i).p, TOP(i).n);    /* {NULL, 0} unset */
                d->length += (uint32_t)TOP(i).n;
            }
            e->nsl -= n;
            d->next[0] = 0;
            for (uint32_t i = 1, k = 0; i < d->length; i++) {
                while (k > 0 && d->bytes[i] != d->bytes[k]) k = d->next[k - 1];
                k += d->bytes[i] == d->bytes[k];
                d->next[i] = (uint16_t)k;
            }
            continue;
        }
        case LSF_OP_UNTIL:
        case LSF_OP_REGION_UNTIL: {
            uint64_t start = e->pos, end = 0, x = part0, q = part1;
            part0 = part1 = 0;
            OK(search(e, x, (uint32_t)q, &end));
            e->ndl--;
            if (op == LSF_OP_UNTIL) {
                e->pos = end;
                PUSH(span(e->base + start, end - start));
            } else {
                push_region(e, start, end, R_LENGTH);
            }
            continue;
        }

        /* --- building values --- */

        case LSF_OP_PLACE: {
            uint8_t *p;
            OK(p = above(e, tsize(e, U16(1))));
            e->value = p;
            push_level(e, p, NULL, U16(1), L_PLACE);
            continue;
        }
        case LSF_OP_FRAME: {
            uint8_t *before = e->cons, *p;
            OK(p = below(e, tsize(e, U16(1))));
            push_level(e, p, before, U16(1), L_FRAME);
            continue;
        }
        case LSF_OP_SET: store(e, e->lv[e->nlv - 1].p, U16(1), POP()); continue;
        case LSF_OP_GET: {
            uint32_t i = e->nlv, n = U8(1) + 1;
            while (n > 0) n -= e->lv[--i].kind != L_LIST;   /* depth counts records, not lists */
            PUSH(load(e, e->lv[i].p, U16(2)));
            continue;
        }
        case LSF_OP_TAG: {
            const level *l = &e->lv[e->nlv - 1];
            uint32_t tag = U16(3), o = foff(e, U16(1));
            __builtin_memcpy(l->p + o, &tag, 4);
            __builtin_memset(l->p + o + 4, 0, tsize(e, l->type) - o - 4);    /* the arms: a pointer in none */
            continue;
        }
        case LSF_OP_PRESENT: e->lv[e->nlv - 1].p[foff(e, U16(1))] = 1; continue;
        case LSF_OP_INTO: {
            uint32_t i = U16(1), t = ftype(e, i);
            uint8_t *p = e->lv[e->nlv - 1].p + foff(e, i), *q = p;
            if (fkind(e, i) == LSF_K_POINTER) {
                OK(q = above(e, tsize(e, t)));
                __builtin_memcpy(p, &q, sizeof q);
            } else {
                __builtin_memset(q, 0, tsize(e, t));
            }
            push_level(e, q, NULL, t, L_INTO);
            continue;
        }
        case LSF_OP_OUT:
            if (e->lv[e->nlv - 1].kind == L_FRAME) e->cons = e->lv[e->nlv - 1].cons;
            e->nlv--;
            continue;
        case LSF_OP_LIST: {
            uint8_t *before = e->cons;
            push_level(e, before - ((uintptr_t)before & 7), before, U16(1), L_LIST);
            continue;
        }
        case LSF_OP_ELEM: {
            level *l = &e->lv[e->nlv - 1];
            uint64_t size = fwidth(e, tfirst(e, l->type));
            OK((l->n < UINT32_MAX && (l->n + 1) * size <= (uint64_t)(l->p - e->out)) ||
               fail(e, LS_REASON_MEMORY, e->pos));
            e->cons = l->p - (l->n + 1) * size;
            __builtin_memset(e->cons, 0, size);
            push_level(e, e->cons, NULL, l->type, L_ELEM);
            continue;
        }
        case LSF_OP_ELEM_END:
            e->nlv--;
            e->lv[e->nlv - 1].n++;
            continue;
        case LSF_OP_LIST_END: {
            level *l = &e->lv[e->nlv - 1];
            uint64_t size = fwidth(e, tfirst(e, l->type)), total = l->n * size;
            OK(round8(total) <= (uint64_t)(l->p - total - e->out) || fail(e, LS_REASON_MEMORY, e->pos));
            for (uint64_t i = 0; i < l->n; i++) __builtin_memcpy(e->out + i * size, l->p - (i + 1) * size, size);
            slot s = span(l->n > 0 ? e->out : NULL, l->n | (uint64_t)l->type << 32);
            e->out += round8(total);
            e->cons = l->cons;
            e->nlv--;
            PUSH(s);
            continue;
        }

        /* --- expressions --- */

        case LSF_OP_CONST: PUSH(number(U64(2))); continue;
        case LSF_OP_DROP: e->nsl--; continue;
        case LSF_OP_ADD: case LSF_OP_SUB: case LSF_OP_MUL: case LSF_OP_DIV: case LSF_OP_MOD:
        case LSF_OP_AND: case LSF_OP_SHL: case LSF_OP_SHR: case LSF_OP_MIN: case LSF_OP_MAX: {
            uint64_t b = POP().u, a = POP().u, z = 0;
            int64_t x = (int64_t)a, y = (int64_t)b, *signed_z = (int64_t *)&z;
            bool s = U8(1) == LSF_V_I64, bad = false;
            switch (op) {
            case LSF_OP_ADD: bad = s ? __builtin_add_overflow(x, y, signed_z) : __builtin_add_overflow(a, b, &z); break;
            case LSF_OP_SUB: bad = s ? __builtin_sub_overflow(x, y, signed_z) : __builtin_sub_overflow(a, b, &z); break;
            case LSF_OP_MUL: bad = s ? __builtin_mul_overflow(x, y, signed_z) : __builtin_mul_overflow(a, b, &z); break;
            case LSF_OP_DIV:
                bad = b == 0 || (s && x == INT64_MIN && y == -1);
                z = bad ? 0 : s ? (uint64_t)(x / y) : a / b;
                break;
            case LSF_OP_MOD:
                bad = b == 0;
                z = bad || (s && y == -1) ? 0 : s ? (uint64_t)(x % y) : a % b;
                break;
            case LSF_OP_AND: z = a & b; break;
            case LSF_OP_SHL:
                bad = b >= 64 || (a << (b & 63)) >> (b & 63) != a;
                z = a << (b & 63);
                break;
            case LSF_OP_SHR:
                bad = b >= 64;
                z = a >> (b & 63);
                break;
            default: z = (s ? x < y : a < b) == (op == LSF_OP_MIN) ? a : b; break;    /* MIN, MAX */
            }
            OK(!bad || fail(e, LS_REASON_ARITH, e->pos));
            PUSH(number(z));
            continue;
        }
        case LSF_OP_NEG: {
            uint64_t a = POP().u;
            OK((U8(1) == LSF_V_I64 ? a != (uint64_t)INT64_MIN : a == 0) || fail(e, LS_REASON_ARITH, e->pos));
            PUSH(number((uint64_t)0 - a));
            continue;
        }
        case LSF_OP_SIGNED:
        case LSF_OP_UNSIGNED:           /* either way, the bits must be a value of both types */
            OK((int64_t)TOP(0).u >= 0 || fail(e, LS_REASON_ARITH, e->pos));
            continue;
        case LSF_OP_EQ: case LSF_OP_NE: case LSF_OP_LT: case LSF_OP_LE: case LSF_OP_GT: case LSF_OP_GE: {
            slot b = POP(), a = POP();
            uint32_t type = U8(1);
            int c = type == LSF_V_SPAN || type == LSF_V_SPAN_ICASE
                  ? (a.n != b.n || compare(a, b, true, type == LSF_V_SPAN_ICASE) != 0)
                  : type == LSF_V_I64 ? ((int64_t)a.u > (int64_t)b.u) - ((int64_t)a.u < (int64_t)b.u)
                  : (a.u > b.u) - (a.u < b.u);
            bool yes = op == LSF_OP_EQ ? c == 0 : op == LSF_OP_NE ? c != 0 : op == LSF_OP_LT ? c < 0
                     : op == LSF_OP_LE ? c <= 0 : op == LSF_OP_GT ? c > 0 : c >= 0;
            PUSH(number(yes));
            continue;
        }
        case LSF_OP_NOT: TOP(0).u = TOP(0).u == 0; continue;
        case LSF_OP_LIT_SPAN:
        case LSF_OP_EQ_LIT: {
            const uint8_t *r = rec(e, LSF_LIT, U16(1));
            slot lit = span(e->b + e->f->off[LSF_LIT] + r32(r), r32(r + 4));
            if (op == LSF_OP_LIT_SPAN) {
                PUSH(lit);
            } else {
                slot s = POP();
                PUSH(number(s.n == lit.n && compare(s, lit, true, r32(r + 8) & LSF_LIT_ICASE) == 0));
            }
            continue;
        }
        case LSF_OP_IN_CLASS: TOP(0).u = TOP(0).u < 256 && has(class_of(e, U16(1)), (uint32_t)TOP(0).u); continue;
        case LSF_OP_LENGTH: TOP(0) = number(TOP(0).n); continue;
        case LSF_OP_BYTE_AT: {
            uint64_t i = POP().u;
            OK(i < TOP(0).n || fail(e, LS_REASON_CHECK, e->pos));
            TOP(0) = number(TOP(0).p[i]);
            continue;
        }
        case LSF_OP_COUNT: TOP(0) = number((uint32_t)TOP(0).n); continue;
        case LSF_OP_AT:
        case LSF_OP_FIRST:
        case LSF_OP_LAST: {
            uint64_t i = op == LSF_OP_AT ? POP().u : 0, n = (uint32_t)TOP(0).n;
            if (op == LSF_OP_LAST) i = n - 1;
            OK((n > 0 && i < n) || fail(e, LS_REASON_CHECK, e->pos));
            TOP(0) = element(e, TOP(0), i);
            continue;
        }
        case LSF_OP_FIELD:
        case LSF_OP_ARM:
        case LSF_OP_IS: {
            slot r = POP();
            OK(r.p != NULL || fail(e, LS_REASON_CHECK, e->pos));
            uint32_t x = U16(1), first = tfirst(e, (uint32_t)r.n);
            bool right = op == LSF_OP_FIELD || r32(r.p + foff(e, first)) == x;
            if (op == LSF_OP_IS) {
                PUSH(number(right));
            } else {
                OK(right || fail(e, LS_REASON_CHECK, e->pos));
                PUSH(load(e, r.p, op == LSF_OP_FIELD ? x : first + 1 + x));
            }
            continue;
        }
        case LSF_OP_HAS:
        case LSF_OP_VALUE_OF: {
            slot o = POP();
            OK(o.p != NULL || fail(e, LS_REASON_CHECK, e->pos));
            bool present = o.p[foff(e, (uint32_t)o.n)] != 0;
            if (op == LSF_OP_HAS) {
                PUSH(number(present));
            } else {
                OK(present || fail(e, LS_REASON_CHECK, e->pos));
                PUSH(load(e, o.p, (uint32_t)o.n + 1));
            }
            continue;
        }
        case LSF_OP_QUERY: {
            slot list = POP();
            block *k = push_block(e, op, at + 6, at + 6 + U32(2));
            k->kind = U8(1);
            k->a = list;
            k->max = (uint32_t)list.n;
            k->cons = e->cons;
            if (k->max > 0) {
                pc = k->start;
                continue;
            }
            e->nbk--;                   /* no element: nothing holds */
            OK(k->kind != LSF_Q_FIND || fail(e, LS_REASON_CHECK, e->pos));
            PUSH(number(k->kind == LSF_Q_ALL));
            pc = k->after;
            continue;
        }
        case LSF_OP_FOLD: {
            slot acc = POP(), s = POP();
            block *k = push_block(e, op, at + 5, at + 5 + U32(1));
            k->a = s;
            k->b = acc;
            k->max = s.n;
            k->cons = e->cons;
            if (k->max > 0) {
                pc = k->start;
                continue;
            }
            e->nbk--;
            PUSH(acc);
            pc = k->after;
            continue;
        }
        case LSF_OP_IT:
        case LSF_OP_ACC:
        case LSF_OP_INDEX: {
            block *k = query(e);
            if (op == LSF_OP_INDEX) PUSH(number(k->n));
            else if (op == LSF_OP_ACC) PUSH(k->b);
            else if (k->op == LSF_OP_FOLD) PUSH(number(k->a.p[k->n]));
            else PUSH(element(e, k->a, k->n));
            continue;
        }
        case LSF_OP_UNIQUE: {
            bool distinct;
            OK(unique(e, POP(), U16(1), U8(3) != 0, &distinct));
            PUSH(number(distinct));
            continue;
        }
        case LSF_OP_LTRIM:
        case LSF_OP_RTRIM: {
            const uint8_t *class = class_of(e, U16(1));
            slot *s = &TOP(0);
            while (op == LSF_OP_LTRIM && s->n > 0 && has(class, s->p[0])) {
                s->p++;
                s->n--;
            }
            while (op == LSF_OP_RTRIM && s->n > 0 && has(class, s->p[s->n - 1])) s->n--;
            continue;
        }
        case LSF_OP_CRC: TOP(0) = number(crc(e, U16(1), TOP(0))); continue;
        case LSF_OP_MATCHED: {
            uint64_t m = e->mk[e->nmk - 1 - U8(1)];
            PUSH(span(e->base + m, e->pos - m));
            continue;
        }
        case LSF_OP_LEFT: {
            uint64_t end;
            OK(region_end(e, &end));
            PUSH(number(end - e->pos));
            continue;
        }

        /* --- protocols --- */

        case LSF_OP_SCOPE:
        case LSF_OP_LOOP: {
            uint32_t head = op == LSF_OP_SCOPE ? 6 : 5;
            block *k = push_block(e, op, at + head, at + head + U32(head - 4));
            k->n = e->nun;
            k->cons = e->out;
            k->from = e->origin + e->pos;
            pc = k->start;
            continue;
        }
        case LSF_OP_BREAK: {
            block *k = &e->bk[e->nbk - U8(1)];
            pc = at;
            OK(unwind(e, k));
            pc = k->after;
            continue;
        }
        case LSF_OP_UNIT:
        case LSF_OP_DISCARD: {
            bool discard = op == LSF_OP_DISCARD, sized = U8(4 - discard) != 0;
            const uint8_t *r = rec(e, LSF_UNIT, U16(1));
            uint64_t limit = r64(r + 16), n = sized ? POP().u : 0, end;
            uint32_t g = r32(r + 4 * discard);
            e->unit = U16(1);
            OK(!sized || n <= limit || fail(e, LS_REASON_LIMIT, e->pos));     /* rule 1, against its limit */
            OK(make_room(e, limit));
            end = limit > UINT64_MAX - e->pos ? UINT64_MAX : e->pos + limit;
            push_region(e, e->pos, end, R_LIMIT);
            if (sized) push_region(e, e->pos, e->pos + (n < end - e->pos ? n : end - e->pos), R_LENGTH);
            e->ustart = e->pos;
            e->umark = e->out;
            e->depth = 0;
            e->max_depth = r32(r + 32);
            e->value = NULL;
            call(e, g, at, NULL);
            pc = r32(rec(e, LSF_FUNC, g));
            continue;
        }
        case LSF_OP_DELIVER: {
            binding *b = binding_of(e, U8(1));
            b->delivered = true;
            OK(emit(e, LS_VALUE, b->unit, b->value, NULL, 0));
            continue;
        }
        case LSF_OP_UREF: {
            const binding *b = binding_of(e, U8(1));
            uint32_t t = r32(rec(e, LSF_UNIT, b->unit) + 8);
            PUSH(span(b->value, tkind(e, t) == LSF_T_OPTIONAL ? tfirst(e, t) : t));
            continue;
        }
        case LSF_OP_DATA:
        case LSF_OP_DATA_TO_END:
        case LSF_OP_SKIP_TO_END:
        case LSF_OP_DATA_UNTIL:
        case LSF_OP_SKIP_UNTIL: {
            bool until = op == LSF_OP_DATA_UNTIL || op == LSF_OP_SKIP_UNTIL;
            const region *g = &e->rg[e->nrg - 1];
            if (until && (g->kind < R_RUN || g->d != e->ndl - 1)) {    /* the first time: its search's region */
                push_region(e, e->pos, UINT64_MAX, R_RUN);
                e->rg[e->nrg - 1].d = e->ndl - 1;
                refresh(e);
            }
            uint64_t n = op == LSF_OP_DATA ? TOP(0).u : UINT64_MAX, k;
            uint32_t why;
            int t = n == 0 ? 256 : token(e, e->pos, &why);
            k = e->lim - e->pos < n ? e->lim - e->pos : n;
            if (k > 0) {                /* the bytes there are passed on, and it runs again for the rest */
                e->pos += k;
                if (op == LSF_OP_DATA) TOP(0).u -= k;
                pc = at;
                if (op != LSF_OP_SKIP_TO_END && op != LSF_OP_SKIP_UNTIL) OK(emit(e, LS_DATA, 0, NULL, e->base + e->pos - k, k));
                continue;
            }
            if (op == LSF_OP_DATA) {
                OK(n == 0 || fail(e, t < 0 ? (uint32_t)-t : why, e->pos));
                e->nsl--;
            } else if (until) {
                OK(at_own_end(e));
                e->nrg--;
                e->ndl--;
                refresh(e);
            } else {
                OK(t != -WAIT || fail(e, WAIT, e->pos));
            }
            continue;
        }
        case LSF_OP_RUN:
        case LSF_OP_RUN_UNTIL: {        /* no more runs of a protocol open than its depth */
            const uint8_t *r = rec(e, LSF_PROTO, U16(1));
            uint32_t open = 0;
            for (uint32_t i = 0; i < e->nfr; i++) open += e->fr[i].func == r32(r);
            OK(r32(r + 8) == 0 || open < r32(r + 8) || fail(e, LS_REASON_DEPTH, e->pos));
            if (op == LSF_OP_RUN) {
                pc = enter(e, U16(1), at);
            } else {                    /* the delimiter is worked out first, in its body */
                push_block(e, op, at + 7, at + 7 + U32(3));
                pc = at + 7;
            }
            continue;
        }
        case LSF_OP_SIGNAL: OK(emit(e, LS_SIGNAL, U16(1), NULL, NULL, 0)); continue;
        case LSF_OP_MORE: {
            uint32_t why;
            int t = token(e, e->pos, &why);
            OK(t != -WAIT || fail(e, WAIT, e->pos));
            PUSH(number(t >= 0 && t < 256));
            continue;
        }
        case LSF_OP_EXPECT_END: OK(at_input_end(e)); continue;
        case LSF_OP_VGET:
        case LSF_OP_VSET: {             /* the variables, after the parameters */
            slot *v = &e->sl[fr->params + params_of(e, rec(e, LSF_FUNC, fr->func)) + U8(1)];
            if (op == LSF_OP_VGET) PUSH(*v); else *v = POP();
            continue;
        }

        default:                        /* rule 3 puts each opcode only where it belongs */
            PROVEN(false);
            fail(e, LS_REASON_MISMATCH, e->pos);
            goto stop;
        }
    stop:
        e->pc = e->waiting ? at : pc;
        return;
    }
}

/* --- The API ------------------------------------------------------------------------- */

lc_result ls_format_load(ls_format *format_out, const void *compiled, size_t size, uint64_t layout_id,
                         void *work, size_t work_size) {
    format *f = (format *)(void *)format_out;
    ls_verify_result result = { 0 };
    *f = (format){ 0 };
    lc_result r = ls_verify(compiled, size, layout_id, work, work_size, &result);
    if (lc_is_err(r)) return r;
    f->bytes = compiled;
    for (uint32_t s = 1; s <= LSF_SECTIONS; s++) {
        f->off[s] = r32(f->bytes + LSF_HEADER_SIZE + 16 * (s - 1) + 4);
        f->count[s] = r32(f->bytes + LSF_HEADER_SIZE + 16 * (s - 1) + 12);
    }
    for (uint32_t t = 0; t < f->count[LSF_TYPE]; t++) {
        uint64_t size = 2 * round8(r32(f->bytes + f->off[LSF_TYPE] + (size_t)t * LSF_TYPE_SIZE + 4));
        if (size > f->spare) f->spare = size;
    }
    f->most = result.most;
    f->seal = SEAL;
    return lc_ok(0);
}

/* The memory a parse lays out before its values: the engine, then each
 * stack at rule 8's most, and the input's region, below all others; 0
 * when that can't be counted. */
static uint64_t stacks_size(const format *f) {
    uint64_t total = round8(sizeof(engine));
    for (uint32_t k = 0; k < LS_STACKS; k++) {
        uint64_t n = ((uint64_t)f->most.count[k] + (k == LS_STACK_REGIONS)) * entry_size[k];
        if (n > UINT64_MAX / 2 - total) return 0;
        total += round8(n);
    }
    return total;
}

/* What a parse needs: the stacks, the value memory lsc's bound says, plus
 * 8 to align the memory, and the spare: an INTO places its record, and an
 * ELEM its element, before a CALL that fails with DEPTH, where lsc's bound
 * counts neither. */
static lc_result needs(const format *f, uint64_t values, uint64_t window, ls_needs *out) {
    uint64_t stacks = stacks_size(f);
    if (stacks == 0 || values > SIZE_MAX / 2 - stacks - f->spare) return lc_err(LC_ERR_INVAL);
    *out = (ls_needs){ .memory = (size_t)(stacks + values + f->spare + 8),
                       .window = window < SIZE_MAX ? (size_t)window : SIZE_MAX };
    return lc_ok(0);
}

/* A unit read alone by ls_start looks at the byte after its limit, to tell
 * LIMIT from the input's end. */
lc_result ls_unit_needs(const ls_format *format_in, uint32_t unit, ls_needs *out) {
    const format *f = (const format *)(const void *)format_in;
    if (f->seal != SEAL || unit >= f->count[LSF_UNIT]) return lc_err(LC_ERR_INVAL);
    const uint8_t *u = f->bytes + f->off[LSF_UNIT] + (size_t)unit * LSF_UNIT_SIZE;
    uint64_t limit = r64(u + 16);
    return needs(f, r64(u + 24), limit < UINT64_MAX ? limit + 1 : limit, out);
}

lc_result ls_protocol_needs(const ls_format *format_in, uint32_t protocol, ls_needs *out) {
    const format *f = (const format *)(const void *)format_in;
    if (f->seal != SEAL || protocol >= f->count[LSF_PROTO]) return lc_err(LC_ERR_INVAL);
    const uint8_t *p = f->bytes + f->off[LSF_PROTO] + (size_t)protocol * LSF_PROTO_SIZE;
    return needs(f, r64(p + 16), r64(p + 24), out);
}

/* Lays the engine out at the start of `memory` to run function g, whose
 * arguments it checks against g's parameters and pushes, a span's bytes
 * copied to the output area, over the input's region. Gives 0, or
 * LC_ERR_INVAL for arguments that don't match, and LC_ERR_NOMEM when it
 * doesn't fit. */
static int32_t setup(const format *f, uint32_t g, const ls_arg *args, uint32_t arg_count, void *memory,
                     size_t memory_size, engine **out) {
    const uint8_t *b = f->bytes, *r = b + f->off[LSF_FUNC] + (size_t)g * LSF_FUNC_SIZE;
    uint32_t frame_type = r16(r + 12), params = 0;
    const uint8_t *fields = NULL;
    if (frame_type != LSF_NONE16) {
        const uint8_t *t = b + f->off[LSF_TYPE] + (size_t)frame_type * LSF_TYPE_SIZE;
        params = r32(t + 12);
        fields = b + f->off[LSF_FIELD] + (size_t)r32(t + 8) * LSF_FIELD_SIZE;
    }
    if (arg_count != params || (args == NULL && params > 0)) return LC_ERR_INVAL;
    uint64_t arg_bytes = 0;
    for (uint32_t i = 0; i < params; i++) {
        static const uint8_t kinds[] = { [LS_ARG_U64] = LSF_K_U64, [LS_ARG_I64] = LSF_K_I64,
                                         [LS_ARG_BOOL] = LSF_K_BOOL, [LS_ARG_BYTES] = LSF_K_SPAN };
        if (args[i].kind < LS_ARG_U64 || args[i].kind > LS_ARG_BYTES || kinds[args[i].kind] != fields[12 * i + 4] ||
            (args[i].kind == LS_ARG_BYTES && args[i].bytes.data == NULL && args[i].bytes.length > 0)) {
            return LC_ERR_INVAL;
        }
        size_t n = args[i].kind == LS_ARG_BYTES ? args[i].bytes.length : 0;
        arg_bytes += round8(n < SIZE_MAX >> 10 ? n : SIZE_MAX >> 10);    /* past any memory; 320 can't wrap */
    }

    /* The engine and its stacks, then the values. */
    uintptr_t start = ((uintptr_t)memory + 7) & ~(uintptr_t)7, end = (uintptr_t)memory + memory_size;
    uint64_t stacks = stacks_size(f);
    if (memory == NULL || stacks == 0 || start > end || end - start < stacks || end - start - stacks < arg_bytes) {
        return LC_ERR_NOMEM;
    }
    engine *e = (engine *)start;
    *e = (engine){ .f = f, .b = b, .code = b + f->off[LSF_CODE], .base = (const uint8_t *)"", .unit = LS_NONE,
                   .ustart = UINT64_MAX, .endrg = LS_NONE };
    uint8_t *at[LS_STACKS + 1];
    at[0] = (uint8_t *)start + round8(sizeof(engine));
    for (uint32_t k = 0; k < LS_STACKS; k++) {
        e->room[k] = f->most.count[k] + (k == LS_STACK_REGIONS);
        at[k + 1] = at[k] + round8((uint64_t)e->room[k] * entry_size[k]);
    }
    e->fr = (frame *)(void *)at[LS_STACK_FRAMES];
    e->sl = (slot *)(void *)at[LS_STACK_SLOTS];
    e->mk = (uint64_t *)(void *)at[LS_STACK_MARKS];
    e->rg = (region *)(void *)at[LS_STACK_REGIONS];
    e->dl = (delim *)(void *)at[LS_STACK_DELIMS];
    e->lv = (level *)(void *)at[LS_STACK_LEVELS];
    e->bk = (block *)(void *)at[LS_STACK_BLOCKS];
    e->un = (binding *)(void *)at[LS_STACK_UNITS];
    e->out = at[LS_STACKS];
    e->cons = (uint8_t *)end;
    for (uint32_t i = 0; i < params; i++) {
        slot s = number(args[i].kind == LS_ARG_BOOL ? args[i].boolean : args[i].u64);
        if (args[i].kind == LS_ARG_BYTES) {
            uint8_t *copy = above(e, args[i].bytes.length);
            if (args[i].bytes.length > 0) __builtin_memcpy(copy, args[i].bytes.data, args[i].bytes.length);
            s = span(copy, args[i].bytes.length);
        }
        e->sl[e->nsl++] = s;
    }
    push_region(e, 0, UINT64_MAX, R_INPUT);
    *out = e;
    return 0;
}

/* A unit's own region, its limit, around everything it reads, which starts
 * it; gives where its code starts. */
static uint32_t start_unit(engine *e, uint32_t unit) {
    const uint8_t *u = rec(e, LSF_UNIT, unit);
    e->unit = unit;
    e->max_depth = r32(u + 32);
    e->ustart = 0;
    push_region(e, 0, r64(u + 16), R_LIMIT);
    call(e, r32(u), 0, NULL);
    return r32(rec(e, LSF_FUNC, r32(u)));
}

lc_result_ptr ls_parse(const ls_format *format_in, uint32_t unit, const ls_arg *args, uint32_t arg_count,
                       const uint8_t *bytes, size_t length, void *memory, size_t memory_size, ls_error *error) {
    const format *f = (const format *)(const void *)format_in;
    engine *e = NULL;
    *error = (ls_error){ .error = LC_ERR_INVAL, .unit = LS_NONE, .rule = LS_NONE, .check = LS_NONE };
    if (f->seal != SEAL || unit >= f->count[LSF_UNIT] || (bytes == NULL && length > 0)) return lc_err_ptr(LC_ERR_INVAL);
    int32_t err = setup(f, r32(f->bytes + f->off[LSF_UNIT] + (size_t)unit * LSF_UNIT_SIZE), args, arg_count, memory,
                        memory_size, &e);
    if (err == LC_ERR_NOMEM) {
        *error = (ls_error){ .error = LC_ERR_NOMEM, .reason = LS_REASON_MEMORY, .unit = unit, .rule = LS_NONE,
                             .check = LS_NONE };
    }
    if (err != 0) return lc_err_ptr(err);
    e->base = bytes != NULL ? bytes : (const uint8_t *)"";
    e->length = e->have = length;
    e->ended = true;
    run(e, start_unit(e, unit));
    if (e->failed) {
        *error = e->error;
        return lc_err_ptr(e->error.error);
    }
    *error = (ls_error){ .unit = LS_NONE, .rule = LS_NONE, .check = LS_NONE };
    return lc_ok_ptr(e->value);
}

/* --- Streams: the API ---------------------------------------------------------------- */

/* ls_state holds where the engine is, at the start of the memory given. */
static engine *engine_of(const ls_state *state) {
    return (engine *)(uintptr_t)state->_private[0];
}

lc_result ls_start(ls_state *state, const ls_format *format_in, uint32_t protocol, const ls_arg *args,
                   uint32_t arg_count, void *memory, size_t memory_size, uint8_t *window, size_t window_size) {
    const format *f = (const format *)(const void *)format_in;
    bool unit = (protocol & LS_START_UNIT) != 0;
    uint32_t id = protocol & ~LS_START_UNIT, section = unit ? LSF_UNIT : LSF_PROTO;
    engine *e = NULL;
    state->_private[0] = 0;
    if (f->seal != SEAL || id >= f->count[section] || window == NULL || window_size == 0) return lc_err(LC_ERR_INVAL);
    const uint8_t *r = f->bytes + f->off[section] + (size_t)id * record_size[section];
    int32_t err = setup(f, r32(r), args, arg_count, memory, memory_size, &e);
    if (err != 0) return lc_err(err);
    e->stream = true;
    e->window = window;
    e->base = window;
    e->size = window_size;
    e->protocol = !unit;
    e->bound = unit ? 0 : r64(r + 24);
    e->pc = unit ? start_unit(e, id) : enter(e, id, 0);
    state->_private[0] = (uintptr_t)e;
    return lc_ok(0);
}

ls_space ls_input(ls_state *state) {
    engine *e = engine_of(state);
    if (e == NULL || e->failed || e->done || e->ended) return (ls_space){ NULL, 0 };
    return (ls_space){ e->window + e->length, (size_t)(e->size - e->length) };
}

void ls_commit(ls_state *state, size_t count) {
    engine *e = engine_of(state);
    if (e == NULL || e->ended || e->failed || e->done) return;
    e->length += count < e->size - e->length ? count : e->size - e->length;
}

size_t ls_feed(ls_state *state, const void *bytes, size_t length) {
    ls_space room = ls_input(state);
    size_t n = length < room.length ? length : room.length;
    if (n > 0) __builtin_memcpy(room.data, bytes, n);
    ls_commit(state, n);
    return n;
}

void ls_finish_input(ls_state *state) {
    engine *e = engine_of(state);
    if (e != NULL) e->ended = true;
}

ls_event ls_step(ls_state *state) {
    engine *e = engine_of(state);
    if (e == NULL || e->failed) return (ls_event){ .kind = LS_ERROR };
    e->event = (ls_event){ 0 };
    e->waiting = false;
    if (!e->done) {
        refresh(e);
        run(e, e->pc);
    }
    /* A step that waits leaves room for a byte. The window slides only
     * here, where no event's bytes are in use, and only outside a unit,
     * whose values point into it: when the bytes passed are as many as the
     * unread, or when the window is full. Full with nothing to slide out,
     * no byte can come where the parse needs one: LIMIT. */
    uint64_t gap = e->pos - e->pinned;
    if (e->waiting && e->ustart == UINT64_MAX && gap > 0 && (gap >= e->length - e->pos || e->length == e->size)) {
        slide(e);
    }
    if (e->waiting && e->length == e->size) fail(e, LS_REASON_LIMIT, e->length);
    if (e->failed) return (ls_event){ .kind = LS_ERROR };
    if (e->waiting) return (ls_event){ .kind = LS_NEED_INPUT };
    return e->event.kind != 0 ? e->event : (ls_event){ .kind = LS_DONE };
}

ls_error ls_last_error(const ls_state *state) {
    const engine *e = engine_of(state);
    if (e == NULL || !e->failed) return (ls_error){ .unit = LS_NONE, .rule = LS_NONE, .check = LS_NONE };
    return e->error;
}
