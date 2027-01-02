/*
 * verify.c — the verifier (docs/vm.md, The verifier; ROADMAP 2.2).
 *
 * ls_verify trusts nothing lsc wrote. It checks the header and the records
 * (rules 1, 2 and 11), then walks each function's code, structured as it is,
 * keeping the type of every expression slot, what's open on the control
 * stack, which arm each variant being built holds, which units are bound,
 * and the fewest bytes consumed to each point (rules 3 to 6, 9 and 10).
 * The functions are taken a strongly connected component of the graph of
 * CALL, AS, UNIT, DISCARD and RUN at a time, callees first (Tarjan's
 * order), so a callee's bound and stacks are known when its callers are
 * walked (rules 6, 7 and 8).
 *
 * It reads only inside the array and the memory it's given, recurses
 * nowhere, and calls nothing but memset. Its time is linear in the code,
 * but for a recursive component of n functions, walked until its bounds
 * settle: at most min(n + 1, 258) + 1 times. Two hundred and fifty-eight is
 * enough because no parse nests more than 257 calls (rule 7), so a bound
 * that holds for every chain of calls that deep holds for every parse.
 *
 * What it relies on the engine for is in docs/vm.md: zeroed records and
 * arms, null pointers checked, an AS's frame kept until the next
 * instruction that isn't an expression's, and BREAK ending what it leaves.
 */

#include "verify.h"
#include "../tools/lsc/lsf.h"

#define MAX_BLOCKS  64      /* rule 3: bodies nested in a function */
#define MAX_SLOTS   320     /* rule 8: expression slots a function holds */
#define MAX_CONTROL 128     /* rule 8: marks, regions, delimiters, records and lists a function has open */
#define MAX_DEPTH   256     /* rule 7 */
#define ROUNDS      (MAX_DEPTH + 2)
#define INF         UINT64_MAX
#define NO          0xffffffffu
#define UNSET       0xfffffffeu
#define UNTAGGED    0xffffu

enum { STRUCTURE = 1, TYPES, DECODING, SHAPES, WRITES, PROGRESS, RECURSION, STACKS, EXPRESSIONS, SCOPES, NAMES };

/* A value on the expression stack: its kind, an optional's value's kind
 * above it, and the TYPE of a list, record or variant. PEND marks a value
 * that an AS's frame may hold: the frame is kept until the expression is
 * done, so no instruction but an expression's may run while one is held.
 * LEVEL marks a pointer into a record being built, which GET took: no
 * record is closed while one is held, so none points into a frame or an
 * element that the construction stack has given back. */
enum { V_U64 = 1, V_I64, V_F32, V_F64, V_BOOL, V_SPAN, V_LIST, V_PTR, V_OPT };
#define PEND     0x80000000u
#define LEVEL    0x40000000u
#define FLAGS    (PEND | LEVEL)
#define VAL(k, t) ((uint32_t)(k) | (uint32_t)(t) << 8)
#define KIND(v)   ((v) & 15u)
#define TYPEOF(v) ((v) >> 8 & 0xffffu)

/* What's open on the control stack. Each level is a record the code builds. */
enum { C_MARK = 1, C_REGION, C_DELIM, C_RUNTIL, C_LIST, C_PLACE, C_FRAME, C_INTO, C_ELEM, C_ENTRY };
#define BIT(k) (1u << (k))

/* Where an opcode may be: in a rule's, unit's or as's code (U), in a
 * protocol's (P); in an expression, which it doesn't end (E); in a
 * predicate or a fold's step (Q). */
enum { U = 1, P = 2, E = 4, Q = 8 };

static uint8_t op_flags(uint8_t op) {
    switch (op) {
    case LSF_OP_END: case LSF_OP_PARAM: case LSF_OP_IF:                     return U | P | E | Q;
    case LSF_OP_RET: case LSF_OP_SWITCH: case LSF_OP_CHECK: case LSF_OP_SKIP:
    case LSF_OP_DELIM:                                                       return U | P;
    case LSF_OP_AS: case LSF_OP_GET: case LSF_OP_MATCHED: case LSF_OP_LEFT: return U | E | Q;
    case LSF_OP_UREF: case LSF_OP_VGET:                                      return P | E | Q;
    case LSF_OP_MORE:                                                        return P | E;
    case LSF_OP_LOOP: case LSF_OP_BREAK:                                     return P;
    default:
        if (op >= LSF_OP_CONST && op <= LSF_OP_VALUE_OF) return U | P | E | Q;
        return op >= LSF_OP_SCOPE && op <= LSF_OP_EXPECT_END ? P : U;
    }
}

static const char *const operands[LSF_OPCODES] = {
#define LSF_OPERANDS(name, ops) ops,
    LSF_OPS(LSF_OPERANDS)
#undef LSF_OPERANDS
};

/* Each section's record size; LIT's records are followed by their bytes. */
static const uint16_t rsize[LSF_SECTIONS + 1] = { 0, 1, 24, 40, 32, 20, 12, 32, 12, 256, 8, 20, 1 };

/* A FIELD kind's size; INLINE's is its type's. */
static const uint8_t width[LSF_K_OPTIONAL + 1] = { 0, 1, 2, 4, 8, 1, 2, 4, 8, 4, 8, 1, 16, 16, 0, 8, 4, 1, 16 };

/* A CONST's or an operator's operand type, as a value. */
static const uint8_t vtype[6] = { 0, V_U64, V_I64, V_BOOL, V_SPAN, V_SPAN };

/* --- The verifier's state ------------------------------------------------------------ */

typedef struct {
    uint32_t  h, pmin, lmin; /* expression slots; the lowest PEND, and LEVEL, or NO */
    uint64_t  cons;          /* rule 6: the fewest bytes consumed to here, INF on no path */
    bool      live;          /* some path reaches here */
    uint8_t   bound[32];     /* rule 10: the units bound on every path */
    uint32_t *v;             /* the slots */
    uint16_t *tag;           /* by control entry: the arm a variant being built holds */
} state;

/* A body being walked, of the instruction `op` at `at`. */
typedef struct {
    uint8_t  op;
    uint16_t nlv, nmk, nls, nrg, ndl;   /* the control stack's, at its start */
    uint32_t at, body, bodies, lens, end, ctl, efloor, units, x;
    uint64_t a, b, cons;     /* operands: REP's min and max, SWITCH's default, ...; cons at entry */
    state    in, out;        /* what each body starts from; what they end in, merged */
} block;

typedef struct {
    uint8_t  op;
    uint32_t at, next, bodies, lens;
    uint64_t v[5];
} insn;

typedef struct {
    const uint8_t   *b, *code;
    uint32_t         size, at;                  /* at: the offset an error names */
    uint32_t         off[LSF_SECTIONS + 1], len[LSF_SECTIONS + 1], n[LSF_SECTIONS + 1];
    ls_verify_error *error;
    bool             failed;

    /* By function, field, type and TABLE record. */
    uint64_t *fewest;                           /* rule 6 */
    uint32_t *cost;                             /* rule 8: LS_STACKS each */
    uint32_t *idx, *low, *scan, *tst, *dst, *comp, *owner;
    uint8_t  *fl;
    uint16_t *holder, *tmax;
    uint8_t  *seen;
    uint32_t *tstk, *tnext;

    /* The function being walked. */
    uint32_t fn, start, end, pc, frame, vars, place, params, ret_kind, ret_type, result;
    uint32_t nb, nc, floor, base_floor, efloor, pure, folds, scoped, pend, lpop, low_h;
    uint32_t kat, nlv, nmk, nls, nrg, ndl;
    uint64_t kval, ret_cons;
    bool     final, expr, must_place;
    state    s;
    block    blk[MAX_BLOCKS];
    uint32_t ctl[MAX_CONTROL];
    uint64_t c_at[MAX_CONTROL], c_lo[MAX_CONTROL], c_hi[MAX_CONTROL];
    uint16_t lv[MAX_CONTROL], mk[MAX_CONTROL], ls[MAX_CONTROL];
    uint32_t vtypes[256];
    uint32_t own[LS_STACKS];
} vf;

enum { ONSTACK = 1, SELF = 2, REACH = 4, SKIP_ROLE = 0x40000000u };

/* --- Reading ------------------------------------------------------------------------- */

static uint64_t le(const uint8_t *p, uint32_t n) {
    uint64_t v = 0;
    while (n-- > 0) v = v << 8 | p[n];
    return v;
}

static bool fail(vf *f, uint32_t rule, uint32_t at) {
    if (!f->failed) {
        f->failed = true;
        *f->error = (ls_verify_error){ rule, at };
    }
    return false;
}

#define NEED(cond, rule) do { if (!(cond)) return fail(f, (rule), f->at); } while (0)

static const uint8_t *rec(const vf *f, uint32_t s, uint32_t i) {
    return f->b + f->off[s] + (size_t)i * rsize[s];
}

static uint32_t at_rec(const vf *f, uint32_t s, uint32_t i) {
    return f->off[s] + i * rsize[s];
}

static uint8_t  fkind(const vf *f, uint32_t i)  { return rec(f, LSF_FIELD, i)[4]; }
static uint32_t ftype(const vf *f, uint32_t i)  { return (uint32_t)le(rec(f, LSF_FIELD, i) + 6, 2); }
static uint8_t  tkind(const vf *f, uint32_t t)  { return rec(f, LSF_TYPE, t)[0]; }
static uint32_t tsize(const vf *f, uint32_t t)  { return (uint32_t)le(rec(f, LSF_TYPE, t) + 4, 4); }
static uint32_t tfirst(const vf *f, uint32_t t) { return (uint32_t)le(rec(f, LSF_TYPE, t) + 8, 4); }
static uint32_t tcount(const vf *f, uint32_t t) { return (uint32_t)le(rec(f, LSF_TYPE, t) + 12, 4); }
static uint32_t gfield(const vf *f, uint32_t g, uint32_t at, uint32_t n) {
    return (uint32_t)le(rec(f, LSF_FUNC, g) + at, n);
}

static bool aggregate(const vf *f, uint32_t t) {
    if (t >= f->n[LSF_TYPE]) return false;
    uint8_t k = tkind(f, t);
    return k == LSF_T_RECORD || k == LSF_T_VARIANT || k == LSF_T_OPTIONAL;
}

/* Rule 11: a name field is NO, or a name inside NAME: 1 to 255 bytes of
 * [A-Za-z0-9_], the first no digit, which ls_error_describe copies as they
 * are. With LSF_FLAG_NAMES set, a `must` one (a unit's, protocol's, rule's,
 * check's or let's) isn't NO. A bad byte is refused where it is. */
static bool name_ok(vf *f, uint32_t o, bool must) {
    if (o == NO) return !must || !(f->b[6] & LSF_FLAG_NAMES);
    if (o >= f->len[LSF_NAME]) return false;
    const uint8_t *p = f->b + f->off[LSF_NAME] + o;
    if (*p == 0 || *p > f->len[LSF_NAME] - o - 1) return false;
    for (uint32_t i = 1; i <= *p; i++) {
        uint8_t c = p[i] | 32;
        if (!((c >= 'a' && c <= 'z') || p[i] == '_' || (i > 1 && p[i] >= '0' && p[i] <= '9'))) {
            f->at = f->off[LSF_NAME] + o + i;
            return false;
        }
    }
    return true;
}

static uint64_t add(uint64_t a, uint64_t b) { return a > INF - b ? INF : a + b; }
static uint64_t times(uint64_t n, uint64_t x) { return n == 0 ? 0 : x > INF / n ? INF : n * x; }

/* A value of FIELD kind k and TYPE t as the expression stack holds it: a
 * record or variant by pointer, an optional as one of its own; 0 for none. */
static uint32_t plain(const vf *f, uint8_t k, uint32_t t) {
    switch (k) {
    case LSF_K_U8: case LSF_K_U16: case LSF_K_U32: case LSF_K_U64: return V_U64;
    case LSF_K_I8: case LSF_K_I16: case LSF_K_I32: case LSF_K_I64: return V_I64;
    case LSF_K_F32:  return V_F32;
    case LSF_K_F64:  return V_F64;
    case LSF_K_BOOL: return V_BOOL;
    case LSF_K_SPAN: return V_SPAN;
    case LSF_K_LIST: return VAL(V_LIST, t);
    case LSF_K_INLINE:
    case LSF_K_POINTER: return tkind(f, t) == LSF_T_OPTIONAL ? 0 : VAL(V_PTR, t);
    default: return 0;
    }
}

static uint32_t form(const vf *f, uint8_t k, uint32_t t) {
    uint32_t value;
    if (k == LSF_K_PRESENCE) {
        value = t;
    } else if ((k == LSF_K_INLINE || k == LSF_K_POINTER || k == LSF_K_OPTIONAL) && tkind(f, t) == LSF_T_OPTIONAL) {
        value = tfirst(f, t) + 1;
    } else {
        return k == LSF_K_OPTIONAL ? 0 : plain(f, k, t);
    }
    uint32_t in = plain(f, fkind(f, value), ftype(f, value));
    return in == 0 ? 0 : V_OPT | KIND(in) << 4 | (in & 0xffff00u);
}

static uint32_t ff(const vf *f, uint32_t i) { return form(f, fkind(f, i), ftype(f, i)); }

/* --- Rule 1: the header, the sections and the records -------------------------------- */

static bool header(vf *f, uint64_t layout_id, bool *layout) {
    const uint8_t *b = f->b;
    f->at = 0;
    NEED(f->size >= LSF_HEADER_SIZE + 16 * LSF_SECTIONS, STRUCTURE);
    NEED(b[0] == 'L' && b[1] == 'S' && b[2] == 'F' && b[3] == 1 && le(b + 4, 2) == LSF_VERSION, STRUCTURE);
    f->at = 6;
    NEED(le(b + 6, 2) <= LSF_FLAG_NAMES && le(b + 8, 4) == f->size && le(b + 12, 4) == LSF_SECTIONS &&
         le(b + 24, 8) == 0, STRUCTURE);
    uint64_t end = LSF_HEADER_SIZE + 16 * LSF_SECTIONS;
    for (uint32_t s = 1; s <= LSF_SECTIONS; s++) {
        const uint8_t *e = b + LSF_HEADER_SIZE + 16 * (s - 1);
        uint32_t o = (uint32_t)le(e + 4, 4), n = (uint32_t)le(e + 8, 4), c = (uint32_t)le(e + 12, 4);
        f->at = (uint32_t)(e - b);
        NEED(le(e, 4) == s && o % 4 == 0 && o >= end && (uint64_t)o + n <= f->size, STRUCTURE);
        NEED(s == LSF_LIT ? (uint64_t)c * LSF_LIT_SIZE <= n : (uint64_t)c * rsize[s] == n, STRUCTURE);
        NEED(c < 0xffff || s == LSF_CODE || s == LSF_KEYS || s == LSF_NAME, STRUCTURE);
        f->off[s] = o;
        f->len[s] = n;
        f->n[s] = c;
        end = (uint64_t)o + n;
    }
    f->at = 6;
    NEED((b[6] & LSF_FLAG_NAMES) || f->len[LSF_NAME] == 0, STRUCTURE);
    f->code = b + f->off[LSF_CODE];
    f->at = 16;
    *layout = le(b + 16, 8) == layout_id;
    NEED(*layout, TYPES);
    return true;
}

static bool records(vf *f) {
    uint32_t nf = f->n[LSF_FUNC], nt = f->n[LSF_TYPE], code = 0;
    for (uint32_t i = 0; i < f->n[LSF_LIT]; i++) {
        const uint8_t *r = rec(f, LSF_LIT, i);
        f->at = at_rec(f, LSF_LIT, i);
        NEED(le(r, 4) >= (uint64_t)LSF_LIT_SIZE * f->n[LSF_LIT] && le(r, 4) + le(r + 4, 4) <= f->len[LSF_LIT] &&
             le(r + 8, 4) <= LSF_LIT_ICASE, STRUCTURE);
    }
    for (uint32_t i = 0; i < f->n[LSF_TABLE]; i++) {
        const uint8_t *r = rec(f, LSF_TABLE, i);
        f->tmax[i] = 0;
        for (uint32_t j = 0; j < LSF_TABLE_SIZE; j++) {
            if (r[j] != 0xff && r[j] + 1u > f->tmax[i]) f->tmax[i] = (uint16_t)(r[j] + 1u);
        }
    }
    for (uint32_t g = 0; g < nf; g++) {
        const uint8_t *r = rec(f, LSF_FUNC, g);
        uint32_t size = (uint32_t)le(r + 4, 4), frame = (uint32_t)le(r + 12, 2), rt = (uint32_t)le(r + 14, 2);
        uint8_t kind = r[18], result = r[19], rk = r[20];
        f->at = at_rec(f, LSF_FUNC, g);
        f->owner[g] = NO;
        NEED(le(r, 4) == code && size >= 1 && size <= f->len[LSF_CODE] - code &&
             kind >= LSF_FN_RULE && kind <= LSF_FN_AS && result <= LSF_RESULT_OPTIONAL && le(r + 21, 3) == 0 &&
             (frame == LSF_NONE16 || (frame < nt && tkind(f, frame) == LSF_T_FRAME)), STRUCTURE);
        code += size;
        bool ok;
        switch (result) {
        case LSF_RESULT_PUSH:
            ok = rk >= LSF_K_U64 && rk <= LSF_K_LIST && rk != LSF_K_I8 && rk != LSF_K_I16 && rk != LSF_K_I32 &&
                 (rk == LSF_K_LIST ? rt < nt && tkind(f, rt) == LSF_T_LIST : rt == LSF_NONE16);
            break;
        case LSF_RESULT_CURRENT:  ok = aggregate(f, rt) && rk == 0; break;
        case LSF_RESULT_OPTIONAL:
            ok = kind == LSF_FN_RULE && rk == 0 && rt < f->n[LSF_FIELD] && fkind(f, rt) == LSF_K_PRESENCE;
            break;
        default: ok = rt == LSF_NONE16 && rk == 0; break;
        }
        NEED(ok && (kind == LSF_FN_RULE || kind == LSF_FN_AS || result == LSF_RESULT_NONE) &&
             (kind != LSF_FN_AS || le(r + 16, 2) == LSF_NONE16), STRUCTURE);
        NEED(name_ok(f, (uint32_t)le(r + 8, 4), kind != LSF_FN_AS), NAMES);
    }
    f->at = f->off[LSF_FUNC];
    NEED(code == f->len[LSF_CODE], STRUCTURE);
    for (uint32_t u = 0; u < f->n[LSF_UNIT]; u++) {
        const uint8_t *r = rec(f, LSF_UNIT, u);
        uint32_t g = (uint32_t)le(r, 4), skip = (uint32_t)le(r + 4, 4), t = (uint32_t)le(r + 8, 4);
        f->at = at_rec(f, LSF_UNIT, u);
        NEED(g < nf && skip < nf && gfield(f, g, 18, 1) == LSF_FN_UNIT && gfield(f, skip, 18, 1) == LSF_FN_UNIT &&
             f->owner[g] == NO && (skip == g || f->owner[skip] == NO) && gfield(f, g, 16, 2) == u &&
             gfield(f, skip, 16, 2) == u && (t == NO || aggregate(f, t)) && le(r + 36, 4) == 0, STRUCTURE);
        NEED(name_ok(f, (uint32_t)le(r + 12, 4), true), NAMES);
        f->owner[g] = u;
        if (skip != g) f->owner[skip] = u | SKIP_ROLE;
    }
    for (uint32_t p = 0; p < f->n[LSF_PROTO]; p++) {
        const uint8_t *r = rec(f, LSF_PROTO, p);
        uint32_t g = (uint32_t)le(r, 4), vars = (uint32_t)le(r + 4, 4);
        f->at = at_rec(f, LSF_PROTO, p);
        NEED(g < nf && gfield(f, g, 18, 1) == LSF_FN_PROTOCOL && f->owner[g] == NO && gfield(f, g, 16, 2) == p &&
             (vars == NO || (vars < nt && tkind(f, vars) == LSF_T_FRAME)), STRUCTURE);
        NEED(name_ok(f, (uint32_t)le(r + 12, 4), true), NAMES);
        for (uint32_t i = 0; vars != NO && i < tcount(f, vars); i++) {
            uint8_t k = fkind(f, tfirst(f, vars) + i);
            NEED(k >= LSF_K_U8 && k <= LSF_K_BOOL && k != LSF_K_F32 && k != LSF_K_F64, STRUCTURE);
        }
        f->owner[g] = p;
    }
    for (uint32_t g = 0; g < nf; g++) {
        f->at = at_rec(f, LSF_FUNC, g);
        uint32_t kind = gfield(f, g, 18, 1);
        NEED(f->owner[g] != NO || kind == LSF_FN_RULE || kind == LSF_FN_AS, STRUCTURE);
    }
    for (uint32_t c = 0; c < f->n[LSF_CHECK]; c++) {
        const uint8_t *r = rec(f, LSF_CHECK, c);
        f->at = at_rec(f, LSF_CHECK, c);
        NEED(r[0] >= LSF_C_CHECK && r[0] <= LSF_C_LET && r[1] == 0 && le(r + 12, 4) <= le(r + 16, 4) &&
             le(r + 16, 4) <= f->len[LSF_CODE], STRUCTURE);
        NEED(r[0] == LSF_C_UNNAMED ? le(r + 4, 4) == NO : name_ok(f, (uint32_t)le(r + 4, 4), true), NAMES);
    }
    return true;
}

/* --- Rule 2: types and fields --------------------------------------------------------- */

static bool types(vf *f) {
    uint32_t nt = f->n[LSF_TYPE], nfd = f->n[LSF_FIELD], next = 0;
    for (uint32_t k = 0; k < nt; k++) {
        const uint8_t *r = rec(f, LSF_TYPE, k);
        uint32_t kind = r[0], align = (uint32_t)le(r + 2, 2), size = (uint32_t)le(r + 4, 4);
        uint32_t first = (uint32_t)le(r + 8, 4), count = (uint32_t)le(r + 12, 4);
        f->at = at_rec(f, LSF_TYPE, k);
        NEED(kind >= LSF_T_RECORD && kind <= LSF_T_FRAME && r[1] == 0 && align >= 1 && align <= 8 &&
             (align & (align - 1)) == 0 && size % align == 0 && size <= INT32_MAX && first == next &&
             count <= nfd - next, TYPES);
        NEED(name_ok(f, (uint32_t)le(r + 16, 4), false), NAMES);
        NEED(kind == LSF_T_LIST ? count == 1 && size == 16 && align == 8
             : kind == LSF_T_OPTIONAL ? count == 2
             : kind == LSF_T_VARIANT ? count >= 1
             : kind == LSF_T_FRAME ? count >= 1 && size == 16 * count && align == 8 : true, TYPES);
        next += count;
        uint64_t end = 0;
        for (uint32_t j = 0; j < count; j++) {
            uint32_t i = first + j;
            const uint8_t *fr = rec(f, LSF_FIELD, i);
            uint32_t o = (uint32_t)le(fr, 4), fk = fr[4], ft = (uint32_t)le(fr + 6, 2);
            f->holder[i] = (uint16_t)k;
            f->at = at_rec(f, LSF_FIELD, i);
            NEED(fk <= LSF_K_OPTIONAL && fr[5] == 0, TYPES);
            NEED(name_ok(f, (uint32_t)le(fr + 8, 4), false), NAMES);
            bool value = fk >= LSF_K_U8 && fk <= LSF_K_POINTER;
            NEED(kind == LSF_T_RECORD ? value || fk == LSF_K_PRESENCE
                 : kind == LSF_T_VARIANT ? (j == 0 ? fk == LSF_K_TAG : value || fk == LSF_K_NONE)
                 : kind == LSF_T_OPTIONAL ? (j == 0 ? fk == LSF_K_PRESENCE : value)
                 : kind == LSF_T_LIST ? value
                 : (value && fk != LSF_K_INLINE) || fk == LSF_K_OPTIONAL, TYPES);
            uint64_t w = width[fk], a = w >= 16 ? 8 : w == 0 ? 1 : w;
            if (fk == LSF_K_LIST) {
                NEED(ft < nt && tkind(f, ft) == LSF_T_LIST, TYPES);
            } else if (fk == LSF_K_INLINE) {
                NEED(aggregate(f, ft), TYPES);
                w = tsize(f, ft);
                a = le(rec(f, LSF_TYPE, ft) + 2, 2);
                a = a == 0 ? 1 : a;       /* a later type's: refused when it's checked */
            } else if (fk == LSF_K_POINTER) {
                NEED(ft < nt && (tkind(f, ft) == LSF_T_RECORD || tkind(f, ft) == LSF_T_VARIANT), TYPES);
            } else if (fk == LSF_K_OPTIONAL) {
                NEED(ft < nt && tkind(f, ft) == LSF_T_OPTIONAL, TYPES);
            } else if (fk == LSF_K_PRESENCE) {
                NEED(ft == i + 1 && j + 1 < count && fkind(f, i + 1) >= LSF_K_U8 && fkind(f, i + 1) <= LSF_K_POINTER,
                     TYPES);
            } else {
                NEED(ft == LSF_NONE16, TYPES);
            }
            /* Inside its type, aligned, and after the field before it: a
             * variant's arms share the place after the tag. A list's field
             * is its element, wherever the list puts it. */
            if (kind == LSF_T_LIST) {
                NEED(o == 0 && a <= 8, TYPES);
                continue;
            }
            NEED(a <= align && o % a == 0 && o + w <= size && (kind != LSF_T_FRAME || o == 16 * j), TYPES);
            NEED(kind == LSF_T_FRAME || j == 0 || o >= end || w == 0, TYPES);
            if (kind == LSF_T_RECORD || j == 0) end = o + w;
        }
    }
    f->at = f->off[LSF_FIELD];
    NEED(next == nfd, TYPES);
    /* No type holds itself whole: depth first along INLINE fields. */
    for (uint32_t k = 0; k < nt; k++) f->seen[k] = 0;
    for (uint32_t root = 0; root < nt; root++) {
        if (f->seen[root] != 0) continue;
        uint32_t sp = 1;
        f->tstk[0] = root;
        f->tnext[0] = 0;
        f->seen[root] = 1;
        while (sp > 0) {
            uint32_t k = f->tstk[sp - 1], j = f->tnext[sp - 1]++;
            if (j == tcount(f, k)) {
                f->seen[k] = 2;
                sp--;
                continue;
            }
            uint32_t i = tfirst(f, k) + j, t = ftype(f, i);
            if (fkind(f, i) != LSF_K_INLINE || f->seen[t] == 2) continue;
            f->at = at_rec(f, LSF_FIELD, i);
            NEED(f->seen[t] == 0, TYPES);
            f->seen[t] = 1;
            f->tstk[sp] = t;
            f->tnext[sp++] = 0;
        }
    }
    return true;
}

/* --- Decoding ---------------------------------------------------------------------- */

/* The instruction at `at`, its operands and its bodies' lengths all before
 * `limit`; false if they aren't. */
static bool decode(const vf *f, uint32_t at, uint32_t limit, insn *in) {
    if (at >= limit || f->code[at] >= LSF_OPCODES) return false;
    uint32_t p = at + 1, n = 0;
    in->op = f->code[at];
    in->at = at;
    in->bodies = 0;
    for (const char *s = operands[in->op]; *s != '\0'; s++) {
        uint32_t w = *s == 'b' ? 1 : *s == 'h' ? 2 : *s == 'w' ? 4 : *s == 'q' ? 8 : 0;
        if (w == 0) {
            uint32_t c = *s == 'B' ? 1 : *s == 'N' ? (uint32_t)in->v[1] : (uint32_t)in->v[1] + 1;
            if (in->bodies == 0) in->lens = p;
            in->bodies += c;
            w = 4 * c;
        } else if (limit - p >= w) {
            in->v[n++] = le(f->code + p, w);
        }
        if (limit - p < w) return false;
        p += w;
    }
    in->next = p;
    return true;
}

/* Whether every operand names what exists (rule 3), and every table entry
 * and key list it uses is right (rule 1). */
static bool names(vf *f, const insn *in) {
    const uint64_t *v = in->v;
    uint64_t cl = f->n[LSF_CLASS], fd = f->n[LSF_FIELD], tab = f->n[LSF_TABLE];
    bool ok = true;
    switch (in->op) {
    case LSF_OP_REP: case LSF_OP_SCAN: case LSF_OP_SCAN_SET: case LSF_OP_NUM: {
        bool num = in->op == LSF_OP_NUM;
        ok = (num ? v[0] == 8 || v[0] == 10 || v[0] == 16 : v[0] < cl) && v[1] < cl && v[2] <= v[3] &&
             (in->op != LSF_OP_SCAN_SET || v[4] < fd);
        break;
    }
    case LSF_OP_LIT: case LSF_OP_LIT_SPAN: case LSF_OP_EQ_LIT: ok = v[0] < f->n[LSF_LIT]; break;
    case LSF_OP_IN_CLASS: case LSF_OP_LTRIM: case LSF_OP_RTRIM: ok = v[0] < cl; break;
    case LSF_OP_SET: case LSF_OP_PRESENT: case LSF_OP_INTO: case LSF_OP_FIELD: case LSF_OP_TAG: ok = v[0] < fd; break;
    case LSF_OP_GET: ok = v[1] < fd; break;
    case LSF_OP_UNIQUE: ok = (v[0] == LSF_IT || v[0] < fd) && v[1] <= 1; break;
    case LSF_OP_PLACE: case LSF_OP_FRAME: case LSF_OP_LIST: ok = v[0] < f->n[LSF_TYPE]; break;
    case LSF_OP_CHECK: ok = v[0] < f->n[LSF_CHECK]; break;
    case LSF_OP_PARAM: ok = f->frame != LSF_NONE16 && v[0] < tcount(f, f->frame); break;
    case LSF_OP_VGET: case LSF_OP_VSET: ok = f->vars != NO && v[0] < tcount(f, f->vars); break;
    case LSF_OP_CONST: ok = v[0] == LSF_V_U64 || v[0] == LSF_V_I64 || (v[0] == LSF_V_BOOL && v[1] <= 1); break;
    case LSF_OP_ADD: case LSF_OP_SUB: case LSF_OP_MUL: case LSF_OP_DIV: case LSF_OP_MOD: case LSF_OP_NEG:
    case LSF_OP_AND: case LSF_OP_SHL: case LSF_OP_SHR: case LSF_OP_MIN: case LSF_OP_MAX:
    case LSF_OP_LT: case LSF_OP_LE: case LSF_OP_GT: case LSF_OP_GE:
        ok = v[0] == LSF_V_U64 || v[0] == LSF_V_I64;
        break;
    case LSF_OP_EQ: case LSF_OP_NE: ok = v[0] >= LSF_V_U64 && v[0] <= LSF_V_SPAN_ICASE; break;
    case LSF_OP_INT: case LSF_OP_SIZED: {
        uint64_t w = v[0] & 15, format = v[0] >> 4 & 3, order = v[0] >> 6;
        ok = (w == 1 || w == 2 || w == 3 || w == 4 || w == 8) && (w == 1) == (order == LSF_ORDER_ONE) &&
             (in->op == LSF_OP_INT ? format <= LSF_INT_FLOAT && (format != LSF_INT_FLOAT || w == 4 || w == 8)
                                   : format == 0 && order != LSF_ORDER_POP && v[1] <= v[2]);
        break;
    }
    case LSF_OP_PAD: case LSF_OP_ALIGN: ok = v[1] <= LSF_ANY_BYTE; break;
    case LSF_OP_DELIM: case LSF_OP_BREAK: ok = v[0] >= 1; break;
    case LSF_OP_UNIT: ok = v[2] <= 1; break;
    case LSF_OP_DISCARD: ok = v[1] <= 1; break;
    case LSF_OP_QUERY: ok = v[0] >= LSF_Q_COUNT && v[0] <= LSF_Q_FIND; break;
    case LSF_OP_ALT:
        ok = v[0] < tab && (v[2] < v[1] || v[2] == 0xff);
        if (ok) {
            f->at = at_rec(f, LSF_TABLE, (uint32_t)v[0]);
            NEED(f->tmax[v[0]] <= v[1], STRUCTURE);
        }
        break;
    case LSF_OP_CRC:
        ok = v[0] + 9 <= tab;
        if (ok) {
            const uint8_t *h = rec(f, LSF_TABLE, (uint32_t)v[0]);
            f->at = at_rec(f, LSF_TABLE, (uint32_t)v[0]);
            NEED(h[0] >= 1 && h[0] <= 64 && h[1] <= 1 && h[2] <= 1, STRUCTURE);
        }
        break;
    case LSF_OP_SWITCH:
        ok = v[2] <= 1 && v[0] < f->n[LSF_KEYS] && v[0] + 1 + v[1] <= f->n[LSF_KEYS] &&
             le(rec(f, LSF_KEYS, (uint32_t)v[0]), 8) == v[1];
        for (uint32_t i = 1; ok && i < v[1]; i++) {
            f->at = at_rec(f, LSF_KEYS, (uint32_t)v[0] + 1 + i);
            NEED(le(rec(f, LSF_KEYS, (uint32_t)v[0] + i), 8) < le(rec(f, LSF_KEYS, (uint32_t)v[0] + 1 + i), 8),
                 STRUCTURE);
        }
        break;
    default:
        break;
    }
    f->at = f->off[LSF_CODE] + in->at;
    NEED(ok, DECODING);
    return true;
}

/* --- The stacks ------------------------------------------------------------------------- */

static void copy_state(const vf *f, state *to, const state *from) {
    to->h = from->h;
    to->pmin = from->pmin;
    to->lmin = from->lmin;
    to->cons = from->cons;
    to->live = from->live;
    for (uint32_t i = 0; i < 32; i++) to->bound[i] = from->bound[i];
    for (uint32_t i = 0; i < from->h; i++) to->v[i] = from->v[i];
    for (uint32_t i = 0; i < f->nc; i++) to->tag[i] = from->tag[i];
}

/* Two paths' states meet: the same slots, a value held if either holds it,
 * the fewest bytes either consumed, the units both bound. */
static bool merge(vf *f, state *into, const state *s) {
    if (!s->live) return true;
    if (!into->live) {
        copy_state(f, into, s);
        return true;
    }
    NEED(into->h == s->h, SHAPES);
    for (uint32_t i = 0; i < s->h; i++) {
        NEED(((into->v[i] ^ s->v[i]) & ~FLAGS) == 0, SHAPES);
        into->v[i] |= s->v[i] & FLAGS;
    }
    if (s->pmin < into->pmin) into->pmin = s->pmin;
    if (s->lmin < into->lmin) into->lmin = s->lmin;
    if (s->cons < into->cons) into->cons = s->cons;
    for (uint32_t i = 0; i < 32; i++) into->bound[i] &= s->bound[i];
    for (uint32_t i = 0; i < f->nc; i++) {
        if (into->tag[i] != s->tag[i]) into->tag[i] = UNTAGGED;
    }
    return true;
}

static bool pop(vf *f, uint32_t want, uint32_t *got) {
    state *s = &f->s;
    if (got != NULL) *got = 0;
    if (!s->live) return true;
    NEED(s->h > f->efloor, SHAPES);
    uint32_t v = s->v[--s->h];
    if (s->h <= s->pmin) s->pmin = NO;
    if (s->h <= s->lmin) s->lmin = NO;
    if (s->h < f->low_h) f->low_h = s->h;
    f->pend |= v & PEND;
    f->lpop |= v & LEVEL;
    v &= ~FLAGS;
    NEED(want == 0 || v == want, SHAPES);
    if (got != NULL) *got = v;
    return true;
}

/* Pops a value of kind `kind`, any type, into *type. */
static bool pop_kind(vf *f, uint32_t kind, uint32_t *type) {
    uint32_t v;
    if (!pop(f, 0, &v)) return false;
    NEED(!f->s.live || KIND(v) == kind, SHAPES);
    *type = TYPEOF(v);
    return true;
}

static bool push(vf *f, uint32_t v) {
    state *s = &f->s;
    if (!s->live) return true;
    NEED((v & ~FLAGS) != 0, SHAPES);
    NEED(s->h < MAX_SLOTS, STACKS);
    if (f->expr) v |= f->pend;
    if (KIND(v) == V_PTR || (KIND(v) == V_OPT && (v >> 4 & 15) == V_PTR)) v |= f->lpop;
    if ((v & PEND) && s->pmin == NO) s->pmin = s->h;
    if ((v & LEVEL) && s->lmin == NO) s->lmin = s->h;
    s->v[s->h++] = v;
    return true;
}

static bool cpush(vf *f, uint32_t kind, uint32_t type) {
    if (!f->s.live) return true;
    NEED(f->nc < MAX_CONTROL, STACKS);
    uint32_t i = f->nc++;
    f->ctl[i] = VAL(kind, type);
    f->s.tag[i] = UNTAGGED;
    f->c_at[i] = f->s.cons;
    f->c_lo[i] = 0;
    f->c_hi[i] = INF;
    if (kind >= C_PLACE) f->lv[f->nlv++] = (uint16_t)i;
    else if (kind == C_MARK) f->mk[f->nmk++] = (uint16_t)i;
    else if (kind == C_LIST) f->ls[f->nls++] = (uint16_t)i;
    f->nrg += kind == C_REGION || kind == C_RUNTIL;
    f->ndl += kind == C_DELIM || kind == C_RUNTIL;
    return true;
}

/* Pops what's on top of the control stack, which must be of the kinds in `kinds`. */
static bool cpop(vf *f, uint32_t kinds) {
    if (!f->s.live) return true;
    NEED(f->nc > f->floor && (kinds >> (f->ctl[f->nc - 1] & 255) & 1), SHAPES);
    uint32_t kind = f->ctl[--f->nc] & 255;
    NEED(kind < C_PLACE || f->s.lmin == NO, SHAPES);
    if (kind >= C_PLACE) f->nlv--;
    else if (kind == C_MARK) f->nmk--;
    else if (kind == C_LIST) f->nls--;
    f->nrg -= kind == C_REGION || kind == C_RUNTIL;
    f->ndl -= kind == C_DELIM || kind == C_RUNTIL;
    return true;
}

/* The TYPE of the record being built, or NO: none is, or a list is open over it. */
static uint32_t current(const vf *f) {
    if (f->nlv == 0 || (f->nls > 0 && f->ls[f->nls - 1] > f->lv[f->nlv - 1])) return NO;
    return TYPEOF(f->ctl[f->lv[f->nlv - 1]]);
}

static void note(vf *f, uint32_t regions) {
    uint32_t now[LS_STACKS] = { 1, f->params + f->s.h, f->nmk, f->nrg + regions, f->ndl, f->nlv + f->nls,
                                f->nb, f->scoped };
    for (uint32_t k = 0; k < LS_STACKS; k++) {
        if (now[k] > f->own[k]) f->own[k] = now[k];
    }
}

static bool pop_frame(vf *f, uint32_t frame) {
    if (frame == LSF_NONE16) return true;
    for (uint32_t i = tcount(f, frame); i-- > 0;) {
        if (!pop(f, ff(f, tfirst(f, frame) + i), NULL)) return false;
    }
    return true;
}

/* Rule 5: field `i` is one of the record being built, and for a variant's
 * arm, the arm its tag names. */
static bool writable(vf *f, uint32_t i) {
    if (!f->s.live) return true;
    uint32_t t = current(f);
    NEED(t != NO && f->holder[i] == t, WRITES);
    if (tkind(f, t) == LSF_T_VARIANT && i != tfirst(f, t)) {
        NEED(f->s.tag[f->lv[f->nlv - 1]] == i - tfirst(f, t) - 1, WRITES);
    }
    return true;
}

/* SET: a value of the field's kind and type. A pointer field is set only by
 * placing its value (INTO), so no pointer to a frame outlives it. */
static bool set(vf *f, uint32_t i, uint32_t v) {
    if (!writable(f, i) || !f->s.live) return !f->failed;
    uint8_t k = fkind(f, i);
    uint32_t t = ftype(f, i);
    bool pointer = k == LSF_K_POINTER || (k == LSF_K_PRESENCE && fkind(f, t) == LSF_K_POINTER);
    NEED(!pointer && v != 0 && v == form(f, k, t), WRITES);
    return true;
}

/* --- Bodies ------------------------------------------------------------------------------ */

static bool enter(vf *f, block *k) {
    uint32_t start = k->end, len = (uint32_t)le(f->code + k->lens + 4 * k->body, 4);
    uint32_t limit = f->nb > 1 ? f->blk[f->nb - 2].end - 1 : f->end;
    f->at = f->off[LSF_CODE] + k->at;
    NEED(len >= 1 && len <= limit - start, DECODING);
    k->end = start + len;
    f->pc = start;
    if (k->op == LSF_OP_REP || k->op == LSF_OP_LOOP) f->s.cons = 0;
    if (k->op == LSF_OP_SWITCH && k->a == 0 && k->body == k->bodies - 1) {
        f->s.live = false;        /* no default: the last body never runs */
        f->s.cons = INF;
    }
    return true;
}

static bool open(vf *f, const insn *in, uint64_t a, uint64_t b, uint32_t x) {
    NEED(f->nb < MAX_BLOCKS, DECODING);
    block *k = &f->blk[f->nb++];
    *k = (block){ .op = in->op, .nlv = (uint16_t)f->nlv, .nmk = (uint16_t)f->nmk, .nls = (uint16_t)f->nls,
                  .nrg = (uint16_t)f->nrg, .ndl = (uint16_t)f->ndl, .at = in->at, .bodies = in->bodies,
                  .lens = in->lens, .end = in->next, .ctl = f->nc, .efloor = f->efloor, .a = a, .b = b, .x = x,
                  .cons = f->s.cons,
                  .in = { .v = k->in.v, .tag = k->in.tag }, .out = { .v = k->out.v, .tag = k->out.tag } };
    copy_state(f, &k->in, &f->s);
    k->out.cons = INF;
    k->out.pmin = k->out.lmin = NO;
    f->floor = f->nc;
    if (in->op == LSF_OP_QUERY || in->op == LSF_OP_FOLD || in->op == LSF_OP_SCOPE || in->op == LSF_OP_RUN_UNTIL) {
        f->efloor = f->s.h;
    }
    f->pure += in->op == LSF_OP_QUERY || in->op == LSF_OP_FOLD;
    f->folds += in->op == LSF_OP_FOLD;
    if (in->op == LSF_OP_SCOPE) f->scoped += (uint32_t)a;
    if (in->bodies == 0) {        /* an ALT of no branches: always MISMATCH */
        f->nb--;
        f->floor = f->nb > 0 ? f->blk[f->nb - 1].ctl : f->base_floor;
        f->s.live = false;
        f->s.cons = INF;
        return true;
    }
    return enter(f, k);
}

/* The control stack as block k found it: a live path leaves it so, which
 * end_body checks, and a path that ended (BREAK, an ALT of no branches)
 * didn't keep it. */
static void reset(vf *f, const block *k) {
    f->nc = k->ctl;
    f->nlv = k->nlv;
    f->nmk = k->nmk;
    f->nls = k->nls;
    f->nrg = k->nrg;
    f->ndl = k->ndl;
}

static bool end_body(vf *f) {
    block *k = &f->blk[f->nb - 1];
    state *s = &f->s;
    uint8_t op = k->op;
    if (s->live) NEED(f->nc == k->ctl + (op == LSF_OP_RUN_UNTIL), SHAPES);
    if (op != LSF_OP_RUN_UNTIL || !s->live) reset(f, k);
    f->pc = k->end;
    f->expr = true;
    f->pend = (uint32_t)k->b & PEND;
    f->lpop = 0;
    switch (op) {
    case LSF_OP_REP:
    case LSF_OP_LOOP: {
        if (s->live) {
            NEED(s->h == k->in.h, SHAPES);
            for (uint32_t i = 0; i < s->h; i++) {
                NEED(((s->v[i] ^ k->in.v[i]) & ~FLAGS) == 0 && (s->v[i] & ~k->in.v[i]) == 0, SHAPES);
            }
            for (uint32_t i = 0; i < f->nc; i++) NEED(s->tag[i] == k->in.tag[i], SHAPES);
            bool once = op == LSF_OP_REP && k->a != NO && k->b <= 1;
            NEED(!f->final || once || s->cons >= 1, PROGRESS);
        }
        uint64_t body = s->live ? s->cons : INF;
        if (op == LSF_OP_REP) {
            copy_state(f, s, &k->in);
            s->cons = add(k->cons, times(k->a == NO ? 0 : k->a, body));
        } else {
            copy_state(f, s, &k->out);
            s->cons = add(k->cons, s->cons);
            for (uint32_t i = 0; i < 32; i++) s->bound[i] = k->in.bound[i];
        }
        break;
    }
    case LSF_OP_IF:
    case LSF_OP_ALT:
    case LSF_OP_SWITCH:
        if (!merge(f, &k->out, s)) return false;
        if (++k->body < k->bodies) {
            copy_state(f, s, &k->in);
            return enter(f, k);
        }
        copy_state(f, s, &k->out);
        break;
    case LSF_OP_QUERY:
    case LSF_OP_FOLD:
        f->pure--;
        f->folds -= op == LSF_OP_FOLD;
        if (s->live) {
            uint32_t want = op == LSF_OP_QUERY ? V_BOOL : k->x, result = k->x;
            NEED(s->h == k->in.h + 1 && (s->v[s->h - 1] & ~FLAGS) == want, SHAPES);
            NEED(!(s->v[s->h - 1] & PEND), EXPRESSIONS);    /* so each pass can free its frames */
            s->h--;
            if (op == LSF_OP_QUERY) result = k->a == LSF_Q_COUNT ? V_U64 : k->a == LSF_Q_FIND ? k->x : V_BOOL;
            f->efloor = k->efloor;
            if (!push(f, result)) return false;
        }
        break;
    case LSF_OP_SCOPE:
        f->scoped -= (uint32_t)k->a;
        if (s->live) {
            NEED(s->h == k->in.h, SHAPES);
            for (uint32_t i = 0; i < 32; i++) s->bound[i] = k->in.bound[i];
        }
        break;
    case LSF_OP_RUN_UNTIL:
        f->efloor = k->efloor;
        if (s->live) {
            NEED(s->h == k->in.h, SHAPES);
            note(f, 1);
            uint32_t run = (uint32_t)le(rec(f, LSF_PROTO, (uint32_t)k->a), 4);
            if (!cpop(f, BIT(C_DELIM)) || !pop_frame(f, gfield(f, run, 12, 2))) return false;
        }
        break;
    default:
        break;
    }
    f->efloor = k->efloor;
    f->nb--;
    f->floor = f->nb > 0 ? f->blk[f->nb - 1].ctl : f->base_floor;
    if (s->live) note(f, 0);
    return true;
}

/* BREAK n: leaves n bodies, the last a LOOP's and none before it. */
static bool brk(vf *f, uint32_t n) {
    NEED(n <= f->nb && f->blk[f->nb - n].op == LSF_OP_LOOP, DECODING);
    for (uint32_t j = f->nb - n + 1; j < f->nb; j++) NEED(f->blk[j].op != LSF_OP_LOOP, DECODING);
    block *t = &f->blk[f->nb - n];
    if (!f->s.live) return true;
    NEED(f->nc == t->ctl && f->s.h == t->in.h, SHAPES);
    for (uint32_t i = 0; i < f->s.h; i++) NEED(((f->s.v[i] ^ t->in.v[i]) & ~FLAGS) == 0, SHAPES);
    if (!merge(f, &t->out, &f->s)) return false;
    f->s.live = false;
    f->s.cons = INF;
    return true;
}

/* --- Calls ------------------------------------------------------------------------------ */

static bool call(vf *f, uint32_t g, bool as) {
    uint32_t rt = gfield(f, g, 14, 2), result = gfield(f, g, 19, 1);
    if (!pop_frame(f, gfield(f, g, 12, 2)) || (as && !pop(f, V_SPAN, NULL)) || !f->s.live) return !f->failed;
    if (as) {
        note(f, 1);                   /* the span is a region of its own */
    } else {
        f->s.cons = add(f->s.cons, f->fewest[g]);
    }
    uint32_t t = current(f);
    switch (result) {
    case LSF_RESULT_PUSH:
        return push(f, plain(f, (uint8_t)gfield(f, g, 20, 1), rt));
    case LSF_RESULT_CURRENT:
        if (as) return push(f, form(f, LSF_K_INLINE, rt) | PEND);
        NEED(t == rt, WRITES);
        f->s.tag[f->lv[f->nlv - 1]] = UNTAGGED;
        return true;
    case LSF_RESULT_OPTIONAL:
        NEED(t != NO && f->holder[rt] == t, WRITES);
        return true;
    default:
        return true;
    }
}

/* UNIT u var in and DISCARD u in. */
static bool unit(vf *f, const insn *in) {
    bool discard = in->op == LSF_OP_DISCARD, sized = in->v[discard ? 1 : 2] != 0;
    const uint8_t *r = rec(f, LSF_UNIT, (uint32_t)in->v[0]);
    uint32_t g = (uint32_t)le(r + (discard ? 4 : 0), 4), var = (uint32_t)in->v[1], type = (uint32_t)le(r + 8, 4);
    bool known = sized && f->kat == in->at;
    NEED(!discard || g != le(r, 4) || type == NO, SHAPES);     /* the skip function builds no value */
    if ((sized && !pop(f, V_U64, NULL)) || !pop_frame(f, gfield(f, g, 12, 2)) || !f->s.live) return !f->failed;
    uint64_t least = f->fewest[g];
    f->s.cons = add(f->s.cons, known ? (least > f->kval ? INF : f->kval) : least);
    note(f, 1 + sized);
    if (discard) return true;
    /* Rule 10: in a SCOPE inside the innermost LOOP, which binds no more than it says. */
    block *scope = NULL;
    for (uint32_t j = f->nb; j-- > 0 && scope == NULL;) {
        NEED(f->blk[j].op != LSF_OP_LOOP, SCOPES);
        if (f->blk[j].op == LSF_OP_SCOPE) scope = &f->blk[j];
    }
    NEED(scope != NULL && ++scope->units <= scope->a, SCOPES);
    NEED(f->vtypes[var] == UNSET || f->vtypes[var] == type, SCOPES);
    f->vtypes[var] = type;
    f->s.bound[var >> 3] |= (uint8_t)(1u << (var & 7));
    return true;
}

/* The innermost QUERY or FOLD, whose element, byte, accumulator or index
 * IT, ACC and INDEX push. */
static const block *query(const vf *f) {
    for (uint32_t j = f->nb; j-- > 0;) {
        if (f->blk[j].op == LSF_OP_QUERY || f->blk[j].op == LSF_OP_FOLD) return &f->blk[j];
    }
    return NULL;
}

/* --- Instructions ------------------------------------------------------------------------ */

static bool step(vf *f, const insn *in) {
    state *s = &f->s;
    const uint64_t *v = in->v;
    uint32_t x = (uint32_t)v[0], a, t;
    switch (in->op) {
    case LSF_OP_CALL:  return call(f, x, false);
    case LSF_OP_AS:    return call(f, x, true);
    case LSF_OP_PARAM: return push(f, ff(f, tfirst(f, f->frame) + x));
    case LSF_OP_REP:   return (v[2] != NO || pop(f, V_U64, NULL)) && open(f, in, v[2], v[3], 0);
    case LSF_OP_ALT:
    case LSF_OP_LOOP:  return open(f, in, 0, 0, 0);
    case LSF_OP_SWITCH:
        if (!pop(f, 0, &a)) return false;
        NEED(!s->live || a == V_U64 || a == V_I64 || a == V_BOOL, SHAPES);
        return open(f, in, v[2], 0, 0);
    case LSF_OP_IF:    return pop(f, V_BOOL, NULL) && open(f, in, 0, 0, 0);
    case LSF_OP_BREAK: return brk(f, x);
    case LSF_OP_CHECK: return pop(f, V_BOOL, NULL);

    case LSF_OP_LIT:
        s->cons = add(s->cons, le(rec(f, LSF_LIT, x) + 4, 4));
        return true;
    case LSF_OP_SCAN:
    case LSF_OP_SCAN_SET:
    case LSF_OP_NUM:
        if (v[2] == NO && !pop(f, V_U64, NULL)) return false;
        if (s->live && v[2] != NO) s->cons = add(s->cons, v[2]);
        return in->op == LSF_OP_SCAN || (in->op == LSF_OP_NUM ? push(f, V_U64) : set(f, (uint32_t)v[4], V_SPAN));
    case LSF_OP_INT: {
        uint32_t w = x & 15, format = x >> 4 & 3;
        if ((x >> 6) == LSF_ORDER_POP && !pop(f, V_U64, NULL)) return false;
        s->cons = add(s->cons, w);
        return push(f, format == LSF_INT_UNSIGNED ? V_U64 : format == LSF_INT_SIGNED ? V_I64 : w == 4 ? V_F32 : V_F64);
    }
    case LSF_OP_BYTES:
    case LSF_OP_SKIP:
    case LSF_OP_DATA:
        if (!pop(f, V_U64, NULL)) return false;
        if (s->live && f->kat == in->at) s->cons = add(s->cons, f->kval);
        return in->op != LSF_OP_BYTES || push(f, V_SPAN);
    case LSF_OP_REST:     return push(f, V_SPAN);
    case LSF_OP_MARK:     return cpush(f, C_MARK, 0);
    case LSF_OP_SPAN:     return cpop(f, BIT(C_MARK)) && push(f, V_SPAN);
    case LSF_OP_PAD:
    case LSF_OP_ALIGN:    return x != 0 || pop(f, V_U64, NULL);
    case LSF_OP_REGION:
    case LSF_OP_SIZED:
        if (in->op == LSF_OP_REGION ? !pop(f, V_U64, NULL) : (s->cons = add(s->cons, x & 15), false)) return false;
        if (!cpush(f, C_REGION, 0) || !s->live) return !f->failed;
        if (in->op == LSF_OP_SIZED) {
            f->c_lo[f->nc - 1] = v[1];
            f->c_hi[f->nc - 1] = v[2];
        } else if (f->kat == in->at) {
            f->c_lo[f->nc - 1] = f->c_hi[f->nc - 1] = f->kval;
        }
        return true;
    case LSF_OP_REGION_UNTIL: return cpop(f, BIT(C_DELIM)) && cpush(f, C_RUNTIL, 0);
    case LSF_OP_REGION_END: {
        if (!s->live) return true;
        NEED(f->nc > f->floor, SHAPES);
        uint64_t at = f->c_at[f->nc - 1], lo = f->c_lo[f->nc - 1], hi = f->c_hi[f->nc - 1];
        if (!cpop(f, BIT(C_REGION) | BIT(C_RUNTIL))) return false;
        /* A region of n bytes consumes n, or never ends when what's in it needs more. */
        uint64_t inner = s->cons == INF ? INF : s->cons > at ? s->cons - at : 0;
        if (at != INF) s->cons = inner > hi ? INF : add(at, inner > lo ? inner : lo);
        return true;
    }
    case LSF_OP_AT_END:
    case LSF_OP_DATA_TO_END:
    case LSF_OP_SKIP_TO_END:
    case LSF_OP_EXPECT_END:
    case LSF_OP_SIGNAL:   return true;
    case LSF_OP_DELIM:
        for (uint32_t i = 0; i < x; i++) {
            if (!pop(f, V_SPAN, NULL)) return false;
        }
        return cpush(f, C_DELIM, 0);
    case LSF_OP_UNTIL:    return cpop(f, BIT(C_DELIM)) && push(f, V_SPAN);
    case LSF_OP_DATA_UNTIL:
    case LSF_OP_SKIP_UNTIL:
        if (s->live) note(f, 1);      /* the region its search ends, while it passes bytes */
        return cpop(f, BIT(C_DELIM));

    case LSF_OP_PLACE:
        NEED(in->at == f->start && f->must_place && x == f->place, SHAPES);
        f->must_place = false;
        return cpush(f, C_PLACE, x);
    case LSF_OP_FRAME:
        NEED(aggregate(f, x), SHAPES);
        return cpush(f, C_FRAME, x);
    case LSF_OP_SET:      return pop(f, 0, &a) && set(f, x, a);
    case LSF_OP_GET:
        if (!s->live) return true;
        NEED(x < f->nlv, SHAPES);
        t = TYPEOF(f->ctl[f->lv[f->nlv - 1 - x]]);
        NEED(f->holder[v[1]] == t && tkind(f, t) != LSF_T_VARIANT, SHAPES);
        f->lpop = LEVEL;
        return push(f, ff(f, (uint32_t)v[1]));
    case LSF_OP_TAG:
        if (!writable(f, x) || !s->live) return !f->failed;
        t = current(f);
        NEED(tkind(f, t) == LSF_T_VARIANT && x == tfirst(f, t) && v[1] + 1 < tcount(f, t), WRITES);
        s->tag[f->lv[f->nlv - 1]] = (uint16_t)v[1];
        return true;
    case LSF_OP_PRESENT:
        if (!writable(f, x)) return false;
        NEED(!s->live || fkind(f, x) == LSF_K_PRESENCE, WRITES);
        return true;
    case LSF_OP_INTO:
        if (!writable(f, x)) return false;
        NEED(!s->live || fkind(f, x) == LSF_K_INLINE || fkind(f, x) == LSF_K_POINTER, WRITES);
        return cpush(f, C_INTO, ftype(f, x));
    case LSF_OP_OUT:      return cpop(f, BIT(C_PLACE) | BIT(C_FRAME) | BIT(C_INTO));
    case LSF_OP_LIST:
        NEED(tkind(f, x) == LSF_T_LIST, SHAPES);
        return cpush(f, C_LIST, x);
    case LSF_OP_ELEM:
    case LSF_OP_LIST_END:
        if (!s->live) return true;
        NEED(f->nc > (in->op == LSF_OP_ELEM ? 0 : f->floor) && (f->ctl[f->nc - 1] & 255) == C_LIST, SHAPES);
        t = TYPEOF(f->ctl[f->nc - 1]);
        if (in->op == LSF_OP_ELEM) return cpush(f, C_ELEM, t);
        return cpop(f, BIT(C_LIST)) && push(f, VAL(V_LIST, t));
    case LSF_OP_ELEM_END: return cpop(f, BIT(C_ELEM));

    case LSF_OP_CONST:
        if (x == LSF_V_U64) {
            f->kat = in->next;
            f->kval = v[1];
        }
        return push(f, vtype[x]);
    case LSF_OP_DROP:     return pop(f, 0, NULL);
    case LSF_OP_ADD: case LSF_OP_SUB: case LSF_OP_MUL: case LSF_OP_DIV: case LSF_OP_MOD: case LSF_OP_AND:
    case LSF_OP_SHL: case LSF_OP_SHR: case LSF_OP_MIN: case LSF_OP_MAX:
        return pop(f, vtype[x], NULL) && pop(f, vtype[x], NULL) && push(f, vtype[x]);
    case LSF_OP_NEG:      return pop(f, vtype[x], NULL) && push(f, vtype[x]);
    case LSF_OP_EQ: case LSF_OP_NE: case LSF_OP_LT: case LSF_OP_LE: case LSF_OP_GT: case LSF_OP_GE:
        return pop(f, vtype[x], NULL) && pop(f, vtype[x], NULL) && push(f, V_BOOL);
    case LSF_OP_SIGNED:   return pop(f, V_U64, NULL) && push(f, V_I64);
    case LSF_OP_UNSIGNED: return pop(f, V_I64, NULL) && push(f, V_U64);
    case LSF_OP_NOT:      return pop(f, V_BOOL, NULL) && push(f, V_BOOL);
    case LSF_OP_LIT_SPAN: return push(f, V_SPAN);
    case LSF_OP_EQ_LIT:   return pop(f, V_SPAN, NULL) && push(f, V_BOOL);
    case LSF_OP_IN_CLASS: return pop(f, V_U64, NULL) && push(f, V_BOOL);
    case LSF_OP_LENGTH:   return pop(f, V_SPAN, NULL) && push(f, V_U64);
    case LSF_OP_BYTE_AT:  return pop(f, V_U64, NULL) && pop(f, V_SPAN, NULL) && push(f, V_U64);
    case LSF_OP_LTRIM:
    case LSF_OP_RTRIM:    return pop(f, V_SPAN, NULL) && push(f, V_SPAN);
    case LSF_OP_CRC:      return pop(f, V_SPAN, NULL) && push(f, V_U64);
    case LSF_OP_LEFT:     return push(f, V_U64);
    case LSF_OP_MORE:     return push(f, V_BOOL);
    case LSF_OP_COUNT:    return pop_kind(f, V_LIST, &t) && push(f, V_U64);
    case LSF_OP_AT:
    case LSF_OP_FIRST:
    case LSF_OP_LAST:
        if ((in->op == LSF_OP_AT && !pop(f, V_U64, NULL)) || !pop_kind(f, V_LIST, &t) || !s->live) return !f->failed;
        return push(f, ff(f, tfirst(f, t)));
    case LSF_OP_FIELD:
        if (!pop_kind(f, V_PTR, &t) || !s->live) return !f->failed;
        NEED(f->holder[x] == t && tkind(f, t) == LSF_T_RECORD, SHAPES);
        return push(f, ff(f, x));
    case LSF_OP_QUERY:
        if (!pop_kind(f, V_LIST, &t)) return false;
        return open(f, in, x, f->pend, s->live ? ff(f, tfirst(f, t)) : 0);
    case LSF_OP_FOLD:
        if (!pop(f, 0, &a) || !pop(f, V_SPAN, NULL)) return false;
        NEED(!s->live || a == V_U64 || a == V_I64, SHAPES);
        return open(f, in, 0, f->pend, a);
    case LSF_OP_IT:
    case LSF_OP_ACC:
    case LSF_OP_INDEX: {
        const block *q = query(f);
        NEED(q != NULL && (in->op != LSF_OP_ACC || q->op == LSF_OP_FOLD), SHAPES);
        return push(f, in->op == LSF_OP_INDEX ? V_U64 : in->op == LSF_OP_ACC || q->op == LSF_OP_QUERY ? q->x : V_U64);
    }
    case LSF_OP_UNIQUE: {
        uint32_t key;
        if (!pop_kind(f, V_LIST, &t) || !s->live) return !f->failed;
        key = ff(f, tfirst(f, t));
        if (x != LSF_IT) {
            NEED(KIND(key) == V_PTR && f->holder[x] == TYPEOF(key) && tkind(f, TYPEOF(key)) == LSF_T_RECORD, SHAPES);
            key = ff(f, x);
        }
        NEED(key == V_SPAN || (v[1] == 0 && (key == V_U64 || key == V_I64 || key == V_BOOL)), SHAPES);
        return push(f, V_BOOL);
    }
    case LSF_OP_MATCHED:
        NEED(!s->live || x < f->nmk, SHAPES);
        return push(f, V_SPAN);
    case LSF_OP_IS:
    case LSF_OP_ARM:
        if (!pop_kind(f, V_PTR, &t) || !s->live) return !f->failed;
        NEED(tkind(f, t) == LSF_T_VARIANT && x + 1 < tcount(f, t), SHAPES);
        return push(f, in->op == LSF_OP_IS ? V_BOOL : ff(f, tfirst(f, t) + 1 + x));
    case LSF_OP_HAS:
    case LSF_OP_VALUE_OF:
        if (!pop(f, 0, &a) || !s->live) return !f->failed;
        NEED(KIND(a) == V_OPT, SHAPES);
        return push(f, in->op == LSF_OP_HAS ? V_BOOL : (a >> 4 & 15) | (a & 0xffff00u));

    case LSF_OP_SCOPE:    return open(f, in, x, 0, 0);
    case LSF_OP_UNIT:
    case LSF_OP_DISCARD:  return unit(f, in);
    case LSF_OP_DELIVER:
    case LSF_OP_UREF:
        NEED(!s->live || (s->bound[x >> 3] >> (x & 7) & 1), SCOPES);
        if (in->op == LSF_OP_DELIVER || !s->live) return true;
        NEED(f->vtypes[x] != NO, SHAPES);
        return push(f, form(f, LSF_K_INLINE, f->vtypes[x]));
    case LSF_OP_RUN:      return pop_frame(f, gfield(f, (uint32_t)le(rec(f, LSF_PROTO, x), 4), 12, 2));
    case LSF_OP_RUN_UNTIL: return open(f, in, x, 0, 0);
    case LSF_OP_VGET:     return push(f, ff(f, tfirst(f, f->vars) + x));
    case LSF_OP_VSET:     return pop(f, ff(f, tfirst(f, f->vars) + x), NULL);
    default:              return fail(f, DECODING, f->at);
    }
}

/* --- A function ------------------------------------------------------------------------- */

/* Walks function `g` once: rules 3, 4, 5, 9 and 10; its bound into
 * f->ret_cons (rule 6), checked when `final`; its own stacks into f->own. */
static bool walk(vf *f, uint32_t g, bool final) {
    state *s = &f->s;
    uint32_t kind = gfield(f, g, 18, 1), owner = f->owner[g];
    f->fn = g;
    f->final = final;
    f->start = gfield(f, g, 0, 4);
    f->end = f->start + gfield(f, g, 4, 4);
    f->frame = gfield(f, g, 12, 2);
    f->result = gfield(f, g, 19, 1);
    f->ret_kind = gfield(f, g, 20, 1);
    f->ret_type = gfield(f, g, 14, 2);
    f->vars = kind == LSF_FN_PROTOCOL ? (uint32_t)le(rec(f, LSF_PROTO, owner) + 4, 4) : NO;
    f->params = (f->frame == LSF_NONE16 ? 0 : tcount(f, f->frame)) + (f->vars == NO ? 0 : tcount(f, f->vars));
    f->place = kind == LSF_FN_UNIT && !(owner & SKIP_ROLE) ? (uint32_t)le(rec(f, LSF_UNIT, owner) + 8, 4) : NO;
    f->must_place = f->place != NO;
    f->nb = f->nc = f->nlv = f->nmk = f->nls = f->nrg = f->ndl = f->efloor = f->pure = f->folds = f->scoped = 0;
    f->kat = NO;
    *s = (state){ .pmin = NO, .lmin = NO, .live = true, .v = s->v, .tag = s->tag };
    for (uint32_t i = 0; i < 256; i++) f->vtypes[i] = UNSET;
    for (uint32_t k = 0; k < LS_STACKS; k++) f->own[k] = 0;
    if (f->result == LSF_RESULT_CURRENT) cpush(f, C_ENTRY, f->ret_type);
    if (f->result == LSF_RESULT_OPTIONAL) cpush(f, C_ENTRY, f->holder[f->ret_type]);
    f->floor = f->base_floor = f->nc;
    f->pc = f->start;
    note(f, 0);
    for (;;) {
        insn in;
        f->at = f->off[LSF_CODE] + f->pc;
        if (f->nb > 0 && f->pc == f->blk[f->nb - 1].end - 1) {
            NEED(f->code[f->pc] == LSF_OP_END, DECODING);
            if (!end_body(f)) return false;
            continue;
        }
        NEED(decode(f, f->pc, f->nb > 0 ? f->blk[f->nb - 1].end - 1 : f->end, &in) && in.op != LSF_OP_END, DECODING);
        uint8_t fl = op_flags(in.op);
        NEED(fl & (kind == LSF_FN_PROTOCOL ? P : U), DECODING);
        NEED((f->pure == 0 || (fl & Q)) && (f->folds == 0 || (in.op != LSF_OP_QUERY && in.op != LSF_OP_FOLD)),
             EXPRESSIONS);
        NEED(!f->must_place || in.op == LSF_OP_PLACE, SHAPES);
        if (in.op == LSF_OP_RET) break;
        if (!names(f, &in)) return false;
        f->expr = fl & E;
        f->pend = f->lpop = 0;
        f->low_h = s->h;
        f->pc = in.next;
        if (!step(f, &in)) return false;
        /* An instruction that isn't an expression's ends any: no value
         * from an AS's frame is left below what it popped. */
        NEED(!s->live || (fl & E) || s->pmin == NO || s->pmin >= f->low_h, EXPRESSIONS);
        if (s->live) note(f, 0);
    }
    NEED(f->nb == 0 && f->pc + 1 == f->end, DECODING);
    f->ret_cons = s->live ? s->cons : INF;
    if (!s->live) return true;
    NEED(f->nc == f->base_floor, SHAPES);
    if (f->result != LSF_RESULT_PUSH) {
        NEED(s->h == 0, SHAPES);
    } else {
        NEED(s->h == 1 && (s->v[0] & ~FLAGS) == plain(f, (uint8_t)f->ret_kind, f->ret_type), SHAPES);
        NEED(!(s->v[0] & PEND), EXPRESSIONS);
    }
    return true;
}

/* --- Rules 6, 7 and 8: the graph ------------------------------------------------------ */

/* The next function `g` runs, from *pc: CALL's, AS's, UNIT's, DISCARD's and
 * RUN's; NO at its end, or when its code doesn't decode. */
static uint32_t next_callee(vf *f, uint32_t g, uint32_t *pc) {
    uint32_t end = gfield(f, g, 0, 4) + gfield(f, g, 4, 4);
    while (*pc < end) {
        insn in;
        f->at = f->off[LSF_CODE] + *pc;
        if (!decode(f, *pc, end, &in)) return fail(f, DECODING, f->at), NO;
        *pc = in.next;
        uint32_t x = (uint32_t)in.v[0];
        switch (in.op) {
        case LSF_OP_CALL:
        case LSF_OP_AS: {
            uint32_t want = in.op == LSF_OP_CALL ? LSF_FN_RULE : LSF_FN_AS;
            if (x >= f->n[LSF_FUNC] || gfield(f, x, 18, 1) != want) return fail(f, DECODING, f->at), NO;
            if (in.op == LSF_OP_AS && x <= g) return fail(f, RECURSION, f->at), NO;
            return x;
        }
        case LSF_OP_UNIT:
        case LSF_OP_DISCARD:
            if (x >= f->n[LSF_UNIT]) return fail(f, DECODING, f->at), NO;
            return (uint32_t)le(rec(f, LSF_UNIT, x) + (in.op == LSF_OP_DISCARD ? 4 : 0), 4);
        case LSF_OP_RUN:
        case LSF_OP_RUN_UNTIL:
            if (x >= f->n[LSF_PROTO]) return fail(f, DECODING, f->at), NO;
            return (uint32_t)le(rec(f, LSF_PROTO, x), 4);
        default:
            break;
        }
    }
    return NO;
}

/* A component, its callees done: its bounds, walked until they settle, and
 * the stacks each of its functions can use, its callees' on top. A
 * recursive component's frames nest at most `depth` + 1 deep, a run of AS's
 * between each two (an AS runs a later function, so no AS recurses alone);
 * a protocol runs at most `depth` times at once. */
static bool component(vf *f, const uint32_t *m, uint32_t n, uint32_t id) {
    bool recursive = n > 1 || (f->fl[m[0]] & SELF), protocol = gfield(f, m[0], 18, 1) == LSF_FN_PROTOCOL;
    uint64_t acc[LS_STACKS] = { 0 }, top[LS_STACKS] = { 0 };
    uint32_t as = 0;
    for (uint32_t i = 0; i < n; i++) f->fewest[m[i]] = recursive ? INF : 0;
    for (uint32_t round = 0; recursive && round < (n + 1 < ROUNDS ? n + 1 : ROUNDS); round++) {
        bool changed = false;
        for (uint32_t i = 0; i < n; i++) {
            if (!walk(f, m[i], false)) return false;
            changed = changed || f->ret_cons != f->fewest[m[i]];
            f->fewest[m[i]] = f->ret_cons;
        }
        if (!changed) break;
    }
    for (uint32_t i = 0; i < n; i++) {
        if (!walk(f, m[i], true)) return false;
        f->fewest[m[i]] = f->ret_cons;
        f->at = at_rec(f, LSF_FUNC, m[i]);
        NEED(!recursive || protocol || f->ret_cons != INF, PROGRESS);
        uint64_t depth = protocol ? le(rec(f, LSF_PROTO, f->owner[m[i]]) + 8, 4) : 1;
        if (protocol) f->at = at_rec(f, LSF_PROTO, f->owner[m[i]]);
        NEED(!recursive || (depth >= 1 && depth <= MAX_DEPTH), RECURSION);
        for (uint32_t k = 0; k < LS_STACKS; k++) {
            uint64_t o = f->own[k];
            acc[k] = recursive && protocol ? add(acc[k], depth * o) : acc[k] > o ? acc[k] : o;
        }
        as += gfield(f, m[i], 18, 1) == LSF_FN_AS;
    }
    bool reach = recursive && !protocol;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t pc = gfield(f, m[i], 0, 4), w;
        while ((w = next_callee(f, m[i], &pc)) != NO) {
            if (f->comp[w] == id) continue;
            reach = reach || (f->fl[w] & REACH);
            for (uint32_t k = 0; k < LS_STACKS; k++) {
                if (f->cost[w * LS_STACKS + k] > top[k]) top[k] = f->cost[w * LS_STACKS + k];
            }
        }
        if (f->failed) return false;
    }
    for (uint32_t i = 0; i < n; i++) {
        if (reach) f->fl[m[i]] |= REACH;
        for (uint32_t k = 0; k < LS_STACKS; k++) {
            uint64_t c = recursive && !protocol ? times((MAX_DEPTH + 1) * (uint64_t)(1 + as), acc[k]) : acc[k];
            c = add(c, top[k]);
            f->cost[m[i] * LS_STACKS + k] = c > UINT32_MAX ? UINT32_MAX : (uint32_t)c;
        }
    }
    return true;
}

static void visit(vf *f, uint32_t g, uint32_t *count, uint32_t *ts, uint32_t *ds) {
    f->idx[g] = f->low[g] = (*count)++;
    f->scan[g] = gfield(f, g, 0, 4);
    f->fl[g] |= ONSTACK;
    f->tst[(*ts)++] = g;
    f->dst[(*ds)++] = g;
}

/* Tarjan's strongly connected components, without recursion: each is done
 * as it's found, which is after every one it reaches. */
static bool graph(vf *f) {
    uint32_t nf = f->n[LSF_FUNC], count = 0, ts = 0, ds = 0, comps = 0;
    for (uint32_t g = 0; g < nf; g++) {
        f->idx[g] = f->comp[g] = NO;
        f->fl[g] = 0;
    }
    for (uint32_t root = 0; root < nf; root++) {
        if (f->idx[root] != NO) continue;
        visit(f, root, &count, &ts, &ds);
        while (ds > 0) {
            uint32_t g = f->dst[ds - 1], w = next_callee(f, g, &f->scan[g]);
            if (f->failed) return false;
            if (w != NO) {
                if (w == g) f->fl[g] |= SELF;
                if (f->idx[w] == NO) visit(f, w, &count, &ts, &ds);
                else if ((f->fl[w] & ONSTACK) && f->idx[w] < f->low[g]) f->low[g] = f->idx[w];
                continue;
            }
            ds--;
            if (ds > 0 && f->low[g] < f->low[f->dst[ds - 1]]) f->low[f->dst[ds - 1]] = f->low[g];
            if (f->low[g] != f->idx[g]) continue;
            uint32_t k = ts;
            do k--; while (f->tst[k] != g);
            for (uint32_t j = k; j < ts; j++) {
                f->fl[f->tst[j]] &= (uint8_t)~ONSTACK;
                f->comp[f->tst[j]] = comps;
            }
            if (!component(f, f->tst + k, ts - k, comps)) return false;
            comps++;
            ts = k;
        }
    }
    return true;
}

/* --- The whole -------------------------------------------------------------------------- */

static void *take(uint8_t **p, uint8_t *end, size_t size) {
    uintptr_t at = ((uintptr_t)*p + 7) & ~(uintptr_t)7;
    if (at > (uintptr_t)end || (uintptr_t)end - at < size) return NULL;
    *p = (uint8_t *)(at + size);
    return (void *)at;
}

static void stacks_max(ls_verify_stacks *to, const uint32_t *c) {
    for (uint32_t k = 0; k < LS_STACKS; k++) {
        if (c[k] > to->count[k]) to->count[k] = c[k];
    }
}

lc_result ls_verify(const void *compiled, size_t size, uint64_t layout_id, void *work, size_t work_size,
                    ls_verify_result *result) {
    uint8_t *p = work, *end = work == NULL ? NULL : (uint8_t *)work + work_size;
    vf *f = work == NULL ? NULL : take(&p, end, sizeof *f);
    result->most = (ls_verify_stacks){ 0 };
    result->unit_count = result->protocol_count = 0;
    result->error = (ls_verify_error){ 0, 0 };
    if (f == NULL) return lc_err(LC_ERR_NOMEM);
    __builtin_memset(f, 0, sizeof *f);
    f->b = compiled;
    f->size = size > LSF_MAX_SIZE ? 0 : (uint32_t)size;
    f->error = &result->error;
    bool layout = true;
    if (!header(f, layout_id, &layout)) return lc_err(layout ? LC_ERR_BADMSG : LC_ERR_INVAL);

    /* The memory: by function, field, type and TABLE record; and the walk's. */
    size_t nf = f->n[LSF_FUNC], nt = f->n[LSF_TYPE];
    bool room = (f->fewest = take(&p, end, nf * 8)) != NULL && (f->cost = take(&p, end, nf * 4 * LS_STACKS)) != NULL;
    uint32_t **arrays[] = { &f->idx, &f->low, &f->scan, &f->tst, &f->dst, &f->comp, &f->owner, &f->tstk, &f->tnext };
    for (size_t i = 0; i < sizeof arrays / sizeof arrays[0]; i++) {
        room = room && (*arrays[i] = take(&p, end, (i < 7 ? nf : nt) * 4)) != NULL;
    }
    room = room && (f->fl = take(&p, end, nf)) != NULL && (f->seen = take(&p, end, nt)) != NULL &&
           (f->holder = take(&p, end, f->n[LSF_FIELD] * 2)) != NULL &&
           (f->tmax = take(&p, end, f->n[LSF_TABLE] * 2)) != NULL &&
           (f->s.v = take(&p, end, MAX_SLOTS * 4)) != NULL && (f->s.tag = take(&p, end, MAX_CONTROL * 2)) != NULL;
    for (uint32_t i = 0; room && i < MAX_BLOCKS; i++) {
        state *st[2] = { &f->blk[i].in, &f->blk[i].out };
        for (uint32_t j = 0; room && j < 2; j++) {
            room = (st[j]->v = take(&p, end, MAX_SLOTS * 4)) != NULL &&
                   (st[j]->tag = take(&p, end, MAX_CONTROL * 2)) != NULL;
        }
    }
    if (!room) return lc_err(LC_ERR_NOMEM);

    if (!types(f) || !records(f) || !graph(f)) return lc_err(LC_ERR_BADMSG);
    for (uint32_t u = 0; u < f->n[LSF_UNIT]; u++) {
        const uint8_t *r = rec(f, LSF_UNIT, u);
        uint32_t g = (uint32_t)le(r, 4), skip = (uint32_t)le(r + 4, 4);
        uint64_t depth = le(r + 32, 4);
        f->at = at_rec(f, LSF_UNIT, u);
        if (((f->fl[g] | f->fl[skip]) & REACH) && (depth == 0 || depth > MAX_DEPTH)) {
            fail(f, RECURSION, f->at);
            return lc_err(LC_ERR_BADMSG);
        }
        ls_verify_stacks one = { 0 };
        stacks_max(&one, f->cost + g * LS_STACKS);
        stacks_max(&one, f->cost + skip * LS_STACKS);
        if (one.count[LS_STACK_REGIONS] < UINT32_MAX) one.count[LS_STACK_REGIONS]++;   /* its limit */
        stacks_max(&result->most, one.count);
        if (result->units != NULL && u < result->unit_room) result->units[u] = one;
        if (result->fewest != NULL && u < result->unit_room) result->fewest[u] = f->fewest[g];
    }
    for (uint32_t q = 0; q < f->n[LSF_PROTO]; q++) {
        const uint32_t *c = f->cost + le(rec(f, LSF_PROTO, q), 4) * LS_STACKS;
        stacks_max(&result->most, c);
        if (result->protocols != NULL && q < result->protocol_room) {
            result->protocols[q] = (ls_verify_stacks){ 0 };
            stacks_max(&result->protocols[q], c);
        }
    }
    result->unit_count = f->n[LSF_UNIT];
    result->protocol_count = f->n[LSF_PROTO];
    return lc_ok(0);
}
