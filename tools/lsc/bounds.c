/*
 * bounds.c — lsc_bound: the most memory and window a unit or protocol can
 * use, and the most times it examines one byte, whatever its input: ROADMAP
 * 1.5.
 *
 * docs/vm.md's Memory says how the engine uses memory and window, and how
 * often it examines a byte. The reference interpreter counts the same way
 * (lsc_run's counts), so the tests check every count against these bounds,
 * and reach each bound with an input made for it (tests/corpus/, the
 * reach_ cases).
 *
 * Memory. What a term uses is a function of the bytes it consumes: the most
 * any input that has it consume at most n bytes makes it use. Each such
 * function is bounded here by a concave, non-decreasing, piecewise-linear
 * one, from the fewest bytes the term can consume to the unit's limit, its
 * vertices at whole bytes and whole bytes of memory. A term has two sets of
 * them, each standing for the most of its functions:
 *   - r: what it leaves in the output area once it's done, a list's
 *     elements and a value held by pointer, for a parse that gets that far;
 *   - p: the most it holds at once above where it started, for any parse,
 *     failing ones included: r, and what it holds only for a while, which is
 *     a list's elements on the construction stack, both copies as they move
 *     to the output area, and a dropped record's frame.
 * A sequence leaves what its parts leave: their r convolved, the most of
 * f(a) + g(b) with a + b = n, which for concave functions is their segments
 * merged by slope. Its peak is in one of its parts, with what the parts
 * before it left. A list of elements of at least m bytes each holds the most
 * with as many elements as it can of the size that holds the most per byte,
 * and past its count, all of them at its count, larger. That takes a
 * fractional count, so the bound is within one element of what an input can
 * reach, for each list.
 *
 * A unit's bound is the most of its p at its limit; a protocol's, the most,
 * over its statements, of what the units it holds leave, and what the
 * statement uses.
 *
 * Window. A unit uses its bytes from its start to the last one it looks at:
 * at most its limit, and at most the most bytes it can consume and one
 * more. A protocol holds the bytes of each unit it holds, and each search
 * open looks ahead of what's read, for as long as its delimiter, less a
 * byte. The window to give a protocol adds the largest limit of a unit it
 * runs: the room that keeps the engine from sliding bytes down at every
 * unit, which it sizes by the limits of the units it has started.
 *
 * Examinations. A byte is examined once by the unit that reads it, and once
 * by each search that looks at it: an until inside a unit, a region's
 * search open over it, and the search that found a delimiter the next
 * statement then reads.
 */

#include "lsc.h"

#define FAR  UINT64_MAX              /* no bound, or no limit */
#define HUGE ((uint64_t)1 << 56)     /* bytes and memory past this are no bound lsc states */

/* The most functions a set keeps before it's bounded by their hull. */
#define MAX_SET 16

__extension__ typedef unsigned __int128 u128;

/* --- Functions of the bytes consumed --------------------------------------------- */

typedef struct {
    uint64_t x, y;
} vertex;

/* A concave, non-decreasing function: linear between its vertices, from
 * v[0].x, the fewest bytes, to the limit, where its last vertex is. n == 0
 * is a term that can't get that far. */
typedef struct {
    vertex  *v;
    uint32_t n;
} fn;

/* The most of n functions; none is a term that can't get that far. */
typedef struct {
    fn      *f;
    uint32_t n;
} fset;

/* A term's: what it leaves, and the most it holds at once. */
typedef struct {
    fset r, p;
} summary;

/* Where a term's value goes: nowhere, where whatever holds it holds it, or
 * memory of its own, which the output area gives it (by pointer). ELEMENT
 * is an optional a record's field holds, its has_ in the record, whose
 * element goes by pointer: run.c's open_optional. */
enum { DROP, BUILD, POINT, ELEMENT, MODES };

/* A unit's functions, or an as's over bytes of no known length. */
typedef struct {
    uint64_t  limit;      /* every function ends there */
    uint64_t  slots;      /* depth slots: depth + 1, or 1 with no depth */
    summary **memo;       /* [(rule index * MODES + mode) * slots + slot] */
    uint8_t  *busy;
} scope;

typedef struct {
    lsc_program *program;
    lsc_memory  *memory;      /* the scopes' summaries, given back after each */
    lsc_memory   scratch;     /* what one summary takes to compute, given back after it */
    lsc_error   *error;
    bool         failed;
    lsc_pos      pos;         /* where an error is: the unit's or protocol's name */
    uint32_t     pos_length;
    scope        s;
    uint32_t     n;           /* declarations */
    uint64_t    *most;        /* by declaration: a rule's most bytes, FAR or not known yet (0 with known false) */
    bool        *most_known;
    uint64_t    *finds;       /* by declaration and depth slot, in the scope: an until's nesting */
    bool        *finds_known;
    uint64_t    *bytes;       /* by declaration and depth slot, in the scope: a rule's most bytes */
    bool        *bytes_known;
    uint64_t    *height;      /* by declaration: its longest chain of calls (below) */
    uint8_t     *height_state;
} bb;

static const char out_of_memory[] = "out of memory: lsc ran out of the memory it was given here";
static const char too_big[] = "the memory or window this needs is past 2^56 bytes: no bound lsc states";

static bool fail(bb *b, lsc_pos pos, uint32_t length, const char *message) {
    if (!b->failed) {
        b->failed = true;
        *b->error = (lsc_error){ .pos = pos, .length = length, .message = message };
    }
    return false;
}

static void *keep(bb *b, size_t size) {
    void *p = lsc_allocate(b->memory, size);
    if (p == NULL) fail(b, b->pos, b->pos_length, out_of_memory);
    return p;
}

/* As lsc_allocate, but not zeroed: whatever takes scratch writes it
 * before reading it, and zeroing it was most of lsc_bound's time. */
static void *scratch(bb *b, size_t size) {
    lsc_memory *m = &b->scratch;
    size_t start = (m->used + 7) & ~(size_t)7;
    if (start < m->used || start > m->size || size > m->size - start) {
        fail(b, b->pos, b->pos_length, out_of_memory);
        return NULL;
    }
    m->used = start + size;
    return m->base + start;
}

static uint64_t add(bb *b, uint64_t a, uint64_t c) {
    if (a > HUGE || c > HUGE - a) {
        fail(b, b->pos, b->pos_length, too_big);
        return HUGE;
    }
    return a + c;
}

/* a + c, or FAR past it: for byte counts, which a limit bounds later. */
static uint64_t add_far(uint64_t a, uint64_t c) {
    return a > FAR - c ? FAR : a + c;
}

static uint64_t mul_far(uint64_t a, uint64_t c) {
    if (a == 0 || c == 0) return 0;
    return a > FAR / c ? FAR : a * c;
}

static uint64_t at_most(uint64_t a, uint64_t c) {
    return a < c ? a : c;
}

/* ceil(n / d), d > 0, or HUGE + 1 past HUGE. lightc has no libgcc, so
 * no 128-bit division: 64-bit division when n fits, and otherwise long
 * division over n's low half, the high half being less than d when the
 * quotient fits in 64 bits. */
static uint64_t ceil_div(u128 n, uint64_t d) {
    uint64_t hi = (uint64_t)(n >> 64), lo = (uint64_t)n, q;
    if (hi == 0) {
        q = lo / d;
        if (q > HUGE) return HUGE + 1;
        return q + (lo % d != 0);
    }
    if (hi >= d) return HUGE + 1;
    u128 rem = hi;
    q = 0;
    for (int i = 63; i >= 0; i--) {
        rem = (rem << 1) | ((lo >> i) & 1);
        q <<= 1;
        if (rem >= d) {
            rem -= d;
            q |= 1;
        }
    }
    if (q > HUGE) return HUGE + 1;
    return q + (rem != 0);
}

/* y at x on the segment from a to c, rounded up: a.x <= x <= c.x. */
static uint64_t between(vertex a, vertex c, uint64_t x) {
    if (x <= a.x || c.y <= a.y) return x <= a.x ? a.y : (c.y > a.y ? c.y : a.y);
    return a.y + ceil_div((u128)(c.y - a.y) * (x - a.x), c.x - a.x);
}

/* f(x), rounded up; x >= f's first byte. */
static uint64_t value_at(fn f, uint64_t x) {
    for (uint32_t i = 1; i < f.n; i++) {
        if (x <= f.v[i].x) return between(f.v[i - 1], f.v[i], x);
    }
    return f.v[f.n - 1].y;
}

/* Vertices on their way to a function, in scratch. */
typedef struct {
    vertex  *v;
    uint32_t n, room;
} points;

static bool push(bb *b, points *p, uint64_t x, uint64_t y) {
    if (y > HUGE) return fail(b, b->pos, b->pos_length, too_big);
    if (p->n == p->room) {
        uint32_t room = p->room == 0 ? 16 : p->room * 2;
        vertex *v = scratch(b, (size_t)room * sizeof *v);
        if (v == NULL) return false;
        for (uint32_t i = 0; i < p->n; i++) v[i] = p->v[i];
        p->v = v;
        p->room = room;
    }
    p->v[p->n++] = (vertex){ x, y };
    return true;
}

/* Whether m is above the line from a to c, with a.x < m.x < c.x: whether
 * (m.y - a.y)(c.x - a.x) > (c.y - a.y)(m.x - a.x). Unsigned, with the signs
 * apart: clang checks a signed 128-bit product for UBSan with compiler-rt's
 * __muloti4, which isn't there to link on aarch64. */
static bool above(vertex a, vertex m, vertex c) {
    bool m_up = m.y >= a.y, c_up = c.y >= a.y;
    if (m_up != c_up) return m_up;
    u128 dm = m_up ? m.y - a.y : a.y - m.y, dc = c_up ? c.y - a.y : a.y - c.y;
    u128 lhs = dm * (c.x - a.x), rhs = dc * (m.x - a.x);
    return m_up ? lhs > rhs : lhs < rhs;
}

/* The function of the points, by x and none past the limit: their upper
 * hull, level from its highest point on, and to the limit. */
static fn shape(bb *b, points *p) {
    fn none = { 0 };
    if (p->n == 0 || !push(b, p, 0, 0)) return none;    /* room for the last vertex */
    p->n--;
    vertex *v = p->v;
    uint32_t h = 0;
    for (uint32_t i = 0; i < p->n; i++) {
        vertex c = v[i];
        if (h > 0 && v[h - 1].x == c.x) {
            if (c.y <= v[h - 1].y) continue;
            h--;
        }
        while (h >= 2 && !above(v[h - 2], v[h - 1], c)) h--;
        v[h++] = c;
    }
    uint32_t top = 0;
    for (uint32_t i = 1; i < h; i++) {
        if (v[i].y > v[top].y) top = i;
    }
    h = top + 1;
    if (v[h - 1].x < b->s.limit) {
        v[h] = (vertex){ b->s.limit, v[h - 1].y };
        h++;
    }
    vertex *out = scratch(b, (size_t)h * sizeof *out);
    if (out == NULL) return none;
    for (uint32_t i = 0; i < h; i++) out[i] = v[i];
    return (fn){ out, h };
}

/* The function level at `y` from `x` bytes on. */
static fn level(bb *b, uint64_t x, uint64_t y) {
    points p = { 0 };
    if (x > b->s.limit || !push(b, &p, x, y)) return (fn){ 0 };
    return shape(b, &p);
}

/* f + c. */
static fn plus(bb *b, fn f, uint64_t c) {
    if (f.n == 0 || c == 0) return f;
    points p = { 0 };
    for (uint32_t i = 0; i < f.n; i++) {
        if (!push(b, &p, f.v[i].x, add(b, f.v[i].y, c))) return (fn){ 0 };
    }
    return shape(b, &p);
}

/* Push f's vertices moved right by `w`, the last at `end`, and level to the
 * limit after: f(x - w) for x <= end, f(end - w) past it. */
static bool push_until(bb *b, points *p, fn f, uint64_t w, uint64_t end) {
    for (uint32_t i = 0; i < f.n; i++) {
        uint64_t x = add_far(f.v[i].x, w);
        if (x <= end) {
            if (!push(b, p, x, f.v[i].y)) return false;
            continue;
        }
        if (i > 0) {
            vertex a = f.v[i - 1], c = f.v[i];
            if (!push(b, p, end, between(a, c, end - w))) return false;
        }
        return true;
    }
    return true;
}

/* f(n - w): the term after w bytes of something that holds nothing. */
static fn shift(bb *b, fn f, uint64_t w) {
    if (f.n == 0 || w == 0) return f;
    if (add_far(f.v[0].x, w) > b->s.limit) return (fn){ 0 };
    points p = { 0 };
    if (!push_until(b, &p, f, w, b->s.limit)) return (fn){ 0 };
    return shape(b, &p);
}

/* f(min(n, most)): a term inside a region of at most `most` bytes. */
static fn cap(bb *b, fn f, uint64_t most) {
    if (f.n == 0 || most >= b->s.limit) return f;
    if (f.v[0].x > most) return (fn){ 0 };
    points p = { 0 };
    if (!push_until(b, &p, f, 0, most)) return (fn){ 0 };
    return shape(b, &p);
}

/* f from `fewest` bytes on: a term that must consume that many. */
static fn from(bb *b, fn f, uint64_t fewest) {
    if (f.n == 0 || fewest <= f.v[0].x) return f;
    if (fewest > b->s.limit) return (fn){ 0 };
    points p = { 0 };
    if (!push(b, &p, fewest, value_at(f, fewest))) return (fn){ 0 };
    for (uint32_t i = 0; i < f.n; i++) {
        if (f.v[i].x > fewest && !push(b, &p, f.v[i].x, f.v[i].y)) return (fn){ 0 };
    }
    return shape(b, &p);
}

/* Whether segment i of f is at least as steep as segment j of g. */
static bool steeper(fn f, uint32_t i, fn g, uint32_t j) {
    u128 fy = f.v[i].y - f.v[i - 1].y, fx = f.v[i].x - f.v[i - 1].x;
    u128 gy = g.v[j].y - g.v[j - 1].y, gx = g.v[j].x - g.v[j - 1].x;
    return fy * gx >= gy * fx;
}

/* The most of f(a) + g(c) for a + c = n: the two one after the other. */
static fn convolve(bb *b, fn f, fn g) {
    fn none = { 0 };
    if (f.n == 0 || g.n == 0) return none;
    uint64_t x = add_far(f.v[0].x, g.v[0].x);
    if (x > b->s.limit) return none;
    uint64_t y = add(b, f.v[0].y, g.v[0].y);
    points p = { 0 };
    if (!push(b, &p, x, y)) return none;
    uint32_t i = 1, j = 1;
    while (x < b->s.limit && (i < f.n || j < g.n)) {
        vertex a, c;
        if (j == g.n || (i < f.n && steeper(f, i, g, j))) {
            a = f.v[i - 1], c = f.v[i++];
        } else {
            a = g.v[j - 1], c = g.v[j++];
        }
        uint64_t dx = c.x - a.x, dy = c.y - a.y;
        if (dx > b->s.limit - x) {
            dy = ceil_div((u128)dy * (b->s.limit - x), dx);
            dx = b->s.limit - x;
        }
        x += dx;
        y = add(b, y, dy);
        if (!push(b, &p, x, y)) return none;
    }
    return shape(b, &p);
}

/* Whether g(x) >= y, exactly, with x >= g's first byte. */
static bool reaches(fn g, uint64_t x, uint64_t y) {
    for (uint32_t i = 1; i < g.n; i++) {
        if (x <= g.v[i].x) {
            vertex a = g.v[i - 1], c = g.v[i];
            u128 dx = c.x - a.x;
            u128 have = (u128)a.y * dx + ((u128)c.y - a.y) * (x - a.x);
            return c.y >= a.y ? have >= (u128)y * dx : a.y >= y;
        }
    }
    return g.v[g.n - 1].y >= y;
}

/* Whether f(x) <= y, exactly, with x >= f's first byte. */
static bool under(fn f, uint64_t x, uint64_t y) {
    for (uint32_t i = 1; i < f.n; i++) {
        if (x <= f.v[i].x) {
            vertex a = f.v[i - 1], c = f.v[i];
            u128 dx = c.x - a.x;
            u128 have = (u128)a.y * dx + ((u128)c.y - a.y) * (x - a.x);
            return have <= (u128)y * dx;
        }
    }
    return f.v[f.n - 1].y <= y;
}

/* Whether g is at least f wherever f is. */
static bool covers(fn g, fn f) {
    if (g.v[0].x > f.v[0].x) return false;
    for (uint32_t i = 0; i < f.n; i++) {
        if (!reaches(g, f.v[i].x, f.v[i].y)) return false;
    }
    for (uint32_t i = 0; i < g.n; i++) {
        if (g.v[i].x >= f.v[0].x && !under(f, g.v[i].x, g.v[i].y)) return false;
    }
    return true;
}

/* The hull of a set's functions: the least concave function above them all. */
static fn hull(bb *b, fset s) {
    points p = { 0 };
    for (uint32_t k = 0; k < s.n; k++) {
        for (uint32_t i = 0; i < s.f[k].n; i++) {
            if (!push(b, &p, s.f[k].v[i].x, s.f[k].v[i].y)) return (fn){ 0 };
        }
    }
    for (uint32_t i = 1; i < p.n; i++) {          /* by x, then y */
        vertex c = p.v[i];
        uint32_t j = i;
        while (j > 0 && (p.v[j - 1].x > c.x || (p.v[j - 1].x == c.x && p.v[j - 1].y > c.y))) {
            p.v[j] = p.v[j - 1];
            j--;
        }
        p.v[j] = c;
    }
    return shape(b, &p);
}

/* --- Sets ---------------------------------------------------------------------- */

static fset one(bb *b, fn f) {
    fset s = { 0 };
    if (f.n == 0) return s;
    fn *a = scratch(b, sizeof *a);
    if (a == NULL) return s;
    a[0] = f;
    return (fset){ a, 1 };
}

/* The set with f too, without what's under another. */
static fset with(bb *b, fset s, fn f) {
    if (f.n == 0) return s;
    for (uint32_t i = 0; i < s.n; i++) {
        if (covers(s.f[i], f)) return s;
    }
    fn *a = scratch(b, ((size_t)s.n + 1) * sizeof *a);
    if (a == NULL) return (fset){ 0 };
    uint32_t n = 0;
    for (uint32_t i = 0; i < s.n; i++) {
        if (!covers(f, s.f[i])) a[n++] = s.f[i];
    }
    a[n++] = f;
    fset out = { a, n };
    if (n > MAX_SET) out = one(b, hull(b, out));
    return out;
}

static fset either(bb *b, fset s, fset t) {
    for (uint32_t i = 0; i < t.n; i++) s = with(b, s, t.f[i]);
    return s;
}

static fset set_plus(bb *b, fset s, uint64_t c) {
    fset out = { 0 };
    for (uint32_t i = 0; i < s.n; i++) out = with(b, out, plus(b, s.f[i], c));
    return out;
}

static fset set_shift(bb *b, fset s, uint64_t w) {
    fset out = { 0 };
    for (uint32_t i = 0; i < s.n; i++) out = with(b, out, shift(b, s.f[i], w));
    return out;
}

static fset set_cap(bb *b, fset s, uint64_t most) {
    fset out = { 0 };
    for (uint32_t i = 0; i < s.n; i++) out = with(b, out, cap(b, s.f[i], most));
    return out;
}

static fset set_from(bb *b, fset s, uint64_t fewest) {
    fset out = { 0 };
    for (uint32_t i = 0; i < s.n; i++) out = with(b, out, from(b, s.f[i], fewest));
    return out;
}

static fset set_convolve(bb *b, fset s, fset t) {
    fset out = { 0 };
    for (uint32_t i = 0; i < s.n; i++) {
        for (uint32_t j = 0; j < t.n; j++) out = with(b, out, convolve(b, s.f[i], t.f[j]));
    }
    return out;
}

/* The fewest bytes of any of the set's functions, or FAR for none. */
static uint64_t fewest(fset s) {
    uint64_t m = FAR;
    for (uint32_t i = 0; i < s.n; i++) m = at_most(m, s.f[i].v[0].x);
    return m;
}

/* The most of the set at `x` bytes, or 0 for none. */
static uint64_t most_at(fset s, uint64_t x) {
    uint64_t m = 0;
    for (uint32_t i = 0; i < s.n; i++) {
        if (s.f[i].v[0].x <= x) {
            uint64_t y = value_at(s.f[i], x);
            if (y > m) m = y;
        }
    }
    return m;
}

/* Copies into the scope's memory, which outlives scratch. */
static fset kept(bb *b, fset s) {
    fn *a = s.n == 0 ? NULL : keep(b, (size_t)s.n * sizeof *a);
    if (s.n > 0 && a == NULL) return (fset){ 0 };
    for (uint32_t i = 0; i < s.n; i++) {
        vertex *v = keep(b, (size_t)s.f[i].n * sizeof *v);
        if (v == NULL) return (fset){ 0 };
        for (uint32_t k = 0; k < s.f[i].n; k++) v[k] = s.f[i].v[k];
        a[i] = (fn){ v, s.f[i].n };
    }
    return (fset){ a, s.n };
}

/* --- Lists --------------------------------------------------------------------- */

/* Push the vertex (x, y), or where the segment to it from the last one
 * crosses `end`, slope dy/dx; false once past `end`. */
static bool toward(bb *b, points *p, u128 x, u128 y, uint64_t dx, uint64_t dy, uint64_t end, bool *past) {
    if (*past) return true;
    if (x <= end) {
        if (y > HUGE) return fail(b, b->pos, b->pos_length, too_big);
        return push(b, p, (uint64_t)x, (uint64_t)y);
    }
    *past = true;
    if (p->n == 0) return true;
    vertex last = p->v[p->n - 1];
    uint64_t at = dx == 0 ? last.y : last.y + ceil_div((u128)dy * (end - last.x), dx);
    return push(b, p, end, at);
}

/* k elements, each of the function h of its bytes and its separator's, with
 * lo <= k <= hi, as a function of the list's bytes, the first element having
 * no separator: `sep` bytes less. hi is FAR with no bound on the count.
 *
 * The most for N bytes is the most of k h(N / k) over k, a real number of
 * elements: with h concave that's all elements of one size. Elements of x*
 * bytes, h's vertex with the most memory per byte, hold the most; at lo
 * elements and fewer bytes, lo smaller ones; past hi x* bytes, hi larger
 * ones. A whole number of elements holds at most one element less. */
static fn elements(bb *b, fn h, uint64_t lo, uint64_t hi, uint64_t sep, lsc_pos pos, uint32_t length) {
    fn none = { 0 };
    if (h.n == 0) {
        return lo == 0 ? level(b, 0, 0) : none;
    }
    uint64_t end = add_far(b->s.limit, sep);
    points p = { 0 };
    bool past = false;
    uint64_t m = h.v[0].x;
    if (m == 0) {
        if (hi == FAR) {
            if (h.v[h.n - 1].y == 0) return level(b, 0, 0);
            fail(b, pos, length, "a repetition of what can match nothing, with no bound on its count, "
                                 "holds memory lsc can't bound");
            return none;
        }
        for (uint32_t i = 0; i < h.n; i++) {
            uint64_t dx = i == 0 ? 0 : h.v[i].x - h.v[i - 1].x, dy = i == 0 ? 0 : h.v[i].y - h.v[i - 1].y;
            if (!toward(b, &p, (u128)hi * h.v[i].x, (u128)hi * h.v[i].y, dx, dy, end, &past)) return none;
        }
    } else {
        uint32_t s = 0;     /* x*: the most per byte, the furthest of equals */
        for (uint32_t i = 1; i < h.n; i++) {
            if ((u128)h.v[i].y * h.v[s].x >= (u128)h.v[s].y * h.v[i].x) s = i;
        }
        if (lo > 0) {
            for (uint32_t i = 0; i <= s; i++) {
                uint64_t dx = i == 0 ? 0 : h.v[i].x - h.v[i - 1].x, dy = i == 0 ? 0 : h.v[i].y - h.v[i - 1].y;
                if (!toward(b, &p, (u128)lo * h.v[i].x, (u128)lo * h.v[i].y, dx, dy, end, &past)) return none;
            }
        } else if (!push(b, &p, 0, 0)) {
            return none;
        }
        if (hi > lo) {
            uint64_t cut = hi == FAR ? end : hi;
            u128 far_x = (u128)cut * h.v[s].x;
            if (hi == FAR || far_x > end) {
                if (!toward(b, &p, (u128)end + 1, 0, h.v[s].x, h.v[s].y, end, &past)) return none;
            } else {
                if (!toward(b, &p, far_x, (u128)hi * h.v[s].y, h.v[s].x, h.v[s].y, end, &past)) return none;
            }
        }
        uint64_t k = hi > lo ? hi : lo;
        for (uint32_t i = s + 1; i < h.n && k != FAR; i++) {
            uint64_t dx = h.v[i].x - h.v[i - 1].x, dy = h.v[i].y - h.v[i - 1].y;
            if (!toward(b, &p, (u128)k * h.v[i].x, (u128)k * h.v[i].y, dx, dy, end, &past)) return none;
        }
        if (p.n == 0) return none;         /* lo elements don't fit */
    }
    /* The first element has no separator: G(N + sep), from N = 0. */
    if (sep > 0) {
        points q = { 0 };
        for (uint32_t i = 0; i < p.n; i++) {
            if (p.v[i].x < sep) continue;
            if (q.n == 0 && p.v[i].x > sep && i > 0) {
                if (!push(b, &q, 0, between(p.v[i - 1], p.v[i], sep))) return none;
            }
            if (!push(b, &q, p.v[i].x - sep, p.v[i].y)) return none;
        }
        if (q.n == 0) return none;
        p = q;
    }
    fn g = shape(b, &p);
    return g;
}

/* --- Expressions --------------------------------------------------------------- */

static uint64_t most_bytes(bb *b, const lsc_term *t);

static bool same_text(lsc_bytes a, const char *c) {
    uint32_t i = 0;
    for (; i < a.length; i++) {
        if (c[i] == '\0' || (char)a.data[i] != c[i]) return false;
    }
    return c[i] == '\0';
}

/* The largest value an integer type holds. */
static uint64_t type_most(const lsc_type *t) {
    if (t == NULL) return FAR;
    if (t->kind == LSC_TY_BOOL) return 1;
    if (t->kind != LSC_TY_INT || t->width >= 8) return FAR;
    uint32_t bits = 8u * t->width - (t->is_signed ? 1 : 0);
    return ((uint64_t)1 << bits) - 1;
}

static const lsc_param *nth_param(const lsc_decl *d, const lsc_param *p, uint32_t *i) {
    uint32_t k = 0;
    for (const lsc_param *q = d->params; q != NULL; q = q->next, k++) {
        if (q == p) {
            *i = k;
            return q;
        }
    }
    return NULL;
}

/* What a protocol's parameters can be, as the statement that ran it gave
 * them: by parameter, the largest value, or a span's longest length. */
typedef struct {
    const lsc_decl *decl;
    const uint64_t *most;
} params;

static uint64_t expr_most(bb *b, const lsc_expr *e, const params *ps, uint32_t depth);

/* A member's largest value, or longest span. */
static uint64_t member_most(bb *b, const lsc_member *m, uint32_t depth) {
    if (m == NULL || m->type == NULL) return FAR;
    if (m->type->kind != LSC_TY_SPAN) return type_most(m->type);
    if (m->item == NULL || depth > 16) return FAR;
    if (m->item->kind == LSC_I_LET) return expr_most(b, m->item->expr, NULL, depth + 1);
    return m->item->term != NULL ? most_bytes(b, m->item->term) : FAR;
}

/* The largest value an integer expression can have, or the longest span a
 * span expression can be: FAR when lsc can't tell. */
static uint64_t expr_most(bb *b, const lsc_expr *e, const params *ps, uint32_t depth) {
    if (e == NULL) return FAR;
    if (e->is_const && e->type != NULL && e->type->kind == LSC_TY_SPAN) return e->bytes.length;
    if (e->is_const && (e->type == NULL || e->type->kind != LSC_TY_SPAN)) return e->folded;
    switch ((lsc_expr_kind)e->kind) {
    case LSC_E_INT:
    case LSC_E_BOOL:   return e->value;
    case LSC_E_STRING: return e->bytes.length;
    case LSC_E_MORE:
    case LSC_E_IS:
    case LSC_E_IN:     return 1;
    case LSC_E_NAME:
        if (e->param != NULL) {
            uint32_t i;
            if (ps != NULL && ps->most != NULL && nth_param(ps->decl, e->param, &i) != NULL) return ps->most[i];
            return e->param->type == LSC_TYPE_BOOL ? 1 : FAR;
        }
        if (e->member != NULL) return member_most(b, e->member, depth);
        return FAR;
    case LSC_E_FIELD:
        return member_most(b, e->member, depth);
    case LSC_E_UNARY:
        return e->op == LSC_OP_NOT ? 1 : FAR;
    case LSC_E_BINARY: {
        switch ((lsc_op)e->op) {
        case LSC_OP_OR: case LSC_OP_AND: case LSC_OP_EQ: case LSC_OP_NE: case LSC_OP_IEQ:
        case LSC_OP_LT: case LSC_OP_LE: case LSC_OP_GT: case LSC_OP_GE:
            return 1;
        default:
            break;
        }
        if (e->type != NULL && e->type->kind == LSC_TY_INT && e->type->is_signed) return FAR;
        uint64_t a = expr_most(b, e->a, ps, depth), c = expr_most(b, e->b, ps, depth);
        switch ((lsc_op)e->op) {
        case LSC_OP_ADD:      return add_far(a, c);
        case LSC_OP_SUB:
        case LSC_OP_DIV:
        case LSC_OP_SHR:      return a;
        case LSC_OP_MUL:      return mul_far(a, c);
        case LSC_OP_MOD:      return c == FAR || c == 0 ? a : at_most(a, c - 1);
        case LSC_OP_AND_BITS: return at_most(a, c);
        default:              return FAR;
        }
    }
    case LSC_E_IF:
        if (e->b == NULL || e->c == NULL) return FAR;
        {
            uint64_t a = expr_most(b, e->b, ps, depth), c = expr_most(b, e->c, ps, depth);
            return a > c ? a : c;
        }
    case LSC_E_CALL: {
        const lsc_expr *a0 = e->args != NULL ? e->args->expr : NULL;
        if (same_text(e->name, "length") || same_text(e->name, "ltrim") || same_text(e->name, "rtrim")) {
            return expr_most(b, a0, ps, depth);
        }
        if (same_text(e->name, "min") && e->args != NULL && e->args->next != NULL) {
            return at_most(expr_most(b, a0, ps, depth), expr_most(b, e->args->next->expr, ps, depth));
        }
        if (same_text(e->name, "max") && e->args != NULL && e->args->next != NULL) {
            uint64_t a = expr_most(b, a0, ps, depth), c = expr_most(b, e->args->next->expr, ps, depth);
            return a > c ? a : c;
        }
        if (same_text(e->name, "any") || same_text(e->name, "all") || same_text(e->name, "unique") ||
            same_text(e->name, "iunique") || same_text(e->name, "has")) {
            return 1;
        }
        return type_most(e->type);
    }
    case LSC_E_SUBSCRIPT:
        if (e->a != NULL && e->a->type != NULL && e->a->type->kind == LSC_TY_SPAN) return 255;
        return type_most(e->type);
    case LSC_E_AS:
        if (e->term == NULL) return FAR;
        if (e->type != NULL && e->type->kind == LSC_TY_SPAN) return most_bytes(b, e->term);
        return type_most(e->type);
    default:
        return type_most(e->type);
    }
}

/* The fewest an integer expression can be: its value if it's a constant. */
static uint64_t expr_least(const lsc_expr *e) {
    return e != NULL && e->is_const ? e->folded : 0;
}

/* A quantifier's least and most counts. */
static void counts(bb *b, const lsc_quant *q, bool sep, uint64_t *lo, uint64_t *hi) {
    switch ((lsc_quant_kind)q->kind) {
    case LSC_Q_NONE:     *lo = 1; *hi = sep ? FAR : 1; return;
    case LSC_Q_OPTIONAL: *lo = 0; *hi = 1; return;
    case LSC_Q_STAR:     *lo = 0; *hi = FAR; return;
    case LSC_Q_PLUS:     *lo = 1; *hi = FAR; return;
    case LSC_Q_RANGE:
        *lo = expr_least(q->min);
        *hi = q->max == NULL ? FAR : expr_most(b, q->max, NULL, 0);
        return;
    case LSC_Q_EXACT:
        *lo = expr_least(q->min);
        *hi = expr_most(b, q->min, NULL, 0);
        return;
    }
    *lo = 0;
    *hi = FAR;
}

/* --- Most bytes ------------------------------------------------------------------ */

static uint64_t delims_most(bb *b, const lsc_expr_list *d, const params *ps) {
    uint64_t n = 0;
    for (; d != NULL; d = d->next) n = add_far(n, expr_most(b, d->expr, ps, 0));
    return at_most(n, 256);
}

static uint64_t most_bytes_at(bb *b, const lsc_term *t, uint64_t depth);

/* The longest chain of calls a rule's term can make, one inside another,
 * or FAR for a rule that can reach a rule that reaches itself. With at least
 * that many calls left, no call in it fails for its depth, so the rule is
 * what it is with any more: the depth-aware memos keep it at its height, not
 * at each depth slot. */
static uint64_t height(bb *b, const lsc_decl *d) {
    enum { UNKNOWN, WORKING, KNOWN };
    if (d->recursive) return FAR;
    if (b->height_state[d->index] == KNOWN) return b->height[d->index];
    if (b->height_state[d->index] == WORKING) return FAR;
    b->height_state[d->index] = WORKING;
    uint64_t h = 0;
    for (uint32_t i = 0; i < d->dep_count && h != FAR; i++) {
        const lsc_decl *e = d->deps[i];
        if (e->term == NULL) continue;
        uint64_t he = height(b, e);
        h = he == FAR ? FAR : (he + 1 > h ? he + 1 : h);
    }
    b->height[d->index] = h;
    b->height_state[d->index] = KNOWN;
    return h;
}

/* `depth` calls left for `d`, or fewer that make no difference. */
static uint64_t enough(bb *b, const lsc_decl *d, uint64_t depth) {
    if (depth == FAR) return FAR;
    uint64_t h = height(b, d);
    return h < depth ? h : depth;
}

/* The most bytes a term can consume, or FAR with no bound but its unit's
 * limit. A rule that can reach itself has none. */
static uint64_t most_bytes(bb *b, const lsc_term *t) {
    return most_bytes_at(b, t, FAR);
}

/* The same with `depth` rule calls left, or FAR: a call past them fails,
 * having read nothing, so a rule that reaches itself has a bound then. */
static uint64_t most_bytes_at(bb *b, const lsc_term *t, uint64_t depth) {
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_STRING: return t->bytes.length;
    case LSC_T_CLASS:  return 1;
    case LSC_T_NUMBER: return t->number.width;
    case LSC_T_DIGITS: {
        uint64_t lo, hi;
        counts(b, &t->quant, false, &lo, &hi);
        return hi;
    }
    case LSC_T_BYTES:
        return t->count != NULL ? expr_most(b, t->count, NULL, 0) : FAR;
    case LSC_T_REF: {
        const lsc_decl *d = t->decl;
        if (d->kind == LSC_D_CLASS) return 1;
        if (d->term == NULL) return FAR;
        if (depth == 0) return 0;          /* DEPTH */
        if (depth != FAR) {
            uint64_t next = enough(b, d, depth - 1);
            size_t k = (size_t)d->index * b->s.slots + next;
            if (!b->bytes_known[k]) {
                b->bytes_known[k] = true;
                b->bytes[k] = most_bytes_at(b, d->term, next);
            }
            return b->bytes[k];
        }
        if (d->recursive) return FAR;
        if (!b->most_known[d->index]) {
            b->most_known[d->index] = true;
            b->most[d->index] = FAR;      /* while it's computed */
            b->most[d->index] = most_bytes_at(b, d->term, FAR);
        }
        return b->most[d->index];
    }
    case LSC_T_RECORD: {
        uint64_t n = 0;
        for (const lsc_item *i = t->items; i != NULL; i = i->next) {
            if (i->term != NULL) n = add_far(n, most_bytes_at(b, i->term, depth));
        }
        return n;
    }
    case LSC_T_SEQ: {
        uint64_t n = 0;
        for (const lsc_term *e = t->terms; e != NULL; e = e->next) n = add_far(n, most_bytes_at(b, e, depth));
        return n;
    }
    case LSC_T_ALT: {
        uint64_t n = 0;
        for (const lsc_term *e = t->terms; e != NULL; e = e->next) {
            uint64_t m = most_bytes_at(b, e, depth);
            if (m > n) n = m;
        }
        return n;
    }
    case LSC_T_CHOICE:
    case LSC_T_MATCH: {
        uint64_t n = 0;
        for (const lsc_arm *a = t->arms; a != NULL; a = a->next) {
            uint64_t m = most_bytes_at(b, a->term, depth);
            if (m > n) n = m;
        }
        return n;
    }
    case LSC_T_REPEAT:
    case LSC_T_SEP: {
        uint64_t lo, hi;
        counts(b, &t->quant, t->kind == LSC_T_SEP, &lo, &hi);
        uint64_t n = mul_far(hi, most_bytes_at(b, t->body, depth));
        if (t->kind == LSC_T_SEP && hi > 0) n = add_far(n, mul_far(hi - 1, most_bytes_at(b, t->sep, depth)));
        return n;
    }
    case LSC_T_IF:
    case LSC_T_SPAN:
    case LSC_T_SKIP:
        return most_bytes_at(b, t->body, depth);
    case LSC_T_SIZED: {
        uint64_t most = t->max != NULL ? expr_most(b, t->max, NULL, 0)
                      : t->number.width >= 8 ? FAR : ((uint64_t)1 << (8 * t->number.width)) - 1;
        return add_far(t->number.width, at_most(most, most_bytes_at(b, t->body, depth)));
    }
    case LSC_T_IN:
        return t->count != NULL ? at_most(expr_most(b, t->count, NULL, 0), most_bytes_at(b, t->body, depth)) : FAR;
    case LSC_T_PAD: {
        uint64_t n = expr_most(b, t->count, NULL, 0);
        return n == FAR || n == 0 ? n : n - 1;
    }
    case LSC_T_END:
    case LSC_T_EMPTY:
        return 0;
    }
    return FAR;
}

/* --- Memory ----------------------------------------------------------------------- */

static uint64_t rounded(uint64_t n) {
    return n > FAR - 7 ? FAR : (n + 7) & ~(uint64_t)7;
}

static uint64_t size_of(const lsc_type *t) {
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_BOOL:  return 1;
    case LSC_TY_INT:
    case LSC_TY_FLOAT: return t->width == 3 ? 4 : t->width;
    case LSC_TY_SPAN:
    case LSC_TY_LIST:  return 16;
    default:           return t->size;
    }
}

/* What rounding a list's elements up to 8 bytes can add: 0 when their size
 * is a multiple of 8, else at most 8 less the alignment the size has. */
static uint64_t rounding(uint64_t size) {
    if (size % 8 == 0) return 0;
    uint64_t a = size % 4 == 0 ? 4 : size % 2 == 0 ? 2 : 1;
    return 8 - a;
}

static summary nothing(bb *b, uint64_t bytes) {
    return (summary){ one(b, level(b, bytes, 0)), one(b, level(b, 0, 0)) };
}

/* Then `t`: what the parts before it left stays while it runs. */
static void then(bb *b, summary *s, summary t) {
    s->p = either(b, s->p, set_convolve(b, s->r, t.p));
    s->r = set_convolve(b, s->r, t.r);
}

/* Memory of its own from the start, `size` bytes, rounded. */
static void own(bb *b, summary *s, uint64_t size) {
    if (size == 0) return;
    s->r = set_plus(b, s->r, rounded(size));
    s->p = set_plus(b, s->p, rounded(size));
}

/* Memory of its own at the end, once the value's known. */
static void own_after(bb *b, summary *s, uint64_t size) {
    if (size == 0) return;
    s->r = set_plus(b, s->r, rounded(size));
    s->p = either(b, s->p, s->r);
}

static bool term_memory(bb *b, const lsc_term *t, uint8_t mode, uint64_t depth, summary *s);

/* What an expression's as parses hold: their frames on the construction
 * stack while it's evaluated (`held`), and the lists and values by pointer
 * they leave in the output area (`left`). An as reads a span, at most the
 * unit's limit long when the unit has no span parameters. */
static bool expr_memory(bb *b, const lsc_expr *e, uint64_t depth, uint64_t *held, uint64_t *left) {
    if (e == NULL || b->failed) return !b->failed;
    if (e->kind == LSC_E_AS && e->term != NULL) {
        summary s;
        if (!expr_memory(b, e->a, depth, held, left) || !term_memory(b, e->term, BUILD, depth, &s)) return false;
        const lsc_type *t = e->term->type;
        uint64_t frame = 0;
        if (t != NULL && (t->kind == LSC_TY_RECORD || t->kind == LSC_TY_VARIANT || t->kind == LSC_TY_OPTIONAL)) {
            frame = rounded(size_of(t));
        }
        uint64_t n = b->s.limit;
        *held = add(b, *held, add(b, frame, most_at(s.p, n)));
        *left = add(b, *left, most_at(s.r, n));
        return !b->failed;
    }
    if (!expr_memory(b, e->a, depth, held, left) || !expr_memory(b, e->b, depth, held, left) ||
        !expr_memory(b, e->c, depth, held, left)) {
        return false;
    }
    for (const lsc_expr_list *l = e->args; l != NULL; l = l->next) {
        if (!expr_memory(b, l->expr, depth, held, left) || !expr_memory(b, l->where, depth, held, left)) return false;
    }
    return true;
}

/* An expression evaluated before what comes next: it consumes nothing. */
static bool then_expr(bb *b, summary *s, const lsc_expr *e, uint64_t depth) {
    uint64_t held = 0, left = 0;
    if (!expr_memory(b, e, depth, &held, &left)) return false;
    if (held == 0 && left == 0) return true;
    then(b, s, (summary){ one(b, level(b, 0, left)), one(b, level(b, 0, held > left ? held : left)) });
    return !b->failed;
}

static bool then_exprs(bb *b, summary *s, const lsc_expr_list *l, uint64_t depth) {
    for (; l != NULL; l = l->next) {
        if (!then_expr(b, s, l->expr, depth)) return false;
    }
    return true;
}

static summary start(bb *b) {
    return nothing(b, 0);
}

/* A rule's memory for `mode`, with `depth` rule calls left. */
static bool rule_memory(bb *b, const lsc_decl *d, uint8_t mode, uint64_t depth, summary *s) {
    depth = enough(b, d, depth);
    uint64_t slot = depth == FAR ? 0 : depth;
    if (depth != FAR && slot >= b->s.slots) {
        return fail(b, d->pos, d->name.length, "internal: a depth past the unit's");
    }
    size_t k = ((size_t)d->index * MODES + mode) * b->s.slots + slot;
    if (b->s.memo[k] != NULL) {
        *s = *b->s.memo[k];
        return true;
    }
    if (b->s.busy[k]) {
        return fail(b, d->pos, d->name.length, "internal: a rule that reaches itself with no depth");
    }
    b->s.busy[k] = 1;
    size_t mark = b->scratch.used;
    summary t;
    bool ok = term_memory(b, d->term, mode, depth, &t);
    summary *kept_s = ok ? keep(b, sizeof *kept_s) : NULL;
    if (kept_s != NULL) {
        kept_s->r = kept(b, t.r);
        kept_s->p = kept(b, t.p);
    }
    b->scratch.used = mark;
    b->s.busy[k] = 0;
    if (b->failed || kept_s == NULL) return false;
    b->s.memo[k] = kept_s;
    *s = *kept_s;
    return true;
}

/* A repetition's or an if's elements, as run.c's start_building has them:
 * each into a list's slot, the optional, or nowhere. */
static bool elements_memory(bb *b, const lsc_term *t, uint8_t mode, uint64_t depth,
                            uint64_t lo, uint64_t hi, const lsc_term *sep, summary *s) {
    summary body, sp = { 0 };
    uint64_t sep_least = 0;
    bool list = mode != DROP && t->type != NULL && t->value_kind == LSC_KIND_VALUE &&
                t->type->kind == LSC_TY_LIST;
    bool optional = mode != DROP && t->type != NULL && t->value_kind == LSC_KIND_VALUE &&
                    t->type->kind == LSC_TY_OPTIONAL;
    uint8_t element = DROP;
    if (optional) element = mode == ELEMENT || t->type->by_pointer ? POINT : BUILD;
    if (list) element = BUILD;
    if (!term_memory(b, t->body, element, depth, &body)) return false;
    if (sep != NULL) {
        if (!term_memory(b, sep, DROP, depth, &sp)) return false;
        sep_least = sep->nullable ? 0 : fewest(sp.r);
        if (sep_least == FAR) sep_least = 0;
    }
    if (optional && mode == POINT) {
        /* The optional at memory of its own: a bound on what run.c's place does. */
        body.r = set_plus(b, body.r, rounded(size_of(t->type)));
        body.p = set_plus(b, body.p, rounded(size_of(t->type)));
    }
    if (!list) {
        /* One element at a time, held nowhere but an optional's slot. */
        summary out = nothing(b, 0);
        uint64_t least = fewest(body.r);
        if (lo > 0 && least != FAR) {
            uint64_t n = add_far(mul_far(lo, least), mul_far(lo - 1, sep_least));
            out = nothing(b, n);
        } else if (lo > 0) {
            out.r = (fset){ 0 };
        }
        if (optional) out.r = either(b, out.r, body.r);
        out.p = either(b, out.p, body.p);
        if (sep != NULL) out.p = either(b, out.p, sp.p);
        *s = out;
        return !b->failed;
    }
    uint64_t e = size_of(t->type->element), round = rounding(e);
    fn h = hull(b, body.r);
    if (body.r.n == 0) h = (fn){ 0 };
    fn h1 = h.n > 0 ? shift(b, plus(b, h, e), sep_least) : h;       /* in the output area */
    fn h2 = h.n > 0 ? shift(b, plus(b, h, 2 * e), sep_least) : h;   /* and as it's copied there */
    fn leaves = elements(b, h1, lo, hi, sep_least, t->pos, 1);
    fn ends = elements(b, h2, lo, hi, sep_least, t->pos, 1);
    if (b->failed) return false;
    summary out = { one(b, plus(b, leaves, round)), one(b, plus(b, ends, 2 * round)) };
    out.p = with(b, out.p, level(b, 0, 0));
    /* During an element: those before it, its slot, and what it holds. */
    if (hi > 0) {
        fn before = elements(b, h1, 0, hi == FAR ? FAR : hi - 1, sep_least, t->pos, 1);
        if (b->failed) return false;
        for (uint32_t i = 0; i < body.p.n; i++) {
            fn during = plus(b, convolve(b, before, body.p.f[i]), add(b, e, round));
            out.p = with(b, out.p, during);
        }
        if (sep != NULL && hi > 1) {
            fn some = elements(b, h1, 1, hi == FAR ? FAR : hi - 1, sep_least, t->pos, 1);
            for (uint32_t i = 0; i < sp.p.n; i++) {
                out.p = with(b, out.p, plus(b, convolve(b, some, sp.p.f[i]), round));
            }
        }
    }
    *s = out;
    return !b->failed;
}

/* A region of between `least` and `most` bytes, after `width` bytes, that
 * the body must consume whole. */
static summary region(bb *b, summary body, uint64_t width, uint64_t least, uint64_t most) {
    summary s;
    s.r = set_shift(b, set_from(b, set_cap(b, body.r, most), least), width);
    s.p = either(b, one(b, level(b, 0, 0)), set_shift(b, set_cap(b, body.p, most), width));
    return s;
}

static bool arms_memory(bb *b, const lsc_term *t, uint8_t mode, uint64_t depth, summary *s) {
    summary out = { 0 };
    out.p = one(b, level(b, 0, 0));
    uint32_t i = 0;
    for (const lsc_arm *a = t->arms; a != NULL; a = a->next, i++) {
        const lsc_member *m = NULL;
        if (t->type != NULL) {
            m = t->type->members;
            for (uint32_t k = 0; m != NULL && k < i; k++) m = m->next;
        }
        uint8_t arm = DROP;
        if (mode != DROP && m != NULL && m->type != NULL) arm = m->by_pointer ? POINT : BUILD;
        summary as;
        if (!term_memory(b, a->term, arm, depth, &as)) return false;
        out.r = either(b, out.r, as.r);
        out.p = either(b, out.p, as.p);
    }
    if (mode == POINT && t->type != NULL) own(b, &out, size_of(t->type));
    *s = out;
    return !b->failed;
}

/* A term's memory, as run.c's structural and term build its value. */
static bool structural_memory(bb *b, const lsc_term *t, uint8_t mode, uint64_t depth, summary *s) {
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_STRING:
        *s = nothing(b, t->bytes.length);
        return true;
    case LSC_T_CLASS:
        *s = nothing(b, 1);
        return true;
    case LSC_T_REF: {
        if (t->decl->kind == LSC_D_CLASS) {
            *s = nothing(b, 1);
            return true;
        }
        summary out = start(b);
        if (!then_exprs(b, &out, t->args, depth)) return false;
        if (depth == 0) {
            out.r = (fset){ 0 };     /* DEPTH */
            *s = out;
            return true;
        }
        summary r;
        if (!rule_memory(b, t->decl, mode, depth == FAR ? FAR : depth - 1, &r)) return false;
        then(b, &out, r);
        *s = out;
        return !b->failed;
    }
    case LSC_T_NUMBER: {
        summary out = start(b);
        if (t->expr != NULL && !then_expr(b, &out, t->expr, depth)) return false;
        then(b, &out, nothing(b, t->number.width));
        if (mode == POINT && t->type != NULL) own_after(b, &out, size_of(t->type));
        *s = out;
        return !b->failed;
    }
    case LSC_T_DIGITS: {
        uint64_t lo, hi;
        counts(b, &t->quant, false, &lo, &hi);
        summary out = start(b);
        if (!then_expr(b, &out, t->quant.min, depth) || !then_expr(b, &out, t->quant.max, depth)) return false;
        then(b, &out, nothing(b, lo));
        if (mode == POINT && t->type != NULL) own_after(b, &out, size_of(t->type));
        *s = out;
        return !b->failed;
    }
    case LSC_T_BYTES:
    case LSC_T_PAD: {
        summary out = start(b);
        if (!then_expr(b, &out, t->count, depth) || !then_exprs(b, &out, t->delims, depth)) return false;
        uint64_t least = t->kind == LSC_T_BYTES && t->count != NULL ? expr_least(t->count) : 0;
        then(b, &out, nothing(b, least));
        if (mode == POINT && t->type != NULL) own_after(b, &out, size_of(t->type));
        *s = out;
        return !b->failed;
    }
    case LSC_T_RECORD: {
        const lsc_type *type = t->type != NULL && t->type->kind == LSC_TY_RECORD ? t->type : NULL;
        summary out = start(b);
        for (const lsc_item *i = t->items; i != NULL && !b->failed; i = i->next) {
            summary it;
            switch ((lsc_item_kind)i->kind) {
            case LSC_I_FIELD: {
                uint8_t m = type == NULL || i->member == NULL ? DROP : !i->member->by_pointer ? BUILD
                          : i->member->type != NULL && i->member->type->kind == LSC_TY_OPTIONAL ? ELEMENT : POINT;
                if (!term_memory(b, i->term, m, depth, &it)) return false;
                then(b, &out, it);
                break;
            }
            case LSC_I_TERM:
                if (!term_memory(b, i->term, DROP, depth, &it)) return false;
                then(b, &out, it);
                break;
            case LSC_I_LET:
                if (!then_expr(b, &out, i->expr, depth)) return false;
                if (type != NULL && i->member != NULL && i->member->by_pointer && i->member->type != NULL) {
                    own_after(b, &out, size_of(i->member->type));
                }
                break;
            case LSC_I_CHECK:
                if (!then_expr(b, &out, i->expr, depth)) return false;
                break;
            }
        }
        if (type != NULL && mode == DROP) {
            /* A frame on the construction stack, its fields built in it,
             * and given back at its end, with what it left. */
            uint64_t least = fewest(out.r);
            out.p = set_plus(b, out.p, rounded(type->size));
            out.r = least == FAR ? (fset){ 0 } : one(b, level(b, least, 0));
        } else if (type != NULL && mode == POINT) {
            own(b, &out, type->size);
        }
        *s = out;
        return !b->failed;
    }
    case LSC_T_SEQ: {
        summary out = start(b);
        bool given = false;
        for (const lsc_term *e = t->terms; e != NULL; e = e->next) {
            bool this_one = !given && (t->value_kind == LSC_KIND_VALUE || t->value_kind == LSC_KIND_PRESENCE) &&
                            e->value_kind == t->value_kind;
            given = given || this_one;
            summary it;
            if (!term_memory(b, e, this_one ? mode : DROP, depth, &it)) return false;
            then(b, &out, it);
        }
        *s = out;
        return !b->failed;
    }
    case LSC_T_ALT: {
        summary out = { 0 };
        out.p = one(b, level(b, 0, 0));
        for (const lsc_term *e = t->terms; e != NULL; e = e->next) {
            summary it;
            if (!term_memory(b, e, t->value_kind == LSC_KIND_VALUE ? mode : DROP, depth, &it)) return false;
            out.r = either(b, out.r, it.r);
            out.p = either(b, out.p, it.p);
        }
        *s = out;
        return !b->failed;
    }
    case LSC_T_REPEAT:
    case LSC_T_SEP: {
        uint64_t lo, hi;
        counts(b, &t->quant, t->kind == LSC_T_SEP, &lo, &hi);
        summary out = start(b), it;
        if (!then_expr(b, &out, t->quant.min, depth) || !then_expr(b, &out, t->quant.max, depth)) return false;
        bool presence = t->value_kind == LSC_KIND_PRESENCE && mode != DROP;
        if (!elements_memory(b, t, presence ? DROP : mode, depth, lo, hi,
                             t->kind == LSC_T_SEP ? t->sep : NULL, &it)) {
            return false;
        }
        then(b, &out, it);
        if (presence && mode == POINT && t->type != NULL) own(b, &out, size_of(t->type));
        *s = out;
        return !b->failed;
    }
    case LSC_T_CHOICE:
        return arms_memory(b, t, mode, depth, s);
    case LSC_T_MATCH: {
        summary out = start(b), it;
        if (!then_expr(b, &out, t->expr, depth)) return false;
        for (const lsc_arm *a = t->arms; a != NULL; a = a->next) {
            if (!then_exprs(b, &out, a->keys, depth)) return false;
        }
        if (!arms_memory(b, t, mode, depth, &it)) return false;
        then(b, &out, it);
        *s = out;
        return !b->failed;
    }
    case LSC_T_IF: {
        summary out = start(b), it;
        if (!then_expr(b, &out, t->expr, depth)) return false;
        bool presence = t->value_kind == LSC_KIND_PRESENCE && mode != DROP;
        if (!elements_memory(b, t, presence ? DROP : mode, depth, 0, 1, NULL, &it)) return false;
        then(b, &out, it);
        if (presence && mode == POINT && t->type != NULL) own(b, &out, size_of(t->type));
        *s = out;
        return !b->failed;
    }
    case LSC_T_SIZED: {
        summary out = start(b), body;
        if (t->expr != NULL && !then_expr(b, &out, t->expr, depth)) return false;
        if (!then_expr(b, &out, t->min, depth) || !then_expr(b, &out, t->max, depth)) return false;
        if (!term_memory(b, t->body, mode, depth, &body)) return false;
        uint64_t most = t->max != NULL ? expr_most(b, t->max, NULL, 0)
                      : t->number.width >= 8 ? FAR : ((uint64_t)1 << (8 * t->number.width)) - 1;
        then(b, &out, region(b, body, t->number.width, expr_least(t->min), most));
        *s = out;
        return !b->failed;
    }
    case LSC_T_IN: {
        summary out = start(b), body;
        if (!then_expr(b, &out, t->count, depth) || !then_exprs(b, &out, t->delims, depth)) return false;
        if (!term_memory(b, t->body, mode, depth, &body)) return false;
        uint64_t least = t->count != NULL ? expr_least(t->count) : 0;
        uint64_t most = t->count != NULL ? expr_most(b, t->count, NULL, 0) : FAR;
        then(b, &out, region(b, body, 0, least, most));
        *s = out;
        return !b->failed;
    }
    case LSC_T_SPAN: {
        summary out;
        if (!term_memory(b, t->body, DROP, depth, &out)) return false;
        if (mode == POINT && t->type != NULL) own_after(b, &out, size_of(t->type));
        *s = out;
        return !b->failed;
    }
    case LSC_T_SKIP:
        return term_memory(b, t->body, DROP, depth, s);
    case LSC_T_END:
    case LSC_T_EMPTY:
        *s = nothing(b, 0);
        return true;
    }
    return fail(b, t->pos, 1, "internal: a term lsc_bound doesn't know");
}

/* run.c's term: a text term's value is the span of what it matched, built
 * from nothing it holds. */
static bool term_memory(bb *b, const lsc_term *t, uint8_t mode, uint64_t depth, summary *s) {
    if (b->failed) return false;
    if (t->value_kind == LSC_KIND_TEXT && mode != DROP) {
        if (!structural_memory(b, t, DROP, depth, s)) return false;
        if (mode == POINT && t->type != NULL) own_after(b, s, size_of(t->type));
        return !b->failed;
    }
    return structural_memory(b, t, mode, depth, s);
}

/* --- Members' terms ------------------------------------------------------------ */

static void link_expr(const lsc_expr *e);

static void link_term(const lsc_term *t) {
    if (t == NULL) return;
    for (const lsc_item *i = t->items; i != NULL; i = i->next) {
        if (i->member != NULL && i->member->item == NULL) i->member->item = (lsc_item *)i;
        link_term(i->term);
        link_expr(i->expr);
    }
    for (const lsc_term *e = t->terms; e != NULL; e = e->next) link_term(e);
    for (const lsc_arm *a = t->arms; a != NULL; a = a->next) link_term(a->term);
    link_term(t->body);
    link_term(t->sep);
    link_expr(t->expr);
    link_expr(t->count);
}

static void link_expr(const lsc_expr *e) {
    if (e == NULL) return;
    if (e->kind == LSC_E_AS) link_term(e->term);
    link_expr(e->a);
    link_expr(e->b);
    link_expr(e->c);
    for (const lsc_expr_list *l = e->args; l != NULL; l = l->next) {
        link_expr(l->expr);
        link_expr(l->where);
    }
}

/* --- Examinations ---------------------------------------------------------------- */

/* How many until searches can be open over one byte inside `t`: an until
 * in a unit is found before its bytes are read, and looks at each of them
 * and its delimiter's once. As parses aren't counted: they read bytes again
 * as expressions do. */
static uint64_t nesting(bb *b, const lsc_term *t, uint64_t depth) {
    if (t == NULL) return 0;
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_BYTES:
        return t->delims != NULL ? 1 : 0;
    case LSC_T_IN:
        return (t->delims != NULL ? 1 : 0) + nesting(b, t->body, depth);
    case LSC_T_REF: {
        const lsc_decl *d = t->decl;
        if (d->kind != LSC_D_RULE || depth == 0) return 0;
        uint64_t next = enough(b, d, depth == FAR ? FAR : depth - 1);
        uint64_t slot = next == FAR ? 0 : next;
        size_t k = (size_t)d->index * b->s.slots + slot;
        if (!b->finds_known[k]) {
            b->finds_known[k] = true;
            b->finds[k] = 0;
            b->finds[k] = nesting(b, d->term, next);
        }
        return b->finds[k];
    }
    default:
        break;
    }
    uint64_t n = 0;
    for (const lsc_item *i = t->items; i != NULL; i = i->next) {
        uint64_t m = nesting(b, i->term, depth);
        if (m > n) n = m;
    }
    for (const lsc_term *e = t->terms; e != NULL; e = e->next) {
        uint64_t m = nesting(b, e, depth);
        if (m > n) n = m;
    }
    for (const lsc_arm *a = t->arms; a != NULL; a = a->next) {
        uint64_t m = nesting(b, a->term, depth);
        if (m > n) n = m;
    }
    uint64_t m = nesting(b, t->body, depth);
    if (m > n) n = m;
    m = nesting(b, t->sep, depth);
    return m > n ? m : n;
}

/* --- Units ---------------------------------------------------------------------- */

static bool span_params(const lsc_decl *d) {
    for (const lsc_param *p = d->params; p != NULL; p = p->next) {
        if (p->type == LSC_TYPE_SPAN) return true;
    }
    return false;
}

/* Whether an as reaches past what the unit's limit bounds: the bytes of a
 * span parameter, of any length. */
static bool as_over_params(const lsc_expr *e);

static bool term_as_over_params(const lsc_term *t) {
    if (t == NULL) return false;
    for (const lsc_item *i = t->items; i != NULL; i = i->next) {
        if (term_as_over_params(i->term) || as_over_params(i->expr)) return true;
    }
    for (const lsc_term *e = t->terms; e != NULL; e = e->next) {
        if (term_as_over_params(e)) return true;
    }
    for (const lsc_arm *a = t->arms; a != NULL; a = a->next) {
        if (term_as_over_params(a->term)) return true;
    }
    return term_as_over_params(t->body) || term_as_over_params(t->sep) || as_over_params(t->expr) ||
           as_over_params(t->count);
}

static bool as_over_params(const lsc_expr *e) {
    if (e == NULL) return false;
    if (e->kind == LSC_E_AS) return true;
    if (as_over_params(e->a) || as_over_params(e->b) || as_over_params(e->c)) return true;
    for (const lsc_expr_list *l = e->args; l != NULL; l = l->next) {
        if (as_over_params(l->expr) || as_over_params(l->where)) return true;
    }
    return false;
}

static bool open_scope(bb *b, uint64_t limit, uint64_t depth) {
    b->s.limit = limit;
    b->s.slots = depth == FAR ? 1 : depth + 1;
    size_t n = (size_t)b->n * MODES * b->s.slots;
    b->s.memo = keep(b, n * sizeof *b->s.memo);
    b->s.busy = keep(b, n);
    b->finds = keep(b, (size_t)b->n * b->s.slots * sizeof *b->finds);
    b->finds_known = keep(b, (size_t)b->n * b->s.slots);
    b->bytes = keep(b, (size_t)b->n * b->s.slots * sizeof *b->bytes);
    b->bytes_known = keep(b, (size_t)b->n * b->s.slots);
    return !b->failed;
}

/* A unit's bounds: its memory and what its value leaves, its window, and
 * how often it examines a byte. */
static bool unit_bounds(bb *b, lsc_decl *u) {
    b->pos = u->pos;
    b->pos_length = u->name.length;
    uint64_t limit = u->expr->folded;
    if (limit > HUGE) {
        return fail(b, u->pos, u->name.length, "a limit past 2^56 bytes: lsc states no bounds for it");
    }
    uint64_t depth = u->depth != NULL ? u->depth->folded : FAR;
    size_t mark = b->memory->used;
    if (!open_scope(b, limit, depth)) return false;
    summary s, dropped;
    bool ok = term_memory(b, u->term, u->type != NULL ? BUILD : DROP, depth, &s) &&
              term_memory(b, u->term, DROP, depth, &dropped);
    if (ok && u->type != NULL) own(b, &s, size_of(u->type));
    if (ok && span_params(u) && term_as_over_params(u->term)) {
        /* An as over a span parameter's bytes: if what it parses can hold
         * more with more bytes, nothing bounds it. */
        ok = fail(b, u->pos, u->name.length,
                  "a unit with a span parameter and an as: lsc can't bound the bytes the as reads");
    }
    if (ok) {
        u->memory = most_at(s.p, limit);
        u->retained = most_at(s.r, limit);
        u->skipped = most_at(dropped.p, limit);
        uint64_t most = most_bytes_at(b, u->term, depth);
        u->pinned = at_most(most, limit);
        u->window = at_most(add_far(most, 1), limit);
        u->room = u->window;
        u->examined = 1 + nesting(b, u->term, depth);
    }
    b->scratch.used = 0;
    b->memory->used = mark;
    return ok && !b->failed;
}

/* --- Protocols ------------------------------------------------------------------- */

/* What a protocol's statements reach, wherever they are. */
typedef struct {
    uint64_t memory, window, room, examined;
    uint64_t tail;          /* examinations past a statement's end that the next one's bytes can have */
    uint32_t *open;         /* by declaration: runs of each protocol open */
} walk;

static uint64_t most_of(uint64_t a, uint64_t c) {
    return a > c ? a : c;
}

/* Whether a protocol, or one it runs, has an until search, and the most
 * until nesting of the units it parses. */
static void tails(bb *b, const lsc_stmt *s, bool *until, uint64_t *nest, uint8_t *seen);

static void tails_of(bb *b, const lsc_decl *p, bool *until, uint64_t *nest, uint8_t *seen) {
    if (seen[p->index]) return;
    seen[p->index] = 1;
    tails(b, p->body, until, nest, seen);
}

static void tails(bb *b, const lsc_stmt *s, bool *until, uint64_t *nest, uint8_t *seen) {
    for (; s != NULL; s = s->next) {
        switch ((lsc_stmt_kind)s->kind) {
        case LSC_S_LET:
        case LSC_S_SKIP:
            if (s->decl->examined > 1 && s->decl->examined - 1 > *nest) *nest = s->decl->examined - 1;
            break;
        case LSC_S_DATA_UNTIL:
        case LSC_S_SKIP_UNTIL:
            *until = true;
            break;
        case LSC_S_RUN:
            if (s->delims != NULL) *until = true;
            tails_of(b, s->decl, until, nest, seen);
            break;
        default:
            break;
        }
        tails(b, s->body, until, nest, seen);
        tails(b, s->orelse, until, nest, seen);
    }
}

/* A block of protocol `p`, with `memory` held by the units it holds and
 * `pinned` bytes of them, `searches` open over it, looking `ahead` bytes. */
static void block_bounds(bb *b, walk *w, const lsc_decl *p, const params *ps, const lsc_stmt *s,
                         uint64_t memory, uint64_t pinned, uint64_t searches, uint64_t ahead);

static void probe_bounds(walk *w, uint64_t pinned, uint64_t ahead) {
    w->window = most_of(w->window, add_far(pinned, add_far(1, ahead)));
}

/* Whether an expression asks for more: the one that looks at the input. */
static bool asks_more(const lsc_expr *e) {
    if (e == NULL) return false;
    if (e->kind == LSC_E_MORE) return true;
    if (asks_more(e->a) || asks_more(e->b) || asks_more(e->c)) return true;
    for (const lsc_expr_list *l = e->args; l != NULL; l = l->next) {
        if (asks_more(l->expr) || asks_more(l->where)) return true;
    }
    return false;
}

static bool statement_asks_more(const lsc_stmt *s) {
    if (asks_more(s->expr) || asks_more(s->count)) return true;
    for (const lsc_expr_list *l = s->args; l != NULL; l = l->next) {
        if (asks_more(l->expr)) return true;
    }
    for (const lsc_expr_list *l = s->delims; l != NULL; l = l->next) {
        if (asks_more(l->expr)) return true;
    }
    return false;
}

static void statement_bounds(bb *b, walk *w, const lsc_decl *p, const params *ps, const lsc_stmt *s,
                             uint64_t *memory, uint64_t *pinned, uint64_t searches, uint64_t ahead) {
    if (statement_asks_more(s)) {
        probe_bounds(w, *pinned, ahead);      /* before what the statement holds */
    }
    switch ((lsc_stmt_kind)s->kind) {
    case LSC_S_LET:
    case LSC_S_SKIP: {
        const lsc_decl *u = s->decl;
        w->memory = most_of(w->memory, add_far(*memory, s->kind == LSC_S_LET ? u->memory : u->skipped));
        w->window = most_of(w->window, add_far(*pinned, add_far(u->window, ahead)));
        w->room = most_of(w->room, u->expr->folded);  /* its limit: the engine knows no less of it */
        w->examined = most_of(w->examined, searches + u->examined + w->tail);
        if (s->kind == LSC_S_LET) {
            uint64_t bytes = u->pinned;
            if (s->count != NULL) bytes = at_most(bytes, expr_most(b, s->count, ps, 0));
            *memory = add_far(*memory, u->retained);
            *pinned = add_far(*pinned, bytes);
        }
        return;
    }
    case LSC_S_DATA:
    case LSC_S_DATA_TO_END:
    case LSC_S_SKIP_TO_END:
    case LSC_S_END:
        probe_bounds(w, *pinned, ahead);
        w->examined = most_of(w->examined, searches + w->tail);
        return;
    case LSC_S_ALIGN:
        probe_bounds(w, *pinned, ahead);
        w->examined = most_of(w->examined, searches + 1 + w->tail);
        return;
    case LSC_S_DATA_UNTIL:
    case LSC_S_SKIP_UNTIL: {
        uint64_t length = delims_most(b, s->delims, ps);
        w->window = most_of(w->window, add_far(*pinned, add_far(length, ahead)));
        w->examined = most_of(w->examined, searches + 1 + w->tail);
        return;
    }
    case LSC_S_RUN: {
        const lsc_decl *q = s->decl;
        if (q->depth != NULL && w->open[q->index] + 1 > q->depth->folded) return;   /* DEPTH */
        uint32_t n = 0;
        for (const lsc_param *x = q->params; x != NULL; x = x->next) n++;
        uint64_t *most = n == 0 ? NULL : scratch(b, n * sizeof *most);
        if (n > 0 && most == NULL) return;
        uint32_t i = 0;
        for (const lsc_expr_list *a = s->args; a != NULL && i < n; a = a->next, i++) {
            most[i] = expr_most(b, a->expr, ps, 0);
        }
        for (; i < n; i++) most[i] = FAR;
        params qs = { q, most };
        uint64_t length = s->delims != NULL ? delims_most(b, s->delims, ps) : 0;
        w->open[q->index]++;
        uint64_t inner = add_far(ahead, length > 0 ? length - 1 : 0);
        block_bounds(b, w, q, &qs, q->body, *memory, *pinned, searches + (s->delims != NULL ? 1 : 0), inner);
        w->open[q->index]--;
        if (s->delims != NULL) {
            probe_bounds(w, *pinned, inner);  /* the delimiter, which must start where q ended */
        }
        return;
    }
    case LSC_S_IF:
        block_bounds(b, w, p, ps, s->body, *memory, *pinned, searches, ahead);
        if (s->orelse != NULL) block_bounds(b, w, p, ps, s->orelse, *memory, *pinned, searches, ahead);
        return;
    case LSC_S_LOOP:
    case LSC_S_WHILE:
        block_bounds(b, w, p, ps, s->body, *memory, *pinned, searches, ahead);
        return;
    case LSC_S_CHECK:
    case LSC_S_VAR:
    case LSC_S_ASSIGN:
        return;
    case LSC_S_DELIVER:
    case LSC_S_SIGNAL:
    case LSC_S_BREAK:
        return;
    }
}

static void block_bounds(bb *b, walk *w, const lsc_decl *p, const params *ps, const lsc_stmt *s,
                         uint64_t memory, uint64_t pinned, uint64_t searches, uint64_t ahead) {
    for (; s != NULL && !b->failed; s = s->next) {
        statement_bounds(b, w, p, ps, s, &memory, &pinned, searches, ahead);
    }
}

/* Whether a protocol's statements have an as anywhere: lsc doesn't bound
 * what one holds there yet. */
static bool stmt_has_as(const lsc_stmt *s) {
    for (; s != NULL; s = s->next) {
        if (as_over_params(s->expr) || as_over_params(s->count)) return true;
        for (const lsc_expr_list *l = s->args; l != NULL; l = l->next) {
            if (as_over_params(l->expr)) return true;
        }
        for (const lsc_expr_list *l = s->delims; l != NULL; l = l->next) {
            if (as_over_params(l->expr)) return true;
        }
        if (stmt_has_as(s->body) || stmt_has_as(s->orelse)) return true;
    }
    return false;
}

static bool protocol_bounds(bb *b, lsc_decl *p) {
    b->pos = p->pos;
    b->pos_length = p->name.length;
    if (stmt_has_as(p->body)) {
        return fail(b, p->pos, p->name.length, "an as in a protocol's statement: lsc can't bound its memory yet");
    }
    size_t mark = b->memory->used;
    walk w = { 0 };
    w.open = keep(b, (size_t)b->n * sizeof *w.open);
    uint8_t *seen = keep(b, b->n);
    if (b->failed) return false;
    bool until = false;
    uint64_t nest = 0;
    tails_of(b, p, &until, &nest, seen);
    w.tail = most_of(until ? 1 : 0, nest);
    w.open[p->index] = 1;
    block_bounds(b, &w, p, NULL, p->body, 0, 0, 0, 0);
    probe_bounds(&w, 0, 0);      /* the end, which must be the input's */
    if (!b->failed) {
        p->memory = w.memory;
        p->retained = 0;
        p->pinned = 0;
        p->window = w.window;
        p->room = add_far(w.window, w.room);
        p->examined = w.examined;
        if (p->window > HUGE || p->room > HUGE || p->memory > HUGE) fail(b, p->pos, p->name.length, too_big);
    }
    b->scratch.used = 0;
    b->memory->used = mark;
    return !b->failed;
}

bool lsc_bound(lsc_program *program, lsc_memory *memory, lsc_error *error) {
    bb b = { .program = program, .memory = memory, .error = error, .n = program->decl_count };
    for (uint32_t i = 0; i < program->decl_count; i++) {
        const lsc_decl *d = program->decls[i];
        if (d->kind == LSC_D_RULE || d->kind == LSC_D_UNIT) link_term(d->term);
    }
    /* Scratch is the top half of what's left, from an offset that's a
     * multiple of 8 as lsc_allocate's are, given back at the end. */
    size_t size = memory->size, left = size - memory->used;
    size_t at = (size - left / 2) & ~(size_t)7;
    if (at < memory->used) at = size;
    lsc_memory_init(&b.scratch, memory->base + at, size - at);
    memory->size = at;
    size_t mark = memory->used;
    b.most = keep(&b, (size_t)b.n * sizeof *b.most);
    b.most_known = keep(&b, b.n);
    b.height = keep(&b, (size_t)b.n * sizeof *b.height);
    b.height_state = keep(&b, b.n);
    for (uint32_t i = 0; i < program->decl_count && !b.failed; i++) {
        lsc_decl *d = program->decls[i];
        if (d->kind == LSC_D_UNIT) unit_bounds(&b, d);
    }
    for (uint32_t i = 0; i < program->decl_count && !b.failed; i++) {
        lsc_decl *d = program->decls[i];
        if (d->kind == LSC_D_PROTOCOL) protocol_bounds(&b, d);
    }
    memory->used = mark;
    memory->size = size;
    return !b.failed;
}
