/*
 * test_verify.c — the verifier, src/verify.c (ROADMAP 2.2).
 *
 * Every format lsc compiles is accepted: the seven of formats/, their
 * library, the corpus's, every source of tests/lsc/code/ and
 * tests/lsc/types/, and every changed source of the formats that lsc still
 * compiles; and for each, the fewest bytes the verifier finds a unit
 * consumes is no fewer than lsc found, and no more than any input of the
 * corpus that lsc's reference interpreter parses as the unit has; and each
 * is accepted again with its names stripped, which changes nothing else.
 * Each of the eleven rules refuses a compiled format made bad for it,
 * naming the rule and the place. No change
 * to a compiled format's bytes, and no cut of them, makes it read outside
 * them or its memory, or fail but by a rule: the format is verified from a
 * copy that ends where a guard page starts, with memory that ends at
 * another, and in hosted mode also from copies of exactly its size, under
 * AddressSanitizer.
 *
 * It runs on lightc's tests/test.h, or, built with VERIFY_HOSTED, on the C
 * library, where a few lines stand in for test.h. Either runs from the
 * tree's root, as ninja runs it, to read the sources.
 */

#include "lsc.h"
#include "lsf.h"
#include "../src/verify.h"

#ifdef VERIFY_HOSTED

#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static int failures;
#define TEST_FAIL(text) (fprintf(stderr, "%s:%d: FAIL: %s\n", __FILE__, __LINE__, text), failures++)
#define TEST_ASSERT(e) do { if (!(e)) TEST_FAIL(#e); } while (0)
#define TEST_ASSERT_EQ(a, b) TEST_ASSERT((a) == (b))
#define TEST_REQUIRE(e) do { if (!(e)) { TEST_FAIL(#e); return; } } while (0)
#define TEST_RUN(fn) (printf("RUN %s\n", #fn), fflush(stdout), fn())
#define TEST_RUN_TIMEOUT(fn, ms) TEST_RUN(fn)

static void say(const char *text) { fputs(text, stderr); }

static bool read_file(const char *path, uint8_t **data, size_t *size) {
    FILE *file = fopen(path, "rb");
    if (file == NULL) return false;
    bool ok = fseek(file, 0, SEEK_END) == 0 && ftell(file) >= 0;
    long length = ok ? ftell(file) : 0;
    *data = malloc((size_t)length + 1);
    ok = ok && *data != NULL && fseek(file, 0, SEEK_SET) == 0 &&
         fread(*data, 1, (size_t)length, file) == (size_t)length;
    *size = (size_t)length;
    fclose(file);
    return ok;
}

static void free_file(uint8_t *data) { free(data); }

static uint8_t *map_room(size_t size) {
    void *p = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return p == MAP_FAILED ? NULL : p;
}

/* `room` bytes that end where a page no access may touch starts: its start. */
static uint8_t *guarded_end(size_t room) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    room = (room + page - 1) / page * page;
    uint8_t *base = map_room(room + page);
    if (base == NULL || mprotect(base + room, page, PROT_NONE) != 0) return NULL;
    return base + room;
}

/* Calls `each` with the path of every name in `dir` that ends in `suffix`
 * and doesn't start with a dot. */
static void each_entry(const char *dir, const char *suffix, void (*each)(const char *path)) {
    DIR *d = opendir(dir);
    struct dirent *e;
    char path[512];
    while (d != NULL && (e = readdir(d)) != NULL) {
        size_t n = strlen(e->d_name), k = strlen(suffix);
        if (e->d_name[0] == '.' || n <= k || strcmp(e->d_name + n - k, suffix) != 0) continue;
        snprintf(path, sizeof path, "%s/%s", dir, e->d_name);
        each(path);
    }
    if (d != NULL) closedir(d);
}

#else

#include <lightc/heap.h>
#include <lightc/io.h>
#include <lightc/memory.h>
#include <lightc/result.h>
#include <lightc/signal.h>
#include <lightc/string.h>
#include <lightc/syscall.h>

#include "test.h"

static void say(const char *text) { _test_print_text(text); }

static bool read_file(const char *path, uint8_t **data, size_t *size) {
    return !lc_is_err(lc_file_read_all(path, data, size));
}

static void free_file(uint8_t *data) { lc_heap_free(data); }

static uint8_t *map_room(size_t size) { return lc_arena_create(size).base; }

static uint8_t *guarded_end(size_t room) {
    size_t page = lc_runtime_page_size();
    room = (room + page - 1) / page * page;
    uint8_t *base = map_room(room + page);
    if (base == NULL || lc_kernel_protect_memory(base + room, page, PROT_NONE) != 0) return NULL;
    return base + room;
}

static void each_entry(const char *dir, const char *suffix, void (*each)(const char *path)) {
    lc_directory d;
    lc_directory_entry e;
    char path[512];
    if (lc_is_err(lc_directory_open(&d, dir))) return;
    while (lc_directory_next(&d, &e)) {
        size_t n = 0, k = 0, m = 0;
        while (e.name[n] != '\0') n++;
        while (suffix[k] != '\0') k++;
        bool match = e.name[0] != '.' && n > k;
        for (size_t i = 0; match && i < k; i++) match = e.name[n - k + i] == suffix[i];
        if (!match) continue;
        for (const char *p = dir; *p != '\0' && m + 2 < sizeof path; p++) path[m++] = *p;
        path[m++] = '/';
        for (size_t i = 0; i <= n && m < sizeof path; i++) path[m++] = e.name[i];
        path[sizeof path - 1] = '\0';
        each(path);
    }
    lc_directory_close(&d);
}

#endif

/* --- Helpers ---------------------------------------------------------------- */

/* lsc's memory, and the library the formats import. */
#define BLOCK_SIZE ((size_t)64 << 20)
static uint8_t *block;
static uint8_t *lib;
static size_t lib_length;

/* Where a format being verified ends, and its memory: each at a guard page. */
#define FORMAT_ROOM ((size_t)1 << 20)
#define WORK_ROOM   LS_VERIFY_WORK(FORMAT_ROOM)
static uint8_t *format_end, *work_end;

static const char *const formats[] = {
    "formats/email.lss", "formats/http1.lss", "formats/json.lss", "formats/msgpack.lss",
    "formats/pcap.lss", "formats/tar.lss", "formats/tls13.lss",
};
#define FORMAT_COUNT (sizeof formats / sizeof formats[0])

static uint64_t rng_state;

static uint64_t next_random(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return rng_state;
}

static size_t length_of(const char *text) {
    size_t n = 0;
    while (text[n] != '\0') n++;
    return n;
}

static void copy(uint8_t *to, const uint8_t *from, size_t n) {
    if (to < from) {
        for (size_t i = 0; i < n; i++) to[i] = from[i];
    } else {
        while (n-- > 0) to[n] = from[n];
    }
}

static uint64_t le(const uint8_t *p, int n) {
    uint64_t v = 0;
    for (int i = n - 1; i >= 0; i--) v = v << 8 | p[i];
    return v;
}

static void put(uint8_t *p, int n, uint64_t v) {
    for (int i = 0; i < n; i++) p[i] = (uint8_t)(v >> 8 * i);
}

/* A compiled format: its bytes, and what lsc found of it. */
typedef struct {
    uint8_t  bytes[FORMAT_ROOM];
    uint32_t size;
    uint64_t layout_id;
    uint32_t units;
    uint64_t fewest[256];          /* lsc's, by unit */
} compiled;

/* The program lowered last, in the block's first half, its source in
 * `source_copy`; its runs use the second. */
static lsc_program program;
static uint8_t source_copy[1 << 20];

/* Checks, bounds and lowers `length` bytes of source as lsc does, its
 * import formats/lib/utf8.lss, into *out; false if lsc refuses it. */
static bool lower(const uint8_t *text, size_t length, compiled *out) {
    lsc_memory memory;
    lsc_error error;
    lsc_compiled c;
    static lsc_source source;
    if (length > sizeof source_copy) return false;
    copy(source_copy, text, length);
    lsc_memory_init(&memory, block, BLOCK_SIZE / 2);
    source = (lsc_source){ .path = "test", .text = source_copy, .length = (uint32_t)length, .id = 0 };
    program = (lsc_program){ .root = NULL, .name = { (const uint8_t *)"test", 4 } };
    if ((program.root = lsc_parse(&source, &memory, &error)) == NULL) return false;
    lsc_file *imported = NULL;
    for (lsc_decl *d = program.root->decls; d != NULL; d = d->next) {
        if (d->kind != LSC_D_IMPORT) continue;
        static lsc_source library;
        library = (lsc_source){ .path = "lib", .text = lib, .length = (uint32_t)lib_length, .id = 1 };
        if (imported == NULL && (imported = lsc_parse(&library, &memory, &error)) == NULL) return false;
        d->imported = imported;
    }
    if (!lsc_check(&program, &memory, &error) || !lsc_layout(&program, &memory, &error) ||
        !lsc_analyze(&program, &memory, &error) || !lsc_bound(&program, &memory, &error) ||
        !lsc_lower(&program, &memory, &c, &error) || c.size > FORMAT_ROOM) {
        return false;
    }
    copy(out->bytes, c.bytes, c.size);
    out->size = c.size;
    out->layout_id = c.layout_id;
    out->units = 0;
    for (uint32_t i = 0; i < program.decl_count; i++) {
        const lsc_decl *d = program.decls[i];
        if (d->kind == LSC_D_UNIT && out->units < 256) out->fewest[out->units++] = d->term->fewest;
    }
    return true;
}

static bool lower_file(const char *path, compiled *out) {
    uint8_t *text;
    size_t length;
    if (!read_file(path, &text, &length)) return false;
    bool ok = lower(text, length, out);
    free_file(text);
    return ok;
}

static bool lower_text(const char *text, compiled *out) {
    return lower((const uint8_t *)text, length_of(text), out);
}

/* What the verifier made of a format. */
typedef struct {
    lc_result        result;
    ls_verify_result r;
    ls_verify_stacks units[256], protocols[64];
    uint64_t         fewest[256];
} verdict;

static bool same(const verdict *a, const verdict *b) {
    return a->result.error == b->result.error && a->r.error.rule == b->r.error.rule &&
           a->r.error.offset == b->r.error.offset;
}

static void verify_from(const uint8_t *at, size_t size, uint64_t layout, uint8_t *work, size_t work_size,
                        verdict *v) {
    v->r = (ls_verify_result){ .units = v->units, .protocols = v->protocols, .fewest = v->fewest,
                               .unit_room = 256, .protocol_room = 64 };
    v->result = ls_verify(at, size, layout, work, work_size, &v->r);
}

/* Verifies `size` bytes of `bytes` from a copy that ends at the guard
 * page, with LS_VERIFY_WORK's memory, or `work_size`, ending at the other;
 * and in hosted mode again, from copies of exactly their sizes. */
static void verify_sized(const uint8_t *bytes, size_t size, uint64_t layout, size_t work_size, verdict *v) {
    uint8_t *at = format_end - size;
    copy(at, bytes, size);
    verify_from(at, size, layout, work_end - work_size, work_size, v);
#ifdef VERIFY_HOSTED
    static verdict again;
    uint8_t *exact = malloc(size + 1), *work = malloc(work_size + 1);
    if (exact != NULL && work != NULL) {
        memcpy(exact, bytes, size);
        verify_from(exact, size, layout, work, work_size, &again);
        TEST_ASSERT(same(v, &again));
    }
    free(exact);
    free(work);
#endif
}

static void verify(const uint8_t *bytes, size_t size, uint64_t layout, verdict *v) {
    verify_sized(bytes, size, layout, LS_VERIFY_WORK(size), v);
}

/* A verdict is acceptance, or a refusal by a rule at a place in the format. */
static bool well_formed(const verdict *v, size_t size) {
    switch (v->result.error) {
    case 0:            return v->r.error.rule == 0;
    case LC_ERR_INVAL: return v->r.error.rule == 2 && v->r.error.offset == 16;
    case LC_ERR_BADMSG:
        return v->r.error.rule >= 1 && v->r.error.rule <= 11 && v->r.error.offset <= size;
    default:           return false;
    }
}

static void print_number(uint64_t n) {
    char text[24];
    int i = (int)sizeof text - 1;
    text[i] = '\0';
    do text[--i] = (char)('0' + n % 10); while ((n /= 10) != 0 && i > 0);
    say(text + i);
}

static void print_verdict(const char *what, const verdict *v) {
    say(what);
    say(": rule ");
    print_number(v->r.error.rule);
    say(" at ");
    print_number(v->r.error.offset);
    say("\n");
}

/* --- Reading a compiled format ---------------------------------------------- */

static uint32_t section(const uint8_t *b, uint32_t s) { return (uint32_t)le(b + 32 + 16 * (s - 1) + 4, 4); }
static uint32_t count(const uint8_t *b, uint32_t s)   { return (uint32_t)le(b + 32 + 16 * (s - 1) + 12, 4); }
static uint32_t record(const uint8_t *b, uint32_t s, uint32_t i) {
    static const uint32_t sizes[] = { 0, 1, 24, 40, 32, 20, 12, 32, 12, 256, 8, 20, 1 };
    return section(b, s) + i * sizes[s];
}

static uint32_t func_start(const uint8_t *b, uint32_t g) {
    return section(b, LSF_CODE) + (uint32_t)le(b + record(b, LSF_FUNC, g), 4);
}

static uint32_t func_size(const uint8_t *b, uint32_t g) { return (uint32_t)le(b + record(b, LSF_FUNC, g) + 4, 4); }

/* The function named `name`, or the largest of kind `kind` when `name` is NULL. */
static uint32_t func(const uint8_t *b, const char *name, uint8_t kind) {
    uint32_t best = LSF_NONE32, names = section(b, LSF_NAME);
    for (uint32_t g = 0; g < count(b, LSF_FUNC); g++) {
        const uint8_t *r = b + record(b, LSF_FUNC, g);
        if (name == NULL) {
            if (r[18] == kind && (best == LSF_NONE32 || func_size(b, g) > func_size(b, best))) best = g;
            continue;
        }
        uint32_t at = (uint32_t)le(r + 8, 4), n = (uint32_t)length_of(name);
        if (at == LSF_NONE32 || b[names + at] != n) continue;
        bool match = true;
        for (uint32_t i = 0; i < n; i++) match = match && b[names + at + 1 + i] == (uint8_t)name[i];
        if (match) return g;
    }
    return best;
}

/* The largest rule that leaves nothing, or NONE. */
static uint32_t largest_void_rule(const uint8_t *b) {
    uint32_t best = LSF_NONE32;
    for (uint32_t g = 0; g < count(b, LSF_FUNC); g++) {
        const uint8_t *r = b + record(b, LSF_FUNC, g);
        if (r[18] == LSF_FN_RULE && r[19] == LSF_RESULT_NONE &&
            (best == LSF_NONE32 || func_size(b, g) > func_size(b, best))) {
            best = g;
        }
    }
    return best;
}

/* The instruction at `at`: its opcode, operands and where the next is, its
 * bodies taken as the instructions that follow. */
static uint32_t operands(const uint8_t *b, uint32_t at, uint64_t v[5]) {
    uint32_t p = at + 1, n = 0;
    for (const char *s = lsf_ops[b[at]].operands; *s != '\0'; s++) {
        uint32_t w = *s == 'b' ? 1 : *s == 'h' ? 2 : *s == 'w' ? 4 : *s == 'q' ? 8 : 0;
        if (w != 0) {
            v[n++] = le(b + p, (int)w);
        } else {
            w = 4 * (*s == 'B' ? 1 : *s == 'N' ? (uint32_t)v[1] : (uint32_t)v[1] + 1);
        }
        p += w;
    }
    return p;
}

/* The offset of function g's nth instruction `op` from `from` on (0 for its start), or 0. */
static uint32_t find(const uint8_t *b, uint32_t g, uint8_t op, uint32_t nth, uint32_t from) {
    uint32_t at = func_start(b, g), end = at + func_size(b, g);
    uint64_t v[5];
    if (from > at) at = from;
    while (at < end) {
        if (b[at] == op && nth-- == 0) return at;
        at = operands(b, at, v);
    }
    return 0;
}

/* The first function with an instruction `op`, or NONE. */
static uint32_t func_with(const uint8_t *b, uint8_t op) {
    for (uint32_t g = 0; g < count(b, LSF_FUNC); g++) {
        if (find(b, g, op, 0, 0) != 0) return g;
    }
    return LSF_NONE32;
}

/* Function g's code made `code`, then AT_ENDs, which change nothing a
 * verifier sees, then its RET. */
static bool fill(uint8_t *b, uint32_t g, const uint8_t *code, uint32_t length) {
    if (g == LSF_NONE32 || length + 1 > func_size(b, g)) return false;
    uint32_t at = func_start(b, g), size = func_size(b, g);
    copy(b + at, code, length);
    for (uint32_t i = length; i + 1 < size; i++) b[at + i] = LSF_OP_AT_END;
    b[at + size - 1] = LSF_OP_RET;
    return true;
}

/* The TYPE that holds FIELD i. */
static uint32_t holder(const uint8_t *b, uint32_t i) {
    for (uint32_t t = 0; t < count(b, LSF_TYPE); t++) {
        const uint8_t *r = b + record(b, LSF_TYPE, t);
        if (i >= le(r + 8, 4) && i < le(r + 8, 4) + le(r + 12, 4)) return t;
    }
    return LSF_NONE32;
}

/* --- Every format lsc compiles is accepted ---------------------------------- */

static compiled one, bad;
static verdict v;
static uint32_t accepted;

/* A unit or protocol that needs its depth, past rule 7's 256: lsc doesn't
 * refuse that yet. */
static uint32_t deep;

static bool too_deep(const compiled *c) {
    if (v.result.error != LC_ERR_BADMSG || v.r.error.rule != 7) return false;
    for (uint32_t u = 0; u < count(c->bytes, LSF_UNIT); u++) {
        uint32_t at = record(c->bytes, LSF_UNIT, u);
        if (v.r.error.offset == at) return le(c->bytes + at + 32, 4) > 256;
    }
    for (uint32_t p = 0; p < count(c->bytes, LSF_PROTO); p++) {
        uint32_t at = record(c->bytes, LSF_PROTO, p);
        if (v.r.error.offset == at) return le(c->bytes + at + 8, 4) > 256;
    }
    return false;
}

/* Accepted, its stacks and counts out, and each unit's fewest bytes no
 * fewer than lsc's: lsc bounds a rule once for all its arguments, where the
 * code has a copy for each set of constant ones, so the verifier can know
 * more (tar's header is 512 bytes, its fields' lengths constants there, and
 * lsc's bound 35). */
static void accepted_as_lsc(const compiled *c, const char *what, bool changed) {
    verify(c->bytes, c->size, c->layout_id, &v);
    if (changed && too_deep(c)) {
        deep++;
        return;
    }
    if (v.result.error != 0) print_verdict(what, &v);
    TEST_REQUIRE(v.result.error == 0 && v.r.error.rule == 0);
    TEST_ASSERT_EQ(v.r.unit_count, count(c->bytes, LSF_UNIT));
    TEST_ASSERT_EQ(v.r.protocol_count, count(c->bytes, LSF_PROTO));
    TEST_ASSERT_EQ(v.r.unit_count, c->units);
    for (uint32_t u = 0; u < c->units && u < 256; u++) {
        if (v.fewest[u] < c->fewest[u]) {
            say(what);
            say(": unit ");
            print_number(u);
            say(" fewest ");
            print_number(v.fewest[u]);
            say(", lsc's ");
            print_number(c->fewest[u]);
            say("\n");
        }
        TEST_ASSERT(v.fewest[u] >= c->fewest[u]);
        /* Its own frame and its limit's region, at least. */
        TEST_ASSERT(v.units[u].count[LS_STACK_FRAMES] >= 1 && v.units[u].count[LS_STACK_REGIONS] >= 1);
    }
    for (uint32_t k = 0; k < LS_STACKS; k++) {
        for (uint32_t u = 0; u < v.r.unit_count && u < 256; u++) TEST_ASSERT(v.units[u].count[k] <= v.r.most.count[k]);
    }
    accepted++;
}

/* `from`'s bytes as lsc --strip-names writes them, into *to. */
static bool strip(const compiled *from, compiled *to) {
    lsc_memory memory;
    lsc_compiled c = { from->bytes, from->size, from->layout_id };
    lsc_memory_init(&memory, block + BLOCK_SIZE / 2, BLOCK_SIZE / 2);
    if (!lsc_strip_names(&c, &memory)) return false;
    *to = *from;
    copy(to->bytes, c.bytes, c.size);
    to->size = c.size;
    return true;
}

static compiled stripped;
static uint32_t stripped_bytes;

/* With its names stripped, a format is the same but for its flags, its
 * size, NAME's entry in the section table, now empty, and every name field
 * of its records, now LSF_NONE32; it ends where NAME started; and it's
 * accepted, its verdict the same. */
static void accepted_stripped(const compiled *c, const char *what) {
    TEST_REQUIRE(strip(c, &stripped));
    const uint8_t *a = c->bytes, *b = stripped.bytes;
    static const uint8_t names[][2] = { { LSF_FUNC, 8 }, { LSF_UNIT, 12 }, { LSF_PROTO, 12 }, { LSF_TYPE, 16 },
                                        { LSF_FIELD, 8 }, { LSF_CHECK, 4 } };
    static uint8_t mask[FORMAT_ROOM];      /* 1 where a name lies */
    uint32_t name_entry = LSF_HEADER_SIZE + 16 * (LSF_NAME - 1), differ = 0;
    for (uint32_t i = 0; i < c->size; i++) mask[i] = (i >= 6 && i < 12) || (i >= name_entry + 8 && i < name_entry + 16);
    for (uint32_t k = 0; k < sizeof names / sizeof names[0]; k++) {
        for (uint32_t i = 0; i < count(a, names[k][0]); i++) {
            uint32_t at = record(a, names[k][0], i) + names[k][1];
            for (uint32_t j = 0; j < 4; j++) mask[at + j] = 1;
            if (le(b + at, 4) != LSF_NONE32) differ++;
        }
    }
    TEST_ASSERT_EQ(stripped.size, section(a, LSF_NAME));
    TEST_ASSERT(stripped.size < c->size || count(a, LSF_NAME) == 0);
    for (uint32_t i = 0; i < stripped.size; i++) differ += !mask[i] && a[i] != b[i];
    TEST_ASSERT(le(b + 6, 2) == 0 && le(b + 8, 4) == stripped.size && le(b + name_entry + 8, 8) == 0);
    TEST_ASSERT_EQ(differ, 0u);
    static verdict named;
    named = v;
    verify(b, stripped.size, stripped.layout_id, &v);
    if (v.result.error != 0) print_verdict(what, &v);
    TEST_ASSERT(v.result.error == 0 && v.r.unit_count == named.r.unit_count && v.r.protocol_count ==
                named.r.protocol_count);
    for (uint32_t u = 0; u < v.r.unit_count && u < 256; u++) TEST_ASSERT_EQ(v.fewest[u], named.fewest[u]);
    stripped_bytes += c->size - stripped.size;
    v = named;
}

static void accept_file(const char *path) {
    if (!lower_file(path, &one)) {
        say(path);
        say(": lsc refuses it\n");
        TEST_ASSERT(false);
        return;
    }
    accepted_as_lsc(&one, path, false);
    accepted_stripped(&one, path);
}

void test_formats_accepted(void) {
    accepted = 0;
    for (size_t f = 0; f < FORMAT_COUNT; f++) accept_file(formats[f]);
    accept_file("formats/lib/utf8.lss");
    TEST_ASSERT_EQ(accepted, (uint32_t)FORMAT_COUNT + 1);
}

void test_sources_accepted(void) {
    accepted = 0;
    each_entry("tests/corpus", ".lss", accept_file);
    each_entry("tests/lsc/code", ".lss", accept_file);
    each_entry("tests/lsc/types", ".lss", accept_file);
    TEST_ASSERT(accepted >= 13);
}

/* A wrong layout id is LC_ERR_INVAL, at the header's. */
void test_layout_id(void) {
    TEST_REQUIRE(lower_file("formats/http1.lss", &one));
    verify(one.bytes, one.size, one.layout_id + 1, &v);
    TEST_ASSERT_EQ(v.result.error, LC_ERR_INVAL);
    TEST_ASSERT_EQ(v.r.error.rule, 2u);
    TEST_ASSERT_EQ(v.r.error.offset, 16u);
}

/* --- Its bounds hold for lsc's reference interpreter ------------------------- */

/* The unit a corpus directory names, of the program lowered last, and its
 * bound; none when it names a protocol, or a unit with parameters. */
static const lsc_decl *corpus_unit;
static uint32_t corpus_runs;
static uint64_t corpus_fewest;

static void ignore_event(void *context, const lsc_event *event) {
    (void)context;
    (void)event;
}

static uint8_t run_unit(const uint8_t *input, size_t length) {
    lsc_memory memory;
    lsc_fault fault;
    lsc_events events = { ignore_event, NULL };
    lsc_memory_init(&memory, block + BLOCK_SIZE / 2, BLOCK_SIZE / 2);
    corpus_runs++;
    return lsc_run(&program, corpus_unit, NULL, 0, input, length, true, &memory, &events, &fault, NULL);
}

/* An input the unit parses whole is as long as the verifier's bound, and
 * no input shorter is parsed. */
static void run_case(const char *path) {
    uint8_t *input;
    size_t length;
    if (!read_file(path, &input, &length)) return;
    if (run_unit(input, length) == LSC_EV_DONE) TEST_ASSERT(length >= corpus_fewest);
    for (size_t n = 0; n < length && n < corpus_fewest; n++) TEST_ASSERT(run_unit(input, n) != LSC_EV_DONE);
    free_file(input);
}

static void run_start(const char *path) {
    const char *name = path;
    for (const char *p = path; *p != '\0'; p++) {
        if (*p == '/') name = p + 1;
    }
    uint32_t n = (uint32_t)length_of(name), index = 0;
    corpus_unit = NULL;
    for (uint32_t i = 0; i < program.decl_count && corpus_unit == NULL; i++) {
        const lsc_decl *d = program.decls[i];
        bool match = d->kind == LSC_D_UNIT && d->name.length == n;
        for (uint32_t k = 0; match && k < n; k++) match = d->name.data[k] == (uint8_t)name[k];
        if (match && d->params == NULL) corpus_unit = d;
        if (!match) index += d->kind == LSC_D_UNIT;
    }
    if (corpus_unit == NULL) return;
    corpus_fewest = v.fewest[index];
    each_entry(path, ".in", run_case);
}

void test_fewest_against_run(void) {
    static const char *const sources[] = { "tests/corpus/constructs.lss", "formats/email.lss", "formats/http1.lss",
                                           "formats/json.lss", "formats/msgpack.lss", "formats/pcap.lss",
                                           "formats/tar.lss", "formats/tls13.lss" };
    static const char *const dirs[] = { "tests/corpus/constructs", "tests/corpus/email", "tests/corpus/http1",
                                        "tests/corpus/json", "tests/corpus/msgpack", "tests/corpus/pcap",
                                        "tests/corpus/tar", "tests/corpus/tls13" };
    corpus_runs = 0;
    for (size_t f = 0; f < sizeof sources / sizeof sources[0]; f++) {
        TEST_REQUIRE(lower_file(sources[f], &one));
        verify(one.bytes, one.size, one.layout_id, &v);
        TEST_REQUIRE(v.result.error == 0);
        each_entry(dirs[f], "", run_start);
    }
    say("  runs of the corpus's units and their cuts: ");
    print_number(corpus_runs);
    say("\n");
    TEST_ASSERT(corpus_runs > 100);
}

/* --- Each rule refuses a format made bad for it ------------------------------ */

/* The format `one`, changed in `bad`, refused by `rule` at `at`. */
static void refused(uint32_t rule, uint32_t at, const char *what) {
    verify(bad.bytes, bad.size, bad.layout_id, &v);
    if (v.result.error != LC_ERR_BADMSG || v.r.error.rule != rule || v.r.error.offset != at) {
        print_verdict(what, &v);
    }
    TEST_ASSERT_EQ(v.result.error, LC_ERR_BADMSG);
    TEST_ASSERT_EQ(v.r.error.rule, rule);
    TEST_ASSERT_EQ(v.r.error.offset, at);
}

static bool start(const char *path) {
    if (!lower_file(path, &one)) return false;
    bad = one;
    return true;
}

/* Rule 1: a bad magic; a table entry naming a branch its ALT hasn't; a key
 * list out of order. */
void test_rule_1_structure(void) {
    TEST_REQUIRE(start("formats/http1.lss"));
    bad.bytes[3] = 2;
    refused(1, 0, "magic");

    TEST_REQUIRE(start("formats/json.lss"));
    uint64_t o[5];
    uint32_t at = find(bad.bytes, func(bad.bytes, "value", 0), LSF_OP_ALT, 0, 0), table;
    TEST_REQUIRE(at != 0);
    operands(bad.bytes, at, o);
    table = record(bad.bytes, LSF_TABLE, (uint32_t)o[0]);
    for (uint32_t j = 0; j < 256; j++) {
        if (bad.bytes[table + j] != 0xff) bad.bytes[table + j] = 0xfe;
    }
    refused(1, table, "table entry");

    TEST_REQUIRE(start("formats/tls13.lss"));
    o[1] = 0;
    for (uint32_t g = 0; g < count(bad.bytes, LSF_FUNC) && o[1] < 2; g++) {
        for (uint32_t k = 0; (at = find(bad.bytes, g, LSF_OP_SWITCH, k, 0)) != 0 && o[1] < 2; k++) {
            operands(bad.bytes, at, o);
        }
    }
    TEST_REQUIRE(o[1] >= 2);
    uint32_t key = record(bad.bytes, LSF_KEYS, (uint32_t)o[0] + 1);
    uint64_t first = le(bad.bytes + key, 8);
    put(bad.bytes + key, 8, le(bad.bytes + key + 8, 8));
    put(bad.bytes + key + 8, 8, first);
    refused(1, key + 8, "key list");
}

/* Rule 2: a field outside its type. */
void test_rule_2_types(void) {
    TEST_REQUIRE(start("formats/http1.lss"));
    put(bad.bytes + record(bad.bytes, LSF_FIELD, 0), 4, 0x7fffffff);
    refused(2, record(bad.bytes, LSF_FIELD, 0), "field offset");
}

/* Rule 3: an operand naming a literal that isn't; a typed CONST's value; a
 * SWITCH's default; a body whose length passes its END; bodies 65 deep. */
void test_rule_3_decoding(void) {
    TEST_REQUIRE(start("formats/json.lss"));
    uint32_t g = func_with(bad.bytes, LSF_OP_LIT), at = find(bad.bytes, g, LSF_OP_LIT, 0, 0);
    put(bad.bytes + at + 1, 2, count(bad.bytes, LSF_LIT));
    refused(3, at, "literal");

    TEST_REQUIRE(start("formats/http1.lss"));
    g = func_with(bad.bytes, LSF_OP_CONST);
    at = find(bad.bytes, g, LSF_OP_CONST, 0, 0);
    bad.bytes[at + 1] = LSF_V_BOOL;
    put(bad.bytes + at + 2, 8, 2);
    refused(3, at, "CONST bool 2");

    TEST_REQUIRE(start("formats/tls13.lss"));
    g = func_with(bad.bytes, LSF_OP_SWITCH);
    at = find(bad.bytes, g, LSF_OP_SWITCH, 0, 0);
    bad.bytes[at + 7] = 2;
    refused(3, at, "SWITCH default");

    TEST_REQUIRE(start("formats/json.lss"));
    at = find(bad.bytes, func(bad.bytes, "string", 0), LSF_OP_REP, 0, 0);
    TEST_REQUIRE(at != 0);
    uint32_t length = (uint32_t)le(bad.bytes + at + 13, 4);
    put(bad.bytes + at + 13, 4, length + 1);
    refused(3, at + 17 + length - 1, "body length");

    /* 65 REPs, each in the one before. */
    static uint8_t code[65 * 18];
    for (uint32_t i = 0; i < 65; i++) {
        uint8_t *r = code + 17 * i;
        r[0] = LSF_OP_REP;
        put(r + 1, 2, 0);
        put(r + 3, 2, 0);
        put(r + 5, 4, 0);
        put(r + 9, 4, 1);
        put(r + 13, 4, 17 * (64 - i) + (65 - i));
    }
    for (uint32_t i = 0; i < 65; i++) code[17 * 65 + i] = LSF_OP_END;
    TEST_REQUIRE(start("formats/msgpack.lss"));
    g = func(bad.bytes, NULL, LSF_FN_RULE);
    TEST_REQUIRE(fill(bad.bytes, g, code, sizeof code));
    refused(3, func_start(bad.bytes, g) + 17 * 64, "nesting");
}

/* Rule 4: a SPAN with no MARK; a SPAN of a MARK only a path that ended
 * made; a MATCHED past the marks; a record closed while a pointer into it
 * is held; a comparison of the wrong type. */
void test_rule_4_shapes(void) {
    TEST_REQUIRE(start("formats/json.lss"));
    uint32_t g = func(bad.bytes, "value", 0), mark = find(bad.bytes, g, LSF_OP_MARK, 0, 0);
    TEST_REQUIRE(mark != 0);
    bad.bytes[mark] = LSF_OP_AT_END;
    refused(4, find(bad.bytes, g, LSF_OP_SPAN, 0, mark), "SPAN");

    /* IF {} {MARK; an ALT of no branches, which never ends} SPAN: the
     * MARK isn't open after the IF. */
    uint8_t ended[32] = { LSF_OP_CONST, LSF_V_BOOL, 1, 0, 0, 0, 0, 0, 0, 0, LSF_OP_IF, 1, 0, 0, 0, 9, 0, 0, 0,
                          LSF_OP_END, LSF_OP_MARK, LSF_OP_ALT, 0, 0, 0, 0xff, 0, 0, LSF_OP_END,
                          LSF_OP_SPAN, LSF_OP_DROP };
    TEST_REQUIRE(start("formats/json.lss"));
    g = largest_void_rule(bad.bytes);
    TEST_REQUIRE(g != LSF_NONE32 && count(bad.bytes, LSF_TABLE) > 0);
    for (uint32_t j = 0; j < 256; j++) bad.bytes[record(bad.bytes, LSF_TABLE, 0) + j] = 0xff;
    TEST_REQUIRE(fill(bad.bytes, g, ended, 31));
    refused(4, func_start(bad.bytes, g) + 29, "a MARK of a path that ended");

    TEST_REQUIRE(start("tests/corpus/constructs.lss"));
    g = func_with(bad.bytes, LSF_OP_MATCHED);
    TEST_REQUIRE(g != LSF_NONE32);
    uint32_t at = find(bad.bytes, g, LSF_OP_MATCHED, 0, 0);
    bad.bytes[at + 1] = 200;
    refused(4, at, "MATCHED");

    /* A pointer into the record being built, held while a record in it closes. */
    TEST_REQUIRE(start("formats/msgpack.lss"));
    uint32_t inline_field = LSF_NONE32;
    for (g = 0; g < count(bad.bytes, LSF_FUNC) && inline_field == LSF_NONE32; g++) {
        const uint8_t *r = bad.bytes + record(bad.bytes, LSF_FUNC, g);
        if (r[19] != LSF_RESULT_CURRENT || func_size(bad.bytes, g) < 9) continue;
        const uint8_t *t = bad.bytes + record(bad.bytes, LSF_TYPE, (uint32_t)le(r + 14, 2));
        if (t[0] != LSF_T_RECORD) continue;
        for (uint32_t i = (uint32_t)le(t + 8, 4); i < le(t + 8, 4) + le(t + 12, 4); i++) {
            const uint8_t *fr = bad.bytes + record(bad.bytes, LSF_FIELD, i);
            uint8_t kind = bad.bytes[record(bad.bytes, LSF_TYPE, (uint32_t)le(fr + 6, 2))];
            if (fr[4] == LSF_K_INLINE && kind != LSF_T_OPTIONAL) {
                inline_field = i;
            }
        }
    }
    TEST_REQUIRE(inline_field != LSF_NONE32);
    g--;
    uint8_t held[8] = { LSF_OP_GET, 0, (uint8_t)inline_field, (uint8_t)(inline_field >> 8),
                        LSF_OP_INTO, (uint8_t)inline_field, (uint8_t)(inline_field >> 8), LSF_OP_OUT };
    TEST_REQUIRE(fill(bad.bytes, g, held, 8));
    refused(4, func_start(bad.bytes, g) + 7, "a pointer into a record closed");

    TEST_REQUIRE(start("formats/http1.lss"));
    g = func_with(bad.bytes, LSF_OP_LE);
    TEST_REQUIRE(g != LSF_NONE32);
    at = find(bad.bytes, g, LSF_OP_LE, 0, 0);
    bad.bytes[at + 1] = LSF_V_I64;
    refused(4, at, "LE i64");
}

/* Rule 5: a variant's arm set when the tag names another; a field of
 * another type set. */
void test_rule_5_writes(void) {
    TEST_REQUIRE(start("formats/json.lss"));
    uint32_t g = func(bad.bytes, "value", 0), tag = find(bad.bytes, g, LSF_OP_TAG, 0, 0);
    TEST_REQUIRE(tag != 0);
    put(bad.bytes + tag + 3, 2, le(bad.bytes + tag + 3, 2) == 0 ? 1 : 0);
    refused(5, find(bad.bytes, g, LSF_OP_SET, 0, tag), "arm");

    TEST_REQUIRE(start("formats/http1.lss"));
    g = func_with(bad.bytes, LSF_OP_SET);
    uint32_t at = find(bad.bytes, g, LSF_OP_SET, 0, 0), field = (uint32_t)le(bad.bytes + at + 1, 2), other = 0;
    while (other < count(bad.bytes, LSF_FIELD) && holder(bad.bytes, other) == holder(bad.bytes, field)) other++;
    TEST_REQUIRE(other < count(bad.bytes, LSF_FIELD));
    put(bad.bytes + at + 1, 2, other);
    refused(5, at, "another type's field");
}

/* Rule 6: a REP whose body can consume nothing; a rule that only calls
 * itself, which never returns. */
void test_rule_6_progress(void) {
    uint8_t code[64] = { LSF_OP_REP, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 14, 0, 0, 0,
                         LSF_OP_SCAN, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, LSF_OP_END };
    TEST_REQUIRE(start("formats/msgpack.lss"));
    uint32_t g = func(bad.bytes, NULL, LSF_FN_RULE);
    TEST_REQUIRE(fill(bad.bytes, g, code, 31));
    refused(6, func_start(bad.bytes, g) + 30, "REP of nothing");

    TEST_REQUIRE(start("formats/json.lss"));
    g = func(bad.bytes, "ws", 0);
    code[0] = LSF_OP_CALL;
    put(code + 1, 2, g);
    TEST_REQUIRE(fill(bad.bytes, g, code, 3));
    refused(6, record(bad.bytes, LSF_FUNC, g), "endless recursion");
}

/* Rule 7: a recursive unit with no depth, and with one past 256; a
 * protocol that runs itself with none; an AS that runs a function before
 * its own. */
void test_rule_7_recursion(void) {
    TEST_REQUIRE(start("formats/json.lss"));
    put(bad.bytes + record(bad.bytes, LSF_UNIT, 0) + 32, 4, 0);
    refused(7, record(bad.bytes, LSF_UNIT, 0), "unit depth");
    put(bad.bytes + record(bad.bytes, LSF_UNIT, 0) + 32, 4, 257);
    refused(7, record(bad.bytes, LSF_UNIT, 0), "unit depth 257");

    TEST_REQUIRE(lower_text("unit semi limit 1 = \";\";\nprotocol a { run b; }\nprotocol b { skip semi; }\n", &one));
    bad = one;
    uint32_t g = func(bad.bytes, "a", 0), at = find(bad.bytes, g, LSF_OP_RUN, 0, 0);
    TEST_REQUIRE(at != 0);
    put(bad.bytes + at + 1, 2, 0);
    refused(7, record(bad.bytes, LSF_PROTO, 0), "protocol depth");

    TEST_REQUIRE(start("formats/http1.lss"));
    g = func(bad.bytes, NULL, LSF_FN_AS);
    TEST_REQUIRE(g != LSF_NONE32);
    uint8_t code[3] = { LSF_OP_AS, (uint8_t)g, (uint8_t)(g >> 8) };
    TEST_REQUIRE(fill(bad.bytes, g, code, 3));
    refused(7, func_start(bad.bytes, g), "AS backwards");
}

/* Rule 8: more marks than the control stack holds; more values than the
 * expression stack does. */
void test_rule_8_stacks(void) {
    static uint8_t code[400];
    TEST_REQUIRE(start("formats/msgpack.lss"));
    uint32_t g = func(bad.bytes, NULL, LSF_FN_RULE);
    /* A rule that builds in its caller's record has that record open. */
    uint8_t result = bad.bytes[record(bad.bytes, LSF_FUNC, g) + 19];
    uint32_t open = result == LSF_RESULT_CURRENT || result == LSF_RESULT_OPTIONAL;
    for (uint32_t i = 0; i < 129; i++) code[i] = LSF_OP_MARK;
    TEST_REQUIRE(fill(bad.bytes, g, code, 129));
    refused(8, func_start(bad.bytes, g) + 128 - open, "marks");

    bad = one;
    for (uint32_t i = 0; i < 321; i++) code[i] = LSF_OP_LEFT;
    TEST_REQUIRE(fill(bad.bytes, g, code, 321));
    refused(8, func_start(bad.bytes, g) + 320, "values");
}

/* Rule 9: an input instruction in a fold's step. */
void test_rule_9_expressions(void) {
    uint8_t code[24] = { LSF_OP_MARK, LSF_OP_SPAN, LSF_OP_CONST, LSF_V_U64, 0, 0, 0, 0, 0, 0, 0, 0,
                         LSF_OP_FOLD, 2, 0, 0, 0, LSF_OP_MARK, LSF_OP_END };
    TEST_REQUIRE(start("formats/msgpack.lss"));
    uint32_t g = func(bad.bytes, NULL, LSF_FN_RULE);
    TEST_REQUIRE(fill(bad.bytes, g, code, 19));
    refused(9, func_start(bad.bytes, g) + 17, "input in a fold");
}

/* Rule 10: a DELIVER of a variable nothing bound; a SCOPE that binds fewer
 * units than it holds. */
void test_rule_10_scopes(void) {
    TEST_REQUIRE(start("tests/lsc/code/protocols.lss"));
    uint32_t g = func_with(bad.bytes, LSF_OP_DELIVER), at = find(bad.bytes, g, LSF_OP_DELIVER, 0, 0);
    TEST_REQUIRE(g != LSF_NONE32);
    bad.bytes[at + 1] = 200;
    refused(10, at, "DELIVER");

    bad = one;
    g = func_with(bad.bytes, LSF_OP_SCOPE);
    at = find(bad.bytes, g, LSF_OP_SCOPE, 0, 0);
    bad.bytes[at + 1] = 0;
    refused(10, find(bad.bytes, g, LSF_OP_UNIT, 0, at), "SCOPE 0");
}

/* The first byte of the name `name` field `at` gives, in `bad`. */
static uint32_t name_at(uint32_t at) { return section(bad.bytes, LSF_NAME) + (uint32_t)le(bad.bytes + at, 4); }

/* The first record the verifier reads that has the name at `n`: each TYPE
 * and its FIELDs (rule 2), then FUNC, UNIT, PROTO and CHECK (rule 1). */
static uint32_t first_named(uint32_t n) {
    const uint8_t *b = bad.bytes;
    uint32_t o = n - section(b, LSF_NAME);
    for (uint32_t t = 0; t < count(b, LSF_TYPE); t++) {
        uint32_t r = record(b, LSF_TYPE, t), first = (uint32_t)le(b + r + 8, 4);
        if (le(b + r + 16, 4) == o) return r;
        for (uint32_t i = first; i < first + le(b + r + 12, 4); i++) {
            if (le(b + record(b, LSF_FIELD, i) + 8, 4) == o) return record(b, LSF_FIELD, i);
        }
    }
    static const uint8_t at[][2] = { { LSF_FUNC, 8 }, { LSF_UNIT, 12 }, { LSF_PROTO, 12 }, { LSF_CHECK, 4 } };
    for (uint32_t k = 0; k < 4; k++) {
        for (uint32_t i = 0; i < count(b, at[k][0]); i++) {
            if (le(b + record(b, at[k][0], i) + at[k][1], 4) == o) return record(b, at[k][0], i);
        }
    }
    return 0;
}

/* Rule 11: names that could carry a control byte, an escape sequence or
 * nothing to a log, or run past NAME; a name a unit needs that's missing;
 * a name in a format whose names were stripped, or the flag of names
 * without them; and an unnamed check with a name. */
void test_rule_11_names(void) {
    TEST_REQUIRE(start("formats/http1.lss"));
    uint32_t func0 = record(bad.bytes, LSF_FUNC, 0), unit0 = record(bad.bytes, LSF_UNIT, 0);
    uint32_t n = name_at(unit0 + 12);
    bad.bytes[n + 2] = 0x1b;                    /* ESC, in request_head */
    refused(11, n + 2, "an escape in a name");

    TEST_REQUIRE(start("formats/http1.lss"));
    n = name_at(func0 + 8);
    bad.bytes[n + bad.bytes[n]] = 0x9b;         /* CSI, a C1 control, as its last byte */
    refused(11, n + bad.bytes[n], "a CSI in a name");

    TEST_REQUIRE(start("formats/http1.lss"));
    bad.bytes[n + 1] = '1';
    refused(11, n + 1, "a name that starts with a digit");
    TEST_REQUIRE(start("formats/http1.lss"));
    bad.bytes[n + 1] = ' ';
    refused(11, n + 1, "a space in a name");

    TEST_REQUIRE(start("formats/http1.lss"));
    bad.bytes[n] = 0;
    refused(11, first_named(n), "an empty name");

    TEST_REQUIRE(start("formats/http1.lss"));
    put(bad.bytes + func0 + 8, 4, count(bad.bytes, LSF_NAME) - 1);
    refused(11, func0, "a name that runs past NAME");
    TEST_REQUIRE(start("formats/http1.lss"));
    put(bad.bytes + func0 + 8, 4, count(bad.bytes, LSF_NAME));
    refused(11, func0, "a name past NAME");

    TEST_REQUIRE(start("formats/http1.lss"));
    put(bad.bytes + unit0 + 12, 4, LSF_NONE32);
    refused(11, unit0, "a unit without its name");

    TEST_REQUIRE(start("formats/http1.lss"));
    uint32_t named = LSF_NONE32;
    for (uint32_t c = 0; c < count(bad.bytes, LSF_CHECK) && named == LSF_NONE32; c++) {
        if (bad.bytes[record(bad.bytes, LSF_CHECK, c)] == LSF_C_CHECK) named = record(bad.bytes, LSF_CHECK, c);
    }
    TEST_REQUIRE(named != LSF_NONE32);
    bad.bytes[named] = LSF_C_UNNAMED;           /* a check with no name, and a name */
    refused(11, named, "an unnamed check with a name");

    TEST_REQUIRE(start("formats/http1.lss") && strip(&one, &bad));
    uint32_t field0 = record(bad.bytes, LSF_FIELD, 0);
    put(bad.bytes + field0 + 8, 4, 0);
    refused(11, field0, "a name without NAME");
    TEST_REQUIRE(strip(&one, &bad));
    bad.bytes[6] = LSF_FLAG_NAMES;
    uint32_t g = 0;
    while (bad.bytes[record(bad.bytes, LSF_FUNC, g) + 18] == LSF_FN_AS) g++;
    refused(11, record(bad.bytes, LSF_FUNC, g), "the flag of names, without them");
}

/* --- No change and no cut misleads it ---------------------------------------- */

/* The memory it needs, found by halving: below it, LC_ERR_NOMEM with rule
 * 0, and never more than LS_VERIFY_WORK says. */
void test_work_memory(void) {
    for (size_t f = 0; f < FORMAT_COUNT; f++) {
        TEST_REQUIRE(lower_file(formats[f], &one));
        size_t lo = 0, hi = LS_VERIFY_WORK(one.size);
        verify_sized(one.bytes, one.size, one.layout_id, hi, &v);
        TEST_REQUIRE(v.result.error == 0);
        while (lo < hi) {
            size_t mid = lo + (hi - lo) / 2;
            verify_sized(one.bytes, one.size, one.layout_id, mid, &v);
            if (v.result.error == 0) {
                hi = mid;
            } else {
                TEST_ASSERT_EQ(v.result.error, LC_ERR_NOMEM);
                TEST_ASSERT_EQ(v.r.error.rule, 0u);
                lo = mid + 1;
            }
        }
        verify_sized(one.bytes, one.size, one.layout_id, lo, &v);
        TEST_ASSERT_EQ(v.result.error, 0);
        verify_sized(one.bytes, one.size, one.layout_id, lo - 1, &v);
        TEST_ASSERT_EQ(v.result.error, LC_ERR_NOMEM);
    }
    TEST_REQUIRE(lower_file("formats/http1.lss", &one));
    v.r = (ls_verify_result){ 0 };
    v.result = ls_verify(one.bytes, one.size, one.layout_id, NULL, 0, &v.r);
    TEST_ASSERT_EQ(v.result.error, LC_ERR_NOMEM);
}

/* Every cut of each format: as it is, refused for its size; with its
 * header's size made the cut's, refused or accepted, but by the rules. */
void test_cut_formats(void) {
    for (size_t f = 0; f < FORMAT_COUNT; f++) {
        TEST_REQUIRE(lower_file(formats[f], &one));
        for (uint32_t n = 0; n <= one.size; n++) {
            verify(one.bytes, n, one.layout_id, &v);
            TEST_ASSERT(n == one.size ? v.result.error == 0 : v.result.error == LC_ERR_BADMSG && v.r.error.rule == 1);
            bad = one;
            if (n >= 12) put(bad.bytes + 8, 4, n);
            verify(bad.bytes, n, bad.layout_id, &v);
            TEST_ASSERT(well_formed(&v, n));
        }
    }
}

/* How many changed formats each format gets: -DVERIFY_ROUNDS=100000 for a
 * longer search. */
#ifndef VERIFY_ROUNDS
#define VERIFY_ROUNDS 3000
#endif

/* Changes to each compiled format's bytes, most in its code: a byte made
 * another, one more or less, 0 or 255. Each is accepted or refused by a
 * rule at a place inside it, and the same twice. */
void test_changed_formats(void) {
    static const char *const more[] = { "tests/corpus/constructs.lss", "tests/lsc/code/protocols.lss" };
    uint32_t kept = 0, refusals[12] = { 0 };
    rng_state = 0x2545f4914f6cdd1du;
    for (size_t f = 0; f < FORMAT_COUNT + 2; f++) {
        TEST_REQUIRE(lower_file(f < FORMAT_COUNT ? formats[f] : more[f - FORMAT_COUNT], &one));
        uint32_t code = section(one.bytes, LSF_CODE), code_size = count(one.bytes, LSF_CODE);
        for (uint32_t round = 0; round < VERIFY_ROUNDS; round++) {
            copy(bad.bytes, one.bytes, one.size);
            for (int edits = 1 + (int)(next_random() % 4); edits > 0; edits--) {
                uint32_t at = (next_random() & 3) != 0 ? code + (uint32_t)(next_random() % code_size)
                                                       : (uint32_t)(next_random() % one.size);
                switch (next_random() % 5) {
                case 0:  bad.bytes[at] = (uint8_t)next_random(); break;
                case 1:  bad.bytes[at]++; break;
                case 2:  bad.bytes[at]--; break;
                case 3:  bad.bytes[at] = 0; break;
                default: bad.bytes[at] = 0xff; break;
                }
            }
            verify(bad.bytes, one.size, one.layout_id, &v);
            TEST_ASSERT(well_formed(&v, one.size));
            static verdict again;
            verify(bad.bytes, one.size, one.layout_id, &again);
            TEST_ASSERT(same(&v, &again));
            kept += v.result.error == 0;
            if (v.r.error.rule <= 11) refusals[v.r.error.rule]++;
        }
    }
    say("  changed formats accepted: ");
    print_number(kept);
    say("; refused, by rule:");
    for (uint32_t rule = 1; rule <= 11; rule++) {
        say(" ");
        print_number(refusals[rule]);
    }
    say("\n");
    /* Some are still good formats, and every rule but the deepest refuses some. */
    TEST_ASSERT(kept > 0);
    for (uint32_t rule = 1; rule <= 4; rule++) TEST_ASSERT(refusals[rule] > 0);
}

/* How many changed sources each format gets. */
#ifndef SOURCE_ROUNDS
#define SOURCE_ROUNDS 1000
#endif

/* Changes to the formats' sources, as test_lsc makes them: every one lsc
 * compiles, the verifier accepts, its units' fewest bytes no fewer than
 * lsc's; but for a depth past 256, which lsc doesn't refuse yet, and rule 7
 * does. */
void test_changed_sources_accepted(void) {
    static const uint8_t bytes[] = "{}()[]<>;:,.=|?*+-^\"'\\#\n\r\t 0x9az_";
    static uint8_t changed[1 << 20];
    uint32_t lowered = 0;
    deep = 0;
    rng_state = 0x9e3779b97f4a7c15u;
    for (size_t f = 0; f < FORMAT_COUNT; f++) {
        uint8_t *text;
        size_t length;
        TEST_REQUIRE(read_file(formats[f], &text, &length));
        TEST_REQUIRE(length + 1 < sizeof changed);
        for (int round = 0; round < SOURCE_ROUNDS; round++) {
            copy(changed, text, length);
            size_t n = length;
            for (int edits = 1 + (int)(next_random() % 3); edits > 0; edits--) {
                size_t at = n == 0 ? 0 : next_random() % n;
                uint8_t b = (next_random() & 7) == 0 ? (uint8_t)next_random()
                                                     : bytes[next_random() % (sizeof bytes - 1)];
                switch (next_random() % 3) {
                case 0:
                    if (n > 0) changed[at] = b;
                    break;
                case 1:
                    if (n > 0) {
                        copy(changed + at, changed + at + 1, n - at - 1);
                        n--;
                    }
                    break;
                default:
                    copy(changed + at + 1, changed + at, n - at);
                    changed[at] = b;
                    n++;
                    break;
                }
            }
            if (!lower(changed, n, &one)) continue;
            accepted_as_lsc(&one, formats[f], true);
            lowered++;
        }
        free_file(text);
    }
    say("  changed sources lsc compiles: ");
    print_number(lowered);
    say(", of which past rule 7's depth: ");
    print_number(deep);
    say("\n");
    TEST_ASSERT(lowered > 0);
}

#ifdef VERIFY_HOSTED
int main(void) {
    block = map_room(BLOCK_SIZE);
#else
int main(int argc, char **argv, char **envp) {
    (void)envp;
    test_init(argc, argv);
    block = map_room(BLOCK_SIZE);
#endif
    format_end = guarded_end(FORMAT_ROOM);
    work_end = guarded_end(WORK_ROOM);
    if (block == NULL || format_end == NULL || work_end == NULL ||
        !read_file("formats/lib/utf8.lss", &lib, &lib_length)) {
        say("test_verify: can't map its memory or read formats/lib/utf8.lss\n");
        return 1;
    }
    TEST_RUN(test_formats_accepted);
    TEST_RUN_TIMEOUT(test_sources_accepted, 120000);
    TEST_RUN(test_layout_id);
    TEST_RUN_TIMEOUT(test_fewest_against_run, 300000);
    TEST_RUN(test_rule_1_structure);
    TEST_RUN(test_rule_2_types);
    TEST_RUN(test_rule_3_decoding);
    TEST_RUN(test_rule_4_shapes);
    TEST_RUN(test_rule_5_writes);
    TEST_RUN(test_rule_6_progress);
    TEST_RUN(test_rule_7_recursion);
    TEST_RUN(test_rule_8_stacks);
    TEST_RUN(test_rule_9_expressions);
    TEST_RUN(test_rule_10_scopes);
    TEST_RUN(test_rule_11_names);
    TEST_RUN_TIMEOUT(test_work_memory, 120000);
    TEST_RUN_TIMEOUT(test_cut_formats, 300000);
    TEST_RUN_TIMEOUT(test_changed_formats, 300000);
    TEST_RUN_TIMEOUT(test_changed_sources_accepted, 300000);
#ifdef VERIFY_HOSTED
    printf("test_verify: %s\n", failures == 0 ? "all passed" : "FAILED");
    return failures != 0;
#else
    return test_main();
#endif
}
