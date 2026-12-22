/*
 * test_lsc.c — lsc's library, on lightc's tests/test.h.
 *
 * The cases of tests/lsc/ check what lsc says about whole files; this suite
 * checks what they can't: the memory lsc is given, at every size; nesting at
 * and past its limit, for every construct that nests; the lexer's tokens one
 * by one; that no change to a format's bytes makes the parser or the checker
 * misbehave; and that the C types lsc lays out are the ones a C compiler
 * lays out for tests/http1.h. It runs from the tree's root, as ninja runs
 * it, to read formats/.
 */

#include <lightc/heap.h>
#include <lightc/io.h>
#include <lightc/memory.h>
#include <lightc/result.h>
#include <lightc/signal.h>
#include <lightc/string.h>
#include <lightc/syscall.h>

#include "test.h"

#include "lex.h"
#include "lsc.h"

#include "http1.h"

/* --- Helpers ----------------------------------------------------------------- */

/* One block for every test, from a mapping: a test is a process of its own,
 * so each starts with it unused. */
#define BLOCK_SIZE ((size_t)64 << 20)
static uint8_t *block;

static size_t text_length(const char *text) {
    size_t n = 0;
    while (text[n] != '\0') {
        n++;
    }
    return n;
}

static bool starts_with(const char *text, const char *prefix) {
    for (size_t i = 0; prefix[i] != '\0'; i++) {
        if (text[i] != prefix[i]) {
            return false;
        }
    }
    return true;
}

static bool same_text(const char *a, const char *b) {
    return text_length(a) == text_length(b) && starts_with(a, b);
}

/* A region whose next page faults on any access. A source copied to end
 * where the page starts makes a read past its end a SIGSEGV, in every mode,
 * as AddressSanitizer would report it in the hosted one. */
#define GUARDED_ROOM ((size_t)8 << 20)
static uint8_t *guarded;

static bool guard_init(void) {
    size_t page = lc_runtime_page_size();
    size_t room = (GUARDED_ROOM + page - 1) / page * page;
    lc_arena arena = lc_arena_create(room + page);
    if (arena.base == NULL || lc_kernel_protect_memory(arena.base + room, page, PROT_NONE) != 0) {
        return false;
    }
    guarded = arena.base + room;              /* the guard page */
    return true;
}

/* `length` bytes at `text`, copied to end where the guard page starts. */
static const uint8_t *guard(const uint8_t *text, size_t length) {
    uint8_t *at = guarded - length;
    lc_bytes_move(at, text, length);
    return at;
}

static lsc_source source_of(const uint8_t *text, size_t length) {
    return (lsc_source){ .path = "test", .text = text, .length = (uint32_t)length, .id = 0 };
}

/* Parse `length` bytes at `text` with `memory_size` bytes of memory, from
 * a copy that ends at the guard page. The tree points into that copy, so
 * it's good until the next parse. */
static lsc_file *parse_sized(const uint8_t *text, size_t length, size_t memory_size, lsc_error *error,
                             size_t *used) {
    lsc_memory memory;
    lsc_memory_init(&memory, block, memory_size);
    lsc_source source = source_of(guard(text, length), length);
    *error = (lsc_error){0};
    lsc_file *file = lsc_parse(&source, &memory, error);
    if (used != NULL) {
        *used = memory.used;
    }
    return file;
}

static lsc_file *parse_text(const char *text, lsc_error *error) {
    return parse_sized((const uint8_t *)text, text_length(text), BLOCK_SIZE, error, NULL);
}

/* What lsc_check, lsc_layout and lsc_analyze make of a format: its file, and
 * the library it imports, if it does, from the same memory. The format's text ends at
 * the guard page, as parse_sized's does. */
typedef enum { FAILED_PARSE, FAILED_CHECK, CHECKED } outcome;

static lsc_bytes bytes_of(const char *text) {
    return (lsc_bytes){ (const uint8_t *)text, (uint32_t)text_length(text) };
}

static outcome check_sized(const uint8_t *text, size_t length, const uint8_t *lib, size_t lib_length,
                           const char *name, size_t memory_size, lsc_program *program, lsc_error *error,
                           size_t *used) {
    lsc_memory memory;
    lsc_memory_init(&memory, block, memory_size);
    lsc_source source = source_of(guard(text, length), length);
    *error = (lsc_error){0};
    *program = (lsc_program){ .root = NULL, .name = bytes_of(name) };
    outcome result = FAILED_PARSE;
    if ((program->root = lsc_parse(&source, &memory, error)) != NULL) {
        /* Every import is formats/lib/utf8.lss, the only one the formats
         * have; in a changed source, whatever its path became. */
        lsc_file *imported = NULL;
        result = FAILED_CHECK;
        for (lsc_decl *d = program->root->decls; d != NULL && result == FAILED_CHECK; d = d->next) {
            if (d->kind == LSC_D_IMPORT && imported == NULL) {
                lsc_source library = { .path = "lib", .text = lib, .length = (uint32_t)lib_length, .id = 1 };
                if ((imported = lsc_parse(&library, &memory, error)) == NULL) {
                    result = FAILED_PARSE;
                }
            }
            if (d->kind == LSC_D_IMPORT) {
                d->imported = imported;
            }
        }
        if (result == FAILED_CHECK && lsc_check(program, &memory, error) && lsc_layout(program, &memory, error) &&
            lsc_analyze(program, &memory, error)) {
            result = CHECKED;
        }
    }
    if (used != NULL) {
        *used = memory.used;
    }
    return result;
}

/* Whether an error's place, and its note's, are inside the file named:
 * the format (0), its library (1), or nothing written, a predefined name. */
static bool error_inside(const lsc_error *error, size_t length, size_t lib_length) {
    lsc_pos where[2] = { error->pos, error->note_pos };
    uint32_t extent[2] = { error->length, error->note_length };
    for (int k = 0; k < (error->note != NULL ? 2 : 1); k++) {
        size_t limit = where[k].file == 0 ? length : where[k].file == 1 ? lib_length : 0;
        if (where[k].file == LSC_NO_FILE) {
            continue;
        }
        if (where[k].file > 1 || where[k].offset > limit || extent[k] > limit - where[k].offset) {
            return false;
        }
    }
    return true;
}

/* A format's name, as lsc takes it from the path: formats/http1.lss is http1. */
static const char *name_of(const char *path) {
    static char name[64];
    const char *base = path;
    for (const char *p = path; *p != '\0'; p++) {
        if (*p == '/') base = p + 1;
    }
    size_t n = 0;
    while (base[n] != '\0' && base[n] != '.' && n + 1 < sizeof name) {
        name[n] = base[n];
        n++;
    }
    name[n] = '\0';
    return name;
}

/* A sink that counts what lsc_dump writes. */
static void count_bytes(void *context, const uint8_t *bytes, size_t length) {
    (void)bytes;
    *(size_t *)context += length;
}

/* The formats, which every test of whole sources uses. */
static const char *const formats[] = {
    "formats/email.lss", "formats/http1.lss", "formats/json.lss", "formats/msgpack.lss",
    "formats/pcap.lss", "formats/tar.lss", "formats/tls13.lss", "formats/lib/utf8.lss",
};
#define FORMAT_COUNT (sizeof formats / sizeof formats[0])

static bool read_format(const char *path, uint8_t **data, size_t *size) {
    lc_result r = lc_file_read_all(path, data, size);
    return !lc_is_err(r);
}

/* A small fixed generator, so every run tries the same changes. */
static uint64_t rng_state;

static uint64_t next_random(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return rng_state;
}

/* --- Memory --------------------------------------------------------------- */

void test_allocate_aligned_and_zeroed(void) {
    lsc_memory memory;
    for (size_t i = 0; i < 256; i++) {
        block[i] = 0xa5;
    }
    lsc_memory_init(&memory, block, 256);
    uint8_t *a = lsc_allocate(&memory, 3);
    uint8_t *b = lsc_allocate(&memory, 5);
    TEST_REQUIRE_NOT_NULL(a);
    TEST_REQUIRE_NOT_NULL(b);
    TEST_ASSERT_EQ((uintptr_t)a % 8, (uintptr_t)0);
    TEST_ASSERT_EQ((uintptr_t)b % 8, (uintptr_t)0);
    TEST_ASSERT(b >= a + 3);
    for (int i = 0; i < 3; i++) {
        TEST_ASSERT_EQ(a[i], 0);
    }
    for (int i = 0; i < 5; i++) {
        TEST_ASSERT_EQ(b[i], 0);
    }
}

void test_allocate_until_full(void) {
    lsc_memory memory;
    lsc_memory_init(&memory, block, 64);
    TEST_ASSERT_NOT_NULL(lsc_allocate(&memory, 60));
    TEST_ASSERT_NULL(lsc_allocate(&memory, 8));       /* 64 from 64: none left */
    TEST_ASSERT_NOT_NULL(lsc_allocate(&memory, 0));
    TEST_ASSERT_NULL(lsc_allocate(&memory, 1));

    lsc_memory_init(&memory, block, 64);
    TEST_ASSERT_NOT_NULL(lsc_allocate(&memory, 64));  /* exactly all of it */
    TEST_ASSERT_NULL(lsc_allocate(&memory, 1));

    /* A size that would wrap the sum. */
    lsc_memory_init(&memory, block, 64);
    TEST_ASSERT_NOT_NULL(lsc_allocate(&memory, 1));
    TEST_ASSERT_NULL(lsc_allocate(&memory, SIZE_MAX));
    TEST_ASSERT_NULL(lsc_allocate(&memory, SIZE_MAX - 7));
    TEST_ASSERT_NOT_NULL(lsc_allocate(&memory, 8));
}

/* Every format, with every amount of memory from none to what it needs, in
 * steps, the last ones byte by byte: it parses only with enough, and with
 * less it fails with "out of memory", not another error and not a crash. */
void test_every_memory_size(void) {
    for (size_t f = 0; f < FORMAT_COUNT; f++) {
        uint8_t *text;
        size_t length;
        TEST_REQUIRE(read_format(formats[f], &text, &length));
        lsc_error error;
        size_t needed;
        TEST_REQUIRE_NOT_NULL(parse_sized(text, length, BLOCK_SIZE, &error, &needed));

        size_t step = needed / 4096 + 1;
        for (size_t size = 0; size < needed; size += (needed - size > 256 ? step : 1)) {
            lsc_file *file = parse_sized(text, length, size, &error, NULL);
            TEST_ASSERT_NULL(file);
            TEST_ASSERT(error.message != NULL && starts_with(error.message, "out of memory"));
            if (file != NULL || !starts_with(error.message, "out of memory")) {
                _test_print_text(formats[f]);
                _test_print_text(": wrong at that size\n");
                break;
            }
        }
        TEST_ASSERT_NOT_NULL(parse_sized(text, length, needed, &error, NULL));
        lc_heap_free(text);
    }
}

/* The same for lsc_check, lsc_layout and lsc_analyze, after the parse: with less memory
 * than they need, "out of memory", whichever allocation it is. */
void test_check_every_memory_size(void) {
    uint8_t *lib;
    size_t lib_length;
    TEST_REQUIRE(read_format("formats/lib/utf8.lss", &lib, &lib_length));
    for (size_t f = 0; f < FORMAT_COUNT; f++) {
        uint8_t *text;
        size_t length;
        TEST_REQUIRE(read_format(formats[f], &text, &length));
        const char *name = name_of(formats[f]);
        lsc_error error;
        lsc_program program;
        size_t needed;
        TEST_REQUIRE(check_sized(text, length, lib, lib_length, name, BLOCK_SIZE, &program, &error, &needed) == CHECKED);

        size_t step = needed / 2048 + 1;
        for (size_t size = 0; size < needed; size += (needed - size > 256 ? step : 1)) {
            outcome result = check_sized(text, length, lib, lib_length, name, size, &program, &error, NULL);
            TEST_ASSERT(result != CHECKED);
            TEST_ASSERT(error.message != NULL && starts_with(error.message, "out of memory"));
            if (result == CHECKED || !starts_with(error.message, "out of memory")) {
                _test_print_text(formats[f]);
                _test_print_text(": wrong at that size\n");
                break;
            }
        }
        TEST_ASSERT(check_sized(text, length, lib, lib_length, name, needed, &program, &error, NULL) == CHECKED);
        lc_heap_free(text);
    }
    lc_heap_free(lib);
}

/* The bounds' sum, weighted, to compare one lsc_bound's with another's. */
static uint64_t bounds_sum(const lsc_program *program) {
    uint64_t sum = 0;
    for (uint32_t i = 0; i < program->decl_count; i++) {
        const lsc_decl *d = program->decls[i];
        sum += d->memory * 3 + d->window * 5 + d->room * 7 + d->examined * 11 + d->retained * 13 + d->skipped * 17;
    }
    return sum;
}

/* lsc_bound takes what it needs past the program's memory and gives it all
 * back. At any size it gives the bounds it gives with plenty, or fails with
 * "out of memory", whichever allocation it is. Its scratch and its
 * summaries split what's left at a multiple of 8, so one more byte can
 * leave one of them 7 short: near the least size it works with, it can
 * work and fail again, but not 64 bytes below, and each size there is
 * tried. */
void test_bound_every_memory_size(void) {
    uint8_t *lib;
    size_t lib_length;
    TEST_REQUIRE(read_format("formats/lib/utf8.lss", &lib, &lib_length));
    for (size_t f = 0; f + 1 < FORMAT_COUNT; f++) {
        uint8_t *text;
        size_t length;
        TEST_REQUIRE(read_format(formats[f], &text, &length));
        lsc_error error;
        lsc_program program;
        size_t used;
        TEST_REQUIRE(check_sized(text, length, lib, lib_length, name_of(formats[f]), BLOCK_SIZE, &program, &error,
                                 &used) == CHECKED);
        lsc_memory memory = { block, BLOCK_SIZE, used };
        TEST_REQUIRE(lsc_bound(&program, &memory, &error));
        TEST_ASSERT_EQ(memory.used, used);
        uint64_t sum = bounds_sum(&program);

        /* A size it works with, and none much below: by halving. */
        size_t lo = 0, hi = BLOCK_SIZE - used;
        while (lo < hi) {
            size_t mid = lo + (hi - lo) / 2;
            memory = (lsc_memory){ block, used + mid, used };
            if (lsc_bound(&program, &memory, &error)) hi = mid;
            else lo = mid + 1;
        }
        size_t works = lo;
        size_t step = works / 2048 + 1;
        bool wrong = false;
        for (size_t size = 0; size <= works + 64 && !wrong; size += (works - size > 256 ? step : 1)) {
            memory = (lsc_memory){ block, used + size, used };
            bool bounded = lsc_bound(&program, &memory, &error);
            wrong = memory.used != used || (bounded ? bounds_sum(&program) != sum || size + 64 < works
                                                    : error.message == NULL || !starts_with(error.message, "out of memory"));
            TEST_ASSERT(!wrong);
            if (wrong) {
                _test_print_text(formats[f]);
                _test_print_text(": wrong at that size\n");
            }
        }
        lc_heap_free(text);
    }
    lc_heap_free(lib);
}

/* --- C types ------------------------------------------------------------------ */

/* The text lsc_dump_layout should print for formats/http1.lss, from
 * tests/http1.h: each offset, size and alignment is the C compiler's,
 * each member's type is checked against the header's, and each struct's
 * members must follow each other with no gap and end at its size, so the
 * header's padding is all explicit and no member is left out here. */
static char expected[8192];
static size_t expected_length;
static size_t member_end, struct_size;
static bool gapless;

static void put_text(const char *text) {
    for (size_t i = 0; text[i] != '\0' && expected_length < sizeof expected; i++) {
        expected[expected_length++] = text[i];
    }
}

static void put_number(size_t value) {
    char digits[20];
    int k = 0;
    do {
        digits[k++] = (char)('0' + value % 10);
        value /= 10;
    } while (value != 0);
    while (k > 0 && expected_length < sizeof expected) {
        expected[expected_length++] = digits[--k];
    }
}

static void end_struct(void) {
    gapless = gapless && member_end == struct_size;
}

static void put_struct(const char *name, size_t size, size_t align) {
    end_struct();
    put_text("struct ");
    put_text(name);
    put_text(" ");
    put_number(size);
    put_text(" ");
    put_number(align);
    put_text("\n");
    member_end = 0;
    struct_size = size;
}

static void put_member(size_t offset, size_t size, const char *type, const char *name, const char *suffix) {
    gapless = gapless && offset == member_end;
    member_end = offset + size;
    put_text("  ");
    put_number(offset);
    put_text(" ");
    put_number(size);
    put_text(" ");
    put_text(type);
    put_text(name);
    put_text(suffix);
    put_text("\n");
}

#define FIELD_TYPE(T, m) __typeof__(((T *)0)->m)
#define STRUCT(T) put_struct(#T, sizeof(T), _Alignof(T))
#define MEMBER(T, TYPE, m)                                                                   \
    do {                                                                                     \
        _Static_assert(__builtin_types_compatible_p(FIELD_TYPE(T, m), TYPE), #T "." #m);     \
        put_member(offsetof(T, m), sizeof(TYPE), #TYPE " ", #m, "");                         \
    } while (0)
#define PAD(T, m)                                                                            \
    do {                                                                                     \
        _Static_assert(__builtin_types_compatible_p(FIELD_TYPE(T, m), uint8_t[sizeof(FIELD_TYPE(T, m))]), #T "." #m); \
        put_member(offsetof(T, m), sizeof(FIELD_TYPE(T, m)), "uint8_t ", #m, "");            \
        expected_length--;                                                                   \
        put_text("[");                                                                       \
        put_number(sizeof(FIELD_TYPE(T, m)));                                                \
        put_text("]\n");                                                                     \
    } while (0)
#define LIST(T, ELEMENT)                                                                     \
    do {                                                                                     \
        _Static_assert(__builtin_types_compatible_p(FIELD_TYPE(T, items), const ELEMENT *), #T ".items"); \
        STRUCT(T);                                                                           \
        put_member(offsetof(T, items), sizeof(const ELEMENT *), "const " #ELEMENT " *", "items", ""); \
        MEMBER(T, uint32_t, count);                                                          \
        MEMBER(T, uint32_t, _pad);                                                           \
    } while (0)

static void expect_http1(void) {
    expected_length = 0;
    gapless = true;
    member_end = struct_size = 0;

    STRUCT(http1_field_line);
    MEMBER(http1_field_line, ls_bytes, name);
    MEMBER(http1_field_line, ls_bytes, raw);
    MEMBER(http1_field_line, ls_bytes, value);
    LIST(http1_field_line_list, http1_field_line);

    STRUCT(http1_request_head);
    MEMBER(http1_request_head, ls_bytes, method);
    MEMBER(http1_request_head, ls_bytes, target);
    MEMBER(http1_request_head, uint64_t, minor);
    MEMBER(http1_request_head, http1_field_line_list, fields);
    MEMBER(http1_request_head, uint64_t, te_count);
    MEMBER(http1_request_head, uint64_t, cl_count);
    MEMBER(http1_request_head, bool, chunked);
    PAD(http1_request_head, _pad0);
    MEMBER(http1_request_head, uint64_t, content_length);

    STRUCT(http1_chunk_ext);
    MEMBER(http1_chunk_ext, ls_bytes, name);
    MEMBER(http1_chunk_ext, bool, has_value);
    PAD(http1_chunk_ext, _pad0);
    MEMBER(http1_chunk_ext, ls_bytes, value);
    LIST(http1_chunk_ext_list, http1_chunk_ext);

    STRUCT(http1_chunk_line);
    MEMBER(http1_chunk_line, uint64_t, size);
    MEMBER(http1_chunk_line, http1_chunk_ext_list, ext);

    STRUCT(http1_trailer_section);
    MEMBER(http1_trailer_section, http1_field_line_list, fields);
    end_struct();

    put_text("unit request_head http1_request_head\n"
             "unit chunk_line http1_chunk_line\n"
             "unit crlf void\n"
             "unit trailer_section http1_trailer_section\n");
}

/* What lsc_dump_layout writes, kept. */
static char written[8192];
static size_t written_length;

static void keep_bytes(void *context, const uint8_t *bytes, size_t length) {
    (void)context;
    for (size_t i = 0; i < length && written_length < sizeof written; i++) {
        written[written_length++] = (char)bytes[i];
    }
}

/* ROADMAP 1.2: the types lsc infers for formats/http1.lss are those of
 * tests/http1.h, member for member and byte for byte. */
void test_http1_types(void) {
    expect_http1();
    TEST_ASSERT(gapless);
    TEST_REQUIRE(expected_length < sizeof expected);

    uint8_t *text;
    size_t length;
    TEST_REQUIRE(read_format("formats/http1.lss", &text, &length));
    lsc_program program;
    lsc_error error;
    TEST_REQUIRE(check_sized(text, length, NULL, 0, "http1", BLOCK_SIZE, &program, &error, NULL) == CHECKED);
    written_length = 0;
    lsc_sink sink = { keep_bytes, NULL };
    lsc_dump_layout(&program, &sink);
    TEST_REQUIRE(written_length < sizeof written);

    bool same = written_length == expected_length;
    for (size_t i = 0; same && i < written_length; i++) {
        same = written[i] == expected[i];
    }
    TEST_ASSERT(same);
    if (!same) {
        _test_print_text("expected:\n");
        lc_print_string(TEST_FD, expected, expected_length);
        _test_print_text("lsc_dump_layout:\n");
        lc_print_string(TEST_FD, written, written_length);
    }
    lc_heap_free(text);
}

/* --- Dispatch ------------------------------------------------------------------ */

/* The term of rule r in `text`, which must check. */
static lsc_term *rule_r(const char *text, lsc_program *program) {
    lsc_error error;
    if (check_sized((const uint8_t *)text, text_length(text), NULL, 0, "t", BLOCK_SIZE, program, &error, NULL) != CHECKED) {
        _test_print_text("lsc refused it: ");
        _test_print_text(error.message != NULL ? error.message : "(no message)");
        _test_print_text("\n");
        return NULL;
    }
    for (uint32_t i = 0; i < program->decl_count; i++) {
        lsc_decl *d = program->decls[i];
        if (d->kind == LSC_D_RULE && d->name.length == 1 && d->name.data[0] == 'r') {
            return d->term;
        }
    }
    return NULL;
}

typedef struct {
    uint32_t token, next;
} entry;

/* That node `index` of `d` is at `depth` and takes the tokens listed to
 * where they say, and every other token to `otherwise`. */
static bool node_is(const lsc_dispatch *d, uint32_t index, uint32_t depth, uint32_t otherwise, const entry *entries,
                    size_t count) {
    if (index >= d->count || d->nodes[index].depth != depth) {
        return false;
    }
    for (uint32_t token = 0; token <= LSC_TOKEN_END; token++) {
        uint32_t want = otherwise;
        for (size_t i = 0; i < count; i++) {
            if (entries[i].token == token) want = entries[i].next;
        }
        if (d->nodes[index].next[token] != want) {
            return false;
        }
    }
    return true;
}

#define NODE(k) (LSC_DISPATCH_NODE | (k))
#define NODE_ELSE(d, index, depth, otherwise, ...) \
    node_is(d, index, depth, otherwise, (const entry[]){ __VA_ARGS__ }, \
            sizeof((const entry[]){ __VA_ARGS__ }) / sizeof(entry))
#define NODE_IS(d, index, depth, ...) NODE_ELSE(d, index, depth, LSC_DISPATCH_NONE, __VA_ARGS__)

/* Alternatives that share their first bytes are told apart after them. */
void test_dispatch_factors(void) {
    lsc_program program;
    lsc_term *r = rule_r("rule r = \"true\" | \"trap\" | \"null\" | i\"x\";\nunit u limit 9 = r;\n", &program);
    TEST_REQUIRE(r != NULL && r->kind == LSC_T_ALT && r->dispatch != NULL);
    const lsc_dispatch *d = r->dispatch;
    TEST_ASSERT_EQ(d->count, 3u);
    TEST_ASSERT(NODE_IS(d, 0, 0, { 't', NODE(1) }, { 'n', 2 }, { 'x', 3 }, { 'X', 3 }));
    TEST_ASSERT(NODE_IS(d, 1, 1, { 'r', NODE(2) }));
    TEST_ASSERT(NODE_IS(d, 2, 2, { 'u', 0 }, { 'a', 1 }));
}

/* With i"...", two ways to the same alternatives at the same depth share a
 * node, and the same alternatives at another depth don't. Where "xy" has
 * matched whole, it takes what the others don't. */
void test_dispatch_shares_nodes(void) {
    lsc_program program;
    lsc_term *r = rule_r("rule r = i\"xyz\" | i\"xyw\" | \"xy\";\nunit u limit 9 = r;\n", &program);
    TEST_REQUIRE(r != NULL && r->dispatch != NULL);
    const lsc_dispatch *d = r->dispatch;
    TEST_ASSERT_EQ(d->count, 5u);
    TEST_ASSERT(NODE_IS(d, 0, 0, { 'X', NODE(1) }, { 'x', NODE(2) }));
    TEST_ASSERT(NODE_IS(d, 1, 1, { 'Y', NODE(3) }, { 'y', NODE(3) }));
    TEST_ASSERT(NODE_IS(d, 2, 1, { 'Y', NODE(3) }, { 'y', NODE(4) }));
    TEST_ASSERT(NODE_IS(d, 3, 2, { 'Z', 0 }, { 'z', 0 }, { 'W', 1 }, { 'w', 1 }));
    TEST_ASSERT(NODE_ELSE(d, 4, 2, 2, { 'Z', 0 }, { 'z', 0 }, { 'W', 1 }, { 'w', 1 }));
}

/* An arm that can match nothing takes what follows the choice, and every
 * token no other arm takes: what follows then fails on it where it is. */
void test_dispatch_follow(void) {
    lsc_program program;
    lsc_term *r = rule_r("rule r = choice { a: \"x\"; b: [0-2]; c: empty; };\nunit u limit 9 = { r; \"-\"; };\n",
                         &program);
    TEST_REQUIRE(r != NULL && r->kind == LSC_T_CHOICE && r->dispatch != NULL);
    TEST_ASSERT_EQ(r->dispatch->count, 1u);
    TEST_ASSERT(NODE_ELSE(r->dispatch, 0, 0, 2, { 'x', 0 }, { '0', 1 }, { '1', 1 }, { '2', 1 }));
    lsc_term *s = rule_r("rule r = \"a\" | \"b\";\nunit u limit 9 = { r; \"-\"; };\n", &program);
    TEST_REQUIRE(s != NULL && s->dispatch != NULL);
    TEST_ASSERT(NODE_IS(s->dispatch, 0, 0, { 'a', 0 }, { 'b', 1 }));
}

/* The guard page faults: the tests above rely on it. */
void test_guard_page_faults(void) {
    const uint8_t *text = guard((const uint8_t *)"x", 1);
    TEST_ASSERT_EQ(text[0], 'x');
    TEST_EXPECT_SIGNAL(LC_SIGSEGV);
    volatile const uint8_t *past = text + 1;
    (void)*past;
}

/* --- The reference interpreter ---------------------------------------------- */

#define MAX_EVENTS 64

typedef struct {
    lsc_event events[MAX_EVENTS];
    uint32_t  count;
} recorder;

static void record_event(void *context, const lsc_event *event) {
    recorder *r = context;
    if (r->count < MAX_EVENTS) {
        r->events[r->count] = *event;
    }
    r->count++;
}

static const lsc_decl *decl_named(const lsc_program *program, const char *name) {
    for (uint32_t i = 0; i < program->decl_count; i++) {
        const lsc_decl *d = program->decls[i];
        if (d->name.length == text_length(name) && starts_with((const char *)d->name.data, name)) {
            return d;
        }
    }
    return NULL;
}

static bool same_span(ls_bytes s, const char *text) {
    return s.length == text_length(text) && (s.length == 0 || starts_with((const char *)s.data, text));
}

/* A format checked into the first half of the block, and the second half
 * for lsc_run. */
static bool checked_format(const char *path, lsc_program *program) {
    uint8_t *text, *lib;
    size_t length, lib_length;
    lsc_error error;
    return read_format(path, &text, &length) && read_format("formats/lib/utf8.lss", &lib, &lib_length) &&
           check_sized(text, length, lib, lib_length, name_of(path), BLOCK_SIZE / 2, program, &error, NULL) ==
               CHECKED;
}

static uint8_t run_counted(const lsc_program *program, const lsc_decl *start, const lsc_arg *args,
                           uint32_t arg_count, const uint8_t *input, size_t length, bool ended, size_t memory_size,
                           recorder *r, lsc_fault *fault, size_t *used, lsc_counts *counts) {
    lsc_memory memory;
    lsc_memory_init(&memory, block + BLOCK_SIZE / 2, memory_size);
    *r = (recorder){ .count = 0 };
    lsc_events events = { record_event, r };
    uint8_t last = lsc_run(program, start, args, arg_count, input, length, ended, &memory, &events, fault, counts);
    if (used != NULL) {
        *used = memory.used;
    }
    return last;
}

static uint8_t run_sized(const lsc_program *program, const lsc_decl *start, const lsc_arg *args, uint32_t arg_count,
                         const uint8_t *input, size_t length, size_t memory_size, recorder *r, lsc_fault *fault,
                         size_t *used) {
    lsc_counts counts;
    lsc_memory memory;
    lsc_memory_init(&memory, block + BLOCK_SIZE / 2, memory_size);
    *r = (recorder){ .count = 0 };
    lsc_events events = { record_event, r };
    uint8_t last = lsc_run(program, start, args, arg_count, input, length, true, &memory, &events, fault, &counts);
    if (used != NULL) {
        *used = memory.used;
    }
    return last;
}

/* lsc_run builds values in the generated header's layout: read through
 * tests/http1.h's structs, a request's head and trailers are what the
 * request says, their spans in the input. */
void test_run_http1_values(void) {
    lsc_program program;
    TEST_REQUIRE(checked_format("formats/http1.lss", &program));
    const lsc_decl *server = decl_named(&program, "server");
    TEST_REQUIRE_NOT_NULL(server);

    static const char request[] = "POST /a HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n"
                                  "5;ext=1\r\nhello\r\n0\r\nX-T: 1\r\n\r\n"
                                  "PUT /b HTTP/1.1\r\nHost: y\r\nContent-Length: 3\r\n\r\nabc";
    const uint8_t *input = (const uint8_t *)request;
    recorder r;
    lsc_fault fault;
    TEST_ASSERT_EQ(run_sized(&program, server, NULL, 0, input, sizeof request - 1, BLOCK_SIZE / 2, &r, &fault, NULL),
                   LSC_EV_DONE);
    static const uint8_t kinds[] = {
        LSC_EV_VALUE, LSC_EV_DATA, LSC_EV_VALUE, LSC_EV_SIGNAL, LSC_EV_RELEASE, LSC_EV_RELEASE,
        LSC_EV_VALUE, LSC_EV_DATA, LSC_EV_SIGNAL, LSC_EV_RELEASE, LSC_EV_DONE,
    };
    TEST_REQUIRE_EQ(r.count, sizeof kinds);
    for (uint32_t i = 0; i < r.count; i++) {
        TEST_ASSERT_EQ(r.events[i].kind, kinds[i]);
    }

    const http1_request_head *head = r.events[0].value;
    TEST_ASSERT(same_span(head->method, "POST") && head->method.data == input);
    TEST_ASSERT(same_span(head->target, "/a") && head->target.data == input + 5);
    TEST_ASSERT_EQ(head->minor, 1u);
    TEST_REQUIRE_EQ(head->fields.count, 2u);
    TEST_ASSERT(same_span(head->fields.items[0].name, "Host"));
    TEST_ASSERT(same_span(head->fields.items[1].name, "Transfer-Encoding"));
    TEST_ASSERT(same_span(head->fields.items[1].raw, " chunked"));
    TEST_ASSERT(same_span(head->fields.items[1].value, "chunked"));
    TEST_ASSERT_EQ(head->te_count, 1u);
    TEST_ASSERT_EQ(head->cl_count, 0u);
    TEST_ASSERT(head->chunked);
    TEST_ASSERT_EQ(head->content_length, 0u);

    TEST_ASSERT_EQ(r.events[1].offset, 66u);
    TEST_ASSERT_EQ(r.events[1].length, 5u);
    const http1_trailer_section *trailers = r.events[2].value;
    TEST_REQUIRE_EQ(trailers->fields.count, 1u);
    TEST_ASSERT(same_span(trailers->fields.items[0].name, "X-T"));
    TEST_ASSERT(same_span(trailers->fields.items[0].value, "1"));
    TEST_ASSERT(r.events[3].signal.length == 14 && starts_with((const char *)r.events[3].signal.data, "end_of_message"));
    TEST_ASSERT(r.events[4].value == trailers && r.events[5].value == head);
    TEST_ASSERT(r.events[4].serial == r.events[2].serial && r.events[5].serial == r.events[0].serial);

    const http1_request_head *second = r.events[6].value;
    TEST_ASSERT(same_span(second->method, "PUT"));
    TEST_ASSERT(!second->chunked);
    TEST_ASSERT_EQ(second->cl_count, 1u);
    TEST_ASSERT_EQ(second->content_length, 3u);
    TEST_ASSERT_EQ(r.events[7].offset, sizeof request - 4);
    TEST_ASSERT_EQ(r.events[7].length, 3u);
}

/* With less memory than a run needs, lsc_run stops with "out of memory",
 * whichever allocation it is, for an input of each format. */
void test_run_every_memory_size(void) {
    static const char *const runs[][3] = {
        { "formats/email.lss", "message", "tests/corpus/email/message/python_multipart.in" },
        { "formats/http1.lss", "server", "tests/corpus/http1/server/chunked.in" },
        { "formats/json.lss", "document", "tests/corpus/json/document/object.in" },
        { "formats/msgpack.lss", "stream", "tests/corpus/msgpack/stream/every_type.in" },
        { "formats/pcap.lss", "capture", "tests/corpus/pcap/capture/little_micro.in" },
        { "formats/tar.lss", "layer", "tests/corpus/tar/layer/pax_size_equal.in" },
        { "formats/tls13.lss", "handshake", "tests/corpus/tls13/handshake/client_hello.in" },
    };
    for (size_t k = 0; k < sizeof runs / sizeof runs[0]; k++) {
        lsc_program program;
        TEST_REQUIRE(checked_format(runs[k][0], &program));
        const lsc_decl *start = decl_named(&program, runs[k][1]);
        TEST_REQUIRE_NOT_NULL(start);
        uint8_t *input;
        size_t length;
        TEST_REQUIRE(read_format(runs[k][2], &input, &length));
        recorder r;
        lsc_fault fault;
        size_t needed;
        TEST_REQUIRE_EQ(run_sized(&program, start, NULL, 0, input, length, BLOCK_SIZE / 2, &r, &fault, &needed),
                        LSC_EV_DONE);
        size_t step = needed / 4096 + 1;
        for (size_t size = 0; size < needed; size += (needed - size > 256 ? step : 1)) {
            uint8_t last = run_sized(&program, start, NULL, 0, input, length, size, &r, &fault, NULL);
            bool right = last == 0 && fault.internal != NULL && starts_with(fault.internal, "out of memory");
            TEST_ASSERT(right);
            if (!right) {
                _test_print_text(runs[k][2]);
                _test_print_text(": wrong at that size\n");
                break;
            }
        }
        TEST_ASSERT_EQ(run_sized(&program, start, NULL, 0, input, length, needed, &r, &fault, NULL), LSC_EV_DONE);
        lc_heap_free(input);
    }
}

/* A format checked, and bounded, into the first half of the block. */
static bool bounded_format(const char *path, lsc_program *program) {
    uint8_t *text, *lib;
    size_t length, lib_length;
    lsc_error error;
    size_t used;
    if (!read_format(path, &text, &length) || !read_format("formats/lib/utf8.lss", &lib, &lib_length) ||
        check_sized(text, length, lib, lib_length, name_of(path), BLOCK_SIZE / 2, program, &error, &used) != CHECKED) {
        return false;
    }
    lsc_memory memory = { block, BLOCK_SIZE / 2, used };
    return lsc_bound(program, &memory, &error);
}

/* tests/http1.h's window is lsc's bound for the server, and its comment
 * says what lsc bounds the values' memory at. */
void test_bound_http1(void) {
    lsc_program program;
    TEST_REQUIRE(bounded_format("formats/http1.lss", &program));
    const lsc_decl *server = decl_named(&program, "server");
    TEST_REQUIRE_NOT_NULL(server);
    TEST_ASSERT_EQ(server->room, (uint64_t)HTTP1_SERVER_WINDOW);
    TEST_ASSERT_EQ(server->window, 2u * 16384);
    TEST_ASSERT_EQ(server->memory, 14504u);
    TEST_ASSERT_EQ(server->examined, 1u);
}

/* What lsc_run counts: the most memory and window in use, and the most
 * times a byte was examined, up to where the run stopped. */
void test_run_counts(void) {
    lsc_program program;
    TEST_REQUIRE(bounded_format("tests/corpus/constructs.lss", &program));
    const lsc_decl *pair = decl_named(&program, "pair");
    TEST_REQUIRE_NOT_NULL(pair);
    static const char input[] = "ab=123;";
    recorder r;
    lsc_fault fault;
    lsc_counts counts;
    /* key and value, 16 and 8 bytes; every byte looked at; the key's
     * bytes by the search for "=" too, and the value's by that for ";". */
    TEST_ASSERT_EQ(run_counted(&program, pair, NULL, 0, (const uint8_t *)input, 7, true, BLOCK_SIZE / 2, &r, &fault,
                               NULL, &counts), LSC_EV_DONE);
    TEST_ASSERT_EQ(counts.memory, 24u);
    TEST_ASSERT_EQ(counts.window, 7u);
    TEST_ASSERT_EQ(counts.examined, 2u);
    TEST_ASSERT(counts.memory <= pair->memory && counts.window <= pair->window && counts.examined <= pair->examined);
    /* The first 5 bytes, not ended: the value's search has looked at them
     * all and wants more, and the key's bytes are examined twice. */
    TEST_ASSERT_EQ(run_counted(&program, pair, NULL, 0, (const uint8_t *)input, 5, false, BLOCK_SIZE / 2, &r, &fault,
                               NULL, &counts), LSC_EV_NEED_INPUT);
    TEST_ASSERT_EQ(counts.window, 6u);
    TEST_ASSERT_EQ(counts.examined, 2u);
    /* Nothing, ended: the search fails at once, having looked at nothing. */
    TEST_ASSERT_EQ(run_counted(&program, pair, NULL, 0, (const uint8_t *)input, 0, true, BLOCK_SIZE / 2, &r, &fault,
                               NULL, &counts), LSC_EV_ERROR);
    TEST_ASSERT_EQ(counts.window, 0u);
    TEST_ASSERT_EQ(counts.examined, 0u);
    TEST_ASSERT_EQ(counts.memory, 24u);
}

/* Arguments must match the parameters, in number and type. */
void test_run_arguments(void) {
    lsc_program program;
    TEST_REQUIRE(checked_format("formats/pcap.lss", &program));
    const lsc_decl *record = decl_named(&program, "record_header");
    TEST_REQUIRE_NOT_NULL(record);
    static const uint8_t header[16] = { 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0 };
    lsc_arg args[3] = {
        { .type = LSC_TYPE_U64, .value = 1 },
        { .type = LSC_TYPE_U64, .value = 100 },
        { .type = LSC_TYPE_BOOL, .value = 0 },
    };
    recorder r;
    lsc_fault fault;
    TEST_ASSERT_EQ(run_sized(&program, record, args, 3, header, 16, BLOCK_SIZE / 2, &r, &fault, NULL), LSC_EV_DONE);
    TEST_ASSERT_EQ(run_sized(&program, record, args, 2, header, 16, BLOCK_SIZE / 2, &r, &fault, NULL), 0);
    TEST_ASSERT(fault.internal != NULL && starts_with(fault.internal, "the arguments don't match"));
    args[2].type = LSC_TYPE_U64;
    TEST_ASSERT_EQ(run_sized(&program, record, args, 3, header, 16, BLOCK_SIZE / 2, &r, &fault, NULL), 0);
    TEST_ASSERT_EQ(r.count, 0u);

    /* An order other than order.little or order.big: CHECK, with no check. */
    args[2].type = LSC_TYPE_BOOL;
    args[0].value = 3;
    TEST_ASSERT_EQ(run_sized(&program, record, args, 3, header, 16, BLOCK_SIZE / 2, &r, &fault, NULL), LSC_EV_ERROR);
    TEST_ASSERT_EQ(fault.reason, LSC_REASON_CHECK);
    TEST_ASSERT_EQ(fault.offset, 0u);
    TEST_ASSERT(fault.unit == record && fault.check.length == 0 && !fault.unnamed);
}

/* --- The lexer ------------------------------------------------------------- */

typedef struct {
    lsc_source source;
    lsc_memory memory;
    lsc_error  error;
    lsc_lexer  lexer;
} lexing;

static void lex_start(lexing *l, const char *text) {
    size_t length = text_length(text);
    l->source = source_of(guard((const uint8_t *)text, length), length);
    lsc_memory_init(&l->memory, block, BLOCK_SIZE);
    lsc_lex_init(&l->lexer, &l->source, &l->memory, &l->error);
}

void test_lex_punctuation(void) {
    static const lsc_token_kind kinds[] = {
        LSC_TK_SEMI, LSC_TK_COLON, LSC_TK_COMMA, LSC_TK_DOT, LSC_TK_DOTDOT, LSC_TK_ASSIGN,
        LSC_TK_ARROW, LSC_TK_EQ, LSC_TK_NE, LSC_TK_IEQ, LSC_TK_LT, LSC_TK_LE, LSC_TK_GT,
        LSC_TK_GE, LSC_TK_PLUS, LSC_TK_MINUS, LSC_TK_STAR, LSC_TK_SLASH, LSC_TK_PERCENT,
        LSC_TK_AMP, LSC_TK_SHL, LSC_TK_SHR, LSC_TK_CARET, LSC_TK_PIPE, LSC_TK_QUESTION,
        LSC_TK_LPAREN, LSC_TK_RPAREN, LSC_TK_RBRACKET, LSC_TK_LBRACE, LSC_TK_RBRACE, LSC_TK_EOF,
    };
    lexing l;
    lex_start(&l, "; : , . .. = => == != ~= < <= > >= + - * / % & << >> ^ | ? ( ) ] { }");
    for (size_t i = 0; i < sizeof kinds / sizeof kinds[0]; i++) {
        lsc_token t;
        TEST_REQUIRE(lsc_lex_next(&l.lexer, &t));
        TEST_ASSERT_EQ(t.kind, kinds[i]);
    }
}

void test_lex_adjacent(void) {
    lexing l;
    lex_start(&l, "a(b) c (d)e{");
    static const struct { lsc_token_kind kind; bool adjacent; uint32_t offset; } want[] = {
        { LSC_TK_NAME, false, 0 }, { LSC_TK_LPAREN, true, 1 }, { LSC_TK_NAME, true, 2 },
        { LSC_TK_RPAREN, true, 3 }, { LSC_TK_NAME, false, 5 }, { LSC_TK_LPAREN, false, 7 },
        { LSC_TK_NAME, true, 8 }, { LSC_TK_RPAREN, true, 9 }, { LSC_TK_NAME, true, 10 },
        { LSC_TK_LBRACE, true, 11 },
    };
    for (size_t i = 0; i < sizeof want / sizeof want[0]; i++) {
        lsc_token t;
        TEST_REQUIRE(lsc_lex_next(&l.lexer, &t));
        TEST_ASSERT_EQ(t.kind, want[i].kind);
        TEST_ASSERT_EQ(t.offset, want[i].offset);
        if (i > 0) {
            TEST_ASSERT_EQ(t.adjacent, want[i].adjacent);
        }
    }
}

void test_lex_numbers(void) {
    static const struct { const char *text; uint64_t value; } want[] = {
        { "0", 0 }, { "7", 7 }, { "512", 512 }, { "0x0303", 0x0303 }, { "0xFf", 0xff },
        { "0xffffffffffffffff", UINT64_MAX }, { "18446744073709551615", UINT64_MAX },
        { "'a'", 'a' }, { "'\\x00'", 0 }, { "'\\''", '\'' }, { "'\\n'", '\n' },
    };
    for (size_t i = 0; i < sizeof want / sizeof want[0]; i++) {
        lexing l;
        lex_start(&l, want[i].text);
        lsc_token t;
        bool ok = lsc_lex_next(&l.lexer, &t);
        TEST_ASSERT(ok);
        if (!ok) {
            _test_print_text(want[i].text);
            _test_print_text(": ");
            _test_print_text(l.error.message);
            _test_print_text("\n");
            continue;
        }
        TEST_ASSERT(t.kind == LSC_TK_INT || t.kind == LSC_TK_CHAR);
        TEST_ASSERT_EQ(t.value, want[i].value);
        TEST_ASSERT_EQ(t.length, (uint32_t)text_length(want[i].text));
    }
}

void test_lex_strings(void) {
    lexing l;
    lex_start(&l, "\"a\\r\\n\\t\\0\\\\\\\"\\x7f\\xFF\xc3\xa9\" i\"Chunked\"");
    lsc_token t;
    TEST_REQUIRE(lsc_lex_next(&l.lexer, &t));
    TEST_ASSERT_EQ(t.kind, LSC_TK_STRING);
    static const uint8_t want[] = { 'a', '\r', '\n', '\t', 0, '\\', '"', 0x7f, 0xff, 0xc3, 0xa9 };
    TEST_REQUIRE_EQ(t.bytes.length, (uint32_t)sizeof want);
    for (size_t i = 0; i < sizeof want; i++) {
        TEST_ASSERT_EQ(t.bytes.data[i], want[i]);
    }
    TEST_REQUIRE(lsc_lex_next(&l.lexer, &t));
    TEST_ASSERT_EQ(t.kind, LSC_TK_ISTRING);
    TEST_ASSERT_STR_EQ((const char *)t.bytes.data, t.bytes.length, "Chunked", 7);
}

void test_lex_class(void) {
    lexing l;
    lex_start(&l, "[a-c\\x00\\]] [^\\x01-\\xff] x");
    lsc_token t;
    lsc_byteset set;
    uint32_t end;
    TEST_REQUIRE(lsc_lex_next(&l.lexer, &t));
    TEST_REQUIRE_EQ(t.kind, LSC_TK_LBRACKET);
    TEST_REQUIRE(lsc_lex_class(&l.lexer, &set, &end));
    TEST_ASSERT_EQ(end, 11u);
    for (unsigned b = 0; b < 256; b++) {
        bool want = (b >= 'a' && b <= 'c') || b == 0 || b == ']';
        TEST_ASSERT_EQ(lsc_byteset_has(&set, b), want);
    }
    TEST_REQUIRE(lsc_lex_next(&l.lexer, &t));
    TEST_REQUIRE_EQ(t.kind, LSC_TK_LBRACKET);
    TEST_REQUIRE(lsc_lex_class(&l.lexer, &set, &end));
    for (unsigned b = 0; b < 256; b++) {
        TEST_ASSERT_EQ(lsc_byteset_has(&set, b), b == 0);
    }
    TEST_REQUIRE(lsc_lex_next(&l.lexer, &t));
    TEST_ASSERT_EQ(t.kind, LSC_TK_NAME);
    TEST_ASSERT_EQ(t.adjacent, false);
}

void test_keywords(void) {
    static const char *const reserved[] = {
        "bytes", "sep", "choice", "match", "if", "sized", "in", "span", "skip", "pad", "end",
        "empty", "dec", "hex", "oct", "until", "bool", "_", "and", "or", "not", "true", "false",
        "it", "acc", "index", "matched", "left", "more", "as", "is", "where", "then", "else",
        "let", "check", "var", "deliver", "run", "signal", "align", "loop", "while", "break",
        "data_to_end", "skip_to_end", "u8", "u16be", "u24le", "i64be", "f32le", "u16", "f64",
    };
    static const char *const names[] = {
        "import", "const", "enum", "class", "rule", "unit", "protocol", "limit", "depth",
        "data", "any", "order", "big", "little", "u128", "u24", "Bytes", "bytes_", "x", "MAX_HEAD",
    };
    lsc_number number;
    for (size_t i = 0; i < sizeof reserved / sizeof reserved[0]; i++) {
        bool is_reserved = lsc_keyword_of((const uint8_t *)reserved[i], (uint32_t)text_length(reserved[i]), &number) != LSC_KW_NONE;
        TEST_ASSERT(is_reserved);
        if (!is_reserved) {
            _test_print_text(reserved[i]);
            _test_print_text(" isn't reserved\n");
        }
    }
    for (size_t i = 0; i < sizeof names / sizeof names[0]; i++) {
        bool is_name = lsc_keyword_of((const uint8_t *)names[i], (uint32_t)text_length(names[i]), &number) == LSC_KW_NONE;
        TEST_ASSERT(is_name);
        if (!is_name) {
            _test_print_text(names[i]);
            _test_print_text(" is reserved\n");
        }
    }
    TEST_ASSERT_EQ(lsc_keyword_of((const uint8_t *)"u24le", 5, &number), LSC_KW_NUMBER);
    TEST_ASSERT_EQ(number.width, 3);
    TEST_ASSERT_EQ(number.format, LSC_NUMBER_UNSIGNED);
    TEST_ASSERT_EQ(number.order, LSC_ORDER_LITTLE);
    TEST_ASSERT_EQ(lsc_keyword_of((const uint8_t *)"i32", 3, &number), LSC_KW_NUMBER);
    TEST_ASSERT_EQ(number.format, LSC_NUMBER_SIGNED);
    TEST_ASSERT_EQ(number.order, LSC_ORDER_RUNTIME);
    TEST_ASSERT_EQ(lsc_keyword_of((const uint8_t *)"u8", 2, &number), LSC_KW_NUMBER);
    TEST_ASSERT_EQ(number.order, LSC_ORDER_NONE);
}

/* --- Nesting ------------------------------------------------------------- */

/* A construct that nests: the source is open n times, then the middle,
 * then close n times. */
typedef struct {
    const char *name;
    const char *head;
    const char *open;
    const char *middle;
    const char *close;
    const char *tail;
} nesting;

static const nesting nestings[] = {
    { "term groups",        "rule r = ",        "(",              "u8",       ")",      ";" },
    { "records",            "rule r = ",        "{ a: ",          "u8",       "; }",    ";" },
    { "if terms",           "rule r = ",        "if (a) ",        "u8",       "",       ";" },
    { "sized terms",        "rule r = ",        "sized<u8> ",     "bytes",    "",       ";" },
    { "in terms",           "rule r = ",        "in[1] ",         "u8",       "",       ";" },
    { "spans",              "rule r = ",        "span(",          "u8",       ")",      ";" },
    { "choices",            "rule r = ",        "choice { a: ",   "u8",       "; }",    ";" },
    { "matches",            "rule r = ",        "match (x) { _ => a: ", "u8", "; }",    ";" },
    { "seps",               "rule r = ",        "sep(",           "u8",       ", \",\")", ";" },
    { "quantified groups",  "rule r = ",        "(",              "u8",       ")?",     ";" },
    { "expression groups",  "const A = ",       "(",              "1",        ")",      ";" },
    { "minus",              "const A = ",       "-",              "1",        "",       ";" },
    { "not",                "const A = ",       "not ",           "true",     "",       ";" },
    { "powers",             "const A = ",       "2^",             "2",        "",       ";" },
    { "sums",               "const A = ",       "",               "1",        " + 1",   ";" },
    { "bits",               "const A = ",       "",               "1",        " << 1",  ";" },
    { "ands",               "const A = ",       "",               "a",        " and a", ";" },
    { "ors",                "const A = ",       "",               "a",        " or a",  ";" },
    { "fields",             "const A = ",       "",               "a",        ".b",     ";" },
    { "subscripts",         "const A = ",       "a[",             "0",        "]",      ";" },
    { "calls",              "const A = ",       "f(",             "1",        ")",      ";" },
    { "as",                 "const A = ",       "",               "s",        " as u8", ";" },
    { "if expressions",     "const A = ",       "if a then 1 else ", "1",     "",       ";" },
    { "class sums",         "class c = ",       "",               "[a]",      " + [a]", ";" },
    { "blocks",             "protocol p ",      "{ loop ",        "{ }",      " }",     "" },
    { "else ifs",           "protocol p { ",    "if (a) { } else ", "{ }",    "",       " }" },
};

/* The source of `k` nested `n` times, into `out`, or 0 if it doesn't fit. */
static size_t build_nesting(const nesting *k, size_t n, uint8_t *out, size_t room) {
    size_t used = 0;
    const char *parts[4] = { k->head, k->open, k->middle, k->close };
    size_t counts[4] = { 1, n, 1, n };
    for (int part = 0; part < 5; part++) {
        const char *text = part < 4 ? parts[part] : k->tail;
        size_t count = part < 4 ? counts[part] : 1;
        size_t len = text_length(text);
        for (size_t c = 0; c < count; c++) {
            if (used + len > room) {
                return 0;
            }
            for (size_t i = 0; i < len; i++) {
                out[used++] = (uint8_t)text[i];
            }
        }
    }
    return used;
}

/* Every construct that nests parses to some depth well above what a format
 * needs; one level past it fails with the nesting error, and so does
 * 100000; and the tree at the deepest prints. */
void test_nesting(void) {
    static uint8_t text[4 << 20];
    for (size_t k = 0; k < sizeof nestings / sizeof nestings[0]; k++) {
        const nesting *kind = &nestings[k];
        size_t deepest = 0;
        lsc_error error;
        for (size_t n = 1; n <= LSC_MAX_NESTING + 1; n++) {
            size_t length = build_nesting(kind, n, text, sizeof text);
            if (parse_sized(text, length, BLOCK_SIZE, &error, NULL) == NULL) {
                break;
            }
            deepest = n;
        }
        bool deep_enough = deepest >= 60 && deepest <= LSC_MAX_NESTING;
        TEST_ASSERT(deep_enough);
        if (!deep_enough) {
            _test_print_text(kind->name);
            _test_print_text(deepest == 0 ? ": fails at depth 1: " : ": nests out of range\n");
            if (deepest == 0) {
                _test_print_text(error.message);
                _test_print_text("\n");
            }
            continue;
        }
        size_t past[] = { deepest + 1, 100000 };
        for (size_t i = 0; i < 2; i++) {
            size_t length = build_nesting(kind, past[i], text, sizeof text);
            TEST_REQUIRE(length > 0);
            TEST_ASSERT_NULL(parse_sized(text, length, BLOCK_SIZE, &error, NULL));
            bool nested = error.message != NULL && starts_with(error.message, "nested too deeply");
            TEST_ASSERT(nested);
            if (!nested) {
                _test_print_text(kind->name);
                _test_print_text(": ");
                _test_print_text(error.message != NULL ? error.message : "no error");
                _test_print_text("\n");
            }
        }
        size_t length = build_nesting(kind, deepest, text, sizeof text);
        lsc_file *file = parse_sized(text, length, BLOCK_SIZE, &error, NULL);
        TEST_REQUIRE_NOT_NULL(file);
        size_t printed = 0;
        lsc_sink sink = { count_bytes, &printed };
        lsc_dump(file, &sink);
        TEST_ASSERT(printed > 0);           /* groups leave no node, so it can be short */
    }
}

/* --- Whole sources ----------------------------------------------------------- */

/* Each format parses, and prints a tree. */
void test_formats_parse(void) {
    for (size_t f = 0; f < FORMAT_COUNT; f++) {
        uint8_t *text;
        size_t length;
        TEST_REQUIRE(read_format(formats[f], &text, &length));
        lsc_error error;
        lsc_file *file = parse_sized(text, length, BLOCK_SIZE, &error, NULL);
        TEST_ASSERT_NOT_NULL(file);
        if (file == NULL) {
            _test_print_text(formats[f]);
            _test_print_text(": ");
            _test_print_text(error.message);
            _test_print_text("\n");
            continue;
        }
        size_t printed = 0;
        lsc_sink sink = { count_bytes, &printed };
        lsc_dump(file, &sink);
        TEST_ASSERT(printed > 0);
        lc_heap_free(text);
    }
}

/* How many changed sources each format gets: -DCHANGE_ROUNDS=100000 for a
 * longer search. */
#ifndef CHANGE_ROUNDS
#define CHANGE_ROUNDS 2000
#endif

/* Changes to the formats' bytes: one byte replaced, deleted, or put in,
 * from bytes that matter to the lexer. The parser either gives a tree or an
 * error inside the source, and never reads outside it (ubsan and the
 * hosted mode's ASan see to that when the tree is printed). A tree goes on
 * to lsc_check, lsc_layout and lsc_analyze, which give C types and
 * dispatches or an error inside the source or its library. */
void test_changed_sources(void) {
    static const uint8_t bytes[] = "{}()[]<>;:,.=|?*+-^\"'\\#\n\r\t 0x9az_";
    static uint8_t changed[1 << 20];
    uint8_t *lib;
    size_t lib_length;
    TEST_REQUIRE(read_format("formats/lib/utf8.lss", &lib, &lib_length));
    rng_state = 0x9e3779b97f4a7c15u;
    for (size_t f = 0; f < FORMAT_COUNT; f++) {
        uint8_t *text;
        size_t length;
        TEST_REQUIRE(read_format(formats[f], &text, &length));
        TEST_REQUIRE(length + 1 < sizeof changed);
        for (int round = 0; round < CHANGE_ROUNDS; round++) {
            for (size_t i = 0; i < length; i++) {
                changed[i] = text[i];
            }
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
                        lc_bytes_move(changed + at, changed + at + 1, n - at - 1);
                        n--;
                    }
                    break;
                default:
                    if (n + 1 < sizeof changed) {
                        lc_bytes_move(changed + at + 1, changed + at, n - at);
                        changed[at] = b;
                        n++;
                    }
                    break;
                }
            }
            lsc_error error;
            lsc_program program;
            size_t used;
            outcome result = check_sized(changed, n, lib, lib_length, name_of(formats[f]), BLOCK_SIZE,
                                         &program, &error, &used);
            if (result == CHECKED) {
                /* Bounds, or an error inside the file: past 2^56 bytes,
                 * or an as lsc can't bound. */
                lsc_memory memory = { block, BLOCK_SIZE, used };
                if (!lsc_bound(&program, &memory, &error)) {
                    TEST_ASSERT_NOT_NULL(error.message);
                    TEST_ASSERT(error_inside(&error, n, lib_length));
                    TEST_ASSERT(!starts_with(error.message, "internal") && !starts_with(error.message, "out of memory"));
                }
            }
            if (result == FAILED_PARSE) {
                TEST_ASSERT_NOT_NULL(error.message);
                TEST_ASSERT(error.pos.offset <= n);
                TEST_ASSERT(error.pos.offset + error.length <= n);
                TEST_ASSERT_EQ(error.pos.file, 0u);
            } else {
                size_t printed = 0;
                lsc_sink sink = { count_bytes, &printed };
                lsc_dump(program.root, &sink);
                if (result == CHECKED) {
                    lsc_dump_layout(&program, &sink);
                } else {
                    TEST_ASSERT_NOT_NULL(error.message);
                    TEST_ASSERT(error_inside(&error, n, lib_length));
                }
            }
        }
        lc_heap_free(text);
    }
    lc_heap_free(lib);
}

/* An empty source, and one of only comments and space, are files with no
 * declarations. */
void test_empty_sources(void) {
    lsc_error error;
    lsc_file *file = parse_text("", &error);
    TEST_REQUIRE_NOT_NULL(file);
    TEST_ASSERT_NULL(file->decls);
    file = parse_text("  # a comment\n\n\t# another\r\n", &error);
    TEST_REQUIRE_NOT_NULL(file);
    TEST_ASSERT_NULL(file->decls);
}

/* An error's position: the file's id, the offset and length in bytes. */
void test_error_position(void) {
    lsc_memory memory;
    lsc_memory_init(&memory, block, BLOCK_SIZE);
    const char *text = "rule r = u8;\nrule bytes = u8;\n";
    lsc_source source = { .path = "x", .text = (const uint8_t *)text, .length = (uint32_t)text_length(text), .id = 7 };
    lsc_error error = {0};
    TEST_ASSERT_NULL(lsc_parse(&source, &memory, &error));
    TEST_ASSERT_EQ(error.pos.file, 7u);
    TEST_ASSERT_EQ(error.pos.offset, 18u);
    TEST_ASSERT_EQ(error.length, 5u);
    TEST_ASSERT(same_text(error.message, "a reserved word, which can't be a name (docs/language.md lists them)"));
}

/* A source over LSC_MAX_SOURCE is refused before it's read. */
void test_source_too_big(void) {
    lsc_memory memory;
    lsc_memory_init(&memory, block, BLOCK_SIZE);
    lsc_source source = { .path = "x", .text = block, .length = LSC_MAX_SOURCE + 1, .id = 0 };
    lsc_error error = {0};
    TEST_ASSERT_NULL(lsc_parse(&source, &memory, &error));
    TEST_ASSERT(error.message != NULL && same_text(error.message, "a source over 16 MiB"));
    TEST_ASSERT_EQ(memory.used, (size_t)0);
}

/* --- The compiled format (ROADMAP 2.1) ---------------------------------------- */

/* A format checked, bounded and lowered with `memory_size` bytes from the
 * start of the block: lsc_lower's bytes, or false with its error. */
static bool lowered_sized(const uint8_t *text, size_t length, const char *name, size_t memory_size,
                          lsc_program *program, lsc_compiled *compiled, lsc_error *error) {
    uint8_t *lib;
    size_t lib_length, used;
    if (!read_format("formats/lib/utf8.lss", &lib, &lib_length)) return false;
    bool ok = check_sized(text, length, lib, lib_length, name, BLOCK_SIZE / 2, program, error, &used) == CHECKED;
    lc_heap_free(lib);
    if (!ok) return false;
    lsc_memory memory = { block, BLOCK_SIZE / 2, used };
    if (!lsc_bound(program, &memory, error)) return false;
    memory.size = memory.used + memory_size;
    return lsc_lower(program, &memory, compiled, error);
}

static bool lowered_format(const char *path, lsc_program *program, lsc_compiled *compiled) {
    uint8_t *text;
    size_t length;
    lsc_error error;
    if (!read_format(path, &text, &length)) return false;
    return lowered_sized(text, length, name_of(path), BLOCK_SIZE / 4, program, compiled, &error);
}

static uint64_t le_bytes(const uint8_t *p, int n) {
    uint64_t v = 0;
    for (int i = n - 1; i >= 0; i--) v = v << 8 | p[i];
    return v;
}

/* The compiled format's header and sections are as docs/vm.md lays them
 * out, and its layout id is the one tests/http1.h, the header lsc writes,
 * carries. */
void test_lower_http1(void) {
    lsc_program program;
    lsc_compiled compiled;
    TEST_REQUIRE(lowered_format("formats/http1.lss", &program, &compiled));
    TEST_ASSERT_EQ(compiled.layout_id, (uint64_t)HTTP1_LAYOUT_ID);
    TEST_ASSERT_EQ(lsc_layout_id(&program), (uint64_t)HTTP1_LAYOUT_ID);
    const uint8_t *b = compiled.bytes;
    TEST_REQUIRE(compiled.size >= 32 + 12 * 16);
    TEST_ASSERT(b[0] == 'L' && b[1] == 'S' && b[2] == 'F' && b[3] == 1);
    TEST_ASSERT_EQ(le_bytes(b + 4, 2), 1u);
    TEST_ASSERT_EQ(le_bytes(b + 8, 4), (uint64_t)compiled.size);
    TEST_ASSERT_EQ(le_bytes(b + 12, 4), 12u);
    TEST_ASSERT_EQ(le_bytes(b + 16, 8), (uint64_t)HTTP1_LAYOUT_ID);
    TEST_ASSERT_EQ(compiled.size % 4, 0u);
    uint64_t end = 32 + 12 * 16;
    for (uint32_t s = 0; s < 12; s++) {
        const uint8_t *e = b + 32 + 16 * s;
        TEST_ASSERT_EQ(le_bytes(e, 4), (uint64_t)s + 1);
        TEST_ASSERT_EQ(le_bytes(e + 4, 4) % 4, 0u);
        TEST_ASSERT(le_bytes(e + 4, 4) >= end);              /* in order, apart */
        end = le_bytes(e + 4, 4) + le_bytes(e + 8, 4);
        TEST_ASSERT(end <= compiled.size);
    }
    /* Four units, one protocol, eight named checks among the CHECK records. */
    TEST_ASSERT_EQ(le_bytes(b + 32 + 16 * 2 + 12, 4), (uint64_t)HTTP1_UNIT_TRAILER_SECTION + 1);
    TEST_ASSERT_EQ(le_bytes(b + 32 + 16 * 3 + 12, 4), (uint64_t)HTTP1_PROTOCOL_SERVER + 1);
    const uint8_t *checks = b + le_bytes(b + 32 + 16 * 10 + 4, 4);
    uint32_t named = 0;
    for (uint32_t k = 0; k < le_bytes(b + 32 + 16 * 10 + 12, 4); k++) {
        if (checks[20 * k] == 1) {
            TEST_ASSERT(le_bytes(checks + 20 * k + 2, 2) <= HTTP1_CHECK_NO_FRAMING_IN_TRAILERS);
            named++;
        }
    }
    TEST_ASSERT_EQ(named, (uint32_t)HTTP1_CHECK_NO_FRAMING_IN_TRAILERS + 1);
    /* The protocol's bounds are the header's. */
    const uint8_t *proto = b + le_bytes(b + 32 + 16 * 3 + 4, 4);
    TEST_ASSERT_EQ(le_bytes(proto + 24, 8), (uint64_t)HTTP1_SERVER_WINDOW);
    TEST_ASSERT_EQ(le_bytes(proto + 16, 8), (uint64_t)HTTP1_SERVER_MEMORY);
}

/* The same format lowered twice, from memory that held other bytes, is the
 * same bytes: nothing of the memory lsc was given, or of where it is, gets
 * into them. And with less memory than it needs, lsc_lower fails with
 * "out of memory", at every size, never with another error. */
void test_lower_every_memory_size(void) {
    for (size_t f = 0; f + 1 < FORMAT_COUNT; f++) {
        uint8_t *text;
        size_t length;
        TEST_REQUIRE(read_format(formats[f], &text, &length));
        lsc_program program;
        lsc_compiled first, again;
        lsc_error error;
        TEST_REQUIRE(lowered_sized(text, length, name_of(formats[f]), BLOCK_SIZE / 4, &program, &first, &error));
        static uint8_t copy[1 << 20];
        uint32_t size = first.size;
        TEST_REQUIRE(size <= sizeof copy);
        lc_bytes_copy(copy, first.bytes, size);
        for (size_t i = 0; i < BLOCK_SIZE / 2; i++) block[i] = (uint8_t)(i * 7);
        TEST_REQUIRE(lowered_sized(text, length, name_of(formats[f]), BLOCK_SIZE / 4, &program, &again, &error));
        TEST_ASSERT_EQ(again.size, size);
        TEST_ASSERT(again.size == size && lc_bytes_compare(copy, again.bytes, size) == 0);

        /* The least it works with, by halving; then sizes below it. */
        size_t lo = 0, hi = BLOCK_SIZE / 4;
        while (lo < hi) {
            size_t mid = lo + (hi - lo) / 2;
            if (lowered_sized(text, length, name_of(formats[f]), mid, &program, &again, &error)) hi = mid;
            else lo = mid + 1;
        }
        size_t step = lo / 512 + 1;
        for (size_t m = 0; m < lo; m += step) {
            bool right = !lowered_sized(text, length, name_of(formats[f]), m, &program, &again, &error) &&
                         error.message != NULL && starts_with(error.message, "out of memory");
            TEST_ASSERT(right);
            if (!right) {
                _test_print_text(formats[f]);
                _test_print_text(": wrong at that size\n");
                break;
            }
        }
        TEST_ASSERT(lowered_sized(text, length, name_of(formats[f]), lo, &program, &again, &error));
        TEST_ASSERT(again.size == size && lc_bytes_compare(copy, again.bytes, size) == 0);
        lc_heap_free(text);
    }
}

/* A crc model's TABLE records, run as docs/vm.md's CRC says, give what
 * lsc_run's bit by bit crc() gives, and the catalogue's check values for
 * "123456789". */
static uint64_t reflect_bits(uint64_t x, uint32_t bits) {
    uint64_t y = 0;
    for (uint32_t i = 0; i < bits; i++) y = (y << 1) | ((x >> i) & 1);
    return y;
}

static uint64_t table_crc(const uint8_t *model, const uint8_t *data, size_t length) {
    uint32_t width = model[0];
    bool in = model[1], out = model[2];
    uint64_t init = le_bytes(model + 8, 8), xor_out = le_bytes(model + 16, 8);
    uint64_t mask = width == 64 ? UINT64_MAX : ((uint64_t)1 << width) - 1;
    const uint8_t *table = model + 256;
    uint64_t r;
    if (in) {
        r = reflect_bits(init & mask, width);
        for (size_t i = 0; i < length; i++) r = (r >> 8) ^ le_bytes(table + 8 * ((r ^ data[i]) & 0xff), 8);
        if (!out) r = reflect_bits(r, width);
    } else {
        r = (init & mask) << (64 - width);
        for (size_t i = 0; i < length; i++) r = (r << 8) ^ le_bytes(table + 8 * (((r >> 56) ^ data[i]) & 0xff), 8);
        r >>= 64 - width;
        if (out) r = reflect_bits(r, width);
    }
    return (r ^ xor_out) & mask;
}

void test_lower_crc_tables(void) {
    static const struct {
        const char *args;
        uint64_t    check;
    } models[] = {
        { "32, 0x04c11db7, 0xffffffff, true, true, 0xffffffff", 0xcbf43926u },          /* CRC-32 */
        { "32, 0x04c11db7, 0xffffffff, false, false, 0xffffffff", 0xfc891918u },        /* CRC-32/BZIP2 */
        { "16, 0x1021, 0xffff, false, false, 0", 0x29b1u },                             /* CRC-16/IBM-3740 */
        { "16, 0x8005, 0, true, true, 0", 0xbb3du },                                    /* CRC-16/ARC */
        { "8, 0x07, 0, false, false, 0", 0xf4u },                                       /* CRC-8/SMBUS */
        { "5, 0x05, 0x1f, true, true, 0x1f", 0x19u },                                   /* CRC-5/USB */
        { "64, 0x42f0e1eba9ea3693, 0xffffffffffffffff, true, true, 0xffffffffffffffff",
          0x995dc9bbdf1939faull },                                                       /* CRC-64/XZ */
        { "12, 0x80f, 0, false, true, 0", 0xdafu },                                     /* CRC-12/UMTS */
    };
    for (size_t k = 0; k < sizeof models / sizeof models[0]; k++) {
        char text[512];
        size_t n = 0;
        const char *parts[] = { "unit u limit 64 = { data: bytes[9]; let c = crc(data, ", models[k].args, "); };\n" };
        for (size_t p = 0; p < 3; p++) {
            for (size_t i = 0; parts[p][i] != '\0'; i++) text[n++] = parts[p][i];
        }
        lsc_program program;
        lsc_compiled compiled;
        lsc_error error;
        TEST_REQUIRE(lowered_sized((const uint8_t *)text, n, "crcs", BLOCK_SIZE / 4, &program, &compiled, &error));
        const uint8_t *b = compiled.bytes;
        const uint8_t *tables = b + le_bytes(b + 32 + 16 * 8 + 4, 4);
        TEST_REQUIRE_EQ(le_bytes(b + 32 + 16 * 8 + 12, 4), 9u);
        static const uint8_t input[] = "123456789";
        TEST_ASSERT_EQ(table_crc(tables, input, 9), models[k].check);

        /* lsc_run's value, bit by bit, over other bytes too. */
        static const uint8_t other[] = "\x00\xff\x80\x01lightsft";
        recorder r;
        lsc_fault fault;
        TEST_REQUIRE_EQ(run_sized(&program, decl_named(&program, "u"), NULL, 0, other, 9, BLOCK_SIZE / 4, &r, &fault,
                                  NULL),
                        LSC_EV_DONE);
        const uint8_t *value = r.events[0].value;
        TEST_ASSERT_EQ(le_bytes(value + 16, 8), table_crc(tables, other, 9));
    }
}

/* The changed sources of test_changed_sources, those that check and bound:
 * lsc_lower compiles each, or refuses it with an error of the file's, never
 * one of lsc's own ("lsc: ..."), and lists back what it wrote. */
void test_lower_changed_sources(void) {
    static const uint8_t bytes[] = "{}()[]<>;:,.=|?*+-^\"'\\#\n\r\t 0x9az_";
    static uint8_t changed[1 << 20];
    uint8_t *lib;
    size_t lib_length;
    TEST_REQUIRE(read_format("formats/lib/utf8.lss", &lib, &lib_length));
    rng_state = 0x2545f4914f6cdd1du;
    uint32_t lowered = 0;
    for (size_t f = 0; f + 1 < FORMAT_COUNT; f++) {
        uint8_t *text;
        size_t length;
        TEST_REQUIRE(read_format(formats[f], &text, &length));
        TEST_REQUIRE(length + 1 < sizeof changed);
        for (int round = 0; round < CHANGE_ROUNDS; round++) {
            lc_bytes_copy(changed, text, length);
            size_t n = length;
            for (int edits = 1 + (int)(next_random() % 3); edits > 0; edits--) {
                size_t at = n == 0 ? 0 : next_random() % n;
                uint8_t b = (next_random() & 7) == 0 ? (uint8_t)next_random()
                                                     : bytes[next_random() % (sizeof bytes - 1)];
                uint64_t how = next_random() % 3;
                if (how == 0 && n > 0) {
                    changed[at] = b;
                } else if (how == 1 && n > 0) {
                    lc_bytes_move(changed + at, changed + at + 1, n - at - 1);
                    n--;
                } else if (how == 2) {
                    lc_bytes_move(changed + at + 1, changed + at, n - at);
                    changed[at] = b;
                    n++;
                }
            }
            lsc_error error;
            lsc_program program;
            size_t used;
            if (check_sized(changed, n, lib, lib_length, name_of(formats[f]), BLOCK_SIZE / 2, &program, &error,
                            &used) != CHECKED) {
                continue;
            }
            lsc_memory memory = { block, BLOCK_SIZE / 2, used };
            if (!lsc_bound(&program, &memory, &error)) continue;
            lsc_compiled compiled;
            if (lsc_lower(&program, &memory, &compiled, &error)) {
                size_t printed = 0;
                lsc_sink sink = { count_bytes, &printed };
                TEST_ASSERT(lsc_list_code(&compiled, &sink));
                lowered++;
            } else {
                TEST_ASSERT_NOT_NULL(error.message);
                TEST_ASSERT(!starts_with(error.message, "lsc:") && !starts_with(error.message, "out of memory"));
                if (starts_with(error.message, "lsc:")) _test_print_text(error.message);
            }
        }
        lc_heap_free(text);
    }
    TEST_ASSERT(lowered > 0);
    lc_heap_free(lib);
}

int main(int argc, char **argv, char **envp) {
    (void)envp;
    test_init(argc, argv);
    lc_arena arena = lc_arena_create(BLOCK_SIZE);
    if (arena.base == NULL) {
        _test_print_text("test_lsc: can't map its memory\n");
        return 1;
    }
    block = arena.base;
    if (!guard_init()) {
        _test_print_text("test_lsc: can't map its guard page\n");
        return 1;
    }

    TEST_RUN(test_guard_page_faults);
    TEST_RUN(test_allocate_aligned_and_zeroed);
    TEST_RUN(test_allocate_until_full);
    TEST_RUN_TIMEOUT(test_every_memory_size, 120000);
    TEST_RUN_TIMEOUT(test_check_every_memory_size, 120000);
    TEST_RUN_TIMEOUT(test_bound_every_memory_size, 120000);
    TEST_RUN(test_lex_punctuation);
    TEST_RUN(test_lex_adjacent);
    TEST_RUN(test_lex_numbers);
    TEST_RUN(test_lex_strings);
    TEST_RUN(test_lex_class);
    TEST_RUN(test_keywords);
    TEST_RUN_TIMEOUT(test_nesting, 120000);
    TEST_RUN(test_formats_parse);
    TEST_RUN_TIMEOUT(test_changed_sources, 120000);
    TEST_RUN(test_empty_sources);
    TEST_RUN(test_error_position);
    TEST_RUN(test_source_too_big);
    TEST_RUN(test_http1_types);
    TEST_RUN(test_dispatch_factors);
    TEST_RUN(test_dispatch_shares_nodes);
    TEST_RUN(test_dispatch_follow);
    TEST_RUN(test_run_http1_values);
    TEST_RUN_TIMEOUT(test_run_every_memory_size, 120000);
    TEST_RUN(test_bound_http1);
    TEST_RUN(test_run_counts);
    TEST_RUN(test_run_arguments);
    TEST_RUN(test_lower_http1);
    TEST_RUN_TIMEOUT(test_lower_every_memory_size, 120000);
    TEST_RUN(test_lower_crc_tables);
    TEST_RUN_TIMEOUT(test_lower_changed_sources, 120000);
    return test_main();
}
