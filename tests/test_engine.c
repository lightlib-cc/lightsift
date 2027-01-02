/*
 * test_engine.c — the engine, src/engine.c, against lsc's reference
 * interpreter (ROADMAP 3.1; docs/testing.md, The oracle).
 *
 * Every unit of the seven formats of formats/ and of the corpus's own,
 * tests/corpus/constructs.lss, parses every input of its format's corpus
 * with ls_parse, on what lsc compiles, and with lsc's interpreter, on the
 * source: a unit with parameters the inputs of its own directory, with the
 * parameters of their .args. Both must give the same verdict, the same
 * error (reason, offset, unit, rule and check) and the same value, walked
 * field by field in its C layout. So must every cut of those inputs, and
 * inputs changed a few bytes at a time. Each input ends where a page no
 * access may touch starts, and so does the engine's memory, which is what
 * ls_unit_needs says, so a read past the input or a write past the memory
 * faults; in hosted mode AddressSanitizer watches too.
 *
 * lsc's own test formats, of tests/lsc/, which have no corpus, parse
 * inputs made at random from their bytes, compared the same way.
 *
 * Compiled formats changed byte by byte that the verifier still accepts
 * parse the corpus too: no fault, an outcome by the API's rules, and an
 * end within the test's timeout.
 *
 * It runs on lightc's tests/test.h, or, built with ENGINE_HOSTED, on the C
 * library, where a few lines stand in for test.h. Either runs from the
 * tree's root, as ninja runs it, to read the sources and the corpus.
 */

#include "lsc.h"
#include "lsf.h"
#include <lightsift/lightsift.h>

#ifdef ENGINE_HOSTED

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
/* A test that runs past its time is killed by SIGALRM, and fails the suite. */
#define TEST_RUN_TIMEOUT(fn, ms) (alarm((ms) / 1000 + 1), TEST_RUN(fn), alarm(0))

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
    void *p = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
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
 * and doesn't start with a dot, in no particular order. */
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

/* lsc's memory: the program's, and a run's values; and the library the
 * formats import. */
#define BLOCK_SIZE ((size_t)64 << 20)
#define RUN_SIZE   ((size_t)1 << 30)
static uint8_t *block, *run_block;
static uint8_t *lib;
static size_t lib_length;

/* Where an input ends, the engine's memory, and the verifier's: each at a
 * guard page. */
#define INPUT_ROOM  ((size_t)8 << 20)
#define MEMORY_ROOM ((size_t)1 << 30)
#define FORMAT_ROOM ((size_t)1 << 20)
static uint8_t *input_end, *memory_end, *work_end;

/* The text the two interpreters' values are written as, to compare. */
#define TEXT_ROOM ((size_t)512 << 20)
static uint8_t *text_a;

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

static bool same_bytes(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        if (a[i] != b[i]) return false;
    }
    return true;
}

static void print_number(uint64_t n) {
    char text[24];
    int i = (int)sizeof text - 1;
    text[i] = '\0';
    do text[--i] = (char)('0' + n % 10); while ((n /= 10) != 0 && i > 0);
    say(text + i);
}

static uint64_t le(const uint8_t *p, int n) {
    uint64_t v = 0;
    for (int i = n - 1; i >= 0; i--) v = v << 8 | p[i];
    return v;
}

static uint32_t section(const uint8_t *b, uint32_t s) { return (uint32_t)le(b + 32 + 16 * (s - 1) + 4, 4); }
static uint32_t count(const uint8_t *b, uint32_t s)   { return (uint32_t)le(b + 32 + 16 * (s - 1) + 12, 4); }

/* A compiled format: its bytes, as lsc wrote them, and as loaded. */
typedef struct {
    uint8_t   bytes[FORMAT_ROOM];
    uint32_t  size;
    uint64_t  layout_id;
    ls_format format;
} compiled;

static compiled one, bad, stripped;     /* stripped: `one` without its names */

/* The program lowered last, in the block's first half, its source in
 * `source_copy`. */
static lsc_program program;
static uint8_t source_copy[1 << 20];
static size_t source_length;

/* Checks, bounds and lowers `length` bytes of source as lsc does, its
 * import formats/lib/utf8.lss, into *out; false if lsc refuses it. */
static bool lower(const uint8_t *text, size_t length, compiled *out) {
    lsc_memory memory;
    lsc_error error;
    lsc_compiled c;
    static lsc_source source;
    if (length > sizeof source_copy) return false;
    copy(source_copy, text, length);
    source_length = length;
    lsc_memory_init(&memory, block, BLOCK_SIZE);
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
    return true;
}

/* Loads a compiled format, with the verifier's memory at its guard page. */
static lc_result load(compiled *c) {
    size_t work = LS_FORMAT_WORK(c->size);
    return ls_format_load(&c->format, c->bytes, c->size, c->layout_id, work_end - work, work);
}

/* `one` as lsc --strip-names writes it, into `stripped`, loaded. */
static bool strip(void) {
    lsc_memory memory;
    lsc_compiled c = { one.bytes, one.size, one.layout_id };
    lsc_memory_init(&memory, run_block, RUN_SIZE);
    if (!lsc_strip_names(&c, &memory) || c.size > FORMAT_ROOM) return false;
    copy(stripped.bytes, c.bytes, c.size);
    stripped.size = c.size;
    stripped.layout_id = c.layout_id;
    return !lc_is_err(load(&stripped));
}

/* Lowers and loads the format at `path`; for `one`, `stripped` too. */
static bool lower_file(const char *path, compiled *out) {
    uint8_t *text;
    size_t length;
    if (!read_file(path, &text, &length)) return false;
    bool ok = lower(text, length, out);
    free_file(text);
    return ok && !lc_is_err(load(out)) && (out != &one || strip());
}

/* The line of the source a place is on, as lsc counts them. */
static uint32_t line_of(lsc_pos pos) {
    const uint8_t *text = pos.file == 0 ? source_copy : lib;
    size_t length = pos.file == 0 ? source_length : lib_length;
    uint32_t line = 1;
    for (size_t i = 0; i < pos.offset && i < length; i++) line += text[i] == '\n';
    return line;
}

/* A declaration's number among the program's of its kind, as lsc_lower
 * numbers units and rules. */
static uint32_t number_of(const lsc_decl *d) {
    uint32_t n = 0;
    for (uint32_t i = 0; d != NULL && i < program.decl_count; i++) {
        if (program.decls[i] == d) return n;
        n += program.decls[i]->kind == d->kind;
    }
    return LS_NONE;
}

/* --- One input through both ------------------------------------------------- */

/* The text a value is written as: into text_a, or compared with it. */
typedef struct {
    uint8_t *text;
    size_t   length;
    bool     compare, differs, full;
} writing;

static void write_text(void *context, const uint8_t *bytes, size_t length) {
    writing *w = context;
    if (w->length + length > TEXT_ROOM) {
        w->full = true;
        return;
    }
    if (w->compare) w->differs = w->differs || !same_bytes(w->text + w->length, bytes, length);
    else copy(w->text + w->length, bytes, length);
    w->length += length;
}

static void keep_value(void *context, const lsc_event *event) {
    if (event->kind == LSC_EV_VALUE) *(const void **)context = event->value;
}

/* The unit being tested, its arguments for both, and what was counted. */
static const lsc_decl *unit;
static uint32_t unit_number;
static lsc_arg lsc_args[16];
static ls_arg ls_args[16];
static uint32_t arg_count;
static uint64_t parses, values, errors, checks, disagreements, cut_runs, changed_runs;

/* What the two gave, for the message. */
static uint32_t said_reason, said_offset, got_reason, got_offset;

static bool disagree(const char *why, const uint8_t *input, size_t length) {
    disagreements++;
    if (disagreements > 20) return false;
    say("  disagree: ");
    say(why);
    say(", unit ");
    for (uint32_t i = 0; i < unit->name.length; i++) {
        char c[2] = { (char)unit->name.data[i], 0 };
        say(c);
    }
    say(", length ");
    print_number(length);
    say(", lsc ");
    print_number(said_reason);
    say(" at ");
    print_number(said_offset);
    say(", ls_parse ");
    print_number(got_reason);
    say(" at ");
    print_number(got_offset);
    say(", first bytes:");
    for (size_t i = 0; i < length && i < 16; i++) {
        say(" ");
        print_number(input[i]);
    }
    say("\n");
    return false;
}

static bool same_error(const lsc_fault *f, const ls_error *e, int32_t error_code, const uint8_t *input,
                       size_t length);

/* Parses `length` bytes with both and compares what they give. */
static bool both(const uint8_t *bytes, size_t length) {
    if (length > INPUT_ROOM) return true;
    uint8_t *input = input_end - length;
    copy(input, bytes, length);

    lsc_memory memory;
    lsc_fault fault;
    const void *value = NULL;
    lsc_events events = { keep_value, &value };
    lsc_memory_init(&memory, run_block, RUN_SIZE);
    uint8_t ran = lsc_run(&program, unit, lsc_args, arg_count, input, length, true, &memory, &events, &fault, NULL);

    ls_needs needs;
    ls_error error;
    if (lc_is_err(ls_unit_needs(&one.format, unit_number, &needs))) return disagree("no needs", input, length);
    size_t size = needs.memory < MEMORY_ROOM ? needs.memory : MEMORY_ROOM;
    lc_result_ptr r = ls_parse(&one.format, unit_number, ls_args, arg_count, input, length, memory_end - size, size,
                               &error);
    parses++;
    said_reason = ran == LSC_EV_ERROR ? fault.reason : 0;
    said_offset = (uint32_t)fault.offset;
    got_reason = r.error != 0 ? error.reason : 0;
    got_offset = (uint32_t)error.offset;
    if (ran == 0) return disagree(fault.internal, input, length);
    if ((ran == LSC_EV_DONE) != (r.error == 0)) return disagree(r.error == 0 ? "only lsc fails" : "only ls_parse fails",
                                                                input, length);
    if (ran == LSC_EV_DONE) {
        values++;
        if ((value == NULL) != (r.value == NULL)) return disagree("a value and none", input, length);
        lsc_event event = { .kind = LSC_EV_VALUE, .unit = unit, .value = value, .serial = 1 };
        writing a = { .text = text_a }, b = { .text = text_a, .compare = true };
        lsc_sink sink = { write_text, &a };
        lsc_dump_event(&event, input, length, &sink);
        event.value = r.value;
        sink.context = &b;
        lsc_dump_event(&event, input, length, &sink);
        if (a.full || b.full) return disagree("a value too large to compare", input, length);
        if (b.differs || a.length != b.length) return disagree("values", input, length);
        return true;
    }
    errors++;
    return same_error(&fault, &error, r.error, input, length);
}

static bool same_description(const lsc_fault *f, const ls_error *e, const uint8_t *input, size_t length);

/* Whether the engine's error is lsc's: code, reason, offset, unit, rule,
 * and for CHECK the check, its number and its CHECK record; and whether
 * ls_error_describe says so, with the names and without. */
static bool same_numbers(const lsc_fault *f, const ls_error *e, int32_t error_code, const uint8_t *input,
                         size_t length);

static bool same_error(const lsc_fault *f, const ls_error *e, int32_t error_code, const uint8_t *input,
                       size_t length) {
    return same_numbers(f, e, error_code, input, length) && same_description(f, e, input, length);
}

static bool same_numbers(const lsc_fault *f, const ls_error *e, int32_t error_code, const uint8_t *input,
                         size_t length) {
    lsc_fault fault = *f;
    ls_error error = *e;
    lc_result_ptr r = { .error = error_code };
    bool msgsize = fault.reason == LSC_REASON_LIMIT || fault.reason == LSC_REASON_COUNT;
    int32_t code = fault.reason == LSC_REASON_MEMORY ? LC_ERR_NOMEM : msgsize ? LC_ERR_MSGSIZE : LC_ERR_BADMSG;
    if (r.error != code || error.error != code) return disagree("error codes", input, length);
    if (error.reason != fault.reason) return disagree("reasons", input, length);
    if (error.offset != fault.offset) return disagree("offsets", input, length);
    if (error.offset > length) return disagree("an offset past the input", input, length);
    if (error.unit != number_of(fault.unit)) return disagree("units", input, length);
    if (error.rule != number_of(fault.rule)) return disagree("rules", input, length);
    if (fault.reason != LSC_REASON_CHECK) {
        if (error.check != LS_NONE) return disagree("a check for no CHECK", input, length);
        return true;
    }
    /* The check: a named one's number, and the CHECK record of every one. */
    const uint8_t *b = one.bytes;
    bool none = fault.check.length == 0 && !fault.unnamed;
    if (none) {
        if (error._reserved != 0 || error.check != LS_NONE) disagree("a check for none", input, length);
        return true;
    }
    checks++;
    if (error._reserved == 0 || error._reserved > count(b, LSF_CHECK)) return disagree("no check", input, length);
    const uint8_t *k = b + section(b, LSF_CHECK) + (error._reserved - 1) * LSF_CHECK_SIZE;
    uint32_t id = (uint32_t)le(k + 2, 2);
    if (error.check != (id == LSF_NONE16 ? LS_NONE : id)) return disagree("check numbers", input, length);
    if (fault.unnamed) {
        if (k[0] != LSF_C_UNNAMED || le(k + 8, 4) != line_of(fault.pos)) disagree("unnamed checks", input, length);
        return true;
    }
    uint32_t name = (uint32_t)le(k + 4, 4);
    const uint8_t *n = b + section(b, LSF_NAME) + name;
    if (name == LSF_NONE32 || n[0] != fault.check.length || !same_bytes(n + 1, fault.check.data, n[0])) {
        disagree("check names", input, length);
    }
    return true;
}

/* --- Descriptions (ROADMAP 3.3) --------------------------------------------- */

/* A line of text, cut at its room. */
typedef struct {
    char   text[1024];
    size_t length;
} line;

static void add_bytes(line *l, const void *bytes, size_t n) {
    for (size_t i = 0; i < n && l->length + 1 < sizeof l->text; i++) l->text[l->length++] = ((const char *)bytes)[i];
    l->text[l->length] = '\0';
}

static void add_text(line *l, const char *text) { add_bytes(l, text, length_of(text)); }

static void add_number(line *l, uint64_t n) {
    char text[24];
    int i = (int)sizeof text;
    do text[--i] = (char)('0' + n % 10); while ((n /= 10) != 0 && i > 0);
    add_bytes(l, text + i, sizeof text - (size_t)i);
}

/* Whether the name at `at` in `b`'s NAME section is `name`. */
static bool name_is(const uint8_t *b, uint32_t at, lsc_bytes name) {
    if (at == LSF_NONE32) return false;
    const uint8_t *n = b + section(b, LSF_NAME) + at;
    return n[0] == name.length && same_bytes(n + 1, name.data, name.length);
}

/* The number the named format, `one`, gives what's called `name`: the
 * UNIT record's index, a rule's FUNC's number, a named CHECK's number. */
static uint64_t number_named(uint32_t s, lsc_bytes name) {
    const uint8_t *b = one.bytes;
    for (uint32_t i = 0; i < count(b, s); i++) {
        if (s == LSF_UNIT && name_is(b, (uint32_t)le(b + section(b, s) + i * LSF_UNIT_SIZE + 12, 4), name)) return i;
        const uint8_t *g = b + section(b, s) + i * LSF_FUNC_SIZE;
        if (s == LSF_FUNC && g[18] == LSF_FN_RULE && name_is(b, (uint32_t)le(g + 8, 4), name)) return le(g + 16, 2);
        const uint8_t *k = b + section(b, s) + i * LSF_CHECK_SIZE;
        if (s == LSF_CHECK && k[0] == LSF_C_CHECK && name_is(b, (uint32_t)le(k + 4, 4), name)) return le(k + 2, 2);
    }
    return LS_NONE;
}

/* ", what " and the name, or the number the named format gives it. */
static void add_named(line *l, const char *what, lsc_bytes name, bool names, uint32_t s) {
    add_text(l, what);
    if (names) {
        add_bytes(l, name.data, name.length);
    } else {
        add_text(l, "#");
        add_number(l, number_named(s, name));
    }
}

/* What ls_error_describe must write for the error lsc's interpreter found:
 * its unit, rule and check by name, or without the names, by the numbers
 * the named format gives those names; a let and a check with no name by
 * the line they're written on. */
static void expected(line *l, const lsc_fault *f, bool names) {
    add_text(l, lsc_reason_name(f->reason));
    add_text(l, " at offset ");
    add_number(l, f->offset);
    if (f->unit != NULL) add_named(l, ", unit ", f->unit->name, names, LSF_UNIT);
    if (f->rule != NULL) add_named(l, ", rule ", f->rule->name, names, LSF_FUNC);
    if (f->reason != LSC_REASON_CHECK) return;
    if (f->unnamed) {
        add_text(l, ", check at line ");
        add_number(l, line_of(f->pos));
    } else if (f->check.length > 0 && f->let && !names) {
        add_text(l, ", let at line ");
        add_number(l, line_of(f->check_pos));
    } else if (f->check.length > 0) {
        add_named(l, f->let ? ", let " : ", check ", f->check, names, LSF_CHECK);
    }
}

static uint64_t described;

/* The engine's error, described with `one`'s names and with `stripped`'s
 * numbers, is what lsc's interpreter blames. */
static bool same_description(const lsc_fault *f, const ls_error *e, const uint8_t *input, size_t length) {
    for (int names = 1; names >= 0; names--) {
        line want = { 0 };
        char got[sizeof want.text];
        expected(&want, f, names);
        lc_format out = lc_format_start(got, sizeof got);
        ls_error_describe(names ? &one.format : &stripped.format, e, &out);
        lc_format_finish(&out);
        if (lc_format_has_overflow(&out) || lc_format_length(&out) != want.length ||
            !same_bytes((const uint8_t *)got, (const uint8_t *)want.text, want.length)) {
            if (disagreements < 20) {
                say("  described: ");
                say(got);
                say("\n  expected:  ");
                say(want.text);
                say("\n");
            }
            return disagree(names ? "descriptions" : "descriptions without the names", input, length);
        }
        described++;
    }
    return true;
}

/* Every cut shorter than the input: all of them up to 8 KiB; past that
 * the first and last 512 and 128 between; none past 256 KiB, whose run
 * through lsc's interpreter takes seconds under the sanitizers. Cuts and
 * changes are of the inputs of the unit's own directory, which test what
 * it parses. */
static void cuts(const uint8_t *input, size_t length) {
    size_t edge = length <= 8192 ? length : 512, step = length <= 8192 ? 1 : (length - 2 * edge) / 128;
    for (size_t n = 0; n < length && length <= 262144; n += n < edge || n + edge >= length ? 1 : step) {
        both(input, n);
        cut_runs++;
    }
}

/* The input changed a few bytes at a time: a byte made another, one more
 * or less, or one cut out or put in. */
#ifndef INPUT_ROUNDS
#define INPUT_ROUNDS 16
#endif

static uint8_t changed[INPUT_ROOM];

static void changes(const uint8_t *input, size_t length, bool (*run)(const uint8_t *, size_t)) {
    if (length > 65536) return;
    for (int round = 0; round < INPUT_ROUNDS; round++) {
        size_t n = length;
        copy(changed, input, length);
        for (int edits = 1 + (int)(next_random() % 3); edits > 0; edits--) {
            size_t at = n == 0 ? 0 : next_random() % n;
            switch (next_random() % 5) {
            case 0:  if (n > 0) changed[at] = (uint8_t)next_random(); break;
            case 1:  if (n > 0) changed[at]++; break;
            case 2:  if (n > 0) changed[at]--; break;
            case 3:
                if (n > 0) {
                    copy(changed + at, changed + at + 1, n - at - 1);
                    n--;
                }
                break;
            default:
                copy(changed + at + 1, changed + at, n - at);
                changed[at] = (uint8_t)next_random();
                n++;
                break;
            }
        }
        run(changed, n);
        changed_runs++;
    }
}

/* --- The corpus ---------------------------------------------------------------- */

static const char *const sources[] = { "tests/corpus/constructs.lss", "formats/email.lss", "formats/http1.lss",
                                       "formats/json.lss", "formats/msgpack.lss", "formats/pcap.lss",
                                       "formats/tar.lss", "formats/tls13.lss" };
static const char *const dirs[] = { "tests/corpus/constructs", "tests/corpus/email", "tests/corpus/http1",
                                    "tests/corpus/json", "tests/corpus/msgpack", "tests/corpus/pcap",
                                    "tests/corpus/tar", "tests/corpus/tls13" };
#define SOURCE_COUNT (sizeof sources / sizeof sources[0])

static uint32_t units_tested, inputs_tested;
static bool deep, own;   /* cuts and changes too, of the inputs of the unit's own directory */
static bool streaming;   /* each input through the splitting suite instead, protocols too */
static void splits(const uint8_t *input, size_t length);

static void each_input(const char *path) {
    uint8_t *input;
    size_t length;
    if (!read_file(path, &input, &length)) return;
    inputs_tested++;
    if (streaming) {
        splits(input, length);
    } else {
        both(input, length);
        if (deep && own) {
            cuts(input, length);
            changes(input, length, both);
        }
    }
    free_file(input);
}

static void each_dir(const char *path) {
    const char *name = path;
    for (const char *p = path; *p != '\0'; p++) {
        if (*p == '/') name = p + 1;
    }
    own = length_of(name) == unit->name.length && same_bytes((const uint8_t *)name, unit->name.data, unit->name.length);
    each_entry(path, ".in", each_input);
}

/* An argument as lsc's main reads one, for parameter p. */
static bool parse_arg(const char *text, size_t length, const lsc_param *p, uint32_t i) {
    static uint8_t bytes[16][512];
    uint64_t v = 0;
    size_t k = 0;
    bool negative = p->type == LSC_TYPE_I64 && length > 0 && text[0] == '-';
    lsc_args[i] = (lsc_arg){ .type = p->type };
    ls_args[i] = (ls_arg){ 0 };
    if (p->type == LSC_TYPE_SPAN) {
        for (size_t j = 0; j < length && k < sizeof bytes[i]; j++) {
            char c = text[j];
            if (c == '\\' && j + 1 < length) {
                c = text[++j];
                c = c == 'n' ? '\n' : c == 'r' ? '\r' : c == 't' ? '\t' : c;
            }
            bytes[i][k++] = (uint8_t)c;
        }
        lsc_args[i].bytes = (lsc_bytes){ bytes[i], (uint32_t)k };
        ls_args[i].kind = LS_ARG_BYTES;
        ls_args[i].bytes = (ls_bytes){ bytes[i], k };
        return true;
    }
    if (p->type == LSC_TYPE_BOOL) {
        v = length == 4 && same_bytes((const uint8_t *)text, (const uint8_t *)"true", 4);
        ls_args[i].kind = LS_ARG_BOOL;
        ls_args[i].boolean = v != 0;
    } else {
        for (size_t j = negative; j < length; j++) v = v * 10 + (uint64_t)(text[j] - '0');
        if (negative) v = (uint64_t)0 - v;
        ls_args[i].kind = p->type == LSC_TYPE_U64 ? LS_ARG_U64 : LS_ARG_I64;
        ls_args[i].u64 = v;
    }
    lsc_args[i].value = v;
    return true;
}

/* An input with a .args beside it: its parameters, NAME=VALUE a line. */
static void each_args_input(const char *path) {
    uint8_t *text;
    size_t length, n = length_of(path);
    char in[512];
    if (n + 1 > sizeof in || !read_file(path, &text, &length)) return;
    arg_count = 0;
    for (const lsc_param *p = unit->params; p != NULL && arg_count < 16; p = p->next, arg_count++) {
        bool found = false;
        for (size_t at = 0; at < length && !found;) {
            size_t end = at;
            while (end < length && text[end] != '\n') end++;
            if (end - at > p->name.length && text[at + p->name.length] == '=' &&
                same_bytes(text + at, p->name.data, p->name.length)) {
                found = parse_arg((const char *)text + at + p->name.length + 1, end - at - p->name.length - 1, p,
                                  arg_count);
            }
            at = end + 1;
        }
        if (!found) {
            free_file(text);
            return;
        }
    }
    free_file(text);
    copy((uint8_t *)in, (const uint8_t *)path, n - 5);
    copy((uint8_t *)in + n - 5, (const uint8_t *)".in", 4);
    own = true;
    each_input(in);
}

/* Each unit of the program over each input of `dir`. */
static void corpus(const char *dir) {
    for (uint32_t i = 0; i < program.decl_count; i++) {
        unit = program.decls[i];
        if (unit->kind != LSC_D_UNIT && !(streaming && unit->kind == LSC_D_PROTOCOL)) continue;
        unit_number = number_of(unit);
        units_tested++;
        arg_count = 0;
        if (unit->params == NULL) {
            each_entry(dir, "", each_dir);
            continue;
        }
        char path[512];
        size_t n = length_of(dir);
        if (n + unit->name.length + 2 > sizeof path) continue;
        copy((uint8_t *)path, (const uint8_t *)dir, n);
        path[n] = '/';
        copy((uint8_t *)path + n + 1, unit->name.data, unit->name.length);
        path[n + 1 + unit->name.length] = '\0';
        each_entry(path, ".args", each_args_input);
    }
}

static void report(void) {
    say("  units ");
    print_number(units_tested);
    say(", inputs ");
    print_number(inputs_tested);
    say(", parses ");
    print_number(parses);
    say(" (cuts ");
    print_number(cut_runs);
    say(", changed ");
    print_number(changed_runs);
    say("), values compared ");
    print_number(values);
    say(", errors compared ");
    print_number(errors);
    say(" (checks ");
    print_number(checks);
    say("), described with and without names ");
    print_number(described);
    say(", disagreements ");
    print_number(disagreements);
    say("\n");
}

static void run_corpus(bool cut_and_change) {
    units_tested = inputs_tested = 0;
    parses = values = errors = checks = disagreements = cut_runs = changed_runs = described = 0;
    deep = cut_and_change;
    rng_state = 0x9e3779b97f4a7c15u;
    for (size_t f = 0; f < SOURCE_COUNT; f++) {
        if (!lower_file(sources[f], &one)) {
            say(sources[f]);
            say(": lsc or the verifier refuses it\n");
            TEST_ASSERT(false);
            continue;
        }
        corpus(dirs[f]);
        if (cut_and_change) {
            say("  ");
            say(sources[f]);
            say(": parses so far ");
            print_number(parses);
            say("\n");
        }
    }
    report();
}

/* Every input of the corpus, through every unit of its format. */
void test_corpus(void) {
    run_corpus(false);
    TEST_ASSERT_EQ(disagreements, 0u);
    TEST_ASSERT(units_tested >= 38 && inputs_tested >= 429 && values > 0 && errors > 0 && described == 2 * errors);
}

/* And every cut of each, and changes to each. */
void test_cuts_and_changes(void) {
    run_corpus(true);
    TEST_ASSERT_EQ(disagreements, 0u);
    TEST_ASSERT(cut_runs > 10000 && changed_runs > 1000 && described == 2 * errors);
}

/* --- Streams ------------------------------------------------------------------ */

/* The splitting suite (docs/testing.md, Splitting; ROADMAP 3.2). Every unit,
 * read alone with ls_start, and every protocol, over each input of the
 * corpus that corpus() gives it, is fed whole; split in two at each place
 * (every one up to SPLIT_EVERY bytes, past that the first and last 64 and
 * 32 between, past 8 KiB the first and last 4 and 8 between, and past 64
 * KiB none, whose values take seconds to write out); one byte at a time;
 * and in pieces of random sizes. Each must
 * give the events lsc's interpreter gives for the whole input: the same
 * values, releases and signals, and the same bytes passed on, in the same
 * order, with runs of LS_DATA merged; and the same verdict and error. The
 * inputs of its own directory up to 8 KiB are also changed a few bytes at a
 * time and fed in random pieces. Each piece is fed from a block that ends at a
 * guard page, and the window and the memory end at one too. */

#ifndef SPLIT_EVERY
#define SPLIT_EVERY 1024
#endif
#ifndef SPLIT_ROUNDS
#define SPLIT_ROUNDS 4
#endif
#define WINDOW_ROOM ((size_t)16 << 20)
static uint8_t *window_end, *feed_end;   /* the window; the pieces fed, each copied to its end */
static ls_state stream;
static uint64_t streams, split_points, stream_events, stream_values, stream_errors, small_streams, small_limits;

/* How a run cuts its input into pieces. */
enum { WHOLE, SPLIT, BYTES, RANDOM };

/* Where the piece that starts at `fed` ends. */
static size_t piece_end(uint32_t how, size_t at, size_t fed, size_t length) {
    size_t end = how == WHOLE ? length : how == SPLIT ? (fed < at ? at : length)
               : how == BYTES ? fed + 1 : fed + 1 + (size_t)(next_random() % (next_random() % 4 == 0 ? 4096 : 16));
    return end < length ? end : length;
}

/* An event as text, the same for both: a value as lsc_dump_event writes it,
 * a release the same after an R, a signal by name, and each run of DATA as
 * its bytes; kind 0 ends a run. */
typedef struct {
    writing w;
    bool    in_data;
    const uint8_t *input;
} events_text;

static void event_text(events_text *t, uint32_t kind, const lsc_decl *u, const void *value, lsc_bytes signal,
                       const uint8_t *data, size_t length) {
    lsc_sink sink = { write_text, &t->w };
    if (kind == LS_DATA) {
        if (!t->in_data) write_text(&t->w, (const uint8_t *)"data:", 5);
        t->in_data = true;
        write_text(&t->w, data, length);
        stream_events++;
        return;
    }
    if (t->in_data) write_text(&t->w, (const uint8_t *)"\n", 1);
    t->in_data = false;
    if (kind == 0) return;
    stream_events++;
    if (kind == LS_RELEASE) write_text(&t->w, (const uint8_t *)"R", 1);
    if (kind == LS_VALUE || kind == LS_RELEASE) {
        lsc_event e = { .kind = LSC_EV_VALUE, .unit = u, .value = value };
        lsc_dump_event(&e, NULL, 0, &sink);
        stream_values += kind == LS_VALUE;
    } else {
        write_text(&t->w, (const uint8_t *)"signal ", 7);
        write_text(&t->w, signal.data, signal.length);
        write_text(&t->w, (const uint8_t *)"\n", 1);
    }
}

static void reference_event(void *context, const lsc_event *e) {
    events_text *t = context;
    uint32_t kind = e->kind == LSC_EV_VALUE ? LS_VALUE : e->kind == LSC_EV_RELEASE ? LS_RELEASE
                  : e->kind == LSC_EV_SIGNAL ? LS_SIGNAL : e->kind == LSC_EV_DATA ? LS_DATA : 0;
    event_text(t, kind, e->unit, e->value, e->signal, kind == LS_DATA ? t->input + e->offset : NULL,
               (size_t)e->length);
}

/* The unit numbered `id`, and the signal. */
static const lsc_decl *unit_decl(uint32_t id) {
    for (uint32_t i = 0; i < program.decl_count; i++) {
        if (program.decls[i]->kind == LSC_D_UNIT && id-- == 0) return program.decls[i];
    }
    return NULL;
}

static lsc_bytes signal_name(uint32_t id) {
    const lsc_name *n = program.signals;
    while (n != NULL && id-- > 0) n = n->next;
    return n != NULL ? n->name : (lsc_bytes){ 0 };
}

/* What lsc's interpreter gave for the whole input. */
static uint8_t ref_ran;
static lsc_fault ref_fault;
static size_t ref_text;

/* Feeds the input to a stream in the pieces `how` cuts, each copied to a
 * block that ends at a guard page, stepping it until it ends; its events
 * must be the reference's. */
static bool split_run(const uint8_t *input, size_t length, uint32_t how, size_t at, size_t window) {
    ls_needs needs;
    bool alone = unit->kind == LSC_D_UNIT;
    lc_result r = alone ? ls_unit_needs(&one.format, unit_number, &needs)
                        : ls_protocol_needs(&one.format, unit_number, &needs);
    if (lc_is_err(r)) return disagree("no needs", input, length);
    size_t size = needs.memory + 16 * 520;          /* and the byte arguments' */
    if (needs.window > WINDOW_ROOM || size > MEMORY_ROOM) return true;
    bool small = window != 0 && window < needs.window;      /* LIMIT is then allowed */
    window = small ? window : needs.window;
    r = ls_start(&stream, &one.format, alone ? unit_number | LS_START_UNIT : unit_number, ls_args, arg_count,
                 memory_end - size, size, window_end - window, window);
    if (lc_is_err(r)) return disagree("ls_start refuses it", input, length);
    streams++;
    small_streams += small;
    events_text t = { .w = { .text = text_a, .compare = true } };
    size_t fed = 0, from = 0, end = 0;
    const uint8_t *piece = NULL;
    bool finished = false;
    for (uint64_t steps = 0;; steps++) {
        if (steps > 64 * (uint64_t)length + 100000) return disagree("steps without end", input, length);
        ls_event e = ls_step(&stream);
        switch (e.kind) {
        case LS_NEED_INPUT:
            /* Waiting means room for a byte, until the input has ended. */
            if (finished) return disagree("waits after the input's end", input, length);
            if (ls_input(&stream).length == 0) return disagree("waits with no room in the window", input, length);
            if (fed == length) {
                ls_finish_input(&stream);
                finished = true;
                continue;
            }
            if (fed == end) {           /* the next piece, in a block of its own */
                from = fed;
                end = piece_end(how, at, fed, length);
                piece = feed_end - (end - from);
                copy((uint8_t *)piece, input + from, end - from);
            }
            {
                size_t n = ls_feed(&stream, piece + (fed - from), end - fed);
                if (n == 0) return disagree("no room for input it waits for", input, length);
                fed += n;
            }
            continue;
        case LS_VALUE:
        case LS_RELEASE:
            event_text(&t, e.kind, unit_decl(e.id), e.value, (lsc_bytes){ 0 }, NULL, 0);
            continue;
        case LS_SIGNAL:
            event_text(&t, e.kind, NULL, NULL, signal_name(e.id), NULL, 0);
            continue;
        case LS_DATA:
            if (e.data.length == 0 || e.data.data < window_end - window || e.data.data + e.data.length > window_end) {
                return disagree("data outside the window", input, length);
            }
            event_text(&t, e.kind, NULL, NULL, (lsc_bytes){ 0 }, e.data.data, e.data.length);
            continue;
        default:
            break;
        }
        event_text(&t, 0, NULL, NULL, (lsc_bytes){ 0 }, NULL, 0);
        ls_error error = ls_last_error(&stream);
        if (small && e.kind == LS_ERROR && error.reason == LS_REASON_LIMIT) {
            small_limits++;     /* what it gave before is the reference's */
            return (!t.w.full && !t.w.differs && t.w.length <= ref_text) || disagree("events before LIMIT", input, length);
        }
        said_reason = ref_ran == LSC_EV_ERROR ? ref_fault.reason : 0;
        said_offset = (uint32_t)ref_fault.offset;
        got_reason = e.kind == LS_ERROR ? error.reason : 0;
        got_offset = (uint32_t)error.offset;
        if (e.kind != LS_DONE && e.kind != LS_ERROR) return disagree("an event that isn't one", input, length);
        if (ls_step(&stream).kind != e.kind) return disagree("a step after the end", input, length);
        if (t.w.full || t.w.differs || t.w.length != ref_text) return disagree("events", input, length);
        if ((e.kind == LS_DONE) != (ref_ran == LSC_EV_DONE)) {
            return disagree(e.kind == LS_DONE ? "only lsc fails" : "only the stream fails", input, length);
        }
        if (e.kind == LS_DONE) return error.error == 0 || disagree("an error when done", input, length);
        stream_errors++;
        return same_error(&ref_fault, &error, error.error, input, length);
    }
}

/* The window the unit or protocol running needs, or 0. */
static size_t needs_window(void) {
    ls_needs needs;
    lc_result r = unit->kind == LSC_D_UNIT ? ls_unit_needs(&one.format, unit_number, &needs)
                                           : ls_protocol_needs(&one.format, unit_number, &needs);
    return lc_is_err(r) ? 0 : needs.window;
}

/* lsc's interpreter over the whole input, the text of its events into text_a. */
static bool reference(const uint8_t *input, size_t length) {
    lsc_memory memory;
    events_text t = { .w = { .text = text_a }, .input = input };
    lsc_events events = { reference_event, &t };
    lsc_memory_init(&memory, run_block, RUN_SIZE);
    uint64_t counted = stream_events, valued = stream_values;
    ref_ran = lsc_run(&program, unit, lsc_args, arg_count, input, length, true, &memory, &events, &ref_fault, NULL);
    event_text(&t, 0, NULL, NULL, (lsc_bytes){ 0 }, NULL, 0);
    stream_events = counted;
    stream_values = valued;
    ref_text = t.w.length;
    if (ref_ran == 0) return disagree(ref_fault.internal, input, length);
    return !t.w.full || disagree("events too long to compare", input, length);
}

/* An input changed, in pieces of random sizes. */
static bool split_changed(const uint8_t *input, size_t length) {
    return reference(input, length) && split_run(input, length, RANDOM, 0, 0);
}

static void splits(const uint8_t *input, size_t length) {
    if (length > INPUT_ROOM || !reference(input, length)) return;
    bool big = length > 8192, huge = length > 65536;
    size_t edge = length <= SPLIT_EVERY ? length : big ? 4 : 64;
    size_t step = length <= SPLIT_EVERY ? 1 : (length - 2 * edge) / (big ? 8 : 32);
    bool ok = split_run(input, length, WHOLE, 0, 0) && split_run(input, length, BYTES, 0, 0);
    for (size_t k = 1; ok && k < length && !huge; k += k < edge || k + edge >= length ? 1 : step) {
        ok = split_run(input, length, SPLIT, k, 0);
        split_points++;
    }
    for (int round = 0; ok && round < (big ? 1 : SPLIT_ROUNDS); round++) ok = split_run(input, length, RANDOM, 0, 0);
    size_t window = needs_window();     /* and in windows smaller than it needs */
    for (size_t w = window / 2; ok && !huge && w > 0; w = w > 64 ? 64 : w > 2 ? 2 : 0) {
        ok = split_run(input, length, RANDOM, 0, w);
    }
    if (ok && deep && own && !big) changes(input, length, split_changed);
}

/* Every unit and protocol of sources[first] to sources[last - 1] over the
 * corpus, in pieces. */
static void split_corpus(size_t first, size_t last, uint64_t seed) {
    units_tested = inputs_tested = 0;
    parses = values = errors = checks = disagreements = cut_runs = changed_runs = described = 0;
    streams = split_points = stream_events = stream_values = stream_errors = small_streams = small_limits = 0;
    streaming = deep = true;
    rng_state = seed;
    say("  random pieces from seed ");
    print_number(seed);
    say("\n");
    for (size_t f = first; f < last; f++) {
        TEST_REQUIRE(lower_file(sources[f], &one));
        corpus(dirs[f]);
        say("  ");
        say(sources[f]);
        say(": streams so far ");
        print_number(streams);
        say("\n");
    }
    streaming = false;
    say("  units and protocols ");
    print_number(units_tested);
    say(", inputs ");
    print_number(inputs_tested);
    say(", streams ");
    print_number(streams);
    say(" (split points ");
    print_number(split_points);
    say(", changed ");
    print_number(changed_runs);
    say(", in undersized windows ");
    print_number(small_streams);
    say(" of which LIMIT ");
    print_number(small_limits);
    say("), events compared ");
    print_number(stream_events);
    say(" (values ");
    print_number(stream_values);
    say("), errors compared ");
    print_number(stream_errors);
    say(", described with and without names ");
    print_number(described);
    say(", disagreements ");
    print_number(disagreements);
    say("\n");
    TEST_ASSERT_EQ(disagreements, 0u);
    TEST_ASSERT(streams > 1000 && stream_values > 0 && stream_errors > 0 && described == 2 * stream_errors);
}

/* The formats with protocols, and the constructs. */
void test_splits(void) { split_corpus(0, 3, 0x243f6a8885a308d3u); }

/* The rest. */
void test_splits_more(void) { split_corpus(3, SOURCE_COUNT, 0x13198a2e03707344u); }

/* Windows of every size, from one byte to what ls_protocol_needs says, for
 * protocols that search for a delimiter as bytes come: `run until` over a
 * unit, and `data until` and `skip until` outside one, with the delimiter
 * split at every place. Each stream must end within the step bound, wait
 * only with room in the window, and give the reference's events, or fail
 * with LIMIT after a prefix of them. */
static const char small_source[] =
    "unit word limit 9 = { w: span([a-z]{1,8}); \";\"; };\n"
    "unit mark limit 3 = \"-E;\";\n"
    "protocol inner { while (more) { let w = word; deliver w; } }\n"
    "protocol outer {\n"
    "  run inner until(\"-E;\");\n"
    "  skip mark;\n"
    "  data until(\"-E;\");\n"
    "  skip mark;\n"
    "  skip until(\"-E;\");\n"
    "  skip mark;\n"
    "  data_to_end;\n"
    "}\n";
static const char *const small_inputs[] = {
    "abc;d;-E;xy-E;q-E;z", "abcdefgh;-E;-x-E;-E;", "-E;-E;-E;", "ab;cd-E;", "abcd-x;-E;", "abcdef;-", "ab;-E;-E-",
};

void test_small_windows(void) {
    TEST_REQUIRE(lower((const uint8_t *)small_source, sizeof small_source - 1, &one) && !lc_is_err(load(&one)) &&
                 strip());
    streams = small_streams = small_limits = disagreements = 0;
    rng_state = 0x452821e638d01377u;
    arg_count = 0;
    for (uint32_t i = 0; i < program.decl_count; i++) {
        unit = program.decls[i];
        if (unit->kind != LSC_D_UNIT && unit->kind != LSC_D_PROTOCOL) continue;
        unit_number = number_of(unit);
        size_t window = needs_window();
        for (size_t k = 0; k < sizeof small_inputs / sizeof small_inputs[0]; k++) {
            const uint8_t *input = (const uint8_t *)small_inputs[k];
            size_t length = length_of(small_inputs[k]);
            if (!reference(input, length)) continue;
            for (size_t w = 1; w <= window && w <= 4096; w++) {
                for (size_t at = 1; at < length && split_run(input, length, SPLIT, at, w); at++) continue;
                split_run(input, length, BYTES, 0, w);
                split_run(input, length, RANDOM, 0, w);
            }
        }
    }
    say("  streams ");
    print_number(streams);
    say(" (undersized ");
    print_number(small_streams);
    say(", LIMIT ");
    print_number(small_limits);
    say("), disagreements ");
    print_number(disagreements);
    say("\n");
    TEST_ASSERT_EQ(disagreements, 0u);
    TEST_ASSERT(small_streams > 0 && small_limits > 0);
}

/* --- lsc's own test formats ------------------------------------------------------ */

/* How many inputs each unit gets: -DRANDOM_ROUNDS=100000 for a longer search. */
#ifndef RANDOM_ROUNDS
#define RANDOM_ROUNDS 400
#endif

static uint32_t sources_tested;

/* Every unit of a source, over inputs made at random, most of their bytes
 * the source's own, which hold its literals and digits; a unit with
 * parameters gets arguments made at random too. */
static void random_inputs(const char *path) {
    static uint8_t input[64], spans[16][8];
    if (!lower_file(path, &one)) return;
    sources_tested++;
    for (uint32_t i = 0; i < program.decl_count; i++) {
        unit = program.decls[i];
        if (unit->kind != LSC_D_UNIT) continue;
        unit_number = number_of(unit);
        units_tested++;
        for (int round = 0; round < RANDOM_ROUNDS; round++) {
            arg_count = 0;
            for (const lsc_param *p = unit->params; p != NULL && arg_count < 16; p = p->next, arg_count++) {
                uint64_t v = p->type == LSC_TYPE_BOOL ? next_random() & 1 : next_random() % 8;
                lsc_args[arg_count] = (lsc_arg){ .type = p->type, .value = v };
                ls_args[arg_count] = (ls_arg){ .kind = p->type + 1u, .u64 = v };
                if (p->type == LSC_TYPE_BOOL) ls_args[arg_count].boolean = v != 0;
                for (uint64_t k = 0; p->type == LSC_TYPE_SPAN && k < v; k++) {
                    spans[arg_count][k] = source_copy[next_random() % source_length];
                }
                if (p->type == LSC_TYPE_SPAN) {
                    lsc_args[arg_count].bytes = (lsc_bytes){ spans[arg_count], (uint32_t)v };
                    ls_args[arg_count].bytes = (ls_bytes){ spans[arg_count], v };
                }
            }
            size_t n = next_random() % sizeof input;
            for (size_t k = 0; k < n; k++) {
                bool own = (next_random() & 3) != 0;
                input[k] = own ? source_copy[next_random() % source_length] : (uint8_t)next_random();
            }
            both(input, n);
        }
    }
}

/* The sources of tests/lsc/code/ and tests/lsc/types/, which have no
 * corpus, and use what the formats don't, such as MUL, GE and INDEX. */
void test_lsc_sources(void) {
    units_tested = inputs_tested = sources_tested = 0;
    parses = values = errors = checks = disagreements = cut_runs = changed_runs = described = 0;
    rng_state = 0x5851f42d4c957f2du;
    each_entry("tests/lsc/code", ".lss", random_inputs);
    each_entry("tests/lsc/types", ".lss", random_inputs);
    report();
    TEST_ASSERT_EQ(disagreements, 0u);
    TEST_ASSERT(sources_tested >= 10 && values > 0 && errors > 0 && described == 2 * errors);
}

/* --- The API's edges ------------------------------------------------------------ */

/* A unit that doesn't exist, arguments that don't match, memory that's too
 * small; a format refused, or never loaded. */
void test_api(void) {
    ls_error error;
    ls_needs needs;
    static const uint8_t head[] = "GET / HTTP/1.1\r\nHost: a\r\n\r\n";
    TEST_REQUIRE(lower_file("formats/http1.lss", &one));
    uint8_t *input = input_end - (sizeof head - 1);
    copy(input, head, sizeof head - 1);
    TEST_ASSERT(lc_is_err(ls_unit_needs(&one.format, count(one.bytes, LSF_UNIT), &needs)));
    TEST_REQUIRE(!lc_is_err(ls_unit_needs(&one.format, 0, &needs)));
    lc_result_ptr r = ls_parse(&one.format, 0, NULL, 0, input, sizeof head - 1, memory_end - needs.memory,
                               needs.memory, &error);
    TEST_ASSERT(r.error == 0 && r.value != NULL && error.error == 0);
    r = ls_parse(&one.format, 99, NULL, 0, input, sizeof head - 1, memory_end - needs.memory, needs.memory, &error);
    TEST_ASSERT(r.error == LC_ERR_INVAL && error.error == LC_ERR_INVAL);
    ls_arg extra = { .kind = LS_ARG_U64 };
    r = ls_parse(&one.format, 0, &extra, 1, input, sizeof head - 1, memory_end - needs.memory, needs.memory, &error);
    TEST_ASSERT_EQ(r.error, LC_ERR_INVAL);

    /* Every size of memory below what it needs gives the value, or
     * MEMORY: no write past the end, which is at the guard page. */
    uint32_t memory_errors = 0;
    for (size_t size = 0; size <= needs.memory; size += size < 4096 ? 1 : 64) {
        r = ls_parse(&one.format, 0, NULL, 0, input, sizeof head - 1, memory_end - size, size, &error);
        TEST_ASSERT(r.error == 0 || (r.error == LC_ERR_NOMEM && error.reason == LS_REASON_MEMORY));
        memory_errors += r.error != 0;
    }
    TEST_ASSERT(memory_errors > 0);

    /* A wrong layout id; too little work; and a format so refused parses nothing. */
    bad = one;
    bad.layout_id++;
    TEST_ASSERT_EQ(load(&bad).error, LC_ERR_INVAL);
    TEST_ASSERT(lc_is_err(ls_unit_needs(&bad.format, 0, &needs)));
    r = ls_parse(&bad.format, 0, NULL, 0, input, sizeof head - 1, memory_end - 4096, 4096, &error);
    TEST_ASSERT_EQ(r.error, LC_ERR_INVAL);
    TEST_ASSERT_EQ(ls_format_load(&bad.format, one.bytes, one.size, one.layout_id, work_end - 64, 64).error,
                   LC_ERR_NOMEM);
    bad = one;
    bad.bytes[0] ^= 1;
    TEST_ASSERT_EQ(load(&bad).error, LC_ERR_BADMSG);
    TEST_ASSERT_EQ(ls_parse(&bad.format, 0, NULL, 0, input, 0, memory_end - 4096, 4096, &error).error, LC_ERR_INVAL);
}

/* --- ls_error_describe's edges ---------------------------------------------------- */

/* `error` described for `format` into `room` bytes that end at a guard
 * page, into *l; false if the text has a byte outside ' ' to '~'. */
static bool describe(const ls_format *format, const ls_error *error, size_t room, line *l) {
    char *at = (char *)window_end - room;
    lc_format out = lc_format_start(at, room);
    ls_error_describe(format, error, &out);
    lc_format_finish(&out);
    l->length = 0;
    add_bytes(l, at, lc_format_length(&out));
    for (size_t i = 0; i < l->length; i++) {
        if (l->text[i] < ' ' || l->text[i] > '~') return false;
    }
    return true;
}

/* A copy of a format's bytes that ends at a guard page, or under the
 * sanitizers is exactly its size, at *at, loaded into *format. */
static bool load_copy(const compiled *c, uint8_t *end, uint8_t **copied, ls_format *format) {
#ifdef ENGINE_HOSTED
    (void)end;
    uint8_t *at = *copied = malloc(c->size);
    if (at == NULL) return false;
#else
    uint8_t *at = *copied = end - c->size;
#endif
    copy(at, c->bytes, c->size);
    size_t work = LS_FORMAT_WORK(c->size);
    return !lc_is_err(ls_format_load(format, at, c->size, c->layout_id, work_end - work, work));
}

static bool says(const ls_format *format, const ls_error *error, const char *text) {
    line l;
    if (!describe(format, error, 512, &l) || l.length != length_of(text) ||
        !same_bytes((const uint8_t *)l.text, (const uint8_t *)text, l.length)) {
        say("  described: ");
        say(l.text);
        say("\n  expected:  ");
        say(text);
        say("\n");
        return false;
    }
    return true;
}

/* A few errors' text exactly, an HTTP request with two Host fields among
 * them, with names, without, and with no format; then ls_errors made at
 * random, any value in each field, for formats with names and without and
 * for none, into rooms of every size: the text fits, holds only ' ' to '~',
 * and the format, which ends at a guard page or is exactly its size under
 * AddressSanitizer, is read nowhere outside it. */
void test_describe(void) {
    static ls_format named, bare;
    static const uint8_t twice[] = "GET / HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n";
    uint8_t *copies[2] = { NULL, NULL };
    TEST_REQUIRE(lower_file("formats/http1.lss", &one));
    TEST_REQUIRE(load_copy(&one, input_end, &copies[0], &named) && load_copy(&stripped, feed_end, &copies[1], &bare));
    TEST_ASSERT(stripped.size < one.size && (stripped.bytes[6] & LSF_FLAG_NAMES) == 0);

    ls_error none = { 0 }, e = { .error = LC_ERR_BADMSG, .reason = LS_REASON_MISMATCH, .offset = 5, .unit = 0,
                                 .rule = LS_NONE, .check = LS_NONE };
    TEST_ASSERT(says(&named, &none, "no error") && says(NULL, NULL, "no error"));
    TEST_ASSERT(says(&named, &e, "MISMATCH at offset 5, unit request_head"));
    TEST_ASSERT(says(&bare, &e, "MISMATCH at offset 5, unit #0"));
    TEST_ASSERT(says(NULL, &e, "MISMATCH at offset 5, unit #0 (unknown)"));
    e.unit = 99;
    e.offset = UINT64_MAX;
    TEST_ASSERT(says(&named, &e, "MISMATCH at offset 18446744073709551615, unit #99 (unknown)"));
    e = (ls_error){ .error = LC_ERR_INVAL, .unit = LS_NONE, .rule = LS_NONE, .check = LS_NONE };
    TEST_ASSERT(says(&named, &e, "EINVAL"));

    ls_needs needs;
    TEST_REQUIRE(!lc_is_err(ls_unit_needs(&named, 0, &needs)));
    uint8_t *input = input_end - FORMAT_ROOM - (sizeof twice - 1);
    copy(input, twice, sizeof twice - 1);
    TEST_ASSERT_EQ(ls_parse(&named, 0, NULL, 0, input, sizeof twice - 1, memory_end - needs.memory, needs.memory,
                            &e).error, LC_ERR_BADMSG);
    TEST_ASSERT(says(&named, &e, "CHECK at offset 36, unit request_head, check one_host"));
    TEST_ASSERT(says(&bare, &e, "CHECK at offset 36, unit #0, check #6"));

    /* Rooms of every size, from none: the text cut to fit, and NUL-ended. */
    line whole, cut;
    TEST_REQUIRE(describe(&named, &e, 512, &whole));
    for (size_t room = 0; room <= whole.length + 1; room++) {
        TEST_ASSERT(describe(&named, &e, room, &cut));
        TEST_ASSERT(cut.length == (room == 0 ? 0 : room - 1 < whole.length ? room - 1 : whole.length));
        TEST_ASSERT(same_bytes((const uint8_t *)cut.text, (const uint8_t *)whole.text, cut.length));
        TEST_ASSERT(room == 0 || (window_end - room)[cut.length] == 0);
    }

    /* Any ls_error. */
    static const int32_t codes[] = { 0, LC_ERR_BADMSG, LC_ERR_MSGSIZE, LC_ERR_NOMEM, LC_ERR_INVAL, -1, INT32_MIN };
    const ls_format *formats[] = { &named, &bare, NULL };
    uint32_t units = count(one.bytes, LSF_UNIT), checks_ = count(one.bytes, LSF_CHECK), bad_texts = 0;
    rng_state = 0x6a09e667f3bcc908u;
    for (uint32_t round = 0; round < 30000; round++) {
        uint32_t f[4];
        for (int i = 0; i < 4; i++) {         /* LS_NONE, a number near the format's, or any */
            uint64_t r = next_random();
            f[i] = r % 4 == 0 ? LS_NONE
                 : r % 4 == 1 ? (uint32_t)(r >> 8) : (uint32_t)((r >> 8) % (units + checks_ + 40));
        }
        uint64_t r = next_random();
        e = (ls_error){ .error = codes[r % 7] != -1 ? codes[r % 7] : (int32_t)(r >> 32),
                        .reason = (r >> 8) % 3 == 0 ? (uint32_t)(r >> 16) : (uint32_t)((r >> 16) % 12),
                        .offset = next_random() >> (next_random() % 64), .unit = f[0], .rule = f[1], .check = f[2],
                        ._reserved = f[3] == LS_NONE ? 0 : f[3] };
        for (int k = 0; k < 3; k++) {
            line l;
            size_t room = round % 8 == 0 ? next_random() % 300 : 512;
            bad_texts += !describe(formats[k], &e, room, &l);
            TEST_ASSERT(l.length < 512 && (room == 0 ? l.length == 0 : l.length < room));
        }
    }
    TEST_ASSERT_EQ(bad_texts, 0u);

    /* A check in a rule, a check with no name, and a let, by name and
     * without: a let and an unnamed check by their lines. */
    static const char source[] = "rule pair = { a: u8; check ordered: a < 9; };\n"
                                 "unit u limit 16 = {\n"
                                 "  p: pair;\n"
                                 "  n: u8;\n"
                                 "  check n < 5;\n"
                                 "  items: u8{n};\n"
                                 "  let second = items[1];\n"
                                 "};\n";
    static const struct { const char *input, *named, *bare; } small[] = {
        { "\x09", "CHECK at offset 1, unit u, rule pair, check ordered",
          "CHECK at offset 1, unit #0, rule #0, check #0" },
        { "\x01\x07", "CHECK at offset 2, unit u, check at line 5", "CHECK at offset 2, unit #0, check at line 5" },
        { "\x01\x01\x05", "CHECK at offset 3, unit u, let second", "CHECK at offset 3, unit #0, let at line 7" },
    };
    TEST_REQUIRE(lower((const uint8_t *)source, sizeof source - 1, &one) && !lc_is_err(load(&one)) && strip());
    for (size_t i = 0; i < sizeof small / sizeof small[0]; i++) {
        size_t length = length_of(small[i].input);
        uint8_t *at = input_end - FORMAT_ROOM - length;
        copy(at, (const uint8_t *)small[i].input, length);
        ls_error x;
        TEST_ASSERT(ls_parse(&one.format, 0, NULL, 0, at, length, memory_end - 4096, 4096, &x).error == LC_ERR_BADMSG);
        TEST_ASSERT(says(&one.format, &x, small[i].named) && says(&stripped.format, &x, small[i].bare));
    }
#ifdef ENGINE_HOSTED
    free(copies[0]);
    free(copies[1]);
#endif
}

/* --- Compiled formats changed ----------------------------------------------------- */

/* How many changed formats each format gets: -DENGINE_ROUNDS=20000 for a
 * longer search. */
#ifndef ENGINE_ROUNDS
#define ENGINE_ROUNDS 300
#endif

static uint64_t hostile_parses, hostile_kept, hostile_streams;

/* Unit or protocol `id` of the changed format, `start` LS_START_UNIT for a
 * unit, over `length` bytes at `input` in pieces of random sizes: it must
 * end, with LS_DONE or an error that makes sense, within a bounded number
 * of steps, and touch no memory but what it was given. */
static void hostile_stream(uint32_t id, uint32_t start, const uint8_t *input, size_t length) {
    ls_needs needs;
    lc_result r = start != 0 ? ls_unit_needs(&bad.format, id, &needs) : ls_protocol_needs(&bad.format, id, &needs);
    if (lc_is_err(r)) return;
    size_t size = needs.memory < MEMORY_ROOM ? needs.memory : MEMORY_ROOM;
    size_t room = needs.window < WINDOW_ROOM ? needs.window : WINDOW_ROOM;
    if (lc_is_err(ls_start(&stream, &bad.format, id | start, NULL, 0, memory_end - size, size, window_end - room,
                           room))) {
        return;
    }
    hostile_streams++;
    size_t fed = 0;
    for (uint64_t steps = 0;; steps++) {
        if (steps > 16 * (uint64_t)length + 100000) {
            TEST_ASSERT(!"a stream that doesn't end");
            return;
        }
        ls_event e = ls_step(&stream);
        if (e.kind == LS_NEED_INPUT) {
            TEST_ASSERT(ls_input(&stream).length > 0);  /* waiting means room for a byte */
            size_t n = piece_end(RANDOM, 0, fed, length) - fed;
            if (n == 0) {
                ls_finish_input(&stream);
                continue;
            }
            uint8_t *piece = feed_end - n;
            copy(piece, input + fed, n);
            fed += ls_feed(&stream, piece, n);
            continue;
        }
        if (e.kind == LS_DATA) TEST_ASSERT(e.data.length > 0 && e.data.data >= window_end - room &&
                                           e.data.data + e.data.length <= window_end);
        if (e.kind != LS_DONE && e.kind != LS_ERROR) continue;
        ls_error error = ls_last_error(&stream);
        line l;
        TEST_ASSERT(e.kind == LS_DONE ? error.error == 0
                                      : error.reason >= LS_REASON_MISMATCH && error.reason <= LS_REASON_MEMORY &&
                                        error.offset <= length);
        TEST_ASSERT(describe(&bad.format, &error, 512, &l));
        return;
    }
}

static void hostile_input(const char *path) {
    uint8_t *bytes;
    size_t length;
    if (!read_file(path, &bytes, &length)) return;
    if (length > 65536) length = 65536;
    uint8_t *input = input_end - length;
    copy(input, bytes, length);
    free_file(bytes);
    for (uint32_t u = 0; u < count(bad.bytes, LSF_UNIT); u++) {
        ls_needs needs;
        ls_error error;
        if (lc_is_err(ls_unit_needs(&bad.format, u, &needs))) continue;
        size_t size = needs.memory < MEMORY_ROOM ? needs.memory : MEMORY_ROOM;
        lc_result_ptr r = ls_parse(&bad.format, u, NULL, 0, input, length, memory_end - size, size, &error);
        hostile_parses++;
        /* No offset past the input, though an ALT looks as far ahead as
         * its depth, a u16, says; and the description holds no control byte. */
        line l;
        TEST_ASSERT(r.error == error.error);
        TEST_ASSERT(r.error == 0 || r.error == LC_ERR_INVAL ||
                    (error.reason >= LS_REASON_MISMATCH && error.reason <= LS_REASON_MEMORY &&
                     error.offset <= length));
        TEST_ASSERT(describe(&bad.format, &error, 512, &l));
        if (length <= 16384) hostile_stream(u, LS_START_UNIT, input, length);
    }
    for (uint32_t p = 0; p < count(bad.bytes, LSF_PROTO) && length <= 65536; p++) hostile_stream(p, 0, input, length);
}

static void hostile_dir(const char *path) { each_entry(path, ".in", hostile_input); }

/* Changes to each compiled format's bytes, most in its code, as
 * test_verify makes them: each the verifier accepts runs every unit over
 * the corpus, without parameters, with ls_parse and as a stream in random
 * pieces, and every protocol as a stream. */
void test_changed_formats(void) {
    hostile_parses = hostile_kept = hostile_streams = 0;
    rng_state = 0x2545f4914f6cdd1du;
    for (size_t f = 0; f < SOURCE_COUNT; f++) {
        TEST_REQUIRE(lower_file(sources[f], &one));
        uint32_t code = section(one.bytes, LSF_CODE), code_size = count(one.bytes, LSF_CODE);
        for (uint32_t round = 0; round < ENGINE_ROUNDS; round++) {
            copy(bad.bytes, one.bytes, one.size);
            bad.size = one.size;
            bad.layout_id = one.layout_id;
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
            if (lc_is_err(load(&bad))) continue;
            hostile_kept++;
            each_entry(dirs[f], "", hostile_dir);
        }
    }
    say("  changed formats accepted: ");
    print_number(hostile_kept);
    say(", their parses: ");
    print_number(hostile_parses);
    say(", their streams: ");
    print_number(hostile_streams);
    say("\n");
    TEST_ASSERT(hostile_kept > 0);
}

#ifdef ENGINE_HOSTED
int main(void) {
    block = map_room(BLOCK_SIZE);
#else
int main(int argc, char **argv, char **envp) {
    (void)envp;
    test_init(argc, argv);
    block = map_room(BLOCK_SIZE);
#endif
    input_end = guarded_end(INPUT_ROOM);
    memory_end = guarded_end(MEMORY_ROOM);
    work_end = guarded_end(LS_FORMAT_WORK(FORMAT_ROOM));
    text_a = map_room(TEXT_ROOM);
    run_block = map_room(RUN_SIZE);
    window_end = guarded_end(WINDOW_ROOM);
    feed_end = guarded_end(INPUT_ROOM);
    if (block == NULL || run_block == NULL || input_end == NULL || memory_end == NULL || work_end == NULL ||
        window_end == NULL || feed_end == NULL ||
        text_a == NULL || !read_file("formats/lib/utf8.lss", &lib, &lib_length)) {
        say("test_engine: can't map its memory or read formats/lib/utf8.lss\n");
        return 1;
    }
    TEST_RUN(test_api);
    TEST_RUN(test_describe);
    TEST_RUN_TIMEOUT(test_small_windows, 300000);
    TEST_RUN_TIMEOUT(test_corpus, 300000);
    TEST_RUN_TIMEOUT(test_lsc_sources, 300000);
    TEST_RUN_TIMEOUT(test_cuts_and_changes, 600000);
    TEST_RUN_TIMEOUT(test_splits, 600000);
    TEST_RUN_TIMEOUT(test_splits_more, 600000);
    TEST_RUN_TIMEOUT(test_changed_formats, 600000);
#ifdef ENGINE_HOSTED
    printf("test_engine: %s\n", failures == 0 ? "all passed" : "FAILED");
    return failures != 0;
#else
    return test_main();
#endif
}
