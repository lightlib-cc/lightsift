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

static compiled one, bad;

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

static bool lower_file(const char *path, compiled *out) {
    uint8_t *text;
    size_t length;
    if (!read_file(path, &text, &length)) return false;
    bool ok = lower(text, length, out);
    free_file(text);
    return ok && !lc_is_err(load(out));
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

static void changes(const uint8_t *input, size_t length) {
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
        both(changed, n);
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

static void each_input(const char *path) {
    uint8_t *input;
    size_t length;
    if (!read_file(path, &input, &length)) return;
    inputs_tested++;
    both(input, length);
    if (deep && own) {
        cuts(input, length);
        changes(input, length);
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
        if (unit->kind != LSC_D_UNIT) continue;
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
    say(")");
    say(", disagreements ");
    print_number(disagreements);
    say("\n");
}

static void run_corpus(bool cut_and_change) {
    units_tested = inputs_tested = 0;
    parses = values = errors = checks = disagreements = cut_runs = changed_runs = 0;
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
    TEST_ASSERT(units_tested >= 38 && inputs_tested >= 429 && values > 0 && errors > 0);
}

/* And every cut of each, and changes to each. */
void test_cuts_and_changes(void) {
    run_corpus(true);
    TEST_ASSERT_EQ(disagreements, 0u);
    TEST_ASSERT(cut_runs > 10000 && changed_runs > 1000);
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
        /* lsc's interpreter faults on `if (c)` over a void body held as a
         * field (ROADMAP 2.1, open), which regions_unit has. */
        bool faults = unit->name.length == 12 && same_bytes(unit->name.data, (const uint8_t *)"regions_unit", 12);
        if (unit->kind != LSC_D_UNIT || faults) continue;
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
    parses = values = errors = checks = disagreements = cut_runs = changed_runs = 0;
    rng_state = 0x5851f42d4c957f2du;
    each_entry("tests/lsc/code", ".lss", random_inputs);
    each_entry("tests/lsc/types", ".lss", random_inputs);
    report();
    TEST_ASSERT_EQ(disagreements, 0u);
    TEST_ASSERT(sources_tested >= 10 && values > 0 && errors > 0);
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

/* --- Compiled formats changed ----------------------------------------------------- */

/* How many changed formats each format gets: -DENGINE_ROUNDS=20000 for a
 * longer search. */
#ifndef ENGINE_ROUNDS
#define ENGINE_ROUNDS 300
#endif

static uint64_t hostile_parses, hostile_kept;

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
        /* An offset past the input is an ALT's, which looks as far ahead
         * as its depth, a u16, says. */
        TEST_ASSERT(r.error == error.error);
        TEST_ASSERT(r.error == 0 || r.error == LC_ERR_INVAL ||
                    (error.reason >= LS_REASON_MISMATCH && error.reason <= LS_REASON_MEMORY &&
                     error.offset <= length + LSF_NONE16));
    }
}

static void hostile_dir(const char *path) { each_entry(path, ".in", hostile_input); }

/* Changes to each compiled format's bytes, most in its code, as
 * test_verify makes them: each the verifier accepts runs every unit over
 * the corpus, without parameters. */
void test_changed_formats(void) {
    hostile_parses = hostile_kept = 0;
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
    if (block == NULL || run_block == NULL || input_end == NULL || memory_end == NULL || work_end == NULL ||
        text_a == NULL || !read_file("formats/lib/utf8.lss", &lib, &lib_length)) {
        say("test_engine: can't map its memory or read formats/lib/utf8.lss\n");
        return 1;
    }
    TEST_RUN(test_api);
    TEST_RUN_TIMEOUT(test_corpus, 300000);
    TEST_RUN_TIMEOUT(test_lsc_sources, 300000);
    TEST_RUN_TIMEOUT(test_cuts_and_changes, 600000);
    TEST_RUN_TIMEOUT(test_changed_formats, 600000);
#ifdef ENGINE_HOSTED
    printf("test_engine: %s\n", failures == 0 ? "all passed" : "FAILED");
    return failures != 0;
#else
    return test_main();
#endif
}
