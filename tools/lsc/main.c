/*
 * main.c — lsc's command line.
 *
 *   lsc [--tree | --types] FORMAT.lss...
 *   lsc --run [--split] FORMAT.lss START [NAME=VALUE...] INPUT
 *
 * lsc reads each format and the files it imports, each once, checks its
 * names and types, lays out its values in C and checks its grammar, and
 * stops at the first error with the file, line and column, the line and a
 * mark under what's wrong. With --tree it prints the syntax tree of each
 * format named (lsc_dump) and checks nothing; with --types, the C layout of
 * its values (lsc_dump_layout). With --write it compiles each format
 * (lsc_lower) and writes <format>.lsf, <format>.lsf.c and <format>.h into
 * DIR, the current directory unless --out names one; with --code it lists
 * the compiled code instead, read back from the bytes it would write.
 *
 * With --run it runs START, a unit or protocol of the format, over the
 * file INPUT with the reference interpreter (lsc_run), and prints the
 * events, one a line, a value's after it. With --split it also runs over
 * every prefix of INPUT, as input that hasn't ended yet, and checks that
 * each gives a prefix of those events: the same, with the bytes of DATA
 * events counted together however they're cut.
 *
 * It runs on lightc, or on the C library in the hosted mode: sys.h.
 */

#include "lsc.h"
#include "sys.h"

/* The memory lsc may use, all of it for one run. It's reserved, not
 * touched: lsc uses a few times the size of its sources. */
#define MEMORY_SIZE ((size_t)256 << 20)

/* The most files one run reads, imports included. */
#define MAX_FILES 256

/* The longest path lsc builds for an import. */
#define MAX_PATH 4096

/* --- Output --------------------------------------------------------------- */

typedef struct {
    int     fd;
    bool    failed;
    size_t  used;
    uint8_t buffer[16384];
} output;

static void flush(output *out) {
    if (out->used > 0 && !lsc_sys_write(out->fd, out->buffer, out->used)) {
        out->failed = true;
    }
    out->used = 0;
}

static void write_bytes(output *out, const void *bytes, size_t length) {
    const uint8_t *p = bytes;
    while (length > 0) {
        if (out->used == sizeof out->buffer) {
            flush(out);
        }
        size_t n = sizeof out->buffer - out->used;
        if (n > length) {
            n = length;
        }
        for (size_t i = 0; i < n; i++) {
            out->buffer[out->used + i] = p[i];
        }
        out->used += n;
        p += n;
        length -= n;
    }
}

static size_t text_length(const char *text) {
    size_t n = 0;
    while (text[n] != '\0') {
        n++;
    }
    return n;
}

static void write_text(output *out, const char *text) {
    write_bytes(out, text, text_length(text));
}

static void write_u64(output *out, uint64_t value) {
    char text[21];
    int i = 20;
    text[i] = '\0';
    do {
        text[--i] = (char)('0' + value % 10);
        value /= 10;
    } while (value != 0);
    write_text(out, text + i);
}

static void write_u32(output *out, uint32_t value) {
    write_u64(out, value);
}

static void sink_write(void *context, const uint8_t *bytes, size_t length) {
    write_bytes(context, bytes, length);
}

static output out_stdout = { .fd = 1 };
static output out_stderr = { .fd = 2 };

/* --- Files --------------------------------------------------------------- */

typedef struct {
    lsc_source source;
    char       path[MAX_PATH];
    lsc_file  *tree;
} file;

static file files[MAX_FILES];
static uint32_t file_count;

static bool same_text(const char *a, const char *b) {
    size_t i = 0;
    while (a[i] != '\0' && a[i] == b[i]) {
        i++;
    }
    return a[i] == b[i];
}

/* `dir` of `importer` joined with `relative`, with "." and ".." taken out
 * as text, into `path`. False if it doesn't fit. */
static bool join_path(const char *importer, lsc_bytes relative, char *path) {
    char joined[MAX_PATH];
    size_t n = 0;
    if (relative.length > 0 && relative.data[0] == '/') {
        /* absolute: as it is */
    } else {
        size_t dir = text_length(importer);
        while (dir > 0 && importer[dir - 1] != '/') {
            dir--;
        }
        if (dir >= MAX_PATH) {
            return false;
        }
        for (size_t i = 0; i < dir; i++) {
            joined[n++] = importer[i];
        }
    }
    if (n + relative.length >= MAX_PATH) {
        return false;
    }
    for (uint32_t i = 0; i < relative.length; i++) {
        if (relative.data[i] == '\0') {
            return false;
        }
        joined[n++] = (char)relative.data[i];
    }
    joined[n] = '\0';

    /* Walk the components, dropping "." and an empty one, and letting ".."
     * take back the one before it unless there's none or it's a "..". */
    size_t out = 0;
    bool absolute = joined[0] == '/';
    if (absolute) {
        path[out++] = '/';
    }
    size_t base = out;
    size_t i = 0;
    while (joined[i] != '\0') {
        while (joined[i] == '/') {
            i++;
        }
        size_t start = i;
        while (joined[i] != '\0' && joined[i] != '/') {
            i++;
        }
        size_t len = i - start;
        if (len == 0 || (len == 1 && joined[start] == '.')) {
            continue;
        }
        if (len == 2 && joined[start] == '.' && joined[start + 1] == '.') {
            /* the last component written, if it's not ".." itself */
            size_t last = out;
            while (last > base && path[last - 1] != '/') {
                last--;
            }
            bool last_is_up = out - last == 2 && path[last] == '.' && path[last + 1] == '.';
            if (out > base && !last_is_up) {
                out = last > base ? last - 1 : base;
                continue;
            }
            if (absolute) {
                continue;                          /* "/.." is "/" */
            }
        }
        if (out > base) {
            path[out++] = '/';
        }
        for (size_t k = 0; k < len; k++) {
            path[out++] = joined[start + k];
        }
    }
    if (out == 0) {
        path[out++] = '.';
    }
    path[out] = '\0';
    return true;
}

/* The line and column of `offset`, both from 1, the column in characters;
 * and where the line starts and ends. */
static void locate(const lsc_source *source, uint32_t offset, uint32_t *line, uint32_t *column,
                   uint32_t *start, uint32_t *end) {
    *line = 1;
    *start = 0;
    for (uint32_t i = 0; i < offset && i < source->length; i++) {
        if (source->text[i] == '\n') {
            (*line)++;
            *start = i + 1;
        }
    }
    *column = 1;
    for (uint32_t i = *start; i < offset && i < source->length; i++) {
        if ((source->text[i] & 0xc0) != 0x80) {
            (*column)++;
        }
    }
    *end = *start;
    while (*end < source->length && source->text[*end] != '\n') {
        (*end)++;
    }
}

/* "file:line:column: KIND: message", then the line and a mark under the
 * place. `detail`, if not NULL, follows the message. */
static void diagnose(lsc_pos pos, uint32_t length, const char *kind, const char *text, const char *detail) {
    output *out = &out_stderr;
    const lsc_source *source = &files[pos.file].source;
    uint32_t line, column, start, end;
    locate(source, pos.offset, &line, &column, &start, &end);

    write_text(out, source->path);
    write_text(out, ":");
    write_u32(out, line);
    write_text(out, ":");
    write_u32(out, column);
    write_text(out, ": ");
    write_text(out, kind);
    write_text(out, ": ");
    write_text(out, text);
    if (detail != NULL) {
        write_text(out, detail);
    }
    write_text(out, "\n");

    /* The line, and a mark under the place: tabs kept, so it lines up. */
    if (end > start || pos.offset < source->length) {
        uint32_t line_end = end > start && source->text[end - 1] == '\r' ? end - 1 : end;
        write_text(out, "  ");
        write_bytes(out, source->text + start, line_end - start);
        write_text(out, "\n  ");
        for (uint32_t i = start; i < pos.offset && i < line_end; i++) {
            uint8_t c = source->text[i];
            if (c == '\t') {
                write_text(out, "\t");
            } else if ((c & 0xc0) != 0x80) {
                write_text(out, " ");
            }
        }
        write_text(out, "^");
        for (uint32_t i = pos.offset + 1; i < pos.offset + length && i < line_end; i++) {
            if ((source->text[i] & 0xc0) != 0x80) {
                write_text(out, "~");
            }
        }
        write_text(out, "\n");
    }
}

/* An error, and its note if it has one. */
static void report(const lsc_error *error, const char *detail) {
    diagnose(error->pos, error->length, "error", error->message, detail);
    if (error->note != NULL && error->note_pos.file < file_count) {
        diagnose(error->note_pos, error->note_length, "note", error->note, NULL);
    }
}

static void say(const char *path, const char *what, const char *why) {
    write_text(&out_stderr, "lsc: ");
    if (path != NULL) {
        write_text(&out_stderr, path);
        write_text(&out_stderr, ": ");
    }
    write_text(&out_stderr, what);
    if (why != NULL) {
        write_text(&out_stderr, " (");
        write_text(&out_stderr, why);
        write_text(&out_stderr, ")");
    }
    write_text(&out_stderr, "\n");
}

/* Why a file can't be loaded: at the import that names it, or, for a file
 * named on the command line, on a line of its own. */
static void cannot_load(const lsc_decl *import, const char *path, const char *what, const char *why) {
    if (import == NULL) {
        say(path, what, why);
        return;
    }
    lsc_error e = { .pos = import->pos, .length = 6, .message = what };
    /* The detail: ": path (why)". */
    char detail[MAX_PATH + 128];
    size_t n = 0;
    const char *parts[] = { ": ", path, why != NULL ? " (" : NULL, why, why != NULL ? ")" : NULL };
    for (size_t k = 0; k < sizeof parts / sizeof parts[0]; k++) {
        for (size_t i = 0; parts[k] != NULL && parts[k][i] != '\0' && n + 1 < sizeof detail; i++) {
            detail[n++] = parts[k][i];
        }
    }
    detail[n] = '\0';
    report(&e, detail);
}

/* Read and parse `path`, unless it was already, and the files it imports:
 * its index in files, or -1 after reporting why not. `import` is the
 * declaration that names it, or NULL for a file on the command line. */
static int load(const char *path, const lsc_decl *import, lsc_memory *memory) {
    for (uint32_t i = 0; i < file_count; i++) {
        if (same_text(files[i].path, path)) {
            return (int)i;
        }
    }
    if (file_count == MAX_FILES) {
        cannot_load(import, path, "too many files: lsc reads at most 256 in one run", NULL);
        return -1;
    }
    file *f = &files[file_count];
    size_t n = text_length(path);
    if (n >= MAX_PATH) {
        cannot_load(import, path, "a path too long to read", NULL);
        return -1;
    }
    for (size_t i = 0; i <= n; i++) {
        f->path[i] = path[i];
    }
    const uint8_t *data;
    size_t size;
    const char *why = NULL;
    if (!lsc_sys_read_file(f->path, &data, &size, &why)) {
        cannot_load(import, f->path, import != NULL ? "can't read the file it imports" : "can't read it", why);
        return -1;
    }
    if (size > LSC_MAX_SOURCE) {
        cannot_load(import, f->path, "over 16 MiB: lsc reads sources up to 16 MiB", NULL);
        return -1;
    }
    f->source = (lsc_source){ .path = f->path, .text = data, .length = (uint32_t)size, .id = file_count };
    uint32_t index = file_count++;

    lsc_error error;
    f->tree = lsc_parse(&f->source, memory, &error);
    if (f->tree == NULL) {
        report(&error, NULL);
        return -1;
    }
    for (lsc_decl *d = files[index].tree->decls; d != NULL; d = d->next) {
        if (d->kind != LSC_D_IMPORT) {
            continue;
        }
        char imported[MAX_PATH];
        if (!join_path(files[index].path, d->bytes, imported)) {
            lsc_error e = { .pos = d->pos, .length = 6, .message = "an import whose path is too long, or holds a NUL" };
            report(&e, NULL);
            return -1;
        }
        int found = load(imported, d, memory);
        if (found < 0) {
            return -1;
        }
        d->imported = files[found].tree;
    }
    return (int)index;
}

/* --- Running: --run ----------------------------------------------------------- */

/* The events of one run, each as the text lsc_dump_event writes, DATA
 * events next to each other counted as one. */
typedef struct {
    uint8_t  kind;
    uint64_t offset, length;     /* DATA */
    size_t   text, text_length;  /* in the text */
} recorded;

typedef struct {
    lsc_memory      *memory;
    const uint8_t   *input;
    size_t           length;
    const lsc_fault *fault;
    recorded        *events;
    uint32_t         count, room;
    uint8_t         *text;
    size_t           used, size;
    bool             failed;
    bool             outcome_only;   /* keep DONE, ERROR and NEED_INPUT, and drop the rest */
} collector;

static void collect_text(void *context, const uint8_t *bytes, size_t length) {
    collector *c = context;
    if (c->failed) {
        return;
    }
    if (c->size - c->used < length) {
        size_t size = c->size == 0 ? 4096 : c->size;
        while (size - c->used < length) size *= 2;
        uint8_t *text = lsc_allocate(c->memory, size);
        if (text == NULL) {
            c->failed = true;
            return;
        }
        for (size_t i = 0; i < c->used; i++) text[i] = c->text[i];
        c->text = text;
        c->size = size;
    }
    for (size_t i = 0; i < length; i++) c->text[c->used + i] = bytes[i];
    c->used += length;
}

static void collect_u64(collector *c, uint64_t value) {
    char text[21];
    int i = 20;
    do {
        text[--i] = (char)('0' + value % 10);
        value /= 10;
    } while (value != 0);
    collect_text(c, (const uint8_t *)text + i, (size_t)(20 - i));
}

static void collect_string(collector *c, const char *text) {
    collect_text(c, (const uint8_t *)text, text_length(text));
}

static void collect_name(collector *c, lsc_bytes name) {
    collect_text(c, name.data, name.length);
}

/* "error REASON @offset", then the unit, the rule and the check there are. */
static void collect_error(collector *c, const lsc_fault *f) {
    collect_string(c, "error ");
    collect_string(c, lsc_reason_name(f->reason));
    collect_string(c, " @");
    collect_u64(c, f->offset);
    if (f->unit != NULL) {
        collect_string(c, " unit ");
        collect_name(c, f->unit->name);
    }
    if (f->rule != NULL) {
        collect_string(c, " rule ");
        collect_name(c, f->rule->name);
    }
    if (f->reason == LSC_REASON_CHECK && f->unnamed) {
        uint32_t line, column, start, end;
        locate(&files[f->pos.file].source, f->pos.offset, &line, &column, &start, &end);
        collect_string(c, " check line ");
        collect_u64(c, line);
    } else if (f->reason == LSC_REASON_CHECK && f->check.length > 0) {
        collect_string(c, " check ");
        collect_name(c, f->check);
    }
    collect_string(c, "\n");
}

static void collect_event(void *context, const lsc_event *event) {
    collector *c = context;
    if (c->failed) {
        return;
    }
    if (c->outcome_only && event->kind != LSC_EV_DONE && event->kind != LSC_EV_ERROR &&
        event->kind != LSC_EV_NEED_INPUT) {
        return;
    }
    if (event->kind == LSC_EV_DATA && c->count > 0) {
        recorded *last = &c->events[c->count - 1];
        if (last->kind == LSC_EV_DATA && last->offset + last->length == event->offset) {
            last->length += event->length;
            return;
        }
    }
    if (c->count == c->room) {
        uint32_t room = c->room == 0 ? 64 : c->room * 2;
        recorded *events = lsc_allocate(c->memory, (size_t)room * sizeof *events);
        if (events == NULL) {
            c->failed = true;
            return;
        }
        for (uint32_t i = 0; i < c->count; i++) events[i] = c->events[i];
        c->events = events;
        c->room = room;
    }
    recorded *r = &c->events[c->count++];
    *r = (recorded){ .kind = event->kind, .offset = event->offset, .length = event->length, .text = c->used };
    if (event->kind == LSC_EV_ERROR) {
        collect_error(c, c->fault);
    } else if (event->kind != LSC_EV_DATA) {
        lsc_sink sink = { collect_text, c };
        lsc_dump_event(event, c->input, c->length, &sink);
    }
    r->text_length = c->used - r->text;
}

static void write_events(output *out, const collector *c) {
    for (uint32_t i = 0; i < c->count; i++) {
        const recorded *r = &c->events[i];
        if (r->kind == LSC_EV_DATA) {
            lsc_event e = { .kind = LSC_EV_DATA, .offset = r->offset, .length = r->length };
            lsc_sink sink = { sink_write, out };
            lsc_dump_event(&e, c->input, c->length, &sink);
        } else {
            write_bytes(out, c->text + r->text, r->text_length);
        }
    }
}

static bool same_event(const collector *a, const recorded *x, const collector *b, const recorded *y) {
    if (x->kind != y->kind || x->text_length != y->text_length) return false;
    if (x->kind == LSC_EV_DATA) return x->offset == y->offset && x->length == y->length;
    for (size_t i = 0; i < x->text_length; i++) {
        if (a->text[x->text + i] != b->text[y->text + i]) return false;
    }
    return true;
}

/* Whether `part`, a run over a prefix, gives a prefix of `all`'s events:
 * the same up to its NEED_INPUT, its last DATA perhaps shorter; or, when it
 * failed, the same failure after the same events. */
static bool is_prefix(const collector *part, const collector *all) {
    uint32_t n = part->count;
    if (n == 0) return false;
    uint8_t last = part->events[n - 1].kind;
    if (last == LSC_EV_ERROR) {
        if (n != all->count) return false;
    } else if (last != LSC_EV_NEED_INPUT) {
        return false;
    } else {
        n--;
    }
    if (n > all->count) return false;
    for (uint32_t i = 0; i < n; i++) {
        const recorded *x = &part->events[i], *y = &all->events[i];
        if (x->kind == LSC_EV_DATA && i == n - 1 && last == LSC_EV_NEED_INPUT) {
            if (y->kind != LSC_EV_DATA || y->offset != x->offset || y->length < x->length) return false;
        } else if (!same_event(part, x, all, y)) {
            return false;
        }
    }
    return true;
}

static bool parse_u64(const char *text, uint64_t *value) {
    uint64_t v = 0;
    uint32_t base = 10;
    size_t i = 0;
    if (text[0] == '0' && (text[1] == 'x' || text[1] == 'X')) {
        base = 16;
        i = 2;
    }
    if (text[i] == '\0') return false;
    for (; text[i] != '\0'; i++) {
        char ch = text[i];
        uint32_t d = ch >= '0' && ch <= '9' ? (uint32_t)(ch - '0')
                   : ch >= 'a' && ch <= 'f' ? (uint32_t)(ch - 'a' + 10)
                   : ch >= 'A' && ch <= 'F' ? (uint32_t)(ch - 'A' + 10) : 99;
        if (d >= base || v > (UINT64_MAX - d) / base) return false;
        v = v * base + d;
    }
    *value = v;
    return true;
}

static int hex_digit(char ch) {
    return ch >= '0' && ch <= '9' ? ch - '0' : ch >= 'a' && ch <= 'f' ? ch - 'a' + 10
         : ch >= 'A' && ch <= 'F' ? ch - 'A' + 10 : -1;
}

/* A parameter's value as written on the command line: a u64 in decimal or
 * 0x hex, an i64 with a - perhaps, true or false, or a span's bytes with
 * \\, \n, \r, \t and \xHH. */
static bool parse_arg(const char *text, const lsc_param *p, lsc_arg *arg, lsc_memory *memory) {
    *arg = (lsc_arg){ .type = p->type };
    switch ((lsc_param_type)p->type) {
    case LSC_TYPE_U64:
        return parse_u64(text, &arg->value);
    case LSC_TYPE_I64: {
        bool negative = text[0] == '-';
        uint64_t v;
        if (!parse_u64(text + negative, &v) || v > (negative ? (uint64_t)INT64_MAX + 1 : (uint64_t)INT64_MAX)) {
            return false;
        }
        arg->value = negative ? (uint64_t)0 - v : v;
        return true;
    }
    case LSC_TYPE_BOOL:
        arg->value = same_text(text, "true");
        return arg->value != 0 || same_text(text, "false");
    case LSC_TYPE_SPAN: {
        size_t n = text_length(text), k = 0;
        uint8_t *bytes = lsc_allocate(memory, n + 1);
        if (bytes == NULL) return false;
        for (size_t i = 0; i < n; i++) {
            if (text[i] != '\\') {
                bytes[k++] = (uint8_t)text[i];
                continue;
            }
            char e = text[++i];
            if (e == 'n') bytes[k++] = '\n';
            else if (e == 'r') bytes[k++] = '\r';
            else if (e == 't') bytes[k++] = '\t';
            else if (e == '\\') bytes[k++] = '\\';
            else if (e == 'x' && hex_digit(text[i + 1]) >= 0 && hex_digit(text[i + 2]) >= 0) {
                bytes[k++] = (uint8_t)(hex_digit(text[i + 1]) * 16 + hex_digit(text[i + 2]));
                i += 2;
            } else {
                return false;
            }
        }
        arg->bytes = (lsc_bytes){ bytes, (uint32_t)k };
        return true;
    }
    }
    return false;
}

/* One run over the first `length` bytes of `input`. */
static uint8_t run_once(const lsc_program *program, const lsc_decl *start, const lsc_arg *args, uint32_t arg_count,
                        const uint8_t *input, size_t length, size_t whole, bool ended, lsc_memory *memory,
                        collector *c, lsc_fault *fault, lsc_counts *counts, bool outcome_only) {
    *c = (collector){ .memory = memory, .input = input, .length = whole, .fault = fault, .outcome_only = outcome_only };
    lsc_events events = { collect_event, c };
    uint8_t last = lsc_run(program, start, args, arg_count, input, length, ended, memory, &events, fault, counts);
    if (c->failed) {
        fault->internal = "out of memory: lsc ran out of memory for the events";
        return 0;
    }
    return last;
}

/* Whether a run kept within lsc_bound's bounds, which hold for every input,
 * and every prefix of one: a count past one is a fault of lsc's. */
static bool within_bounds(const char *input_path, const lsc_decl *start, const lsc_counts *counts, size_t length) {
    const char *what = NULL;
    uint64_t count = 0, bound = 0;
    if (counts->memory > start->memory) {
        what = " bytes of memory, past lsc's bound of ", count = counts->memory, bound = start->memory;
    } else if (counts->window > start->window) {
        what = " bytes of window, past lsc's bound of ", count = counts->window, bound = start->window;
    } else if (counts->examined > start->examined) {
        what = " examinations of a byte, past lsc's bound of ", count = counts->examined, bound = start->examined;
    }
    if (what == NULL) return true;
    write_text(&out_stderr, "lsc: ");
    write_text(&out_stderr, input_path);
    write_text(&out_stderr, ": over its first ");
    write_u64(&out_stderr, length);
    write_text(&out_stderr, " bytes, the run used ");
    write_u64(&out_stderr, count);
    write_text(&out_stderr, what);
    write_u64(&out_stderr, bound);
    write_text(&out_stderr, "\n");
    return false;
}

/* "memory N of BOUND" and the rest: what a run used, against the bounds. */
static void write_counts(output *out, const lsc_decl *start, const lsc_counts *counts) {
    write_text(out, "memory ");
    write_u64(out, counts->memory);
    write_text(out, " of ");
    write_u64(out, start->memory);
    write_text(out, "\nwindow ");
    write_u64(out, counts->window);
    write_text(out, " of ");
    write_u64(out, start->window);
    write_text(out, "\nexamined ");
    write_u64(out, counts->examined);
    write_text(out, " of ");
    write_u64(out, start->examined);
    write_text(out, "\n");
}

/* The input --run reads: held, as files[] holds the sources, until lsc
 * exits, so that LeakSanitizer finds it reachable. volatile, because
 * nothing reads it back: gcc drops a static that's only written, store and
 * all, and the input would be reported as leaked. */
static const uint8_t *volatile run_input;

static int run_main(const lsc_program *program, const char *start_name, char **params, int param_count,
                    const char *input_path, bool split, bool counted, lsc_memory *memory) {
    const lsc_decl *start = NULL;
    for (uint32_t i = 0; i < program->decl_count; i++) {
        const lsc_decl *d = program->decls[i];
        if ((d->kind == LSC_D_UNIT || d->kind == LSC_D_PROTOCOL) && d->name.length == text_length(start_name)) {
            bool same = true;
            for (uint32_t k = 0; k < d->name.length && same; k++) same = d->name.data[k] == (uint8_t)start_name[k];
            if (same) start = d;
        }
    }
    if (start == NULL) {
        say(NULL, "no unit or protocol of that name to run", start_name);
        return 2;
    }
    lsc_arg args[64];
    uint32_t arg_count = 0;
    for (const lsc_param *p = start->params; p != NULL; p = p->next) {
        if (arg_count == 64) {
            say(NULL, "too many parameters to run", NULL);
            return 2;
        }
        const char *text = NULL;
        for (int i = 0; i < param_count; i++) {
            size_t k = 0;
            while (k < p->name.length && params[i][k] == (char)p->name.data[k]) k++;
            if (k == p->name.length && params[i][k] == '=') text = params[i] + k + 1;
        }
        if (text == NULL || !parse_arg(text, p, &args[arg_count], memory)) {
            write_text(&out_stderr, "lsc: ");
            write_bytes(&out_stderr, p->name.data, p->name.length);
            write_text(&out_stderr, text == NULL ? ": a parameter with no NAME=VALUE for it\n" : ": a value not of its type\n");
            return 2;
        }
        arg_count++;
    }
    if (param_count != (int)arg_count) {
        say(NULL, "a NAME=VALUE that names no parameter", NULL);
        return 2;
    }
    const uint8_t *input;
    size_t length;
    const char *why = NULL;
    if (!lsc_sys_read_file(input_path, &input, &length, &why)) {
        say(input_path, "can't read it", why);
        return 1;
    }
    run_input = input;

    collector all;
    lsc_fault fault;
    lsc_counts counts;
    if (run_once(program, start, args, arg_count, input, length, length, true, memory, &all, &fault, &counts,
                 counted) == 0) {
        say(input_path, fault.internal, NULL);
        return 1;
    }
    if (!within_bounds(input_path, start, &counts, length)) {
        return 1;
    }
    if (split) {
        /* Every prefix when there are few, the whole input too, not ended;
         * past that, about 4096 spread evenly, and every one near the end. */
        size_t step = length <= 4096 ? 1 : length / 4096 + 1;
        size_t mark = memory->used;
        for (size_t k = 0; k <= length; k += (k + 64 >= length ? 1 : step)) {
            collector part;
            lsc_fault part_fault;
            lsc_counts part_counts;
            if (run_once(program, start, args, arg_count, input, k, length, false, memory, &part, &part_fault,
                         &part_counts, false) == 0) {
                say(input_path, part_fault.internal, NULL);
                return 1;
            }
            if (!within_bounds(input_path, start, &part_counts, k)) {
                return 1;
            }
            if (!is_prefix(&part, &all)) {
                write_text(&out_stderr, "lsc: ");
                write_text(&out_stderr, input_path);
                write_text(&out_stderr, ": the first ");
                write_u32(&out_stderr, (uint32_t)k);
                write_text(&out_stderr, " bytes give events that aren't a prefix of the whole's:\n");
                write_events(&out_stderr, &part);
                write_text(&out_stderr, "lsc: the whole gives:\n");
                write_events(&out_stderr, &all);
                return 1;
            }
            memory->used = mark;
        }
    }
    write_events(&out_stdout, &all);
    if (counted) {
        write_counts(&out_stdout, start, &counts);
    }
    return 0;
}

/* The report: each unit's and protocol's bounds, as the generated header
 * will have them (docs/vm.md, Memory). */
static void write_report(output *out, const lsc_program *program) {
    for (uint32_t i = 0; i < program->decl_count; i++) {
        const lsc_decl *d = program->decls[i];
        if (d->kind != LSC_D_UNIT && d->kind != LSC_D_PROTOCOL) continue;
        if (d->term == NULL && d->body == NULL) continue;
        write_text(out, d->kind == LSC_D_UNIT ? "unit " : "protocol ");
        write_bytes(out, d->name.data, d->name.length);
        write_text(out, ": memory ");
        write_u64(out, d->memory);
        write_text(out, ", window ");
        write_u64(out, d->window);
        if (d->kind == LSC_D_PROTOCOL) {
            write_text(out, ", with room ");
            write_u64(out, d->room);
        }
        write_text(out, ", examined ");
        write_u64(out, d->examined);
        write_text(out, "\n");
    }
}

static const char usage[] =
    "usage: lsc [--tree | --types | --report | --code [--strip-names]] FORMAT.lss...\n"
    "       lsc --write [--out DIR] [--strip-names] FORMAT.lss...\n"
    "       lsc --run [--split] FORMAT.lss START [NAME=VALUE...] INPUT\n"
    "       lsc --counts FORMAT.lss START [NAME=VALUE...] INPUT\n"
    "\n"
    "Reads each format, and the files it imports, checks its names and types,\n"
    "lays out its values in C, checks its grammar and computes its bounds.\n"
    "Stops at the first error.\n"
    "  --tree    print each format's syntax tree, and check nothing\n"
    "  --types   print the C layout of each format's values\n"
    "  --report  print each unit's and protocol's bounds: the most memory and\n"
    "            window any input can make it use, and the most times it\n"
    "            examines a byte\n"
    "  --write   compile each format and write FORMAT.lsf, FORMAT.lsf.c and\n"
    "            FORMAT.h into DIR, or the current directory\n"
    "  --code    list each format's compiled code\n"
    "  --strip-names  with --write or --code, leave the names of units, rules,\n"
    "            types, fields and checks out of the compiled format, for tiny\n"
    "            builds: an error is then described by numbers\n"
    "  --run     run START, a unit or protocol, over the file INPUT with the\n"
    "            reference interpreter, and print its events; NAME=VALUE gives\n"
    "            each of START's parameters. A run that uses more than the\n"
    "            bounds is a fault of lsc's\n"
    "  --split   with --run, check that every prefix of INPUT gives a prefix of\n"
    "            the events, and keeps within the bounds\n"
    "  --counts  run START as --run does, and print how it ended and what it\n"
    "            used, against the bounds\n"
    "  --help    print this\n";

/* --- Writing: --write ----------------------------------------------------- */

/* Text collected in lsc's memory, for a file written whole. */
typedef struct {
    lsc_memory *memory;
    uint8_t    *data;
    size_t      size, room;
    bool        failed;
} text_file;

static void text_file_write(void *context, const uint8_t *bytes, size_t length) {
    text_file *t = context;
    if (t->failed) return;
    if (t->size + length > t->room) {
        size_t room = t->room == 0 ? 65536 : t->room;
        while (room < t->size + length) room *= 2;
        uint8_t *data = lsc_allocate(t->memory, room);
        if (data == NULL) {
            t->failed = true;
            return;
        }
        for (size_t i = 0; i < t->size; i++) data[i] = t->data[i];
        t->data = data;
        t->room = room;
    }
    for (size_t i = 0; i < length; i++) t->data[t->size++] = bytes[i];
}

/* DIR/<name><suffix>, written whole. */
static bool write_output(const char *dir, lsc_bytes name, const char *suffix, const void *bytes, size_t length) {
    char path[MAX_PATH];
    size_t n = 0, d = text_length(dir), s = text_length(suffix);
    if (d + 1 + name.length + s >= MAX_PATH) {
        say(dir, "a path too long to write", NULL);
        return false;
    }
    for (size_t i = 0; i < d; i++) path[n++] = dir[i];
    if (n > 0 && path[n - 1] != '/') path[n++] = '/';
    for (uint32_t i = 0; i < name.length; i++) path[n++] = (char)name.data[i];
    for (size_t i = 0; i < s; i++) path[n++] = suffix[i];
    path[n] = '\0';
    const char *why = NULL;
    if (!lsc_sys_write_file(path, bytes, length, &why)) {
        say(path, "can't write it", why);
        return false;
    }
    return true;
}

static bool write_format(const lsc_program *program, const lsc_compiled *compiled, const char *dir, lsc_memory *memory) {
    text_file header = { .memory = memory }, array = { .memory = memory };
    lsc_sink to_header = { text_file_write, &header }, to_array = { text_file_write, &array };
    lsc_write_header(program, compiled, &to_header);
    lsc_write_array(program, compiled, &to_array);
    if (header.failed || array.failed) {
        say(NULL, "out of memory: lsc ran out of the memory it was given, writing", NULL);
        return false;
    }
    return write_output(dir, program->name, ".lsf", compiled->bytes, compiled->size) &&
           write_output(dir, program->name, ".lsf.c", array.data, array.size) &&
           write_output(dir, program->name, ".h", header.data, header.size);
}

/* A format's C prefix: its file's name without the directory and .lss. */
static lsc_bytes format_name(const char *path) {
    size_t end = text_length(path), start = end;
    while (start > 0 && path[start - 1] != '/') {
        start--;
    }
    if (end - start > 4 && same_text(path + end - 4, ".lss")) {
        end -= 4;
    }
    return (lsc_bytes){ (const uint8_t *)path + start, (uint32_t)(end - start) };
}

int lsc_main(int argc, char **argv) {
    bool tree = false, types = false, report_bounds = false, run = false, split = false, counted = false;
    bool write = false, code = false, strip = false;
    const char *out_dir = NULL;
    int first = 1;
    while (first < argc && argv[first][0] == '-') {
        if (same_text(argv[first], "--write")) {
            write = true;
        } else if (same_text(argv[first], "--code")) {
            code = true;
        } else if (same_text(argv[first], "--strip-names")) {
            strip = true;
        } else if (same_text(argv[first], "--out") && first + 1 < argc) {
            out_dir = argv[++first];
        } else if (same_text(argv[first], "--tree")) {
            tree = true;
        } else if (same_text(argv[first], "--types")) {
            types = true;
        } else if (same_text(argv[first], "--report")) {
            report_bounds = true;
        } else if (same_text(argv[first], "--run")) {
            run = true;
        } else if (same_text(argv[first], "--counts")) {
            run = counted = true;
        } else if (same_text(argv[first], "--split")) {
            split = true;
        } else if (same_text(argv[first], "--help")) {
            write_text(&out_stdout, usage);
            flush(&out_stdout);
            return out_stdout.failed ? 1 : 0;
        } else if (same_text(argv[first], "--")) {
            first++;
            break;
        } else {
            say(NULL, "an unknown option; lsc --help lists them", NULL);
            write_text(&out_stderr, usage);
            flush(&out_stderr);
            return 2;
        }
        first++;
    }
    int modes = tree + types + report_bounds + run + write + code;
    if (first == argc || modes > 1 || (split && (!run || counted)) || (run && argc - first < 3) ||
        (out_dir != NULL && !write) || (strip && !write && !code)) {
        if (modes > 1) {
            say(NULL, "--tree, --types, --report, --write, --code and --run or --counts: one of them", NULL);
        } else if (out_dir != NULL && !write) {
            say(NULL, "--out goes with --write", NULL);
        } else if (strip && !write && !code) {
            say(NULL, "--strip-names goes with --write or --code", NULL);
        } else if (split && (!run || counted)) {
            say(NULL, "--split goes with --run", NULL);
        } else if (run && argc - first < 3) {
            say(NULL, counted ? "--counts needs a format, a unit or protocol, and an input"
                              : "--run needs a format, a unit or protocol, and an input", NULL);
        }
        write_text(&out_stderr, usage);
        flush(&out_stderr);
        return 2;
    }

    void *block = lsc_sys_memory(MEMORY_SIZE);
    if (block == NULL) {
        say(NULL, "can't map the memory it needs", NULL);
        flush(&out_stderr);
        return 1;
    }
    lsc_memory memory;
    lsc_memory_init(&memory, block, MEMORY_SIZE);

    int status = 0;
    lsc_sink sink = { sink_write, &out_stdout };
    int last = run ? first + 1 : argc;
    for (int i = first; i < last; i++) {
        /* Named as an import would name it, so a file named on the command
         * line and imported too is read once. */
        char path[MAX_PATH];
        if (!join_path("", (lsc_bytes){ (const uint8_t *)argv[i], (uint32_t)text_length(argv[i]) }, path)) {
            say(NULL, "a path too long to read", NULL);
            status = 1;
            break;
        }
        int index = load(path, NULL, &memory);
        if (index < 0) {
            status = 1;
            break;
        }
        if (tree) {
            lsc_dump(files[index].tree, &sink);
            continue;
        }
        lsc_program program = { .root = files[index].tree, .name = format_name(files[index].path) };
        lsc_error error;
        if (!lsc_check(&program, &memory, &error) || !lsc_layout(&program, &memory, &error) ||
            !lsc_analyze(&program, &memory, &error) || !lsc_bound(&program, &memory, &error)) {
            report(&error, NULL);
            status = 1;
            break;
        }
        if (types) {
            lsc_dump_layout(&program, &sink);
        }
        if (report_bounds) {
            write_report(&out_stdout, &program);
        }
        if (write || code) {
            lsc_compiled compiled;
            if (!lsc_lower(&program, &memory, &compiled, &error)) {
                if (error.pos.file < file_count) {
                    report(&error, NULL);
                } else {
                    say(files[index].path, error.message, NULL);
                }
                status = 1;
                break;
            }
            if (strip && !lsc_strip_names(&compiled, &memory)) {
                say(NULL, "out of memory: lsc ran out of the memory it was given, writing", NULL);
                status = 1;
                break;
            }
            if (code && !lsc_list_code(&compiled, &sink)) {
                say(files[index].path, "lsc can't read back the code it wrote: a fault of lsc's", NULL);
                status = 1;
                break;
            }
            if (write && !write_format(&program, &compiled, out_dir != NULL ? out_dir : ".", &memory)) {
                status = 1;
                break;
            }
        }
        if (run) {
            status = run_main(&program, argv[first + 1], argv + first + 2, argc - first - 3, argv[argc - 1], split,
                              counted, &memory);
        }
    }
    flush(&out_stdout);
    flush(&out_stderr);
    if (out_stdout.failed && status == 0) {
        status = 1;
    }
    return status;
}
