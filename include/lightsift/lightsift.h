#ifndef LIGHTSIFT_H
#define LIGHTSIFT_H

/*
 * lightsift: formats described as data, parsed by one verified engine.
 *
 * DRAFT. This is the API that docs/ designs. ls_format_load, ls_unit_needs
 * and ls_parse are implemented (ROADMAP 3.1); nothing implements the rest
 * yet, and it will change until the engine is done (ROADMAP.md). It compiles
 * against lightc's headers, so programs can be written against it, as
 * examples/serve.c is.
 *
 * A program uses it in three steps:
 *
 *   1. Load a compiled format once: ls_format_load checks the array lsc
 *      wrote, which the program is built with, using the verifier, so
 *      nothing in it is trusted.
 *   2. Parse a stream with ls_start and ls_step, reading input straight into
 *      the room ls_input gives, or parse bytes already in memory with
 *      ls_parse.
 *   3. Read the values through the structs of the header lsc generated for
 *      the format.
 *
 * Nothing here makes a system call, allocates, or calls code of the
 * program's: the program gives the engine all the memory it uses
 * (docs/guarantees.md, G1).
 */

#include <lightc/types.h>
#include <lightc/format.h>
#include <stdbool.h>

/* --- Bytes ---------------------------------------------------------------- */

/* A span: `length` bytes at `data`. Spans in values point into the input. */
typedef struct {
    const uint8_t *data;
    size_t         length;
} ls_bytes;

/* Room for input: where the next bytes go, and how many fit. */
typedef struct {
    uint8_t *data;
    size_t   length;
} ls_space;

/* No unit, rule or check: the value of ls_error's fields that don't apply. */
#define LS_NONE UINT32_MAX

/* --- Arguments ------------------------------------------------------------ */

/* The type of an argument: ls_arg's kind. */
enum {
    LS_ARG_U64 = 1,
    LS_ARG_I64,
    LS_ARG_BOOL,
    LS_ARG_BYTES,
};

/* An argument for a parameter of the unit or protocol a parse starts with,
 * such as the boundary of a MIME multipart. Arguments come in the order the
 * format declares the parameters, and each must have its parameter's type.
 * Bytes are copied into the engine's memory, so they needn't outlive the
 * call that passes them. */
typedef struct {
    uint32_t kind;       /* LS_ARG_* */
    uint32_t _reserved;
    union {
        uint64_t u64;
        int64_t  i64;
        bool     boolean;
        ls_bytes bytes;
    };
} ls_arg;

/* --- Compiled formats ----------------------------------------------------- */

/* A compiled format the verifier has accepted. Its contents are private. It
 * points into the compiled bytes given to ls_format_load, which must outlive
 * it. Once loaded it is only read, so threads can share it. */
typedef struct {
    uint64_t _private[24];
} ls_format;

/* Memory that's always enough for ls_format_load to check a compiled
 * format of `size` bytes. */
#define LS_FORMAT_WORK(size) ((size_t)(size) * 3 + ((size_t)256 << 10))

/* Check `size` bytes of a compiled format with the verifier and make
 * `format` ready to use. `layout_id` is the <FORMAT>_LAYOUT_ID of the
 * generated header the program was built with, so that its structs describe
 * the values this format produces. The verifier works in the `work_size`
 * bytes at `work`, which are free again once this returns; LS_FORMAT_WORK
 * is always enough. Gives LC_ERR_BADMSG when the verifier refuses the
 * bytes, LC_ERR_INVAL when the layout ids differ, and LC_ERR_NOMEM when
 * `work` is too small. */
[[nodiscard]]
lc_result ls_format_load(ls_format *format, const void *compiled, size_t size,
                         uint64_t layout_id, void *work, size_t work_size);

/* The most memory and window a unit or protocol can need: what ls_start and
 * ls_parse must be given so that no input fails with LS_REASON_MEMORY. */
typedef struct {
    size_t memory;
    size_t window;   /* 0 for a unit parsed by ls_parse */
} ls_needs;

/* What `unit` of `format` needs at most, for ls_parse. Gives LC_ERR_INVAL
 * for a unit that doesn't exist. */
[[nodiscard]]
lc_result ls_unit_needs(const ls_format *format, uint32_t unit, ls_needs *needs);

/* What `protocol` of `format` needs at most, for ls_start. Gives
 * LC_ERR_INVAL for a protocol that doesn't exist. */
[[nodiscard]]
lc_result ls_protocol_needs(const ls_format *format, uint32_t protocol,
                            ls_needs *needs);

/* --- Errors ---------------------------------------------------------------- */

/* Why a parse failed: ls_error's reason. */
enum {
    LS_REASON_MISMATCH = 1,  /* a byte the format doesn't allow there */
    LS_REASON_TRUNCATED,     /* the input ended inside a unit */
    LS_REASON_LIMIT,         /* a unit longer than its limit, or than the window */
    LS_REASON_COUNT,         /* more repetitions than the format allows */
    LS_REASON_REGION,        /* a length past its enclosing region, or bytes left over in one */
    LS_REASON_CHECK,         /* a check that failed, or an element or arm that isn't there */
    LS_REASON_ARITH,         /* arithmetic that overflowed or divided by zero, a number past 2^64-1 */
    LS_REASON_DEPTH,         /* nesting deeper than the unit's depth */
    LS_REASON_MEMORY,        /* the memory given ran out */
};

/* What went wrong, and where. */
typedef struct {
    int32_t  error;      /* LC_ERR_BADMSG; LC_ERR_MSGSIZE for LIMIT and COUNT; LC_ERR_NOMEM for MEMORY; 0 for none */
    uint32_t reason;     /* LS_REASON_* */
    uint64_t offset;     /* the offset in the input of the byte where it was found */
    uint32_t unit;       /* the unit being parsed, or LS_NONE in a protocol statement */
    uint32_t rule;       /* the rule being parsed, or LS_NONE */
    uint32_t check;      /* for LS_REASON_CHECK, the check, let or query; LS_NONE otherwise */
    uint32_t _reserved;
} ls_error;

/* Add a line that says what `error` is to `out`, naming its unit, rule and
 * check when the compiled format kept their names, and giving their numbers
 * when it didn't. */
void ls_error_describe(const ls_format *format, const ls_error *error, lc_format *out);

/* --- Parsing a stream ----------------------------------------------------- */

/* What ls_step stopped for: ls_event's kind. */
enum {
    LS_NEED_INPUT = 1,  /* read into ls_input's room and ls_commit, or ls_finish_input */
    LS_VALUE,           /* a unit's value, from `deliver` */
    LS_DATA,            /* streamed bytes, from `data` */
    LS_SIGNAL,          /* a `signal` of the protocol */
    LS_RELEASE,         /* a delivered value whose block has ended: don't use it after this */
    LS_DONE,            /* the protocol has ended, and so has the input */
    LS_ERROR,           /* the parse failed: see ls_last_error */
};

/* One event of a parse. */
typedef struct {
    uint32_t    kind;    /* LS_NEED_INPUT ... LS_ERROR */
    uint32_t    id;      /* LS_VALUE, LS_RELEASE: the unit. LS_SIGNAL: the signal */
    const void *value;   /* LS_VALUE, LS_RELEASE: the value, a struct of the generated header */
    ls_bytes    data;    /* LS_DATA: the bytes, valid until the next ls_step */
} ls_event;

/* The state of one parse of a stream. Its contents are private, and it
 * holds no pointer into the C stack, so it can be moved between calls. */
typedef struct {
    uint64_t _private[48];
} ls_state;

/* Start parsing a stream with `protocol` of `format`, passing the
 * `arg_count` arguments at `args` (NULL and 0 for a protocol without
 * parameters). The engine keeps its stacks, the values it builds and copies
 * of the byte arguments in the `memory_size` bytes at `memory`, and the
 * input in the `window_size` bytes at `window`. Both stay the engine's
 * until the parse is done with. ls_protocol_needs gives how much of each is
 * enough for any input, to which the memory adds the byte arguments'
 * lengths. Gives LC_ERR_INVAL for a protocol that doesn't exist or
 * arguments that don't match its parameters, and LC_ERR_NOMEM when the
 * memory can't hold the engine's stacks, which the verifier sized. */
[[nodiscard]]
lc_result ls_start(ls_state *state, const ls_format *format, uint32_t protocol,
                   const ls_arg *args, uint32_t arg_count,
                   void *memory, size_t memory_size,
                   uint8_t *window, size_t window_size);

/* The room in the window for the next bytes of input: read(2), recv or
 * lio_read straight into it, then call ls_commit. It is empty only while a
 * unit fills the whole window, which then fails with LS_REASON_LIMIT. */
ls_space ls_input(ls_state *state);

/* Say that `count` bytes, at most the length ls_input gave, were written at
 * the start of its room. */
void ls_commit(ls_state *state, size_t count);

/* Copy as many of the `length` bytes at `bytes` as fit into the window and
 * commit them, returning how many that was. For input that is already in
 * memory elsewhere, and for tests that feed one byte at a time. */
size_t ls_feed(ls_state *state, const void *bytes, size_t length);

/* Say that the input has ended: no bytes will follow those committed. */
void ls_finish_input(ls_state *state);

/* Run the parse until the next event. After LS_DONE it returns LS_DONE
 * again, and after LS_ERROR, LS_ERROR (docs/guarantees.md, G7). */
[[nodiscard]]
ls_event ls_step(ls_state *state);

/* The error that LS_ERROR reported, or one whose .error is 0. */
[[nodiscard]]
ls_error ls_last_error(const ls_state *state);

/* --- Parsing bytes in memory ---------------------------------------------- */

/* Parse the `length` bytes at `bytes` as one `unit` of `format`, which must
 * use every byte, passing the `arg_count` arguments at `args` (NULL and 0
 * for a unit without parameters). The value and its lists go in the
 * `memory_size` bytes at `memory`, and its spans point into `bytes`; both
 * must outlive the value. On success .value points to the value, a struct
 * of the generated header. On failure .error is that of *error, which says
 * what went wrong, and LC_ERR_INVAL means a unit that doesn't exist or
 * arguments that don't match its parameters. */
[[nodiscard]]
lc_result_ptr ls_parse(const ls_format *format, uint32_t unit,
                       const ls_arg *args, uint32_t arg_count,
                       const uint8_t *bytes, size_t length,
                       void *memory, size_t memory_size, ls_error *error);

/* --- Emitting (a later phase: docs/design.md, "Bytes back out") ----------- */

/* Write `value`, a value of `unit`, as bytes into the `capacity` bytes at
 * `buffer`, with the `arg_count` arguments at `args` for the unit's
 * parameters, checking it as a parse would: classes, ranges, lengths and
 * checks. The engine uses the `memory_size` bytes at `memory` for its
 * stacks. Gives the number of bytes written; LC_ERR_BADMSG when the value
 * breaks the format, with *error saying where; and LC_ERR_NOSPC when it
 * doesn't fit. */
[[nodiscard]]
lc_result ls_emit(const ls_format *format, uint32_t unit,
                  const ls_arg *args, uint32_t arg_count, const void *value,
                  uint8_t *buffer, size_t capacity,
                  void *memory, size_t memory_size, ls_error *error);

#endif /* LIGHTSIFT_H */
