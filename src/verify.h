/*
 * verify.h — the verifier (docs/vm.md, The verifier; ROADMAP 2.2).
 *
 * Private to lightsift: ls_format_load runs it over a compiled format once,
 * before the engine runs any of it, and the tests run it directly. It is
 * freestanding: it takes its memory from the caller, and calls nothing but
 * the memset a compiler may emit, which liblightc.a (or the C library)
 * defines.
 */

#ifndef LIGHTSIFT_VERIFY_H
#define LIGHTSIFT_VERIFY_H

#include <lightc/types.h>
#include "../tools/lsc/lsf.h"

/* What rule 8 counts: the most of each of the engine's stacks a unit or a
 * protocol can use at once, in entries; the engine gives each its size. */
enum {
    LS_STACK_FRAMES,    /* call frames: the function's own, CALL, AS and RUN */
    LS_STACK_SLOTS,     /* 16-byte slots: expression values, parameters, protocol variables */
    LS_STACK_MARKS,
    LS_STACK_REGIONS,   /* REGION, SIZED, REGION_UNTIL, a unit's limit, AS's span */
    LS_STACK_DELIMS,    /* 768 bytes each: 256 of pattern and 256 two-byte entries */
    LS_STACK_LEVELS,    /* records and lists being built */
    LS_STACK_BLOCKS,    /* bodies open: a REP's count, a QUERY's place */
    LS_STACK_UNITS,     /* units bound in a protocol's open SCOPEs */
    LS_STACKS
};

typedef struct {
    uint32_t count[LS_STACKS];
} ls_verify_stacks;

/* Why a format was refused: docs/vm.md's rule, 1 to 11, or 0 when `work`
 * was too small; and the offset in the format it found wrong. */
typedef struct {
    uint32_t rule;
    uint32_t offset;
} ls_verify_error;

typedef struct {
    ls_verify_stacks  most;            /* out: the most of any unit or protocol */
    ls_verify_stacks *units;           /* in: room for unit_room, or NULL; out: one per UNIT record */
    ls_verify_stacks *protocols;       /* in: room for protocol_room, or NULL; out: one per PROTO record */
    uint64_t         *fewest;          /* in: room for unit_room, or NULL; out: the fewest bytes each unit consumes */
    uint32_t          unit_room, protocol_room;
    uint32_t          unit_count, protocol_count;   /* out */
    ls_verify_error   error;           /* out, when refused */
} ls_verify_result;

/* The format as ls_format_load keeps it in an ls_format, for the engine and
 * ls_error_describe (src/describe.c). */
#define SEAL 0x6c73666dU   /* set only once the verifier has accepted the bytes */

typedef struct {
    const uint8_t   *bytes;
    uint32_t         seal;
    uint32_t         off[LSF_SECTIONS + 1];     /* each section's offset */
    uint32_t         count[LSF_SECTIONS + 1];   /* and its records */
    ls_verify_stacks most;                      /* rule 8: the most entries of each stack anything uses */
    uint64_t         spare;                     /* twice the largest TYPE: see ls_unit_needs */
} format;

/* Memory that's always enough for a format of `size` bytes. */
#define LS_VERIFY_WORK(size) ((size_t)(size) * 3 + ((size_t)256 << 10))

/* Checks the compiled format `compiled`, `size` bytes, against docs/vm.md's
 * eleven rules, and computes rule 8's stacks into *result. Returns 0, or
 * LC_ERR_BADMSG when a rule refuses it, LC_ERR_INVAL when its layout id
 * isn't `layout_id`, LC_ERR_NOMEM when `work` is too small; result->error
 * says which rule, and where. */
[[nodiscard]]
lc_result ls_verify(const void *compiled, size_t size, uint64_t layout_id, void *work, size_t work_size,
                    ls_verify_result *result);

#endif /* LIGHTSIFT_VERIFY_H */
