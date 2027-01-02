/*
 * lsf.h — the compiled format's bytes (docs/vm.md, The compiled format and
 * Instructions), as lsc writes them and lists them back.
 *
 * Every number here is part of the format: the verifier (ROADMAP 2.2) and
 * the engine (Phase 3) read the same. Integers are little-endian, records
 * have no padding the compiler chooses, and every offset in a record is
 * from the start of its section unless it says otherwise.
 */

#ifndef LSC_LSF_H
#define LSC_LSF_H

#include <stdint.h>

/* --- The header and the section table ------------------------------------- */

#define LSF_MAGIC         "LSF\x01"
#define LSF_VERSION       1
#define LSF_FLAG_NAMES    1u        /* the NAME section is present */
#define LSF_HEADER_SIZE   32
#define LSF_SECTIONS      12
#define LSF_MAX_SIZE      (16u << 20)

/* Sections, in the order of the section table, each 4-byte aligned. */
enum {
    LSF_CODE = 1,     /* the instructions, record size 1 */
    LSF_FUNC,         /* lsf_func */
    LSF_UNIT,         /* lsf_unit */
    LSF_PROTO,        /* lsf_proto */
    LSF_TYPE,         /* lsf_type */
    LSF_FIELD,        /* lsf_field */
    LSF_CLASS,        /* 32-byte bitmaps, bit b of byte b / 8 for byte b */
    LSF_LIT,          /* lsf_lit records, then their bytes */
    LSF_TABLE,        /* 256-byte records: dispatch tables, and crc models */
    LSF_KEYS,         /* u64 records: each key list is its count, then its keys */
    LSF_CHECK,        /* lsf_check */
    LSF_NAME,         /* names, record size 1: see below */
};

/* NAME: the names the records' `name` fields give, each a length byte, 1
 * to 255, then that many bytes of [A-Za-z0-9_], the first not a digit
 * (docs/language.md's names, and lsc's has_x, tag, has and value). A
 * `name` field is the offset of a name's length byte from the start of
 * NAME, or LSF_NONE32. With LSF_FLAG_NAMES clear (lsc --strip-names) NAME
 * is empty and every `name` field is LSF_NONE32: the rest is byte for byte
 * what lsc writes with the names. */

/* "No index" in a u16, u32 or u64 operand or field. */
#define LSF_NONE16 0xffffu
#define LSF_NONE32 0xffffffffu

/* FUNC: one per function: u32 code (from the start of CODE), u32 size,
 * u32 name, u16 frame, u16 result_type, u16 id, u8 kind, u8 result,
 * u8 result_kind, u8 0, u16 0. The function's last instruction is RET.
 * `frame` is the TYPE (kind FRAME) of its parameters, or LSF_NONE16. What
 * it leaves is `result`:
 *   NONE     nothing;
 *   PUSH     one value on the expression stack, of FIELD kind
 *            `result_kind`, and for a list its TYPE in `result_type`;
 *   CURRENT  it builds the current record, of TYPE `result_type`;
 *   OPTIONAL it builds an optional held by the current record: `result_type`
 *            is its presence FIELD, and the value is the FIELD after it.
 * `id` is the rule's, unit's or protocol's number among the format's
 * rules, units or protocols, which ls_error names; an `as` has none.
 * A rule has one function for each set of constant arguments and each
 * `result` it's called for. */
enum { LSF_FN_RULE = 1, LSF_FN_UNIT, LSF_FN_PROTOCOL, LSF_FN_AS };
enum { LSF_RESULT_NONE = 0, LSF_RESULT_PUSH, LSF_RESULT_CURRENT, LSF_RESULT_OPTIONAL };
#define LSF_FUNC_SIZE 24

/* UNIT: u32 func, u32 skip_func (the function `skip u` runs: the value is
 * dropped, not built), u32 type (its value's TYPE, LSF_NONE32 for none),
 * u32 name, u64 limit, u64 memory, u32 depth (0: none), u32 0. */
#define LSF_UNIT_SIZE 40

/* PROTO: u32 func, u32 vars (TYPE of kind FRAME: its integer variables, or
 * LSF_NONE32), u32 depth (0: none), u32 name, u64 memory, u64 window. */
#define LSF_PROTO_SIZE 32

/* TYPE: u8 kind, u8 0, u16 align, u32 size, u32 first field, u32 field
 * count, u32 name. A RECORD's fields are its members in order, an optional
 * member as its presence flag and then its value. A VARIANT's are its tag,
 * then one per arm in order, kind NONE for an arm with no value, so arm k
 * is field first + 1 + k. An OPTIONAL's are its presence flag and its
 * value; a LIST's, its element at offset 0. A FRAME is a function's
 * parameters, or a protocol's variables: field i at offset 16 i. */
enum { LSF_T_RECORD = 1, LSF_T_LIST, LSF_T_VARIANT, LSF_T_OPTIONAL, LSF_T_FRAME };
#define LSF_TYPE_SIZE 20

/* FIELD: u32 offset, u8 kind, u8 0, u16 type, u32 name. `type` is the TYPE
 * of a LIST, INLINE, POINTER or OPTIONAL field, and for a PRESENCE flag the
 * FIELD of the value it says is there. */
enum {
    LSF_K_NONE = 0,
    LSF_K_U8, LSF_K_U16, LSF_K_U32, LSF_K_U64,
    LSF_K_I8, LSF_K_I16, LSF_K_I32, LSF_K_I64,
    LSF_K_F32, LSF_K_F64,
    LSF_K_BOOL,
    LSF_K_SPAN,
    LSF_K_LIST,
    LSF_K_INLINE,     /* a record, variant or optional held whole */
    LSF_K_POINTER,    /* one held by pointer, placed where it starts */
    LSF_K_TAG,
    LSF_K_PRESENCE,
    LSF_K_OPTIONAL,   /* a FRAME's: an optional value, as the expression stack holds it */
};
#define LSF_FIELD_SIZE 12

/* LIT: { u32 offset, u32 length, u32 flags } per literal, the offset from
 * the start of LIT, then the bytes. */
#define LSF_LIT_SIZE   12
#define LSF_LIT_ICASE  1u

/* TABLE: a dispatch table is one record, a branch number per byte, 0xff for
 * none. A crc model is nine: the first { u8 width, u8 reflect_in, u8
 * reflect_out, u8 0, u32 0, u64 init, u64 xor_out, u64 poly } and zeros, then its 256
 * u64 entries (docs/vm.md, CRC). */
#define LSF_TABLE_SIZE 256

/* CHECK: one per check, let and query whose code can fail with CHECK:
 * u8 kind, u8 0, u16 id (the header's <FORMAT>_CHECK_ number for a named
 * check, else LSF_NONE16), u32 name (a check's or let's, or LSF_NONE32),
 * u32 line (where it's written), u32 code_from, u32 code_to (from the start
 * of CODE: an error in those bytes, outside the ranges inside them, is
 * this one's). */
enum { LSF_C_CHECK = 1, LSF_C_UNNAMED, LSF_C_LET };
#define LSF_CHECK_SIZE 20

/* --- Instructions -------------------------------------------------------------- */

/* The instructions are docs/vm.md's, with these operands (the X list below
 * gives their widths), and no others: what the language needs beyond the
 * list in docs/vm.md is folded into operands, not opcodes.
 *
 *   REP go more min max {body}    min..max times while the next byte is in
 *                                 `go`; at max with the next byte in `more`,
 *                                 COUNT. min = LSF_COUNT_POP: exactly the
 *                                 count popped (vm.md's REP_N); 0..1 is an
 *                                 optional (vm.md's OPT).
 *   SCAN class more min max       the same over bytes of `class`; the POP
 *                                 count is vm.md's SCAN_N.
 *   SCAN_SET class more min max f MARK SCAN SPAN SET f.
 *   NUM base more min max         digits; min = LSF_COUNT_POP as for REP.
 *   INT kind                      LSF_INT_* format and LSF_ORDER_*; POP
 *                                 pops the order (vm.md's INT_BY, FLOAT,
 *                                 FLOAT_BY).
 *   ALT table n at_end depth {n}  looks at the byte `depth` past here,
 *                                 consuming nothing: each branch matches
 *                                 its alternative from its start.
 *   SWITCH keys n default {n+1}   KEYS record `keys` is n, then n sorted
 *                                 keys; body n is the default's, run only
 *                                 when `default` is 1, else MISMATCH.
 *   IF {then} {else}, LOOP {body}, BREAK n (leaves n bodies, the last a
 *                                 LOOP's), SCOPE n {body}, QUERY kind
 *                                 {pred}, FOLD {step}, RUN_UNTIL p {delim}:
 *                                 the delimiter is worked out in the body,
 *                                 after the run's depth is checked.
 *   CONST type value; ADD..SHR, NEG, MIN, MAX, EQ..GE type: LSF_V_*. EQ and
 *                                 NE of LSF_V_SPAN_ICASE are vm.md's IEQ.
 *   EQ_LIT lit                    a literal with LSF_LIT_ICASE is IEQ_LIT.
 *   UNIQUE field icase            field LSF_IT for the element itself;
 *                                 icase 1 is IUNIQUE.
 *   GET depth field               depth levels out: records, elements and
 *                                 INTO fields open in this function.
 *   MATCHED depth                 the span from the MARK `depth` marks out,
 *                                 in this function, to here.
 *   AS f                          pops f's arguments and a span, runs f over
 *                                 the span; a RESULT_CURRENT f builds in a
 *                                 frame AS opens, and AS pushes a pointer
 *                                 to it, kept until the expression is done.
 *   PAD n byte, ALIGN n byte      n = 0 pops it; byte LSF_ANY_BYTE is any.
 *   SIZED kind min max            kind as INT's, unsigned, no POP.
 *   UNIT u var in, DISCARD u in   in = 1 pops a length first: `in[n] u`,
 *                                 whose LIMIT and REGION are the unit's.
 *   CHECK c                       c a CHECK record.
 *   TAG field tag; IS tag; ARM tag tag is the arm's number.
 *   PRESENT field                 sets the presence flag `field`.
 */

/* Operand types, in the order an instruction has them. */
enum {
    LSF_O_U8 = 1, LSF_O_U16, LSF_O_U32, LSF_O_U64,
    LSF_O_BODY,       /* u32: the length of one body, END included */
    LSF_O_BODIES,     /* u32 lengths, as many as the operand before says: ALT */
    LSF_O_BODIES1,    /* the same plus one: SWITCH */
};

/* Types an operand carries for arithmetic and comparisons. */
enum { LSF_V_U64 = 1, LSF_V_I64, LSF_V_BOOL, LSF_V_SPAN, LSF_V_SPAN_ICASE };

/* INT's kind: bits 0-3 the width in bytes (1, 2, 3, 4 or 8), bits 4-5 the
 * format, bits 6-7 the byte order; LSF_ORDER_POP pops it (1 little, 2 big,
 * else CHECK). */
enum { LSF_INT_UNSIGNED = 0, LSF_INT_SIGNED = 1, LSF_INT_FLOAT = 2 };
enum { LSF_ORDER_ONE = 0, LSF_ORDER_BIG = 1, LSF_ORDER_LITTLE = 2, LSF_ORDER_POP = 3 };

/* REP, SCAN and NUM: a max of LSF_NONE32 is none; a min of LSF_NONE32
 * pops the count, exactly that many. */
#define LSF_COUNT_POP LSF_NONE32

/* PAD and ALIGN: a multiple of 0 pops it; a byte of 256 is any byte. */
#define LSF_ANY_BYTE 256

/* QUERY's kinds. */
enum { LSF_Q_COUNT = 1, LSF_Q_ANY, LSF_Q_ALL, LSF_Q_FIND };

/* UNIQUE's field for `it`. */
#define LSF_IT LSF_NONE16

#define LSF_OPS(X) \
    /* control */ \
    X(END,          "")      X(CALL,        "h")     X(PARAM,       "b")     X(RET,          "") \
    X(REP,          "hhwwB") X(ALT,         "hbbhN") X(SWITCH,      "whbM")  X(IF,           "BB") \
    X(LOOP,         "B")     X(BREAK,       "b")     X(CHECK,       "h") \
    /* input */ \
    X(LIT,          "h")     X(SCAN,        "hhww")  X(NUM,         "bhww")  X(INT,          "b") \
    X(BYTES,        "")      X(REST,        "")      X(MARK,        "")      X(SPAN,         "") \
    X(SKIP,         "")      X(PAD,         "wh")    X(REGION,      "")      X(REGION_END,   "") \
    X(SIZED,        "bqq")   X(AT_END,      "")      X(AS,          "h")     X(DELIM,        "b") \
    X(UNTIL,        "")      X(REGION_UNTIL, "") \
    /* building values */ \
    X(PLACE,        "h")     X(FRAME,       "h")     X(SET,         "h")     X(GET,          "bh") \
    X(TAG,          "hh")    X(PRESENT,     "h")     X(INTO,        "h")     X(OUT,          "") \
    X(LIST,         "h")     X(ELEM,        "")      X(ELEM_END,    "")      X(LIST_END,     "") \
    /* expressions */ \
    X(CONST,        "bq")    X(DROP,        "")      X(ADD,         "b")     X(SUB,          "b") \
    X(MUL,          "b")     X(DIV,         "b")     X(MOD,         "b")     X(NEG,          "b") \
    X(AND,          "b")     X(SHL,         "b")     X(SHR,         "b")     X(SIGNED,       "") \
    X(UNSIGNED,     "")      X(EQ,          "b")     X(NE,          "b")     X(LT,           "b") \
    X(LE,           "b")     X(GT,          "b")     X(GE,          "b")     X(NOT,          "") \
    X(LIT_SPAN,     "h")     X(EQ_LIT,      "h")     X(IN_CLASS,    "h")     X(MIN,          "b") \
    X(MAX,          "b")     X(LENGTH,      "")      X(BYTE_AT,     "")      X(COUNT,        "") \
    X(AT,           "")      X(FIRST,       "")      X(LAST,        "")      X(FIELD,        "h") \
    X(QUERY,        "bB")    X(IT,          "")      X(UNIQUE,      "hb")    X(LTRIM,        "h") \
    X(RTRIM,        "h")     X(FOLD,        "B")     X(ACC,         "")      X(INDEX,        "") \
    X(CRC,          "h")     X(MATCHED,     "b")     X(LEFT,        "")      X(IS,           "h") \
    X(ARM,          "h")     X(HAS,         "")      X(VALUE_OF,    "") \
    /* protocols */ \
    X(SCOPE,        "bB")    X(UNIT,        "hbb")   X(DISCARD,     "hb")    X(DELIVER,      "b") \
    X(UREF,         "b")     X(DATA,        "")      X(DATA_TO_END, "")      X(DATA_UNTIL,   "") \
    X(SKIP_UNTIL,   "")      X(SKIP_TO_END, "")      X(RUN,         "h")     X(RUN_UNTIL,    "hB") \
    X(SIGNAL,       "h")     X(MORE,        "")      X(ALIGN,       "wh")    X(VGET,         "b") \
    X(VSET,         "b")     X(EXPECT_END,  "") \
    /* fused: MARK SCAN SPAN SET */ \
    X(SCAN_SET,     "hhwwh")

enum {
#define LSF_ENUM(name, operands) LSF_OP_##name,
    LSF_OPS(LSF_ENUM)
#undef LSF_ENUM
    LSF_OPCODES
};

/* Each opcode's name and operands: b u8, h u16, w u32, q u64, B a body's
 * length, N as many body lengths as the u8 before, M one more than the u16
 * two before (SWITCH's n). */
typedef struct {
    const char *name;
    const char *operands;
} lsf_op_info;

extern const lsf_op_info lsf_ops[LSF_OPCODES];

#endif /* LSC_LSF_H */
