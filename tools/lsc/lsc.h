/*
 * lsc — the compiler of LSS, lightsift's description language.
 *
 * This header is lsc's library: everything but its main. Like the verifier
 * and the engine, the library takes all its memory from the caller and calls
 * no function of liblightc.a, so it compiles hosted too and the fuzzers can
 * link it (docs/design.md, D10). It includes nothing but the compiler's
 * freestanding headers. Only main.c reads and writes files, through sys.h.
 *
 * What exists so far is ROADMAP 1.1 to 1.5. lsc_parse reads one file into
 * a tree, or stops at the first error. lsc_check resolves a program's
 * names, gives every term its kind and type and refuses what the language
 * does about names and types; lsc_layout lays out the C types its units
 * need; lsc_analyze checks that the grammar decides by the next token and
 * always makes progress, and builds the alternations' dispatches;
 * lsc_bound bounds what each unit and protocol can use. lsc_run, the
 * reference interpreter, runs a program over an input, and counts what it
 * uses against those bounds. docs/language.md is the language they read;
 * where the two disagree, the reference decides.
 */

#ifndef LSC_H
#define LSC_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* --- Memory --------------------------------------------------------------- */

/* All of lsc's memory: one block from the caller, handed out in order and
 * never freed. Running out is an error like any other, reported where it
 * happened. */
typedef struct {
    uint8_t *base;
    size_t   size;
    size_t   used;
} lsc_memory;

/* Use the `size` bytes at `base`, which must stay valid as long as anything
 * allocated from them is used. */
static inline void lsc_memory_init(lsc_memory *memory, void *base, size_t size) {
    memory->base = (uint8_t *)base;
    memory->size = size;
    memory->used = 0;
}

/* `size` bytes, zeroed and aligned to 8, or NULL when there is no room. */
void *lsc_allocate(lsc_memory *memory, size_t size);

/* --- Sources and errors ---------------------------------------------------- */

/* A file's text, as read. `id` tells the files of one compile apart. */
typedef struct {
    const char    *path;
    const uint8_t *text;
    uint32_t       length;
    uint32_t       id;
} lsc_source;

/* The longest source lsc reads: offsets are 32 bits, with room to spare. */
#define LSC_MAX_SOURCE (16u << 20)

/* A place in a source: the file's id and the byte offset in it. */
typedef struct {
    uint32_t file;
    uint32_t offset;
} lsc_pos;

/* The file of what no file declares, such as the predefined names. */
#define LSC_NO_FILE UINT32_MAX

/* An error: where it is, how many bytes of the source it covers (0 at the
 * end of a file), and what's wrong, as text that needs nothing added. A
 * note, when `note` isn't NULL, points at a second place, such as the first
 * declaration of a name declared twice. */
typedef struct {
    lsc_pos     pos;
    uint32_t    length;
    const char *message;
    lsc_pos     note_pos;
    uint32_t    note_length;
    const char *note;
} lsc_error;

/* --- The syntax tree ------------------------------------------------------- */

/* Bytes: a name or a literal's bytes. Names point into the source; a
 * literal's bytes are decoded, in lsc's memory. */
typedef struct {
    const uint8_t *data;
    uint32_t       length;
} lsc_bytes;

/* A set of bytes, bit b of bits[b / 64] for byte b. */
typedef struct {
    uint64_t bits[4];
} lsc_byteset;

static inline void lsc_byteset_add(lsc_byteset *set, unsigned byte) {
    set->bits[byte >> 6] |= (uint64_t)1 << (byte & 63);
}

static inline bool lsc_byteset_has(const lsc_byteset *set, unsigned byte) {
    return (set->bits[byte >> 6] >> (byte & 63)) & 1;
}

/* The tokens a decision looks at: the 256 bytes, and the end of the region,
 * which LSC_TOKEN_END stands for. */
#define LSC_TOKEN_END 256u

typedef struct {
    lsc_byteset bytes;
    bool        end;
} lsc_tokens;

static inline bool lsc_tokens_has(const lsc_tokens *set, unsigned token) {
    return token == LSC_TOKEN_END ? set->end : lsc_byteset_has(&set->bytes, token);
}

/* How an alternation or a choice decides (docs/language.md, Repetition,
 * choice and determinism): by the next token, once it has matched the
 * literal bytes its alternatives start with in common. Node 0 is where the
 * decision starts, and every node is reached after `depth` such bytes. An
 * entry of `next` is an alternative's index, which goes on from there,
 * at byte `depth` of its literal or after it; LSC_DISPATCH_NODE | k, which
 * consumes the byte and goes to node k; or LSC_DISPATCH_NONE, a
 * MISMATCH. A token no alternative takes goes to the one there that can be
 * nothing, if there is one, so that what comes after fails on it. */
#define LSC_DISPATCH_NONE UINT32_MAX
#define LSC_DISPATCH_NODE 0x80000000u

typedef struct {
    uint32_t depth;
    uint32_t next[257];      /* by token */
} lsc_dispatch_node;

typedef struct {
    uint32_t           count;
    lsc_dispatch_node *nodes;
} lsc_dispatch;

/* The fewest bytes a term that can never match consumes. */
#define LSC_NEVER UINT64_MAX

typedef struct lsc_expr lsc_expr;
typedef struct lsc_term lsc_term;
typedef struct lsc_type lsc_type;
typedef struct lsc_decl lsc_decl;
typedef struct lsc_member lsc_member;

/* A list of expressions: arguments, delimiters, the keys of a match arm. */
typedef struct lsc_expr_list {
    struct lsc_expr_list *next;
    lsc_expr             *expr;
    lsc_expr             *where;   /* a call's `l where p`, or NULL */
} lsc_expr_list;

/* The number types: u8 to f64le, and the forms with a byte order read at
 * run time, u16(o) to f64(o). */
typedef enum {
    LSC_ORDER_NONE,      /* one byte: u8, i8 */
    LSC_ORDER_BIG,
    LSC_ORDER_LITTLE,
    LSC_ORDER_RUNTIME,   /* u32(o): the order is an expression */
} lsc_order;

typedef enum {
    LSC_NUMBER_UNSIGNED,
    LSC_NUMBER_SIGNED,
    LSC_NUMBER_FLOAT,
} lsc_number_format;

typedef struct {
    uint8_t width;       /* bytes: 1, 2, 3, 4 or 8 */
    uint8_t format;      /* lsc_number_format */
    uint8_t order;       /* lsc_order */
} lsc_number;

/* --- Expressions --- */

typedef enum {
    LSC_E_INT,           /* value; `is_char` for 'x' */
    LSC_E_STRING,        /* bytes */
    LSC_E_BOOL,          /* value: 0 or 1 */
    LSC_E_NAME,          /* name */
    LSC_E_IT,
    LSC_E_ACC,
    LSC_E_INDEX,
    LSC_E_MATCHED,
    LSC_E_LEFT,
    LSC_E_MORE,
    LSC_E_CLASS,         /* class: a [...] literal, for `in` and the trims */
    LSC_E_UNARY,         /* op, a */
    LSC_E_BINARY,        /* op, a, b */
    LSC_E_IF,            /* a: the condition, b: then, c: else */
    LSC_E_CALL,          /* name, args */
    LSC_E_FIELD,         /* a.name */
    LSC_E_SUBSCRIPT,     /* a[b] */
    LSC_E_AS,            /* a as term */
    LSC_E_IS,            /* a is name */
    LSC_E_IN,            /* a in class, or a in name */
} lsc_expr_kind;

typedef enum {
    LSC_OP_NEG, LSC_OP_NOT,
    LSC_OP_OR, LSC_OP_AND,
    LSC_OP_EQ, LSC_OP_NE, LSC_OP_IEQ,
    LSC_OP_LT, LSC_OP_LE, LSC_OP_GT, LSC_OP_GE,
    LSC_OP_ADD, LSC_OP_SUB, LSC_OP_MUL, LSC_OP_DIV, LSC_OP_MOD,
    LSC_OP_AND_BITS, LSC_OP_SHL, LSC_OP_SHR, LSC_OP_POW,
} lsc_op;

struct lsc_expr {
    uint8_t        kind;     /* lsc_expr_kind */
    uint8_t        op;       /* lsc_op */
    bool           is_char;
    lsc_pos        pos;
    uint64_t       value;
    lsc_bytes      name;     /* a name, a field, a tag, a built-in's name */
    lsc_bytes      bytes;    /* a string's bytes */
    lsc_byteset    class;
    lsc_expr      *a, *b, *c;
    lsc_term      *term;     /* `as` */
    lsc_expr_list *args;

    /* Set by lsc_check. */
    lsc_type       *type;     /* NULL for a name that isn't a value, such as an enum's */
    lsc_decl       *decl;     /* a global name's declaration */
    struct lsc_param *param;  /* a parameter's */
    lsc_member     *member;   /* a field's, let's or tag's: a name's, or .name's */
    bool            is_const; /* its value is known: folded, or bytes for a span */
    bool            is_fixed; /* known once each call's constant arguments are */
    bool            flexible; /* an integer constant that takes the other operand's type */
    uint64_t        folded;   /* a constant's value: an integer's bits, or a bool */
};

/* --- Terms --- */

typedef enum {
    LSC_Q_NONE,
    LSC_Q_OPTIONAL,      /* ? */
    LSC_Q_STAR,          /* * */
    LSC_Q_PLUS,          /* + */
    LSC_Q_RANGE,         /* {min,max}, or {min,} when max is NULL */
    LSC_Q_EXACT,         /* {count}: min is the count */
} lsc_quant_kind;

typedef struct {
    uint8_t   kind;      /* lsc_quant_kind */
    lsc_expr *min;
    lsc_expr *max;
} lsc_quant;

typedef enum {
    LSC_I_FIELD,         /* name: term; */
    LSC_I_TERM,          /* term; */
    LSC_I_LET,           /* let name = expr; */
    LSC_I_CHECK,         /* check [name:] expr; name.length is 0 without a name */
} lsc_item_kind;

typedef struct lsc_item {
    struct lsc_item *next;
    uint8_t          kind;   /* lsc_item_kind */
    lsc_pos          pos;
    lsc_bytes        name;
    lsc_term        *term;
    lsc_expr        *expr;
    lsc_member      *member; /* set by lsc_check: a field's or a let's */
} lsc_item;

/* An arm of a choice (tag: term;) or of a match (keys => tag: term;). A
 * match arm with no keys is the `_` arm. */
typedef struct lsc_arm {
    struct lsc_arm *next;
    lsc_pos         pos;
    lsc_expr_list  *keys;
    lsc_bytes       tag;
    lsc_term       *term;
} lsc_arm;

typedef enum {
    LSC_T_STRING,        /* bytes; icase for i"..." */
    LSC_T_CLASS,         /* class: one byte of it */
    LSC_T_REF,           /* name, args */
    LSC_T_NUMBER,        /* number; order for u32(o) */
    LSC_T_DIGITS,        /* dec, hex or oct: digits; quant */
    LSC_T_BYTES,         /* bytes; count for bytes[n]; delims for bytes until(...) */
    LSC_T_RECORD,        /* items */
    LSC_T_SEQ,           /* terms */
    LSC_T_ALT,           /* terms: t1 | t2 | ... */
    LSC_T_REPEAT,        /* body, quant */
    LSC_T_SEP,           /* body: the element, sep: the separator, quant */
    LSC_T_CHOICE,        /* arms */
    LSC_T_MATCH,         /* expr, arms */
    LSC_T_IF,            /* expr, body */
    LSC_T_SIZED,         /* number: the length's type; min and max, or NULL; body */
    LSC_T_IN,            /* count for in[n], or delims for in until(...); body */
    LSC_T_SPAN,          /* body */
    LSC_T_SKIP,          /* body */
    LSC_T_PAD,           /* count; pad_any, or the byte in bytes */
    LSC_T_END,
    LSC_T_EMPTY,
} lsc_term_kind;

typedef enum {
    LSC_DIGITS_DEC,
    LSC_DIGITS_HEX,
    LSC_DIGITS_OCT,
} lsc_digits;

struct lsc_term {
    lsc_term      *next;     /* in a sequence's or an alternation's list */
    uint8_t        kind;     /* lsc_term_kind */
    uint8_t        digits;   /* lsc_digits */
    bool           icase;
    bool           pad_any;
    lsc_pos        pos;
    lsc_bytes      name;
    lsc_bytes      bytes;
    lsc_byteset    class;
    lsc_number     number;
    lsc_quant      quant;
    lsc_expr      *expr;     /* match's subject, if's condition, a number's order */
    lsc_expr      *count;    /* bytes[n], in[n], pad(n, ...) */
    lsc_expr      *min, *max; /* sized<..., min..max> */
    lsc_expr_list *args;
    lsc_expr_list *delims;   /* until(...) */
    lsc_term      *terms;    /* a sequence's or an alternation's */
    lsc_term      *body;
    lsc_term      *sep;
    lsc_item      *items;
    lsc_arm       *arms;

    /* Set by lsc_check. */
    uint8_t         value_kind; /* lsc_kind */
    lsc_type       *type;       /* its value's: none for void, bool for presence, span for text */
    lsc_decl       *decl;       /* the rule or class a reference names */

    /* Set by lsc_analyze. */
    lsc_term       *parent;     /* the term it's in; NULL at the top of a rule, a unit or an `as` */
    lsc_decl       *owner;      /* the rule or unit it's written in */
    lsc_tokens      first;      /* the tokens it can start with */
    lsc_tokens      follow;     /* the tokens that can come right after it */
    bool            nullable;   /* it can match nothing, whatever comes next */
    bool            reads_end;  /* bytes, left or end in its own region: it needs that region's end */
    uint64_t        fewest;     /* the fewest bytes it consumes, or LSC_NEVER */
    lsc_dispatch   *dispatch;   /* an alternation's or a choice's */
};

/* --- Byte classes in class declarations --- */

typedef enum {
    LSC_C_LITERAL,       /* [...] */
    LSC_C_NAME,          /* a class's name */
    LSC_C_UNION,         /* a + b */
    LSC_C_DIFFERENCE,    /* a - b */
} lsc_class_kind;

typedef struct lsc_class_expr {
    uint8_t                kind;   /* lsc_class_kind */
    lsc_pos                pos;
    lsc_byteset            set;
    lsc_bytes              name;
    struct lsc_class_expr *a, *b;
} lsc_class_expr;

/* --- Protocol statements --- */

typedef enum {
    LSC_S_LET,           /* let name = [in[count]] unit[(args)]; */
    LSC_S_SKIP,          /* skip unit[(args)]; */
    LSC_S_SKIP_UNTIL,    /* skip until(delims); */
    LSC_S_DELIVER,       /* deliver name; */
    LSC_S_DATA,          /* data(expr); */
    LSC_S_DATA_UNTIL,    /* data until(delims); */
    LSC_S_DATA_TO_END,
    LSC_S_SKIP_TO_END,
    LSC_S_RUN,           /* run unit[(args)] [until(delims)]; */
    LSC_S_SIGNAL,        /* signal name; */
    LSC_S_ALIGN,         /* align(expr, "b" | any); */
    LSC_S_CHECK,         /* check [name:] expr; */
    LSC_S_VAR,           /* var name = expr; */
    LSC_S_ASSIGN,        /* name = expr; */
    LSC_S_IF,            /* if (expr) body [else orelse] */
    LSC_S_LOOP,          /* loop body */
    LSC_S_WHILE,         /* while (expr) body */
    LSC_S_BREAK,
    LSC_S_END,
} lsc_stmt_kind;

typedef struct lsc_stmt {
    struct lsc_stmt *next;
    uint8_t          kind;   /* lsc_stmt_kind */
    bool             pad_any;
    lsc_pos          pos;
    lsc_bytes        name;   /* the bound, delivered, assigned or checked name, or the signal's */
    lsc_bytes        target; /* the unit or protocol a let, skip or run names */
    lsc_bytes        bytes;  /* align's byte */
    lsc_expr        *expr;
    lsc_expr        *count;  /* let's in[count] */
    lsc_expr_list   *args;
    lsc_expr_list   *delims;
    struct lsc_stmt *body;   /* if's, loop's and while's block */
    struct lsc_stmt *orelse; /* if's else: a block, or one if statement */
    lsc_decl        *decl;   /* set by lsc_check: the unit or protocol of target */
} lsc_stmt;

/* --- Declarations --- */

typedef enum {
    LSC_TYPE_U64,
    LSC_TYPE_I64,
    LSC_TYPE_BOOL,
    LSC_TYPE_SPAN,
} lsc_param_type;

typedef struct lsc_param {
    struct lsc_param *next;
    lsc_pos           pos;
    lsc_bytes         name;
    uint8_t           type;  /* lsc_param_type */
    bool              is_const; /* set by lsc_check: used where a constant must be */
    lsc_type         *value_type; /* set by lsc_check: u64, i64, bool or span */
} lsc_param;

typedef struct lsc_enum_member {
    struct lsc_enum_member *next;
    lsc_pos                 pos;
    lsc_bytes               name;
    lsc_expr               *value;
} lsc_enum_member;

typedef enum {
    LSC_D_IMPORT,        /* path in bytes */
    LSC_D_CONST,         /* name = expr */
    LSC_D_ENUM,          /* name : width { members } */
    LSC_D_CLASS,         /* name = class */
    LSC_D_RULE,          /* name(params) = term */
    LSC_D_UNIT,          /* name(params) limit expr [depth depth] = term */
    LSC_D_PROTOCOL,      /* name(params) [depth depth] { body } */
} lsc_decl_kind;

struct lsc_decl {
    struct lsc_decl *next;
    uint8_t          kind;   /* lsc_decl_kind */
    uint8_t          width;  /* an enum's, in bytes: 1, 2, 4 or 8 */
    lsc_pos          pos;
    lsc_bytes        name;
    lsc_bytes        bytes;  /* an import's path */
    lsc_param       *params;
    lsc_expr        *expr;   /* a const's value, a unit's limit */
    lsc_expr        *depth;
    lsc_term        *term;
    lsc_class_expr  *class;
    lsc_enum_member *members;
    lsc_stmt        *body;

    /* An import's file: set by whoever reads the files, before lsc_check. */
    struct lsc_file *imported;

    /* Set by lsc_check. */
    uint32_t         index;      /* among the program's declarations */
    uint8_t          state;      /* lsc_check's own */
    uint8_t          value_kind; /* a rule's or unit's: lsc_kind */
    bool             recursive;  /* a rule or protocol that can reach itself */
    lsc_type        *type;       /* a rule's or unit's value, as a term's */
    lsc_type        *shell;      /* a rule's record or variant, made before its term is checked */
    lsc_byteset      set;        /* a class's bytes */
    void            *lookup;     /* an enum's members, by name */
    lsc_decl       **deps;       /* the declarations it names */
    uint32_t         dep_count;

    /* Set by lsc_bound, for a unit or protocol: what any input can make it
     * use, counted as docs/vm.md's Memory says. */
    uint64_t         memory;     /* value memory: the output area and the construction stack */
    uint64_t         retained;   /* a unit's: what its value keeps once parsed */
    uint64_t         skipped;    /* a unit's: the memory skip u can use, its value dropped */
    uint64_t         pinned;     /* a unit's: the most bytes it consumes */
    uint64_t         window;     /* the most window in use at once */
    uint64_t         room;       /* the window to give: for a protocol, window and the largest unit again */
    uint64_t         examined;   /* the most times one byte is examined */
};

/* A file: its declarations, in order. */
typedef struct lsc_file {
    const lsc_source *source;
    lsc_decl         *decls;
} lsc_file;

/* --- Parsing --------------------------------------------------------------- */

/* Parse `source` into a tree in `memory`. Returns the tree, or NULL with the
 * first error in `error`. Nothing in the source is trusted: a source of any
 * bytes either parses or fails with an error, within the memory given and
 * with the parser's nesting limited, so no input can exhaust the stack. */
lsc_file *lsc_parse(const lsc_source *source, lsc_memory *memory, lsc_error *error);

/* How deep terms, expressions and blocks may nest in a source. */
#define LSC_MAX_NESTING 200

/* --- Types ------------------------------------------------------------------ */

/* What a term's value is (docs/language.md, Void, text and structured
 * terms). */
typedef enum {
    LSC_KIND_VOID = 1,   /* no value: literals, empty, end, pad, skip */
    LSC_KIND_PRESENCE,   /* t? of a void t: text in a sequence, a bool held alone */
    LSC_KIND_TEXT,       /* the span of the bytes it matched */
    LSC_KIND_VALUE,      /* a structured value, of its type */
} lsc_kind;

typedef enum {
    LSC_TY_BOOL,
    LSC_TY_INT,          /* width, is_signed */
    LSC_TY_FLOAT,        /* width: 4 or 8 */
    LSC_TY_SPAN,
    LSC_TY_RECORD,       /* name, members: its fields and lets */
    LSC_TY_VARIANT,      /* name, members: its arms */
    LSC_TY_LIST,         /* element */
    LSC_TY_OPTIONAL,     /* element */
} lsc_type_kind;

/* A field or let of a record, or an arm of a variant. */
struct lsc_member {
    lsc_member *next;
    lsc_pos     pos;
    lsc_bytes   name;       /* the field's, the let's or the arm's tag */
    lsc_type   *type;       /* NULL for an arm with no value */
    bool        is_let;
    struct lsc_item *item;  /* set by lsc_bound: the field or let it is */

    /* Set by lsc_layout. */
    bool        by_pointer; /* held by pointer, since it holds the type it's in */
    uint32_t    offset;     /* in its struct; an arm's is the union's */
    uint32_t    pad_before; /* padding bytes before it, or before its has_ */
    uint32_t    pad_index;  /* that padding's name: _pad0, _pad1... */
};

struct lsc_type {
    uint8_t     kind;       /* lsc_type_kind */
    uint8_t     width;      /* INT and FLOAT: the bytes it's read from: 1, 2, 3, 4 or 8 */
    bool        is_signed;
    uint8_t     state;      /* lsc_layout's own */
    lsc_pos     pos;        /* RECORD and VARIANT: where it's written */
    lsc_bytes   name;       /* its C name without the format's prefix */
    lsc_type   *element;    /* LIST and OPTIONAL */
    lsc_member *members;    /* RECORD and VARIANT, in order */
    uint32_t    member_count;
    lsc_type   *next;       /* the program's types, then lsc_layout's C types */
    lsc_decl   *owner;      /* the rule or unit whose shell it is, if it is one */
    lsc_type   *list;       /* the list of this type, once there is one */
    lsc_type   *optional;   /* the optional of this type, once there is one */
    void       *lookup;     /* lsc_check's index of the members, by name */
    bool        by_pointer; /* OPTIONAL laid out alone: holds its element by pointer */

    /* Set by lsc_layout. */
    uint32_t    mark;         /* lsc_layout's own */
    uint32_t    size;
    uint32_t    align;
    uint32_t    value_offset; /* VARIANT: where its arms start; OPTIONAL: where its value is */
    uint32_t    pad_after;    /* padding at the end */
    uint32_t    pad_index;    /* that padding's name */
};

/* --- Checking ------------------------------------------------------------- */

/* A name the program declares by using it, such as a signal's. */
typedef struct lsc_name {
    struct lsc_name *next;
    lsc_pos          pos;
    lsc_bytes        name;
} lsc_name;

/* One format: the file named for it, and every file it imports. */
typedef struct {
    lsc_file  *root;
    lsc_bytes  name;            /* the C prefix, as http1 for http1.lss */

    /* Set by lsc_check. */
    lsc_decl **decls;           /* every declaration: the predefined, then the files', the root's last */
    uint32_t   decl_count;
    lsc_type  *types;           /* its records, variants, lists and optionals, in the order made */
    lsc_name  *checks;          /* its named checks, in the order written */
    lsc_name  *signals;         /* its signals, each once, in the order first written */

    /* Set by lsc_layout, which lays out every type: the C types the units'
     * values need, in the order a header defines them. */
    lsc_type  *ctypes;
} lsc_program;

/* Resolve every name of `program`'s files, give every term its kind and
 * type, and check them (docs/language.md, What lsc refuses: the cases about
 * names and types). Imports' `imported` must be set. The files' trees take
 * what it finds, so a tree is checked once, for one program. False with the
 * first error in `error`. */
bool lsc_check(lsc_program *program, lsc_memory *memory, lsc_error *error);

/* Lay out the C types of the values `program`'s units give, after
 * lsc_check: sizes, alignments, offsets and padding, the same on x86_64
 * and aarch64. False with the first error in `error`. */
bool lsc_layout(lsc_program *program, lsc_memory *memory, lsc_error *error);

/* Analyze `program`'s grammar, after lsc_check: every term's first and
 * follow tokens and the fewest bytes it consumes, and every alternation's
 * and choice's dispatch, its literal alternatives left-factored. Refuses
 * (docs/language.md, What lsc refuses) a decision the next token can't
 * make, a repetition or protocol loop that can go round without consuming
 * a byte, bytes, left or end where the region's end is unknown, and a rule
 * or unit that can never match or never fit its limit. False with the
 * first error in `error`. */
bool lsc_analyze(lsc_program *program, lsc_memory *memory, lsc_error *error);

/* Compute every unit's and protocol's bounds, after lsc_analyze: the most
 * value memory and window any input can make it use, and the most times it
 * examines one byte (docs/vm.md, Memory). What it needs to work them out
 * it takes from `memory`, past what's used, and gives back. False with the
 * first error: a bound past 2^56 bytes, or memory nothing bounds. */
bool lsc_bound(lsc_program *program, lsc_memory *memory, lsc_error *error);

/* --- The reference interpreter -------------------------------------------- */

/* What a parse does, as ls_step reports it: lsc_run's events, and why one
 * failed (include/lightsift/lightsift.h, LS_* and LS_REASON_*). */
typedef enum {
    LSC_EV_NEED_INPUT = 1, /* the input given has run out, and hasn't ended */
    LSC_EV_VALUE,          /* deliver */
    LSC_EV_DATA,           /* data, data until or data_to_end */
    LSC_EV_SIGNAL,
    LSC_EV_RELEASE,        /* a delivered value's block has ended */
    LSC_EV_DONE,
    LSC_EV_ERROR,
} lsc_event_kind;

typedef enum {
    LSC_REASON_MISMATCH = 1,
    LSC_REASON_TRUNCATED,
    LSC_REASON_LIMIT,
    LSC_REASON_COUNT,
    LSC_REASON_REGION,
    LSC_REASON_CHECK,
    LSC_REASON_ARITH,
    LSC_REASON_DEPTH,
    LSC_REASON_MEMORY,
} lsc_reason;

typedef struct {
    uint8_t         kind;    /* lsc_event_kind */
    const lsc_decl *unit;    /* VALUE and RELEASE */
    const void     *value;   /* VALUE and RELEASE: the unit's value, in its C layout; NULL for none */
    uint64_t        serial;  /* VALUE and RELEASE: which unit a protocol bound, from 1 in order */
    lsc_bytes       signal;  /* SIGNAL */
    uint64_t        offset;  /* DATA: where its bytes are in the input */
    uint64_t        length;  /* DATA */
} lsc_event;

/* Why a parse failed, and where (docs/language.md, Errors). */
typedef struct {
    uint8_t         reason;   /* lsc_reason */
    uint64_t        offset;   /* in the input, of the byte where it was found */
    const lsc_decl *unit;     /* the unit being parsed, or NULL in a protocol's statement */
    const lsc_decl *rule;     /* the innermost rule being parsed, or NULL */
    lsc_bytes       check;    /* CHECK: the check's or let's name, or none */
    bool            unnamed;  /* CHECK: a check with no name, named after its line: pos's */
    bool            let;      /* CHECK: `check` is a let's name */
    lsc_pos         check_pos; /* CHECK in a check or let: where it is written */
    lsc_pos         pos;      /* the term, expression or statement that found it */
    const char     *internal; /* set when the interpreter itself failed, and nothing else is */
} lsc_fault;

/* An argument of the unit or protocol lsc_run starts. */
typedef struct {
    uint8_t   type;      /* lsc_param_type */
    uint64_t  value;     /* a u64, an i64's bits or a bool */
    lsc_bytes bytes;     /* a span */
} lsc_arg;

typedef struct {
    void (*event)(void *context, const lsc_event *event);
    void *context;
} lsc_events;

/* What a run used, counted as docs/vm.md's Memory says the engine uses it,
 * for lsc_bound's bounds to be checked against. */
typedef struct {
    uint64_t memory;     /* the most value memory in use at once */
    uint64_t window;     /* the most window in use at once */
    uint64_t examined;   /* the most times one byte was examined */
} lsc_counts;

/* Run `start`, a unit or protocol of a program lsc_check, lsc_layout and
 * lsc_analyze accepted, over the `length` bytes at `input`, giving each
 * event to `events`: docs/language.md read directly, over the syntax tree.
 * The engine must do as it does on every input (docs/testing.md, The
 * oracle). A unit is parsed as ls_parse would, as the whole of the input. The
 * input has ended when `ended`; otherwise lsc_run goes as far as the bytes
 * given decide, and stops with LSC_EV_NEED_INPUT, so that a run over each
 * prefix of an input gives a prefix of its events. The values, and what the
 * events point to, are in `memory`. Returns the last event's kind: DONE,
 * ERROR, with *fault saying why, or NEED_INPUT; or 0 when the interpreter
 * itself failed, with fault->internal saying why. Unless `counts` is NULL,
 * it says what the run used, the parse up to a failure included: the
 * counting takes a byte of `memory` for each byte of input. */
uint8_t lsc_run(const lsc_program *program, const lsc_decl *start,
                const lsc_arg *args, uint32_t arg_count,
                const uint8_t *input, size_t length, bool ended,
                lsc_memory *memory, const lsc_events *events, lsc_fault *fault, lsc_counts *counts);

/* --- Output ---------------------------------------------------------------- */

/* Where lsc writes text: `write` is called with each piece, in order. */
typedef struct {
    void (*write)(void *context, const uint8_t *bytes, size_t length);
    void *context;
} lsc_sink;

/* Write `file`'s tree as S-expressions, one declaration a line: the form the
 * parser's tests compare (tests/lsc/). */
void lsc_dump(const lsc_file *file, const lsc_sink *out);

/* Write `program`'s C types as lsc_layout laid them out: each struct with
 * its size and alignment, then each member's offset, size, C type and name,
 * padding included. tests/lsc/ compares it, and tests/test_lsc.c writes the
 * same from tests/http1.h. */
void lsc_dump_layout(const lsc_program *program, const lsc_sink *out);

/* Write `event` as one line, a VALUE's value after it on lines of its own,
 * walking the value's C layout: every field, list and arm, spans with their
 * offset in the `length` bytes at `input` when they're there, and DATA as
 * its offset and length. The same events give the same text, so tests
 * compare it (tests/corpus/). */
void lsc_dump_event(const lsc_event *event, const uint8_t *input, size_t length, const lsc_sink *out);

/* The name of an lsc_reason: MISMATCH and the rest. */
const char *lsc_reason_name(uint8_t reason);

/* --- The compiled format ---------------------------------------------------- */

/* A program compiled (docs/vm.md, The compiled format): the bytes of its
 * .lsf, in lsc's memory, and the layout id its header carries. */
typedef struct {
    const uint8_t *bytes;
    uint32_t       size;
    uint64_t       layout_id;
} lsc_compiled;

/* Lower `program`, which lsc_check, lsc_layout, lsc_analyze and lsc_bound
 * accepted, to the instructions of docs/vm.md, and write its compiled
 * format. The same program gives the same bytes, on every host. False with
 * the first error in `error`: what the format can't hold, such as a count
 * bound past 2^32 - 2. */
bool lsc_lower(lsc_program *program, lsc_memory *memory, lsc_compiled *out, lsc_error *error);

/* Leave the names out of `compiled`, which lsc_lower wrote, for lsc
 * --strip-names: a copy in `memory`, its flag LSF_FLAG_NAMES clear, its
 * NAME section empty and every record's `name` field LSF_NONE32, the rest
 * byte for byte the same (tools/lsc/lsf.h, NAME). False when `memory` runs
 * out. */
bool lsc_strip_names(lsc_compiled *compiled, lsc_memory *memory);

/* The layout id of `program`'s C types: FNV-1a 64 over lsc_dump_layout's
 * text, so that two programs whose types are laid out the same have the
 * same id. */
uint64_t lsc_layout_id(const lsc_program *program);

/* Write `program`'s header, <format>.h: its units, protocols, signals and
 * checks, its C types, the bounds a program sizes its memory by, and
 * _Static_asserts of the layout. */
void lsc_write_header(const lsc_program *program, const lsc_compiled *compiled, const lsc_sink *out);

/* Write <format>.lsf.c: the compiled format as a C array, <format>_lsf,
 * and its size, <format>_lsf_size. */
void lsc_write_array(const lsc_program *program, const lsc_compiled *compiled, const lsc_sink *out);

/* List `compiled`'s code, read back from its bytes: one function after
 * another, an instruction a line, bodies indented, with the tables they
 * name. False, with a line saying why, at what it can't read. tests/lsc/
 * compares it. */
bool lsc_list_code(const lsc_compiled *compiled, const lsc_sink *out);

#endif /* LSC_H */
