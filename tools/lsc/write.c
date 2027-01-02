/*
 * write.c — what lsc writes of a compiled format (ROADMAP 2.1): the C header
 * with its types and constants, <format>.h; the compiled format as a C
 * array, <format>.lsf.c; and the listing of its code, read back from the
 * bytes, which tests/lsc/ compares.
 *
 * Everything here is a function of the program and the bytes lsc_lower
 * wrote, so the same format gives the same text on every host.
 */

#include "lsc.h"
#include "lsf.h"

const lsf_op_info lsf_ops[LSF_OPCODES] = {
#define LSF_INFO(name, operands) { #name, operands },
    LSF_OPS(LSF_INFO)
#undef LSF_INFO
};

/* --- Text -------------------------------------------------------------------------- */

static size_t length_of(const char *text) {
    size_t n = 0;
    while (text[n] != '\0') n++;
    return n;
}

static void put(const lsc_sink *out, const char *text) {
    out->write(out->context, (const uint8_t *)text, length_of(text));
}

static void put_name(const lsc_sink *out, lsc_bytes name) {
    out->write(out->context, name.data, name.length);
}

static void put_upper(const lsc_sink *out, lsc_bytes name) {
    for (uint32_t i = 0; i < name.length; i++) {
        uint8_t c = name.data[i];
        if (c >= 'a' && c <= 'z') c = (uint8_t)(c - 'a' + 'A');
        out->write(out->context, &c, 1);
    }
}

static void put_u64(const lsc_sink *out, uint64_t value) {
    char text[21];
    int i = 20;
    text[i] = '\0';
    do {
        text[--i] = (char)('0' + value % 10);
        value /= 10;
    } while (value != 0);
    put(out, text + i);
}

static void put_i64(const lsc_sink *out, uint64_t bits) {
    if ((int64_t)bits < 0) {
        put(out, "-");
        bits = (uint64_t)0 - bits;
    }
    put_u64(out, bits);
}

static void put_hex(const lsc_sink *out, uint64_t value, int digits) {
    char text[17];
    for (int i = digits - 1; i >= 0; i--) {
        text[i] = "0123456789abcdef"[value & 15];
        value >>= 4;
    }
    text[digits] = '\0';
    put(out, text);
}

static void put_spaces(const lsc_sink *out, size_t n) {
    static const char spaces[] = "                                ";
    while (n > 0) {
        size_t k = n < sizeof spaces - 1 ? n : sizeof spaces - 1;
        out->write(out->context, (const uint8_t *)spaces, k);
        n -= k;
    }
}

/* Text collected for measuring and aligning: a line's pieces. */
typedef struct {
    char   text[512];
    size_t length;
} line;

static void line_write(void *context, const uint8_t *bytes, size_t length) {
    line *l = context;
    for (size_t i = 0; i < length && l->length + 1 < sizeof l->text; i++) l->text[l->length++] = (char)bytes[i];
    l->text[l->length] = '\0';
}

/* --- The layout id ------------------------------------------------------------------ */

typedef struct {
    uint64_t hash;
} fnv;

static void fnv_write(void *context, const uint8_t *bytes, size_t length) {
    fnv *h = context;
    for (size_t i = 0; i < length; i++) {
        h->hash ^= bytes[i];
        h->hash *= 0x100000001b3ull;
    }
}

uint64_t lsc_layout_id(const lsc_program *program) {
    fnv h = { 0xcbf29ce484222325ull };
    lsc_sink sink = { fnv_write, &h };
    lsc_dump_layout(program, &sink);
    return h.hash;
}

/* --- The header ------------------------------------------------------------------- */

/* A type's name in C, as lsc_dump_layout writes it. */
static void put_c_type(const lsc_program *p, const lsc_type *t, const lsc_sink *out) {
    static const char *const ints[2][9] = {
        { NULL, "uint8_t", "uint16_t", "uint32_t", "uint32_t", NULL, NULL, NULL, "uint64_t" },
        { NULL, "int8_t", "int16_t", NULL, "int32_t", NULL, NULL, NULL, "int64_t" },
    };
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_BOOL:  put(out, "bool"); return;
    case LSC_TY_INT:   put(out, ints[t->is_signed][t->width]); return;
    case LSC_TY_FLOAT: put(out, t->width == 4 ? "float" : "double"); return;
    case LSC_TY_SPAN:  put(out, "ls_bytes"); return;
    default:
        put_name(out, p->name);
        put(out, "_");
        put_name(out, t->name);
        return;
    }
}

/* A member of a struct: its type's text, its name, and a comment. */
typedef struct {
    line        type;
    line        name;
    const char *comment;
} member_line;

#define MAX_MEMBERS 1024

typedef struct {
    member_line lines[MAX_MEMBERS];
    uint32_t    count;
    bool        overflow;
} member_lines;

static member_line *new_line(member_lines *m) {
    if (m->count == MAX_MEMBERS) {
        m->overflow = true;
        return &m->lines[MAX_MEMBERS - 1];
    }
    member_line *l = &m->lines[m->count++];
    l->type.length = l->name.length = 0;
    l->type.text[0] = l->name.text[0] = '\0';
    l->comment = NULL;
    return l;
}

static void add_member(member_lines *m, const lsc_program *p, const lsc_type *t, bool by_pointer, const char *prefix,
                       lsc_bytes name, const char *comment) {
    member_line *l = new_line(m);
    lsc_sink type = { line_write, &l->type }, nm = { line_write, &l->name };
    if (by_pointer) put(&type, "const ");
    put_c_type(p, t, &type);
    put(&type, by_pointer ? " *" : " ");
    put(&nm, prefix);
    put_name(&nm, name);
    l->comment = comment;
}

static void add_text_member(member_lines *m, const char *type, const char *name, uint64_t array) {
    member_line *l = new_line(m);
    lsc_sink t = { line_write, &l->type }, n = { line_write, &l->name };
    put(&t, type);
    put(&t, " ");
    put(&n, name);
    if (array > 0) {
        put(&n, "[");
        put_u64(&n, array);
        put(&n, "]");
    }
}

static void add_pad(member_lines *m, uint32_t size, uint32_t index) {
    if (size == 0) return;
    member_line *l = new_line(m);
    lsc_sink t = { line_write, &l->type }, n = { line_write, &l->name };
    put(&t, "uint8_t ");
    put(&n, "_pad");
    put_u64(&n, index);
    put(&n, "[");
    put_u64(&n, size);
    put(&n, "]");
}

/* The members, their names in one column and their comments in another. */
static void put_members(const lsc_sink *out, const member_lines *m, const char *indent) {
    size_t width = 0, longest = 0;
    for (uint32_t i = 0; i < m->count; i++) {
        if (m->lines[i].type.length > width) width = m->lines[i].type.length;
    }
    for (uint32_t i = 0; i < m->count; i++) {
        if (m->lines[i].name.length + 1 > longest) longest = m->lines[i].name.length + 1;
    }
    for (uint32_t i = 0; i < m->count; i++) {
        const member_line *l = &m->lines[i];
        put(out, indent);
        put(out, l->type.text);
        put_spaces(out, width - l->type.length);
        put(out, l->name.text);
        put(out, ";");
        if (l->comment != NULL) {
            put_spaces(out, longest - (l->name.length + 1) + 2);
            put(out, "/* ");
            put(out, l->comment);
            put(out, " */");
        }
        put(out, "\n");
    }
}

/* What the struct of `t` declares, as lsc_dump_layout lays it out. */
static void struct_members(const lsc_program *p, const lsc_type *t, member_lines *m, member_lines *arms) {
    m->count = 0;
    m->overflow = false;
    arms->count = 0;
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_LIST: {
        member_line *l = new_line(m);
        lsc_sink type = { line_write, &l->type }, nm = { line_write, &l->name };
        put(&type, "const ");
        put_c_type(p, t->element, &type);
        put(&type, " *");
        put(&nm, "items");
        add_text_member(m, "uint32_t", "count", 0);
        add_text_member(m, "uint32_t", "_pad", 0);
        return;
    }
    case LSC_TY_OPTIONAL:
        add_text_member(m, "bool", "has", 0);
        add_pad(m, t->value_offset - 1, 0);
        add_member(m, p, t->element, t->by_pointer, "", (lsc_bytes){ (const uint8_t *)"value", 5 }, NULL);
        add_pad(m, t->pad_after, t->pad_index);
        return;
    case LSC_TY_RECORD:
        for (const lsc_member *x = t->members; x != NULL; x = x->next) {
            bool optional = x->type->kind == LSC_TY_OPTIONAL;
            if (optional) {
                member_line *l = new_line(m);
                lsc_sink type = { line_write, &l->type }, nm = { line_write, &l->name };
                put(&type, "bool ");
                put(&nm, "has_");
                put_name(&nm, x->name);
            }
            add_pad(m, x->pad_before, x->pad_index);
            add_member(m, p, optional ? x->type->element : x->type, x->by_pointer, "", x->name,
                       x->is_let ? "let" : NULL);
        }
        add_pad(m, t->pad_after, t->pad_index);
        return;
    case LSC_TY_VARIANT: {
        add_text_member(m, "uint32_t", "tag", 0);
        bool any = false;
        for (const lsc_member *x = t->members; x != NULL; x = x->next) {
            if (x->type != NULL) {
                add_member(arms, p, x->type, x->by_pointer, "", x->name, NULL);
                any = true;
            }
        }
        if (any) add_pad(m, t->value_offset - 4, 0);
        return;
    }
    default:
        return;
    }
}

/* The comment a type's struct gets: the rule or unit it's the value of. */
static void put_owner(const lsc_sink *out, const lsc_type *t) {
    if (t->owner == NULL || (t->kind != LSC_TY_RECORD && t->kind != LSC_TY_VARIANT)) return;
    put(out, t->owner->kind == LSC_D_UNIT ? "/* unit " : "/* rule ");
    put_name(out, t->owner->name);
    put(out, " */\n");
}

static bool is_c_aggregate(const lsc_type *t) {
    return t != NULL && (t->kind == LSC_TY_RECORD || t->kind == LSC_TY_VARIANT || t->kind == LSC_TY_LIST ||
                         t->kind == LSC_TY_OPTIONAL);
}

/* The C types a struct points to: a list's element, and members held by
 * pointer. */
static void each_pointee(const lsc_type *t, void (*f)(void *, const lsc_type *), void *context) {
    if (t->kind == LSC_TY_LIST) {
        if (is_c_aggregate(t->element)) f(context, t->element);
        return;
    }
    if (t->kind == LSC_TY_OPTIONAL) {
        if (t->by_pointer) f(context, t->element);
        return;
    }
    for (const lsc_member *m = t->members; m != NULL; m = m->next) {
        if (m->by_pointer && m->type != NULL) {
            f(context, t->kind == LSC_TY_RECORD && m->type->kind == LSC_TY_OPTIONAL ? m->type->element : m->type);
        }
    }
}

typedef struct {
    const lsc_program *program;
    const lsc_type    *at;        /* the type being defined */
    const lsc_type   **forward;   /* types named before they're defined */
    uint32_t           count, room;
    bool               overflow;
} forwards;

static uint32_t position(const lsc_program *p, const lsc_type *t) {
    uint32_t i = 0;
    for (const lsc_type *x = p->ctypes; x != NULL; x = x->next, i++) {
        if (x == t) return i;
    }
    return UINT32_MAX;
}

static void note_forward(void *context, const lsc_type *t) {
    forwards *f = context;
    if (position(f->program, t) < position(f->program, f->at)) return;
    for (uint32_t i = 0; i < f->count; i++) {
        if (f->forward[i] == t) return;
    }
    if (f->count == f->room) {
        f->overflow = true;
        return;
    }
    f->forward[f->count++] = t;
}

static bool is_forward(const forwards *f, const lsc_type *t) {
    for (uint32_t i = 0; i < f->count; i++) {
        if (f->forward[i] == t) return true;
    }
    return false;
}

static void put_assert_offset(const lsc_sink *out, const lsc_program *p, const lsc_type *t, const char *prefix,
                              lsc_bytes name, uint32_t offset) {
    if (offset == 0) return;
    put(out, "_Static_assert(offsetof(");
    put_c_type(p, t, out);
    put(out, ", ");
    put(out, prefix);
    put_name(out, name);
    put(out, ") == ");
    put_u64(out, offset);
    put(out, ", \"");
    put_c_type(p, t, out);
    put(out, ".");
    put(out, prefix);
    put_name(out, name);
    put(out, "\");\n");
}

static void put_asserts(const lsc_sink *out, const lsc_program *p, const lsc_type *t) {
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_LIST:
        put_assert_offset(out, p, t, "", (lsc_bytes){ (const uint8_t *)"count", 5 }, 8);
        break;
    case LSC_TY_OPTIONAL:
        put_assert_offset(out, p, t, "", (lsc_bytes){ (const uint8_t *)"value", 5 }, t->value_offset);
        break;
    case LSC_TY_RECORD:
        for (const lsc_member *m = t->members; m != NULL; m = m->next) {
            if (m->type->kind == LSC_TY_OPTIONAL) {
                put_assert_offset(out, p, t, "has_", m->name, m->offset - m->pad_before - 1);
            }
            put_assert_offset(out, p, t, "", m->name, m->offset);
        }
        break;
    case LSC_TY_VARIANT:
        for (const lsc_member *m = t->members; m != NULL; m = m->next) {
            if (m->type != NULL) put_assert_offset(out, p, t, "", m->name, m->offset);
        }
        break;
    default:
        break;
    }
    put(out, "_Static_assert(sizeof(");
    put_c_type(p, t, out);
    put(out, ") == ");
    put_u64(out, t->size);
    put(out, ", \"");
    put_c_type(p, t, out);
    put(out, "\");\n");
}

/* An enum of constants: on one line when there's one, else one a line,
 * the values lined up. */
typedef struct {
    line     names[1024];
    uint64_t values[1024];
    bool     negative[1024];
    uint32_t count;
} constants;

static line *add_constant(constants *c, uint64_t value) {
    if (c->count == 1024) return &c->names[1023];
    line *l = &c->names[c->count];
    l->length = 0;
    l->text[0] = '\0';
    c->values[c->count] = value;
    c->negative[c->count] = false;
    c->count++;
    return l;
}

static void put_constants(const lsc_sink *out, const constants *c) {
    if (c->count == 0) return;
    if (c->count == 1) {
        put(out, "enum { ");
        put(out, c->names[0].text);
        put(out, " = ");
        if (c->negative[0]) put_i64(out, c->values[0]); else put_u64(out, c->values[0]);
        put(out, " };\n");
        return;
    }
    size_t width = 0;
    for (uint32_t i = 0; i < c->count; i++) {
        if (c->names[i].length > width) width = c->names[i].length;
    }
    put(out, "enum {\n");
    for (uint32_t i = 0; i < c->count; i++) {
        put(out, "    ");
        put(out, c->names[i].text);
        put_spaces(out, width - c->names[i].length);
        put(out, " = ");
        if (c->negative[i]) put_i64(out, c->values[i]); else put_u64(out, c->values[i]);
        put(out, ",\n");
    }
    put(out, "};\n");
}

static void constant_name(line *l, const lsc_program *p, const char *kind, lsc_bytes a, lsc_bytes b) {
    lsc_sink s = { line_write, l };
    put_upper(&s, p->name);
    put(&s, "_");
    put(&s, kind);
    put_upper(&s, a);
    if (b.length > 0) {
        put(&s, "_");
        put_upper(&s, b);
    }
}

static const lsc_bytes no_name = { NULL, 0 };

/* Every enum of a kind of declaration. */
static void put_decl_enum(const lsc_sink *out, const lsc_program *p, uint8_t kind, const char *prefix, constants *c) {
    c->count = 0;
    uint32_t n = 0;
    for (uint32_t i = 0; i < p->decl_count; i++) {
        const lsc_decl *d = p->decls[i];
        if (d->kind != kind) continue;
        constant_name(add_constant(c, n++), p, prefix, d->name, no_name);
    }
    put_constants(out, c);
}

void lsc_write_header(const lsc_program *p, const lsc_compiled *compiled, const lsc_sink *out) {
    static constants c;
    static member_lines members, arms;
    static const lsc_type *forward[4096];

    put(out, "/*\n * ");
    put_name(out, p->name);
    put(out, ".h — the types and constants of ");
    put_name(out, p->name);
    put(out, ".lss, as lsc writes them.\n *\n"
             " * Every name, type and offset follows docs/language.md's rules for the\n"
             " * generated header, and the _Static_asserts check the layout the compiled\n"
             " * format, ");
    put_name(out, p->name);
    put(out, ".lsf, was built for.\n */\n#ifndef ");
    put_upper(out, p->name);
    put(out, "_LSS_H\n#define ");
    put_upper(out, p->name);
    put(out, "_LSS_H\n\n#include <lightsift/lightsift.h>\n#include <stddef.h>\n\n");

    put(out, "/* Passed to ls_format_load, which refuses a compiled format built from\n"
             " * another version of these types. */\n#define ");
    put_upper(out, p->name);
    put(out, "_LAYOUT_ID 0x");
    put_hex(out, compiled->layout_id, 16);
    put(out, "ull\n\n/* The compiled format, defined in ");
    put_name(out, p->name);
    put(out, ".lsf.c. */\nextern const uint8_t ");
    put_name(out, p->name);
    put(out, "_lsf[];\nextern const size_t  ");
    put_name(out, p->name);
    put(out, "_lsf_size;\n\n");

    put(out, "/* The units, protocols, signals and checks, as ls_event and ls_error give them. */\n");
    put_decl_enum(out, p, LSC_D_UNIT, "UNIT_", &c);
    put_decl_enum(out, p, LSC_D_PROTOCOL, "PROTOCOL_", &c);
    c.count = 0;
    uint32_t n = 0;
    for (const lsc_name *s = p->signals; s != NULL; s = s->next) {
        constant_name(add_constant(&c, n++), p, "SIGNAL_", s->name, no_name);
    }
    put_constants(out, &c);
    c.count = 0;
    n = 0;
    for (const lsc_name *s = p->checks; s != NULL; s = s->next) {
        constant_name(add_constant(&c, n++), p, "CHECK_", s->name, no_name);
    }
    put_constants(out, &c);

    for (uint32_t i = 0; i < p->decl_count; i++) {
        const lsc_decl *d = p->decls[i];
        if (d->kind != LSC_D_PROTOCOL) continue;
        put(out, "\n/* The most memory and window the ");
        put_name(out, d->name);
        put(out, " protocol can need, for any input\n * (docs/vm.md, Memory). */\n#define ");
        put_upper(out, p->name);
        put(out, "_");
        put_upper(out, d->name);
        put(out, "_MEMORY ");
        put_u64(out, d->memory);
        put(out, "\n#define ");
        put_upper(out, p->name);
        put(out, "_");
        put_upper(out, d->name);
        put(out, "_WINDOW ");
        put_u64(out, d->room);
        put(out, "\n");
    }

    /* The format's enums, from its files. */
    for (uint32_t i = 0; i < p->decl_count; i++) {
        const lsc_decl *d = p->decls[i];
        if (d->kind != LSC_D_ENUM || d->pos.file == LSC_NO_FILE) continue;
        c.count = 0;
        for (const lsc_enum_member *m = d->members; m != NULL; m = m->next) {
            constant_name(add_constant(&c, m->value->folded), p, "", d->name, m->name);
        }
        put(out, "\n/* enum ");
        put_name(out, d->name);
        put(out, " */\n");
        put_constants(out, &c);
    }

    /* The types, in the order lsc_layout gives: each after what it holds. */
    forwards fw = { .program = p, .forward = forward, .room = sizeof forward / sizeof forward[0] };
    for (const lsc_type *t = p->ctypes; t != NULL; t = t->next) {
        fw.at = t;
        each_pointee(t, note_forward, &fw);
    }
    if (fw.count > 0) {
        put(out, "\n/* Types named before they're defined. */\n");
        for (const lsc_type *t = p->ctypes; t != NULL; t = t->next) {
            if (!is_forward(&fw, t)) continue;
            put(out, "typedef struct ");
            put_c_type(p, t, out);
            put(out, " ");
            put_c_type(p, t, out);
            put(out, ";\n");
        }
    }
    for (const lsc_type *t = p->ctypes; t != NULL; t = t->next) {
        put(out, "\n");
        if (t->kind == LSC_TY_VARIANT) {
            c.count = 0;
            n = 0;
            for (const lsc_member *m = t->members; m != NULL; m = m->next) {
                constant_name(add_constant(&c, n++), p, "", t->name, m->name);
            }
            put_constants(out, &c);
            put(out, "\n");
        }
        put_owner(out, t);
        bool tagged = is_forward(&fw, t);
        if (tagged) {
            put(out, "struct ");
            put_c_type(p, t, out);
            put(out, " {\n");
        } else {
            put(out, "typedef struct {\n");
        }
        struct_members(p, t, &members, &arms);
        put_members(out, &members, "    ");
        if (t->kind == LSC_TY_VARIANT && arms.count > 0) {
            put(out, "    union {\n");
            put_members(out, &arms, "        ");
            put(out, "    };\n");
            if (t->pad_after > 0) {
                members.count = 0;
                add_pad(&members, t->pad_after, t->pad_index);
                put_members(out, &members, "    ");
            }
        }
        if (tagged) {
            put(out, "};\n");
        } else {
            put(out, "} ");
            put_c_type(p, t, out);
            put(out, ";\n");
        }
    }

    put(out, "\n/* The layout the compiled format was built for, on x86_64 and aarch64 alike. */\n");
    put(out, "_Static_assert(sizeof(ls_bytes) == 16, \"ls_bytes\");\n");
    for (const lsc_type *t = p->ctypes; t != NULL; t = t->next) put_asserts(out, p, t);
    put(out, "\n#endif /* ");
    put_upper(out, p->name);
    put(out, "_LSS_H */\n");
}

/* --- The array ------------------------------------------------------------------ */

void lsc_write_array(const lsc_program *p, const lsc_compiled *compiled, const lsc_sink *out) {
    put(out, "/*\n * ");
    put_name(out, p->name);
    put(out, ".lsf.c — the compiled format of ");
    put_name(out, p->name);
    put(out, ".lss, as lsc writes it: the bytes of\n * ");
    put_name(out, p->name);
    put(out, ".lsf, for a program to pass to ls_format_load.\n */\n\n#include \"");
    put_name(out, p->name);
    put(out, ".h\"\n\n_Alignas(8) const uint8_t ");
    put_name(out, p->name);
    put(out, "_lsf[] = {\n");
    for (uint32_t i = 0; i < compiled->size; i += 12) {
        put(out, "   ");
        for (uint32_t k = i; k < i + 12 && k < compiled->size; k++) {
            put(out, " 0x");
            put_hex(out, compiled->bytes[k], 2);
            put(out, ",");
        }
        put(out, "\n");
    }
    put(out, "};\nconst size_t ");
    put_name(out, p->name);
    put(out, "_lsf_size = sizeof ");
    put_name(out, p->name);
    put(out, "_lsf;\n");
}

/* --- The listing ----------------------------------------------------------------- */

typedef struct {
    const uint8_t *bytes;
    uint32_t       size;
    struct {
        uint32_t offset, size, count;
    } sections[LSF_SECTIONS + 1];
    const lsc_sink *out;
    bool            bad;
} reader;

static uint64_t le(const uint8_t *p, int n) {
    uint64_t v = 0;
    for (int i = n - 1; i >= 0; i--) v = v << 8 | p[i];
    return v;
}

/* Record `i` of `section`, `size` bytes: NULL if it isn't there. */
static const uint8_t *record(reader *r, int section, uint32_t i, uint32_t size) {
    if ((uint64_t)i * size + size > r->sections[section].size) {
        r->bad = true;
        return NULL;
    }
    return r->bytes + r->sections[section].offset + (size_t)i * size;
}

static void put_byte_text(const lsc_sink *out, uint8_t b, char quote) {
    if (b == '\\' || b == (uint8_t)quote) {
        char text[3] = { '\\', (char)b, '\0' };
        put(out, text);
    } else if (b >= 0x20 && b < 0x7f) {
        char text[2] = { (char)b, '\0' };
        put(out, text);
    } else if (b == '\n') {
        put(out, "\\n");
    } else if (b == '\r') {
        put(out, "\\r");
    } else if (b == '\t') {
        put(out, "\\t");
    } else {
        put(out, "\\x");
        put_hex(out, b, 2);
    }
}

static void put_name_at(reader *r, uint32_t at) {
    if (at == LSF_NONE32) {
        put(r->out, "-");
        return;
    }
    if (at >= r->sections[LSF_NAME].size) {
        r->bad = true;
        put(r->out, "?");
        return;
    }
    const uint8_t *p = r->bytes + r->sections[LSF_NAME].offset + at;
    uint32_t n = p[0];
    if (at + 1 + n > r->sections[LSF_NAME].size) {
        r->bad = true;
        return;
    }
    r->out->write(r->out->context, p + 1, n);
}

static void put_literal(reader *r, uint32_t k) {
    const uint8_t *rec = record(r, LSF_LIT, k, LSF_LIT_SIZE);
    if (rec == NULL) {
        put(r->out, "?");
        return;
    }
    uint32_t off = (uint32_t)le(rec, 4), len = (uint32_t)le(rec + 4, 4), flags = (uint32_t)le(rec + 8, 4);
    if ((uint64_t)off + len > r->sections[LSF_LIT].size) {
        r->bad = true;
        return;
    }
    if (flags & LSF_LIT_ICASE) put(r->out, "i");
    put(r->out, "\"");
    for (uint32_t i = 0; i < len; i++) put_byte_text(r->out, r->bytes[r->sections[LSF_LIT].offset + off + i], '"');
    put(r->out, "\"");
}

/* A set of bytes, as ranges: [a-z_]. */
static void put_set(const lsc_sink *out, const uint8_t *has /* 256 */) {
    put(out, "[");
    for (unsigned b = 0; b < 256;) {
        if (!has[b]) {
            b++;
            continue;
        }
        unsigned e = b;
        while (e + 1 < 256 && has[e + 1]) e++;
        put_byte_text(out, (uint8_t)b, ']');
        if (e > b + 1) put(out, "-");
        if (e > b) put_byte_text(out, (uint8_t)e, ']');
        b = e + 1;
    }
    put(out, "]");
}

static void put_class(reader *r, uint32_t k) {
    const uint8_t *rec = record(r, LSF_CLASS, k, 32);
    if (rec == NULL) {
        put(r->out, "?");
        return;
    }
    uint8_t has[256];
    for (unsigned b = 0; b < 256; b++) has[b] = (rec[b / 8] >> (b % 8)) & 1;
    put_set(r->out, has);
}

static void put_func_name(reader *r, uint32_t k) {
    const uint8_t *rec = record(r, LSF_FUNC, k, LSF_FUNC_SIZE);
    if (rec == NULL) {
        put(r->out, "?");
        return;
    }
    static const char *const kinds[] = { "?", "rule", "unit", "protocol", "as" };
    put(r->out, kinds[rec[18] <= 4 ? rec[18] : 0]);
    put(r->out, " ");
    if (rec[18] == LSF_FN_AS) {
        put(r->out, "#");
        put_u64(r->out, k);
    } else if (le(rec + 8, 4) == LSF_NONE32) {      /* names stripped: its number, as ls_error gives it */
        put(r->out, "#");
        put_u64(r->out, le(rec + 16, 2));
    } else {
        put_name_at(r, (uint32_t)le(rec + 8, 4));
    }
}

/* A field, as its type's name and its own: request_head.target. */
static void put_field(reader *r, uint32_t field) {
    if (field == LSF_NONE16) {
        put(r->out, "-");
        return;
    }
    for (uint32_t k = 0; k < r->sections[LSF_TYPE].count; k++) {
        const uint8_t *t = record(r, LSF_TYPE, k, LSF_TYPE_SIZE);
        if (t == NULL) return;
        uint32_t first = (uint32_t)le(t + 8, 4), count = (uint32_t)le(t + 12, 4);
        if (field < first || field >= first + count) continue;
        const uint8_t *f = record(r, LSF_FIELD, field, LSF_FIELD_SIZE);
        if (f == NULL) return;
        uint32_t tname = (uint32_t)le(t + 16, 4), fname = (uint32_t)le(f + 8, 4);
        if (tname != LSF_NONE32) {
            put_name_at(r, tname);
        } else {
            put(r->out, "t");
            put_u64(r->out, k);
        }
        put(r->out, ".");
        if (fname != LSF_NONE32) {
            put_name_at(r, fname);
        } else {
            put_u64(r->out, field - first);
        }
        return;
    }
    r->bad = true;
    put(r->out, "?");
}

static void put_type(reader *r, uint32_t k) {
    const uint8_t *t = record(r, LSF_TYPE, k, LSF_TYPE_SIZE);
    if (t == NULL) {
        put(r->out, "?");
        return;
    }
    uint32_t name = (uint32_t)le(t + 16, 4);
    static const char *const kinds[] = { "?", "record", "list", "variant", "optional", "frame" };
    put(r->out, kinds[t[0] <= 5 ? t[0] : 0]);
    put(r->out, " ");
    if (name != LSF_NONE32) {
        put_name_at(r, name);
    } else {
        put(r->out, "t");
        put_u64(r->out, k);
    }
}

static void put_count(const lsc_sink *out, uint32_t v) {
    if (v == LSF_NONE32) put(out, "-"); else put_u64(out, v);
}

static void put_value_type(const lsc_sink *out, uint8_t t) {
    static const char *const types[] = { "?", "u64", "i64", "bool", "span", "ispan" };
    put(out, types[t <= 5 ? t : 0]);
}

static void put_indent(const lsc_sink *out, uint32_t depth) {
    put_spaces(out, 2 * depth);
}

static bool list_body(reader *r, uint32_t at, uint32_t end, uint32_t depth);

/* One instruction at `*at`, its bodies after it. */
static bool list_instruction(reader *r, uint32_t *at, uint32_t end, uint32_t depth) {
    const lsc_sink *out = r->out;
    const uint8_t *code = r->bytes + r->sections[LSF_CODE].offset;
    uint8_t op = code[*at];
    if (op >= LSF_OPCODES) {
        put(out, "?? opcode ");
        put_u64(out, op);
        put(out, "\n");
        return false;
    }
    const char *spec = lsf_ops[op].operands;
    uint64_t v[16];
    uint32_t n = 0, p = *at + 1;
    uint32_t bodies[256 + 4096], body_count = 0;
    for (const char *s = spec; *s != '\0'; s++) {
        int width = *s == 'b' ? 1 : *s == 'h' ? 2 : *s == 'w' ? 4 : *s == 'q' ? 8 : 0;
        if (width > 0) {
            if (p + width > end) return false;
            v[n++] = le(code + p, width);
            p += width;
            continue;
        }
        uint32_t count = *s == 'B' ? 1 : *s == 'N' ? (uint32_t)v[n - 3] : (uint32_t)v[n - 2] + 1;
        if (*s == 'N') count = (uint32_t)v[1];
        if (count > sizeof bodies / sizeof bodies[0]) return false;
        for (uint32_t i = 0; i < count; i++) {
            if (p + 4 > end) return false;
            bodies[body_count++] = (uint32_t)le(code + p, 4);
            p += 4;
        }
    }
    put_indent(out, depth);
    put(out, lsf_ops[op].name);
    switch (op) {
    case LSF_OP_CALL:
    case LSF_OP_AS:
        put(out, " ");
        put_u64(out, v[0]);
        put(out, " (");
        put_func_name(r, (uint32_t)v[0]);
        put(out, ")");
        break;
    case LSF_OP_LIT:
    case LSF_OP_LIT_SPAN:
    case LSF_OP_EQ_LIT:
        put(out, " ");
        put_literal(r, (uint32_t)v[0]);
        break;
    case LSF_OP_REP:
    case LSF_OP_SCAN:
    case LSF_OP_SCAN_SET:
        put(out, " ");
        put_class(r, (uint32_t)v[0]);
        put(out, " more ");
        put_class(r, (uint32_t)v[1]);
        put(out, " ");
        if (v[2] == LSF_COUNT_POP) {
            put(out, "{pop}");
        } else {
            put(out, "{");
            put_u64(out, v[2]);
            put(out, ",");
            put_count(out, (uint32_t)v[3]);
            put(out, "}");
        }
        if (op == LSF_OP_SCAN_SET) {
            put(out, " ");
            put_field(r, (uint32_t)v[4]);
        }
        break;
    case LSF_OP_NUM:
        put(out, " base ");
        put_u64(out, v[0]);
        put(out, " more ");
        put_class(r, (uint32_t)v[1]);
        put(out, " ");
        if (v[2] == LSF_COUNT_POP) {
            put(out, "{pop}");
        } else {
            put(out, "{");
            put_u64(out, v[2]);
            put(out, ",");
            put_count(out, (uint32_t)v[3]);
            put(out, "}");
        }
        break;
    case LSF_OP_IN_CLASS:
    case LSF_OP_LTRIM:
    case LSF_OP_RTRIM:
        put(out, " ");
        put_class(r, (uint32_t)v[0]);
        break;
    case LSF_OP_INT: {
        static const char *const formats[] = { "u", "i", "f", "?" };
        static const char *const orders[] = { "", "be", "le", "(pop)" };
        put(out, " ");
        put(out, formats[(v[0] >> 4) & 3]);
        put_u64(out, 8 * (v[0] & 15));
        put(out, orders[(v[0] >> 6) & 3]);
        break;
    }
    case LSF_OP_SIZED: {
        static const char *const orders[] = { "", "be", "le", "?" };
        put(out, " u");
        put_u64(out, 8 * (v[0] & 15));
        put(out, orders[(v[0] >> 6) & 3]);
        put(out, " ");
        put_u64(out, v[1]);
        put(out, "..");
        put_u64(out, v[2]);
        break;
    }
    case LSF_OP_SET:
    case LSF_OP_INTO:
    case LSF_OP_PRESENT:
    case LSF_OP_FIELD:
        put(out, " ");
        put_field(r, (uint32_t)v[0]);
        break;
    case LSF_OP_GET:
        put(out, " up ");
        put_u64(out, v[0]);
        put(out, " ");
        put_field(r, (uint32_t)v[1]);
        break;
    case LSF_OP_TAG:
        put(out, " ");
        put_field(r, (uint32_t)v[0]);
        put(out, " ");
        put_u64(out, v[1]);
        break;
    case LSF_OP_PLACE:
    case LSF_OP_FRAME:
    case LSF_OP_LIST:
        put(out, " ");
        put_type(r, (uint32_t)v[0]);
        break;
    case LSF_OP_CONST:
        put(out, " ");
        put_value_type(out, (uint8_t)v[0]);
        put(out, " ");
        if (v[0] == LSF_V_I64) put_i64(out, v[1]); else put_u64(out, v[1]);
        break;
    case LSF_OP_ADD: case LSF_OP_SUB: case LSF_OP_MUL: case LSF_OP_DIV: case LSF_OP_MOD: case LSF_OP_NEG:
    case LSF_OP_AND: case LSF_OP_SHL: case LSF_OP_SHR: case LSF_OP_EQ: case LSF_OP_NE: case LSF_OP_LT:
    case LSF_OP_LE: case LSF_OP_GT: case LSF_OP_GE: case LSF_OP_MIN: case LSF_OP_MAX:
        put(out, " ");
        put_value_type(out, (uint8_t)v[0]);
        break;
    case LSF_OP_QUERY: {
        static const char *const kinds[] = { "?", "count", "any", "all", "find" };
        put(out, " ");
        put(out, kinds[v[0] <= 4 ? v[0] : 0]);
        break;
    }
    case LSF_OP_UNIQUE:
        put(out, " ");
        if (v[0] == LSF_IT) put(out, "it"); else put_field(r, (uint32_t)v[0]);
        if (v[1]) put(out, " icase");
        break;
    case LSF_OP_CHECK: {
        const uint8_t *c = record(r, LSF_CHECK, (uint32_t)v[0], LSF_CHECK_SIZE);
        put(out, " ");
        if (c == NULL) {
            put(out, "?");
        } else if (c[0] == LSF_C_UNNAMED) {
            put(out, "line ");
            put_u64(out, le(c + 8, 4));
        } else {
            put_name_at(r, (uint32_t)le(c + 4, 4));
        }
        break;
    }
    case LSF_OP_PAD:
    case LSF_OP_ALIGN:
        put(out, " ");
        if (v[0] == 0) put(out, "pop"); else put_u64(out, v[0]);
        put(out, " ");
        if (v[1] == LSF_ANY_BYTE) {
            put(out, "any");
        } else {
            put(out, "'");
            put_byte_text(out, (uint8_t)v[1], '\'');
            put(out, "'");
        }
        break;
    case LSF_OP_CRC: {
        const uint8_t *t = record(r, LSF_TABLE, (uint32_t)v[0], LSF_TABLE_SIZE);
        if (t != NULL) {
            put(out, " width ");
            put_u64(out, t[0]);
            put(out, " poly 0x");
            put_hex(out, le(t + 24, 8), 16);
            put(out, " init 0x");
            put_hex(out, le(t + 8, 8), 16);
            put(out, t[1] ? " refin" : "");
            put(out, t[2] ? " refout" : "");
            put(out, " xorout 0x");
            put_hex(out, le(t + 16, 8), 16);
        }
        break;
    }
    case LSF_OP_UNIT:
    case LSF_OP_DISCARD: {
        const uint8_t *u = record(r, LSF_UNIT, (uint32_t)v[0], LSF_UNIT_SIZE);
        put(out, " ");
        if (u != NULL) put_name_at(r, (uint32_t)le(u + 12, 4));
        if (op == LSF_OP_UNIT) {
            put(out, " -> u");
            put_u64(out, v[1]);
        }
        if (v[n - 1]) put(out, " in[pop]");
        break;
    }
    case LSF_OP_RUN:
    case LSF_OP_RUN_UNTIL: {
        const uint8_t *pr = record(r, LSF_PROTO, (uint32_t)v[0], LSF_PROTO_SIZE);
        put(out, " ");
        if (pr != NULL) put_name_at(r, (uint32_t)le(pr + 12, 4));
        break;
    }
    case LSF_OP_DELIVER:
    case LSF_OP_UREF:
        put(out, " u");
        put_u64(out, v[0]);
        break;
    case LSF_OP_VGET:
    case LSF_OP_VSET:
        put(out, " v");
        put_u64(out, v[0]);
        break;
    case LSF_OP_SIGNAL:
        put(out, " ");
        put_u64(out, v[0]);
        break;
    case LSF_OP_SWITCH: {
        put(out, " ");
        uint32_t keys = (uint32_t)v[0];
        const uint8_t *count = record(r, LSF_KEYS, keys, 8);
        if (count == NULL || le(count, 8) != v[1]) {
            r->bad = true;
            break;
        }
        put(out, v[2] ? "default" : "no default");
        break;
    }
    case LSF_OP_ALT:
        put(out, " depth ");
        put_u64(out, v[3]);
        if (v[2] != 0xff) {
            put(out, " end ");
            put_u64(out, v[2]);
        }
        break;
    default:
        for (uint32_t i = 0; i < n; i++) {
            put(out, " ");
            put_u64(out, v[i]);
        }
        break;
    }
    put(out, "\n");
    /* The bodies. */
    uint32_t from = p;
    for (uint32_t i = 0; i < body_count; i++) {
        if (body_count > 1 || op == LSF_OP_IF || op == LSF_OP_ALT || op == LSF_OP_SWITCH) {
            put_indent(out, depth + 1);
            switch (op) {
            case LSF_OP_IF:
                put(out, i == 0 ? "then:\n" : "else:\n");
                break;
            case LSF_OP_ALT: {
                const uint8_t *t = record(r, LSF_TABLE, (uint32_t)v[0], LSF_TABLE_SIZE);
                uint8_t has[256];
                for (unsigned b = 0; b < 256; b++) has[b] = t != NULL && t[b] == i;
                put_set(out, has);
                put(out, ":\n");
                break;
            }
            case LSF_OP_SWITCH:
                if (i < v[1]) {
                    const uint8_t *key = record(r, LSF_KEYS, (uint32_t)v[0] + 1 + i, 8);
                    put(out, "case ");
                    if (key != NULL) put_u64(out, le(key, 8));
                    put(out, ":\n");
                } else {
                    put(out, "default:\n");
                }
                break;
            default:
                put(out, "body:\n");
                break;
            }
        }
        if (bodies[i] == 0 || from + bodies[i] > end) return false;
        if (!list_body(r, from, from + bodies[i], depth + (body_count > 1 || op == LSF_OP_IF || op == LSF_OP_ALT || op == LSF_OP_SWITCH ? 2 : 1))) return false;
        from += bodies[i];
    }
    *at = from;
    return true;
}

/* The instructions in [at, end): the last is END, which isn't listed. */
static bool list_body(reader *r, uint32_t at, uint32_t end, uint32_t depth) {
    const uint8_t *code = r->bytes + r->sections[LSF_CODE].offset;
    while (at < end) {
        if (code[at] == LSF_OP_END) return at + 1 == end;
        if (!list_instruction(r, &at, end, depth)) return false;
    }
    return false;
}

bool lsc_list_code(const lsc_compiled *compiled, const lsc_sink *out) {
    reader r = { .bytes = compiled->bytes, .size = compiled->size, .out = out };
    if (compiled->size < LSF_HEADER_SIZE + 16 * LSF_SECTIONS) return false;
    for (int s = 1; s <= LSF_SECTIONS; s++) {
        const uint8_t *e = compiled->bytes + LSF_HEADER_SIZE + 16 * (s - 1);
        r.sections[s].offset = (uint32_t)le(e + 4, 4);
        r.sections[s].size = (uint32_t)le(e + 8, 4);
        r.sections[s].count = (uint32_t)le(e + 12, 4);
        if ((uint64_t)r.sections[s].offset + r.sections[s].size > compiled->size) return false;
    }
    uint32_t code_size = r.sections[LSF_CODE].size;
    for (uint32_t k = 0; k < r.sections[LSF_FUNC].count; k++) {
        const uint8_t *f = record(&r, LSF_FUNC, k, LSF_FUNC_SIZE);
        if (f == NULL) return false;
        uint32_t at = (uint32_t)le(f, 4), size = (uint32_t)le(f + 4, 4);
        uint32_t frame = (uint32_t)le(f + 12, 2), result_type = (uint32_t)le(f + 14, 2);
        static const char *const results[] = { "", " -> push", " -> current", " -> optional" };
        if (k > 0) put(out, "\n");
        put(out, "func ");
        put_u64(out, k);
        put(out, " ");
        put_func_name(&r, k);
        if (frame != LSF_NONE16) {
            put(out, " (");
            const uint8_t *t = record(&r, LSF_TYPE, frame, LSF_TYPE_SIZE);
            put_u64(out, t != NULL ? le(t + 12, 4) : 0);
            put(out, " args)");
        }
        put(out, results[f[19] <= 3 ? f[19] : 0]);
        if (result_type != LSF_NONE16 && f[19] == LSF_RESULT_CURRENT) {
            put(out, " ");
            put_type(&r, result_type);
        } else if (result_type != LSF_NONE16 && f[19] == LSF_RESULT_OPTIONAL) {
            put(out, " ");
            put_field(&r, result_type);
        }
        put(out, "\n");
        if ((uint64_t)at + size > code_size || size == 0) return false;
        /* A function is a body whose last instruction is RET. */
        const uint8_t *code = r.bytes + r.sections[LSF_CODE].offset;
        uint32_t end = at + size;
        while (at < end) {
            if (code[at] == LSF_OP_RET && at + 1 == end) {
                put(out, "  RET\n");
                at++;
                break;
            }
            if (!list_instruction(&r, &at, end, 1)) {
                put(out, "  ?? can't read on\n");
                return false;
            }
        }
        if (at != end) return false;
    }
    return !r.bad;
}
