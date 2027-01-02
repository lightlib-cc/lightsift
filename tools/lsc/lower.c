/*
 * lower.c — the compiled format (ROADMAP 2.1).
 *
 * lsc_lower takes a program lsc_check, lsc_layout, lsc_analyze and
 * lsc_bound accepted and writes its compiled format (docs/vm.md): every
 * unit, protocol and rule as code for the engine's instructions, and the
 * tables the code names. The code means what run.c, the reference
 * interpreter, does over the tree, term for term:
 *
 *   - Values flow as run.c's dest says. A term's value is pushed, set into
 *     a field of the current record (SET, or INTO ... OUT for one held
 *     whole or by pointer), or is the current record itself; or dropped.
 *     A record nothing keeps is a FRAME. The level a record is built in
 *     opens where the term that builds it starts, so a sequence before it
 *     changes nothing.
 *   - A rule is a function for each set of constant arguments, as
 *     docs/language.md's Parameters says, and for each way its value is
 *     taken: pushed, built in the current record, built as an optional
 *     held by it, or dropped.
 *   - A decision is an ALT over lsc_analyze's dispatch, node by node: a
 *     node looks `depth` bytes ahead, and nothing is consumed before the
 *     alternative taken runs from its start, as run.c decides.
 *   - `s as t` is a function of its own over the span; what t's
 *     expressions use from around it (fields, parameters, matched, it, acc,
 *     index) it gets as arguments.
 *   - `matched` is the span from a mark the record makes at its start.
 *
 * Two fused forms come out of it: adjacent literals are one LIT, and
 * MARK SCAN SPAN SET is SCAN_SET.
 *
 * Like the rest of lsc's library, it takes its memory from the caller and
 * calls nothing in liblightc.a.
 */

#include "lsc.h"
#include "lsf.h"

#define NONE UINT32_MAX

static const char out_of_memory[] = "out of memory: lsc ran out of the memory it was given here";

/* --- Growing bytes --------------------------------------------------------------- */

typedef struct {
    uint8_t *data;
    uint32_t size, room;
} buffer;

typedef struct lw lw;

/* A TYPE: one of the program's, a record a unit keeps another kind of
 * value in (wrapped), or a frame (kinds and frame_types). */
typedef struct {
    const lsc_type *type;
    const lsc_type *wrapped;
    uint8_t        *kinds;
    uint32_t       *frame_types;
    uint32_t        first_field, fields;
} type_entry;
typedef struct fx fx;

/* --- Functions --------------------------------------------------------------------- */

typedef struct {
    uint8_t         kind;        /* LSF_FN_* */
    uint8_t         result;      /* LSF_RESULT_* */
    uint8_t         result_kind; /* PUSH: an LSF_K_* */
    uint32_t        result_type; /* PUSH of a list: its TYPE; CURRENT: the TYPE; OPTIONAL: the presence FIELD */
    const lsc_decl *decl;
    const lsc_term *term;        /* an as's */
    uint64_t       *consts;      /* a rule's constant arguments, by parameter */
    bool            skip;        /* a unit's, for skip: the value dropped */
    bool            done;
    buffer          code;
    uint32_t        frame;       /* TYPE, or NONE */
    uint32_t        vars;        /* a protocol's: the TYPE of its variables, or NONE */
    uint32_t        at;          /* in CODE, once laid out */
} function;

typedef struct {
    uint8_t  kind;               /* LSF_C_* */
    uint32_t id, name, line;
    uint32_t func, from, to;     /* in the function's code */
} check_range;

struct lw {
    lsc_program *program;
    lsc_memory  *memory;
    lsc_error   *error;
    bool         failed;

    const lsc_source **sources;  /* by file id */
    uint32_t           source_count;

    type_entry      *types;
    uint32_t         type_count, type_room, field_count;
    buffer           type_bytes, field_bytes;

    function **funcs;            /* each on its own, so that pointers to them last */
    uint32_t  func_count, func_room;

    check_range *checks;
    uint32_t     check_count, check_room;

    buffer   classes, lits, lit_bytes, tables, keys, names;
    uint32_t class_count, lit_count, table_count, key_count;
    uint32_t crcs[64], crc_count;
};

/* --- Failing and memory --------------------------------------------------------- */

static bool fail(lw *l, lsc_pos pos, uint32_t length, const char *message) {
    if (!l->failed) {
        l->failed = true;
        *l->error = (lsc_error){ .pos = pos, .length = length, .message = message };
    }
    return false;
}

static const lsc_pos nowhere = { LSC_NO_FILE, 0 };

static void *allocate(lw *l, size_t size) {
    void *p = lsc_allocate(l->memory, size == 0 ? 1 : size);
    if (p == NULL) {
        fail(l, nowhere, 0, out_of_memory);
    }
    return p;
}

static bool grow(lw *l, buffer *b, uint32_t more) {
    if (l->failed) return false;
    if ((uint64_t)b->size + more > LSF_MAX_SIZE) {
        return fail(l, nowhere, 0, "a compiled format past 16 MiB, the most docs/vm.md allows");
    }
    if (b->size + more <= b->room) return true;
    uint32_t room = b->room == 0 ? 256 : b->room;
    while (room < b->size + more) room *= 2;
    uint8_t *data = allocate(l, room);
    if (data == NULL) return false;
    for (uint32_t i = 0; i < b->size; i++) data[i] = b->data[i];
    b->data = data;
    b->room = room;
    return true;
}

static void put8(lw *l, buffer *b, uint64_t v) {
    if (grow(l, b, 1)) b->data[b->size++] = (uint8_t)v;
}

static void put16(lw *l, buffer *b, uint64_t v) {
    put8(l, b, v & 0xff);
    put8(l, b, (v >> 8) & 0xff);
}

static void put32(lw *l, buffer *b, uint64_t v) {
    put16(l, b, v & 0xffff);
    put16(l, b, (v >> 16) & 0xffff);
}

static void put64(lw *l, buffer *b, uint64_t v) {
    put32(l, b, v & 0xffffffffu);
    put32(l, b, v >> 32);
}

static void put_bytes(lw *l, buffer *b, const uint8_t *p, uint32_t n) {
    if (!grow(l, b, n)) return;
    for (uint32_t i = 0; i < n; i++) b->data[b->size++] = p[i];
}

static void patch32(buffer *b, uint32_t at, uint32_t v) {
    if (at + 4 > b->size) return;
    for (int i = 0; i < 4; i++) b->data[at + i] = (uint8_t)(v >> (8 * i));
}

static bool same_bytes(const uint8_t *a, const uint8_t *b, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) {
        if (a[i] != b[i]) return false;
    }
    return true;
}

static bool same_name(lsc_bytes a, lsc_bytes b) {
    return a.length == b.length && same_bytes(a.data, b.data, a.length);
}

/* --- Names, classes, literals, tables, keys ------------------------------------------ */

static uint32_t name_of(lw *l, lsc_bytes name) {
    if (l->failed) return 0;   /* the records may not all be there */
    if (name.length == 0) return LSF_NONE32;
    for (uint32_t at = 0; at < l->names.size; at += 1u + l->names.data[at]) {
        if (l->names.data[at] == name.length && same_bytes(l->names.data + at + 1, name.data, name.length)) return at;
    }
    uint32_t at = l->names.size;
    put8(l, &l->names, name.length > 255 ? 255 : name.length);
    put_bytes(l, &l->names, name.data, name.length > 255 ? 255 : name.length);
    return at;
}

static uint32_t name_text(lw *l, const char *a, lsc_bytes b) {
    uint8_t text[256];
    uint32_t n = 0;
    for (; a[n] != '\0' && n < 255; n++) text[n] = (uint8_t)a[n];
    for (uint32_t i = 0; i < b.length && n < 255; i++) text[n++] = b.data[i];
    return name_of(l, (lsc_bytes){ text, n });
}

static uint32_t class_index(lw *l, const lsc_byteset *set) {
    if (l->failed) return 0;   /* the records may not all be there */
    uint8_t bits[32];
    for (int i = 0; i < 32; i++) bits[i] = (uint8_t)(set->bits[i / 8] >> (8 * (i % 8)));
    for (uint32_t k = 0; k < l->class_count; k++) {
        if (same_bytes(l->classes.data + 32 * k, bits, 32)) return k;
    }
    put_bytes(l, &l->classes, bits, 32);
    return l->class_count++;
}

static uint32_t lit_index(lw *l, const uint8_t *bytes, uint32_t length, bool icase) {
    if (l->failed) return 0;   /* the records may not all be there */
    for (uint32_t k = 0; k < l->lit_count; k++) {
        const uint8_t *r = l->lits.data + LSF_LIT_SIZE * k;
        uint32_t off = (uint32_t)r[0] | (uint32_t)r[1] << 8 | (uint32_t)r[2] << 16 | (uint32_t)r[3] << 24;
        uint32_t len = (uint32_t)r[4] | (uint32_t)r[5] << 8 | (uint32_t)r[6] << 16 | (uint32_t)r[7] << 24;
        if (len == length && (r[8] & LSF_LIT_ICASE) == (icase ? LSF_LIT_ICASE : 0) &&
            same_bytes(l->lit_bytes.data + off, bytes, length)) {
            return k;
        }
    }
    /* The offset is fixed up once the records' size is known. */
    put32(l, &l->lits, l->lit_bytes.size);
    put32(l, &l->lits, length);
    put32(l, &l->lits, icase ? LSF_LIT_ICASE : 0);
    put_bytes(l, &l->lit_bytes, bytes, length);
    return l->lit_count++;
}

static uint32_t table_index(lw *l, const uint8_t *table) {
    if (l->failed) return 0;   /* the records may not all be there */
    for (uint32_t k = 0; k < l->table_count; k++) {
        if (same_bytes(l->tables.data + LSF_TABLE_SIZE * k, table, LSF_TABLE_SIZE)) return k;
    }
    put_bytes(l, &l->tables, table, LSF_TABLE_SIZE);
    return l->table_count++;
}

static uint64_t reflect(uint64_t x, uint32_t bits) {
    uint64_t y = 0;
    for (uint32_t i = 0; i < bits; i++) y = (y << 1) | ((x >> i) & 1);
    return y;
}

/* A crc model: its constants, then the 256 entries of docs/vm.md's CRC.
 * Reflected in, the register is kept reflected and right-aligned; else
 * left-aligned in 64 bits. Either way an entry is the register after one
 * byte fed to a register of zero. */
static uint32_t crc_index(lw *l, uint64_t width, uint64_t poly, uint64_t init, bool in, bool out, uint64_t xor_out) {
    if (l->failed) return 0;   /* the records may not all be there */
    uint8_t head[LSF_TABLE_SIZE] = { 0 };
    head[0] = (uint8_t)width;
    head[1] = in;
    head[2] = out;
    for (int i = 0; i < 8; i++) {
        head[8 + i] = (uint8_t)(init >> (8 * i));
        head[16 + i] = (uint8_t)(xor_out >> (8 * i));
        head[24 + i] = (uint8_t)(poly >> (8 * i));
    }
    for (uint32_t i = 0; i < l->crc_count; i++) {
        if (same_bytes(l->tables.data + LSF_TABLE_SIZE * l->crcs[i], head, LSF_TABLE_SIZE)) return l->crcs[i];
    }
    if (l->crc_count == sizeof l->crcs / sizeof l->crcs[0]) {
        fail(l, nowhere, 0, "more than 64 crc models in one format");
        return 0;
    }
    uint32_t index = l->table_count;
    l->crcs[l->crc_count++] = index;
    put_bytes(l, &l->tables, head, LSF_TABLE_SIZE);
    uint64_t mask = width == 64 ? UINT64_MAX : ((uint64_t)1 << width) - 1;
    for (uint32_t i = 0; i < 256; i++) {
        uint64_t c;
        if (in) {
            uint64_t rpoly = reflect(poly & mask, (uint32_t)width);
            c = i;
            for (int b = 0; b < 8; b++) c = (c & 1) ? (c >> 1) ^ rpoly : c >> 1;
        } else {
            uint64_t p = (poly & mask) << (64 - width);
            c = (uint64_t)i << 56;
            for (int b = 0; b < 8; b++) c = (c >> 63) ? (c << 1) ^ p : c << 1;
        }
        put64(l, &l->tables, c);
    }
    l->table_count += 9;
    return index;
}

/* --- Types and fields ------------------------------------------------------------------ */

/* TYPE is numbered as code asks for types: first the C types, in the
 * header's order, then any other the code builds, then frames and the
 * records units keep a value of another kind in. FIELD is numbered when a
 * type is; the records are written at the end, once every type the fields
 * name has its number. */

static bool is_aggregate(const lsc_type *t) {
    return t != NULL && (t->kind == LSC_TY_RECORD || t->kind == LSC_TY_VARIANT || t->kind == LSC_TY_OPTIONAL);
}

/* The FIELD kind of a value of `t` held whole, or by pointer. */
static uint8_t kind_of(const lsc_type *t, bool by_pointer) {
    if (t == NULL) return LSF_K_NONE;
    if (by_pointer) return LSF_K_POINTER;
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_BOOL: return LSF_K_BOOL;
    case LSC_TY_SPAN: return LSF_K_SPAN;
    case LSC_TY_LIST: return LSF_K_LIST;
    case LSC_TY_FLOAT: return t->width == 4 ? LSF_K_F32 : LSF_K_F64;
    case LSC_TY_INT:
        switch (t->width) {
        case 1:  return t->is_signed ? LSF_K_I8 : LSF_K_U8;
        case 2:  return t->is_signed ? LSF_K_I16 : LSF_K_U16;
        case 3:
        case 4:  return t->is_signed ? LSF_K_I32 : LSF_K_U32;
        default: return t->is_signed ? LSF_K_I64 : LSF_K_U64;
        }
    default:
        return LSF_K_INLINE;
    }
}

static uint32_t field_total(const lsc_type *t) {
    uint32_t n = 0;
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_RECORD:
        for (const lsc_member *m = t->members; m != NULL; m = m->next) n += m->type->kind == LSC_TY_OPTIONAL ? 2 : 1;
        return n;
    case LSC_TY_VARIANT:
        for (const lsc_member *m = t->members; m != NULL; m = m->next) n++;
        return n + 1;
    case LSC_TY_OPTIONAL:
        return 2;
    default:
        return 1;
    }
}

static bool grow_types(lw *l) {
    if (l->type_count < l->type_room) return true;
    uint32_t room = l->type_room == 0 ? 64 : l->type_room * 2;
    type_entry *types = allocate(l, room * sizeof *types);
    if (types == NULL) return false;
    for (uint32_t i = 0; i < l->type_count; i++) types[i] = l->types[i];
    l->types = types;
    l->type_room = room;
    return true;
}

static uint32_t new_entry(lw *l, type_entry e, uint32_t fields) {
    if (!grow_types(l)) return NONE;
    if (l->type_count >= 0xffff) {
        fail(l, nowhere, 0, "more than 65535 types: the compiled format numbers them in 16 bits");
        return NONE;
    }
    e.first_field = l->field_count;
    e.fields = fields;
    l->field_count += fields;
    l->types[l->type_count] = e;
    return l->type_count++;
}

/* The TYPE of a record, variant, optional or list, numbered if it isn't. */
static uint32_t type_find(lw *l, const lsc_type *t) {
    if (t == NULL || !(is_aggregate(t) || t->kind == LSC_TY_LIST)) return NONE;
    for (uint32_t k = 0; k < l->type_count; k++) {
        if (l->types[k].type == t) return k;
    }
    return new_entry(l, (type_entry){ .type = t }, field_total(t));
}

/* The record a unit whose value isn't a record, variant or optional keeps
 * it in: one field at 0. */
static uint32_t wrapper_of(lw *l, const lsc_type *t) {
    for (uint32_t k = 0; k < l->type_count; k++) {
        if (l->types[k].type == NULL && l->types[k].wrapped == t) return k;
    }
    return new_entry(l, (type_entry){ .wrapped = t }, 1);
}

/* A frame: parameters or variables, field i at 16 i. Two the same are one. */
static uint32_t frame_of(lw *l, const uint8_t *kinds, const uint32_t *types, uint32_t n) {
    if (n == 0) return NONE;
    for (uint32_t k = 0; k < l->type_count; k++) {
        const type_entry *e = &l->types[k];
        if (e->type != NULL || e->wrapped != NULL || e->fields != n) continue;
        bool same = true;
        for (uint32_t i = 0; i < n && same; i++) same = e->kinds[i] == kinds[i] && e->frame_types[i] == types[i];
        if (same) return k;
    }
    uint8_t *k8 = allocate(l, n);
    uint32_t *t32 = allocate(l, n * sizeof *t32);
    if (k8 == NULL || t32 == NULL) return NONE;
    for (uint32_t i = 0; i < n; i++) {
        k8[i] = kinds[i];
        t32[i] = types[i];
    }
    return new_entry(l, (type_entry){ .kinds = k8, .frame_types = t32 }, n);
}

static uint32_t first_field(lw *l, uint32_t k) {
    return k == NONE ? NONE : l->types[k].first_field;
}

/* The field member `m` of record or variant `t` is: an optional member's
 * presence flag, its value the field after. */
static uint32_t member_field(lw *l, const lsc_type *t, const lsc_member *m) {
    uint32_t k = type_find(l, t);
    if (k == NONE) return NONE;
    uint32_t f = l->types[k].first_field + (t->kind == LSC_TY_VARIANT ? 1 : 0);
    for (const lsc_member *x = t->members; x != NULL; x = x->next) {
        if (x == m) return f;
        f += t->kind == LSC_TY_RECORD && x->type->kind == LSC_TY_OPTIONAL ? 2 : 1;
    }
    return NONE;
}

static uint32_t member_number(const lsc_type *t, const lsc_member *m) {
    uint32_t i = 0;
    for (const lsc_member *x = t->members; x != NULL; x = x->next, i++) {
        if (x == m) return i;
    }
    return NONE;
}

static const lsc_member *nth_member(const lsc_type *t, uint32_t i) {
    const lsc_member *m = t->members;
    while (m != NULL && i-- > 0) m = m->next;
    return m;
}

/* Whether `field` is a presence flag: an optional member's, or an optional's. */
static bool is_presence(lw *l, uint32_t field) {
    for (uint32_t k = 0; k < l->type_count; k++) {
        const type_entry *e = &l->types[k];
        if (field < e->first_field || field >= e->first_field + e->fields) continue;
        if (e->type == NULL) return false;
        if (e->type->kind == LSC_TY_OPTIONAL) return field == e->first_field;
        if (e->type->kind != LSC_TY_RECORD) return false;
        uint32_t f = e->first_field;
        for (const lsc_member *m = e->type->members; m != NULL; m = m->next) {
            if (m->type->kind == LSC_TY_OPTIONAL) {
                if (f == field) return true;
                f += 2;
            } else {
                f++;
            }
        }
        return false;
    }
    return false;
}

/* The FRAME field kind and TYPE of a value of `t` on the expression stack. */
static uint8_t stack_kind(lw *l, const lsc_type *t, uint32_t *type) {
    *type = NONE;
    if (t == NULL) return LSF_K_NONE;
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_INT:      return t->is_signed ? LSF_K_I64 : LSF_K_U64;
    case LSC_TY_BOOL:     return LSF_K_BOOL;
    case LSC_TY_SPAN:     return LSF_K_SPAN;
    case LSC_TY_FLOAT:    return t->width == 4 ? LSF_K_F32 : LSF_K_F64;
    case LSC_TY_LIST:     *type = type_find(l, t); return LSF_K_LIST;
    case LSC_TY_OPTIONAL: *type = type_find(l, t); return LSF_K_OPTIONAL;
    default:              *type = type_find(l, t); return LSF_K_POINTER;
    }
}

static uint32_t c_size(const lsc_type *t) {
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_BOOL:  return 1;
    case LSC_TY_INT:
    case LSC_TY_FLOAT: return t->width == 3 ? 4 : t->width;
    case LSC_TY_SPAN:
    case LSC_TY_LIST:  return 16;
    default:           return t->size;
    }
}

static uint32_t c_align(const lsc_type *t) {
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_SPAN:
    case LSC_TY_LIST:  return 8;
    case LSC_TY_INT:
    case LSC_TY_FLOAT:
    case LSC_TY_BOOL:  return c_size(t);
    default:           return t->align;
    }
}

static void add_field(lw *l, uint32_t offset, uint8_t kind, uint32_t type, uint32_t name) {
    put32(l, &l->field_bytes, offset);
    put8(l, &l->field_bytes, kind);
    put8(l, &l->field_bytes, 0);
    put16(l, &l->field_bytes, type == NONE ? LSF_NONE16 : type);
    put32(l, &l->field_bytes, name);
}

static void type_record(lw *l, uint8_t kind, uint32_t align, uint32_t size, uint32_t first, uint32_t count, uint32_t name) {
    put8(l, &l->type_bytes, kind);
    put8(l, &l->type_bytes, 0);
    put16(l, &l->type_bytes, align);
    put32(l, &l->type_bytes, size);
    put32(l, &l->type_bytes, first);
    put32(l, &l->type_bytes, count);
    put32(l, &l->type_bytes, name);
}

static lsc_bytes text(const char *s) {
    uint32_t n = 0;
    while (s[n] != '\0') n++;
    return (lsc_bytes){ (const uint8_t *)s, n };
}

/* Every type's record and its fields', in TYPE order: writing them can
 * number more, which come after. */
static void write_types(lw *l) {
    for (uint32_t k = 0; k < l->type_count && !l->failed; k++) {
        type_entry e = l->types[k];
        const lsc_type *t = e.type;
        if (e.wrapped != NULL) {
            add_field(l, 0, kind_of(e.wrapped, false), type_find(l, e.wrapped), LSF_NONE32);
            uint32_t size = c_size(e.wrapped), align = c_align(e.wrapped);
            type_record(l, LSF_T_RECORD, align, (size + align - 1) / align * align, e.first_field, 1, LSF_NONE32);
            continue;
        }
        if (t == NULL) {
            for (uint32_t i = 0; i < e.fields; i++) add_field(l, 16 * i, e.kinds[i], e.frame_types[i], LSF_NONE32);
            type_record(l, LSF_T_FRAME, 8, 16 * e.fields, e.first_field, e.fields, LSF_NONE32);
            continue;
        }
        uint32_t name = t->kind == LSC_TY_RECORD || t->kind == LSC_TY_VARIANT ? name_of(l, t->name) : LSF_NONE32;
        switch ((lsc_type_kind)t->kind) {
        case LSC_TY_RECORD: {
            uint32_t f = e.first_field;
            for (const lsc_member *m = t->members; m != NULL; m = m->next) {
                if (m->type->kind == LSC_TY_OPTIONAL) {
                    const lsc_type *v = m->type->element;
                    add_field(l, m->offset - m->pad_before - 1, LSF_K_PRESENCE, f + 1, name_text(l, "has_", m->name));
                    add_field(l, m->offset, kind_of(v, m->by_pointer), type_find(l, v), name_of(l, m->name));
                    f += 2;
                } else {
                    add_field(l, m->offset, kind_of(m->type, m->by_pointer), type_find(l, m->type), name_of(l, m->name));
                    f++;
                }
            }
            type_record(l, LSF_T_RECORD, t->align, t->size, e.first_field, e.fields, name);
            break;
        }
        case LSC_TY_VARIANT:
            add_field(l, 0, LSF_K_TAG, NONE, name_of(l, text("tag")));
            for (const lsc_member *m = t->members; m != NULL; m = m->next) {
                add_field(l, m->type == NULL ? t->value_offset : m->offset, kind_of(m->type, m->by_pointer),
                          type_find(l, m->type), name_of(l, m->name));
            }
            type_record(l, LSF_T_VARIANT, t->align, t->size, e.first_field, e.fields, name);
            break;
        case LSC_TY_OPTIONAL:
            add_field(l, 0, LSF_K_PRESENCE, e.first_field + 1, name_of(l, text("has")));
            add_field(l, t->value_offset, kind_of(t->element, t->by_pointer), type_find(l, t->element),
                      name_of(l, text("value")));
            type_record(l, LSF_T_OPTIONAL, t->align, t->size, e.first_field, 2, name);
            break;
        case LSC_TY_LIST:
            add_field(l, 0, kind_of(t->element, false), type_find(l, t->element), LSF_NONE32);
            type_record(l, LSF_T_LIST, 8, 16, e.first_field, 1, LSF_NONE32);
            break;
        default:
            break;
        }
    }
}

/* --- Functions being compiled ------------------------------------------------------- */

typedef enum { S_RECORD, S_ELEMENT, S_FOLD, S_BOUNDARY } scope_kind;

/* What the names inside a term or expression see: run.c's frames. */
typedef struct scope {
    struct scope   *up;
    uint8_t         kind;      /* scope_kind */
    const lsc_type *type;      /* RECORD: its type, or NULL; ELEMENT: the element's */
    uint32_t        level;     /* RECORD with a type: the level it's built in */
    uint32_t        mark;      /* RECORD: its mark, for matched, or NONE */
} scope;

/* A protocol's names: units bound by let, and vars. */
typedef struct binding {
    struct binding *up;
    lsc_bytes       name;
    bool            is_var;
    uint32_t        slot;
} binding;

/* What an as's function takes from around it. */
typedef struct {
    const lsc_expr *expr;     /* the first that needs it */
} capture;

struct fx {
    lw             *l;
    uint32_t        index;     /* in l->funcs */
    buffer         *code;
    const lsc_decl *decl;      /* the rule, unit or protocol whose copy it is */
    const uint64_t *consts;    /* by parameter */
    fx             *parent;    /* an as's: the function its expression is in */
    scope          *scopes;
    uint32_t        levels;    /* records open, PLACE, FRAME, INTO and ELEM */
    uint32_t        marks;
    capture        *captures;
    uint32_t        capture_count, capture_room;

    /* A literal not yet written, so that adjacent ones are one LIT. */
    uint8_t        *pending;
    uint32_t        pending_length, pending_room;
    bool            pending_icase;

    /* Protocols. */
    binding        *bindings;
    uint32_t        units, vars;
    uint8_t         var_kinds[256];
    uint32_t        blocks;    /* bodies open */
    uint32_t        loop;      /* the blocks open at the innermost LOOP's body */
};

static uint32_t here(fx *f);

static void flush_literal(fx *f) {
    if (f->pending_length == 0) return;
    uint32_t k = lit_index(f->l, f->pending, f->pending_length, f->pending_icase);
    f->pending_length = 0;
    put8(f->l, f->code, LSF_OP_LIT);
    put16(f->l, f->code, k);
}

/* An instruction's opcode. The marks MARK opens and SPAN closes are
 * counted, so MATCHED can name the record's by how deep it is. */
static void op(fx *f, uint8_t code) {
    flush_literal(f);
    put8(f->l, f->code, code);
    if (code == LSF_OP_MARK) f->marks++;
    if (code == LSF_OP_SPAN) f->marks--;
}

static void o8(fx *f, uint64_t v) { put8(f->l, f->code, v); }
static void o16(fx *f, uint64_t v) {
    if (v > 0xffff && v != NONE) fail(f->l, nowhere, 0, "an index past 65535: the compiled format holds 16 bits there");
    put16(f->l, f->code, v);
}
static void o32(fx *f, uint64_t v) { put32(f->l, f->code, v); }
static void o64(fx *f, uint64_t v) { put64(f->l, f->code, v); }

static uint32_t here(fx *f) {
    return f->code->size;
}

/* A body's length slot, and the body's start. */
static uint32_t slot(fx *f) {
    uint32_t at = here(f);
    o32(f, 0);
    return at;
}

static uint32_t body_start(fx *f) {
    flush_literal(f);
    return here(f);
}

static void body_end(fx *f, uint32_t slot_at, uint32_t start) {
    op(f, LSF_OP_END);
    patch32(f->code, slot_at, here(f) - start);
}

static void literal(fx *f, const uint8_t *bytes, uint32_t length, bool icase) {
    if (f->pending_length > 0 && f->pending_icase != icase) flush_literal(f);
    if (f->pending_length + length > f->pending_room) {
        uint32_t room = f->pending_room == 0 ? 64 : f->pending_room;
        while (room < f->pending_length + length) room *= 2;
        uint8_t *p = allocate(f->l, room);
        if (p == NULL) return;
        for (uint32_t i = 0; i < f->pending_length; i++) p[i] = f->pending[i];
        f->pending = p;
        f->pending_room = room;
    }
    for (uint32_t i = 0; i < length; i++) f->pending[f->pending_length++] = bytes[i];
    f->pending_icase = icase;
}

static void constant(fx *f, uint8_t type, uint64_t v) {
    op(f, LSF_OP_CONST);
    o8(f, type);
    o64(f, v);
}

/* --- Requesting functions --------------------------------------------------------- */

static uint32_t param_count(const lsc_decl *d) {
    uint32_t n = 0;
    for (const lsc_param *p = d->params; p != NULL; p = p->next) n++;
    return n;
}

static uint32_t new_function(lw *l) {
    if (l->func_count == l->func_room) {
        uint32_t room = l->func_room == 0 ? 64 : l->func_room * 2;
        function **funcs = allocate(l, room * sizeof *funcs);
        if (funcs == NULL) return NONE;
        for (uint32_t i = 0; i < l->func_count; i++) funcs[i] = l->funcs[i];
        l->funcs = funcs;
        l->func_room = room;
    }
    if ((l->funcs[l->func_count] = allocate(l, sizeof (function))) == NULL) return NONE;
    *l->funcs[l->func_count] = (function){ .frame = NONE, .result_type = NONE, .vars = NONE };
    if (l->func_count >= 0xffff) {
        fail(l, nowhere, 0, "more than 65535 functions: the compiled format numbers them in 16 bits");
        return NONE;
    }
    return l->func_count++;
}

/* The parameters a function of `d` takes at run time: those that aren't
 * constant in every call. */
static uint32_t runtime_frame(lw *l, const lsc_decl *d) {
    uint8_t kinds[256];
    uint32_t types[256], n = 0;
    for (const lsc_param *p = d->params; p != NULL && n < 256; p = p->next) {
        if (p->is_const && d->kind == LSC_D_RULE) continue;
        types[n] = NONE;
        kinds[n++] = p->type == LSC_TYPE_U64 ? LSF_K_U64 : p->type == LSC_TYPE_I64 ? LSF_K_I64
                   : p->type == LSC_TYPE_BOOL ? LSF_K_BOOL : LSF_K_SPAN;
    }
    return frame_of(l, kinds, types, n);
}

/* The function of rule `d` with these constants, for this result. */
static uint32_t request_rule(lw *l, const lsc_decl *d, const uint64_t *consts, uint8_t result, uint32_t result_type,
                             uint8_t result_kind) {
    uint32_t n = param_count(d);
    for (uint32_t k = 0; k < l->func_count; k++) {
        const function *g = l->funcs[k];
        if (g->kind != LSF_FN_RULE || g->decl != d || g->result != result || g->result_type != result_type) continue;
        bool same = true;
        uint32_t i = 0;
        for (const lsc_param *p = d->params; p != NULL && same; p = p->next, i++) {
            same = !p->is_const || g->consts[i] == consts[i];
        }
        if (same) return k;
    }
    uint32_t k = new_function(l);
    if (k == NONE) return NONE;
    uint64_t *copy = allocate(l, (n == 0 ? 1 : n) * sizeof *copy);
    if (copy == NULL) return NONE;
    for (uint32_t i = 0; i < n; i++) copy[i] = consts[i];
    *l->funcs[k] = (function){ .kind = LSF_FN_RULE, .decl = d, .consts = copy, .result = result,
                              .result_type = result_type, .result_kind = result_kind, .frame = runtime_frame(l, d), .vars = NONE };
    return k;
}

/* --- Constants, with the constant arguments of this copy ------------------------- */

static bool fixed(fx *f, const lsc_expr *e, uint64_t *v);

static uint32_t param_number(const lsc_decl *d, const lsc_param *p) {
    uint32_t i = 0;
    for (const lsc_param *q = d->params; q != NULL; q = q->next, i++) {
        if (q == p) return i;
    }
    return NONE;
}

static bool not_constant(fx *f, const lsc_expr *e) {
    return fail(f->l, e->pos, 1, "lsc can't work out this constant: it needs a value only known at run time");
}

static bool fixed(fx *f, const lsc_expr *e, uint64_t *v) {
    if (e->is_const) {
        *v = e->folded;
        return true;
    }
    bool is_signed = e->type != NULL && e->type->kind == LSC_TY_INT && e->type->is_signed;
    uint64_t a, b;
    switch ((lsc_expr_kind)e->kind) {
    case LSC_E_NAME:
        if (e->param != NULL) {
            uint32_t i = param_number(f->decl, e->param);
            if (i == NONE || !e->param->is_const || f->consts == NULL) return not_constant(f, e);
            *v = f->consts[i];
            return true;
        }
        if (e->decl != NULL && e->decl->kind == LSC_D_CONST) return fixed(f, e->decl->expr, v);
        return not_constant(f, e);
    case LSC_E_UNARY:
        if (!fixed(f, e->a, &a)) return false;
        if (e->op == LSC_OP_NOT) {
            *v = a == 0;
            return true;
        }
        if (is_signed ? a == (uint64_t)INT64_MIN : a != 0) return fail(f->l, e->pos, 1, "constant arithmetic outside its type");
        *v = (uint64_t)0 - a;
        return true;
    case LSC_E_IF:
        if (!fixed(f, e->a, &a)) return false;
        return fixed(f, a != 0 ? e->b : e->c, v);
    case LSC_E_BINARY: {
        if (!fixed(f, e->a, &a) || !fixed(f, e->b, &b)) return false;
        bool sa = e->a->type != NULL && e->a->type->kind == LSC_TY_INT && e->a->type->is_signed;
        int64_t x = (int64_t)a, y = (int64_t)b, z;
        uint64_t w;
        bool bad = false;
        switch ((lsc_op)e->op) {
        case LSC_OP_OR:  *v = a || b; return true;
        case LSC_OP_AND: *v = a && b; return true;
        case LSC_OP_EQ:  *v = a == b; return true;
        case LSC_OP_NE:  *v = a != b; return true;
        case LSC_OP_LT:  *v = sa ? x < y : a < b; return true;
        case LSC_OP_LE:  *v = sa ? x <= y : a <= b; return true;
        case LSC_OP_GT:  *v = sa ? x > y : a > b; return true;
        case LSC_OP_GE:  *v = sa ? x >= y : a >= b; return true;
        case LSC_OP_ADD: bad = sa ? __builtin_add_overflow(x, y, &z) : __builtin_add_overflow(a, b, &w); break;
        case LSC_OP_SUB: bad = sa ? __builtin_sub_overflow(x, y, &z) : __builtin_sub_overflow(a, b, &w); break;
        case LSC_OP_MUL: bad = sa ? __builtin_mul_overflow(x, y, &z) : __builtin_mul_overflow(a, b, &w); break;
        case LSC_OP_DIV:
            bad = b == 0 || (sa && x == INT64_MIN && y == -1);
            if (!bad) { z = sa ? x / y : 0; w = sa ? 0 : a / b; }
            break;
        case LSC_OP_MOD:
            bad = b == 0;
            if (!bad) { z = sa ? (y == -1 ? 0 : x % y) : 0; w = sa ? 0 : a % b; }
            break;
        case LSC_OP_AND_BITS: *v = a & b; return true;
        case LSC_OP_SHL:
            if (b >= 64 || ((a << b) >> b) != a) bad = true; else w = a << b;
            sa = false;
            break;
        case LSC_OP_SHR:
            if (b >= 64) bad = true; else w = a >> b;
            sa = false;
            break;
        default:
            return not_constant(f, e);
        }
        if (bad) return fail(f->l, e->pos, 1, "constant arithmetic outside its type");
        *v = sa ? (uint64_t)z : w;
        return true;
    }
    default:
        return not_constant(f, e);
    }
}

/* A bound that must fit a count operand: below 2^32-1, which is "none". */
static bool count_operand(fx *f, const lsc_expr *e, uint64_t *v) {
    if (!fixed(f, e, v)) return false;
    if (*v >= LSF_NONE32) {
        return fail(f->l, e->pos, 1, "a count bound past 2^32-2: the compiled format holds counts in 32 bits");
    }
    return true;
}

/* --- Expressions --------------------------------------------------------------------- */

static void expr(fx *f, const lsc_expr *e);
static void term(fx *f, const lsc_term *t, uint8_t dk, uint32_t field);

static uint8_t value_type(const lsc_type *t) {
    if (t == NULL) return LSF_V_U64;
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_INT:  return t->is_signed ? LSF_V_I64 : LSF_V_U64;
    case LSC_TY_BOOL: return LSF_V_BOOL;
    case LSC_TY_SPAN: return LSF_V_SPAN;
    default:          return LSF_V_U64;
    }
}

/* The as functions take what they use from around them as arguments. */
static uint32_t capture_of(fx *f, const lsc_expr *e, bool (*same)(const lsc_expr *, const lsc_expr *)) {
    for (uint32_t i = 0; i < f->capture_count; i++) {
        if (same(f->captures[i].expr, e)) return i;
    }
    if (f->capture_count == f->capture_room) {
        uint32_t room = f->capture_room == 0 ? 8 : f->capture_room * 2;
        capture *c = allocate(f->l, room * sizeof *c);
        if (c == NULL) return 0;
        for (uint32_t i = 0; i < f->capture_count; i++) c[i] = f->captures[i];
        f->captures = c;
        f->capture_room = room;
    }
    f->captures[f->capture_count] = (capture){ e };
    return f->capture_count++;
}

static bool same_member(const lsc_expr *a, const lsc_expr *b) {
    return a->kind == LSC_E_NAME && b->kind == LSC_E_NAME && a->member != NULL && a->member == b->member;
}

static bool same_param(const lsc_expr *a, const lsc_expr *b) {
    return a->kind == LSC_E_NAME && b->kind == LSC_E_NAME && a->param != NULL && a->param == b->param;
}

static bool same_kind(const lsc_expr *a, const lsc_expr *b) {
    return a->kind == b->kind && a->kind != LSC_E_NAME;
}

static void param(fx *f, uint32_t i) {
    op(f, LSF_OP_PARAM);
    o8(f, i);
}

static bool member_in(const lsc_type *t, const lsc_member *m) {
    return t != NULL && t->kind == LSC_TY_RECORD && member_number(t, m) != NONE;
}

static void name(fx *f, const lsc_expr *e) {
    lw *l = f->l;
    if (e->member != NULL) {
        for (const scope *s = f->scopes; s != NULL; s = s->up) {
            if (s->kind == S_BOUNDARY) {
                param(f, capture_of(f, e, same_member));
                return;
            }
            if (s->kind == S_FOLD || !member_in(s->type, e->member)) continue;
            if (s->kind == S_RECORD) {
                op(f, LSF_OP_GET);
                o8(f, f->levels - 1 - s->level);
            } else {
                op(f, LSF_OP_IT);
                op(f, LSF_OP_FIELD);
            }
            o16(f, member_field(l, s->type, e->member));
            return;
        }
        fail(l, e->pos, e->name.length, "lsc: a field with no record around it");
        return;
    }
    if (e->param != NULL) {
        if (f->parent != NULL && !(e->param->is_const && f->decl->kind == LSC_D_RULE)) {
            param(f, capture_of(f, e, same_param));
            return;
        }
        uint32_t i = param_number(f->decl, e->param);
        if (i == NONE) {
            fail(l, e->pos, e->name.length, "lsc: a parameter of another declaration");
            return;
        }
        if (e->param->is_const && f->decl->kind == LSC_D_RULE) {
            constant(f, value_type(e->type), f->consts[i]);
            return;
        }
        uint32_t k = 0;
        for (const lsc_param *p = f->decl->params; p != e->param; p = p->next) {
            k += !(p->is_const && f->decl->kind == LSC_D_RULE);
        }
        param(f, k);
        return;
    }
    if (e->decl != NULL && e->decl->kind == LSC_D_CONST) {
        expr(f, e->decl->expr);
        return;
    }
    for (const binding *b = f->bindings; b != NULL; b = b->up) {
        if (same_name(b->name, e->name)) {
            op(f, b->is_var ? LSF_OP_VGET : LSF_OP_UREF);
            o8(f, b->slot);
            return;
        }
    }
    fail(l, e->pos, e->name.length, "lsc: a name lsc_check didn't resolve");
}

/* it, acc and index: of the innermost where or fold, which may be outside an as. */
static void query_name(fx *f, const lsc_expr *e) {
    for (const scope *s = f->scopes; s != NULL; s = s->up) {
        if (s->kind == S_BOUNDARY) {
            param(f, capture_of(f, e, same_kind));
            return;
        }
        if (s->kind == S_ELEMENT || s->kind == S_FOLD) {
            op(f, e->kind == LSC_E_IT ? LSF_OP_IT : e->kind == LSC_E_ACC ? LSF_OP_ACC : LSF_OP_INDEX);
            return;
        }
    }
    fail(f->l, e->pos, 2, "lsc: it, acc or index outside a where or fold");
}

static void matched(fx *f, const lsc_expr *e) {
    for (const scope *s = f->scopes; s != NULL; s = s->up) {
        if (s->kind == S_BOUNDARY) {
            param(f, capture_of(f, e, same_kind));
            return;
        }
        if (s->kind == S_RECORD) {
            if (s->mark == NONE) {
                fail(f->l, e->pos, 7, "lsc: matched in a record that made no mark");
                return;
            }
            op(f, LSF_OP_MATCHED);
            o8(f, f->marks - 1 - s->mark);
            return;
        }
    }
    fail(f->l, e->pos, 7, "lsc: matched outside a record");
}

static bool is_text_constant(const lsc_expr *e) {
    return e->kind == LSC_E_STRING ||
           (e->kind == LSC_E_NAME && e->decl != NULL && e->decl->kind == LSC_D_CONST && e->decl->expr->kind == LSC_E_STRING);
}

static const lsc_expr *text_constant(const lsc_expr *e) {
    return e->kind == LSC_E_STRING ? e : e->decl->expr;
}

/* if a then b else c, in an expression. */
static void choose(fx *f, const lsc_expr *a, const lsc_expr *b, const lsc_expr *c, bool b_true, bool c_false) {
    expr(f, a);
    op(f, LSF_OP_IF);
    uint32_t s1 = slot(f), s2 = slot(f);
    uint32_t start = body_start(f);
    if (b_true) constant(f, LSF_V_BOOL, 1); else expr(f, b);
    body_end(f, s1, start);
    start = body_start(f);
    if (c_false) constant(f, LSF_V_BOOL, 0); else expr(f, c);
    body_end(f, s2, start);
}

static void binary(fx *f, const lsc_expr *e) {
    switch ((lsc_op)e->op) {
    case LSC_OP_OR:  choose(f, e->a, NULL, e->b, true, false); return;
    case LSC_OP_AND: choose(f, e->a, e->b, NULL, false, true); return;
    case LSC_OP_EQ:
    case LSC_OP_NE:
    case LSC_OP_IEQ: {
        bool spans = e->a->type != NULL && e->a->type->kind == LSC_TY_SPAN;
        bool icase = e->op == LSC_OP_IEQ;
        if (spans && (is_text_constant(e->a) || is_text_constant(e->b))) {
            const lsc_expr *k = is_text_constant(e->b) ? e->b : e->a;
            expr(f, k == e->b ? e->a : e->b);
            const lsc_expr *s = text_constant(k);
            op(f, LSF_OP_EQ_LIT);
            o16(f, lit_index(f->l, s->bytes.data, s->bytes.length, icase));
            if (e->op == LSC_OP_NE) op(f, LSF_OP_NOT);
            return;
        }
        expr(f, e->a);
        expr(f, e->b);
        op(f, e->op == LSC_OP_NE ? LSF_OP_NE : LSF_OP_EQ);
        o8(f, icase ? LSF_V_SPAN_ICASE : value_type(e->a->type));
        return;
    }
    default:
        break;
    }
    static const uint8_t ops[] = {
        [LSC_OP_LT] = LSF_OP_LT, [LSC_OP_LE] = LSF_OP_LE, [LSC_OP_GT] = LSF_OP_GT, [LSC_OP_GE] = LSF_OP_GE,
        [LSC_OP_ADD] = LSF_OP_ADD, [LSC_OP_SUB] = LSF_OP_SUB, [LSC_OP_MUL] = LSF_OP_MUL, [LSC_OP_DIV] = LSF_OP_DIV,
        [LSC_OP_MOD] = LSF_OP_MOD, [LSC_OP_AND_BITS] = LSF_OP_AND, [LSC_OP_SHL] = LSF_OP_SHL, [LSC_OP_SHR] = LSF_OP_SHR,
    };
    if (e->op >= sizeof ops || ops[e->op] == 0) {
        fail(f->l, e->pos, 1, "lsc: an operator lsc_check should have folded");
        return;
    }
    expr(f, e->a);
    expr(f, e->b);
    op(f, ops[e->op]);
    o8(f, value_type(e->a->type));
}

static const lsc_byteset *class_arg(const lsc_expr *e) {
    return e->kind == LSC_E_CLASS ? &e->class : &e->decl->set;
}

static bool is_name(lsc_bytes name, const char *text) {
    uint32_t i = 0;
    for (; i < name.length && text[i] != '\0'; i++) {
        if (name.data[i] != (uint8_t)text[i]) return false;
    }
    return i == name.length && text[i] == '\0';
}

static void push_scope(fx *f, scope *s) {
    s->up = f->scopes;
    f->scopes = s;
}

static void query(fx *f, const lsc_expr_list *arg, uint8_t kind) {
    expr(f, arg->expr);
    op(f, LSF_OP_QUERY);
    o8(f, kind);
    uint32_t s = slot(f), start = body_start(f);
    scope element = { .kind = S_ELEMENT, .type = arg->expr->type->element, .level = NONE, .mark = NONE };
    push_scope(f, &element);
    if (arg->where != NULL) expr(f, arg->where); else constant(f, LSF_V_BOOL, 1);
    f->scopes = element.up;
    body_end(f, s, start);
}

static void builtin(fx *f, const lsc_expr *e) {
    lw *l = f->l;
    const lsc_expr_list *args[8] = { 0 };
    uint32_t n = 0;
    for (const lsc_expr_list *a = e->args; a != NULL && n < 8; a = a->next) args[n++] = a;
    lsc_bytes name = e->name;
    if (is_name(name, "count")) {
        if (args[0]->where == NULL) {
            expr(f, args[0]->expr);
            op(f, LSF_OP_COUNT);
        } else {
            query(f, args[0], LSF_Q_COUNT);
        }
    } else if (is_name(name, "any")) {
        query(f, args[0], LSF_Q_ANY);
    } else if (is_name(name, "all")) {
        query(f, args[0], LSF_Q_ALL);
    } else if (is_name(name, "find")) {
        query(f, args[0], LSF_Q_FIND);
    } else if (is_name(name, "length")) {
        expr(f, args[0]->expr);
        op(f, LSF_OP_LENGTH);
    } else if (is_name(name, "first") || is_name(name, "last")) {
        expr(f, args[0]->expr);
        op(f, is_name(name, "first") ? LSF_OP_FIRST : LSF_OP_LAST);
    } else if (is_name(name, "unique") || is_name(name, "iunique")) {
        expr(f, args[0]->expr);
        const lsc_expr *key = args[1]->expr;
        const lsc_type *element = args[0]->expr->type->element;
        uint32_t field = LSF_IT;
        if (key->kind != LSC_E_IT) {
            const lsc_member *m = NULL;
            for (const lsc_member *x = element->members; x != NULL; x = x->next) {
                if (same_name(x->name, key->name)) m = x;
            }
            field = m == NULL ? NONE : member_field(l, element, m);
        }
        op(f, LSF_OP_UNIQUE);
        o16(f, field);
        o8(f, is_name(name, "iunique"));
    } else if (is_name(name, "ltrim") || is_name(name, "rtrim")) {
        expr(f, args[0]->expr);
        op(f, is_name(name, "ltrim") ? LSF_OP_LTRIM : LSF_OP_RTRIM);
        o16(f, class_index(l, class_arg(args[1]->expr)));
    } else if (is_name(name, "fold")) {
        expr(f, args[0]->expr);
        expr(f, args[1]->expr);
        op(f, LSF_OP_FOLD);
        uint32_t s = slot(f), start = body_start(f);
        scope fold = { .kind = S_FOLD, .level = NONE, .mark = NONE };
        push_scope(f, &fold);
        expr(f, args[2]->expr);
        f->scopes = fold.up;
        body_end(f, s, start);
    } else if (is_name(name, "crc")) {
        uint64_t k[7];
        for (uint32_t i = 1; i < 7; i++) {
            if (!fixed(f, args[i]->expr, &k[i])) return;
        }
        expr(f, args[0]->expr);
        op(f, LSF_OP_CRC);
        o16(f, crc_index(l, k[1], k[2], k[3], k[4] != 0, k[5] != 0, k[6]));
    } else if (is_name(name, "has")) {
        expr(f, args[0]->expr);
        op(f, LSF_OP_HAS);
    } else if (is_name(name, "min") || is_name(name, "max")) {
        expr(f, args[0]->expr);
        expr(f, args[1]->expr);
        op(f, is_name(name, "min") ? LSF_OP_MIN : LSF_OP_MAX);
        o8(f, value_type(e->type));
    } else if (is_name(name, "signed") || is_name(name, "unsigned")) {
        expr(f, args[0]->expr);
        op(f, is_name(name, "signed") ? LSF_OP_SIGNED : LSF_OP_UNSIGNED);
    } else {
        fail(l, e->pos, e->name.length, "lsc: a built-in lsc doesn't know");
    }
}

static void lower_function(lw *l, uint32_t index, fx *context);

/* s as t: t is a function of its own, given s's bytes as its region and
 * what it uses from around it as arguments. */
static void as_expr(fx *f, const lsc_expr *e) {
    lw *l = f->l;
    expr(f, e->a);
    uint32_t k = new_function(l);
    if (k == NONE) return;
    const lsc_type *t = e->term->type;
    bool built = is_aggregate(t);
    function *g = l->funcs[k];
    *g = (function){ .kind = LSF_FN_AS, .term = e->term, .decl = f->decl, .consts = (uint64_t *)f->consts,
                     .frame = NONE, .result_type = NONE, .vars = NONE };
    if (built) {
        g->result = LSF_RESULT_CURRENT;
        g->result_type = type_find(l, t);
    } else if (t != NULL) {
        uint32_t type;
        g->result = LSF_RESULT_PUSH;
        g->result_kind = stack_kind(l, t, &type);
        g->result_type = type;
    }
    fx child = { .l = l, .parent = f };
    lower_function(l, k, &child);
    /* Its arguments, as they are here. */
    uint8_t kinds[256];
    uint32_t types[256];
    if (child.capture_count > 256) {
        fail(l, e->pos, 1, "an as that uses more than 256 values from around it");
        return;
    }
    for (uint32_t i = 0; i < child.capture_count; i++) {
        const lsc_expr *c = child.captures[i].expr;
        expr(f, c);
        kinds[i] = stack_kind(l, c->type, &types[i]);
    }
    l->funcs[k]->frame = frame_of(l, kinds, types, child.capture_count);
    /* A record, variant or optional is built in a frame AS opens, and AS
     * leaves a pointer to it: FUNC's result says which. */
    op(f, LSF_OP_AS);
    o16(f, k);
}

static void expr(fx *f, const lsc_expr *e) {
    if (f->l->failed) return;
    if (e->is_const && e->type != NULL && (e->type->kind == LSC_TY_INT || e->type->kind == LSC_TY_BOOL)) {
        constant(f, value_type(e->type), e->folded);
        return;
    }
    switch ((lsc_expr_kind)e->kind) {
    case LSC_E_INT:
    case LSC_E_BOOL:
        constant(f, value_type(e->type), e->value);
        return;
    case LSC_E_STRING:
        op(f, LSF_OP_LIT_SPAN);
        o16(f, lit_index(f->l, e->bytes.data, e->bytes.length, false));
        return;
    case LSC_E_NAME:
        name(f, e);
        return;
    case LSC_E_IT:
    case LSC_E_ACC:
    case LSC_E_INDEX:
        query_name(f, e);
        return;
    case LSC_E_MATCHED:
        matched(f, e);
        return;
    case LSC_E_LEFT:
        op(f, LSF_OP_LEFT);
        return;
    case LSC_E_MORE:
        op(f, LSF_OP_MORE);
        return;
    case LSC_E_CLASS:
        fail(f->l, e->pos, 1, "lsc: a class as a value");
        return;
    case LSC_E_UNARY:
        expr(f, e->a);
        if (e->op == LSC_OP_NOT) {
            op(f, LSF_OP_NOT);
        } else {
            op(f, LSF_OP_NEG);
            o8(f, value_type(e->type));
        }
        return;
    case LSC_E_BINARY:
        binary(f, e);
        return;
    case LSC_E_IF:
        choose(f, e->a, e->b, e->c, false, false);
        return;
    case LSC_E_CALL:
        builtin(f, e);
        return;
    case LSC_E_FIELD: {
        expr(f, e->a);
        const lsc_type *t = e->a->type;
        if (t->kind == LSC_TY_OPTIONAL) {
            op(f, LSF_OP_VALUE_OF);
            t = t->element;
        }
        if (t->kind == LSC_TY_RECORD) {
            op(f, LSF_OP_FIELD);
            o16(f, member_field(f->l, t, e->member));
        } else {
            op(f, LSF_OP_ARM);
            o16(f, member_number(t, e->member));
        }
        return;
    }
    case LSC_E_SUBSCRIPT:
        expr(f, e->a);
        expr(f, e->b);
        op(f, e->a->type->kind == LSC_TY_SPAN ? LSF_OP_BYTE_AT : LSF_OP_AT);
        return;
    case LSC_E_AS:
        as_expr(f, e);
        return;
    case LSC_E_IS: {
        expr(f, e->a);
        const lsc_member *m = NULL;
        for (const lsc_member *x = e->a->type->members; x != NULL; x = x->next) {
            if (same_name(x->name, e->name)) m = x;
        }
        if (m == NULL) {
            op(f, LSF_OP_DROP);
            constant(f, LSF_V_BOOL, 0);
            return;
        }
        op(f, LSF_OP_IS);
        o16(f, member_number(e->a->type, m));
        return;
    }
    case LSC_E_IN:
        expr(f, e->a);
        op(f, LSF_OP_IN_CLASS);
        o16(f, class_index(f->l, class_arg(e->b)));
        return;
    }
    fail(f->l, e->pos, 1, "lsc: an expression lsc doesn't know");
}

/* A check or let's code, which an error from it names. */
static uint32_t check_open(fx *f) {
    flush_literal(f);
    return here(f);
}

static uint32_t check_close(fx *f, uint8_t kind, uint32_t id, lsc_bytes name, lsc_pos pos, uint32_t from) {
    lw *l = f->l;
    if (l->check_count == l->check_room) {
        uint32_t room = l->check_room == 0 ? 64 : l->check_room * 2;
        check_range *c = allocate(l, room * sizeof *c);
        if (c == NULL) return 0;
        for (uint32_t i = 0; i < l->check_count; i++) c[i] = l->checks[i];
        l->checks = c;
        l->check_room = room;
    }
    uint32_t line = 0;
    if (pos.file < l->source_count && l->sources[pos.file] != NULL) {
        const lsc_source *s = l->sources[pos.file];
        line = 1;
        for (uint32_t i = 0; i < pos.offset && i < s->length; i++) line += s->text[i] == '\n';
    }
    l->checks[l->check_count] = (check_range){ kind, id, name.length == 0 ? LSF_NONE32 : name_of(l, name), line,
                                               f->index, from, here(f) };
    if (l->check_count >= 0xffff) fail(l, pos, 1, "more than 65535 checks and lets");
    return l->check_count++;
}

static uint32_t check_id(lw *l, lsc_bytes name) {
    uint32_t i = 0;
    for (const lsc_name *n = l->program->checks; n != NULL; n = n->next, i++) {
        if (same_name(n->name, name)) return i;
    }
    return LSF_NONE16;
}

/* `check name: e;`, in a record or a protocol. */
static void check(fx *f, lsc_bytes name, const lsc_expr *e, lsc_pos pos) {
    uint32_t from = check_open(f);
    expr(f, e);
    /* The record's index is known only once it's made: CHECK's operand is
     * the one about to be made. */
    op(f, LSF_OP_CHECK);
    uint32_t at = here(f);
    o16(f, 0);
    uint32_t c = check_close(f, name.length > 0 ? LSF_C_CHECK : LSF_C_UNNAMED,
                             name.length > 0 ? check_id(f->l, name) : LSF_NONE16, name, pos, from);
    if (at + 2 <= f->code->size) {
        f->code->data[at] = (uint8_t)c;
        f->code->data[at + 1] = (uint8_t)(c >> 8);
    }
}

/* --- Terms ------------------------------------------------------------------------- */

/* Where a term's value goes (run.c's dest): nowhere, pushed, into a field of
 * the current record, or the current record itself. An optional held by a
 * record goes to its presence flag's field, its value to the next. */
enum { D_NONE, D_PUSH, D_FIELD, D_CURRENT };

/* Store a pushed value where `dk` says. */
static void store(fx *f, uint8_t dk, uint32_t field) {
    switch (dk) {
    case D_NONE:  op(f, LSF_OP_DROP); return;
    case D_FIELD: op(f, LSF_OP_SET); o16(f, field); return;
    default:      return;
    }
}

/* Open the level a record or variant of type `t` is built in, for its dest.
 * True when it opened one, which OUT closes. */
static bool open_value(fx *f, uint8_t dk, uint32_t field, const lsc_type *t) {
    if (dk == D_FIELD) {
        op(f, LSF_OP_INTO);
        o16(f, field);
        f->levels++;
        return true;
    }
    if (dk == D_NONE && t != NULL && t->kind == LSC_TY_RECORD) {
        op(f, LSF_OP_FRAME);
        o16(f, type_find(f->l, t));
        f->levels++;
        return true;
    }
    return false;
}

static void close_value(fx *f, bool opened) {
    if (opened) {
        op(f, LSF_OP_OUT);
        f->levels--;
    }
}

/* The presence flag an optional of type `t` is built at, for its dest:
 * a record's optional member, or a standalone optional, the current record
 * or one held whole, which this opens. */
static uint32_t open_optional(fx *f, uint8_t dk, uint32_t field, const lsc_type *t, bool *opened) {
    *opened = false;
    lw *l = f->l;
    uint32_t k = type_find(l, t);
    if (dk == D_FIELD && is_presence(l, field)) return field;
    if (dk == D_FIELD) {
        op(f, LSF_OP_INTO);
        o16(f, field);
        f->levels++;
        *opened = true;
    }
    return k == NONE ? NONE : first_field(l, k);
}

/* The bytes `t` consumes, if it's one byte of a class, or a run of them,
 * and the scan's operands. */
typedef struct {
    lsc_byteset     class, more;
    uint64_t        min, max;      /* max: NONE for none */
    const lsc_expr *count;         /* a count read at run time */
} scan_form;

static bool is_class(const lsc_term *t, const lsc_byteset **set) {
    if (t->kind == LSC_T_CLASS) {
        *set = &t->class;
        return true;
    }
    if (t->kind == LSC_T_REF && t->decl != NULL && t->decl->kind == LSC_D_CLASS) {
        *set = &t->decl->set;
        return true;
    }
    return false;
}

static lsc_byteset more_of(const lsc_tokens *first, const lsc_tokens *follow) {
    lsc_byteset m;
    for (int i = 0; i < 4; i++) m.bits[i] = first->bytes.bits[i] & ~follow->bytes.bits[i];
    return m;
}

/* A quantifier's bounds in this copy: constants, or a count read at run
 * time (*count). */
static bool quant_bounds(fx *f, const lsc_quant *q, bool sep, uint64_t *lo, uint64_t *hi, const lsc_expr **count) {
    *count = NULL;
    switch ((lsc_quant_kind)q->kind) {
    case LSC_Q_NONE:     *lo = 1; *hi = sep ? NONE : 1; return true;
    case LSC_Q_OPTIONAL: *lo = 0; *hi = 1; return true;
    case LSC_Q_STAR:     *lo = 0; *hi = NONE; return true;
    case LSC_Q_PLUS:     *lo = 1; *hi = NONE; return true;
    case LSC_Q_RANGE:
        if (!count_operand(f, q->min, lo)) return false;
        *hi = NONE;
        return q->max == NULL || count_operand(f, q->max, hi);
    case LSC_Q_EXACT:
        /* a constant, or a count read at run time: the same but for when
         * it's known */
        if (q->min->is_const || q->min->is_fixed) {
            if (!count_operand(f, q->min, lo)) return false;
            *hi = *lo;
            return true;
        }
        *count = q->min;
        *lo = *hi = 0;
        return true;
    }
    return fail(f->l, nowhere, 0, "lsc: a quantifier lsc doesn't know");
}

static bool scan_of(fx *f, const lsc_term *t, scan_form *s) {
    const lsc_byteset *set;
    if (is_class(t, &set)) {
        *s = (scan_form){ .class = *set, .min = 1, .max = 1 };
        return true;
    }
    if (t->kind == LSC_T_REPEAT && is_class(t->body, &set)) {
        *s = (scan_form){ .class = *set };
        s->more = more_of(&t->body->first, &t->follow);
        return quant_bounds(f, &t->quant, false, &s->min, &s->max, &s->count);
    }
    return false;
}

static void scan_operands(fx *f, const scan_form *s) {
    o16(f, class_index(f->l, &s->class));
    o16(f, class_index(f->l, &s->more));
    o32(f, s->count != NULL ? LSF_COUNT_POP : s->min);
    o32(f, s->count != NULL ? LSF_COUNT_POP : s->max);
}

static void emit_scan(fx *f, const scan_form *s, uint8_t dk, uint32_t field, bool text) {
    if (s->count != NULL) expr(f, s->count);
    if (text && dk == D_FIELD) {
        op(f, LSF_OP_SCAN_SET);
        scan_operands(f, s);
        o16(f, field);
        return;
    }
    if (text && dk != D_NONE) op(f, LSF_OP_MARK);
    op(f, LSF_OP_SCAN);
    scan_operands(f, s);
    if (text && dk != D_NONE) {
        op(f, LSF_OP_SPAN);
        store(f, dk, field);
    }
}

/* What a repetition, sep or if builds (run.c's building). */
typedef enum { B_NOTHING, B_LIST, B_OPTIONAL, B_PRESENCE } building_kind;

typedef struct {
    uint8_t  kind;
    uint32_t list;      /* LIST: its TYPE */
    uint32_t presence;  /* OPTIONAL: the presence flag's field */
    bool     opened;
} building;

static void start_building(fx *f, const lsc_term *t, uint8_t dk, uint32_t field, building *b) {
    *b = (building){ .kind = B_NOTHING, .presence = NONE };
    if (dk == D_NONE || t->type == NULL) return;
    if (t->value_kind == LSC_KIND_PRESENCE) {
        b->kind = B_PRESENCE;
        constant(f, LSF_V_BOOL, 0);
        return;
    }
    if (t->value_kind != LSC_KIND_VALUE) return;
    if (t->type->kind == LSC_TY_OPTIONAL) {
        b->kind = B_OPTIONAL;
        b->presence = open_optional(f, dk, field, t->type, &b->opened);
        return;
    }
    b->kind = B_LIST;
    b->list = type_find(f->l, t->type);
    op(f, LSF_OP_LIST);
    o16(f, b->list);
}

/* One element, where it goes. */
static void element(fx *f, const lsc_term *body, building *b) {
    switch ((building_kind)b->kind) {
    case B_LIST:
        op(f, LSF_OP_ELEM);
        f->levels++;
        term(f, body, D_FIELD, first_field(f->l, b->list));
        op(f, LSF_OP_ELEM_END);
        f->levels--;
        return;
    case B_OPTIONAL:
        term(f, body, D_FIELD, b->presence + 1);
        op(f, LSF_OP_PRESENT);
        o16(f, b->presence);
        return;
    case B_PRESENCE:
        term(f, body, D_NONE, NONE);
        op(f, LSF_OP_DROP);
        constant(f, LSF_V_BOOL, 1);
        return;
    default:
        term(f, body, D_NONE, NONE);
        return;
    }
}

static void finish_building(fx *f, uint8_t dk, uint32_t field, building *b) {
    switch ((building_kind)b->kind) {
    case B_LIST:
        op(f, LSF_OP_LIST_END);
        store(f, dk, field);
        return;
    case B_PRESENCE:
        store(f, dk, field);
        return;
    case B_OPTIONAL:
        close_value(f, b->opened);
        return;
    default:
        return;
    }
}

static bool no_end_token(fx *f, const lsc_term *t, const lsc_tokens *first) {
    if (first->end) return fail(f->l, t->pos, 1, "lsc: a repetition whose element can start at the region's end");
    return true;
}

/* REP: the body runs while the next byte is in `go`. */
static uint32_t rep_open(fx *f, const lsc_byteset *go, const lsc_byteset *more, uint64_t min, uint64_t max, bool pop) {
    op(f, LSF_OP_REP);
    o16(f, class_index(f->l, go));
    o16(f, class_index(f->l, more));
    o32(f, pop ? LSF_COUNT_POP : min);
    o32(f, pop ? LSF_COUNT_POP : max);
    return slot(f);
}

static void repeat(fx *f, const lsc_term *t, uint8_t dk, uint32_t field) {
    scan_form s;
    if (dk == D_NONE || t->value_kind == LSC_KIND_TEXT) {
        if (scan_of(f, t, &s)) {
            emit_scan(f, &s, D_NONE, NONE, false);
            return;
        }
        if (f->l->failed) return;
    }
    uint64_t lo, hi;
    const lsc_expr *count;
    if (!quant_bounds(f, &t->quant, false, &lo, &hi, &count) || !no_end_token(f, t, &t->body->first)) return;
    building b;
    start_building(f, t, dk, field, &b);
    if (count != NULL) expr(f, count);
    lsc_byteset more = more_of(&t->body->first, &t->follow);
    uint32_t sl = rep_open(f, &t->body->first.bytes, &more, lo, hi, count != NULL);
    uint32_t start = body_start(f);
    element(f, t->body, &b);
    body_end(f, sl, start);
    finish_building(f, dk, field, &b);
}

/* sep(t, s): the first element, then REP of the separator and an element,
 * its counts one less; with none allowed first, inside a REP of at most
 * one. */
static void sep_list(fx *f, const lsc_term *t, uint8_t dk, uint32_t field) {
    uint64_t lo, hi;
    const lsc_expr *count;
    if (!quant_bounds(f, &t->quant, true, &lo, &hi, &count) || !no_end_token(f, t, &t->body->first)) return;
    lsc_tokens again = t->sep->first;
    if (t->sep->nullable) {
        for (int i = 0; i < 4; i++) again.bytes.bits[i] |= t->body->first.bytes.bits[i];
        again.end = again.end || t->body->first.end;
    }
    if (!no_end_token(f, t, &again)) return;
    lsc_byteset more_first = more_of(&t->body->first, &t->follow), more_again = more_of(&again, &t->follow);
    lsc_byteset none = { 0 };
    building b;
    start_building(f, t, dk, field, &b);
    uint32_t s1, s2, start, start2;
    if (count != NULL) {
        /* n == 0: at its most before the first; else the first, and n - 1 more. */
        expr(f, count);
        constant(f, LSF_V_U64, 0);
        op(f, LSF_OP_EQ);
        o8(f, LSF_V_U64);
        op(f, LSF_OP_IF);
        s1 = slot(f);
        s2 = slot(f);
        start = body_start(f);
        op(f, LSF_OP_SCAN);
        o16(f, class_index(f->l, &t->body->first.bytes));
        o16(f, class_index(f->l, &more_first));
        o32(f, 0);
        o32(f, 0);
        body_end(f, s1, start);
        start = body_start(f);
        element(f, t->body, &b);
        expr(f, count);
        constant(f, LSF_V_U64, 1);
        op(f, LSF_OP_SUB);
        o8(f, LSF_V_U64);
        uint32_t sl = rep_open(f, &again.bytes, &more_again, 0, 0, true);
        start2 = body_start(f);
        term(f, t->sep, D_NONE, NONE);
        element(f, t->body, &b);
        body_end(f, sl, start2);
        body_end(f, s2, start);
    } else if (hi == 0) {
        op(f, LSF_OP_SCAN);
        o16(f, class_index(f->l, &t->body->first.bytes));
        o16(f, class_index(f->l, &more_first));
        o32(f, 0);
        o32(f, 0);
    } else {
        uint32_t outer = NONE, outer_start = 0;
        if (lo == 0) {
            outer = rep_open(f, &t->body->first.bytes, &none, 0, 1, false);
            outer_start = body_start(f);
            lo = 1;
        }
        element(f, t->body, &b);
        uint32_t sl = rep_open(f, &again.bytes, &more_again, lo - 1, hi == NONE ? NONE : hi - 1, false);
        start2 = body_start(f);
        term(f, t->sep, D_NONE, NONE);
        element(f, t->body, &b);
        body_end(f, sl, start2);
        if (outer != NONE) body_end(f, outer, outer_start);
    }
    finish_building(f, dk, field, &b);
}

/* --- Decisions --- */

typedef void (*branch_fn)(fx *f, const lsc_term *t, uint32_t i, uint8_t dk, uint32_t field);

static void dispatch(fx *f, const lsc_term *t, uint32_t node, branch_fn branch, uint8_t dk, uint32_t field) {
    lw *l = f->l;
    if (t->dispatch == NULL || node >= t->dispatch->count) {
        fail(l, t->pos, 1, "lsc: a decision with no dispatch");
        return;
    }
    const lsc_dispatch_node *nd = &t->dispatch->nodes[node];
    uint32_t targets[257], n = 0;
    uint8_t map[257];
    for (uint32_t tok = 0; tok <= LSC_TOKEN_END; tok++) {
        uint32_t v = nd->next[tok];
        if (v == LSC_DISPATCH_NONE) {
            map[tok] = 0xff;
            continue;
        }
        uint32_t k = 0;
        while (k < n && targets[k] != v) k++;
        if (k == n) targets[n++] = v;
        map[tok] = (uint8_t)k;
    }
    if (n >= 0xff) {
        fail(l, t->pos, 1, "a decision of more than 254 ways at one byte");
        return;
    }
    if (nd->depth > 0xffff) {
        fail(l, t->pos, 1, "a decision past 65535 bytes of literal");
        return;
    }
    op(f, LSF_OP_ALT);
    o16(f, table_index(l, map));
    o8(f, n);
    o8(f, map[LSC_TOKEN_END]);
    o16(f, nd->depth);
    uint32_t slots[256];
    for (uint32_t k = 0; k < n; k++) slots[k] = slot(f);
    for (uint32_t k = 0; k < n; k++) {
        uint32_t start = body_start(f);
        if (targets[k] & LSC_DISPATCH_NODE) {
            dispatch(f, t, targets[k] & ~LSC_DISPATCH_NODE, branch, dk, field);
        } else {
            branch(f, t, targets[k], dk, field);
        }
        body_end(f, slots[k], start);
    }
}

static const lsc_term *nth_term(const lsc_term *t, uint32_t i) {
    while (t != NULL && i-- > 0) t = t->next;
    return t;
}

static const lsc_arm *nth_arm(const lsc_arm *a, uint32_t i) {
    while (a != NULL && i-- > 0) a = a->next;
    return a;
}

static void alternative(fx *f, const lsc_term *t, uint32_t i, uint8_t dk, uint32_t field) {
    term(f, nth_term(t->terms, i), t->value_kind == LSC_KIND_VALUE ? dk : D_NONE, field);
}

/* An arm: its tag, then its value in it, when the variant is built. */
static void arm(fx *f, const lsc_term *t, uint32_t i, uint8_t dk, uint32_t field) {
    (void)field;
    const lsc_arm *a = nth_arm(t->arms, i);
    if (dk == D_NONE) {
        term(f, a->term, D_NONE, NONE);
        return;
    }
    lw *l = f->l;
    uint32_t k = type_find(l, t->type);
    op(f, LSF_OP_TAG);
    o16(f, first_field(l, k));
    o16(f, i);
    const lsc_member *m = nth_member(t->type, i);
    if (m != NULL && m->type != NULL) {
        term(f, a->term, D_FIELD, member_field(l, t->type, m));
    } else {
        term(f, a->term, D_NONE, NONE);
    }
}

static void choice(fx *f, const lsc_term *t, uint8_t dk, uint32_t field) {
    bool opened = dk != D_NONE && open_value(f, dk, field, t->type);
    dispatch(f, t, 0, arm, dk == D_NONE ? D_NONE : D_CURRENT, NONE);
    close_value(f, opened);
}

/* match: SWITCH over integer keys, each arm once per key in key order; a
 * span's keys one EQ_LIT at a time. With no _ arm and no key, MISMATCH:
 * a SWITCH with no keys and no default. */
static void no_arm(fx *f) {
    constant(f, LSF_V_U64, 0);
    op(f, LSF_OP_SWITCH);
    o32(f, f->l->key_count);
    put64(f->l, &f->l->keys, 0);
    f->l->key_count++;
    o16(f, 0);
    o8(f, 0);
    uint32_t s = slot(f), start = body_start(f);
    body_end(f, s, start);
}

static void match(fx *f, const lsc_term *t, uint8_t dk, uint32_t field) {
    lw *l = f->l;
    bool opened = dk != D_NONE && open_value(f, dk, field, t->type);
    uint8_t inner = dk == D_NONE ? D_NONE : D_CURRENT;
    const lsc_type *subject = t->expr->type;
    uint32_t other = NONE, i = 0, n = 0;
    for (const lsc_arm *a = t->arms; a != NULL; a = a->next, i++) {
        if (a->keys == NULL) other = i;
        for (const lsc_expr_list *k = a->keys; k != NULL; k = k->next) n++;
    }
    if (subject->kind == LSC_TY_SPAN) {
        uint32_t depth = 0;
        uint32_t slots[512];
        i = 0;
        for (const lsc_arm *a = t->arms; a != NULL; a = a->next, i++) {
            for (const lsc_expr_list *k = a->keys; k != NULL; k = k->next) {
                if (depth >= 256) {
                    fail(l, t->pos, 1, "a match of more than 256 span keys");
                    return;
                }
                expr(f, t->expr);
                const lsc_expr *s = text_constant(k->expr);
                op(f, LSF_OP_EQ_LIT);
                o16(f, lit_index(l, s->bytes.data, s->bytes.length, false));
                op(f, LSF_OP_IF);
                uint32_t s1 = slot(f);
                slots[2 * depth + 1] = slot(f);
                uint32_t start = body_start(f);
                arm(f, t, i, inner, NONE);
                body_end(f, s1, start);
                slots[2 * depth] = body_start(f);
                depth++;
            }
        }
        if (other != NONE) arm(f, t, other, inner, NONE); else no_arm(f);
        while (depth-- > 0) body_end(f, slots[2 * depth + 1], slots[2 * depth]);
        close_value(f, opened);
        return;
    }
    /* Keys sorted as u64, each with its arm. */
    uint64_t *keys = allocate(l, (n == 0 ? 1 : n) * sizeof *keys);
    uint32_t *arms = allocate(l, (n == 0 ? 1 : n) * sizeof *arms);
    if (keys == NULL || arms == NULL) return;
    uint32_t m = 0;
    i = 0;
    for (const lsc_arm *a = t->arms; a != NULL; a = a->next, i++) {
        for (const lsc_expr_list *k = a->keys; k != NULL; k = k->next) {
            uint64_t v = k->expr->folded;
            uint32_t at = m++;
            while (at > 0 && keys[at - 1] > v) {
                keys[at] = keys[at - 1];
                arms[at] = arms[at - 1];
                at--;
            }
            keys[at] = v;
            arms[at] = i;
        }
    }
    expr(f, t->expr);
    op(f, LSF_OP_SWITCH);
    o32(f, l->key_count);
    put64(l, &l->keys, n);
    for (uint32_t k = 0; k < n; k++) put64(l, &l->keys, keys[k]);
    l->key_count += n + 1;
    o16(f, n);
    o8(f, other != NONE);
    uint32_t slots[65536 / 16];
    if (n + 1 > sizeof slots / sizeof slots[0]) {
        fail(l, t->pos, 1, "a match of more than 4095 keys");
        return;
    }
    for (uint32_t k = 0; k <= n; k++) slots[k] = slot(f);
    for (uint32_t k = 0; k <= n; k++) {
        uint32_t start = body_start(f);
        if (k < n) arm(f, t, arms[k], inner, NONE);
        else if (other != NONE) arm(f, t, other, inner, NONE);
        body_end(f, slots[k], start);
    }
    close_value(f, opened);
}

/* --- Records --- */

static bool expr_uses_matched(const lsc_expr *e);
static bool term_uses_matched(const lsc_term *t);

static bool list_uses_matched(const lsc_expr_list *a) {
    for (; a != NULL; a = a->next) {
        if (expr_uses_matched(a->expr) || (a->where != NULL && expr_uses_matched(a->where))) return true;
    }
    return false;
}

/* Whether `matched` in `e` is the record's around it. */
static bool expr_uses_matched(const lsc_expr *e) {
    if (e == NULL) return false;
    if (e->kind == LSC_E_MATCHED) return true;
    if (e->kind == LSC_E_AS && term_uses_matched(e->term)) return true;
    return expr_uses_matched(e->a) || expr_uses_matched(e->b) || expr_uses_matched(e->c) || list_uses_matched(e->args);
}

/* Whether `matched` in `t`, outside the records inside it, is the record's
 * around it. */
static bool term_uses_matched(const lsc_term *t) {
    if (t == NULL || t->kind == LSC_T_RECORD) return false;
    if (expr_uses_matched(t->expr) || expr_uses_matched(t->count) || expr_uses_matched(t->min) ||
        expr_uses_matched(t->max) || list_uses_matched(t->args) || list_uses_matched(t->delims) ||
        expr_uses_matched(t->quant.min) || expr_uses_matched(t->quant.max)) {
        return true;
    }
    for (const lsc_term *e = t->terms; e != NULL; e = e->next) {
        if (term_uses_matched(e)) return true;
    }
    for (const lsc_arm *a = t->arms; a != NULL; a = a->next) {
        if (term_uses_matched(a->term)) return true;
    }
    return term_uses_matched(t->body) || term_uses_matched(t->sep);
}

static bool record_uses_matched(const lsc_term *t) {
    for (const lsc_item *i = t->items; i != NULL; i = i->next) {
        if (expr_uses_matched(i->expr) || term_uses_matched(i->term)) return true;
    }
    return false;
}

static void record(fx *f, const lsc_term *t, uint8_t dk, uint32_t field) {
    lw *l = f->l;
    const lsc_type *type = t->type != NULL && t->type->kind == LSC_TY_RECORD ? t->type : NULL;
    bool opened = type != NULL && open_value(f, dk, field, type);
    scope s = { .kind = S_RECORD, .type = type, .level = type != NULL ? f->levels - 1 : NONE, .mark = NONE };
    if (record_uses_matched(t)) {
        s.mark = f->marks;
        op(f, LSF_OP_MARK);
    }
    push_scope(f, &s);
    for (const lsc_item *i = t->items; i != NULL && !l->failed; i = i->next) {
        switch ((lsc_item_kind)i->kind) {
        case LSC_I_FIELD:
            term(f, i->term, D_FIELD, member_field(l, type, i->member));
            break;
        case LSC_I_TERM:
            term(f, i->term, D_NONE, NONE);
            break;
        case LSC_I_LET: {
            uint32_t from = check_open(f);
            expr(f, i->expr);
            check_close(f, LSF_C_LET, LSF_NONE16, i->name, i->pos, from);
            op(f, LSF_OP_SET);
            o16(f, member_field(l, type, i->member));
            break;
        }
        case LSC_I_CHECK:
            check(f, i->name, i->expr, i->pos);
            break;
        }
    }
    f->scopes = s.up;
    if (s.mark != NONE) {
        op(f, LSF_OP_SPAN);
        op(f, LSF_OP_DROP);
    }
    close_value(f, opened);
}

static void sequence(fx *f, const lsc_term *t, uint8_t dk, uint32_t field) {
    bool given = false;
    for (const lsc_term *e = t->terms; e != NULL; e = e->next) {
        bool this_one = !given && (t->value_kind == LSC_KIND_VALUE || t->value_kind == LSC_KIND_PRESENCE) &&
                        e->value_kind == t->value_kind;
        given = given || this_one;
        term(f, e, this_one ? dk : D_NONE, field);
    }
}

/* --- Rules --- */

static void call(fx *f, const lsc_term *t, uint8_t dk, uint32_t field) {
    lw *l = f->l;
    const lsc_decl *d = t->decl;
    uint8_t result = LSF_RESULT_NONE, result_kind = LSF_K_NONE;
    uint32_t result_type = NONE;
    bool opened = false, stored = false;
    if (dk != D_NONE && d->value_kind != LSC_KIND_VOID && d->value_kind != LSC_KIND_TEXT && d->type != NULL) {
        if (d->value_kind == LSC_KIND_PRESENCE || !is_aggregate(d->type)) {
            result = LSF_RESULT_PUSH;
            result_kind = stack_kind(l, d->value_kind == LSC_KIND_PRESENCE ? NULL : d->type, &result_type);
            if (d->value_kind == LSC_KIND_PRESENCE) result_kind = LSF_K_BOOL;
            stored = true;
        } else if (d->type->kind == LSC_TY_OPTIONAL) {
            result = LSF_RESULT_OPTIONAL;
            result_type = open_optional(f, dk, field, d->type, &opened);
        } else {
            result = LSF_RESULT_CURRENT;
            result_type = type_find(l, d->type);
            opened = dk == D_FIELD && open_value(f, dk, field, d->type);
        }
    }
    uint32_t n = param_count(d);
    uint64_t *consts = allocate(l, (n == 0 ? 1 : n) * sizeof *consts);
    if (consts == NULL) return;
    const lsc_expr_list *a = t->args;
    uint32_t i = 0;
    for (const lsc_param *p = d->params; p != NULL && a != NULL; p = p->next, a = a->next, i++) {
        if (p->is_const) {
            if (!fixed(f, a->expr, &consts[i])) return;
        } else {
            expr(f, a->expr);
        }
    }
    uint32_t k = request_rule(l, d, consts, result, result_type, result_kind);
    op(f, LSF_OP_CALL);
    o16(f, k);
    if (stored) store(f, dk, field);
    close_value(f, opened);
}

/* --- Terms, all of them --- */

static void number(fx *f, const lsc_term *t) {
    uint8_t order = t->number.order == LSC_ORDER_BIG ? LSF_ORDER_BIG : t->number.order == LSC_ORDER_LITTLE ? LSF_ORDER_LITTLE
                  : t->number.order == LSC_ORDER_RUNTIME ? LSF_ORDER_POP : LSF_ORDER_ONE;
    if (order == LSF_ORDER_POP) expr(f, t->expr);
    op(f, LSF_OP_INT);
    o8(f, t->number.width | t->number.format << 4 | order << 6);
}

static void delimiter(fx *f, const lsc_expr_list *parts) {
    uint32_t n = 0;
    for (; parts != NULL; parts = parts->next, n++) expr(f, parts->expr);
    op(f, LSF_OP_DELIM);
    o8(f, n);
}

/* PAD and ALIGN: the multiple as an operand when it's known and fits, else
 * popped (0), which is also how a multiple of 0 fails with ARITH, as in
 * run.c, when it's reached. */
static void pad_op(fx *f, uint8_t code, const lsc_expr *count, bool any, lsc_bytes byte) {
    uint64_t n = 0;
    bool known = count->is_const || count->is_fixed;
    if (known && !fixed(f, count, &n)) return;
    if (!known || n == 0 || n >= LSF_NONE32) {
        if (known) constant(f, LSF_V_U64, n); else expr(f, count);
        n = 0;
    }
    op(f, code);
    o32(f, n);
    o16(f, any ? LSF_ANY_BYTE : byte.data[0]);
}

static void structural(fx *f, const lsc_term *t, uint8_t dk, uint32_t field) {
    lw *l = f->l;
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_STRING:
        literal(f, t->bytes.data, t->bytes.length, t->icase);
        return;
    case LSC_T_CLASS:
    case LSC_T_REF: {
        scan_form s;
        if (scan_of(f, t, &s)) {
            emit_scan(f, &s, D_NONE, NONE, false);
            return;
        }
        if (t->kind == LSC_T_REF) call(f, t, dk, field);
        return;
    }
    case LSC_T_NUMBER:
        number(f, t);
        store(f, dk, field);
        return;
    case LSC_T_DIGITS: {
        uint64_t lo, hi;
        const lsc_expr *count;
        if (!quant_bounds(f, &t->quant, false, &lo, &hi, &count)) return;
        lsc_byteset digits = { 0 };
        unsigned top = t->digits == LSC_DIGITS_OCT ? '7' : '9';
        for (unsigned b = '0'; b <= top; b++) lsc_byteset_add(&digits, b);
        if (t->digits == LSC_DIGITS_HEX) {
            for (unsigned b = 0; b < 6; b++) {
                lsc_byteset_add(&digits, 'a' + b);
                lsc_byteset_add(&digits, 'A' + b);
            }
        }
        lsc_tokens set = { digits, false };
        lsc_byteset more = more_of(&set, &t->follow);
        if (count != NULL) expr(f, count);
        op(f, LSF_OP_NUM);
        o8(f, t->digits == LSC_DIGITS_DEC ? 10 : t->digits == LSC_DIGITS_HEX ? 16 : 8);
        o16(f, class_index(l, &more));
        o32(f, count != NULL ? LSF_COUNT_POP : lo);
        o32(f, count != NULL ? LSF_COUNT_POP : hi);
        store(f, dk, field);
        return;
    }
    case LSC_T_BYTES:
        if (t->count != NULL) {
            expr(f, t->count);
            op(f, dk == D_NONE ? LSF_OP_SKIP : LSF_OP_BYTES);
            if (dk != D_NONE) store(f, dk, field);
            return;
        }
        if (t->delims != NULL) {
            delimiter(f, t->delims);
            op(f, LSF_OP_UNTIL);
        } else {
            op(f, LSF_OP_REST);
        }
        store(f, dk, field);
        return;
    case LSC_T_RECORD:
        record(f, t, dk, field);
        return;
    case LSC_T_SEQ:
        sequence(f, t, dk, field);
        return;
    case LSC_T_ALT:
        dispatch(f, t, 0, alternative, dk, field);
        return;
    case LSC_T_REPEAT:
        repeat(f, t, dk, field);
        return;
    case LSC_T_SEP:
        sep_list(f, t, dk, field);
        return;
    case LSC_T_CHOICE:
        choice(f, t, dk, field);
        return;
    case LSC_T_MATCH:
        match(f, t, dk, field);
        return;
    case LSC_T_IF: {
        /* if (c) t: an optional of t's value, or for a void t a bool, true
         * when it ran. (run.c builds the bool as a list, and crashes:
         * docs/language.md's Values says a bool.) */
        bool flag = dk != D_NONE && t->body->type == NULL && t->type != NULL;
        expr(f, t->expr);
        building b = { .kind = B_NOTHING };
        op(f, LSF_OP_IF);
        uint32_t s1 = slot(f), s2 = slot(f);
        uint32_t start = body_start(f);
        if (flag) {
            term(f, t->body, D_NONE, NONE);
            constant(f, LSF_V_BOOL, 1);
            store(f, dk, field);
        } else {
            /* the value's place comes after the condition, as in run.c */
            start_building(f, t, dk, field, &b);
            element(f, t->body, &b);
            finish_building(f, dk, field, &b);
        }
        body_end(f, s1, start);
        start = body_start(f);
        if (flag) {
            constant(f, LSF_V_BOOL, 0);
            store(f, dk, field);
        }
        body_end(f, s2, start);
        return;
    }
    case LSC_T_SIZED: {
        uint64_t lo = 0, hi = UINT64_MAX;
        if (t->min != NULL && (!fixed(f, t->min, &lo) || !fixed(f, t->max, &hi))) return;
        /* lsc_check allows no byte order read at run time here */
        uint8_t order = t->number.order == LSC_ORDER_LITTLE ? LSF_ORDER_LITTLE
                      : t->number.order == LSC_ORDER_BIG ? LSF_ORDER_BIG : LSF_ORDER_ONE;
        op(f, LSF_OP_SIZED);
        o8(f, t->number.width | order << 6);
        o64(f, lo);
        o64(f, hi);
        term(f, t->body, dk, field);
        op(f, LSF_OP_REGION_END);
        return;
    }
    case LSC_T_IN:
        if (t->count != NULL) {
            expr(f, t->count);
            op(f, LSF_OP_REGION);
        } else {
            delimiter(f, t->delims);
            op(f, LSF_OP_REGION_UNTIL);
        }
        term(f, t->body, dk, field);
        op(f, LSF_OP_REGION_END);
        return;
    case LSC_T_SPAN:
        if (dk != D_NONE) op(f, LSF_OP_MARK);
        term(f, t->body, D_NONE, NONE);
        if (dk != D_NONE) {
            op(f, LSF_OP_SPAN);
            store(f, dk, field);
        }
        return;
    case LSC_T_SKIP:
        term(f, t->body, D_NONE, NONE);
        return;
    case LSC_T_PAD:
        pad_op(f, LSF_OP_PAD, t->count, t->pad_any, t->bytes);
        return;
    case LSC_T_END:
        op(f, LSF_OP_AT_END);
        return;
    case LSC_T_EMPTY:
        return;
    }
    fail(l, t->pos, 1, "lsc: a term lsc doesn't know");
}

/* A term, its value where dk and field say: a text term's is the span of
 * all it matched, whatever is inside it. */
static void term(fx *f, const lsc_term *t, uint8_t dk, uint32_t field) {
    if (f->l->failed) return;
    if (t->value_kind == LSC_KIND_TEXT && dk != D_NONE) {
        scan_form s;
        if (scan_of(f, t, &s)) {
            emit_scan(f, &s, dk, field, true);
            return;
        }
        if (f->l->failed) return;
        op(f, LSF_OP_MARK);
        structural(f, t, D_NONE, NONE);
        op(f, LSF_OP_SPAN);
        store(f, dk, field);
        return;
    }
    structural(f, t, dk, field);
}

/* --- Protocols ------------------------------------------------------------------- */

static void block(fx *f, const lsc_stmt *s);

static uint32_t signal_id(lw *l, lsc_bytes name) {
    uint32_t i = 0;
    for (const lsc_name *n = l->program->signals; n != NULL; n = n->next, i++) {
        if (same_name(n->name, name)) return i;
    }
    return NONE;
}

static uint32_t unit_number(lw *l, const lsc_decl *u) {
    uint32_t n = 0;
    for (uint32_t i = 0; i < l->program->decl_count; i++) {
        const lsc_decl *d = l->program->decls[i];
        if (d == u) return n;
        n += d->kind == LSC_D_UNIT;
    }
    return NONE;
}

static uint32_t protocol_number(lw *l, const lsc_decl *p) {
    uint32_t n = 0;
    for (uint32_t i = 0; i < l->program->decl_count; i++) {
        const lsc_decl *d = l->program->decls[i];
        if (d == p) return n;
        n += d->kind == LSC_D_PROTOCOL;
    }
    return NONE;
}

static const binding *find_binding(fx *f, lsc_bytes name) {
    for (const binding *b = f->bindings; b != NULL; b = b->up) {
        if (same_name(b->name, name)) return b;
    }
    return NULL;
}

static void bind(fx *f, binding *b, lsc_bytes name, bool is_var, uint32_t slot_number) {
    *b = (binding){ f->bindings, name, is_var, slot_number };
    f->bindings = b;
}

static void args_of(fx *f, const lsc_decl *callee, const lsc_expr_list *a) {
    for (const lsc_param *p = callee->params; p != NULL && a != NULL; p = p->next, a = a->next) {
        expr(f, a->expr);
    }
}

static void body(fx *f, const lsc_stmt *s) {
    f->blocks++;
    block(f, s);
    f->blocks--;
}

/* The function `skip u` runs: u's value dropped, as run.c drops it, when
 * it has one. */
static void skip_function(lw *l, const lsc_decl *d) {
    if (d->type == NULL) return;
    for (uint32_t k = 0; k < l->func_count; k++) {
        if (l->funcs[k]->kind == LSF_FN_UNIT && l->funcs[k]->skip && l->funcs[k]->decl == d) return;
    }
    uint32_t k = new_function(l);
    if (k == NONE) return;
    *l->funcs[k] = (function){ .kind = LSF_FN_UNIT, .decl = d, .skip = true, .frame = runtime_frame(l, d),
                               .result_type = NONE, .vars = NONE };
}

static void statement(fx *f, const lsc_stmt *s) {
    lw *l = f->l;
    switch ((lsc_stmt_kind)s->kind) {
    case LSC_S_LET:
    case LSC_S_SKIP: {
        args_of(f, s->decl, s->args);
        if (s->count != NULL) expr(f, s->count);
        uint32_t u = unit_number(l, s->decl);
        if (s->kind == LSC_S_SKIP) {
            skip_function(l, s->decl);
            op(f, LSF_OP_DISCARD);
            o16(f, u);
            o8(f, s->count != NULL);
            return;
        }
        if (f->units >= 255) {
            fail(l, s->pos, 1, "a protocol that binds more than 255 units");
            return;
        }
        binding *b = allocate(l, sizeof *b);
        if (b == NULL) return;
        uint32_t v = f->units++;
        op(f, LSF_OP_UNIT);
        o16(f, u);
        o8(f, v);
        o8(f, s->count != NULL);
        bind(f, b, s->name, false, v);
        return;
    }
    case LSC_S_DELIVER: {
        const binding *b = find_binding(f, s->name);
        if (b == NULL || b->is_var) {
            fail(l, s->pos, 1, "lsc: deliver of what isn't a unit");
            return;
        }
        op(f, LSF_OP_DELIVER);
        o8(f, b->slot);
        return;
    }
    case LSC_S_DATA:
        expr(f, s->expr);
        op(f, LSF_OP_DATA);
        return;
    case LSC_S_DATA_UNTIL:
    case LSC_S_SKIP_UNTIL:
        delimiter(f, s->delims);
        op(f, s->kind == LSC_S_DATA_UNTIL ? LSF_OP_DATA_UNTIL : LSF_OP_SKIP_UNTIL);
        return;
    case LSC_S_DATA_TO_END:
        op(f, LSF_OP_DATA_TO_END);
        return;
    case LSC_S_SKIP_TO_END:
        op(f, LSF_OP_SKIP_TO_END);
        return;
    case LSC_S_RUN:
        args_of(f, s->decl, s->args);
        if (s->delims == NULL) {
            op(f, LSF_OP_RUN);
            o16(f, protocol_number(l, s->decl));
            return;
        }
        /* The delimiter is worked out once the run's depth is checked, as
         * run.c does: in a body of RUN_UNTIL's own. */
        op(f, LSF_OP_RUN_UNTIL);
        o16(f, protocol_number(l, s->decl));
        {
            uint32_t sl = slot(f), start = body_start(f);
            delimiter(f, s->delims);
            body_end(f, sl, start);
        }
        return;
    case LSC_S_SIGNAL:
        op(f, LSF_OP_SIGNAL);
        o16(f, signal_id(l, s->name));
        return;
    case LSC_S_ALIGN:
        pad_op(f, LSF_OP_ALIGN, s->expr, s->pad_any, s->bytes);
        return;
    case LSC_S_CHECK:
        check(f, s->name, s->expr, s->pos);
        return;
    case LSC_S_VAR: {
        if (f->vars >= 255) {
            fail(l, s->pos, 1, "a protocol with more than 255 vars");
            return;
        }
        binding *b = allocate(l, sizeof *b);
        if (b == NULL) return;
        uint32_t v = f->vars++;
        uint32_t type;
        f->var_kinds[v] = stack_kind(l, s->expr->type, &type);
        expr(f, s->expr);
        op(f, LSF_OP_VSET);
        o8(f, v);
        bind(f, b, s->name, true, v);
        return;
    }
    case LSC_S_ASSIGN: {
        const binding *b = find_binding(f, s->name);
        if (b == NULL || !b->is_var) {
            fail(l, s->pos, 1, "lsc: an assignment to what isn't a var");
            return;
        }
        expr(f, s->expr);
        op(f, LSF_OP_VSET);
        o8(f, b->slot);
        return;
    }
    case LSC_S_IF: {
        expr(f, s->expr);
        op(f, LSF_OP_IF);
        uint32_t s1 = slot(f), s2 = slot(f);
        uint32_t start = body_start(f);
        body(f, s->body);
        body_end(f, s1, start);
        start = body_start(f);
        if (s->orelse != NULL) body(f, s->orelse);
        body_end(f, s2, start);
        return;
    }
    case LSC_S_LOOP:
    case LSC_S_WHILE: {
        op(f, LSF_OP_LOOP);
        uint32_t sl = slot(f), start = body_start(f);
        uint32_t outer = f->loop;
        f->blocks++;
        f->loop = f->blocks;
        if (s->kind == LSC_S_WHILE) {
            /* while (e) { b } is loop { if (e) { b } else { break; } } */
            expr(f, s->expr);
            op(f, LSF_OP_IF);
            uint32_t s1 = slot(f), s2 = slot(f);
            uint32_t st = body_start(f);
            body(f, s->body);
            body_end(f, s1, st);
            st = body_start(f);
            op(f, LSF_OP_BREAK);
            o8(f, 2);
            body_end(f, s2, st);
        } else {
            block(f, s->body);
        }
        f->loop = outer;
        f->blocks--;
        body_end(f, sl, start);
        return;
    }
    case LSC_S_BREAK:
        if (f->loop == 0) {
            fail(l, s->pos, 1, "lsc: a break outside a loop");
            return;
        }
        op(f, LSF_OP_BREAK);
        o8(f, f->blocks - f->loop + 1);
        return;
    case LSC_S_END:
        op(f, LSF_OP_EXPECT_END);
        return;
    }
    fail(l, s->pos, 1, "lsc: a statement lsc doesn't know");
}

/* A block's statements, in a SCOPE when it binds units: their values end
 * with it. */
static void block(fx *f, const lsc_stmt *s) {
    uint32_t lets = 0;
    for (const lsc_stmt *x = s; x != NULL; x = x->next) lets += x->kind == LSC_S_LET;
    const binding *mark = f->bindings;
    uint32_t sl = 0, start = 0;
    if (lets > 0) {
        op(f, LSF_OP_SCOPE);
        o8(f, lets);
        sl = slot(f);
        start = body_start(f);
        f->blocks++;
    }
    for (; s != NULL && !f->l->failed; s = s->next) statement(f, s);
    if (lets > 0) {
        f->blocks--;
        body_end(f, sl, start);
    }
    f->bindings = (binding *)mark;
}

/* --- Functions, whole ---------------------------------------------------------------- */

static void lower_function(lw *l, uint32_t index, fx *context) {
    function *g = l->funcs[index];
    fx local = { 0 };
    fx *f = context != NULL ? context : &local;   /* an as's is made by as_expr, which reads its captures */
    f->l = l;
    f->index = index;
    f->code = &g->code;
    f->decl = g->decl;
    f->consts = g->consts;
    g->done = true;
    scope boundary = { .kind = S_BOUNDARY, .level = NONE, .mark = NONE };
    switch (g->kind) {
    case LSF_FN_UNIT:
        if (!g->skip && g->decl->type != NULL) {
            const lsc_type *t = g->decl->type;
            if (is_aggregate(t)) {
                op(f, LSF_OP_PLACE);
                o16(f, type_find(l, t));
                f->levels = 1;
                term(f, g->decl->term, D_CURRENT, NONE);
            } else {
                uint32_t w = wrapper_of(l, t);
                op(f, LSF_OP_PLACE);
                o16(f, w);
                f->levels = 1;
                term(f, g->decl->term, D_FIELD, w == NONE ? NONE : first_field(l, w));
            }
            op(f, LSF_OP_OUT);
            f->levels = 0;
        } else {
            term(f, g->decl->term, D_NONE, NONE);
        }
        break;
    case LSF_FN_PROTOCOL:
        block(f, g->decl->body);
        if (f->vars > 0) {
            uint32_t types[256];
            for (uint32_t i = 0; i < f->vars; i++) types[i] = NONE;
            g->vars = frame_of(l, f->var_kinds, types, f->vars);
        }
        break;
    case LSF_FN_RULE:
    case LSF_FN_AS: {
        const lsc_term *t = g->kind == LSF_FN_AS ? g->term : g->decl->term;
        uint8_t dk = D_NONE;
        uint32_t field = NONE;
        if (g->kind == LSF_FN_AS) {
            push_scope(f, &boundary);
            if (g->result == LSF_RESULT_CURRENT) f->levels = 1;
        }
        switch (g->result) {
        case LSF_RESULT_PUSH:     dk = D_PUSH; break;
        case LSF_RESULT_CURRENT:  dk = D_CURRENT; break;
        case LSF_RESULT_OPTIONAL: dk = D_FIELD; field = g->result_type; break;
        default:                  dk = D_NONE; break;
        }
        if (g->result == LSF_RESULT_CURRENT || g->result == LSF_RESULT_OPTIONAL) f->levels = 1;
        term(f, t, dk, field);
        if (g->kind == LSF_FN_AS) f->scopes = boundary.up;
        break;
    }
    default:
        break;
    }
    op(f, LSF_OP_RET);
    flush_literal(f);
}

/* --- The whole format --------------------------------------------------------------- */

static void add_sources(lw *l, const lsc_file *file) {
    if (file == NULL || file->source == NULL) return;
    uint32_t id = file->source->id;
    if (id >= l->source_count) {
        uint32_t n = id + 16;
        const lsc_source **s = allocate(l, n * sizeof *s);
        if (s == NULL) return;
        for (uint32_t i = 0; i < l->source_count; i++) s[i] = l->sources[i];
        l->sources = s;
        l->source_count = n;
    }
    if (l->sources[id] != NULL) return;
    l->sources[id] = file->source;
    for (const lsc_decl *d = file->decls; d != NULL; d = d->next) {
        if (d->kind == LSC_D_IMPORT) add_sources(l, d->imported);
    }
}

static uint32_t rule_number(lw *l, const lsc_decl *r) {
    uint32_t n = 0;
    for (uint32_t i = 0; i < l->program->decl_count; i++) {
        const lsc_decl *d = l->program->decls[i];
        if (d == r) return n;
        n += d->kind == LSC_D_RULE;
    }
    return NONE;
}

typedef struct {
    uint32_t offset, size, count;
} section;

static void align4(lw *l, buffer *b) {
    while (b->size % 4 != 0) put8(l, b, 0);
}

uint64_t lsc_layout_id(const lsc_program *program);

bool lsc_lower(lsc_program *program, lsc_memory *memory, lsc_compiled *out, lsc_error *error) {
    lw l = { .program = program, .memory = memory, .error = error };
    *out = (lsc_compiled){ 0 };
    add_sources(&l, program->root);
    for (const lsc_type *t = program->ctypes; t != NULL; t = t->next) type_find(&l, t);

    /* Units, then protocols, then what they call, as they ask for it. */
    uint32_t units = 0, protocols = 0;
    for (uint32_t i = 0; i < program->decl_count && !l.failed; i++) {
        const lsc_decl *d = program->decls[i];
        if (d->kind != LSC_D_UNIT && d->kind != LSC_D_PROTOCOL) continue;
        for (const lsc_param *p = d->params; p != NULL; p = p->next) {
            if (p->is_const) {
                fail(&l, p->pos, p->name.length, "a unit's or protocol's parameter used as a range bound: a program "
                                                 "gives it at run time, and lsc compiles range bounds as constants");
            }
        }
        if (d->kind == LSC_D_UNIT) units++; else protocols++;
    }
    uint32_t *unit_funcs = allocate(&l, (units + 1) * 2 * sizeof *unit_funcs);
    uint32_t *proto_funcs = allocate(&l, (protocols + 1) * sizeof *proto_funcs);
    if (unit_funcs == NULL || proto_funcs == NULL) return false;
    uint32_t u = 0, p = 0;
    for (uint32_t i = 0; i < program->decl_count && !l.failed; i++) {
        const lsc_decl *d = program->decls[i];
        if (d->kind == LSC_D_UNIT) {
            uint32_t k = new_function(&l);
            if (k == NONE) break;
            *l.funcs[k] = (function){ .kind = LSF_FN_UNIT, .decl = d, .frame = runtime_frame(&l, d), .result_type = NONE, .vars = NONE };
            unit_funcs[2 * u] = unit_funcs[2 * u + 1] = k;
            u++;
        } else if (d->kind == LSC_D_PROTOCOL) {
            uint32_t k = new_function(&l);
            if (k == NONE) break;
            *l.funcs[k] = (function){ .kind = LSF_FN_PROTOCOL, .decl = d, .frame = runtime_frame(&l, d), .result_type = NONE, .vars = NONE };
            proto_funcs[p++] = k;
        }
    }
    for (uint32_t k = 0; k < l.func_count && !l.failed; k++) {
        if (!l.funcs[k]->done) lower_function(&l, k, NULL);
    }
    if (l.failed) return false;
    /* skip u's, where a protocol skips a unit with a value */
    for (uint32_t k = 0; k < l.func_count; k++) {
        if (l.funcs[k]->kind == LSF_FN_UNIT && l.funcs[k]->skip) unit_funcs[2 * unit_number(&l, l.funcs[k]->decl) + 1] = k;
    }

    /* The sections. */
    buffer code = { 0 }, funcs = { 0 }, unit_bytes = { 0 }, protos = { 0 }, checks = { 0 }, lit = { 0 };
    for (uint32_t k = 0; k < l.func_count; k++) {
        l.funcs[k]->at = code.size;
        put_bytes(&l, &code, l.funcs[k]->code.data, l.funcs[k]->code.size);
    }
    for (uint32_t k = 0; k < l.func_count; k++) {
        const function *g = l.funcs[k];
        uint32_t id = LSF_NONE16, nm = LSF_NONE32;
        if (g->kind != LSF_FN_AS) {
            nm = name_of(&l, g->decl->name);
            id = g->kind == LSF_FN_RULE ? rule_number(&l, g->decl) : g->kind == LSF_FN_UNIT ? unit_number(&l, g->decl)
               : protocol_number(&l, g->decl);
        }
        put32(&l, &funcs, g->at);
        put32(&l, &funcs, g->code.size);
        put32(&l, &funcs, nm);
        put16(&l, &funcs, g->frame == NONE ? LSF_NONE16 : g->frame);
        put16(&l, &funcs, g->result_type == NONE ? LSF_NONE16 : g->result_type);
        put16(&l, &funcs, id);
        put8(&l, &funcs, g->kind);
        put8(&l, &funcs, g->result);
        put8(&l, &funcs, g->result_kind);
        put8(&l, &funcs, 0);
        put16(&l, &funcs, 0);
    }
    u = p = 0;
    for (uint32_t i = 0; i < program->decl_count; i++) {
        const lsc_decl *d = program->decls[i];
        if (d->kind == LSC_D_UNIT) {
            uint32_t type = NONE;
            if (d->type != NULL) type = is_aggregate(d->type) ? type_find(&l, d->type) : wrapper_of(&l, d->type);
            put32(&l, &unit_bytes, unit_funcs[2 * u]);
            put32(&l, &unit_bytes, unit_funcs[2 * u + 1]);
            put32(&l, &unit_bytes, type == NONE ? LSF_NONE32 : type);
            put32(&l, &unit_bytes, name_of(&l, d->name));
            put64(&l, &unit_bytes, d->expr->folded);
            put64(&l, &unit_bytes, d->memory);
            put32(&l, &unit_bytes, d->depth != NULL ? (uint32_t)d->depth->folded : 0);
            put32(&l, &unit_bytes, 0);
            u++;
        } else if (d->kind == LSC_D_PROTOCOL) {
            const function *g = l.funcs[proto_funcs[p]];
            put32(&l, &protos, proto_funcs[p]);
            put32(&l, &protos, g->vars == NONE ? LSF_NONE32 : g->vars);
            put32(&l, &protos, d->depth != NULL ? (uint32_t)d->depth->folded : 0);
            put32(&l, &protos, name_of(&l, d->name));
            put64(&l, &protos, d->memory);
            put64(&l, &protos, d->room);
            p++;
        }
    }
    for (uint32_t k = 0; k < l.check_count; k++) {
        const check_range *c = &l.checks[k];
        uint32_t at = l.funcs[c->func]->at;
        put8(&l, &checks, c->kind);
        put8(&l, &checks, 0);
        put16(&l, &checks, c->id);
        put32(&l, &checks, c->name);
        put32(&l, &checks, c->line);
        put32(&l, &checks, at + c->from);
        put32(&l, &checks, at + c->to);
    }
    /* LIT: the records' offsets are from the start of the section. */
    for (uint32_t k = 0; k < l.lit_count; k++) {
        uint8_t *r = l.lits.data + LSF_LIT_SIZE * k;
        uint32_t off = ((uint32_t)r[0] | (uint32_t)r[1] << 8 | (uint32_t)r[2] << 16 | (uint32_t)r[3] << 24) +
                       LSF_LIT_SIZE * l.lit_count;
        for (int i = 0; i < 4; i++) r[i] = (uint8_t)(off >> (8 * i));
    }
    put_bytes(&l, &lit, l.lits.data, l.lits.size);
    put_bytes(&l, &lit, l.lit_bytes.data, l.lit_bytes.size);
    write_types(&l);
    if (l.failed) return false;

    const buffer *parts[LSF_SECTIONS] = { &code, &funcs, &unit_bytes, &protos, &l.type_bytes, &l.field_bytes,
                                          &l.classes, &lit, &l.tables, &l.keys, &checks, &l.names };
    const uint32_t counts[LSF_SECTIONS] = { code.size, l.func_count, u, p, l.type_count, l.field_count,
                                            l.class_count, l.lit_count, l.table_count, l.key_count, l.check_count,
                                            l.names.size };
    buffer all = { 0 };
    uint32_t header = LSF_HEADER_SIZE + 16 * LSF_SECTIONS;
    for (uint32_t i = 0; i < header; i++) put8(&l, &all, 0);
    section table[LSF_SECTIONS];
    for (uint32_t s = 0; s < LSF_SECTIONS; s++) {
        align4(&l, &all);
        table[s] = (section){ all.size, parts[s]->size, counts[s] };
        put_bytes(&l, &all, parts[s]->data, parts[s]->size);
    }
    align4(&l, &all);
    if (l.failed) return false;
    uint64_t id = lsc_layout_id(program);
    buffer head = { 0 };
    put_bytes(&l, &head, (const uint8_t *)LSF_MAGIC, 4);
    put16(&l, &head, LSF_VERSION);
    put16(&l, &head, LSF_FLAG_NAMES);
    put32(&l, &head, all.size);
    put32(&l, &head, LSF_SECTIONS);
    put64(&l, &head, id);
    put64(&l, &head, 0);
    for (uint32_t s = 0; s < LSF_SECTIONS; s++) {
        put32(&l, &head, s + 1);
        put32(&l, &head, table[s].offset);
        put32(&l, &head, table[s].size);
        put32(&l, &head, table[s].count);
    }
    if (l.failed) return false;
    for (uint32_t i = 0; i < head.size; i++) all.data[i] = head.data[i];
    out->bytes = all.data;
    out->size = all.size;
    out->layout_id = id;
    return true;
}

/* --- Leaving the names out: lsc --strip-names --------------------------------------- */

static uint32_t get32(const uint8_t *p) {
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static void set32(uint8_t *p, uint32_t v) {
    for (int i = 0; i < 4; i++) p[i] = (uint8_t)(v >> (8 * i));
}

bool lsc_strip_names(lsc_compiled *compiled, lsc_memory *memory) {
    /* Each section with names: its `name` field's place in a record, and the record's size. */
    static const struct { uint8_t section, at, size; } fields[] = {
        { LSF_FUNC, 8, LSF_FUNC_SIZE }, { LSF_UNIT, 12, LSF_UNIT_SIZE }, { LSF_PROTO, 12, LSF_PROTO_SIZE },
        { LSF_TYPE, 16, LSF_TYPE_SIZE }, { LSF_FIELD, 8, LSF_FIELD_SIZE }, { LSF_CHECK, 4, LSF_CHECK_SIZE },
    };
    const uint8_t *in = compiled->bytes;
    if (compiled->size < LSF_HEADER_SIZE + 16 * LSF_SECTIONS) return false;
    uint8_t *b = lsc_allocate(memory, compiled->size);
    if (b == NULL) return false;
    for (uint32_t i = 0; i < compiled->size; i++) b[i] = in[i];
    uint8_t *table = b + LSF_HEADER_SIZE;
    for (uint32_t k = 0; k < sizeof fields / sizeof fields[0]; k++) {
        const uint8_t *e = table + 16 * (fields[k].section - 1);
        uint32_t off = get32(e + 4), count = get32(e + 12);
        if ((uint64_t)off + (uint64_t)count * fields[k].size > compiled->size) return false;
        for (uint32_t i = 0; i < count; i++) set32(b + off + i * fields[k].size + fields[k].at, LSF_NONE32);
    }
    uint8_t *name = table + 16 * (LSF_NAME - 1);
    uint32_t end = get32(name + 4);         /* NAME is the last section, and starts 4-byte aligned */
    if (end > compiled->size) return false;
    b[6] &= (uint8_t)~LSF_FLAG_NAMES;
    set32(b + 8, end);
    set32(name + 8, 0);
    set32(name + 12, 0);
    compiled->bytes = b;
    compiled->size = end;
    return true;
}
