/*
 * check.c — names, kinds and types (ROADMAP 1.2).
 *
 * lsc_check takes the files of one format, as lsc_parse read them, and:
 *   - puts every declaration of every file in one namespace, beside the
 *     predefined names, and refuses a name declared twice;
 *   - orders the declarations so that each comes after what it names, and
 *     finds the rules and protocols that reach themselves;
 *   - gives every term its kind and the type of its value, and every
 *     expression its type, and refuses what doesn't fit: the cases of
 *     docs/language.md's "What lsc refuses" that are about names or types.
 *
 * It recurses only as deep as one declaration's tree, which lsc_parse
 * bounds. Declarations are checked in an order where whatever one names
 * comes first, found without recursion (Tarjan's algorithm, with a stack of
 * its own), not by following references. A group of rules that refer to
 * each other gets its kinds from a fixpoint first; inside such a group a
 * rule is checked on demand only when its value's type is needed and isn't
 * a record or a variant, which C can point to, and that is bounded too.
 */

#include <stdarg.h>

#include "lsc.h"

#define NAME(s) ((lsc_bytes){ (const uint8_t *)(s), (uint32_t)(sizeof(s) - 1) })

#define PREDEFINED LSC_NO_FILE

enum { UNCHECKED, CHECKING, CHECKED };

/* --- Tables of names ----------------------------------------------------------- */

typedef struct {
    lsc_bytes name;
    void     *value;
} slot;

/* Open addressing, kept at most half full. Empty until the first put. */
typedef struct {
    slot    *slots;
    uint32_t mask;
    uint32_t count;
} table;

/* A record's or variant's members, by name, and the last, to append to. */
typedef struct {
    table       names;
    lsc_member *last;
} members;

/* --- Scopes -------------------------------------------------------------------- */

typedef enum {
    SCOPE_RECORD,        /* the fields and lets set so far */
    SCOPE_ELEMENT,       /* a where's: the element's fields, and it */
    SCOPE_FOLD,          /* a fold's step: acc, it and index */
    SCOPE_BLOCK,         /* a protocol's block: its lets and vars */
} scope_kind;

typedef struct scope {
    struct scope *up;
    uint8_t       kind;
    lsc_type     *type;    /* RECORD: its type, NULL with no values; ELEMENT: the element's; FOLD: acc's */
    lsc_item     *at;      /* RECORD: the item being checked */
    table         names;   /* BLOCK: its bindings */
} scope;

typedef struct {
    lsc_bytes name;
    lsc_pos   pos;
    lsc_type *type;        /* NULL for a unit with no value */
    bool      is_var;
} binding;

/* A call to a rule of the group being checked, whose parameters aren't all
 * known to need constants until the whole group is. */
typedef struct pending {
    struct pending *next;
    lsc_decl       *callee;
    lsc_expr_list  *args;
} pending;

/* The declaration being checked, and where in it: saved and restored around
 * a rule checked on demand. */
typedef struct {
    lsc_decl *decl;
    table     params;
    scope    *scope;
    lsc_bytes context;     /* the C name an anonymous record or variant made here takes */
    uint32_t  loops;       /* loops open around a statement */
    uint32_t  no_queries;  /* where predicates and fold steps open around an expression */
} place;

typedef struct {
    lsc_program *program;
    lsc_memory  *memory;
    lsc_error   *error;
    bool         failed;

    table        globals;
    table        checks;
    table        signals;
    lsc_name    *checks_last, *signals_last;
    lsc_type    *types_last;

    lsc_type    *t_bool, *t_span, *t_u64, *t_i64;
    lsc_type    *t_int[2][9];     /* by signedness and width in bytes */
    lsc_type    *t_float[9];

    place        here;
    pending     *pending;
    uint32_t     on_demand;       /* rules being checked on demand, one inside another */
    lsc_decl   **reached;         /* by index: the recursive rule a declaration reaches, or NULL */
    bool        *walked;          /* by index: a rule whose chain of names check_group has walked */
} checker;

/* --- Errors -------------------------------------------------------------------- */

static const char out_of_memory[] = "out of memory: lsc ran out of the memory it was given here";

static bool fail(checker *c, lsc_pos pos, uint32_t length, const char *message) {
    if (!c->failed) {
        c->failed = true;
        *c->error = (lsc_error){ .pos = pos, .length = length, .message = message };
    }
    return false;
}

/* An error with a note at a second place, unless that's predefined. */
static bool fail_note(checker *c, lsc_pos pos, uint32_t length, const char *message,
                      lsc_pos note_pos, uint32_t note_length, const char *note) {
    if (!c->failed) {
        fail(c, pos, length, message);
        if (note_pos.file != PREDEFINED) {
            c->error->note_pos = note_pos;
            c->error->note_length = note_length;
            c->error->note = note;
        }
    }
    return false;
}

static void *allocate(checker *c, lsc_pos pos, size_t size) {
    void *p = lsc_allocate(c->memory, size);
    if (p == NULL) {
        fail(c, pos, 0, out_of_memory);
    }
    return p;
}

/* A message in lsc's memory, from a format where %s is a C string, %n a
 * name (an lsc_bytes) and %u a uint64_t. */
static size_t format_message(char *out, const char *format, va_list args) {
    size_t n = 0;
    for (const char *f = format; *f != '\0'; f++) {
        if (*f != '%') {
            if (out != NULL) out[n] = *f;
            n++;
            continue;
        }
        f++;
        if (*f == 's') {
            for (const char *s = va_arg(args, const char *); *s != '\0'; s++) {
                if (out != NULL) out[n] = *s;
                n++;
            }
        } else if (*f == 'n') {
            lsc_bytes name = va_arg(args, lsc_bytes);
            for (uint32_t i = 0; i < name.length; i++) {
                if (out != NULL) out[n] = (char)name.data[i];
                n++;
            }
        } else if (*f == 'u') {
            uint64_t value = va_arg(args, uint64_t);
            char digits[20];
            int k = 0;
            do {
                digits[k++] = (char)('0' + value % 10);
                value /= 10;
            } while (value != 0);
            while (k > 0) {
                k--;
                if (out != NULL) out[n] = digits[k];
                n++;
            }
        }
    }
    return n;
}

static const char *message(checker *c, const char *format, ...) {
    va_list args;
    va_start(args, format);
    size_t n = format_message(NULL, format, args);
    va_end(args);
    char *out = lsc_allocate(c->memory, n + 1);
    if (out == NULL) {
        return out_of_memory;
    }
    va_start(args, format);
    format_message(out, format, args);
    va_end(args);
    out[n] = '\0';
    return out;
}

/* --- Tables -------------------------------------------------------------------- */

static uint32_t hash(lsc_bytes name) {
    uint32_t h = 2166136261u;
    for (uint32_t i = 0; i < name.length; i++) {
        h = (h ^ name.data[i]) * 16777619u;
    }
    return h;
}

static bool same(lsc_bytes a, lsc_bytes b) {
    if (a.length != b.length) {
        return false;
    }
    for (uint32_t i = 0; i < a.length; i++) {
        if (a.data[i] != b.data[i]) {
            return false;
        }
    }
    return true;
}

static bool same_text(lsc_bytes a, const char *b) {
    uint32_t i = 0;
    for (; i < a.length; i++) {
        if (b[i] == '\0' || (uint8_t)b[i] != a.data[i]) {
            return false;
        }
    }
    return b[i] == '\0';
}

static slot *find_slot(const table *t, lsc_bytes name) {
    uint32_t i = hash(name) & t->mask;
    while (t->slots[i].name.data != NULL && !same(t->slots[i].name, name)) {
        i = (i + 1) & t->mask;
    }
    return &t->slots[i];
}

static void *get(const table *t, lsc_bytes name) {
    if (t->slots == NULL) {
        return NULL;
    }
    slot *s = find_slot(t, name);
    return s->name.data != NULL ? s->value : NULL;
}

/* Put `name`, unless it's there: then the value it has. NULL when put, and
 * when out of memory, with c->failed set. */
static void *put(checker *c, table *t, lsc_bytes name, void *value, lsc_pos pos) {
    if (t->slots == NULL || (t->count + 1) * 2 > t->mask + 1) {
        uint32_t size = t->slots == NULL ? 16 : (t->mask + 1) * 2;
        slot *slots = allocate(c, pos, (size_t)size * sizeof *slots);
        if (slots == NULL) {
            return NULL;
        }
        table grown = { slots, size - 1, t->count };
        for (uint32_t i = 0; t->slots != NULL && i <= t->mask; i++) {
            if (t->slots[i].name.data != NULL) {
                *find_slot(&grown, t->slots[i].name) = t->slots[i];
            }
        }
        *t = grown;
    }
    slot *s = find_slot(t, name);
    if (s->name.data != NULL) {
        return s->value;
    }
    s->name = name;
    s->value = value;
    t->count++;
    return NULL;
}

/* `a`, '_' and `b`, in lsc's memory: an anonymous type's C name. */
static lsc_bytes join(checker *c, lsc_pos pos, lsc_bytes a, lsc_bytes b) {
    uint8_t *out = allocate(c, pos, (size_t)a.length + 1 + b.length);
    if (out == NULL) {
        return a;
    }
    for (uint32_t i = 0; i < a.length; i++) out[i] = a.data[i];
    out[a.length] = '_';
    for (uint32_t i = 0; i < b.length; i++) out[a.length + 1 + i] = b.data[i];
    return (lsc_bytes){ out, a.length + 1 + b.length };
}

/* --- Types --------------------------------------------------------------------- */

static lsc_type *new_type(checker *c, lsc_pos pos, lsc_type_kind kind) {
    lsc_type *t = allocate(c, pos, sizeof *t);
    if (t != NULL) {
        t->kind = (uint8_t)kind;
        t->pos = pos;
    }
    return t;
}

/* Keep `t` in the program's types, which lsc_layout lays out. */
static void keep(checker *c, lsc_type *t) {
    if (c->types_last == NULL) {
        c->program->types = t;
    } else {
        c->types_last->next = t;
    }
    c->types_last = t;
}

/* A record or variant, named `name` after the format's prefix. */
static lsc_type *new_aggregate(checker *c, lsc_pos pos, lsc_type_kind kind, lsc_bytes name) {
    lsc_type *t = new_type(c, pos, kind);
    members *m = allocate(c, pos, sizeof *m);
    if (t == NULL || m == NULL) {
        return NULL;
    }
    t->name = name;
    t->lookup = m;
    keep(c, t);
    return t;
}

static lsc_member *member_of(const lsc_type *t, lsc_bytes name) {
    return t->lookup != NULL ? get(&((members *)t->lookup)->names, name) : NULL;
}

/* Add a field, let or arm. NULL after an error, as for a name it has. */
static lsc_member *add_member(checker *c, lsc_type *owner, lsc_pos pos, lsc_bytes name, lsc_type *type,
                              bool is_let, const char *what) {
    lsc_member *m = allocate(c, pos, sizeof *m);
    if (m == NULL) {
        return NULL;
    }
    m->pos = pos;
    m->name = name;
    m->type = type;
    m->is_let = is_let;
    members *index = owner->lookup;
    lsc_member *old = put(c, &index->names, name, m, pos);
    if (old != NULL) {
        fail_note(c, pos, name.length, message(c, "a second %s named %n", what, name),
                  old->pos, old->name.length, "the first is here");
        return NULL;
    }
    if (c->failed) {
        return NULL;
    }
    if (index->last == NULL) {
        owner->members = m;
    } else {
        index->last->next = m;
    }
    index->last = m;
    owner->member_count++;
    return m;
}

/* A type's name in the C names of the types made of it: list_of's and
 * optional_of's. */
static lsc_bytes name_in_c(const lsc_type *t) {
    static const char *const ints[2][9] = {
        { NULL, "u8", "u16", "u32", "u32", NULL, NULL, NULL, "u64" },
        { NULL, "i8", "i16", NULL, "i32", NULL, NULL, NULL, "i64" },
    };
    const char *text;
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_BOOL:  text = "bool"; break;
    case LSC_TY_INT:   text = ints[t->is_signed][t->width]; break;
    case LSC_TY_FLOAT: text = t->width == 4 ? "f32" : "f64"; break;
    case LSC_TY_SPAN:  text = "bytes"; break;
    default:           return t->name;
    }
    uint32_t n = 0;
    while (text[n] != '\0') n++;
    return (lsc_bytes){ (const uint8_t *)text, n };
}

/* The list or optional of `element`: one of each, so types are equal when
 * they're the same object. Its C name is the element's with _list or _opt
 * after it. */
static lsc_type *wrap(checker *c, lsc_type *element, lsc_type_kind kind, lsc_pos pos) {
    lsc_type **slot = kind == LSC_TY_LIST ? &element->list : &element->optional;
    if (*slot == NULL) {
        lsc_type *t = new_type(c, pos, kind);
        if (t == NULL) {
            return NULL;
        }
        t->element = element;
        t->name = join(c, pos, name_in_c(element), kind == LSC_TY_LIST ? NAME("list") : NAME("opt"));
        *slot = t;
        keep(c, t);
    }
    return *slot;
}

static lsc_type *list_of(checker *c, lsc_type *element, lsc_pos pos) {
    return wrap(c, element, LSC_TY_LIST, pos);
}

static lsc_type *optional_of(checker *c, lsc_type *element, lsc_pos pos) {
    return wrap(c, element, LSC_TY_OPTIONAL, pos);
}

static bool make_primitives(checker *c) {
    lsc_pos none = { PREDEFINED, 0 };
    static const uint8_t widths[] = { 1, 2, 3, 4, 8 };
    if ((c->t_bool = new_type(c, none, LSC_TY_BOOL)) == NULL ||
        (c->t_span = new_type(c, none, LSC_TY_SPAN)) == NULL) {
        return false;
    }
    for (int s = 0; s < 2; s++) {
        for (size_t i = 0; i < sizeof widths; i++) {
            lsc_type *t = new_type(c, none, LSC_TY_INT);
            if (t == NULL) {
                return false;
            }
            t->width = widths[i];
            t->is_signed = s == 1;
            c->t_int[s][widths[i]] = t;
        }
    }
    for (int w = 4; w <= 8; w += 4) {
        if ((c->t_float[w] = new_type(c, none, LSC_TY_FLOAT)) == NULL) {
            return false;
        }
        c->t_float[w]->width = (uint8_t)w;
    }
    c->t_u64 = c->t_int[0][8];
    c->t_i64 = c->t_int[1][8];
    return true;
}

/* The type a value of kind `kind` holds whole, as a field or an arm does. */
static lsc_type *held(checker *c, uint8_t kind, lsc_type *type) {
    switch ((lsc_kind)kind) {
    case LSC_KIND_PRESENCE: return c->t_bool;
    case LSC_KIND_TEXT:     return c->t_span;
    case LSC_KIND_VALUE:    return type;
    default:                return NULL;
    }
}

static bool is_int(const lsc_type *t) {
    return t != NULL && t->kind == LSC_TY_INT;
}

/* A type in a message: integers and floats with their width, since a term
 * holds a u8 where an expression reads it as a u64. Equal texts are the
 * same kind of type, not always the same type: two records, say. */
static const char *type_text(const lsc_type *t) {
    static const char *const ints[2][9] = {
        { NULL, "a u8", "a u16", "a u24", "a u32", NULL, NULL, NULL, "a u64" },
        { NULL, "an i8", "an i16", "an i24", "an i32", NULL, NULL, NULL, "an i64" },
    };
    if (t == NULL) return "nothing";
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_BOOL:     return "a bool";
    case LSC_TY_INT:      return ints[t->is_signed][t->width];
    case LSC_TY_FLOAT:    return t->width == 4 ? "an f32" : "an f64";
    case LSC_TY_SPAN:     return "a span";
    case LSC_TY_RECORD:   return "a record";
    case LSC_TY_VARIANT:  return "a variant";
    case LSC_TY_LIST:     return "a list";
    case LSC_TY_OPTIONAL: return "an optional";
    }
    return "a value";
}

/* --- Names in C ------------------------------------------------------------------ */

/* The words a field's, let's or tag's name can't be, since C takes it as
 * it is: C23's keywords, and the macros of the headers a generated header
 * includes that aren't keywords. */
static const char *const c_words[] = {
    "alignas", "alignof", "auto", "bool", "break", "case", "char", "const", "constexpr",
    "continue", "default", "do", "double", "else", "enum", "extern", "false", "float",
    "for", "goto", "if", "inline", "int", "long", "nullptr", "register", "restrict",
    "return", "short", "signed", "sizeof", "static", "static_assert", "struct", "switch",
    "thread_local", "true", "typedef", "typeof", "typeof_unqual", "union", "unsigned",
    "void", "volatile", "while", "NULL", "offsetof",
};

/* Whether a member's name works in C as it is. */
static bool member_name_ok(checker *c, lsc_pos pos, lsc_bytes name) {
    for (size_t i = 0; i < sizeof c_words / sizeof c_words[0]; i++) {
        if (same_text(name, c_words[i])) {
            return fail(c, pos, name.length,
                        message(c, "%n is a word of C's, where this name goes as it is: choose another", name));
        }
    }
    if (name.length >= 2 && name.data[0] == '_' && (name.data[1] == '_' || (name.data[1] >= 'A' && name.data[1] <= 'Z'))) {
        return fail(c, pos, name.length, "a name C reserves: it starts with _ and a capital letter, or with __");
    }
    if (name.length >= 4 && name.data[0] == '_' && name.data[1] == 'p' && name.data[2] == 'a' && name.data[3] == 'd') {
        uint32_t i = 4;
        while (i < name.length && name.data[i] >= '0' && name.data[i] <= '9') i++;
        if (i == name.length) {
            return fail(c, pos, name.length, "a name lsc gives padding in C: _pad, _pad0, _pad1...");
        }
    }
    return true;
}

/* --- Predefined names ------------------------------------------------------------ */

static lsc_decl *predefine_class(checker *c, lsc_bytes name, const char *ranges) {
    lsc_decl *d = allocate(c, (lsc_pos){ PREDEFINED, 0 }, sizeof *d);
    if (d == NULL) {
        return NULL;
    }
    d->kind = LSC_D_CLASS;
    d->pos = (lsc_pos){ PREDEFINED, 0 };
    d->name = name;
    for (const char *r = ranges; r[0] != '\0'; r += 2) {
        for (unsigned b = (uint8_t)r[0]; b <= (uint8_t)r[1]; b++) {
            lsc_byteset_add(&d->set, b);
        }
    }
    d->state = CHECKED;
    return d;
}

static lsc_decl *predefine_order(checker *c) {
    lsc_pos none = { PREDEFINED, 0 };
    lsc_decl *d = allocate(c, none, sizeof *d);
    lsc_enum_member *little = allocate(c, none, sizeof *little);
    lsc_enum_member *big = allocate(c, none, sizeof *big);
    lsc_expr *one = allocate(c, none, sizeof *one);
    lsc_expr *two = allocate(c, none, sizeof *two);
    members *index = allocate(c, none, sizeof *index);
    if (d == NULL || little == NULL || big == NULL || one == NULL || two == NULL || index == NULL) {
        return NULL;
    }
    *one = (lsc_expr){ .kind = LSC_E_INT, .pos = none, .value = 1, .type = c->t_u64,
                       .is_const = true, .is_fixed = true, .folded = 1 };
    *two = (lsc_expr){ .kind = LSC_E_INT, .pos = none, .value = 2, .type = c->t_u64,
                       .is_const = true, .is_fixed = true, .folded = 2 };
    *little = (lsc_enum_member){ .next = big, .pos = none, .name = NAME("little"), .value = one };
    *big = (lsc_enum_member){ .pos = none, .name = NAME("big"), .value = two };
    *d = (lsc_decl){ .kind = LSC_D_ENUM, .width = 1, .pos = none, .name = NAME("order"),
                     .members = little, .lookup = index, .state = CHECKED };
    put(c, &index->names, little->name, little, none);
    put(c, &index->names, big->name, big, none);
    return c->failed ? NULL : d;
}

/* --- Declarations ---------------------------------------------------------------- */

static bool declared(const lsc_decl *d) {
    return d->kind != LSC_D_IMPORT;
}

/* Every file of the program, each once, and every declaration in them into
 * program->decls and the globals: the predefined first, then the files
 * found last first, so that the root comes last. A name declared twice is
 * reported where it's declared nearer the root: in the file being written,
 * rather than the library it imports. */
static bool collect(checker *c) {
    lsc_program *program = c->program;
    lsc_pos none = { PREDEFINED, 0 };

    /* The files, breadth first: a list that grows by doubling. */
    uint32_t file_count = 0, file_room = 16;
    lsc_file **files = allocate(c, none, file_room * sizeof *files);
    if (files == NULL) {
        return false;
    }
    files[file_count++] = program->root;
    for (uint32_t i = 0; i < file_count; i++) {
        for (lsc_decl *d = files[i]->decls; d != NULL; d = d->next) {
            if (d->kind != LSC_D_IMPORT) {
                continue;
            }
            if (d->imported == NULL) {
                return fail(c, d->pos, 6, "an import whose file lsc_check wasn't given");
            }
            bool seen = false;
            for (uint32_t k = 0; k < file_count && !seen; k++) {
                seen = files[k] == d->imported;
            }
            if (seen) {
                continue;
            }
            if (file_count == file_room) {
                lsc_file **more = allocate(c, d->pos, (size_t)file_room * 2 * sizeof *more);
                if (more == NULL) {
                    return false;
                }
                for (uint32_t k = 0; k < file_count; k++) more[k] = files[k];
                files = more;
                file_room *= 2;
            }
            files[file_count++] = d->imported;
        }
    }

    lsc_decl *predefined[] = {
        predefine_class(c, NAME("any"), "\x00\xff"),
        predefine_class(c, NAME("digit"), "09"),
        predefine_class(c, NAME("hexdig"), "09AFaf"),
        predefine_class(c, NAME("alpha"), "AZaz"),
        predefine_order(c),
    };
    uint32_t count = sizeof predefined / sizeof predefined[0];
    for (uint32_t i = file_count; i-- > 0;) {
        for (lsc_decl *d = files[i]->decls; d != NULL; d = d->next) {
            if (declared(d)) {
                if (count == UINT32_MAX) {
                    return fail(c, d->pos, d->name.length, "too many declarations");
                }
                count++;
            }
        }
    }
    if (c->failed || (program->decls = allocate(c, none, (size_t)count * sizeof *program->decls)) == NULL) {
        return false;
    }
    uint32_t n = 0;
    for (size_t i = 0; i < sizeof predefined / sizeof predefined[0]; i++) {
        program->decls[n++] = predefined[i];
    }
    for (uint32_t i = file_count; i-- > 0;) {
        for (lsc_decl *d = files[i]->decls; d != NULL; d = d->next) {
            if (declared(d)) {
                program->decls[n++] = d;
            }
        }
    }
    program->decl_count = n;

    for (uint32_t i = 0; i < n; i++) {
        lsc_decl *d = program->decls[i];
        d->index = i;
        lsc_decl *old = put(c, &c->globals, d->name, d, d->pos);
        if (old != NULL) {
            if (old->pos.file == PREDEFINED) {
                return fail(c, d->pos, d->name.length,
                            message(c, "%n is predefined: any, digit, hexdig, alpha and order are", d->name));
            }
            return fail_note(c, d->pos, d->name.length, message(c, "a second declaration named %n", d->name),
                             old->pos, old->name.length, "the first is here");
        }
        if (c->failed) {
            return false;
        }
    }
    return true;
}

/* --- What each declaration names ------------------------------------------------- */

typedef struct {
    lsc_decl **out;      /* NULL while counting */
    uint32_t   count;
} deplist;

#define K(kind) (1u << (kind))

static void dep(checker *c, deplist *l, lsc_bytes name, unsigned kinds) {
    lsc_decl *d = get(&c->globals, name);
    if (d != NULL && (kinds >> d->kind & 1) != 0) {
        if (l->out != NULL) {
            l->out[l->count] = d;
        }
        l->count++;
    }
}

static void deps_term(checker *c, deplist *l, const lsc_term *t);

static void deps_expr(checker *c, deplist *l, const lsc_expr *e) {
    if (e == NULL) {
        return;
    }
    if (e->kind == LSC_E_NAME) {
        dep(c, l, e->name, K(LSC_D_CONST) | K(LSC_D_ENUM) | K(LSC_D_CLASS));
    }
    deps_expr(c, l, e->a);
    deps_expr(c, l, e->b);
    deps_expr(c, l, e->c);
    deps_term(c, l, e->term);
    for (const lsc_expr_list *a = e->args; a != NULL; a = a->next) {
        deps_expr(c, l, a->expr);
        deps_expr(c, l, a->where);
    }
}

static void deps_exprs(checker *c, deplist *l, const lsc_expr_list *list) {
    for (; list != NULL; list = list->next) {
        deps_expr(c, l, list->expr);
        deps_expr(c, l, list->where);
    }
}

static void deps_term(checker *c, deplist *l, const lsc_term *t) {
    if (t == NULL) {
        return;
    }
    if (t->kind == LSC_T_REF) {
        dep(c, l, t->name, K(LSC_D_RULE) | K(LSC_D_CLASS));
    }
    deps_expr(c, l, t->expr);
    deps_expr(c, l, t->count);
    deps_expr(c, l, t->min);
    deps_expr(c, l, t->max);
    deps_expr(c, l, t->quant.min);
    deps_expr(c, l, t->quant.max);
    deps_exprs(c, l, t->args);
    deps_exprs(c, l, t->delims);
    for (const lsc_term *s = t->terms; s != NULL; s = s->next) {
        deps_term(c, l, s);
    }
    deps_term(c, l, t->body);
    deps_term(c, l, t->sep);
    for (const lsc_item *i = t->items; i != NULL; i = i->next) {
        deps_term(c, l, i->term);
        deps_expr(c, l, i->expr);
    }
    for (const lsc_arm *a = t->arms; a != NULL; a = a->next) {
        deps_exprs(c, l, a->keys);
        deps_term(c, l, a->term);
    }
}

static void deps_class(checker *c, deplist *l, const lsc_class_expr *k) {
    if (k == NULL) {
        return;
    }
    if (k->kind == LSC_C_NAME) {
        dep(c, l, k->name, K(LSC_D_CLASS));
    }
    deps_class(c, l, k->a);
    deps_class(c, l, k->b);
}

static void deps_stmts(checker *c, deplist *l, const lsc_stmt *s) {
    for (; s != NULL; s = s->next) {
        if (s->kind == LSC_S_LET || s->kind == LSC_S_SKIP) {
            dep(c, l, s->target, K(LSC_D_UNIT));
        } else if (s->kind == LSC_S_RUN) {
            dep(c, l, s->target, K(LSC_D_PROTOCOL));
        }
        deps_expr(c, l, s->expr);
        deps_expr(c, l, s->count);
        deps_exprs(c, l, s->args);
        deps_exprs(c, l, s->delims);
        deps_stmts(c, l, s->body);
        deps_stmts(c, l, s->orelse);
    }
}

static void deps_decl(checker *c, deplist *l, const lsc_decl *d) {
    deps_expr(c, l, d->expr);
    deps_expr(c, l, d->depth);
    deps_term(c, l, d->term);
    deps_class(c, l, d->class);
    deps_stmts(c, l, d->body);
    for (const lsc_enum_member *m = d->members; m != NULL; m = m->next) {
        deps_expr(c, l, m->value);
    }
}

static bool find_deps(checker *c) {
    for (uint32_t i = 0; i < c->program->decl_count; i++) {
        lsc_decl *d = c->program->decls[i];
        if (d->pos.file == PREDEFINED) {
            continue;
        }
        deplist l = { NULL, 0 };
        deps_decl(c, &l, d);
        if (l.count > 0) {
            if ((l.out = allocate(c, d->pos, (size_t)l.count * sizeof *l.out)) == NULL) {
                return false;
            }
            l.count = 0;
            deps_decl(c, &l, d);
        }
        d->deps = l.out;
        d->dep_count = l.count;
    }
    return true;
}

/* --- Constants -------------------------------------------------------------------- */

/* Make the integer constant `e`, which takes the other operand's type, of
 * type `type`, if its value fits. */
static bool coerce(checker *c, lsc_expr *e, lsc_type *type) {
    if (e->type == type) {
        return true;
    }
    if (type == c->t_u64 && (int64_t)e->folded < 0) {
        return fail(c, e->pos, 1, "a negative constant where a u64 goes");
    }
    if (type == c->t_i64 && e->folded > (uint64_t)INT64_MAX) {
        return fail(c, e->pos, 1, "a constant over what an i64 holds, 2^63-1");
    }
    e->type = type;
    return true;
}

/* An integer constant that takes the other operand's type as one of its
 * own: an i64 if it's negative, a u64 if not. */
static void settle(checker *c, lsc_expr *e) {
    if (e->flexible) {
        e->flexible = false;
        if (e->type == c->t_u64 || (int64_t)e->folded < 0) {
            return;
        }
        e->type = c->t_u64;
    }
}

/* The type `a` and `b` share, making a constant of either the other's type,
 * or NULL after an error. */
static lsc_type *unify(checker *c, lsc_expr *a, lsc_expr *b, lsc_pos pos) {
    if (is_int(a->type) && is_int(b->type)) {
        if (a->flexible && !b->flexible) {
            return coerce(c, a, b->type) ? b->type : NULL;
        }
        if (b->flexible && !a->flexible) {
            return coerce(c, b, a->type) ? a->type : NULL;
        }
        if (a->type == b->type) {
            return a->type;
        }
        if (a->flexible && b->flexible) {
            return coerce(c, a, c->t_i64) && coerce(c, b, c->t_i64) ? c->t_i64 : NULL;
        }
        fail(c, pos, 1, "a u64 and an i64 don't mix: convert one with signed() or unsigned()");
        return NULL;
    }
    if (a->type != b->type) {
        fail(c, pos, 1, message(c, "two types where one goes: %s and %s", type_text(a->type), type_text(b->type)));
        return NULL;
    }
    return a->type;
}

/* An integer operation on constants, refused where the engine would fail
 * with ARITH. */
static bool fold_int(checker *c, lsc_pos pos, lsc_op op, bool is_signed, uint64_t a, uint64_t b, uint64_t *out) {
    bool over = false;
    if (is_signed) {
        int64_t x = (int64_t)a, y = (int64_t)b, r = 0;
        switch (op) {
        case LSC_OP_ADD: over = __builtin_add_overflow(x, y, &r); break;
        case LSC_OP_SUB: over = __builtin_sub_overflow(x, y, &r); break;
        case LSC_OP_MUL: over = __builtin_mul_overflow(x, y, &r); break;
        case LSC_OP_DIV:
        case LSC_OP_MOD:
            if (y == 0) return fail(c, pos, 1, "a constant divided by zero");
            if (x == INT64_MIN && y == -1) {
                over = op == LSC_OP_DIV;
                r = 0;
            } else {
                r = op == LSC_OP_DIV ? x / y : x % y;
            }
            break;
        case LSC_OP_POW:
            if (y < 0) return fail(c, pos, 1, "a negative power");
            r = 1;
            for (int64_t i = 0; i < y && !over; i++) {
                over = __builtin_mul_overflow(r, x, &r);
                if (r == 0 || r == 1) break;
            }
            if (!over && r == 1 && x == -1 && (y & 1)) r = -1;
            break;
        default:
            break;
        }
        *out = (uint64_t)r;
    } else {
        uint64_t r = 0;
        switch (op) {
        case LSC_OP_ADD: over = __builtin_add_overflow(a, b, &r); break;
        case LSC_OP_SUB: over = __builtin_sub_overflow(a, b, &r); break;
        case LSC_OP_MUL: over = __builtin_mul_overflow(a, b, &r); break;
        case LSC_OP_DIV:
        case LSC_OP_MOD:
            if (b == 0) return fail(c, pos, 1, "a constant divided by zero");
            r = op == LSC_OP_DIV ? a / b : a % b;
            break;
        case LSC_OP_AND_BITS: r = a & b; break;
        case LSC_OP_SHL:
            if (b >= 64 || (a << b) >> b != a) return fail(c, pos, 2, "a constant shifted past 64 bits");
            r = a << b;
            break;
        case LSC_OP_SHR:
            if (b >= 64) return fail(c, pos, 2, "a constant shifted by 64 or more");
            r = a >> b;
            break;
        case LSC_OP_POW:
            r = 1;
            for (uint64_t i = 0; i < b && !over; i++) {
                over = __builtin_mul_overflow(r, a, &r);
                if (r == 0 || a == 1) break;
            }
            break;
        default:
            break;
        }
        *out = r;
    }
    if (over) {
        return fail(c, pos, 1, is_signed ? "constant arithmetic outside what an i64 holds"
                                         : "constant arithmetic outside what a u64 holds");
    }
    return true;
}

/* Every parameter named in `e` needs a constant argument from now on.
 * Whether one didn't before. */
static bool mark_params(lsc_expr *e) {
    if (e == NULL) {
        return false;
    }
    bool marked = false;
    if (e->param != NULL && !e->param->is_const) {
        e->param->is_const = true;
        marked = true;
    }
    marked |= mark_params(e->a);
    marked |= mark_params(e->b);
    marked |= mark_params(e->c);
    for (lsc_expr_list *a = e->args; a != NULL; a = a->next) {
        marked |= mark_params(a->expr);
    }
    return marked;
}

/* --- Expressions ------------------------------------------------------------------ */

static bool check_expr(checker *c, lsc_expr *e);
static bool check_term(checker *c, lsc_term *t);
static bool complete(checker *c, lsc_type *t, lsc_pos pos, uint32_t length);

/* The type a stored value reads as in an expression: every integer as a u64
 * or an i64. A float can't be used. */
static lsc_type *read_type(checker *c, lsc_type *t, lsc_pos pos, uint32_t length) {
    if (t != NULL && t->kind == LSC_TY_INT) {
        return t->is_signed ? c->t_i64 : c->t_u64;
    }
    if (t != NULL && t->kind == LSC_TY_FLOAT) {
        fail(c, pos, length, "a float used in an expression: floats are read and handed over, not computed with");
        return NULL;
    }
    return t;
}

static bool want(checker *c, lsc_expr *e, lsc_type *type, const char *what) {
    if (e->type == type) {
        return true;
    }
    if (e->flexible && is_int(type)) {
        return coerce(c, e, type);
    }
    return fail(c, e->pos, 1, message(c, "%s is %s, not %s", what, type_text(type), type_text(e->type)));
}

/* A u64 that must be constant once each call's constant arguments are. */
static bool want_fixed(checker *c, lsc_expr *e, const char *what) {
    if (!check_expr(c, e) || !want(c, e, c->t_u64, what)) {
        return false;
    }
    if (!e->is_fixed) {
        return fail(c, e->pos, 1, message(c, "%s must be constant: literals, consts, enum members and parameters", what));
    }
    mark_params(e);
    return true;
}

/* A u64 that must be constant now. */
static bool want_const(checker *c, lsc_expr *e, const char *what) {
    if (!check_expr(c, e) || !want(c, e, c->t_u64, what)) {
        return false;
    }
    if (!e->is_const) {
        return fail(c, e->pos, 1, message(c, "%s must be constant: literals, consts and enum members", what));
    }
    return true;
}

typedef struct {
    lsc_member *member;
    binding    *binding;
    lsc_param  *param;
    lsc_decl   *decl;
} found;

static found lookup(checker *c, lsc_bytes name) {
    found f = { 0 };
    for (scope *s = c->here.scope; s != NULL; s = s->up) {
        if ((s->kind == SCOPE_RECORD || s->kind == SCOPE_ELEMENT) && s->type != NULL &&
            s->type->kind == LSC_TY_RECORD && (f.member = member_of(s->type, name)) != NULL) {
            return f;
        }
        if (s->kind == SCOPE_BLOCK && (f.binding = get(&s->names, name)) != NULL) {
            return f;
        }
    }
    if ((f.param = get(&c->here.params, name)) != NULL) {
        return f;
    }
    f.decl = get(&c->globals, name);
    return f;
}

/* Whether `name` is a field or let of a record being checked that isn't set
 * yet: this item's own, or one after it. */
static bool set_later(const checker *c, lsc_bytes name) {
    for (const scope *s = c->here.scope; s != NULL; s = s->up) {
        if (s->kind == SCOPE_RECORD) {
            for (const lsc_item *i = s->at; i != NULL; i = i->next) {
                if ((i->kind == LSC_I_FIELD || i->kind == LSC_I_LET) && same(i->name, name)) {
                    return true;
                }
            }
        }
    }
    return false;
}

static bool check_name(checker *c, lsc_expr *e) {
    found f = lookup(c, e->name);
    if (f.member != NULL) {
        e->member = f.member;
        return (e->type = read_type(c, f.member->type, e->pos, e->name.length)) != NULL;
    }
    if (f.binding != NULL) {
        if (f.binding->type == NULL) {
            return fail(c, e->pos, e->name.length, message(c, "%n is a unit with no value", e->name));
        }
        return (e->type = read_type(c, f.binding->type, e->pos, e->name.length)) != NULL;
    }
    if (f.param != NULL) {
        e->type = f.param->value_type;
        e->param = f.param;
        e->is_fixed = true;
        return true;
    }
    lsc_decl *d = f.decl;
    if (d == NULL) {
        if (set_later(c, e->name)) {
            return fail(c, e->pos, e->name.length,
                        message(c, "%n isn't set yet: an expression uses only the fields and lets before it", e->name));
        }
        return fail(c, e->pos, e->name.length, message(c, "unknown name %n", e->name));
    }
    e->decl = d;
    switch ((lsc_decl_kind)d->kind) {
    case LSC_D_CONST:
        e->type = d->expr->type;
        e->is_const = e->is_fixed = true;
        e->flexible = d->expr->flexible;
        e->folded = d->expr->folded;
        e->bytes = d->expr->bytes;
        return true;
    case LSC_D_ENUM:
        return fail(c, e->pos, e->name.length, message(c, "%n is an enum: name one of its members, as %n.member", e->name, e->name));
    case LSC_D_CLASS:
        return fail(c, e->pos, e->name.length, message(c, "%n is a class: test a byte with x in %n", e->name, e->name));
    case LSC_D_RULE:
        return fail(c, e->pos, e->name.length, message(c, "%n is a rule, not a value: parse a span with it, s as %n", e->name, e->name));
    case LSC_D_UNIT:
        return fail(c, e->pos, e->name.length, message(c, "%n is a unit, not a value: a protocol binds one with let", e->name));
    default:
        return fail(c, e->pos, e->name.length, message(c, "%n is a protocol, not a value", e->name));
    }
}

/* The innermost where or fold around the expression. */
static scope *innermost_query(checker *c) {
    for (scope *s = c->here.scope; s != NULL; s = s->up) {
        if (s->kind == SCOPE_ELEMENT || s->kind == SCOPE_FOLD) {
            return s;
        }
    }
    return NULL;
}

static bool in_record(const checker *c) {
    for (const scope *s = c->here.scope; s != NULL; s = s->up) {
        if (s->kind == SCOPE_RECORD) {
            return true;
        }
    }
    return false;
}

static bool is_comparable(const lsc_type *t) {
    return t != NULL && (t->kind == LSC_TY_INT || t->kind == LSC_TY_BOOL || t->kind == LSC_TY_SPAN);
}

static uint8_t lower(uint8_t b) {
    return b >= 'A' && b <= 'Z' ? (uint8_t)(b + 32) : b;
}

static bool check_binary(checker *c, lsc_expr *e) {
    lsc_expr *a = e->a, *b = e->b;
    if (!check_expr(c, a) || !check_expr(c, b)) {
        return false;
    }
    lsc_op op = (lsc_op)e->op;
    e->is_const = a->is_const && b->is_const;
    e->is_fixed = a->is_fixed && b->is_fixed;
    switch (op) {
    case LSC_OP_OR:
    case LSC_OP_AND:
        if (!want(c, a, c->t_bool, "each side of and and or") || !want(c, b, c->t_bool, "each side of and and or")) {
            return false;
        }
        e->type = c->t_bool;
        e->folded = op == LSC_OP_OR ? (a->folded | b->folded) : (a->folded & b->folded);
        return true;

    case LSC_OP_EQ:
    case LSC_OP_NE: {
        lsc_type *t = unify(c, a, b, e->pos);
        if (t == NULL) {
            return false;
        }
        if (!is_comparable(t)) {
            return fail(c, e->pos, 2, message(c, "== and != compare integers, bools and spans, not %s", type_text(t)));
        }
        e->type = c->t_bool;
        if (e->is_const) {
            bool equal = t->kind == LSC_TY_SPAN ? same(a->bytes, b->bytes) : a->folded == b->folded;
            e->folded = equal == (op == LSC_OP_EQ);
        }
        return true;
    }

    case LSC_OP_IEQ:
        if (!want(c, a, c->t_span, "each side of ~=") || !want(c, b, c->t_span, "each side of ~=")) {
            return false;
        }
        e->type = c->t_bool;
        if (e->is_const) {
            bool equal = a->bytes.length == b->bytes.length;
            for (uint32_t i = 0; equal && i < a->bytes.length; i++) {
                equal = lower(a->bytes.data[i]) == lower(b->bytes.data[i]);
            }
            e->folded = equal;
        }
        return true;

    case LSC_OP_LT:
    case LSC_OP_LE:
    case LSC_OP_GT:
    case LSC_OP_GE: {
        if (!is_int(a->type) || !is_int(b->type)) {
            return fail(c, e->pos, 1, message(c, "< <= > >= compare integers, not %s", type_text(is_int(a->type) ? b->type : a->type)));
        }
        lsc_type *t = unify(c, a, b, e->pos);
        if (t == NULL) {
            return false;
        }
        e->type = c->t_bool;
        if (e->is_const) {
            bool less, equal = a->folded == b->folded;
            if (t->is_signed) {
                less = (int64_t)a->folded < (int64_t)b->folded;
            } else {
                less = a->folded < b->folded;
            }
            switch (op) {
            case LSC_OP_LT: e->folded = less; break;
            case LSC_OP_LE: e->folded = less || equal; break;
            case LSC_OP_GT: e->folded = !less && !equal; break;
            default:        e->folded = !less; break;
            }
        }
        return true;
    }

    default: {
        /* Arithmetic. */
        if (!is_int(a->type) || !is_int(b->type)) {
            return fail(c, e->pos, 1, message(c, "arithmetic on %s: it takes integers",
                                              type_text(is_int(a->type) ? b->type : a->type)));
        }
        bool bits = op == LSC_OP_AND_BITS || op == LSC_OP_SHL || op == LSC_OP_SHR;
        lsc_type *t;
        if (bits) {
            if (!want(c, a, c->t_u64, "each side of & << >>") || !want(c, b, c->t_u64, "each side of & << >>")) {
                return false;
            }
            t = c->t_u64;
        } else if ((t = unify(c, a, b, e->pos)) == NULL) {
            return false;
        }
        if (op == LSC_OP_POW) {
            if (!a->is_fixed || !b->is_fixed) {
                return fail(c, e->pos, 1, "^ is for constants: literals, consts, enum members and parameters");
            }
            mark_params(a);
            mark_params(b);
        }
        e->type = t;
        e->flexible = a->flexible && b->flexible;
        if (e->is_const) {
            return fold_int(c, e->pos, op, t->is_signed, a->folded, b->folded, &e->folded);
        }
        return true;
    }
    }
}

static bool check_unary(checker *c, lsc_expr *e) {
    lsc_expr *a = e->a;
    if (!check_expr(c, a)) {
        return false;
    }
    e->is_const = a->is_const;
    e->is_fixed = a->is_fixed;
    if (e->op == LSC_OP_NOT) {
        if (!want(c, a, c->t_bool, "not's operand")) {
            return false;
        }
        e->type = c->t_bool;
        e->folded = !a->folded;
        return true;
    }
    if (!is_int(a->type)) {
        return fail(c, e->pos, 1, message(c, "- takes an integer, not %s", type_text(a->type)));
    }
    e->type = a->type;
    e->flexible = a->flexible;
    if (!a->is_const) {
        return true;
    }
    if (a->type == c->t_i64) {
        if (a->folded == (uint64_t)INT64_MIN) {
            return fail(c, e->pos, 1, "constant arithmetic outside what an i64 holds");
        }
        e->folded = (uint64_t)-(int64_t)a->folded;
    } else if (a->folded == 0) {
        e->folded = 0;
    } else if (a->flexible && a->folded <= (uint64_t)INT64_MAX + 1) {
        e->type = c->t_i64;
        e->folded = (uint64_t)0 - a->folded;
    } else {
        return fail(c, e->pos, 1, a->flexible ? "a constant below what an i64 holds, -2^63"
                                              : "a negated u64 constant, below zero");
    }
    return true;
}

static bool check_if(checker *c, lsc_expr *e) {
    if (!check_expr(c, e->a) || !want(c, e->a, c->t_bool, "an if's condition") ||
        !check_expr(c, e->b) || !check_expr(c, e->c)) {
        return false;
    }
    lsc_expr *then = e->b, *orelse = e->c;
    if (!e->a->is_const && then->flexible && orelse->flexible) {
        /* Not a constant, so of a type of its own. */
        settle(c, then);
        settle(c, orelse);
    }
    if ((e->type = unify(c, then, orelse, e->pos)) == NULL) {
        return false;
    }
    if (e->a->is_const) {
        lsc_expr *taken = e->a->folded ? then : orelse;
        e->flexible = then->flexible && orelse->flexible;
        e->is_const = taken->is_const;
        e->is_fixed = taken->is_fixed;
        e->folded = taken->folded;
        e->bytes = taken->bytes;
    }
    return true;
}

/* l where p: p, a bool, with the element's fields and it in scope. */
static bool check_where(checker *c, lsc_type *list, lsc_expr *where) {
    if (!complete(c, list->element, where->pos, 1)) {
        return false;
    }
    scope s = { .up = c->here.scope, .kind = SCOPE_ELEMENT, .type = list->element };
    c->here.scope = &s;
    c->here.no_queries++;
    bool ok = check_expr(c, where) && want(c, where, c->t_bool, "a where's predicate");
    c->here.no_queries--;
    c->here.scope = s.up;
    return ok;
}

static bool check_class_arg(checker *c, lsc_expr *e, lsc_byteset *set) {
    if (e->kind == LSC_E_CLASS) {
        *set = e->class;
        return true;
    }
    if (e->kind == LSC_E_NAME) {
        lsc_decl *d = get(&c->globals, e->name);
        if (d != NULL && d->kind == LSC_D_CLASS) {
            e->decl = d;
            *set = d->set;
            return true;
        }
        found f = lookup(c, e->name);
        if (f.decl == NULL && f.member == NULL && f.binding == NULL && f.param == NULL) {
            return fail(c, e->pos, e->name.length, message(c, "unknown name %n", e->name));
        }
        return fail(c, e->pos, e->name.length, message(c, "%n isn't a class", e->name));
    }
    return fail(c, e->pos, 1, "expected a class: [...] or a class's name");
}

static bool check_call(checker *c, lsc_expr *e) {
    lsc_expr_list *args[8] = { 0 };
    uint32_t n = 0;
    for (lsc_expr_list *a = e->args; a != NULL; a = a->next) {
        if (n < 8) args[n] = a;
        n++;
        if (n > 1 && a->where != NULL) {
            return fail(c, a->where->pos, 1, "where follows a query's first argument, the list");
        }
    }
    lsc_bytes name = e->name;
    uint32_t length = name.length;
    bool query = same_text(name, "count") || same_text(name, "any") || same_text(name, "all") ||
                 same_text(name, "find") || same_text(name, "unique") || same_text(name, "iunique") ||
                 same_text(name, "fold");
    bool takes_where = same_text(name, "count") || same_text(name, "any") || same_text(name, "all") ||
                       same_text(name, "find");
    struct { const char *name; uint32_t args; } arity[] = {
        { "length", 1 }, { "count", 1 }, { "any", 1 }, { "all", 1 }, { "find", 1 }, { "first", 1 },
        { "last", 1 }, { "unique", 2 }, { "iunique", 2 }, { "ltrim", 2 }, { "rtrim", 2 }, { "fold", 3 },
        { "crc", 7 }, { "has", 1 }, { "min", 2 }, { "max", 2 }, { "signed", 1 }, { "unsigned", 1 },
    };
    size_t k = 0;
    while (k < sizeof arity / sizeof arity[0] && !same_text(name, arity[k].name)) {
        k++;
    }
    if (k == sizeof arity / sizeof arity[0]) {
        return fail(c, e->pos, length,
                    message(c, "unknown function %n: the built-ins are length, count, any, all, find, first, "
                               "last, unique, iunique, ltrim, rtrim, fold, crc, has, min, max, signed and unsigned", name));
    }
    if (n != arity[k].args) {
        return fail(c, e->pos, length, message(c, "%n takes %u argument%s", name, (uint64_t)arity[k].args,
                                               arity[k].args == 1 ? "" : "s"));
    }
    if (args[0]->where != NULL && !takes_where) {
        return fail(c, args[0]->where->pos, 1, "only count, any, all and find take where");
    }
    if (args[0]->where == NULL && takes_where && !same_text(name, "count")) {
        return fail(c, e->pos, length, message(c, "%n takes a list and where: %n(l where p)", name, name));
    }
    if (query && c->here.no_queries > 0) {
        return fail(c, e->pos, length, "a query or fold inside a where or a fold's step: each must be linear in its list or span");
    }
    for (uint32_t i = 0; i < n; i++) {
        lsc_expr *a = args[i]->expr;
        bool skip = (i == 1 && (same_text(name, "ltrim") || same_text(name, "rtrim") ||
                                same_text(name, "unique") || same_text(name, "iunique"))) ||
                    (i == 2 && same_text(name, "fold"));
        if (!skip && !check_expr(c, a)) {
            return false;
        }
    }
    lsc_expr *a0 = args[0]->expr;
    lsc_expr *a1 = n > 1 ? args[1]->expr : NULL;
    bool list_first = same_text(name, "count") || same_text(name, "any") || same_text(name, "all") ||
                      same_text(name, "find") || same_text(name, "first") || same_text(name, "last") ||
                      same_text(name, "unique") || same_text(name, "iunique");
    if (list_first) {
        if (a0->type == NULL || a0->type->kind != LSC_TY_LIST) {
            return fail(c, a0->pos, 1, message(c, "%n takes a list, not %s", name, type_text(a0->type)));
        }
        if (args[0]->where != NULL && !check_where(c, a0->type, args[0]->where)) {
            return false;
        }
    }

    if (same_text(name, "length")) {
        if (!want(c, a0, c->t_span, "length's argument")) return false;
        e->type = c->t_u64;
        e->is_const = a0->is_const;
        e->is_fixed = a0->is_fixed;
        e->folded = a0->bytes.length;
    } else if (same_text(name, "count")) {
        e->type = c->t_u64;
    } else if (same_text(name, "any") || same_text(name, "all")) {
        e->type = c->t_bool;
    } else if (same_text(name, "find") || same_text(name, "first") || same_text(name, "last")) {
        e->type = read_type(c, a0->type->element, e->pos, length);
    } else if (same_text(name, "unique") || same_text(name, "iunique")) {
        lsc_type *element = a0->type->element, *key;
        if (!complete(c, element, a1->pos, 1)) return false;
        if (a1->kind == LSC_E_IT) {
            key = read_type(c, element, a1->pos, 2);
        } else if (a1->kind == LSC_E_NAME) {
            lsc_member *m = element->kind == LSC_TY_RECORD ? member_of(element, a1->name) : NULL;
            if (m == NULL) {
                return fail(c, a1->pos, a1->name.length,
                            message(c, "the elements have no field %n: a key is a field's name, or it", a1->name));
            }
            key = read_type(c, m->type, a1->pos, a1->name.length);
        } else {
            return fail(c, a1->pos, 1, "a key is a field's name, or it");
        }
        if (c->failed) return false;
        if (same_text(name, "iunique") ? key != c->t_span : !is_comparable(key)) {
            return fail(c, a1->pos, 1, same_text(name, "iunique") ? "iunique's key is a span"
                                                                   : "unique's key is an integer, a bool or a span");
        }
        e->type = c->t_bool;
    } else if (same_text(name, "ltrim") || same_text(name, "rtrim")) {
        lsc_byteset set;
        if (!want(c, a0, c->t_span, "the span to trim") || !check_class_arg(c, a1, &set)) return false;
        e->type = c->t_span;
    } else if (same_text(name, "fold")) {
        lsc_expr *step = args[2]->expr;
        if (!want(c, a0, c->t_span, "fold's first argument, the span") || !is_int(a1->type)) {
            return c->failed ? false : fail(c, a1->pos, 1, "fold's start is an integer");
        }
        settle(c, a1);
        scope s = { .up = c->here.scope, .kind = SCOPE_FOLD, .type = a1->type };
        c->here.scope = &s;
        c->here.no_queries++;
        bool ok = check_expr(c, step) && want(c, step, a1->type, "fold's step");
        c->here.no_queries--;
        c->here.scope = s.up;
        if (!ok) return false;
        e->type = a1->type;
    } else if (same_text(name, "crc")) {
        if (!want(c, a0, c->t_span, "crc's first argument, the span")) return false;
        for (uint32_t i = 1; i < 7; i++) {
            lsc_expr *a = args[i]->expr;
            bool flag = i == 4 || i == 5;
            if (!want(c, a, flag ? c->t_bool : c->t_u64, flag ? "a crc's reflect_in and reflect_out" : "a crc's width, poly, init and xor_out")) {
                return false;
            }
            if (!a->is_const) {
                return fail(c, a->pos, 1, "every argument of crc but the span is a constant");
            }
        }
        uint64_t width = a1->folded;
        if (width < 1 || width > 64) {
            return fail(c, a1->pos, 1, "a crc's width is 1 to 64 bits");
        }
        for (uint32_t i = 2; i < 7; i++) {
            lsc_expr *a = args[i]->expr;
            if (i != 4 && i != 5 && width < 64 && a->folded >> width != 0) {
                return fail(c, a->pos, 1, "a value wider than the crc");
            }
        }
        e->type = c->t_u64;
    } else if (same_text(name, "has")) {
        if (a0->type == NULL || a0->type->kind != LSC_TY_OPTIONAL) {
            return fail(c, a0->pos, 1, message(c, "has takes an optional, not %s", type_text(a0->type)));
        }
        e->type = c->t_bool;
    } else if (same_text(name, "min") || same_text(name, "max")) {
        if (!is_int(a0->type) || !is_int(a1->type)) {
            return fail(c, e->pos, length, message(c, "%n takes integers", name));
        }
        if ((e->type = unify(c, a0, a1, e->pos)) == NULL) return false;
        e->flexible = a0->flexible && a1->flexible;
        e->is_const = a0->is_const && a1->is_const;
        e->is_fixed = a0->is_fixed && a1->is_fixed;
        bool less = e->type->is_signed ? (int64_t)a0->folded < (int64_t)a1->folded : a0->folded < a1->folded;
        e->folded = (less == same_text(name, "min")) ? a0->folded : a1->folded;
    } else if (same_text(name, "signed") || same_text(name, "unsigned")) {
        bool to_signed = same_text(name, "signed");
        lsc_type *from = to_signed ? c->t_u64 : c->t_i64;
        if (!is_int(a0->type)) {
            return fail(c, a0->pos, 1, message(c, "%n converts an integer, not %s", name, type_text(a0->type)));
        }
        if (a0->flexible) {
            if (!coerce(c, a0, to_signed ? c->t_u64 : c->t_i64)) return false;
        } else if (a0->type != from) {
            return fail(c, a0->pos, 1, to_signed ? "signed() converts a u64, and this is an i64" : "unsigned() converts an i64, and this is a u64");
        }
        e->type = to_signed ? c->t_i64 : c->t_u64;
        e->is_const = a0->is_const;
        e->is_fixed = a0->is_fixed;
        e->folded = a0->folded;
        if (e->is_const && (int64_t)a0->folded < 0) {
            return fail(c, e->pos, length, to_signed ? "a constant over what an i64 holds, 2^63-1" : "a negative constant, which no u64 holds");
        }
    }
    return !c->failed;
}

static bool check_field(checker *c, lsc_expr *e) {
    lsc_expr *a = e->a;
    if (a->kind == LSC_E_NAME) {
        found f = lookup(c, a->name);
        if (f.decl != NULL && f.decl->kind == LSC_D_ENUM) {
            lsc_enum_member *m = get(&((members *)f.decl->lookup)->names, e->name);
            if (m == NULL) {
                return fail(c, e->pos, e->name.length + 1, message(c, "enum %n has no member %n", a->name, e->name));
            }
            a->decl = e->decl = f.decl;
            e->type = c->t_u64;
            e->is_const = e->is_fixed = true;
            e->folded = m->value->folded;
            return true;
        }
    }
    if (!check_expr(c, a) || !complete(c, a->type, e->pos, e->name.length + 1)) {
        return false;
    }
    lsc_type *t = a->type;
    if (t->kind == LSC_TY_OPTIONAL && t->element->kind == LSC_TY_RECORD) {
        t = t->element;
    }
    if (t->kind == LSC_TY_RECORD) {
        lsc_member *m = member_of(t, e->name);
        if (m == NULL) {
            return fail(c, e->pos, e->name.length + 1, message(c, "no field %n in this record", e->name));
        }
        e->member = m;
        return (e->type = read_type(c, m->type, e->pos, e->name.length + 1)) != NULL;
    }
    if (t->kind == LSC_TY_VARIANT) {
        lsc_member *m = member_of(t, e->name);
        if (m == NULL) {
            return fail(c, e->pos, e->name.length + 1, message(c, "no tag %n in this variant", e->name));
        }
        if (m->type == NULL) {
            return fail(c, e->pos, e->name.length + 1, message(c, "the tag %n holds no value: test it with is", e->name));
        }
        e->member = m;
        return (e->type = read_type(c, m->type, e->pos, e->name.length + 1)) != NULL;
    }
    return fail(c, e->pos, e->name.length + 1, message(c, ".%n of %s, which has no fields", e->name, type_text(a->type)));
}

static bool check_expr(checker *c, lsc_expr *e) {
    if (c->failed) {
        return false;
    }
    switch ((lsc_expr_kind)e->kind) {
    case LSC_E_INT:
        e->type = c->t_u64;
        e->flexible = e->is_const = e->is_fixed = true;
        e->folded = e->value;
        return true;
    case LSC_E_STRING:
        e->type = c->t_span;
        e->is_const = e->is_fixed = true;
        return true;
    case LSC_E_BOOL:
        e->type = c->t_bool;
        e->is_const = e->is_fixed = true;
        e->folded = e->value;
        return true;
    case LSC_E_NAME:
        return check_name(c, e);
    case LSC_E_IT: {
        scope *s = innermost_query(c);
        if (s == NULL) {
            return fail(c, e->pos, 2, "it is the element in a where, or the byte in a fold's step");
        }
        return (e->type = s->kind == SCOPE_FOLD ? c->t_u64 : read_type(c, s->type, e->pos, 2)) != NULL;
    }
    case LSC_E_ACC:
    case LSC_E_INDEX: {
        scope *s = innermost_query(c);
        if (s == NULL || s->kind != SCOPE_FOLD) {
            return fail(c, e->pos, e->kind == LSC_E_ACC ? 3 : 5,
                        e->kind == LSC_E_ACC ? "acc is a fold's accumulator, only in its step"
                                             : "index is a fold's place in its span, only in its step");
        }
        e->type = e->kind == LSC_E_ACC ? s->type : c->t_u64;
        return true;
    }
    case LSC_E_MATCHED:
        if (!in_record(c)) {
            return fail(c, e->pos, 7, "matched is the bytes a record has matched so far: it's only in a record");
        }
        e->type = c->t_span;
        return true;
    case LSC_E_LEFT:
        if (c->here.decl->kind == LSC_D_PROTOCOL) {
            return fail(c, e->pos, 4, "left is the bytes left in a term's region: it's not in a protocol");
        }
        e->type = c->t_u64;
        return true;
    case LSC_E_MORE:
        if (c->here.decl->kind != LSC_D_PROTOCOL) {
            return fail(c, e->pos, 4, "more is whether more input follows: it's only in a protocol");
        }
        e->type = c->t_bool;
        return true;
    case LSC_E_CLASS:
        return fail(c, e->pos, 1, "a class isn't a value: test a byte with x in [...]");
    case LSC_E_UNARY:
        return check_unary(c, e);
    case LSC_E_BINARY:
        return check_binary(c, e);
    case LSC_E_IF:
        return check_if(c, e);
    case LSC_E_CALL:
        return check_call(c, e);
    case LSC_E_FIELD:
        return check_field(c, e);
    case LSC_E_SUBSCRIPT: {
        lsc_expr *a = e->a, *b = e->b;
        if (!check_expr(c, a) || !check_expr(c, b) || !want(c, b, c->t_u64, "an index")) {
            return false;
        }
        if (a->type->kind == LSC_TY_SPAN) {
            e->type = c->t_u64;
            if (a->is_const && b->is_const) {
                if (b->folded >= a->bytes.length) {
                    return fail(c, e->pos, 1, "an index past the end of a constant span");
                }
                e->is_const = e->is_fixed = true;
                e->folded = a->bytes.data[b->folded];
            }
            return true;
        }
        if (a->type->kind == LSC_TY_LIST) {
            return (e->type = read_type(c, a->type->element, e->pos, 1)) != NULL;
        }
        return fail(c, e->pos, 1, message(c, "a subscript of %s: it takes a span or a list", type_text(a->type)));
    }
    case LSC_E_AS:
        if (!check_expr(c, e->a) || !want(c, e->a, c->t_span, "what as parses") || !check_term(c, e->term)) {
            return false;
        }
        if (e->term->type == NULL) {
            return fail(c, e->pos, 2, "s as t gives t's value, and this t has none");
        }
        return (e->type = read_type(c, e->term->type, e->pos, 2)) != NULL;
    case LSC_E_IS: {
        if (!check_expr(c, e->a) || !complete(c, e->a->type, e->pos, 2)) {
            return false;
        }
        if (e->a->type->kind != LSC_TY_VARIANT) {
            return fail(c, e->pos, 2, message(c, "is tests a variant's tag, and this is %s", type_text(e->a->type)));
        }
        if (member_of(e->a->type, e->name) == NULL) {
            return fail(c, e->pos, 2, message(c, "no tag %n in this variant", e->name));
        }
        e->type = c->t_bool;
        return true;
    }
    case LSC_E_IN: {
        lsc_byteset set;
        if (!check_expr(c, e->a) || !want(c, e->a, c->t_u64, "what in tests, a byte,") ||
            !check_class_arg(c, e->b, &set)) {
            return false;
        }
        e->type = c->t_bool;
        e->is_const = e->is_fixed = e->a->is_const;
        e->folded = e->a->folded < 256 && lsc_byteset_has(&set, (unsigned)e->a->folded);
        return true;
    }
    }
    return fail(c, e->pos, 1, "an expression lsc doesn't know");
}

/* --- Terms -------------------------------------------------------------------------- */

static bool check_decl(checker *c, lsc_decl *d);

static bool check_args(checker *c, lsc_pos pos, lsc_bytes name, lsc_decl *callee, lsc_expr_list *args) {
    uint32_t want_count = 0, got = 0;
    for (lsc_param *p = callee->params; p != NULL; p = p->next) want_count++;
    for (lsc_expr_list *a = args; a != NULL; a = a->next) got++;
    if (want_count != got) {
        if (want_count == 0) {
            return fail(c, pos, name.length, message(c, "%n takes no arguments", name));
        }
        return fail(c, pos, name.length, message(c, "%n takes %u argument%s, not %u", name, (uint64_t)want_count,
                                                 want_count == 1 ? "" : "s", (uint64_t)got));
    }
    lsc_param *p = callee->params;
    for (lsc_expr_list *a = args; a != NULL; a = a->next, p = p->next) {
        if (!check_expr(c, a->expr)) {
            return false;
        }
        lsc_type *t = p->type == LSC_TYPE_U64 ? c->t_u64 : p->type == LSC_TYPE_I64 ? c->t_i64
                    : p->type == LSC_TYPE_BOOL ? c->t_bool : c->t_span;
        if (a->expr->flexible && is_int(t)) {
            if (!coerce(c, a->expr, t)) return false;
        } else if (a->expr->type != t) {
            return fail(c, a->expr->pos, 1, message(c, "%n's %n is %s, and this argument is %s", name, p->name,
                                                    type_text(t), type_text(a->expr->type)));
        }
        if (callee->state == CHECKED && p->is_const) {
            if (!a->expr->is_fixed) {
                return fail(c, a->expr->pos, 1, message(c, "%n's %n is a range bound or the like, so its argument must be constant", name, p->name));
            }
            mark_params(a->expr);
        }
    }
    if (callee->state != CHECKED) {
        pending *q = allocate(c, pos, sizeof *q);
        if (q == NULL) {
            return false;
        }
        *q = (pending){ c->pending, callee, args };
        c->pending = q;
    }
    return true;
}

/* Check `d`, a rule of the group being checked, now: its value's type, or
 * the members of its record or variant, are needed. */
static bool check_now(checker *c, lsc_decl *d, lsc_pos pos, uint32_t length) {
    if (c->on_demand == LSC_MAX_NESTING) {
        return fail(c, pos, length, "rules of one recursive group that need each other's types nest more than 200 deep");
    }
    c->on_demand++;
    place saved = c->here;
    bool ok = check_decl(c, d);
    c->here = saved;
    c->on_demand--;
    return ok;
}

/* The members of `t` known, where an expression names them: a record or
 * variant of a rule in the group being checked may not have them yet. One
 * being checked has those before the expression. */
static bool complete(checker *c, lsc_type *t, lsc_pos pos, uint32_t length) {
    if (t != NULL && t->kind == LSC_TY_OPTIONAL) {
        t = t->element;
    }
    if (t == NULL || t->owner == NULL || t->owner->state != UNCHECKED) {
        return true;
    }
    return check_now(c, t->owner, pos, length);
}

/* A rule's kind and type, where a term names it. */
static bool rule_value(checker *c, lsc_term *t, lsc_decl *d) {
    if (d->state != CHECKED && d->shell == NULL && d->value_kind == LSC_KIND_VALUE) {
        /* In the group being checked, of a type that isn't known by name. */
        if (d->state == CHECKING) {
            return fail(c, t->pos, t->name.length,
                        message(c, "%n holds itself: a rule whose value holds itself must be a record, a choice or a match, which C can point to", d->name));
        }
        if (!check_now(c, d, t->pos, t->name.length)) {
            return false;
        }
    }
    if (d->state == CHECKED) {
        t->value_kind = d->value_kind;
        t->type = d->type;
    } else if (d->shell != NULL) {
        t->value_kind = LSC_KIND_VALUE;
        t->type = d->shell;
    } else {
        t->value_kind = d->value_kind;
        t->type = held(c, d->value_kind, NULL);
    }
    return true;
}

static bool check_quant(checker *c, lsc_quant *q) {
    if (q->kind == LSC_Q_RANGE) {
        if (!want_fixed(c, q->min, "a range's bound") || (q->max != NULL && !want_fixed(c, q->max, "a range's bound"))) {
            return false;
        }
        if (q->max != NULL && q->min->is_const && q->max->is_const && q->min->folded > q->max->folded) {
            return fail(c, q->max->pos, 1, "a range whose maximum is below its minimum");
        }
    } else if (q->kind == LSC_Q_EXACT) {
        if (!check_expr(c, q->min) || !want(c, q->min, c->t_u64, "a count")) {
            return false;
        }
    }
    return true;
}

static bool check_delims(checker *c, lsc_expr_list *list) {
    uint64_t known = 0;
    bool all_known = true;
    for (lsc_expr_list *d = list; d != NULL; d = d->next) {
        if (!check_expr(c, d->expr) || !want(c, d->expr, c->t_span, "a delimiter")) {
            return false;
        }
        if (d->expr->is_const) {
            known += d->expr->bytes.length;
        } else {
            all_known = false;
        }
    }
    if (known > 256) {
        return fail(c, list->expr->pos, 1, "a delimiter longer than 256 bytes");
    }
    if (all_known && known == 0) {
        return fail(c, list->expr->pos, 1, "an empty delimiter, which is found anywhere");
    }
    return true;
}

static uint64_t width_max(uint8_t width) {
    return width >= 8 ? UINT64_MAX : ((uint64_t)1 << (8 * width)) - 1;
}

static bool check_record(checker *c, lsc_term *t) {
    bool values = false;
    for (lsc_item *i = t->items; i != NULL; i = i->next) {
        values |= i->kind == LSC_I_FIELD || i->kind == LSC_I_LET;
    }
    lsc_type *rt = NULL;
    if (values) {
        rt = t == c->here.decl->term && c->here.decl->shell != NULL
           ? c->here.decl->shell : new_aggregate(c, t->pos, LSC_TY_RECORD, c->here.context);
        if (rt == NULL) {
            return false;
        }
    }
    scope s = { .up = c->here.scope, .kind = SCOPE_RECORD, .type = rt };
    c->here.scope = &s;
    lsc_bytes outer = c->here.context;
    for (lsc_item *i = t->items; i != NULL && !c->failed; i = i->next) {
        s.at = i;
        switch ((lsc_item_kind)i->kind) {
        case LSC_I_FIELD:
            if (!member_name_ok(c, i->pos, i->name)) break;
            c->here.context = join(c, i->pos, rt->name, i->name);
            if (!check_term(c, i->term)) break;
            c->here.context = outer;
            if (i->term->type == NULL) {
                fail(c, i->pos, i->name.length, message(c, "%n holds a term with no value, so it would hold nothing", i->name));
                break;
            }
            i->member = add_member(c, rt, i->pos, i->name, i->term->type, false, "field or let");
            break;
        case LSC_I_TERM:
            check_term(c, i->term);
            break;
        case LSC_I_LET:
            if (!member_name_ok(c, i->pos, i->name)) break;
            c->here.context = join(c, i->pos, rt->name, i->name);
            if (!check_expr(c, i->expr)) break;
            c->here.context = outer;
            settle(c, i->expr);
            i->member = add_member(c, rt, i->pos, i->name, i->expr->type, true, "field or let");
            break;
        case LSC_I_CHECK:
            if (!check_expr(c, i->expr) || !want(c, i->expr, c->t_bool, "a check")) break;
            if (i->name.length > 0) {
                lsc_name *n = allocate(c, i->pos, sizeof *n);
                if (n == NULL) break;
                *n = (lsc_name){ NULL, i->pos, i->name };
                lsc_name *old = put(c, &c->checks, i->name, n, i->pos);
                if (old != NULL) {
                    fail_note(c, i->pos, i->name.length, message(c, "a second check named %n in this format", i->name),
                              old->pos, old->name.length, "the first is here");
                    break;
                }
                if (c->checks_last == NULL) c->program->checks = n; else c->checks_last->next = n;
                c->checks_last = n;
            }
            break;
        }
    }
    c->here.context = outer;
    c->here.scope = s.up;
    if (c->failed) {
        return false;
    }
    /* An optional field x is has_x and x in C. */
    for (lsc_member *m = rt != NULL ? rt->members : NULL; m != NULL; m = m->next) {
        if (m->type->kind == LSC_TY_OPTIONAL && m->name.length < 250) {
            uint8_t buffer[256] = "has_";
            for (uint32_t k = 0; k < m->name.length; k++) buffer[4 + k] = m->name.data[k];
            lsc_member *other = member_of(rt, (lsc_bytes){ buffer, m->name.length + 4 });
            if (other != NULL) {
                return fail_note(c, other->pos, other->name.length,
                                 message(c, "%n is the C name of whether %n is present: choose another", other->name, m->name),
                                 m->pos, m->name.length, "the optional field is here");
            }
        }
    }
    t->value_kind = rt != NULL ? LSC_KIND_VALUE : LSC_KIND_VOID;
    t->type = rt;
    return true;
}

typedef struct {
    uint64_t  value;
    lsc_bytes bytes;
    lsc_expr *expr;
} key;

/* Keys ordered by value, then by place in the source. */
static int key_order(const key *a, const key *b, bool spans) {
    if (spans) {
        uint32_t n = a->bytes.length < b->bytes.length ? a->bytes.length : b->bytes.length;
        for (uint32_t i = 0; i < n; i++) {
            if (a->bytes.data[i] != b->bytes.data[i]) return a->bytes.data[i] < b->bytes.data[i] ? -1 : 1;
        }
        if (a->bytes.length != b->bytes.length) return a->bytes.length < b->bytes.length ? -1 : 1;
    } else if (a->value != b->value) {
        return a->value < b->value ? -1 : 1;
    }
    return a->expr->pos.offset < b->expr->pos.offset ? -1 : a->expr->pos.offset > b->expr->pos.offset;
}

/* Bottom-up merge sort, with no recursion. */
static void sort_keys(key *keys, key *spare, uint32_t n, bool spans) {
    for (uint32_t width = 1; width < n; width *= 2) {
        for (uint32_t lo = 0; lo < n; lo += 2 * width) {
            uint32_t mid = lo + width < n ? lo + width : n;
            uint32_t hi = lo + 2 * width < n ? lo + 2 * width : n;
            uint32_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) spare[k++] = key_order(&keys[j], &keys[i], spans) < 0 ? keys[j++] : keys[i++];
            while (i < mid) spare[k++] = keys[i++];
            while (j < hi) spare[k++] = keys[j++];
        }
        for (uint32_t i = 0; i < n; i++) keys[i] = spare[i];
    }
}

static bool check_variant(checker *c, lsc_term *t) {
    lsc_type *vt = t == c->here.decl->term && c->here.decl->shell != NULL
                 ? c->here.decl->shell : new_aggregate(c, t->pos, LSC_TY_VARIANT, c->here.context);
    if (vt == NULL) {
        return false;
    }
    lsc_type *subject = NULL;
    uint32_t key_count = 0;
    if (t->kind == LSC_T_MATCH) {
        if (!check_expr(c, t->expr)) {
            return false;
        }
        settle(c, t->expr);
        subject = t->expr->type;
        if (!is_comparable(subject)) {
            return fail(c, t->expr->pos, 1, message(c, "match decides by an integer, a bool or a span, not %s", type_text(subject)));
        }
        for (lsc_arm *a = t->arms; a != NULL; a = a->next) {
            for (lsc_expr_list *k = a->keys; k != NULL; k = k->next) key_count++;
        }
    }
    key *keys = NULL, *spare = NULL;
    if (key_count > 0 && ((keys = allocate(c, t->pos, (size_t)key_count * sizeof *keys)) == NULL ||
                          (spare = allocate(c, t->pos, (size_t)key_count * sizeof *spare)) == NULL)) {
        return false;
    }
    uint32_t n = 0;
    const lsc_arm *wildcard = NULL;
    lsc_bytes outer = c->here.context;
    for (lsc_arm *a = t->arms; a != NULL; a = a->next) {
        if (t->kind == LSC_T_MATCH && a->keys == NULL) {
            if (wildcard != NULL) {
                return fail_note(c, a->pos, 1, "a second _ arm", wildcard->pos, 1, "the first is here");
            }
            wildcard = a;
        }
        for (lsc_expr_list *k = a->keys; k != NULL; k = k->next) {
            if (!check_expr(c, k->expr) || !want(c, k->expr, subject, "a key")) {
                return false;
            }
            if (!k->expr->is_const) {
                return fail(c, k->expr->pos, 1, "a match's key is a constant: a literal, a const or an enum member");
            }
            keys[n++] = (key){ k->expr->folded, k->expr->bytes, k->expr };
        }
        if (!member_name_ok(c, a->pos, a->tag)) {
            return false;
        }
        if (same_text(a->tag, "tag")) {
            return fail(c, a->pos, 3, "tag is the C name of the field that says which arm a variant holds: choose another");
        }
        c->here.context = join(c, a->pos, vt->name, a->tag);
        bool ok = check_term(c, a->term);
        c->here.context = outer;
        if (!ok || add_member(c, vt, a->pos, a->tag, a->term->type, false, "tag") == NULL) {
            return false;
        }
    }
    if (n > 1) {
        bool spans = subject->kind == LSC_TY_SPAN;
        sort_keys(keys, spare, n, spans);
        for (uint32_t i = 1; i < n; i++) {
            key a = keys[i - 1], b = keys[i];
            if (spans ? same(a.bytes, b.bytes) : a.value == b.value) {
                return fail_note(c, b.expr->pos, 1, "two arms with the same key", a.expr->pos, 1, "the other is here");
            }
        }
    }
    t->value_kind = LSC_KIND_VALUE;
    t->type = vt;
    return true;
}

static bool check_term(checker *c, lsc_term *t) {
    if (c->failed) {
        return false;
    }
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_STRING:
    case LSC_T_END:
    case LSC_T_EMPTY:
        t->value_kind = LSC_KIND_VOID;
        return true;

    case LSC_T_CLASS:
        t->value_kind = LSC_KIND_TEXT;
        t->type = c->t_span;
        return true;

    case LSC_T_REF: {
        lsc_decl *d = get(&c->globals, t->name);
        if (d == NULL) {
            return fail(c, t->pos, t->name.length, message(c, "unknown name %n", t->name));
        }
        t->decl = d;
        switch ((lsc_decl_kind)d->kind) {
        case LSC_D_CLASS:
            if (t->args != NULL) {
                return fail(c, t->pos, t->name.length, message(c, "%n is a class, which takes no arguments", t->name));
            }
            t->value_kind = LSC_KIND_TEXT;
            t->type = c->t_span;
            return true;
        case LSC_D_RULE:
            return check_args(c, t->pos, t->name, d, t->args) && rule_value(c, t, d);
        case LSC_D_UNIT:
            return fail(c, t->pos, t->name.length,
                        message(c, "%n is a unit: a protocol or ls_parse parses units, and a term names a rule or a class", t->name));
        case LSC_D_CONST:
            return fail(c, t->pos, t->name.length, message(c, "%n is a const, not a rule or a class", t->name));
        case LSC_D_ENUM:
            return fail(c, t->pos, t->name.length, message(c, "%n is an enum, not a rule or a class", t->name));
        default:
            return fail(c, t->pos, t->name.length, message(c, "%n is a protocol, not a rule or a class", t->name));
        }
    }

    case LSC_T_NUMBER:
        if (t->number.order == LSC_ORDER_RUNTIME &&
            (!check_expr(c, t->expr) || !want(c, t->expr, c->t_u64, "a byte order, order.little or order.big,"))) {
            return false;
        }
        t->value_kind = LSC_KIND_VALUE;
        t->type = t->number.format == LSC_NUMBER_FLOAT ? c->t_float[t->number.width]
                : c->t_int[t->number.format == LSC_NUMBER_SIGNED][t->number.width];
        return true;

    case LSC_T_DIGITS:
        if (!check_quant(c, &t->quant)) {
            return false;
        }
        t->value_kind = LSC_KIND_VALUE;
        t->type = c->t_u64;
        return true;

    case LSC_T_BYTES:
        if (t->count != NULL && (!check_expr(c, t->count) || !want(c, t->count, c->t_u64, "a count of bytes"))) {
            return false;
        }
        if (t->delims != NULL && !check_delims(c, t->delims)) {
            return false;
        }
        t->value_kind = LSC_KIND_VALUE;
        t->type = c->t_span;
        return true;

    case LSC_T_RECORD:
        return check_record(c, t);

    case LSC_T_CHOICE:
    case LSC_T_MATCH:
        return check_variant(c, t);

    case LSC_T_SEQ: {
        lsc_term *value = NULL;
        bool text = false;
        for (lsc_term *s = t->terms; s != NULL; s = s->next) {
            if (!check_term(c, s)) {
                return false;
            }
            if (s->value_kind == LSC_KIND_VALUE) {
                if (value != NULL) {
                    return fail_note(c, s->pos, 1, "a sequence with two values: give each a name in a record",
                                     value->pos, 1, "the first is here");
                }
                value = s;
            }
            text |= s->value_kind == LSC_KIND_TEXT || s->value_kind == LSC_KIND_PRESENCE;
        }
        if (value != NULL) {
            t->value_kind = LSC_KIND_VALUE;
            t->type = value->type;
        } else {
            t->value_kind = text ? LSC_KIND_TEXT : LSC_KIND_VOID;
            t->type = text ? c->t_span : NULL;
        }
        return true;
    }

    case LSC_T_ALT: {
        lsc_term *value = NULL, *plain = NULL;
        for (lsc_term *s = t->terms; s != NULL; s = s->next) {
            if (!check_term(c, s)) {
                return false;
            }
            if (s->value_kind == LSC_KIND_VALUE) {
                if (value != NULL && value->type != s->type) {
                    const char *a = type_text(value->type), *b = type_text(s->type);
                    return fail_note(c, s->pos, 1,
                                     a == b ? message(c, "alternatives of two types, %s and another: tell them apart with a choice", a)
                                            : message(c, "alternatives of two types, %s and %s: tell them apart with a choice", a, b),
                                     value->pos, 1, "the other is here");
                }
                value = value != NULL ? value : s;
            } else if (plain == NULL) {
                plain = s;
            }
            if (value != NULL && plain != NULL) {
                lsc_term *later = value->pos.offset > plain->pos.offset ? value : plain;
                lsc_term *earlier = later == value ? plain : value;
                return fail_note(c, later->pos, 1, "alternatives with a value and without one: tell them apart with a choice",
                                 earlier->pos, 1, "the other is here");
            }
        }
        t->value_kind = value != NULL ? LSC_KIND_VALUE : LSC_KIND_TEXT;
        t->type = value != NULL ? value->type : c->t_span;
        return true;
    }

    case LSC_T_REPEAT:
    case LSC_T_SEP: {
        if (!check_term(c, t->body) || (t->sep != NULL && !check_term(c, t->sep)) || !check_quant(c, &t->quant)) {
            return false;
        }
        uint8_t k = t->body->value_kind;
        if (k == LSC_KIND_VALUE) {
            t->value_kind = LSC_KIND_VALUE;
            t->type = t->kind == LSC_T_REPEAT && t->quant.kind == LSC_Q_OPTIONAL
                    ? optional_of(c, t->body->type, t->pos) : list_of(c, t->body->type, t->pos);
            return t->type != NULL;
        }
        t->value_kind = t->kind == LSC_T_REPEAT && t->quant.kind == LSC_Q_OPTIONAL && k == LSC_KIND_VOID
                      ? LSC_KIND_PRESENCE : LSC_KIND_TEXT;
        t->type = held(c, t->value_kind, NULL);
        return true;
    }

    case LSC_T_IF: {
        if (!check_expr(c, t->expr) || !want(c, t->expr, c->t_bool, "an if's condition") || !check_term(c, t->body)) {
            return false;
        }
        lsc_type *h = t->body->type;
        t->value_kind = LSC_KIND_VALUE;
        t->type = h == NULL ? c->t_bool : optional_of(c, h, t->pos);
        return t->type != NULL;
    }

    case LSC_T_SIZED:
    case LSC_T_IN:
        if (t->kind == LSC_T_SIZED) {
            uint64_t most = width_max(t->number.width);
            lsc_expr *bounds[2] = { t->min, t->max };
            for (int i = 0; i < 2; i++) {
                if (bounds[i] != NULL && !want_fixed(c, bounds[i], "a length's bound")) {
                    return false;
                }
                if (bounds[i] != NULL && bounds[i]->is_const && bounds[i]->folded > most) {
                    return fail(c, bounds[i]->pos, 1, "a bound over what the length's type holds");
                }
            }
            if (t->min != NULL && t->min->is_const && t->max->is_const && t->min->folded > t->max->folded) {
                return fail(c, t->max->pos, 1, "a range whose maximum is below its minimum");
            }
        } else if (t->count != NULL) {
            if (!check_expr(c, t->count) || !want(c, t->count, c->t_u64, "a region's length")) {
                return false;
            }
        } else if (!check_delims(c, t->delims)) {
            return false;
        }
        if (!check_term(c, t->body)) {
            return false;
        }
        t->value_kind = t->body->value_kind == LSC_KIND_VOID ? LSC_KIND_VOID : LSC_KIND_VALUE;
        t->type = t->body->type;
        return true;

    case LSC_T_SPAN:
        if (!check_term(c, t->body)) {
            return false;
        }
        t->value_kind = LSC_KIND_VALUE;
        t->type = c->t_span;
        return true;

    case LSC_T_SKIP:
        if (!check_term(c, t->body)) {
            return false;
        }
        t->value_kind = LSC_KIND_VOID;
        return true;

    case LSC_T_PAD:
        if (!check_expr(c, t->count) || !want(c, t->count, c->t_u64, "pad's multiple")) {
            return false;
        }
        if (t->count->is_const && t->count->folded == 0) {
            return fail(c, t->count->pos, 1, "pad to a multiple of 0");
        }
        t->value_kind = LSC_KIND_VOID;
        return true;
    }
    return fail(c, t->pos, 1, "a term lsc doesn't know");
}

/* The kind of `t` from the kinds its rules have now, for a group of rules
 * that refer to each other. Errors wait for check_term. */
static uint8_t kind_of(const lsc_term *t, const table *globals) {
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_STRING: case LSC_T_END: case LSC_T_EMPTY: case LSC_T_SKIP: case LSC_T_PAD:
        return LSC_KIND_VOID;
    case LSC_T_CLASS:
        return LSC_KIND_TEXT;
    case LSC_T_REF: {
        const lsc_decl *d = get(globals, t->name);
        if (d == NULL || d->kind != LSC_D_RULE) {
            return d != NULL && d->kind == LSC_D_CLASS ? LSC_KIND_TEXT : LSC_KIND_VOID;
        }
        return d->value_kind != 0 ? d->value_kind : LSC_KIND_VOID;
    }
    case LSC_T_RECORD:
        for (const lsc_item *i = t->items; i != NULL; i = i->next) {
            if (i->kind == LSC_I_FIELD || i->kind == LSC_I_LET) return LSC_KIND_VALUE;
        }
        return LSC_KIND_VOID;
    case LSC_T_SEQ: {
        uint8_t k = LSC_KIND_VOID;
        for (const lsc_term *s = t->terms; s != NULL; s = s->next) {
            uint8_t sk = kind_of(s, globals);
            if (sk == LSC_KIND_VALUE) return LSC_KIND_VALUE;
            if (sk != LSC_KIND_VOID) k = LSC_KIND_TEXT;
        }
        return k;
    }
    case LSC_T_ALT:
        for (const lsc_term *s = t->terms; s != NULL; s = s->next) {
            if (kind_of(s, globals) == LSC_KIND_VALUE) return LSC_KIND_VALUE;
        }
        return LSC_KIND_TEXT;
    case LSC_T_REPEAT:
    case LSC_T_SEP: {
        uint8_t k = kind_of(t->body, globals);
        if (k == LSC_KIND_VALUE) return LSC_KIND_VALUE;
        return t->kind == LSC_T_REPEAT && t->quant.kind == LSC_Q_OPTIONAL && k == LSC_KIND_VOID
             ? LSC_KIND_PRESENCE : LSC_KIND_TEXT;
    }
    case LSC_T_SIZED:
    case LSC_T_IN:
        return kind_of(t->body, globals) == LSC_KIND_VOID ? LSC_KIND_VOID : LSC_KIND_VALUE;
    default:
        return LSC_KIND_VALUE;
    }
}

/* --- Protocols --------------------------------------------------------------------- */

static bool check_block(checker *c, lsc_stmt *list);

static bool bind(checker *c, lsc_stmt *s, lsc_type *type, bool is_var) {
    for (scope *open = c->here.scope; open != NULL; open = open->up) {
        binding *old = open->kind == SCOPE_BLOCK ? get(&open->names, s->name) : NULL;
        if (old != NULL) {
            return fail_note(c, s->pos, s->name.length, message(c, "%n is bound already, in a block that's still open", s->name),
                             old->pos, old->name.length, "it's bound here");
        }
    }
    lsc_param *p = get(&c->here.params, s->name);
    if (p != NULL) {
        return fail_note(c, s->pos, s->name.length, message(c, "%n is a parameter's name", s->name),
                         p->pos, p->name.length, "the parameter is here");
    }
    binding *b = allocate(c, s->pos, sizeof *b);
    if (b == NULL) {
        return false;
    }
    *b = (binding){ s->name, s->pos, type, is_var };
    put(c, &c->here.scope->names, s->name, b, s->pos);
    return !c->failed;
}

/* The unit or protocol a statement names. */
static lsc_decl *target(checker *c, lsc_stmt *s, lsc_decl_kind kind) {
    lsc_decl *d = get(&c->globals, s->target);
    if (d == NULL) {
        fail(c, s->pos, 1, message(c, "unknown name %n", s->target));
        return NULL;
    }
    if (d->kind != kind) {
        fail(c, s->pos, 1, kind == LSC_D_UNIT ? message(c, "%n isn't a unit: a protocol parses units", s->target)
                                              : message(c, "%n isn't a protocol: run runs a protocol", s->target));
        return NULL;
    }
    return d;
}

static bool written_before(const lsc_name *a, const lsc_name *b) {
    return a->pos.file != b->pos.file ? a->pos.file < b->pos.file : a->pos.offset < b->pos.offset;
}

/* A signal, once per name, at the place it's first written: the checker
 * meets protocols in the order they depend on each other, not as written. */
static bool add_signal(checker *c, lsc_stmt *s) {
    lsc_name *n = allocate(c, s->pos, sizeof *n);
    if (n == NULL) {
        return false;
    }
    *n = (lsc_name){ NULL, s->pos, s->name };
    lsc_name *old = put(c, &c->signals, s->name, n, s->pos);
    if (old != NULL) {
        if (written_before(n, old)) old->pos = n->pos;
    } else if (!c->failed) {
        if (c->signals_last == NULL) c->program->signals = n; else c->signals_last->next = n;
        c->signals_last = n;
    }
    return !c->failed;
}

static bool check_stmt(checker *c, lsc_stmt *s) {
    lsc_decl *d;
    switch ((lsc_stmt_kind)s->kind) {
    case LSC_S_LET:
        if ((d = target(c, s, LSC_D_UNIT)) == NULL || !check_args(c, s->pos, s->target, d, s->args)) {
            return false;
        }
        if (s->count != NULL && (!check_expr(c, s->count) || !want(c, s->count, c->t_u64, "a region's length"))) {
            return false;
        }
        s->decl = d;
        return bind(c, s, d->type, false);
    case LSC_S_SKIP:
        if ((d = target(c, s, LSC_D_UNIT)) == NULL) {
            return false;
        }
        s->decl = d;
        return check_args(c, s->pos, s->target, d, s->args);
    case LSC_S_RUN:
        if ((d = target(c, s, LSC_D_PROTOCOL)) == NULL || !check_args(c, s->pos, s->target, d, s->args)) {
            return false;
        }
        s->decl = d;
        return s->delims == NULL || check_delims(c, s->delims);
    case LSC_S_SKIP_UNTIL:
    case LSC_S_DATA_UNTIL:
        return check_delims(c, s->delims);
    case LSC_S_DELIVER: {
        found f = lookup(c, s->name);
        if (f.binding == NULL || f.binding->is_var) {
            return fail(c, s->pos, 7, message(c, "deliver takes a unit bound by let in a block that's still open, and %n isn't", s->name));
        }
        return true;
    }
    case LSC_S_DATA:
        return check_expr(c, s->expr) && want(c, s->expr, c->t_u64, "data's length");
    case LSC_S_DATA_TO_END:
    case LSC_S_SKIP_TO_END:
    case LSC_S_END:
        return true;
    case LSC_S_SIGNAL:
        return add_signal(c, s);
    case LSC_S_ALIGN:
        if (!check_expr(c, s->expr) || !want(c, s->expr, c->t_u64, "align's multiple")) {
            return false;
        }
        if (s->expr->is_const && s->expr->folded == 0) {
            return fail(c, s->expr->pos, 1, "align to a multiple of 0");
        }
        return true;
    case LSC_S_CHECK:
        if (!check_expr(c, s->expr) || !want(c, s->expr, c->t_bool, "a check")) {
            return false;
        }
        if (s->name.length > 0) {
            lsc_name *n = allocate(c, s->pos, sizeof *n);
            if (n == NULL) return false;
            *n = (lsc_name){ NULL, s->pos, s->name };
            lsc_name *old = put(c, &c->checks, s->name, n, s->pos);
            if (old != NULL) {
                return fail_note(c, s->pos, 5, message(c, "a second check named %n in this format", s->name),
                                 old->pos, old->name.length, "the first is here");
            }
            if (c->checks_last == NULL) c->program->checks = n; else c->checks_last->next = n;
            c->checks_last = n;
        }
        return !c->failed;
    case LSC_S_VAR:
        if (!check_expr(c, s->expr)) {
            return false;
        }
        settle(c, s->expr);
        return bind(c, s, s->expr->type, true);
    case LSC_S_ASSIGN: {
        found f = lookup(c, s->name);
        if (f.binding == NULL || !f.binding->is_var) {
            return fail(c, s->pos, s->name.length, message(c, "%n isn't a var: only a var takes a new value", s->name));
        }
        return check_expr(c, s->expr) && want(c, s->expr, f.binding->type, "the new value");
    }
    case LSC_S_IF:
    case LSC_S_WHILE:
        if (!check_expr(c, s->expr) || !want(c, s->expr, c->t_bool, "a condition")) {
            return false;
        }
        if (s->kind == LSC_S_WHILE) c->here.loops++;
        if (!check_block(c, s->body)) return false;
        if (s->kind == LSC_S_WHILE) c->here.loops--;
        return s->orelse == NULL || check_block(c, s->orelse);
    case LSC_S_LOOP:
        c->here.loops++;
        if (!check_block(c, s->body)) return false;
        c->here.loops--;
        return true;
    case LSC_S_BREAK:
        if (c->here.loops == 0) {
            return fail(c, s->pos, 5, "break outside a loop or while");
        }
        return true;
    }
    return fail(c, s->pos, 1, "a statement lsc doesn't know");
}

static bool check_block(checker *c, lsc_stmt *list) {
    scope s = { .up = c->here.scope, .kind = SCOPE_BLOCK };
    c->here.scope = &s;
    for (lsc_stmt *st = list; st != NULL && check_stmt(c, st); st = st->next) {
    }
    c->here.scope = s.up;
    return !c->failed;
}

/* --- Declarations ------------------------------------------------------------------ */

static bool check_params(checker *c, lsc_decl *d) {
    for (lsc_param *p = d->params; p != NULL; p = p->next) {
        p->value_type = p->type == LSC_TYPE_U64 ? c->t_u64 : p->type == LSC_TYPE_I64 ? c->t_i64
                      : p->type == LSC_TYPE_BOOL ? c->t_bool : c->t_span;
        lsc_param *old = put(c, &c->here.params, p->name, p, p->pos);
        if (old != NULL) {
            return fail_note(c, p->pos, p->name.length, message(c, "a second parameter named %n", p->name),
                             old->pos, old->name.length, "the first is here");
        }
    }
    return !c->failed;
}

/* A rule's or unit's record or variant, named after it, when its term is
 * one: made before the term is checked, so the rules that hold it know it. */
static bool make_shell(checker *c, lsc_decl *d) {
    if (d->shell != NULL || d->term == NULL) {
        return true;
    }
    lsc_term *t = d->term;
    bool values = t->kind == LSC_T_CHOICE || t->kind == LSC_T_MATCH;
    for (lsc_item *i = t->kind == LSC_T_RECORD ? t->items : NULL; i != NULL; i = i->next) {
        values |= i->kind == LSC_I_FIELD || i->kind == LSC_I_LET;
    }
    if (values && (d->shell = new_aggregate(c, d->pos, t->kind == LSC_T_RECORD ? LSC_TY_RECORD : LSC_TY_VARIANT, d->name)) != NULL) {
        d->shell->owner = d;
    }
    return !c->failed;
}

/* The recursive rule a unit reaches through the rules it names, if any. */
static lsc_decl *reaches(checker *c, lsc_decl *d) {
    for (uint32_t i = 0; i < d->dep_count; i++) {
        lsc_decl *r = c->reached[d->deps[i]->index];
        if (r != NULL) {
            return r;
        }
    }
    return NULL;
}

static bool check_decl(checker *c, lsc_decl *d) {
    d->state = CHECKING;
    c->here = (place){ .decl = d, .context = d->name };
    switch ((lsc_decl_kind)d->kind) {
    case LSC_D_IMPORT:
        break;
    case LSC_D_CONST:
        if (check_expr(c, d->expr) && !d->expr->is_const) {
            fail(c, d->expr->pos, 1, "a const's value must be constant: literals, consts and enum members");
        }
        break;
    case LSC_D_ENUM: {
        members *index = allocate(c, d->pos, sizeof *index);
        if (index == NULL) break;
        d->lookup = index;
        for (lsc_enum_member *m = d->members; m != NULL && !c->failed; m = m->next) {
            lsc_enum_member *old = put(c, &index->names, m->name, m, m->pos);
            if (old != NULL) {
                fail_note(c, m->pos, m->name.length, message(c, "a second member named %n", m->name),
                          old->pos, old->name.length, "the first is here");
                break;
            }
            if (!want_const(c, m->value, "an enum member's value")) break;
            if (m->value->folded > width_max(d->width)) {
                fail(c, m->value->pos, 1, "a value over what the enum's width holds");
            }
        }
        break;
    }
    case LSC_D_CLASS: {
        /* a + b - c is a chain to the left, with a class or a name on each
         * right, as deep as the parser let it be. */
        const lsc_class_expr *spine[LSC_MAX_NESTING + 1];
        int n = 0;
        const lsc_class_expr *k = d->class;
        while (k->kind == LSC_C_UNION || k->kind == LSC_C_DIFFERENCE) {
            if (n == LSC_MAX_NESTING + 1) {
                fail(c, k->pos, 1, "a class nested too deeply");
                break;
            }
            spine[n++] = k;
            k = k->a;
        }
        lsc_byteset result;
        for (int i = n; i >= 0 && !c->failed; i--) {
            const lsc_class_expr *atom = i == n ? k : spine[i]->b;
            lsc_byteset set = atom->set;
            if (atom->kind == LSC_C_NAME) {
                lsc_decl *named = get(&c->globals, atom->name);
                if (named == NULL || named->kind != LSC_D_CLASS) {
                    fail(c, atom->pos, atom->name.length, named == NULL ? message(c, "unknown name %n", atom->name)
                                                                        : message(c, "%n isn't a class", atom->name));
                    break;
                }
                set = named->set;
            }
            for (int w = 0; w < 4; w++) {
                result.bits[w] = i == n ? set.bits[w]
                               : spine[i]->kind == LSC_C_UNION ? result.bits[w] | set.bits[w]
                               : result.bits[w] & ~set.bits[w];
            }
        }
        if (!c->failed) {
            d->set = result;
            if ((result.bits[0] | result.bits[1] | result.bits[2] | result.bits[3]) == 0) {
                fail(c, d->pos, d->name.length, "a class of no bytes, which matches nothing");
            }
        }
        break;
    }
    case LSC_D_RULE:
    case LSC_D_UNIT: {
        uint8_t provisional = d->value_kind;
        if (!check_params(c, d)) break;
        if (d->kind == LSC_D_UNIT) {
            if (!want_const(c, d->expr, "a unit's limit")) break;
            if (d->expr->folded == 0) {
                fail(c, d->expr->pos, 1, "a unit's limit is at least one byte");
                break;
            }
            if (d->depth != NULL && !want_const(c, d->depth, "a depth")) break;
            if (d->depth != NULL && d->depth->folded == 0) {
                fail(c, d->depth->pos, 1, "a depth of 0, which no rule fits in");
                break;
            }
        }
        if (!make_shell(c, d) || !check_term(c, d->term)) break;
        d->value_kind = d->term->value_kind;
        d->type = d->term->type;
        if (d->recursive && provisional != d->value_kind) {
            fail(c, d->pos, d->name.length, "lsc's kinds disagree here: a bug in lsc");
            break;
        }
        if (d->kind == LSC_D_UNIT && d->depth == NULL) {
            lsc_decl *r = reaches(c, d);
            if (r != NULL) {
                fail_note(c, d->pos, d->name.length,
                          message(c, "unit %n reaches %n, a rule that reaches itself, so it needs a depth: unit %n limit N depth D",
                                  d->name, r->name, d->name),
                          r->pos, r->name.length, "the rule is here");
            }
        }
        break;
    }
    case LSC_D_PROTOCOL:
        if (!check_params(c, d)) break;
        if (d->depth != NULL && !want_const(c, d->depth, "a depth")) break;
        if (d->depth != NULL && d->depth->folded == 0) {
            fail(c, d->depth->pos, 1, "a depth of 0, which no protocol fits in");
            break;
        }
        if (d->recursive && d->depth == NULL) {
            fail(c, d->pos, d->name.length,
                 message(c, "protocol %n can run itself, so it needs a depth: protocol %n depth D", d->name, d->name));
            break;
        }
        check_block(c, d->body);
        break;
    }
    if (c->failed) {
        return false;
    }
    d->state = CHECKED;
    if (d->kind == LSC_D_RULE) {
        c->reached[d->index] = d->recursive ? d : reaches(c, d);
    }
    return true;
}

/* --- Groups -------------------------------------------------------------------------- */

static bool refers_to_itself(const lsc_decl *d) {
    for (uint32_t i = 0; i < d->dep_count; i++) {
        if (d->deps[i] == d) {
            return true;
        }
    }
    return false;
}

/* Check a group of declarations that refer to each other, or one that refers
 * to none of its own group: whatever they name outside it is checked. */
static bool check_group(checker *c, lsc_decl **group, uint32_t n) {
    if (n == 1 && !refers_to_itself(group[0])) {
        return group[0]->pos.file == PREDEFINED || check_decl(c, group[0]);
    }
    for (uint32_t i = 0; i < n; i++) {
        lsc_decl *d = group[i];
        if (d->kind != group[0]->kind || (d->kind != LSC_D_RULE && d->kind != LSC_D_PROTOCOL)) {
            lsc_decl *first = group[0];
            return fail(c, first->pos, first->name.length, message(c, "%n is defined in terms of itself", first->name));
        }
        d->recursive = true;
    }
    if (group[0]->kind == LSC_D_RULE) {
        /* Shells first, and a rule that is another rule's name takes that
         * one's shell, along the whole chain of names: each rule is walked
         * from once. Then each rule's kind from the others', until none
         * changes: kinds only grow, void to presence to text to value. */
        for (uint32_t i = 0; i < n; i++) {
            if (!make_shell(c, group[i])) return false;
        }
        for (uint32_t i = 0; i < n; i++) {
            lsc_decl *end = group[i];
            while (end->shell == NULL && !c->walked[end->index] && end->term->kind == LSC_T_REF) {
                c->walked[end->index] = true;
                lsc_decl *next = get(&c->globals, end->term->name);
                if (next == NULL || next->kind != LSC_D_RULE || !next->recursive) break;
                end = next;
            }
            for (lsc_decl *d = group[i]; d != end && d->shell == NULL && d->term->kind == LSC_T_REF;
                 d = get(&c->globals, d->term->name)) {
                d->shell = end->shell;
            }
        }
        for (uint32_t i = 0; i < n; i++) {
            group[i]->value_kind = group[i]->shell != NULL ? LSC_KIND_VALUE : LSC_KIND_VOID;
        }
        bool changed = true;
        while (changed) {
            changed = false;
            for (uint32_t i = 0; i < n; i++) {
                uint8_t k = kind_of(group[i]->term, &c->globals);
                if (k > group[i]->value_kind) {
                    group[i]->value_kind = k;
                    changed = true;
                }
            }
        }
    }
    c->pending = NULL;
    for (uint32_t i = 0; i < n; i++) {
        if (group[i]->state == UNCHECKED && !check_decl(c, group[i])) {
            return false;
        }
    }
    /* The calls inside the group, now that each rule knows which of its
     * parameters need constants: a call can make its caller's need them too. */
    bool marked = true;
    while (marked) {
        marked = false;
        for (pending *q = c->pending; q != NULL; q = q->next) {
            lsc_expr_list *a = q->args;
            for (lsc_param *p = q->callee->params; p != NULL; p = p->next, a = a->next) {
                if (!p->is_const) continue;
                if (!a->expr->is_fixed) {
                    return fail(c, a->expr->pos, 1,
                                message(c, "%n's %n is a range bound or the like, so its argument must be constant",
                                        q->callee->name, p->name));
                }
                marked |= mark_params(a->expr);
            }
        }
    }
    c->pending = NULL;
    return true;
}

/* Tarjan's strongly connected components, with a stack of its own. Each
 * group comes after every group it names. */
static bool check_in_order(checker *c) {
    uint32_t n = c->program->decl_count;
    lsc_pos none = { PREDEFINED, 0 };
    uint32_t *number = allocate(c, none, (size_t)n * sizeof *number);
    uint32_t *low = allocate(c, none, (size_t)n * sizeof *low);
    bool *stacked = allocate(c, none, (size_t)n * sizeof *stacked);
    uint32_t *stack = allocate(c, none, (size_t)n * sizeof *stack);
    struct frame { uint32_t v, edge; } *calls = allocate(c, none, (size_t)n * sizeof *calls);
    lsc_decl **group = allocate(c, none, (size_t)n * sizeof *group);
    lsc_decl **spare = allocate(c, none, (size_t)n * sizeof *spare);
    if (c->failed) {
        return false;
    }
    lsc_decl **decls = c->program->decls;
    uint32_t next = 1, sp = 0;
    for (uint32_t root = 0; root < n; root++) {
        if (number[root] != 0) {
            continue;
        }
        uint32_t cp = 0;
        number[root] = low[root] = next++;
        stack[sp++] = root;
        stacked[root] = true;
        calls[cp++] = (struct frame){ root, 0 };
        while (cp > 0) {
            struct frame *f = &calls[cp - 1];
            uint32_t v = f->v;
            if (f->edge < decls[v]->dep_count) {
                uint32_t w = decls[v]->deps[f->edge++]->index;
                if (number[w] == 0) {
                    number[w] = low[w] = next++;
                    stack[sp++] = w;
                    stacked[w] = true;
                    calls[cp++] = (struct frame){ w, 0 };
                } else if (stacked[w] && number[w] < low[v]) {
                    low[v] = number[w];
                }
                continue;
            }
            if (low[v] == number[v]) {
                uint32_t size = 0, w;
                do {
                    w = stack[--sp];
                    stacked[w] = false;
                    group[size++] = decls[w];
                } while (w != v);
                /* In the order written, so the first error is the first one. */
                for (uint32_t width = 1; width < size; width *= 2) {
                    for (uint32_t lo = 0; lo < size; lo += 2 * width) {
                        uint32_t mid = lo + width < size ? lo + width : size;
                        uint32_t hi = lo + 2 * width < size ? lo + 2 * width : size;
                        uint32_t i = lo, j = mid, k = lo;
                        while (i < mid && j < hi) spare[k++] = group[j]->index < group[i]->index ? group[j++] : group[i++];
                        while (i < mid) spare[k++] = group[i++];
                        while (j < hi) spare[k++] = group[j++];
                    }
                    for (uint32_t i = 0; i < size; i++) group[i] = spare[i];
                }
                if (!check_group(c, group, size)) {
                    return false;
                }
            }
            cp--;
            if (cp > 0 && low[v] < low[calls[cp - 1].v]) {
                low[calls[cp - 1].v] = low[v];
            }
        }
    }
    return true;
}

/* --- The program ---------------------------------------------------------------------- */

static lsc_name *merge_names(lsc_name *a, lsc_name *b) {
    lsc_name head = { 0 }, *tail = &head;
    while (a != NULL && b != NULL) {
        if (written_before(b, a)) {
            tail->next = b;
            b = b->next;
        } else {
            tail->next = a;
            a = a->next;
        }
        tail = tail->next;
    }
    tail->next = a != NULL ? a : b;
    return head.next;
}

/* Checks and signals in the order written, which the header's enums keep:
 * the checker meets them in the order it checks declarations. A merge sort
 * of the list, by bins of 2^i, with no recursion. */
static lsc_name *sort_names(lsc_name *list) {
    lsc_name *bins[33] = { 0 };
    while (list != NULL) {
        lsc_name *carry = list;
        list = list->next;
        carry->next = NULL;
        int i = 0;
        for (; i < 32 && bins[i] != NULL; i++) {
            carry = merge_names(bins[i], carry);
            bins[i] = NULL;
        }
        bins[i] = i == 32 && bins[32] != NULL ? merge_names(bins[32], carry) : carry;
    }
    lsc_name *out = NULL;
    for (int i = 0; i < 33; i++) {
        if (bins[i] != NULL) {
            out = merge_names(bins[i], out);
        }
    }
    return out;
}

static bool is_name(lsc_bytes name) {
    if (name.length == 0 || name.length > 255) {
        return false;
    }
    for (uint32_t i = 0; i < name.length; i++) {
        uint8_t b = name.data[i];
        bool letter = (b >= 'A' && b <= 'Z') || (b >= 'a' && b <= 'z') || b == '_';
        if (!letter && !(i > 0 && b >= '0' && b <= '9')) {
            return false;
        }
    }
    return true;
}

bool lsc_check(lsc_program *program, lsc_memory *memory, lsc_error *error) {
    checker c = { .program = program, .memory = memory, .error = error };
    *error = (lsc_error){ 0 };
    program->types = NULL;
    program->checks = NULL;
    program->signals = NULL;
    if (!is_name(program->name)) {
        return fail(&c, (lsc_pos){ program->root->source->id, 0 }, 0,
                    "the format's name, from its file's, isn't a name: [A-Za-z_][A-Za-z0-9_]*, up to 255 bytes");
    }
    if (!make_primitives(&c) || !collect(&c) || !find_deps(&c)) {
        return false;
    }
    lsc_pos none = { PREDEFINED, 0 };
    if ((c.reached = allocate(&c, none, (size_t)program->decl_count * sizeof *c.reached)) == NULL ||
        (c.walked = allocate(&c, none, (size_t)program->decl_count * sizeof *c.walked)) == NULL ||
        !check_in_order(&c)) {
        return false;
    }
    program->checks = sort_names(program->checks);
    program->signals = sort_names(program->signals);
    return true;
}
