/*
 * layout.c — the C types of a format's values (ROADMAP 1.2).
 *
 * lsc_layout takes a program lsc_check has typed and lays out, in C, every
 * type a unit's value is made of:
 *   - which types it needs: those reached from the units' values. It lays
 *     out the rest too, after them, for the reference interpreter (run.c),
 *     which builds every value, but they aren't C types: no header has them;
 *   - the order a header defines them in, each after what it holds whole,
 *     and a list after its element when that can be;
 *   - which members hold their type by pointer: where a type holds itself,
 *     other than through a list, which points to its items anyway;
 *   - every size, alignment and offset, with the padding named, the same on
 *     x86_64 and aarch64: integers and floats of their own size and
 *     alignment, bool a byte, a pointer 8 bytes, ls_bytes 16;
 *   - that no two of the C names the header will declare are the same.
 *
 * Like lsc_check it recurses no deeper than a declaration's tree: the walks
 * over types keep stacks of their own.
 */

#include "lsc.h"

typedef struct {
    lsc_program *program;
    lsc_memory  *memory;
    lsc_error   *error;
    bool         failed;
    lsc_type   **nodes;       /* every type laid out, by mark - 1 */
    uint32_t     count, room;
    uint32_t     reached;     /* how many of them the units' values reach: the C types */
    uint32_t    *group_of;    /* by mark - 1: the group of types that hold each other it's in */
    lsc_type    *last;        /* of program->ctypes */
} layer;

static const char out_of_memory[] = "out of memory: lsc ran out of the memory it was given here";

static bool fail(layer *l, lsc_pos pos, uint32_t length, const char *message) {
    if (!l->failed) {
        l->failed = true;
        *l->error = (lsc_error){ .pos = pos, .length = length, .message = message };
    }
    return false;
}

static void *allocate(layer *l, lsc_pos pos, size_t size) {
    void *p = lsc_allocate(l->memory, size);
    if (p == NULL) {
        fail(l, pos, 0, out_of_memory);
    }
    return p;
}

static bool is_aggregate(const lsc_type *t) {
    return t != NULL && (t->kind == LSC_TY_RECORD || t->kind == LSC_TY_VARIANT ||
                         t->kind == LSC_TY_LIST || t->kind == LSC_TY_OPTIONAL);
}

/* What a member holds whole: an optional field holds its element, after
 * has_; anything else, its type. */
static lsc_type *held_whole(const lsc_type *owner, const lsc_member *m) {
    if (owner->kind == LSC_TY_RECORD && m->type->kind == LSC_TY_OPTIONAL) {
        return m->type->element;
    }
    return m->type;
}

/* --- Which types, and in what order -------------------------------------------- */

static bool add_node(layer *l, lsc_type *t) {
    if (t->mark != 0) {
        return true;
    }
    if (l->count == l->room) {
        uint32_t room = l->room == 0 ? 64 : l->room * 2;
        lsc_type **nodes = allocate(l, t->pos, (size_t)room * sizeof *nodes);
        if (nodes == NULL) {
            return false;
        }
        for (uint32_t i = 0; i < l->count; i++) nodes[i] = l->nodes[i];
        l->nodes = nodes;
        l->room = room;
    }
    l->nodes[l->count++] = t;
    t->mark = l->count;
    return true;
}

/* An edge of the walk: the next type `t` names after `*cursor`, holding it
 * whole (*by_value), or a list's element, which it needn't. NULL when
 * there's no other. `*at` is the member the edge is, or NULL. */
typedef struct {
    lsc_type   *t;
    lsc_member *next;      /* the member after the edges taken */
    bool        started;
} cursor;

static lsc_type *next_edge(cursor *k, bool *by_value, lsc_member **at) {
    lsc_type *t = k->t;
    *at = NULL;
    if (t->kind == LSC_TY_LIST || t->kind == LSC_TY_OPTIONAL) {
        if (k->started) {
            return NULL;
        }
        k->started = true;
        *by_value = t->kind == LSC_TY_OPTIONAL;
        return is_aggregate(t->element) ? t->element : NULL;
    }
    if (!k->started) {
        k->started = true;
        k->next = t->members;
    }
    while (k->next != NULL) {
        lsc_member *m = k->next;
        k->next = m->next;
        if (m->type != NULL && is_aggregate(held_whole(t, m))) {
            *by_value = true;
            *at = m;
            return held_whole(t, m);
        }
    }
    return NULL;
}

/* Add what the types from nodes[from] on reach. */
static bool close_over(layer *l, uint32_t from) {
    for (uint32_t i = from; i < l->count; i++) {
        cursor k = { l->nodes[i], NULL, false };
        bool by_value;
        lsc_member *at;
        lsc_type *next;
        while ((next = next_edge(&k, &by_value, &at)) != NULL) {
            if (!add_node(l, next)) {
                return false;
            }
        }
    }
    return true;
}

/* Every type the units' values reach, marked from 1, then every other: no
 * type the units reach reaches one of those, so the C types come first in
 * the walks after this one, and lay out as they would alone. */
static bool collect(layer *l) {
    for (uint32_t i = 0; i < l->program->decl_count; i++) {
        lsc_decl *d = l->program->decls[i];
        if (d->kind == LSC_D_UNIT && is_aggregate(d->type) && !add_node(l, d->type)) {
            return false;
        }
    }
    if (!close_over(l, 0)) {
        return false;
    }
    l->reached = l->count;
    for (lsc_type *t = l->program->types; t != NULL; t = t->next) {
        if (is_aggregate(t) && !add_node(l, t)) {
            return false;
        }
    }
    return close_over(l, l->reached);
}

static uint64_t align_up(uint64_t n, uint32_t a) {
    return (n + a - 1) / a * a;
}

/* A type's size and alignment where it's held: by pointer, or whole. */
static void size_of(const lsc_type *t, bool by_pointer, uint32_t *size, uint32_t *align) {
    if (by_pointer) {
        *size = *align = 8;
        return;
    }
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_BOOL:
        *size = *align = 1;
        return;
    case LSC_TY_INT:
    case LSC_TY_FLOAT:
        *size = *align = t->width == 3 ? 4 : t->width;
        return;
    case LSC_TY_SPAN:
    case LSC_TY_LIST:
        *size = 16;
        *align = 8;
        return;
    default:
        *size = t->size;
        *align = t->align;
        return;
    }
}

static bool lay_out(layer *l, lsc_type *t) {
    uint64_t end;
    uint32_t align = 1, pads = 0, s, a;
    switch ((lsc_type_kind)t->kind) {
    case LSC_TY_LIST:
        t->size = 16;
        t->align = 8;
        break;
    case LSC_TY_OPTIONAL:
        size_of(t->element, t->by_pointer, &s, &a);
        t->value_offset = a;            /* has at 0, then the value aligned */
        pads = a > 1 ? 1 : 0;
        end = (uint64_t)a + s;
        t->align = a;
        t->size = (uint32_t)align_up(end, a);
        t->pad_after = (uint32_t)(t->size - end);
        t->pad_index = pads;
        break;
    case LSC_TY_RECORD: {
        uint64_t offset = 0;
        for (lsc_member *m = t->members; m != NULL; m = m->next) {
            if (m->type->kind == LSC_TY_OPTIONAL) {
                offset += 1;            /* has_ */
            }
            size_of(held_whole(t, m), m->by_pointer, &s, &a);
            m->pad_before = (uint32_t)(align_up(offset, a) - offset);
            if (m->pad_before > 0) {
                m->pad_index = pads++;
            }
            offset += m->pad_before;
            m->offset = (uint32_t)offset;
            offset += s;
            align = a > align ? a : align;
            if (offset > INT32_MAX) {
                return fail(l, t->pos, 1, "a value over 2 GiB in C");
            }
        }
        t->align = align;
        t->size = (uint32_t)align_up(offset, align);
        t->pad_after = (uint32_t)(t->size - offset);
        t->pad_index = pads;
        break;
    }
    case LSC_TY_VARIANT: {
        uint32_t widest = 0, union_align = 1;
        for (lsc_member *m = t->members; m != NULL; m = m->next) {
            if (m->type != NULL) {
                size_of(m->type, m->by_pointer, &s, &a);
                widest = s > widest ? s : widest;
                union_align = a > union_align ? a : union_align;
            }
        }
        t->value_offset = (uint32_t)align_up(4, union_align);
        for (lsc_member *m = t->members; m != NULL; m = m->next) {
            m->offset = t->value_offset;
        }
        end = widest > 0 ? (uint64_t)t->value_offset + widest : 4;
        t->align = union_align > 4 ? union_align : 4;
        t->size = (uint32_t)align_up(end, t->align);
        t->pad_after = (uint32_t)(t->size - end);
        t->pad_index = widest > 0 && t->value_offset > 4 ? 1 : 0;
        break;
    }
    default:
        break;
    }
    if (t->size > INT32_MAX) {
        return fail(l, t->pos, 1, "a value over 2 GiB in C");
    }
    if (t->mark > l->reached) {
        return true;                    /* no C type: the interpreter's only */
    }
    t->next = NULL;
    if (l->last == NULL) {
        l->program->ctypes = t;
    } else {
        l->last->next = t;
    }
    l->last = t;
    return true;
}

typedef struct {
    cursor   k;
    uint32_t node;        /* its index in nodes */
} frame;

/* Within one group of types that hold each other, through lists or not: a
 * walk over what each holds whole, from `root`. A type it meets on its own
 * path holds itself, so the member that leads there holds it by pointer.
 * Each type is laid out after what it holds whole. */
static bool lay_out_group(layer *l, lsc_type **group, uint32_t n, uint32_t group_id, frame *stack) {
    enum { WAITING = 1, ON_PATH, DONE };
    for (uint32_t i = 0; i < n; i++) {
        group[i]->state = WAITING;
    }
    for (uint32_t i = 0; i < n; i++) {
        if (group[i]->state != WAITING) {
            continue;
        }
        uint32_t sp = 0;
        stack[sp++] = (frame){ { group[i], NULL, false }, 0 };
        group[i]->state = ON_PATH;
        while (sp > 0) {
            frame *f = &stack[sp - 1];
            bool by_value;
            lsc_member *at;
            lsc_type *next = next_edge(&f->k, &by_value, &at);
            if (next == NULL) {
                if (!lay_out(l, f->k.t)) {
                    return false;
                }
                f->k.t->state = DONE;
                sp--;
                continue;
            }
            if (!by_value || l->group_of[next->mark - 1] != group_id) {
                continue;     /* a list's element, or outside the group: laid out apart */
            }
            if (next->state == ON_PATH) {
                if (at != NULL) {
                    at->by_pointer = true;
                } else {
                    f->k.t->by_pointer = true;      /* an optional's element */
                }
            } else if (next->state == WAITING) {
                next->state = ON_PATH;
                stack[sp++] = (frame){ { next, NULL, false }, 0 };
            }
        }
    }
    return true;
}

/* Tarjan's strongly connected components over every edge, lists' elements
 * included, with a stack of its own: each group comes after the groups it
 * reaches, so a list's element comes before the list unless they hold each
 * other. */
static bool order(layer *l) {
    uint32_t n = l->count;
    if (n == 0) {
        return true;
    }
    lsc_pos none = { LSC_NO_FILE, 0 };
    uint32_t *number = allocate(l, none, (size_t)n * sizeof *number);
    uint32_t *low = allocate(l, none, (size_t)n * sizeof *low);
    bool *stacked = allocate(l, none, (size_t)n * sizeof *stacked);
    uint32_t *stack = allocate(l, none, (size_t)n * sizeof *stack);
    frame *calls = allocate(l, none, (size_t)n * sizeof *calls);
    frame *walk = allocate(l, none, (size_t)n * sizeof *walk);
    lsc_type **group = allocate(l, none, (size_t)n * sizeof *group);
    l->group_of = allocate(l, none, (size_t)n * sizeof *l->group_of);
    if (l->failed) {
        return false;
    }
    uint32_t next_number = 1, sp = 0, groups = 0;
    for (uint32_t root = 0; root < n; root++) {
        if (number[root] != 0) {
            continue;
        }
        uint32_t cp = 0;
        number[root] = low[root] = next_number++;
        stack[sp++] = root;
        stacked[root] = true;
        calls[cp++] = (frame){ { l->nodes[root], NULL, false }, root };
        while (cp > 0) {
            frame *f = &calls[cp - 1];
            uint32_t v = f->node;
            bool by_value;
            lsc_member *at;
            lsc_type *next = next_edge(&f->k, &by_value, &at);
            if (next != NULL) {
                uint32_t w = next->mark - 1;
                if (number[w] == 0) {
                    number[w] = low[w] = next_number++;
                    stack[sp++] = w;
                    stacked[w] = true;
                    calls[cp++] = (frame){ { next, NULL, false }, w };
                } else if (stacked[w] && number[w] < low[v]) {
                    low[v] = number[w];
                }
                continue;
            }
            if (low[v] == number[v]) {
                uint32_t size = 0, w;
                groups++;
                do {
                    w = stack[--sp];
                    stacked[w] = false;
                    group[size++] = l->nodes[w];
                } while (w != v);
                /* In the order they were reached. */
                for (uint32_t i = 0; i < size / 2; i++) {
                    lsc_type *swap = group[i];
                    group[i] = group[size - 1 - i];
                    group[size - 1 - i] = swap;
                }
                for (uint32_t i = 0; i < size; i++) {
                    l->group_of[group[i]->mark - 1] = groups;
                }
                if (!lay_out_group(l, group, size, groups, walk)) {
                    return false;
                }
            }
            cp--;
            if (cp > 0 && low[v] < low[calls[cp - 1].node]) {
                low[calls[cp - 1].node] = low[v];
            }
        }
    }
    return true;
}

/* --- Names in C ------------------------------------------------------------------- */

typedef struct {
    lsc_bytes name;
    lsc_pos   pos;
    uint32_t  length;     /* of the source the name is at */
} c_name;

static int compare_names(const c_name *a, const c_name *b) {
    uint32_t n = a->name.length < b->name.length ? a->name.length : b->name.length;
    for (uint32_t i = 0; i < n; i++) {
        if (a->name.data[i] != b->name.data[i]) {
            return a->name.data[i] < b->name.data[i] ? -1 : 1;
        }
    }
    if (a->name.length != b->name.length) {
        return a->name.length < b->name.length ? -1 : 1;
    }
    if (a->pos.file != b->pos.file) {
        return a->pos.file < b->pos.file ? -1 : 1;
    }
    return a->pos.offset < b->pos.offset ? -1 : a->pos.offset > b->pos.offset;
}

/* "before PREFIX_name after", in lsc's memory, the prefix in capitals if
 * `upper`. */
static const char *say(layer *l, const char *before, lsc_bytes name, bool upper, const char *after) {
    size_t nb = 0, na = 0;
    while (before[nb] != '\0') nb++;
    while (after[na] != '\0') na++;
    lsc_bytes prefix = l->program->name;
    char *out = lsc_allocate(l->memory, nb + prefix.length + 1 + name.length + na + 1);
    if (out == NULL) {
        return out_of_memory;
    }
    size_t k = 0;
    for (size_t i = 0; i < nb; i++) out[k++] = before[i];
    for (uint32_t i = 0; i < prefix.length; i++) {
        uint8_t b = prefix.data[i];
        out[k++] = (char)(upper && b >= 'a' && b <= 'z' ? b - 32 : b);
    }
    out[k++] = '_';
    for (uint32_t i = 0; i < name.length; i++) out[k++] = (char)name.data[i];
    for (size_t i = 0; i < na; i++) out[k++] = after[i];
    out[k] = '\0';
    return out;
}

/* No two the same: sorted, bottom-up and without recursion, then each
 * compared with the next. */
static bool distinct(layer *l, c_name *names, uint32_t n, bool upper, const char *before, const char *after) {
    c_name *spare = allocate(l, (lsc_pos){ LSC_NO_FILE, 0 }, (size_t)n * sizeof *spare + 1);
    if (spare == NULL) {
        return false;
    }
    for (uint32_t width = 1; width < n; width *= 2) {
        for (uint32_t lo = 0; lo < n; lo += 2 * width) {
            uint32_t mid = lo + width < n ? lo + width : n;
            uint32_t hi = lo + 2 * width < n ? lo + 2 * width : n;
            uint32_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) spare[k++] = compare_names(&names[j], &names[i]) < 0 ? names[j++] : names[i++];
            while (i < mid) spare[k++] = names[i++];
            while (j < hi) spare[k++] = names[j++];
        }
        for (uint32_t i = 0; i < n; i++) names[i] = spare[i];
    }
    for (uint32_t i = 1; i < n; i++) {
        c_name *a = &names[i - 1], *b = &names[i];
        bool equal = a->name.length == b->name.length;
        for (uint32_t k = 0; equal && k < a->name.length; k++) {
            equal = a->name.data[k] == b->name.data[k];
        }
        {
            if (equal) {
                /* Reported where the second is, or the first if the second is predefined. */
                c_name *at = b->pos.file == LSC_NO_FILE ? a : b, *other = at == b ? a : b;
                fail(l, at->pos, at->length, say(l, before, at->name, upper, after));
                if (other->pos.file != LSC_NO_FILE) {
                    l->error->note_pos = other->pos;
                    l->error->note_length = other->length;
                    l->error->note = "the other is here";
                }
                return false;
            }
        }
    }
    return true;
}

/* `parts` joined with '_', in capitals. */
static lsc_bytes constant(layer *l, lsc_pos pos, const lsc_bytes *parts, int n) {
    uint32_t length = 0;
    for (int i = 0; i < n; i++) length += parts[i].length + (i > 0);
    uint8_t *out = allocate(l, pos, length + 1);
    if (out == NULL) {
        return (lsc_bytes){ (const uint8_t *)"", 0 };
    }
    uint32_t k = 0;
    for (int i = 0; i < n; i++) {
        if (i > 0) out[k++] = '_';
        for (uint32_t j = 0; j < parts[i].length; j++) {
            uint8_t b = parts[i].data[j];
            out[k++] = b >= 'a' && b <= 'z' ? (uint8_t)(b - 32) : b;
        }
    }
    return (lsc_bytes){ out, length };
}

#define TEXT(s) ((lsc_bytes){ (const uint8_t *)(s), (uint32_t)(sizeof(s) - 1) })

/* The header's names: the C types, apart from lsf and lsf_size; and the
 * constants: UNIT_, PROTOCOL_, SIGNAL_ and CHECK_ and their names, an enum's
 * members, a variant's tags, each unit's and protocol's _MEMORY and _WINDOW,
 * and LAYOUT_ID. All after the format's prefix, which they share. */
static bool check_names(layer *l) {
    lsc_program *p = l->program;
    lsc_pos none = { LSC_NO_FILE, 0 };

    uint32_t types = 2;
    for (lsc_type *t = p->ctypes; t != NULL; t = t->next) types++;
    c_name *names = allocate(l, none, (size_t)types * sizeof *names);
    if (names == NULL) {
        return false;
    }
    uint32_t n = 0;
    names[n++] = (c_name){ TEXT("lsf"), none, 0 };
    names[n++] = (c_name){ TEXT("lsf_size"), none, 0 };
    for (lsc_type *t = p->ctypes; t != NULL; t = t->next) {
        names[n++] = (c_name){ t->name, t->pos, 1 };
    }
    if (!distinct(l, names, n, false, "two C types would be named ", ": rename what one of them is named after")) {
        return false;
    }

    uint32_t constants = 1;
    for (uint32_t i = 0; i < p->decl_count; i++) {
        lsc_decl *d = p->decls[i];
        if (d->pos.file == LSC_NO_FILE) continue;
        if (d->kind == LSC_D_UNIT || d->kind == LSC_D_PROTOCOL) constants += 3;
        for (lsc_enum_member *m = d->kind == LSC_D_ENUM ? d->members : NULL; m != NULL; m = m->next) constants++;
    }
    for (lsc_name *s = p->signals; s != NULL; s = s->next) constants++;
    for (lsc_name *s = p->checks; s != NULL; s = s->next) constants++;
    for (lsc_type *t = p->ctypes; t != NULL; t = t->next) {
        if (t->kind == LSC_TY_VARIANT) constants += t->member_count;
    }
    if ((names = allocate(l, none, (size_t)constants * sizeof *names)) == NULL) {
        return false;
    }
    n = 0;
    names[n++] = (c_name){ TEXT("LAYOUT_ID"), none, 0 };
    for (uint32_t i = 0; i < p->decl_count; i++) {
        lsc_decl *d = p->decls[i];
        if (d->pos.file == LSC_NO_FILE) continue;
        if (d->kind == LSC_D_UNIT || d->kind == LSC_D_PROTOCOL) {
            lsc_bytes kind = d->kind == LSC_D_UNIT ? TEXT("UNIT") : TEXT("PROTOCOL");
            names[n++] = (c_name){ constant(l, d->pos, (lsc_bytes[]){ kind, d->name }, 2), d->pos, d->name.length };
            names[n++] = (c_name){ constant(l, d->pos, (lsc_bytes[]){ d->name, TEXT("MEMORY") }, 2), d->pos, d->name.length };
            names[n++] = (c_name){ constant(l, d->pos, (lsc_bytes[]){ d->name, TEXT("WINDOW") }, 2), d->pos, d->name.length };
        }
        for (lsc_enum_member *m = d->kind == LSC_D_ENUM ? d->members : NULL; m != NULL; m = m->next) {
            names[n++] = (c_name){ constant(l, m->pos, (lsc_bytes[]){ d->name, m->name }, 2), m->pos, m->name.length };
        }
    }
    for (lsc_name *s = p->signals; s != NULL; s = s->next) {
        names[n++] = (c_name){ constant(l, s->pos, (lsc_bytes[]){ TEXT("SIGNAL"), s->name }, 2), s->pos, 6 };
    }
    for (lsc_name *s = p->checks; s != NULL; s = s->next) {
        names[n++] = (c_name){ constant(l, s->pos, (lsc_bytes[]){ TEXT("CHECK"), s->name }, 2), s->pos, 5 };
    }
    for (lsc_type *t = p->ctypes; t != NULL; t = t->next) {
        for (lsc_member *m = t->kind == LSC_TY_VARIANT ? t->members : NULL; m != NULL; m = m->next) {
            names[n++] = (c_name){ constant(l, m->pos, (lsc_bytes[]){ t->name, m->name }, 2), m->pos, m->name.length };
        }
    }
    return !l->failed && distinct(l, names, n, true, "two C constants would be named ", ": rename what one of them is named after");
}

bool lsc_layout(lsc_program *program, lsc_memory *memory, lsc_error *error) {
    layer l = { .program = program, .memory = memory, .error = error };
    *error = (lsc_error){ 0 };
    program->ctypes = NULL;
    return collect(&l) && order(&l) && check_names(&l);
}

/* --- Writing the layout -------------------------------------------------------------- */

static void put(const lsc_sink *out, const char *text) {
    size_t n = 0;
    while (text[n] != '\0') n++;
    out->write(out->context, (const uint8_t *)text, n);
}

static void put_name(const lsc_sink *out, lsc_bytes name) {
    out->write(out->context, name.data, name.length);
}

static void put_u32(const lsc_sink *out, uint32_t value) {
    char text[11];
    int i = 10;
    text[i] = '\0';
    do {
        text[--i] = (char)('0' + value % 10);
        value /= 10;
    } while (value != 0);
    put(out, text + i);
}

/* A type's name in C. */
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

/* "  OFFSET SIZE " then the declaration. */
static void put_place(const lsc_sink *out, const char *indent, uint32_t offset, uint32_t size) {
    put(out, indent);
    put_u32(out, offset);
    put(out, " ");
    put_u32(out, size);
    put(out, " ");
}

static void put_member(const lsc_program *p, const lsc_sink *out, const char *indent, uint32_t offset,
                       const lsc_type *t, bool by_pointer, const char *prefix, lsc_bytes name) {
    uint32_t size, align;
    size_of(t, by_pointer, &size, &align);
    put_place(out, indent, offset, size);
    if (by_pointer) put(out, "const ");
    put_c_type(p, t, out);
    put(out, by_pointer ? " *" : " ");
    put(out, prefix);
    put_name(out, name);
    put(out, "\n");
}

static void put_pad(const lsc_sink *out, uint32_t offset, uint32_t size, uint32_t index) {
    if (size == 0) {
        return;
    }
    put_place(out, "  ", offset, size);
    put(out, "uint8_t _pad");
    put_u32(out, index);
    put(out, "[");
    put_u32(out, size);
    put(out, "]\n");
}

void lsc_dump_layout(const lsc_program *p, const lsc_sink *out) {
    for (const lsc_type *t = p->ctypes; t != NULL; t = t->next) {
        put(out, "struct ");
        put_c_type(p, t, out);
        put(out, " ");
        put_u32(out, t->size);
        put(out, " ");
        put_u32(out, t->align);
        put(out, "\n");
        uint32_t end = 0;
        switch ((lsc_type_kind)t->kind) {
        case LSC_TY_LIST:
            put_place(out, "  ", 0, 8);
            put(out, "const ");
            put_c_type(p, t->element, out);
            put(out, " *items\n");
            put(out, "  8 4 uint32_t count\n  12 4 uint32_t _pad\n");
            continue;
        case LSC_TY_OPTIONAL: {
            uint32_t size, align;
            size_of(t->element, t->by_pointer, &size, &align);
            put(out, "  0 1 bool has\n");
            put_pad(out, 1, t->value_offset - 1, 0);
            put_member(p, out, "  ", t->value_offset, t->element, t->by_pointer, "", (lsc_bytes){ (const uint8_t *)"value", 5 });
            end = t->value_offset + size;
            break;
        }
        case LSC_TY_RECORD:
            for (const lsc_member *m = t->members; m != NULL; m = m->next) {
                uint32_t size, align;
                bool optional = m->type->kind == LSC_TY_OPTIONAL;
                const lsc_type *whole = optional ? m->type->element : m->type;
                if (optional) {
                    put_place(out, "  ", m->offset - m->pad_before - 1, 1);
                    put(out, "bool has_");
                    put_name(out, m->name);
                    put(out, "\n");
                }
                put_pad(out, m->offset - m->pad_before, m->pad_before, m->pad_index);
                put_member(p, out, "  ", m->offset, whole, m->by_pointer, "", m->name);
                size_of(whole, m->by_pointer, &size, &align);
                end = m->offset + size;
            }
            break;
        case LSC_TY_VARIANT: {
            uint32_t widest = 0;
            put(out, "  0 4 uint32_t tag\n");
            end = 4;
            for (const lsc_member *m = t->members; m != NULL; m = m->next) {
                uint32_t size, align;
                if (m->type != NULL) {
                    size_of(m->type, m->by_pointer, &size, &align);
                    widest = size > widest ? size : widest;
                }
            }
            if (widest > 0) {
                put_pad(out, 4, t->value_offset - 4, 0);
                put_place(out, "  ", t->value_offset, widest);
                put(out, "union\n");
                end = t->value_offset + widest;
            }
            for (const lsc_member *m = t->members; m != NULL; m = m->next) {
                if (m->type != NULL) {
                    put_member(p, out, "  . ", m->offset, m->type, m->by_pointer, "", m->name);
                } else {
                    put(out, "  . - - ");
                    put_name(out, m->name);
                    put(out, "\n");
                }
            }
            break;
        }
        default:
            break;
        }
        put_pad(out, end, t->pad_after, t->pad_index);
    }
    for (uint32_t i = 0; i < p->decl_count; i++) {
        const lsc_decl *d = p->decls[i];
        if (d->kind != LSC_D_UNIT) {
            continue;
        }
        put(out, "unit ");
        put_name(out, d->name);
        put(out, " ");
        if (d->type == NULL) {
            put(out, "void");
        } else {
            put_c_type(p, d->type, out);
        }
        put(out, "\n");
    }
}
