/*
 * parse.c — lsc's parser: tokens to the syntax tree of lsc.h, by recursive
 * descent with one token of lookahead, and a second where a name may start
 * a field (name:) or an assignment (name =).
 *
 * It follows docs/language.md's grammar, with these rules of its own, which
 * the reference states too:
 *   - `(` right after a name, with no space, starts its arguments: octal(8).
 *     With a space it starts a group, so `ws (a | b)` is a sequence.
 *   - `{` right after a term, with no space, is a quantifier: tchar{1,32}.
 *     With a space it starts a record.
 *   - `if (...)`, `sized<...>` and `in ...` apply to the term after them
 *     with its quantifier: `sized<u16be> tlv*` is sized<u16be> (tlv*).
 *   - In an expression, `as` takes a term and binds tightest:
 *     `(s as dec{1,3}) + 1` needs its parentheses.
 *
 * It stops at the first error. Nesting is limited to LSC_MAX_NESTING, so a
 * source can't run the parser out of stack.
 */

#include "lex.h"

typedef struct {
    lsc_lexer         lexer;
    lsc_memory       *memory;
    lsc_error        *error;
    const lsc_source *source;
    lsc_token         tok;        /* the current token */
    lsc_token         ahead;      /* the one after it, when has_ahead */
    bool              has_ahead;
    bool              failed;
    uint32_t          nesting;
} parser;

/* --- Tokens and errors ------------------------------------------------------- */

static bool fail_at(parser *p, uint32_t offset, uint32_t length, const char *message) {
    if (!p->failed) {
        p->failed = true;
        p->error->pos.file = p->source->id;
        p->error->pos.offset = offset;
        p->error->length = length;
        p->error->message = message;
    }
    return false;
}

static bool fail(parser *p, const char *message) {
    return fail_at(p, p->tok.offset, p->tok.length, message);
}

static bool advance(parser *p) {
    if (p->failed) {
        return false;
    }
    if (p->has_ahead) {
        p->tok = p->ahead;
        p->has_ahead = false;
        return true;
    }
    if (!lsc_lex_next(&p->lexer, &p->tok)) {
        p->failed = true;
        return false;
    }
    return true;
}

static const lsc_token *peek(parser *p) {
    if (!p->has_ahead && !p->failed) {
        if (!lsc_lex_next(&p->lexer, &p->ahead)) {
            p->failed = true;
            p->ahead = (lsc_token){0};
        }
        p->has_ahead = true;
    }
    return &p->ahead;
}

static bool is(const parser *p, lsc_token_kind kind) {
    return p->tok.kind == kind;
}

static bool is_keyword(const parser *p, lsc_keyword keyword) {
    return p->tok.kind == LSC_TK_NAME && p->tok.keyword == keyword;
}

/* Whether the current token is the unreserved word `word`, such as limit. */
static bool is_word(const parser *p, const char *word) {
    if (p->tok.kind != LSC_TK_NAME || p->tok.keyword != LSC_KW_NONE) {
        return false;
    }
    uint32_t i = 0;
    while (i < p->tok.bytes.length && word[i] != '\0' && (uint8_t)word[i] == p->tok.bytes.data[i]) {
        i++;
    }
    return i == p->tok.bytes.length && word[i] == '\0';
}

static bool expect(parser *p, lsc_token_kind kind, const char *message) {
    if (!is(p, kind)) {
        return fail(p, message);
    }
    return advance(p);
}

static lsc_pos here(const parser *p) {
    return (lsc_pos){ p->source->id, p->tok.offset };
}

static void *allocate(parser *p, size_t size) {
    void *node = lsc_allocate(p->memory, size);
    if (node == NULL) {
        fail(p, "out of memory: lsc ran out of the memory it was given here");
    }
    return node;
}

/* One level deeper. Recursion counts, and so does each link of a chain of
 * operators, such as a + b + c or a.b.c, which makes a tree as deep as the
 * chain is long: whatever walks the tree later recurses that deep too. */
static bool enter(parser *p) {
    if (p->nesting == LSC_MAX_NESTING) {
        return fail(p, "nested too deeply: lsc takes 200 levels of terms, expressions and blocks");
    }
    p->nesting++;
    return true;
}

static void leave(parser *p) {
    p->nesting--;
}

/* A name that can be declared or bound: not a reserved word. */
static bool take_name(parser *p, lsc_bytes *name, const char *message) {
    if (!is(p, LSC_TK_NAME)) {
        return fail(p, message);
    }
    if (p->tok.keyword != LSC_KW_NONE) {
        return fail(p, "a reserved word, which can't be a name (docs/language.md lists them)");
    }
    *name = p->tok.bytes;
    return advance(p);
}

/* The class whose '[' is the current token. */
static bool take_class(parser *p, lsc_byteset *set) {
    if (p->has_ahead) {
        /* The parser never looks past a '['; reading a class needs the
         * lexer to stand right after it. */
        return fail(p, "internal error: a class read after lookahead");
    }
    uint32_t end;
    if (!lsc_lex_class(&p->lexer, set, &end)) {
        p->failed = true;
        return false;
    }
    return advance(p);
}

/* --- Lists ------------------------------------------------------------------- */

#define APPEND(head, tail, node) \
    do { if (*(tail) == NULL) { *(head) = (node); } else { (*(tail))->next = (node); } *(tail) = (node); } while (0)

/* --- Expressions ------------------------------------------------------------- */

static lsc_expr *parse_expr(parser *p);
static lsc_term *parse_term(parser *p);
static lsc_term *parse_postfix(parser *p);
static lsc_term *parse_primary(parser *p);
static lsc_term *quantify(parser *p, lsc_term *t, bool grouped, bool after_as);

static lsc_expr *new_expr(parser *p, lsc_expr_kind kind, lsc_pos pos) {
    lsc_expr *e = allocate(p, sizeof *e);
    if (e != NULL) {
        e->kind = (uint8_t)kind;
        e->pos = pos;
    }
    return e;
}

static lsc_expr *binary(parser *p, lsc_op op, lsc_expr *a, lsc_expr *b, lsc_pos pos) {
    if (a == NULL || b == NULL) {
        return NULL;
    }
    lsc_expr *e = new_expr(p, LSC_E_BINARY, pos);
    if (e != NULL) {
        e->op = (uint8_t)op;
        e->a = a;
        e->b = b;
    }
    return e;
}

/* expr {, expr} up to the ')', after the '(' was read. With `where`, each
 * may be `l where p`, as a query's argument is. */
static lsc_expr_list *parse_expr_list(parser *p, bool where) {
    lsc_expr_list *head = NULL, *tail = NULL;
    if (is(p, LSC_TK_RPAREN)) {
        fail(p, "an empty list in parentheses: leave the parentheses out");
        return NULL;
    }
    for (;;) {
        lsc_expr_list *item = allocate(p, sizeof *item);
        if (item == NULL || (item->expr = parse_expr(p)) == NULL) {
            return NULL;
        }
        if (where && is_keyword(p, LSC_KW_WHERE)) {
            if (!advance(p) || (item->where = parse_expr(p)) == NULL) {
                return NULL;
            }
        }
        APPEND(&head, &tail, item);
        if (is(p, LSC_TK_RPAREN)) {
            break;
        }
        if (!expect(p, LSC_TK_COMMA, "expected ',' or ')' in a list")) {
            return NULL;
        }
    }
    if (!advance(p)) {
        return NULL;
    }
    return head;
}

/* (args), when a '(' follows with no space. */
static bool parse_args(parser *p, lsc_expr_list **args) {
    *args = NULL;
    if (is(p, LSC_TK_LPAREN) && p->tok.adjacent) {
        if (!advance(p) || (*args = parse_expr_list(p, false)) == NULL) {
            return false;
        }
    }
    return true;
}

/* until(d, ...) */
static bool parse_until(parser *p, lsc_expr_list **delims) {
    if (!is_keyword(p, LSC_KW_UNTIL)) {
        return fail(p, "expected until(...)");
    }
    if (!advance(p) || !expect(p, LSC_TK_LPAREN, "expected '(' after until")) {
        return false;
    }
    if (is(p, LSC_TK_RPAREN)) {
        return fail(p, "until with no delimiter: until(\"\\r\\n\")");
    }
    *delims = parse_expr_list(p, false);
    return *delims != NULL;
}

static lsc_expr *parse_primary_expr(parser *p) {
    lsc_pos pos = here(p);
    lsc_expr *e;
    switch (p->tok.kind) {
    case LSC_TK_INT:
    case LSC_TK_CHAR:
        if ((e = new_expr(p, LSC_E_INT, pos)) == NULL) return NULL;
        e->value = p->tok.value;
        e->is_char = is(p, LSC_TK_CHAR);
        return advance(p) ? e : NULL;
    case LSC_TK_STRING:
        if ((e = new_expr(p, LSC_E_STRING, pos)) == NULL) return NULL;
        e->bytes = p->tok.bytes;
        return advance(p) ? e : NULL;
    case LSC_TK_ISTRING:
        fail(p, "i\"...\" is a term; in an expression, compare spans without case with ~=");
        return NULL;
    case LSC_TK_LPAREN:
        if (!advance(p) || (e = parse_expr(p)) == NULL) return NULL;
        return expect(p, LSC_TK_RPAREN, "expected ')'") ? e : NULL;
    case LSC_TK_LBRACKET:
        if ((e = new_expr(p, LSC_E_CLASS, pos)) == NULL) return NULL;
        return take_class(p, &e->class) ? e : NULL;
    case LSC_TK_NAME:
        break;
    default:
        fail(p, "expected an expression");
        return NULL;
    }

    lsc_expr_kind kind;
    switch ((lsc_keyword)p->tok.keyword) {
    case LSC_KW_NONE:
        if ((e = new_expr(p, LSC_E_NAME, pos)) == NULL) return NULL;
        e->name = p->tok.bytes;
        if (!advance(p)) return NULL;
        if (is(p, LSC_TK_LPAREN) && p->tok.adjacent) {
            e->kind = LSC_E_CALL;
            if (!advance(p) || (e->args = parse_expr_list(p, true)) == NULL) return NULL;
        }
        return e;
    case LSC_KW_TRUE:
    case LSC_KW_FALSE:
        if ((e = new_expr(p, LSC_E_BOOL, pos)) == NULL) return NULL;
        e->value = is_keyword(p, LSC_KW_TRUE);
        return advance(p) ? e : NULL;
    case LSC_KW_IT:      kind = LSC_E_IT; break;
    case LSC_KW_ACC:     kind = LSC_E_ACC; break;
    case LSC_KW_INDEX:   kind = LSC_E_INDEX; break;
    case LSC_KW_MATCHED: kind = LSC_E_MATCHED; break;
    case LSC_KW_LEFT:    kind = LSC_E_LEFT; break;
    case LSC_KW_MORE:    kind = LSC_E_MORE; break;
    case LSC_KW_IF:
        fail(p, "an if expression inside an operator needs parentheses");
        return NULL;
    default:
        fail(p, "a reserved word where an expression should be");
        return NULL;
    }
    if ((e = new_expr(p, kind, pos)) == NULL) return NULL;
    return advance(p) ? e : NULL;
}

/* Whether `t` can start the operand of a binary operator. */
static bool starts_operand(const lsc_token *t) {
    switch ((lsc_token_kind)t->kind) {
    case LSC_TK_INT:
    case LSC_TK_CHAR:
    case LSC_TK_STRING:
    case LSC_TK_ISTRING:
    case LSC_TK_LPAREN:
    case LSC_TK_LBRACKET:
    case LSC_TK_MINUS:
        return true;
    case LSC_TK_NAME:
        /* not and if can't, but say so themselves. */
        switch ((lsc_keyword)t->keyword) {
        case LSC_KW_NONE: case LSC_KW_TRUE: case LSC_KW_FALSE: case LSC_KW_IT: case LSC_KW_ACC:
        case LSC_KW_INDEX: case LSC_KW_MATCHED: case LSC_KW_LEFT: case LSC_KW_MORE:
        case LSC_KW_NOT: case LSC_KW_IF:
            return true;
        default:
            return false;
        }
    default:
        return false;
    }
}

/* The term after as: a primary, with a ? or {m,n} after it. A '*' or '+'
 * after it is the expression's, as in raw as dec{1,20} + 1, so s as u16be*
 * is written s as (u16be*); so are an if, sized or in term. */
static lsc_term *parse_as_term(parser *p) {
    if (is_keyword(p, LSC_KW_IF) || is_keyword(p, LSC_KW_SIZED) || is_keyword(p, LSC_KW_IN)) {
        fail(p, "after as, an if, sized or in term goes in parentheses: s as (sized<u8> t)");
        return NULL;
    }
    if (!enter(p)) return NULL;
    bool grouped = is(p, LSC_TK_LPAREN);
    lsc_term *t = parse_primary(p);
    if (t != NULL) {
        t = quantify(p, t, grouped, true);
    }
    leave(p);
    if (t != NULL && (is(p, LSC_TK_STAR) || is(p, LSC_TK_PLUS))) {
        /* An operator with nothing after it: a quantifier meant. */
        const lsc_token *next = peek(p);
        if (p->failed) return NULL;
        if (!starts_operand(next)) {
            fail(p, "after as, a term with * or + goes in parentheses: s as (u16be*)");
            return NULL;
        }
    }
    return t;
}

/* A primary, then .field, [subscript], as term and is tag, left to right. */
static lsc_expr *parse_postfix_expr(parser *p) {
    lsc_expr *e = parse_primary_expr(p);
    unsigned levels = 0;
    while (e != NULL) {
        lsc_pos pos = here(p);
        lsc_expr *outer;
        if (is(p, LSC_TK_DOT) || is(p, LSC_TK_LBRACKET) || is_keyword(p, LSC_KW_AS) || is_keyword(p, LSC_KW_IS)) {
            if (!enter(p)) { e = NULL; break; }
            levels++;
        }
        if (is(p, LSC_TK_DOT)) {
            if (!advance(p) || (outer = new_expr(p, LSC_E_FIELD, pos)) == NULL) return NULL;
            if (!take_name(p, &outer->name, "expected a field's name after '.'")) return NULL;
        } else if (is(p, LSC_TK_LBRACKET)) {
            if (!advance(p) || (outer = new_expr(p, LSC_E_SUBSCRIPT, pos)) == NULL) return NULL;
            if ((outer->b = parse_expr(p)) == NULL) return NULL;
            if (!expect(p, LSC_TK_RBRACKET, "expected ']' after a subscript")) return NULL;
        } else if (is_keyword(p, LSC_KW_AS)) {
            if (!advance(p) || (outer = new_expr(p, LSC_E_AS, pos)) == NULL) return NULL;
            if ((outer->term = parse_as_term(p)) == NULL) return NULL;
        } else if (is_keyword(p, LSC_KW_IS)) {
            if (!advance(p) || (outer = new_expr(p, LSC_E_IS, pos)) == NULL) return NULL;
            if (!take_name(p, &outer->name, "expected a tag after is")) return NULL;
        } else {
            break;
        }
        outer->a = e;
        e = outer;
    }
    p->nesting -= levels;
    return e;
}

static lsc_expr *parse_unary(parser *p);

/* a ^ b: tighter than every other operator, and right to left. */
static lsc_expr *parse_power(parser *p) {
    lsc_expr *a = parse_postfix_expr(p);
    if (a != NULL && is(p, LSC_TK_CARET)) {
        lsc_pos pos = here(p);
        if (!advance(p) || !enter(p)) return NULL;
        lsc_expr *b = parse_unary(p);
        leave(p);
        return binary(p, LSC_OP_POW, a, b, pos);
    }
    return a;
}

static lsc_expr *parse_unary(parser *p) {
    if (!is(p, LSC_TK_MINUS)) {
        return parse_power(p);
    }
    lsc_pos pos = here(p);
    if (!advance(p) || !enter(p)) return NULL;
    lsc_expr *a = parse_unary(p);
    leave(p);
    if (a == NULL) return NULL;
    lsc_expr *e = new_expr(p, LSC_E_UNARY, pos);
    if (e != NULL) {
        e->op = LSC_OP_NEG;
        e->a = a;
    }
    return e;
}

/* One level of left-to-right binary operators. */
typedef struct {
    lsc_token_kind token;
    lsc_op         op;
} op_map;

static lsc_expr *parse_level(parser *p, lsc_expr *(*next)(parser *), const op_map *ops, size_t count) {
    lsc_expr *a = next(p);
    unsigned levels = 0;
    while (a != NULL) {
        size_t i = 0;
        while (i < count && !is(p, ops[i].token)) {
            i++;
        }
        if (i == count) {
            break;
        }
        lsc_pos pos = here(p);
        if (!enter(p) || !advance(p)) { a = NULL; break; }
        levels++;
        a = binary(p, ops[i].op, a, next(p), pos);
    }
    p->nesting -= levels;
    return a;
}

static lsc_expr *parse_bits(parser *p) {
    static const op_map ops[] = {
        { LSC_TK_AMP, LSC_OP_AND_BITS }, { LSC_TK_SHL, LSC_OP_SHL }, { LSC_TK_SHR, LSC_OP_SHR },
    };
    return parse_level(p, parse_unary, ops, 3);
}

static lsc_expr *parse_mul(parser *p) {
    static const op_map ops[] = {
        { LSC_TK_STAR, LSC_OP_MUL }, { LSC_TK_SLASH, LSC_OP_DIV }, { LSC_TK_PERCENT, LSC_OP_MOD },
    };
    return parse_level(p, parse_bits, ops, 3);
}

static lsc_expr *parse_add(parser *p) {
    static const op_map ops[] = { { LSC_TK_PLUS, LSC_OP_ADD }, { LSC_TK_MINUS, LSC_OP_SUB } };
    return parse_level(p, parse_mul, ops, 2);
}

/* x in [class], x in name */
static lsc_expr *parse_in(parser *p) {
    lsc_expr *a = parse_add(p);
    if (a == NULL || !is_keyword(p, LSC_KW_IN)) {
        return a;
    }
    lsc_expr *e = new_expr(p, LSC_E_IN, here(p));
    if (e == NULL || !advance(p)) return NULL;
    e->a = a;
    if (is(p, LSC_TK_LBRACKET)) {
        e->kind = LSC_E_IN;
        lsc_expr *c = new_expr(p, LSC_E_CLASS, here(p));
        if (c == NULL || !take_class(p, &c->class)) return NULL;
        e->b = c;
    } else {
        lsc_expr *c = new_expr(p, LSC_E_NAME, here(p));
        if (c == NULL || !take_name(p, &c->name, "expected a class after in: [...] or a class's name")) return NULL;
        e->b = c;
    }
    return e;
}

static lsc_expr *parse_rel(parser *p) {
    static const op_map ops[] = {
        { LSC_TK_LT, LSC_OP_LT }, { LSC_TK_LE, LSC_OP_LE }, { LSC_TK_GT, LSC_OP_GT }, { LSC_TK_GE, LSC_OP_GE },
    };
    return parse_level(p, parse_in, ops, 4);
}

static lsc_expr *parse_ieq(parser *p) {
    static const op_map ops[] = { { LSC_TK_IEQ, LSC_OP_IEQ } };
    return parse_level(p, parse_rel, ops, 1);
}

static lsc_expr *parse_eq(parser *p) {
    static const op_map ops[] = { { LSC_TK_EQ, LSC_OP_EQ }, { LSC_TK_NE, LSC_OP_NE } };
    return parse_level(p, parse_ieq, ops, 2);
}

static lsc_expr *parse_not(parser *p) {
    if (!is_keyword(p, LSC_KW_NOT)) {
        return parse_eq(p);
    }
    lsc_pos pos = here(p);
    if (!advance(p) || !enter(p)) return NULL;
    lsc_expr *a = parse_not(p);
    leave(p);
    if (a == NULL) return NULL;
    lsc_expr *e = new_expr(p, LSC_E_UNARY, pos);
    if (e != NULL) {
        e->op = LSC_OP_NOT;
        e->a = a;
    }
    return e;
}

static lsc_expr *parse_and(parser *p) {
    lsc_expr *a = parse_not(p);
    unsigned levels = 0;
    while (a != NULL && is_keyword(p, LSC_KW_AND)) {
        lsc_pos pos = here(p);
        if (!enter(p) || !advance(p)) { a = NULL; break; }
        levels++;
        a = binary(p, LSC_OP_AND, a, parse_not(p), pos);
    }
    p->nesting -= levels;
    return a;
}

static lsc_expr *parse_or(parser *p) {
    lsc_expr *a = parse_and(p);
    unsigned levels = 0;
    while (a != NULL && is_keyword(p, LSC_KW_OR)) {
        lsc_pos pos = here(p);
        if (!enter(p) || !advance(p)) { a = NULL; break; }
        levels++;
        a = binary(p, LSC_OP_OR, a, parse_and(p), pos);
    }
    p->nesting -= levels;
    return a;
}

/* if c then a else b, the loosest of all; or an expression of operators. */
static lsc_expr *parse_expr(parser *p) {
    if (!enter(p)) return NULL;
    lsc_expr *e;
    if (is_keyword(p, LSC_KW_IF)) {
        if ((e = new_expr(p, LSC_E_IF, here(p))) == NULL || !advance(p)) goto out;
        if ((e->a = parse_expr(p)) == NULL) { e = NULL; goto out; }
        if (!is_keyword(p, LSC_KW_THEN)) { fail(p, "expected then after an if's condition"); e = NULL; goto out; }
        if (!advance(p) || (e->b = parse_expr(p)) == NULL) { e = NULL; goto out; }
        if (!is_keyword(p, LSC_KW_ELSE)) { fail(p, "expected else: an if expression has both branches"); e = NULL; goto out; }
        if (!advance(p) || (e->c = parse_expr(p)) == NULL) { e = NULL; goto out; }
    } else {
        e = parse_or(p);
    }
out:
    leave(p);
    return p->failed ? NULL : e;
}

/* --- Terms ------------------------------------------------------------------ */

static lsc_term *new_term(parser *p, lsc_term_kind kind, lsc_pos pos) {
    lsc_term *t = allocate(p, sizeof *t);
    if (t != NULL) {
        t->kind = (uint8_t)kind;
        t->pos = pos;
    }
    return t;
}

/* Whether the current token can start a term, so a sequence goes on. */
static bool starts_term(const parser *p) {
    switch (p->tok.kind) {
    case LSC_TK_STRING:
    case LSC_TK_ISTRING:
    case LSC_TK_LBRACKET:
    case LSC_TK_LBRACE:
    case LSC_TK_LPAREN:
        return true;
    case LSC_TK_NAME:
        switch ((lsc_keyword)p->tok.keyword) {
        case LSC_KW_NONE:   case LSC_KW_NUMBER: case LSC_KW_DEC:   case LSC_KW_HEX:
        case LSC_KW_OCT:    case LSC_KW_BYTES:  case LSC_KW_SEP:   case LSC_KW_CHOICE:
        case LSC_KW_MATCH:  case LSC_KW_IF:     case LSC_KW_SIZED: case LSC_KW_IN:
        case LSC_KW_SPAN:   case LSC_KW_SKIP:   case LSC_KW_PAD:   case LSC_KW_END:
        case LSC_KW_EMPTY:
            return true;
        default:
            return false;
        }
    default:
        return false;
    }
}

/* ?, *, +, {n}, {m,} or {m,n}, if one is next. A '{' counts only right after
 * the term, with no space. */
static bool parse_quant(parser *p, lsc_quant *q) {
    *q = (lsc_quant){0};
    if (is(p, LSC_TK_QUESTION)) {
        q->kind = LSC_Q_OPTIONAL;
    } else if (is(p, LSC_TK_STAR)) {
        q->kind = LSC_Q_STAR;
    } else if (is(p, LSC_TK_PLUS)) {
        q->kind = LSC_Q_PLUS;
    } else if (is(p, LSC_TK_LBRACE) && p->tok.adjacent) {
        if (!advance(p) || (q->min = parse_expr(p)) == NULL) return false;
        if (is(p, LSC_TK_COMMA)) {
            if (!advance(p)) return false;
            q->kind = LSC_Q_RANGE;
            if (!is(p, LSC_TK_RBRACE) && (q->max = parse_expr(p)) == NULL) return false;
        } else {
            q->kind = LSC_Q_EXACT;
        }
        return expect(p, LSC_TK_RBRACE, "expected '}' to end a count, or ',' before its maximum");
    } else {
        return true;
    }
    return advance(p);
}

static bool is_quant_next(const parser *p) {
    return is(p, LSC_TK_QUESTION) || is(p, LSC_TK_STAR) || is(p, LSC_TK_PLUS) ||
           (is(p, LSC_TK_LBRACE) && p->tok.adjacent);
}

/* After as, '*' and '+' are the expression's: x as dec{1,20} + 1. */
static bool is_quant_next_after_as(const parser *p) {
    return is(p, LSC_TK_QUESTION) || (is(p, LSC_TK_LBRACE) && p->tok.adjacent);
}

/* `t`, a primary, with the quantifier after it if there is one. dec, hex
 * and oct took theirs as their count, and sep keeps its own, unless they
 * were in parentheses. A second quantifier is an error. */
static lsc_term *quantify(parser *p, lsc_term *t, bool grouped, bool after_as) {
    bool (*quant_next)(const parser *) = after_as ? is_quant_next_after_as : is_quant_next;
    if (t->kind == LSC_T_DIGITS && !grouped) {
        /* Its quantifier is its count of digits. */
    } else if (t->kind == LSC_T_SEP && !grouped) {
        if (quant_next(p) && !parse_quant(p, &t->quant)) return NULL;
    } else if (quant_next(p)) {
        lsc_term *r = new_term(p, LSC_T_REPEAT, here(p));
        if (r == NULL || !parse_quant(p, &r->quant)) return NULL;
        r->body = t;
        t = r;
    }
    if (quant_next(p)) {
        fail(p, "a second quantifier: put the term in parentheses first");
        return NULL;
    }
    return t;
}

/* A record's items, after its '{', to its '}'. */
static lsc_item *parse_items(parser *p) {
    lsc_item *head = NULL, *tail = NULL;
    while (!is(p, LSC_TK_RBRACE)) {
        if (is(p, LSC_TK_EOF)) {
            fail(p, "a record that doesn't end: expected '}'");
            return NULL;
        }
        lsc_item *item = allocate(p, sizeof *item);
        if (item == NULL) return NULL;
        item->pos = here(p);
        if (is_keyword(p, LSC_KW_LET)) {
            item->kind = LSC_I_LET;
            if (!advance(p) || !take_name(p, &item->name, "expected a name after let")) return NULL;
            if (!expect(p, LSC_TK_ASSIGN, "expected '=' after let's name")) return NULL;
            if ((item->expr = parse_expr(p)) == NULL) return NULL;
        } else if (is_keyword(p, LSC_KW_CHECK)) {
            item->kind = LSC_I_CHECK;
            if (!advance(p)) return NULL;
            if (is(p, LSC_TK_NAME) && peek(p)->kind == LSC_TK_COLON) {
                if (!take_name(p, &item->name, "expected the check's name") || !advance(p)) return NULL;
            }
            if ((item->expr = parse_expr(p)) == NULL) return NULL;
        } else if (is(p, LSC_TK_NAME) && peek(p)->kind == LSC_TK_COLON) {
            item->kind = LSC_I_FIELD;
            if (!take_name(p, &item->name, "expected a field's name") || !advance(p)) return NULL;
            if ((item->term = parse_term(p)) == NULL) return NULL;
        } else {
            item->kind = LSC_I_TERM;
            if ((item->term = parse_term(p)) == NULL) return NULL;
        }
        if (!expect(p, LSC_TK_SEMI, "expected ';' to end a record's item")) return NULL;
        APPEND(&head, &tail, item);
    }
    if (!advance(p)) return NULL;
    return head;
}

static lsc_arm *parse_arms(parser *p, bool keys) {
    lsc_arm *head = NULL, *tail = NULL;
    if (!expect(p, LSC_TK_LBRACE, keys ? "expected '{' to start a match's arms" : "expected '{' after choice")) {
        return NULL;
    }
    while (!is(p, LSC_TK_RBRACE)) {
        if (is(p, LSC_TK_EOF)) {
            fail(p, "arms that don't end: expected '}'");
            return NULL;
        }
        lsc_arm *arm = allocate(p, sizeof *arm);
        if (arm == NULL) return NULL;
        arm->pos = here(p);
        if (keys) {
            if (is_keyword(p, LSC_KW_UNDERSCORE)) {
                if (!advance(p)) return NULL;
            } else {
                lsc_expr_list *ktail = NULL;
                for (;;) {
                    lsc_expr_list *k = allocate(p, sizeof *k);
                    if (k == NULL || (k->expr = parse_expr(p)) == NULL) return NULL;
                    APPEND(&arm->keys, &ktail, k);
                    if (!is(p, LSC_TK_COMMA)) break;
                    if (!advance(p)) return NULL;
                }
            }
            if (!expect(p, LSC_TK_ARROW, "expected '=>' after an arm's keys")) return NULL;
        }
        if (!take_name(p, &arm->tag, "expected an arm's tag: tag: term;")) return NULL;
        if (!expect(p, LSC_TK_COLON, "expected ':' after an arm's tag")) return NULL;
        if ((arm->term = parse_term(p)) == NULL) return NULL;
        if (!expect(p, LSC_TK_SEMI, "expected ';' to end an arm")) return NULL;
        APPEND(&head, &tail, arm);
    }
    if (head == NULL) {
        fail(p, "no arms: a choice or match needs at least one");
        return NULL;
    }
    return advance(p) ? head : NULL;
}

/* pad(n, "\0") and align(n, any): the byte, or any. */
static bool parse_fill(parser *p, lsc_bytes *byte, bool *any) {
    if (is(p, LSC_TK_STRING)) {
        if (p->tok.bytes.length != 1) {
            return fail(p, "expected one byte: \"\\0\", or any");
        }
        *byte = p->tok.bytes;
        *any = false;
        return advance(p);
    }
    if (is_word(p, "any")) {
        *any = true;
        return advance(p);
    }
    return fail(p, "expected the byte to fill with, \"\\0\", or any");
}

static lsc_term *parse_primary(parser *p) {
    lsc_pos pos = here(p);
    lsc_term *t;
    switch (p->tok.kind) {
    case LSC_TK_STRING:
    case LSC_TK_ISTRING:
        if ((t = new_term(p, LSC_T_STRING, pos)) == NULL) return NULL;
        t->bytes = p->tok.bytes;
        t->icase = is(p, LSC_TK_ISTRING);
        if (t->bytes.length == 0) {
            fail(p, "an empty literal, which matches nothing: write empty");
            return NULL;
        }
        return advance(p) ? t : NULL;
    case LSC_TK_LBRACKET:
        if ((t = new_term(p, LSC_T_CLASS, pos)) == NULL) return NULL;
        return take_class(p, &t->class) ? t : NULL;
    case LSC_TK_LBRACE:
        if ((t = new_term(p, LSC_T_RECORD, pos)) == NULL || !advance(p)) return NULL;
        t->items = parse_items(p);
        return p->failed ? NULL : t;
    case LSC_TK_LPAREN:
        if (!advance(p) || (t = parse_term(p)) == NULL) return NULL;
        return expect(p, LSC_TK_RPAREN, "expected ')' to end a group") ? t : NULL;
    case LSC_TK_NAME:
        break;
    default:
        fail(p, "expected a term");
        return NULL;
    }

    switch ((lsc_keyword)p->tok.keyword) {
    case LSC_KW_NONE:
        if ((t = new_term(p, LSC_T_REF, pos)) == NULL) return NULL;
        t->name = p->tok.bytes;
        if (!advance(p) || !parse_args(p, &t->args)) return NULL;
        return t;
    case LSC_KW_NUMBER:
        if ((t = new_term(p, LSC_T_NUMBER, pos)) == NULL) return NULL;
        t->number = p->tok.number;
        if (!advance(p)) return NULL;
        if (t->number.order == LSC_ORDER_RUNTIME) {
            if (!is(p, LSC_TK_LPAREN) || !p->tok.adjacent) {
                fail(p, "this type takes its byte order, as in u32(o); or write u32be or u32le");
                return NULL;
            }
            if (!advance(p) || (t->expr = parse_expr(p)) == NULL) return NULL;
            if (!expect(p, LSC_TK_RPAREN, "expected ')' after the byte order")) return NULL;
        } else if (is(p, LSC_TK_LPAREN) && p->tok.adjacent) {
            fail(p, "a type with its byte order in its name takes no other");
            return NULL;
        }
        return t;
    case LSC_KW_DEC:
    case LSC_KW_HEX:
    case LSC_KW_OCT:
        if ((t = new_term(p, LSC_T_DIGITS, pos)) == NULL) return NULL;
        t->digits = is_keyword(p, LSC_KW_DEC) ? LSC_DIGITS_DEC
                  : is_keyword(p, LSC_KW_HEX) ? LSC_DIGITS_HEX : LSC_DIGITS_OCT;
        if (!advance(p)) return NULL;
        if (!is_quant_next(p)) {
            fail(p, "dec, hex and oct take a count of digits, as in dec{1,20}");
            return NULL;
        }
        return parse_quant(p, &t->quant) ? t : NULL;
    case LSC_KW_BYTES:
        if ((t = new_term(p, LSC_T_BYTES, pos)) == NULL || !advance(p)) return NULL;
        if (is(p, LSC_TK_LBRACKET)) {
            /* bytes takes the rest of its region, so no class could follow
             * it: a '[' here is always a count, with a space or without. */
            if (!advance(p) || (t->count = parse_expr(p)) == NULL) return NULL;
            if (!expect(p, LSC_TK_RBRACKET, "expected ']' after bytes' count")) return NULL;
        } else if (is_keyword(p, LSC_KW_UNTIL)) {
            if (!parse_until(p, &t->delims)) return NULL;
        }
        return t;
    case LSC_KW_SEP:
        if ((t = new_term(p, LSC_T_SEP, pos)) == NULL || !advance(p)) return NULL;
        if (!expect(p, LSC_TK_LPAREN, "expected '(' after sep: sep(element, separator)")) return NULL;
        if ((t->body = parse_term(p)) == NULL) return NULL;
        if (!expect(p, LSC_TK_COMMA, "expected ',' between sep's element and its separator")) return NULL;
        if ((t->sep = parse_term(p)) == NULL) return NULL;
        return expect(p, LSC_TK_RPAREN, "expected ')' after sep's separator") ? t : NULL;
    case LSC_KW_CHOICE:
        if ((t = new_term(p, LSC_T_CHOICE, pos)) == NULL || !advance(p)) return NULL;
        t->arms = parse_arms(p, false);
        return p->failed ? NULL : t;
    case LSC_KW_MATCH:
        if ((t = new_term(p, LSC_T_MATCH, pos)) == NULL || !advance(p)) return NULL;
        if (!expect(p, LSC_TK_LPAREN, "expected '(' after match")) return NULL;
        if ((t->expr = parse_expr(p)) == NULL) return NULL;
        if (!expect(p, LSC_TK_RPAREN, "expected ')' after match's value")) return NULL;
        t->arms = parse_arms(p, true);
        return p->failed ? NULL : t;
    case LSC_KW_SPAN:
    case LSC_KW_SKIP:
        if ((t = new_term(p, is_keyword(p, LSC_KW_SPAN) ? LSC_T_SPAN : LSC_T_SKIP, pos)) == NULL) return NULL;
        if (!advance(p) || !expect(p, LSC_TK_LPAREN, "expected '(' after span or skip")) return NULL;
        if ((t->body = parse_term(p)) == NULL) return NULL;
        return expect(p, LSC_TK_RPAREN, "expected ')'") ? t : NULL;
    case LSC_KW_PAD:
        if ((t = new_term(p, LSC_T_PAD, pos)) == NULL || !advance(p)) return NULL;
        if (!expect(p, LSC_TK_LPAREN, "expected '(' after pad: pad(n, \"\\0\")")) return NULL;
        if ((t->count = parse_expr(p)) == NULL) return NULL;
        if (!expect(p, LSC_TK_COMMA, "expected ',' after pad's multiple")) return NULL;
        if (!parse_fill(p, &t->bytes, &t->pad_any)) return NULL;
        return expect(p, LSC_TK_RPAREN, "expected ')' after pad's byte") ? t : NULL;
    case LSC_KW_END:
    case LSC_KW_EMPTY:
        if ((t = new_term(p, is_keyword(p, LSC_KW_END) ? LSC_T_END : LSC_T_EMPTY, pos)) == NULL) return NULL;
        return advance(p) ? t : NULL;
    default:
        fail(p, "a reserved word where a term should be");
        return NULL;
    }
}

/* if (c) t, sized<...> t and in ... t, whose t is a postfix term; or a
 * primary with its quantifier. */
static lsc_term *parse_postfix(parser *p) {
    if (!enter(p)) return NULL;
    lsc_pos pos = here(p);
    lsc_term *t = NULL;

    if (is_keyword(p, LSC_KW_IF)) {
        if ((t = new_term(p, LSC_T_IF, pos)) == NULL || !advance(p)) goto fail;
        if (!expect(p, LSC_TK_LPAREN, "expected '(' after if")) goto fail;
        if ((t->expr = parse_expr(p)) == NULL) goto fail;
        if (!expect(p, LSC_TK_RPAREN, "expected ')' after if's condition")) goto fail;
        if ((t->body = parse_postfix(p)) == NULL) goto fail;
    } else if (is_keyword(p, LSC_KW_SIZED)) {
        if ((t = new_term(p, LSC_T_SIZED, pos)) == NULL || !advance(p)) goto fail;
        if (!expect(p, LSC_TK_LT, "expected '<' after sized: sized<u16be> t")) goto fail;
        if (!is_keyword(p, LSC_KW_NUMBER) || p->tok.number.format != LSC_NUMBER_UNSIGNED ||
            p->tok.number.order == LSC_ORDER_RUNTIME) {
            fail(p, "sized takes an unsigned integer type for its length: u8, u16be, u24le, ...");
            goto fail;
        }
        t->number = p->tok.number;
        if (!advance(p)) goto fail;
        if (is(p, LSC_TK_COMMA)) {
            /* The bounds stop short of comparisons, whose '>' would end
             * the brackets. */
            if (!advance(p) || (t->min = parse_add(p)) == NULL) goto fail;
            if (!expect(p, LSC_TK_DOTDOT, "expected '..' between the length's bounds")) goto fail;
            if ((t->max = parse_add(p)) == NULL) goto fail;
        }
        if (!expect(p, LSC_TK_GT, "expected '>' to end sized<...>")) goto fail;
        if ((t->body = parse_postfix(p)) == NULL) goto fail;
    } else if (is_keyword(p, LSC_KW_IN)) {
        if ((t = new_term(p, LSC_T_IN, pos)) == NULL || !advance(p)) goto fail;
        if (is(p, LSC_TK_LBRACKET)) {
            if (!advance(p) || (t->count = parse_expr(p)) == NULL) goto fail;
            if (!expect(p, LSC_TK_RBRACKET, "expected ']' after in's length")) goto fail;
        } else if (is_keyword(p, LSC_KW_UNTIL)) {
            if (!parse_until(p, &t->delims)) goto fail;
        } else {
            fail(p, "expected in[n] or in until(...)");
            goto fail;
        }
        if ((t->body = parse_postfix(p)) == NULL) goto fail;
    } else {
        /* A group in parentheses takes a quantifier of its own, whatever
         * it holds: (oct{1,n})? */
        bool grouped = is(p, LSC_TK_LPAREN);
        if ((t = parse_primary(p)) == NULL || (t = quantify(p, t, grouped, false)) == NULL) goto fail;
    }
    leave(p);
    return t;
fail:
    leave(p);
    return NULL;
}

static lsc_term *parse_seq(parser *p) {
    lsc_term *first = parse_postfix(p);
    if (first == NULL || !starts_term(p)) {
        return first;
    }
    lsc_term *seq = new_term(p, LSC_T_SEQ, first->pos);
    if (seq == NULL) return NULL;
    lsc_term *tail = first;
    seq->terms = first;
    while (starts_term(p)) {
        lsc_term *t = parse_postfix(p);
        if (t == NULL) return NULL;
        tail->next = t;
        tail = t;
    }
    return seq;
}

static lsc_term *parse_term(parser *p) {
    if (!enter(p)) return NULL;
    lsc_term *first = parse_seq(p);
    lsc_term *result = first;
    if (first != NULL && is(p, LSC_TK_PIPE)) {
        lsc_term *alt = new_term(p, LSC_T_ALT, first->pos);
        if (alt == NULL) { result = NULL; goto out; }
        alt->terms = first;
        lsc_term *tail = first;
        while (is(p, LSC_TK_PIPE)) {
            lsc_term *t;
            if (!advance(p) || (t = parse_seq(p)) == NULL) { result = NULL; goto out; }
            tail->next = t;
            tail = t;
        }
        result = alt;
    }
out:
    leave(p);
    return p->failed ? NULL : result;
}

/* --- Byte classes in declarations ---------------------------------------------- */

static lsc_class_expr *parse_class_atom(parser *p) {
    lsc_class_expr *c = allocate(p, sizeof *c);
    if (c == NULL) return NULL;
    c->pos = here(p);
    if (is(p, LSC_TK_LBRACKET)) {
        c->kind = LSC_C_LITERAL;
        return take_class(p, &c->set) ? c : NULL;
    }
    c->kind = LSC_C_NAME;
    return take_name(p, &c->name, "expected a class: [...] or a class's name") ? c : NULL;
}

static lsc_class_expr *parse_class_expr(parser *p) {
    lsc_class_expr *a = parse_class_atom(p);
    unsigned levels = 0;
    while (a != NULL && (is(p, LSC_TK_PLUS) || is(p, LSC_TK_MINUS))) {
        lsc_class_expr *c;
        if (!enter(p) || (c = allocate(p, sizeof *c)) == NULL) { a = NULL; break; }
        levels++;
        c->kind = is(p, LSC_TK_PLUS) ? LSC_C_UNION : LSC_C_DIFFERENCE;
        c->pos = here(p);
        c->a = a;
        if (!advance(p) || (c->b = parse_class_atom(p)) == NULL) { a = NULL; break; }
        a = c;
    }
    p->nesting -= levels;
    return a;
}

/* --- Protocol statements ------------------------------------------------------- */

static lsc_stmt *parse_block(parser *p);

static lsc_stmt *parse_stmt(parser *p) {
    lsc_stmt *s = allocate(p, sizeof *s);
    if (s == NULL) return NULL;
    s->pos = here(p);
    bool semi = true;

    if (is_keyword(p, LSC_KW_LET)) {
        s->kind = LSC_S_LET;
        if (!advance(p) || !take_name(p, &s->name, "expected a name after let")) return NULL;
        if (!expect(p, LSC_TK_ASSIGN, "expected '=' after let's name")) return NULL;
        if (is_keyword(p, LSC_KW_IN)) {
            if (!advance(p) || !expect(p, LSC_TK_LBRACKET, "expected '[' after in: let v = in[n] unit;")) return NULL;
            if ((s->count = parse_expr(p)) == NULL) return NULL;
            if (!expect(p, LSC_TK_RBRACKET, "expected ']' after in's length")) return NULL;
        }
        if (!take_name(p, &s->target, "expected the unit to parse") || !parse_args(p, &s->args)) return NULL;
    } else if (is_keyword(p, LSC_KW_SKIP)) {
        if (!advance(p)) return NULL;
        if (is_keyword(p, LSC_KW_UNTIL)) {
            s->kind = LSC_S_SKIP_UNTIL;
            if (!parse_until(p, &s->delims)) return NULL;
        } else {
            s->kind = LSC_S_SKIP;
            if (!take_name(p, &s->target, "expected the unit to skip, or until(...)")) return NULL;
            if (!parse_args(p, &s->args)) return NULL;
        }
    } else if (is_keyword(p, LSC_KW_DELIVER)) {
        s->kind = LSC_S_DELIVER;
        if (!advance(p) || !take_name(p, &s->name, "expected the unit's name to deliver")) return NULL;
    } else if (is_word(p, "data") && (peek(p)->kind == LSC_TK_LPAREN ||
               (peek(p)->kind == LSC_TK_NAME && peek(p)->keyword == LSC_KW_UNTIL))) {
        if (!advance(p)) return NULL;
        if (is(p, LSC_TK_LPAREN)) {
            s->kind = LSC_S_DATA;
            if (!advance(p) || (s->expr = parse_expr(p)) == NULL) return NULL;
            if (!expect(p, LSC_TK_RPAREN, "expected ')' after data's length")) return NULL;
        } else {
            s->kind = LSC_S_DATA_UNTIL;
            if (!parse_until(p, &s->delims)) return NULL;
        }
    } else if (is_keyword(p, LSC_KW_DATA_TO_END) || is_keyword(p, LSC_KW_SKIP_TO_END)) {
        s->kind = is_keyword(p, LSC_KW_DATA_TO_END) ? LSC_S_DATA_TO_END : LSC_S_SKIP_TO_END;
        if (!advance(p)) return NULL;
    } else if (is_keyword(p, LSC_KW_RUN)) {
        s->kind = LSC_S_RUN;
        if (!advance(p) || !take_name(p, &s->target, "expected the protocol to run")) return NULL;
        if (!parse_args(p, &s->args)) return NULL;
        if (is_keyword(p, LSC_KW_UNTIL) && !parse_until(p, &s->delims)) return NULL;
    } else if (is_keyword(p, LSC_KW_SIGNAL)) {
        s->kind = LSC_S_SIGNAL;
        if (!advance(p) || !take_name(p, &s->name, "expected the signal's name")) return NULL;
    } else if (is_keyword(p, LSC_KW_ALIGN)) {
        s->kind = LSC_S_ALIGN;
        if (!advance(p) || !expect(p, LSC_TK_LPAREN, "expected '(' after align: align(n, \"\\0\")")) return NULL;
        if ((s->expr = parse_expr(p)) == NULL) return NULL;
        if (!expect(p, LSC_TK_COMMA, "expected ',' after align's multiple")) return NULL;
        if (!parse_fill(p, &s->bytes, &s->pad_any)) return NULL;
        if (!expect(p, LSC_TK_RPAREN, "expected ')' after align's byte")) return NULL;
    } else if (is_keyword(p, LSC_KW_CHECK)) {
        s->kind = LSC_S_CHECK;
        if (!advance(p)) return NULL;
        if (is(p, LSC_TK_NAME) && peek(p)->kind == LSC_TK_COLON) {
            if (!take_name(p, &s->name, "expected the check's name") || !advance(p)) return NULL;
        }
        if ((s->expr = parse_expr(p)) == NULL) return NULL;
    } else if (is_keyword(p, LSC_KW_VAR)) {
        s->kind = LSC_S_VAR;
        if (!advance(p) || !take_name(p, &s->name, "expected the variable's name")) return NULL;
        if (!expect(p, LSC_TK_ASSIGN, "expected '=' and the variable's first value")) return NULL;
        if ((s->expr = parse_expr(p)) == NULL) return NULL;
    } else if (is_keyword(p, LSC_KW_IF)) {
        s->kind = LSC_S_IF;
        semi = false;
        if (!advance(p) || !expect(p, LSC_TK_LPAREN, "expected '(' after if")) return NULL;
        if ((s->expr = parse_expr(p)) == NULL) return NULL;
        if (!expect(p, LSC_TK_RPAREN, "expected ')' after if's condition")) return NULL;
        if ((s->body = parse_block(p)) == NULL && p->failed) return NULL;
        if (is_keyword(p, LSC_KW_ELSE)) {
            if (!advance(p)) return NULL;
            if (is(p, LSC_TK_LBRACE)) {
                s->orelse = parse_block(p);
            } else if (is_keyword(p, LSC_KW_IF)) {
                if (!enter(p)) return NULL;
                s->orelse = parse_stmt(p);
                leave(p);
            } else {
                fail(p, "expected a block or if after else");
            }
            if (p->failed) return NULL;
        }
    } else if (is_keyword(p, LSC_KW_LOOP)) {
        s->kind = LSC_S_LOOP;
        semi = false;
        if (!advance(p)) return NULL;
        if ((s->body = parse_block(p)) == NULL && p->failed) return NULL;
    } else if (is_keyword(p, LSC_KW_WHILE)) {
        s->kind = LSC_S_WHILE;
        semi = false;
        if (!advance(p) || !expect(p, LSC_TK_LPAREN, "expected '(' after while")) return NULL;
        if ((s->expr = parse_expr(p)) == NULL) return NULL;
        if (!expect(p, LSC_TK_RPAREN, "expected ')' after while's condition")) return NULL;
        if ((s->body = parse_block(p)) == NULL && p->failed) return NULL;
    } else if (is_keyword(p, LSC_KW_BREAK) || is_keyword(p, LSC_KW_END)) {
        s->kind = is_keyword(p, LSC_KW_BREAK) ? LSC_S_BREAK : LSC_S_END;
        if (!advance(p)) return NULL;
    } else if (is(p, LSC_TK_NAME) && p->tok.keyword == LSC_KW_NONE && peek(p)->kind == LSC_TK_ASSIGN) {
        s->kind = LSC_S_ASSIGN;
        if (!take_name(p, &s->name, "expected a variable") || !advance(p)) return NULL;
        if ((s->expr = parse_expr(p)) == NULL) return NULL;
    } else {
        fail(p, "expected a statement");
        return NULL;
    }
    if (semi && !expect(p, LSC_TK_SEMI, "expected ';' to end the statement")) {
        return NULL;
    }
    return s;
}

/* { stmt... }. An empty block is NULL without an error. */
static lsc_stmt *parse_block(parser *p) {
    if (!enter(p)) return NULL;
    lsc_stmt *head = NULL, *tail = NULL;
    if (!expect(p, LSC_TK_LBRACE, "expected '{' to start a block")) goto out;
    while (!is(p, LSC_TK_RBRACE)) {
        if (is(p, LSC_TK_EOF)) {
            fail(p, "a block that doesn't end: expected '}'");
            goto out;
        }
        lsc_stmt *s = parse_stmt(p);
        if (s == NULL) goto out;
        APPEND(&head, &tail, s);
    }
    advance(p);
out:
    leave(p);
    return p->failed ? NULL : head;
}

/* --- Declarations -------------------------------------------------------------- */

static bool parse_params(parser *p, lsc_param **params) {
    *params = NULL;
    if (!is(p, LSC_TK_LPAREN)) {
        return true;
    }
    if (!advance(p)) return false;
    lsc_param *tail = NULL;
    for (;;) {
        lsc_param *param = allocate(p, sizeof *param);
        if (param == NULL) return false;
        param->pos = here(p);
        if (!take_name(p, &param->name, "expected a parameter's name")) return false;
        if (!expect(p, LSC_TK_COLON, "expected ':' and the parameter's type")) return false;
        if (is_keyword(p, LSC_KW_BOOL)) {
            param->type = LSC_TYPE_BOOL;
        } else if (is_keyword(p, LSC_KW_SPAN)) {
            param->type = LSC_TYPE_SPAN;
        } else if (is_keyword(p, LSC_KW_NUMBER) && p->tok.number.width == 8 &&
                   p->tok.number.order == LSC_ORDER_RUNTIME && p->tok.number.format != LSC_NUMBER_FLOAT) {
            param->type = p->tok.number.format == LSC_NUMBER_SIGNED ? LSC_TYPE_I64 : LSC_TYPE_U64;
        } else {
            return fail(p, "a parameter's type is u64, i64, bool or span");
        }
        if (!advance(p)) return false;
        APPEND(params, &tail, param);
        if (is(p, LSC_TK_RPAREN)) break;
        if (!expect(p, LSC_TK_COMMA, "expected ',' or ')' after a parameter")) return false;
    }
    return advance(p);
}

static lsc_decl *parse_decl(parser *p) {
    lsc_decl *d = allocate(p, sizeof *d);
    if (d == NULL) return NULL;
    d->pos = here(p);

    if (is_word(p, "import")) {
        d->kind = LSC_D_IMPORT;
        if (!advance(p)) return NULL;
        if (!is(p, LSC_TK_STRING) || p->tok.bytes.length == 0) {
            fail(p, "expected the path to import, as a string");
            return NULL;
        }
        d->bytes = p->tok.bytes;
        if (!advance(p)) return NULL;
    } else if (is_word(p, "const")) {
        d->kind = LSC_D_CONST;
        if (!advance(p) || !take_name(p, &d->name, "expected the constant's name")) return NULL;
        if (!expect(p, LSC_TK_ASSIGN, "expected '=' after the constant's name")) return NULL;
        if ((d->expr = parse_expr(p)) == NULL) return NULL;
    } else if (is_word(p, "enum")) {
        d->kind = LSC_D_ENUM;
        if (!advance(p) || !take_name(p, &d->name, "expected the enum's name")) return NULL;
        if (!expect(p, LSC_TK_COLON, "expected ':' and the enum's width: enum name : u8 { ... }")) return NULL;
        if (!is_keyword(p, LSC_KW_NUMBER) || p->tok.number.format != LSC_NUMBER_UNSIGNED ||
            !(p->tok.number.width == 1 || p->tok.number.order == LSC_ORDER_RUNTIME) ||
            p->tok.number.width == 3) {
            fail(p, "an enum's width is u8, u16, u32 or u64");
            return NULL;
        }
        d->width = p->tok.number.width;
        if (!advance(p) || !expect(p, LSC_TK_LBRACE, "expected '{' and the enum's members")) return NULL;
        lsc_enum_member *tail = NULL;
        while (!is(p, LSC_TK_RBRACE)) {
            lsc_enum_member *m = allocate(p, sizeof *m);
            if (m == NULL) return NULL;
            m->pos = here(p);
            if (!take_name(p, &m->name, "expected a member: name = value;")) return NULL;
            if (!expect(p, LSC_TK_ASSIGN, "expected '=' and the member's value")) return NULL;
            if ((m->value = parse_expr(p)) == NULL) return NULL;
            if (!expect(p, LSC_TK_SEMI, "expected ';' after the member's value")) return NULL;
            APPEND(&d->members, &tail, m);
        }
        if (d->members == NULL) {
            fail(p, "an enum with no members");
            return NULL;
        }
        if (!advance(p)) return NULL;
        return d;                                  /* no ';' after the '}' */
    } else if (is_word(p, "class")) {
        d->kind = LSC_D_CLASS;
        if (!advance(p) || !take_name(p, &d->name, "expected the class's name")) return NULL;
        if (!expect(p, LSC_TK_ASSIGN, "expected '=' after the class's name")) return NULL;
        if ((d->class = parse_class_expr(p)) == NULL) return NULL;
    } else if (is_word(p, "rule") || is_word(p, "unit")) {
        d->kind = is_word(p, "rule") ? LSC_D_RULE : LSC_D_UNIT;
        if (!advance(p) || !take_name(p, &d->name, "expected the name being declared")) return NULL;
        if (!parse_params(p, &d->params)) return NULL;
        if (d->kind == LSC_D_UNIT) {
            if (!is_word(p, "limit")) {
                fail(p, "expected limit: a unit has a limit in bytes");
                return NULL;
            }
            if (!advance(p) || (d->expr = parse_expr(p)) == NULL) return NULL;
            if (is_word(p, "depth")) {
                if (!advance(p) || (d->depth = parse_expr(p)) == NULL) return NULL;
            }
        }
        if (!expect(p, LSC_TK_ASSIGN, d->kind == LSC_D_UNIT ? "expected '=' and the unit's term"
                                                             : "expected '=' and the rule's term")) {
            return NULL;
        }
        if ((d->term = parse_term(p)) == NULL) return NULL;
    } else if (is_word(p, "protocol")) {
        d->kind = LSC_D_PROTOCOL;
        if (!advance(p) || !take_name(p, &d->name, "expected the protocol's name")) return NULL;
        if (!parse_params(p, &d->params)) return NULL;
        if (is_word(p, "depth")) {
            if (!advance(p) || (d->depth = parse_expr(p)) == NULL) return NULL;
        }
        d->body = parse_block(p);
        return p->failed ? NULL : d;               /* no ';' after the block */
    } else {
        fail(p, "expected a declaration: import, const, enum, class, rule, unit or protocol");
        return NULL;
    }
    if (!expect(p, LSC_TK_SEMI, "expected ';' to end the declaration")) {
        return NULL;
    }
    return d;
}

lsc_file *lsc_parse(const lsc_source *source, lsc_memory *memory, lsc_error *error) {
    parser p = { .memory = memory, .error = error, .source = source };
    *error = (lsc_error){0};
    if (source->length > LSC_MAX_SOURCE) {
        fail_at(&p, 0, 0, "a source over 16 MiB");
        return NULL;
    }
    lsc_lex_init(&p.lexer, source, memory, error);
    lsc_file *file = allocate(&p, sizeof *file);
    if (file == NULL || !advance(&p)) {
        return NULL;
    }
    file->source = source;
    lsc_decl *tail = NULL;
    while (!is(&p, LSC_TK_EOF)) {
        lsc_decl *d = parse_decl(&p);
        if (d == NULL) {
            return NULL;
        }
        APPEND(&file->decls, &tail, d);
    }
    return file;
}
