/*
 * dump.c — the syntax tree as S-expressions, one declaration a line.
 *
 * It's what `lsc --tree` prints and what tests/lsc/parse/ compares, so it
 * shows every decision the parser made: how terms group, which operator
 * binds tighter, what a literal decoded to. Literals and classes are
 * written back canonically: a class as its ranges, in order.
 */

#include "lsc.h"

typedef struct {
    const lsc_sink *out;
} dumper;

static void put(dumper *d, const char *text) {
    size_t n = 0;
    while (text[n] != '\0') {
        n++;
    }
    d->out->write(d->out->context, (const uint8_t *)text, n);
}

static void put_bytes(dumper *d, lsc_bytes bytes) {
    d->out->write(d->out->context, bytes.data, bytes.length);
}

static void put_u64(dumper *d, uint64_t value) {
    char text[21];
    int i = 20;
    text[i] = '\0';
    do {
        text[--i] = (char)('0' + value % 10);
        value /= 10;
    } while (value != 0);
    put(d, text + i);
}

/* Where a byte is written back, which says what must be escaped. */
typedef enum { IN_STRING, IN_CHAR, IN_CLASS } quoting;

static void put_escaped_byte(dumper *d, uint8_t b, quoting where) {
    static const char hex[] = "0123456789abcdef";
    char text[5] = {0};
    if (b == '\r') { put(d, "\\r"); return; }
    if (b == '\n') { put(d, "\\n"); return; }
    if (b == '\t') { put(d, "\\t"); return; }
    if (b == '\\') { put(d, "\\\\"); return; }
    /* In a class, NUL is \x00: "\0" before a digit, as in [\00-7], misleads. */
    if (b == 0 && where != IN_CLASS) { put(d, "\\0"); return; }
    if ((where == IN_STRING && b == '"') || (where == IN_CHAR && b == '\'') ||
        (where == IN_CLASS && (b == ']' || b == '-' || b == '^'))) {
        text[0] = '\\';
        text[1] = (char)b;
        put(d, text);
        return;
    }
    if (b >= 0x20 && b < 0x7f) {
        text[0] = (char)b;
        put(d, text);
        return;
    }
    text[0] = '\\';
    text[1] = 'x';
    text[2] = hex[b >> 4];
    text[3] = hex[b & 15];
    put(d, text);
}

static void put_string(dumper *d, lsc_bytes bytes, bool icase) {
    put(d, icase ? "i\"" : "\"");
    for (uint32_t i = 0; i < bytes.length; i++) {
        put_escaped_byte(d, bytes.data[i], IN_STRING);
    }
    put(d, "\"");
}

static void put_class(dumper *d, const lsc_byteset *set) {
    put(d, "[");
    unsigned b = 0;
    while (b < 256) {
        if (!lsc_byteset_has(set, b)) {
            b++;
            continue;
        }
        unsigned end = b;
        while (end + 1 < 256 && lsc_byteset_has(set, end + 1)) {
            end++;
        }
        put_escaped_byte(d, (uint8_t)b, IN_CLASS);
        if (end > b) {
            if (end > b + 1) {
                put(d, "-");
            }
            put_escaped_byte(d, (uint8_t)end, IN_CLASS);
        }
        b = end + 1;
    }
    put(d, "]");
}

static void put_number(dumper *d, lsc_number n) {
    static const char *const bits[] = { "", "8", "16", "24", "32", "", "", "", "64" };
    put(d, n.format == LSC_NUMBER_UNSIGNED ? "u" : n.format == LSC_NUMBER_SIGNED ? "i" : "f");
    put(d, bits[n.width]);
    put(d, n.order == LSC_ORDER_BIG ? "be" : n.order == LSC_ORDER_LITTLE ? "le" : "");
}

static void dump_term(dumper *d, const lsc_term *t);

static void dump_expr(dumper *d, const lsc_expr *e);

static void dump_exprs(dumper *d, const lsc_expr_list *list) {
    for (; list != NULL; list = list->next) {
        put(d, " ");
        if (list->where != NULL) {
            put(d, "(where ");
            dump_expr(d, list->expr);
            put(d, " ");
            dump_expr(d, list->where);
            put(d, ")");
        } else {
            dump_expr(d, list->expr);
        }
    }
}

static const char *op_text(lsc_op op) {
    switch (op) {
    case LSC_OP_NEG:      return "-";
    case LSC_OP_NOT:      return "not";
    case LSC_OP_OR:       return "or";
    case LSC_OP_AND:      return "and";
    case LSC_OP_EQ:       return "==";
    case LSC_OP_NE:       return "!=";
    case LSC_OP_IEQ:      return "~=";
    case LSC_OP_LT:       return "<";
    case LSC_OP_LE:       return "<=";
    case LSC_OP_GT:       return ">";
    case LSC_OP_GE:       return ">=";
    case LSC_OP_ADD:      return "+";
    case LSC_OP_SUB:      return "-";
    case LSC_OP_MUL:      return "*";
    case LSC_OP_DIV:      return "/";
    case LSC_OP_MOD:      return "%";
    case LSC_OP_AND_BITS: return "&";
    case LSC_OP_SHL:      return "<<";
    case LSC_OP_SHR:      return ">>";
    case LSC_OP_POW:      return "^";
    }
    return "?";
}

static void dump_expr(dumper *d, const lsc_expr *e) {
    switch ((lsc_expr_kind)e->kind) {
    case LSC_E_INT:
        if (e->is_char) {
            put(d, "'");
            put_escaped_byte(d, (uint8_t)e->value, IN_CHAR);
            put(d, "'");
        } else {
            put_u64(d, e->value);
        }
        return;
    case LSC_E_STRING:  put_string(d, e->bytes, false); return;
    case LSC_E_BOOL:    put(d, e->value ? "true" : "false"); return;
    case LSC_E_NAME:    put_bytes(d, e->name); return;
    case LSC_E_IT:      put(d, "it"); return;
    case LSC_E_ACC:     put(d, "acc"); return;
    case LSC_E_INDEX:   put(d, "index"); return;
    case LSC_E_MATCHED: put(d, "matched"); return;
    case LSC_E_LEFT:    put(d, "left"); return;
    case LSC_E_MORE:    put(d, "more"); return;
    case LSC_E_CLASS:   put_class(d, &e->class); return;
    case LSC_E_UNARY:
        put(d, "(");
        put(d, op_text((lsc_op)e->op));
        put(d, " ");
        dump_expr(d, e->a);
        put(d, ")");
        return;
    case LSC_E_BINARY:
        put(d, "(");
        put(d, op_text((lsc_op)e->op));
        put(d, " ");
        dump_expr(d, e->a);
        put(d, " ");
        dump_expr(d, e->b);
        put(d, ")");
        return;
    case LSC_E_IF:
        put(d, "(if ");
        dump_expr(d, e->a);
        put(d, " ");
        dump_expr(d, e->b);
        put(d, " ");
        dump_expr(d, e->c);
        put(d, ")");
        return;
    case LSC_E_CALL:
        put(d, "(call ");
        put_bytes(d, e->name);
        dump_exprs(d, e->args);
        put(d, ")");
        return;
    case LSC_E_FIELD:
        put(d, "(. ");
        dump_expr(d, e->a);
        put(d, " ");
        put_bytes(d, e->name);
        put(d, ")");
        return;
    case LSC_E_SUBSCRIPT:
        put(d, "(at ");
        dump_expr(d, e->a);
        put(d, " ");
        dump_expr(d, e->b);
        put(d, ")");
        return;
    case LSC_E_AS:
        put(d, "(as ");
        dump_expr(d, e->a);
        put(d, " ");
        dump_term(d, e->term);
        put(d, ")");
        return;
    case LSC_E_IS:
        put(d, "(is ");
        dump_expr(d, e->a);
        put(d, " ");
        put_bytes(d, e->name);
        put(d, ")");
        return;
    case LSC_E_IN:
        put(d, "(in ");
        dump_expr(d, e->a);
        put(d, " ");
        dump_expr(d, e->b);
        put(d, ")");
        return;
    }
}

/* A quantifier around `inner`, which writes the term or nothing. */
static void dump_quant(dumper *d, const lsc_quant *q) {
    switch ((lsc_quant_kind)q->kind) {
    case LSC_Q_NONE:     return;
    case LSC_Q_OPTIONAL: put(d, " ?"); return;
    case LSC_Q_STAR:     put(d, " *"); return;
    case LSC_Q_PLUS:     put(d, " +"); return;
    case LSC_Q_EXACT:
        put(d, " {");
        dump_expr(d, q->min);
        put(d, "}");
        return;
    case LSC_Q_RANGE:
        put(d, " {");
        dump_expr(d, q->min);
        put(d, ",");
        if (q->max != NULL) {
            dump_expr(d, q->max);
        }
        put(d, "}");
        return;
    }
}

static void dump_terms(dumper *d, const lsc_term *t) {
    for (; t != NULL; t = t->next) {
        put(d, " ");
        dump_term(d, t);
    }
}

static void dump_arms(dumper *d, const lsc_arm *arm, bool keys) {
    for (; arm != NULL; arm = arm->next) {
        put(d, " (");
        if (keys) {
            if (arm->keys == NULL) {
                put(d, "_");
            } else {
                put(d, "(keys");
                dump_exprs(d, arm->keys);
                put(d, ")");
            }
            put(d, " ");
        }
        put_bytes(d, arm->tag);
        put(d, " ");
        dump_term(d, arm->term);
        put(d, ")");
    }
}

static void dump_items(dumper *d, const lsc_item *item) {
    for (; item != NULL; item = item->next) {
        put(d, " ");
        switch ((lsc_item_kind)item->kind) {
        case LSC_I_FIELD:
            put(d, "(field ");
            put_bytes(d, item->name);
            put(d, " ");
            dump_term(d, item->term);
            put(d, ")");
            break;
        case LSC_I_TERM:
            dump_term(d, item->term);
            break;
        case LSC_I_LET:
            put(d, "(let ");
            put_bytes(d, item->name);
            put(d, " ");
            dump_expr(d, item->expr);
            put(d, ")");
            break;
        case LSC_I_CHECK:
            put(d, "(check ");
            if (item->name.length > 0) {
                put_bytes(d, item->name);
                put(d, " ");
            }
            dump_expr(d, item->expr);
            put(d, ")");
            break;
        }
    }
}

static void dump_term(dumper *d, const lsc_term *t) {
    switch ((lsc_term_kind)t->kind) {
    case LSC_T_STRING:
        put_string(d, t->bytes, t->icase);
        return;
    case LSC_T_CLASS:
        put_class(d, &t->class);
        return;
    case LSC_T_REF:
        if (t->args == NULL) {
            put_bytes(d, t->name);
            return;
        }
        put(d, "(");
        put_bytes(d, t->name);
        dump_exprs(d, t->args);
        put(d, ")");
        return;
    case LSC_T_NUMBER:
        if (t->number.order != LSC_ORDER_RUNTIME) {
            put_number(d, t->number);
            return;
        }
        put(d, "(");
        put_number(d, t->number);
        put(d, " ");
        dump_expr(d, t->expr);
        put(d, ")");
        return;
    case LSC_T_DIGITS:
        put(d, t->digits == LSC_DIGITS_DEC ? "(dec" : t->digits == LSC_DIGITS_HEX ? "(hex" : "(oct");
        dump_quant(d, &t->quant);
        put(d, ")");
        return;
    case LSC_T_BYTES:
        if (t->count != NULL) {
            put(d, "(bytes ");
            dump_expr(d, t->count);
            put(d, ")");
        } else if (t->delims != NULL) {
            put(d, "(bytes-until");
            dump_exprs(d, t->delims);
            put(d, ")");
        } else {
            put(d, "bytes");
        }
        return;
    case LSC_T_RECORD:
        put(d, "(record");
        dump_items(d, t->items);
        put(d, ")");
        return;
    case LSC_T_SEQ:
        put(d, "(seq");
        dump_terms(d, t->terms);
        put(d, ")");
        return;
    case LSC_T_ALT:
        put(d, "(alt");
        dump_terms(d, t->terms);
        put(d, ")");
        return;
    case LSC_T_REPEAT:
        put(d, "(repeat ");
        dump_term(d, t->body);
        dump_quant(d, &t->quant);
        put(d, ")");
        return;
    case LSC_T_SEP:
        put(d, "(sep ");
        dump_term(d, t->body);
        put(d, " ");
        dump_term(d, t->sep);
        dump_quant(d, &t->quant);
        put(d, ")");
        return;
    case LSC_T_CHOICE:
        put(d, "(choice");
        dump_arms(d, t->arms, false);
        put(d, ")");
        return;
    case LSC_T_MATCH:
        put(d, "(match ");
        dump_expr(d, t->expr);
        dump_arms(d, t->arms, true);
        put(d, ")");
        return;
    case LSC_T_IF:
        put(d, "(if ");
        dump_expr(d, t->expr);
        put(d, " ");
        dump_term(d, t->body);
        put(d, ")");
        return;
    case LSC_T_SIZED:
        put(d, "(sized ");
        put_number(d, t->number);
        if (t->min != NULL) {
            put(d, " ");
            dump_expr(d, t->min);
            put(d, " ");
            dump_expr(d, t->max);
        }
        put(d, " ");
        dump_term(d, t->body);
        put(d, ")");
        return;
    case LSC_T_IN:
        if (t->count != NULL) {
            put(d, "(in ");
            dump_expr(d, t->count);
        } else {
            /* The delimiters in parentheses of their own: the term after
             * them could be a string too. */
            put(d, "(in-until (");
            dump_expr(d, t->delims->expr);
            dump_exprs(d, t->delims->next);
            put(d, ")");
        }
        put(d, " ");
        dump_term(d, t->body);
        put(d, ")");
        return;
    case LSC_T_SPAN:
    case LSC_T_SKIP:
        put(d, t->kind == LSC_T_SPAN ? "(span " : "(skip ");
        dump_term(d, t->body);
        put(d, ")");
        return;
    case LSC_T_PAD:
        put(d, "(pad ");
        dump_expr(d, t->count);
        put(d, " ");
        if (t->pad_any) {
            put(d, "any");
        } else {
            put_string(d, t->bytes, false);
        }
        put(d, ")");
        return;
    case LSC_T_END:
        put(d, "end");
        return;
    case LSC_T_EMPTY:
        put(d, "empty");
        return;
    }
}

static void dump_class_expr(dumper *d, const lsc_class_expr *c) {
    switch ((lsc_class_kind)c->kind) {
    case LSC_C_LITERAL:
        put_class(d, &c->set);
        return;
    case LSC_C_NAME:
        put_bytes(d, c->name);
        return;
    case LSC_C_UNION:
    case LSC_C_DIFFERENCE:
        put(d, c->kind == LSC_C_UNION ? "(+ " : "(- ");
        dump_class_expr(d, c->a);
        put(d, " ");
        dump_class_expr(d, c->b);
        put(d, ")");
        return;
    }
}

static void dump_target(dumper *d, lsc_bytes target, const lsc_expr_list *args) {
    if (args == NULL) {
        put_bytes(d, target);
        return;
    }
    put(d, "(");
    put_bytes(d, target);
    dump_exprs(d, args);
    put(d, ")");
}

static void dump_block(dumper *d, const lsc_stmt *s);

static void dump_stmt(dumper *d, const lsc_stmt *s) {
    switch ((lsc_stmt_kind)s->kind) {
    case LSC_S_LET:
        put(d, "(let ");
        put_bytes(d, s->name);
        put(d, " ");
        if (s->count != NULL) {
            put(d, "(in ");
            dump_expr(d, s->count);
            put(d, " ");
            dump_target(d, s->target, s->args);
            put(d, ")");
        } else {
            dump_target(d, s->target, s->args);
        }
        put(d, ")");
        return;
    case LSC_S_SKIP:
        put(d, "(skip ");
        dump_target(d, s->target, s->args);
        put(d, ")");
        return;
    case LSC_S_SKIP_UNTIL:
        put(d, "(skip-until");
        dump_exprs(d, s->delims);
        put(d, ")");
        return;
    case LSC_S_DELIVER:
        put(d, "(deliver ");
        put_bytes(d, s->name);
        put(d, ")");
        return;
    case LSC_S_DATA:
        put(d, "(data ");
        dump_expr(d, s->expr);
        put(d, ")");
        return;
    case LSC_S_DATA_UNTIL:
        put(d, "(data-until");
        dump_exprs(d, s->delims);
        put(d, ")");
        return;
    case LSC_S_DATA_TO_END:
        put(d, "data_to_end");
        return;
    case LSC_S_SKIP_TO_END:
        put(d, "skip_to_end");
        return;
    case LSC_S_RUN:
        put(d, s->delims != NULL ? "(run-until " : "(run ");
        dump_target(d, s->target, s->args);
        dump_exprs(d, s->delims);
        put(d, ")");
        return;
    case LSC_S_SIGNAL:
        put(d, "(signal ");
        put_bytes(d, s->name);
        put(d, ")");
        return;
    case LSC_S_ALIGN:
        put(d, "(align ");
        dump_expr(d, s->expr);
        put(d, " ");
        if (s->pad_any) {
            put(d, "any");
        } else {
            put_string(d, s->bytes, false);
        }
        put(d, ")");
        return;
    case LSC_S_CHECK:
        put(d, "(check ");
        if (s->name.length > 0) {
            put_bytes(d, s->name);
            put(d, " ");
        }
        dump_expr(d, s->expr);
        put(d, ")");
        return;
    case LSC_S_VAR:
    case LSC_S_ASSIGN:
        put(d, s->kind == LSC_S_VAR ? "(var " : "(= ");
        put_bytes(d, s->name);
        put(d, " ");
        dump_expr(d, s->expr);
        put(d, ")");
        return;
    case LSC_S_IF:
        put(d, "(if ");
        dump_expr(d, s->expr);
        put(d, " ");
        dump_block(d, s->body);
        if (s->orelse != NULL) {
            put(d, " ");
            if (s->orelse->kind == LSC_S_IF && s->orelse->next == NULL) {
                dump_stmt(d, s->orelse);
            } else {
                dump_block(d, s->orelse);
            }
        }
        put(d, ")");
        return;
    case LSC_S_LOOP:
        put(d, "(loop ");
        dump_block(d, s->body);
        put(d, ")");
        return;
    case LSC_S_WHILE:
        put(d, "(while ");
        dump_expr(d, s->expr);
        put(d, " ");
        dump_block(d, s->body);
        put(d, ")");
        return;
    case LSC_S_BREAK:
        put(d, "break");
        return;
    case LSC_S_END:
        put(d, "end");
        return;
    }
}

static void dump_block(dumper *d, const lsc_stmt *s) {
    put(d, "(block");
    for (; s != NULL; s = s->next) {
        put(d, " ");
        dump_stmt(d, s);
    }
    put(d, ")");
}

static void dump_params(dumper *d, const lsc_param *param) {
    static const char *const types[] = { "u64", "i64", "bool", "span" };
    if (param == NULL) {
        return;
    }
    put(d, " (params");
    for (; param != NULL; param = param->next) {
        put(d, " (");
        put_bytes(d, param->name);
        put(d, " ");
        put(d, types[param->type]);
        put(d, ")");
    }
    put(d, ")");
}

void lsc_dump(const lsc_file *file, const lsc_sink *out) {
    dumper dd = { out };
    dumper *d = &dd;
    for (const lsc_decl *decl = file->decls; decl != NULL; decl = decl->next) {
        switch ((lsc_decl_kind)decl->kind) {
        case LSC_D_IMPORT:
            put(d, "(import ");
            put_string(d, decl->bytes, false);
            break;
        case LSC_D_CONST:
            put(d, "(const ");
            put_bytes(d, decl->name);
            put(d, " ");
            dump_expr(d, decl->expr);
            break;
        case LSC_D_ENUM:
            put(d, "(enum ");
            put_bytes(d, decl->name);
            put(d, decl->width == 1 ? " u8" : decl->width == 2 ? " u16" : decl->width == 4 ? " u32" : " u64");
            for (const lsc_enum_member *m = decl->members; m != NULL; m = m->next) {
                put(d, " (");
                put_bytes(d, m->name);
                put(d, " ");
                dump_expr(d, m->value);
                put(d, ")");
            }
            break;
        case LSC_D_CLASS:
            put(d, "(class ");
            put_bytes(d, decl->name);
            put(d, " ");
            dump_class_expr(d, decl->class);
            break;
        case LSC_D_RULE:
        case LSC_D_UNIT:
            put(d, decl->kind == LSC_D_RULE ? "(rule " : "(unit ");
            put_bytes(d, decl->name);
            dump_params(d, decl->params);
            if (decl->kind == LSC_D_UNIT) {
                put(d, " (limit ");
                dump_expr(d, decl->expr);
                put(d, ")");
                if (decl->depth != NULL) {
                    put(d, " (depth ");
                    dump_expr(d, decl->depth);
                    put(d, ")");
                }
            }
            put(d, " ");
            dump_term(d, decl->term);
            break;
        case LSC_D_PROTOCOL:
            put(d, "(protocol ");
            put_bytes(d, decl->name);
            dump_params(d, decl->params);
            if (decl->depth != NULL) {
                put(d, " (depth ");
                dump_expr(d, decl->depth);
                put(d, ")");
            }
            put(d, " ");
            dump_block(d, decl->body);
            break;
        }
        put(d, ")\n");
    }
}
