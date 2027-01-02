/*
 * lex.h — lsc's lexer, shared by the parser and the tests.
 *
 * Tokens are read one at a time. A byte class, [...], is read only when the
 * parser asks for one after a '[' token, since only the parser knows whether
 * that '[' starts a class or a subscript.
 */

#ifndef LSC_LEX_H
#define LSC_LEX_H

#include "lsc.h"

typedef enum {
    LSC_TK_EOF,
    LSC_TK_NAME,         /* a name or a reserved word: see keyword */
    LSC_TK_INT,          /* value */
    LSC_TK_CHAR,         /* 'x': value */
    LSC_TK_STRING,       /* "...": bytes, decoded */
    LSC_TK_ISTRING,      /* i"...": bytes, decoded */
    LSC_TK_SEMI,         /* ; */
    LSC_TK_COLON,        /* : */
    LSC_TK_COMMA,        /* , */
    LSC_TK_DOT,          /* . */
    LSC_TK_DOTDOT,       /* .. */
    LSC_TK_ASSIGN,       /* = */
    LSC_TK_ARROW,        /* => */
    LSC_TK_EQ,           /* == */
    LSC_TK_NE,           /* != */
    LSC_TK_IEQ,          /* ~= */
    LSC_TK_LT,           /* < */
    LSC_TK_LE,           /* <= */
    LSC_TK_GT,           /* > */
    LSC_TK_GE,           /* >= */
    LSC_TK_PLUS,         /* + */
    LSC_TK_MINUS,        /* - */
    LSC_TK_STAR,         /* * */
    LSC_TK_SLASH,        /* / */
    LSC_TK_PERCENT,      /* % */
    LSC_TK_AMP,          /* & */
    LSC_TK_SHL,          /* << */
    LSC_TK_SHR,          /* >> */
    LSC_TK_CARET,        /* ^ */
    LSC_TK_PIPE,         /* | */
    LSC_TK_QUESTION,     /* ? */
    LSC_TK_LPAREN,       /* ( */
    LSC_TK_RPAREN,       /* ) */
    LSC_TK_LBRACKET,     /* [ */
    LSC_TK_RBRACKET,     /* ] */
    LSC_TK_LBRACE,       /* { */
    LSC_TK_RBRACE,       /* } */
} lsc_token_kind;

/* The reserved words: no declaration, field, parameter, tag or variable can
 * be named one (docs/language.md, Files, imports and lexical rules). The
 * declaration words, limit, depth and data are not reserved: the parser
 * knows them by their place. */
typedef enum {
    LSC_KW_NONE,
    /* terms */
    LSC_KW_BYTES, LSC_KW_SEP, LSC_KW_CHOICE, LSC_KW_MATCH, LSC_KW_IF,
    LSC_KW_SIZED, LSC_KW_IN, LSC_KW_SPAN, LSC_KW_SKIP, LSC_KW_PAD,
    LSC_KW_END, LSC_KW_EMPTY, LSC_KW_DEC, LSC_KW_HEX, LSC_KW_OCT,
    LSC_KW_UNTIL, LSC_KW_NUMBER, LSC_KW_BOOL, LSC_KW_UNDERSCORE,
    /* expressions */
    LSC_KW_AND, LSC_KW_OR, LSC_KW_NOT, LSC_KW_TRUE, LSC_KW_FALSE,
    LSC_KW_IT, LSC_KW_ACC, LSC_KW_INDEX, LSC_KW_MATCHED, LSC_KW_LEFT,
    LSC_KW_MORE, LSC_KW_AS, LSC_KW_IS, LSC_KW_WHERE, LSC_KW_THEN,
    LSC_KW_ELSE,
    /* records and protocols */
    LSC_KW_LET, LSC_KW_CHECK, LSC_KW_VAR, LSC_KW_DELIVER, LSC_KW_RUN,
    LSC_KW_SIGNAL, LSC_KW_ALIGN, LSC_KW_LOOP, LSC_KW_WHILE, LSC_KW_BREAK,
    LSC_KW_DATA_TO_END, LSC_KW_SKIP_TO_END,
} lsc_keyword;

typedef struct {
    uint8_t    kind;       /* lsc_token_kind */
    uint8_t    keyword;    /* lsc_keyword, for LSC_TK_NAME */
    bool       adjacent;   /* nothing between it and the token before it */
    uint32_t   offset;
    uint32_t   length;
    uint64_t   value;      /* an integer's or a char's */
    lsc_number number;     /* for LSC_KW_NUMBER: which number type */
    lsc_bytes  bytes;      /* a string's bytes, decoded; a name's text */
} lsc_token;

typedef struct {
    const lsc_source *source;
    lsc_memory       *memory;
    lsc_error        *error;
    uint32_t          at;        /* the next byte to read */
    uint32_t          last_end;  /* where the last token ended */
} lsc_lexer;

/* Start reading `source`. Errors go to `error`. */
void lsc_lex_init(lsc_lexer *lexer, const lsc_source *source, lsc_memory *memory,
                  lsc_error *error);

/* Read the next token into `token`. False on an error, which is in the
 * lexer's error. */
bool lsc_lex_next(lsc_lexer *lexer, lsc_token *token);

/* Read the rest of a byte class whose '[' was the last token read, up to and
 * with its ']'. The class is in `set`; `end` is the offset after the ']'. */
bool lsc_lex_class(lsc_lexer *lexer, lsc_byteset *set, uint32_t *end);

/* The reserved word `text` is, and its number type for LSC_KW_NUMBER; or
 * LSC_KW_NONE. */
lsc_keyword lsc_keyword_of(const uint8_t *text, uint32_t length, lsc_number *number);

/* Whether `text` is a name or a reserved word as the lexer reads them. */
bool lsc_is_word(const uint8_t *text, uint32_t length);

#endif /* LSC_LEX_H */
