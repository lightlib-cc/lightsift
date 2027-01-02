/*
 * lex.c — lsc's lexer: LSS source to tokens (docs/language.md, Files,
 * imports and lexical rules).
 *
 * A source is UTF-8. Bytes above 0x7f may appear only in comments and string
 * literals, where they must form valid UTF-8; control bytes but tab, CR and
 * LF may appear nowhere. Every other mistake stops the lexer with an error
 * at the byte it found.
 */

#include "lex.h"

void *lsc_allocate(lsc_memory *memory, size_t size) {
    size_t start = (memory->used + 7) & ~(size_t)7;
    if (start < memory->used || start > memory->size || size > memory->size - start) {
        return NULL;
    }
    memory->used = start + size;
    uint8_t *p = memory->base + start;
    for (size_t i = 0; i < size; i++) {
        p[i] = 0;
    }
    return p;
}

/* --- Reserved words --------------------------------------------------------- */

typedef struct {
    const char *text;
    uint8_t     keyword;
    lsc_number  number;
} keyword_entry;

#define NUM(w, f, o) { (w), LSC_NUMBER_##f, LSC_ORDER_##o }

static const keyword_entry keywords[] = {
    { "bytes", LSC_KW_BYTES, {0} },     { "sep", LSC_KW_SEP, {0} },
    { "choice", LSC_KW_CHOICE, {0} },   { "match", LSC_KW_MATCH, {0} },
    { "if", LSC_KW_IF, {0} },           { "sized", LSC_KW_SIZED, {0} },
    { "in", LSC_KW_IN, {0} },           { "span", LSC_KW_SPAN, {0} },
    { "skip", LSC_KW_SKIP, {0} },       { "pad", LSC_KW_PAD, {0} },
    { "end", LSC_KW_END, {0} },         { "empty", LSC_KW_EMPTY, {0} },
    { "dec", LSC_KW_DEC, {0} },         { "hex", LSC_KW_HEX, {0} },
    { "oct", LSC_KW_OCT, {0} },         { "until", LSC_KW_UNTIL, {0} },
    { "bool", LSC_KW_BOOL, {0} },       { "_", LSC_KW_UNDERSCORE, {0} },
    { "and", LSC_KW_AND, {0} },         { "or", LSC_KW_OR, {0} },
    { "not", LSC_KW_NOT, {0} },         { "true", LSC_KW_TRUE, {0} },
    { "false", LSC_KW_FALSE, {0} },     { "it", LSC_KW_IT, {0} },
    { "acc", LSC_KW_ACC, {0} },         { "index", LSC_KW_INDEX, {0} },
    { "matched", LSC_KW_MATCHED, {0} }, { "left", LSC_KW_LEFT, {0} },
    { "more", LSC_KW_MORE, {0} },       { "as", LSC_KW_AS, {0} },
    { "is", LSC_KW_IS, {0} },           { "where", LSC_KW_WHERE, {0} },
    { "then", LSC_KW_THEN, {0} },       { "else", LSC_KW_ELSE, {0} },
    { "let", LSC_KW_LET, {0} },         { "check", LSC_KW_CHECK, {0} },
    { "var", LSC_KW_VAR, {0} },         { "deliver", LSC_KW_DELIVER, {0} },
    { "run", LSC_KW_RUN, {0} },         { "signal", LSC_KW_SIGNAL, {0} },
    { "align", LSC_KW_ALIGN, {0} },     { "loop", LSC_KW_LOOP, {0} },
    { "while", LSC_KW_WHILE, {0} },     { "break", LSC_KW_BREAK, {0} },
    { "data_to_end", LSC_KW_DATA_TO_END, {0} },
    { "skip_to_end", LSC_KW_SKIP_TO_END, {0} },
    /* The number types. The ones without an order, but u8 and i8, take it
     * in parentheses: u32(o). */
    { "u8",    LSC_KW_NUMBER, NUM(1, UNSIGNED, NONE) },
    { "u16be", LSC_KW_NUMBER, NUM(2, UNSIGNED, BIG) },
    { "u16le", LSC_KW_NUMBER, NUM(2, UNSIGNED, LITTLE) },
    { "u24be", LSC_KW_NUMBER, NUM(3, UNSIGNED, BIG) },
    { "u24le", LSC_KW_NUMBER, NUM(3, UNSIGNED, LITTLE) },
    { "u32be", LSC_KW_NUMBER, NUM(4, UNSIGNED, BIG) },
    { "u32le", LSC_KW_NUMBER, NUM(4, UNSIGNED, LITTLE) },
    { "u64be", LSC_KW_NUMBER, NUM(8, UNSIGNED, BIG) },
    { "u64le", LSC_KW_NUMBER, NUM(8, UNSIGNED, LITTLE) },
    { "i8",    LSC_KW_NUMBER, NUM(1, SIGNED, NONE) },
    { "i16be", LSC_KW_NUMBER, NUM(2, SIGNED, BIG) },
    { "i16le", LSC_KW_NUMBER, NUM(2, SIGNED, LITTLE) },
    { "i32be", LSC_KW_NUMBER, NUM(4, SIGNED, BIG) },
    { "i32le", LSC_KW_NUMBER, NUM(4, SIGNED, LITTLE) },
    { "i64be", LSC_KW_NUMBER, NUM(8, SIGNED, BIG) },
    { "i64le", LSC_KW_NUMBER, NUM(8, SIGNED, LITTLE) },
    { "f32be", LSC_KW_NUMBER, NUM(4, FLOAT, BIG) },
    { "f32le", LSC_KW_NUMBER, NUM(4, FLOAT, LITTLE) },
    { "f64be", LSC_KW_NUMBER, NUM(8, FLOAT, BIG) },
    { "f64le", LSC_KW_NUMBER, NUM(8, FLOAT, LITTLE) },
    { "u16",   LSC_KW_NUMBER, NUM(2, UNSIGNED, RUNTIME) },
    { "u32",   LSC_KW_NUMBER, NUM(4, UNSIGNED, RUNTIME) },
    { "u64",   LSC_KW_NUMBER, NUM(8, UNSIGNED, RUNTIME) },
    { "i16",   LSC_KW_NUMBER, NUM(2, SIGNED, RUNTIME) },
    { "i32",   LSC_KW_NUMBER, NUM(4, SIGNED, RUNTIME) },
    { "i64",   LSC_KW_NUMBER, NUM(8, SIGNED, RUNTIME) },
    { "f32",   LSC_KW_NUMBER, NUM(4, FLOAT, RUNTIME) },
    { "f64",   LSC_KW_NUMBER, NUM(8, FLOAT, RUNTIME) },
};

lsc_keyword lsc_keyword_of(const uint8_t *text, uint32_t length, lsc_number *number) {
    for (size_t k = 0; k < sizeof keywords / sizeof keywords[0]; k++) {
        const char *word = keywords[k].text;
        uint32_t i = 0;
        while (i < length && word[i] != '\0' && (uint8_t)word[i] == text[i]) {
            i++;
        }
        if (i == length && word[i] == '\0') {
            if (number != NULL) {
                *number = keywords[k].number;
            }
            return (lsc_keyword)keywords[k].keyword;
        }
    }
    return LSC_KW_NONE;
}

/* --- Characters ------------------------------------------------------------- */

static bool is_name_start(uint8_t c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}

static bool is_name_char(uint8_t c) {
    return is_name_start(c) || (c >= '0' && c <= '9');
}

bool lsc_is_word(const uint8_t *text, uint32_t length) {
    if (length == 0 || !is_name_start(text[0])) {
        return false;
    }
    for (uint32_t i = 1; i < length; i++) {
        if (!is_name_char(text[i])) {
            return false;
        }
    }
    return true;
}

static int hex_value(uint8_t c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

/* The length of the valid UTF-8 sequence at p, of a multi-byte character,
 * or 0 (RFC 3629: no overlong forms, no surrogates, nothing above
 * U+10FFFF). */
static uint32_t utf8_length(const uint8_t *p, uint32_t left) {
    uint8_t c = p[0];
    uint32_t n;
    uint8_t lo = 0x80, hi = 0xbf;
    if (c >= 0xc2 && c <= 0xdf) {
        n = 2;
    } else if (c >= 0xe0 && c <= 0xef) {
        n = 3;
        if (c == 0xe0) lo = 0xa0;
        if (c == 0xed) hi = 0x9f;
    } else if (c >= 0xf0 && c <= 0xf4) {
        n = 4;
        if (c == 0xf0) lo = 0x90;
        if (c == 0xf4) hi = 0x8f;
    } else {
        return 0;
    }
    if (left < n || p[1] < lo || p[1] > hi) {
        return 0;
    }
    for (uint32_t i = 2; i < n; i++) {
        if (p[i] < 0x80 || p[i] > 0xbf) {
            return 0;
        }
    }
    return n;
}

/* A control byte: tab and line feed aside, which are space. A carriage
 * return is one too, but before a line feed, where it's space. */
static bool is_control(uint8_t c) {
    return (c < 0x20 && c != '\t' && c != '\n') || c == 0x7f;
}

/* The Unicode bidirectional controls, U+202A to U+202E and U+2066 to
 * U+2069, from their UTF-8 bytes. In a comment or a string they can make
 * a line show in another order than lsc reads it ("Trojan Source",
 * CVE-2021-42574), so lsc refuses them. */
static bool is_bidi_control(const uint8_t *p, uint32_t n) {
    return n == 3 && p[0] == 0xe2 &&
           ((p[1] == 0x80 && p[2] >= 0xaa && p[2] <= 0xae) || (p[1] == 0x81 && p[2] >= 0xa6 && p[2] <= 0xa9));
}

/* --- Errors ----------------------------------------------------------------- */

static bool fail(lsc_lexer *lexer, uint32_t offset, uint32_t length, const char *message) {
    lexer->error->pos.file = lexer->source->id;
    lexer->error->pos.offset = offset;
    lexer->error->length = length;
    lexer->error->message = message;
    return false;
}

/* --- Tokens ----------------------------------------------------------------- */

void lsc_lex_init(lsc_lexer *lexer, const lsc_source *source, lsc_memory *memory,
                  lsc_error *error) {
    lexer->source = source;
    lexer->memory = memory;
    lexer->error = error;
    lexer->at = 0;
    lexer->last_end = 0;
}

/* Skip whitespace and comments, checking the bytes skipped. */
static bool skip_space(lsc_lexer *lexer) {
    const uint8_t *text = lexer->source->text;
    uint32_t length = lexer->source->length;
    while (lexer->at < length) {
        uint8_t c = text[lexer->at];
        if (c == ' ' || c == '\t' || c == '\n') {
            lexer->at++;
        } else if (c == '\r') {
            if (lexer->at + 1 >= length || text[lexer->at + 1] != '\n') {
                return fail(lexer, lexer->at, 1, "a carriage return with no line feed after it");
            }
            lexer->at += 2;
        } else if (c == '#') {
            while (lexer->at < length && text[lexer->at] != '\n' &&
                   !(text[lexer->at] == '\r' && lexer->at + 1 < length && text[lexer->at + 1] == '\n')) {
                uint8_t d = text[lexer->at];
                if (d >= 0x80) {
                    uint32_t n = utf8_length(text + lexer->at, length - lexer->at);
                    if (n == 0) {
                        return fail(lexer, lexer->at, 1, "a byte that isn't UTF-8, in a comment");
                    }
                    if (is_bidi_control(text + lexer->at, n)) {
                        return fail(lexer, lexer->at, n, "a Unicode bidirectional control, which can make a line read in another order");
                    }
                    lexer->at += n;
                } else if (is_control(d)) {
                    return fail(lexer, lexer->at, 1, "a control byte in a comment");
                } else {
                    lexer->at++;
                }
            }
        } else {
            break;
        }
    }
    return true;
}

/* One byte of a string, a char literal or a class: a plain byte or an
 * escape. The caller has handled its closing delimiter. `in_class` allows
 * the class escapes \], \- and \^. Sets *byte and advances. */
static bool read_byte(lsc_lexer *lexer, bool in_class, uint8_t *byte) {
    const uint8_t *text = lexer->source->text;
    uint32_t length = lexer->source->length;
    uint32_t start = lexer->at;
    uint8_t c = text[lexer->at];
    if (c != '\\') {
        if (is_control(c) || c == '\t') {
            return fail(lexer, start, 1, "a control byte here: write it as an escape, such as \\t or \\x00");
        }
        *byte = c;
        lexer->at++;
        return true;
    }
    if (lexer->at + 1 >= length) {
        return fail(lexer, start, 1, "an escape at the end of the file");
    }
    uint8_t e = text[lexer->at + 1];
    lexer->at += 2;
    switch (e) {
    case 'r':  *byte = '\r'; return true;
    case 'n':  *byte = '\n'; return true;
    case 't':  *byte = '\t'; return true;
    case '0':  *byte = 0;    return true;
    case '\\': *byte = '\\'; return true;
    case '"':  *byte = '"';  return true;
    case '\'': *byte = '\''; return true;
    case 'x': {
        int hi = lexer->at < length ? hex_value(text[lexer->at]) : -1;
        int lo = lexer->at + 1 < length ? hex_value(text[lexer->at + 1]) : -1;
        if (hi < 0 || lo < 0) {
            return fail(lexer, start, lexer->at - start, "\\x takes two hex digits");
        }
        lexer->at += 2;
        *byte = (uint8_t)(hi * 16 + lo);
        return true;
    }
    case ']':
    case '-':
    case '^':
        if (in_class) {
            *byte = e;
            return true;
        }
        break;
    default:
        break;
    }
    return fail(lexer, start, 2, in_class
        ? "an unknown escape: a class takes \\r \\n \\t \\0 \\\\ \\\" \\' \\xHH \\] \\- and \\^"
        : "an unknown escape: a literal takes \\r \\n \\t \\0 \\\\ \\\" \\' and \\xHH");
}

static bool read_string(lsc_lexer *lexer, lsc_token *token) {
    const uint8_t *text = lexer->source->text;
    uint32_t length = lexer->source->length;
    uint32_t open = lexer->at;
    lexer->at++;                                   /* the opening quote */

    /* The decoded bytes are no more than the source's, so allocate those. */
    uint32_t end = lexer->at;
    while (end < length && text[end] != '"' && text[end] != '\n') {
        end += (text[end] == '\\' && end + 1 < length) ? 2 : 1;
    }
    uint8_t *bytes = lsc_allocate(lexer->memory, end - lexer->at + 1);
    if (bytes == NULL) {
        return fail(lexer, open, 1, "out of memory");
    }
    uint32_t n = 0;
    for (;;) {
        if (lexer->at >= length || text[lexer->at] == '\n') {
            return fail(lexer, open, 1, "a string that doesn't end on its line");
        }
        uint8_t c = text[lexer->at];
        if (c == '"') {
            lexer->at++;
            break;
        }
        if (c >= 0x80) {
            uint32_t k = utf8_length(text + lexer->at, length - lexer->at);
            if (k == 0) {
                return fail(lexer, lexer->at, 1, "a byte that isn't UTF-8, in a string: write it as \\xHH");
            }
            if (is_bidi_control(text + lexer->at, k)) {
                return fail(lexer, lexer->at, k, "a Unicode bidirectional control, which can make a line read in another order: write it as \\xHH");
            }
            for (uint32_t i = 0; i < k; i++) {
                bytes[n++] = text[lexer->at++];
            }
            continue;
        }
        if (!read_byte(lexer, false, &bytes[n])) {
            return false;
        }
        n++;
    }
    token->bytes.data = bytes;
    token->bytes.length = n;
    return true;
}

static bool read_number(lsc_lexer *lexer, lsc_token *token) {
    const uint8_t *text = lexer->source->text;
    uint32_t length = lexer->source->length;
    uint32_t start = lexer->at;
    uint64_t value = 0;
    if (text[start] == '0' && start + 1 < length && (text[start + 1] == 'x' || text[start + 1] == 'X')) {
        lexer->at += 2;
        uint32_t digits = 0;
        while (lexer->at < length && hex_value(text[lexer->at]) >= 0) {
            if (value >> 60) {
                return fail(lexer, start, lexer->at - start + 1, "an integer above 2^64-1");
            }
            value = value * 16 + (uint64_t)hex_value(text[lexer->at]);
            lexer->at++;
            digits++;
        }
        if (digits == 0) {
            return fail(lexer, start, 2, "0x with no hex digits after it");
        }
    } else {
        if (text[start] == '0' && start + 1 < length && text[start + 1] >= '0' && text[start + 1] <= '9') {
            return fail(lexer, start, 2, "a decimal integer that starts with 0: write 0x for hex");
        }
        while (lexer->at < length && text[lexer->at] >= '0' && text[lexer->at] <= '9') {
            uint64_t digit = (uint64_t)(text[lexer->at] - '0');
            if (value > (UINT64_MAX - digit) / 10) {
                return fail(lexer, start, lexer->at - start + 1, "an integer above 2^64-1");
            }
            value = value * 10 + digit;
            lexer->at++;
        }
    }
    if (lexer->at < length && is_name_char(text[lexer->at])) {
        return fail(lexer, lexer->at, 1, "a letter right after an integer");
    }
    token->kind = LSC_TK_INT;
    token->value = value;
    return true;
}

bool lsc_lex_next(lsc_lexer *lexer, lsc_token *token) {
    *token = (lsc_token){0};
    uint32_t before = lexer->at;
    if (!skip_space(lexer)) {
        return false;
    }
    const uint8_t *text = lexer->source->text;
    uint32_t length = lexer->source->length;
    token->adjacent = lexer->at == before && lexer->at == lexer->last_end && lexer->at > 0;
    token->offset = lexer->at;
    if (lexer->at >= length) {
        token->kind = LSC_TK_EOF;
        lexer->last_end = lexer->at;
        return true;
    }

    uint8_t c = text[lexer->at];
    uint8_t next = lexer->at + 1 < length ? text[lexer->at + 1] : 0;

    if (c == 'i' && next == '"') {
        lexer->at++;
        if (!read_string(lexer, token)) {
            return false;
        }
        token->kind = LSC_TK_ISTRING;
    } else if (is_name_start(c)) {
        uint32_t start = lexer->at;
        while (lexer->at < length && is_name_char(text[lexer->at])) {
            lexer->at++;
        }
        if (lexer->at - start > 255) {
            return fail(lexer, start, lexer->at - start, "a name longer than 255 bytes");
        }
        token->kind = LSC_TK_NAME;
        token->bytes.data = text + start;
        token->bytes.length = lexer->at - start;
        token->keyword = (uint8_t)lsc_keyword_of(token->bytes.data, token->bytes.length, &token->number);
    } else if (c >= '0' && c <= '9') {
        if (!read_number(lexer, token)) {
            return false;
        }
    } else if (c == '"') {
        if (!read_string(lexer, token)) {
            return false;
        }
        token->kind = LSC_TK_STRING;
    } else if (c == '\'') {
        uint32_t start = lexer->at;
        lexer->at++;
        if (lexer->at >= length || text[lexer->at] == '\n' || text[lexer->at] == '\'') {
            return fail(lexer, start, 1, "a char literal holds one byte: 'x'");
        }
        if (text[lexer->at] >= 0x80) {
            return fail(lexer, lexer->at, 1, "a char literal holds one ASCII byte: write others as '\\xHH'");
        }
        uint8_t byte;
        if (!read_byte(lexer, false, &byte)) {
            return false;
        }
        if (lexer->at >= length || text[lexer->at] != '\'') {
            return fail(lexer, start, lexer->at - start, "a char literal holds one byte: 'x'");
        }
        lexer->at++;
        token->kind = LSC_TK_CHAR;
        token->value = byte;
    } else {
        uint8_t kind;
        uint32_t size = 1;
        switch (c) {
        case ';': kind = LSC_TK_SEMI; break;
        case ':': kind = LSC_TK_COLON; break;
        case ',': kind = LSC_TK_COMMA; break;
        case '.':
            kind = LSC_TK_DOT;
            if (next == '.') { kind = LSC_TK_DOTDOT; size = 2; }
            break;
        case '=':
            kind = LSC_TK_ASSIGN;
            if (next == '=') { kind = LSC_TK_EQ; size = 2; }
            else if (next == '>') { kind = LSC_TK_ARROW; size = 2; }
            break;
        case '!':
            if (next != '=') {
                return fail(lexer, lexer->at, 1, "'!' alone: write 'not', or '!=' to compare");
            }
            kind = LSC_TK_NE; size = 2;
            break;
        case '~':
            if (next != '=') {
                return fail(lexer, lexer->at, 1, "'~' alone: '~=' compares spans without case");
            }
            kind = LSC_TK_IEQ; size = 2;
            break;
        case '<':
            kind = LSC_TK_LT;
            if (next == '=') { kind = LSC_TK_LE; size = 2; }
            else if (next == '<') { kind = LSC_TK_SHL; size = 2; }
            break;
        case '>':
            kind = LSC_TK_GT;
            if (next == '=') { kind = LSC_TK_GE; size = 2; }
            else if (next == '>') { kind = LSC_TK_SHR; size = 2; }
            break;
        case '+': kind = LSC_TK_PLUS; break;
        case '-': kind = LSC_TK_MINUS; break;
        case '*': kind = LSC_TK_STAR; break;
        case '/': kind = LSC_TK_SLASH; break;
        case '%': kind = LSC_TK_PERCENT; break;
        case '&': kind = LSC_TK_AMP; break;
        case '^': kind = LSC_TK_CARET; break;
        case '|': kind = LSC_TK_PIPE; break;
        case '?': kind = LSC_TK_QUESTION; break;
        case '(': kind = LSC_TK_LPAREN; break;
        case ')': kind = LSC_TK_RPAREN; break;
        case '[': kind = LSC_TK_LBRACKET; break;
        case ']': kind = LSC_TK_RBRACKET; break;
        case '{': kind = LSC_TK_LBRACE; break;
        case '}': kind = LSC_TK_RBRACE; break;
        default:
            if (c >= 0x80) {
                return fail(lexer, lexer->at, 1, "a byte outside ASCII outside a string or a comment");
            }
            if (is_control(c)) {
                return fail(lexer, lexer->at, 1, "a control byte");
            }
            return fail(lexer, lexer->at, 1, "a character that starts no token");
        }
        token->kind = kind;
        lexer->at += size;
    }
    token->length = lexer->at - token->offset;
    lexer->last_end = lexer->at;
    return true;
}

/* --- Byte classes ------------------------------------------------------------- */

bool lsc_lex_class(lsc_lexer *lexer, lsc_byteset *set, uint32_t *end) {
    const uint8_t *text = lexer->source->text;
    uint32_t length = lexer->source->length;
    uint32_t open = lexer->at - 1;                 /* the '[' */
    bool complement = false;
    bool any = false;
    *set = (lsc_byteset){0};

    if (lexer->at < length && text[lexer->at] == '^') {
        complement = true;
        lexer->at++;
    }
    for (;;) {
        if (lexer->at >= length || text[lexer->at] == '\n') {
            return fail(lexer, open, 1, "a class that doesn't end on its line");
        }
        uint8_t c = text[lexer->at];
        if (c == ']') {
            lexer->at++;
            break;
        }
        if (c == '-') {
            return fail(lexer, lexer->at, 1, "a '-' that joins no range: write \\- for the byte");
        }
        if (c >= 0x80) {
            return fail(lexer, lexer->at, 1, "a byte outside ASCII in a class: write it as \\xHH");
        }
        uint8_t lo;
        if (!read_byte(lexer, true, &lo)) {
            return false;
        }
        uint8_t hi = lo;
        if (lexer->at < length && text[lexer->at] == '-' &&
            lexer->at + 1 < length && text[lexer->at + 1] != ']') {
            uint32_t dash = lexer->at;
            lexer->at++;
            if (text[lexer->at] == '\n') {
                return fail(lexer, open, 1, "a class that doesn't end on its line");
            }
            if (text[lexer->at] >= 0x80) {
                return fail(lexer, lexer->at, 1, "a byte outside ASCII in a class: write it as \\xHH");
            }
            if (text[lexer->at] == '-') {
                return fail(lexer, lexer->at, 1, "a '-' that ends a range: write \\- for the byte");
            }
            if (!read_byte(lexer, true, &hi)) {
                return false;
            }
            if (hi < lo) {
                return fail(lexer, dash, 1, "a range whose end is below its start");
            }
        }
        for (unsigned b = lo; b <= hi; b++) {
            lsc_byteset_add(set, b);
        }
        any = true;
    }
    if (!any) {
        return fail(lexer, open, lexer->at - open, "an empty class, which matches nothing");
    }
    if (complement) {
        for (int i = 0; i < 4; i++) {
            set->bits[i] = ~set->bits[i];
        }
        if ((set->bits[0] | set->bits[1] | set->bits[2] | set->bits[3]) == 0) {
            return fail(lexer, open, lexer->at - open, "a class of no bytes, which matches nothing");
        }
    }
    *end = lexer->at;
    lexer->last_end = lexer->at;
    return true;
}
