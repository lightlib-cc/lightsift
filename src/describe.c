/*
 * describe.c — ls_error_describe (docs/design.md, Errors; ROADMAP 3.3).
 *
 * Outside the engine's loop, and outside the core in that it calls into
 * liblightc.a: it writes through lc_format, which bounds the text. It
 * reads the format only where the verifier has been: a UNIT, FUNC or CHECK
 * record by an index it checks against the record count first, and a name
 * by the offset a record holds, which rule 11 proved is a name inside NAME
 * of 1 to 255 bytes of [A-Za-z0-9_], so it copies the bytes as they are.
 * Nothing in the ls_error is trusted: every index is checked, and one the
 * format hasn't is written as a number with " (unknown)".
 */

#include <lightsift/lightsift.h>
#include "verify.h"

static uint32_t r16(const uint8_t *p) { return (uint32_t)p[0] | (uint32_t)p[1] << 8; }
static uint32_t r32(const uint8_t *p) { return r16(p) | r16(p + 2) << 16; }

static const char *const reasons[] = {
    "", "MISMATCH", "TRUNCATED", "LIMIT", "COUNT", "REGION", "CHECK", "ARITH", "DEPTH", "MEMORY",
};

/* ", what " and the name at `name`, or #n when there's none, and when the
 * format has no such thing, " (unknown)". */
static void put(lc_format *out, const format *f, const char *what, uint32_t name, uint64_t n, bool known) {
    lc_format_add_text(out, what);
    if (known && name != LSF_NONE32) {
        const uint8_t *p = f->bytes + f->off[LSF_NAME] + name;
        lc_format_add_string(out, (const char *)p + 1, *p);
        return;
    }
    lc_format_add_char(out, '#');
    lc_format_add_unsigned(out, n);
    if (!known) lc_format_add_text(out, " (unknown)");
}

void ls_error_describe(const ls_format *loaded, const ls_error *error, lc_format *out) {
    const format *f = (const format *)loaded;
    if (out == NULL) return;
    if (error == NULL || error->error == 0) {
        lc_format_add_text(out, "no error");
        return;
    }
    if (error->reason >= LS_REASON_MISMATCH && error->reason <= LS_REASON_MEMORY) {
        lc_format_add_text(out, reasons[error->reason]);
        lc_format_add_text(out, " at offset ");
        lc_format_add_unsigned(out, error->offset);
    } else {
        lc_format_add_text(out, lc_error_name(error->error));
    }
    bool ok = f != NULL && f->seal == SEAL;
    const uint8_t *b = ok ? f->bytes : NULL;
    if (error->unit != LS_NONE) {
        bool known = ok && error->unit < f->count[LSF_UNIT];
        put(out, f, ", unit ", known ? r32(b + f->off[LSF_UNIT] + error->unit * LSF_UNIT_SIZE + 12) : LSF_NONE32,
            error->unit, known);
    }
    if (error->rule != LS_NONE) {               /* the first function of the rule numbered so */
        uint32_t g = 0, n = ok ? f->count[LSF_FUNC] : 0;
        const uint8_t *r = NULL;
        for (; g < n; g++) {
            r = b + f->off[LSF_FUNC] + g * LSF_FUNC_SIZE;
            if (r[18] == LSF_FN_RULE && r16(r + 16) == error->rule) break;
        }
        put(out, f, ", rule ", g < n ? r32(r + 8) : LSF_NONE32, error->rule, g < n);
    }
    /* A named check by its number; else the CHECK record the engine kept, a
     * let or a check with no name, which has no number but its line. */
    uint32_t c = 0, n = ok ? f->count[LSF_CHECK] : 0;
    const uint8_t *k = NULL;
    for (; error->check != LS_NONE && c < n; c++) {
        k = b + f->off[LSF_CHECK] + c * LSF_CHECK_SIZE;
        if (k[0] == LSF_C_CHECK && r16(k + 2) == error->check) break;
    }
    if (error->check != LS_NONE) {
        put(out, f, ", check ", c < n ? r32(k + 4) : LSF_NONE32, error->check, c < n);
    } else if (error->_reserved >= 1 && error->_reserved <= n) {
        k = b + f->off[LSF_CHECK] + (error->_reserved - 1) * LSF_CHECK_SIZE;
        if (k[0] == LSF_C_CHECK) {
            put(out, f, ", check ", r32(k + 4), r16(k + 2), true);
        } else if (k[0] == LSF_C_LET && r32(k + 4) != LSF_NONE32) {
            put(out, f, ", let ", r32(k + 4), 0, true);
        } else {
            lc_format_add_text(out, k[0] == LSF_C_LET ? ", let at line " : ", check at line ");
            lc_format_add_unsigned(out, r32(k + 8));
        }
    }
}
