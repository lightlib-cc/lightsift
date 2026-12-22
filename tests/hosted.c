/*
 * The hosted lane's first program, until the core exists to build in it.
 *
 * The verifier and the engine will also compile with the C library, so that
 * the fuzzers and the sanitizers can run them (docs/design.md, Where it
 * lives). This checks what that needs of the headers now: lightsift's
 * header and a generated one (tests/http1.h) compile after libc's
 * headers, the generated layouts' static asserts hold for a hosted compiler
 * too, and the program links and runs under AddressSanitizer and
 * UndefinedBehaviorSanitizer.
 *
 * It links no liblightc.a: configure defines lightc's ABI tag for the link
 * instead (<lightc/version.h>).
 */

#include <stdio.h>
#include <string.h>

#include <lightsift/lightsift.h>
#include "http1.h"

int main(void) {
    static const uint8_t request[] = "GET / HTTP/1.1\r\n";
    ls_bytes method = { .data = request, .length = 3 };

    if (method.length != 3 || memcmp(method.data, "GET", method.length) != 0) {
        fputs("hosted: a span doesn't read back\n", stderr);
        return 1;
    }
    puts("hosted: the headers compile and run with libc and the sanitizers");
    return 0;
}
