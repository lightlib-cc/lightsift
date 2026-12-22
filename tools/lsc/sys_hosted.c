/*
 * sys_hosted.c — sys.h on the C library, for the hosted mode, where lsc
 * runs under AddressSanitizer and UndefinedBehaviorSanitizer.
 */

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "sys.h"

bool lsc_sys_read_file(const char *path, const uint8_t **data, size_t *size, const char **why) {
    FILE *f = fopen(path, "rb");
    if (f == NULL) {
        *why = strerror(errno);
        return false;
    }
    size_t capacity = 4096, length = 0;
    uint8_t *bytes = malloc(capacity);
    while (bytes != NULL) {
        length += fread(bytes + length, 1, capacity - length, f);
        if (length < capacity) {
            break;
        }
        uint8_t *bigger = realloc(bytes, capacity * 2);
        if (bigger == NULL) {
            free(bytes);
            bytes = NULL;
            break;
        }
        bytes = bigger;
        capacity *= 2;
    }
    int failed = bytes == NULL || ferror(f);
    fclose(f);
    if (failed) {
        free(bytes);
        *why = bytes == NULL ? "out of memory" : "a read failed";
        return false;
    }
    /* Into a block of exactly its size, so that AddressSanitizer sees a
     * read one byte past the source. */
    uint8_t *exact = malloc(length);
    if (exact == NULL && length > 0) {
        free(bytes);
        *why = "out of memory";
        return false;
    }
    if (length > 0) {
        memcpy(exact, bytes, length);
    }
    free(bytes);
    *data = exact;
    *size = length;
    return true;
}

bool lsc_sys_write(int fd, const void *bytes, size_t length) {
    const uint8_t *p = bytes;
    while (length > 0) {
        ssize_t n = write(fd, p, length);
        if (n < 0 && errno == EINTR) {
            continue;
        }
        if (n <= 0) {
            return false;
        }
        p += n;
        length -= (size_t)n;
    }
    return true;
}

bool lsc_sys_write_file(const char *path, const void *bytes, size_t length, const char **why) {
    FILE *f = fopen(path, "wb");
    if (f == NULL) {
        *why = strerror(errno);
        return false;
    }
    bool ok = fwrite(bytes, 1, length, f) == length;
    if (fclose(f) != 0) {
        ok = false;
    }
    if (!ok) {
        *why = "a write failed";
    }
    return ok;
}

void *lsc_sys_memory(size_t size) {
    void *p = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return p == MAP_FAILED ? NULL : p;
}

int main(int argc, char **argv) {
    return lsc_main(argc, argv);
}
