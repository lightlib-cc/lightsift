/*
 * sys.h — the little lsc's main needs of the system: reading a file,
 * writing to an fd, and one block of memory.
 *
 * sys_lightc.c gives them on lightc, as lsc normally runs. sys_hosted.c
 * gives them on the C library, for the hosted mode, where lsc runs under
 * AddressSanitizer and UndefinedBehaviorSanitizer. Each also defines main,
 * which calls lsc_main. The library (lsc.h) uses none of this.
 */

#ifndef LSC_SYS_H
#define LSC_SYS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Read the whole file at `path`. On failure, `why` says why, in a word or
 * two such as ENOENT. The bytes stay valid until the process exits. */
bool lsc_sys_read_file(const char *path, const uint8_t **data, size_t *size, const char **why);

/* Write all `length` bytes to `fd`. False if a write failed. */
bool lsc_sys_write(int fd, const void *bytes, size_t length);

/* `size` bytes of zeroed memory, valid until the process exits, or NULL. */
void *lsc_sys_memory(size_t size);

/* Write the file at `path`, whole, replacing it: false, with why, if it
 * can't be. */
bool lsc_sys_write_file(const char *path, const void *bytes, size_t length, const char **why);

/* lsc's command line: main.c. */
int lsc_main(int argc, char **argv);

#endif /* LSC_SYS_H */
