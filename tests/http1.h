/*
 * http1.h — the types and constants of http1.lss, as lsc writes them.
 *
 * Every name, type and offset follows docs/language.md's rules for the
 * generated header, and the _Static_asserts check the layout the compiled
 * format, http1.lsf, was built for.
 */
#ifndef HTTP1_LSS_H
#define HTTP1_LSS_H

#include <lightsift/lightsift.h>
#include <stddef.h>

/* Passed to ls_format_load, which refuses a compiled format built from
 * another version of these types. */
#define HTTP1_LAYOUT_ID 0xb493911f327f9979ull

/* The compiled format, defined in http1.lsf.c. */
extern const uint8_t http1_lsf[];
extern const size_t  http1_lsf_size;

/* The units, protocols, signals and checks, as ls_event and ls_error give them. */
enum {
    HTTP1_UNIT_REQUEST_HEAD    = 0,
    HTTP1_UNIT_CHUNK_LINE      = 1,
    HTTP1_UNIT_CRLF            = 2,
    HTTP1_UNIT_TRAILER_SECTION = 3,
};
enum { HTTP1_PROTOCOL_SERVER = 0 };
enum { HTTP1_SIGNAL_END_OF_MESSAGE = 0 };
enum {
    HTTP1_CHECK_KNOWN_MINOR            = 0,
    HTTP1_CHECK_NO_CL_WITH_TE          = 1,
    HTTP1_CHECK_ONE_TE                 = 2,
    HTTP1_CHECK_ONE_CL                 = 3,
    HTTP1_CHECK_ONLY_CHUNKED           = 4,
    HTTP1_CHECK_TE_NEEDS_11            = 5,
    HTTP1_CHECK_ONE_HOST               = 6,
    HTTP1_CHECK_NO_FRAMING_IN_TRAILERS = 7,
};

/* The most memory and window the server protocol can need, for any input
 * (docs/vm.md, Memory). */
#define HTTP1_SERVER_MEMORY 14504
#define HTTP1_SERVER_WINDOW 49152

/* rule field_line */
typedef struct {
    ls_bytes name;
    ls_bytes raw;
    ls_bytes value;  /* let */
} http1_field_line;

typedef struct {
    const http1_field_line *items;
    uint32_t                count;
    uint32_t                _pad;
} http1_field_line_list;

/* unit request_head */
typedef struct {
    ls_bytes              method;
    ls_bytes              target;
    uint64_t              minor;
    http1_field_line_list fields;
    uint64_t              te_count;        /* let */
    uint64_t              cl_count;        /* let */
    bool                  chunked;         /* let */
    uint8_t               _pad0[7];
    uint64_t              content_length;  /* let */
} http1_request_head;

/* rule chunk_ext */
typedef struct {
    ls_bytes name;
    bool     has_value;
    uint8_t  _pad0[7];
    ls_bytes value;
} http1_chunk_ext;

typedef struct {
    const http1_chunk_ext *items;
    uint32_t               count;
    uint32_t               _pad;
} http1_chunk_ext_list;

/* unit chunk_line */
typedef struct {
    uint64_t             size;
    http1_chunk_ext_list ext;
} http1_chunk_line;

/* unit trailer_section */
typedef struct {
    http1_field_line_list fields;
} http1_trailer_section;

/* The layout the compiled format was built for, on x86_64 and aarch64 alike. */
_Static_assert(sizeof(ls_bytes) == 16, "ls_bytes");
_Static_assert(offsetof(http1_field_line, raw) == 16, "http1_field_line.raw");
_Static_assert(offsetof(http1_field_line, value) == 32, "http1_field_line.value");
_Static_assert(sizeof(http1_field_line) == 48, "http1_field_line");
_Static_assert(offsetof(http1_field_line_list, count) == 8, "http1_field_line_list.count");
_Static_assert(sizeof(http1_field_line_list) == 16, "http1_field_line_list");
_Static_assert(offsetof(http1_request_head, target) == 16, "http1_request_head.target");
_Static_assert(offsetof(http1_request_head, minor) == 32, "http1_request_head.minor");
_Static_assert(offsetof(http1_request_head, fields) == 40, "http1_request_head.fields");
_Static_assert(offsetof(http1_request_head, te_count) == 56, "http1_request_head.te_count");
_Static_assert(offsetof(http1_request_head, cl_count) == 64, "http1_request_head.cl_count");
_Static_assert(offsetof(http1_request_head, chunked) == 72, "http1_request_head.chunked");
_Static_assert(offsetof(http1_request_head, content_length) == 80, "http1_request_head.content_length");
_Static_assert(sizeof(http1_request_head) == 88, "http1_request_head");
_Static_assert(offsetof(http1_chunk_ext, has_value) == 16, "http1_chunk_ext.has_value");
_Static_assert(offsetof(http1_chunk_ext, value) == 24, "http1_chunk_ext.value");
_Static_assert(sizeof(http1_chunk_ext) == 40, "http1_chunk_ext");
_Static_assert(offsetof(http1_chunk_ext_list, count) == 8, "http1_chunk_ext_list.count");
_Static_assert(sizeof(http1_chunk_ext_list) == 16, "http1_chunk_ext_list");
_Static_assert(offsetof(http1_chunk_line, ext) == 8, "http1_chunk_line.ext");
_Static_assert(sizeof(http1_chunk_line) == 24, "http1_chunk_line");
_Static_assert(sizeof(http1_trailer_section) == 16, "http1_trailer_section");

#endif /* HTTP1_LSS_H */
