"""make.py — writes the corpora of tests/corpus/.

    python3 -I tests/corpus/make.py . [FORMAT...]

Each case is an input and the outcome it must have, worked out by hand from
the format's specification: "done", or the error line, its reason, offset,
unit, rule and check. lsc's reference interpreter runs it whole and split
(lsc --run --split), and the case's .out is written only when the last line
of the events is the one stated; the others are listed. The rest of an .out,
the values, is read by eye, once, when a case is added.

A witness, reach_*, is an input that takes a unit or protocol to its bounds,
as lsc --report states them: it runs whole (lsc --counts), must end as
stated, and each count must come within what the case allows of its bound,
nothing when it reaches it. What it allows is at most an element of each
list, and the case says why it isn't nothing. Every unit and protocol of a
format must have a witness for each of its three bounds.

The inputs captured from other programs, Python's tarfile, email and ssl,
are the corpus's own files: this reads them back as they are. run.sh, not
this, is what `ninja test` runs.
"""

import pathlib
import struct
import subprocess
import sys

ROOT = pathlib.Path(sys.argv[1])
ONLY = set(sys.argv[2:])
LSC = ROOT / "build/lsc/lsc"

cases = []


def case(fmt, start, name, data, expect, args=()):
    cases.append((fmt, start, name, bytes(data), expect, list(args), None))


BOUNDS = ("memory", "window", "examined")


def reach(fmt, start, name, data, expect, args=(), **short):
    """A witness to START's bounds: memory=N, window=N and examined=N say
    the most each count may be short of its bound, a bound it doesn't name
    being one it doesn't witness."""
    assert set(short) <= set(BOUNDS), short
    cases.append((fmt, start, "reach_" + name, bytes(data), expect, list(args), short))


def err(reason, off, unit=None, rule=None, check=None):
    s = f"error {reason} @{off}"
    if unit:
        s += f" unit {unit}"
    if rule:
        s += f" rule {rule}"
    if check:
        s += f" check {check}"
    return s


DONE = "done"

# --- http1 -----------------------------------------------------------------


def http1():
    def H(*lines, body=b""):
        return b"".join(l + b"\r\n" for l in lines) + b"\r\n" + body

    def req(method=b"GET", target=b"/", version=b"HTTP/1.1", fields=(b"Host: a",), body=b""):
        return H(method + b" " + target + b" " + version, *fields, body=body)

    def c(name, data, expect):
        case("http1", "server", name, data, expect)

    def head_end(data, n=1):
        """The offset just past the n-th empty line that ends a head."""
        at = -1
        for _ in range(n):
            at = data.index(b"\r\n\r\n", at + 1)
        return at + 4

    # Passes.
    c("get", req(), DONE)
    c("empty_line_first", b"\r\n" + req(), DONE)                    # RFC 9112 §2.2: one is ignored
    c("http10_without_host", req(version=b"HTTP/1.0", fields=()), DONE)
    c("content_length", req(b"POST", fields=(b"Host: a", b"Content-Length: 5"), body=b"hello"), DONE)
    c("content_length_zero", req(b"POST", fields=(b"Host: a", b"Content-Length: 0")), DONE)
    c("content_length_15_digits", req(b"POST", fields=(b"Host: a", b"Content-Length: 000000000000005"),
                                      body=b"hello"), DONE)
    c("chunked", req(b"POST", fields=(b"Host: a", b"Transfer-Encoding: chunked"),
                     body=b"5;a=b;c=\"q\\\"x\";d\r\nhello\r\n3\r\nabc\r\n0\r\nX-T: 1\r\n\r\n"), DONE)
    c("chunked_any_case", req(b"POST", fields=(b"Host: a", b"transfer-encoding: CHUNKED"),
                              body=b"0\r\n\r\n"), DONE)
    c("chunk_size_16_digits", req(b"POST", fields=(b"Host: a", b"Transfer-Encoding: chunked"),
                                  body=b"0000000000000003\r\nabc\r\n0\r\n\r\n"), DONE)
    c("pipelined", req(b"POST", target=b"/a", fields=(b"Host: x", b"Transfer-Encoding: chunked"),
                       body=b"5\r\nhello\r\n0\r\n\r\n") + req(target=b"/b", fields=(b"Host: x",)), DONE)
    c("no_requests", b"", DONE)
    c("target_8192", req(target=b"/" + b"a" * 8191), DONE)
    c("fields_100", req(fields=[b"Host: a"] + [b"X-%d: v" % i for i in range(99)]), DONE)
    c("method_32", req(method=b"M" * 32), DONE)
    c("value_whitespace", req(fields=(b"Host: \t a \t",)), DONE)
    c("value_obs_text", req(fields=(b"Host: a", b"X: caf\xc3\xa9")), DONE)

    # The request line.
    d = req(version=b"HTTP/1.2")
    c("minor_2", d, err("CHECK", 14, "request_head", check="known_minor"))
    d = req(target=b"/\x80")
    c("target_obs_text", d, err("MISMATCH", 5, "request_head"))
    d = req(target=b"/a\x01b")
    c("target_control", d, err("MISMATCH", 6, "request_head"))
    d = req(target=b"/" + b"a" * 8192)
    c("target_8193", d, err("COUNT", 4 + 8192, "request_head"))
    d = req(method=b"M" * 33)
    c("method_33", d, err("COUNT", 32, "request_head"))
    d = req(method=b"G(T")
    c("method_not_tchar", d, err("MISMATCH", 1, "request_head"))
    d = req(version=b"http/1.1")
    c("version_lowercase", d, err("MISMATCH", 6, "request_head"))
    d = b"\r\n\r\n" + req()
    c("two_empty_lines_first", d, err("COUNT", 2, "request_head"))   # "\r\n"? is at its most
    d = b"GET / HTTP/1.1\nHost: a\r\n\r\n"
    c("bare_lf_request_line", d, err("MISMATCH", 14, "request_head"))

    # Field lines.
    d = b"GET / HTTP/1.1\r\nHost: a\nX: b\r\n\r\n"
    c("bare_lf_field", d, err("MISMATCH", d.index(b"\n", 16), "request_head", "field_line"))
    d = b"GET / HTTP/1.1\r\nHost: a\rX: b\r\n\r\n"
    c("bare_cr_field", d, err("MISMATCH", d.index(b"\r", 16) + 1, "request_head", "field_line"))
    d = req(fields=(b"Host: a", b"X: b", b" c"))
    c("obs_fold", d, err("MISMATCH", d.index(b" c\r\n"), "request_head"))
    d = req(b"POST", fields=(b"Host: a", b"Transfer-Encoding : chunked"))
    c("space_before_colon", d, err("MISMATCH", d.index(b" :"), "request_head", "field_line"))
    d = req(fields=(b"Host: a", b"X: a\x00b"))
    c("nul_in_value", d, err("MISMATCH", d.index(b"\x00"), "request_head", "field_line"))
    d = req(fields=[b"Host: a"] + [b"X-%d: v" % i for i in range(100)])
    c("fields_101", d, err("COUNT", d.index(b"X-99:"), "request_head"))
    d = req(fields=(b"Host: a", b"X: " + b"a" * 9000, b"Y: " + b"a" * 9000))
    c("head_over_limit", d, err("LIMIT", 16384, "request_head", "field_line"))
    d = b"GET / HTTP/1.1\r\nHo"
    c("head_cut", d, err("TRUNCATED", len(d), "request_head", "field_line"))

    # Framing (RFC 9112 §6).
    d = req(b"POST", fields=(b"Host: a", b"Content-Length: 5", b"Transfer-Encoding: chunked"), body=b"0\r\n\r\n")
    c("content_length_and_chunked", d, err("CHECK", head_end(d), "request_head", check="no_cl_with_te"))
    d = req(b"POST", fields=(b"Host: a", b"Transfer-Encoding: chunked", b"Transfer-Encoding: chunked"))
    c("transfer_encoding_twice", d, err("CHECK", head_end(d), "request_head", check="one_te"))
    d = req(b"POST", fields=(b"Host: a", b"Content-Length: 5", b"Content-Length: 5"), body=b"hello")
    c("content_length_twice", d, err("CHECK", head_end(d), "request_head", check="one_cl"))
    d = req(b"POST", fields=(b"Host: a", b"Transfer-Encoding: gzip"))
    c("coding_gzip", d, err("CHECK", head_end(d), "request_head", check="only_chunked"))
    d = req(b"POST", fields=(b"Host: a", b"Transfer-Encoding: gzip, chunked"))
    c("coding_gzip_chunked", d, err("CHECK", head_end(d), "request_head", check="only_chunked"))
    d = req(b"POST", fields=(b"Host: a", b"Transfer-Encoding: chunked\x0b"))
    c("chunked_vertical_tab", d, err("MISMATCH", d.index(b"\x0b"), "request_head", "field_line"))
    d = req(b"POST", version=b"HTTP/1.0", fields=(b"Transfer-Encoding: chunked",))
    c("chunked_in_http10", d, err("CHECK", head_end(d), "request_head", check="te_needs_11"))
    d = req(b"POST", fields=(b"Host: a", b"Content-Length: abc"))
    c("content_length_letters", d, err("MISMATCH", head_end(d), "request_head"))
    d = req(b"POST", fields=(b"Host: a", b"Content-Length: 5, 5"), body=b"hello")
    c("content_length_list", d, err("REGION", head_end(d), "request_head"))
    d = req(b"POST", fields=(b"Host: a", b"Content-Length: -5"))
    c("content_length_negative", d, err("MISMATCH", head_end(d), "request_head"))
    d = req(b"POST", fields=(b"Host: a", b"Content-Length: 0000000000000005"), body=b"hello")
    c("content_length_16_digits", d, err("COUNT", head_end(d), "request_head"))
    d = req(fields=())
    c("http11_without_host", d, err("CHECK", head_end(d), "request_head", check="one_host"))
    d = req(fields=(b"Host: a", b"Host: b"))
    c("host_twice", d, err("CHECK", head_end(d), "request_head", check="one_host"))
    d = req(b"POST", fields=(b"Host: a", b"Content-Length: 5"), body=b"ab")
    c("body_cut", d, err("TRUNCATED", len(d)))

    # Chunked bodies (RFC 9112 §7.1).
    te = (b"Host: a", b"Transfer-Encoding: chunked")
    d = req(b"POST", fields=te, body=b"00000000000000003\r\nabc\r\n0\r\n\r\n")
    c("chunk_size_17_digits", d, err("COUNT", head_end(d) + 16, "chunk_line"))
    d = req(b"POST", fields=te, body=b"5 ;a=b\r\nhello\r\n0\r\n\r\n")
    c("chunk_ext_space_before", d, err("MISMATCH", head_end(d) + 1, "chunk_line"))
    d = req(b"POST", fields=te, body=b"5; a=b\r\nhello\r\n0\r\n\r\n")
    c("chunk_ext_space_after", d, err("MISMATCH", head_end(d) + 2, "chunk_line", "chunk_ext"))
    d = req(b"POST", fields=te, body=b"5;a = b\r\nhello\r\n0\r\n\r\n")
    c("chunk_ext_space_around_equals", d, err("MISMATCH", head_end(d) + 3, "chunk_line"))
    d = req(b"POST", fields=te, body=b"5\r\nhell\r\n0\r\n\r\n")
    c("chunk_short", d, err("MISMATCH", head_end(d) + 3 + 5, "crlf"))
    d = req(b"POST", fields=te, body=b"0\r\nContent-Length: 5\r\n\r\n")
    c("trailer_content_length", d, err("CHECK", len(d), "trailer_section", check="no_framing_in_trailers"))
    d = req(b"POST", fields=te, body=b"0\r\nHost: b\r\n\r\n")
    c("trailer_host", d, err("CHECK", len(d), "trailer_section", check="no_framing_in_trailers"))
    d = req(b"POST", fields=te, body=b"5\r\nhello\r\n")
    c("chunked_cut", d, err("TRUNCATED", len(d), "chunk_line"))

    # Bounds. A head of 16384 bytes, the unit's limit, with 100 fields, the
    # most: a 48-byte value each, held twice as the list is copied. The
    # server holds such a head, chunked, while it reads trailers as large.
    exact = dict(memory=0, window=0, examined=0)

    def filled(size, *lines):
        """Lines and the empty line after them, the last padded to `size` bytes."""
        short = size - len(H(*lines))
        return H(*lines[:-1], lines[-1] + b"a" * short)

    fields = [b"X-%d: v" % i for i in range(98)]
    head = filled(16384, b"GET / HTTP/1.1", b"Host: a", b"X: v", *fields)
    reach("http1", "request_head", "largest", head, DONE, **exact)
    trailers = filled(16384, b"X: v", b"Y: v", *fields)
    reach("http1", "trailer_section", "largest", trailers, DONE, **exact)
    head = filled(16384, b"POST / HTTP/1.1", b"Host: a", b"Transfer-Encoding: chunked", *fields)
    reach("http1", "server", "largest", head + b"0\r\n" + trailers, DONE, **exact)
    # 16 extensions, the most, a 40-byte value each, the last padded to the
    # limit with a quoted value.
    line = b"0" + b";e" * 15 + b";e=\"\"\r\n"
    line = line[:-3] + b"q" * (4096 - len(line)) + line[-3:]
    reach("http1", "chunk_line", "largest", line, DONE, **exact)
    reach("http1", "crlf", "any", b"\r\n", DONE, **exact)


# --- json ------------------------------------------------------------------


def json():
    def c(name, data, expect):
        case("json", "document", name, data, expect)

    c("object", b'{"a": [1, -2.5e3, true, null], "b": {"c": "d\\u00e9\\n"}}', DONE)
    c("true", b"true", DONE)
    c("false", b"false", DONE)
    c("null", b"null", DONE)
    c("zero", b"0", DONE)
    c("minus_zero", b"-0", DONE)
    c("numbers", b"[1.5e+10, 1E-2, -0.0, 10, 123456789012345678901234567890]", DONE)
    c("empty_string", b'""', DONE)
    c("empty_array", b"[]", DONE)
    c("empty_object", b"{}", DONE)
    c("whitespace", b' \t\n\r{ "a" : [ 1 , 2 ] } \n', DONE)
    c("utf8", '"é€😀\U0010ffff"'.encode(), DONE)
    c("utf8_key", '{"clé": 1}'.encode(), DONE)
    c("escapes", b'"\\"\\\\\\/\\b\\f\\n\\r\\t\\u0041\\uFFFF"', DONE)
    c("surrogate_pair", b'"\\ud83d\\ude00"', DONE)
    c("keys_differ_in_case", b'{"a": 1, "A": 2, "ab": 3}', DONE)
    c("depth_31", b"[" * 31 + b"]" * 31, DONE)

    c("key_twice", b'{"a":1,"a":2}', err("CHECK", 13, "document", "object", "unique_keys"))
    c("key_twice_nested", b'[{"x":{"a":1,"b":2,"a":3}}]',
      err("CHECK", 25, "document", "object", "unique_keys"))
    c("escape_in_key", b'{"\\u0061":1}', err("MISMATCH", 2, "document", "key"))
    c("leading_zero", b"[01]", err("MISMATCH", 2, "document", "array"))
    c("plus", b"+1", err("MISMATCH", 0, "document", "value"))
    c("no_integer_part", b".5", err("MISMATCH", 0, "document", "value"))
    c("no_fraction_digits", b"[5.]", err("MISMATCH", 3, "document", "frac"))
    c("no_exponent_digits", b"[5e]", err("MISMATCH", 3, "document", "exp"))
    c("lone_high_surrogate", b'"\\ud800"', err("MISMATCH", 7, "document", "after_d"))
    c("lone_low_surrogate", b'"\\udc00"', err("MISMATCH", 4, "document", "after_d"))
    c("high_surrogate_then_not_low", b'"\\ud800\\u0041"', err("MISMATCH", 9, "document", "after_d"))
    c("unknown_escape", b'"\\x"', err("MISMATCH", 2, "document", "escape"))
    c("utf8_overlong", b'"\xc0\x80"', err("MISMATCH", 1, "document", "string"))
    c("utf8_surrogate", b'"\xed\xa0\x80"', err("MISMATCH", 2, "document", "utf8"))
    c("utf8_above_max", b'"\xf4\x90\x80\x80"', err("MISMATCH", 2, "document", "utf8"))
    c("utf8_cut", b'"\xc3', err("TRUNCATED", 2, "document", "utf8"))
    c("control_in_string", b'"a\x01"', err("MISMATCH", 2, "document", "string"))
    c("trailing_comma", b"[1,]", err("MISMATCH", 3, "document", "value"))
    c("after_the_value", b"{} x", err("MISMATCH", 3, "document"))
    c("depth_32", b"[" * 32 + b"]" * 32, err("DEPTH", 32, "document", "ws"))
    c("empty", b"", err("TRUNCATED", 0, "document", "value"))
    c("string_cut", b'"abc', err("TRUNCATED", 4, "document", "string"))
    c("single_quotes", b"'a'", err("MISMATCH", 0, "document", "value"))

    # Bounds. Arrays of zeros, 2 bytes and a 24-byte value each, in an array:
    # each holds 100000, the most, but the first, which takes what's left
    # of the 2^22 bytes. The last array's copy, with the others already
    # copied, is the peak. The bound, whose lines are straight, counts parts
    # of items more: at most one of each array, held twice at its copy.
    full = b"[" + b"0," * 99999 + b"0]"
    k = (2**22 - 2) // (len(full) + 1)
    m = (2**22 - 2 - k * (len(full) + 1) - 2) // 2
    d = b"[" + b"[" + b"0," * (m - 1) + b"0]," + b",".join([full] * k) + b"]"
    d += b" " * (2**22 - len(d))
    reach("json", "document", "most_items", d, DONE, memory=(k + 2) * 2 * 24, window=0, examined=0)



# --- msgpack ---------------------------------------------------------------


def msgpack():
    def doc(name, data, expect):
        case("msgpack", "document", name, data, expect)

    def stream(name, data, expect):
        case("msgpack", "stream", name, data, expect)

    be = lambda fmt, *v: struct.pack(">" + fmt, *v)
    every = [
        b"\x05", b"\x81\xa1k\x01", b"\x92\x01\x02", b"\x90", b"\x80", b"\xa3abc", b"\xa0",
        b"\xc0", b"\xc2", b"\xc3",
        b"\xc4\x02ab", b"\xc5" + be("H", 2) + b"ab", b"\xc6" + be("I", 2) + b"ab",
        b"\xc7\x02\x05ab", b"\xc8" + be("H", 2) + b"\xfbab", b"\xc9" + be("I", 2) + b"\x05ab",
        b"\xca" + be("f", 1.5), b"\xcb" + be("d", -2.25),
        b"\xcc\xff", b"\xcd" + be("H", 65535), b"\xce" + be("I", 2**32 - 1), b"\xcf" + be("Q", 2**64 - 1),
        b"\xd0\x80", b"\xd1" + be("h", -32768), b"\xd2" + be("i", -2**31), b"\xd3" + be("q", -2**63),
        b"\xd4\x01a", b"\xd5\x01ab", b"\xd6\x01abcd", b"\xd7\x01" + b"a" * 8, b"\xd8\xff" + b"a" * 16,
        b"\xd9\x03abc", b"\xda" + be("H", 3) + b"abc", b"\xdb" + be("I", 3) + b"abc",
        b"\xdc" + be("H", 1) + b"\x01", b"\xdd" + be("I", 1) + b"\x01",
        b"\xde" + be("H", 1) + b"\x01\x02", b"\xdf" + be("I", 1) + b"\x01\x02",
        b"\xe0", b"\xff",
    ]
    stream("every_type", b"".join(every), DONE)
    stream("none", b"", DONE)
    doc("utf8_text", b"\xa9" + "é€😀".encode(), DONE)
    doc("nested", b"\x82\xa1a\x93\x01\x92\xc0\xc3\x81\xa1b\xa0\xa1c\xde\x00\x00", DONE)
    doc("str8_empty", b"\xd9\x00", DONE)
    doc("depth_64", b"\x91" * 63 + b"\x01", DONE)

    doc("c1", b"\xc1", err("MISMATCH", 0, "document", "value"))
    doc("c1_inside", b"\x92\x01\xc1", err("MISMATCH", 2, "document", "value"))
    doc("fixstr_not_utf8", b"\xa2a\xff", err("REGION", 2, "document", "value"))
    doc("str8_overlong", b"\xd9\x02\xc0\x80", err("REGION", 2, "document", "value"))
    doc("str8_surrogate", b"\xd9\x03\xed\xa0\x80", err("MISMATCH", 3, "document", "utf8"))
    doc("str8_cut", b"\xd9\x05ab", err("TRUNCATED", 4, "document", "utf8_text"))
    doc("fixstr_cut_in_utf8", b"\xa2\xc3", err("TRUNCATED", 2, "document", "utf8"))
    doc("array_short", b"\x92\x01", err("TRUNCATED", 2, "document", "value"))
    doc("map16_short", b"\xde\xff\xff\x01\x02", err("TRUNCATED", 5, "document", "value"))
    doc("bin8_cut", b"\xc4\x05ab", err("TRUNCATED", 4, "document", "value"))
    doc("ext8_cut", b"\xc7\x05\x01ab", err("TRUNCATED", 5, "document", "value"))
    doc("uint32_cut", b"\xce\x00\x01", err("TRUNCATED", 3, "document", "value"))
    doc("two_values", b"\x01\x02", err("MISMATCH", 1, "document"))
    doc("depth_65", b"\x91" * 64 + b"\x01", err("DEPTH", 64, "document", "value"))
    doc("empty", b"", err("TRUNCATED", 0, "document", "value"))
    stream("cut_after_one", b"\x01\x92\x01", err("TRUNCATED", 3, "document", "value"))

    # Bounds. An array32 of nils, as many as 2^20 bytes hold: a byte each,
    # and a 40-byte value, held twice as the list is copied. The bound,
    # whose lines are straight, counts a part of an item more: at most one.
    n = 2**20 - 5
    d = b"\xdd" + struct.pack(">I", n) + b"\xc0" * n
    reach("msgpack", "document", "most_items", d, DONE, memory=2 * 40, window=0, examined=0)
    reach("msgpack", "stream", "most_items", d, DONE, memory=2 * 40, window=0, examined=0)


# --- pcap ------------------------------------------------------------------


def pcap():
    def c(name, data, expect):
        case("pcap", "capture", name, data, expect)

    def header(order="<", magic=0xa1b2c3d4, major=2, minor=4, snaplen=65535, network=1):
        return struct.pack(order + "IHHiIII", magic, major, minor, 0, 0, snaplen, network)

    def packet(order="<", sec=1700000000, frac=0, data=b"abcd", orig=None):
        return struct.pack(order + "IIII", sec, frac, len(data), len(data) if orig is None else orig) + data

    c("little_micro", header() + packet(frac=123456, orig=60) + packet(sec=1700000001, frac=5, data=b"hi"), DONE)
    c("big_micro", header(">") + packet(">"), DONE)
    c("little_nano", header(magic=0xa1b23c4d) + packet(frac=999999999), DONE)
    c("big_nano", header(">", magic=0xa1b23c4d) + packet(">", frac=999999999), DONE)
    c("no_packets", header(), DONE)
    c("empty_packet", header() + packet(data=b""), DONE)
    c("at_snaplen", header(snaplen=4) + packet(), DONE)
    c("micro_fraction_max", header() + packet(frac=999999), DONE)
    c("fcs_bits", header(network=0x14000001) + packet(), DONE)

    c("magic_unknown", header(magic=0xa1b2c3d5) + packet(),
      err("CHECK", 4, "file_header", check="known_magic"))
    c("version_2_3", header(minor=3) + packet(), err("CHECK", 8, "file_header", check="version_2_4"))
    c("version_1_4", header(">", major=1) + packet(">"), err("CHECK", 8, "file_header", check="version_2_4"))
    c("micro_fraction_over", header() + packet(frac=1000000),
      err("CHECK", 40, "record_header", check="fraction"))
    c("nano_fraction_over", header(">", magic=0xa1b23c4d) + packet(">", frac=1000000000),
      err("CHECK", 40, "record_header", check="fraction"))
    c("over_snaplen", header(snaplen=3) + packet(), err("CHECK", 40, "record_header", check="within_snaplen"))
    c("over_original", header() + packet(orig=3), err("CHECK", 40, "record_header", check="within_original"))
    d = header() + packet()
    c("packet_cut", d[:-2], err("TRUNCATED", len(d) - 2))
    c("record_header_cut", (header() + packet())[:34], err("TRUNCATED", 34, "record_header"))
    c("file_header_cut", header()[:10], err("TRUNCATED", 10, "file_header"))
    c("empty", b"", err("TRUNCATED", 0, "file_header"))

    def rec(name, data, args, expect):
        case("pcap", "record_header", name, data, expect, args)

    rec("big", struct.pack(">IIII", 1, 2, 3, 4), ["byte_order=2", "snaplen=100", "nanoseconds=false"], DONE)
    rec("little_nano", struct.pack("<IIII", 1, 999999999, 3, 4), ["byte_order=1", "snaplen=100", "nanoseconds=true"],
        DONE)
    rec("order_3", struct.pack(">IIII", 1, 2, 3, 4), ["byte_order=3", "snaplen=100", "nanoseconds=false"],
        err("CHECK", 0, "record_header"))

    # Bounds. Every header and record header reaches its unit's, which have
    # nothing of variable size. A packet of a byte: the header's 24 bytes and
    # the record header's 16 are held while the byte goes by, 41 of window,
    # and their values, 48 and 16 bytes, are the memory.
    exact = dict(memory=0, window=0, examined=0)
    reach("pcap", "capture", "one_byte_packet", header() + packet(data=b"a"), DONE, **exact)
    reach("pcap", "file_header", "any", header(), DONE, **exact)
    reach("pcap", "record_header", "any", struct.pack("<IIII", 1, 2, 3, 4),
          DONE, ["byte_order=1", "snaplen=100", "nanoseconds=false"], **exact)



# --- tar -------------------------------------------------------------------



def captured(path):
    """An input written by another program, kept as the corpus has it."""
    return (ROOT / "tests/corpus" / path).read_bytes()


def tar():
    def c(name, data, expect):
        case("tar", "layer", name, data, expect)

    def field(value, n):
        assert len(value) <= n
        return value + b"\0" * (n - len(value))

    def ustar(name=b"a.txt", mode=b"0000644\0", size=0, typeflag=b"0", linkname=b"", magic=b"ustar\0",
              version=b"00", devmajor=b"", devminor=b"", prefix=b"", raw_size=None, chksum=None):
        h = (field(name, 100) + mode + b"0000000\0" + b"0000000\0"
             + (raw_size if raw_size is not None else b"%011o\0" % size)
             + b"15125437000\0" + b" " * 8 + typeflag + field(linkname, 100) + magic + version
             + field(b"u", 32) + field(b"g", 32) + field(devmajor, 8) + field(devminor, 8)
             + field(prefix, 155) + b"\0" * 12)
        assert len(h) == 512
        s = sum(h) if chksum is None else chksum
        return h[:148] + b"%06o\0 " % s + h[156:]

    def pad(data):
        return data + b"\0" * (-len(data) % 512)

    def record(k, v):
        body = b" " + k + b"=" + v + b"\n"
        n = len(body) + 1
        while len(str(n)) + len(body) != n:
            n = len(str(n)) + len(body)
        return str(n).encode() + body

    def pax(records, **kw):
        return ustar(name=b"PaxHeaders/a", typeflag=b"x", size=len(records), **kw) + pad(records)

    END = b"\0" * 1024
    hello = ustar(size=6) + pad(b"hello\n")

    c("python_ustar", captured("tar/layer/python_ustar.in"), DONE)
    c("python_pax", captured("tar/layer/python_pax.in"), DONE)
    c("one_file", hello + END, DONE)
    c("no_entries", END, DONE)
    c("blocking_padding", hello + END + b"\0" * 512 * 8, DONE)
    c("dir_and_links", ustar(name=b"d/", typeflag=b"5") + ustar(name=b"l", typeflag=b"2", linkname=b"a.txt")
      + ustar(name=b"h", typeflag=b"1", linkname=b"a.txt") + END, DONE)
    c("devices_and_fifo", ustar(name=b"c", typeflag=b"3", devmajor=b"0000001\0", devminor=b"0000003\0")
      + ustar(name=b"b", typeflag=b"4", devmajor=b"0000010\0", devminor=b"0000000\0")
      + ustar(name=b"f", typeflag=b"6") + END, DONE)
    c("old_regular_and_contiguous", ustar(typeflag=b"\0", size=3) + pad(b"abc")
      + ustar(typeflag=b"7", size=2) + pad(b"de") + END, DONE)
    c("prefix_and_full_name", ustar(name=b"n" * 100, prefix=b"p" * 155) + END, DONE)
    c("pax_size_ustar_zero", pax(record(b"size", b"3")) + ustar(size=0) + pad(b"abc") + END, DONE)
    c("pax_size_equal", pax(record(b"size", b"3") + record(b"path", b"x/y")) + ustar(size=3) + pad(b"abc") + END,
      DONE)
    c("pax_without_size", pax(record(b"path", b"a" * 200) + record(b"mtime", b"1700000000.5"))
      + ustar(size=3) + pad(b"abc") + END, DONE)
    c("checksum_spaces", ustar()[:154] + b"\0 " + ustar()[156:] + END, DONE)

    c("checksum_wrong", ustar(chksum=1234) + END, err("CHECK", 512, "block", "header", "checksum"))
    c("checksum_off_by_one", ustar(chksum=sum(ustar()[:148] + b" " * 8 + ustar()[156:]) + 1) + END,
      err("CHECK", 512, "block", "header", "checksum"))
    c("gnu_long_name", ustar(typeflag=b"L", size=0) + END, err("CHECK", 512, "block", "header", "known_type"))
    c("pax_global", ustar(typeflag=b"g", size=0) + END, err("CHECK", 512, "block", "header", "known_type"))
    c("dir_with_data", ustar(name=b"d/", typeflag=b"5", size=3) + pad(b"abc") + END,
      err("CHECK", 512, "block", "header", "no_data_but_files"))
    c("name_text_after_nul", ustar(name=b"a\0b") + END, err("REGION", 2, "block", "text1"))
    c("name_empty", ustar(name=b"") + END, err("MISMATCH", 100, "block"))   # decided as an end marker
    c("gnu_magic", ustar(magic=b"ustar ", version=b" \0") + END, err("MISMATCH", 262, "block", "header"))
    c("base256_size", ustar(raw_size=b"\x80" + b"\0" * 7 + b"\0\0\0\x06") + pad(b"hello\n") + END,
      err("MISMATCH", 124, "block", "octal"))
    c("mode_not_octal", ustar(mode=b"0000648\0") + END, err("REGION", 106, "block", "octal"))
    d = pax(record(b"path", b"a") + record(b"path", b"b"))
    c("pax_keyword_twice", d + ustar() + END, err("CHECK", 512 + len(record(b"path", b"a")) * 2, "pax_records",
                                                  check="one_each"))
    c("pax_reclen_too_small", pax(b"3 a=b\n") + ustar() + END, err("ARITH", 516, "pax_records", "pax_record"))
    c("pax_reclen_too_big", pax(b"99 a=b\n") + ustar() + END, err("REGION", 517, "pax_records", "pax_record"))
    c("pax_size_letters", pax(record(b"size", b"ab")) + ustar() + END,
      err("MISMATCH", 512 + len(record(b"size", b"ab")), "pax_records"))
    c("pax_and_ustar_sizes_differ", pax(record(b"size", b"3")) + ustar(size=5) + pad(b"abc") + END,
      err("CHECK", 1536, check="sizes_agree"))
    c("pax_then_end", pax(record(b"path", b"a")) + END, err("CHECK", 1536, check="entry_after_ext"))
    keys = [b"k%d" % i for i in range(513)]
    c("pax_records_512", pax(b"".join(record(k, b"") for k in keys[:512])) + ustar() + END, DONE)
    d = pax(b"".join(record(k, b"") for k in keys))
    c("pax_records_513", d + ustar() + END, err("COUNT", d.index(b"8 k512=\n"), "pax_records"))   # the 513th's start
    c("pax_then_pax", pax(record(b"path", b"a")) + pax(record(b"path", b"b")) + ustar() + END,
      err("CHECK", 1536, check="entry_after_ext"))
    c("pax_size_for_dir", pax(record(b"size", b"0")) + ustar(name=b"d/", typeflag=b"5") + END,
      err("CHECK", 1536, check="ext_size_only_for_files"))
    c("padding_not_zero", ustar(size=3) + b"abc\0\0X" + b"\0" * 506 + END, err("MISMATCH", 517))
    c("one_zero_block", hello + b"\0" * 512, err("TRUNCATED", 1536, "zero_block"))
    c("block_after_end", hello + END + b"a" + b"\0" * 511, err("MISMATCH", 2048, "zero_block"))
    c("part_block_after_end", hello + END + b"\0" * 100, err("TRUNCATED", 2148, "zero_block"))
    c("data_cut", ustar(size=100) + b"a" * 50, err("TRUNCATED", 562))
    c("header_cut", ustar()[:300], err("TRUNCATED", 300, "block", "text"))
    c("empty", b"", err("TRUNCATED", 0, "block"))

    # Bounds. 512 pax records, the most, a 40-byte value each, held twice as
    # the list is copied: keywords of a byte, then of two, no two the same,
    # the last record padded to the unit's limit, 65536 bytes. The layer
    # holds the header before them, and the block after them, as a byte of
    # the entry's data goes by.
    exact = dict(memory=0, window=0, examined=0)
    chars = [bytes([x]) for x in range(0x21, 0x7f) if x != ord("=")]
    keys = (chars + [a + b for a in chars for b in chars])[:512]
    records = b"".join(record(k, b"") for k in keys[:-1])
    records += next(r for r in (record(keys[-1], b"v" * n) for n in range(65536)) if len(records + r) == 65536)
    reach("tar", "pax_records", "most_records", records, DONE, **exact)
    reach("tar", "layer", "most_records", pax(records) + ustar(size=1) + pad(b"a") + END, DONE, **exact)
    reach("tar", "block", "header", ustar(), DONE, **exact)
    reach("tar", "zero_block", "any", b"\0" * 512, DONE, **exact)



# --- tls13 -----------------------------------------------------------------


def tls13():
    u8 = lambda x: struct.pack(">B", x)
    u16 = lambda x: struct.pack(">H", x)
    u24 = lambda x: struct.pack(">I", x)[1:]
    u32 = lambda x: struct.pack(">I", x)
    vec8 = lambda b: u8(len(b)) + b
    vec16 = lambda b: u16(len(b)) + b
    ext = lambda typ, body: u16(typ) + vec16(body)

    def sni(*names, kind=0):
        return ext(0, vec16(b"".join(u8(kind) + vec16(n) for n in names)))

    groups = ext(10, vec16(u16(0x11ec) + u16(29) + u16(23)))
    sigalgs = ext(13, vec16(u16(0x0403) + u16(0x0804) + u16(0x0401)))
    alpn = ext(16, vec16(vec8(b"h2") + vec8(b"http/1.1")))
    versions = ext(43, vec8(u16(0x0304) + u16(0x0303)))
    modes = ext(45, vec8(b"\x01"))
    shares = ext(51, vec16(u16(29) + vec16(b"\x11" * 32) + u16(0x11ec) + vec16(b"\x22" * 1216)))
    psk = ext(41, vec16(vec16(b"ticket") + u32(1234)) + vec16(vec8(b"\x33" * 32)))
    usual = [sni(b"example.com"), groups, sigalgs, alpn, versions, modes, shares]

    def hello(exts=None, version=0x0303, session=b"\x02" * 32, suites=u16(6) + u16(0x1301) + u16(0x1302) + u16(0x1303),
              compression=vec8(b"\0"), raw_exts=None):
        exts = usual if exts is None else exts
        body = (u16(version) + b"\x01" * 32 + vec8(session) + suites + compression
                + (raw_exts if raw_exts is not None else vec16(b"".join(exts))))
        return u8(1) + u24(len(body)) + body

    def c(name, data, expect):
        case("tls13", "handshake", name, data, expect)

    def bad(name, data, reason, off, rule=None, check=None):
        c(name, data, err(reason, off, "handshake_message", rule, check))

    def end_of(exts):
        return len(hello(exts))

    c("python_client_hello", captured("tls13/handshake/python_client_hello.in"), DONE)
    c("client_hello", hello(), DONE)
    c("psk_last", hello(usual + [psk]), DONE)
    c("padding_early_data_cookie", hello(usual + [ext(21, b"\0" * 100), ext(42, b""), ext(44, vec16(b"c"))]), DONE)
    c("unknown_extension", hello(usual + [ext(0xfe0d, b"ech")]), DONE)
    c("no_session_id", hello(session=b""), DONE)
    c("label_63", hello([sni(b"a" * 63 + b".com"), versions]), DONE)
    c("labels_127", hello([sni(b".".join([b"a"] * 127)), versions]), DONE)
    c("two_messages", hello() + u8(2) + u24(3) + b"abc", DONE)
    c("none", b"", DONE)

    bad("legacy_version_tls10", hello(version=0x0301), "CHECK", 6, "client_hello", "tls12_legacy_version")
    bad("session_id_33", hello(session=b"\x02" * 33), "REGION", 39, "client_hello")
    bad("suites_odd", hello(suites=u16(5) + b"\x13\x01\x13\x02\x13"), "REGION", 78, "client_hello")
    bad("suites_empty", hello(suites=u16(0)), "REGION", 73, "client_hello")
    bad("compression_deflate", hello(compression=vec8(b"\x01")), "CHECK", 81, "client_hello", "null_compression")
    bad("compression_two", hello(compression=vec8(b"\0\x01")), "CHECK", 82, "client_hello", "null_compression")
    bad("extensions_7_bytes", hello([ext(43, vec8(u16(0x0304)))]), "REGION", 83, "client_hello")
    d = hello(usual + [u16(0xfe0d) + u16(10) + b"ech"])
    bad("extension_longer_than_list", d, "REGION", len(d) - 3, "client_extension")
    d = hello(usual + [versions])
    bad("extension_twice", d, "CHECK", len(d), "client_hello", "one_of_each")
    d = hello([sni(b"example.com"), psk, versions])
    bad("psk_not_last", d, "CHECK", len(d), "client_hello", "psk_last")
    d = hello([sni(b"example.com"), groups, sigalgs, shares])
    bad("no_supported_versions", d, "CHECK", len(d), "client_hello", "offers_tls13")
    d = hello([sni(b"example.com"), ext(43, vec8(u16(0x0303) + u16(0x0302)))])
    bad("tls12_only", d, "CHECK", len(d), "client_hello", "offers_tls13")
    d = hello([sni(b"example.com."), versions])
    bad("name_trailing_dot", d, "REGION", d.index(b".com.") + 5, "dns_label")
    d = hello([sni(b"a..b"), versions])
    bad("name_empty_label", d, "MISMATCH", d.index(b"..") + 1, "dns_label")
    d = hello([sni(b"a_b"), versions])
    bad("name_underscore", d, "REGION", d.index(b"_"), "server_name")
    d = hello([sni(b"a" * 64 + b".com"), versions])
    bad("label_64", d, "COUNT", d.index(b"a" * 64) + 63, "dns_label")
    d = hello([sni(b".".join([b"a"] * 128)), versions])
    bad("labels_128", d, "COUNT", d.index(b"a.a.") + 2 * 127 - 1, "server_name")
    d = hello([sni(b"example.com", kind=1), versions])
    bad("name_type_1", d, "CHECK", d.index(b"example") - 2, "server_name", "host_name_type")
    d = hello([sni(b"a.com", b"b.com"), versions])
    bad("two_names", d, "CHECK", d.index(b"b.com") + 5, "server_names", "one_name")
    d = hello(usual + [ext(21, b"\0\0\x01\0")])
    bad("padding_not_zero", d, "REGION", len(d) - 2, "client_extension")
    d = hello(usual + [ext(42, b"x")])
    bad("early_data_not_empty", d, "REGION", len(d) - 1, "client_extension")
    dup = ext(51, vec16(u16(29) + vec16(b"\x11" * 32) + u16(29) + vec16(b"\x12" * 32)))
    d = hello([sni(b"example.com"), versions, dup])
    bad("key_share_group_twice", d, "CHECK", len(d), "client_shares", "one_per_group")
    two = ext(41, vec16(vec16(b"t1") + u32(1) + vec16(b"t2") + u32(2)) + vec16(vec8(b"\x33" * 32)))
    d = hello(usual + [two])
    bad("psk_binder_missing", d, "CHECK", len(d), "offered_psks", "one_binder_each")
    short = ext(41, vec16(vec16(b"ticket") + u32(1)) + vec16(vec8(b"\x33" * 31) + b"\0"))
    d = hello(usual + [short])
    bad("psk_binder_31", d, "REGION", len(d) - 32, "psk_binder")
    d = hello()
    c("message_cut", d[:-10], err("TRUNCATED", len(d) - 10, "handshake_message", "key_share_entry"))
    c("message_over_limit", u8(1) + u24(70000) + b"\0" * 10, err("LIMIT", 4, "handshake_message"))

    def rec(name, data, expect):
        case("tls13", "records", name, data, expect)

    rec("python_client_hello", captured("tls13/records/python_client_hello.in"), DONE)
    rec("every_type", u8(22) + u16(0x0301) + vec16(b"hs") + u8(20) + u16(0x0303) + vec16(b"\x01")
        + u8(21) + u16(0x0303) + vec16(b"\x02\x28") + u8(23) + u16(0x0303) + vec16(b"x" * 100), DONE)
    rec("empty_change_cipher_spec", u8(20) + u16(0x0303) + vec16(b""), DONE)
    rec("largest", u8(23) + u16(0x0303) + vec16(b"x" * (2**14 + 256)), DONE)
    rec("none", b"", DONE)
    rec("type_24", u8(24) + u16(0x0303) + vec16(b"x"), err("CHECK", 5, "record_header", check="known_type"))
    rec("too_large", u8(23) + u16(0x0303) + vec16(b"x" * (2**14 + 257)),
        err("CHECK", 5, "record_header", check="record_size"))
    rec("empty_handshake", u8(22) + u16(0x0303) + vec16(b""),
        err("CHECK", 5, "record_header", check="no_empty_handshake"))
    rec("data_cut", u8(22) + u16(0x0303) + u16(10) + b"abc", err("TRUNCATED", 8))
    rec("header_cut", u8(22) + u16(0x0303), err("TRUNCATED", 3, "record_header"))

    # Bounds. A ClientHello of 65536 bytes, the unit's limit, of 4-byte
    # extensions of types it doesn't know: a 48-byte value each, held twice
    # as the list is copied. offers_tls13 wants a supported_versions, of 7
    # bytes, and 2 bytes are left, which go to the session id: an extension
    # short of the bound, and a cipher suite, the bound giving the list room
    # for one more. A record of a byte: its header's 5 bytes are held as the
    # byte goes by.
    exact = dict(memory=0, window=0, examined=0)
    many = [ext(43, vec8(u16(0x0304)))] + [ext(0x100 + i, b"") for i in range(16370)]
    d = hello(many, session=b"\x02" * 2, suites=vec16(u16(0x1301)))
    assert len(d) == 65536
    reach("tls13", "handshake_message", "most_extensions", d, DONE, memory=2 * 48 + 2 * 8, window=0, examined=0)
    reach("tls13", "handshake", "most_extensions", d, DONE, memory=2 * 48 + 2 * 8, window=0, examined=0)
    reach("tls13", "record_header", "any", u8(22) + u16(0x0303) + u16(1), DONE, **exact)
    reach("tls13", "records", "one_byte", u8(23) + u16(0x0303) + vec16(b"x"), DONE, **exact)



# --- email -----------------------------------------------------------------


def email():
    DATE = b"Date: Fri, 4 Dec 2026 10:00:00 +0000"
    FROM = b"From: a@example.org"
    MIME = b"MIME-Version: 1.0"

    def msg(*fields, body=b"hi\r\n", base=(DATE, FROM)):
        return b"".join(f + b"\r\n" for f in (*base, *fields)) + b"\r\n" + body

    def multipart(boundary, parts, preamble=b"", epilogue=b"", pad=b""):
        return (preamble + b"--" + boundary + pad + b"\r\n"
                + (b"\r\n--" + boundary + pad + b"\r\n").join(parts) + b"\r\n--" + boundary + b"--" + epilogue)

    def nested(level, k):
        b = b"b%d" % level
        inner = (b"\r\nleaf" if level == k else
                 b"Content-Type: multipart/mixed; boundary=b%d\r\n\r\n" % (level + 1) + nested(level + 1, k))
        return multipart(b, [inner])

    def mp_msg(ct=b"multipart/mixed; boundary=b1", parts=(b"\r\none", b"Content-Type: text/plain\r\n\r\ntwo"), **kw):
        return msg(MIME, b"Content-Type: " + ct, body=multipart(b"b1", list(parts), **kw))

    def c(name, data, expect):
        case("email", "message", name, data, expect)

    def H(d):
        return d.index(b"\r\n\r\n") + 4

    def head_check(name, data, check):
        c(name, data, err("CHECK", H(data), "message_header", check=check))

    def section_check(name, data, check):
        c(name, data, err("CHECK", H(data), "message_header", "section", check))

    def ct_error(name, data, reason, check=None, rule="content_type"):
        c(name, data, err(reason, H(data), "message_header", rule, check))

    c("python_multipart", captured("email/message/python_multipart.in"), DONE)
    c("python_plain", captured("email/message/python_plain.in"), DONE)
    c("plain", msg(), DONE)
    c("empty_body", msg(body=b""), DONE)
    c("folded", msg(b"Subject: a\r\n b\r\n\tc", b"To: x@example.org,\r\n  y@example.org"), DONE)
    c("utf8_header", msg("Subject: café €".encode()), DONE)
    c("every_field_once", msg(b"Sender: s@x", b"Reply-To: r@x", b"To: t@x", b"Cc: c@x", b"Bcc: b@x",
                              b"Message-ID: <1@x>", b"In-Reply-To: <0@x>", b"References: <0@x>", b"Subject: s",
                              MIME, b"Comments: one", b"Comments: two", b"X-Other: 1", b"X-Other: 2"), DONE)
    c("field_names_any_case", msg(base=(b"DATE: x", b"from: y")), DONE)
    c("multipart", mp_msg(), DONE)
    c("multipart_preamble_epilogue_padding",
      mp_msg(preamble=b"preamble\r\n", epilogue=b"  \r\nepilogue\r\n", pad=b" \t"), DONE)
    c("multipart_params", mp_msg(ct=b"Multipart/Alternative ;\r\n BOUNDARY=\"b1\"; x=y"), DONE)
    c("multipart_7bit", msg(MIME, b"Content-Type: multipart/mixed; boundary=b1", b"Content-Transfer-Encoding: 7bit",
                            body=multipart(b"b1", [b"\r\na"])), DONE)
    c("boundary_70", msg(MIME, b"Content-Type: multipart/mixed; boundary=\"" + b"b" * 70 + b"\"",
                         body=multipart(b"b" * 70, [b"\r\na"])), DONE)
    c("boundary_with_space", msg(MIME, b"Content-Type: multipart/mixed; boundary=\"a b\"",
                                 body=multipart(b"a b", [b"\r\na"])), DONE)
    c("boundary_like_line", mp_msg(parts=(b"\r\n--b2\r\n-b1\r\n--b", b"\r\nx")), DONE)
    c("depth_8", msg(MIME, b"Content-Type: multipart/mixed; boundary=b1", body=nested(1, 8)), DONE)

    head_check("no_date", msg(base=(FROM,)), "one_date")
    head_check("date_twice", msg(DATE), "one_date")
    head_check("no_from", msg(base=(DATE,)), "one_from")
    head_check("from_twice", msg(b"FROM: b@example.org"), "one_from")
    for field, check in [(b"Sender", "one_sender"), (b"Reply-To", "one_reply_to"), (b"To", "one_to"),
                         (b"Cc", "one_cc"), (b"Bcc", "one_bcc"), (b"Message-ID", "one_message_id"),
                         (b"In-Reply-To", "one_in_reply_to"), (b"References", "one_references"),
                         (b"Subject", "one_subject"), (b"MIME-Version", "one_mime")]:
        name = field.decode().lower().replace("-", "_") + "_twice"
        head_check(name, msg(field + b": 1", field + b": 2"), check)
    head_check("multipart_without_mime", msg(b"Content-Type: multipart/mixed; boundary=b1",
                                             body=multipart(b"b1", [b"\r\na"])), "mime_for_multipart")

    section_check("content_type_twice", msg(b"Content-Type: text/plain", b"Content-Type: text/html"),
                  "one_content_type")
    section_check("encoding_twice", msg(b"Content-Transfer-Encoding: 7bit", b"Content-Transfer-Encoding: base64"),
                  "one_encoding")
    section_check("multipart_base64", msg(MIME, b"Content-Type: multipart/mixed; boundary=b1",
                                          b"Content-Transfer-Encoding: base64", body=multipart(b"b1", [b"\r\na"])),
                  "multipart_not_encoded")
    ct_error("param_twice", msg(b"Content-Type: text/plain; charset=a; Charset=b"), "CHECK", "one_each")
    ct_error("multipart_without_boundary", msg(MIME, b"Content-Type: multipart/mixed"), "CHECK", "has_boundary")
    many = b"".join(b"; p%d=v" % i for i in range(65))
    c("params_64", msg(b"Content-Type: text/plain" + many[:many.index(b"; p64")]), DONE)
    ct_error("params_65", msg(b"Content-Type: text/plain" + many), "COUNT")
    ct_error("boundary_ends_in_space", msg(MIME, b"Content-Type: multipart/mixed; boundary=\"ab \""), "CHECK",
             "boundary_end")
    ct_error("boundary_71", msg(MIME, b"Content-Type: multipart/mixed; boundary=\"" + b"b" * 71 + b"\""), "COUNT")
    ct_error("boundary_not_bchar", msg(MIME, b"Content-Type: multipart/mixed; boundary=\"a@b\""), "REGION")
    ct_error("boundary_empty", msg(MIME, b"Content-Type: multipart/mixed; boundary=\"\""), "REGION")
    ct_error("content_type_comment", msg(b"Content-Type: text/plain (plain text)"), "REGION", rule="section")
    ct_error("space_around_slash", msg(b"Content-Type: text / plain"), "MISMATCH")
    ct_error("space_around_equals", msg(b"Content-Type: text/plain; charset = a"), "MISMATCH", rule="param")
    ct_error("param_quoted_pair", msg(b"Content-Type: text/plain; charset=\"a\\\"b\""), "MISMATCH",
             rule="param_value")
    d = msg(b"Content-Type: text/plain; charset=a", b"Content-Type: multipart/mixed")
    section_check("content_type_twice_multipart", d, "one_content_type")

    d = msg(b"From : b@example.org", base=(DATE,))
    c("space_before_colon", d, err("MISMATCH", d.index(b" :"), "message_header", "field"))
    d = msg(b"Subject: a\nX: b")
    c("bare_lf", d, err("MISMATCH", d.index(b"\nX"), "message_header", "line"))
    d = msg(b"Subject: a\rX: b")
    c("bare_cr", d, err("MISMATCH", d.index(b"\rX") + 1, "message_header", "line"))
    d = msg(b"Subject: caf\xe9")
    c("latin1_header", d, err("MISMATCH", d.index(b"\xe9") + 1, "message_header", "utf8"))   # \xe9 leads 3 bytes
    d = msg(b"Subject: caf\xff")
    c("byte_ff_header", d, err("MISMATCH", d.index(b"\xff"), "message_header", "line"))
    d = msg(b"Subject: \xed\xa0\x80")
    c("utf8_surrogate_header", d, err("MISMATCH", d.index(b"\xed") + 1, "message_header", "utf8"))
    d = msg(b"Subject:" + b"a" * 998)
    c("line_998", d, DONE)
    d = msg(b"Subject:" + b"a" * 999)
    c("line_999", d, err("COUNT", d.index(b"Subject:") + 8 + 998, "message_header", "line"))
    d = msg(*[b"X-%d: v" % i for i in range(511)])
    c("fields_513", d, err("COUNT", d.index(b"X-510:"), "message_header", "section"))
    d = msg(*[b"X-%d: v" % i for i in range(510)])
    c("fields_512", d, DONE)
    d = msg(b"Subject: a", body=b"")[:-2]
    c("header_cut", d, err("TRUNCATED", len(d), "message_header", "section"))

    d = mp_msg(parts=(b"\r\none\r\n--b1X", b"\r\ntwo"))
    c("boundary_then_more", d, err("MISMATCH", d.index(b"--b1X") + 4, "delimiter"))
    d = mp_msg()[:-len(b"\r\n--b1--")]
    c("no_close_delimiter", d, err("TRUNCATED", len(d)))
    d = msg(MIME, b"Content-Type: multipart/mixed; boundary=b1", body=b"only a preamble\r\n")
    c("no_delimiter", d, err("TRUNCATED", len(d)))
    d = mp_msg(parts=(b"Content-Type: text/plain\r\nContent-Type: text/html\r\n\r\none",))
    c("part_content_type_twice", d,
      err("CHECK", d.index(b"text/html\r\n\r\n") + 13, "part_header", "section", "one_content_type"))
    d = mp_msg(parts=(b"\r\none",), epilogue=b"")[:-2]
    c("close_delimiter_cut", d, err("TRUNCATED", len(d), "delimiter"))
    d = msg(MIME, b"Content-Type: multipart/mixed; boundary=b1", body=nested(1, 9))
    c("depth_9", d, err("DEPTH", d.index(b"boundary=b9\r\n\r\n") + len(b"boundary=b9\r\n\r\n")))
    d = msg(MIME, b"Content-Type: multipart/mixed; boundary=b1",
            body=multipart(b"b1", [b"Content-Type: multipart/mixed; boundary=b2\r\n\r\n--b2\r\n\r\nx"]))
    c("inner_cut_by_outer", d, err("TRUNCATED", d.index(b"x\r\n--b1--") + 1))

    # Bounds. A header of 65536 bytes, the unit's limit, with 512 fields,
    # the most, a 48-byte value each, held twice as the list is copied, and
    # a Content-Type of 64 parameters, the most, which the value keeps.
    exact = dict(memory=0, window=0, examined=0)

    def largest(*first):
        """`first`, fields to make 512, the last folded to make 65536 bytes."""
        fields = list(first) + [b"X%d: v" % i for i in range(511 - len(first))]
        lines = b"".join(f + b"\r\n" for f in fields) + b"Z:\r\n"
        left = 65536 - len(lines) - 2
        folds = []
        while left > 1000:
            k = 1000 if left - 1000 >= 3 else left - 3
            folds.append(b" " + b"a" * (k - 3) + b"\r\n")
            left -= k
        folds.append(b" " + b"a" * (left - 3) + b"\r\n")
        return lines + b"".join(folds) + b"\r\n"

    params = lambda n: b"".join(b"; p%d=v" % i for i in range(n))
    nest_ct = lambda boundary: b"Content-Type: multipart/mixed; boundary=" + boundary + params(63)
    text_ct = b"Content-Type: text/plain" + params(64)
    reach("email", "message_header", "largest", largest(DATE, FROM, MIME, nest_ct(b"b")), DONE, **exact)
    reach("email", "part_header", "largest", largest(text_ct), DONE, **exact)
    reach("email", "open_delimiter", "largest", b"--b" + b" " * 251 + b"\r\n", DONE, ["boundary=b"], **exact)
    reach("email", "delimiter", "largest", b"\r\n--b" + b" " * 249 + b"\r\n", DONE, ["boundary=b"], **exact)

    # Multiparts in multiparts, as deep as they go, each part's header the
    # largest, its boundary 70 bytes, the most, each starting with its own
    # letter: what the headers keep is held, and at the innermost part's
    # delimiter, 256 bytes with its padding, so are their bytes. Each search
    # open looks at its bytes, the innermost part's search too, and the
    # delimiter unit parses them: 9 times. Past the delimiter, each search
    # finds its own but for the last byte, from the innermost out, each
    # starting where the one before stopped: they hold all of it. The
    # delimiter's last byte is a "\n", where none of theirs starts: a byte
    # short. What comes after isn't a part's header: its first field's name,
    # "--" and 69 bytes, has no ':' after it.
    def nest(boundaries):
        """The body, and the offset of the MISMATCH that ends it."""
        body = b""
        for d in range(1, 9):
            body += b"--" + boundaries[d - 1] + b"\r\n" + largest(nest_ct(boundaries[d]) if d < 8 else text_ct)
        delimiter = b"\r\n--" + boundaries[7]
        body += b"x" + delimiter + b" " * (256 - len(delimiter) - 2) + b"\r\n"
        after = len(body)
        for d in range(6, -1, -1):
            near = (b"\r\n--" + boundaries[d])[:-1]
            body += (near[2:] if d == 6 else near[1:]) + (b"\r" if d > 0 else b"X")
        return body, after + 2 + 69

    boundaries = [bytes([ord("A") + d]) + b"b" * 69 for d in range(8)]
    head = largest(DATE, FROM, MIME, nest_ct(boundaries[0]))
    body, at = nest(boundaries)
    reach("email", "message", "deepest", head + body, err("MISMATCH", len(head) + at, "part_header", "field"),
          memory=0, window=1, examined=0)
    # Without the message's header, the outermost boundary, a parameter, can
    # be as long as a search's delimiter allows: 252 bytes.
    outer = b"Z" * 252
    body, at = nest([outer] + boundaries[1:])
    reach("email", "multipart", "deepest", body, err("MISMATCH", at, "part_header", "field"),
          ["boundary=" + outer.decode()], memory=0, window=1, examined=0)



# --- constructs: tests/corpus/constructs.lss ---------------------------------


def constructs():
    def c(start, name, data, expect, args=()):
        case("constructs", start, name, data, expect, args)

    # pad: the inner region starts at 6, so its pads count from 6.
    c("padded", "pass", b"\x01\0\0\0\x02!" + b"\x03\0\0\0\x04?", DONE)
    c("padded", "not_zero", b"\x01\0\x01\0\x02!" + b"\x03\0\0\0\x04?", err("MISMATCH", 2, "padded"))
    c("padded", "inner_not_zero", b"\x01\0\0\0\x02!" + b"\x03\0\0\x05\x04?", err("MISMATCH", 9, "padded"))
    c("padded", "cut", b"\x01\0\0", err("TRUNCATED", 3, "padded"))

    c("ended", "pass", b"\x03123", DONE)
    c("ended", "byte_left", b"\x0312x", err("MISMATCH", 3, "ended"))
    c("ended", "digit_over", b"\x041234", err("COUNT", 4, "ended"))
    c("ended", "cut_inside", b"\x0312", err("TRUNCATED", 3, "ended"))
    c("ended", "empty_region", b"\x00", err("REGION", 1, "ended"))

    c("flagged", "wide", b"\x01\x12\x34", DONE)
    c("flagged", "narrow", b"\x00\x07", DONE)
    c("flagged", "wide_extra", b"\x03\x00\x01ab", DONE)
    c("flagged", "narrow_extra", b"\x02\x05ab", DONE)
    c("flagged", "unknown_flag", b"\x04", err("CHECK", 1, "flagged", check="known_flags"))
    c("absent", "present", b"\x01\x00\x02", DONE)
    c("absent", "absent", b"\x00", err("CHECK", 1, "absent", check="v"))

    c("pair", "pass", b"ab=123;", DONE)
    c("pair", "empty_key", b"=1;", DONE)
    c("pair", "not_a_number", b"ab=12x;", err("REGION", 5, "pair"))
    c("pair", "empty_value", b"ab=;", err("REGION", 3, "pair"))
    c("pair", "six_digits", b"ab=123456;", err("COUNT", 8, "pair"))
    c("pair", "no_semicolon", b"ab=123", err("TRUNCATED", 6, "pair"))
    c("pair", "no_equals", b"ab", err("TRUNCATED", 2, "pair"))
    c("pair", "over_limit", b"a" * 70, err("LIMIT", 64, "pair"))
    c("framed", "pass", b"\x04ab,c", DONE)
    c("framed", "comma_outside", b"\x03abc,d", err("REGION", 4, "framed"))
    c("framed", "cut_after_comma", b"\x05ab,", err("TRUNCATED", 4, "framed"))

    num = lambda a, b, c3: struct.pack(">IH", a, b) + struct.pack("<I", c3)[:3]
    c("numbers", "pass", num(1000000, 7, 0x35), DONE)
    c("numbers", "not_a_digit", num(1000000, 7, 0x123456), DONE)
    c("numbers", "divide_by_zero", num(1000000, 0, 0x35), err("ARITH", 9, "numbers"))
    c("numbers", "shift_loses_bits", num(2**24, 7, 0x35), err("ARITH", 9, "numbers"))
    c("numbers", "unsigned_of_negative", num(50000, 7, 0x35), err("ARITH", 9, "numbers"))

    good = b"123456789" + struct.pack("<I", 0xCBF43926) + struct.pack(">H", 0x31C3) + struct.pack("<Q", 0x995DC9BBDF1939FA)
    c("crcs", "pass", good, DONE)
    c("crcs", "crc32_wrong", good[:9] + b"\0" + good[10:], err("CHECK", 23, "crcs", check="crc32_ok"))
    c("crcs", "crc16_wrong", good[:13] + b"\0" + good[14:], err("CHECK", 23, "crcs", check="crc16_ok"))
    c("crcs", "crc64_wrong", good[:-1] + b"\0", err("CHECK", 23, "crcs", check="crc64_ok"))

    c("listed", "pass", b"\x03\x05\x0c\x07", DONE)
    c("listed", "empty", b"\x00", err("CHECK", 1, "listed", check="head"))
    c("listed", "one", b"\x01\x05", err("CHECK", 2, "listed", check="second"))
    c("listed", "twice", b"\x02\x05\x05", err("CHECK", 3, "listed", check="distinct"))
    c("listed", "none_big", b"\x02\x05\x06", err("CHECK", 3, "listed", check="big"))
    c("listed", "short", b"\x03\x05\x0c", err("TRUNCATED", 3, "listed"))

    c("csv", "two", b"1,2;", DONE)
    c("csv", "three_negative", b"-1,22,333;", DONE)
    c("csv", "one", b"1;", err("MISMATCH", 1, "csv"))
    c("csv", "four", b"1,2,3,4;", err("COUNT", 5, "csv"))
    c("csv", "four_digits", b"1,2222;", err("COUNT", 5, "csv"))
    c("csv", "two_minus", b"--1,2;", err("COUNT", 1, "csv"))
    c("csv", "cut", b"1,2", err("TRUNCATED", 3, "csv"))

    c("tail", "a", b"a;", DONE)
    c("tail", "b", b"b;", DONE)
    c("tail", "neither", b";", DONE)
    c("tail", "other", b"c;", err("MISMATCH", 0, "tail"))
    c("tail", "empty", b"", err("TRUNCATED", 0, "tail"))
    c("words", "ab", b"ab;", DONE)
    c("words", "abc", b"abc;", DONE)
    c("words", "b", b"b;", DONE)
    c("words", "parts_after_a", b"ax;", err("MISMATCH", 1, "words"))
    c("words", "ab_then_other", b"abd;", err("MISMATCH", 2, "words"))
    c("words", "cut", b"a", err("TRUNCATED", 1, "words"))
    c("method", "get", b"GeT ", DONE)
    c("method", "post", b"PoSt ", DONE)
    c("method", "put", b"pUT ", DONE)
    c("method", "patch", b"PATCH ", err("MISMATCH", 1, "method"))
    c("method", "cut", b"get", err("TRUNCATED", 3, "method"))

    c("nested", "pass", b"\x00\x05abcd", DONE)
    c("nested", "cut", b"\x00\x05ab", err("TRUNCATED", 4, "nested"))
    c("as_error", "pass", b"1234;", DONE)
    c("as_error", "byte_left", b"12x4;", err("REGION", 5, "as_error"))
    c("as_error", "no_digit", b"    ;", err("MISMATCH", 5, "as_error"))
    c("as_error", "five_bytes", b"12345;", err("MISMATCH", 4, "as_error"))

    c("walk", "pass", b"\x01\x03abc\x02\x00xx;\x03\x00", DONE)
    c("walk", "aligned", b"\x01\x03abc\x02\x00;\x03\x00!!", DONE)
    d = b"\x02\x00;" * 5 + b"\x03\x00"
    c("walk", "too_many", d, err("CHECK", len(d), check="few"))
    c("walk", "align_cut", b"\x03\x00", err("TRUNCATED", 2))
    c("walk", "after_the_end", b"\x03\x00!!X", err("MISMATCH", 4))
    c("walk", "no_semicolon", b"\x02\x00abc", err("TRUNCATED", 5))
    c("framed_word", "pass", b"\x07\x05hello and the rest", DONE)
    c("framed_word", "no_rest", b"\x07\x05hello", DONE)
    c("framed_word", "cut", b"\x07\x05hel", err("TRUNCATED", 5, "word"))
    c("framed_word", "not_a_word", b"\x07\x05hel1o", err("REGION", 5, "word"))
    c("framed_word", "empty_word", b"\x07\x00", err("REGION", 2, "word"))
    c("framed_word", "over_limit", b"\x07\x14" + b"a" * 20, err("LIMIT", 2, "word"))
    c("tree", "pass", b"v(v[v])[v]", DONE)
    c("tree", "depth_7", b"v[v[v[v[v[v[v]]]]]]", err("DEPTH", 12, "tree", "node"))
    c("chain", "pass", b"n+n-n", DONE)
    c("chain", "depth_9", b"n+n-n+n-n+n-n+n-n", err("DEPTH", 16, "chain", "even"))
    c("dropped", "pass", b"\x01\x02", DONE)
    c("dropped", "not_small", b"\x0a\x02", err("CHECK", 1, "dropped", check="small"))

    # Bounds. A unit's window counts a byte past its last, which one that
    # ends on a fixed term never looks at: those are a byte short of it.
    # flagged's bound counts both wide and narrow, which flags makes one or
    # the other: a byte more short. listed's u8s, 63 of them, take 64 bytes
    # rounded, both copies; the bound counts the most rounding can add, 7
    # bytes, for each: under an element's 8 bytes, rounded, each.
    exact = dict(memory=0, window=0, examined=0)
    fixed = dict(memory=0, window=1, examined=0)

    def r(start, name, data, expect=DONE, **short):
        reach("constructs", start, name, data, expect, **short)

    r("padded", "any", b"\x01\0\0\0\x02!" + b"\x03\0\0\0\x04?", **fixed)
    r("ended", "byte_after", b"\x04123x", err("MISMATCH", 4, "ended"), **exact)   # end looks at it
    r("flagged", "wide_extra", b"\x03\x00\x01ab", memory=0, window=2, examined=0)
    r("absent", "present", b"\x01\x00\x02", **fixed)
    r("pair", "longest", b"k" * 57 + b"=12345;", **exact)
    r("framed", "longest", b"\x3f" + b"k" * 61 + b",r", **exact)
    r("numbers", "any", num(1000000, 7, 0x35), **fixed)
    r("crcs", "any", good, **fixed)
    r("listed", "most", bytes([63]) + bytes(range(1, 64)), memory=2 * 8, window=0, examined=0)
    r("csv", "longest", b"-123,456,789;", **fixed)
    r("tail", "a", b"a;", **fixed)
    r("words", "abc", b"abc;", **fixed)
    r("method", "post", b"post ", **fixed)
    r("nested", "any", b"\x00\x05abcd", **fixed)
    r("as_error", "any", b"1234;", **fixed)
    r("dropped", "any", b"\x01\x02", **fixed)
    r("header", "any", b"\x01\x02", **exact)
    r("semicolon", "any", b";", **exact)
    r("word", "longest", b"a" * 16, **exact)
    # The most nodes: 18 under the root's low, 3 bytes each, then a path
    # through high as deep as calls go, 6, each node on it begun with "[",
    # its value read but the last's: 24 nodes, 32 bytes each.
    def tree(n):
        lo = n // 2
        hi = n - 1 - lo
        return (b"v" + (b"(" + tree(lo) + b")" if lo else b"") + (b"[" + tree(hi) + b"]" if hi else b"")) if n else b""
    r("tree", "most_begun", b"v(" + tree(18) + b")" + b"[v" * 4 + b"[", err("TRUNCATED", 64, "tree", "node"), **exact)
    # evens and odds as deep as calls go, the last call past them: 4 evens,
    # the first in the unit's value, 24 bytes each.
    r("chain", "deepest", b"n+n-" * 4, err("DEPTH", 16, "chain", "even"), **fixed)
    r("walk", "pass", b"\x01\x03abc\x02\x00xx;\x03\x00", **exact)
    r("framed_word", "longest", b"\x07\x10" + b"a" * 16 + b"x", **exact)
    r("rest", "any", b"x", **exact)


# --- Writing ---------------------------------------------------------------

FORMATS = {}


def run():
    for name, make in FORMATS.items():
        if not ONLY or name in ONLY:
            make()
    bad = 0
    witnessed = {}
    for fmt, start, name, data, expect, args, short in cases:
        d = ROOT / "tests/corpus" / fmt / start
        d.mkdir(parents=True, exist_ok=True)
        (d / f"{name}.in").write_bytes(data)
        if args:
            (d / f"{name}.args").write_text("".join(a + "\n" for a in args))
        source = source_of(fmt)
        mode = ["--run", "--split"] if short is None else ["--counts"]
        cmd = [str(LSC), *mode, source, start, *args, str(d / f"{name}.in")]
        p = subprocess.run(cmd, cwd=ROOT, capture_output=True)
        out = p.stdout.decode("latin-1").rstrip("\n").split("\n") if p.stdout else [""]
        problems = []
        if short is None:
            last = out[-1]
        else:
            last = out[-4] if len(out) >= 4 else ""
            for line, what in zip(out[-3:], BOUNDS):
                words = line.split()
                if len(words) != 4 or words[0] != what:
                    problems.append(f"no count of {what}")
                    continue
                count, bound = int(words[1]), int(words[3])
                if count > bound:
                    problems.append(f"{what} {count}, past its bound of {bound}")
                elif what in short and bound - count > short[what]:
                    problems.append(f"{what} {count}, {bound - count} short of {bound}: at most {short[what]}")
                elif what in short:
                    witnessed.setdefault((fmt, start), set()).add(what)
        if p.returncode != 0 or last != expect or problems:
            bad += 1
            print(f"{fmt}/{start}/{name}: expected {expect!r}")
            print(f"    got {last!r} (exit {p.returncode})")
            for problem in problems:
                print("    " + problem)
            for line in p.stderr.decode("latin-1").splitlines()[:12]:
                print("    " + line)
            (d / f"{name}.out").unlink(missing_ok=True)
            continue
        (d / f"{name}.out").write_bytes(p.stdout)
    print(f"{len(cases) - bad} of {len(cases)} cases as stated")
    return unwitnessed(witnessed) == 0 and bad == 0


def source_of(fmt):
    return f"tests/corpus/{fmt}.lss" if (ROOT / f"tests/corpus/{fmt}.lss").exists() else f"formats/{fmt}.lss"


def unwitnessed(witnessed):
    """The bounds of the formats made here that no witness reaches."""
    missing = 0
    for fmt in sorted({c[0] for c in cases}):
        p = subprocess.run([str(LSC), "--report", source_of(fmt)], cwd=ROOT, capture_output=True, check=True)
        for line in p.stdout.decode().splitlines():
            start = line.split()[1].rstrip(":")
            lacking = [what for what in BOUNDS if what not in witnessed.get((fmt, start), set())]
            if lacking:
                missing += 1
                print(f"{fmt}/{start}: no witness reaches its {', '.join(lacking)}")
    return missing


FORMATS.update(http1=http1, json=json, msgpack=msgpack, pcap=pcap, tar=tar, tls13=tls13, email=email, constructs=constructs)

if __name__ == "__main__":
    sys.exit(0 if run() else 1)
