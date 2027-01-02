#!/bin/sh
# tests/serve.sh SERVE: drive examples/serve over stdin and stdout.
#
# Each conversation goes in whole, in reads of 7 bytes and one byte at a
# time, so requests reach the engine split at every place: three requests
# pipelined, one with a Content-Length body, one chunked; a request with
# two Host fields, refused by a check; and a request
# whose target holds a control byte, which gets a 400, ends the
# connection, and never reaches the log on stderr: what does is the line
# ls_error_describe writes, which holds no byte of the request.
set -u
serve=$1
dir=$(mktemp -d) || exit 1
trap 'rm -rf "$dir"' EXIT
failed=0

# check NAME: what serve wrote for $dir/in, read `most` bytes at a time,
# against $dir/out.want and $dir/log.want.
check() {
    for most in 0 7 1; do
        "$serve" - $most < "$dir/in" > "$dir/out" 2> "$dir/log"
        if ! cmp -s "$dir/out" "$dir/out.want" || ! cmp -s "$dir/log" "$dir/log.want"; then
            echo "serve.sh: $1, in reads of $most bytes (0: whole), answers or logs differ"
            failed=1
        fi
    done
}

printf 'GET / HTTP/1.1\r\nHost: a\r\n\r\nPOST /form HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhelloPOST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n3;x=y\r\n!!!\r\n0\r\n\r\n' > "$dir/in"
printf 'HTTP/1.1 200 OK\r\nContent-Length: 6\r\n\r\nhello\nHTTP/1.1 404 Not Found\r\nContent-Length: 10\r\n\r\nnot found\nHTTP/1.1 200 OK\r\nContent-Length: 6\r\n\r\nhello\n' > "$dir/out.want"
printf 'GET / 200 body 0\nPOST /form 404 body 5\nPOST / 200 body 8\n' > "$dir/log.want"
check "pipelined, sized and chunked requests"

printf 'GET / HTTP/1.1\r\nHost: a\r\n\r\nGET /a\033[2Jb HTTP/1.1\r\nHost: a\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n' > "$dir/in"
printf 'HTTP/1.1 200 OK\r\nContent-Length: 6\r\n\r\nhello\nHTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\n\r\n' > "$dir/out.want"
printf 'GET / 200 body 0\nrefused: MISMATCH at offset 33, unit request_head\n' > "$dir/log.want"
check "a control byte in the target"

printf 'GET / HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n' > "$dir/in"
printf 'HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\n\r\n' > "$dir/out.want"
printf 'refused: CHECK at offset 36, unit request_head, check one_host\n' > "$dir/log.want"
check "two Host fields"

printf 'GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 2\r\n\r\nh' > "$dir/in"
printf 'HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\n\r\n' > "$dir/out.want"
printf 'refused: TRUNCATED at offset 47\n' > "$dir/log.want"
check "a body cut short"

[ "$failed" -eq 0 ] && echo "serve.sh: all passed"
exit "$failed"
