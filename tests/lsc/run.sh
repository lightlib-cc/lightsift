#!/bin/sh
# run.sh — lsc's cases, as `ninja test` runs them.
#
#   sh tests/lsc/run.sh build/lsc/lsc            check them all
#   sh tests/lsc/run.sh build/lsc/lsc --update   rewrite the .tree, .types and .report files
#
#   1. Every format in formats/ and formats/lib/ checks, and each of
#      formats/X.lss has the C types in tests/lsc/formats/X.types, as
#      `lsc --types` prints them, and the bounds in X.report, as
#      `lsc --report` prints them; tests/corpus/X.lss, a format made for the
#      corpus, has its bounds in tests/corpus/X.report.
#   2. Each tests/lsc/parse/X.lss parses to the tree in X.tree, as
#      `lsc --tree` prints it, and each tests/lsc/types/X.lss has the C
#      types in X.types. --update rewrites the .tree, .types and .report
#      files: read the diff.
#   3. Each tests/lsc/errors/X.lss fails with status 1, and the first line
#      lsc writes is the one its first line names:
#        # expect: LINE:COLUMN: MESSAGE
#      If X.err exists, all lsc writes must be what it holds.
#   4. The command line, imports and files lsc can't read.
#
# The paths are relative to the tree's root, as lsc's messages show them.

set -u

if [ $# -lt 1 ]; then
    echo "usage: sh tests/lsc/run.sh LSC [--update]" >&2
    exit 2
fi
case "$1" in
    /*) lsc=$1 ;;
    *)  lsc=$(pwd)/$1 ;;
esac
update=0
if [ "${2:-}" = --update ]; then
    update=1
fi

CDPATH= cd -- "$(dirname -- "$0")/../.." || exit 2

tmp=$(mktemp -d) || exit 2
trap 'rm -rf "$tmp"' EXIT HUP INT TERM

checks=0
failures=0

fail() {
    echo "FAIL: $*"
    failures=$((failures + 1))
}

# expect_error NAME STATUS PATTERN COMMAND...: the command fails with STATUS
# and its first line of stderr matches the shell PATTERN.
expect_error() {
    name=$1 status=$2 pattern=$3
    shift 3
    checks=$((checks + 1))
    "$@" > "$tmp/out" 2> "$tmp/err"
    got=$?
    first=$(sed -n 1p "$tmp/err")
    if [ $got -ne "$status" ]; then
        fail "$name: exit status $got, not $status"
        sed 's/^/    /' "$tmp/err"
        return
    fi
    case "$first" in
        $pattern) ;;
        *) fail "$name: expected $pattern"
           echo "    got: $first" ;;
    esac
}

# expect_output OPTION SOURCE EXPECTED WHAT: `lsc OPTION SOURCE` succeeds and
# prints what the file EXPECTED holds, or with --update, writes it there.
expect_output() {
    option=$1 source=$2 expected=$3 what=$4
    checks=$((checks + 1))
    if ! "$lsc" "$option" "$source" > "$tmp/out" 2> "$tmp/err"; then
        fail "$source doesn't check"
        sed 's/^/    /' "$tmp/err"
        return
    fi
    if [ $update -eq 1 ]; then
        cp "$tmp/out" "$expected"
    elif [ ! -f "$expected" ]; then
        fail "$source has no $expected: write it with --update, and read it"
    elif ! cmp -s "$expected" "$tmp/out"; then
        fail "$source: the $what isn't $expected"
        diff -u "$expected" "$tmp/out" | sed 's/^/    /'
    fi
}

# --- 1. Every format checks ----------------------------------------------------

for f in formats/*.lss; do
    name=${f##*/}
    expect_output --types "$f" "tests/lsc/formats/${name%.lss}.types" types
    expect_output --report "$f" "tests/lsc/formats/${name%.lss}.report" bounds
done
for f in tests/corpus/*.lss; do
    expect_output --report "$f" "${f%.lss}.report" bounds
done
for f in formats/lib/*.lss; do
    checks=$((checks + 1))
    if ! "$lsc" "$f" > "$tmp/out" 2>&1; then
        fail "$f doesn't check"
        sed 's/^/    /' "$tmp/out"
    fi
done

# --- 2. Trees and types ----------------------------------------------------------

for f in tests/lsc/parse/*.lss; do
    expect_output --tree "$f" "${f%.lss}.tree" tree
done
for f in tests/lsc/types/*.lss; do
    expect_output --types "$f" "${f%.lss}.types" types
done

# --- 3. Errors ---------------------------------------------------------------

for f in tests/lsc/errors/*.lss; do
    checks=$((checks + 1))
    expect=$(sed -n '1s/^# expect: //p' "$f")
    if [ -z "$expect" ]; then
        fail "$f: its first line isn't '# expect: LINE:COLUMN: MESSAGE'"
        continue
    fi
    where=${expect%%: *}
    message=${expect#*: }
    "$lsc" "$f" > "$tmp/out" 2> "$tmp/err"
    status=$?
    first=$(sed -n 1p "$tmp/err")
    if [ $status -ne 1 ]; then
        fail "$f: exit status $status, not 1"
        sed 's/^/    /' "$tmp/err"
    elif [ "$first" != "$f:$where: error: $message" ]; then
        fail "$f"
        echo "    expected: $f:$where: error: $message"
        echo "    got:      $first"
    elif [ -f "${f%.lss}.err" ] && ! cmp -s "${f%.lss}.err" "$tmp/err"; then
        fail "$f: the output isn't ${f%.lss}.err"
        diff -u "${f%.lss}.err" "$tmp/err" | sed 's/^/    /'
    fi
done

# --- 4. The command line, imports and files ------------------------------------

i=tests/lsc/imports

expect_error "no arguments" 2 "usage: lsc *" "$lsc"
expect_error "an unknown option" 2 "lsc: an unknown option; lsc --help lists them" "$lsc" --frobnicate x.lss
expect_error "a missing file" 1 "lsc: $i/missing.lss: can't read it (*)" "$lsc" $i/missing.lss
expect_error "a directory" 1 "lsc: $i: can't read it (*)" "$lsc" $i
expect_error "a missing import" 1 \
    "$i/imports_missing.lss:3:1: error: can't read the file it imports: $i/missing.lss (*)" \
    "$lsc" $i/imports_missing.lss
expect_error "an error in an import" 1 \
    "$i/broken.lss:3:10: error: expected a term" "$lsc" $i/imports_broken.lss
expect_error "a name declared here and in an import" 1 \
    "$i/imports_duplicate.lss:5:1: error: a second declaration named b" "$lsc" $i/imports_duplicate.lss
expect_error "a NUL in an import's path" 1 \
    "$i/imports_nul.lss:3:1: error: an import whose path is too long, or holds a NUL" "$lsc" $i/imports_nul.lss

expect_error "two of --types, --report and --run" 2 \
    "lsc: --tree, --types, --report, --write, --code and --run or --counts: one of them" "$lsc" --types --report formats/pcap.lss
expect_error "--split without --run" 2 "lsc: --split goes with --run" "$lsc" --split formats/pcap.lss
expect_error "--split with --counts" 2 "lsc: --split goes with --run" \
    "$lsc" --counts --split formats/pcap.lss capture tests/corpus/pcap/capture/no_packets.in
expect_error "--counts without an input" 2 "lsc: --counts needs a format, a unit or protocol, and an input" \
    "$lsc" --counts formats/pcap.lss capture

# The first error ends the run: the second file isn't read.
expect_error "the first error" 1 "tests/lsc/errors/term_missing.lss:2:10: *" \
    "$lsc" tests/lsc/errors/term_missing.lss $i/missing.lss

# --help, and a cycle of imports: each file is read once.
checks=$((checks + 1))
if ! "$lsc" --help > "$tmp/out" 2>&1 || ! grep -q '^usage: lsc' "$tmp/out"; then
    fail "--help"
fi
checks=$((checks + 1))
if ! "$lsc" --tree $i/cycle_a.lss ./$i/cycle_b.lss $i/../imports/cycle_a.lss > "$tmp/out" 2>&1; then
    fail "a cycle of imports"
    sed 's/^/    /' "$tmp/out"
elif [ "$(cat "$tmp/out")" != "$(printf '(import "cycle_b.lss")\n(rule a u8)\n(import "cycle_a.lss")\n(rule b u8)\n(import "cycle_b.lss")\n(rule a u8)')" ]; then
    fail "a cycle of imports: each file is read once, and printed for each time it's named"
    sed 's/^/    /' "$tmp/out"
fi

# A source over 16 MiB is refused before it's parsed.
dd if=/dev/zero of="$tmp/big.lss" bs=1048576 count=16 2> /dev/null
printf '#' >> "$tmp/big.lss"
expect_error "a source over 16 MiB" 1 "lsc: $tmp/big.lss: over 16 MiB: *" "$lsc" "$tmp/big.lss"

# --- 5. The compiled format (ROADMAP 2.1) --------------------------------------
#
# Each tests/lsc/code/X.lss, a construct or a few, lowers to the code in
# X.code, as `lsc --code` lists it from the bytes it writes; so does every
# format, into tests/lsc/formats/X.code, and tests/corpus/X.lss into
# tests/corpus/X.code. --update rewrites them. Then the writer: two runs
# write the same bytes, the .lsf.c holds the .lsf's, and the header lsc
# writes for formats/http1.lss is tests/http1.h. With --strip-names it
# writes the same header, and a .lsf without its NAME section: its flags 0,
# and it ends where NAME started (tests/test_verify.c checks the rest of
# its bytes against the named one's, and that the verifier accepts it).

for f in tests/lsc/code/*.lss; do
    expect_output --code "$f" "${f%.lss}.code" code
done
for f in formats/*.lss; do
    name=${f##*/}
    expect_output --code "$f" "tests/lsc/formats/${name%.lss}.code" code
done
for f in tests/corpus/*.lss; do
    expect_output --code "$f" "${f%.lss}.code" code
done

# A little-endian u32 of FILE at OFFSET.
u32() {
    od -An -tu4 -j "$2" -N 4 "$1" | tr -d ' '
}

mkdir -p "$tmp/w1" "$tmp/w2" "$tmp/w3"
for f in formats/*.lss tests/corpus/*.lss tests/lsc/code/*.lss tests/lsc/types/*.lss; do
    name=${f##*/}
    name=${name%.lss}
    checks=$((checks + 1))
    if ! "$lsc" --write --out "$tmp/w1" "$f" > "$tmp/out" 2>&1 ||
       ! "$lsc" --write --out "$tmp/w2" "$f" > "$tmp/out" 2>&1; then
        fail "$f doesn't write"
        sed 's/^/    /' "$tmp/out"
        continue
    fi
    for suffix in .lsf .lsf.c .h; do
        if ! cmp -s "$tmp/w1/$name$suffix" "$tmp/w2/$name$suffix"; then
            fail "$f: two runs write different $name$suffix"
        fi
    done
    # The array's bytes are the .lsf's, with the names and without.
    checks=$((checks + 1))
    if ! "$lsc" --write --strip-names --out "$tmp/w3" "$f" > "$tmp/out" 2>&1; then
        fail "$f doesn't write with --strip-names"
        sed 's/^/    /' "$tmp/out"
        continue
    fi
    for w in w1 w3; do
        if [ "$(od -An -v -tx1 "$tmp/$w/$name.lsf" | tr -s ' \n' '  ' | sed 's/^ //; s/ $//')" != \
             "$(sed -n 's/^    //p' "$tmp/$w/$name.lsf.c" | tr -d ',' | sed 's/0x//g' | tr -s ' \n' '  ' | sed 's/^ //; s/ $//')" ]; then
            fail "$f: $w/$name.lsf.c doesn't hold $name.lsf"
        fi
    done
    name_at=$(u32 "$tmp/w1/$name.lsf" $((32 + 16 * 11 + 4)))
    if ! cmp -s "$tmp/w1/$name.h" "$tmp/w3/$name.h" || [ "$(od -An -tu2 -j 6 -N 2 "$tmp/w3/$name.lsf" | tr -d ' ')" != 0 ] ||
       [ "$(od -An -tu2 -j 6 -N 2 "$tmp/w1/$name.lsf" | tr -d ' ')" != 1 ] ||
       [ "$(wc -c < "$tmp/w3/$name.lsf" | tr -d ' ')" != "$name_at" ] || [ "$(u32 "$tmp/w3/$name.lsf" 8)" != "$name_at" ] ||
       [ "$(u32 "$tmp/w3/$name.lsf" $((32 + 16 * 11 + 8)))" != 0 ]; then
        fail "$f: --strip-names writes another header, or a .lsf with names"
    fi
done
checks=$((checks + 1))
if [ $update -eq 1 ]; then
    cp "$tmp/w1/http1.h" tests/http1.h
elif ! cmp -s tests/http1.h "$tmp/w1/http1.h"; then
    fail "the header lsc writes for formats/http1.lss isn't tests/http1.h"
    diff -u tests/http1.h "$tmp/w1/http1.h" | sed 's/^/    /'
fi

expect_error "--out without --write" 2 "lsc: --out goes with --write" "$lsc" --out "$tmp" formats/pcap.lss
expect_error "--strip-names without --write" 2 "lsc: --strip-names goes with --write or --code" \
    "$lsc" --strip-names --types formats/pcap.lss
# --code --strip-names lists the same code, each unit and rule by its number.
checks=$((checks + 1))
if ! "$lsc" --code --strip-names formats/http1.lss > "$tmp/stripped" 2>&1 ||
   [ "$(wc -l < "$tmp/stripped")" != "$(wc -l < tests/lsc/formats/http1.code)" ] ||
   ! grep -q '^func [0-9]* unit #0$' "$tmp/stripped" || grep -q 'request_head' "$tmp/stripped"; then
    fail "--code --strip-names: not the code of formats/http1.lss without its names"
    sed 's/^/    /' "$tmp/stripped" | head -5
fi
expect_error "--write and --code" 2 "lsc: --tree, --types, --report, --write, --code and --run or --counts: one of them" \
    "$lsc" --write --code formats/pcap.lss
expect_error "a directory that isn't there" 1 "lsc: $tmp/none/pcap.lsf: can't write it (*)" \
    "$lsc" --write --out "$tmp/none" formats/pcap.lss
printf 'unit u limit 2^40 = { [a]{0,4294967295}; ";"; };\n' > "$tmp/count.lss"
expect_error "a count the compiled format can't hold" 1 \
    "$tmp/count.lss:1:29: error: a count bound past 2^32-2: *" "$lsc" --code "$tmp/count.lss"

# The reference interpreter: an if over a void body, held as a field, is
# a bool of whether it ran.
printf 'unit u limit 4 = { n: u8; seen: if (n > 1) "x"; };\n' > "$tmp/if.lss"
for input in '\002x' '\001'; do
    checks=$((checks + 1))
    printf "$input" > "$tmp/if.in"
    want=true
    [ "$input" = '\001' ] && want=false
    if ! "$lsc" --run "$tmp/if.lss" u "$tmp/if.in" > "$tmp/out" 2>&1 || ! grep -q "seen: $want" "$tmp/out"; then
        fail "an if over a void body, held: not seen: $want"
        sed 's/^/    /' "$tmp/out"
    fi
done

echo "lsc: $((checks - failures)) of $checks checks passed"
[ $failures -eq 0 ]
