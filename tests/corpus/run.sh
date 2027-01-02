#!/bin/sh
# run.sh — the format corpora, as `ninja test` runs them.
#
#   sh tests/corpus/run.sh build/lsc/lsc            check them all
#   sh tests/corpus/run.sh build/lsc/lsc --update   rewrite the .out files
#
# Each tests/corpus/FORMAT/START/CASE.in is an input for START, a unit or
# protocol of formats/FORMAT.lss, or of tests/corpus/FORMAT.lss, a format
# made for the tests, when there is one. lsc's reference interpreter runs START
# over it, whole and over every prefix (lsc --run --split), and the events
# must be what CASE.out holds: the values, the data and signals, and the
# error at the end if there is one, with its reason, offset and check.
# CASE.args, if there is one, holds START's parameters, NAME=VALUE a line.
# Every run, whole or of a prefix, must keep within the bounds lsc states for
# START: --run checks that.
#
# A case named reach_*.in is a witness to START's bounds: it runs once, whole
# (lsc --counts), and CASE.out holds how it ended and what it used against
# each bound, "memory N of BOUND" and the rest. make.py says how near each
# bound its witnesses come, and why.
#
# A case's name says what it tests, and an .out is checked by hand against
# the specification the format follows, not just against lsc.
# tests/corpus/make.py writes the inputs and states the outcome each must
# have, and writes an .out only when lsc agrees. --update rewrites the .out
# files: read the diff that way.
#
# The paths are relative to the tree's root, as lsc's messages show them.

set -u

if [ $# -lt 1 ]; then
    echo "usage: sh tests/corpus/run.sh LSC [--update]" >&2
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

# run_case FORMAT START INPUT: run START over INPUT, with the parameters of
# its .args, whole and split.
run_case() {
    format=$1 start=$2 input=$3
    args=${input%.in}.args
    case ${input##*/} in
        reach_*) set -- --counts "$format" "$start" ;;
        *)       set -- --run --split "$format" "$start" ;;
    esac
    if [ -f "$args" ]; then
        while IFS= read -r line || [ -n "$line" ]; do
            set -- "$@" "$line"
        done < "$args"
    fi
    "$lsc" "$@" "$input" > "$tmp/out" 2> "$tmp/err"
}

for input in tests/corpus/*/*/*.in; do
    [ -f "$input" ] || continue
    dir=${input%/*}
    start=${dir##*/}
    format=${dir%/*}
    format=${format##*/}
    if [ -f "tests/corpus/$format.lss" ]; then
        format=tests/corpus/$format.lss
    else
        format=formats/$format.lss
    fi
    expected=${input%.in}.out
    checks=$((checks + 1))
    if ! run_case "$format" "$start" "$input"; then
        fail "$input"
        sed 's/^/    /' "$tmp/err"
        continue
    fi
    if [ $update -eq 1 ]; then
        cp "$tmp/out" "$expected"
    elif [ ! -f "$expected" ]; then
        fail "$input has no $expected: write it with --update, and check it"
    elif ! cmp -s "$expected" "$tmp/out"; then
        fail "$input: the events aren't $expected"
        diff -u "$expected" "$tmp/out" | sed 's/^/    /'
    fi
done

echo "corpus: $((checks - failures)) of $checks inputs give what they must"
[ $failures -eq 0 ]
