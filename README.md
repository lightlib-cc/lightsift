# lightsift

A general, safe parsing engine. You describe a format as data, in a small
language called LSS. A compiler checks the description and turns it into
tables. One small engine runs those tables for every format, and its memory
safety doesn't depend on the description being right.

Programs get typed values that have already been checked, and never touch
raw input. lightsift is written in C on
[lightc](https://github.com/lightlib-cc/lightc).

## Why

Parsers are where untrusted bytes meet a program, and that makes them one of
its main attack surfaces. HTTP request smuggling, Heartbleed and sender
spoofing in email all started in parsers.
Most programs parse by hand, so every parser has to get the same things
right on its own:

- proving its own bounds;
- checking its own lengths and overflows;
- deciding what to do when a message arrives in pieces;
- agreeing with every other parser of the same format.

lightsift puts all of that in one place. A format is described once, and
one engine parses every format. The work of being correct, fuzzed and
bounded is done once for the engine instead of once per parser.

lightsift knows no format. HTTP, TLS, tar, JSON and email are all just
descriptions to it.

## An example

Part of an HTTP/1.1 request head, from [formats/http1.lss](formats/http1.lss):

```
unit request_head limit 16384 = {
  method:  tchar{1,32};
  " ";
  target:  vchar{1,8192};         # no control bytes, so a log line of it can't be forged
  " HTTP/1.";
  minor:   dec{1,1};
  "\r\n";
  fields:  field_line{0,100};
  "\r\n";

  let te_count = count(fields where name ~= "transfer-encoding");
  let cl_count = count(fields where name ~= "content-length");
  check no_cl_with_te: te_count == 0 or cl_count == 0;   # request smuggling
  check one_cl:        cl_count <= 1;
  ...
};
```

A program receives values in C types that the compiler generates for the
format:

```c
ls_event event = ls_step(&state);
switch (event.kind) {
case LS_NEED_INPUT: {                      /* read straight into the engine's window */
    ls_space room = ls_input(&state);
    int32_t n = lio_read(stream, room.data, (uint32_t)room.length);
    if (n == 0) ls_finish_input(&state);
    else ls_commit(&state, (size_t)n);
    break;
}
case LS_VALUE:                             /* recognized whole, every check passed */
    head = event.value;                    /* const http1_request_head * */
    route(head->target);
    break;
case LS_DATA:                              /* the body, framed by the format's rules */
    ...
case LS_ERROR:                             /* final: what failed, and where */
    error = ls_last_error(&state);         /* the reason, the offset, the unit, rule and check */
    ls_error_describe(&format, &error, &log_line);   /* CHECK at offset 36, unit request_head, check one_host */
    ...
}
```

The program makes none of the framing decisions itself. So two programs built
on the same format can't disagree about where a message ends, which is how
smuggling attacks work.

## What the engine guarantees

These hold for every format the verifier accepts, and every input:

1. **Memory safety.** It reads and writes only the memory it was given.
2. **Bounded time.** A parse is linear in the input. No input can make it
   loop without making progress.
3. **Bounded memory.** The compiler states the most memory each format can
   need, and the engine never uses more than it was given.
4. **Splitting doesn't matter.** The same bytes give the same values and the
   same errors, however they arrive. TCP segmentation can't change what a
   request means.
5. **Exactness.** A unit is accepted only when it matches the description
   exactly. Lengths must be consumed to the last byte, counts must be within
   their bounds, every check must hold and arithmetic must not overflow.
6. **Recognition before use.** A value is delivered only after its whole unit
   has been recognized and checked.
7. **Precise errors.** An error is final and says what failed and at which
   byte offset, in which unit, rule and check: by name, or by number in a
   format compiled without its names.

## Principles

- **General.** The engine and the language know no format. Their constructs
  are the shapes formats are built from: length-prefixed binary,
  self-describing binary, fixed-size records, text lines, nested text and
  delimited parts. A construct that only one format needs doesn't go in.
- **Strict.** A format accepts exactly what it describes and refuses the
  rest, instead of repairing it. Where a specification lets the receiver
  choose, the formats here refuse, and mark the choice `STRICT`. Lenient
  parsers that disagree are where smuggling and spoofing come from.
- **No backtracking.** Every decision is made by the next byte, or by a
  value already parsed (LL(1) over bytes). The compiler proves that for
  every format, so time stays linear and no ambiguity is settled silently.
- **A small trusted part.** Only the verifier and the engine are trusted,
  with a budget of 4,000 lines of C between them.

The seven formats in [formats/](formats) each stand for one shape:

- HTTP/1.1, text lines with framed bodies;
- TLS 1.3, length-prefixed binary;
- MessagePack, self-describing binary;
- tar and pcap, fixed-size records;
- JSON, nested text;
- MIME email, parts framed by delimiters chosen at run time.

They're how the language is tested.

## Building

lightsift is written in C23 for Linux on x86_64 and aarch64. It's built on
[lightc](https://github.com/lightlib-cc/lightc), a freestanding C runtime with no
libc, which comes in as a git submodule. You need GCC and ninja.

```sh
git clone --recurse-submodules https://github.com/lightlib-cc/lightsift.git
cd lightsift
./configure debug        # or release, tiny, ubsan, hosted
ninja                    # lightc, lsc and its tests, and compile the header
ninja test               # lsc's unit tests, its cases and the format corpora
```

Then try lsc on a format:

```sh
build/lsc/lsc formats/http1.lss            # check it: silent when it's fine
build/lsc/lsc --types formats/http1.lss    # the C types of its values
build/lsc/lsc --tree formats/http1.lss     # the syntax tree
build/lsc/lsc --report formats/http1.lss   # the bounds of each unit and protocol
build/lsc/lsc --run formats/json.lss document in.json      # parse a file, print the events
build/lsc/lsc --counts formats/json.lss document in.json   # how it ended, and what it used
build/lsc/lsc --write --out build formats/http1.lss         # http1.lsf, http1.lsf.c and http1.h
build/lsc/lsc --write --strip-names formats/http1.lss       # the same, the names left out of the .lsf
```

The `hosted` mode builds with the C library under AddressSanitizer and
UndefinedBehaviorSanitizer, which needs clang, or GCC with libasan and
libubsan. `sh ci/headers.sh gcc clang` compiles the headers as C23 and
C17.

configure looks for lightc in `LIGHTC=/path` first, then the submodule, then
`../lightc/`. It needs lightc 0.2.1 or newer.

## License

MIT. See [LICENSE](LICENSE).
