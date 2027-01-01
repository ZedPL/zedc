#!/usr/bin/env bash
# Red-Then-Green regression test: fields of grammar structs inside other values.
# The compiler gave every field of a grammar struct an unknown type. A list, tuple, map, or struct that holds such a
# struct printed the raw word of an `f64` or a large integer, text without quotes, and compared `0.0` and `-0.0`
# as different. Reading the field in a lambda was rejected.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p105_grammar_field_types_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs stay in a
# fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p105.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

cat > "$WORK/shapes.zed" <<'PROG'
//! Test module.

PortCaps = [];

type W = Utf8String matching grammar { alpha+ };
type N = u16 with endian(#big);

struct F grammar { "f" r: f64 b: int }
struct G grammar { "g" x: W n: int }
struct H grammar { a: u8 n: N }

/// A struct without a grammar around one with a grammar.
struct Box { f: F, tag: Utf8String }

/// Parses an [F]; a failure gives the error position.
parse(s: Utf8String) -> F = F.parseText(s) else #syntaxError(pos:) -> F(r: -1.0, b: pos);
PROG

# program <name> <statements>: a program that prints one line
program() {
  cat > "$WORK/$1.zed" <<PROG
PortCaps = [#io];

import shapes.{F, G, H, Box, parse};

@noinline
same(a: F, b: F) -> bool = a == b;

main(m: MainArgs) -> int {
    n = m.args.len;
    a = parse("f 1.5 7");
    b = F(r: 2.25, b: 1180591620717411303424 * n);
    m.stdout <- $2 ++ "\n";
    0
}
PROG
}

program list '[a, b].serializeText'
program tuple '(a, n).serializeText'
program struct 'Box(f: b, tag: "t").serializeText'
program map '{"k" -> a}.serializeText'
program text '[G(x: "ab", n:), G(x: "cd", n: 3)].serializeText'
program binary '[H(a: n, n: 513)].serializeText'
program equal '[same(a, parse("f 1.50 7")), same(a, b), same(F(r: 0.0, b: n), F(r: -0.0, b: n))].serializeText'
program lambda '[a, b].map((f: F) -> f.r).sum.serializeText'
program update '[a with { r = 9.5 }].serializeText'
program pattern '(match b { F(r:, b:) -> (r, b) }).serializeText'

# expect <name> <output>
expect() {
  local opt got status
  for opt in $LEVELS; do
    if ! timeout 60 "$ZEDC" build "-O$opt" "$WORK/$1.zed" -o "$WORK/$1.bin" > "$WORK/$1.log" 2>&1; then
      got="does not build: $(command head -n 1 "$WORK/$1.log")"
    else
      status=0
      got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$1.bin" 2>&1)" || status=$?
      if [ "$status" -ne 0 ]; then got="$got (exit $status)"; fi
    fi
    if [ "$got" = "$2" ]; then echo "[PASS] $1 -O$opt"; continue; fi
    echo "[FAIL] $1 -O$opt: got '$got', want '$2'"
    FAILS=$((FAILS + 1))
  done
}

expect list '[{1.5,7},{2.25,1180591620717411303424}]'
expect tuple '{{1.5,7},1}'
expect struct '{{2.25,1180591620717411303424},"t"}'
expect map '{"k":{1.5,7}}'
expect text '[{"ab",1},{"cd",3}]'
expect binary '[{1,513}]'
expect equal '[true,false,true]'
expect lambda '3.75'
expect update '[{9.5,7}]'
expect pattern '{2.25,1180591620717411303424}'

echo "----"
if [ "$FAILS" -ne 0 ]; then
  echo "FAILED: $FAILS checks (programs in $WORK)"
  exit 1
fi
echo "PASS"
