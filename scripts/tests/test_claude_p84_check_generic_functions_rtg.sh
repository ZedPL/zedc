#!/usr/bin/env bash
# Red-Then-Green regression test: `zedc check` accepts generic functions.
# A single capital letter in a signature is a type variable and needs no declaration. `zedc build` compiled such
# functions, but `zedc check` rejected every one of them with "E_RES_UNRESOLVED: unresolved type `T`".
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p84_check_generic_functions_rtg.sh
# Programs stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p84.XXXXXX")"
FAILS=0
export ZED_NO_CACHE=1

pass() { echo "[PASS] $1"; }
fail() { echo "[FAIL] $1"; FAILS=$((FAILS + 1)); }

# verdict <name> <ok, or text the error must contain> <declarations> [main body]: checks and builds one program.
# `check` and `build` must agree on the programs that are accepted.
verdict() {
  local name="$1" want="$2" rc=0 brc=0
  printf 'PortCaps = [];\n%s\nmain(m: MainArgs) -> int = %s;\n' "$3" "${4:-0}" > "$WORK/$name.zed"
  timeout 60 "$ZEDC" check "$WORK/$name.zed" > "$WORK/$name.log" 2>&1 || rc=$?
  if [ "$want" = ok ]; then
    timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.build.log" 2>&1 || brc=$?
    if [ "$rc" -eq 0 ] && [ "$brc" -eq 0 ]; then pass "$name: accepted"; return; fi
  elif [ "$rc" -ne 0 ] && command grep -aqF "$want" "$WORK/$name.log"; then
    pass "$name: rejected"; return
  fi
  fail "$name: check exit $rc, build exit $brc, want '$want'"
  command tail -n 3 "$WORK/$name.log"
}

verdict function ok 'id(x: T) -> T = x;' 'id(0)'
verdict two_letters ok 'snd(a: A, b: B) -> B = b;' 'snd("a", 0)'
verdict list ok 'size(xs: [T]) -> int = xs.len;' 'size([1, 2])'
verdict function_type ok 'ap(x: T, g: T -> U) -> U = g(x);' 'ap(1, (v: int) -> v - 1)'
verdict body ok 'size(xs: [T]) -> int { ys: [T] = xs; ys.len }' 'size([1, 2])'
verdict generic_struct ok 'struct Box(T) { v: T }
tag(b: Box(T)) -> int = 0;' 'tag(Box(v: 7))'

mkdir -p "$WORK/pkg"
printf 'PortCaps = [];\nid(x: T) -> T = x;\n' > "$WORK/pkg/lib.zed"
printf 'PortCaps = [];\nimport lib.{id};\nmain(m: MainArgs) -> int = id(0);\n' > "$WORK/pkg/main.zed"
rc=0
timeout 60 "$ZEDC" check "$WORK/pkg/main.zed" > "$WORK/pkg.log" 2>&1 || rc=$?
if [ "$rc" -eq 0 ]; then pass "imported: accepted"; else
  fail "imported: check exit $rc"
  command tail -n 3 "$WORK/pkg.log"
fi

# Negative controls: a letter is a type only where the signature names it, and longer names must be declared.
verdict no_signature 'unresolved type `Q`' '' '{ x: Q = 5; x }'
verdict other_letter 'unresolved type `Q`' 'f(x: T) -> int { y: Q = 5; y }'
verdict constant 'expected `Q`' 'x: Q = 5;'
verdict field 'unresolved type `Q`' 'struct P { a: Q }'
verdict long_name 'type `Confg`' 'f(x: Confg) -> int = 0;'
verdict long_in_list 'type `Confg`' 'f(x: T, y: [Confg]) -> T = x;'
verdict lower_case 'type `q`' 'f(x: q) -> int = 0;'

echo "----"
if [ "$FAILS" -ne 0 ]; then
  echo "FAILED: $FAILS checks (programs in $WORK)"
  exit 1
fi
echo "PASS"
