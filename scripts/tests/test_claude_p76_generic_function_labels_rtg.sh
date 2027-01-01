#!/usr/bin/env bash
# Red-Then-Green regression test: secret labels pass through generic functions, and only secret labels do.
# A generic function whose result was not exactly its type parameter (`-> [T] | #none`, `-> Map(int, T)`) was
# rejected with E_TAINT_RETURN_VIOLATION although no label was involved. Calls written in method style
# (`s.id()`), infix calls, and calls that pass the value through a function argument lost the label instead.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p76_generic_function_labels_rtg.sh
# Programs stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p76.XXXXXX")"
FAILS=0
export ZED_NO_CACHE=1

pass() { echo "[PASS] $1"; }
fail() { echo "[FAIL] $1"; FAILS=$((FAILS + 1)); }

# run <name> <exit status> <declarations> <main body>: the program builds and exits with the status.
run() {
  local name="$1" rc=0
  printf 'PortCaps = [];\n%s\nmain(m: MainArgs) -> int = %s;\n' "$3" "$4" > "$WORK/$name.zed"
  if timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    timeout 20 "$WORK/$name.bin" > "$WORK/$name.out" 2>&1 || rc=$?
    if [ "$rc" -eq "$2" ]; then pass "$name: runs"; else fail "$name: exit $rc, want $2"; fi
  else
    fail "$name: did not build"
    command tail -n 2 "$WORK/$name.log"
  fi
}

# leak <name> <declarations>: the program passes a secret to a public place and must be rejected for it.
leak() {
  local name="$1" rc=0
  printf 'PortCaps = [];\n%s\nmain(m: MainArgs) -> int = 0;\n' "$2" > "$WORK/$name.zed"
  timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1 || rc=$?
  if [ "$rc" -ne 0 ] && command grep -aq 'E_TAINT' "$WORK/$name.log"; then pass "$name: rejected"; else
    fail "$name: exit $rc without a label error"
    command tail -n 2 "$WORK/$name.log"
  fi
}

ID='id(x: T) -> T = x;'
OPT='opt(x: T, k: bool) -> T | #none = if k then x else #none;'
TAB='tab(x: T) -> Map(int, T) = {1 -> x};'
AP='ap(x: T, g: T -> U) -> U = g(x);'
SND='snd(x: int, y: T) -> T = y;'
TWO='two(x: T, y: T) -> bool = [x, y].len == 2;'
S='int with taint(#secret)'

run result_union 7 "$OPT" 'opt(7, true) else #none -> 0'
run result_map 7 "$TAB" 'tab(7).get(1) else #notFound -> 0'
run result_bool 1 "$TWO" 'if two(7, 8) then 1 else 0'
run method_style 7 "$ID" '7.id()'
run lambda 8 "$AP" 'ap(7, (v: int) -> v + 1)'
run infix 7 "$SND" '1 ~snd~ 7'
run secret_kept 0 "$ID
f(s: $S) -> $S = s.id();" '0'
run declassified 0 "$TWO
@declassify
f(s: $S) -> bool = two(s, 1);" '0'

leak union "$OPT
f(s: $S) -> int = opt(s, true) else #none -> 0;"
leak map "$TAB
f(s: $S) -> int = tab(s).get(1) else #notFound -> 0;"
leak bool "$TWO
f(s: $S) -> bool = two(s, 1);"
leak named "$TWO
f(s: $S) -> bool = two(y: s, x: 1);"
leak method_plain "$ID
f(s: $S) -> int = s.id();"
leak method_bound "$ID
f(s: $S) -> int { y = s.id(); y }"
leak lambda_result "$AP
f(s: $S) -> int = ap(s, (v: int) -> v + 1);"
leak infix_result "$SND
f(s: $S) -> int = 1 ~snd~ s;"
leak infix_bool "$TWO
f(s: $S) -> bool = 1 ~two~ s;"

# Negative controls: these were rejected before as well.
leak plain "f(s: $S) -> int = s;"
leak call "$ID
f(s: $S) -> int = id(s);"
leak clean "c(x: T) -> T with taint(#clean) = x;"

mkdir -p "$WORK/pkg"
printf 'PortCaps = [];\n%s\n%s\n' "$ID" "$AP" > "$WORK/pkg/lib.zed"
printf 'PortCaps = [];\nimport lib.{id, ap};\n%s\nmain(m: MainArgs) -> int = 0;\n' \
  "f(s: $S) -> $S = s.id();" > "$WORK/pkg/good.zed"
for how in 's.id()' 'ap(s, (v: int) -> v + 1)'; do
  printf 'PortCaps = [];\nimport lib.{id, ap};\n%s\nmain(m: MainArgs) -> int = 0;\n' \
    "f(s: $S) -> int = $how;" > "$WORK/pkg/bad.zed"
  rc=0
  timeout 60 "$ZEDC" build -O0 "$WORK/pkg/bad.zed" -o "$WORK/pkg/bad.bin" > "$WORK/pkg.log" 2>&1 || rc=$?
  if [ "$rc" -ne 0 ] && command grep -aq 'E_TAINT' "$WORK/pkg.log"; then pass "imported $how: rejected"; else
    fail "imported $how: exit $rc without a label error"
    command tail -n 2 "$WORK/pkg.log"
  fi
done
if timeout 60 "$ZEDC" build -O0 "$WORK/pkg/good.zed" -o "$WORK/pkg/good.bin" > "$WORK/pkg.log" 2>&1; then
  pass "imported secret_kept: accepted"
else
  fail "imported secret_kept: did not build"
  command tail -n 2 "$WORK/pkg.log"
fi

echo "----"
if [ "$FAILS" -ne 0 ]; then
  echo "FAILED: $FAILS checks (programs in $WORK)"
  exit 1
fi
echo "PASS"
