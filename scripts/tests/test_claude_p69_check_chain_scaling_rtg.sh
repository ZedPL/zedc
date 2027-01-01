#!/usr/bin/env bash
# Red-Then-Green regression test: `zedc check` time grows in proportion to the length of an operator chain
# (`a + b + c ...`, `a ++ b ++ c ...`) and of an `else if` chain.
# Before the fix the unit check inferred the whole left side again at every operator, and the branch shape
# check walked the rest of an `else if` chain from every link, so 8 times the length cost up to 50 times more.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p69_check_chain_scaling_rtg.sh
# Needs `perf` with user-mode instruction counts. Programs stay in a fresh directory under ${TMPDIR:-/tmp};
# the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p69.XXXXXX")"
FAILS=0
export ZED_NO_CACHE=1

pass() { echo "[PASS] $1"; }
fail() { echo "[FAIL] $1"; FAILS=$((FAILS + 1)); }

# gen <kind> <terms>: prints a program with one chain of that length.
gen() {
  python3 - "$1" "$2" <<'PY'
import sys
kind, n = sys.argv[1], int(sys.argv[2])
head = "PortCaps = [];\n"
if kind == "add":
    print(head + "f(x: f64) -> f64 = x" + "".join(f"\n    + {i}.5" for i in range(n)) + ";")
elif kind == "concat":
    print(head + 'f(x: Utf8String) -> Utf8String = x' + "".join(f'\n    ++ "a{i}"' for i in range(n)) + ";")
elif kind == "and":
    print(head + "f(x: int) -> bool = x != 0" + "".join(f"\n    && x != {i}" for i in range(1, n)) + ";")
else:
    print(head + "f(x: int) -> int = if x == 0 then 0"
          + "".join(f"\n    else if x == {i} then {i * 7 % 1000}" for i in range(1, n)) + "\n    else 5;")
print("main(m: MainArgs) -> int = 0;")
PY
}

# instructions <file>: prints the user-mode instructions of `zedc check <file>`.
instructions() {
  timeout 60 perf stat -x, -e instructions:u -o "$1.perf" "$ZEDC" check "$1" > "$1.log" 2>&1 \
    || { command tail -n 3 "$1.log" >&2; return 1; }
  awk -F, '/instructions/ { print $1 }' "$1.perf"
}

# scaling <kind> <limit>: 8 times the length may cost at most <limit> times the instructions above an empty
# program. 8 is proportional; the limits are higher because other check passes still copy their work list.
scaling() {
  local kind="$1" limit="$2" small large ratio
  gen "$kind" 250 > "$WORK/$kind.250.zed"
  gen "$kind" 2000 > "$WORK/$kind.2000.zed"
  small="$(instructions "$WORK/$kind.250.zed")" && large="$(instructions "$WORK/$kind.2000.zed")" \
    || { fail "$kind: check failed"; return; }
  ratio="$(awk -v s="$small" -v l="$large" -v b="$BASE" 'BEGIN { printf "%.1f", (l - b) / (s - b) }')"
  if awk -v r="$ratio" -v m="$limit" 'BEGIN { exit !(r > 1 && r <= m) }'; then
    pass "$kind: 8x length costs ${ratio}x"
  else
    fail "$kind: 8x length costs ${ratio}x, want at most ${limit}x"
  fi
}

# verdict <name> <ok, or text the error must contain> <declarations>
verdict() {
  local name="$1" want="$2" rc=0
  printf 'PortCaps = [];\n%s\nmain(m: MainArgs) -> int = 0;\n' "$3" > "$WORK/$name.zed"
  timeout 60 "$ZEDC" check "$WORK/$name.zed" > "$WORK/$name.log" 2>&1 || rc=$?
  if [ "$want" = ok ] && [ "$rc" -eq 0 ]; then
    pass "$name: accepted"
  elif [ "$want" != ok ] && [ "$rc" -ne 0 ] && command grep -aqF "$want" "$WORK/$name.log"; then
    pass "$name: rejected"
  else
    fail "$name: exit $rc, want '$want'"
    command tail -n 3 "$WORK/$name.log"
  fi
}

printf 'PortCaps = [];\nmain(m: MainArgs) -> int = 0;\n' > "$WORK/empty.zed"
BASE="$(instructions "$WORK/empty.zed")"
scaling add 9.5
scaling concat 9.5
scaling elseif 9.5
scaling and 9.5

# The checks still look at every operator and every link, whatever its position in the chain.
M='a: f64 with units("m"), b: f64 with units("m"), s: f64 with units("s")'
verdict units_same ok "f($M) -> f64 with units(\"m\") = a + b + a - b + a;"
verdict units_first E_UNIT_MISMATCH "f($M) -> f64 with units(\"m\") = s + a + b + a;"
verdict units_middle E_UNIT_MISMATCH "f($M) -> f64 with units(\"m\") = a + b + s + a + b;"
verdict units_last E_UNIT_MISMATCH "f($M) -> f64 with units(\"m\") = a + b + a + s;"
verdict units_nested E_UNIT_MISMATCH "f($M) -> f64 with units(\"m\") = a + (b + s) + a;"
verdict units_compare E_UNIT_COMPARISON_REJECTED "f($M) -> bool = a + b < s;"
verdict units_compare_same ok "f($M) -> bool = a + b < a;"
link() { echo "if x == $1 { .a = $1; }"; }
for bad in 1 2 3 4; do
  chain=""
  for i in 1 2 3 4; do
    if [ "$i" -eq "$bad" ]; then arm="if x == $i { $i }"; else arm="$(link "$i")"; fi
    chain="$chain $arm else"
  done
  verdict "branch_shape_$bad" E_BRANCH_SHAPE_MISMATCH "f(x: int) -> int { r = $chain { .a = 9; }; 0 }"
done
verdict branch_shape_same ok \
  "f(x: int) -> int { r = $(link 1) else $(link 2) else $(link 3) else { .a = 9; }; r.a }"

echo "----"
if [ "$FAILS" -ne 0 ]; then
  echo "FAILED: $FAILS checks (programs in $WORK)"
  exit 1
fi
echo "PASS"
