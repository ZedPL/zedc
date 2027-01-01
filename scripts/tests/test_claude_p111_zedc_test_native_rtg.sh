#!/usr/bin/env bash
# Red-Then-Green regression test: `zedc test` runs tests as compiled code.
# It used a small interpreter that knew no structs, lists with lambdas, `match` on atoms, string interpolation,
# floats, or loops, so almost every valid test failed with "unsupported ... in pure evaluator". A leak, a crash, or
# a stack overflow could not be seen at all. A table attached to a function body that ends in `}` was a parse error.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p111_zedc_test_native_rtg.sh
# ZED_PURE_RT_ARCHIVE picks the runtime. Programs stay in a fresh directory under ${TMPDIR:-/tmp}; the script
# deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p111.XXXXXX")"
FAILS=0
export ZED_NO_CACHE=1 TMPDIR="$WORK"

# expect <label> <exit code> <text the output must contain> <zedc test arguments...>
expect() {
  local label="$1" want_rc="$2" want="$3" rc=0 out
  shift 3
  out="$(timeout 55 "$ZEDC" test "$@" 2>&1)" || rc=$?
  if [ "$rc" = "$want_rc" ] && [[ "$out" == *"$want"* ]]; then
    echo "ok: $label"
  else
    echo "FAIL: $label: exit $rc (want $want_rc), output: ${out:0:600}"
    FAILS=$((FAILS + 1))
  fi
}

cat > "$WORK/helper.zed" <<'PROG'
PortCaps = [];

/// Doubles [x].
twice(x: int) -> int = 2 * x;
PROG

# The file name is not a valid module name on purpose.
cat > "$WORK/01-good.zed" <<'PROG'
PortCaps = [];

import helper.{twice};

struct P { x: int, y: int }

mk(a: int) -> P = P(x: a, y: a + 1);

div2(a: int, b: int) -> int | #divideByZero = if b == 0 { #divideByZero } else { a div b };

abs1(x: int) -> int = if x < 0 { -x } else { x } test {
    -5 -> 5,
    4 -> 4,
}

/// Found by its name.
test_by_name() -> bool = twice(4) == 8;

test "struct" { mk(3).y == 4 }
test "import" { twice(21) == 42 }
test "lambda" { [1, 2, 3].map(x -> x * x).sum == 14 }
test "atom" { match div2(1, 0) { #divideByZero -> true, _ -> false } }
test "interpolation" { n = 3; "n=${n}" == "n=3" }
test "float" { 0.5 + 0.25 == 0.75 }
test "big" { 2 ^ 100 == 1267650600228229401496703205376 }
test "loop" { (loop i { initial .s = 0; while i < 4; .s' = .s + i; }.s) == 6 }

main() -> int = 7;
PROG

cat > "$WORK/bad.zed" <<'PROG'
PortCaps = [];

/// Recursion that is not a tail call.
deep(n: int) -> int = if n == 0 then 0 else 1 + deep(n - 1);

abs1(x: int) -> int = if x < 0 { -x } else { x } test {
    -5 -> 5,
    0 -> 1,
}

test "right" { abs1(-2) == 2 }
test "wrong" { abs1(2) == 3 }
test "overflow" { deep(300000000) == 1 }
PROG

printf 'PortCaps = [];\n\ntest "two words" { nope(1) == 1 }\n' > "$WORK/unresolved.zed"
printf 'PortCaps = [];\n\ntest "number" { 1 + 1 }\n' > "$WORK/notbool.zed"
printf 'PortCaps = [];\n\nf() -> int = 1;\n' > "$WORK/none.zed"

expect "valid tests pass" 0 "ok: 11/11 tests passed" "$WORK/01-good.zed"
expect "valid tests pass as JSON" 0 '"passed":11,"failed":0' --json "$WORK/01-good.zed"
expect "a false test and a wrong table row are counted" 1 '"passed":2,"failed":3' --json "$WORK/bad.zed"
expect "a false test is named" 1 "wrong" "$WORK/bad.zed"
expect "a stack overflow fails only its test" 1 "stack overflow" "$WORK/bad.zed"
expect "a compile error names the test" 1 'test "two words"' "$WORK/unresolved.zed"
expect "a test must be a bool" 1 "error" "$WORK/notbool.zed"
expect "--compile-only does not run the tests" 0 "" --compile-only "$WORK/bad.zed"
expect "--compile-only reports compile errors" 1 "nope" --compile-only "$WORK/unresolved.zed"
expect "a file without tests is an error" 1 "no tests found" "$WORK/none.zed"

left="$(find "$WORK" -name 'zedc_host_test_*' | wc -l)"
if [ "$left" = 0 ]; then echo "ok: no temporary files left"; else
  echo "FAIL: $left temporary files left"
  FAILS=$((FAILS + 1))
fi

if [ "$FAILS" -ne 0 ]; then
  echo "p111: $FAILS check(s) failed (programs in $WORK)"
  exit 1
fi
echo "p111: all checks passed"
