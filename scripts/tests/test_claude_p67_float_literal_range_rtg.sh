#!/usr/bin/env bash
# Red-Then-Green regression test: a float literal that rounds to infinity, or to zero although it is not zero,
# is a compile error (spec 04/02-domains-and-solvers.md, decimal literals).
# Before the fix `1.0e999` compiled to infinity and `1.0e-999` to zero.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p67_float_literal_range_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p67.XXXXXX")"
FAILS=0

# check <name> <expected stdout, or "large"/"small"> <declarations> <bool expression over x: f64 = 1.0>
check() {
  local name="$1" want="$2" got
  printf 'PortCaps = [];\n%s\nmain(m: MainArgs) -> int {\n    x = f64(m.args.len);\n' "$3" > "$WORK/$name.zed"
  printf '    m.stdout <- if %s then "yes" else "no";\n    0\n}\n' "$4" >> "$WORK/$name.zed"
  if timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    got="$(timeout 20 "$WORK/$name.bin" 2>&1)" || got="exit $? $got"
  elif command grep -aqE 'float literal `[^`]*` is too large for' "$WORK/$name.log"; then
    got=large
  elif command grep -aqE 'float literal `[^`]*` is too small for' "$WORK/$name.log"; then
    got=small
  else
    got="other build failure"
  fi
  if [ "$got" = "$want" ]; then
    echo "[PASS] $name: $got"
  else
    echo "[FAIL] $name: got '$got', want '$want'"
    command tail -n 3 "$WORK/$name.log"
    FAILS=$((FAILS + 1))
  fi
}

check huge large '' 'x < 1.0e999'
check huge_upper_e large '' 'x < 1.0E+999'
check just_over_max large '' 'x < 1.7976931348623159e308'
check huge_negative large '' 'x > -1.0e309'
check huge_constant large 'local LIMIT = 1.0e400;' 'x < LIMIT'
check huge_default_argument large 'f(a: f64, b: f64 = 1.0e400) -> bool = a < b;' 'f(x)'
check huge_pattern large 'f(a: f64) -> bool = match a { 1.0e400 -> true, _ -> false };' 'f(x)'
check huge_f32 large '' 'x < f64(1.0e39f32)'
check huge_f16 large '' 'x < f64(70000.0f16)'
check tiny small '' 'x > 1.0e-999'
check tiny_below_half_min small '' 'x > 2.0e-324'
check tiny_f32 small '' 'x > f64(1.0e-60f32)'

check max_f64 yes '' 'x < 1.7976931348623157e308'
check min_subnormal yes '' 'x * 5.0e-324 > 0.0'
check zero_with_exponent yes '' 'x > 0.0e-999'
check zero_large_exponent yes '' 'x > 0e999'
check max_f32 yes '' 'x < f64(3.4028234e38f32)'
check max_f16 yes '' 'x < f64(65504.0f16)'
check inexact yes '' 'x > 0.1'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
