#!/usr/bin/env bash
# Red-Then-Green regression test: `sat_mul` with a negative operand went past the limit it should stop at.
# Before the fix `sat_mul(3, -3074457345618258603)` gave -9223372036854775809, one below the smallest `i64`.
#
# Usage: ZEDC=<compiler> ZED_PURE_RT_ARCHIVE=<runtime archive of this tree> \
#   scripts/tests/test_claude_p59_sat_mul_range_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p59.XXXXXX")"
FAILS=0

# check <name> <expected stdout> <value to print as [value].serializeText>
check() {
  local name="$1" want="$2" got
  printf 'PortCaps = [];\n\npw(b: int, e: int) -> int = loop i { initial .p = 1; while i < e; .p'\'' = .p * b; }.p;\n\nmain(m: MainArgs) -> int {\n    n = m.args.len;\n    m.stdout <- [%s].serializeText;\n    0\n}\n' \
    "$3" > "$WORK/$name.zed"
  if timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" 2>&1)" || got="exit $? $got"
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

check neg_neg '[9223372036854775807]' 'sat_mul(-3, n * -3074457345618258603)'
check pos_neg '[-9223372036854775808]' 'sat_mul(3, n * -3074457345618258603)'
check neg_pos '[-9223372036854775808]' 'sat_mul(n * -3074457345618258603, 3)'
check pos_neg_fits '[-9223372036854775806]' 'sat_mul(3, n * -3074457345618258602)'
check neg_neg_fits '[9223372036854775806]' 'sat_mul(-3, n * -3074457345618258602)'
check min_by_minus_one '[9223372036854775807]' 'sat_mul(-9223372036854775807 - n, 0 - n)'
check minus_one_by_min '[9223372036854775807]' 'sat_mul(0 - n, -9223372036854775807 - n)'
check min_by_one '[-9223372036854775808]' 'sat_mul(-9223372036854775807 - n, n)'
check max_by_two '[9223372036854775807]' 'sat_mul(9223372036854775807, n * 2)'
check big_by_one '[9223372036854775807]' 'sat_mul(pw(2, n * 70), n)'
check minus_big_by_one '[-9223372036854775808]' 'sat_mul(0 - pw(2, n * 70), n)'
check big_by_zero '[0]' 'sat_mul(pw(2, n * 70), n - 1)'
check small '[42]' 'sat_mul(6, n * 7)'
check small_neg '[-42]' 'sat_mul(6, n * -7)'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
