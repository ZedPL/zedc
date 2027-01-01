#!/usr/bin/env bash
# Red-Then-Green regression test: `iroot` and `ilog` on integers of more than 64 bits. Before the fix their loops
# stopped after 63 or 64 steps: `ilog(2, 2^65)` gave 64 and `iroot(2, 2^65)` gave 4294967295.
#
# Usage: ZEDC=<compiler> ZED_PURE_RT_ARCHIVE=<runtime archive of this tree> \
#   scripts/tests/test_claude_p58_big_iroot_ilog_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p58.XXXXXX")"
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

check iroot_square '[6074000999]' 'iroot(2, pw(2, n * 65))'
check iroot_square_big '[1000000000000000000000000000000]' 'iroot(2, pw(10, n * 60))'
check iroot_cube '[100000000000000000000]' 'iroot(3, pw(10, n * 60))'
check iroot_cube_below '[99999999999999999999]' 'iroot(3, pw(10, n * 60) - 1)'
check iroot_k64 '[2]' 'iroot(64, pw(2, n * 64))'
check iroot_k64_below '[1]' 'iroot(64, pw(2, n * 64) - 1)'
check iroot_k70 '[4]' 'iroot(70, pw(2, n * 140))'
check ilog_base2 '[65]' 'ilog(2, pw(2, n * 65))'
check ilog_base2_below '[299]' 'ilog(2, pw(2, n * 300) - 1)'
check ilog_base3 '[100]' 'ilog(3, pw(3, n * 100))'
check ilog_big_base '[3]' 'ilog(pw(10, n * 20), pw(10, n * 60))'

check iroot_small '[3]' 'iroot(3, n * 27)'
check iroot_small_below '[2]' 'iroot(3, n * 26)'
check iroot_max_word '[3037000499]' 'iroot(2, n * 9223372036854775807)'
check iroot_k62 '[2]' 'iroot(62, pw(2, n * 62))'
check iroot_k_large '[1]' 'iroot(1000, n * 5)'
check iroot_one '[7]' 'iroot(1, n * 7)'
check ilog_small '[3]' 'ilog(10, n * 9999)'
check ilog_max_word '[62]' 'ilog(2, n * 9223372036854775807)'
check ilog_zero '[0]' 'ilog(10, n)'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
