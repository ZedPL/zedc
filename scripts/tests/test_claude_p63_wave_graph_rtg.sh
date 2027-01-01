#!/usr/bin/env bash
# Red-Then-Green regression test: `wave_validate_graph` rejected every graph whose outer scope reads the
# output of a legal inner feedback loop.
#
# Usage: ZEDC=<compiler> [ZED_PURE_RT_ARCHIVE=<archive>] scripts/tests/test_claude_p63_wave_graph_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p63.XXXXXX")"
FAILS=0

# check <name> <expected: valid or invalid> <scopes> <edges as (from, to, op, inner delay, outer delay)>
check() {
  local name="$1" want="$2" o got
  cat > "$WORK/$name.zed" <<EOF
PortCaps = [];

main(m: MainArgs) -> int {
    m.stdout <- match wave_validate_graph($3, $4) { true -> "valid", false -> "false", #invalid -> "invalid" };
    0
}
EOF
  for o in 0 3; do
    if timeout 60 "$ZEDC" build "-O$o" "$WORK/$name.zed" -o "$WORK/$name.$o" > "$WORK/$name.$o.log" 2>&1; then
      got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.$o" 2>&1)" || got="exit $? $got"
    else
      got="build failure"
    fi
    if [ "$got" = "$want" ]; then
      echo "[PASS] $name -O$o: $got"
    else
      echo "[FAIL] $name -O$o: got '$got', want '$want'"
      FAILS=$((FAILS + 1))
    fi
  done
}

# Scope 1 holds a delayed loop between nodes 1 and 2; node 3 is back in scope 0.
check inner_loop_then_outer valid '[0, 1, 1, 0]' \
  '[(0, 1, 2, 0, 0), (1, 2, 0, 0, 0), (2, 1, 1, 1, 0), (2, 3, 3, 0, 0)]'
# The outer node lies between two inner loops.
check outer_between_loops valid '[1, 1, 0, 1, 1]' \
  '[(0, 1, 0, 0, 0), (1, 0, 1, 1, 0), (1, 2, 3, 0, 0), (2, 3, 2, 0, 0), (3, 4, 0, 0, 0), (4, 3, 1, 1, 0)]'
# Controls that must stay rejected.
check undelayed_inner_loop invalid '[0, 1, 1, 0]' \
  '[(0, 1, 2, 0, 0), (1, 2, 0, 0, 0), (2, 1, 1, 0, 0), (2, 3, 3, 0, 0)]'
check undelayed_outer_loop invalid '[0, 1, 1, 0]' \
  '[(0, 1, 2, 0, 0), (1, 2, 0, 0, 0), (2, 1, 1, 1, 0), (2, 3, 3, 0, 0), (3, 0, 0, 0, 0)]'
check undelayed_self_loop invalid '[0]' '[(0, 0, 0, 0, 0)]'
check wrong_scope_step invalid '[0, 1]' '[(0, 1, 0, 0, 0)]'

if [ "$FAILS" -ne 0 ]; then
  echo "$FAILS check(s) failed"
  exit 1
fi
echo "All checks passed"
