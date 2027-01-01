#!/usr/bin/env bash
# Red-Then-Green regression test: errors of the core static checks name the function they were found in.
# They named neither the module nor the function, which left a large program with nothing to search for.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p118_static_error_location_rtg.sh
# ZED_PURE_RT_ARCHIVE picks the runtime. Programs stay in a fresh directory under ${TMPDIR:-/tmp}; the script
# deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p118.XXXXXX")"
FAILS=0
export ZED_NO_CACHE=1

cat > "$WORK/helper.zed" <<'PROG'
PortCaps = [];

fine(x: int) -> int = x + 1;

mixed(c: bool) -> int {
    r = if c { .a = 1; .b = 2; } else { 5 };
    0
}
PROG
cat > "$WORK/main.zed" <<'PROG'
PortCaps = [];

import helper.{fine, mixed};

main() -> int = fine(1) + mixed(true);
PROG

for cmd in build check; do
  rc=0
  if [ "$cmd" = build ]; then set -- build "$WORK/main.zed" -o "$WORK/x"; else set -- check "$WORK/main.zed"; fi
  timeout 55 "$ZEDC" "$@" > "$WORK/$cmd.log" 2>&1 || rc=$?
  msg="$(grep -a -m1 E_BRANCH_SHAPE_MISMATCH "$WORK/$cmd.log" || true)"
  if [ "$rc" != 0 ] && [[ "$msg" == *'(in `helper::mixed`)'* ]]; then echo "PASS $cmd"; else
    echo "FAIL $cmd: exit $rc, message: $msg"; FAILS=$((FAILS + 1))
  fi
done

if [ "$FAILS" != 0 ]; then echo "$FAILS check(s) failed"; exit 1; fi
echo "all checks passed"
