#!/usr/bin/env bash
# Red-Then-Green regression test: `zedc build` and `zedc emit-obj` reject file arguments they do not use.
# Before the fix `zedc build a.zed b.zed` built only `a.zed` and exited 0.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p66_build_extra_argument_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p66.XXXXXX")"
FAILS=0
for f in a b; do printf 'PortCaps = [];\nmain(m: MainArgs) -> int = 0;\n' > "$WORK/$f.zed"; done

# check <name> <expected exit code> <unexpected argument, or ""> <zedc arguments...>
check() {
  local name="$1" want="$2" extra="$3" rc=0
  shift 3
  (pushd "$WORK" > /dev/null && timeout 60 "$ZEDC" "$@") > "$WORK/$name.log" 2>&1 || rc=$?
  if [ "$rc" -ne "$want" ]; then
    echo "[FAIL] $name: exit $rc, want $want"
  elif [ -n "$extra" ] && ! command grep -aqF "unexpected extra argument '$extra'" "$WORK/$name.log"; then
    echo "[FAIL] $name: no message naming '$extra'"
  else
    echo "[PASS] $name: exit $rc"
    return
  fi
  command tail -n 3 "$WORK/$name.log"
  FAILS=$((FAILS + 1))
}

check build_two_inputs 2 b.zed build -O0 a.zed b.zed
check build_two_inputs_out 2 b.zed build -O0 a.zed -o t1.bin b.zed
check emit_obj_three 2 b.zed emit-obj a.zed t2.o b.zed

check build_one 0 '' build -O0 a.zed -o t5.bin
check emit_obj_one 0 '' emit-obj a.zed t6.o

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
