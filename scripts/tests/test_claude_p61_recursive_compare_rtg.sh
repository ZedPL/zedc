#!/usr/bin/env bash
# Red-Then-Green regression test: comparing values of a recursive type made the compiler recurse until it crashed.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p61_recursive_compare_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p61.XXXXXX")"
FAILS=0

# check <name> <expected stdout, or "reject"> <declarations> <value to print as [value].serializeText>
check() {
  local name="$1" want="$2" got
  printf 'PortCaps = [];\n\n%s\n\nmain(m: MainArgs) -> int {\n    n = m.args.len;\n    m.stdout <- [%s].serializeText;\n    0\n}\n' \
    "$3" "$4" > "$WORK/$name.zed"
  if timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" 2>&1)" || got="exit $? $got"
  elif command grep -aqE 'type mismatch in comparison' "$WORK/$name.log"; then
    got=reject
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

CHAIN='local type Chain = #end | #wrap(Chain);

local mk(k: int) -> Chain = if k <= 0 then #end else #wrap(mk(k - 1));'
OTHER='local type Other = #end | #wrap(Other) | #more;

local mk2(k: int) -> Other = if k <= 0 then #end else #wrap(mk2(k - 1));'
TEXT='local type Text = #end | #wrap(Utf8String);

local mk3(k: int) -> Text = if k <= 0 then #end else #wrap("${k}");'
INT='local type Num = #end | #wrap(int);

local mk4(k: int) -> Num = if k <= 0 then #end else #wrap(k);'

check same_type '[true,false]' "$CHAIN" 'mk(n + 2) == mk(3 * n), mk(n) == mk(n + 1)'
check two_recursive_types '[true]' "$CHAIN

$OTHER" 'mk(n) == mk2(n)'
check payload_mismatch reject "$TEXT

$INT" 'mk3(n) == mk4(n)'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
