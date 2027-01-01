#!/usr/bin/env bash
# Red-Then-Green regression test: the nested range checker treated `Bytes` as `[int[0..=255]]` and rejected every
# `Bytes` value whose element range it could not work out, such as `"text".bytes`.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p62_bytes_range_check_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p62.XXXXXX")"
FAILS=0

# check <name> <expected stdout, or "reject"> <declarations> <statements of main> <int to print>
check() {
  local name="$1" want="$2" got
  printf 'PortCaps = [];\n\nh(c: Bytes) -> int = c.len;\n%s\n\nmain(m: MainArgs) -> int {\n    s = "é,${m.args.len}";\n    %s\n    m.stdout <- "${%s}";\n    0\n}\n' \
    "$3" "$4" "$5" > "$WORK/$name.zed"
  if timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" 2>&1)" || got="exit $? $got"
  elif command grep -aq 'E_TYPE_MISMATCH' "$WORK/$name.log"; then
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

check argument 4 '' '' 'h(s.bytes)'
check trimmed 4 '' '' 'h(s.trim().bytes)'
check joined 5 '' '' 'h(s.bytes ++ "x".bytes)'
check return_declared 4 'g(s: Utf8String) -> Bytes = s.bytes;' '' 'h(g(s))'
check return_inferred 4 'g(s: Utf8String) = s.bytes;' '' 'h(g(s))'
check struct_field 4 'struct R { b: Bytes }' 'r = R(b: s.bytes);' 'h(r.b)'
check binding 4 '' 'd: Bytes = s.bytes;' 'd.len'
check lambda 4 '' 'f = (c: Bytes) -> c.len;' 'f(s.bytes)'

# The elements of a `Bytes` value are still known to be 0..=255, and no more than that.
K='k(x: int[0..=255]) -> int = x;'
L='k(x: int[0..=200]) -> int = x;'
check element_fits 195 "$K q(b: Bytes) -> int = k(b[0] else #outOfBounds -> 0);" '' 'q(s.bytes())'
check loop_fits 4 "$K q(b: Bytes) -> int = (for x in b { k(x) }).len;" '' 'q(s.bytes())'
check element_too_big reject "$L q(b: Bytes) -> int = k(b[0] else #outOfBounds -> 0);" '' 'q(s.bytes())'
check loop_too_big reject "$L q(b: Bytes) -> int = (for x in b { k(x) }).len;" '' 'q(s.bytes())'
check int_list reject '' '' 'h([1, 300])'

# A program's own type named `Bytes` still means what the program says.
printf 'PortCaps = [];\n\nlocal type Bytes = [int[0..=255]];\n\nk(xs: [int[0..=255]]) -> int = xs.len;\n\nh(c: Bytes) -> int = k(c);\n\nmain(m: MainArgs) -> int = h([7]) - 1;\n' \
  > "$WORK/own_alias.zed"
if timeout 60 "$ZEDC" build -O0 "$WORK/own_alias.zed" -o "$WORK/own_alias.bin" > "$WORK/own_alias.log" 2>&1 \
  && timeout 20 "$WORK/own_alias.bin"; then
  echo "[PASS] own_alias"
else
  echo "[FAIL] own_alias"
  command tail -n 3 "$WORK/own_alias.log"
  FAILS=$((FAILS + 1))
fi

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
