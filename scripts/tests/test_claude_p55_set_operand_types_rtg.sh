#!/usr/bin/env bash
# Red-Then-Green regression test: `union`, `intersect` and `diff` accepted a set of another element type. Before the
# fix `{"a"}.union({1})` read an integer as a string pointer and crashed.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p55_set_operand_types_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p55.XXXXXX")"
FAILS=0

# check <name> <expected stdout, or "reject"> <statements of main> <value to print as [value].serializeText>
check() {
  local name="$1" want="$2" got
  printf 'PortCaps = [];\n\nbig(n: int) -> u128 = u128(n * 36893488147419103232 + 3);\n\nbig64(n: int) -> u64 = u64(18446744073709551610 + n);\n\nmain(m: MainArgs) -> int {\n    n = m.args.len;\n    s = "a${n}";\n    %s\n    m.stdout <- [%s].serializeText;\n    0\n}\n' \
    "$3" "$4" > "$WORK/$name.zed"
  if timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" 2>&1)" || got="exit $? $got"
  elif command grep -aqE 'type mismatch in call to' "$WORK/$name.log"; then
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

check union_int_text reject 'a = {n}; b = {s}; x = a.union(b);' 'x.len'
check union_text_int reject 'a = {n}; b = {s}; x = b.union(a);' 'x.len'
check intersect_int_text reject 'a = {n}; b = {s}; x = a.intersect(b);' 'x.len'
check intersect_text_int reject 'a = {n}; b = {s}; x = b.intersect(a);' 'x.len'
check diff_int_text reject 'a = {n}; b = {s}; x = a.diff(b);' 'x.len'
check diff_text_int reject 'a = {n}; b = {s}; x = b.diff(a);' 'x.len'
check union_list reject 'a = {n}; x = a.union([n, 2]);' 'x.len'

check union_int '[3]' 'a = {n, 2}; b = {2, n + 4}; x = a.union(b);' 'x.len'
check intersect_int '[1,true]' 'a = {n, 2}; b = {2, n + 4}; x = a.intersect(b);' 'x.len, 2 in x'
check diff_int '[1,true]' 'a = {n, 2}; b = {2, n + 4}; x = a.diff(b);' 'x.len, n in x'
check union_text '[2]' 'a = {s}; b = {"b", "a1"}; x = a.union(b);' 'x.len'
check intersect_text '[1,true]' 'a = {s}; b = {"b", "a1"}; x = a.intersect(b);' 'x.len, "a1" in x'
check diff_text '[1,true]' 'a = {"b", "a1"}; b = {s}; x = a.diff(b);' 'x.len, "b" in x'
check union_empty '[1]' 'a = {n}; b: Set(int) = {}; x = a.union(b);' 'x.len'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
