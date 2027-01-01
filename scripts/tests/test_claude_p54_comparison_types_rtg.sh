#!/usr/bin/env bash
# Red-Then-Green regression test: a comparison of values whose types have nothing in common must be a build error.
# Before the fix `"a" == 1` compiled and crashed, because the integer was read as a string address, and
# `A(x: 1) == 1` was `true`.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p54_comparison_types_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p54.XXXXXX")"
FAILS=0

# check <name> <expected stdout, or "reject"> <statements of main> <values to print as [values].serializeText>
check() {
  local name="$1" want="$2" got
  {
    printf 'PortCaps = [];\n\nlocal struct A { x: int }\n\nlocal struct B { x: int, y: int }\n\n'
    printf 'main(m: MainArgs) -> int {\n    n = m.args.len;\n    s = "s${n}";\n'
    printf '    %s\n    m.stdout <- [%s].serializeText;\n    0\n}\n' "$3" "$4"
  } > "$WORK/$name.zed"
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

# These crashed.
check string_eq_int reject '' 's == n'
check int_less_string reject '' 'n < s'
check string_eq_bool reject '' 's == (n > 0)'
check string_eq_u8 reject '' 's == u8(n)'
check element_eq_string reject 'a = [n];' '(a[0]) == s'
check element_less_string reject 'a = [n];' '(a[0]) < s'
check element_eq_element reject 'a = [n]; b = [s];' '(a[0]) == (b[0])'
check atom_payloads reject 'a = if n > 4 then #x(n) else #y(s); b = if n > 4 then #x(s) else #y(n);' 'a == b'

# These were `true`.
check struct_eq_int reject '' 'A(x: n) == n'
check struct_eq_bool reject '' 'A(x: n) == (n > 0)'
check struct_eq_tuple reject '' 'B(x: n, y: 2) == (n, 2)'
check map_eq_set reject 'a = {n -> 1}; b = {n};' 'a == b'
check unit_eq_int reject 'u = ();' 'u == n'

check strings '[true,false,true]' '' 's == "s1", s != "s1", s < "t"'
check bytes '[true]' 'b = s.bytes;' 'b == s.bytes'
check numbers '[true,true,false]' '' 'n == 1, u8(n) == 1, f64(n) < 1.0'
check element_int '[true,false]' 'a = [n];' '(a[0]) == 1, (a[0]) == 2'
check element_strings '[true,#outOfBounds]' 'a = [s];' '(a[0]) == "s1", (a[1]) == "s1"'
check element_atom '[true]' 'a = [s]; r = a[n];' 'r == #outOfBounds'
check atom_same_payload '[true,false]' 'a = if n > 4 then #z else #x(s);' 'a == #x("s1"), a == #z'
check lists '[true,false]' 'a = [n, 2];' 'a == [1, 2], a == []'
check structs '[true,false]' 'a = A(x: n);' 'a == A(x: 1), a == A(x: 2)'
check maps_sets '[true,true]' 'a = {n -> s}; b = {n};' 'a == {1 -> "s1"}, b == {1}'
check units '[true]' 'u = ();' 'u == ()'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
