#!/usr/bin/env bash
# Red-Then-Green regression test: `++` with an operand that is not text, bytes or a list is a compile error.
# Before the fix `n ++ "a"` with `n: int` compiled, and the program read the integer as a string pointer.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p51_concat_operand_types_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p51.XXXXXX")"
FAILS=0

# check <name> <expected stdout, or "reject"> <declarations> <Utf8String expression over n: int>
check() {
  local name="$1" want="$2" got
  printf 'PortCaps = [];\n%s\nmain(m: MainArgs) -> int {\n    n = m.args.len;\n    m.stdout <- %s;\n    0\n}\n' \
    "$3" "$4" > "$WORK/$name.zed"
  if timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" 2>&1)" || got="exit $? $got"
  elif command grep -aqE 'type mismatch in (array )?`\+\+` concatenation|requires string or array' "$WORK/$name.log"; then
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

check int_left reject '' 'n ++ "a"'
check int_right reject '' '"a" ++ n'
check float_left reject '' '(f64(n) * 1.5) ++ "a"'
check bool_left reject '' '(n > 0) ++ "a"'
check int_both reject '' 'n ++ n'
check int_param reject 'f(x: int) -> Utf8String = x ++ "a";' 'f(n)'
check u8_param reject 'f(x: u8) -> Utf8String = "a" ++ x;' 'f(u8(n))'
check set_left reject '' '{n} ++ "a"'
check union_text_or_int reject 'f(x: Utf8String | int) -> Utf8String = "a" ++ x;' 'f(n)'
check alias_int reject 'type Id = int; f(x: Id) -> Utf8String = "a" ++ x;' 'f(n)'

check text 'ab' '' '"a" ++ "b"'
check alias_text 'ab' 'type Name = Utf8String; f(x: Name) -> Utf8String = "a" ++ x;' 'f("b")'
check text_or_atom 'ab' 'f(x: Utf8String | #no) -> Utf8String = ("a" ++ x) else #no -> "none";' 'f("b")'
check text_or_atom_fails 'none' 'f(x: Utf8String | #no) -> Utf8String = ("a" ++ x) else #no -> "none";' 'f(#no)'
check list_element 'bc' 'f(xs: [Utf8String], i: int) -> Utf8String = (xs[i] ++ "c") else #outOfBounds -> "none";' \
  'f(["a", "b"], n)'
check lists '[1,2]' '' '([1] ++ [2]).serializeText'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
