#!/usr/bin/env bash
# Red-Then-Green regression test: `split` on `Bytes` returned a list of `Utf8String`.
# Before the fix a piece could be a `Utf8String` that is not valid UTF-8.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p60_bytes_split_type_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p60.XXXXXX")"
FAILS=0

# check <name> <expected stdout, or "reject"> <statements of main> <value to print as [value].serializeText>
check() {
  local name="$1" want="$2" got
  printf 'PortCaps = [];\n\nmain(m: MainArgs) -> int {\n    n = m.args.len;\n    s = "a${n}";\n    %s\n    m.stdout <- [%s].serializeText;\n    0\n}\n' \
    "$3" "$4" > "$WORK/$name.zed"
  if timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" 2>&1)" || got="exit $? $got"
  elif command grep -aqE 'type mismatch' "$WORK/$name.log"; then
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

# "é" is the two bytes C3 A9; splitting at A9 leaves the piece C3, which is not valid UTF-8.
P='b = "é${n}".bytes; ps = b.split(b.slice(1, 2));'
check piece_byte_len '[1]' "$P x = ps[0] else #outOfBounds -> \"\".bytes;" 'x.len'
check piece_byte '[195]' "$P x = ps[0] else #outOfBounds -> \"\".bytes;" 'x.byte_at(0) else #outOfBounds -> 0'
check piece_rejoined '[true]' "$P x = ps[0] else #outOfBounds -> \"\".bytes; y = ps[1] else #outOfBounds -> \"\".bytes;" 'x.concat(b.slice(1, 2)).concat(y) == b'
check lambda_result '[1]' "$P f = (c: Bytes) -> c.split(\",\".bytes); x = f(b)[0] else #outOfBounds -> \"\".bytes; z = ps[0] else #outOfBounds -> \"\".bytes;" 'x.len - 2'
check piece_as_text reject "$P x = ps[0] else #outOfBounds -> \"\".bytes;" '"a".concat(x)'
check text_pieces '["a","1"]' 'x = "a,${n}".split(",");' 'x[0] else #outOfBounds -> "", x[1] else #outOfBounds -> ""'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
