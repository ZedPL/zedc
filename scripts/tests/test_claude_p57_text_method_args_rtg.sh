#!/usr/bin/env bash
# Red-Then-Green regression test: `concat`, `replace` and `split` on a `Utf8String` accepted `Bytes` and the reverse.
# Before the fix `"a".concat(b)` could build a `Utf8String` that is not valid UTF-8.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p57_text_method_args_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p57.XXXXXX")"
FAILS=0

# check <name> <expected stdout, or "reject"> <statements of main> <value to print as [value].serializeText>
check() {
  local name="$1" want="$2" got
  printf 'PortCaps = [];\n\nbig(n: int) -> u128 = u128(n * 36893488147419103232 + 3);\n\nbig64(n: int) -> u64 = u64(18446744073709551610 + n);\n\nmain(m: MainArgs) -> int {\n    n = m.args.len;\n    s = "a${n}";\n    %s\n    m.stdout <- [%s].serializeText;\n    0\n}\n' \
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

check concat_text_bytes reject 'x = s.concat("b".bytes);' 'x.len'
check concat_bytes_text reject 'x = s.bytes.concat("b");' 'x.len'
check replace_from_bytes reject 'x = s.replace("a".bytes, "b");' 'x'
check replace_to_bytes reject 'x = s.replace("a", "b".bytes);' 'x'
check split_bytes reject 'x = s.split("a".bytes);' 'x.len'

check concat_text '["a1b"]' 'x = s.concat("b");' 'x'
check concat_bytes '[3]' 'x = s.bytes.concat("b".bytes);' 'x.len'
check replace_text '["b1"]' 'x = s.replace("a", "b");' 'x'
check split_text '[2]' 'x = "x,${n}".split(",");' 'x.len'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
