#!/usr/bin/env bash
# Red-Then-Green regression test: builtin functions compiled to a runtime call did not check the type or the number
# of their arguments, and read wide machine integers wrongly: `gcd("abc1", 12)` gave 12.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p56_builtin_arg_types_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p56.XXXXXX")"
FAILS=0

# check <name> <expected stdout, or "reject"> <statements of main> <value to print as [value].serializeText>
check() {
  local name="$1" want="$2" got
  printf 'PortCaps = [];\n\nbig(n: int) -> u128 = u128(n * 36893488147419103232 + 3);\n\nbig64(n: int) -> u64 = u64(18446744073709551610 + n);\n\nmain(m: MainArgs) -> int {\n    n = m.args.len;\n    s = "a${n}";\n    %s\n    m.stdout <- [%s].serializeText;\n    0\n}\n' \
    "$3" "$4" > "$WORK/$name.zed"
  if timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" 2>&1)" || got="exit $? $got"
  elif command grep -aqE 'type mismatch in call to|expects [0-9]+ argument' "$WORK/$name.log"; then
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

# Before the fix the word of each argument was passed on, whatever its type was.
check gcd_text reject 'x = gcd(s, 12);' 'x'
check gcd_float reject 'x = gcd(2.5, 12);' 'x'
check isqrt_text reject 'x = isqrt(s);' 'x'
check dec_text reject 'x = int_to_dec(s);' 'x'
check dec_float reject 'x = int_to_dec(1.5);' 'x'
check zigzag_text reject 'x = bin_zigzag_encode(s);' 'x'
check nibble_text reject 'x = hex_nibble(s);' 'x'
check hex_int reject 'x = bytes_to_hex(n);' 'x'
check hex_list reject 'x = bytes_to_hex([n, n]);' 'x'
check gcd_three reject 'x = gcd(n * 12, 18, 5);' 'x'
check popcnt_two reject 'x = popcnt(n, 5);' 'x'

# A 128-bit integer was cut to its low word, and a u64 from 2^63 on was read as a negative number.
check isqrt_u128 '[6074000999]' 'v = big(n);' 'isqrt(v)'
check ilog2_u128 '[65]' 'v = big(n);' 'ilog2(v)'
check clamp_u128 '[9]' 'v = big(n);' 'clamp(v, 1, 9)'
check abs_diff_u128 '[36893488147419103229]' 'v = big(n);' 'abs_diff(v, 6)'
check midpoint_u128 '[18446744073709551620]' 'v = big(n);' 'midpoint(v, 6)'
check popcnt_u128 '[3]' 'v = big(n);' 'popcnt(v)'
check sign_u64 '[1]' 'v = big64(n);' 'sign(v)'
check abs_diff_u64 '[18446744073709551605]' 'v = big64(n);' 'abs_diff(v, 6)'
check midpoint_u64 '[9223372036854775808]' 'v = big64(n);' 'midpoint(v, 6)'
check clamp_u64 '[9]' 'v = big64(n);' 'clamp(v, 1, 9)'
check isqrt_u64 '[4294967295]' 'v = big64(n);' 'isqrt(v)'
check ilog2_u64 '[63]' 'v = big64(n);' 'ilog2(v)'

check gcd_int '[6]' 'x = gcd(n * 12, 18);' 'x'
check isqrt_int '[10]' 'x = isqrt(n + 99);' 'x'
check sign_float '[-1]' 'x = sign(f64(n) - 3.5);' 'x'
check abs_diff_float '[1.5]' 'x = abs_diff(f64(n), 2.5);' 'x'
check hex_text '["6131"]' 'x = bytes_to_hex(s);' 'x'
check hex_bytes '["6131"]' 'x = bytes_to_hex(s.bytes);' 'x'
check dec_u8 '["8"]' 'x = int_to_dec(u8(n + 7));' 'x'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
