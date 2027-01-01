#!/usr/bin/env bash
# Red-Then-Green regression test: converting a secret between `int` and a machine integer in `@cryptosafe`.
# The compiler reused the 64-bit word of every secret value. A large `int` came out as the number of an internal
# handle (and leaked), and `int(x)` of a `u64` above 2^63 came out negative. Such a conversion has to be rejected,
# as it was before; one whose operand is known to fit must still work.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p91_cryptosafe_secret_conversions_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs stay in a
# fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p91.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
BIG=36893488147419103235
HANDLE=6504680288289816577
FAILS=0
export ZED_NO_CACHE=1

# check <name> <output|reject> <secret parameter type> <result type> <body> <argument>
check() {
  local name="$1" want="$2" opt got status
  cat > "$WORK/$name.zed" <<EOF
PortCaps = [#io];

@cryptosafe
f(x: $3 with taint(#secret)) -> $4 with taint(#secret) = $5;

@declassify
pub(x: $4 with taint(#secret)) -> $4 = x;

@noinline
id(x: $3) -> $3 = x;

main(m: MainArgs) -> int {
    m.stdout <- "\${pub(f(id($6))).serializeText}";
    0
}
EOF
  for opt in $LEVELS; do
    if ! timeout 60 "$ZEDC" build "-O$opt" "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
      got=failed
      if command grep -aq 'cryptosafe error: .*secret .* converted to' "$WORK/$name.log"; then got=reject; fi
    else
      status=0
      got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" 2>&1)" || status=$?
      if [ "$status" -ne 0 ]; then got="$got (exit $status)"; fi
    fi
    if [ "$got" = "$want" ]; then echo "[PASS] $name -O$opt: $got"; continue; fi
    echo "[FAIL] $name -O$opt: $got, want $want"
    FAILS=$((FAILS + 1))
  done
}

# An `int` of unknown size may be a handle.
check int_to_u64 reject int u64 'u64(x)' "$BIG"
check int_to_i64 reject int i64 'i64(x)' "$BIG"
check int_to_u32 reject int u32 'u32(x)' "$BIG"
check int_to_u32_implicit reject int u32 'x' "$BIG"
check list_item_to_u64 reject '[int]' u64 'u64(x[0] else #outOfBounds -> 0)' "[$BIG]"
# A 64-bit value may lie outside `i64` or equal the word of a handle.
check u64_to_int reject u64 int 'int(x)' 'u64(18446744073709551615)'
check u64_to_int_handle reject u64 int 'int(x)' "u64($HANDLE)"
check i64_to_int_handle reject i64 int 'int(x)' "i64($HANDLE)"

# Controls: operands that are known to fit convert without a runtime call.
check range_to_u64 200 'int[0..=255]' u64 'u64(x)' 200
check sum_to_u32 6 'int[0..=4294967295]' u32 'u32(bitAnd(x + 7, 4294967295))' 4294967295
check product_to_u64 400 'int[0..=255]' u64 'u64(x * 2)' 200
check masked_i64_range_to_u32 255 'int[-9223372036854775808..=9223372036854775807]' u32 'u32(bitAnd(x, 255))' -1
check loop_to_u32 45 'int[0..=255]' u32 'u32(loop i { initial .s: int[0..=65535] = x; while i < 10; .s'"'"' = bitAnd(.s + i, 65535); }.s)' 0
check join_to_u32 7 'int[0..=255]' u32 'u32(if 1 > 0 { bitAnd(x, 15) } else { x })' 7
# A loop variable or join that lets an unbounded `int` through is not known to fit.
check loop_keeps_int reject int u32 'u32(loop i { initial .s = x; while i < 10; .s'"'"' = if i < 20 { .s } else { 1 }; }.s)' "$BIG"
check join_keeps_int reject int u32 'u32(if 1 > 0 { 3 } else { x })' "$BIG"

echo "----"
if [ "$FAILS" -ne 0 ]; then
  echo "FAILED: $FAILS checks (programs in $WORK)"
  exit 1
fi
echo "PASS"
