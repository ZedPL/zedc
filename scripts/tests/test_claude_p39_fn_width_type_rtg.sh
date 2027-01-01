#!/usr/bin/env bash
# Red-Then-Green regression test: a function whose integer parameter or result has another machine width than the
# expected function type is a type error. Before the fix it was accepted, and the program crashed when it ran.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p39_fn_width_type_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:-${ZED_COMPILER:?set ZEDC or ZED_COMPILER to the zedc compiler under test}}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p39.XXXXXX")"
FAILS=0

# check <name> <accept|reject>   (source on stdin); an accepted program must also exit 0
check() {
  local name="$1" want="$2" got=accept
  cat > "$WORK/$name.zed"
  timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1 || got=failed
  if [ "$got" = failed ] && grep -aq E_TYPE_MISMATCH "$WORK/$name.log"; then got=reject; fi
  if [ "$got" = accept ]; then
    ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" > "$WORK/$name.out" 2>&1 \
      || got="accept, then exit $?"
  fi
  if [ "$got" = "$want" ]; then
    echo "[PASS] $name: $got"
  else
    echo "[FAIL] $name: $got, want $want"
    command tail -n 3 "$WORK/$name.log"
    FAILS=$((FAILS + 1))
  fi
}

check u128_param reject <<'EOF'
apply(f: (int) -> int, x: int) -> int = f(x);

main(m: MainArgs) -> int {
    r = apply((x: u128) -> x + 1, 1180591620717411303460 + m.args.len);
    if r == 1180591620717411303462 then 0 else 1
}
EOF

check u64_param reject <<'EOF'
apply(f: (int) -> int, x: int) -> int = f(x);

main(m: MainArgs) -> int {
    r = apply((x: u64) -> x + 1, 9223372036854775808 + m.args.len);
    if r == 9223372036854775810 then 0 else 1
}
EOF

# The result of a lambda written in place is converted to the expected type.
check u128_result accept <<'EOF'
apply(f: (int) -> int, x: int) -> int = f(x);

main(m: MainArgs) -> int {
    r = apply((x: int) -> u128(x), 1180591620717411303460 + m.args.len);
    if r == 1180591620717411303461 then 0 else 1
}
EOF

check named_u64_param reject <<'EOF'
apply(f: (int) -> int, x: int) -> int = f(x);
inc(x: u64) -> u64 = x + 1;

main(m: MainArgs) -> int {
    r = apply(inc, 9223372036854775808 + m.args.len);
    if r == 9223372036854775810 then 0 else 1
}
EOF

check same_type accept <<'EOF'
apply(f: (int) -> int, x: int) -> int = f(x);
applyWide(f: (u128) -> u128, x: u128) -> u128 = f(x);
inc(x: int) -> int = x + 1;

main(m: MainArgs) -> int {
    a = apply(inc, 1180591620717411303460 + m.args.len);
    b = applyWide((x: u128) -> x + u128(1), u128(1180591620717411303460 + m.args.len));
    if a == 1180591620717411303462 && b == u128(1180591620717411303462) then 0 else 1
}
EOF

if [ "$FAILS" -ne 0 ]; then
  echo "$FAILS check(s) failed; files in $WORK"
  exit 1
fi
echo "all checks passed"
