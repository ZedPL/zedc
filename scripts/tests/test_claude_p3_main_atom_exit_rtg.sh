#!/usr/bin/env bash
# Red-Then-Green regression test for the process exit status of `main` returning `T | #atom`:
# a value `n` exits `n`, `()` exits 0, and any atom exits 1, without leaking the atom's payload.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p3_main_atom_exit_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:-${ZED_COMPILER:?set ZEDC or ZED_COMPILER to the zedc compiler under test}}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p3.XXXXXX")"
FAILS=0

# check <name> <expected status> <program arguments...>   (source on stdin)
check() {
  local name="$1" want="$2" opt got
  shift 2
  cat > "$WORK/$name.zed"
  for opt in 0 3; do
    if ! timeout 60 "$ZEDC" build "-O$opt" "$WORK/$name.zed" -o "$WORK/$name.$opt" > "$WORK/$name.$opt.log" 2>&1; then
      echo "[FAIL] $name -O$opt: does not build"
      cat "$WORK/$name.$opt.log"
      FAILS=$((FAILS + 1))
      continue
    fi
    got=0
    ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.$opt" "$@" > "$WORK/$name.$opt.out" || got=$?
    if [ "$got" -eq "$want" ]; then
      echo "[PASS] $name -O$opt: exit $got"
    else
      echo "[FAIL] $name -O$opt: exit $got, want $want"
      FAILS=$((FAILS + 1))
    fi
  done
}

check int_value 7 <<'EOF'
pick(x: int) -> int | #bad = if x > 0 then 7 else #bad;

main(m: MainArgs) -> int | #bad = pick(m.args.len);
EOF

check int_atom 1 <<'EOF'
pick(x: int) -> int | #bad = if x > 5 then x else #bad;

main(m: MainArgs) -> int | #bad = pick(m.args.len);
EOF

check no_params 1 <<'EOF'
main() -> int | #bad = #bad;
EOF

check atom_payload 1 <<'EOF'
pick(x: int) -> int | #bad(Utf8String) = if x > 5 then x else #bad("argument count ${x}");

main(m: MainArgs) -> int | #bad(Utf8String) = pick(m.args.len);
EOF

check unit_value 0 <<'EOF'
main(m: MainArgs) -> () | #bad {
    m.stdout <- "hi\n";
    if m.args.len > 5 then #bad else ()
}
EOF

check unit_atom 1 <<'EOF'
main(m: MainArgs) -> () | #bad {
    m.stdout <- "hi\n";
    if m.args.len > 5 then () else #bad
}
EOF

echo "failures: $FAILS (files in $WORK)"
[ "$FAILS" -eq 0 ]
