#!/usr/bin/env bash
# Red-Then-Green regression test: `r' = ..` where `r` is a per-step binding of the loop body, not loop state, is an
# error. Before the fix it was accepted and the written value was lost.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p46_primed_step_binding_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:-${ZED_COMPILER:?set ZEDC or ZED_COMPILER to the zedc compiler under test}}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p46.XXXXXX")"
FAILS=0

# check <name> <accept|reject>   (source on stdin); an accepted program must also exit 0
check() {
  local name="$1" want="$2" got=accept
  cat > "$WORK/$name.zed"
  timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1 || got=failed
  if [ "$got" = failed ] && grep -aq "unknown loop state variable" "$WORK/$name.log"; then got=reject; fi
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

# Without the error this prints 7: every iteration restarts from `.r = 1`.
check exposed_binding reject <<'EOF'
main(m: MainArgs) -> int {
    s = loop i {
        initial .p = 1;
        .r = 1;
        while i < 6;
        .p' = .p * 2;
        .r' = .r * 7;
    };
    m.stdout <- "${s.p} ${s.r}\n";
    0
}
EOF

check conditional_write reject <<'EOF'
main(m: MainArgs) -> int {
    t = loop i {
        initial p = 1;
        while i < 3;
        r = p + 1;
        p' = p * 2;
        if i == 2 { r' = 77; }
        r
    };
    m.stdout <- "${t}\n";
    0
}
EOF

# The same loops with every written name declared by `initial`.
check loop_state accept <<'EOF'
main(m: MainArgs) -> int {
    n = 5 + m.args.len;
    s = loop i {
        initial .p = 1;
        initial .r = 1;
        while i < n;
        q = .p * 2;
        .p' = q;
        if i == 2 { .r' = 77; }
    };
    if s.r == 77 && s.p >= 32 then 0 else 1
}
EOF

if [ "$FAILS" -ne 0 ]; then
  echo "$FAILS check(s) failed; files in $WORK"
  exit 1
fi
echo "all checks passed"
