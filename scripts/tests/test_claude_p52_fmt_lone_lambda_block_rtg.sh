#!/usr/bin/env bash
# Red-Then-Green regression test: `zedc fmt` keeps the parentheses of a lambda that is the whole content of a block.
# Before the fix it printed `{ x -> x + x }`, which does not parse, and refused the file with
# "internal formatter check failed: formatted output has N syntax error(s)".
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p52_fmt_lone_lambda_block_rtg.sh
# Files stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:-${ZED_COMPILER:?set ZEDC or ZED_COMPILER to the zedc compiler under test}}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p52.XXXXXX")"
FAILS=0

# check <name> <text the formatted file must contain>   (source on stdin)
check() {
  local name="$1" want="$2" got=ok f="$WORK/$1.zed"
  cat > "$f"
  if ! timeout 60 "$ZEDC" fmt "$f" > "$WORK/$name.log" 2>&1; then
    got="fmt failed"
  elif ! command grep -aqF -- "$want" "$f"; then
    got="formatted text lacks: $want"
  elif ! timeout 60 "$ZEDC" fmt --check "$f" > "$WORK/$name.log" 2>&1; then
    got="fmt --check rejects its own output"
  elif ! timeout 60 "$ZEDC" check "$f" > "$WORK/$name.log" 2>&1; then
    got="formatted file no longer checks"
  fi
  if [ "$got" = ok ]; then
    echo "[PASS] $name"
  else
    echo "[FAIL] $name: $got"
    command tail -n 3 "$WORK/$name.log"
    FAILS=$((FAILS + 1))
  fi
}

check if_branches '{ (x -> x + x) }' <<'EOF'
PortCaps = [];

local mk(n: int) -> (f64) -> f64 = if n > 0 { ((x) -> x + x) } else { ((x) -> x * x) };

main(m: MainArgs) -> int {
    m.stdout <- "${mk(m.args.len)(1.5)}\n";
    0
}
EOF

check call_argument '{ (x -> x * x) }' <<'EOF'
PortCaps = [];

local ap(f: (f64) -> f64, x: f64) -> f64 = f(x);

main(m: MainArgs) -> int {
    n = m.args.len;
    v = ap(if n > 0 { ((x) -> x + x) } else { ((x) -> x * x) }, 1.5);
    m.stdout <- "${v}\n";
    0
}
EOF

# With a statement before the lambda no parentheses are needed; this form already worked and must stay so.
check after_statement 'k = f64(n);' <<'EOF'
PortCaps = [];

local mk(n: int) -> (f64) -> f64 {
    k = f64(n);
    (x) -> x + k
}

main(m: MainArgs) -> int {
    m.stdout <- "${mk(m.args.len)(1.5)}\n";
    0
}
EOF

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
