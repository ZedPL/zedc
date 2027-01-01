#!/usr/bin/env bash
# Red-Then-Green regression test: `match xs.pop() { #empty -> (xs, ..), (rest, x) -> .. }` copied the whole list
# at every pop, because the `#empty` arm kept a second reference to `xs` alive. Emptying a list of 40000
# elements cost 62 times as much as one of 5000.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p70_pop_empty_arm_cost_rtg.sh
# Needs `perf` with user-mode instruction counts. Programs and binaries stay in a fresh directory under
# ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p70.XXXXXX")"
FAILS=0

pass() { echo "[PASS] $1"; }
fail() { echo "[FAIL] $1"; FAILS=$((FAILS + 1)); }

# build <file> <level>: builds $WORK/<file>.zed
build() {
  timeout 60 "$ZEDC" build "-O$2" --no-cache "$WORK/$1.zed" -o "$WORK/$1.$2" > "$WORK/$1.$2.log" 2>&1 \
    || { fail "$1 O$2: build failed"; command tail -n 3 "$WORK/$1.$2.log"; return 1; }
}

# run_checked <binary> [args]: runs with the strict reference-count and leak checks
run_checked() { ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 30 "$@" 2>&1 || echo " exit $?"; }

instructions() { # <binary> [args]
  timeout 50 perf stat -x, -e instructions:u -o "$1.perf" "$@" > "$1.out"
  awk -F, '/instructions/ { print $1 }' "$1.perf"
}

# scaling <name> <element type> <element from i> <match arms>: 8 times the length may cost at most 9.5 times more.
scaling() {
  local name="$1" small large ratio
  cat > "$WORK/$name.zed" <<ZED
PortCaps = [];

type Item = #a(int) | #b(int, int);

fill(n: int) -> [$2] = loop i {
    initial .s: [$2] = [];
    while i < n;
    .s' = .s.push($3);
}.s;

run(init: [$2]) -> int = loop {
    initial .s = init;
    initial .acc = 0;
    while .s.len > 0;
    (.s', .acc') = match .s.pop() { #empty -> (.s, .acc), $4 };
}.acc;

main(m: MainArgs) -> int {
    n = if m.args.len > 1 then 40000 else 5000;
    m.stdout <- "\${run(fill(n))}";
    0
}
ZED
  for level in 0 3; do
    build "$name" "$level" || continue
    small="$(instructions "$WORK/$name.$level")"
    large="$(instructions "$WORK/$name.$level" x)"
    ratio="$(awk -v s="$small" -v l="$large" 'BEGIN { printf "%.1f", l / s }')"
    if [ "$(run_checked "$WORK/$name.$level")" != "$5" ]; then
      fail "$name O$level: got '$(run_checked "$WORK/$name.$level")', want '$5'"
    elif awk -v r="$ratio" 'BEGIN { exit !(r > 1 && r <= 9.5) }'; then
      pass "$name O$level: 8x length costs ${ratio}x"
    else
      fail "$name O$level: 8x length costs ${ratio}x, want at most 9.5x"
    fi
  done
}

# values <name> <element type> <element from k> <text of x>: the results of both arms, for lists with one and
# with two owners. `both` still reads the list after the match.
values() {
  local name="val_$1" got
  cat > "$WORK/$name.zed" <<ZED
PortCaps = [];

struct P { s: Utf8String }

c(k: int) -> $2 = $3;

text(x: $2) -> Utf8String = $4;

fill(n: int) -> [$2] = loop i {
    initial .s: [$2] = [];
    while i < n;
    .s' = .s.push(c(i));
}.s;

all(s: [$2]) -> Utf8String = (for x in s { text(x) ++ " " }).concat("");

step(xs: [$2]) -> ([$2], Utf8String) = match xs.pop() { #empty -> (xs, "none"), (r, x) -> (r, text(x)) };

both(xs: [$2]) -> Utf8String {
    (r, t) = match xs.pop() { #empty -> (xs, "none"), (rest, x) -> (rest.push(c(7)), text(x)) };
    "\${all(r)}/\${t}/\${all(xs)}"
}

grow(xs: [$2]) -> [$2] = match xs.pop() { #empty -> xs.push(c(5)).push(c(6)), (r, _) -> r };

main(m: MainArgs) -> int {
    n = m.args.len;
    (a, s) = step(fill(n + 1));
    (b, t) = step(fill(n - 1));
    m.stdout <- "\${all(a)}\${s}|\${all(b)}\${t}|\${both(fill(n + 2))}|\${both(fill(n - 1))}|";
    m.stdout <- "\${all(grow(fill(n - 1)))}|\${all(grow(fill(n + 1)))}";
    0
}
ZED
  for level in 0 3; do
    build "$name" "$level" || continue
    got="$(run_checked "$WORK/$name.$level")"
    if [ "$got" = "$5" ]; then pass "$name O$level"; else fail "$name O$level: got '$got', want '$5'"; fi
  done
}

plain='(rest, x) -> (rest, .acc + x)'
tagged='(rest, #a(x)) -> (rest, .acc + x), (rest, #b(x, y)) -> (rest, .acc + x * y)'
scaling int int i "$plain" 12497500
scaling tagged Item 'if i mod 2 == 0 then #a(i) else #b(i, 1)' "$tagged" 12497500

want='0 1|none|0 1 7 /2/0 1 2 |/none/|5 6 |0 '
values int int k '"${x}"' "$want"
values text Utf8String '"${k}"' x "$want"
values struct P 'P(s: "${k}")' x.s "$want"
values list '[int]' '[k, k]' '"${x.fold(0, (a, e) -> a + e) div 2}"' "$want"
big='18446744073709551616'
values bigint int "k + $big" "\"\${x - $big}\"" "$want"

if [ "$FAILS" -ne 0 ]; then
  echo "test_claude_p70: $FAILS checks failed (files in $WORK)"
  exit 1
fi
echo "test_claude_p70: all checks passed"
