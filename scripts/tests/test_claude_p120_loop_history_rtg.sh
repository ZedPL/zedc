#!/usr/bin/env bash
# Red-Then-Green regression test: reads of a loop's history that the compiler does not implement.
# `run::frames`, `run::len` and `n.len` on a number compiled to the constant 0 or an empty list, without an error.
# They must be rejected until they are implemented. `::len` of a list and `.len` of other values must still work.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p120_loop_history_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs stay in a
# fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p120.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS + 1)); }

# program <name> <statements>: [statements] must define the text `r`
program() {
  cat > "$WORK/$1.zed" <<PROG
PortCaps = [#io];

@noinline
five(n: int) -> int = n + 5;
size(v: _) -> int = v.len;
steps(v: [int]) -> int = v::len;

main(m: MainArgs) -> int {
$2
    m.stdout <- r;
    0
}
PROG
}

# rejected <name> <text> <statements>: the program must not build, with [text] in the message
rejected() {
  local rc=0
  program "$1" "$3"
  timeout 55 "$ZEDC" build "$WORK/$1.zed" -O0 -o "$WORK/$1.x" > "$WORK/$1.log" 2>&1 || rc=$?
  if [ "$rc" = 1 ] && grep -aqF "$2" "$WORK/$1.log"; then pass "$1 rejected"; else
    fail "$1: expected a rejection with '$2', got exit $rc: $(head -n 1 "$WORK/$1.log")"
  fi
}

# prints <name> <expected output> <statements>: the program builds, prints that and leaks nothing
prints() {
  local out rc l
  program "$1" "$3"
  for l in $LEVELS; do
    rc=0
    if ! timeout 55 "$ZEDC" build "$WORK/$1.zed" "-O$l" -o "$WORK/$1.$l" > "$WORK/$1.$l.log" 2>&1; then
      fail "$1 -O$l: does not build: $(grep -a -m1 error "$WORK/$1.$l.log")"; continue
    fi
    out="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$1.$l" 2> /dev/null)" || rc=$?
    if [ "$rc" = 0 ] && [ "$out" = "$2" ]; then pass "$1 -O$l"; else fail "$1 -O$l: exit $rc, output: $out"; fi
  done
}

RUN='    run = loop t { initial .s = 1; .s'"'"' = .s * 2; while t < 4; };'
HIST=E_LOOP_HISTORY

rejected frames_len "$HIST" "$RUN"'
    r = "${run::frames.len}";'
rejected frames_index "$HIST" "$RUN"'
    f = run::frames[2] else #outOfBounds -> @sentinel { s: 0 };
    r = "${f.s}";'
rejected lookback "$HIST" '    run = loop t {
        initial .s = 1;
        initial run::frames[-2].s = 0;
        .s'"'"' = .s + run::frames[t - 2].s;
        while t < 8;
    };
    r = "${run.s}";'
rejected loop_len "$HIST" "$RUN"'
    r = "${run::len}";'
rejected loop_len_int "$HIST" '    run = loop t { initial acc = 1; while t < 3; acc'"'"' = acc * 2; acc };
    r = "${run::len}";'
rejected loop_len_list "$HIST" '    run = loop t { initial acc = [1]; while t < 3; acc'"'"' = acc.push(2); acc };
    r = "${run::len}";'
rejected loop_dot_len "unknown field" "$RUN"'
    r = "${run.len}";'
rejected record_len "unknown field" '    p = { a: 1, b: 2 };
    r = "${p.len}";'
rejected int_len "unknown property" '    r = "${five(1).len}";'
rejected int_frames "unknown property" '    r = "${five(1).frames.len}";'
rejected float_len "unknown property" '    x = f64(five(1));
    r = "${x.len}";'
rejected bool_len "unknown property" '    x = five(1) > 2;
    r = "${x.len}";'

prints for_len "4 3" '    sq = for i in 0..<4 { i * i };
    r = "${sq::len} ${[1, 2, 3]::len}";'
prints field_named_len "56 7" '    p = { len: 56, frames: 7 };
    r = "${p.len} ${p.frames}";'
prints value_len "2 3 1 1" '    k = { 4 -> 5 };
    s = { 6 };
    r = "${[1, 2].len} ${"abc".len} ${k.len} ${s.len}";'
prints untyped_len "3" '    r = "${size([1, 2, 3])}";'
# The name of a loop result can be used again for a list, in a lambda, a match arm or a later function.
prints shadowed "2 3 16" "$RUN"'
    f = (run: [int]) -> run::len;
    g = match [7, 8, 9] { run -> run::len };
    r = "${f([1, 2])} ${g} ${run.s}";'
prints loop_field_list "4 4" '    run = loop t { initial .s = [1]; .s'"'"' = .s.push(2); while t < 3; }.s;
    r = "${run::len} ${steps(run)}";'

echo "p120: $FAILS failure(s)"
[ "$FAILS" = 0 ]
