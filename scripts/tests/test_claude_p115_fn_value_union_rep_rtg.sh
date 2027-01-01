#!/usr/bin/env bash
# Red-Then-Green regression test: function values whose parameter or result is stored differently.
# A `(int) -> int` used as `(int) -> int | #missing` returns a plain word where a tagged pair is expected. It was
# accepted as an argument, a struct field, a return value and a list element, and the call crashed.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p115_fn_value_union_rep_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs stay in a
# fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p115.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS + 1)); }

# runs <name> <level> <expected output>: the program builds, prints that and leaks nothing
runs() {
  local out rc=0
  if ! timeout 55 "$ZEDC" build "$WORK/$1.zed" "-O$2" -o "$WORK/$1.$2" > "$WORK/$1.$2.log" 2>&1; then
    fail "$1 -O$2: does not build: $(grep -a -m1 error "$WORK/$1.$2.log")"; return
  fi
  out="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$1.$2" 2> /dev/null)" || rc=$?
  if [ "$rc" = 0 ] && [ "$out" = "$3" ]; then pass "$1 -O$2"; else fail "$1 -O$2: exit $rc, output: $out"; fi
}

# rejected <name> <text>: the program must not build, with [text] in the message
rejected() {
  local rc=0
  timeout 55 "$ZEDC" build "$WORK/$1.zed" -O0 -o "$WORK/$1.x" > "$WORK/$1.log" 2>&1 || rc=$?
  if [ "$rc" = 1 ] && grep -aqF "$2" "$WORK/$1.log"; then pass "$1 rejected"; else
    fail "$1: expected a rejection with '$2', got exit $rc: $(head -n 1 "$WORK/$1.log")"
  fi
}

# program <name> <statements>: [statements] must define the text `r`
program() {
  cat > "$WORK/$1.zed" <<PROG
PortCaps = [#io];

type B = int | #ins(tx: int, short: int) | #exists | #missing;
type F = (int) -> B;
struct Box { f: F, n: int }

sh(v: B) -> Utf8String = match v {
    #ins(tx:, short:) -> "ins \${tx} \${short}", #exists -> "exists", #missing -> "missing", b -> "\${b}",
};
ap(f: F, x: int) -> B = f(x);
@noinline
inc(v: int) -> int = v + 1;
@noinline
dec(v: int) -> int = v - 1;
@noinline
wide(v: B) -> int = if v is int then v else 0;
@noinline
miss(v: int) -> B = if v > 3 { #missing } else { v };
lst(v: int) -> [int] = [v, v + 1];
${3:-}
main(m: MainArgs) {
    k = m.args.len;
    $2
    m.stdout <- r;
}
PROG
}

program arg 'r = sh(ap(inc, k));'
program param 'r = "${ap3(wide, k)}";' 'ap3(f: (int) -> int, x: int) -> int = f(x);'
program map_arg 'r = [k, 2].map(ap2(inc)).concat(",");' 'ap2(f: F) -> (int) -> Utf8String = (x: int) -> sh(f(x));'
program field 'b = Box(f: inc, n: 1); g = b.f; r = sh(g(1));'
program ret 'g = mk(); r = sh(g(k));' 'mk() -> F = inc;'
program list 'fs: [F] = [inc, dec]; r = match fs[k] { #outOfBounds -> "oob", g -> sh(g(4)) };'
program bound_arg 'f: F = inc; r = sh(ap(f, k));'
for p in arg param map_arg field ret list bound_arg; do rejected "$p" 'type mismatch'; done
rejected arg 'wrap it in a lambda'

program ok_lambda 'r = sh(ap((x: int) -> inc(x), k));'
program ok_same 'r = "${sh(ap(miss, k))} ${sh(ap(miss, k + 3))}";'
program ok_bind 'f: F = inc; r = sh(f(k));'
program ok_bind_if 'f: F = if k > 5 { dec } else { inc }; r = sh(f(k));'
program ok_bind_list 'f: (int) -> [B] = lst; r = match f(4)[k] { #outOfBounds -> "oob", v -> sh(v) };'
program ok_bind_param 'f: (int) -> int = wide; r = "${f(k + 1)}";'
program ok_field 'b = Box(f: (x: int) -> x + k, n: 1); g = b.f; r = sh(g(1));'
for lv in $LEVELS; do
  runs ok_lambda "$lv" 2
  runs ok_same "$lv" '1 missing'
  runs ok_bind "$lv" 2
  runs ok_bind_if "$lv" 2
  runs ok_bind_list "$lv" 5
  runs ok_bind_param "$lv" 2
  runs ok_field "$lv" 2
done

if [ "$FAILS" != 0 ]; then echo "$FAILS check(s) failed"; exit 1; fi
echo "all checks passed"
