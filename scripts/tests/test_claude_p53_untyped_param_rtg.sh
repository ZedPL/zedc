#!/usr/bin/env bash
# Red-Then-Green regression test: a lambda or local function whose parameters have no annotation and get no type
# from their position. Before the fix the body was compiled as integer code while any argument was accepted:
# `f = (x) -> x + x; f(1.5)` gave 9218868437227405312.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p53_untyped_param_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p53.XXXXXX")"
FAILS=0

# check <name> <expected stdout, or "reject"> <statements of main> <value to print as [value].serializeText>
#       [top-level declarations]
check() {
  local name="$1" want="$2" got
  printf 'PortCaps = [];\n\n%s\n\nmain(m: MainArgs) -> int {\n    n = m.args.len;\n    %s\n    m.stdout <- [%s].serializeText;\n    0\n}\n' \
    "${5:-}" "$3" "$4" > "$WORK/$name.zed"
  if timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" 2>&1)" || got="exit $? $got"
  elif command grep -aqE 'type mismatch|operand type not known inside a lambda' "$WORK/$name.log"; then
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

# No other operand tells the type, so the parameter is an `int`, as in a top-level function.
check sum_float reject 'f = (x) -> x + x;' 'f(1.5)'
check local_fn_float reject 'dbl(x) = x + x;' 'dbl(1.5)'
check plus_one_float reject 'f = (x) -> x + 1;' 'f(1.5)'
check negate_float reject 'f = (x) -> -x;' 'f(1.5)'
check order_float reject 'f = (a, b) -> a < b;' 'f(-1.5, -2.5)'
check branch_float reject 'f = (x) -> if x > 0 then x else 0;' 'f(1.5)'
check copied_param reject 'f = (x) -> { y = x; y * y };' 'f(1.5)'
check as_float_function reject 'f = (x) -> x + x; g: (f64) -> f64 = f;' 'g(1.5)'

# The other operand is a float, so the parameter is one too; an integer argument is a type error, as for an
# annotated parameter.
check times_float_int reject 'f = (x) -> x * 2.0;' 'f(3)'
check times_float_float '[3]' 'f = (x) -> x * 2.0;' 'f(1.5)'
check mixed_uses '[5.25]' 'f = (x) -> x + x + x * 1.5;' 'f(1.5)'
check captured_float '[3.5]' 'k = f64(n) * 2.0; f = (x) -> x + k;' 'f(1.5)'

check sum_int '[3]' 'f = (x, y) -> x + y;' 'f(1, 2)'
check big_int '[18446744073709551616]' 'f = (x) -> x * 2;' 'f(9223372036854775808)'
check annotated_float '[3]' 'f = (x: f64) -> x + x;' 'f(1.5)'
check text_concat '["ba"]' 'f = (x) -> x ++ "a";' 'f("b")'
check text_equal '[true]' 'f = (x) -> x == "b1";' 'f("b${n}")'
# A lambda in an `else` fallback has the type of the value it replaces.
check else_fallback '[2.25]' 'fs: Map(int, f64 -> f64) = { 1 -> (x -> x + x) }; f = fs.get(n + 8) else #notFound -> (x -> x * x);' 'f(1.5)'
check else_fallback_tuple '[2.25]' 'ps: Map(int, (int, f64 -> f64)) = { 1 -> (1, x -> x + x) }; p = ps.get(n + 8) else #notFound -> (2, x -> x * x);' '(p[1])(1.5)'
check call_argument '[3,5]' 'ys = [1.5, 2.5].map((x) -> x + x);' 'ys[0] else #outOfBounds -> 0.0, ys[1] else #outOfBounds -> 0.0'

# A lambda called where it is written takes its parameter types from the arguments.
check called_float '[4]' 'x = ((a, b) -> a + b)(1.5, 2.5);' 'x'
check called_tuple '[3.5]' 'x = (p -> p[0] + p[1])((1.5, 2.0));' 'x'
check called_text_order '[false]' 'x = ((a, b) -> a < b)("b${n}", "a${n}");' 'x'
check called_curried '[5]' 'k = 2.0; x = (a -> (b -> a * b + k))(1.5)(2.0);' 'x'
check called_empty_list '[[6]]' 'x = ((a, k) -> a.push(k + 5))([], n);' 'x'
check called_branches '[3.5]' 'x = (if n > 0 then (v -> v + 1.0) else (v -> v))(2.5);' 'x'

# The payload type of an atom, and the result type of an enclosing lambda, type the lambda found there.
check atom_payload '[3]' 'x = match mk(n) { #ready(f) -> f(1.5), #empty -> -1.0 };' 'x' \
  'type MF = #ready(f64 -> f64) | #empty;
mk(m: int) -> MF = if m > 0 { #ready(x -> x + x) } else { #empty };'
check atom_payload_pair '[3,7]' 'x = match mk(n) { #ready(f, g) -> (f(1.5), g(7)), #empty -> (-1.0, 0) };' 'x[0], x[1]' \
  'type MF = #ready(f64 -> f64, int -> int) | #empty;
mk(m: int) -> MF = if m > 0 { #ready(x -> x + x, y -> y * m) } else { #empty };'
check nested_int '[27]' 'x = nest(n)(4)(5)(6);' 'x' \
  'nest(k: int) -> int -> int -> int -> int = x1 -> x2 -> x3 -> k + x1 * x2 + x3;'
check nested_float '[29.5]' 'x = nest(1.5)(4.0)(5.5)(6.0);' 'x' \
  'nest(k: f64) -> f64 -> f64 -> f64 -> f64 = x1 -> x2 -> x3 -> k + x1 * x2 + x3;'
check nested_text '[15]' 'x = nest(n)("abc")(5)(6);' 'x' \
  'nest(k: int) -> Utf8String -> int -> int -> int = s -> b -> c -> s.len + b + c + k;'
check nested_mixed '[6.5]' 'f: int -> f64 -> int -> f64 = x1 -> x2 -> x3 -> x2 + 1.0; x = f(4)(5.5)(3);' 'x'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
