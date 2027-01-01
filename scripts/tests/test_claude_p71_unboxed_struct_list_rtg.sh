#!/usr/bin/env bash
# Red-Then-Green regression test: lists of `@unboxed` structs.
# Literals, `push` and `xs[i]` stored the fields inline, while the runtime and the rest of the compiler read one
# 8-byte word per element. Before the fix `.any`, `.fold`, `.sort`, list patterns and others crashed, and
# `slice`, `drop`, `reverse`, `++`, `==` and `in` silently gave wrong values.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p71_unboxed_struct_list_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p71.XXXXXX")"
FAILS=0

report() { # <name> <got> <want>
  if [ "$2" = "$3" ]; then echo "[PASS] $1"; else
    echo "[FAIL] $1"; echo "  got:  $2"; echo "  want: $3"; FAILS=$((FAILS + 1))
  fi
}

# Every list operation, applied to the elements 1, 2, 3. `num` gives the number an element was made from.
want="idx 1 2 3 oob|for 1 2 3 |fold 6|last 3|slice 2 3 |drop 3 |take 1 2 |rev 3 2 1 |where 2 3 |push 1 2 3 9 |"
want+="set 1 9 3 |pop 3: 1 2 |cat 1 2 3 1 2 3 |pat 1+2|nested 2|eq true false|has true false|"
want+="any true false|all true false|flat 6|val 2"

program() { # <struct fields> <constructor arguments using k> <body of num using x>
  cat <<ZED
PortCaps = [];

@unboxed
struct U { $1 }

c(k: int) -> U = U($2);

num(x: U) -> int = $3;

fill(n: int) -> [U] = loop i {
    initial .s: [U] = [];
    while i < n;
    .s' = .s.push(c(i + 1));
}.s;

at(s: [U], i: int) -> Utf8String = match s[i] { #outOfBounds -> "oob", x -> "\${num(x)}" };

all(s: [U]) -> Utf8String = (for i in 0..<s.len { at(s, i) ++ " " }).concat("");

main(m: MainArgs) -> int {
    n = m.args.len;
    l: [U] = [c(n), c(n + 1), c(n + 2)];
    other = fill(n + 2);
    lst = l.last() else #none -> c(0);
    put = l.set(1, c(9)) else #outOfBounds -> [];
    (rest, top) = l.pop() else #empty -> ([], c(0));
    pat = match l { [a, b, ..r] -> "\${num(a)}+\${r.len + num(b) - 1}", _ -> "none" };
    nest = [l, other];
    inner = nest[1] else #outOfBounds -> [];
    by_key = {"k" -> l};
    held = by_key.get("k") else #notFound -> [];
    m.stdout <- "idx \${at(l, 0)} \${at(l, 1)} \${at(l, 2)} \${at(l, 3)}|";
    m.stdout <- "for \${(for x in l { "\${num(x)} " }).concat("")}|";
    m.stdout <- "fold \${l.fold(0, (a, x) -> a + num(x))}|last \${num(lst)}|";
    m.stdout <- "slice \${all(l.slice(1, 3))}|drop \${all(l.drop(2))}|take \${all(l.take(2))}|";
    m.stdout <- "rev \${all(l.reverse())}|where \${all(l.where(x -> num(x) > 1))}|";
    m.stdout <- "push \${all(l.push(c(9)))}|set \${all(put)}|pop \${num(top)}: \${all(rest)}|";
    m.stdout <- "cat \${all(l ++ other)}|pat \${pat}|nested \${at(inner, 1)}|";
    m.stdout <- "eq \${l == other} \${l == other.push(c(1))}|has \${l.contains(c(2))} \${l.contains(c(7))}|";
    m.stdout <- "any \${l.any(x -> num(x) == 3)} \${l.any(x -> num(x) == 4)}|";
    m.stdout <- "all \${l.all(x -> num(x) < 4)} \${l.all(x -> num(x) < 3)}|";
    m.stdout <- "flat \${l.flatMap(x -> [x, x]).len}|val \${at(held, 1)}";
    0
}
ZED
}

run_one() { # <name> <opt level>: builds $WORK/<name>.zed and stores what it printed
  local out="$WORK/$1.O$2"
  if timeout 60 "$ZEDC" build "-O$2" "$WORK/$1.zed" -o "$out.bin" > "$out.log" 2>&1; then
    ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$out.bin" > "$out.txt" 2> "$out.err" \
      || echo " (exit $?)" >> "$out.txt"
  else
    { echo "build failed"; command grep -a error "$out.log" || true; } > "$out.txt"
  fi
}

program 'a: int' 'a: k' 'x.a' > "$WORK/one.zed"
program 'a: int, b: int' 'a: k, b: k * 10' 'x.b div 10' > "$WORK/two.zed"
program 'a: int, b: int, c: int, d: int, e: int, f: int' 'a: 7, b: 7, c: 7, d: 7, e: 7, f: k' 'x.f' > "$WORK/six.zed"
program 'a: f64, b: f32, t: bool' 'a: f64(k), b: f32(k), t: k > 0' \
  'int(if f64(x.b) == x.a then x.a else -2.0) else #notFinite -> -1' > "$WORK/mixed.zed"
program 'a: int, b: int' 'a: k, b: k * 2^70' 'x.b div 2^70' > "$WORK/big.zed"
kinds="one two six mixed big"
for o in 0 3; do
  for kind in $kinds; do run_one "$kind" "$o" & done
  wait
done
for kind in $kinds; do
  for o in 0 3; do report "${kind}_O$o" "$(cat "$WORK/$kind.O$o.txt")" "$want"; done
done

# `.map` and `parMap` used to be rejected (`E_UNBOXED_ARR_HOF`, `E_UNBOXED_PAR`) because of the inline layout.
cat > "$WORK/map.zed" <<'ZED'
PortCaps = [];

@unboxed
struct U { a: int, b: int }

total(u: U) -> int = u.a + u.b;

main(m: MainArgs) -> int {
    xs = for i in 0..<100 { U(a: i, b: m.args.len) };
    ys = xs.map(x -> U(a: x.a * 2, b: x.b));
    zs = parMap(ys, total, 2);
    m.stdout <- "${ys.len} ${ys.fold(0, (s, y) -> s + y.a)} ${zs.fold(0, (s, z) -> s + z)}";
    0
}
ZED
for o in 0 3; do
  run_one map "$o"
  report "map_O$o" "$(cat "$WORK/map.O$o.txt")" '100 9900 10000'
done

# Negative controls: the checks on `@unboxed` itself still reject.
rejected() { # <name> <error code> <struct fields> <body of main>
  printf 'PortCaps = [];\n\n@unboxed\nstruct U { %s }\n\nmain(m: MainArgs) -> int {\n    %s\n}\n' "$3" "$4" \
    > "$WORK/$1.zed"
  local got=accepted
  timeout 60 "$ZEDC" build -O0 "$WORK/$1.zed" -o "$WORK/$1.bin" > "$WORK/$1.log" 2>&1 || got="other error"
  if command grep -aq "$2" "$WORK/$1.log"; then got="$2"; fi
  report "$1" "$got" "$2"
}
rejected text_field E_UNBOXED_NON_VALUE_FIELD 'a: Utf8String' 'm.args.len'
# A C function that declares `const struct U *` must not be handed a list of pointers.
rejected c_pointer E_FFI_BORROWED_NON_CONTIGUOUS 'a: int, b: int' \
  'xs = [U(a: m.args.len, b: 2)]; if xs.asPtr() == 0 then 1 else 0'

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
