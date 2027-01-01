#!/usr/bin/env bash
# Red-Then-Green regression test: lists of `f32`, `complex`, `quat` and `oct` used two memory layouts.
# Literals and `xs[i]` used a flat layout, every other operation used one 8-byte word per element. Before the fix
# a pushed `[f32]` list read back 1.875 for 2, and most operations on a `[complex(f64)]` literal crashed.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p72_flat_list_layout_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p72.XXXXXX")"
FAILS=0

report() { # <name> <got> <want>
  if [ "$2" = "$3" ]; then echo "[PASS] $1"; else
    echo "[FAIL] $1"; echo "  got:  $2"; echo "  want: $3"; FAILS=$((FAILS + 1))
  fi
}

# Every list operation, applied to the elements 1, 2, 3 of type T. `num` gives the number an element was made from.
want="idx 1 2 3 oob|for 1 2 3 |fold 6|last 3|slice 2 3 |drop 3 |take 1 2 |rev 3 2 1 |where 2 3 |push 1 2 3 9 |"
want+="set 1 9 3 |pop 3: 1 2 |cat 1 2 3 1 2 3 |pat 1+2|nested 2|eq true false|has true false"

program() { # <element type> <constructor body using k> <body of num using x> <literal|pushed>
  local src='[c(n), c(n + 1), c(n + 2)]'
  [ "$4" = literal ] || src='fill(n + 2)'
  cat <<ZED
PortCaps = [];

c(k: int) -> $1 = $2;

num(x: $1) -> int = int($3) else #notFinite -> -1;

fill(n: int) -> [$1] = loop i {
    initial .s: [$1] = [];
    while i < n;
    .s' = .s.push(c(i + 1));
}.s;

at(s: [$1], i: int) -> Utf8String = match s[i] { #outOfBounds -> "oob", x -> "\${num(x)}" };

all(s: [$1]) -> Utf8String = (for i in 0..<s.len { at(s, i) ++ " " }).concat("");

main(m: MainArgs) -> int {
    n = m.args.len;
    l: [$1] = $src;
    other = fill(n + 2);
    lst = l.last() else #none -> c(0);
    put = l.set(1, c(9)) else #outOfBounds -> [];
    (rest, top) = l.pop() else #empty -> ([], c(0));
    pat = match l { [a, b, ..r] -> "\${num(a)}+\${r.len + num(b) - 1}", _ -> "none" };
    nest = [l, other];
    inner = nest[1] else #outOfBounds -> [];
    m.stdout <- "idx \${at(l, 0)} \${at(l, 1)} \${at(l, 2)} \${at(l, 3)}|";
    m.stdout <- "for \${(for x in l { "\${num(x)} " }).concat("")}|";
    m.stdout <- "fold \${l.fold(0, (a, x) -> a + num(x))}|last \${num(lst)}|";
    m.stdout <- "slice \${all(l.slice(1, 3))}|drop \${all(l.drop(2))}|take \${all(l.take(2))}|";
    m.stdout <- "rev \${all(l.reverse())}|where \${all(l.where(x -> num(x) > 1))}|";
    m.stdout <- "push \${all(l.push(c(9)))}|set \${all(put)}|pop \${num(top)}: \${all(rest)}|";
    m.stdout <- "cat \${all(l ++ other)}|pat \${pat}|nested \${at(inner, 1)}|";
    m.stdout <- "eq \${l == other} \${l == other.push(c(1))}|has \${l.contains(c(2))} \${l.contains(c(7))}";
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

for src in literal pushed; do
  program 'f32' 'f32(k)' 'x' "$src" > "$WORK/f32_$src.zed"
  program 'f64' 'f64(k)' 'x' "$src" > "$WORK/f64_$src.zed"
  program 'complex(f64)' 'complex(f64(k), f64(k * 10))' 'x.im / 10.0' "$src" > "$WORK/complex_$src.zed"
  program 'quat(f64)' 'quat(f64(k), 2.0, 3.0, 4.0)' 'x.re' "$src" > "$WORK/quat_$src.zed"
  program 'oct(f64)' 'oct(f64(k), 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0)' 'x.re' "$src" > "$WORK/oct_$src.zed"
done
for o in 0 3; do
  for kind in f32 f64 complex quat oct; do
    for src in literal pushed; do run_one "${kind}_$src" "$o" & done
  done
  wait
done
for kind in f32 f64 complex quat oct; do
  for src in literal pushed; do
    for o in 0 3; do report "${kind}_${src}_O$o" "$(cat "$WORK/${kind}_$src.O$o.txt")" "$want"; done
  done
done

# The text form and the `finite` test read the elements through other code.
cat > "$WORK/text.zed" <<'ZED'
PortCaps = [];

finite(xs: [f32]) -> bool = xs is [f32[finite]];

main(m: MainArgs) -> int {
    n = m.args.len;
    a = [f32(n), f32(n + 1), f32(0.5)];
    b = [f32(n)].push(f32(1.0e300));
    z = [complex(f64(n), 2.0), complex(3.0, 4.0)];
    m.stdout <- "${a.serializeText} ${finite(a)} ${finite(b)} ${z.serializeText}";
    0
}
ZED
run_one text 0
report text "$(cat "$WORK/text.O0.txt")" '[1,2,0.5] true false [{1,2},{3,4}]'

# A C function that declares `const float *` must not be handed a list of 8-byte words.
pointer() { # <name> <element type> <want: ok|reject>
  local got=ok
  printf 'PortCaps = [];\n\nmain(m: MainArgs) -> int {\n    xs: [%s] = [%s(m.args.len)];\n    if xs.asPtr() == 0 then 1 else 0\n}\n' \
    "$2" "$2" > "$WORK/$1.zed"
  timeout 60 "$ZEDC" build -O0 "$WORK/$1.zed" -o "$WORK/$1.bin" > "$WORK/$1.log" 2>&1 || got="build failed"
  if command grep -aq E_FFI_BORROWED_NON_CONTIGUOUS "$WORK/$1.log"; then got=reject; fi
  report "$1" "$got" "$3"
}
pointer pointer_f32 f32 reject
pointer pointer_f64 f64 ok

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
