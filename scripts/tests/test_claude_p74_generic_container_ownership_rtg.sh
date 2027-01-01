#!/usr/bin/env bash
# Red-Then-Green regression test: lists, maps, structs, tuples and closures built by generic functions.
# A word of type `T` was always stored as "not a counted reference". The container did not own its elements:
# they were freed while still in use (the second read printed other data), or never freed.
#
# Usage: ZEDC=<compiler> [ZEDC_CROSS=<cross compiler>] \
#          scripts/tests/test_claude_p74_generic_container_ownership_rtg.sh
# With ZEDC_CROSS the same programs also run on wasm32 (needs `wasmtime` on PATH). Programs and binaries stay in
# a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
ZEDC_CROSS="${ZEDC_CROSS:-}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p74.XXXXXX")"
export ZEDC ZEDC_CROSS WORK

# shape <name>: a generic function on line 1, and on line 2 a list of the values made from 4 and 5 that it built
shape() {
  case "$1" in
    literal) echo 'f(x: T, y: T) -> [T] = [x, y];'; echo 'f(mk(n + 3), mk(n + 4))' ;;
    push) echo 'f(xs: [T], x: T) -> [T] = xs.push(x);'; echo 'f(f([], mk(n + 3)), mk(n + 4))' ;;
    push_mixed)
      echo 'f(xs: [T], x: T) -> [T] = xs.push(x);'
      echo '{ a = [mk(n + 3)]; b = f(a, mk(n + 4));'
      echo '[a[0] else #outOfBounds -> mk(0)].push(b.last() else #none -> mk(0)) }' ;;
    set_mixed)
      echo 'f(xs: [T], i: int, x: T) -> [T] = xs.set(i, x) else #outOfBounds -> [];'
      echo '{ a = [mk(8), mk(9)]; b = f(a, 0, mk(n + 3)).push(a[0] else #outOfBounds -> mk(0));'
      echo 'f(b, 1, mk(n + 4)).slice(0, 2) }' ;;
    fold) echo 'f(xs: [T]) -> [T] = xs.fold([], (a, x) -> a.push(x));'; echo 'f([mk(n + 3), mk(n + 4)])' ;;
    loop)
      echo "f(xs: [T]) -> [T] = loop i { initial .o: [T] = []; while i < xs.len; .o' = .o.push(xs[i]); }.o;"
      echo 'f([mk(n + 3), mk(n + 4)])' ;;
    for_where)
      echo 'f(xs: [T], k: int) -> [T] = for x in xs where k > 0 { x };'; echo 'f([mk(n + 3), mk(n + 4)], n)' ;;
    for_map) echo 'f(xs: [T], g: T -> U) -> [U] = for x in xs { g(x) };'; echo 'f([n + 3, n + 4], mk)' ;;
    map) echo 'f(xs: [T], g: T -> U) -> [U] = xs.map(g);'; echo 'f([n + 3, n + 4], mk)' ;;
    scan)
      echo 'f(xs: [T], z: T, g: (T, T) -> T) -> [T] = xs.scan(z, g);'
      echo "f([mk(n + 3), mk(n + 4)], mk(9), (a: TY, b: TY) -> b)" ;;
    repeat)
      echo 'f(x: T, n: int) -> [T] = for i in 0..<n { x };'
      echo 'f(mk(n + 3), n).push(f(mk(n + 4), n + 1).last() else #none -> mk(0))' ;;
    table)
      echo 'f(g: int -> T, n: int) -> Map(int, T) { a[i in 0..<n] = g(i); a }'
      echo '{ t = f(mk, n + 5); [t.get(4) else #notFound -> mk(0), t.get(5) else #notFound -> mk(0)] }' ;;
    map_where)
      echo 'f(q: Map(int, T), g: T -> bool) -> Map(int, T) = q.where((v: T) -> g(v));'
      echo "{ t = f({1 -> mk(n + 3), 2 -> mk(n + 4)}, (x: TY) -> true);"
      echo '[t.get(1) else #notFound -> mk(0), t.get(2) else #notFound -> mk(0)] }' ;;
    semi_join)
      echo 'f(a: Map(int, T), b: Map(int, int)) -> Map(int, T) = a.semiJoin(b);'
      echo '{ t = f({1 -> mk(n + 3), 2 -> mk(n + 4)}, {1 -> 0, 2 -> 0});'
      echo '[t.get(1) else #notFound -> mk(0), t.get(2) else #notFound -> mk(0)] }' ;;
    struct) echo 'struct Bx { v: T } f(x: T) -> Bx(T) = Bx(v: x);'; echo '[f(mk(n + 3)).v, f(mk(n + 4)).v]' ;;
    closure) echo 'f(x: T) -> () -> T = () -> x;'; echo '[f(mk(n + 3))(), f(mk(n + 4))()]' ;;
    tuple)
      echo 'f(x: T, y: T) -> (T, T) = (x, y);'; echo '{ (a, b) = f(mk(n + 3), mk(n + 4)); [a, b] }' ;;
    first)
      echo 'f(xs: [T], d: T) -> T = xs[0] else #outOfBounds -> d;'
      echo '[f([mk(n + 3)], mk(9)), f([], mk(n + 4))]' ;;
  esac
}

# element <name>: type, value made from k, text of x
element() {
  case "$1" in
    text) printf '%s\n' Utf8String '"v${k}"' x ;;
    record) printf '%s\n' P 'P(a: 7, b: k)' '"v${x.b}"' ;;
    bigint) printf '%s\n' int 'k + 2^70' '"v${x - 2^70}"' ;;
    list) printf '%s\n' '[int]' '[k, 7]' '"v${x[0] else #outOfBounds -> 0}"' ;;
    small) printf '%s\n' int k '"v${x}"' ;;
  esac
}

# one <shape> <element>: builds and runs one program at O0 and O3. Each element is printed twice.
one() {
  local sh f="$WORK/$1.$2" level got want='v4 v5 | v4 v5 '
  local -a el
  mapfile -t el < <(element "$2")
  sh="$(shape "$1")"
  cat > "$f.zed" <<ZED
PortCaps = [];

struct P { a: int, b: int }

$(command sed -n 1p <<< "$sh")

@noinline
mk(k: int) -> ${el[0]} = ${el[1]};

text(x: ${el[0]}) -> Utf8String = ${el[2]};

show(xs: [${el[0]}]) -> Utf8String = (for x in xs { text(x) ++ " " }).concat("");

main(m: MainArgs) -> int {
    n = m.args.len;
    r: [${el[0]}] = $(command sed "1d;s/TY/${el[0]}/g" <<< "$sh");
    m.stdout <- show(r);
    m.stdout <- "| " ++ show(r);
    0
}
ZED
  for level in 0 3; do
    if ! timeout 60 "$ZEDC" build "-O$level" --no-cache "$f.zed" -o "$f.$level" > "$f.$level.log" 2>&1; then
      echo "[FAIL] $1 $2 O$level: build failed: $(command grep -a -m1 error "$f.$level.log")"
      continue
    fi
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 10 "$f.$level" 2> "$f.$level.err" | tr -d '\0'
      echo "exit ${PIPESTATUS[0]}")"
    if [ "$got" = "${want}exit 0" ]; then echo "[PASS] $1 $2 O$level"; else
      echo "[FAIL] $1 $2 O$level: got '$got', want '${want}exit 0'"
    fi
    # The wasm32 runtime has no `s1_arr_scan_rc`; building for it fails with a message that names the symbol.
    if [ -z "$ZEDC_CROSS" ] || [ "$1" = scan ]; then continue; fi
    if ! timeout 60 "$ZEDC_CROSS" build "-O$level" --no-cache --target wasm32-wasip1 --wasi "$f.zed" \
      -o "$f.$level.wasm" > "$f.$level.wlog" 2>&1; then
      echo "[FAIL] $1 $2 O$level wasm32: build failed: $(command grep -a -m1 error "$f.$level.wlog")"
      continue
    fi
    got="$(timeout 30 wasmtime run "$f.$level.wasm" 2> "$f.$level.werr" || echo "exit $?")"
    if [ "$got" = "$want" ]; then echo "[PASS] $1 $2 O$level wasm32"; else
      echo "[FAIL] $1 $2 O$level wasm32: got '$got', want '$want'"
    fi
  done
}
export -f shape element one

SHAPES="literal push push_mixed set_mixed fold loop for_where for_map map scan repeat table map_where"
SHAPES="$SHAPES semi_join struct closure tuple first"
# `small` is the negative control: an integer is not a reference and was always right.
for s in $SHAPES; do for e in text record bigint list small; do echo "$s $e"; done; done |
  xargs -P "${ZED_TEST_JOBS:-4}" -L1 bash -c 'one "$1" "$2"' _ | sort | tee "$WORK/results"

PASSED="$(command grep -c '^\[PASS\]' "$WORK/results" || true)"
WANTED=180
if [ -n "$ZEDC_CROSS" ]; then WANTED=350; fi
if [ "$PASSED" -ne "$WANTED" ]; then
  echo "test_claude_p74: $PASSED of $WANTED checks passed (files in $WORK)"
  exit 1
fi
echo "test_claude_p74: all $WANTED checks passed"
