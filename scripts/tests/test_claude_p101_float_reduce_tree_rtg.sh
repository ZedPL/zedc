#!/usr/bin/env bash
# Red-Then-Green regression test: the order in which float lists are reduced.
# The specification adds floats in a fixed balanced tree: split before the largest power of 2 below the length, and
# combine the two halves. `.sum`, `xs >< op` and `.scan(op)` went from left to right, which rounds differently.
# Each program compares them with the tree written out in Zed.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p101_float_reduce_tree_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs stay in a
# fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p101.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

# program <name> <type> <element> <zero> <op> <checks>: [element] may use `k`, the index as an f64
program() {
  cat > "$WORK/$1.zed" <<PROG
PortCaps = [#io];

@noinline
gen(n: int) -> [$2] = for i in 0..<n { k = f64(i) + 3.0; $3 };

at(xs: [$2], i: int) -> $2 = xs[i] else #outOfBounds -> @sentinel $4;

op(a: $2, b: $2) -> $2 = $5;

/// The balanced tree of the specification over [n] elements from [lo].
tree(xs: [$2], lo: int, n: int) -> $2 = if n <= 1 { at(xs, lo) } else {
    p = loop { initial .p = 1; while .p * 2 < n; .p' = .p * 2; }.p;
    op(tree(xs, lo, p), tree(xs, lo + p, n - p))
};

check(n: int) -> bool {
    xs = gen(n);
    want = tree(xs, 0, n);
    $6
}

main(m: MainArgs) -> int {
    m.stdout <- [1, 2, 3, 7, 8, 9, 17, 100, 1000].map((n: int) -> check(n)).serializeText ++ "\n";
    0
}
PROG
}

REDUCE='(xs >< ((a: T, b: T) -> op(a, b)) else #empty -> @sentinel Z) == want'
SCAN='s = xs.scan((a: T, b: T) -> op(a, b));
    s.len == n && (for k in 0..<n { k }).all((k: int) -> at(s, k) == tree(xs, 0, k + 1))'
typed() { local t="${1//T/$2}"; echo "${t//Z/$3}"; }

program sum f64 '1.0 / k' 0.0 'a + b' 'xs.sum == want'
program plus f64 '1.0 / k' 0.0 'a + b' '(xs >< (+) else #empty -> @sentinel 0.0) == want'
program lambda f64 '1.0 / k' 0.0 'a * 0.5 + b' "$(typed "$REDUCE" f64 0.0)"
program scan_plus f64 '1.0 / k' 0.0 'a + b' \
  's = xs.scan((+)); (for k in 0..<n { k }).all((k: int) -> at(s, k) == tree(xs, 0, k + 1))'
program scan_lambda f64 '1.0 / k' 0.0 'a * 0.5 + b' "$(typed "$SCAN" f64 0.0)"
program f32 f32 'f32(1.0 / k)' 'f32(0.0)' 'a + b' "$(typed "$REDUCE" f32 'f32(0.0)')"
program complex 'complex(f64)' 'complex(1.0 / k, k / 7.0)' 'complex(0.0, 0.0)' 'complex(a.re + b.re, a.im + b.im)' \
  "$(typed "$REDUCE" 'complex(f64)' 'complex(0.0, 0.0)')"
program scan_complex 'complex(f64)' 'complex(1.0 / k, k / 7.0)' 'complex(0.0, 0.0)' 'complex(a.re + b.re, a.im + b.im)' \
  "$(typed "$SCAN" 'complex(f64)' 'complex(0.0, 0.0)')"
program map f64 '1.0 / k' 0.0 'a + b' \
  'm = xs as i -> x into i -> x;
    (m >< (+) else #empty -> @sentinel 0.0) == want'

# Reductions of other types keep their results, including big integers and an order-dependent text operation.
cat > "$WORK/other.zed" <<'PROG'
PortCaps = [#io];

main(m: MainArgs) -> int {
    n = m.args.len;
    big = for i in 0..<20 { 2^(60 + i) * n };
    none: [f64] = if n > 100 { [1.0] } else { [] };
    txt = ["a", "b", "c", "d", "e"].map((s: Utf8String) -> s ++ "-") >< ((a: Utf8String, b: Utf8String) -> a ++ b)
        else #empty -> "";
    m.stdout <- (big >< (+) else #empty -> 0).serializeText ++ " " ++ big.scan((+)).len.serializeText ++ " "
        ++ txt ++ " " ++ none.sum.serializeText ++ " " ++ none.scan((+)).serializeText ++ " "
        ++ (none >< (+) else #empty -> @sentinel -1.0).serializeText ++ "\n";
    0
}
PROG

# expect <name> <output>
expect() {
  local opt got status
  for opt in $LEVELS; do
    if ! timeout 60 "$ZEDC" build "-O$opt" "$WORK/$1.zed" -o "$WORK/$1.bin" > "$WORK/$1.log" 2>&1; then
      got="does not build: $(command head -n 1 "$WORK/$1.log")"
    else
      status=0
      got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$1.bin" 2>&1)" || status=$?
      if [ "$status" -ne 0 ]; then got="$got (exit $status)"; fi
    fi
    if [ "$got" = "$2" ]; then echo "[PASS] $1 -O$opt"; continue; fi
    echo "[FAIL] $1 -O$opt: got '$got', want '$2'"
    FAILS=$((FAILS + 1))
  done
}

YES='[true,true,true,true,true,true,true,true,true]'
for name in sum plus lambda scan_plus scan_lambda f32 complex scan_complex map; do expect "$name" "$YES"; done
expect other '1208924666693124567859200 20 a-b-c-d-e- 0.0 [] -1.0'

echo "----"
if [ "$FAILS" -ne 0 ]; then
  echo "FAILED: $FAILS checks (programs in $WORK)"
  exit 1
fi
echo "PASS"
