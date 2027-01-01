#!/usr/bin/env bash
# Red-then-green end-to-end verification for v37e fixes:
#   1. Wasm32 v0.9.1 runtime parity (sort_dir, sort_by_dir_rc, sort_cmp, find_last, str_replace, borrowed arr)
#   2. Cross-target minimal entry (s1_int_drop + s1_int_return_main with zero allocators)
#   3. Unit-checker dimensionless heterogeneous tuple branch joins (+ negative control with physical units)
#   4. Unit-checker topological upstream-only isolation (downstream alias cannot clobber upstream struct)
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
ZEDC="${ZED_COMPILER:-${ZEDC:-/tmp/v091_stage/bin/zedc}}"
if [ -n "${ZED_CROSS_COMPILER:-}" ]; then
    CROSS="$ZED_CROSS_COMPILER"
elif [ -x "$(dirname "$ZEDC")/zedc-cross" ]; then
    CROSS="$(dirname "$ZEDC")/zedc-cross"
else
    CROSS="/tmp/v091_stage/bin/zedc-cross"
fi
if [ ! -x "$ZEDC" ] || [ ! -x "$CROSS" ]; then
    echo "SKIP: live zedc/zedc-cross not found (ZEDC=$ZEDC CROSS=$CROSS)"
    exit 0
fi
WORK="$(mktemp -d "${TMPDIR:-/tmp}/test_v37e_rtg.XXXXXX")"
trap 'rm -rf --one-file-system --preserve-root=all "$WORK"' EXIT

echo "=== [1/4] Wasm32 v0.9.1 runtime parity (wasm-validate + real wasmtime execution) ==="
cat > "$WORK/wasm_v091_parity.zed" << 'ZEOF'
PortCaps = [#io];

struct Item {
    tag: Utf8String,
    score: int,
}

type Box6 = #b([Box6]) | #n(int);

local get6(xs: [Box6], k: int) -> int = match xs[k] else #outOfBounds -> @sentinel #n(0) {
    #n(v) -> v,
    _ -> 0,
};

unpack6(v: Box6) -> (int, int, int, int, int, int) = match v {
    #b(xs) -> (get6(xs, 0), get6(xs, 1), get6(xs, 2), get6(xs, 3), get6(xs, 4), get6(xs, 5)),
    _ -> (1, 2, 3, 4, 5, 6),
};

main(m: MainArgs) -> int {
    (u0, u1, _, _, _, u5) = unpack6(#b([#n(10), #n(20), #n(3), #n(4), #n(5), #n(60)]));
    r1 = "a-b-c-b".replace("b", "XY");
    r2 = "hello".replace("zzz", "!");
    a1 = [5, 1, 4, 2, 3].sort();
    a2 = [5, 1, 4, 2, 3].sort(#desc);
    s1 = ["pear", "apple", "fig"].sort();
    s2 = ["pear", "apple", "fig"].sort(#desc);
    f1 = [3.5, -1.25, 0.0, 2.0].sort();
    items = [Item(tag: "b", score: 20), Item(tag: "a", score: 10), Item(tag: "c", score: 10)];
    by_s = items.sortBy(it -> it.score);
    by_d = items.sortBy(it -> it.score, #desc);
    cw = [3, 1, 4, 2].sortWith((x, y) -> y - x);
    fl_ok = [10, 25, 30, 45].findLast(x -> x mod 5 == 0 && x < 40) else #none -> -1;
    fl_no = [10, 25, 30].findLast(x -> x > 100) else #none -> -99;
    ok = u0 == 10 && u1 == 20 && u5 == 60
        && r1 == "a-XY-c-XY"
        && r2 == "hello"
        && a1.len == 5 && a1[0] == 1 && a1[4] == 5
        && a2.len == 5 && a2[0] == 5 && a2[4] == 1
        && s1.len == 3 && s1[0] == "apple" && s1[2] == "pear"
        && s2.len == 3 && s2[0] == "pear" && s2[2] == "apple"
        && f1.len == 4 && f1[0] < 0.0 && f1[3] > 3.0
        && by_s.len == 3 && by_s[0].tag == "a" && by_s[1].tag == "c" && by_s[2].tag == "b"
        && by_d.len == 3 && by_d[0].tag == "b"
        && cw.len == 4 && cw[0] == 4 && cw[3] == 1
        && fl_ok == 30
        && fl_no == -99;
    m.stdout <- (if ok then "WASM_V091_OK\n" else "WASM_V091_FAIL\n");
    if ok then 0 else 1
}
ZEOF
"$CROSS" build --no-cache --target wasm32-wasip1 --wasi "$WORK/wasm_v091_parity.zed" -o "$WORK/wasm_v091_parity.wasm"
wasm-validate "$WORK/wasm_v091_parity.wasm"
if command -v wasmtime >/dev/null 2>&1; then
    wout="$(wasmtime run "$WORK/wasm_v091_parity.wasm" | tr -d '\r\n')"
    echo "WASM_OUT=$wout"
    test "$wout" = "WASM_V091_OK"
else
    echo "WASM_VALIDATED_OK (wasmtime not on PATH in this CI job)"
fi

echo "=== [2/4] Cross-target minimal entry with s1_int_drop + s1_int_return_main ==="
cat > "$WORK/pure42.zed" << 'ZEOF'
main() -> int {
    s = loop i {
        initial .acc = 0;
        while i < 7;
        .acc' = .acc + i;
    }.acc;
    s * 2
}
ZEOF
for tgt in aarch64-linux riscv64-linux x86_64-macos aarch64-macos x86_64-windows aarch64-windows; do
    "$CROSS" build --no-cache -O3 --target "$tgt" "$WORK/pure42.zed" -o "$WORK/pure42_${tgt}"
    bash "$REPO_ROOT/scripts/check_v091_pre_release_gates.sh" --audit-cross-exe "$WORK/pure42_${tgt}"
done

echo "=== [3/4] Unit-checker dimensionless heterogeneous tuple join (+ negative control) ==="
cat > "$WORK/tuple_join_ok.zed" << 'ZEOF'
f(flag: bool) -> (int, int, int) | (int, int, int, int, int) =
    if flag then (1, 2, 3) else (1, 2, 3, 4, 5);
main() -> int = match f(true) { (a, _, _) -> a, (a, _, _, _, _) -> a };
ZEOF
"$ZEDC" check --no-cache "$WORK/tuple_join_ok.zed"

cat > "$WORK/tuple_join_unit_neg.zed" << 'ZEOF'
f(flag: bool, x: f64 with units("m")) -> f64 with units("m") =
    if flag then x else 1.0 with units("s");
main() -> int = 0;
ZEOF
if "$ZEDC" check --no-cache "$WORK/tuple_join_unit_neg.zed" >/dev/null 2>&1; then
    echo "FAIL: negative control with mismatched physical units unexpectedly passed" >&2
    exit 1
fi
echo "UNIT_NEG_CONTROL_OK"

echo "=== [4/4] Unit-checker topological upstream-only isolation ==="
mkdir -p "$WORK/topo_ws/src/up" "$WORK/topo_ws/src/down"
cat > "$WORK/topo_ws/src/zed.manifest" << 'ZEOF'
version = "0.1.0";
ZEOF
cat > "$WORK/topo_ws/src/up/vec.zed" << 'ZEOF'
PortCaps = [];
struct Vec2M {
    x: f64 with units("m"),
    y: f64 with units("m"),
}
mk(a: f64 with units("m"), b: f64 with units("m")) -> Vec2M = Vec2M(x: a, y: b);
work(d: Vec2M) -> f64 with units("J") = (d.x * 1.0 with units("N")) with units("J");
ZEOF
cat > "$WORK/topo_ws/src/down/reexport.zed" << 'ZEOF'
PortCaps = [];
import up.vec as uv;
type Vec2M = uv.Vec2M;
use_it() -> f64 with units("J") = uv.work(uv.mk(1.0 with units("m"), 2.0 with units("m")));
ZEOF
(cd "$WORK/topo_ws" && "$ZEDC" check --no-cache src/down/reexport.zed)

echo "=== [5/5] Set.union non-Set type-soundness negative control ==="
cat > "$WORK/bad_set_union_arr.zed" << 'ZEOF'
main() -> int {
    s = Set().union([1, 2, 3]);
    s.len
}
ZEOF
if "$ZEDC" check --no-cache "$WORK/bad_set_union_arr.zed" >/dev/null 2>&1; then
    echo "FAIL: Set().union([1, 2, 3]) unexpectedly passed type-checking!" >&2
    exit 1
fi
echo "SET_UNION_TYPE_NEG_CONTROL_OK"

echo "=== [6/6] Statement-only unit/void function return compatibility (Hello World / MainArgs) ==="
cat > "$WORK/hello_void_unit.zed" << 'ZEOF'
PortCaps = [#ioStdout];
helper(x: int) { _ = x; }
main(m: MainArgs) {
    helper(42);
    m.stdout <- "HELLO_UNIT_VOID_OK\n";
}
ZEOF
"$ZEDC" build -O2 --no-cache "$WORK/hello_void_unit.zed" -o "$WORK/hello_void_unit"
hello_out="$("$WORK/hello_void_unit")"
test "$hello_out" = "HELLO_UNIT_VOID_OK"
echo "HELLO_UNIT_VOID_OK"
echo "ALL_V37E_RTG_TESTS_PASS"
