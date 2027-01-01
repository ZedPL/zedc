#!/usr/bin/env bash
# Red-then-green end-to-end verification for v37e fixes:
#   1. Wasm32 v0.9.1 runtime parity (sort_dir, sort_by_dir_rc, sort_cmp, find_last, str_replace, borrowed arr)
#   2. Cross-target minimal entry (s1_int_drop + s1_int_return_main with zero allocators)
#   3. Unit-checker dimensionless heterogeneous tuple branch joins (+ negative control with physical units)
#   4. Unit-checker topological upstream-only isolation (downstream alias cannot clobber upstream struct)
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
ZEDC="${ZED_COMPILER:-/tmp/v091_stage/bin/zedc}"
CROSS="${ZED_CROSS_COMPILER:-/tmp/v091_stage/bin/zedc-cross}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/test_v37e_rtg.XXXXXX")"
trap 'rm -rf --one-file-system --preserve-root=all "$WORK"' EXIT

echo "=== [1/4] Wasm32 v0.9.1 runtime parity (wasm-validate + real wasmtime execution) ==="
cat > "$WORK/wasm_v091_parity.zed" << 'ZEOF'
PortCaps = [#io];

struct Item {
    tag: Utf8String,
    score: int,
}

main(m: MainArgs) -> int {
    r1 = "a-b-c-b".replace("b", "XY");
    r2 = "hello".replace("zzz", "!");
    a1 = [5, 1, 4, 2, 3].sort();
    a2 = [5, 1, 4, 2, 3].sort(#desc);
    s1 = ["pear", "apple", "fig"].sort();
    s2 = ["pear", "apple", "fig"].sort(#desc);
    f1 = [3.5, -1.25, 0.0, 2.0].sort();
    items = [Item(tag: "b", score: 20), Item(tag: "a", score: 10), Item(tag: "c", score: 10)];
    by_s = items.sortBy(fn(it: Item) -> int = it.score);
    by_d = items.sortBy(fn(it: Item) -> int = it.score, #desc);
    cw = [3, 1, 4, 2].sortWith(fn(x: int, y: int) -> int = y - x);
    fl_ok = [10, 25, 30, 45].findLast(fn(x: int) -> bool = x % 5 == 0 && x < 40) else #notFound -> -1;
    fl_no = [10, 25, 30].findLast(fn(x: int) -> bool = x > 100) else #notFound -> -99;
    ok = r1 == "a-XY-c-XY"
        && r2 == "hello"
        && a1[0] == 1 && a1[4] == 5
        && a2[0] == 5 && a2[4] == 1
        && s1[0] == "apple" && s1[2] == "pear"
        && s2[0] == "pear" && s2[2] == "apple"
        && f1[0] < 0.0 && f1[3] > 3.0
        && by_s[0].tag == "a" && by_s[1].tag == "c" && by_s[2].tag == "b"
        && by_d[0].tag == "b"
        && cw[0] == 4 && cw[3] == 1
        && fl_ok == 30
        && fl_no == -99;
    m.stdout <- (if ok then "WASM_V091_OK\n" else "WASM_V091_FAIL\n");
    if ok then 0 else 1
}
ZEOF
"$CROSS" build --no-cache --target wasm32-wasip1 --wasi "$WORK/wasm_v091_parity.zed" -o "$WORK/wasm_v091_parity.wasm"
wasm-validate "$WORK/wasm_v091_parity.wasm"
wout="$(wasmtime run "$WORK/wasm_v091_parity.wasm" | tr -d '\r\n')"
echo "WASM_OUT=$wout"
test "$wout" = "WASM_V091_OK"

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
f(flag: bool, x: float64[unit: "m"]) -> float64[unit: "m"] | float64[unit: "s"] =
    if flag then x else 1.0[unit: "s"];
main() -> int = 0;
ZEOF
if "$ZEDC" check --no-cache "$WORK/tuple_join_unit_neg.zed" >/dev/null 2>&1; then
    echo "FAIL: negative control with mismatched physical units unexpectedly passed" >&2
    exit 1
fi
echo "UNIT_NEG_CONTROL_OK"

echo "=== [4/4] Unit-checker topological upstream-only isolation ==="
mkdir -p "$WORK/topo_ws/src/up" "$WORK/topo_ws/src/down"
cat > "$WORK/topo_ws/zed.toml" << 'ZEOF'
name = "topo_ws"
version = "0.1.0"
ZEOF
cat > "$WORK/topo_ws/src/up/vec.zed" << 'ZEOF'
PortCaps = [];
struct Vec2M {
    x: float64[unit: "m"],
    y: float64[unit: "m"],
}
mk(a: float64[unit: "m"], b: float64[unit: "m"]) -> Vec2M = Vec2M(x: a, y: b);
ZEOF
cat > "$WORK/topo_ws/src/down/reexport.zed" << 'ZEOF'
PortCaps = [];
import src.up.vec as uv;
type Vec2M = uv.Vec2M;
use_it() -> Vec2M = uv.mk(1.0[unit: "m"], 2.0[unit: "m"]);
ZEOF
(cd "$WORK/topo_ws" && "$ZEDC" check --no-cache src/down/reexport.zed)
echo "ALL_V37E_RTG_TESTS_PASS"
