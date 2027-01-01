#!/usr/bin/env bash
# Execute the real Wasm range helpers at both signed-i64 boundaries.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
ln -s "$root/zed/selfhost/codegen" "$tmp/codegen"
cat >"$tmp/emit.zed" <<'ZED'
import codegen.s3_core.wasm_wat.{wat_template_core, wat_template_range};
main(m: MainArgs) -> int {
    m.stdout <- "(module (memory 1) (global $heap (mut i64) (i64.const 64))\n";
    for name in ["bounds", "zero", "type_error", "invalid", "not_finite", "not_found", "io_error", "empty", "bad_encoding"] {
        m.stdout <- "(global $" ++ name ++ " i64 (i64.const 3))\n";
    }
    m.stdout <- wat_template_core() ++ wat_template_range()
        ++ "(func (export \"check\") (param i64 i64 i64 i64 i64 i64 i64 i64) (result i32) (local $slice i64)\n"
        ++ "local.get 0 local.get 1 local.get 2 call $range_make local.get 3 local.get 4 call $range_slice local.tee $slice\n"
        ++ "call $range_len call $integer local.get 5 i64.ne if i32.const 0 return end\n"
        ++ "local.get 5 i64.eqz if i32.const 1 return end\n"
        ++ "local.get $slice i64.const 0 call $range_get call $integer local.get 6 i64.eq\n"
        ++ "local.get $slice local.get 5 i64.const 1 i64.sub call $range_get call $integer local.get 7 i64.eq i32.and))\n";
    0
}
ZED
"${ZEDC:-${ZED_COMPILER:-zedc}}" build --no-cache -O0 "$tmp/emit.zed" -o "$tmp/emit"
"$tmp/emit" >"$tmp/check.wat"
check() {
    local result
    result=$("${WASMTIME:-wasmtime}" run --invoke check "$tmp/check.wat" "$@")
    [[ $result == 1 ]] || { echo "range slice failed for $*" >&2; return 1; }
}
min=-9223372036854775808
max=9223372036854775807
# Bounds, range kind (exclusive/inclusive/open), ordinal slice, expected length and endpoints.
check "$min" "$max" 1 0 2 2 "$min" -9223372036854775807
check "$min" "$max" 0 4 9 5 -9223372036854775804 -9223372036854775800
check "$max" "$max" 1 0 1 1 "$max" "$max"
check "$max" "$max" 1 1 1 0 0 0
check 9 6 0 4 8 0 0 0
check 1 6 1 1 100 5 2 6
check 1 6 0 1 100 4 2 5
check 1 6 2 1 7 6 2 7
