#!/usr/bin/env bash
# Real wasmtime execution test for E369 / T285 (`wasm_emit_zero_shim_wasi_start_module`).
# Emits WASI `_start` modules for 1, 129, and 1024-byte banners and verifies exact stdout and exit code 0.
set -euo pipefail

WASMTIME="${WASMTIME:-$(command -v wasmtime 2>/dev/null || true)}"
if [ -z "$WASMTIME" ] || [ ! -x "$WASMTIME" ]; then
  echo "SKIP: wasmtime not found in PATH"
  exit 0
fi

REPO_ROOT="$(cd "$(dirname "$0")/../../../.." && pwd)"
ZEDC="${ZEDC:-/tmp/s1_v25}"
[ -x "$ZEDC" ] || ZEDC="/tmp/stage2_latest"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-$(command -v ld.lld 2>/dev/null || command -v ld 2>/dev/null || true)}"
[ -n "$LD_BIN" ] || { echo "ERROR: ld.lld or ld not found" >&2; exit 1; }
WORKDIR="$(mktemp -d /tmp/w157_18_wasmtime.XXXXXX)"
trap 'rm -rf "$WORKDIR"' EXIT

if [ -z "$PURE_RT_ARCHIVE" ] || [ -z "$PURE_START_OBJ" ]; then
  bash "$REPO_ROOT/scripts/build_pure_zed_release.sh" stage-pure-rt \
    --stage-dir "$WORKDIR/pure_rt" \
    --compiler "$ZEDC" >/dev/null
  PURE_RT_ARCHIVE="$WORKDIR/pure_rt/lib/zed/rt/libzed_rt_pure.a"
  PURE_START_OBJ="$WORKDIR/pure_rt/lib/zed/rt/zed_start.o"
fi

"$ZEDC" emit-obj "$REPO_ROOT/zed/backend/riscv64_full/tests/w145_23_wasm_start_dump.zed" "$WORKDIR/dump.o" >/dev/null
if command -v nm >/dev/null 2>&1 && command -v objcopy >/dev/null 2>&1 \
  && nm -g --defined-only "$WORKDIR/dump.o" 2>/dev/null | awk '{print $3}' | grep -Fxq 'zed$entry$emit_wasi_start_bytes'; then
  objcopy --redefine-sym 'zed$entry$emit_wasi_start_bytes=emit_wasi_start_bytes' "$WORKDIR/dump.o"
fi

cat > "$WORKDIR/dump_drv.zed" << 'ZEOF'
PortCaps = [];

@foreign("c", "emit_wasi_start_bytes")
local emit_start: (n: int) -> [int];

local HEX = "0123456789abcdef";

local dump_hex(bs: [int]) -> int {
    if bs.len < 8 { return 2; }
    hex = loop i {
        initial .parts: [Utf8String] = [];
        while i < bs.len;
        b = bs[i] else #outOfBounds -> 0;
        hi = b div 16;
        lo = b mod 16;
        parts' = parts.push(HEX.slice(hi, hi + 1) ++ HEX.slice(lo, lo + 1));
    }.parts.concat("");
    _ = writeStdout(hex ++ "\n");
    0
}

main() -> int {
    if dump_hex(emit_start(1)) != 0 { return 1; }
    if dump_hex(emit_start(129)) != 0 { return 2; }
    if dump_hex(emit_start(1024)) != 0 { return 3; }
    0
}
ZEOF
"$ZEDC" emit-obj "$WORKDIR/dump_drv.zed" "$WORKDIR/dump_drv.o" >/dev/null
if command -v nm >/dev/null 2>&1 && command -v objcopy >/dev/null 2>&1 \
  && nm -g --defined-only "$WORKDIR/dump_drv.o" 2>/dev/null | awk '{print $3}' | grep -Fxq 'zed$entry$zed_main'; then
  objcopy --redefine-sym 'zed$entry$zed_main=zed_main' "$WORKDIR/dump_drv.o"
fi

WRAP_FLAGS=()
if command -v nm >/dev/null 2>&1 && nm -g --defined-only "$PURE_RT_ARCHIVE" 2>/dev/null \
  | awk '{print $3}' | grep -Fxq '__wrap___rt_sys_mmap'; then
  WRAP_FLAGS=(--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap)
fi

"$LD_BIN" -static -nostdlib --build-id=none -e _start "${WRAP_FLAGS[@]}" \
  "$PURE_START_OBJ" "$WORKDIR/dump_drv.o" "$WORKDIR/dump.o" \
  --start-group "$PURE_RT_ARCHIVE" --end-group -o "$WORKDIR/dump_bin"
chmod 0755 "$WORKDIR/dump_bin"

ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$WORKDIR/dump_bin" > "$WORKDIR/mods.hex"
node - "$WORKDIR/mods.hex" "$WORKDIR" << 'NODEEOF'
const fs = require("node:fs");
const path = require("node:path");
const lines = fs.readFileSync(process.argv[2], "utf8").split(/\r?\n/).map((s) => s.trim()).filter(Boolean);
if (lines.length !== 3) throw new Error(`expected 3 wasm modules, got ${lines.length}`);
const sizes = [1, 129, 1024];
for (let i = 0; i < 3; i += 1) {
  fs.writeFileSync(path.join(process.argv[3], `mod_${sizes[i]}.wasm`), Buffer.from(lines[i], "hex"));
}
NODEEOF

for N in 1 129 1024; do
  if command -v wasm-validate >/dev/null 2>&1; then
    wasm-validate "$WORKDIR/mod_${N}.wasm"
  fi
  "$WASMTIME" "$WORKDIR/mod_${N}.wasm" > "$WORKDIR/out_${N}.txt"
  node - "$N" "$WORKDIR/out_${N}.txt" << 'NODEEOF'
const fs = require("node:fs");
const n = Number(process.argv[2]);
const got = fs.readFileSync(process.argv[3]);
const exp = n === 1 ? Buffer.from("X") : Buffer.from("A".repeat(n - 1) + "\n");
if (!got.equals(exp)) {
  throw new Error(`banner len=${n}: got len=${got.length} exp len=${exp.length}`);
}
console.log(`PASS: wasmtime E369 banner len=${n} exact (${got.length} bytes, rc=0)`);
NODEEOF
done
