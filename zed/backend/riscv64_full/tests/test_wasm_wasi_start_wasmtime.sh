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
ZEDC="${ZEDC:-/tmp/stage2_latest}"
WORKDIR="$(mktemp -d /tmp/w157_18_wasmtime.XXXXXX)"
trap 'rm -rf "$WORKDIR"' EXIT

"$ZEDC" emit-obj "$REPO_ROOT/zed/backend/riscv64_full/tests/w145_23_wasm_start_dump.zed" "$WORKDIR/dump.o" >/dev/null
cc -O2 -c "$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c" -o "$WORKDIR/rt.o"
cat > "$WORKDIR/dump_main.c" << 'CEOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef struct S1Arr { int64_t len; int64_t cap; int64_t *data; } S1Arr;
extern void s1_init_argv(int argc, char **argv);
extern int64_t emit_wasi_start_bytes(int64_t n);
extern void s1_rc_drop(int64_t p);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t n = (argc > 1) ? strtoll(argv[1], NULL, 10) : 1;
    int64_t p = emit_wasi_start_bytes(n);
    const S1Arr *a = (const S1Arr *)(uintptr_t)p;
    if (!a || a->len <= 0) return 2;
    for (int64_t i = 0; i < a->len; i++) {
        fputc((int)(a->data[i] & 0xFF), stdout);
    }
    s1_rc_drop(p);
    return 0;
}
CEOF
cc -O2 "$WORKDIR/dump.o" "$WORKDIR/rt.o" "$WORKDIR/dump_main.c" -lm -lpthread -ldl -o "$WORKDIR/dump_bin"

for N in 1 129 1024; do
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$WORKDIR/dump_bin" "$N" > "$WORKDIR/mod_${N}.wasm"
  "$WASMTIME" "$WORKDIR/mod_${N}.wasm" > "$WORKDIR/out_${N}.txt"
  python3 - "$N" "$WORKDIR/out_${N}.txt" << 'PYEOF'
import sys
n = int(sys.argv[1])
got = open(sys.argv[2], "rb").read()
exp = b"X" if n == 1 else (b"A" * (n - 1) + b"\n")
assert got == exp, f"banner len={n}: got len={len(got)} exp len={len(exp)}"
print(f"PASS: wasmtime E369 banner len={n} exact ({len(got)} bytes, rc=0)")
PYEOF
done
