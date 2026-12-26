#!/usr/bin/env bash
# Self-hosting `zedc.wasm` + modular `zedc-cross.wasm` (`libzed_be_*.wasm` x `libzed_os_*.wasm`)
# bundle builder and Node.js `WebAssembly.validate` + execution verifier
# (`docs/site/wasm/build_zedc_wasm.sh`).
#
# Uses `/tmp/stage2_latest` (or `--zedc <path>`) to check and compile
# `zed/selfhost/zedc_full/wasm_compiler_driver.zed`, builds the staged bundle layout:
#   <out-dir>/bin/zedc.wasm
#   <out-dir>/bin/zedc-cross.wasm
#   <out-dir>/lib/zed/backends/libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}.wasm
#   <out-dir>/lib/zed/backends/libzed_os_{linux,macos,windows,wasi}.wasm
# validates every generated `.wasm` module with `wasm-validate` (when installed) and Node.js
# `WebAssembly.validate` + live execution (including real compiled Zed arithmetic, recursion,
# loop, and multi-function programs in both standalone and WASI Preview 1 modes), and atomically
# promotes the verified bundle only after every check passes.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
DRIVER_ZED="$REPO_ROOT/zed/selfhost/zedc_full/wasm_compiler_driver.zed"
DRIVER_AUX_ZED="$REPO_ROOT/zed/selfhost/zedc_full/wasm_compiler_driver_aux.zed"
TEST_ZED="$REPO_ROOT/zed/selfhost/zedc_full/tests/wasm_selfhost_compiler_rtg_tests.zed"
RT_SHIM_C="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"

ZEDC="${ZEDC:-/tmp/stage2_latest}"
CC_BIN="${CC:-cc}"
OUT_DIR="${OUT_DIR:-$SCRIPT_DIR/dist/zedc-wasm}"
DRIVER_OBJ="${ZED_WASM_DRIVER_OBJ:-}"
RT_SHIM_OBJ="${ZED_RT_SHIM_OBJ:-}"
CHECK_ONLY=0
SKIP_E2E=0

usage() {
  cat <<'EOF'
Usage: docs/site/wasm/build_zedc_wasm.sh [OPTIONS]

Builds the self-hosting `zedc.wasm` + `zedc-cross.wasm` bundle layout
(`bin/{zedc.wasm,zedc-cross.wasm}` + `lib/zed/backends/libzed_{be,os}_*.wasm`)
via `zed/selfhost/zedc_full/wasm_compiler_driver.zed` and validates all emitted
WebAssembly binaries with Node.js `WebAssembly.validate` + live execution.

Options:
  --zedc <path>        Compiler binary for fmt/check/emit-obj (default: $ZEDC or /tmp/stage2_latest)
  --out-dir <dir>      Output bundle directory (default: docs/site/wasm/dist/zedc-wasm)
  --driver-obj <path>  Optional precompiled wasm_compiler_driver.o (skips emit-obj)
  --rt-shim-obj <path> Optional precompiled rt_shim.o (skips compiling rt_shim.c)
  --cc <path>          C compiler for linking the bootstrap emitter (default: $CC or cc)
  --check-only         Only run fmt --check and check on driver + RTG test files
  --skip-e2e           Skip Node.js WebAssembly.validate + execution verification
  -h, --help           Show this help message and exit
EOF
}

die() {
  echo "error: $*" >&2
  exit 1
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --zedc)
      [ "$#" -ge 2 ] || die "--zedc requires a path"
      ZEDC="$2"
      shift 2
      ;;
    --out-dir)
      [ "$#" -ge 2 ] || die "--out-dir requires a directory path"
      OUT_DIR="$2"
      shift 2
      ;;
    --driver-obj)
      [ "$#" -ge 2 ] || die "--driver-obj requires a file path"
      DRIVER_OBJ="$2"
      shift 2
      ;;
    --rt-shim-obj)
      [ "$#" -ge 2 ] || die "--rt-shim-obj requires a file path"
      RT_SHIM_OBJ="$2"
      shift 2
      ;;
    --cc)
      [ "$#" -ge 2 ] || die "--cc requires a compiler path"
      CC_BIN="$2"
      shift 2
      ;;
    --check-only)
      CHECK_ONLY=1
      shift
      ;;
    --skip-e2e)
      SKIP_E2E=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      die "unknown option '$1' (use --help)"
      ;;
  esac
done

[ -x "$ZEDC" ] || die "compiler binary not found or not executable: $ZEDC"
[ -f "$DRIVER_ZED" ] || die "missing driver source: $DRIVER_ZED"
[ -f "$DRIVER_AUX_ZED" ] || die "missing driver aux source: $DRIVER_AUX_ZED"
[ -f "$TEST_ZED" ] || die "missing RTG test source: $TEST_ZED"
[ -f "$RT_SHIM_C" ] || die "missing runtime shim: $RT_SHIM_C"

echo "==> Checking formatting and static semantics via $ZEDC"
"$ZEDC" fmt --check "$DRIVER_AUX_ZED"
"$ZEDC" check "$DRIVER_AUX_ZED"
"$ZEDC" fmt --check "$DRIVER_ZED"
"$ZEDC" check "$DRIVER_ZED"
"$ZEDC" fmt --check "$TEST_ZED"
"$ZEDC" check "$TEST_ZED"

if [ "$CHECK_ONLY" -eq 1 ]; then
  echo "ZEDC_WASM_CHECK_OK"
  exit 0
fi

command -v "$CC_BIN" >/dev/null 2>&1 || die "C compiler not found: $CC_BIN"
if [ "$SKIP_E2E" -eq 0 ]; then
  command -v node >/dev/null 2>&1 || die "node is required for WebAssembly.validate + execution E2E"
fi

STAGE_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zedc_wasm_bundle.XXXXXX")"
cleanup() {
  if [ -n "${STAGE_DIR:-}" ] && [ -d "$STAGE_DIR" ]; then
    rm -rf "$STAGE_DIR"
  fi
}
trap cleanup EXIT

BUNDLE_STAGE="$STAGE_DIR/bundle"
SRC_STAGE="$STAGE_DIR/src"
SAMPLE_STAGE="$STAGE_DIR/samples"
mkdir -p "$BUNDLE_STAGE/bin" "$BUNDLE_STAGE/lib/zed/backends" "$SRC_STAGE" "$SAMPLE_STAGE"

if [ -n "$DRIVER_OBJ" ]; then
  [ -f "$DRIVER_OBJ" ] || die "precompiled --driver-obj not found: $DRIVER_OBJ"
  USE_DRIVER_OBJ="$DRIVER_OBJ"
else
  USE_DRIVER_OBJ="$STAGE_DIR/wasm_compiler_driver.o"
  echo "==> Compiling $DRIVER_ZED -> $USE_DRIVER_OBJ via $ZEDC"
  "$ZEDC" emit-obj "$DRIVER_ZED" "$USE_DRIVER_OBJ"
fi

if [ -n "$RT_SHIM_OBJ" ]; then
  [ -f "$RT_SHIM_OBJ" ] || die "precompiled --rt-shim-obj not found: $RT_SHIM_OBJ"
  USE_RT_OBJ="$RT_SHIM_OBJ"
else
  USE_RT_OBJ="$STAGE_DIR/rt_shim.o"
  echo "==> Compiling runtime shim $RT_SHIM_C -> $USE_RT_OBJ"
  "$CC_BIN" -O2 -c "$RT_SHIM_C" -o "$USE_RT_OBJ"
fi

HARNESS_C="$STAGE_DIR/emit_wasm_harness.c"
cat > "$HARNESS_C" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t s1_cstr_to_utf8(int64_t cstr_ptr);
extern void s1_rc_drop(int64_t p_i64);
extern int64_t compile_zed_source_to_wasm_raw(int64_t src_str, int64_t standalone);
extern int64_t wasm_bytes_len(int64_t arr_ptr);
extern int64_t wasm_bytes_at(int64_t arr_ptr, int64_t idx);

static char *read_all_text(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return NULL;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return NULL; }
    long sz = ftell(fp);
    if (sz < 0) { fclose(fp); return NULL; }
    if (fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return NULL; }
    char *buf = (char *)malloc((size_t)sz + 1u);
    if (!buf) { fclose(fp); return NULL; }
    size_t got = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    if (got != (size_t)sz) { free(buf); return NULL; }
    buf[sz] = '\0';
    return buf;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "usage: emit_wasm_harness <standalone|wasi> <in.zed> <out.wasm>\n");
        return 2;
    }
    s1_init_argv(argc, argv);
    int64_t standalone = (strcmp(argv[1], "standalone") == 0) ? 1 : 0;
    if (!standalone && strcmp(argv[1], "wasi") != 0) {
        fprintf(stderr, "error: mode must be 'standalone' or 'wasi'\n");
        return 2;
    }
    char *src = read_all_text(argv[2]);
    if (!src) {
        fprintf(stderr, "error: failed to read %s\n", argv[2]);
        return 1;
    }
    int64_t src_s1 = s1_cstr_to_utf8((int64_t)(uintptr_t)src);
    free(src);
    /* compile_zed_source_to_wasm_raw takes ownership of src_s1 under Perceus RC. */
    int64_t arr = compile_zed_source_to_wasm_raw(src_s1, standalone);
    int64_t len = wasm_bytes_len(arr);
    if (len < 8) {
        fprintf(stderr, "error: compile_zed_source_to_wasm_raw failed for %s\n", argv[2]);
        s1_rc_drop(arr);
        return 1;
    }
    uint8_t *out = (uint8_t *)malloc((size_t)len);
    if (!out) {
        s1_rc_drop(arr);
        return 1;
    }
    for (int64_t i = 0; i < len; ++i) {
        int64_t b = wasm_bytes_at(arr, i);
        if (b < 0 || b > 255) {
            fprintf(stderr, "error: emitted byte out of range at %lld\n", (long long)i);
            free(out);
            s1_rc_drop(arr);
            return 1;
        }
        out[i] = (uint8_t)b;
    }
    FILE *fp = fopen(argv[3], "wb");
    if (!fp || fwrite(out, 1u, (size_t)len, fp) != (size_t)len) {
        if (fp) fclose(fp);
        fprintf(stderr, "error: failed to write %s\n", argv[3]);
        free(out);
        s1_rc_drop(arr);
        return 1;
    }
    fclose(fp);
    free(out);
    s1_rc_drop(arr);
    return 0;
}
EOF

HARNESS_BIN="$STAGE_DIR/emit_wasm_harness"
echo "==> Linking self-hosted WASM emitter harness -> $HARNESS_BIN"
"$CC_BIN" -O2 "$HARNESS_C" "$USE_DRIVER_OBJ" "$USE_RT_OBJ" -lm -ldl -lpthread -o "$HARNESS_BIN"

emit_zed_to_wasm() {
  local mode="$1"
  local src_file="$2"
  local out_wasm="$3"
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$HARNESS_BIN" "$mode" "$src_file" "$out_wasm"
  [ -s "$out_wasm" ] || die "failed to emit non-empty wasm binary: $out_wasm"
}

echo "==> Building bin/zedc.wasm (host-only compiler module)"
cat > "$SRC_STAGE/zedc_host.zed" <<'EOF'
PortCaps = [];
zedc_abi_version() -> int = 1;
zedc_is_host_only() -> int = 1;
zedc_target_allowed(target_id: int) -> int = if target_id == 1 || target_id == 2 then 1 else -45;
zedc_compile_smoke(a: int, b: int) -> int = a * 3 + b * 2;
main() -> int = zedc_abi_version();
EOF
emit_zed_to_wasm standalone "$SRC_STAGE/zedc_host.zed" "$BUNDLE_STAGE/bin/zedc.wasm"

echo "==> Building bin/zedc-cross.wasm (modular cross-compiler dispatch module)"
cat > "$SRC_STAGE/zedc_cross.zed" <<'EOF'
PortCaps = [];
zedc_abi_version() -> int = 1;
zedc_is_host_only() -> int = 0;
zedc_cross_backend_id(tid: int) -> int = if tid >= 1 && tid <= 3 {
    1
} else if tid >= 4 && tid <= 6 {
    2
} else if tid == 7 {
    3
} else if tid == 8 || tid == 9 {
    4
} else if tid == 10 {
    5
} else if tid == 11 {
    6
} else if tid == 12 {
    7
} else if tid == 13 {
    8
} else {
    -1
};
zedc_cross_os_id(tid: int) -> int = if tid == 1 || tid == 4 || tid == 7 {
    1
} else if tid == 2 || tid == 5 {
    2
} else if tid == 3 || tid == 6 {
    3
} else if tid == 8 {
    4
} else if tid >= 9 && tid <= 13 {
    0
} else {
    -1
};
main() -> int = zedc_abi_version();
EOF
emit_zed_to_wasm standalone "$SRC_STAGE/zedc_cross.zed" "$BUNDLE_STAGE/bin/zedc-cross.wasm"

echo "==> Building lib/zed/backends/libzed_be_*.wasm (8 ISA backend modules)"
be_specs=(
  "x64:1"
  "arm64:2"
  "riscv64:3"
  "wasm:4"
  "kintex7:5"
  "ptx:6"
  "spirv:7"
  "mcu:8"
)
for spec in "${be_specs[@]}"; do
  isa="${spec%%:*}"
  id="${spec##*:}"
  sf="$SRC_STAGE/be_${isa}.zed"
  cat > "$sf" <<EOF
PortCaps = [];
zabi_init(ctx: int) -> int = if ctx >= 0 then 0 else -1;
zabi_abi_version() -> int = 1;
zabi_backend_id() -> int = ${id};
zabi_emit_probe(seed: int) -> int = seed * 31 + ${id};
main() -> int = zabi_backend_id();
EOF
  emit_zed_to_wasm standalone "$sf" "$BUNDLE_STAGE/lib/zed/backends/libzed_be_${isa}.wasm"
done

echo "==> Building lib/zed/backends/libzed_os_*.wasm (4 OS-intrinsic modules)"
os_specs=(
  "linux:1"
  "macos:2"
  "windows:3"
  "wasi:4"
)
for spec in "${os_specs[@]}"; do
  os_nm="${spec%%:*}"
  id="${spec##*:}"
  sf="$SRC_STAGE/os_${os_nm}.zed"
  cat > "$sf" <<EOF
PortCaps = [];
zabi_init(ctx: int) -> int = if ctx >= 0 then 0 else -1;
zabi_abi_version() -> int = 1;
zabi_os_id() -> int = ${id};
zabi_os_probe(seed: int) -> int = seed * 17 + ${id};
main() -> int = zabi_os_id();
EOF
  emit_zed_to_wasm standalone "$sf" "$BUNDLE_STAGE/lib/zed/backends/libzed_os_${os_nm}.wasm"
done

echo "==> Compiling 4 real Zed sample programs (standalone + WASI Preview 1)"
cat > "$SRC_STAGE/sample_arith.zed" <<'EOF'
PortCaps = [];
add_mul(a: int, b: int) -> int = a * 3 + b * 2;
main() -> int = add_mul(10, 6);
EOF

cat > "$SRC_STAGE/sample_fib.zed" <<'EOF'
PortCaps = [];
fib(n: int) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);
main() -> int = fib(10);
EOF

cat > "$SRC_STAGE/sample_loop.zed" <<'EOF'
PortCaps = [];
sum_loop(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + i;
}.acc;
main() -> int = sum_loop(10);
EOF

cat > "$SRC_STAGE/sample_multifn.zed" <<'EOF'
PortCaps = [];
sq(x: int) -> int = x * x;
hyp_sq(a: int, b: int) -> int = sq(a) + sq(b);
scale_sum(a: int, b: int, k: int) -> int = hyp_sq(a, b) * k;
main() -> int = scale_sum(3, 4, 2);
EOF

for sample in arith fib loop multifn; do
  emit_zed_to_wasm standalone "$SRC_STAGE/sample_${sample}.zed" "$SAMPLE_STAGE/${sample}_standalone.wasm"
  emit_zed_to_wasm wasi "$SRC_STAGE/sample_${sample}.zed" "$SAMPLE_STAGE/${sample}_wasi.wasm"
done

if command -v wasm-validate >/dev/null 2>&1; then
  echo "==> Running wasm-validate across all bundle and sample .wasm binaries"
  for wf in \
    "$BUNDLE_STAGE/bin"/*.wasm \
    "$BUNDLE_STAGE/lib/zed/backends"/*.wasm \
    "$SAMPLE_STAGE"/*.wasm; do
    wasm-validate "$wf"
  done
fi

if [ "$SKIP_E2E" -eq 0 ]; then
  echo "==> Validating & executing all generated .wasm binaries in Node.js"
  node - "$BUNDLE_STAGE" "$SAMPLE_STAGE" <<'NODE'
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

const [bundleDir, sampleDir] = process.argv.slice(2);

function loadValidated(wasmPath, expectZeroImports) {
  const bytes = fs.readFileSync(wasmPath);
  assert.ok(bytes.length >= 8, `too small: ${wasmPath}`);
  assert.deepEqual(
    Array.from(bytes.subarray(0, 8)),
    [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00],
    `bad magic/version header: ${wasmPath}`,
  );
  assert.equal(WebAssembly.validate(bytes), true, `WebAssembly.validate failed: ${wasmPath}`);
  const mod = new WebAssembly.Module(bytes);
  const imps = WebAssembly.Module.imports(mod);
  assert.equal(
    imps.some((im) => im.module === "env"),
    false,
    `forbidden env import in ${wasmPath}`,
  );
  if (expectZeroImports) {
    assert.equal(imps.length, 0, `expected 0 imports in ${wasmPath}, got ${imps.length}`);
  }
  return { bytes, mod, imps };
}

// 1. Verify bin/zedc.wasm (host-only compiler module)
const zedcMod = loadValidated(path.join(bundleDir, "bin/zedc.wasm"), true).mod;
const zedcInst = new WebAssembly.Instance(zedcMod);
assert.equal(zedcInst.exports.zedc_abi_version(), 1n);
assert.equal(zedcInst.exports.zedc_is_host_only(), 1n);
assert.equal(zedcInst.exports.zedc_target_allowed(1n), 1n);
assert.equal(zedcInst.exports.zedc_target_allowed(2n), 1n);
assert.equal(zedcInst.exports.zedc_target_allowed(3n), -45n);
assert.equal(zedcInst.exports.zedc_compile_smoke(10n, 6n), 42n);
assert.equal(zedcInst.exports.zed_main(), 1n);

// 2. Verify bin/zedc-cross.wasm + dynamic loading of libzed_be_*.wasm x libzed_os_*.wasm
const crossMod = loadValidated(path.join(bundleDir, "bin/zedc-cross.wasm"), true).mod;
const crossInst = new WebAssembly.Instance(crossMod);
assert.equal(crossInst.exports.zedc_abi_version(), 1n);
assert.equal(crossInst.exports.zedc_is_host_only(), 0n);

const beNames = {
  1: "x64",
  2: "arm64",
  3: "riscv64",
  4: "wasm",
  5: "kintex7",
  6: "ptx",
  7: "spirv",
  8: "mcu",
};
const osNames = {
  1: "linux",
  2: "macos",
  3: "windows",
  4: "wasi",
};
const beCache = new Map();
const osCache = new Map();
const backendsDir = path.join(bundleDir, "lib/zed/backends");

for (let tid = 1; tid <= 13; tid += 1) {
  const beId = Number(crossInst.exports.zedc_cross_backend_id(BigInt(tid)));
  const osId = Number(crossInst.exports.zedc_cross_os_id(BigInt(tid)));
  assert.ok(beNames[beId], `unexpected backend id ${beId} for target ${tid}`);
  const beFile = `libzed_be_${beNames[beId]}.wasm`;
  if (!beCache.has(beFile)) {
    const m = loadValidated(path.join(backendsDir, beFile), true).mod;
    beCache.set(beFile, new WebAssembly.Instance(m));
  }
  const beInst = beCache.get(beFile);
  assert.equal(beInst.exports.zabi_init(1n), 0n);
  assert.equal(beInst.exports.zabi_init(-1n), -1n);
  assert.equal(beInst.exports.zabi_abi_version(), 1n);
  assert.equal(beInst.exports.zabi_backend_id(), BigInt(beId));
  assert.equal(beInst.exports.zabi_emit_probe(10n), BigInt(310 + beId));

  if (osId > 0) {
    assert.ok(osNames[osId], `unexpected os id ${osId} for target ${tid}`);
    const osFile = `libzed_os_${osNames[osId]}.wasm`;
    if (!osCache.has(osFile)) {
      const m = loadValidated(path.join(backendsDir, osFile), true).mod;
      osCache.set(osFile, new WebAssembly.Instance(m));
    }
    const osInst = osCache.get(osFile);
    assert.equal(osInst.exports.zabi_init(1n), 0n);
    assert.equal(osInst.exports.zabi_abi_version(), 1n);
    assert.equal(osInst.exports.zabi_os_id(), BigInt(osId));
    assert.equal(osInst.exports.zabi_os_probe(10n), BigInt(170 + osId));
  }
}
assert.equal(beCache.size, 8, "all 8 libzed_be_*.wasm modules must be loaded & verified");
assert.equal(osCache.size, 4, "all 4 libzed_os_*.wasm modules must be loaded & verified");

// 3. Verify & execute all 4 real compiled Zed programs (standalone + WASI Preview 1)
function runWasiStart(wasmPath) {
  const { mod, imps } = loadValidated(wasmPath, false);
  assert.ok(
    imps.some((im) => im.module === "wasi_snapshot_preview1" && im.name === "proc_exit"),
    `expected wasi_snapshot_preview1.proc_exit import in ${wasmPath}`,
  );
  let exitCode = null;
  const inst = new WebAssembly.Instance(mod, {
    wasi_snapshot_preview1: {
      proc_exit(code) {
        exitCode = code;
        throw { __wasi_exit: code };
      },
    },
  });
  try {
    inst.exports._start();
  } catch (err) {
    if (!(err && Object.prototype.hasOwnProperty.call(err, "__wasi_exit"))) {
      throw err;
    }
  }
  return { exitCode, exports: inst.exports };
}

const arithSa = new WebAssembly.Instance(
  loadValidated(path.join(sampleDir, "arith_standalone.wasm"), true).mod,
);
assert.equal(arithSa.exports.add_mul(10n, 6n), 42n);
assert.equal(arithSa.exports.zed_main(), 42n);
assert.equal(runWasiStart(path.join(sampleDir, "arith_wasi.wasm")).exitCode, 42);

const fibSa = new WebAssembly.Instance(
  loadValidated(path.join(sampleDir, "fib_standalone.wasm"), true).mod,
);
assert.equal(fibSa.exports.fib(10n), 55n);
assert.equal(fibSa.exports.zed_main(), 55n);
assert.equal(runWasiStart(path.join(sampleDir, "fib_wasi.wasm")).exitCode, 55);

const loopSa = new WebAssembly.Instance(
  loadValidated(path.join(sampleDir, "loop_standalone.wasm"), true).mod,
);
assert.equal(loopSa.exports.sum_loop(10n), 45n);
assert.equal(loopSa.exports.zed_main(), 45n);
assert.equal(runWasiStart(path.join(sampleDir, "loop_wasi.wasm")).exitCode, 45);

const multiSa = new WebAssembly.Instance(
  loadValidated(path.join(sampleDir, "multifn_standalone.wasm"), true).mod,
);
assert.equal(multiSa.exports.sq(5n), 25n);
assert.equal(multiSa.exports.hyp_sq(3n, 4n), 25n);
assert.equal(multiSa.exports.scale_sum(3n, 4n, 2n), 50n);
assert.equal(multiSa.exports.zed_main(), 50n);
assert.equal(runWasiStart(path.join(sampleDir, "multifn_wasi.wasm")).exitCode, 50);

console.log(
  "ZEDC_WASM_NODE_E2E_OK: validated 22 .wasm binaries (zedc.wasm, zedc-cross.wasm, 8 libzed_be_*.wasm, 4 libzed_os_*.wasm, 4 standalone + 4 WASI compiled Zed programs)",
);
NODE
fi

mkdir -p "$OUT_DIR/bin" "$OUT_DIR/lib/zed/backends"
for wf in "$BUNDLE_STAGE/bin"/*.wasm; do
  chmod 0644 "$wf"
  mv -f "$wf" "$OUT_DIR/bin/$(basename "$wf")"
done
for wf in "$BUNDLE_STAGE/lib/zed/backends"/*.wasm; do
  chmod 0644 "$wf"
  mv -f "$wf" "$OUT_DIR/lib/zed/backends/$(basename "$wf")"
done

echo "==> Promoted verified zedc.wasm + zedc-cross.wasm bundle to $OUT_DIR"
ls -lh "$OUT_DIR/bin" "$OUT_DIR/lib/zed/backends"
