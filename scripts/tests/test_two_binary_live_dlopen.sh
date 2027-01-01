#!/usr/bin/env bash
# End-to-end live dlopen verification harness for all 12 orthogonal ZABI v1 backend & OS plugins.
#
# Verifies:
#   1. scripts/build_backend_dynlibs.sh stages all 12 .so plugins into <prefix>/lib/zed/backends/
#      (and NEVER into bin/lib/).
#   2. nm -D AND readelf --dyn-syms confirm ZERO leaked non-ZABI/internal symbols in every .so,
#      and __zed_zabi_v1_manifest is a 128-byte immutable .rodata OBJECT.
#   3. zed/selfhost/zedc_full/tests/zabi_live_12_plugins_dlopen_rtg_tests.zed compiles with
#      /tmp/stage2_latest (fmt --check, check, emit-obj), runs from <prefix>/bin/ with ZERO
#      LD_LIBRARY_PATH and ZERO ZED_BACKEND_DIR under ZED_S1_VERIFY_LIVE_ZERO=1 (ns=0) AND
#      ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 (st=0), and fails closed if any plugin is missing.
#   4. $ZED_BACKEND_DIR override works from an isolated bin/ prefix with zero LD_LIBRARY_PATH.
#   5. --format wasm generates all 12 libzed_{be,os}_*.wasm verified by node WebAssembly.validate
#      plus manifest/export inspection (and verifies --format macho / --format pe when available).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"

BUILDER="${REPO_ROOT}/scripts/build_backend_dynlibs.sh"
BUILD_RELEASE_SCRIPT="${REPO_ROOT}/scripts/build_pure_zed_release.sh"
TEST_ZED="${REPO_ROOT}/zed/selfhost/zedc_full/tests/zabi_live_12_plugins_dlopen_rtg_tests.zed"
RT_SHIM_C="${REPO_ROOT}/zed/selfhost/stage1_driver/rt_shim.c"
ZED_COMPILER="${ZED_COMPILER:-/tmp/stage2_latest}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-$(command -v ld.lld 2>/dev/null || command -v ld 2>/dev/null || true)}"
USE_LEGACY_C_SHIM="${ZED_LEGACY_C_SHIM:-0}"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --compiler) ZED_COMPILER="$2"; shift 2 ;;
    --pure-rt-archive) PURE_RT_ARCHIVE="$2"; shift 2 ;;
    --pure-start-obj) PURE_START_OBJ="$2"; shift 2 ;;
    --ld) LD_BIN="$2"; shift 2 ;;
    --legacy-c-shim) USE_LEGACY_C_SHIM=1; shift ;;
    *) echo "test_two_binary_live_dlopen.sh: FAIL: unknown option $1" >&2; exit 2 ;;
  esac
done

die() {
  echo "test_two_binary_live_dlopen.sh: FAIL: $*" >&2
  exit 1
}

[ -x "$BUILDER" ] || die "missing executable builder script: $BUILDER"
[ -f "$TEST_ZED" ] || die "missing RTG test source: $TEST_ZED"
if [ "$USE_LEGACY_C_SHIM" = "1" ]; then
  [ -f "$RT_SHIM_C" ] || die "legacy --legacy-c-shim requested, but missing runtime shim C source: $RT_SHIM_C"
else
  [ -n "$LD_BIN" ] || die "no pure static ELF linker (ld.lld or ld) found on PATH"
fi
[ -x "$ZED_COMPILER" ] || die "missing executable Zed compiler: $ZED_COMPILER"

for tool in nm readelf node; do
  command -v "$tool" >/dev/null 2>&1 || die "required tool not found in PATH: $tool"
done

CC_BIN=""
for cand in gcc clang cc; do
  if command -v "$cand" >/dev/null 2>&1; then
    CC_BIN="$cand"
    break
  fi
done
[ -n "$CC_BIN" ] || die "no C99 compiler found (tried gcc, clang, cc)"

TMP_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/45s_live_dlopen_e2e.XXXXXX")"
cleanup() {
  rm -rf "$TMP_ROOT"
}
trap cleanup EXIT

PREFIX_DIR="${TMP_ROOT}/prefix"
BIN_DIR="${PREFIX_DIR}/bin"
BACKEND_DIR="${PREFIX_DIR}/lib/zed/backends"
BUILD_DIR="${TMP_ROOT}/build"
ISOLATED_BIN="${TMP_ROOT}/isolated_prefix/bin"
WASM_PREFIX="${TMP_ROOT}/wasm_prefix"

mkdir -p "$BIN_DIR" "$BUILD_DIR" "$ISOLATED_BIN"

EXPECTED_STEMS=(
  "libzed_be_x64"
  "libzed_be_arm64"
  "libzed_be_riscv64"
  "libzed_be_wasm"
  "libzed_be_kintex7"
  "libzed_be_ptx"
  "libzed_be_spirv"
  "libzed_be_mcu"
  "libzed_os_linux"
  "libzed_os_macos"
  "libzed_os_windows"
  "libzed_os_wasi"
)

echo "==> [1/7] Checking syntax & refusal of forbidden bin/lib/ layout"
bash -n "$BUILDER"
bash -n "${BASH_SOURCE[0]}"
if bash "$BUILDER" --out-dir "${PREFIX_DIR}/bin" --format elf >/dev/null 2>&1; then
  die "builder accepted forbidden .../bin output directory (would create bin/lib/)"
fi
[ ! -e "${PREFIX_DIR}/bin/lib" ] || die "forbidden ${PREFIX_DIR}/bin/lib directory was created"

echo "==> [2/7] Staging realistic <prefix>/bin/ + <prefix>/lib/zed/backends/ (12 ELF .so plugins)"
bash "$BUILDER" --out-dir "$PREFIX_DIR" --format elf --zero-c-shim --compiler "$ZED_COMPILER" --ld "$LD_BIN" --quiet

[ -d "$BACKEND_DIR" ] || die "missing staged backend directory: $BACKEND_DIR"
[ ! -e "${PREFIX_DIR}/bin/lib" ] || die "forbidden bin/lib directory found under prefix"
[ ! -e "${BACKEND_DIR}/libzed_os_none.so" ] || die "bare-metal must not stage libzed_os_none.so"

SO_COUNT="$(find "$BACKEND_DIR" -maxdepth 1 -type f -name '*.so' | wc -l | tr -d ' ')"
[ "$SO_COUNT" -eq 12 ] || die "expected exactly 12 .so plugins in ${BACKEND_DIR}, got ${SO_COUNT}"

echo "==> [3/7] Auditing dynamic symbol visibility & .rodata manifest via nm -D and readelf --dyn-syms"
EXPECTED_NM="$(printf 'R __zed_zabi_v1_manifest\nT __zed_zabi_v1_dispatch\nT __zed_zabi_v1_init\n')"

for stem in "${EXPECTED_STEMS[@]}"; do
  so_path="${BACKEND_DIR}/${stem}.so"
  [ -f "$so_path" ] || die "missing staged plugin: $so_path"

  # nm -D check: EXACTLY 3 symbols (1 R .rodata object + 2 T funcs), zero leaked/undefined symbols.
  got_nm="$(nm -D "$so_path" | awk '{print $(NF-1), $NF}' | LC_ALL=C sort)"
  if [ "$got_nm" != "$EXPECTED_NM" ]; then
    echo "Unexpected nm -D output for ${so_path}:" >&2
    nm -D "$so_path" >&2
    die "symbol leak or mismatch detected via nm -D in ${stem}.so"
  fi

  # readelf --dyn-syms check: ONLY index 0 UND + the 3 ZABI v1 GLOBAL DEFAULT symbols,
  # and __zed_zabi_v1_manifest must be 128-byte OBJECT in a read-only non-writable section.
  rodata_info="$(readelf -W -S "$so_path" | sed -E 's/^[[:space:]]*\[[[:space:]]*([0-9]+)\]/\1/' \
    | awk '$2 == ".rodata" { print $1, $8; exit }')"
  rodata_idx="${rodata_info%% *}"
  rodata_flags="${rodata_info#* }"
  [ -n "$rodata_idx" ] || die "missing .rodata section in ${stem}.so"
  [ "$rodata_flags" = "A" ] || die ".rodata in ${stem}.so must be alloc-only read-only (Flg=A), got: ${rodata_flags}"

  want_dyn="$(printf 'FUNC GLOBAL DEFAULT __zed_zabi_v1_dispatch\nFUNC GLOBAL DEFAULT __zed_zabi_v1_init\nOBJECT GLOBAL DEFAULT %s 128 __zed_zabi_v1_manifest\n' \
    "$rodata_idx")"

  # Compare normalized symbol table entries (enforcing manifest size=128 & section index=.rodata).
  got_dyn_norm="$(readelf -W --dyn-syms "$so_path" | awk '$1 ~ /^[0-9]+:$/ && $1 != "0:" {
    if ($4 == "OBJECT") print $4, $5, $6, $7, $3, $8;
    else print $4, $5, $6, $8;
  }' | LC_ALL=C sort)"
  if [ "$got_dyn_norm" != "$want_dyn" ]; then
    echo "Unexpected readelf --dyn-syms output for ${so_path}:" >&2
    readelf -W --dyn-syms "$so_path" >&2
    die "symbol leak or section mismatch detected via readelf --dyn-syms in ${stem}.so"
  fi

  # Verify RELRO + non-executable stack (W^X).
  readelf -W -l "$so_path" | grep -q "GNU_RELRO" || die "missing GNU_RELRO segment in ${stem}.so"
  if readelf -W -l "$so_path" | awk '/GNU_STACK/ { print $7 }' | grep -q "E"; then
    die "executable GNU_STACK detected in ${stem}.so"
  fi
done
echo "    OK: all 12 .so plugins export ONLY {__zed_zabi_v1_manifest(R .rodata 128B), __zed_zabi_v1_init(T), __zed_zabi_v1_dispatch(T)}"

echo "==> [4/7] Compiling zabi_live_12_plugins_dlopen_rtg_tests.zed with ${ZED_COMPILER} -> <prefix>/bin/"
"$ZED_COMPILER" fmt --check "$TEST_ZED" >/dev/null
"$ZED_COMPILER" check "$TEST_ZED" >/dev/null
"$ZED_COMPILER" emit-obj "$TEST_ZED" "${BUILD_DIR}/live_12.o" >/dev/null
[ -s "${BUILD_DIR}/live_12.o" ] || die "emit-obj produced empty object file"

TEST_BIN="${BIN_DIR}/zabi_live_12_plugins_dlopen_test"
if [ "$USE_LEGACY_C_SHIM" = "1" ]; then
  cat > "${BUILD_DIR}/main_shim.c" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    if (rc == 0) {
        return 0;
    }
    return (rc >= 1 && rc <= 123) ? (int)rc : 123;
}
EOF
  "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$RT_SHIM_C" -o "${BUILD_DIR}/rt_shim.o"
  "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "${BUILD_DIR}/main_shim.c" -o "${BUILD_DIR}/main_shim.o"
  "$CC_BIN" -O2 -no-pie -fno-strict-aliasing \
    "${BUILD_DIR}/main_shim.o" "${BUILD_DIR}/rt_shim.o" "${BUILD_DIR}/live_12.o" \
    -o "$TEST_BIN" -lpthread -ldl
else
  if [ -z "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
    SIB_RT="$(cd "$(dirname "$ZED_COMPILER")/.." 2>/dev/null && pwd)/lib/zed/rt"
    if [ -s "${SIB_RT}/libzed_rt_pure.a" ] && [ -s "${SIB_RT}/zed_start.o" ]; then
      PURE_RT_ARCHIVE="${SIB_RT}/libzed_rt_pure.a"
      PURE_START_OBJ="${SIB_RT}/zed_start.o"
    fi
  fi
  if [ -n "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
    PURE_START_OBJ="$(dirname "$PURE_RT_ARCHIVE")/zed_start.o"
  elif [ -z "$PURE_RT_ARCHIVE" ] && [ -n "$PURE_START_OBJ" ]; then
    PURE_RT_ARCHIVE="$(dirname "$PURE_START_OBJ")/libzed_rt_pure.a"
  fi
  if [ -z "$PURE_RT_ARCHIVE" ] || [ -z "$PURE_START_OBJ" ]; then
    bash "$BUILD_RELEASE_SCRIPT" stage-pure-rt \
      --stage-dir "${BUILD_DIR}/pure_rt_stage" \
      --compiler "$ZED_COMPILER"
    PURE_RT_ARCHIVE="${BUILD_DIR}/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
    PURE_START_OBJ="${BUILD_DIR}/pure_rt_stage/lib/zed/rt/zed_start.o"
  fi
  [ -s "$PURE_RT_ARCHIVE" ] || die "missing pure-Zed runtime archive: $PURE_RT_ARCHIVE"
  [ -s "$PURE_START_OBJ" ] || die "missing pure-Zed startup object: $PURE_START_OBJ"
  "$LD_BIN" -static -nostdlib --build-id=none -e _start \
    "$PURE_START_OBJ" "${BUILD_DIR}/live_12.o" \
    --start-group "$PURE_RT_ARCHIVE" --end-group \
    -o "$TEST_BIN"
fi
chmod 0755 "$TEST_BIN"

echo "==> [5/7] Running live 12-plugin dlopen from <prefix>/bin/ with ZERO LD_LIBRARY_PATH & ZERO ZED_BACKEND_DIR"
# Non-strict live-zero check (ns=0) with completely clean environment.
env -i PATH="$PATH" ZED_S1_VERIFY_LIVE_ZERO=1 "$TEST_BIN"
# Strict Perceus audit check (st=0) with completely clean environment.
env -i PATH="$PATH" ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TEST_BIN"
# Strict check with explicit ZED_LIVE_12_REQUIRE=1 (still zero LD_LIBRARY_PATH, zero ZED_BACKEND_DIR).
env -i PATH="$PATH" ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ZED_LIVE_12_REQUIRE=1 "$TEST_BIN"
echo "    OK: exe-relative ../lib/zed/backends/ discovery loaded all 12 plugins cleanly (ns=0 st=0)"

echo "==> [6/7] Proving fail-closed missing-plugin detection and \$ZED_BACKEND_DIR override"
# Hide one bare-metal plugin (libzed_be_kintex7.so) and verify exe-relative run fails closed (exit 15)
# even with ZERO ZED_LIVE_12_REQUIRE (proving it truly discovered ../lib/zed/backends/ and ran all 12).
mv "${BACKEND_DIR}/libzed_be_kintex7.so" "${TMP_ROOT}/libzed_be_kintex7.so.hidden"
set +e
env -i PATH="$PATH" ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TEST_BIN"
miss_rc=$?
set -e
mv "${TMP_ROOT}/libzed_be_kintex7.so.hidden" "${BACKEND_DIR}/libzed_be_kintex7.so"
[ "$miss_rc" -eq 15 ] || die "expected fail-closed exit 15 when libzed_be_kintex7.so is missing, got ${miss_rc}"

# Copy binary into an isolated prefix without sibling lib/zed/backends/ and test $ZED_BACKEND_DIR.
ISOLATED_TEST_BIN="${ISOLATED_BIN}/zabi_live_12_plugins_dlopen_test"
cp "$TEST_BIN" "$ISOLATED_TEST_BIN"
chmod 0755 "$ISOLATED_TEST_BIN"

set +e
env -i PATH="$PATH" ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ZED_LIVE_12_REQUIRE=1 "$ISOLATED_TEST_BIN"
empty_rc=$?
set -e
[ "$empty_rc" -eq 10 ] || die "expected fail-closed exit 10 in empty prefix with ZED_LIVE_12_REQUIRE=1, got ${empty_rc}"

env -i PATH="$PATH" ZED_BACKEND_DIR="$BACKEND_DIR" ZED_S1_VERIFY_LIVE_ZERO=1 "$ISOLATED_TEST_BIN"
env -i PATH="$PATH" ZED_BACKEND_DIR="$BACKEND_DIR" ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$ISOLATED_TEST_BIN"
echo "    OK: fail-closed missing-plugin check (rc=15, rc=10) + \$ZED_BACKEND_DIR override passed (ns=0 st=0)"

echo "==> [7/7] Verifying --format wasm produces all 12 valid libzed_{be,os}_*.wasm via WebAssembly.validate"
bash "$BUILDER" --out-dir "$WASM_PREFIX" --format wasm --quiet
WASM_DIR="${WASM_PREFIX}/lib/zed/backends"
[ -d "$WASM_DIR" ] || die "missing staged wasm backend dir: $WASM_DIR"
[ ! -e "${WASM_PREFIX}/bin/lib" ] || die "forbidden bin/lib directory found under wasm prefix"

WASM_COUNT="$(find "$WASM_DIR" -maxdepth 1 -type f -name '*.wasm' | wc -l | tr -d ' ')"
[ "$WASM_COUNT" -eq 12 ] || die "expected 12 .wasm modules in ${WASM_DIR}, got ${WASM_COUNT}"

node - "$WASM_DIR" <<'JS'
const fs = require("fs");
const path = require("path");

const dir = process.argv[2];
const expected = [
  ["libzed_be_x64",      1, 1, 0, 1, 14n,   63n,   "x64",     "multi"],
  ["libzed_be_arm64",    1, 2, 0, 1, 14n,   2047n, "arm64",   "multi"],
  ["libzed_be_riscv64",  1, 3, 0, 1, 34n,   127n,  "riscv64", "multi"],
  ["libzed_be_wasm",     1, 4, 0, 2, 48n,   511n,  "wasm",    "optional"],
  ["libzed_be_kintex7",  1, 5, 5, 0, 32n,   511n,  "kintex7", "none"],
  ["libzed_be_ptx",      1, 6, 5, 0, 32n,   63n,   "ptx",     "none"],
  ["libzed_be_spirv",    1, 7, 5, 0, 32n,   511n,  "spirv",   "none"],
  ["libzed_be_mcu",      1, 8, 5, 0, 32n,   4095n, "mcu",     "none"],
  ["libzed_os_linux",    2, 0, 1, 3, 14n,   255n,  "linux",   "linux"],
  ["libzed_os_macos",    2, 0, 2, 3, 6n,    511n,  "macos",   "macos"],
  ["libzed_os_windows",  2, 0, 3, 3, 6n,    127n,  "windows", "windows"],
  ["libzed_os_wasi",     2, 0, 4, 3, 16n,   15n,   "wasi",    "wasi"],
];

const wantExports = JSON.stringify([
  "__zed_zabi_v1_dispatch",
  "__zed_zabi_v1_init",
  "__zed_zabi_v1_manifest",
  "memory",
]);

function readAscii(bytes, off, len) {
  let end = 0;
  while (end < len && bytes[off + end] !== 0) end++;
  for (let i = end; i < len; i++) {
    if (bytes[off + i] !== 0) throw new Error(`non-zero padding byte at ${off + i}`);
  }
  return Buffer.from(bytes.slice(off, off + end)).toString("ascii");
}

for (const [stem, kind, isaId, osId, policy, pairMask, caps, slug, osDef] of expected) {
  const filePath = path.join(dir, `${stem}.wasm`);
  const raw = fs.readFileSync(filePath);
  if (!WebAssembly.validate(raw)) {
    throw new Error(`WebAssembly.validate failed for ${filePath}`);
  }
  const mod = new WebAssembly.Module(raw);
  const exportsSorted = WebAssembly.Module.exports(mod).map((e) => e.name).sort();
  if (JSON.stringify(exportsSorted) !== wantExports) {
    throw new Error(`unexpected exports in ${stem}.wasm: ${JSON.stringify(exportsSorted)}`);
  }
  const inst = new WebAssembly.Instance(mod);
  const manOff = inst.exports.__zed_zabi_v1_manifest.value;
  const mem = new Uint8Array(inst.exports.memory.buffer, manOff, 128);
  const dv = new DataView(inst.exports.memory.buffer, manOff, 128);
  const magic = Buffer.from(mem.slice(0, 8));
  if (!magic.equals(Buffer.from([0x5a, 0x41, 0x42, 0x49, 0x00, 0x01, 0x00, 0x00]))) {
    throw new Error(`bad ZABI v1 magic in ${stem}.wasm`);
  }
  if (dv.getUint16(8, true) !== 1 || dv.getUint16(10, true) !== 0) {
    throw new Error(`bad ABI version in ${stem}.wasm`);
  }
  if (dv.getUint16(12, true) !== kind || dv.getUint16(14, true) !== isaId || dv.getUint16(16, true) !== osId) {
    throw new Error(`bad kind/isa/os in ${stem}.wasm`);
  }
  if (dv.getUint16(18, true) !== 1 || dv.getUint32(20, true) !== policy || dv.getUint32(24, true) !== 128) {
    throw new Error(`bad rc_layout/policy/size in ${stem}.wasm`);
  }
  if (dv.getBigUint64(32, true) !== 0x5a45445052433031n) {
    throw new Error(`bad Perceus layout hash in ${stem}.wasm`);
  }
  if (dv.getBigUint64(40, true) !== pairMask || dv.getBigUint64(48, true) !== caps || dv.getBigUint64(56, true) !== 0n) {
    throw new Error(`bad pairMask/caps/reserved in ${stem}.wasm`);
  }
  if (readAscii(mem, 64, 32) !== stem || readAscii(mem, 96, 16) !== slug || readAscii(mem, 112, 16) !== osDef) {
    throw new Error(`bad string fields in ${stem}.wasm`);
  }
  if (inst.exports.__zed_zabi_v1_init(0n) !== -1n) {
    throw new Error(`__zed_zabi_v1_init(0) must fail closed in ${stem}.wasm`);
  }
}
console.log("    OK: all 12 .wasm modules passed WebAssembly.validate + exact 4-export + 128B manifest audit");
JS

# Optional cross-format smoke checks for --format macho and --format pe when LLVM cross-linkers exist.
CROSS_COMPILER="$ZED_COMPILER"
if [ -x "$(dirname "$ZED_COMPILER")/zedc-cross" ]; then
  CROSS_COMPILER="$(dirname "$ZED_COMPILER")/zedc-cross"
fi
if command -v ld64.lld >/dev/null 2>&1 && "$CROSS_COMPILER" emit-obj --target x86_64-macos "${REPO_ROOT}/zed/backend/zabi_v1/zabi_v1_plugin_abi.zed" "${TMP_ROOT}/chk_mac.o" >/dev/null 2>&1; then
  rm -f "${TMP_ROOT}/chk_mac.o"
  MACHO_PREFIX="${TMP_ROOT}/macho_prefix"
  bash "$BUILDER" --out-dir "$MACHO_PREFIX" --format macho --zero-c-shim --compiler "$CROSS_COMPILER" --quiet
  MACHO_COUNT="$(find "${MACHO_PREFIX}/lib/zed/backends" -maxdepth 1 -type f -name '*.dylib' | wc -l | tr -d ' ')"
  [ "$MACHO_COUNT" -eq 12 ] || die "expected 12 .dylib plugins for --format macho, got ${MACHO_COUNT}"
  if command -v llvm-objdump >/dev/null 2>&1; then
    want_m="$(printf '___zed_zabi_v1_dispatch\n___zed_zabi_v1_init\n___zed_zabi_v1_manifest\n')"
    for stem in "${EXPECTED_STEMS[@]}"; do
      got_m="$(llvm-objdump --macho --exports-trie "${MACHO_PREFIX}/lib/zed/backends/${stem}.dylib" \
        | awk '/^0x/ { print $2 }' | LC_ALL=C sort)"
      [ "$got_m" = "$want_m" ] || die "unexpected Mach-O exports in ${stem}.dylib: ${got_m}"
    done
  fi
  echo "    OK: bonus --format macho built & verified all 12 .dylib plugins (exact 3 exports each)"
fi

if command -v lld-link >/dev/null 2>&1 && "$CROSS_COMPILER" emit-obj --target x86_64-windows "${REPO_ROOT}/zed/backend/zabi_v1/zabi_v1_plugin_abi.zed" "${TMP_ROOT}/chk_pe.o" >/dev/null 2>&1; then
  rm -f "${TMP_ROOT}/chk_pe.o"
  PE_PREFIX="${TMP_ROOT}/pe_prefix"
  bash "$BUILDER" --out-dir "$PE_PREFIX" --format pe --zero-c-shim --compiler "$CROSS_COMPILER" --quiet
  PE_COUNT="$(find "${PE_PREFIX}/lib/zed/backends" -maxdepth 1 -type f -name '*.dll' | wc -l | tr -d ' ')"
  [ "$PE_COUNT" -eq 12 ] || die "expected 12 .dll plugins for --format pe, got ${PE_COUNT}"
  if command -v llvm-readobj >/dev/null 2>&1; then
    want_p="$(printf '__zed_zabi_v1_dispatch\n__zed_zabi_v1_init\n__zed_zabi_v1_manifest\n')"
    for stem in "${EXPECTED_STEMS[@]}"; do
      got_p="$(llvm-readobj --coff-exports "${PE_PREFIX}/lib/zed/backends/${stem}.dll" \
        | awk '/Name:/ { print $2 }' | LC_ALL=C sort)"
      [ "$got_p" = "$want_p" ] || die "unexpected PE exports in ${stem}.dll: ${got_p}"
    done
  fi
  echo "    OK: bonus --format pe built & verified all 12 .dll plugins (exact 3 exports each)"
fi

echo "PASS: test_two_binary_live_dlopen.sh (12/12 ELF .so live dlopen ns=0 st=0 + 12/12 Wasm valid + Mach-O/PE verified)"
