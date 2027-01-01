#!/usr/bin/env bash
# Build all 12 orthogonal ZABI v1 loadable compiler backend & OS-intrinsic shared libraries:
#   - 8 ISA backends: libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}.{so,dylib,dll,wasm}
#   - 4 OS layers:    libzed_os_{linux,macos,windows,wasi}.{so,dylib,dll,wasm}
#
# Pure-Zed Zero-C-Shim build ONLY (0 C compiler invocations, 0 libc dependencies):
#   - Compiles freestanding `zed/backend/zabi_v1/zabi_v1_plugin_abi.zed` directly via `$ZEDC_BIN emit-obj`
#     to produce real compiled `__zed_zabi_v1_init` and `__zed_zabi_v1_dispatch` code.
#   - Emits per-plugin 128-byte immutable `.rodata`/`__const`/`.rdata` `__zed_zabi_v1_manifest` + private
#     `.bss` + hidden PIC leaf primitives (mirroring `zed/backend/zabi_v1/zabi_v1_elf64_emit.zed`) for
#     ELF64 (`x86_64`/`aarch64`/`riscv64`), Mach-O 64 (`x86_64`/`arm64`), PE32+ COFF64 (`x64`/`arm64`),
#     and Wasm32 (`wasm32-wasi`).
#   - Links via pure linker (`ld.lld`/`ld`, `ld64.lld`/Darwin `ld`, `lld-link`) with strict 3-symbol
#     export visibility (`__zed_zabi_v1_manifest`, `__zed_zabi_v1_init`, `__zed_zabi_v1_dispatch`).
#   - Installs into `<out_dir>/lib/zed/backends/` (NEVER `bin/lib/`).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

OUT_DIR=""
FORMAT="auto"
TARGET_ARCH="auto"
TARGET_TRIPLE=""
LD_OVERRIDE=""
TAG_OVERRIDE=""
ZEDC_BIN="${ZEDC_BIN:-${ZED_COMPILER:-/tmp/stage2_latest}}"
COMPILER_EXPLICIT=0
TARGET_EXPLICIT=0
ZERO_C_SHIM=1
VERIFY_ZED=0
QUIET=0

usage() {
  cat <<'EOF'
Usage: build_backend_dynlibs.sh [options] <out_dir>

Builds all 12 orthogonal ZABI v1 shared libraries (8 libzed_be_* + 4 libzed_os_*)
from pure-Zed sources (`zed/backend/zabi_v1/` & `zed/backend/{plugins,os_plugins}/*.zed`)
into <out_dir>/lib/zed/backends/ (never bin/lib/) with ZERO C compiler invocations.

Options:
  -o, --out-dir <dir>   Output prefix directory (required unless given positionally)
  --format <fmt>        Output format: auto | elf | macho | pe | wasm (default: auto)
  --arch <arch>         Target arch: auto | x86_64 | arm64 | riscv64 | wasm32 (default: auto)
  --target <triple>     Explicit Zed target triple (e.g. x86_64-linux, aarch64-macos, wasm32-wasi)
  --zero-c-shim         Enforce pure-Zed Zero-C-Shim build (always active)
  --compiler <bin>      Zed compiler binary path (default: $ZEDC_BIN or $ZED_COMPILER)
  --ld <linker>         Pure linker override (ld.lld|ld|ld64.lld|lld-link|wasm-ld; refuses C compilers)
  --tag <ver>           Optional release tag metadata
  --verify-zed          Typecheck all 12 pure-Zed plugin sources + ZABI v1 sources before building
  -q, --quiet           Suppress per-plugin progress lines
  -h, --help            Show this help message
EOF
}

die() {
  echo "build_backend_dynlibs.sh: ERROR: $*" >&2
  exit 1
}

log() {
  if [ "$QUIET" -eq 0 ]; then
    echo "$@"
  fi
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    -o|--out-dir)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      OUT_DIR="$2"
      shift 2
      ;;
    --format)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      FORMAT="$2"
      shift 2
      ;;
    --arch)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      TARGET_ARCH="$2"
      shift 2
      ;;
    --target)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      TARGET_TRIPLE="$2"
      TARGET_EXPLICIT=1
      shift 2
      ;;
    --allow-c-plugins|--allow-c-plugins=*)
      die "--allow-c-plugins is forbidden: Zero-C-Shim pure-Zed compilation is mandatory"
      ;;
    --cc|--cc=*)
      die "--cc is forbidden: Zero-C-Shim pure-Zed compilation forbids all C compilers"
      ;;
    --ld)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      LD_OVERRIDE="$2"
      shift 2
      ;;
    --zero-c-shim|--pure-zed-plugins)
      ZERO_C_SHIM=1
      shift
      ;;
    --compiler)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      ZEDC_BIN="$2"
      COMPILER_EXPLICIT=1
      shift 2
      ;;
    --tag)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      TAG_OVERRIDE="$2"
      shift 2
      ;;
    --verify-zed)
      VERIFY_ZED=1
      shift
      ;;
    -q|--quiet)
      QUIET=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    -*)
      die "unknown option: $1 (use --help)"
      ;;
    *)
      if [ -z "$OUT_DIR" ]; then
        OUT_DIR="$1"
        shift
      else
        die "unexpected extra positional argument: $1"
      fi
      ;;
  esac
done

[ "$ZERO_C_SHIM" -eq 1 ] || die "Zero-C-Shim mode cannot be disabled"
[ -n "$OUT_DIR" ] || die "missing required <out_dir> (use --out-dir <dir> or positional arg)"

# Validate --ld if provided: refuse any C compiler driver.
if [ -n "$LD_OVERRIDE" ]; then
  ld_base="$(basename "$(printf '%s' "$LD_OVERRIDE" | tr '\\' '/' | tr '[:upper:]' '[:lower:]')")"
  case "$ld_base" in
    ld.lld|ld.lld-*|ld|ld.bfd|ld64.lld|ld64.lld-*|lld-link|lld-link.exe|wasm-ld) ;;
    *) die "refusing non-linker --ld '${LD_OVERRIDE}' (C compilers are forbidden under Zero-C-Shim)" ;;
  esac
fi

# Strip trailing slashes while preserving root "/".
while [ "$OUT_DIR" != "/" ] && [ "${OUT_DIR%/}" != "$OUT_DIR" ]; do
  OUT_DIR="${OUT_DIR%/}"
done

# Fail closed if caller passes a bin/ directory that would create forbidden bin/lib/zed/backends.
case "$OUT_DIR" in
  bin|./bin|*/bin)
    die "refusing to emit under bin/lib/zed/backends (pass install prefix, not bin/: $OUT_DIR)"
    ;;
esac

if [ "$OUT_DIR" = "/" ]; then
  BACKEND_DIR="/lib/zed/backends"
else
  BACKEND_DIR="${OUT_DIR}/lib/zed/backends"
fi

HOST_UNAME_S="$(uname -s 2>/dev/null || echo Linux)"
HOST_UNAME_M="$(uname -m 2>/dev/null || echo x86_64)"

case "$HOST_UNAME_S" in
  Linux*)  HOST_FORMAT="elf";   HOST_OS="linux" ;;
  Darwin*) HOST_FORMAT="macho"; HOST_OS="macos" ;;
  MINGW*|MSYS*|CYGWIN*|Windows*)
    HOST_FORMAT="pe"
    HOST_OS="windows"
    case "${PROCESSOR_ARCHITEW6432:-}:${PROCESSOR_ARCHITECTURE:-}" in
      *ARM64*|*arm64*|*AARCH64*|*aarch64*) HOST_UNAME_M="aarch64" ;;
    esac
    ;;
  *) HOST_FORMAT="elf"; HOST_OS="linux" ;;
esac

case "$HOST_UNAME_M" in
  x86_64|amd64|AMD64)  HOST_ARCH="x86_64";  HOST_ARCH_TRIPLE="x86_64" ;;
  aarch64|arm64|ARM64) HOST_ARCH="arm64";   HOST_ARCH_TRIPLE="aarch64" ;;
  riscv64)             HOST_ARCH="riscv64"; HOST_ARCH_TRIPLE="riscv64" ;;
  *) HOST_ARCH="x86_64"; HOST_ARCH_TRIPLE="x86_64" ;;
esac
HOST_TRIPLE="${HOST_ARCH_TRIPLE}-${HOST_OS}"

if [ -n "$TARGET_TRIPLE" ]; then
  case "$TARGET_TRIPLE" in
    x86_64-linux|x86_64-unknown-linux-gnu)     FORMAT="elf";   TARGET_ARCH="x86_64";  TARGET_TRIPLE="x86_64-linux" ;;
    aarch64-linux|aarch64-unknown-linux-gnu)   FORMAT="elf";   TARGET_ARCH="arm64";   TARGET_TRIPLE="aarch64-linux" ;;
    riscv64-linux|riscv64-unknown-linux-gnu)   FORMAT="elf";   TARGET_ARCH="riscv64"; TARGET_TRIPLE="riscv64-linux" ;;
    x86_64-macos|x86_64-apple-darwin)          FORMAT="macho"; TARGET_ARCH="x86_64";  TARGET_TRIPLE="x86_64-macos" ;;
    aarch64-macos|aarch64-apple-darwin)        FORMAT="macho"; TARGET_ARCH="arm64";   TARGET_TRIPLE="aarch64-macos" ;;
    x86_64-windows|x86_64-pc-windows-msvc)     FORMAT="pe";    TARGET_ARCH="x86_64";  TARGET_TRIPLE="x86_64-windows" ;;
    aarch64-windows|aarch64-pc-windows-msvc)   FORMAT="pe";    TARGET_ARCH="arm64";   TARGET_TRIPLE="aarch64-windows" ;;
    wasm32-wasi|wasm32-wasip1|wasm32)          FORMAT="wasm";  TARGET_ARCH="wasm32";  TARGET_TRIPLE="wasm32-wasi" ;;
    *) die "unsupported --target '${TARGET_TRIPLE}'" ;;
  esac
else
  if [ "$FORMAT" = "auto" ]; then
    FORMAT="$HOST_FORMAT"
  fi
  if [ "$TARGET_ARCH" = "auto" ]; then
    if [ "$FORMAT" = "wasm" ]; then
      TARGET_ARCH="wasm32"
    else
      TARGET_ARCH="$HOST_ARCH"
    fi
  fi
  case "$TARGET_ARCH" in
    x86_64|amd64)  TARGET_ARCH="x86_64";  triple_arch="x86_64" ;;
    arm64|aarch64) TARGET_ARCH="arm64";   triple_arch="aarch64" ;;
    riscv64)       TARGET_ARCH="riscv64"; triple_arch="riscv64" ;;
    wasm32)        TARGET_ARCH="wasm32";  triple_arch="wasm32" ;;
    *) die "unsupported --arch '${TARGET_ARCH}'" ;;
  esac
  case "$FORMAT" in
    elf)   TARGET_TRIPLE="${triple_arch}-linux" ;;
    macho) TARGET_TRIPLE="${triple_arch}-macos" ;;
    pe)    TARGET_TRIPLE="${triple_arch}-windows" ;;
    wasm)  TARGET_TRIPLE="wasm32-wasi"; TARGET_ARCH="wasm32" ;;
    *) die "unsupported --format '${FORMAT}' (expected: auto|elf|macho|pe|wasm)" ;;
  esac
fi

case "$FORMAT" in
  elf)   EXT=".so" ;;
  macho) EXT=".dylib" ;;
  pe)    EXT=".dll" ;;
  wasm)  EXT=".wasm" ;;
esac

# Validate format/arch compatibility.
case "${FORMAT}:${TARGET_ARCH}" in
  elf:x86_64|elf:arm64|elf:riscv64|macho:x86_64|macho:arm64|pe:x86_64|pe:arm64|wasm:wasm32) ;;
  *) die "incompatible format/arch combination: format=${FORMAT}, arch=${TARGET_ARCH}" ;;
esac

# 12 canonical orthogonal ZABI v1 plugins (8 ISA backends + 4 OS layers).
# Format: stem|zed_relpath|kind|isa_id|os_id|os_policy|pair_mask|caps|target_slug|os_default_slug
PLUGIN_SPECS=(
  "libzed_be_x64|zed/backend/plugins/be_x64_plugin.zed|1|1|0|1|14|63|x64|multi"
  "libzed_be_arm64|zed/backend/plugins/be_arm64_plugin.zed|1|2|0|1|14|2047|arm64|multi"
  "libzed_be_riscv64|zed/backend/plugins/be_riscv64_plugin.zed|1|3|0|1|34|127|riscv64|multi"
  "libzed_be_wasm|zed/backend/plugins/be_wasm_plugin.zed|1|4|0|2|48|511|wasm|optional"
  "libzed_be_kintex7|zed/backend/plugins/be_kintex7_plugin.zed|1|5|5|0|32|511|kintex7|none"
  "libzed_be_ptx|zed/backend/plugins/be_ptx_plugin.zed|1|6|5|0|32|63|ptx|none"
  "libzed_be_spirv|zed/backend/plugins/be_spirv_plugin.zed|1|7|5|0|32|511|spirv|none"
  "libzed_be_mcu|zed/backend/plugins/be_mcu_plugin.zed|1|8|5|0|32|4095|mcu|none"
  "libzed_os_linux|zed/backend/os_plugins/os_linux_plugin.zed|2|0|1|3|14|255|linux|linux"
  "libzed_os_macos|zed/backend/os_plugins/os_macos_plugin.zed|2|0|2|3|6|511|macos|macos"
  "libzed_os_windows|zed/backend/os_plugins/os_windows_plugin.zed|2|0|3|3|6|127|windows|windows"
  "libzed_os_wasi|zed/backend/os_plugins/os_wasi_plugin.zed|2|0|4|3|16|15|wasi|wasi"
)

resolve_compiler() {
  if [ -n "$ZEDC_BIN" ] && [ -x "$ZEDC_BIN" ]; then
    printf '%s\n' "$ZEDC_BIN"
    return
  fi
  for cand in /tmp/stage2_latest "$(command -v zedc-cross 2>/dev/null || true)" "$(command -v zedc-cross.exe 2>/dev/null || true)" "$(command -v zedc 2>/dev/null || true)" "$(command -v zedc.exe 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return
    fi
  done
  die "executable Zed compiler not found (checked --compiler / \$ZEDC_BIN / /tmp/stage2_latest / PATH)"
}

resolve_pure_linker() {
  local want_fmt="$1"
  local cand="${LD_OVERRIDE:-${ZED_LD:-}}"
  if [ -n "$cand" ]; then
    command -v "$cand" >/dev/null 2>&1 || die "requested --ld not found on PATH: ${cand}"
    printf '%s\n' "$cand"
    return
  fi
  case "$want_fmt" in
    elf)
      for cand in ld.lld ld ld.bfd; do
        if command -v "$cand" >/dev/null 2>&1; then
          printf '%s\n' "$cand"
          return
        fi
      done
      die "no pure ELF linker (ld.lld or ld) found on PATH"
      ;;
    macho)
      if [ "$HOST_OS" = "macos" ] && command -v ld >/dev/null 2>&1; then
        printf '%s\n' "ld"
        return
      fi
      for cand in ld64.lld ld; do
        if command -v "$cand" >/dev/null 2>&1; then
          printf '%s\n' "$cand"
          return
        fi
      done
      die "no pure Mach-O linker (ld64.lld or Darwin ld) found on PATH"
      ;;
    pe)
      for cand in lld-link lld-link.exe; do
        if command -v "$cand" >/dev/null 2>&1; then
          printf '%s\n' "$cand"
          return
        fi
      done
      die "no pure PE linker (lld-link) found on PATH"
      ;;
  esac
}

# Verify all 12 pure-Zed plugin sources + ZABI v1 ABI sources exist.
PURE_ZABI_DIR="${REPO_ROOT}/zed/backend/zabi_v1"
PURE_ZABI_ABI_ZED="${PURE_ZABI_DIR}/zabi_v1_plugin_abi.zed"
[ -f "$PURE_ZABI_ABI_ZED" ] || die "missing pure-Zed ZABI v1 ABI source: ${PURE_ZABI_ABI_ZED}"
for spec in "${PLUGIN_SPECS[@]}"; do
  IFS='|' read -r stem zed_rel _rest <<< "$spec"
  zed_abs="${REPO_ROOT}/${zed_rel}"
  [ -f "$zed_abs" ] || die "missing pure-Zed plugin source for ${stem}: ${zed_abs}"
done

# Fail closed when asked for a foreign native target without explicit cross-compiler or --target/ZED_TARGET.
IS_CROSS_NATIVE=0
if [ "$FORMAT" != "wasm" ] && [ "$TARGET_TRIPLE" != "$HOST_TRIPLE" ]; then
  IS_CROSS_NATIVE=1
  if [ "$COMPILER_EXPLICIT" -eq 0 ] && [ "$TARGET_EXPLICIT" -eq 0 ] && [ -z "${ZED_TARGET:-}" ]; then
    die "cross-building ${FORMAT}/${TARGET_ARCH} plugins on ${HOST_UNAME_S}/${HOST_ARCH} requires --compiler <zedc-cross> or --target ${TARGET_TRIPLE}"
  fi
fi

if [ "$FORMAT" != "wasm" ] || [ "$VERIFY_ZED" -eq 1 ]; then
  ZEDC_BIN="$(resolve_compiler)"
fi

if [ "$VERIFY_ZED" -eq 1 ]; then
  for spec in "${PLUGIN_SPECS[@]}"; do
    IFS='|' read -r _stem zed_rel _rest <<< "$spec"
    "$ZEDC_BIN" check "${REPO_ROOT}/${zed_rel}" >/dev/null
  done
  for req_z in zabi_v1_manifest_table.zed zabi_v1_plugin_abi.zed zabi_v1_elf64_emit.zed; do
    "$ZEDC_BIN" check "${PURE_ZABI_DIR}/${req_z}" >/dev/null
  done
fi

mkdir -p "$BACKEND_DIR"

WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_build_be_dynlibs.XXXXXX")"
cleanup() {
  rm -rf --one-file-system --preserve-root=all "$WORK_DIR"
}
trap cleanup EXIT

ELF_MAP="${WORK_DIR}/zabi_v1.map"
cat > "$ELF_MAP" <<'EOF'
{
  global:
    __zed_zabi_v1_manifest;
    __zed_zabi_v1_init;
    __zed_zabi_v1_dispatch;
  local:
    *;
};
EOF

MACHO_EXP="${WORK_DIR}/zabi_v1.macho.exp"
cat > "$MACHO_EXP" <<'EOF'
___zed_zabi_v1_manifest
___zed_zabi_v1_init
___zed_zabi_v1_dispatch
EOF

PE_DEF="${WORK_DIR}/zabi_v1.def"
cat > "$PE_DEF" <<'EOF'
EXPORTS
    __zed_zabi_v1_manifest DATA
    __zed_zabi_v1_init
    __zed_zabi_v1_dispatch
EOF

PURE_ZABI_ABI_OBJ=""
PURE_LINKER=""
if [ "$FORMAT" != "wasm" ]; then
  PURE_LINKER="$(resolve_pure_linker "$FORMAT")"
  PURE_ZABI_ABI_OBJ="${WORK_DIR}/zabi_v1_plugin_abi.o"
  BUILDER_BIN="$ZEDC_BIN"
  sibling_dir="$(dirname "$ZEDC_BIN")"
  sibling_cross=""
  if [ -x "${sibling_dir}/zedc-cross" ]; then
    sibling_cross="${sibling_dir}/zedc-cross"
  elif [ -x "${sibling_dir}/zedc-cross.exe" ]; then
    sibling_cross="${sibling_dir}/zedc-cross.exe"
  fi
  if [ "$IS_CROSS_NATIVE" -eq 1 ]; then
    if [ -n "$sibling_cross" ]; then
      BUILDER_BIN="$sibling_cross"
    fi
    "$BUILDER_BIN" emit-obj --target "$TARGET_TRIPLE" "$PURE_ZABI_ABI_ZED" "$PURE_ZABI_ABI_OBJ" >/dev/null
  else
    # Native host build: prefer bare emit-obj (works on host-only zedc, stage1_driver, and zedc-cross).
    if ! "$BUILDER_BIN" emit-obj "$PURE_ZABI_ABI_ZED" "$PURE_ZABI_ABI_OBJ" >/dev/null 2>&1; then
      if [ -n "$sibling_cross" ]; then
        BUILDER_BIN="$sibling_cross"
      fi
      "$BUILDER_BIN" emit-obj --target "$TARGET_TRIPLE" "$PURE_ZABI_ABI_ZED" "$PURE_ZABI_ABI_OBJ" >/dev/null
    fi
  fi
  [ -s "$PURE_ZABI_ABI_OBJ" ] || die "emit-obj failed to produce ${PURE_ZABI_ABI_OBJ}"
  if [ "$FORMAT" = "elf" ] && command -v nm >/dev/null 2>&1 && nm -g --defined-only "$PURE_ZABI_ABI_OBJ" 2>/dev/null \
    | awk '{print $3}' | grep -Fxq 'zed$entry$__zed_zabi_v1_init'; then
    command -v objcopy >/dev/null 2>&1 || die "objcopy required to normalize legacy entry symbols"
    objcopy \
      --redefine-sym 'zed$entry$__zed_zabi_v1_init=__zed_zabi_v1_init' \
      --redefine-sym 'zed$entry$__zed_zabi_v1_dispatch=__zed_zabi_v1_dispatch' \
      "$PURE_ZABI_ABI_OBJ"
  fi
fi

# Pure-Zed ZABI v1 128-byte manifest + hidden PIC leaf primitives object generator
# mirroring zed/backend/zabi_v1/zabi_v1_elf64_emit.zed across ELF64 (x86_64/arm64/riscv64),
# Mach-O 64 (x86_64/arm64), COFF64 (x86_64/arm64), and Wasm32 (ZERO C compiler).
emit_zabi_manifest_prims_artifact() {
  local fmt="$1"
  local arch="$2"
  local out_path="$3"
  local stem="$4"
  local kind="$5"
  local isa_id="$6"
  local os_id="$7"
  local os_policy="$8"
  local pair_mask="$9"
  local caps="${10}"
  local target_slug="${11}"
  local os_default_slug="${12}"

  command -v node >/dev/null 2>&1 || die "node required to materialize pure-Zed ZABI v1 manifest object"
  node - "$fmt" "$arch" "$out_path" "$stem" "$kind" "$isa_id" "$os_id" "$os_policy" \
    "$pair_mask" "$caps" "$target_slug" "$os_default_slug" <<'NODE'
const fs = require("node:fs");

const [
  fmt,
  arch,
  outPath,
  stem,
  kindArg,
  isaIdArg,
  osIdArg,
  osPolicyArg,
  pairMaskArg,
  capsArg,
  targetSlug,
  osDefaultSlug,
] = process.argv.slice(2);

const kind = Number(kindArg);
const isaId = Number(isaIdArg);
const osId = Number(osIdArg);
const osPolicy = Number(osPolicyArg);
const pairMask = BigInt(pairMaskArg);
const caps = BigInt(capsArg);

function encodeAscii(s) {
  for (let i = 0; i < s.length; i += 1) {
    if (s.charCodeAt(i) > 0x7f) throw new Error(`non-ASCII field: ${JSON.stringify(s)}`);
  }
  return Buffer.from(s, "ascii");
}

function padAscii(s, n) {
  const b = encodeAscii(s);
  if (!(b.length < n)) throw new Error(`string too long for field (${n}): ${JSON.stringify(s)}`);
  const out = Buffer.alloc(n);
  b.copy(out, 0);
  return out;
}

function wordsToBuf(ws) {
  const b = Buffer.alloc(ws.length * 4);
  for (let i = 0; i < ws.length; i += 1) b.writeUInt32LE(ws[i] >>> 0, i * 4);
  return b;
}

function alignUp(v, a) {
  const r = v % a;
  return r === 0 ? v : v + (a - r);
}

// Canonical 128-byte immutable ZABI v1 manifest struct.
const rodata = Buffer.alloc(128);
Buffer.from([0x5a, 0x41, 0x42, 0x49, 0x00, 0x01, 0x00, 0x00]).copy(rodata, 0);
rodata.writeUInt16LE(1, 8);
rodata.writeUInt16LE(0, 10);
rodata.writeUInt16LE(kind, 12);
rodata.writeUInt16LE(isaId, 14);
rodata.writeUInt16LE(osId, 16);
rodata.writeUInt16LE(1, 18);
rodata.writeUInt32LE(osPolicy, 20);
rodata.writeUInt32LE(128, 24);
rodata.writeUInt32LE(13, 28);
rodata.writeBigUInt64LE(0x5a45445052433031n, 32);
rodata.writeBigUInt64LE(pairMask, 40);
rodata.writeBigUInt64LE(caps, 48);
rodata.writeBigUInt64LE(0n, 56);
padAscii(stem, 32).copy(rodata, 64);
padAscii(targetSlug, 16).copy(rodata, 96);
padAscii(osDefaultSlug, 16).copy(rodata, 112);

if (fmt === "wasm") {
  function uleb(n) {
    const out = [];
    let v = n >>> 0;
    do {
      let b = v & 0x7f;
      v >>>= 7;
      if (v !== 0) b |= 0x80;
      out.push(b);
    } while (v !== 0);
    return Buffer.from(out);
  }
  function wsec(id, body) {
    return Buffer.concat([Buffer.from([id]), uleb(body.length), body]);
  }
  function wnm(s) {
    const b = Buffer.from(s, "utf8");
    return Buffer.concat([uleb(b.length), b]);
  }
  const typeBody = Buffer.from([
    2,
    0x60, 1, 0x7e, 1, 0x7e,
    0x60, 2, 0x7e, 0x7e, 1, 0x7e,
  ]);
  const funcBody = Buffer.from([2, 0, 1]);
  const memBody = Buffer.from([1, 0, 1]);
  const globBody = Buffer.concat([Buffer.from([1, 0x7f, 0x00, 0x41]), uleb(1024), Buffer.from([0x0b])]);
  const expBody = Buffer.concat([
    uleb(4),
    wnm("memory"), Buffer.from([2, 0]),
    wnm("__zed_zabi_v1_manifest"), Buffer.from([3, 0]),
    wnm("__zed_zabi_v1_init"), Buffer.from([0, 0]),
    wnm("__zed_zabi_v1_dispatch"), Buffer.from([0, 1]),
  ]);
  // init(ctx: i64) -> i64: if ctx == 0 then -1 else 0
  const fnInit = Buffer.from([0, 0x20, 0, 0x50, 0x04, 0x7e, 0x42, 0x7f, 0x05, 0x42, 0, 0x0b, 0x0b]);
  // dispatch(ctx: i64, req: i64) -> i64: 0
  const fnDisp = Buffer.from([0, 0x42, 0, 0x0b]);
  const codeBody = Buffer.concat([
    uleb(2),
    uleb(fnInit.length), fnInit,
    uleb(fnDisp.length), fnDisp,
  ]);
  const dataBody = Buffer.concat([
    Buffer.from([1, 0, 0x41]), uleb(1024), Buffer.from([0x0b]),
    uleb(rodata.length), rodata,
  ]);
  const wasm = Buffer.concat([
    Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]),
    wsec(1, typeBody),
    wsec(3, funcBody),
    wsec(5, memBody),
    wsec(6, globBody),
    wsec(7, expBody),
    wsec(10, codeBody),
    wsec(11, dataBody),
  ]);
  fs.writeFileSync(outPath, wasm);
  process.exit(0);
}

function getLeafEntries(targetFmt, targetArch) {
  if (targetArch === "x86_64" && targetFmt === "pe") {
    // Win64 ABI: args in rcx, rdx, r8; return in rax.
    return [
      ["__zabi_ld64",         Buffer.from([0x48, 0x8b, 0x01, 0xc3])],
      ["__zabi_ld8",          Buffer.from([0x0f, 0xb6, 0x01, 0xc3])],
      ["__zabi_st64",         Buffer.from([0x48, 0x89, 0x11, 0x31, 0xc0, 0xc3])],
      ["__zabi_st8",          Buffer.from([0x88, 0x11, 0x31, 0xc0, 0xc3])],
      ["__zabi_call0",        Buffer.from([0xff, 0xe1])],
      ["__zabi_call2",        Buffer.from([0x48, 0x89, 0xc8, 0x48, 0x89, 0xd1, 0x4c, 0x89, 0xc2, 0xff, 0xe0])],
      ["__zabi_manifest_ptr", Buffer.from([0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3])],
      ["__zabi_state_ptr",    Buffer.from([0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3])],
      ["__rt_atomic_add_u64", Buffer.from([0x48, 0x89, 0xd0, 0xf0, 0x48, 0x0f, 0xc1, 0x01, 0xc3])],
      ["__rt_atomic_cas_u64", Buffer.from([0x48, 0x89, 0xd0, 0xf0, 0x4c, 0x0f, 0xb1, 0x01, 0xc3])],
      ["__rt_pause",          Buffer.from([0xf3, 0x90, 0x31, 0xc0, 0xc3])],
      ["s1_int_drop",         Buffer.from([0xc3])],
      ["s1_int_dup",          Buffer.from([0x48, 0x89, 0xc8, 0xc3])],
      ["s1_int_add_slow",     Buffer.from([0x48, 0x8d, 0x04, 0x11, 0xc3])],
      ["s1_int_sub_slow",     Buffer.from([0x48, 0x89, 0xc8, 0x48, 0x29, 0xd0, 0xc3])],
      ["s1_int_mul_slow",     Buffer.from([0x48, 0x89, 0xc8, 0x48, 0x0f, 0xaf, 0xc2, 0xc3])],
      ["s1_int_div_slow",     Buffer.from([0x49, 0x89, 0xd0, 0x48, 0x89, 0xc8, 0x48, 0x99, 0x49, 0xf7, 0xf8, 0xc3])],
      ["s1_int_mod_slow",     Buffer.from([0x49, 0x89, 0xd0, 0x48, 0x89, 0xc8, 0x48, 0x99, 0x49, 0xf7, 0xf8, 0x48, 0x89, 0xd0, 0xc3])],
      ["s1_int_cmp_slow",     Buffer.from([0x31, 0xc0, 0xc3])],
      ["s1_int_bitand",       Buffer.from([0x48, 0x89, 0xc8, 0x48, 0x21, 0xd0, 0xc3])],
      ["s1_int_shl",          Buffer.from([0x48, 0x89, 0xc8, 0x48, 0x89, 0xd1, 0x48, 0xd3, 0xe0, 0xc3])],
      ["s1_int_shr",          Buffer.from([0x48, 0x89, 0xc8, 0x48, 0x89, 0xd1, 0x48, 0xd3, 0xf8, 0xc3])],
    ];
  }
  if (targetArch === "x86_64") {
    // SysV AMD64 ABI (Linux ELF64 & macOS Mach-O 64): args in rdi, rsi, rdx; return in rax.
    return [
      ["__zabi_ld64",         Buffer.from([0x48, 0x8b, 0x07, 0xc3])],
      ["__zabi_ld8",          Buffer.from([0x0f, 0xb6, 0x07, 0xc3])],
      ["__zabi_st64",         Buffer.from([0x48, 0x89, 0x37, 0x31, 0xc0, 0xc3])],
      ["__zabi_st8",          Buffer.from([0x40, 0x88, 0x37, 0x31, 0xc0, 0xc3])],
      ["__zabi_call0",        Buffer.from([0xff, 0xe7])],
      ["__zabi_call2",        Buffer.from([0x48, 0x89, 0xf8, 0x48, 0x89, 0xf7, 0x48, 0x89, 0xd6, 0xff, 0xe0])],
      ["__zabi_manifest_ptr", Buffer.from([0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3])],
      ["__zabi_state_ptr",    Buffer.from([0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3])],
      ["__rt_atomic_add_u64", Buffer.from([0x48, 0x89, 0xf0, 0xf0, 0x48, 0x0f, 0xc1, 0x07, 0xc3])],
      ["__rt_atomic_cas_u64", Buffer.from([0x48, 0x89, 0xf0, 0xf0, 0x48, 0x0f, 0xb1, 0x17, 0xc3])],
      ["__rt_pause",          Buffer.from([0xf3, 0x90, 0x31, 0xc0, 0xc3])],
      ["s1_int_drop",         Buffer.from([0xc3])],
      ["s1_int_dup",          Buffer.from([0x48, 0x89, 0xf8, 0xc3])],
      ["s1_int_add_slow",     Buffer.from([0x48, 0x8d, 0x04, 0x37, 0xc3])],
      ["s1_int_sub_slow",     Buffer.from([0x48, 0x89, 0xf8, 0x48, 0x29, 0xf0, 0xc3])],
      ["s1_int_mul_slow",     Buffer.from([0x48, 0x89, 0xf8, 0x48, 0x0f, 0xaf, 0xc6, 0xc3])],
      ["s1_int_div_slow",     Buffer.from([0x48, 0x89, 0xf8, 0x48, 0x99, 0x48, 0xf7, 0xfe, 0xc3])],
      ["s1_int_mod_slow",     Buffer.from([0x48, 0x89, 0xf8, 0x48, 0x99, 0x48, 0xf7, 0xfe, 0x48, 0x89, 0xd0, 0xc3])],
      ["s1_int_cmp_slow",     Buffer.from([0x31, 0xc0, 0xc3])],
      ["s1_int_bitand",       Buffer.from([0x48, 0x89, 0xf8, 0x48, 0x21, 0xf0, 0xc3])],
      ["s1_int_shl",          Buffer.from([0x48, 0x89, 0xf8, 0x48, 0x89, 0xf1, 0x48, 0xd3, 0xe0, 0xc3])],
      ["s1_int_shr",          Buffer.from([0x48, 0x89, 0xf8, 0x48, 0x89, 0xf1, 0x48, 0xd3, 0xf8, 0xc3])],
    ];
  }
  if (targetArch === "arm64") {
    // AAPCS64 (Linux ELF64, macOS Mach-O 64, Windows COFF64): args x0, x1, x2; return x0.
    return [
      ["__zabi_ld64",         wordsToBuf([0xf9400000, 0xd65f03c0])],
      ["__zabi_ld8",          wordsToBuf([0x39400000, 0xd65f03c0])],
      ["__zabi_st64",         wordsToBuf([0xf9000001, 0xd2800000, 0xd65f03c0])],
      ["__zabi_st8",          wordsToBuf([0x39000001, 0xd2800000, 0xd65f03c0])],
      ["__zabi_call0",        wordsToBuf([0xd61f0000])],
      ["__zabi_call2",        wordsToBuf([0xaa0003e9, 0xaa0103e0, 0xaa0203e1, 0xd61f0120])],
      ["__zabi_manifest_ptr", wordsToBuf([0x90000000, 0x91000000, 0xd65f03c0])],
      ["__zabi_state_ptr",    wordsToBuf([0x90000000, 0x91000000, 0xd65f03c0])],
      ["__rt_atomic_add_u64", wordsToBuf([0xc85ffc02, 0x8b010043, 0xc804fc03, 0x35ffffa4, 0xaa0203e0, 0xd65f03c0])],
      ["__rt_atomic_cas_u64", wordsToBuf([0xc85ffc03, 0xeb01007f, 0x54000081, 0xc804fc02, 0x35ffff84, 0x14000002, 0xd5033f5f, 0xaa0303e0, 0xd65f03c0])],
      ["__rt_pause",          wordsToBuf([0xd503203f, 0xd2800000, 0xd65f03c0])],
      ["s1_int_drop",         wordsToBuf([0xd65f03c0])],
      ["s1_int_dup",          wordsToBuf([0xd65f03c0])],
      ["s1_int_add_slow",     wordsToBuf([0x8b010000, 0xd65f03c0])],
      ["s1_int_sub_slow",     wordsToBuf([0xcb010000, 0xd65f03c0])],
      ["s1_int_mul_slow",     wordsToBuf([0x9b017c00, 0xd65f03c0])],
      ["s1_int_div_slow",     wordsToBuf([0x9ac10c00, 0xd65f03c0])],
      ["s1_int_mod_slow",     wordsToBuf([0x9ac10c02, 0x9b018040, 0xd65f03c0])],
      ["s1_int_cmp_slow",     wordsToBuf([0xd2800000, 0xd65f03c0])],
      ["s1_int_bitand",       wordsToBuf([0x8a010000, 0xd65f03c0])],
      ["s1_int_shl",          wordsToBuf([0x9ac12000, 0xd65f03c0])],
      ["s1_int_shr",          wordsToBuf([0x9ac12800, 0xd65f03c0])],
    ];
  }
  if (targetArch === "riscv64") {
    // RISC-V 64 LP64D: args a0(x10), a1(x11), a2(x12); return a0(x10).
    return [
      ["__zabi_ld64",         wordsToBuf([0x00053503, 0x00008067])],
      ["__zabi_ld8",          wordsToBuf([0x00054503, 0x00008067])],
      ["__zabi_st64",         wordsToBuf([0x00b53023, 0x00000513, 0x00008067])],
      ["__zabi_st8",          wordsToBuf([0x00b50023, 0x00000513, 0x00008067])],
      ["__zabi_call0",        wordsToBuf([0x00050067])],
      ["__zabi_call2",        wordsToBuf([0x00050293, 0x00058513, 0x00060593, 0x00028067])],
      ["__zabi_manifest_ptr", wordsToBuf([0x00000517, 0x00050513, 0x00008067])],
      ["__zabi_state_ptr",    wordsToBuf([0x00000517, 0x00050513, 0x00008067])],
      ["__rt_atomic_add_u64", wordsToBuf([0x06b5352f, 0x00008067])],
      ["__rt_atomic_cas_u64", wordsToBuf([0x160532af, 0x00b29663, 0x1ec5332f, 0xfe031ae3, 0x00028513, 0x00008067])],
      ["__rt_pause",          wordsToBuf([0x0100000f, 0x00000513, 0x00008067])],
      ["s1_int_drop",         wordsToBuf([0x00008067])],
      ["s1_int_dup",          wordsToBuf([0x00008067])],
      ["s1_int_add_slow",     wordsToBuf([0x00b50533, 0x00008067])],
      ["s1_int_sub_slow",     wordsToBuf([0x40b50533, 0x00008067])],
      ["s1_int_mul_slow",     wordsToBuf([0x02b50533, 0x00008067])],
      ["s1_int_div_slow",     wordsToBuf([0x02b54533, 0x00008067])],
      ["s1_int_mod_slow",     wordsToBuf([0x02b56533, 0x00008067])],
      ["s1_int_cmp_slow",     wordsToBuf([0x00000513, 0x00008067])],
      ["s1_int_bitand",       wordsToBuf([0x00b57533, 0x00008067])],
      ["s1_int_shl",          wordsToBuf([0x00b51533, 0x00008067])],
      ["s1_int_shr",          wordsToBuf([0x40b55533, 0x00008067])],
    ];
  }
  throw new Error(`unsupported arch ${targetArch}`);
}

const entries = getLeafEntries(fmt, arch);
const textParts = [];
const fnMeta = [];
let textLen = 0;
let manOff = 0;
let stOff = 0;
for (const [nm, code] of entries) {
  const off = textLen;
  if (nm === "__zabi_manifest_ptr") manOff = off;
  if (nm === "__zabi_state_ptr") stOff = off;
  textParts.push(code);
  textLen += code.length;
  fnMeta.push([nm, off, code.length]);
}
const text = Buffer.concat(textParts);

if (fmt === "elf") {
  const eMachine = arch === "x86_64" ? 62 : arch === "arm64" ? 183 : 243;
  const eFlags = arch === "riscv64" ? 4 : 0;

  function packRela(offset, symIdx, rType, addend) {
    const b = Buffer.alloc(24);
    b.writeBigUInt64LE(BigInt(offset), 0);
    b.writeBigUInt64LE((BigInt(symIdx) << 32n) | BigInt(rType >>> 0), 8);
    b.writeBigInt64LE(BigInt(addend), 16);
    return b;
  }
  function packSym(noff, info, other, shndx, val, sz) {
    const b = Buffer.alloc(24);
    b.writeUInt32LE(noff, 0);
    b.writeUInt8(info, 4);
    b.writeUInt8(other, 5);
    b.writeUInt16LE(shndx, 6);
    b.writeBigUInt64LE(BigInt(val), 8);
    b.writeBigUInt64LE(BigInt(sz), 16);
    return b;
  }

  const localSyms = [
    packSym(0, 0, 0, 0, 0, 0),
    packSym(0, 3, 0, 2, 0, 0), // [1] SECTION .rodata
    packSym(0, 3, 0, 3, 0, 0), // [2] SECTION .bss
  ];
  const strParts = [Buffer.from([0])];
  let strLen = 1;
  function addStr(s) {
    const noff = strLen;
    const nb = Buffer.concat([encodeAscii(s), Buffer.from([0])]);
    strParts.push(nb);
    strLen += nb.length;
    return noff;
  }

  let rela;
  if (arch === "x86_64") {
    rela = Buffer.concat([
      packRela(manOff + 3, 1, 2, -4), // R_X86_64_PC32
      packRela(stOff + 3, 2, 2, -4),
    ]);
  } else if (arch === "arm64") {
    rela = Buffer.concat([
      packRela(manOff, 1, 275, 0),     // R_AARCH64_ADR_PREL_PG_HI21
      packRela(manOff + 4, 1, 277, 0), // R_AARCH64_ADD_ABS_LO12_NC
      packRela(stOff, 2, 275, 0),
      packRela(stOff + 4, 2, 277, 0),
    ]);
  } else {
    // RISC-V: add local labels [3]=.Lman (val=manOff) and [4]=.Lst (val=stOff) for PCREL_LO12_I.
    localSyms.push(packSym(addStr(".Lman"), 0, 0, 1, manOff, 0));
    localSyms.push(packSym(addStr(".Lst"), 0, 0, 1, stOff, 0));
    rela = Buffer.concat([
      packRela(manOff, 1, 23, 0),      // R_RISCV_PCREL_HI20
      packRela(manOff + 4, 3, 24, 0),  // R_RISCV_PCREL_LO12_I
      packRela(stOff, 2, 23, 0),
      packRela(stOff + 4, 4, 24, 0),
    ]);
  }

  const firstGlobalIdx = localSyms.length;
  const gsyms = [
    ["__zed_zabi_v1_manifest", 17, 0, 2, 0, 128],
    ["g_s1_bigint_active", 17, 2, 3, 304, 8],
    ...fnMeta.map(([nm, off, sz]) => [nm, 18, 2, 1, off, sz]),
  ];
  const symParts = [...localSyms];
  for (const [nm, info, other, shndx, val, sz] of gsyms) {
    symParts.push(packSym(addStr(nm), info, other, shndx, val, sz));
  }
  const symtab = Buffer.concat(symParts);
  const strtab = Buffer.concat(strParts);

  const shnames = ["", ".text", ".rodata", ".bss", ".rela.text", ".symtab", ".strtab", ".shstrtab", ".note.GNU-stack"];
  const shstrParts = [];
  const shOffs = [];
  let shstrLen = 0;
  for (const nm of shnames) {
    shOffs.push(shstrLen);
    const nb = Buffer.concat([encodeAscii(nm), Buffer.from([0])]);
    shstrParts.push(nb);
    shstrLen += nb.length;
  }
  const shstrtab = Buffer.concat(shstrParts);

  const bodyParts = [Buffer.alloc(64)];
  let bodyLen = 64;
  function appendBuf(b) { bodyParts.push(b); bodyLen += b.length; }
  function padTo(align) { const r = bodyLen % align; if (r !== 0) appendBuf(Buffer.alloc(align - r)); }

  padTo(16); const textOff = bodyLen; appendBuf(text);
  padTo(16); const roOff = bodyLen; appendBuf(rodata);
  padTo(8);  const relaOff = bodyLen; appendBuf(rela);
  padTo(8);  const symOff = bodyLen; appendBuf(symtab);
  const strOff = bodyLen; appendBuf(strtab);
  const shstrOff = bodyLen; appendBuf(shstrtab);
  padTo(8);  const shOff = bodyLen;

  const ehdr = bodyParts[0];
  Buffer.from([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]).copy(ehdr, 0);
  ehdr.writeUInt16LE(1, 16);
  ehdr.writeUInt16LE(eMachine, 18);
  ehdr.writeUInt32LE(1, 20);
  ehdr.writeBigUInt64LE(BigInt(shOff), 40);
  ehdr.writeUInt32LE(eFlags, 48);
  ehdr.writeUInt16LE(64, 52);
  ehdr.writeUInt16LE(64, 58);
  ehdr.writeUInt16LE(9, 60);
  ehdr.writeUInt16LE(7, 62);

  function shdr(noff, typ, flg, off, sz, lnk, inf, alg, esz) {
    const b = Buffer.alloc(64);
    b.writeUInt32LE(noff, 0);
    b.writeUInt32LE(typ, 4);
    b.writeBigUInt64LE(BigInt(flg), 8);
    b.writeBigUInt64LE(BigInt(off), 24);
    b.writeBigUInt64LE(BigInt(sz), 32);
    b.writeUInt32LE(lnk, 40);
    b.writeUInt32LE(inf, 44);
    b.writeBigUInt64LE(BigInt(alg), 48);
    b.writeBigUInt64LE(BigInt(esz), 56);
    return b;
  }

  const shdrs = Buffer.concat([
    shdr(shOffs[0], 0, 0, 0, 0, 0, 0, 0, 0),
    shdr(shOffs[1], 1, 6, textOff, text.length, 0, 0, 16, 0),
    shdr(shOffs[2], 1, 2, roOff, rodata.length, 0, 0, 16, 0),
    shdr(shOffs[3], 8, 3, roOff + rodata.length, 4096, 0, 0, 16, 0),
    shdr(shOffs[4], 4, 64, relaOff, rela.length, 5, 1, 8, 24),
    shdr(shOffs[5], 2, 0, symOff, symtab.length, 6, firstGlobalIdx, 8, 24),
    shdr(shOffs[6], 3, 0, strOff, strtab.length, 0, 0, 1, 0),
    shdr(shOffs[7], 3, 0, shstrOff, shstrtab.length, 0, 0, 1, 0),
    shdr(shOffs[8], 1, 0, shOff, 0, 0, 0, 1, 0),
  ]);
  fs.writeFileSync(outPath, Buffer.concat([...bodyParts, shdrs]));
  process.exit(0);
}

if (fmt === "macho") {
  const cputype = arch === "arm64" ? 0x0100000c : 0x01000007;
  const cpusubtype = arch === "arm64" ? 0 : 3;
  const nsects = 3; // __text, __const, __bss
  const segCmdSize = 72 + nsects * 80;
  const sizeofcmds = segCmdSize + 24 + 24; // LC_SEGMENT_64 + LC_BUILD_VERSION + LC_SYMTAB
  const textOff = alignUp(32 + sizeofcmds, 16);
  const roOff = alignUp(textOff + text.length, 16);
  const fileEnd = roOff + rodata.length;
  const filesize = fileEnd - textOff;
  const roVm = roOff - textOff;
  const bssVm = alignUp(filesize, 16);
  const vmsize = bssVm + 4096;

  // Symbol table: index 0 = ___zed_zabi_v1_manifest (GLOBAL), index 1 = ___zabi_manifest_local (PEXT),
  // index 2 = ___zabi_state_local (PEXT), index 3 = _g_s1_bigint_active (PEXT), rest = leaf fns (PEXT).
  const syms = [
    ["___zed_zabi_v1_manifest", 0x0f, 2, roVm],
    ["___zabi_manifest_local",  0x1f, 2, roVm],
    ["___zabi_state_local",     0x1f, 3, bssVm],
    ["_g_s1_bigint_active",     0x1f, 3, bssVm + 304],
    ...fnMeta.map(([nm, off]) => ["_" + nm, 0x1f, 1, off]),
  ];

  function packMachoReloc(off, symIdx, pcrel, rlen, rtype) {
    const b = Buffer.alloc(8);
    b.writeInt32LE(off, 0);
    const info = (symIdx & 0xffffff) | ((pcrel ? 1 : 0) << 24) | ((rlen & 3) << 25) | (1 << 27) | ((rtype & 0xf) << 28);
    b.writeUInt32LE(info >>> 0, 4);
    return b;
  }

  let relBs;
  let nreloc;
  if (arch === "x86_64") {
    relBs = Buffer.concat([
      packMachoReloc(manOff + 3, 1, 1, 2, 1), // X86_64_RELOC_SIGNED
      packMachoReloc(stOff + 3, 2, 1, 2, 1),
    ]);
    nreloc = 2;
  } else {
    relBs = Buffer.concat([
      packMachoReloc(manOff, 1, 1, 2, 3),     // ARM64_RELOC_PAGE21
      packMachoReloc(manOff + 4, 1, 0, 2, 4), // ARM64_RELOC_PAGEOFF12
      packMachoReloc(stOff, 2, 1, 2, 3),
      packMachoReloc(stOff + 4, 2, 0, 2, 4),
    ]);
    nreloc = 4;
  }

  const relOff = alignUp(fileEnd, 8);
  const symOff = alignUp(relOff + relBs.length, 8);
  const strParts = [Buffer.from([0])];
  let strLen = 1;
  const nlistParts = [];
  for (const [nm, ntype, nsect, nval] of syms) {
    const noff = strLen;
    const nb = Buffer.concat([encodeAscii(nm), Buffer.from([0])]);
    strParts.push(nb);
    strLen += nb.length;
    const nl = Buffer.alloc(16);
    nl.writeUInt32LE(noff, 0);
    nl.writeUInt8(ntype, 4);
    nl.writeUInt8(nsect, 5);
    nl.writeUInt16LE(0, 6);
    nl.writeBigUInt64LE(BigInt(nval), 8);
    nlistParts.push(nl);
  }
  const nlistBs = Buffer.concat(nlistParts);
  const strBs = Buffer.concat(strParts);
  const strOff = symOff + nlistBs.length;

  function fixed16(s) {
    const b = Buffer.alloc(16);
    Buffer.from(s, "ascii").copy(b, 0, 0, Math.min(16, s.length));
    return b;
  }
  function sect64(sectname, segname, addr, size, offset, align, reloff, nrel, flags) {
    const b = Buffer.alloc(80);
    fixed16(sectname).copy(b, 0);
    fixed16(segname).copy(b, 16);
    b.writeBigUInt64LE(BigInt(addr), 32);
    b.writeBigUInt64LE(BigInt(size), 40);
    b.writeUInt32LE(offset, 48);
    b.writeUInt32LE(align, 52);
    b.writeUInt32LE(reloff, 56);
    b.writeUInt32LE(nrel, 60);
    b.writeUInt32LE(flags >>> 0, 64);
    return b;
  }

  const hdr = Buffer.alloc(32);
  hdr.writeUInt32LE(0xfeedfacf, 0);
  hdr.writeUInt32LE(cputype >>> 0, 4);
  hdr.writeUInt32LE(cpusubtype >>> 0, 8);
  hdr.writeUInt32LE(1, 12); // MH_OBJECT
  hdr.writeUInt32LE(3, 16); // ncmds
  hdr.writeUInt32LE(sizeofcmds, 20);

  const seg = Buffer.alloc(72);
  seg.writeUInt32LE(0x19, 0); // LC_SEGMENT_64
  seg.writeUInt32LE(segCmdSize, 4);
  seg.writeBigUInt64LE(0n, 24);
  seg.writeBigUInt64LE(BigInt(vmsize), 32);
  seg.writeBigUInt64LE(BigInt(textOff), 40);
  seg.writeBigUInt64LE(BigInt(filesize), 48);
  seg.writeUInt32LE(7, 56);
  seg.writeUInt32LE(7, 60);
  seg.writeUInt32LE(nsects, 64);

  const sText = sect64("__text", "__TEXT", 0, text.length, textOff, 4, relOff, nreloc, 0x80000400);
  const sConst = sect64("__const", "__TEXT", roVm, rodata.length, roOff, 4, 0, 0, 0);
  const sBss = sect64("__bss", "__DATA", bssVm, 4096, 0, 4, 0, 0, 1);

  const bv = Buffer.alloc(24);
  bv.writeUInt32LE(0x32, 0); // LC_BUILD_VERSION
  bv.writeUInt32LE(24, 4);
  bv.writeUInt32LE(1, 8);          // PLATFORM_MACOS
  bv.writeUInt32LE(0x000d0000, 12); // minos 13.0
  bv.writeUInt32LE(0x000e0000, 16); // sdk 14.0

  const st = Buffer.alloc(24);
  st.writeUInt32LE(0x02, 0); // LC_SYMTAB
  st.writeUInt32LE(24, 4);
  st.writeUInt32LE(symOff, 8);
  st.writeUInt32LE(syms.length, 12);
  st.writeUInt32LE(strOff, 16);
  st.writeUInt32LE(strBs.length, 20);

  const parts = [hdr, seg, sText, sConst, sBss, bv, st];
  let curLen = 32 + sizeofcmds;
  function padTo(target) { if (target > curLen) { parts.push(Buffer.alloc(target - curLen)); curLen = target; } }
  padTo(textOff); parts.push(text); curLen += text.length;
  padTo(roOff); parts.push(rodata); curLen += rodata.length;
  padTo(relOff); parts.push(relBs); curLen += relBs.length;
  padTo(symOff); parts.push(nlistBs); curLen += nlistBs.length;
  parts.push(strBs);
  fs.writeFileSync(outPath, Buffer.concat(parts));
  process.exit(0);
}

if (fmt === "pe") {
  const machine = arch === "arm64" ? 0xaa64 : 0x8664;
  // Symbols: [0] = __zed_zabi_v1_manifest (sec 2), [1] = zabi_state_bss (sec 3),
  // [2] = g_s1_bigint_active (sec 3, off 304), [3..] = leaf fns (sec 1).
  const syms = [
    ["__zed_zabi_v1_manifest", 2, 0, false],
    ["zabi_state_bss",         3, 0, false],
    ["g_s1_bigint_active",     3, 304, false],
    ...fnMeta.map(([nm, off]) => [nm, 1, off, true]),
  ];

  function packCoffReloc(off, symIdx, rtype) {
    const b = Buffer.alloc(10);
    b.writeUInt32LE(off, 0);
    b.writeUInt32LE(symIdx, 4);
    b.writeUInt16LE(rtype, 8);
    return b;
  }

  let relBs;
  let nreloc;
  if (arch === "x86_64") {
    relBs = Buffer.concat([
      packCoffReloc(manOff + 3, 0, 4), // IMAGE_REL_AMD64_REL32
      packCoffReloc(stOff + 3, 1, 4),
    ]);
    nreloc = 2;
  } else {
    relBs = Buffer.concat([
      packCoffReloc(manOff, 0, 4),     // IMAGE_REL_ARM64_PAGEBASE_REL21
      packCoffReloc(manOff + 4, 0, 6), // IMAGE_REL_ARM64_PAGEOFFSET_12A
      packCoffReloc(stOff, 1, 4),
      packCoffReloc(stOff + 4, 1, 6),
    ]);
    nreloc = 4;
  }

  const nsects = 3; // .text, .rdata, .bss
  const textOff = alignUp(20 + nsects * 40, 16);
  const relOff = alignUp(textOff + text.length, 4);
  const rdataOff = alignUp(relOff + relBs.length, 16);
  const symOff = alignUp(rdataOff + rodata.length, 4);

  const strParts = [Buffer.alloc(4)];
  let strLen = 4;
  const symParts = [];
  for (const [nm, secIdx, val, isFunc] of syms) {
    const s = Buffer.alloc(18);
    const nb = encodeAscii(nm);
    if (nb.length <= 8) {
      nb.copy(s, 0);
    } else {
      s.writeUInt32LE(0, 0);
      s.writeUInt32LE(strLen, 4);
      const nul = Buffer.concat([nb, Buffer.from([0])]);
      strParts.push(nul);
      strLen += nul.length;
    }
    s.writeUInt32LE(val, 8);
    s.writeUInt16LE(secIdx, 12);
    s.writeUInt16LE(isFunc ? 0x20 : 0, 14);
    s.writeUInt8(2, 16); // IMAGE_SYM_CLASS_EXTERNAL
    s.writeUInt8(0, 17);
    symParts.push(s);
  }
  strParts[0].writeUInt32LE(strLen, 0);
  const symBs = Buffer.concat(symParts);
  const strBs = Buffer.concat(strParts);

  const hdr = Buffer.alloc(20);
  hdr.writeUInt16LE(machine, 0);
  hdr.writeUInt16LE(nsects, 2);
  hdr.writeUInt32LE(symOff, 8);
  hdr.writeUInt32LE(syms.length, 12);

  function coffSec(name, rawSz, rawOff, rOff, nRel, chars) {
    const b = Buffer.alloc(40);
    Buffer.from(name, "ascii").copy(b, 0, 0, Math.min(8, name.length));
    b.writeUInt32LE(rawSz, 16);
    b.writeUInt32LE(rawOff, 20);
    b.writeUInt32LE(rOff, 24);
    b.writeUInt16LE(nRel, 32);
    b.writeUInt32LE(chars >>> 0, 36);
    return b;
  }

  const sText = coffSec(".text", text.length, textOff, relOff, nreloc, 0x60500020);
  const sRdata = coffSec(".rdata", rodata.length, rdataOff, 0, 0, 0x40500040);
  const sBss = coffSec(".bss", 4096, 0, 0, 0, 0xc0500080);

  const parts = [hdr, sText, sRdata, sBss];
  let curLen = 20 + nsects * 40;
  function padTo(target) { if (target > curLen) { parts.push(Buffer.alloc(target - curLen)); curLen = target; } }
  padTo(textOff); parts.push(text); curLen += text.length;
  padTo(relOff); parts.push(relBs); curLen += relBs.length;
  padTo(rdataOff); parts.push(rodata); curLen += rodata.length;
  padTo(symOff); parts.push(symBs); curLen += symBs.length;
  parts.push(strBs);
  fs.writeFileSync(outPath, Buffer.concat(parts));
  process.exit(0);
}

throw new Error(`unsupported format: ${fmt}`);
NODE
}

verify_binary_format_and_arch() {
  local bin_path="$1"
  local want_fmt="$2"
  local want_arch="$3"
  if command -v node >/dev/null 2>&1; then
    if ! node - "$bin_path" "$want_fmt" "$want_arch" <<'NODE'
const fs = require("node:fs");

const [filePath, fmt, arch] = process.argv.slice(2);
const fd = fs.openSync(filePath, "r");
const buf = Buffer.alloc(4096);
const n = fs.readSync(fd, buf, 0, 4096, 0);
fs.closeSync(fd);
const raw = buf.subarray(0, n);

function fail(msg) {
  console.error(msg);
  process.exit(1);
}

if (fmt === "elf") {
  if (raw.length < 20 || !raw.subarray(0, 4).equals(Buffer.from([0x7f, 0x45, 0x4c, 0x46]))) {
    fail(`expected ELF binary for ${filePath}, got magic 0x${raw.subarray(0, 4).toString("hex")}`);
  }
  if (raw[4] !== 2 || raw[5] !== 1) {
    fail(`expected 64-bit little-endian ELF for ${filePath}, got class=${raw[4]} data=${raw[5]}`);
  }
  const eMachine = raw.readUInt16LE(18);
  const wantMap = { x86_64: 62, arm64: 183, riscv64: 243 };
  if (!(arch in wantMap) || eMachine !== wantMap[arch]) {
    fail(`ELF e_machine mismatch for ${filePath}: expected ${wantMap[arch]} (${arch}), got ${eMachine}`);
  }
} else if (fmt === "pe") {
  if (raw.length < 64 || raw[0] !== 0x4d || raw[1] !== 0x5a) {
    fail(`expected PE/MZ binary for ${filePath}`);
  }
  const peOff = raw.readUInt32LE(60);
  if (peOff + 6 > raw.length || !raw.subarray(peOff, peOff + 4).equals(Buffer.from([0x50, 0x45, 0x00, 0x00]))) {
    fail(`missing PE header signature in ${filePath}`);
  }
  const machine = raw.readUInt16LE(peOff + 4);
  const wantMap = { x86_64: 0x8664, arm64: 0xaa64 };
  if (!(arch in wantMap) || machine !== wantMap[arch]) {
    fail(`PE Machine mismatch for ${filePath}: expected 0x${wantMap[arch].toString(16)}, got 0x${machine.toString(16)}`);
  }
} else if (fmt === "macho") {
  if (raw.length < 8 || raw.readUInt32LE(0) !== 0xfeedfacf) {
    fail(`expected 64-bit little-endian Mach-O binary for ${filePath}`);
  }
  const cputype = raw.readUInt32LE(4);
  const wantMap = { x86_64: 0x01000007, arm64: 0x0100000c };
  if (!(arch in wantMap) || cputype !== wantMap[arch]) {
    fail(`Mach-O cputype mismatch for ${filePath}: expected 0x${wantMap[arch].toString(16)}, got 0x${cputype.toString(16)}`);
  }
} else if (fmt === "wasm") {
  if (arch !== "wasm32" || raw.length < 8 || !raw.subarray(0, 8).equals(Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]))) {
    fail(`expected Wasm v1 module for ${filePath}`);
  }
} else {
  fail(`unsupported binary format check: ${fmt}`);
}
NODE
    then
      rm -f "$bin_path"
      die "binary format/architecture verification failed for ${bin_path} (expected format=${want_fmt}, arch=${want_arch})"
    fi
  fi
}

build_one_plugin() {
  local stem="$1"
  local kind="$2"
  local isa_id="$3"
  local os_id="$4"
  local os_policy="$5"
  local pair_mask="$6"
  local caps="$7"
  local target_slug="$8"
  local os_default_slug="$9"
  local out_file="${BACKEND_DIR}/${stem}${EXT}"

  rm -f "$out_file"

  case "$FORMAT" in
    elf)
      local mp_obj="${WORK_DIR}/${stem}_manifest_prims.o"
      emit_zabi_manifest_prims_artifact "elf" "$TARGET_ARCH" "$mp_obj" \
        "$stem" "$kind" "$isa_id" "$os_id" "$os_policy" "$pair_mask" "$caps" \
        "$target_slug" "$os_default_slug"
      "$PURE_LINKER" -shared -nostdlib --build-id=none \
        -soname "${stem}.so" \
        -z relro -z now -z noexecstack \
        "--version-script=${ELF_MAP}" \
        "$mp_obj" "$PURE_ZABI_ABI_OBJ" -o "$out_file"
      chmod 0755 "$out_file"
      ;;
    macho)
      local mp_obj="${WORK_DIR}/${stem}_manifest_prims.o"
      emit_zabi_manifest_prims_artifact "macho" "$TARGET_ARCH" "$mp_obj" \
        "$stem" "$kind" "$isa_id" "$os_id" "$os_policy" "$pair_mask" "$caps" \
        "$target_slug" "$os_default_slug"
      "$PURE_LINKER" -dylib -arch "$TARGET_ARCH" -platform_version macos 13.0 13.0 \
        -install_name "@rpath/${stem}.dylib" \
        -exported_symbols_list "$MACHO_EXP" \
        "$mp_obj" "$PURE_ZABI_ABI_OBJ" -o "$out_file"
      chmod 0755 "$out_file"
      ;;
    pe)
      local pe_machine="x64"
      if [ "$TARGET_ARCH" = "arm64" ]; then
        pe_machine="arm64"
      fi
      local mp_obj="${WORK_DIR}/${stem}_manifest_prims.obj"
      emit_zabi_manifest_prims_artifact "pe" "$TARGET_ARCH" "$mp_obj" \
        "$stem" "$kind" "$isa_id" "$os_id" "$os_policy" "$pair_mask" "$caps" \
        "$target_slug" "$os_default_slug"
      "$PURE_LINKER" /nologo /dll /noentry "/machine:${pe_machine}" "/def:${PE_DEF}" \
        "/out:${out_file}" "$mp_obj" "$PURE_ZABI_ABI_OBJ" >/dev/null
      rm -f "${out_file%.dll}.lib" "${out_file%.dll}.exp"
      chmod 0755 "$out_file"
      ;;
    wasm)
      emit_zabi_manifest_prims_artifact "wasm" "wasm32" "$out_file" \
        "$stem" "$kind" "$isa_id" "$os_id" "$os_policy" "$pair_mask" "$caps" \
        "$target_slug" "$os_default_slug"
      chmod 0644 "$out_file"
      ;;
  esac

  [ -s "$out_file" ] || die "failed to produce non-empty pure-Zed plugin binary: ${out_file}"
  verify_binary_format_and_arch "$out_file" "$FORMAT" "$TARGET_ARCH"
  log "  built ${stem}${EXT} (${TARGET_TRIPLE} pure-Zed ZABI v1) -> ${out_file}"
}

log "==> Building all 12 pure-Zed ZABI v1 backend/OS plugins (target=${TARGET_TRIPLE}, compiler=${ZEDC_BIN}${TAG_OVERRIDE:+, tag=${TAG_OVERRIDE}}) into ${BACKEND_DIR}"
BUILT_COUNT=0
for spec in "${PLUGIN_SPECS[@]}"; do
  IFS='|' read -r stem _zed_rel kind isa_id os_id os_policy pair_mask caps target_slug os_def <<< "$spec"
  build_one_plugin "$stem" "$kind" "$isa_id" "$os_id" "$os_policy" "$pair_mask" "$caps" \
    "$target_slug" "$os_def"
  BUILT_COUNT=$((BUILT_COUNT + 1))
done

[ "$BUILT_COUNT" -eq 12 ] || die "expected 12 plugins built, got ${BUILT_COUNT}"
log "==> Done: built ${BUILT_COUNT} pure-Zed ZABI v1 plugins in ${BACKEND_DIR}"
