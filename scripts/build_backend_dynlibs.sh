#!/usr/bin/env bash
# Build all 12 orthogonal ZABI v1 loadable compiler backend & OS-intrinsic shared libraries:
#   - 8 ISA backends: libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}.{so,dylib,dll,wasm}
#   - 4 OS layers:    libzed_os_{linux,macos,windows,wasi}.{so,dylib,dll,wasm}
#
# Pure-Zed Zero-C-Shim build ONLY: compiles the real pure-Zed plugin sources under
# zed/backend/{plugins,os_plugins}/*.zed directly through `$ZEDC_BIN build --emit=dylib`.
# Installs into <out_dir>/lib/zed/backends/ (NEVER bin/lib/) with zero C compiler invocations
# and zero synthetic binary stub generators.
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
ZERO_C_SHIM=1
VERIFY_ZED=0
QUIET=0

usage() {
  cat <<'EOF'
Usage: build_backend_dynlibs.sh [options] <out_dir>

Builds all 12 orthogonal ZABI v1 shared libraries (8 libzed_be_* + 4 libzed_os_*)
from zed/backend/{plugins,os_plugins}/*.zed into <out_dir>/lib/zed/backends/
(never bin/lib/) via `$ZEDC_BIN build --emit=dylib` (Zero-C-Shim mandatory).

Options:
  -o, --out-dir <dir>   Output prefix directory (required unless given positionally)
  --format <fmt>        Output format: auto | elf | macho | pe | wasm (default: auto)
  --arch <arch>         Target arch: auto | x86_64 | arm64 | riscv64 | wasm32 (default: auto)
  --target <triple>     Explicit Zed target triple (e.g. x86_64-linux, aarch64-macos, wasm32-wasi)
  --zero-c-shim         Enforce pure-Zed Zero-C-Shim build (always active)
  --compiler <bin>      Zed compiler binary path (default: $ZEDC_BIN or $ZED_COMPILER)
  --ld <linker>         Pure linker override (ld.lld|ld|ld64.lld|lld-link|wasm-ld; refuses C compilers)
  --tag <ver>           Optional release tag metadata
  --verify-zed          Typecheck all 12 pure-Zed plugin sources before building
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
      shift 2
      ;;
    --allow-c-plugins|--allow-c-plugins=*)
      die "--allow-c-plugins is forbidden: Zero-C-Shim pure-Zed compilation via \$ZEDC_BIN build --emit=dylib is mandatory"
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
    ld.lld|ld.lld-*|ld|ld.bfd|ld64.lld|lld-link|lld-link.exe|wasm-ld) ;;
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

case "$BACKEND_DIR" in
  *bin/lib/*|*bin/lib64/*)
    die "forbidden backend output path containing bin/lib/: $BACKEND_DIR"
    ;;
esac

# Resolve format, arch, and canonical Zed target triple.
HOST_UNAME_S="$(uname -s 2>/dev/null || echo Linux)"
HOST_UNAME_M="$(uname -m 2>/dev/null || echo x86_64)"

case "$HOST_UNAME_S" in
  Linux*)                       HOST_FORMAT="elf" ;;
  Darwin*)                      HOST_FORMAT="macho" ;;
  MINGW*|MSYS*|CYGWIN*|Windows*) HOST_FORMAT="pe" ;;
  *)                            HOST_FORMAT="unknown" ;;
esac

case "$HOST_UNAME_M" in
  x86_64|amd64|AMD64)   HOST_ARCH="x86_64" ;;
  aarch64|arm64|ARM64)  HOST_ARCH="arm64" ;;
  riscv64)              HOST_ARCH="riscv64" ;;
  *)                    HOST_ARCH="$HOST_UNAME_M" ;;
esac

if [ -n "$TARGET_TRIPLE" ]; then
  case "$TARGET_TRIPLE" in
    x86_64-linux|x86_64-unknown-linux-*)   FORMAT="elf";   TARGET_ARCH="x86_64";  TARGET_TRIPLE="x86_64-linux" ;;
    aarch64-linux|arm64-linux)             FORMAT="elf";   TARGET_ARCH="arm64";   TARGET_TRIPLE="aarch64-linux" ;;
    riscv64-linux)                         FORMAT="elf";   TARGET_ARCH="riscv64"; TARGET_TRIPLE="riscv64-linux" ;;
    x86_64-macos|x86_64-apple-darwin)      FORMAT="macho"; TARGET_ARCH="x86_64";  TARGET_TRIPLE="x86_64-macos" ;;
    aarch64-macos|arm64-macos|arm64-apple-darwin) FORMAT="macho"; TARGET_ARCH="arm64"; TARGET_TRIPLE="aarch64-macos" ;;
    x86_64-windows|x86_64-pc-windows-*)    FORMAT="pe";    TARGET_ARCH="x86_64";  TARGET_TRIPLE="x86_64-windows" ;;
    aarch64-windows|arm64-windows)         FORMAT="pe";    TARGET_ARCH="arm64";   TARGET_TRIPLE="aarch64-windows" ;;
    wasm32-wasi|wasm32|wasm)               FORMAT="wasm";  TARGET_ARCH="wasm32";  TARGET_TRIPLE="wasm32-wasi" ;;
    *) die "unsupported --target '${TARGET_TRIPLE}'" ;;
  esac
else
  if [ "$FORMAT" = "auto" ]; then
    [ "$HOST_FORMAT" != "unknown" ] || die "unsupported host OS for --format auto: $HOST_UNAME_S"
    FORMAT="$HOST_FORMAT"
  fi
  if [ "$TARGET_ARCH" = "auto" ]; then
    if [ "$FORMAT" = "wasm" ]; then
      TARGET_ARCH="wasm32"
    else
      TARGET_ARCH="$HOST_ARCH"
    fi
  else
    case "$TARGET_ARCH" in
      x86_64|amd64|AMD64)   TARGET_ARCH="x86_64" ;;
      aarch64|arm64|ARM64)  TARGET_ARCH="arm64" ;;
      riscv64)              TARGET_ARCH="riscv64" ;;
      wasm32|wasm)          TARGET_ARCH="wasm32" ;;
      *)                    die "unsupported --arch '$TARGET_ARCH' (expected: auto|x86_64|arm64|riscv64|wasm32)" ;;
    esac
  fi
  case "${FORMAT}:${TARGET_ARCH}" in
    elf:x86_64)    TARGET_TRIPLE="x86_64-linux" ;;
    elf:arm64)     TARGET_TRIPLE="aarch64-linux" ;;
    elf:riscv64)   TARGET_TRIPLE="riscv64-linux" ;;
    macho:x86_64)  TARGET_TRIPLE="x86_64-macos" ;;
    macho:arm64)   TARGET_TRIPLE="aarch64-macos" ;;
    pe:x86_64)     TARGET_TRIPLE="x86_64-windows" ;;
    pe:arm64)      TARGET_TRIPLE="aarch64-windows" ;;
    wasm:wasm32)   TARGET_TRIPLE="wasm32-wasi" ;;
    *)
      die "unsupported format/arch combination '${FORMAT}' + '${TARGET_ARCH}' (supported: elf:{x86_64,arm64,riscv64}, macho:{x86_64,arm64}, pe:{x86_64,arm64}, wasm:wasm32)"
      ;;
  esac
fi

case "$FORMAT" in
  elf)   EXT=".so" ;;
  macho) EXT=".dylib" ;;
  pe)    EXT=".dll" ;;
  wasm)  EXT=".wasm" ;;
  *)     die "unsupported --format '$FORMAT' (expected: auto|elf|macho|pe|wasm)" ;;
esac

resolve_zedc_bin() {
  if [ -n "$ZEDC_BIN" ] && [ -x "$ZEDC_BIN" ]; then
    printf '%s\n' "$ZEDC_BIN"
    return
  fi
  local cand
  for cand in /tmp/stage2_latest /tmp/s1_v25 "$(command -v zedc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return
    fi
  done
  die "Zero-C-Shim pure-Zed plugin build requires an executable Zed compiler (pass --compiler <path> or set ZEDC_BIN; checked: ${ZEDC_BIN})"
}

# Canonical 12-plugin matrix compiling REAL pure-Zed sources under
# zed/backend/plugins/be_*_plugin.zed and zed/backend/os_plugins/os_*_plugin.zed.
PLUGIN_SPECS=(
  "libzed_be_x64|zed/backend/plugins/be_x64_plugin.zed"
  "libzed_be_arm64|zed/backend/plugins/be_arm64_plugin.zed"
  "libzed_be_riscv64|zed/backend/plugins/be_riscv64_plugin.zed"
  "libzed_be_wasm|zed/backend/plugins/be_wasm_plugin.zed"
  "libzed_be_kintex7|zed/backend/plugins/be_kintex7_plugin.zed"
  "libzed_be_ptx|zed/backend/plugins/be_ptx_plugin.zed"
  "libzed_be_spirv|zed/backend/plugins/be_spirv_plugin.zed"
  "libzed_be_mcu|zed/backend/plugins/be_mcu_plugin.zed"
  "libzed_os_linux|zed/backend/os_plugins/os_linux_plugin.zed"
  "libzed_os_macos|zed/backend/os_plugins/os_macos_plugin.zed"
  "libzed_os_windows|zed/backend/os_plugins/os_windows_plugin.zed"
  "libzed_os_wasi|zed/backend/os_plugins/os_wasi_plugin.zed"
)

ZEDC_BIN="$(resolve_zedc_bin)"

# Verify all 12 pure-Zed plugin sources exist (and optionally typecheck them).
for spec in "${PLUGIN_SPECS[@]}"; do
  IFS='|' read -r stem zed_rel <<< "$spec"
  zed_abs="${REPO_ROOT}/${zed_rel}"
  [ -f "$zed_abs" ] || die "missing pure-Zed plugin source for ${stem}: ${zed_abs}"
  if [ "$VERIFY_ZED" -eq 1 ]; then
    "$ZEDC_BIN" check "$zed_abs" >/dev/null
  fi
done

mkdir -p "$BACKEND_DIR"

verify_binary_format_and_arch() {
  local bin_path="$1"
  local want_fmt="$2"
  local want_arch="$3"
  if command -v node >/dev/null 2>&1; then
    if ! node - "$bin_path" "$want_fmt" "$want_arch" <<'NODE'
const fs = require("fs");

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
  if (!(arch in wantMap)) {
    fail(`unsupported ELF architecture for ${filePath}: ${JSON.stringify(arch)}`);
  }
  const want = wantMap[arch];
  if (eMachine !== want) {
    fail(`ELF e_machine mismatch for ${filePath}: expected ${want} (${arch}), got ${eMachine}`);
  }
} else if (fmt === "pe") {
  if (raw.length < 64 || raw[0] !== 0x4d || raw[1] !== 0x5a) {
    fail(`expected PE/MZ binary for ${filePath}, got magic 0x${raw.subarray(0, 2).toString("hex")}`);
  }
  const peOff = raw.readUInt32LE(60);
  if (peOff + 6 > raw.length || !raw.subarray(peOff, peOff + 4).equals(Buffer.from([0x50, 0x45, 0x00, 0x00]))) {
    fail(`missing PE header signature in ${filePath}`);
  }
  const machine = raw.readUInt16LE(peOff + 4);
  const wantMap = { x86_64: 0x8664, arm64: 0xaa64 };
  if (!(arch in wantMap)) {
    fail(`unsupported PE architecture for ${filePath}: ${JSON.stringify(arch)}`);
  }
  const want = wantMap[arch];
  if (machine !== want) {
    fail(`PE Machine mismatch for ${filePath}: expected 0x${want.toString(16).padStart(4, "0")} (${arch}), got 0x${machine.toString(16).padStart(4, "0")}`);
  }
} else if (fmt === "macho") {
  if (raw.length < 8 || raw.readUInt32LE(0) !== 0xfeedfacf) {
    fail(`expected 64-bit little-endian Mach-O binary for ${filePath}`);
  }
  const cputype = raw.readUInt32LE(4);
  const wantMap = { x86_64: 0x01000007, arm64: 0x0100000c };
  if (!(arch in wantMap)) {
    fail(`unsupported Mach-O architecture for ${filePath}: ${JSON.stringify(arch)}`);
  }
  const want = wantMap[arch];
  if (cputype !== want) {
    fail(`Mach-O cputype mismatch for ${filePath}: expected 0x${want.toString(16).padStart(8, "0")} (${arch}), got 0x${cputype.toString(16).padStart(8, "0")}`);
  }
} else if (fmt === "wasm") {
  if (arch !== "wasm32") {
    fail(`unsupported Wasm architecture for ${filePath}: ${JSON.stringify(arch)}`);
  }
  if (raw.length < 8 || !raw.subarray(0, 8).equals(Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]))) {
    fail(`expected Wasm v1 module for ${filePath}, got header 0x${raw.subarray(0, 8).toString("hex")}`);
  }
} else {
  fail(`unsupported binary format check: ${fmt}`);
}
NODE
    then
      rm -f "$bin_path"
      die "binary format/architecture verification failed for ${bin_path} (expected format=${want_fmt}, arch=${want_arch})"
    fi
  else
    local hdr
    hdr="$(od -An -tx1 -N 20 "$bin_path" | tr -s '[:space:]' ' ' | sed 's/^ //; s/ $//')"
    case "$want_fmt" in
      elf)
        case "$hdr" in
          "7f 45 4c 46 02 01 "*) ;;
          *) rm -f "$bin_path"; die "expected 64-bit LE ELF for ${bin_path}" ;;
        esac
        local m_lo m_hi want_lo=""
        m_lo="$(printf '%s\n' "$hdr" | awk '{print $19}')"
        m_hi="$(printf '%s\n' "$hdr" | awk '{print $20}')"
        case "$want_arch" in
          x86_64)  want_lo="3e" ;;
          arm64)   want_lo="b7" ;;
          riscv64) want_lo="f3" ;;
          *) rm -f "$bin_path"; die "unsupported ELF architecture for ${bin_path}: ${want_arch}" ;;
        esac
        if [ "$m_lo" != "$want_lo" ] || [ "$m_hi" != "00" ]; then
          rm -f "$bin_path"
          die "ELF e_machine mismatch for ${bin_path}: expected 0x00${want_lo} (${want_arch}), got 0x${m_hi}${m_lo}"
        fi
        ;;
      wasm)
        [ "$want_arch" = "wasm32" ] || { rm -f "$bin_path"; die "unsupported Wasm architecture for ${bin_path}: ${want_arch}"; }
        case "$hdr" in
          "00 61 73 6d 01 00 00 00"*) ;;
          *) rm -f "$bin_path"; die "expected Wasm v1 module for ${bin_path}" ;;
        esac
        ;;
      *)
        rm -f "$bin_path"
        die "node required to verify ${want_fmt} header for ${bin_path}"
        ;;
    esac
  fi
}

build_one_plugin() {
  local stem="$1"
  local zed_rel="$2"
  local zed_abs="${REPO_ROOT}/${zed_rel}"
  local out_file="${BACKEND_DIR}/${stem}${EXT}"

  rm -f "$out_file"

  local builder_bin="$ZEDC_BIN"
  local sibling_cross
  sibling_cross="$(dirname "$ZEDC_BIN")/zedc-cross"
  if [ -x "$sibling_cross" ]; then
    builder_bin="$sibling_cross"
  fi

  local -a build_cmd=(
    "$builder_bin" build
    --emit=dylib
    --target "$TARGET_TRIPLE"
    "$zed_abs"
    -o "$out_file"
  )

  if [ -n "$LD_OVERRIDE" ]; then
    ZED_LD="$LD_OVERRIDE" "${build_cmd[@]}"
  else
    "${build_cmd[@]}"
  fi

  [ -s "$out_file" ] || die "failed to produce non-empty pure-Zed plugin binary via \$ZEDC_BIN build --emit=dylib: ${out_file}"

  case "$FORMAT" in
    wasm) chmod 0644 "$out_file" ;;
    *)    chmod 0755 "$out_file" ;;
  esac

  verify_binary_format_and_arch "$out_file" "$FORMAT" "$TARGET_ARCH"
  log "  built ${stem}${EXT} (${TARGET_TRIPLE} via pure-Zed --emit=dylib) -> ${out_file}"
}

log "==> Building all 12 pure-Zed ZABI v1 backend/OS plugins (target=${TARGET_TRIPLE}, compiler=${ZEDC_BIN}${TAG_OVERRIDE:+, tag=${TAG_OVERRIDE}}) into ${BACKEND_DIR}"
BUILT_COUNT=0
for spec in "${PLUGIN_SPECS[@]}"; do
  IFS='|' read -r stem zed_rel <<< "$spec"
  build_one_plugin "$stem" "$zed_rel"
  BUILT_COUNT=$((BUILT_COUNT + 1))
done

[ "$BUILT_COUNT" -eq 12 ] || die "expected 12 plugins built, got ${BUILT_COUNT}"
log "==> Done: built ${BUILT_COUNT} pure-Zed ZABI v1 plugins in ${BACKEND_DIR}"
