#!/usr/bin/env bash
# Package platform-specific VS Code VSIX extensions (6 OS/arch targets) + 1 universal fallback VSIX.
# Each platform VSIX bundles ONLY the matching same-arch/OS host `zedc` binary (NEVER `zedc-cross`,
# `zedi`, `zedsh`, or cross-platform binaries) and audits binary magic + CPU machine ID fail-closed.
set -euo pipefail

VERSION=""
ASSETS_DIR=""
EXT_SRC_DIR="zed/tooling/vscode_ext"
OUT_DIR=""
VSCE_BIN=""
PRE_RELEASE="false"
REQUIRE_ALL_PLATFORMS="true"

while [ $# -gt 0 ]; do
  case "$1" in
    --version) VERSION="$2"; shift 2 ;;
    --assets-dir) ASSETS_DIR="$2"; shift 2 ;;
    --ext-dir) EXT_SRC_DIR="$2"; shift 2 ;;
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --vsce) VSCE_BIN="$2"; shift 2 ;;
    --pre-release) PRE_RELEASE="true"; shift ;;
    --allow-partial) REQUIRE_ALL_PLATFORMS="false"; shift ;;
    *) echo "error: unknown option '$1'" >&2; exit 2 ;;
  esac
done

[ -n "$VERSION" ] || { echo "error: --version is required" >&2; exit 2; }
[ -n "$OUT_DIR" ] || { echo "error: --out-dir is required" >&2; exit 2; }
[ -n "$VSCE_BIN" ] || { echo "error: --vsce is required" >&2; exit 2; }
[ -x "$VSCE_BIN" ] || { echo "error: vsce not executable: $VSCE_BIN" >&2; exit 2; }
[ -d "$EXT_SRC_DIR" ] || { echo "error: ext dir not found: $EXT_SRC_DIR" >&2; exit 2; }

mkdir -p "$OUT_DIR"
OUT_DIR="$(cd "$OUT_DIR" && pwd -P)"
EXT_SRC_DIR="$(cd "$EXT_SRC_DIR" && pwd -P)"
VSCE_BIN="$(cd "$(dirname "$VSCE_BIN")" && pwd -P)/$(basename "$VSCE_BIN")"
if [ -n "$ASSETS_DIR" ]; then
  ASSETS_DIR="$(cd "$ASSETS_DIR" && pwd -P)"
fi

PRE_FLAG=()
if [ "$PRE_RELEASE" = "true" ]; then
  PRE_FLAG=(--pre-release)
fi

WORK_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/zed-vscode-pkg.XXXXXX")"
trap 'rm -rf --one-file-system --preserve-root=all "$WORK_ROOT"' EXIT

verify_binary_target() {
  local bin_path="$1"
  local vsce_target="$2"
  node -e '
    const fs = require("node:fs");
    const [p, target] = process.argv.slice(1);
    const buf = fs.readFileSync(p);
    if (buf.length < 64) throw new Error(`Binary too small (${buf.length}B): ${p}`);
    const u16 = (o) => buf.readUInt16LE(o);
    const u32 = (o) => buf.readUInt32LE(o);
    const u32be = (o) => buf.readUInt32BE(o);
    if (target === "linux-x64" || target === "linux-arm64") {
      if (buf[0] !== 0x7f || buf[1] !== 0x45 || buf[2] !== 0x4c || buf[3] !== 0x46) {
        throw new Error(`${target}: not ELF64 (${p})`);
      }
      if (buf[4] !== 2) throw new Error(`${target}: not 64-bit ELF (${p})`);
      const mach = u16(18);
      const want = target === "linux-x64" ? 62 : 183;
      if (mach !== want) throw new Error(`${target}: ELF e_machine=${mach}, expected ${want}`);
    } else if (target === "darwin-x64" || target === "darwin-arm64") {
      const m = u32(0);
      const mbe = u32be(0);
      const isMacho64 = (m === 0xfeedfacf);
      const isFat = (mbe === 0xcafebabe || mbe === 0xcafebabf);
      if (!isMacho64 && !isFat) throw new Error(`${target}: not Mach-O 64 (${p})`);
      const want = target === "darwin-x64" ? 0x01000007 : 0x0100000c;
      if (isMacho64) {
        const cpu = u32(4);
        if (cpu !== want) throw new Error(`${target}: Mach-O cputype=0x${cpu.toString(16)}, expected 0x${want.toString(16)}`);
      } else {
        const wide = mbe === 0xcafebabf;
        const entrySize = wide ? 32 : 20;
        const count = u32be(4);
        if (count > Math.floor((buf.length - 8) / entrySize)) {
          throw new Error(`${target}: truncated Mach-O architecture table (${p})`);
        }
        let found = false;
        for (let i = 0; i < count; i++) {
          const entry = 8 + i * entrySize;
          if (u32be(entry) !== want) continue;
          const offset = wide ? Number(buf.readBigUInt64BE(entry + 8)) : u32be(entry + 8);
          const size = wide ? Number(buf.readBigUInt64BE(entry + 16)) : u32be(entry + 12);
          if (offset < 8 + count * entrySize || size < 32 || offset > buf.length - size ||
              u32(offset) !== 0xfeedfacf || u32(offset + 4) !== want) {
            throw new Error(`${target}: invalid Mach-O slice (${p})`);
          }
          found = true;
        }
        if (!found) throw new Error(`${target}: missing matching Mach-O slice (${p})`);
      }
    } else if (target === "win32-x64" || target === "win32-arm64") {
      if (buf[0] !== 0x4d || buf[1] !== 0x5a) throw new Error(`${target}: not PE/MZ (${p})`);
      const peOff = u32(0x3c);
      if (peOff + 6 > buf.length || buf.toString("ascii", peOff, peOff + 4) !== "PE\0\0") {
        throw new Error(`${target}: invalid PE signature (${p})`);
      }
      const mach = u16(peOff + 4);
      const want = target === "win32-x64" ? 0x8664 : 0xaa64;
      if (mach !== want) throw new Error(`${target}: PE machine=0x${mach.toString(16)}, expected 0x${want.toString(16)}`);
    } else {
      throw new Error(`Unknown vsce target: ${target}`);
    }
    console.log(`VERIFIED_BINARY_ARCH target=${target} bytes=${buf.length}`);
  ' "$bin_path" "$vsce_target"
}

audit_vsix_contents() {
  local vsix_path="$1"
  local expected_bin="$2" # "" for universal, "extension/bin/zedc" or "extension/bin/zedc.exe"
  local listing
  listing="$(unzip -Z1 "$vsix_path")"
  if printf '%s\n' "$listing" | grep -Eq 'extension/bin/(zedc-cross|zedi|zedsh)'; then
    echo "error: forbidden extra binary bundled inside $vsix_path" >&2
    exit 1
  fi
  if [ -n "$expected_bin" ]; then
    if ! printf '%s\n' "$listing" | grep -Fxq "$expected_bin"; then
      echo "error: missing expected $expected_bin inside $vsix_path" >&2
      exit 1
    fi
    local bin_count
    bin_count="$(printf '%s\n' "$listing" | grep -v '/$' | grep -c '^extension/bin/' || true)"
    if [ "$bin_count" -ne 1 ]; then
      echo "error: expected exactly 1 bundled binary in $vsix_path, found $bin_count" >&2
      exit 1
    fi
  else
    if printf '%s\n' "$listing" | grep -v '/$' | grep -Eq '^extension/bin/'; then
      echo "error: universal VSIX $vsix_path must not bundle platform binaries" >&2
      exit 1
    fi
  fi
}

extract_zedc_from_archive() {
  local archive="$1"
  local is_win="$2"
  local dest_bin="$3"
  local tmp_ex="$WORK_ROOT/ex_$$"
  mkdir -p "$tmp_ex"
  if [ "$is_win" = "true" ]; then
    unzip -q "$archive" -d "$tmp_ex"
    local found
    found="$(find "$tmp_ex" -type f -path '*/bin/zedc.exe' | head -n 1)"
    [ -n "$found" ] || { echo "error: bin/zedc.exe not found in $archive" >&2; exit 1; }
    cp -f "$found" "$dest_bin"
  else
    tar -xJf "$archive" -C "$tmp_ex"
    local found
    found="$(find "$tmp_ex" -type f -path '*/bin/zedc' | head -n 1)"
    [ -n "$found" ] || { echo "error: bin/zedc not found in $archive" >&2; exit 1; }
    cp -f "$found" "$dest_bin"
    chmod 0755 "$dest_bin"
  fi
  rm -rf --one-file-system --preserve-root=all "$tmp_ex"
}

# Format: "<vsce_target>|<release_slug>|<is_windows>"
TARGETS=(
  "linux-x64|x86_64-linux|false"
  "linux-arm64|aarch64-linux|false"
  "darwin-x64|x86_64-macos|false"
  "darwin-arm64|aarch64-macos|false"
  "win32-x64|x86_64-windows|true"
  "win32-arm64|aarch64-windows|true"
)

BUILT_PLATFORMS=0
if [ -n "$ASSETS_DIR" ]; then
  for spec in "${TARGETS[@]}"; do
    IFS='|' read -r vsce_target rel_slug is_win <<< "$spec"
    ext_suf="tar.xz"
    bin_name="zedc"
    if [ "$is_win" = "true" ]; then
      ext_suf="zip"
      bin_name="zedc.exe"
    fi
    archive="$ASSETS_DIR/zedpl-v${VERSION}-${rel_slug}.${ext_suf}"
    if [ ! -f "$archive" ]; then
      if [ "$REQUIRE_ALL_PLATFORMS" = "true" ]; then
        echo "error: missing release archive for ${vsce_target}: ${archive}" >&2
        exit 1
      fi
      echo "Skipping ${vsce_target}: archive not present (${archive})"
      continue
    fi
    stage="$WORK_ROOT/stage_${vsce_target}"
    cp -a "$EXT_SRC_DIR" "$stage"
    rm -rf --one-file-system --preserve-root=all "$stage/bin"
    mkdir -p "$stage/bin"
    extract_zedc_from_archive "$archive" "$is_win" "$stage/bin/$bin_name"
    verify_binary_target "$stage/bin/$bin_name" "$vsce_target"
    out_vsix="$OUT_DIR/zed-vscode-${vsce_target}.vsix"
    (cd "$stage" && "$VSCE_BIN" package --no-dependencies --target "$vsce_target" "${PRE_FLAG[@]}" --out "$out_vsix")
    audit_vsix_contents "$out_vsix" "extension/bin/${bin_name}"
    rm -rf --one-file-system --preserve-root=all "$stage"
    BUILT_PLATFORMS=$((BUILT_PLATFORMS + 1))
  done
fi

# Always package the tiny universal fallback VSIX (for riscv64-linux / remote / PATH-installed zedc).
stage_univ="$WORK_ROOT/stage_universal"
cp -a "$EXT_SRC_DIR" "$stage_univ"
rm -rf --one-file-system --preserve-root=all "$stage_univ/bin"
out_univ="$OUT_DIR/zed-vscode-universal.vsix"
(cd "$stage_univ" && "$VSCE_BIN" package --no-dependencies "${PRE_FLAG[@]}" --out "$out_univ")
audit_vsix_contents "$out_univ" ""
rm -rf --one-file-system --preserve-root=all "$stage_univ"

echo "PACKAGED_VSIX_COMPLETE platform_count=${BUILT_PLATFORMS} universal=1 out_dir=${OUT_DIR}"
ls -lh "$OUT_DIR"/*.vsix
