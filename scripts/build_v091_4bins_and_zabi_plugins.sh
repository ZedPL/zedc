#!/usr/bin/env bash
# Deterministic v0.9.1 build harness for:
#   - 4 standalone binaries: <out>/bin/{zedc,zedc-cross,zedi,zedsh}[.exe|.wasm]
#   - 12 orthogonal ZABI v1 plugins: <out>/lib/zed/backends/libzed_{be,os}_*.{so,dylib,dll,wasm}
#     (8 ISA/accelerator backends: x64, arm64, riscv64, wasm, kintex7, ptx, spirv, mcu;
#      4 OS-intrinsic layers:      linux, macos, windows, wasi; MCUs need zero OS lib!)
#   - macOS Hardened Runtime JIT entitlement signing (com.apple.security.cs.allow-jit +
#     allow-unsigned-executable-memory + disable-library-validation) WITHOUT xcode-tools
#     (pure-Zed Mach-O LC_CODE_SIGNATURE signer, ldid, or rcodesign).
#
# Strict layout invariant: dynlibs ALWAYS land in sibling <prefix>/lib/zed/backends/ (or
# <prefix>/lib64/zed/backends/ for RPM), NEVER <prefix>/bin/lib/zed/backends/.
set -euo pipefail

export LC_ALL=C
export TZ=UTC
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1700000000}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

BUILD_DYNLIBS_SCRIPT="${REPO_ROOT}/scripts/build_backend_dynlibs.sh"
ENTITLEMENTS_PLIST="${REPO_ROOT}/packaging/macos/entitlements.plist"
RT_SHIM_C="${REPO_ROOT}/zed/selfhost/stage1_driver/rt_shim.c"
MCP_TTY_BRIDGE_C="${REPO_ROOT}/zed/selfhost/zedc_full/mcp_tty_bridge.c"

OUT_DIR=""
TARGET="auto"
COMPILER_BIN=""
CC_BIN=""
RT_SHIM_OBJ=""
MAIN_SHIM_OBJ=""
BUILD_MODE="full"
LIBDIR_NAME="lib"
MACOS_SIGNER="auto"
SIGN_MACHO_ONLY=""
VERIFY_ZED=0
VERIFY_PLUGINS=1
DRY_RUN=0

CANONICAL_BE_STEMS=(
  libzed_be_x64
  libzed_be_arm64
  libzed_be_riscv64
  libzed_be_wasm
  libzed_be_kintex7
  libzed_be_ptx
  libzed_be_spirv
  libzed_be_mcu
)
CANONICAL_OS_STEMS=(
  libzed_os_linux
  libzed_os_macos
  libzed_os_windows
  libzed_os_wasi
)
CANONICAL_12_STEMS=("${CANONICAL_BE_STEMS[@]}" "${CANONICAL_OS_STEMS[@]}")

ZABI_REQUIRED_EXPORTS=(
  __zed_zabi_v1_manifest
  __zed_zabi_v1_init
  __zed_zabi_v1_dispatch
)

usage() {
  cat <<'EOF'
Usage: scripts/build_v091_4bins_and_zabi_plugins.sh [options]

Deterministic build harness compiling all 4 standalone v0.9.1 binaries
(zedc, zedc-cross, zedi, zedsh) + 12 orthogonal ZABI v1 plugins into
<out_dir>/bin/ and sibling <out_dir>/lib/zed/backends/ (NEVER bin/lib/),
plus zero-xcode-tools macOS Hardened Runtime JIT signing.

Options:
  -o, --out-dir <dir>       Output install prefix (required unless --sign-macho)
  --target <slug>           auto | x86_64-linux | aarch64-linux | riscv64-linux |
                            x86_64-macos | aarch64-macos | x86_64-windows |
                            aarch64-windows | wasm32-wasi (default: auto)
  --compiler <bin>          Zed compiler path (default: /tmp/stage2_latest or zedc)
  --cc <bin>                C99 compiler/linker override
  --rt-shim <path>          Prebuilt rt_shim.o (optional; built from rt_shim.c if omitted)
  --main-shim <path>        Prebuilt main_shim.o for --mode bins (optional)
  --mode <full|bins>        Entrypoints: full (zedc_full/*_main.zed) or
                            bins (zed/selfhost/bins/{zedc_host,zedc_cross,zedi,zedsh}/main.zed)
  --rpm-libdir              Stage dynlibs under <out_dir>/lib64/zed/backends/ (RPM layout)
  --macos-signer <mode>     Zero-xcode macOS JIT signer: auto | pure-zed | ldid | rcodesign
  --sign-macho <path>       Apply & verify macOS Hardened Runtime JIT signature on <path>
  --verify-zed              Typecheck all 4 entrypoints + 12 pure-Zed plugin sources
  --skip-plugin-verify      Skip exported-symbol check on built plugins
  --dry-run                 Validate entrypoints, 12 plugin sources, entitlements & paths only
  -h, --help                Show this help message
EOF
}

die() {
  echo "build_v091_4bins_and_zabi_plugins.sh: ERROR: $*" >&2
  exit 1
}

normalize_dir() {
  local d="$1"
  while [ "$d" != "/" ] && [ "${d%/}" != "$d" ]; do
    d="${d%/}"
  done
  [ -n "$d" ] || d="/"
  printf '%s\n' "$d"
}

reject_bin_lib_path() {
  local p="$1"
  local low
  low="$(printf '%s' "$p" | tr '[:upper:]' '[:lower:]' | tr '\\' '/')"
  case "/${low}/" in
    */bin/lib/*|*/bin/lib64/*)
      die "refusing forbidden bin/lib path: ${p}"
      ;;
  esac
}

detect_host_target() {
  local os arch
  os="$(uname -s 2>/dev/null || echo Linux)"
  arch="$(uname -m 2>/dev/null || echo x86_64)"
  case "$arch" in
    x86_64|amd64|AMD64) arch="x86_64" ;;
    aarch64|arm64|ARM64) arch="aarch64" ;;
    riscv64) arch="riscv64" ;;
    *) die "unsupported host arch: $arch" ;;
  esac
  case "$os" in
    Linux*) echo "${arch}-linux" ;;
    Darwin*) echo "${arch}-macos" ;;
    MINGW*|MSYS*|CYGWIN*|Windows*) echo "${arch}-windows" ;;
    *) die "unsupported host OS: $os" ;;
  esac
}

resolve_compiler() {
  if [ -n "$COMPILER_BIN" ]; then
    [ -x "$COMPILER_BIN" ] || die "compiler not executable: $COMPILER_BIN"
    printf '%s\n' "$COMPILER_BIN"
    return
  fi
  for cand in /tmp/stage2_latest /tmp/stage2_v21_s0 "$(command -v zedc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return
    fi
  done
  die "no Zed compiler found (pass --compiler <path>)"
}

resolve_cc() {
  if [ -n "$CC_BIN" ]; then
    command -v "$CC_BIN" >/dev/null 2>&1 || die "requested --cc not found: $CC_BIN"
    printf '%s\n' "$CC_BIN"
    return
  fi
  if [ "$TARGET" != "$HOST_TARGET" ] && [ "$TARGET" != "wasm32-wasi" ]; then
    case "$TARGET" in
      aarch64-linux)
        command -v aarch64-linux-gnu-gcc >/dev/null 2>&1 || die "aarch64-linux-gnu-gcc not found for --target aarch64-linux"
        printf '%s\n' "aarch64-linux-gnu-gcc"
        return
        ;;
      riscv64-linux)
        command -v riscv64-linux-gnu-gcc >/dev/null 2>&1 || die "riscv64-linux-gnu-gcc not found for --target riscv64-linux"
        printf '%s\n' "riscv64-linux-gnu-gcc"
        return
        ;;
      x86_64-linux)
        command -v x86_64-linux-gnu-gcc >/dev/null 2>&1 || die "x86_64-linux-gnu-gcc not found for --target x86_64-linux"
        printf '%s\n' "x86_64-linux-gnu-gcc"
        return
        ;;
      *)
        die "no cross C99 compiler configured for --target '${TARGET}' on host '${HOST_TARGET}' (pass --cc)"
        ;;
    esac
  fi
  for cand in cc gcc clang; do
    if command -v "$cand" >/dev/null 2>&1; then
      printf '%s\n' "$cand"
      return
    fi
  done
  die "no C99 compiler found (tried cc, gcc, clang)"
}

verify_binary_format_and_arch() {
  local bin_path="$1"
  local want_fmt="$2"
  local want_arch="$3"
  if command -v python3 >/dev/null 2>&1; then
    if ! python3 - "$bin_path" "$want_fmt" "$want_arch" <<'PY'
import struct, sys

path, fmt, arch = sys.argv[1:4]
with open(path, "rb") as f:
    raw = f.read(4096)

if fmt == "elf":
    if len(raw) < 20 or raw[:4] != b"\x7fELF":
        sys.exit(f"expected ELF binary for {path}, got magic {raw[:4]!r}")
    if raw[4] != 2 or raw[5] != 1:
        sys.exit(f"expected 64-bit little-endian ELF for {path}, got class={raw[4]} data={raw[5]}")
    e_machine = struct.unpack_from("<H", raw, 18)[0]
    want_map = {"x86_64": 62, "arm64": 183, "riscv64": 243}
    want = want_map.get(arch)
    if want is not None and e_machine != want:
        sys.exit(f"ELF e_machine mismatch for {path}: expected {want} ({arch}), got {e_machine}")
elif fmt == "pe":
    if len(raw) < 64 or raw[:2] != b"MZ":
        sys.exit(f"expected PE/MZ binary for {path}, got magic {raw[:2]!r}")
    pe_off = struct.unpack_from("<I", raw, 60)[0]
    if pe_off + 6 > len(raw) or raw[pe_off:pe_off+4] != b"PE\x00\x00":
        sys.exit(f"missing PE header signature in {path}")
    machine = struct.unpack_from("<H", raw, pe_off + 4)[0]
    want_map = {"x86_64": 0x8664, "arm64": 0xAA64}
    want = want_map.get(arch)
    if want is not None and machine != want:
        sys.exit(f"PE Machine mismatch for {path}: expected 0x{want:04x} ({arch}), got 0x{machine:04x}")
elif fmt == "macho":
    if len(raw) < 8 or struct.unpack_from("<I", raw, 0)[0] != 0xFEEDFACF:
        sys.exit(f"expected 64-bit little-endian Mach-O binary for {path}")
    cputype = struct.unpack_from("<I", raw, 4)[0]
    want_map = {"x86_64": 0x01000007, "arm64": 0x0100000C}
    want = want_map.get(arch)
    if want is not None and cputype != want:
        sys.exit(f"Mach-O cputype mismatch for {path}: expected 0x{want:08x} ({arch}), got 0x{cputype:08x}")
elif fmt == "wasm":
    if len(raw) < 8 or raw[:8] != b"\x00asm\x01\x00\x00\x00":
        sys.exit(f"expected Wasm v1 module for {path}, got header {raw[:8]!r}")
else:
    sys.exit(f"unsupported binary format check: {fmt}")
PY
    then
      rm -f "$bin_path"
      die "output binary format/architecture mismatch for ${bin_path} (expected format=${want_fmt}, arch=${want_arch})"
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
        esac
        if [ -n "$want_lo" ] && { [ "$m_lo" != "$want_lo" ] || [ "$m_hi" != "00" ]; }; then
          rm -f "$bin_path"
          die "ELF e_machine mismatch for ${bin_path}: expected 0x00${want_lo} (${want_arch}), got 0x${m_hi}${m_lo}"
        fi
        ;;
      wasm)
        case "$hdr" in
          "00 61 73 6d 01 00 00 00"*) ;;
          *) rm -f "$bin_path"; die "expected Wasm v1 module for ${bin_path}" ;;
        esac
        ;;
      *)
        rm -f "$bin_path"
        die "python3 required to verify ${want_fmt} header for ${bin_path}"
        ;;
    esac
  fi
}

sha256_file() {
  local f="$1"
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$f" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$f" | awk '{print $1}'
  else
    die "neither sha256sum nor shasum found on PATH"
  fi
}

verify_entitlements_plist() {
  [ -s "$ENTITLEMENTS_PLIST" ] || die "missing macOS entitlements plist: $ENTITLEMENTS_PLIST"
  grep -Fq '<key>com.apple.security.cs.allow-jit</key>' "$ENTITLEMENTS_PLIST" \
    || die "entitlements plist missing com.apple.security.cs.allow-jit"
  grep -Fq '<key>com.apple.security.cs.allow-unsigned-executable-memory</key>' "$ENTITLEMENTS_PLIST" \
    || die "entitlements plist missing com.apple.security.cs.allow-unsigned-executable-memory"
  grep -Fq '<key>com.apple.security.cs.disable-library-validation</key>' "$ENTITLEMENTS_PLIST" \
    || die "entitlements plist missing com.apple.security.cs.disable-library-validation"
}

# Pure Mach-O 64 ad-hoc LC_CODE_SIGNATURE + Hardened Runtime JIT entitlements signer
# mirroring zed/backend/link/macho_codesign_entitlements.zed (ZERO xcode-tools dependency).
sign_macho_pure_zed_spec() {
  local macho_path="$1"
  local ident="$2"
  local plist_path="$3"
  command -v python3 >/dev/null 2>&1 || die "python3 required for pure-zed Mach-O JIT signing"
  python3 - "$macho_path" "$ident" "$plist_path" <<'PY'
import hashlib, os, stat, struct, sys

macho_path, ident, plist_path = sys.argv[1:4]
with open(macho_path, "rb") as f:
    raw = bytearray(f.read())

if len(raw) < 32 or struct.unpack_from("<I", raw, 0)[0] != 0xFEEDFACF:
    sys.exit(f"not a 64-bit little-endian Mach-O binary: {macho_path}")

with open(plist_path, "rb") as pf:
    xml_bytes = pf.read()

ncmds, sizeofcmds = struct.unpack_from("<II", raw, 16)
end_cmds = 32 + sizeofcmds
if end_cmds > len(raw):
    sys.exit("invalid Mach-O 64 load command bounds")

cs_lc_off = None
cs_dataoff = None
text_fileoff = 0
text_filesize = 0
le_lc_off = None
le_fileoff = None
min_sect_off = len(raw)

off = 32
for _ in range(ncmds):
    if off + 8 > end_cmds:
        break
    cmd, csz = struct.unpack_from("<II", raw, off)
    if csz < 8 or off + csz > end_cmds:
        break
    if cmd == 0x1D and csz >= 16:
        cs_lc_off = off
        cs_dataoff = struct.unpack_from("<I", raw, off + 8)[0]
    elif cmd == 0x19 and csz >= 72:
        segname = bytes(raw[off + 8 : off + 24]).split(b"\x00", 1)[0]
        fileoff, filesize = struct.unpack_from("<QQ", raw, off + 40)
        nsects = struct.unpack_from("<I", raw, off + 64)[0]
        if segname == b"__TEXT":
            text_fileoff, text_filesize = fileoff, filesize
            for s in range(nsects):
                soff = off + 72 + s * 80
                if soff + 80 <= off + csz:
                    sec_foff = struct.unpack_from("<I", raw, soff + 48)[0]
                    if sec_foff > 0 and sec_foff < min_sect_off:
                        min_sect_off = sec_foff
        elif segname == b"__LINKEDIT":
            le_lc_off = off
            le_fileoff = fileoff
    off += csz

if le_lc_off is None or le_fileoff is None:
    sys.exit("Mach-O 64 missing __LINKEDIT segment")

def align_up(v, a):
    return (v + a - 1) // a * a

if cs_lc_off is None:
    if end_cmds + 16 > min_sect_off:
        sys.exit("Mach-O 64 lacks header padding to append LC_CODE_SIGNATURE")
    cs_dataoff = align_up(len(raw), 16)
    if cs_dataoff > len(raw):
        raw.extend(b"\x00" * (cs_dataoff - len(raw)))
    cs_lc_off = end_cmds
    struct.pack_into("<IIII", raw, cs_lc_off, 0x1D, 16, cs_dataoff, 0)
    struct.pack_into("<II", raw, 16, ncmds + 1, sizeofcmds + 16)
else:
    if cs_dataoff <= 0 or cs_dataoff > len(raw):
        sys.exit("Mach-O 64 invalid LC_CODE_SIGNATURE dataoff")
    del raw[cs_dataoff:]

code_limit = cs_dataoff
page_size = 4096
n_code_slots = (code_limit + page_size - 1) // page_size
n_special_slots = 5
ident_bytes = ident.encode("utf-8") + b"\x00"
ent_blob = struct.pack(">II", 0xFADE7171, 8 + len(xml_bytes)) + xml_bytes
ent_hash = hashlib.sha256(ent_blob).digest()
hash_off = 88 + len(ident_bytes) + 32 * n_special_slots
cd_len = hash_off + 32 * n_code_slots
sb_hdr = 28
sb_len = sb_hdr + cd_len + len(ent_blob)
sig_size = align_up(sb_len, 16)

new_le_fsz = code_limit + sig_size - le_fileoff
new_le_vsz = align_up(new_le_fsz, 16384)
struct.pack_into("<I", raw, cs_lc_off + 12, sig_size)
struct.pack_into("<Q", raw, le_lc_off + 48, new_le_fsz)
struct.pack_into("<Q", raw, le_lc_off + 32, new_le_vsz)

cs_flags = 0x00010002      # CS_ADHOC | CS_RUNTIME
execseg_flags = 0x0051     # CS_EXECSEG_MAIN_BINARY | CS_EXECSEG_JIT | CS_EXECSEG_ALLOW_UNSIGNED

sb = bytearray()
sb += struct.pack(">III", 0xFADE0CC0, sb_len, 2)
sb += struct.pack(">II", 0, sb_hdr)
sb += struct.pack(">II", 5, sb_hdr + cd_len)
sb += struct.pack(
    ">IIIIIIIIIBBBBIIIIQQQQ",
    0xFADE0C02, cd_len, 0x00020400, cs_flags,
    hash_off, 88, n_special_slots, n_code_slots, code_limit,
    32, 2, 0, 12,
    0, 0, 0, 0,
    0, text_fileoff, text_filesize, execseg_flags,
)
sb += ident_bytes
sb += ent_hash
sb += b"\x00" * (32 * (n_special_slots - 1))

for p in range(n_code_slots):
    start = p * page_size
    chunk = bytes(raw[start : min(start + page_size, code_limit)])
    sb += hashlib.sha256(chunk).digest()

sb += ent_blob
if len(sb) < sig_size:
    sb += b"\x00" * (sig_size - len(sb))

raw += sb
tmp_path = f"{macho_path}.zedsign.{os.getpid()}.tmp"
with open(tmp_path, "wb") as out:
    out.write(raw)
os.chmod(tmp_path, stat.S_IRWXU | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)
os.replace(tmp_path, macho_path)
PY
}

# Zero-xcode-tools Mach-O 64 LC_CODE_SIGNATURE + Hardened Runtime JIT verifier.
verify_macho_jit_signature() {
  local macho_path="$1"
  command -v python3 >/dev/null 2>&1 || die "python3 required to verify Mach-O JIT signature"
  python3 - "$macho_path" <<'PY'
import hashlib, struct, sys

path = sys.argv[1]
raw = open(path, "rb").read()
if len(raw) < 32 or struct.unpack_from("<I", raw, 0)[0] != 0xFEEDFACF:
    sys.exit(f"verify_macho_jit_signature: not a Mach-O 64 binary: {path}")

ncmds, sizeofcmds = struct.unpack_from("<II", raw, 16)
off = 32
end_cmds = 32 + sizeofcmds
cs_off = cs_sz = None
for _ in range(ncmds):
    cmd, csz = struct.unpack_from("<II", raw, off)
    if cmd == 0x1D and csz >= 16:
        cs_off, cs_sz = struct.unpack_from("<II", raw, off + 8)
        break
    off += csz

if cs_off is None or cs_sz is None or cs_off + cs_sz > len(raw):
    sys.exit(f"verify_macho_jit_signature: missing or out-of-bounds LC_CODE_SIGNATURE in {path}")

blob = raw[cs_off : cs_off + cs_sz]
sb_magic, sb_len, sb_count = struct.unpack_from(">III", blob, 0)
if sb_magic != 0xFADE0CC0 or sb_count < 2:
    sys.exit(f"verify_macho_jit_signature: invalid CS_SuperBlob header in {path}")

slots = {}
for i in range(sb_count):
    st, so = struct.unpack_from(">II", blob, 12 + i * 8)
    slots[st] = so

if 0 not in slots or 5 not in slots:
    sys.exit(f"verify_macho_jit_signature: missing CodeDirectory(0) or Entitlements(5) slot in {path}")

cd_off = slots[0]
ent_off = slots[5]
cd_magic, cd_len, cd_ver, cs_flags, hash_off, _ident_off, n_spec, n_code, code_limit = struct.unpack_from(
    ">IIIIIIIII", blob, cd_off
)
if cd_magic != 0xFADE0C02 or code_limit != cs_off:
    sys.exit(f"verify_macho_jit_signature: CodeDirectory magic/codeLimit mismatch in {path}")
if (cs_flags & 0x00010002) != 0x00010002:
    sys.exit(f"verify_macho_jit_signature: CS_ADHOC|CS_RUNTIME not set (flags=0x{cs_flags:x})")
if n_spec < 5:
    sys.exit(f"verify_macho_jit_signature: nSpecialSlots={n_spec} < 5")

ent_magic, ent_len = struct.unpack_from(">II", blob, ent_off)
if ent_magic != 0xFADE7171 or ent_off + ent_len > sb_len:
    sys.exit(f"verify_macho_jit_signature: invalid embedded entitlements blob in {path}")

ent_blob = blob[ent_off : ent_off + ent_len]
xml_txt = ent_blob[8:].decode("utf-8", errors="replace")
if "<key>com.apple.security.cs.allow-jit</key>" not in xml_txt:
    sys.exit(f"verify_macho_jit_signature: missing com.apple.security.cs.allow-jit in {path}")

want_ent_hash = hashlib.sha256(ent_blob).digest()
slot5_off = cd_off + hash_off - 5 * 32
if blob[slot5_off : slot5_off + 32] != want_ent_hash:
    sys.exit(f"verify_macho_jit_signature: special slot -5 SHA-256 mismatch in {path}")

page_sz = 4096
for p in range(n_code):
    start = p * page_sz
    want = hashlib.sha256(raw[start : min(start + page_sz, code_limit)]).digest()
    got = blob[cd_off + hash_off + p * 32 : cd_off + hash_off + (p + 1) * 32]
    if got != want:
        sys.exit(f"verify_macho_jit_signature: code page {p} SHA-256 mismatch in {path}")
PY
}

# Applies macOS Hardened Runtime JIT entitlements WITHOUT xcode-tools.
# Signer priority in auto mode: pure-zed -> ldid -> rcodesign (NEVER xcode codesign).
apply_macos_hardened_jit_no_xcode() {
  local macho_path="$1"
  local ident="${2:-org.zedpl.$(basename "$macho_path")}"
  verify_entitlements_plist
  case "$MACOS_SIGNER" in
    auto|pure-zed)
      sign_macho_pure_zed_spec "$macho_path" "$ident" "$ENTITLEMENTS_PLIST"
      ;;
    ldid)
      command -v ldid >/dev/null 2>&1 || die "--macos-signer ldid requested, but ldid not on PATH"
      ldid "-S${ENTITLEMENTS_PLIST}" -Hsha256 "$macho_path"
      ;;
    rcodesign)
      command -v rcodesign >/dev/null 2>&1 || die "--macos-signer rcodesign requested, but rcodesign not on PATH"
      rcodesign sign --code-signature-flags runtime --entitlements-xml-path "$ENTITLEMENTS_PLIST" "$macho_path"
      ;;
    *)
      die "unsupported --macos-signer '${MACOS_SIGNER}' (expected: auto|pure-zed|ldid|rcodesign)"
      ;;
  esac
  verify_macho_jit_signature "$macho_path"
  echo "  [macos-jit-signed] ${macho_path} (signer=${MACOS_SIGNER}, zero xcode-tools, allow-jit verified)"
}

verify_elf_plugin_exports() {
  local so_path="$1"
  if ! command -v nm >/dev/null 2>&1; then
    die "nm not found on PATH; cannot verify ZABI v1 exports for ${so_path} (install binutils or pass --skip-plugin-verify)"
  fi
  local syms
  syms="$(nm -D --defined-only "$so_path" 2>/dev/null | awk '{print $3}' | sort -u)"
  for req in "${ZABI_REQUIRED_EXPORTS[@]}"; do
    printf '%s\n' "$syms" | grep -Fxq "$req" \
      || die "plugin ${so_path} missing required ZABI v1 export: ${req}"
  done
  local count
  count="$(printf '%s\n' "$syms" | grep -c '^__zed_zabi_v1_' || true)"
  [ "$count" -eq 3 ] || die "plugin ${so_path} expected exactly 3 __zed_zabi_v1_* exports, found ${count}"
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    -o|--out-dir) OUT_DIR="$2"; shift 2 ;;
    --target) TARGET="$2"; shift 2 ;;
    --compiler) COMPILER_BIN="$2"; shift 2 ;;
    --cc) CC_BIN="$2"; shift 2 ;;
    --rt-shim) RT_SHIM_OBJ="$2"; shift 2 ;;
    --main-shim) MAIN_SHIM_OBJ="$2"; shift 2 ;;
    --mode) BUILD_MODE="$2"; shift 2 ;;
    --rpm-libdir) LIBDIR_NAME="lib64"; shift 1 ;;
    --macos-signer) MACOS_SIGNER="$2"; shift 2 ;;
    --sign-macho) SIGN_MACHO_ONLY="$2"; shift 2 ;;
    --verify-zed) VERIFY_ZED=1; shift 1 ;;
    --skip-plugin-verify) VERIFY_PLUGINS=0; shift 1 ;;
    --dry-run) DRY_RUN=1; shift 1 ;;
    -h|--help) usage; exit 0 ;;
    *) die "unknown argument: $1 (use --help)" ;;
  esac
done

if [ -n "$SIGN_MACHO_ONLY" ]; then
  [ -f "$SIGN_MACHO_ONLY" ] || die "--sign-macho target not found: $SIGN_MACHO_ONLY"
  apply_macos_hardened_jit_no_xcode "$SIGN_MACHO_ONLY"
  exit 0
fi

[ -n "$OUT_DIR" ] || die "missing required --out-dir <dir>"
OUT_DIR="$(normalize_dir "$OUT_DIR")"
case "$OUT_DIR" in
  bin|./bin|*/bin)
    die "refusing bin/ as --out-dir (would violate non-bin/lib layout; pass install prefix): ${OUT_DIR}"
    ;;
esac
reject_bin_lib_path "$OUT_DIR"

HOST_TARGET="$(detect_host_target)"
if [ "$TARGET" = "auto" ]; then
  TARGET="$HOST_TARGET"
fi

case "$TARGET" in
  x86_64-linux|aarch64-linux|riscv64-linux)
    EXE_EXT=""; DYLIB_EXT=".so"; DYNLIB_FMT="elf"
    ;;
  x86_64-macos|aarch64-macos)
    EXE_EXT=""; DYLIB_EXT=".dylib"; DYNLIB_FMT="macho"
    ;;
  x86_64-windows|aarch64-windows)
    EXE_EXT=".exe"; DYLIB_EXT=".dll"; DYNLIB_FMT="pe"
    ;;
  wasm32-wasi)
    EXE_EXT=".wasm"; DYLIB_EXT=".wasm"; DYNLIB_FMT="wasm"
    ;;
  *)
    die "unsupported --target '${TARGET}'"
    ;;
esac

case "$TARGET" in
  x86_64-*) DYNLIB_ARCH="x86_64" ;;
  aarch64-*) DYNLIB_ARCH="arm64" ;;
  riscv64-*) DYNLIB_ARCH="riscv64" ;;
  *) DYNLIB_ARCH="auto" ;;
esac

case "$BUILD_MODE" in
  full)
    BIN_ENTRIES=(
      "zedc|zed/selfhost/zedc_full/host_main.zed|host"
      "zedc-cross|zed/selfhost/zedc_full/cross_main.zed|cross"
      "zedi|zed/selfhost/zedc_full/zedi_main.zed|repl"
      "zedsh|zed/selfhost/zedc_full/zedsh_main.zed|shell"
    )
    ;;
  bins)
    BIN_ENTRIES=(
      "zedc|zed/selfhost/bins/zedc_host/main.zed|host"
      "zedc-cross|zed/selfhost/bins/zedc_cross/main.zed|cross"
      "zedi|zed/selfhost/bins/zedi/main.zed|repl"
      "zedsh|zed/selfhost/bins/zedsh/main.zed|shell"
    )
    ;;
  *)
    die "unsupported --mode '${BUILD_MODE}' (expected: full|bins)"
    ;;
esac

[ -f "$BUILD_DYNLIBS_SCRIPT" ] || die "missing plugin build script: $BUILD_DYNLIBS_SCRIPT"
verify_entitlements_plist

for entry in "${BIN_ENTRIES[@]}"; do
  IFS='|' read -r bname brel _bkind <<< "$entry"
  [ -f "${REPO_ROOT}/${brel}" ] || die "missing entrypoint source for ${bname}: ${REPO_ROOT}/${brel}"
done

BIN_DIR="${OUT_DIR}/bin"
BACKENDS_DIR="${OUT_DIR}/${LIBDIR_NAME}/zed/backends"
reject_bin_lib_path "$BACKENDS_DIR"

if [ "$DRY_RUN" -eq 1 ]; then
  echo "==> [dry-run] target=${TARGET} mode=${BUILD_MODE} out=${OUT_DIR}"
  echo "    bin_dir=${BIN_DIR}"
  echo "    backends_dir=${BACKENDS_DIR}"
  echo "    macos_signer=${MACOS_SIGNER} (zero xcode-tools, entitlements=${ENTITLEMENTS_PLIST})"
  echo "    binaries=4 (zedc${EXE_EXT}, zedc-cross${EXE_EXT}, zedi${EXE_EXT}, zedsh${EXE_EXT})"
  echo "    plugins=12 (8 libzed_be_* + 4 libzed_os_*${DYLIB_EXT}; MCUs need zero OS lib)"
  exit 0
fi

if [ "$TARGET" != "$HOST_TARGET" ] && [ "$TARGET" != "wasm32-wasi" ]; then
  die "cross-building native binaries for --target '${TARGET}' from host '${HOST_TARGET}' is not supported (emit-obj emits host objects only; build natively on '${TARGET}' or use zedc-cross)"
fi

COMPILER_BIN="$(resolve_compiler)"
CC_BIN="$(resolve_cc)"

if [ "$VERIFY_ZED" -eq 1 ]; then
  echo "==> Typechecking 4 standalone entrypoints with ${COMPILER_BIN}..."
  for entry in "${BIN_ENTRIES[@]}"; do
    IFS='|' read -r bname brel _bkind <<< "$entry"
    "$COMPILER_BIN" check "${REPO_ROOT}/${brel}" >/dev/null
    echo "  [check ok] ${bname} (${brel})"
  done
fi

WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_v091_4bins.XXXXXX")"
cleanup() {
  rm -rf "$WORK_DIR"
}
trap cleanup EXIT

mkdir -p "$BIN_DIR" "$BACKENDS_DIR"

# Step 1: Build all 12 orthogonal ZABI v1 plugins into sibling <out>/<lib|lib64>/zed/backends/.
echo "==> Building all 12 ZABI v1 plugins (format=${DYNLIB_FMT}, arch=${DYNLIB_ARCH})..."
PLUGIN_STAGE="${WORK_DIR}/plugin_stage"
BD_ARGS=(--out-dir "$PLUGIN_STAGE" --format "$DYNLIB_FMT" --arch "$DYNLIB_ARCH" --cc "$CC_BIN")
if [ "$VERIFY_ZED" -eq 1 ]; then
  BD_ARGS+=(--verify-zed --compiler "$COMPILER_BIN")
fi
bash "$BUILD_DYNLIBS_SCRIPT" "${BD_ARGS[@]}"

for stem in "${CANONICAL_12_STEMS[@]}"; do
  src_lib="${PLUGIN_STAGE}/lib/zed/backends/${stem}${DYLIB_EXT}"
  dst_lib="${BACKENDS_DIR}/${stem}${DYLIB_EXT}"
  [ -s "$src_lib" ] || die "missing built ZABI v1 plugin: ${src_lib}"
  cp "$src_lib" "$dst_lib"
  if [ "$DYNLIB_FMT" = "wasm" ]; then
    chmod 0644 "$dst_lib"
  else
    chmod 0755 "$dst_lib"
  fi
  verify_binary_format_and_arch "$dst_lib" "$DYNLIB_FMT" "$DYNLIB_ARCH"
  if [ "$VERIFY_PLUGINS" -eq 1 ] && [ "$DYNLIB_FMT" = "elf" ]; then
    verify_elf_plugin_exports "$dst_lib"
  fi
done

# Step 2: Prepare deterministic C runtime shims (zero -lm bloat for full mode).
if [ -n "$RT_SHIM_OBJ" ]; then
  [ -s "$RT_SHIM_OBJ" ] || die "specified --rt-shim not found or empty: $RT_SHIM_OBJ"
else
  RT_SHIM_OBJ="${WORK_DIR}/rt_shim.o"
  "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$RT_SHIM_C" -o "$RT_SHIM_OBJ"
fi

if [ -n "$MAIN_SHIM_OBJ" ]; then
  [ -s "$MAIN_SHIM_OBJ" ] || die "specified --main-shim not found or empty: $MAIN_SHIM_OBJ"
else
  ENTRY_C="${WORK_DIR}/entry_main.c"
  cat > "$ENTRY_C" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
EOF
  MAIN_SHIM_OBJ="${WORK_DIR}/entry_main.o"
  "$CC_BIN" -O2 -g0 -fno-strict-aliasing -c "$ENTRY_C" -o "$MAIN_SHIM_OBJ"
fi

EXTRA_OBJS=("$RT_SHIM_OBJ" "$MAIN_SHIM_OBJ")
if [ -f "$MCP_TTY_BRIDGE_C" ]; then
  TTY_OBJ="${WORK_DIR}/mcp_tty_bridge.o"
  "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$MCP_TTY_BRIDGE_C" -o "$TTY_OBJ"
  EXTRA_OBJS+=("$TTY_OBJ")
fi

# Step 3: Compile & link all 4 standalone binaries deterministically (NEVER symlinks).
echo "==> Compiling 4 standalone binaries (mode=${BUILD_MODE}, target=${TARGET})..."
for entry in "${BIN_ENTRIES[@]}"; do
  IFS='|' read -r bname brel bkind <<< "$entry"
  src_zed="${REPO_ROOT}/${brel}"
  obj_out="${WORK_DIR}/${bname}.o"
  bin_out="${BIN_DIR}/${bname}${EXE_EXT}"

  if [ "$DYNLIB_FMT" = "wasm" ]; then
    "$COMPILER_BIN" build --wasi "$src_zed" -o "$bin_out"
    chmod 0644 "$bin_out"
  else
    ZED_S1_VERIFY_LIVE_ZERO=1 "$COMPILER_BIN" emit-obj "$src_zed" "$obj_out"
    [ -s "$obj_out" ] || die "emit-obj produced empty object for ${bname}"
    if [ "$DYNLIB_FMT" = "macho" ]; then
      LINK_FLAGS=(-O2 -g0 -fno-strict-aliasing)
      if [ "$bkind" = "cross" ]; then
        LINK_FLAGS+=(-Wl,-rpath,@executable_path/../lib/zed/backends -Wl,-rpath,@executable_path/../lib64/zed/backends)
      fi
      "$CC_BIN" "${LINK_FLAGS[@]}" "$obj_out" "${EXTRA_OBJS[@]}" -o "$bin_out"
      strip -x "$bin_out" 2>/dev/null || true
      apply_macos_hardened_jit_no_xcode "$bin_out" "org.zedpl.${bname}"
    elif [ "$DYNLIB_FMT" = "pe" ]; then
      "$CC_BIN" -O2 -g0 -fno-strict-aliasing -s "$obj_out" "${EXTRA_OBJS[@]}" -o "$bin_out"
    else
      LINK_FLAGS=(-O2 -g0 -no-pie -fno-strict-aliasing -Wl,--build-id=none -s)
      LINK_LIBS=(-lm -lpthread -ldl)
      if [ "$bkind" = "cross" ]; then
        LINK_FLAGS+=(-Wl,-rpath,'$ORIGIN/../lib/zed/backends:$ORIGIN/../lib64/zed/backends')
      fi
      "$CC_BIN" "${LINK_FLAGS[@]}" "$obj_out" "${EXTRA_OBJS[@]}" "${LINK_LIBS[@]}" -o "$bin_out"
    fi
    chmod 0755 "$bin_out"
  fi
  [ -f "$bin_out" ] && [ ! -L "$bin_out" ] && [ -s "$bin_out" ] \
    || die "failed to produce standalone regular binary: ${bin_out}"
  verify_binary_format_and_arch "$bin_out" "$DYNLIB_FMT" "$DYNLIB_ARCH"
  echo "  [built] ${bin_out} ($(wc -c < "$bin_out" | tr -d '[:space:]') bytes)"
done

# Step 4: Enforce final non-bin/lib layout & write deterministic SHA256SUMS.txt.
[ ! -e "${BIN_DIR}/lib" ] || die "forbidden ${BIN_DIR}/lib directory detected!"
[ ! -e "${BIN_DIR}/lib64" ] || die "forbidden ${BIN_DIR}/lib64 directory detected!"

SUMS_FILE="${OUT_DIR}/SHA256SUMS.txt"
: > "$SUMS_FILE"
for bname in zedc zedc-cross zedi zedsh; do
  rel="bin/${bname}${EXE_EXT}"
  printf '%s  %s\n' "$(sha256_file "${OUT_DIR}/${rel}")" "$rel" >> "$SUMS_FILE"
done
for stem in "${CANONICAL_12_STEMS[@]}"; do
  rel="${LIBDIR_NAME}/zed/backends/${stem}${DYLIB_EXT}"
  printf '%s  %s\n' "$(sha256_file "${OUT_DIR}/${rel}")" "$rel" >> "$SUMS_FILE"
done

if [ "$VERIFY_PLUGINS" -eq 1 ]; then
  echo "==> Build complete: 4 standalone binaries + 12 ZABI v1 plugins verified in ${OUT_DIR}"
else
  echo "==> Build complete: 4 standalone binaries + 12 ZABI v1 plugins built (--skip-plugin-verify) in ${OUT_DIR}"
fi
