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
BUILD_RELEASE_SCRIPT="${REPO_ROOT}/scripts/build_pure_zed_release.sh"
ENTITLEMENTS_PLIST="${REPO_ROOT}/packaging/macos/entitlements.plist"

OUT_DIR=""
TARGET="auto"
COMPILER_BIN=""
CC_BIN=""
LD_BIN="${ZED_LD:-}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
ZERO_C_SHIM=1
SKIP_PLUGINS=0
ALLOW_C_PLUGINS=0
PURE_ZED_PLUGINS=0
BUILD_MODE="bins"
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
  --target <slug>           auto (current host target) | wasm32-wasi (default: auto;
                            native target slugs are accepted only when matching the host)
  --compiler <bin>          Zed compiler path (default: /tmp/stage2_latest or zedc)
  --zero-c-shim             DEFAULT (mandatory): link pure-Zed binaries via ld.lld/ld -static
                            -nostdlib against libzed_rt_pure.a + zed_start.o (0 C shims)
  --ld <bin>                Pure static ELF linker override (ld.lld or ld; refuses C compilers)
  --pure-rt-archive <path>  Prebuilt pure-Zed libzed_rt_pure.a (or ZED_RT_PURE_ARCHIVE)
  --pure-start-obj <path>   Prebuilt pure-Zed CRT-free zed_start.o (or ZED_START_OBJ)
  --skip-plugins            Omit the 12 ZABI v1 plugins
  --pure-zed-plugins        Build all 12 ZABI v1 plugins via pure-Zed --zero-c-shim (0 C compiler)
  --allow-c-plugins         Explicitly allow C-template compilation of the 12 ZABI v1 plugins
  --cc <bin>                C99 compiler override (allowed ONLY with --allow-c-plugins for plugins)
  --mode <bins|full>        Entrypoints: bins (DEFAULT; zed/selfhost/bins/{zedc_host,zedc_cross,zedi,zedsh}/main.zed,
                            matching BOOT v27 Stage 5) or full (legacy zedc_full/*_main.zed)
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
  const want = wantMap[arch];
  if (want !== undefined && eMachine !== want) {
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
  const want = wantMap[arch];
  if (want !== undefined && machine !== want) {
    fail(`PE Machine mismatch for ${filePath}: expected 0x${want.toString(16).padStart(4, "0")} (${arch}), got 0x${machine.toString(16).padStart(4, "0")}`);
  }
} else if (fmt === "macho") {
  if (raw.length < 8 || raw.readUInt32LE(0) !== 0xfeedfacf) {
    fail(`expected 64-bit little-endian Mach-O binary for ${filePath}`);
  }
  const cputype = raw.readUInt32LE(4);
  const wantMap = { x86_64: 0x01000007, arm64: 0x0100000c };
  const want = wantMap[arch];
  if (want !== undefined && cputype !== want) {
    fail(`Mach-O cputype mismatch for ${filePath}: expected 0x${want.toString(16).padStart(8, "0")} (${arch}), got 0x${cputype.toString(16).padStart(8, "0")}`);
  }
} else if (fmt === "wasm") {
  if (raw.length < 8 || !raw.subarray(0, 8).equals(Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]))) {
    fail(`expected Wasm v1 module for ${filePath}, got header 0x${raw.subarray(0, 8).toString("hex")}`);
  }
} else {
  fail(`unsupported binary format check: ${fmt}`);
}
NODE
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
        die "node required to verify ${want_fmt} header for ${bin_path}"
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
  command -v node >/dev/null 2>&1 || die "node required for pure-zed Mach-O JIT signing"
  node - "$macho_path" "$ident" "$plist_path" <<'NODE'
const crypto = require("crypto");
const fs = require("fs");

const [machoPath, ident, plistPath] = process.argv.slice(2);

function fail(msg) {
  console.error(msg);
  process.exit(1);
}

function parseXmlPlistDict(xmlBytes) {
  let xml = xmlBytes.toString("utf8").replace(/^\uFEFF/, "");
  xml = xml.replace(/<!--[\s\S]*?-->/g, "");
  xml = xml.replace(/<\?[\s\S]*?\?>/g, "");
  xml = xml.replace(/<!DOCTYPE[\s\S]*?>/gi, "");
  let i = 0;
  const n = xml.length;
  function skipWs() {
    while (i < n && /\s/.test(xml[i])) i++;
  }
  function unescapeXml(s) {
    return s
      .replace(/&lt;/g, "<")
      .replace(/&gt;/g, ">")
      .replace(/&quot;/g, '"')
      .replace(/&apos;/g, "'")
      .replace(/&amp;/g, "&");
  }
  function readTag() {
    skipWs();
    if (i >= n || xml[i] !== "<") throw new Error("expected '<'");
    const end = xml.indexOf(">", i + 1);
    if (end < 0) throw new Error("unterminated tag");
    const raw = xml.slice(i + 1, end).trim();
    i = end + 1;
    return raw;
  }
  function readTextUntil(closeTag) {
    const marker = `</${closeTag}>`;
    const end = xml.indexOf(marker, i);
    if (end < 0) throw new Error(`missing ${marker}`);
    const txt = xml.slice(i, end);
    i = end + marker.length;
    return unescapeXml(txt);
  }
  function parseValue() {
    const raw = readTag();
    if (raw === "true/" || raw === "true /") return true;
    if (raw === "false/" || raw === "false /") return false;
    if (raw === "dict/" || raw === "dict /") return {};
    if (raw === "array/" || raw === "array /") return [];
    if (raw === "string/" || raw === "string /") return "";
    if (raw === "dict") {
      const obj = {};
      while (true) {
        skipWs();
        if (xml.startsWith("</dict>", i)) {
          i += 7;
          return obj;
        }
        const kt = readTag();
        if (kt !== "key") throw new Error(`expected <key>, got <${kt}>`);
        const k = readTextUntil("key");
        obj[k] = parseValue();
      }
    }
    if (raw === "array") {
      const arr = [];
      while (true) {
        skipWs();
        if (xml.startsWith("</array>", i)) {
          i += 8;
          return arr;
        }
        arr.push(parseValue());
      }
    }
    if (raw === "string" || raw === "data" || raw === "date") return readTextUntil(raw);
    if (raw === "integer") return parseInt(readTextUntil("integer").trim(), 10);
    if (raw === "real") return parseFloat(readTextUntil("real").trim());
    throw new Error(`unexpected plist tag <${raw}>`);
  }
  const openPlist = readTag();
  if (!/^plist(\s|$)/.test(openPlist)) throw new Error("missing <plist> root");
  if (openPlist.endsWith("/")) throw new Error("empty <plist/>");
  const root = parseValue();
  const closePlist = readTag();
  if (closePlist !== "/plist") throw new Error("missing </plist>");
  skipWs();
  if (i !== n) throw new Error("trailing content after </plist>");
  if (root === null || typeof root !== "object" || Array.isArray(root)) return null;
  return root;
}

let raw = Buffer.from(fs.readFileSync(machoPath));
if (raw.length < 32 || raw.readUInt32LE(0) !== 0xfeedfacf) {
  fail(`not a 64-bit little-endian Mach-O binary: ${machoPath}`);
}

const xmlBytes = fs.readFileSync(plistPath);
const ncmds = raw.readUInt32LE(16);
const sizeofcmds = raw.readUInt32LE(20);
const endCmds = 32 + sizeofcmds;
if (endCmds > raw.length) {
  fail("invalid Mach-O 64 load command bounds");
}

let csLcOff = null;
let csDataoff = null;
let textFileoff = 0n;
let textFilesize = 0n;
let leLcOff = null;
let leFileoff = null;
let minSectOff = raw.length;

let off = 32;
for (let idx = 0; idx < ncmds; idx++) {
  if (off + 8 > endCmds) break;
  const cmd = raw.readUInt32LE(off);
  const csz = raw.readUInt32LE(off + 4);
  if (csz < 8 || off + csz > endCmds) break;
  if (cmd === 0x1d && csz >= 16) {
    csLcOff = off;
    csDataoff = raw.readUInt32LE(off + 8);
  } else if (cmd === 0x19 && csz >= 72) {
    const segRaw = raw.subarray(off + 8, off + 24);
    const nulIdx = segRaw.indexOf(0);
    const segname = segRaw.subarray(0, nulIdx >= 0 ? nulIdx : segRaw.length).toString("latin1");
    const fileoffBig = raw.readBigUInt64LE(off + 40);
    const filesizeBig = raw.readBigUInt64LE(off + 48);
    const fileoffNum = Number(fileoffBig);
    const nsects = raw.readUInt32LE(off + 64);
    if (filesizeBig > 0n && fileoffBig > 0n && fileoffNum < minSectOff) {
      minSectOff = fileoffNum;
    }
    if (segname === "__TEXT") {
      textFileoff = fileoffBig;
      textFilesize = filesizeBig;
      for (let s = 0; s < nsects; s++) {
        const soff = off + 72 + s * 80;
        if (soff + 80 <= off + csz) {
          const secFoff = raw.readUInt32LE(soff + 48);
          if (secFoff > 0 && secFoff < minSectOff) {
            minSectOff = secFoff;
          }
        }
      }
    } else if (segname === "__LINKEDIT") {
      leLcOff = off;
      leFileoff = fileoffBig;
    }
  }
  off += csz;
}

if (leLcOff === null || leFileoff === null) {
  fail("Mach-O 64 missing __LINKEDIT segment");
}

const alignUp = (v, a) => Math.floor((v + a - 1) / a) * a;
const alignUpBig = (v, a) => ((v + a - 1n) / a) * a;

if (csLcOff === null) {
  if (endCmds + 16 > minSectOff) {
    fail("Mach-O 64 lacks header padding to append LC_CODE_SIGNATURE");
  }
  csDataoff = alignUp(raw.length, 16);
  if (csDataoff > raw.length) {
    raw = Buffer.concat([raw, Buffer.alloc(csDataoff - raw.length)]);
  }
  csLcOff = endCmds;
  raw.writeUInt32LE(0x1d, csLcOff);
  raw.writeUInt32LE(16, csLcOff + 4);
  raw.writeUInt32LE(csDataoff, csLcOff + 8);
  raw.writeUInt32LE(0, csLcOff + 12);
  raw.writeUInt32LE(ncmds + 1, 16);
  raw.writeUInt32LE(sizeofcmds + 16, 20);
} else {
  if (
    csDataoff <= 0 ||
    csDataoff > raw.length ||
    csDataoff % 16 !== 0 ||
    csDataoff < endCmds ||
    BigInt(csDataoff) < leFileoff
  ) {
    fail("Mach-O 64 invalid LC_CODE_SIGNATURE dataoff");
  }
  raw = Buffer.from(raw.subarray(0, csDataoff));
}

const codeLimit = csDataoff;
const pageSize = 4096;
const nCodeSlots = Math.floor((codeLimit + pageSize - 1) / pageSize);
const nSpecialSlots = 5;
const identBytes = Buffer.from(ident + "\0", "utf8");
const entHdr = Buffer.alloc(8);
entHdr.writeUInt32BE(0xfade7171, 0);
entHdr.writeUInt32BE(8 + xmlBytes.length, 4);
const entBlob = Buffer.concat([entHdr, xmlBytes]);
const entHash = crypto.createHash("sha256").update(entBlob).digest();
const hashOff = 88 + identBytes.length + 32 * nSpecialSlots;
const cdLen = hashOff + 32 * nCodeSlots;
const sbHdr = 28;
const sbLen = sbHdr + cdLen + entBlob.length;
const sigSize = alignUp(sbLen, 16);

const newLeFsz = BigInt(codeLimit) + BigInt(sigSize) - leFileoff;
const newLeVsz = alignUpBig(newLeFsz, 16384n);
raw.writeUInt32LE(sigSize, csLcOff + 12);
raw.writeBigUInt64LE(newLeFsz, leLcOff + 48);
raw.writeBigUInt64LE(newLeVsz, leLcOff + 32);

let entDict;
try {
  entDict = parseXmlPlistDict(xmlBytes);
  if (!entDict) fail("invalid Mach-O entitlements plist root");
} catch (exc) {
  fail(`invalid Mach-O entitlements plist: ${exc.message}`);
}

const filetype = raw.readUInt32LE(12);
const csFlags = 0x00010002; // CS_ADHOC | CS_RUNTIME
let execsegFlags = filetype === 2 ? 0x0001n : 0n; // CS_EXECSEG_MAIN_BINARY for MH_EXECUTE
if (filetype === 2) {
  if (entDict["com.apple.security.cs.allow-jit"] === true) {
    execsegFlags |= 0x0040n; // CS_EXECSEG_JIT
  }
  if (entDict["com.apple.security.cs.allow-unsigned-executable-memory"] === true) {
    execsegFlags |= 0x0010n; // CS_EXECSEG_ALLOW_UNSIGNED
  }
}

const sbPrefix = Buffer.alloc(28 + 88);
sbPrefix.writeUInt32BE(0xfade0cc0, 0);
sbPrefix.writeUInt32BE(sbLen, 4);
sbPrefix.writeUInt32BE(2, 8);
sbPrefix.writeUInt32BE(0, 12);
sbPrefix.writeUInt32BE(sbHdr, 16);
sbPrefix.writeUInt32BE(5, 20);
sbPrefix.writeUInt32BE(sbHdr + cdLen, 24);

sbPrefix.writeUInt32BE(0xfade0c02, 28);
sbPrefix.writeUInt32BE(cdLen, 32);
sbPrefix.writeUInt32BE(0x00020400, 36);
sbPrefix.writeUInt32BE(csFlags, 40);
sbPrefix.writeUInt32BE(hashOff, 44);
sbPrefix.writeUInt32BE(88, 48);
sbPrefix.writeUInt32BE(nSpecialSlots, 52);
sbPrefix.writeUInt32BE(nCodeSlots, 56);
sbPrefix.writeUInt32BE(codeLimit, 60);
sbPrefix.writeUInt8(32, 64);
sbPrefix.writeUInt8(2, 65);
sbPrefix.writeUInt8(0, 66);
sbPrefix.writeUInt8(12, 67);
sbPrefix.writeUInt32BE(0, 68);
sbPrefix.writeUInt32BE(0, 72);
sbPrefix.writeUInt32BE(0, 76);
sbPrefix.writeUInt32BE(0, 80);
sbPrefix.writeBigUInt64BE(0n, 84);
sbPrefix.writeBigUInt64BE(textFileoff, 92);
sbPrefix.writeBigUInt64BE(textFilesize, 100);
sbPrefix.writeBigUInt64BE(execsegFlags, 108);

const sbParts = [sbPrefix, identBytes, entHash, Buffer.alloc(32 * (nSpecialSlots - 1))];
for (let p = 0; p < nCodeSlots; p++) {
  const start = p * pageSize;
  const chunk = raw.subarray(start, Math.min(start + pageSize, codeLimit));
  sbParts.push(crypto.createHash("sha256").update(chunk).digest());
}
sbParts.push(entBlob);
let sb = Buffer.concat(sbParts);
if (sb.length < sigSize) {
  sb = Buffer.concat([sb, Buffer.alloc(sigSize - sb.length)]);
}

const outBuf = Buffer.concat([raw, sb]);
const tmpPath = `${machoPath}.zedsign.${process.pid}.tmp`;
fs.writeFileSync(tmpPath, outBuf);
fs.chmodSync(tmpPath, 0o755);
fs.renameSync(tmpPath, machoPath);
NODE
}

# Zero-xcode-tools Mach-O 64 LC_CODE_SIGNATURE + Hardened Runtime JIT verifier.
verify_macho_jit_signature() {
  local macho_path="$1"
  command -v node >/dev/null 2>&1 || die "node required to verify Mach-O JIT signature"
  node - "$macho_path" <<'NODE'
const crypto = require("crypto");
const fs = require("fs");

const [filePath] = process.argv.slice(2);
function fail(msg) {
  console.error(msg);
  process.exit(1);
}

const raw = fs.readFileSync(filePath);
if (raw.length < 32 || raw.readUInt32LE(0) !== 0xfeedfacf) {
  fail(`verify_macho_jit_signature: not a Mach-O 64 binary: ${filePath}`);
}

const ncmds = raw.readUInt32LE(16);
let off = 32;
let csOff = null;
let csSz = null;
for (let idx = 0; idx < ncmds; idx++) {
  const cmd = raw.readUInt32LE(off);
  const csz = raw.readUInt32LE(off + 4);
  if (cmd === 0x1d && csz >= 16) {
    csOff = raw.readUInt32LE(off + 8);
    csSz = raw.readUInt32LE(off + 12);
    break;
  }
  off += csz;
}

if (csOff === null || csSz === null || csOff + csSz > raw.length) {
  fail(`verify_macho_jit_signature: missing or out-of-bounds LC_CODE_SIGNATURE in ${filePath}`);
}

const blob = raw.subarray(csOff, csOff + csSz);
const sbMagic = blob.readUInt32BE(0);
const sbLen = blob.readUInt32BE(4);
const sbCount = blob.readUInt32BE(8);
if (sbMagic !== 0xfade0cc0 || sbCount < 2) {
  fail(`verify_macho_jit_signature: invalid CS_SuperBlob header in ${filePath}`);
}

const slots = new Map();
for (let i = 0; i < sbCount; i++) {
  const st = blob.readUInt32BE(12 + i * 8);
  const so = blob.readUInt32BE(16 + i * 8);
  slots.set(st, so);
}

if (!slots.has(0) || !slots.has(5)) {
  fail(`verify_macho_jit_signature: missing CodeDirectory(0) or Entitlements(5) slot in ${filePath}`);
}

const cdOff = slots.get(0);
const entOff = slots.get(5);
const cdMagic = blob.readUInt32BE(cdOff);
const csFlags = blob.readUInt32BE(cdOff + 12);
const hashOff = blob.readUInt32BE(cdOff + 16);
const nSpec = blob.readUInt32BE(cdOff + 24);
const nCode = blob.readUInt32BE(cdOff + 28);
const codeLimit = blob.readUInt32BE(cdOff + 32);

if (cdMagic !== 0xfade0c02 || codeLimit !== csOff) {
  fail(`verify_macho_jit_signature: CodeDirectory magic/codeLimit mismatch in ${filePath}`);
}
if ((csFlags & 0x00010002) !== 0x00010002) {
  fail(`verify_macho_jit_signature: CS_ADHOC|CS_RUNTIME not set (flags=0x${csFlags.toString(16)})`);
}
if (nSpec < 5) {
  fail(`verify_macho_jit_signature: nSpecialSlots=${nSpec} < 5`);
}

const entMagic = blob.readUInt32BE(entOff);
const entLen = blob.readUInt32BE(entOff + 4);
if (entMagic !== 0xfade7171 || entOff + entLen > sbLen) {
  fail(`verify_macho_jit_signature: invalid embedded entitlements blob in ${filePath}`);
}

const entBlob = blob.subarray(entOff, entOff + entLen);
const xmlTxt = entBlob.subarray(8).toString("utf8");
if (!xmlTxt.includes("<key>com.apple.security.cs.allow-jit</key>")) {
  fail(`verify_macho_jit_signature: missing com.apple.security.cs.allow-jit in ${filePath}`);
}

const wantEntHash = crypto.createHash("sha256").update(entBlob).digest();
const slot5Off = cdOff + hashOff - 5 * 32;
if (!blob.subarray(slot5Off, slot5Off + 32).equals(wantEntHash)) {
  fail(`verify_macho_jit_signature: special slot -5 SHA-256 mismatch in ${filePath}`);
}

const pageSz = 4096;
for (let p = 0; p < nCode; p++) {
  const start = p * pageSz;
  const want = crypto
    .createHash("sha256")
    .update(raw.subarray(start, Math.min(start + pageSz, codeLimit)))
    .digest();
  const got = blob.subarray(cdOff + hashOff + p * 32, cdOff + hashOff + (p + 1) * 32);
  if (!got.equals(want)) {
    fail(`verify_macho_jit_signature: code page ${p} SHA-256 mismatch in ${filePath}`);
  }
}
NODE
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

is_forbidden_zero_c_shim_token() {
  local raw="${1:-}"
  local norm base
  [ -n "$raw" ] || return 0
  norm="$(printf '%s' "$raw" | tr '\\' '/' | tr '[:upper:]' '[:lower:]')"
  base="$(basename "$norm")"
  case "$norm" in
    -l*|-*dynamic-linker*|-*libc*) return 0 ;;
  esac
  case "$base" in
    *rt_shim*|*mcp_tty_bridge*|*main_shim*|*zed-entry.c*|*libc.so*|*libc.a*|*libcmt*) return 0 ;;
    *.c|*.h|cc|gcc|clang|c++|g++|clang++|tcc|crt0.o|crt1.o|scrt1.o|rcrt1.o|gcrt1.o|crti.o|crtn.o|crtbegin.o|crtend.o) return 0 ;;
  esac
  return 1
}

resolve_zero_c_shim_ld() {
  local cand="${LD_BIN:-}" base
  if [ -n "$cand" ]; then
    if is_forbidden_zero_c_shim_token "$cand"; then
      die "--zero-c-shim forbids C compiler / C-shim linker '${cand}' (requires ld.lld or ld)"
    fi
    base="$(basename "$(printf '%s' "$cand" | tr '\\' '/' | tr '[:upper:]' '[:lower:]')")"
    case "$base" in
      ld.lld|ld|ld.bfd|ld.lld-*) ;;
      *) die "--zero-c-shim requires ld.lld or ld, refusing '${cand}'" ;;
    esac
    command -v "$cand" >/dev/null 2>&1 || die "--zero-c-shim linker not found on PATH: ${cand}"
    printf '%s\n' "$cand"
    return
  fi
  for cand in ld.lld ld; do
    if command -v "$cand" >/dev/null 2>&1; then
      printf '%s\n' "$cand"
      return
    fi
  done
  die "no pure static ELF linker (ld.lld or ld) found on PATH for --zero-c-shim"
}

verify_zero_c_shim_elf_binary() {
  local exe_path="$1"
  if command -v readelf >/dev/null 2>&1; then
    if readelf -d "$exe_path" 2>&1 | grep -Fq "NEEDED"; then
      die "Zero-C-Shim binary ${exe_path} has forbidden dynamic NEEDED dependencies"
    fi
    if readelf -l "$exe_path" 2>&1 | grep -Eq 'INTERP|DYNAMIC'; then
      die "Zero-C-Shim binary ${exe_path} has forbidden PT_INTERP/PT_DYNAMIC"
    fi
  fi
  if command -v nm >/dev/null 2>&1; then
    local undefs bad_syms
    undefs="$(nm -u "$exe_path" 2>/dev/null || true)"
    [ -z "$undefs" ] || die "Zero-C-Shim binary ${exe_path} has unresolved undefined symbols"
    bad_syms="$(nm "$exe_path" 2>/dev/null | awk '{print $NF}' | grep -E '(^|_)(rt_shim|mcp_tty_bridge|main_shim)($|_)|^__libc_start_main$' || true)"
    [ -z "$bad_syms" ] || die "Zero-C-Shim binary ${exe_path} linked forbidden legacy C-shim/libc symbol(s): ${bad_syms}"
  fi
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
    --ld) LD_BIN="$2"; shift 2 ;;
    --pure-rt-archive) PURE_RT_ARCHIVE="$2"; shift 2 ;;
    --pure-start-obj) PURE_START_OBJ="$2"; shift 2 ;;
    --zero-c-shim) ZERO_C_SHIM=1; shift 1 ;;
    --skip-plugins) SKIP_PLUGINS=1; shift 1 ;;
    --pure-zed-plugins) PURE_ZED_PLUGINS=1; shift 1 ;;
    --allow-c-plugins) ALLOW_C_PLUGINS=1; shift 1 ;;
    --rt-shim|--main-shim|--legacy-c-shim)
      die "Zero-C-Shim is mandatory for production 4-bin builds; refusing legacy C-shim option '$1' (use --pure-rt-archive / --pure-start-obj)"
      ;;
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

if [ "$SKIP_PLUGINS" -eq 1 ] && [ "$ALLOW_C_PLUGINS" -eq 1 ]; then
  die "--skip-plugins and --allow-c-plugins cannot be combined"
fi
if [ "$PURE_ZED_PLUGINS" -eq 1 ] && { [ "$SKIP_PLUGINS" -eq 1 ] || [ "$ALLOW_C_PLUGINS" -eq 1 ]; }; then
  die "--pure-zed-plugins cannot be combined with --skip-plugins or --allow-c-plugins"
fi
if [ -n "$PURE_RT_ARCHIVE" ] && is_forbidden_zero_c_shim_token "$PURE_RT_ARCHIVE"; then
  die "--zero-c-shim forbids C-shim/libc archive path: ${PURE_RT_ARCHIVE}"
fi
if [ -n "$PURE_START_OBJ" ] && is_forbidden_zero_c_shim_token "$PURE_START_OBJ"; then
  die "--zero-c-shim forbids C-shim/CRT startup object path: ${PURE_START_OBJ}"
fi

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

if [ "$TARGET" != "$HOST_TARGET" ] && [ "$TARGET" != "wasm32-wasi" ]; then
  die "cross-building native binaries for --target '${TARGET}' from host '${HOST_TARGET}' is not supported (emit-obj emits host objects only; build natively on '${TARGET}' or use zedc-cross)"
fi

case "$TARGET" in
  x86_64-*) DYNLIB_ARCH="x86_64" ;;
  aarch64-*) DYNLIB_ARCH="arm64" ;;
  riscv64-*) DYNLIB_ARCH="riscv64" ;;
  wasm32-wasi) DYNLIB_ARCH="wasm32" ;;
  *) DYNLIB_ARCH="auto" ;;
esac

case "$BUILD_MODE" in
  bins)
    BIN_ENTRIES=(
      "zedc|zed/selfhost/bins/zedc_host/main.zed|host"
      "zedc-cross|zed/selfhost/bins/zedc_cross/main.zed|cross"
      "zedi|zed/selfhost/bins/zedi/main.zed|repl"
      "zedsh|zed/selfhost/bins/zedsh/main.zed|shell"
    )
    ;;
  full)
    BIN_ENTRIES=(
      "zedc|zed/selfhost/zedc_full/host_main.zed|host"
      "zedc-cross|zed/selfhost/zedc_full/cross_main.zed|cross"
      "zedi|zed/selfhost/zedc_full/zedi_main.zed|repl"
      "zedsh|zed/selfhost/zedc_full/zedsh_main.zed|shell"
    )
    ;;
  *)
    die "unsupported --mode '${BUILD_MODE}' (expected: bins|full)"
    ;;
esac

[ -f "$BUILD_DYNLIBS_SCRIPT" ] || die "missing plugin build script: $BUILD_DYNLIBS_SCRIPT"
verify_entitlements_plist

for entry in "${BIN_ENTRIES[@]}"; do
  IFS='|' read -r bname brel _bkind <<< "$entry"
  [ -f "${REPO_ROOT}/${brel}" ] || die "missing entrypoint source for ${bname}: ${REPO_ROOT}/${brel}"
done

BIN_DIR="${OUT_DIR}/bin"
RT_DIR="${OUT_DIR}/${LIBDIR_NAME}/zed/rt"
BACKENDS_DIR="${OUT_DIR}/${LIBDIR_NAME}/zed/backends"
reject_bin_lib_path "$RT_DIR"
reject_bin_lib_path "$BACKENDS_DIR"

if [ "$DYNLIB_FMT" != "wasm" ] && [ "$TARGET" != "x86_64-linux" ]; then
  die "--zero-c-shim pure-Zed runtime units currently support x86_64-linux or wasm32-wasi (got: ${TARGET})"
fi
if [ -n "$CC_BIN" ] && [ "$ALLOW_C_PLUGINS" -ne 1 ]; then
  die "--zero-c-shim forbids --cc '${CC_BIN}' for binary linking (use --ld ld.lld/ld; --cc is allowed only with --allow-c-plugins for C-template plugins)"
fi

if [ "$DRY_RUN" -eq 1 ]; then
  EP_LIST=""
  for entry in "${BIN_ENTRIES[@]}"; do
    IFS='|' read -r _bn brel _bk <<< "$entry"
    EP_LIST="${EP_LIST:+${EP_LIST}, }${brel}"
  done
  echo "==> [dry-run] target=${TARGET} mode=${BUILD_MODE} out=${OUT_DIR} zero_c_shim=${ZERO_C_SHIM} (DEFAULT)"
  echo "    bin_dir=${BIN_DIR}"
  echo "    pure_rt_dir=${RT_DIR} (libzed_rt_pure.a + zed_start.o; ZERO legacy C shims)"
  echo "    backends_dir=${BACKENDS_DIR}"
  echo "    macos_signer=${MACOS_SIGNER} (zero xcode-tools, entitlements=${ENTITLEMENTS_PLIST})"
  echo "    binaries=4 (zedc${EXE_EXT}, zedc-cross${EXE_EXT}, zedi${EXE_EXT}, zedsh${EXE_EXT})"
  echo "    entrypoints=${EP_LIST}"
  if [ "$DYNLIB_FMT" = "wasm" ] || [ "$PURE_ZED_PLUGINS" -eq 1 ]; then
    echo "    plugins=12 (pure-Zed --zero-c-shim: 8 libzed_be_* + 4 libzed_os_*${DYLIB_EXT}; 0 C compiler invocations)"
  elif [ "$ALLOW_C_PLUGINS" -eq 1 ]; then
    echo "    plugins=12 (8 libzed_be_* + 4 libzed_os_*${DYLIB_EXT}; MCUs need zero OS lib)"
  else
    echo "    plugins=omitted (0 C compiler invocations; pass --pure-zed-plugins or --allow-c-plugins)"
  fi
  exit 0
fi

COMPILER_BIN="$(resolve_compiler)"
if [ "$DYNLIB_FMT" != "wasm" ]; then
  LD_BIN="$(resolve_zero_c_shim_ld)"
fi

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

mkdir -p "$BIN_DIR"

# Step 1: Stage pure-Zed Zero-C-Shim static runtime (libzed_rt_pure.a + zed_start.o).
STAGED_PURE_AR=""
STAGED_PURE_START=""
if [ "$DYNLIB_FMT" != "wasm" ]; then
  [ -f "$BUILD_RELEASE_SCRIPT" ] || die "missing release script for stage-pure-rt: ${BUILD_RELEASE_SCRIPT}"
  if [ "$VERIFY_PLUGINS" -eq 0 ] && ! command -v nm >/dev/null 2>&1 \
    && [ -n "$PURE_RT_ARCHIVE" ] && [ -n "$PURE_START_OBJ" ] \
    && [ -s "$PURE_RT_ARCHIVE" ] && [ -s "$PURE_START_OBJ" ]; then
    is_forbidden_zero_c_shim_token "$PURE_RT_ARCHIVE" && die "Zero-C-Shim forbids archive: ${PURE_RT_ARCHIVE}"
    is_forbidden_zero_c_shim_token "$PURE_START_OBJ" && die "Zero-C-Shim forbids start obj: ${PURE_START_OBJ}"
    mkdir -p "$RT_DIR"
    cp "$PURE_RT_ARCHIVE" "${RT_DIR}/libzed_rt_pure.a"
    cp "$PURE_START_OBJ" "${RT_DIR}/zed_start.o"
    chmod 0644 "${RT_DIR}/libzed_rt_pure.a" "${RT_DIR}/zed_start.o"
  else
    RT_STAGE_PREFIX="${WORK_DIR}/pure_rt_stage"
    STAGE_ARGS=(stage-pure-rt --stage-dir "$RT_STAGE_PREFIX" --compiler "$COMPILER_BIN")
    [ -n "$PURE_RT_ARCHIVE" ] && STAGE_ARGS+=(--pure-rt-archive "$PURE_RT_ARCHIVE")
    [ -n "$PURE_START_OBJ" ] && STAGE_ARGS+=(--pure-start-obj "$PURE_START_OBJ")
    bash "$BUILD_RELEASE_SCRIPT" "${STAGE_ARGS[@]}"
    mkdir -p "$RT_DIR"
    cp "${RT_STAGE_PREFIX}/lib/zed/rt/libzed_rt_pure.a" "${RT_DIR}/libzed_rt_pure.a"
    cp "${RT_STAGE_PREFIX}/lib/zed/rt/zed_start.o" "${RT_DIR}/zed_start.o"
    chmod 0644 "${RT_DIR}/libzed_rt_pure.a" "${RT_DIR}/zed_start.o"
  fi
  STAGED_PURE_AR="${RT_DIR}/libzed_rt_pure.a"
  STAGED_PURE_START="${RT_DIR}/zed_start.o"
fi

# Step 2: Compile & link all 4 standalone binaries deterministically via pure-Zed Zero-C-Shim (NEVER symlinks).
echo "==> Compiling 4 standalone Zero-C-Shim binaries (mode=${BUILD_MODE}, target=${TARGET})..."
for entry in "${BIN_ENTRIES[@]}"; do
  IFS='|' read -r bname brel _bkind <<< "$entry"
  src_zed="${REPO_ROOT}/${brel}"
  obj_out="${WORK_DIR}/${bname}.o"
  bin_out="${BIN_DIR}/${bname}${EXE_EXT}"

  if [ "$DYNLIB_FMT" = "wasm" ]; then
    "$COMPILER_BIN" build --wasi "$src_zed" -o "$bin_out"
    chmod 0644 "$bin_out"
  else
    ZED_OPT_LEVEL="${ZED_OPT_LEVEL:-3}" ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 \
      "$COMPILER_BIN" emit-obj "$src_zed" "$obj_out"
    [ -s "$obj_out" ] || die "emit-obj produced empty object for ${bname}"
    for tok in "$LD_BIN" "$STAGED_PURE_START" "$STAGED_PURE_AR" "$obj_out" "$bin_out"; do
      if is_forbidden_zero_c_shim_token "$tok"; then
        die "Zero-C-Shim link refused forbidden C-shim/libc token: ${tok}"
      fi
    done
    "$LD_BIN" -static -nostdlib --build-id=none -s -e _start \
      --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap \
      "$STAGED_PURE_START" "$obj_out" --start-group "$STAGED_PURE_AR" --end-group -o "$bin_out"
    chmod 0755 "$bin_out"
    verify_zero_c_shim_elf_binary "$bin_out"
  fi
  [ -f "$bin_out" ] && [ ! -L "$bin_out" ] && [ -s "$bin_out" ] \
    || die "failed to produce standalone regular binary: ${bin_out}"
  verify_binary_format_and_arch "$bin_out" "$DYNLIB_FMT" "$DYNLIB_ARCH"
  echo "  [built] ${bin_out} ($(wc -c < "$bin_out" | tr -d '[:space:]') bytes)"
done

# Step 3: Build all 12 orthogonal ZABI v1 plugins (pure-Zed --zero-c-shim, WASM pure, or opt-in C-template).
# Prefer the freshly built sibling zedc-cross (which accepts --emit=dylib --target) when runnable on host.
BUILT_PLUGINS=0
if [ "$DYNLIB_FMT" = "wasm" ] || [ "$PURE_ZED_PLUGINS" -eq 1 ] || [ "$ALLOW_C_PLUGINS" -eq 1 ]; then
  mkdir -p "$BACKENDS_DIR"
  PLUGIN_COMPILER="$COMPILER_BIN"
  if [ "$DYNLIB_FMT" != "wasm" ] && [ -x "${BIN_DIR}/zedc-cross${EXE_EXT}" ]; then
    if "${BIN_DIR}/zedc-cross${EXE_EXT}" --version 2>/dev/null | grep -qi "zed"; then
      PLUGIN_COMPILER="${BIN_DIR}/zedc-cross${EXE_EXT}"
    fi
  fi
  echo "==> Building all 12 ZABI v1 plugins (format=${DYNLIB_FMT}, arch=${DYNLIB_ARCH}, pure_zed=${PURE_ZED_PLUGINS}, compiler=${PLUGIN_COMPILER})..."
  PLUGIN_STAGE="${WORK_DIR}/plugin_stage"
  BD_ARGS=(--out-dir "$PLUGIN_STAGE" --format "$DYNLIB_FMT" --arch "$DYNLIB_ARCH")
  if [ "$DYNLIB_FMT" = "wasm" ] || [ "$PURE_ZED_PLUGINS" -eq 1 ]; then
    BD_ARGS+=(--zero-c-shim --compiler "$PLUGIN_COMPILER")
    if [ "$DYNLIB_FMT" != "wasm" ]; then
      BD_ARGS+=(--ld "$LD_BIN")
    fi
  elif [ "$DYNLIB_FMT" != "wasm" ]; then
    CC_BIN="$(resolve_cc)"
    BD_ARGS+=(--cc "$CC_BIN")
  fi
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
  BUILT_PLUGINS=1
else
  echo "==> Omitting 12 C-template ZABI v1 plugins under Zero-C-Shim default (0 C compiler invocations; pass --allow-c-plugins to opt in)"
fi

# Step 4: Enforce final non-bin/lib & zero-C-shim layout & write deterministic SHA256SUMS.txt.
[ ! -e "${BIN_DIR}/lib" ] || die "forbidden ${BIN_DIR}/lib directory detected!"
[ ! -e "${BIN_DIR}/lib64" ] || die "forbidden ${BIN_DIR}/lib64 directory detected!"
if find "$OUT_DIR" -maxdepth 4 \( -name 'rt_shim.o' -o -name 'rt_shim.c' -o -name 'rt_shim_ecs_v091.h' -o -name 'mcp_tty_bridge.c' \) | grep -q .; then # forbidden legacy C-shim guard
  die "forbidden legacy C shim artifact detected in ${OUT_DIR}"
fi

SUMS_FILE="${OUT_DIR}/SHA256SUMS.txt"
: > "$SUMS_FILE"
for bname in zedc zedc-cross zedi zedsh; do
  rel="bin/${bname}${EXE_EXT}"
  printf '%s  %s\n' "$(sha256_file "${OUT_DIR}/${rel}")" "$rel" >> "$SUMS_FILE"
done
if [ -n "$STAGED_PURE_AR" ]; then
  for rt_f in libzed_rt_pure.a zed_start.o; do
    rel="${LIBDIR_NAME}/zed/rt/${rt_f}"
    printf '%s  %s\n' "$(sha256_file "${OUT_DIR}/${rel}")" "$rel" >> "$SUMS_FILE"
  done
fi
if [ "$BUILT_PLUGINS" -eq 1 ]; then
  for stem in "${CANONICAL_12_STEMS[@]}"; do
    rel="${LIBDIR_NAME}/zed/backends/${stem}${DYLIB_EXT}"
    printf '%s  %s\n' "$(sha256_file "${OUT_DIR}/${rel}")" "$rel" >> "$SUMS_FILE"
  done
fi

if [ "$BUILT_PLUGINS" -eq 1 ] && [ "$VERIFY_PLUGINS" -eq 1 ]; then
  echo "==> Build complete: 4 Zero-C-Shim standalone binaries + 12 ZABI v1 plugins verified in ${OUT_DIR}"
else
  echo "==> Build complete: 4 Zero-C-Shim standalone binaries staged in ${OUT_DIR}"
fi
