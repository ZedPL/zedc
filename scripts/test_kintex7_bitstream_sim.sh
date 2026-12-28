#!/usr/bin/env bash
# test_kintex7_bitstream_sim.sh — External Series-7 / Kintex-7 bitstream simulation harness
# (the FPGA equivalent of QEMU for ARM64/RISC-V).
#
# Pipeline:
#   Stage 0: Silicon-exact `.bit` validation via Node.js (13-byte magic, `a..e` TLV header,
#            sync word `0xAA995566`, Type-1/Type-2 packets, `IDCODE`, word-50 Hamming `icap_ecc`,
#            2-zero-frame row separators, 37-bit reflected `CRC32-C`, and `DESYNC` tail).
#   Stage 1: Project X-Ray `bitread` (`.bit` -> `.bits` frame/bit coordinates).
#   Stage 2: Project X-Ray `bit2fasm` (`.bit` -> `.fasm` FPGA Assembly).
#   Stage 3: `f4pga-xc-fasm2bels` (`xc-fasm2bels`: `.fasm` -> structural Series-7 Verilog netlist).
#   Stage 4: `verilator` or `iverilog` + `vvp` simulation against `yosys/techlibs/xilinx/cells_sim.v`
#            and a user-supplied Verilog/SystemVerilog testbench (`--tb`).
set -euo pipefail

PART="xc7k70t"
BIT_FILE=""
TB_FILE=""
PRJXRAY_DB="${PRJXRAY_DB_DIR:-}"
CELLS_SIM="${YOSYS_XILINX_CELLS_SIM:-}"
SIM_BACKEND="auto"
WORK_DIR=""
KEEP_WORK=0
DRY_RUN=0
CHECK_TOOLS=0
CHECK_ECC=1
TOP_MODULE=""

usage() {
  cat <<'USAGE'
Usage: scripts/test_kintex7_bitstream_sim.sh [OPTIONS]

External Xilinx Series-7 / Kintex-7 bitstream verification & simulation harness:
  .bit -> [Stage-0 TLV/Sync/ECC/CRC32-C] -> bitread -> bit2fasm -> xc-fasm2bels -> verilator|iverilog

Options:
  --bit <file>          Path to Xilinx Series-7 `.bit` bitstream file
  --part <part>         Kintex-7 part name (default: xc7k70t; supports xc7k70t, xc7k160t,
                        xc7k325t, xc7k410t, xc7k480t and package-qualified names like xc7k70tfbg676-1)
  --tb <verilog_tb>     Verilog/SystemVerilog testbench file to simulate against reconstructed netlist
  --prjxray-db <dir>    Path to Project X-Ray kintex7 database directory (or set PRJXRAY_DB_DIR)
  --cells-sim <file>    Path to Yosys Xilinx cells_sim.v (auto-discovered if omitted)
  --sim <backend>       Simulator backend: verilator | iverilog | auto (default: auto)
  --top <module>        Optional top-level testbench module name
  --work-dir <dir>      Use an explicit working directory (implies --keep-work)
  --keep-work           Preserve temporary working directory after completion
  --no-ecc              Skip word-50 Hamming icap_ecc verification on FDRI frames
  --dry-run             Validate `.bit` (if provided) and print planned pipeline without running EDA tools
  --check-tools         Check availability of required external EDA tools and print install instructions
  -h, --help            Show this help message
USAGE
}

die() {
  echo "ERROR: $*" >&2
  exit 1
}

die_usage() {
  echo "ERROR: $*" >&2
  echo "Run with --help for usage." >&2
  exit 2
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --bit)
      [ "$#" -ge 2 ] || die_usage "--bit requires a file path"
      BIT_FILE="$2"
      shift 2
      ;;
    --part)
      [ "$#" -ge 2 ] || die_usage "--part requires a Kintex-7 part name"
      PART="$2"
      shift 2
      ;;
    --tb)
      [ "$#" -ge 2 ] || die_usage "--tb requires a Verilog testbench file path"
      TB_FILE="$2"
      shift 2
      ;;
    --prjxray-db)
      [ "$#" -ge 2 ] || die_usage "--prjxray-db requires a directory path"
      PRJXRAY_DB="$2"
      shift 2
      ;;
    --cells-sim)
      [ "$#" -ge 2 ] || die_usage "--cells-sim requires a file path"
      CELLS_SIM="$2"
      shift 2
      ;;
    --sim)
      [ "$#" -ge 2 ] || die_usage "--sim requires one of: verilator, iverilog, auto"
      SIM_BACKEND="$2"
      shift 2
      ;;
    --top)
      [ "$#" -ge 2 ] || die_usage "--top requires a module name"
      TOP_MODULE="$2"
      shift 2
      ;;
    --work-dir)
      [ "$#" -ge 2 ] || die_usage "--work-dir requires a directory path"
      WORK_DIR="$2"
      KEEP_WORK=1
      shift 2
      ;;
    --keep-work)
      KEEP_WORK=1
      shift
      ;;
    --no-ecc)
      CHECK_ECC=0
      shift
      ;;
    --dry-run)
      DRY_RUN=1
      shift
      ;;
    --check-tools)
      CHECK_TOOLS=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      die_usage "Unknown option: $1"
      ;;
  esac
done

case "$SIM_BACKEND" in
  verilator|iverilog|auto) ;;
  *) die_usage "Invalid --sim value '$SIM_BACKEND' (expected: verilator, iverilog, or auto)" ;;
esac

normalize_part_family() {
  local raw="$1"
  local lower
  lower="$(printf '%s' "$raw" | tr '[:upper:]' '[:lower:]')"
  case "$lower" in
    xc7k70t*|7k70t*)   printf 'xc7k70t' ;;
    xc7k160t*|7k160t*) printf 'xc7k160t' ;;
    xc7k325t*|7k325t*) printf 'xc7k325t' ;;
    xc7k410t*|7k410t*) printf 'xc7k410t' ;;
    xc7k480t*|7k480t*) printf 'xc7k480t' ;;
    *) return 1 ;;
  esac
}

PART_BASE="$(normalize_part_family "$PART" || true)"
if [ -z "$PART_BASE" ]; then
  die_usage "Unsupported Kintex-7 part '$PART' (supported: xc7k70t, xc7k160t, xc7k325t, xc7k410t, xc7k480t)"
fi

print_install_instructions() {
  cat <<'INSTALL'
=== External Series-7 Bitstream Simulation Toolchain Install Instructions ===

1. Verilator and Icarus Verilog (iverilog/vvp) + Yosys Xilinx cell models:
   Debian / Ubuntu:
     sudo apt-get update
     sudo apt-get install -y verilator iverilog yosys
   macOS (Homebrew):
     brew install verilator icarus-verilog yosys

2. Project X-Ray (`prjxray`: `bitread`, `bit2fasm`, and `prjxray-db` kintex7 database):
     git clone https://github.com/f4pga/prjxray.git
     cd prjxray
     git submodule update --init --recursive
     mkdir -p build && cd build && cmake .. && make -j"$(nproc)"
     export PATH="$PWD/tools:$PWD/../utils:$PATH"
     # Download prebuilt kintex7 database (or build locally):
     git clone --depth 1 https://github.com/f4pga/prjxray-db.git /opt/prjxray-db
     export PRJXRAY_DB_DIR=/opt/prjxray-db/kintex7

3. f4pga-xc-fasm2bels (`xc-fasm2bels` — FASM to Series-7 structural Verilog netlist):
     # Install xc-fasm2bels from the upstream repository:
     #   https://github.com/f4pga/f4pga-xc-fasm2bels
     # Follow the upstream repository instructions to install the `xc-fasm2bels` CLI on PATH.
     # Verify CLI entrypoint:
     xc-fasm2bels --help

4. Yosys Xilinx Series-7 simulation primitives (`cells_sim.v`):
   Installed with Yosys at `$(yosys-config --datdir)/xilinx/cells_sim.v`
   (or override explicitly via `--cells-sim <path>` / `YOSYS_XILINX_CELLS_SIM`).
INSTALL
}

find_cells_sim() {
  if [ -n "$CELLS_SIM" ] && [ -f "$CELLS_SIM" ]; then
    printf '%s\n' "$CELLS_SIM"
    return 0
  fi
  if command -v yosys-config >/dev/null 2>&1; then
    local datdir
    datdir="$(yosys-config --datdir 2>/dev/null || true)"
    if [ -n "$datdir" ] && [ -f "$datdir/xilinx/cells_sim.v" ]; then
      printf '%s\n' "$datdir/xilinx/cells_sim.v"
      return 0
    fi
  fi
  local candidate
  for candidate in \
    /usr/share/yosys/xilinx/cells_sim.v \
    /usr/local/share/yosys/xilinx/cells_sim.v \
    /opt/homebrew/share/yosys/xilinx/cells_sim.v; do
    if [ -f "$candidate" ]; then
      printf '%s\n' "$candidate"
      return 0
    fi
  done
  return 1
}

find_prjxray_db() {
  if [ -n "$PRJXRAY_DB" ]; then
    if [ -d "$PRJXRAY_DB/kintex7" ]; then
      printf '%s\n' "$PRJXRAY_DB/kintex7"
      return 0
    elif [ -d "$PRJXRAY_DB" ]; then
      printf '%s\n' "$PRJXRAY_DB"
      return 0
    fi
    return 1
  fi
  local candidate
  for candidate in \
    "$HOME/opt/fpga/prjxray-db/kintex7" \
    /opt/prjxray-db/kintex7 \
    /usr/share/prjxray-db/kintex7 \
    /usr/local/share/prjxray-db/kintex7; do
    if [ -d "$candidate" ]; then
      printf '%s\n' "$candidate"
      return 0
    fi
  done
  return 1
}

find_part_yaml() {
  local db_root="$1"
  local candidate
  for candidate in \
    "$db_root/$PART/part.yaml" \
    "$db_root/$PART_BASE/part.yaml" \
    "$db_root/${PART_BASE}fbg676-1/part.yaml" \
    "$db_root/${PART_BASE}ffg676-1/part.yaml" \
    "$db_root/${PART_BASE}ffg900-1/part.yaml"; do
    if [ -f "$candidate" ]; then
      printf '%s\n' "$candidate"
      return 0
    fi
  done
  return 1
}

find_fasm2bels() {
  if command -v xc-fasm2bels >/dev/null 2>&1; then
    command -v xc-fasm2bels
    return 0
  fi
  if command -v fasm2bels >/dev/null 2>&1; then
    command -v fasm2bels
    return 0
  fi
  return 1
}

resolve_simulator() {
  case "$SIM_BACKEND" in
    verilator)
      if command -v verilator >/dev/null 2>&1; then
        printf 'verilator\n'
        return 0
      fi
      return 1
      ;;
    iverilog)
      if command -v iverilog >/dev/null 2>&1 && command -v vvp >/dev/null 2>&1; then
        printf 'iverilog\n'
        return 0
      fi
      return 1
      ;;
    auto)
      if command -v verilator >/dev/null 2>&1; then
        printf 'verilator\n'
        return 0
      elif command -v iverilog >/dev/null 2>&1 && command -v vvp >/dev/null 2>&1; then
        printf 'iverilog\n'
        return 0
      fi
      return 1
      ;;
  esac
}

check_tools_report() {
  local missing=0
  local p_node p_bitread p_bit2fasm p_f2b p_verilator p_iverilog p_vvp p_cells p_db
  p_node="$(command -v node 2>/dev/null || true)"
  p_bitread="$(command -v bitread 2>/dev/null || true)"
  p_bit2fasm="$(command -v bit2fasm 2>/dev/null || true)"
  p_f2b="$(find_fasm2bels 2>/dev/null || true)"
  p_verilator="$(command -v verilator 2>/dev/null || true)"
  p_iverilog="$(command -v iverilog 2>/dev/null || true)"
  p_vvp="$(command -v vvp 2>/dev/null || true)"
  p_cells="$(find_cells_sim 2>/dev/null || true)"
  p_db="$(find_prjxray_db 2>/dev/null || true)"

  echo "=== Kintex-7 External Bitstream Simulator Tool Check (--sim ${SIM_BACKEND}, --part ${PART}) ==="
  printf '  %-20s : %s\n' "node" "${p_node:-MISSING}"
  printf '  %-20s : %s\n' "bitread (prjxray)" "${p_bitread:-MISSING}"
  printf '  %-20s : %s\n' "bit2fasm (prjxray)" "${p_bit2fasm:-MISSING}"
  printf '  %-20s : %s\n' "xc-fasm2bels" "${p_f2b:-MISSING}"
  printf '  %-20s : %s\n' "verilator" "${p_verilator:-MISSING}"
  printf '  %-20s : %s\n' "iverilog" "${p_iverilog:-MISSING}"
  printf '  %-20s : %s\n' "vvp" "${p_vvp:-MISSING}"
  printf '  %-20s : %s\n' "xilinx cells_sim.v" "${p_cells:-MISSING}"
  printf '  %-20s : %s\n' "prjxray-db (kintex7)" "${p_db:-MISSING}"

  [ -n "$p_node" ] || missing=1
  [ -n "$p_bitread" ] || missing=1
  [ -n "$p_bit2fasm" ] || missing=1
  [ -n "$p_f2b" ] || missing=1
  [ -n "$p_cells" ] || missing=1
  [ -n "$p_db" ] || missing=1

  if ! resolve_simulator >/dev/null 2>&1; then
    missing=1
  fi

  if [ "$missing" -ne 0 ]; then
    echo ""
    echo "STATUS: MISSING REQUIRED EXTERNAL TOOLS (exit 3)"
    echo ""
    print_install_instructions
    return 3
  fi

  local chosen_sim
  chosen_sim="$(resolve_simulator)"
  echo ""
  echo "STATUS: OK (selected simulator: ${chosen_sim})"
  return 0
}

validate_bitstream_stage0() {
  local bit_path="$1"
  local part_base="$2"
  local check_ecc="$3"

  command -v node >/dev/null 2>&1 || die "node is required for Stage 0 .bit validation"
  [ -f "$bit_path" ] || die "Bitstream file not found: $bit_path"

  node - "$bit_path" "$part_base" "$check_ecc" <<'NODE'
const fs = require("fs");

const bitPath = process.argv[2];
const partBase = process.argv[3];
const checkEcc = parseInt(process.argv[4], 10) !== 0;

const PART_IDCODES = {
  xc7k70t: 0x03647093,
  xc7k160t: 0x0364c093,
  xc7k325t: 0x03651093,
  xc7k410t: 0x03656093,
  xc7k480t: 0x0365b093,
};

const K7_SYNC_WORD = 0xaa995566;
const K7_CRC32C_POLY = 0x82f63b78;
const K7_FRAME_WORDS = 101;
const K7_ECC_WORD_IDX = 50;
const K7_ROW_SEP_FRAMES = 2;
const K7_NOOP_WORD = 0x20000000;
const K7_DUMMY_WORD = 0xffffffff;
const K7_BUS_WIDTH_SYNC = 0x000000bb;
const K7_BUS_WIDTH_DETECT = 0x11220044;
const K7_KNOWN_REG_MASK = 0x815b7fff;

const BIT_MAGIC = Buffer.from([
  0x00, 0x09,
  0x0f, 0xf0, 0x0f, 0xf0, 0x0f, 0xf0, 0x0f, 0xf0,
  0x00, 0x00, 0x01,
]);

function hex(val, width) {
  return (val >>> 0).toString(16).padStart(width, "0");
}

function fail(code, detail) {
  process.stderr.write(`[bit-validate] FAIL (${code}): ${detail}\n`);
  process.exit(1);
}

function crc32cStep37(crc, regAddr, dataWord) {
  let c = crc >>> 0;
  const lo = dataWord >>> 0;
  const hi = regAddr & 0x1f;
  for (let k = 0; k < 32; k++) {
    const bitIn = (lo >>> k) & 1;
    const shifted = c >>> 1;
    c = (c ^ bitIn) & 1 ? (shifted ^ K7_CRC32C_POLY) >>> 0 : shifted;
  }
  for (let k = 0; k < 5; k++) {
    const bitIn = (hi >>> k) & 1;
    const shifted = c >>> 1;
    c = (c ^ bitIn) & 1 ? (shifted ^ K7_CRC32C_POLY) >>> 0 : shifted;
  }
  return c >>> 0;
}

function icapEccWord(idx, word, ecc) {
  let base;
  if (idx > 37) base = idx * 32 + 4960;
  else if (idx > 6) base = idx * 32 + 4928;
  else base = idx * 32 + 4896;
  const masked = (idx === K7_ECC_WORD_IDX ? word & 0xffffe000 : word) >>> 0;
  let e = ecc;
  for (let b = 0; b < 32; b++) {
    if ((masked >>> b) & 1) {
      e ^= base + b;
    }
  }
  return e;
}

function computeFrameEcc(words, frameBase) {
  let raw = 0;
  for (let idx = 0; idx < K7_FRAME_WORDS; idx++) {
    raw = icapEccWord(idx, words[frameBase + idx], raw);
  }
  let p12 = 0;
  for (let k = 0; k < 12; k++) {
    p12 ^= (raw >>> k) & 1;
  }
  return raw ^ (p12 << 12);
}

function isZeroFrame(words, frameBase) {
  for (let i = 0; i < K7_FRAME_WORDS; i++) {
    if (words[frameBase + i] !== 0) return false;
  }
  return true;
}

const data = fs.readFileSync(bitPath);

if (data.length === 0) {
  fail("emptyInput", "bitstream file is empty");
}

if (data.length < 13 || !data.subarray(0, 13).equals(BIT_MAGIC)) {
  fail("invalidHeaderMagic", "missing 13-byte Xilinx .bit magic preamble");
}

let pos = 13;
const tlvStrings = {};
for (const expectedKey of ["a", "b", "c", "d"]) {
  if (pos + 3 > data.length) {
    fail("truncatedTlv", `truncated TLV header before key '${expectedKey}'`);
  }
  const keyByte = data[pos];
  if (keyByte !== expectedKey.charCodeAt(0)) {
    fail("invalidTlvKey", `expected TLV key '${expectedKey}', got 0x${hex(keyByte, 2)}`);
  }
  const slen = data.readUInt16BE(pos + 1);
  const endPos = pos + 3 + slen;
  if (slen < 1 || endPos > data.length) {
    fail("truncatedTlv", `TLV key '${expectedKey}' length ${slen} exceeds file size`);
  }
  if (data[endPos - 1] !== 0) {
    fail("unterminatedTlvStr", `TLV key '${expectedKey}' string is not NUL-terminated`);
  }
  tlvStrings[expectedKey] = data.subarray(pos + 3, endPos - 1).toString("utf8");
  pos = endPos;
}

if (pos + 5 > data.length) {
  fail("truncatedTlv", "truncated TLV header before payload key 'e'");
}
if (data[pos] !== 0x65) {
  fail("invalidTlvKey", `expected payload TLV key 'e', got 0x${hex(data[pos], 2)}`);
}

const plen = data.readUInt32BE(pos + 1);
const poff = pos + 5;
if (plen === 0 || plen % 4 !== 0) {
  fail("invalidPayloadLen", `payload length ${plen} must be positive and 4-byte aligned`);
}
if (poff + plen > data.length) {
  fail("truncatedTlv", `payload length ${plen} exceeds file size`);
}
if (poff + plen < data.length) {
  fail("trailingBytes", `${data.length - (poff + plen)} trailing byte(s) after payload`);
}

const nwords = plen / 4;
const words = new Uint32Array(nwords);
for (let i = 0; i < nwords; i++) {
  words[i] = data.readUInt32BE(poff + i * 4);
}

// Strict pre-sync scan
let syncIdx = -1;
for (let i = 0; i < nwords; i++) {
  const w = words[i];
  if (w === K7_SYNC_WORD) {
    syncIdx = i;
    break;
  }
  if (
    w !== K7_DUMMY_WORD &&
    w !== K7_BUS_WIDTH_SYNC &&
    w !== K7_BUS_WIDTH_DETECT &&
    w !== K7_NOOP_WORD
  ) {
    fail("invalidPreSyncWord", `unexpected word 0x${hex(w, 8)} at payload word ${i} before sync word`);
  }
}
if (syncIdx < 0) {
  fail("missingSyncWord", "Xilinx Series-7 sync word 0xAA995566 not found");
}

const expectedIdcode = PART_IDCODES[partBase];
let crc = 0;
let crcChecks = 0;
let idcode = 0;
let idcodeSeen = false;
let wcfgSeen = false;
let frames = 0;
let rowSeps = 0;
let desynced = false;
let postNoops = 0;
let expectT2 = false;
let t1Reg = -1;
let pkts = 0;

function applyRegWrite(reg, base, wc) {
  if (reg < 0 || reg > 31 || (((1 << reg) & K7_KNOWN_REG_MASK) >>> 0) === 0) {
    fail("invalidHeaderType", `unknown Series-7 configuration register ${reg}`);
  }
  if (reg === 0) {
    // CRC
    if (wc !== 1) {
      fail("invalidWordCount", `CRC write requires 1 word, got ${wc}`);
    }
    const w = words[base];
    if (w !== crc || crc32cStep37(crc, 0, w) !== 0) {
      fail("crcMismatch", `CRC32-C mismatch: expected 0x${hex(crc, 8)}, got 0x${hex(w, 8)}`);
    }
    crc = 0;
    crcChecks += 1;
  } else if (reg === 4) {
    // CMD
    if (wc !== 1) {
      fail("invalidWordCount", `CMD write requires 1 word, got ${wc}`);
    }
    const cmd = words[base];
    if (cmd === 7) {
      // RCRC
      crc = 0;
    } else {
      crc = crc32cStep37(crc, 4, cmd);
      if (cmd === 1) {
        // WCFG
        wcfgSeen = true;
      } else if (cmd === 13) {
        // DESYNC
        desynced = true;
      }
    }
  } else if (reg === 12) {
    // IDCODE
    if (wc !== 1) {
      fail("invalidWordCount", `IDCODE write requires 1 word, got ${wc}`);
    }
    const w = words[base];
    if (((w & 0x0fffffff) >>> 0) !== ((expectedIdcode & 0x0fffffff) >>> 0)) {
      fail(
        "idcodeMismatch",
        `IDCODE mismatch for ${partBase}: expected 0x${hex(expectedIdcode, 8)}, got 0x${hex(w, 8)}`
      );
    }
    crc = crc32cStep37(crc, 12, w);
    idcode = w;
    idcodeSeen = true;
  } else if (reg === 2) {
    // FDRI
    if (!idcodeSeen) {
      fail("missingIdcode", "FDRI write before IDCODE");
    }
    if (!wcfgSeen) {
      fail("missingWcfg", "FDRI write before CMD=WCFG");
    }
    if (wc <= 0 || wc % K7_FRAME_WORDS !== 0) {
      fail("invalidFrameLen", `FDRI word count ${wc} is not a positive multiple of ${K7_FRAME_WORDS}`);
    }
    const nframes = wc / K7_FRAME_WORDS;
    if (nframes < K7_ROW_SEP_FRAMES) {
      fail("missingRowSeparator", `FDRI burst has ${nframes} frame(s), need >= ${K7_ROW_SEP_FRAMES}`);
    }
    if (checkEcc) {
      for (let fidx = 0; fidx < nframes; fidx++) {
        const fbase = base + fidx * K7_FRAME_WORDS;
        const storedEcc = words[fbase + K7_ECC_WORD_IDX] & 0x1fff;
        const calcEcc = computeFrameEcc(words, fbase);
        if (storedEcc !== calcEcc) {
          fail(
            "eccMismatch",
            `frame ${fidx} word-50 icap_ecc mismatch: stored 0x${hex(storedEcc, 4)}, expected 0x${hex(calcEcc, 4)}`
          );
        }
      }
    }
    if (
      !(
        isZeroFrame(words, base + (nframes - 2) * K7_FRAME_WORDS) &&
        isZeroFrame(words, base + (nframes - 1) * K7_FRAME_WORDS)
      )
    ) {
      fail("missingRowSeparator", "FDRI burst missing trailing 2-zero-frame pipeline flush separator");
    }
    let fidx = 0;
    while (fidx + 1 < nframes) {
      if (
        isZeroFrame(words, base + fidx * K7_FRAME_WORDS) &&
        isZeroFrame(words, base + (fidx + 1) * K7_FRAME_WORDS)
      ) {
        rowSeps += 1;
        fidx += 2;
      } else {
        fidx += 1;
      }
    }
    for (let k = 0; k < wc; k++) {
      crc = crc32cStep37(crc, 2, words[base + k]);
    }
    frames += nframes;
  } else {
    for (let k = 0; k < wc; k++) {
      crc = crc32cStep37(crc, reg, words[base + k]);
    }
  }
}

let idx = syncIdx + 1;
while (idx < nwords) {
  const hdr = words[idx];
  if (desynced) {
    if (hdr !== K7_NOOP_WORD) {
      fail("postDesyncPacket", `non-NOOP word 0x${hex(hdr, 8)} at word ${idx} after DESYNC`);
    }
    idx += 1;
    pkts += 1;
    postNoops += 1;
    continue;
  }

  const htype = (hdr >>> 29) & 0x7;
  const op = (hdr >>> 27) & 0x3;
  if (expectT2 && htype !== 2) {
    fail("orphanType2", `expected Type-2 packet after zero-count Type-1 at word ${idx}`);
  }

  if (htype === 1) {
    if (((hdr >>> 18) & 0x1ff) !== 0 || ((hdr >>> 11) & 0x3) !== 0) {
      fail("reservedBitsSet", `reserved bits set in Type-1 header 0x${hex(hdr, 8)} at word ${idx}`);
    }
    const reg = (hdr >>> 13) & 0x1f;
    const wc = hdr & 0x7ff;
    if (op === 0) {
      if (wc !== 0) {
        fail("invalidWordCount", `NOOP packet has non-zero word count ${wc}`);
      }
      idx += 1;
      pkts += 1;
      expectT2 = false;
    } else if (op === 2) {
      if (wc === 0) {
        idx += 1;
        pkts += 1;
        expectT2 = true;
        t1Reg = reg;
      } else {
        if (idx + 1 + wc > nwords) {
          fail("truncatedPacket", `Type-1 packet at word ${idx} truncated (needs ${wc} words)`);
        }
        applyRegWrite(reg, idx + 1, wc);
        idx += 1 + wc;
        pkts += 1;
        expectT2 = false;
        t1Reg = reg;
      }
    } else {
      fail("invalidOpcode", `unsupported Type-1 opcode ${op} at word ${idx}`);
    }
  } else if (htype === 2) {
    if (!expectT2) {
      fail("orphanType2", `unexpected Type-2 packet without preceding Type-1 at word ${idx}`);
    }
    if (op !== 2) {
      fail("invalidOpcode", `unsupported Type-2 opcode ${op} at word ${idx}`);
    }
    const wc = hdr & 0x07ffffff;
    if (wc <= 0) {
      fail("invalidWordCount", `Type-2 packet at word ${idx} has zero word count`);
    }
    if (idx + 1 + wc > nwords) {
      fail("truncatedPacket", `Type-2 packet at word ${idx} truncated (needs ${wc} words)`);
    }
    applyRegWrite(t1Reg, idx + 1, wc);
    idx += 1 + wc;
    pkts += 1;
    expectT2 = false;
  } else {
    fail("invalidHeaderType", `invalid packet header type ${htype} at word ${idx}`);
  }
}

if (!idcodeSeen) {
  fail("missingIdcode", "bitstream missing IDCODE register write");
}
if (crcChecks === 0) {
  fail("missingCrcCheck", "bitstream missing CRC32-C verification packet");
}
if (!desynced) {
  fail("missingDesync", "bitstream missing CMD=DESYNC tail");
}
if (expectT2) {
  fail("orphanType2", "stream ended while expecting Type-2 packet");
}

console.log(
  `[bit-validate] OK: design=${tlvStrings.a} part=${tlvStrings.b} ` +
    `date=${tlvStrings.c} time=${tlvStrings.d} ` +
    `idcode=0x${hex(idcode, 8)} words=${nwords} sync_idx=${syncIdx} ` +
    `packets=${pkts} frames=${frames} row_seps=${rowSeps} ` +
    `crc_checks=${crcChecks} post_desync_noops=${postNoops} ecc=${checkEcc ? "on" : "off"}`
);
NODE
}

if [ "$CHECK_TOOLS" -eq 1 ]; then
  if [ -n "$BIT_FILE" ]; then
    validate_bitstream_stage0 "$BIT_FILE" "$PART_BASE" "$CHECK_ECC"
  fi
  check_tools_report
  exit $?
fi

if [ "$DRY_RUN" -eq 1 ]; then
  if [ -n "$BIT_FILE" ]; then
    validate_bitstream_stage0 "$BIT_FILE" "$PART_BASE" "$CHECK_ECC"
  fi
  DB_DISPLAY="${PRJXRAY_DB:-<PRJXRAY_DB_DIR>}"
  CELLS_DISPLAY="$(find_cells_sim 2>/dev/null || printf '<yosys>/xilinx/cells_sim.v')"
  BIT_DISPLAY="${BIT_FILE:-<design.bit>}"
  TB_DISPLAY="${TB_FILE:-<testbench.v>}"
  SIM_DISPLAY="$(resolve_simulator 2>/dev/null || printf '%s' "$SIM_BACKEND")"
  [ "$SIM_DISPLAY" != "auto" ] || SIM_DISPLAY="verilator|iverilog"

  cat <<EOF
[dry-run] Planned Series-7 Bitstream Simulation Pipeline (part=${PART}, base=${PART_BASE}, sim=${SIM_DISPLAY}):
  Stage 0 (validator)   : validate TLV/sync/IDCODE/ECC/CRC32-C on ${BIT_DISPLAY}
  Stage 1 (bitread)     : bitread --part_file ${DB_DISPLAY}/${PART}/part.yaml -o <work>/design.bits -z -y ${BIT_DISPLAY}
  Stage 2 (bit2fasm)    : bit2fasm --db-root ${DB_DISPLAY} --part ${PART} --bitread bitread ${BIT_DISPLAY} > <work>/design.fasm
  Stage 3 (fasm2bels)   : xc-fasm2bels --db_root ${DB_DISPLAY} --part ${PART} --fasm_file <work>/design.fasm --verilog_file <work>/design_reconstructed.v --xdc_file <work>/design_reconstructed.xdc
  Stage 4 (${SIM_DISPLAY}): simulate ${CELLS_DISPLAY} + <work>/design_reconstructed.v + ${TB_DISPLAY}
EOF
  exit 0
fi

# Full execution mode: require --bit and --tb
[ -n "$BIT_FILE" ] || die_usage "--bit <file> is required (or use --check-tools / --dry-run)"
[ -f "$BIT_FILE" ] || die "Bitstream file not found: $BIT_FILE"
[ -n "$TB_FILE" ] || die_usage "--tb <verilog_tb> is required for full bitstream simulation"
[ -f "$TB_FILE" ] || die "Verilog testbench file not found: $TB_FILE"

# Stage 0: Silicon-exact `.bit` validation (always runs first!)
validate_bitstream_stage0 "$BIT_FILE" "$PART_BASE" "$CHECK_ECC"

# Verify all required external EDA tools before launching Stages 1..4
BITREAD_BIN="$(command -v bitread 2>/dev/null || true)"
BIT2FASM_BIN="$(command -v bit2fasm 2>/dev/null || true)"
FASM2BELS_BIN="$(find_fasm2bels 2>/dev/null || true)"
RESOLVED_SIM="$(resolve_simulator 2>/dev/null || true)"
RESOLVED_CELLS_SIM="$(find_cells_sim 2>/dev/null || true)"
RESOLVED_DB="$(find_prjxray_db 2>/dev/null || true)"

MISSING_LIST=()
[ -n "$BITREAD_BIN" ] || MISSING_LIST+=("bitread (prjxray)")
[ -n "$BIT2FASM_BIN" ] || MISSING_LIST+=("bit2fasm (prjxray)")
[ -n "$FASM2BELS_BIN" ] || MISSING_LIST+=("xc-fasm2bels (f4pga-xc-fasm2bels)")
[ -n "$RESOLVED_SIM" ] || MISSING_LIST+=("simulator (--sim ${SIM_BACKEND}: verilator or iverilog+vvp)")
[ -n "$RESOLVED_CELLS_SIM" ] || MISSING_LIST+=("yosys/techlibs/xilinx/cells_sim.v")
[ -n "$RESOLVED_DB" ] || MISSING_LIST+=("prjxray-db (kintex7)")

if [ "${#MISSING_LIST[@]}" -gt 0 ]; then
  echo "ERROR: Missing required external EDA tool(s): ${MISSING_LIST[*]}" >&2
  echo "" >&2
  print_install_instructions >&2
  exit 3
fi

PART_YAML="$(find_part_yaml "$RESOLVED_DB" || true)"
[ -n "$PART_YAML" ] || die "part.yaml not found for part '${PART}' under '${RESOLVED_DB}'"

if [ -z "$WORK_DIR" ]; then
  WORK_DIR="$(mktemp -d -t k7_bitsim.XXXXXX)"
  cleanup() {
    if [ "$KEEP_WORK" -eq 0 ] && [ -n "$WORK_DIR" ] && [ -d "$WORK_DIR" ]; then
      rm -rf "$WORK_DIR"
    fi
  }
  trap cleanup EXIT
else
  mkdir -p "$WORK_DIR"
fi

BITS_OUT="${WORK_DIR}/design.bits"
FASM_OUT="${WORK_DIR}/design.fasm"
VERILOG_OUT="${WORK_DIR}/design_reconstructed.v"
XDC_OUT="${WORK_DIR}/design_reconstructed.xdc"

echo "[stage 1/4] bitread: extracting frame bits from ${BIT_FILE}"
"$BITREAD_BIN" --part_file "$PART_YAML" -o "$BITS_OUT" -z -y "$BIT_FILE"
[ -s "$BITS_OUT" ] || die "bitread produced an empty or missing .bits file: $BITS_OUT"

echo "[stage 2/4] bit2fasm: decoding bitstream to FASM (${PART})"
"$BIT2FASM_BIN" --db-root "$RESOLVED_DB" --part "$PART" --bitread "$BITREAD_BIN" "$BIT_FILE" > "$FASM_OUT"
[ -s "$FASM_OUT" ] || die "bit2fasm produced an empty or missing .fasm file: $FASM_OUT"

echo "[stage 3/4] $(basename "$FASM2BELS_BIN"): reconstructing Series-7 structural Verilog netlist"
"$FASM2BELS_BIN" \
  --db_root "$RESOLVED_DB" \
  --part "$PART" \
  --fasm_file "$FASM_OUT" \
  --verilog_file "$VERILOG_OUT" \
  --xdc_file "$XDC_OUT"
[ -s "$VERILOG_OUT" ] || die "xc-fasm2bels produced an empty or missing Verilog netlist: $VERILOG_OUT"

echo "[stage 4/4] ${RESOLVED_SIM}: simulating reconstructed netlist with $(basename "$RESOLVED_CELLS_SIM") + ${TB_FILE}"
if [ "$RESOLVED_SIM" = "verilator" ]; then
  VERILATOR_ARGS=(
    --binary
    --timing
    -Wno-lint
    -Wno-SPECIFYIGN
    -Wno-IMPLICIT
    -Wno-GENUNNAMED
    -Wno-TIMESCALEMOD
    -Wno-UNUSED
    -Wno-UNDRIVEN
    -Wno-PINMISSING
    -Wno-DECLFILENAME
    --Mdir "${WORK_DIR}/obj_dir"
    -o sim_bin
  )
  if [ -n "$TOP_MODULE" ]; then
    VERILATOR_ARGS+=(--top-module "$TOP_MODULE")
  fi
  verilator "${VERILATOR_ARGS[@]}" "$RESOLVED_CELLS_SIM" "$VERILOG_OUT" "$TB_FILE"
  [ -x "${WORK_DIR}/obj_dir/sim_bin" ] || die "verilator did not produce executable ${WORK_DIR}/obj_dir/sim_bin"
  "${WORK_DIR}/obj_dir/sim_bin"
else
  IVERILOG_ARGS=(-g2012 -o "${WORK_DIR}/sim.vvp")
  if [ -n "$TOP_MODULE" ]; then
    IVERILOG_ARGS+=(-s "$TOP_MODULE")
  fi
  iverilog "${IVERILOG_ARGS[@]}" "$RESOLVED_CELLS_SIM" "$VERILOG_OUT" "$TB_FILE"
  [ -s "${WORK_DIR}/sim.vvp" ] || die "iverilog did not produce simulation image ${WORK_DIR}/sim.vvp"
  vvp "${WORK_DIR}/sim.vvp"
fi

echo "[k7-bitsim] PASS: end-to-end Series-7 bitstream simulation succeeded (${PART}, sim=${RESOLVED_SIM})"
