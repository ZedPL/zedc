#!/usr/bin/env bash
# test_kintex7_bitstream_sim.sh — External Series-7 / Kintex-7 bitstream simulation harness
# (the FPGA equivalent of QEMU for ARM64/RISC-V).
#
# Pipeline:
#   Stage 0: Pure-Python silicon-exact `.bit` validation (13-byte magic, `a..e` TLV header,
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
  .bit -> [Python TLV/Sync/ECC/CRC32-C] -> bitread -> bit2fasm -> xc-fasm2bels -> verilator|iverilog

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
     python3 -m pip install --upgrade pip
     python3 -m pip install "git+https://github.com/f4pga/f4pga-xc-fasm2bels.git"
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
  local p_python p_bitread p_bit2fasm p_f2b p_verilator p_iverilog p_vvp p_cells p_db
  p_python="$(command -v python3 2>/dev/null || true)"
  p_bitread="$(command -v bitread 2>/dev/null || true)"
  p_bit2fasm="$(command -v bit2fasm 2>/dev/null || true)"
  p_f2b="$(find_fasm2bels 2>/dev/null || true)"
  p_verilator="$(command -v verilator 2>/dev/null || true)"
  p_iverilog="$(command -v iverilog 2>/dev/null || true)"
  p_vvp="$(command -v vvp 2>/dev/null || true)"
  p_cells="$(find_cells_sim 2>/dev/null || true)"
  p_db="$(find_prjxray_db 2>/dev/null || true)"

  echo "=== Kintex-7 External Bitstream Simulator Tool Check (--sim ${SIM_BACKEND}, --part ${PART}) ==="
  printf '  %-20s : %s\n' "python3" "${p_python:-MISSING}"
  printf '  %-20s : %s\n' "bitread (prjxray)" "${p_bitread:-MISSING}"
  printf '  %-20s : %s\n' "bit2fasm (prjxray)" "${p_bit2fasm:-MISSING}"
  printf '  %-20s : %s\n' "xc-fasm2bels" "${p_f2b:-MISSING}"
  printf '  %-20s : %s\n' "verilator" "${p_verilator:-MISSING}"
  printf '  %-20s : %s\n' "iverilog" "${p_iverilog:-MISSING}"
  printf '  %-20s : %s\n' "vvp" "${p_vvp:-MISSING}"
  printf '  %-20s : %s\n' "xilinx cells_sim.v" "${p_cells:-MISSING}"
  printf '  %-20s : %s\n' "prjxray-db (kintex7)" "${p_db:-MISSING}"

  [ -n "$p_python" ] || missing=1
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

validate_bitstream_python() {
  local bit_path="$1"
  local part_base="$2"
  local check_ecc="$3"

  command -v python3 >/dev/null 2>&1 || die "python3 is required for Stage 0 .bit validation"
  [ -f "$bit_path" ] || die "Bitstream file not found: $bit_path"

  python3 - "$bit_path" "$part_base" "$check_ecc" <<'PY'
import struct
import sys

bit_path = sys.argv[1]
part_base = sys.argv[2]
check_ecc = int(sys.argv[3]) != 0

PART_IDCODES = {
    "xc7k70t":  0x03647093,
    "xc7k160t": 0x0364C093,
    "xc7k325t": 0x03651093,
    "xc7k410t": 0x03656093,
    "xc7k480t": 0x0365B093,
}

K7_SYNC_WORD        = 0xAA995566
K7_CRC32C_POLY      = 0x82F63B78
K7_FRAME_WORDS      = 101
K7_ECC_WORD_IDX     = 50
K7_ROW_SEP_FRAMES   = 2
K7_NOOP_WORD        = 0x20000000
K7_DUMMY_WORD       = 0xFFFFFFFF
K7_BUS_WIDTH_SYNC   = 0x000000BB
K7_BUS_WIDTH_DETECT = 0x11220044
K7_KNOWN_REG_MASK   = 0x815B7FFF

BIT_MAGIC = bytes([
    0x00, 0x09,
    0x0F, 0xF0, 0x0F, 0xF0, 0x0F, 0xF0, 0x0F, 0xF0,
    0x00, 0x00, 0x01,
])

def fail(code: str, detail: str) -> None:
    sys.stderr.write(f"[bit-validate] FAIL ({code}): {detail}\n")
    sys.exit(1)

def crc32c_step_37(crc: int, reg_addr: int, data_word: int) -> int:
    val37 = (data_word & 0xFFFFFFFF) | ((reg_addr & 0x1F) << 32)
    c = crc & 0xFFFFFFFF
    for k in range(37):
        bit_in = (val37 >> k) & 1
        shifted = c >> 1
        if (c ^ bit_in) & 1:
            c = shifted ^ K7_CRC32C_POLY
        else:
            c = shifted
    return c

def icap_ecc_word(idx: int, word: int, ecc: int) -> int:
    if idx > 37:
        base = idx * 32 + 4960
    elif idx > 6:
        base = idx * 32 + 4928
    else:
        base = idx * 32 + 4896
    masked = (word & 0xFFFFE000) if idx == K7_ECC_WORD_IDX else (word & 0xFFFFFFFF)
    e = ecc
    for b in range(32):
        if (masked >> b) & 1:
            e ^= (base + b)
    return e

def compute_frame_ecc(words, frame_base: int) -> int:
    raw = 0
    for idx in range(K7_FRAME_WORDS):
        raw = icap_ecc_word(idx, words[frame_base + idx], raw)
    p12 = 0
    for k in range(12):
        p12 ^= (raw >> k) & 1
    return raw ^ (p12 << 12)

def is_zero_frame(words, frame_base: int) -> bool:
    for i in range(K7_FRAME_WORDS):
        if words[frame_base + i] != 0:
            return False
    return True

with open(bit_path, "rb") as f:
    data = f.read()

if not data:
    fail("emptyInput", "bitstream file is empty")

if len(data) < 13 or data[:13] != BIT_MAGIC:
    fail("invalidHeaderMagic", "missing 13-byte Xilinx .bit magic preamble")

pos = 13
tlv_strings = {}
for expected_key in (b"a", b"b", b"c", b"d"):
    if pos + 3 > len(data):
        fail("truncatedTlv", f"truncated TLV header before key '{expected_key.decode()}'")
    key = data[pos:pos + 1]
    if key != expected_key:
        fail("invalidTlvKey", f"expected TLV key '{expected_key.decode()}', got 0x{key[0]:02x}")
    slen = struct.unpack(">H", data[pos + 1:pos + 3])[0]
    end_pos = pos + 3 + slen
    if slen < 1 or end_pos > len(data):
        fail("truncatedTlv", f"TLV key '{expected_key.decode()}' length {slen} exceeds file size")
    if data[end_pos - 1] != 0:
        fail("unterminatedTlvStr", f"TLV key '{expected_key.decode()}' string is not NUL-terminated")
    tlv_strings[expected_key.decode()] = data[pos + 3:end_pos - 1].decode("utf-8", errors="replace")
    pos = end_pos

if pos + 5 > len(data):
    fail("truncatedTlv", "truncated TLV header before payload key 'e'")
if data[pos:pos + 1] != b"e":
    fail("invalidTlvKey", f"expected payload TLV key 'e', got 0x{data[pos]:02x}")

plen = struct.unpack(">I", data[pos + 1:pos + 5])[0]
poff = pos + 5
if plen == 0 or (plen % 4) != 0:
    fail("invalidPayloadLen", f"payload length {plen} must be positive and 4-byte aligned")
if poff + plen > len(data):
    fail("truncatedTlv", f"payload length {plen} exceeds file size")
if poff + plen < len(data):
    fail("trailingBytes", f"{len(data) - (poff + plen)} trailing byte(s) after payload")

nwords = plen // 4
words = struct.unpack(f">{nwords}I", data[poff:poff + plen])

# Strict pre-sync scan
sync_idx = -1
for i, w in enumerate(words):
    if w == K7_SYNC_WORD:
        sync_idx = i
        break
    if w not in (K7_DUMMY_WORD, K7_BUS_WIDTH_SYNC, K7_BUS_WIDTH_DETECT, K7_NOOP_WORD):
        fail("invalidPreSyncWord", f"unexpected word 0x{w:08x} at payload word {i} before sync word")
if sync_idx < 0:
    fail("missingSyncWord", "Xilinx Series-7 sync word 0xAA995566 not found")

expected_idcode = PART_IDCODES[part_base]
crc = 0
crc_checks = 0
idcode = 0
idcode_seen = False
wcfg_seen = False
frames = 0
row_seps = 0
desynced = False
post_noops = 0
expect_t2 = False
t1_reg = -1
pkts = 0

def apply_reg_write(reg: int, base: int, wc: int) -> None:
    global crc, crc_checks, idcode, idcode_seen, wcfg_seen, frames, row_seps, desynced
    if reg < 0 or reg > 31 or ((1 << reg) & K7_KNOWN_REG_MASK) == 0:
        fail("invalidHeaderType", f"unknown Series-7 configuration register {reg}")
    if reg == 0:  # CRC
        if wc != 1:
            fail("invalidWordCount", f"CRC write requires 1 word, got {wc}")
        w = words[base]
        if w != crc or crc32c_step_37(crc, 0, w) != 0:
            fail("crcMismatch", f"CRC32-C mismatch: expected 0x{crc:08x}, got 0x{w:08x}")
        crc = 0
        crc_checks += 1
    elif reg == 4:  # CMD
        if wc != 1:
            fail("invalidWordCount", f"CMD write requires 1 word, got {wc}")
        cmd = words[base]
        if cmd == 7:  # RCRC
            crc = 0
        else:
            crc = crc32c_step_37(crc, 4, cmd)
            if cmd == 1:  # WCFG
                wcfg_seen = True
            elif cmd == 13:  # DESYNC
                desynced = True
    elif reg == 12:  # IDCODE
        if wc != 1:
            fail("invalidWordCount", f"IDCODE write requires 1 word, got {wc}")
        w = words[base]
        if (w & 0x0FFFFFFF) != (expected_idcode & 0x0FFFFFFF):
            fail(
                "idcodeMismatch",
                f"IDCODE mismatch for {part_base}: expected 0x{expected_idcode:08x}, got 0x{w:08x}",
            )
        crc = crc32c_step_37(crc, 12, w)
        idcode = w
        idcode_seen = True
    elif reg == 2:  # FDRI
        if not idcode_seen:
            fail("missingIdcode", "FDRI write before IDCODE")
        if not wcfg_seen:
            fail("missingWcfg", "FDRI write before CMD=WCFG")
        if wc <= 0 or (wc % K7_FRAME_WORDS) != 0:
            fail("invalidFrameLen", f"FDRI word count {wc} is not a positive multiple of {K7_FRAME_WORDS}")
        nframes = wc // K7_FRAME_WORDS
        if nframes < K7_ROW_SEP_FRAMES:
            fail("missingRowSeparator", f"FDRI burst has {nframes} frame(s), need >= {K7_ROW_SEP_FRAMES}")
        if check_ecc:
            for fidx in range(nframes):
                fbase = base + fidx * K7_FRAME_WORDS
                stored_ecc = words[fbase + K7_ECC_WORD_IDX] & 0x1FFF
                calc_ecc = compute_frame_ecc(words, fbase)
                if stored_ecc != calc_ecc:
                    fail(
                        "eccMismatch",
                        f"frame {fidx} word-50 icap_ecc mismatch: stored 0x{stored_ecc:04x}, expected 0x{calc_ecc:04x}",
                    )
        if not (
            is_zero_frame(words, base + (nframes - 2) * K7_FRAME_WORDS)
            and is_zero_frame(words, base + (nframes - 1) * K7_FRAME_WORDS)
        ):
            fail("missingRowSeparator", "FDRI burst missing trailing 2-zero-frame pipeline flush separator")
        fidx = 0
        while fidx + 1 < nframes:
            if is_zero_frame(words, base + fidx * K7_FRAME_WORDS) and is_zero_frame(
                words, base + (fidx + 1) * K7_FRAME_WORDS
            ):
                row_seps += 1
                fidx += 2
            else:
                fidx += 1
        for k in range(wc):
            crc = crc32c_step_37(crc, 2, words[base + k])
        frames += nframes
    else:
        for k in range(wc):
            crc = crc32c_step_37(crc, reg, words[base + k])

idx = sync_idx + 1
while idx < nwords:
    hdr = words[idx]
    if desynced:
        if hdr != K7_NOOP_WORD:
            fail("postDesyncPacket", f"non-NOOP word 0x{hdr:08x} at word {idx} after DESYNC")
        idx += 1
        pkts += 1
        post_noops += 1
        continue

    htype = (hdr >> 29) & 0x7
    op = (hdr >> 27) & 0x3
    if expect_t2 and htype != 2:
        fail("orphanType2", f"expected Type-2 packet after zero-count Type-1 at word {idx}")

    if htype == 1:
        if ((hdr >> 18) & 0x1FF) != 0 or ((hdr >> 11) & 0x3) != 0:
            fail("reservedBitsSet", f"reserved bits set in Type-1 header 0x{hdr:08x} at word {idx}")
        reg = (hdr >> 13) & 0x1F
        wc = hdr & 0x7FF
        if op == 0:
            if wc != 0:
                fail("invalidWordCount", f"NOOP packet has non-zero word count {wc}")
            idx += 1
            pkts += 1
            expect_t2 = False
        elif op == 2:
            if wc == 0:
                idx += 1
                pkts += 1
                expect_t2 = True
                t1_reg = reg
            else:
                if idx + 1 + wc > nwords:
                    fail("truncatedPacket", f"Type-1 packet at word {idx} truncated (needs {wc} words)")
                apply_reg_write(reg, idx + 1, wc)
                idx += 1 + wc
                pkts += 1
                expect_t2 = False
                t1_reg = reg
        else:
            fail("invalidOpcode", f"unsupported Type-1 opcode {op} at word {idx}")
    elif htype == 2:
        if not expect_t2:
            fail("orphanType2", f"unexpected Type-2 packet without preceding Type-1 at word {idx}")
        if op != 2:
            fail("invalidOpcode", f"unsupported Type-2 opcode {op} at word {idx}")
        wc = hdr & 0x07FFFFFF
        if wc <= 0:
            fail("invalidWordCount", f"Type-2 packet at word {idx} has zero word count")
        if idx + 1 + wc > nwords:
            fail("truncatedPacket", f"Type-2 packet at word {idx} truncated (needs {wc} words)")
        apply_reg_write(t1_reg, idx + 1, wc)
        idx += 1 + wc
        pkts += 1
        expect_t2 = False
    else:
        fail("invalidHeaderType", f"invalid packet header type {htype} at word {idx}")

if not idcode_seen:
    fail("missingIdcode", "bitstream missing IDCODE register write")
if crc_checks == 0:
    fail("missingCrcCheck", "bitstream missing CRC32-C verification packet")
if not desynced:
    fail("missingDesync", "bitstream missing CMD=DESYNC tail")
if expect_t2:
    fail("orphanType2", "stream ended while expecting Type-2 packet")

print(
    f"[bit-validate] OK: design={tlv_strings['a']} part={tlv_strings['b']} "
    f"date={tlv_strings['c']} time={tlv_strings['d']} "
    f"idcode=0x{idcode:08x} words={nwords} sync_idx={sync_idx} "
    f"packets={pkts} frames={frames} row_seps={row_seps} "
    f"crc_checks={crc_checks} post_desync_noops={post_noops} ecc={'on' if check_ecc else 'off'}"
)
PY
}

if [ "$CHECK_TOOLS" -eq 1 ]; then
  if [ -n "$BIT_FILE" ]; then
    validate_bitstream_python "$BIT_FILE" "$PART_BASE" "$CHECK_ECC"
  fi
  check_tools_report
  exit $?
fi

if [ "$DRY_RUN" -eq 1 ]; then
  if [ -n "$BIT_FILE" ]; then
    validate_bitstream_python "$BIT_FILE" "$PART_BASE" "$CHECK_ECC"
  fi
  DB_DISPLAY="${PRJXRAY_DB:-<PRJXRAY_DB_DIR>}"
  CELLS_DISPLAY="$(find_cells_sim 2>/dev/null || printf '<yosys>/xilinx/cells_sim.v')"
  BIT_DISPLAY="${BIT_FILE:-<design.bit>}"
  TB_DISPLAY="${TB_FILE:-<testbench.v>}"
  SIM_DISPLAY="$(resolve_simulator 2>/dev/null || printf '%s' "$SIM_BACKEND")"
  [ "$SIM_DISPLAY" != "auto" ] || SIM_DISPLAY="verilator|iverilog"

  cat <<EOF
[dry-run] Planned Series-7 Bitstream Simulation Pipeline (part=${PART}, base=${PART_BASE}, sim=${SIM_DISPLAY}):
  Stage 0 (Python)      : validate TLV/sync/IDCODE/ECC/CRC32-C on ${BIT_DISPLAY}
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

# Stage 0: Pure-Python silicon-exact `.bit` validation (always runs first!)
validate_bitstream_python "$BIT_FILE" "$PART_BASE" "$CHECK_ECC"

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
