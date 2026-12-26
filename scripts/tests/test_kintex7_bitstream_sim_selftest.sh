#!/usr/bin/env bash
# test_kintex7_bitstream_sim_selftest.sh — Self-test suite for scripts/test_kintex7_bitstream_sim.sh.
#
# Verifies:
#   1. `bash -n` syntax check on harness and self-test scripts.
#   2. `--help` and invalid-option fail-closed exit codes.
#   3. `--check-tools` missing-tool reporting (with prjxray/f4pga-xc-fasm2bels/verilator/iverilog
#      install instructions) and mock-PATH all-present pass.
#   4. Synthetic silicon-exact Kintex-7 `.bit` generation + positive `--dry-run` TLV/sync/ECC/CRC32-C
#      validation + 7 corrupted-`.bit` negative controls (magic, TLV key, sync word, IDCODE, CRC32-C,
#      word-50 Hamming ECC, missing DESYNC).
#   5. Mock-PATH end-to-end `bitread -> bit2fasm -> xc-fasm2bels -> iverilog/vvp` and `verilator`
#      pipeline passes (verifying exact stage order) plus 7 fail-closed stage/tool error checks.
set -euo pipefail
unset BASH_ENV || true

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
HARNESS="${REPO_ROOT}/scripts/test_kintex7_bitstream_sim.sh"
SELFTEST="${SCRIPT_DIR}/test_kintex7_bitstream_sim_selftest.sh"

PASS_COUNT=0
FAIL_COUNT=0

TMP_ROOT="$(mktemp -d -t k7_bitsim_selftest.XXXXXX)"
cleanup() {
  rm -rf "$TMP_ROOT"
}
trap cleanup EXIT

pass() {
  PASS_COUNT=$((PASS_COUNT + 1))
  echo "  [PASS] $1"
}

fail() {
  FAIL_COUNT=$((FAIL_COUNT + 1))
  echo "  [FAIL] $1" >&2
}

assert_rc() {
  local name="$1"
  local expected_rc="$2"
  local actual_rc="$3"
  if [ "$actual_rc" -eq "$expected_rc" ]; then
    pass "$name (rc=${actual_rc})"
  else
    fail "$name (expected rc=${expected_rc}, got rc=${actual_rc})"
  fi
}

assert_nonzero() {
  local name="$1"
  local actual_rc="$2"
  if [ "$actual_rc" -ne 0 ]; then
    pass "$name (rc=${actual_rc})"
  else
    fail "$name (expected non-zero rc, got 0)"
  fi
}

assert_contains() {
  local name="$1"
  local haystack="$2"
  local needle="$3"
  if printf '%s' "$haystack" | grep -Fq -- "$needle"; then
    pass "$name"
  else
    fail "$name (missing expected substring: ${needle})"
  fi
}

echo "=== Kintex-7 Bitstream Simulator Harness Self-Test ==="

# ---------------------------------------------------------------------------
# 1. Syntax checks (`bash -n`)
# ---------------------------------------------------------------------------
echo "[1/6] Syntax verification (bash -n)"
set +e
bash -n "$HARNESS"
rc_h=$?
bash -n "$SELFTEST"
rc_s=$?
set -e
assert_rc "bash -n test_kintex7_bitstream_sim.sh" 0 "$rc_h"
assert_rc "bash -n test_kintex7_bitstream_sim_selftest.sh" 0 "$rc_s"

# ---------------------------------------------------------------------------
# 2. --help and CLI argument validation
# ---------------------------------------------------------------------------
echo "[2/6] CLI --help and argument validation"
set +e
out_help="$("$HARNESS" --help 2>&1)"
rc_help=$?
out_bad_sim="$("$HARNESS" --sim bogus --dry-run 2>&1)"
rc_bad_sim=$?
out_bad_part="$("$HARNESS" --part xc7a35t --dry-run 2>&1)"
rc_bad_part=$?
set -e
assert_rc "--help exits 0" 0 "$rc_help"
assert_contains "--help mentions --bit" "$out_help" "--bit <file>"
assert_rc "invalid --sim fails closed (rc=2)" 2 "$rc_bad_sim"
assert_rc "unsupported --part fails closed (rc=2)" 2 "$rc_bad_part"

# ---------------------------------------------------------------------------
# 3. Generate silicon-exact synthetic Kintex-7 .bit + corrupted negative controls
# ---------------------------------------------------------------------------
echo "[3/6] Synthetic .bit generation & TLV/sync/ECC/CRC32-C positive/negative controls"
FIX_DIR="${TMP_ROOT}/fixtures"
mkdir -p "$FIX_DIR"

python3 - "$FIX_DIR" <<'PY'
import os
import struct
import sys

out_dir = sys.argv[1]

K7_SYNC_WORD        = 0xAA995566
K7_CRC32C_POLY      = 0x82F63B78
K7_FRAME_WORDS      = 101
K7_ECC_WORD_IDX     = 50
K7_NOOP_WORD        = 0x20000000
K7_DUMMY_WORD       = 0xFFFFFFFF
K7_BUS_WIDTH_SYNC   = 0x000000BB
K7_BUS_WIDTH_DETECT = 0x11220044

IDCODE_XC7K70T  = 0x03647093
IDCODE_XC7K325T = 0x03651093

def t1_write(reg: int, wc: int) -> int:
    return (1 << 29) | (2 << 27) | ((reg & 0x1F) << 13) | (wc & 0x7FF)

def t2_write(wc: int) -> int:
    return (2 << 29) | (2 << 27) | (wc & 0x07FFFFFF)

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

def compute_frame_ecc(frame) -> int:
    raw = 0
    for idx in range(K7_FRAME_WORDS):
        raw = icap_ecc_word(idx, frame[idx], raw)
    p12 = 0
    for k in range(12):
        p12 ^= (raw >> k) & 1
    return raw ^ (p12 << 12)

def encode_tlv(key: bytes, text: str) -> bytes:
    raw = text.encode("ascii") + b"\x00"
    return key + struct.pack(">H", len(raw)) + raw

def build_bitstream(
    idcode: int = IDCODE_XC7K70T,
    corrupt_crc: bool = False,
    corrupt_ecc: bool = False,
    omit_desync: bool = False,
    corrupt_sync: bool = False,
    part_str: str = "7k70tfbg676",
) -> bytes:
    # Build 1 non-zero data frame + 2 zero-frame row separators = 3 frames (303 words)
    data_frame = [0] * K7_FRAME_WORDS
    data_frame[0] = 0x12345678
    data_frame[17] = 0xA5A50F0F
    data_frame[99] = 0xCAFEBABE
    ecc = compute_frame_ecc(data_frame)
    if corrupt_ecc:
        ecc ^= 0x0001
    data_frame[K7_ECC_WORD_IDX] = ecc & 0x1FFF

    fdri_words = data_frame + ([0] * K7_FRAME_WORDS) + ([0] * K7_FRAME_WORDS)

    words = []
    # Preamble: 8 dummy words + bus-width detect + 2 dummies + sync + NOOP
    words.extend([K7_DUMMY_WORD] * 8)
    words.append(K7_BUS_WIDTH_SYNC)
    words.append(K7_BUS_WIDTH_DETECT)
    words.extend([K7_DUMMY_WORD] * 2)
    words.append(0xAA995567 if corrupt_sync else K7_SYNC_WORD)
    words.append(K7_NOOP_WORD)

    crc = 0

    def emit_reg(reg: int, val: int) -> None:
        nonlocal crc
        words.append(t1_write(reg, 1))
        words.append(val)
        if reg == 4 and val == 7:
            crc = 0
        else:
            crc = crc32c_step_37(crc, reg, val)

    # RCRC -> IDCODE -> WCFG -> FAR(0)
    emit_reg(4, 7)       # CMD=RCRC
    emit_reg(12, idcode) # IDCODE
    emit_reg(4, 1)       # CMD=WCFG
    emit_reg(1, 0)       # FAR=0

    # Type-1 (wc=0) + Type-2 FDRI write
    words.append(t1_write(2, 0))
    words.append(t2_write(len(fdri_words)))
    for w in fdri_words:
        words.append(w)
        crc = crc32c_step_37(crc, 2, w)

    # CRC write
    crc_val = (crc ^ 0x00000001) if corrupt_crc else crc
    words.append(t1_write(0, 1))
    words.append(crc_val)
    crc = 0

    # Startup sequence: GRESTORE -> START -> DESYNC -> trailing NOOPs
    emit_reg(4, 10)  # CMD=GRESTORE
    emit_reg(4, 5)   # CMD=START
    if not omit_desync:
        emit_reg(4, 13)  # CMD=DESYNC
    words.extend([K7_NOOP_WORD] * 4)

    payload = struct.pack(f">{len(words)}I", *words)
    magic = bytes([0x00, 0x09, 0x0F, 0xF0, 0x0F, 0xF0, 0x0F, 0xF0, 0x0F, 0xF0, 0x00, 0x00, 0x01])
    header = (
        magic
        + encode_tlv(b"a", "zed_k7_selftest")
        + encode_tlv(b"b", part_str)
        + encode_tlv(b"c", "2026/12/26")
        + encode_tlv(b"d", "12:00:00")
        + b"e"
        + struct.pack(">I", len(payload))
    )
    return header + payload

valid_bit = build_bitstream()
with open(os.path.join(out_dir, "valid_xc7k70t.bit"), "wb") as f:
    f.write(valid_bit)

# Negative control 1: corrupted magic header
bad_magic = bytearray(valid_bit)
bad_magic[0] = 0xFF
with open(os.path.join(out_dir, "bad_magic.bit"), "wb") as f:
    f.write(bad_magic)

# Negative control 2: corrupted TLV key ('a' -> 'z')
bad_tlv = bytearray(valid_bit)
bad_tlv[13] = ord("z")
with open(os.path.join(out_dir, "bad_tlv_key.bit"), "wb") as f:
    f.write(bad_tlv)

# Negative control 3: corrupted sync word
with open(os.path.join(out_dir, "bad_sync.bit"), "wb") as f:
    f.write(build_bitstream(corrupt_sync=True))

# Negative control 4: wrong part IDCODE (xc7k325t validated as xc7k70t)
with open(os.path.join(out_dir, "wrong_idcode_325t.bit"), "wb") as f:
    f.write(build_bitstream(idcode=IDCODE_XC7K325T, part_str="7k325tffg900"))

# Negative control 5: corrupted CRC32-C word
with open(os.path.join(out_dir, "bad_crc.bit"), "wb") as f:
    f.write(build_bitstream(corrupt_crc=True))

# Negative control 6: corrupted word-50 Hamming ECC (with valid recomputed CRC32-C)
with open(os.path.join(out_dir, "bad_ecc.bit"), "wb") as f:
    f.write(build_bitstream(corrupt_ecc=True))

# Negative control 7: missing DESYNC tail
with open(os.path.join(out_dir, "missing_desync.bit"), "wb") as f:
    f.write(build_bitstream(omit_desync=True))
PY

VALID_BIT="${FIX_DIR}/valid_xc7k70t.bit"
TB_FILE="${FIX_DIR}/tb_smoke.v"
cat > "$TB_FILE" <<'VERILOG'
module tb;
  initial begin
    $display("SIM_PASS");
    $finish;
  end
endmodule
VERILOG

# Positive control: --dry-run on valid .bit
set +e
out_dry="$("$HARNESS" --dry-run --bit "$VALID_BIT" --part xc7k70t --tb "$TB_FILE" 2>&1)"
rc_dry=$?
set -e
assert_rc "positive synthetic .bit --dry-run passes" 0 "$rc_dry"
assert_contains "positive .bit reports [bit-validate] OK" "$out_dry" "[bit-validate] OK:"
assert_contains "positive .bit reports idcode 0x03647093" "$out_dry" "idcode=0x03647093"
assert_contains "--dry-run prints planned pipeline" "$out_dry" "[dry-run] Planned Series-7 Bitstream Simulation Pipeline"

# Negative controls: corrupted .bit files must all fail closed
for case_spec in \
  "bad_magic.bit:invalidHeaderMagic" \
  "bad_tlv_key.bit:invalidTlvKey" \
  "bad_sync.bit:invalidPreSyncWord" \
  "wrong_idcode_325t.bit:idcodeMismatch" \
  "bad_crc.bit:crcMismatch" \
  "bad_ecc.bit:eccMismatch" \
  "missing_desync.bit:missingDesync"; do
  fname="${case_spec%%:*}"
  expected_err="${case_spec##*:}"
  set +e
  out_neg="$("$HARNESS" --dry-run --bit "${FIX_DIR}/${fname}" --part xc7k70t 2>&1)"
  rc_neg=$?
  set -e
  assert_nonzero "negative control ${fname} fails closed" "$rc_neg"
  assert_contains "negative control ${fname} reports ${expected_err}" "$out_neg" "$expected_err"
done

# ---------------------------------------------------------------------------
# 4. --check-tools when EDA tools are absent (stripped PATH)
# ---------------------------------------------------------------------------
echo "[4/6] --check-tools missing-tool reporting & install instructions"
MIN_BIN="${TMP_ROOT}/min_bin"
mkdir -p "$MIN_BIN"
for tool in bash sh tr grep cat printf rm mktemp mkdir chmod dirname basename python3; do
  tpath="$(command -v "$tool" 2>/dev/null || true)"
  if [ -n "$tpath" ]; then
    ln -sf "$tpath" "${MIN_BIN}/${tool}"
  fi
done

set +e
out_missing="$(PATH="$MIN_BIN" PRJXRAY_DB_DIR="" YOSYS_XILINX_CELLS_SIM="" "$HARNESS" --check-tools --part xc7k70t 2>&1)"
rc_missing=$?
set -e
assert_rc "--check-tools with missing tools exits 3" 3 "$rc_missing"
assert_contains "install instructions mention prjxray" "$out_missing" "prjxray"
assert_contains "install instructions mention f4pga-xc-fasm2bels" "$out_missing" "f4pga-xc-fasm2bels"
assert_contains "install instructions mention verilator" "$out_missing" "verilator"
assert_contains "install instructions mention iverilog" "$out_missing" "iverilog"

# ---------------------------------------------------------------------------
# 5. Mock-PATH end-to-end pipeline pass (iverilog/vvp & verilator)
# ---------------------------------------------------------------------------
echo "[5/6] Mock-PATH end-to-end pipeline (bitread -> bit2fasm -> xc-fasm2bels -> iverilog/vvp & verilator)"
MOCK_BIN="${TMP_ROOT}/mock_bin"
MOCK_DB="${TMP_ROOT}/mock_prjxray_db/kintex7"
MOCK_CELLS="${TMP_ROOT}/cells_sim.v"
TRACE_LOG="${TMP_ROOT}/pipeline_trace.log"

mkdir -p "$MOCK_BIN" "${MOCK_DB}/xc7k70t"
cat > "${MOCK_DB}/xc7k70t/part.yaml" <<'YAML'
idcode: 0x03647093
YAML
cat > "$MOCK_CELLS" <<'VERILOG'
module LUT6 #(parameter [63:0] INIT = 64'h0) (output O, input I0, I1, I2, I3, I4, I5);
  assign O = INIT[{I5, I4, I3, I2, I1, I0}];
endmodule
VERILOG

cat > "${MOCK_BIN}/bitread" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
echo "bitread" >> "${MOCK_TRACE_LOG:?}"
if [ "${MOCK_FAIL_STAGE:-}" = "bitread" ]; then
  echo "mock bitread error" >&2
  exit 11
fi
out=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    -o) out="$2"; shift 2 ;;
    *) shift ;;
  esac
done
[ -n "$out" ] || exit 12
if [ "${MOCK_EMPTY_STAGE:-}" = "bitread" ]; then
  : > "$out"
else
  echo "bit_00000000_000_00" > "$out"
fi
MOCK

cat > "${MOCK_BIN}/bit2fasm" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
echo "bit2fasm" >> "${MOCK_TRACE_LOG:?}"
if [ "${MOCK_FAIL_STAGE:-}" = "bit2fasm" ]; then
  echo "mock bit2fasm error" >&2
  exit 21
fi
if [ "${MOCK_EMPTY_STAGE:-}" != "bit2fasm" ]; then
  echo "CLBLL_L_X2Y1.SLICEL_X0.ALUT.INIT[63:0] = 64'h8000000000000000"
fi
MOCK

cat > "${MOCK_BIN}/xc-fasm2bels" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
echo "xc-fasm2bels" >> "${MOCK_TRACE_LOG:?}"
if [ "${MOCK_FAIL_STAGE:-}" = "fasm2bels" ]; then
  echo "mock xc-fasm2bels error" >&2
  exit 31
fi
vout=""
xout=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --verilog_file) vout="$2"; shift 2 ;;
    --xdc_file) xout="$2"; shift 2 ;;
    *) shift ;;
  esac
done
[ -n "$vout" ] || exit 32
if [ "${MOCK_EMPTY_STAGE:-}" = "fasm2bels" ]; then
  : > "$vout"
else
  cat > "$vout" <<'V'
module top(input wire a, output wire y);
  assign y = a;
endmodule
V
fi
[ -z "$xout" ] || echo "# mock xdc" > "$xout"
MOCK

cat > "${MOCK_BIN}/iverilog" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
echo "iverilog" >> "${MOCK_TRACE_LOG:?}"
if [ "${MOCK_FAIL_STAGE:-}" = "iverilog" ]; then
  echo "mock iverilog syntax error" >&2
  exit 41
fi
out=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    -o) out="$2"; shift 2 ;;
    *) shift ;;
  esac
done
[ -n "$out" ] || exit 42
echo "#! /usr/bin/vvp" > "$out"
MOCK

cat > "${MOCK_BIN}/vvp" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
echo "vvp" >> "${MOCK_TRACE_LOG:?}"
if [ "${MOCK_FAIL_STAGE:-}" = "vvp" ]; then
  echo "mock vvp assertion failure" >&2
  exit 51
fi
echo "SIM_PASS"
MOCK

cat > "${MOCK_BIN}/verilator" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
echo "verilator" >> "${MOCK_TRACE_LOG:?}"
if [ "${MOCK_FAIL_STAGE:-}" = "verilator" ]; then
  echo "mock verilator error" >&2
  exit 61
fi
mdir=""
obin=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --Mdir) mdir="$2"; shift 2 ;;
    -o) obin="$2"; shift 2 ;;
    *) shift ;;
  esac
done
mkdir -p "$mdir"
cat > "${mdir}/${obin}" <<'BIN'
#!/usr/bin/env bash
echo "verilator_sim" >> "${MOCK_TRACE_LOG:?}"
echo "SIM_PASS"
BIN
chmod +x "${mdir}/${obin}"
MOCK

chmod +x "${MOCK_BIN}/bitread" "${MOCK_BIN}/bit2fasm" "${MOCK_BIN}/xc-fasm2bels" \
         "${MOCK_BIN}/iverilog" "${MOCK_BIN}/vvp" "${MOCK_BIN}/verilator"

# Mock --check-tools should pass (rc=0)
set +e
out_chk_ok="$(PATH="${MOCK_BIN}:${MIN_BIN}" "$HARNESS" --check-tools --part xc7k70t --prjxray-db "$MOCK_DB" --cells-sim "$MOCK_CELLS" 2>&1)"
rc_chk_ok=$?
set -e
assert_rc "mock-PATH --check-tools exits 0" 0 "$rc_chk_ok"
assert_contains "mock-PATH --check-tools reports STATUS: OK" "$out_chk_ok" "STATUS: OK"

# End-to-end iverilog/vvp pass
: > "$TRACE_LOG"
set +e
out_e2e_iv="$(PATH="${MOCK_BIN}:${MIN_BIN}" MOCK_TRACE_LOG="$TRACE_LOG" "$HARNESS" \
  --bit "$VALID_BIT" --part xc7k70t --tb "$TB_FILE" \
  --prjxray-db "$MOCK_DB" --cells-sim "$MOCK_CELLS" --sim iverilog 2>&1)"
rc_e2e_iv=$?
set -e
assert_rc "mock-PATH e2e iverilog/vvp pipeline passes" 0 "$rc_e2e_iv"
assert_contains "e2e iverilog/vvp prints PASS" "$out_e2e_iv" "[k7-bitsim] PASS:"
trace_iv="$(tr '\n' ',' < "$TRACE_LOG")"
if [ "$trace_iv" = "bitread,bit2fasm,xc-fasm2bels,iverilog,vvp," ]; then
  pass "e2e iverilog/vvp exact stage order (${trace_iv})"
else
  fail "e2e iverilog/vvp stage order mismatch: got '${trace_iv}'"
fi

# End-to-end verilator pass
: > "$TRACE_LOG"
set +e
out_e2e_vl="$(PATH="${MOCK_BIN}:${MIN_BIN}" MOCK_TRACE_LOG="$TRACE_LOG" "$HARNESS" \
  --bit "$VALID_BIT" --part xc7k70t --tb "$TB_FILE" \
  --prjxray-db "$MOCK_DB" --cells-sim "$MOCK_CELLS" --sim verilator 2>&1)"
rc_e2e_vl=$?
set -e
assert_rc "mock-PATH e2e verilator pipeline passes" 0 "$rc_e2e_vl"
trace_vl="$(tr '\n' ',' < "$TRACE_LOG")"
if [ "$trace_vl" = "bitread,bit2fasm,xc-fasm2bels,verilator,verilator_sim," ]; then
  pass "e2e verilator exact stage order (${trace_vl})"
else
  fail "e2e verilator stage order mismatch: got '${trace_vl}'"
fi

# ---------------------------------------------------------------------------
# 6. Fail-closed checks at every pipeline stage & missing tool
# ---------------------------------------------------------------------------
echo "[6/6] Fail-closed pipeline stage & missing-tool checks"

# 6a. bitread fails -> bit2fasm must not run
: > "$TRACE_LOG"
set +e
PATH="${MOCK_BIN}:${MIN_BIN}" MOCK_TRACE_LOG="$TRACE_LOG" MOCK_FAIL_STAGE=bitread "$HARNESS" \
  --bit "$VALID_BIT" --part xc7k70t --tb "$TB_FILE" \
  --prjxray-db "$MOCK_DB" --cells-sim "$MOCK_CELLS" --sim iverilog >/dev/null 2>&1
rc_f1=$?
set -e
assert_nonzero "fail-closed when bitread fails" "$rc_f1"
if [ "$(tr '\n' ',' < "$TRACE_LOG")" = "bitread," ]; then
  pass "bitread failure halts before bit2fasm"
else
  fail "bitread failure did not halt cleanly: $(tr '\n' ',' < "$TRACE_LOG")"
fi

# 6b. bit2fasm produces empty .fasm -> xc-fasm2bels must not run
: > "$TRACE_LOG"
set +e
PATH="${MOCK_BIN}:${MIN_BIN}" MOCK_TRACE_LOG="$TRACE_LOG" MOCK_EMPTY_STAGE=bit2fasm "$HARNESS" \
  --bit "$VALID_BIT" --part xc7k70t --tb "$TB_FILE" \
  --prjxray-db "$MOCK_DB" --cells-sim "$MOCK_CELLS" --sim iverilog >/dev/null 2>&1
rc_f2=$?
set -e
assert_nonzero "fail-closed when bit2fasm emits empty .fasm" "$rc_f2"
if [ "$(tr '\n' ',' < "$TRACE_LOG")" = "bitread,bit2fasm," ]; then
  pass "empty .fasm halts before xc-fasm2bels"
else
  fail "empty .fasm did not halt cleanly: $(tr '\n' ',' < "$TRACE_LOG")"
fi

# 6c. xc-fasm2bels produces empty .v -> iverilog must not run
: > "$TRACE_LOG"
set +e
PATH="${MOCK_BIN}:${MIN_BIN}" MOCK_TRACE_LOG="$TRACE_LOG" MOCK_EMPTY_STAGE=fasm2bels "$HARNESS" \
  --bit "$VALID_BIT" --part xc7k70t --tb "$TB_FILE" \
  --prjxray-db "$MOCK_DB" --cells-sim "$MOCK_CELLS" --sim iverilog >/dev/null 2>&1
rc_f3=$?
set -e
assert_nonzero "fail-closed when xc-fasm2bels emits empty .v" "$rc_f3"
if [ "$(tr '\n' ',' < "$TRACE_LOG")" = "bitread,bit2fasm,xc-fasm2bels," ]; then
  pass "empty .v halts before iverilog"
else
  fail "empty .v did not halt cleanly: $(tr '\n' ',' < "$TRACE_LOG")"
fi

# 6d. iverilog fails -> vvp must not run
: > "$TRACE_LOG"
set +e
PATH="${MOCK_BIN}:${MIN_BIN}" MOCK_TRACE_LOG="$TRACE_LOG" MOCK_FAIL_STAGE=iverilog "$HARNESS" \
  --bit "$VALID_BIT" --part xc7k70t --tb "$TB_FILE" \
  --prjxray-db "$MOCK_DB" --cells-sim "$MOCK_CELLS" --sim iverilog >/dev/null 2>&1
rc_f4=$?
set -e
assert_nonzero "fail-closed when iverilog compile fails" "$rc_f4"
if [ "$(tr '\n' ',' < "$TRACE_LOG")" = "bitread,bit2fasm,xc-fasm2bels,iverilog," ]; then
  pass "iverilog failure halts before vvp"
else
  fail "iverilog failure did not halt cleanly: $(tr '\n' ',' < "$TRACE_LOG")"
fi

# 6e. vvp fails -> pipeline exits non-zero
: > "$TRACE_LOG"
set +e
PATH="${MOCK_BIN}:${MIN_BIN}" MOCK_TRACE_LOG="$TRACE_LOG" MOCK_FAIL_STAGE=vvp "$HARNESS" \
  --bit "$VALID_BIT" --part xc7k70t --tb "$TB_FILE" \
  --prjxray-db "$MOCK_DB" --cells-sim "$MOCK_CELLS" --sim iverilog >/dev/null 2>&1
rc_f5=$?
set -e
assert_nonzero "fail-closed when vvp simulation fails" "$rc_f5"

# 6f. Missing external tools in full run -> exits 3 with install instructions
set +e
out_f6="$(PATH="$MIN_BIN" PRJXRAY_DB_DIR="" YOSYS_XILINX_CELLS_SIM="" "$HARNESS" \
  --bit "$VALID_BIT" --part xc7k70t --tb "$TB_FILE" 2>&1)"
rc_f6=$?
set -e
assert_rc "full run with missing external tools exits 3" 3 "$rc_f6"
assert_contains "full run missing-tools output includes install instructions" "$out_f6" "f4pga-xc-fasm2bels"

echo ""
echo "=== Self-Test Summary: ${PASS_COUNT} passed, ${FAIL_COUNT} failed ==="
if [ "$FAIL_COUNT" -ne 0 ]; then
  exit 1
fi
exit 0
