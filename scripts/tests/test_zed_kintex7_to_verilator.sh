#!/usr/bin/env bash
# test_zed_kintex7_to_verilator.sh — End-to-end pure-Zed Kintex-7 `.bit` generation through the
# external Series-7 silicon verification & simulation toolchain:
#   Pure-Zed (`kintex7_bitgen_crc32c`, `kintex7_silicon_bit_format`, `kintex7_bitstream_tlv_ecc`)
#   -> `k7_bitstream_verifier` (with UG470 BSPI reg 19)
#   -> Stage 0 Python TLV/Sync/IDCODE/ECC/CRC32-C validator
#   -> `bitread` -> `bit2fasm` -> `xc-fasm2bels` -> `verilator` & `iverilog` + `vvp`
#
# Auto-skips the external EDA simulation stage cleanly (exit 0) when external FPGA tools
# (`bitread`, `bit2fasm`, `xc-fasm2bels`, `verilator`/`iverilog`, `prjxray-db`, `cells_sim.v`)
# are not installed.
set -euo pipefail
unset BASH_ENV || true

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
HARNESS="${REPO_ROOT}/scripts/test_kintex7_bitstream_sim.sh"
BUILD_RELEASE_SCRIPT="${REPO_ROOT}/scripts/build_pure_zed_release.sh"

ZEDC="${ZEDC:-${ZED_COMPILER:-/tmp/stage2_latest}}"
if [ ! -x "$ZEDC" ]; then
  ZEDC="$(command -v zedc 2>/dev/null || true)"
fi
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-$(command -v ld.lld 2>/dev/null || command -v ld 2>/dev/null || true)}"
USE_LEGACY_C_SHIM=0

CC_BIN="${CC:-}"
if [ -z "$CC_BIN" ]; then
  for cand in gcc clang cc; do
    if command -v "$cand" >/dev/null 2>&1; then
      CC_BIN="$cand"
      break
    fi
  done
fi

OUT_BIT=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --out-bit)
      [ "$#" -ge 2 ] || { echo "ERROR: --out-bit requires a path" >&2; exit 2; }
      OUT_BIT="$2"
      shift 2
      ;;
    --compiler)
      [ "$#" -ge 2 ] || { echo "ERROR: --compiler requires a path" >&2; exit 2; }
      ZEDC="$2"
      shift 2
      ;;
    --pure-rt-archive)
      [ "$#" -ge 2 ] || { echo "ERROR: --pure-rt-archive requires a path" >&2; exit 2; }
      PURE_RT_ARCHIVE="$2"
      shift 2
      ;;
    --pure-start-obj)
      [ "$#" -ge 2 ] || { echo "ERROR: --pure-start-obj requires a path" >&2; exit 2; }
      PURE_START_OBJ="$2"
      shift 2
      ;;
    --ld)
      [ "$#" -ge 2 ] || { echo "ERROR: --ld requires a linker" >&2; exit 2; }
      LD_BIN="$2"
      shift 2
      ;;
    --legacy-c-shim)
      USE_LEGACY_C_SHIM=1
      shift
      ;;
    -h|--help)
      echo "Usage: scripts/tests/test_zed_kintex7_to_verilator.sh [--compiler <zedc>] [--out-bit <path>] [--pure-rt-archive <a.a>] [--pure-start-obj <start.o>]"
      exit 0
      ;;
    *)
      echo "ERROR: unknown option: $1" >&2
      exit 2
      ;;
  esac
done

PASS_COUNT=0
FAIL_COUNT=0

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
  local want="$2"
  local got="$3"
  if [ "$got" -eq "$want" ]; then
    pass "$name (rc=${got})"
  else
    fail "$name (expected rc=${want}, got rc=${got})"
  fi
}

assert_contains() {
  local name="$1"
  local haystack="$2"
  local needle="$3"
  if printf '%s' "$haystack" | grep -Fq -- "$needle"; then
    pass "$name"
  else
    fail "$name (missing: ${needle})"
  fi
}

[ -x "$HARNESS" ] || { echo "ERROR: missing harness: $HARNESS" >&2; exit 1; }
command -v python3 >/dev/null 2>&1 || { echo "ERROR: python3 is required" >&2; exit 1; }

if [ -z "$ZEDC" ] || [ ! -x "$ZEDC" ]; then
  echo "[SKIP] Zed compiler not found (set ZEDC=<path> or build /tmp/stage2_latest); skipping."
  exit 0
fi
if [ "$USE_LEGACY_C_SHIM" -eq 0 ]; then
  if [ -z "$LD_BIN" ]; then
    echo "[SKIP] pure static ELF linker (ld.lld/ld) not found; skipping."
    exit 0
  fi
elif [ -z "$CC_BIN" ]; then
  echo "[SKIP] C compiler (gcc/clang/cc) not found; skipping."
  exit 0
fi

TMP_ROOT="$(mktemp -d -t zed_k7_e2e.XXXXXX)"
cleanup() {
  rm -rf "$TMP_ROOT"
}
trap cleanup EXIT

echo "=== Zed Kintex-7 Pure-Zed Bitstream -> External Verilator/iverilog E2E Test ==="
echo "  compiler : ${ZEDC}"
if [ "$USE_LEGACY_C_SHIM" -eq 0 ]; then
  echo "  linker   : ${LD_BIN} (Zero-C-Shim)"
else
  echo "  cc       : ${CC_BIN} (legacy-c-shim)"
fi

# ---------------------------------------------------------------------------
# 1. Compile & run Zed emitter harness producing real xc7k70t CLBLL_L LUT6 .bit files
# ---------------------------------------------------------------------------
echo "[1/4] Building & executing pure-Zed Kintex-7 bitstream emitters (3 independent Zed emitters)"

if [ "$USE_LEGACY_C_SHIM" -eq 0 ]; then
  if [ -z "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
    SIB_RT="$(cd "$(dirname "$ZEDC")/.." 2>/dev/null && pwd)/lib/zed/rt"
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
      --stage-dir "${TMP_ROOT}/pure_rt_stage" \
      --compiler "$ZEDC"
    PURE_RT_ARCHIVE="${TMP_ROOT}/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
    PURE_START_OBJ="${TMP_ROOT}/pure_rt_stage/lib/zed/rt/zed_start.o"
  fi
  [ -s "$PURE_RT_ARCHIVE" ] || { echo "ERROR: missing pure-Zed runtime archive: $PURE_RT_ARCHIVE" >&2; exit 1; }
  [ -s "$PURE_START_OBJ" ] || { echo "ERROR: missing pure-Zed startup object: $PURE_START_OBJ" >&2; exit 1; }
else
  cat > "${TMP_ROOT}/main_shim.c" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    return (rc == 0) ? 0 : ((rc >= 1 && rc <= 123) ? (int)rc : 123);
}
EOF
  [ -f "${REPO_ROOT}/zed/selfhost/stage1_driver/rt_shim.c" ] || { echo "ERROR: --legacy-c-shim requested, but rt_shim.c not found" >&2; exit 1; }
  "$CC_BIN" -O2 -g0 -fno-strict-aliasing -c "${TMP_ROOT}/main_shim.c" -o "${TMP_ROOT}/main_shim.o"
  "$CC_BIN" -O2 -g0 -fno-strict-aliasing -c "${REPO_ROOT}/zed/selfhost/stage1_driver/rt_shim.c" -o "${TMP_ROOT}/rt_shim.o"
fi

cat > "${TMP_ROOT}/zed.manifest" <<EOF
version = "0.1.0";
compiler = "0.1.0";
dependencies = "fpga_kintex7=${REPO_ROOT}/zed/backend/fpga_kintex7; fpga=${REPO_ROOT}/zed/lib/fpga";
EOF

cat > "${TMP_ROOT}/emit_k7_real.zed" <<EOF
import fpga.kintex7_bitstream_tlv_ecc.{xc7_build_silicon_bit_file, xc7_tlv_meta_default};
import fpga_kintex7.k7_bitstream_verifier.{BitVerifyReport, K7_EXPECTED_IDCODE, k7_verify_bitstream};
import fpga_kintex7.kintex7_bitgen_crc32c.{k7_emit_bit_file, k7_lower_fasm_to_frames};
import fpga_kintex7.kintex7_bitgen_crc32c_helpers.{
    K7BitMeta,
    K7FasmFeature,
    K7Frame,
    K7Segbit,
    k7_part_name,
    k7_zero_frame,
};
import fpga_kintex7.kintex7_silicon_bit_format.{k7_emit_ug470_bit_file};
import fpga_kintex7.kintex7_silicon_bit_format_helpers.{k7_frame_stamp_ecc, k7_idcode_xc7k70t};

local hex_nib(n: int) -> Utf8String = match n {
    0 -> "0",
    1 -> "1",
    2 -> "2",
    3 -> "3",
    4 -> "4",
    5 -> "5",
    6 -> "6",
    7 -> "7",
    8 -> "8",
    9 -> "9",
    10 -> "a",
    11 -> "b",
    12 -> "c",
    13 -> "d",
    14 -> "e",
    _ -> "f",
};

local bytes_hex(bs: [int]) -> Utf8String = loop i {
    initial .out: [Utf8String] = [];
    while i < bs.len;
    b = bitAnd(bs[i], 255);
    .out' = .out.push(hex_nib(shr(b, 4)) ++ hex_nib(bitAnd(b, 15)));
}.out.concat("");

local lut6_segbits(bit_base: int) -> [K7Segbit] = loop k {
    initial .out: [K7Segbit] = [];
    while k < 64;
    grp = k div 16;
    half = (k mod 16) div 8;
    pair = (k mod 8) div 2;
    odd = k mod 2;
    minor = if half == 0 { 32 + odd } else { 35 - odd };
    bidx = bit_base + 15 - grp * 4 - pair;
    .out' = .out.push(K7Segbit(minor_off: minor, bit_index: bidx, inverted: false));
}.out;

local append_arr(a: [int], b: [int]) -> [int] = loop i {
    initial .out = a;
    while i < b.len;
    .out' = .out.push(b[i]);
}.out;

local zero_frame_words() -> [int] = loop i {
    initial .out: [int] = [];
    while i < 101;
    .out' = .out.push(0);
}.out;

local write_hex_ok(path: Utf8String, bs: [int]) -> bool = match writeFile(path, bytes_hex(bs)) {
    #notFound -> false,
    #permissionDenied -> false,
    #ioError -> false,
    #timeout -> false,
    _ -> true,
};

local verify_ok(bs: [int], want_frames: int) -> bool = match k7_verify_bitstream(bs) {
    (rep is BitVerifyReport) -> rep.idcode == K7_EXPECTED_IDCODE
        && rep.frame_count == want_frames
        && rep.crc_checks == 2
        && rep.desynced,
    _ -> false,
};

main() -> int {
    // CLBLL_L_X2Y100 base FAR = 0x00000100 (256), minors 32..35 -> FAR 0x00000120..0x00000123 (288..291).
    // ALUT.INIT = 64'hA53C0F695A1E8421, BLUT.INIT = 64'h123456789ABCDEF0.
    feats = [
        K7FasmFeature(
            tile: "CLBLL_L_X2Y100",
            feature: "SLICEL_X0.ALUT.INIT",
            base_far: 256,
            bit_width: 64,
            val_lo: 1511949345,
            val_hi: 2772176745,
            segbits: lut6_segbits(0),
        ),
        K7FasmFeature(
            tile: "CLBLL_L_X2Y100",
            feature: "SLICEL_X0.BLUT.INIT",
            base_far: 256,
            bit_width: 64,
            val_lo: 2596069104,
            val_hi: 305419896,
            segbits: lut6_segbits(16),
        ),
    ];
    match k7_lower_fasm_to_frames(feats) {
        (fs is [K7Frame]) -> {
            // Emitter A: kintex7_bitgen_crc32c (4 data frames + 2 zero sep frames = 6 frames at FAR 0x120)
            meta_a = K7BitMeta(
                design: "zed_bitgen_lut6",
                part: k7_part_name(#xc7k70t),
                date: "2026/12/26",
                time: "12:00:00",
            );
            ok_a = match k7_emit_bit_file(#xc7k70t, meta_a, fs.push(k7_zero_frame(292))) {
                (bs is [int]) -> verify_ok(bs, 6)
                    && write_hex_ok("${TMP_ROOT}/zed_bitgen_lut6.hex", bs),
                _ -> false,
            };

            // Emitter B: kintex7_silicon_bit_format (FAR=0, 108 frames + 2 zero sep = 110 frames, Type-2 FDRI)
            w0 = fs[0].words else #outOfBounds -> [];
            w1 = fs[1].words else #outOfBounds -> [];
            w2 = fs[2].words else #outOfBounds -> [];
            w3 = fs[3].words else #outOfBounds -> [];
            s0 = match k7_frame_stamp_ecc(w0) { (w is [int]) -> w, _ -> [] };
            s1 = match k7_frame_stamp_ecc(w1) { (w is [int]) -> w, _ -> [] };
            s2 = match k7_frame_stamp_ecc(w2) { (w is [int]) -> w, _ -> [] };
            s3 = match k7_frame_stamp_ecc(w3) { (w is [int]) -> w, _ -> [] };
            zfr = zero_frame_words();
            fdri_b = loop fi {
                initial .out: [int] = [];
                while fi < 110;
                fr = if fi == 104 { s0 } else if fi == 105 { s1 } else if fi == 106 { s2 } else if fi
                    == 107 { s3 } else { zfr };
                .out' = append_arr(.out, fr);
            }.out;
            ok_b = match k7_emit_ug470_bit_file(
                [122, 101, 100, 95, 115, 105, 108, 95, 108, 117, 116, 54],
                [55, 107, 55, 48, 116, 102, 98, 103, 54, 55, 54],
                [50, 48, 50, 54, 47, 49, 50, 47, 50, 54],
                [49, 50, 58, 48, 48, 58, 48, 48],
                k7_idcode_xc7k70t(),
                fdri_b,
            ) {
                (bs is [int]) -> verify_ok(bs, 110)
                    && write_hex_ok("${TMP_ROOT}/zed_silicon_lut6.hex", bs),
                _ -> false,
            };

            // Emitter C: zed/lib/fpga/kintex7_bitstream_tlv_ecc (UG470 + BSPI reg 19 + ECC + 2 sep frames)
            grp4 = append_arr(
                append_arr(w0, w1),
                append_arr(w2, w3),
            );
            meta_c = xc7_tlv_meta_default("zed_tlv_ecc_lut6", "7k70tfbg676");
            ok_c = match xc7_build_silicon_bit_file(#xc7k70t, meta_c, 288, [grp4], true, true) {
                (bs is [int]) -> verify_ok(bs, 6)
                    && write_hex_ok("${TMP_ROOT}/zed_tlv_ecc_lut6.hex", bs),
                _ -> false,
            };

            if !ok_a { 11 } else if !ok_b { 12 } else if !ok_c { 13 } else { 0 }
        },
        _ -> 10,
    }
}
EOF

"$ZEDC" emit-obj "${TMP_ROOT}/emit_k7_real.zed" "${TMP_ROOT}/emit_k7_real.o"
if [ "$USE_LEGACY_C_SHIM" -eq 0 ]; then
  "$LD_BIN" -static -nostdlib --build-id=none -e _start \
    "$PURE_START_OBJ" "${TMP_ROOT}/emit_k7_real.o" \
    --start-group "$PURE_RT_ARCHIVE" --end-group \
    -o "${TMP_ROOT}/emit_k7_real"
  chmod 0755 "${TMP_ROOT}/emit_k7_real"
else
  "$CC_BIN" -O2 -no-pie -fno-strict-aliasing \
    "${TMP_ROOT}/main_shim.o" "${TMP_ROOT}/rt_shim.o" "${TMP_ROOT}/emit_k7_real.o" \
    -lm -lpthread -o "${TMP_ROOT}/emit_k7_real"
fi

set +e
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "${TMP_ROOT}/emit_k7_real"
rc_emit=$?
set -e
assert_rc "pure-Zed 3-emitter + k7_bitstream_verifier run (strict live=0)" 0 "$rc_emit"

python3 - "$TMP_ROOT" "$OUT_BIT" <<'PY'
import os, shutil, sys
root, out_bit = sys.argv[1], sys.argv[2]
for name in ("zed_bitgen_lut6", "zed_silicon_lut6", "zed_tlv_ecc_lut6"):
    raw = bytes.fromhex(open(os.path.join(root, name + ".hex")).read().strip())
    dst = os.path.join(root, name + ".bit")
    open(dst, "wb").write(raw)
    print(f"  [ZED-EMIT] {name}.bit: {len(raw)} bytes")
if out_bit:
    shutil.copyfile(os.path.join(root, "zed_tlv_ecc_lut6.bit"), out_bit)
    print(f"  [ZED-EMIT] copied zed_tlv_ecc_lut6.bit -> {out_bit}")
PY

# ---------------------------------------------------------------------------
# 2. Stage 0 pure-Python TLV/Sync/IDCODE/ECC/CRC32-C validation (always runs)
# ---------------------------------------------------------------------------
echo "[2/4] Stage 0 silicon validation (--dry-run) + corrupted-.bit negative control"
for name in zed_bitgen_lut6 zed_silicon_lut6 zed_tlv_ecc_lut6; do
  bitf="${TMP_ROOT}/${name}.bit"
  set +e
  out_s0="$(bash "$HARNESS" --dry-run --bit "$bitf" --part xc7k70t 2>&1)"
  rc_s0=$?
  set -e
  assert_rc "Stage 0 silicon check on ${name}.bit" 0 "$rc_s0"
  assert_contains "Stage 0 reports [bit-validate] OK on ${name}.bit" "$out_s0" "[bit-validate] OK:"
done

# Negative control: flip 1 bit in zed_tlv_ecc_lut6.bit FDRI payload -> MUST fail closed
python3 - "${TMP_ROOT}/zed_tlv_ecc_lut6.bit" "${TMP_ROOT}/corrupt.bit" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[260] ^= 0x01
open(sys.argv[2], "wb").write(b)
PY
set +e
out_neg="$(bash "$HARNESS" --dry-run --bit "${TMP_ROOT}/corrupt.bit" --part xc7k70t 2>&1)"
rc_neg=$?
set -e
if [ "$rc_neg" -ne 0 ]; then
  pass "corrupted Zed .bit fails Stage 0 closed (rc=${rc_neg})"
else
  fail "corrupted Zed .bit unexpectedly passed Stage 0"
fi
assert_contains "corrupted Zed .bit reports FAIL" "$out_neg" "[bit-validate] FAIL"

# ---------------------------------------------------------------------------
# 3. Check external FPGA EDA toolchain availability (auto-skip cleanly if absent)
# ---------------------------------------------------------------------------
echo "[3/4] Checking external Series-7 EDA toolchain availability"
set +e
tool_chk="$(bash "$HARNESS" --check-tools --part xc7k70t 2>&1)"
rc_tools=$?
set -e
if [ "$rc_tools" -ne 0 ]; then
  echo "[SKIP] External Series-7 EDA tools absent (check-tools rc=${rc_tools}); skipping Stages 1..4."
  echo "=== Summary: ${PASS_COUNT} passed, ${FAIL_COUNT} failed (external EDA skipped cleanly) ==="
  [ "$FAIL_COUNT" -eq 0 ]
  exit $?
fi
pass "external Series-7 EDA toolchain ready"

# ---------------------------------------------------------------------------
# 4. Full 5-stage bitread -> bit2fasm -> xc-fasm2bels -> verilator & iverilog E2E
# ---------------------------------------------------------------------------
echo "[4/4] Full 5-stage bitread -> bit2fasm -> xc-fasm2bels -> verilator & iverilog simulation"

TB_FILE="${TMP_ROOT}/tb_zed_lut6.v"
cat > "$TB_FILE" <<'VERILOG'
module tb;
  top dut();
  initial begin
    #1;
    $display("ALUT INIT=%h AO6=%b AO5=%b A=%b",
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_ALUT.INIT,
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_AO6,
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_AO5,
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_A);
    $display("BLUT INIT=%h BO6=%b BO5=%b B=%b",
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_BLUT.INIT,
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_BO6,
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_BO5,
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_B);
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_ALUT.INIT !== 64'ha53c0f695a1e8421) $fatal(1, "ALUT INIT mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_BLUT.INIT !== 64'h123456789abcdef0) $fatal(1, "BLUT INIT mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_CLUT.INIT !== 64'h0000000000000000) $fatal(1, "CLUT crosstalk");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_DLUT.INIT !== 64'h0000000000000000) $fatal(1, "DLUT crosstalk");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_AO6 !== 1'b1) $fatal(1, "AO6 mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_AO5 !== 1'b0) $fatal(1, "AO5 mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_A   !== 1'b1) $fatal(1, "A mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_BO6 !== 1'b0) $fatal(1, "BO6 mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_BO5 !== 1'b1) $fatal(1, "BO5 mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_B   !== 1'b0) $fatal(1, "B mismatch");
    $display("ALL_ZED_LUT6_CHECKS_PASSED");
    $finish;
  end
endmodule
VERILOG

SIMS=()
if command -v verilator >/dev/null 2>&1; then
  SIMS+=(verilator)
fi
if command -v iverilog >/dev/null 2>&1 && command -v vvp >/dev/null 2>&1; then
  SIMS+=(iverilog)
fi

for name in zed_bitgen_lut6 zed_silicon_lut6 zed_tlv_ecc_lut6; do
  bitf="${TMP_ROOT}/${name}.bit"
  for sim in "${SIMS[@]}"; do
    set +e
    out_sim="$(bash "$HARNESS" --bit "$bitf" --part xc7k70t --tb "$TB_FILE" --sim "$sim" --top tb 2>&1)"
    rc_sim=$?
    set -e
    assert_rc "5-stage ${name}.bit -> ${sim}" 0 "$rc_sim"
    assert_contains "${name}.bit ${sim} verifies exact ALUT 64-bit INIT & outputs" "$out_sim" "ALUT INIT=a53c0f695a1e8421 AO6=1 AO5=0 A=1"
    assert_contains "${name}.bit ${sim} verifies exact BLUT 64-bit INIT & outputs" "$out_sim" "BLUT INIT=123456789abcdef0 BO6=0 BO5=1 B=0"
    assert_contains "${name}.bit ${sim} passes all checks" "$out_sim" "ALL_ZED_LUT6_CHECKS_PASSED"
  done
done

# Optional bit-for-bit Word-50 ECC & frame parity check against prjxray fasm2frames + xc7frames2bit
if command -v fasm2frames >/dev/null 2>&1 && command -v xc7frames2bit >/dev/null 2>&1; then
  DB_DIR=""
  for cand in "${PRJXRAY_DB_DIR:-}" "$HOME/opt/fpga/prjxray-db/kintex7" /opt/prjxray-db/kintex7; do
    if [ -n "$cand" ] && [ -f "${cand}/xc7k70tfbg676-1/part.yaml" ]; then
      DB_DIR="$cand"
      break
    fi
  done
  if [ -n "$DB_DIR" ]; then
    cat > "${TMP_ROOT}/ref.fasm" <<'FASM'
CLBLL_L_X2Y100.SLICEL_X0.ALUT.INIT[63:0] = 64'hA53C0F695A1E8421
CLBLL_L_X2Y100.SLICEL_X0.BLUT.INIT[63:0] = 64'h123456789ABCDEF0
FASM
    fasm2frames --db-root "$DB_DIR" --part xc7k70tfbg676-1 "${TMP_ROOT}/ref.fasm" > "${TMP_ROOT}/ref.frames"
    xc7frames2bit --part_file "${DB_DIR}/xc7k70tfbg676-1/part.yaml" --part_name xc7k70tfbg676-1 \
      --frm_file "${TMP_ROOT}/ref.frames" --output_file "${TMP_ROOT}/ref.bit" >/dev/null
    bitread -C --part_file "${DB_DIR}/xc7k70tfbg676-1/part.yaml" \
      -o "${TMP_ROOT}/ref_C.bits" -z -y "${TMP_ROOT}/ref.bit" >/dev/null
    for name in zed_bitgen_lut6 zed_silicon_lut6 zed_tlv_ecc_lut6; do
      bitread -C --part_file "${DB_DIR}/xc7k70tfbg676-1/part.yaml" \
        -o "${TMP_ROOT}/${name}_C.bits" -z -y "${TMP_ROOT}/${name}.bit" >/dev/null
      if diff -q "${TMP_ROOT}/ref_C.bits" "${TMP_ROOT}/${name}_C.bits" >/dev/null; then
        pass "${name}.bit matches xc7frames2bit bit-for-bit (including Word-50 ECC)"
      else
        fail "${name}.bit differs from xc7frames2bit under bitread -C"
      fi
    done
  fi
fi

echo ""
echo "=== Zed Kintex-7 -> Verilator/iverilog Summary: ${PASS_COUNT} passed, ${FAIL_COUNT} failed ==="
if [ "$FAIL_COUNT" -ne 0 ]; then
  exit 1
fi
exit 0
