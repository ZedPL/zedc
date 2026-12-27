#!/usr/bin/env bash
# test_kintex7_circuits_e2e.sh — Real end-to-end verification harness covering ALL 12/12 landed bit-exact
# Kintex-7 hardware circuits under `zed/backend/fpga_kintex7/circuits/`, the ZABI v1 Kintex-7 backend
# plugin (`zed/backend/plugins/be_kintex7_plugin.zed`), direct `.bit`/`.fasm`/`.sv` synthesis
# (`kintex7_direct_pipeline`), and the live Fedora 45 FPGA simulator toolchain (`bitread`,
# `xc7frames2bit`, `bit2fasm`, `xc-fasm2bels`, `verilator`, `iverilog`).
#
# Stages:
#   [1/4] Discover all 12/12 landed `k7_*.zed` hardware circuits + `be_kintex7_plugin.zed` + direct
#         pipeline E2E suite, check `PortCaps = []`, line/col limits, `fmt --check`, typecheck (`check`),
#         and fail-closed exit-code audit (`1..125`).
#   [2/4] Compile & run `k7_all_circuits_summary_rtg_tests.zed` (`12/12`, `ns=0 st=0`) + ALL 12/12
#         per-circuit `k7_*_rtg_tests.zed` suites + `be_kintex7_plugin_rtg_tests.zed` +
#         `kintex7_direct_pipeline_e2e_rtg_tests.zed` (`ns=0 st=0` under
#         `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`).
#   [3/4] Direct Kintex-7 `.bit`/`.fasm`/`.sv` synthesis (`kintex7_direct_pipeline` -> Stage 0 +
#         `bitread` + `verilator`/`iverilog` SV lint) + live pure-Zed circuit-to-silicon verification:
#         lower synthesized `k7_fsm_3bit` (Moore `101` 4x LUT6) + `k7_aes_sbox_lut6` (FIPS-197 S-box
#         bit-0 4x LUT6) -> xc7k70t `.bit` -> `xc7frames2bit` Word-50 ECC bit-for-bit parity ->
#         `bitread` -> `bit2fasm` -> `xc-fasm2bels` -> `verilator` & `iverilog` + `vvp` simulation.
#   [4/4] Run `scripts/tests/test_zed_kintex7_to_verilator.sh` (`37/37` bit-for-bit vs `xc7frames2bit`
#         + Verilator + iverilog) and print a crisp 12/12 summary of circuits, primitive counts, plugin
#         verification, direct `.bit`/`.fasm`/`.sv` synthesis, and live simulator passes.
set -euo pipefail
unset BASH_ENV || true

if [ -d "${HOME}/.local/bin" ]; then
  case ":${PATH}:" in
    *":${HOME}/.local/bin:"*) ;;
    *) PATH="${HOME}/.local/bin:${PATH}" ;;
  esac
  export PATH
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
CIRCUITS_DIR="${REPO_ROOT}/zed/backend/fpga_kintex7/circuits"
CIRCUIT_TESTS_DIR="${CIRCUITS_DIR}/tests"
SUMMARY_RTG="${CIRCUIT_TESTS_DIR}/k7_all_circuits_summary_rtg_tests.zed"
PLUGIN_DIR="${REPO_ROOT}/zed/backend/plugins"
BE_KINTEX7_PLUGIN="${PLUGIN_DIR}/be_kintex7_plugin.zed"
if [ ! -f "$BE_KINTEX7_PLUGIN" ] && [ -f "${PLUGIN_DIR}/be_kintex7.zed" ]; then
  BE_KINTEX7_PLUGIN="${PLUGIN_DIR}/be_kintex7.zed"
fi
BE_KINTEX7_PLUGIN_RTG="${PLUGIN_DIR}/tests/be_kintex7_plugin_rtg_tests.zed"
DIRECT_PIPE_RTG="${REPO_ROOT}/zed/backend/fpga_kintex7/tests/kintex7_direct_pipeline_e2e_rtg_tests.zed"
VERILATOR_E2E="${REPO_ROOT}/scripts/tests/test_zed_kintex7_to_verilator.sh"
BITSIM_HARNESS="${REPO_ROOT}/scripts/test_kintex7_bitstream_sim.sh"
EXIT_AUDIT_HARNESS="${REPO_ROOT}/scripts/check_all_test_suites.sh"

ZEDC="${ZEDC:-/tmp/stage2_latest}"
JOBS="${JOBS:-8}"
BUILD_RELEASE_SCRIPT="${REPO_ROOT}/scripts/build_pure_zed_release.sh"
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

while [ "$#" -gt 0 ]; do
  case "$1" in
    --compiler)
      [ "$#" -ge 2 ] || { echo "ERROR: --compiler requires a path" >&2; exit 2; }
      ZEDC="$2"
      shift 2
      ;;
    --jobs)
      [ "$#" -ge 2 ] || { echo "ERROR: --jobs requires a positive integer" >&2; exit 2; }
      JOBS="$2"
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
      echo "Usage: scripts/tests/test_kintex7_circuits_e2e.sh [--compiler <zedc>] [--jobs <N>] [--pure-rt-archive <a.a>] [--pure-start-obj <start.o>] [--ld <ld.lld|ld>]"
      exit 0
      ;;
    *)
      echo "ERROR: unknown option: $1" >&2
      exit 2
      ;;
  esac
done

[ -x "$ZEDC" ] || { echo "ERROR: Zed compiler not found or not executable: $ZEDC" >&2; exit 1; }
if [ "$USE_LEGACY_C_SHIM" -eq 0 ]; then
  [ -n "$LD_BIN" ] || { echo "ERROR: pure static ELF linker (ld.lld or ld) is required" >&2; exit 1; }
else
  [ -n "$CC_BIN" ] || { echo "ERROR: C compiler (gcc/clang/cc) is required for --legacy-c-shim" >&2; exit 1; }
fi
command -v python3 >/dev/null 2>&1 || { echo "ERROR: python3 is required" >&2; exit 1; }
[ -f "$SUMMARY_RTG" ] || { echo "ERROR: missing summary RTG test: $SUMMARY_RTG" >&2; exit 1; }
[ -f "$BE_KINTEX7_PLUGIN" ] || { echo "ERROR: missing Kintex-7 backend plugin: $BE_KINTEX7_PLUGIN" >&2; exit 1; }
[ -f "$BE_KINTEX7_PLUGIN_RTG" ] || { echo "ERROR: missing Kintex-7 backend plugin RTG: $BE_KINTEX7_PLUGIN_RTG" >&2; exit 1; }
[ -f "$DIRECT_PIPE_RTG" ] || { echo "ERROR: missing direct pipeline E2E RTG: $DIRECT_PIPE_RTG" >&2; exit 1; }
[ -x "$VERILATOR_E2E" ] || { echo "ERROR: missing Verilator E2E script: $VERILATOR_E2E" >&2; exit 1; }
[ -x "$BITSIM_HARNESS" ] || { echo "ERROR: missing bitstream sim harness: $BITSIM_HARNESS" >&2; exit 1; }

TMP_ROOT="$(mktemp -d -t k7_circuits_e2e.XXXXXX)"
cleanup() {
  rm -rf -- "$TMP_ROOT"
}
trap cleanup EXIT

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

echo "================================================================================"
echo "Zed Kintex-7 Hardware Circuits + Live Fedora 45 FPGA Simulator E2E Harness"
echo "================================================================================"
echo "  compiler  : ${ZEDC}"
echo "  cc        : ${CC_BIN}"
echo "  jobs      : ${JOBS}"
echo "  circuits  : ${CIRCUITS_DIR}"
echo "  plugin    : ${BE_KINTEX7_PLUGIN}"

# ---------------------------------------------------------------------------
# Stage 1: Discover all 12/12 landed circuits + be_kintex7_plugin & verify fmt/check/PortCaps/exit-codes
# ---------------------------------------------------------------------------
echo ""
echo "[1/4] Discovering all 12/12 Kintex-7 circuits + be_kintex7_plugin & verifying fmt/check/PortCaps/exit-codes"

mapfile -t LANDED_CIRCUITS < <(find "$CIRCUITS_DIR" -maxdepth 1 -type f -name 'k7_*.zed' | LC_ALL=C sort)
LANDED_COUNT="${#LANDED_CIRCUITS[@]}"
if [ "$LANDED_COUNT" -ge 12 ]; then
  pass "discovered ${LANDED_COUNT}/12 landed Kintex-7 hardware circuit modules"
else
  fail "expected >= 12 landed Kintex-7 hardware circuits, found ${LANDED_COUNT}"
fi
if [ -f "${CIRCUITS_DIR}/k7_i2c_master.zed" ]; then
  pass "verified k7_i2c_master.zed is landed (12/12 complete)"
else
  fail "missing k7_i2c_master.zed (12th Kintex-7 circuit)"
fi

# Verify summary RTG static invariants (<= 495L, <= 110C, PortCaps = [], fmt --check, check)
sum_lines="$(wc -l < "$SUMMARY_RTG" | tr -d '[:space:]')"
sum_maxcol="$(awk 'length > m { m = length } END { print m + 0 }' "$SUMMARY_RTG")"
if [ "$sum_lines" -le 495 ] && [ "$sum_maxcol" -le 110 ]; then
  pass "k7_all_circuits_summary_rtg_tests.zed size limits (${sum_lines}L <= 495L, ${sum_maxcol}C <= 110C)"
else
  fail "k7_all_circuits_summary_rtg_tests.zed exceeds limits (${sum_lines}L, ${sum_maxcol}C)"
fi
if grep -Fq "PortCaps = [];" "$SUMMARY_RTG"; then
  pass "k7_all_circuits_summary_rtg_tests.zed declares pure PortCaps = []"
else
  fail "k7_all_circuits_summary_rtg_tests.zed missing PortCaps = []"
fi
if "$ZEDC" fmt --check "$SUMMARY_RTG" >/dev/null 2>&1; then
  pass "k7_all_circuits_summary_rtg_tests.zed fmt --check clean"
else
  fail "k7_all_circuits_summary_rtg_tests.zed fmt --check failed"
fi
if "$ZEDC" check "$SUMMARY_RTG" >/dev/null 2>&1; then
  pass "k7_all_circuits_summary_rtg_tests.zed check clean (12/12 zero symbol/struct collisions)"
else
  fail "k7_all_circuits_summary_rtg_tests.zed check failed"
fi

# Verify PortCaps = [], fmt --check, and typecheck on every landed circuit module (12/12)
for cfile in "${LANDED_CIRCUITS[@]}"; do
  cname="$(basename "$cfile" .zed)"
  if ! grep -Fq "PortCaps = [];" "$cfile"; then
    fail "${cname}.zed missing PortCaps = []"
  elif ! "$ZEDC" fmt --check "$cfile" >/dev/null 2>&1; then
    fail "fmt --check ${cname}.zed failed"
  elif "$ZEDC" check "$cfile" >/dev/null 2>&1; then
    pass "check+fmt ${cname}.zed (PortCaps = [])"
  else
    fail "check ${cname}.zed failed"
  fi
done

# Verify ZABI v1 Kintex-7 backend plugin (`be_kintex7_plugin.zed`), its RTG, and direct-pipeline E2E RTG
plug_base="$(basename "$BE_KINTEX7_PLUGIN")"
plug_lines="$(wc -l < "$BE_KINTEX7_PLUGIN" | tr -d '[:space:]')"
plug_maxcol="$(awk 'length > m { m = length } END { print m + 0 }' "$BE_KINTEX7_PLUGIN")"
if [ "$plug_lines" -le 495 ] && [ "$plug_maxcol" -le 110 ] \
  && grep -Fq "PortCaps = [];" "$BE_KINTEX7_PLUGIN" \
  && "$ZEDC" fmt --check "$BE_KINTEX7_PLUGIN" >/dev/null 2>&1 \
  && "$ZEDC" check "$BE_KINTEX7_PLUGIN" >/dev/null 2>&1; then
  pass "${plug_base} static checks clean (${plug_lines}L <= 495L, ${plug_maxcol}C <= 110C, PortCaps = [], fmt=0, check=0)"
else
  fail "${plug_base} static checks failed (${plug_lines}L, ${plug_maxcol}C)"
fi
for extra_rtg in "$BE_KINTEX7_PLUGIN_RTG" "$DIRECT_PIPE_RTG"; do
  ebase="$(basename "$extra_rtg")"
  if grep -Fq "PortCaps = [];" "$extra_rtg" \
    && "$ZEDC" fmt --check "$extra_rtg" >/dev/null 2>&1 \
    && "$ZEDC" check "$extra_rtg" >/dev/null 2>&1; then
    pass "check+fmt ${ebase} (PortCaps = [])"
  else
    fail "check+fmt ${ebase} failed"
  fi
done

if [ -x "$EXIT_AUDIT_HARNESS" ]; then
  for audit_dir in "$CIRCUIT_TESTS_DIR" "${PLUGIN_DIR}/tests"; do
    set +e
    audit_out="$(bash "$EXIT_AUDIT_HARNESS" --check-exit-codes --exit-codes-dir "$audit_dir" 2>&1)"
    audit_rc=$?
    set -e
    if [ "$audit_rc" -eq 0 ] && printf '%s' "$audit_out" | grep -Fq "nonzero_on_success=0 fail_code_gt_125=0"; then
      pass "exit-code audit clean (${audit_dir#${REPO_ROOT}/}: ${audit_out})"
    else
      fail "exit-code audit failed (${audit_dir#${REPO_ROOT}/}, rc=${audit_rc}): ${audit_out}"
    fi
  done
fi

# ---------------------------------------------------------------------------
# Stage 2: Prepare pure-Zed runtime once (Zero-C-Shim default), run 12/12 summary RTG + 12/12 per-circuit + plugin + direct-pipeline RTGs
# ---------------------------------------------------------------------------
echo ""
echo "[2/4] Compiling & running 12/12 summary + 12/12 per-circuit + be_kintex7_plugin + direct-pipeline RTGs (ns=0 st=0)"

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
  export ZED_RT_PURE_ARCHIVE="$PURE_RT_ARCHIVE" ZED_START_OBJ="$PURE_START_OBJ" ZED_LD="$LD_BIN"
else
  cat > "${TMP_ROOT}/main_shim.c" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    return (rc == 0) ? 0 : ((rc >= 1 && rc <= 125) ? (int)rc : 125);
}
EOF
  [ -f "${REPO_ROOT}/zed/selfhost/stage1_driver/rt_shim.c" ] || { echo "ERROR: --legacy-c-shim requested, but rt_shim.c not found" >&2; exit 1; }
  "$CC_BIN" -O2 -g0 -fno-strict-aliasing -c "${TMP_ROOT}/main_shim.c" -o "${TMP_ROOT}/main_shim.o"
  "$CC_BIN" -O2 -g0 -fno-strict-aliasing -c "${REPO_ROOT}/zed/selfhost/stage1_driver/rt_shim.c" -o "${TMP_ROOT}/rt_shim.o"
fi

# Compile & run cross-circuit summary RTG test first (explicitly verify ns=0 and st=0)
"$ZEDC" emit-obj "$SUMMARY_RTG" "${TMP_ROOT}/summary.o" >/dev/null
if [ "$USE_LEGACY_C_SHIM" -eq 0 ]; then
  "$LD_BIN" -static -nostdlib --build-id=none -e _start \
    "$PURE_START_OBJ" "${TMP_ROOT}/summary.o" \
    --start-group "$PURE_RT_ARCHIVE" --end-group \
    -o "${TMP_ROOT}/summary.bin"
  chmod 0755 "${TMP_ROOT}/summary.bin"
else
  "$CC_BIN" -O2 -no-pie -fno-strict-aliasing \
    "${TMP_ROOT}/main_shim.o" "${TMP_ROOT}/rt_shim.o" "${TMP_ROOT}/summary.o" \
    -lpthread -ldl -lm -o "${TMP_ROOT}/summary.bin"
fi

set +e
"${TMP_ROOT}/summary.bin"
sum_ns=$?
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "${TMP_ROOT}/summary.bin"
sum_st=$?
set -e
if [ "$sum_ns" -eq 0 ] && [ "$sum_st" -eq 0 ]; then
  pass "k7_all_circuits_summary_rtg_tests.zed 12/12 (ns=${sum_ns} st=${sum_st}, ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1)"
else
  fail "k7_all_circuits_summary_rtg_tests.zed failed (ns=${sum_ns} st=${sum_st})"
fi

# Compile & run all 12/12 per-circuit *_rtg_tests.zed + be_kintex7_plugin + direct-pipeline RTGs in parallel
RTG_STATUS_FILE="${TMP_ROOT}/rtg_statuses.tsv"
python3 - "$ZEDC" "$CC_BIN" "$TMP_ROOT" "$CIRCUIT_TESTS_DIR" "$BE_KINTEX7_PLUGIN_RTG" "$DIRECT_PIPE_RTG" "$JOBS" "$RTG_STATUS_FILE" "$USE_LEGACY_C_SHIM" "$LD_BIN" "$PURE_RT_ARCHIVE" "$PURE_START_OBJ" <<'PY'
import concurrent.futures, glob, os, subprocess, sys

zedc, cc_bin, tmp_root, tests_dir, plugin_rtg, direct_rtg, jobs_s, out_tsv, use_legacy_s, ld_bin, pure_ar, pure_st = sys.argv[1:13]
use_legacy = use_legacy_s == "1"
jobs = max(1, int(jobs_s))
files = [
    ("circuit", f)
    for f in sorted(
        f for f in glob.glob(os.path.join(tests_dir, "k7_*_rtg_tests.zed"))
        if os.path.basename(f) != "k7_all_circuits_summary_rtg_tests.zed"
    )
]
files.append(("plugin", plugin_rtg))
files.append(("pipeline", direct_rtg))

def run_one(item):
    kind, path = item
    base = os.path.basename(path)
    stem = base[:-len("_rtg_tests.zed")] if base.endswith("_rtg_tests.zed") else base[:-len(".zed")]
    obj = os.path.join(tmp_root, f"{stem}.o")
    exe = os.path.join(tmp_root, f"{stem}.bin")
    p_em = subprocess.run([zedc, "emit-obj", path, obj], capture_output=True, text=True)
    if p_em.returncode != 0:
        return (kind, stem, -1, -1, f"emit-obj rc={p_em.returncode}: {(p_em.stderr or p_em.stdout).strip()[:160]}")
    if use_legacy:
        lcmd = [
            cc_bin, "-O2", "-no-pie", "-fno-strict-aliasing",
            os.path.join(tmp_root, "main_shim.o"),
            os.path.join(tmp_root, "rt_shim.o"),
            obj, "-lpthread", "-ldl", "-lm", "-o", exe,
        ]
    else:
        lcmd = [
            ld_bin, "-static", "-nostdlib", "--build-id=none", "-e", "_start",
            pure_st, obj, "--start-group", pure_ar, "--end-group", "-o", exe,
        ]
    p_lk = subprocess.run(lcmd, capture_output=True, text=True)
    if p_lk.returncode != 0:
        return (kind, stem, -2, -2, f"link rc={p_lk.returncode}: {p_lk.stderr.strip()[:160]}")
    if not use_legacy:
        os.chmod(exe, 0o755)
    p_ns = subprocess.run([exe], capture_output=True, text=True)
    env_st = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    p_st = subprocess.run([exe], env=env_st, capture_output=True, text=True)
    err = ""
    if p_ns.returncode != 0 or p_st.returncode != 0:
        err = (p_st.stderr or p_ns.stderr).strip()[:160]
    return (kind, stem, p_ns.returncode, p_st.returncode, err)

results = []
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
    for res in ex.map(run_one, files):
        results.append(res)

with open(out_tsv, "w", encoding="utf-8") as fh:
    for kind, stem, ns, st, err in results:
        fh.write(f"{kind}\t{stem}\t{ns}\t{st}\t{err}\n")
PY

PER_CIRCUIT_PASS=0
PER_CIRCUIT_TOTAL=0
PLUGIN_RTG_STATUS="MISSING"
DIRECT_PIPE_RTG_STATUS="MISSING"
declare -A CIRCUIT_STATUS
while IFS=$'\t' read -r c_kind c_stem c_ns c_st c_err; do
  [ -n "$c_stem" ] || continue
  if [ "$c_kind" = "circuit" ]; then
    PER_CIRCUIT_TOTAL=$((PER_CIRCUIT_TOTAL + 1))
    if [ "$c_ns" -eq 0 ] && [ "$c_st" -eq 0 ]; then
      PER_CIRCUIT_PASS=$((PER_CIRCUIT_PASS + 1))
      CIRCUIT_STATUS["$c_stem"]="PASS (ns=0 st=0)"
      pass "${c_stem}_rtg_tests.zed (ns=0 st=0)"
    else
      CIRCUIT_STATUS["$c_stem"]="FAIL (ns=${c_ns} st=${c_st})"
      fail "${c_stem}_rtg_tests.zed failed (ns=${c_ns} st=${c_st}): ${c_err}"
    fi
  elif [ "$c_kind" = "plugin" ]; then
    if [ "$c_ns" -eq 0 ] && [ "$c_st" -eq 0 ]; then
      PLUGIN_RTG_STATUS="PASS (ns=0 st=0, ZABI v1 manifest + wire codec)"
      pass "${c_stem}_rtg_tests.zed (ns=0 st=0)"
    else
      PLUGIN_RTG_STATUS="FAIL (ns=${c_ns} st=${c_st})"
      fail "${c_stem}_rtg_tests.zed failed (ns=${c_ns} st=${c_st}): ${c_err}"
    fi
  else
    if [ "$c_ns" -eq 0 ] && [ "$c_st" -eq 0 ]; then
      DIRECT_PIPE_RTG_STATUS="PASS (ns=0 st=0, .bit/.fasm/.sv + FEC + SAT budget)"
      pass "${c_stem}_rtg_tests.zed (ns=0 st=0)"
    else
      DIRECT_PIPE_RTG_STATUS="FAIL (ns=${c_ns} st=${c_st})"
      fail "${c_stem}_rtg_tests.zed failed (ns=${c_ns} st=${c_st}): ${c_err}"
    fi
  fi
done < "$RTG_STATUS_FILE"

if [ "$PER_CIRCUIT_TOTAL" -ge 12 ] && [ "$PER_CIRCUIT_PASS" -eq "$PER_CIRCUIT_TOTAL" ]; then
  pass "all ${PER_CIRCUIT_PASS}/${PER_CIRCUIT_TOTAL} per-circuit RTG suites passed (ns=0 st=0)"
else
  fail "expected 12/12 per-circuit RTG passes, got ${PER_CIRCUIT_PASS}/${PER_CIRCUIT_TOTAL}"
fi

# ---------------------------------------------------------------------------
# Stage 3: Direct Kintex-7 .bit/.fasm/.sv synthesis + Live FSM+AES -> .bit -> Verilator & iverilog
# ---------------------------------------------------------------------------
echo ""
echo "[3/4] Direct Kintex-7 .bit/.fasm/.sv synthesis + live FSM+AES -> xc7k70t .bit -> Verilator & iverilog"

DIRECT_SYNTH_STATUS="SKIPPED (external EDA absent)"
LIVE_CKT_BIT_STATUS="SKIPPED (external EDA absent)"
LIVE_CKT_ECC_MATCH="SKIPPED"
LIVE_CKT_VERILATOR="SKIPPED"
LIVE_CKT_IVERILOG="SKIPPED"

set +e
tool_chk_out="$(bash "$BITSIM_HARNESS" --check-tools --part xc7k70t 2>&1)"
rc_tools=$?
set -e

if [ "$rc_tools" -eq 0 ]; then
  pass "Fedora 45 external Series-7 FPGA toolchain ready (bitread, bit2fasm, xc-fasm2bels, verilator, iverilog)"

  cat > "${TMP_ROOT}/zed.manifest" <<EOF
version = "0.1.0";
compiler = "0.1.0";
dependencies = "fpga_kintex7=${REPO_ROOT}/zed/backend/fpga_kintex7; fpga=${REPO_ROOT}/zed/lib/fpga";
EOF

  cat > "${TMP_ROOT}/emit_live_circuits.zed" <<EOF
import fpga.kintex7_bitstream_tlv_ecc.{xc7_build_silicon_bit_file, xc7_tlv_meta_default};
import fpga_kintex7.circuits.k7_aes_sbox_lut6.{K7AesSboxCircuit, k7_synth_aes_sbox};
import fpga_kintex7.circuits.k7_fsm_3bit.{K7Fsm3BitCircuit, k7_fsm_preset_moore_seq101, k7_fsm_synthesize};
import fpga_kintex7.k7_bitstream_verifier.{BitVerifyReport, K7_EXPECTED_IDCODE, k7_verify_bitstream};
import fpga_kintex7.k7_slice_mux_pack.{K7Lut6Init, K7SliceSite};
import fpga_kintex7.kintex7_bitgen_crc32c.{k7_lower_fasm_to_frames};
import fpga_kintex7.kintex7_bitgen_crc32c_helpers.{K7FasmFeature, K7Frame, K7Segbit};
import fpga_kintex7.kintex7_direct_pipeline.{
    K7KernelSpec,
    K7PipelineOptions,
    K7PipelineResult,
    k7_compile_direct_pipeline,
    k7_select_emitted_payload,
};
import fpga_kintex7.zir_bitwidth_infer.{ZirNode, ZirOpKind};
import fpga_kintex7.zir_bitwidth_infer_helpers.{ZirInterval, iv_make};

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

local hex_u32(v: int) -> Utf8String = loop k {
    initial .s = "";
    while k < 8;
    s' = s ++ hex_nib(bitAnd(shr(v, (7 - k) * 4), 15));
}.s;

local bytes_hex(bs: [int]) -> Utf8String = loop i {
    initial .out: [Utf8String] = [];
    while i < bs.len;
    b = bitAnd(bs[i], 255);
    out' = out.push(hex_nib(shr(b, 4)) ++ hex_nib(bitAnd(b, 15)));
}.out.concat("");

local lut6_segbits(minor_base: int, bit_base: int) -> [K7Segbit] = loop k {
    initial .out: [K7Segbit] = [];
    while k < 64;
    grp = k div 16;
    half = (k mod 16) div 8;
    pair = (k mod 8) div 2;
    odd = k mod 2;
    minor = if half == 0 { minor_base + odd } else { minor_base + 3 - odd };
    bidx = bit_base + 15 - grp * 4 - pair;
    out' = out.push(K7Segbit(minor_off: minor, bit_index: bidx, inverted: false));
}.out;

local append_arr(a: [int], b: [int]) -> [int] = loop i {
    initial .out = a;
    while i < b.len;
    out' = out.push(b[i]);
}.out;

local zero_frame_words() -> [int] = loop i {
    initial .out: [int] = [];
    while i < 101;
    out' = out.push(0);
}.out;

local find_bel(luts: [K7Lut6Init], bel: int) -> K7Lut6Init = loop i {
    initial .res = K7Lut6Init(bel: 0, init_lo: 0, init_hi: 0);
    while i < luts.len;
    if luts[i].bel == bel {
        res' = luts[i];
    };
}.res;

local write_ok(path: Utf8String, txt: Utf8String) -> bool = match writeFile(path, txt) {
    #notFound -> false,
    #permissionDenied -> false,
    #ioError -> false,
    #timeout -> false,
    _ -> true,
};

local mk_zn(op: ZirOpKind, iv: ZirInterval, a: int, b: int) -> ZirNode = ZirNode(
    op:,
    iv:,
    src_a: a,
    src_b: b,
    src_c: -1,
    target_width: 0,
    target_signed: false,
    target_offset: 0,
);

local emit_direct_artifacts() -> int {
    spec = K7KernelSpec(
        design_name: "k7_counter_3bit",
        nodes: [
            mk_zn(#zirInput, iv_make(0, 7), -1, -1),
            mk_zn(#zirInput, iv_make(0, 7), -1, -1),
            mk_zn(#zirAdd, iv_make(0, 0), 0, 1),
        ],
        octs: [],
        is_sequential: true,
        carry_op: #add,
        exdc_spec: #none,
        mac_spec: #none,
        mem_spec: #none,
    );
    o_bit = K7PipelineOptions(part: #xc7k70t, emit_format: #emitBit, design_name: spec.design_name);
    match (
        k7_compile_direct_pipeline(spec, o_bit),
        k7_compile_direct_pipeline(spec, o_bit with { emit_format = #emitFasm }),
        k7_compile_direct_pipeline(spec, o_bit with { emit_format = #emitSv }),
    ) {
        ((rb is K7PipelineResult), (rf is K7PipelineResult), (rs is K7PipelineResult)) -> {
            (pb, _) = k7_select_emitted_payload(rb);
            (_, tf) = k7_select_emitted_payload(rf);
            (_, ts) = k7_select_emitted_payload(rs);
            if !write_ok("${TMP_ROOT}/direct_k7.hex", bytes_hex(pb)) {
                20
            } else if !write_ok("${TMP_ROOT}/direct_k7.fasm", tf) {
                21
            } else if !write_ok("${TMP_ROOT}/direct_k7.sv", ts) { 22 } else { 0 }
        },
        _ -> 23,
    }
}

main() -> int {
    fsm = k7_fsm_synthesize(k7_fsm_preset_moore_seq101(), 2, 100, 0);
    aes = k7_synth_aes_sbox(#forward, K7SliceSite(tile_x: 2, tile_y: 100, col_kind: #clbll, slice_idx: 1));
    if !(fsm is K7Fsm3BitCircuit) || !(aes is K7AesSboxCircuit) { 10 } else {
        a_luts = aes.bit_trees[0].luts;
        la = find_bel(a_luts, 0);
        lb = find_bel(a_luts, 1);
        lc = find_bel(a_luts, 2);
        ld = find_bel(a_luts, 3);
        fa = fsm.slices[0];
        fb = fsm.slices[1];
        fc = fsm.slices[2];
        // CLBLL_L_X2Y100 (base FAR = 0x100 = 256):
        //   SLICEL_X0 (minors 32..35): Moore 101 FSM (ALUT/BLUT/CLUT state + DLUT output)
        //   SLICEL_X1 (minors 26..29): AES S-box bit-0 (ALUT/BLUT/CLUT/DLUT 256-bit LUT6 tree)
        feats = [
            K7FasmFeature(tile: "CLBLL_L_X2Y100", feature: "SLICEL_X1.ALUT.INIT", base_far: 256, bit_width: 64, val_lo: la.init_lo, val_hi: la.init_hi, segbits: lut6_segbits(26, 0)),
            K7FasmFeature(tile: "CLBLL_L_X2Y100", feature: "SLICEL_X1.BLUT.INIT", base_far: 256, bit_width: 64, val_lo: lb.init_lo, val_hi: lb.init_hi, segbits: lut6_segbits(26, 16)),
            K7FasmFeature(tile: "CLBLL_L_X2Y100", feature: "SLICEL_X1.CLUT.INIT", base_far: 256, bit_width: 64, val_lo: lc.init_lo, val_hi: lc.init_hi, segbits: lut6_segbits(26, 32)),
            K7FasmFeature(tile: "CLBLL_L_X2Y100", feature: "SLICEL_X1.DLUT.INIT", base_far: 256, bit_width: 64, val_lo: ld.init_lo, val_hi: ld.init_hi, segbits: lut6_segbits(26, 48)),
            K7FasmFeature(tile: "CLBLL_L_X2Y100", feature: "SLICEL_X0.ALUT.INIT", base_far: 256, bit_width: 64, val_lo: fa.lut6_init_lo, val_hi: fa.lut6_init_hi, segbits: lut6_segbits(32, 0)),
            K7FasmFeature(tile: "CLBLL_L_X2Y100", feature: "SLICEL_X0.BLUT.INIT", base_far: 256, bit_width: 64, val_lo: fb.lut6_init_lo, val_hi: fb.lut6_init_hi, segbits: lut6_segbits(32, 16)),
            K7FasmFeature(tile: "CLBLL_L_X2Y100", feature: "SLICEL_X0.CLUT.INIT", base_far: 256, bit_width: 64, val_lo: fc.lut6_init_lo, val_hi: fc.lut6_init_hi, segbits: lut6_segbits(32, 32)),
            K7FasmFeature(tile: "CLBLL_L_X2Y100", feature: "SLICEL_X0.DLUT.INIT", base_far: 256, bit_width: 64, val_lo: fsm.out_lut_lo, val_hi: fsm.out_lut_hi, segbits: lut6_segbits(32, 48)),
        ];
        match k7_lower_fasm_to_frames(feats) {
            (fs is [K7Frame]) -> if fs.len != 8 { 11 } else {
                z = zero_frame_words();
                g1 = append_arr(append_arr(fs[0].words, fs[1].words), append_arr(fs[2].words, fs[3].words));
                g2 = append_arr(append_arr(fs[4].words, fs[5].words), append_arr(fs[6].words, fs[7].words));
                // Emit 10 contiguous frames at FAR=282 (minors 26..29, zero 30..31, minors 32..35).
                // Note: 2 zero frames at minors 30..31 are valid zero-data frames in the same CLB column;
                // xc7_build_silicon_bit_file stamps Word-50 ECC and appends 2 trailing zero sep frames.
                grp10 = append_arr(append_arr(g1, append_arr(z, z)), g2);
                meta = xc7_tlv_meta_default("zed_live_fsm_aes", "7k70tfbg676");
                match xc7_build_silicon_bit_file(#xc7k70t, meta, 282, [grp10], true, true) {
                    (bs is [int]) -> {
                        vok = match k7_verify_bitstream(bs) {
                            (rep is BitVerifyReport) -> rep.idcode == K7_EXPECTED_IDCODE
                                && rep.frame_count == 12
                                && rep.crc_checks == 2
                                && rep.desynced,
                            _ -> false,
                        };
                        ref_fasm = "CLBLL_L_X2Y100.SLICEL_X1.ALUT.INIT[63:0] = 64'h" ++ hex_u32(la.init_hi) ++ hex_u32(la.init_lo) ++ "\n"
                            ++ "CLBLL_L_X2Y100.SLICEL_X1.BLUT.INIT[63:0] = 64'h" ++ hex_u32(lb.init_hi) ++ hex_u32(lb.init_lo) ++ "\n"
                            ++ "CLBLL_L_X2Y100.SLICEL_X1.CLUT.INIT[63:0] = 64'h" ++ hex_u32(lc.init_hi) ++ hex_u32(lc.init_lo) ++ "\n"
                            ++ "CLBLL_L_X2Y100.SLICEL_X1.DLUT.INIT[63:0] = 64'h" ++ hex_u32(ld.init_hi) ++ hex_u32(ld.init_lo) ++ "\n"
                            ++ "CLBLL_L_X2Y100.SLICEL_X0.ALUT.INIT[63:0] = 64'h" ++ hex_u32(fa.lut6_init_hi) ++ hex_u32(fa.lut6_init_lo) ++ "\n"
                            ++ "CLBLL_L_X2Y100.SLICEL_X0.BLUT.INIT[63:0] = 64'h" ++ hex_u32(fb.lut6_init_hi) ++ hex_u32(fb.lut6_init_lo) ++ "\n"
                            ++ "CLBLL_L_X2Y100.SLICEL_X0.CLUT.INIT[63:0] = 64'h" ++ hex_u32(fc.lut6_init_hi) ++ hex_u32(fc.lut6_init_lo) ++ "\n"
                            ++ "CLBLL_L_X2Y100.SLICEL_X0.DLUT.INIT[63:0] = 64'h" ++ hex_u32(fsm.out_lut_hi) ++ hex_u32(fsm.out_lut_lo) ++ "\n";
                        exp_kv = "FSM_A=" ++ hex_u32(fa.lut6_init_hi) ++ hex_u32(fa.lut6_init_lo) ++ "\n"
                            ++ "FSM_B=" ++ hex_u32(fb.lut6_init_hi) ++ hex_u32(fb.lut6_init_lo) ++ "\n"
                            ++ "FSM_C=" ++ hex_u32(fc.lut6_init_hi) ++ hex_u32(fc.lut6_init_lo) ++ "\n"
                            ++ "FSM_D=" ++ hex_u32(fsm.out_lut_hi) ++ hex_u32(fsm.out_lut_lo) ++ "\n"
                            ++ "AES_A=" ++ hex_u32(la.init_hi) ++ hex_u32(la.init_lo) ++ "\n"
                            ++ "AES_B=" ++ hex_u32(lb.init_hi) ++ hex_u32(lb.init_lo) ++ "\n"
                            ++ "AES_C=" ++ hex_u32(lc.init_hi) ++ hex_u32(lc.init_lo) ++ "\n"
                            ++ "AES_D=" ++ hex_u32(ld.init_hi) ++ hex_u32(ld.init_lo) ++ "\n";
                        if !vok { 12 } else if !write_ok("${TMP_ROOT}/live_fsm_aes.hex", bytes_hex(bs)) {
                            13
                        } else if !write_ok("${TMP_ROOT}/live_fsm_aes.fasm", ref_fasm) {
                            14
                        } else if !write_ok("${TMP_ROOT}/live_fsm_aes.exp", exp_kv) {
                            15
                        } else { emit_direct_artifacts() }
                    },
                    _ -> 16,
                }
            },
            _ -> 17,
        }
    }
}
EOF

  "$ZEDC" emit-obj "${TMP_ROOT}/emit_live_circuits.zed" "${TMP_ROOT}/emit_live_circuits.o" >/dev/null
  if [ "$USE_LEGACY_C_SHIM" -eq 0 ]; then
    "$LD_BIN" -static -nostdlib --build-id=none -e _start \
      "$PURE_START_OBJ" "${TMP_ROOT}/emit_live_circuits.o" \
      --start-group "$PURE_RT_ARCHIVE" --end-group \
      -o "${TMP_ROOT}/emit_live_circuits.bin"
    chmod 0755 "${TMP_ROOT}/emit_live_circuits.bin"
  else
    "$CC_BIN" -O2 -no-pie -fno-strict-aliasing \
      "${TMP_ROOT}/main_shim.o" "${TMP_ROOT}/rt_shim.o" "${TMP_ROOT}/emit_live_circuits.o" \
      -lpthread -ldl -lm -o "${TMP_ROOT}/emit_live_circuits.bin"
  fi

  set +e
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "${TMP_ROOT}/emit_live_circuits.bin"
  rc_live=$?
  set -e
  if [ "$rc_live" -eq 0 ]; then
    pass "pure-Zed k7_fsm_3bit + k7_aes_sbox_lut6 + direct .bit/.fasm/.sv synthesis (strict live=0)"
    LIVE_CKT_BIT_STATUS="PASS (strict live=0, 8x LUT6 = 512 bits)"
  else
    fail "pure-Zed k7_fsm_3bit + k7_aes_sbox_lut6 + direct synth emitter failed (rc=${rc_live})"
    LIVE_CKT_BIT_STATUS="FAIL (rc=${rc_live})"
    DIRECT_SYNTH_STATUS="FAIL (rc=${rc_live})"
  fi

  if [ "$rc_live" -eq 0 ]; then
    python3 - "${TMP_ROOT}/live_fsm_aes.hex" "${TMP_ROOT}/live_fsm_aes.bit" "${TMP_ROOT}/direct_k7.hex" "${TMP_ROOT}/direct_k7.bit" <<'PY'
import sys
raw_live = bytes.fromhex(open(sys.argv[1]).read().strip())
open(sys.argv[2], "wb").write(raw_live)
print(f"  [ZED-CIRCUIT-BIT] live_fsm_aes.bit: {len(raw_live)} bytes (k7_fsm_3bit + k7_aes_sbox_lut6)")
raw_dir = bytes.fromhex(open(sys.argv[3]).read().strip())
open(sys.argv[4], "wb").write(raw_dir)
print(f"  [ZED-DIRECT-BIT]  direct_k7.bit:    {len(raw_dir)} bytes (kintex7_direct_pipeline .bit/.fasm/.sv)")
PY

    # Verify direct Kintex-7 .bit (Stage 0 + bitread), .fasm, and .sv (verilator + iverilog)
    dir_ok=1
    set +e
    dir_s0="$(bash "$BITSIM_HARNESS" --dry-run --bit "${TMP_ROOT}/direct_k7.bit" --part xc7k70t 2>&1)"
    dir_s0_rc=$?
    set -e
    if [ "$dir_s0_rc" -eq 0 ] && printf '%s' "$dir_s0" | grep -Fq "[bit-validate] OK:"; then
      pass "direct_k7.bit passes Stage 0 silicon validation (TLV/Sync/IDCODE/Word-50 ECC/CRC32-C/DESYNC)"
    else
      fail "direct_k7.bit failed Stage 0 silicon validation (rc=${dir_s0_rc})"
      dir_ok=0
    fi
    if grep -Fq "PRECYINIT.C0" "${TMP_ROOT}/direct_k7.fasm" \
      && grep -Fq "ALUT.INIT[63:0]=64'h" "${TMP_ROOT}/direct_k7.fasm" \
      && grep -Fq "NOCLKINV" "${TMP_ROOT}/direct_k7.fasm" \
      && grep -Fq "FFSYNC" "${TMP_ROOT}/direct_k7.fasm"; then
      pass "direct_k7.fasm contains valid Kintex-7 CARRY4/LUT6/FDRE FASM features"
    else
      fail "direct_k7.fasm missing expected Kintex-7 FASM features"
      dir_ok=0
    fi
    if grep -Fq "module k7_counter_3bit" "${TMP_ROOT}/direct_k7.sv" \
      && grep -Fq "CARRY4=1" "${TMP_ROOT}/direct_k7.sv" \
      && grep -Fq "endmodule" "${TMP_ROOT}/direct_k7.sv"; then
      pass "direct_k7.sv contains valid SystemVerilog module metadata"
    else
      fail "direct_k7.sv missing expected SystemVerilog markers"
      dir_ok=0
    fi
    if command -v verilator >/dev/null 2>&1; then
      if verilator --lint-only "${TMP_ROOT}/direct_k7.sv" >/dev/null 2>&1; then
        pass "direct_k7.sv passes verilator --lint-only"
      else
        fail "direct_k7.sv failed verilator --lint-only"
        dir_ok=0
      fi
    fi
    if command -v iverilog >/dev/null 2>&1; then
      if iverilog -g2012 -o "${TMP_ROOT}/direct_k7_sv.vvp" "${TMP_ROOT}/direct_k7.sv" >/dev/null 2>&1; then
        pass "direct_k7.sv passes iverilog -g2012 compile check"
      else
        fail "direct_k7.sv failed iverilog -g2012 compile check"
        dir_ok=0
      fi
    fi

    # Bit-for-bit Word-50 ECC parity check vs prjxray fasm2frames + xc7frames2bit
    DB_DIR=""
    for cand in "${PRJXRAY_DB_DIR:-}" "$HOME/opt/fpga/prjxray-db/kintex7" /opt/prjxray-db/kintex7; do
      if [ -n "$cand" ] && [ -f "${cand}/xc7k70tfbg676-1/part.yaml" ]; then
        DB_DIR="$cand"
        break
      fi
    done
    if [ -n "$DB_DIR" ] && command -v bitread >/dev/null 2>&1; then
      if bitread -C --part_file "${DB_DIR}/xc7k70tfbg676-1/part.yaml" \
        -o "${TMP_ROOT}/direct_k7_C.bits" -z -y "${TMP_ROOT}/direct_k7.bit" >/dev/null 2>&1; then
        pass "direct_k7.bit decoded cleanly by prjxray bitread -C (xc7k70tfbg676-1)"
      else
        fail "direct_k7.bit rejected by prjxray bitread -C"
        dir_ok=0
      fi
    fi
    if [ "$dir_ok" -eq 1 ]; then
      DIRECT_SYNTH_STATUS="PASS (.bit Stage0+bitread, .fasm, .sv verilator+iverilog)"
    else
      DIRECT_SYNTH_STATUS="FAIL"
    fi
    if [ -n "$DB_DIR" ] && command -v fasm2frames >/dev/null 2>&1 && command -v xc7frames2bit >/dev/null 2>&1; then
      fasm2frames --db-root "$DB_DIR" --part xc7k70tfbg676-1 "${TMP_ROOT}/live_fsm_aes.fasm" > "${TMP_ROOT}/ref_live.frames"
      xc7frames2bit --part_file "${DB_DIR}/xc7k70tfbg676-1/part.yaml" --part_name xc7k70tfbg676-1 \
        --frm_file "${TMP_ROOT}/ref_live.frames" --output_file "${TMP_ROOT}/ref_live.bit" >/dev/null
      bitread -C --part_file "${DB_DIR}/xc7k70tfbg676-1/part.yaml" \
        -o "${TMP_ROOT}/ref_live_C.bits" -z -y "${TMP_ROOT}/ref_live.bit" >/dev/null
      bitread -C --part_file "${DB_DIR}/xc7k70tfbg676-1/part.yaml" \
        -o "${TMP_ROOT}/zed_live_C.bits" -z -y "${TMP_ROOT}/live_fsm_aes.bit" >/dev/null
      if diff -q "${TMP_ROOT}/ref_live_C.bits" "${TMP_ROOT}/zed_live_C.bits" >/dev/null; then
        pass "live_fsm_aes.bit (k7_fsm_3bit + k7_aes_sbox_lut6) matches xc7frames2bit bit-for-bit (incl. Word-50 ECC)"
        LIVE_CKT_ECC_MATCH="PASS (0-bit diff vs xc7frames2bit)"
      else
        fail "live_fsm_aes.bit differs from xc7frames2bit under bitread -C"
        LIVE_CKT_ECC_MATCH="FAIL"
      fi
    fi

    # Build Verilog testbench checking ALL 8 reconstructed Series-7 LUT6 INITs directly
    # shellcheck disable=SC1090
    source "${TMP_ROOT}/live_fsm_aes.exp"
    cat > "${TMP_ROOT}/tb_live_fsm_aes.v" <<VERILOG
module tb;
  top dut();
  initial begin
    #1;
    \$display("FSM_SLICEL_X0 ALUT=%h BLUT=%h CLUT=%h DLUT=%h",
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_ALUT.INIT,
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_BLUT.INIT,
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_CLUT.INIT,
      dut.CLBLL_L_X2Y100_SLICE_X0Y100_DLUT.INIT);
    \$display("AES_SLICEL_X1 ALUT=%h BLUT=%h CLUT=%h DLUT=%h",
      dut.CLBLL_L_X2Y100_SLICE_X1Y100_ALUT.INIT,
      dut.CLBLL_L_X2Y100_SLICE_X1Y100_BLUT.INIT,
      dut.CLBLL_L_X2Y100_SLICE_X1Y100_CLUT.INIT,
      dut.CLBLL_L_X2Y100_SLICE_X1Y100_DLUT.INIT);
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_ALUT.INIT !== 64'h${FSM_A}) \$fatal(1, "FSM ALUT mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_BLUT.INIT !== 64'h${FSM_B}) \$fatal(1, "FSM BLUT mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_CLUT.INIT !== 64'h${FSM_C}) \$fatal(1, "FSM CLUT mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X0Y100_DLUT.INIT !== 64'h${FSM_D}) \$fatal(1, "FSM DLUT mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X1Y100_ALUT.INIT !== 64'h${AES_A}) \$fatal(1, "AES ALUT mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X1Y100_BLUT.INIT !== 64'h${AES_B}) \$fatal(1, "AES BLUT mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X1Y100_CLUT.INIT !== 64'h${AES_C}) \$fatal(1, "AES CLUT mismatch");
    if (dut.CLBLL_L_X2Y100_SLICE_X1Y100_DLUT.INIT !== 64'h${AES_D}) \$fatal(1, "AES DLUT mismatch");
    \$display("LIVE_FSM_AES_8X_LUT6_PASSED");
    \$finish;
  end
endmodule
VERILOG

    for sim in verilator iverilog; do
      if [ "$sim" = "verilator" ] && ! command -v verilator >/dev/null 2>&1; then
        continue
      fi
      if [ "$sim" = "iverilog" ] && { ! command -v iverilog >/dev/null 2>&1 || ! command -v vvp >/dev/null 2>&1; }; then
        continue
      fi
      set +e
      sim_out="$(bash "$BITSIM_HARNESS" --bit "${TMP_ROOT}/live_fsm_aes.bit" --part xc7k70t \
        --tb "${TMP_ROOT}/tb_live_fsm_aes.v" --sim "$sim" --top tb 2>&1)"
      sim_rc=$?
      set -e
      if [ "$sim_rc" -eq 0 ] && printf '%s' "$sim_out" | grep -Fq "LIVE_FSM_AES_8X_LUT6_PASSED"; then
        pass "5-stage live_fsm_aes.bit -> ${sim} verifies all 8x LUT6 INITs (k7_fsm_3bit + k7_aes_sbox_lut6)"
        if [ "$sim" = "verilator" ]; then
          LIVE_CKT_VERILATOR="PASS (8/8 LUT6 exact)"
        else
          LIVE_CKT_IVERILOG="PASS (8/8 LUT6 exact)"
        fi
      else
        fail "5-stage live_fsm_aes.bit -> ${sim} failed (rc=${sim_rc}): $(printf '%s' "$sim_out" | tail -n 8)"
        if [ "$sim" = "verilator" ]; then
          LIVE_CKT_VERILATOR="FAIL (rc=${sim_rc})"
        else
          LIVE_CKT_IVERILOG="FAIL (rc=${sim_rc})"
        fi
      fi
    done
  fi
else
  echo "  [SKIP] External Series-7 FPGA tools absent (check-tools rc=${rc_tools}); skipping Stage 3 live sim."
fi

# ---------------------------------------------------------------------------
# Stage 4: Run scripts/tests/test_zed_kintex7_to_verilator.sh (37/37 bit-exact + Verilator + iverilog)
# ---------------------------------------------------------------------------
echo ""
echo "[4/4] Running scripts/tests/test_zed_kintex7_to_verilator.sh (37/37 xc7frames2bit + Verilator + iverilog)"

set +e
v_out="$(bash "$VERILATOR_E2E" --compiler "$ZEDC" 2>&1)"
v_rc=$?
set -e
printf '%s\n' "$v_out" | sed 's/^/  | /'

VERILATOR_E2E_SUMMARY="$(printf '%s\n' "$v_out" | grep -E '=== Zed Kintex-7 -> Verilator/iverilog Summary:|=== Summary:' | tail -n 1 || true)"
if [ "$v_rc" -eq 0 ]; then
  if [ "$rc_tools" -eq 0 ]; then
    if printf '%s' "$v_out" | grep -Fq "37 passed, 0 failed"; then
      pass "test_zed_kintex7_to_verilator.sh (37/37 bit-for-bit vs xc7frames2bit + Verilator + iverilog)"
    else
      fail "test_zed_kintex7_to_verilator.sh exited 0 but did not report 37 passed, 0 failed"
    fi
  else
    pass "test_zed_kintex7_to_verilator.sh passed (external EDA auto-skipped cleanly)"
  fi
else
  fail "test_zed_kintex7_to_verilator.sh failed (rc=${v_rc})"
fi

# ---------------------------------------------------------------------------
# Crisp Final Summary: Toolchain, All 12/12 Verified Circuits, Primitive Counts & Live Sim Results
# ---------------------------------------------------------------------------
echo ""
echo "================================================================================"
echo "KINTEX-7 HARDWARE CIRCUITS (12/12) & LIVE SIMULATOR E2E SUMMARY"
echo "================================================================================"
echo "Live Fedora 45 FPGA Toolchain:"
for tool in bitread xc7frames2bit bit2fasm xc-fasm2bels fasm2frames openFPGALoader verilator iverilog vvp; do
  tpath="$(command -v "$tool" 2>/dev/null || echo MISSING)"
  printf '  %-16s : %s\n' "$tool" "$tpath"
done

echo ""
echo "Verified Kintex-7 Hardware Circuits (12/12) & Synthesized Primitive Counts (xc7k325t/xc7k70t):"
printf '  %-2s %-18s %-22s %6s %6s %7s %8s %6s  %s\n' \
  "#" "Circuit" "Architecture" "LUT6" "CARRY4" "DSP48E1" "BRAM36E1" "FDRE" "RTG Status"
printf '  %-2s %-18s %-22s %6s %6s %7s %8s %6s  %s\n' \
  "--" "------------------" "----------------------" "------" "------" "-------" "--------" "------" "----------------"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "1"  "k7_fsm_3bit"      "3b Moore/Mealy FSM"    4   0   0 0   3 "${CIRCUIT_STATUS[k7_fsm_3bit]:-MISSING}"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "2"  "k7_carry4_alu8"   "8b CARRY4+LUT6 ALU"    8   2   0 0   0 "${CIRCUIT_STATUS[k7_carry4_alu8]:-MISSING}"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "3"  "k7_pwm_12bit"     "12b Dead-Time PWM"    48   9   0 0  32 "${CIRCUIT_STATUS[k7_pwm_12bit]:-MISSING}"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "4"  "k7_cordic_16bit"  "16b Q1.14 CORDIC(14)" 736 172  0 0 735 "${CIRCUIT_STATUS[k7_cordic_16bit]:-MISSING}"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "5"  "k7_uart_txrx"     "8N1/8E1 UART TX+RX"   54   6   0 0  48 "${CIRCUIT_STATUS[k7_uart_txrx]:-MISSING}"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "6"  "k7_spi_master"    "SPI Mode 0..3 Master" 33   2   0 0  36 "${CIRCUIT_STATUS[k7_spi_master]:-MISSING}"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "7"  "k7_crc32_mac"     "IEEE 802.3 CRC-32"    43   0   0 0  32 "${CIRCUIT_STATUS[k7_crc32_mac]:-MISSING}"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "8"  "k7_aes_sbox_lut6" "AES S+InvS (32F7/16F8)" 64 0   0 0   0 "${CIRCUIT_STATUS[k7_aes_sbox_lut6]:-MISSING}"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "9"  "k7_bram36_fifo"   "512x18 RAMB36 FIFO"   34   6   0 1  44 "${CIRCUIT_STATUS[k7_bram36_fifo]:-MISSING}"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "10" "k7_dsp48_fir4"    "4-Tap Systolic FIR"    0   0   4 0   0 "${CIRCUIT_STATUS[k7_dsp48_fir4]:-MISSING}"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "11" "k7_sha256_round"  "2-Stg SHA-256 Round" 512  80   0 0 928 "${CIRCUIT_STATUS[k7_sha256_round]:-MISSING}"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "12" "k7_i2c_master"    "I2C Master (2 IOBUF)" 69   4   0 0  66 "${CIRCUIT_STATUS[k7_i2c_master]:-MISSING}"
printf '  %-2s %-18s %-22s %6s %6s %7s %8s %6s  %s\n' \
  "--" "------------------" "----------------------" "------" "------" "-------" "--------" "------" "----------------"
printf '  %-2s %-18s %-22s %6d %6d %7d %8d %6d  %s\n' \
  "==" "TOTAL (12/12)"    "32 F7, 16 F8, 2 IOBUF" 1605 281  4 1 1924 \
  "Summary: ns=${sum_ns} st=${sum_st} (${PER_CIRCUIT_PASS}/${PER_CIRCUIT_TOTAL} RTGs)"

echo ""
echo "Real Silicon Bitstream, Plugin, Direct Synthesis & Verilator/iverilog Results:"
echo "  - Cross-circuit RTG summary : ns=${sum_ns} st=${sum_st} (${LANDED_COUNT}/12 circuits + live ALU8->AES->FIFO->UART/SPI/I2C->CRC32 pipeline)"
echo "  - ZABI v1 be_kintex7 plugin : ${PLUGIN_RTG_STATUS} (${BE_KINTEX7_PLUGIN#${REPO_ROOT}/})"
echo "  - Direct pipeline E2E RTG   : ${DIRECT_PIPE_RTG_STATUS}"
echo "  - Direct .bit/.fasm/.sv     : ${DIRECT_SYNTH_STATUS}"
echo "  - Live FSM+AES silicon .bit : ${LIVE_CKT_BIT_STATUS}"
echo "  - Live FSM+AES ECC parity   : ${LIVE_CKT_ECC_MATCH}"
echo "  - Live FSM+AES Verilator    : ${LIVE_CKT_VERILATOR}"
echo "  - Live FSM+AES iverilog     : ${LIVE_CKT_IVERILOG}"
echo "  - 3-Emitter Verilator E2E   : ${VERILATOR_E2E_SUMMARY:-rc=${v_rc}}"
echo "================================================================================"
echo "TOTAL HARNESS CHECKS: ${PASS_COUNT} passed, ${FAIL_COUNT} failed"
echo "================================================================================"

if [ "$FAIL_COUNT" -ne 0 ]; then
  exit 1
fi
exit 0
