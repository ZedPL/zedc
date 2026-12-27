#!/usr/bin/env bash
# Zero-trust v0.9.1 Option 2 (two-binary + 12 orthogonal ZABI v1 plugins) full verification matrix.
#
# Exercises end-to-end with /tmp/stage2_latest (fmt --check, check, emit-obj, native link +
# ZED_S1_VERIFY_LIVE_ZERO=1 [ns=0] AND ZED_RT_STRICT=1 [st=0]):
#   1. All 12 ZABI v1 ISA backend & OS plugin RTG suites
#      (zed/backend/plugins/tests/be_*_rtg_tests.zed + zed/backend/os_plugins/tests/os_*_rtg_tests.zed)
#   2. All zed/lib/dynlib/tests/*.zed & zed/lib/dynlib_v2/tests/*.zed RTG suites
#   3. All zed/tooling/packaging_v2/tests/*.zed RTG suites
#   4. All zed/tooling/self_fuzz_v2/tests/*.zed RTG suites
#   5. All zed/lib/coreutils_parity/tests/*.zed RTG suites
#   6. All zed/backend/fpga_kintex7/circuits/tests/*.zed RTG suites
#   7. scripts/tests/test_two_binary_live_dlopen.sh (12-plugin live dlopen + Wasm + Mach-O/PE)
#   8. node --test packaging/tests/*.mjs docs/site/runtime/test_packaging_regressions.mjs
#   9. Zero-trust Lean 4 verification (lean --trust=0 -DwarningAsError=true + token audit +
#      leanchecker + external .olean axiom audit) on all newly added ZABI/host_only/prefix_libdir/
#      installer/v091/k7/cdcl/futamura and w98-w100 *_proof.lean proofs.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"

ZED_COMPILER="${ZED_COMPILER:-/tmp/stage2_latest}"
BUILD_RELEASE_SCRIPT="${REPO_ROOT}/scripts/build_pure_zed_release.sh"
RT_SHIM_C="${REPO_ROOT}/zed/selfhost/stage1_driver/rt_shim.c"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-$(command -v ld.lld 2>/dev/null || command -v ld 2>/dev/null || true)}"
USE_LEGACY_C_SHIM="${ZED_LEGACY_C_SHIM:-0}"
LIVE_DLOPEN_SCRIPT="${REPO_ROOT}/scripts/tests/test_two_binary_live_dlopen.sh"
LEAN_CHECK_SCRIPT="${REPO_ROOT}/scripts/check_lean_proofs.sh"
JOBS="${JOBS:-$(nproc 2>/dev/null || echo 8)}"
if [ "${JOBS}" -gt 12 ]; then
  JOBS=12
fi

die() {
  echo "test_v091_option2_full_matrix.sh: FAIL: $*" >&2
  exit 1
}

[ -x "$ZED_COMPILER" ] || die "missing executable Zed compiler: $ZED_COMPILER"
if [ "$USE_LEGACY_C_SHIM" = "1" ]; then
  [ -f "$RT_SHIM_C" ] || die "legacy ZED_LEGACY_C_SHIM=1 requested, but missing runtime shim C source: $RT_SHIM_C"
else
  [ -n "$LD_BIN" ] || die "no pure static ELF linker (ld.lld or ld) found on PATH"
fi
[ -x "$LIVE_DLOPEN_SCRIPT" ] || die "missing executable live dlopen test: $LIVE_DLOPEN_SCRIPT"
[ -x "$LEAN_CHECK_SCRIPT" ] || die "missing executable Lean checker: $LEAN_CHECK_SCRIPT"

if ! command -v lean >/dev/null 2>&1 && [ -x "${HOME}/.elan/bin/lean" ]; then
  export PATH="${HOME}/.elan/bin:${PATH}"
fi
for tool in node lean leanchecker python3; do
  command -v "$tool" >/dev/null 2>&1 || die "required tool not found in PATH: $tool"
done

CC_BIN="${CC:-}"
if [ -z "$CC_BIN" ]; then
  for cand in gcc clang cc; do
    if command -v "$cand" >/dev/null 2>&1; then
      CC_BIN="$cand"
      break
    fi
  done
fi
[ -n "$CC_BIN" ] || die "no C99 compiler found (tried gcc, clang, cc)"

TMP_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/46j_v091_option2_matrix.XXXXXX")"
cleanup() {
  if [ -n "${TMP_ROOT:-}" ] && [ -d "$TMP_ROOT" ]; then
    rm -rf -- "$TMP_ROOT"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

BUILD_DIR="${TMP_ROOT}/build"
mkdir -p "$BUILD_DIR"

if [ "$USE_LEGACY_C_SHIM" = "1" ]; then
  cat > "${BUILD_DIR}/main_shim.c" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    if (rc == 0) {
        return 0;
    }
    return (rc >= 1 && rc <= 125) ? (int)rc : 125;
}
EOF
  "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing \
    -c "$RT_SHIM_C" -o "${BUILD_DIR}/rt_shim.o"
  "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing \
    -c "${BUILD_DIR}/main_shim.c" -o "${BUILD_DIR}/main_shim.o"
else
  if [ -z "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
    SIB_RT="$(cd "$(dirname "$ZED_COMPILER")/.." 2>/dev/null && pwd)/lib/zed/rt"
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
      --stage-dir "${BUILD_DIR}/pure_rt_stage" \
      --compiler "$ZED_COMPILER"
    PURE_RT_ARCHIVE="${BUILD_DIR}/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
    PURE_START_OBJ="${BUILD_DIR}/pure_rt_stage/lib/zed/rt/zed_start.o"
  fi
  [ -s "$PURE_RT_ARCHIVE" ] || die "missing pure-Zed runtime archive: $PURE_RT_ARCHIVE"
  [ -s "$PURE_START_OBJ" ] || die "missing pure-Zed startup object: $PURE_START_OBJ"
  export ZED_RT_PURE_ARCHIVE="$PURE_RT_ARCHIVE" ZED_START_OBJ="$PURE_START_OBJ" ZED_LD="$LD_BIN"
fi

# Run a batch of .zed RTG tests in parallel: fmt --check, check, emit-obj, link, ns=0, st=0.
run_zed_rtg_group() {
  local label="$1"
  local min_expected="$2"
  shift 2
  local files=("$@")
  local count="${#files[@]}"
  if [ "$count" -lt "$min_expected" ]; then
    die "${label}: expected at least ${min_expected} .zed test files, found ${count}"
  fi
  echo "==> ${label} (${count} tests; fmt --check + check + emit-obj + ns=0 + st=0)"
  python3 - "$REPO_ROOT" "$ZED_COMPILER" "$CC_BIN" "$BUILD_DIR" "$JOBS" "$label" "$USE_LEGACY_C_SHIM" "$LD_BIN" "$PURE_RT_ARCHIVE" "$PURE_START_OBJ" "${files[@]}" <<'PY'
import concurrent.futures, os, subprocess, sys

repo_root, zedc, cc_bin, build_dir, jobs_s, label, use_legacy_s, ld_bin, pure_ar, pure_st = sys.argv[1:11]
files = sys.argv[11:]
use_legacy = use_legacy_s == "1"
jobs = max(1, int(jobs_s))
rt_o = os.path.join(build_dir, "rt_shim.o")
main_o = os.path.join(build_dir, "main_shim.o")
slug = "".join(ch if ch.isalnum() else "_" for ch in label)

def run_one(item):
    idx, path = item
    rel = os.path.relpath(path, repo_root)
    with open(path, "r", encoding="utf-8") as fh:
        lines = fh.read().splitlines()
    if len(lines) > 495:
        return (rel, f"line limit exceeded ({len(lines)} > 495)")
    max_col = max((len(l) for l in lines), default=0)
    if max_col > 110:
        return (rel, f"col limit exceeded ({max_col} > 110)")

    p_fmt = subprocess.run([zedc, "fmt", "--check", path], capture_output=True, text=True, timeout=60)
    if p_fmt.returncode != 0:
        msg = (p_fmt.stdout + "\n" + p_fmt.stderr).strip()[:240]
        return (rel, f"fmt --check failed (rc={p_fmt.returncode}): {msg}")

    p_chk = subprocess.run([zedc, "check", path], capture_output=True, text=True, timeout=60)
    if p_chk.returncode != 0:
        msg = (p_chk.stdout + "\n" + p_chk.stderr).strip()[:240]
        return (rel, f"check failed (rc={p_chk.returncode}): {msg}")

    obj = os.path.join(build_dir, f"{slug}_{idx}.o")
    exe = os.path.join(build_dir, f"{slug}_{idx}.bin")
    try:
        p_emit = subprocess.run([zedc, "emit-obj", path, obj], capture_output=True, text=True, timeout=90)
        if p_emit.returncode != 0 or not os.path.isfile(obj) or os.path.getsize(obj) == 0:
            msg = (p_emit.stdout + "\n" + p_emit.stderr).strip()[:240]
            return (rel, f"emit-obj failed (rc={p_emit.returncode}): {msg}")

        if use_legacy:
            lcmd = [cc_bin, "-O2", "-no-pie", "-fno-strict-aliasing", main_o, rt_o, obj, "-o", exe,
                    "-lpthread", "-ldl", "-lm"]
        else:
            lcmd = [ld_bin, "-static", "-nostdlib", "--build-id=none", "-e", "_start",
                    pure_st, obj, "--start-group", pure_ar, "--end-group", "-o", exe]
        p_lnk = subprocess.run(lcmd, capture_output=True, text=True, timeout=60)
        if p_lnk.returncode != 0:
            msg = (p_lnk.stdout + "\n" + p_lnk.stderr).strip()[:240]
            return (rel, f"link failed (rc={p_lnk.returncode}): {msg}")
        if not use_legacy:
            os.chmod(exe, 0o755)

        env_ns = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1")
        env_ns.pop("ZED_RT_STRICT", None)
        p_ns = subprocess.run([exe], env=env_ns, capture_output=True, text=True, timeout=60)
        if p_ns.returncode != 0:
            msg = (p_ns.stdout + "\n" + p_ns.stderr).strip()[:240]
            return (rel, f"ns=0 run failed (rc={p_ns.returncode}): {msg}")

        env_st = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
        p_st = subprocess.run([exe], env=env_st, capture_output=True, text=True, timeout=60)
        if p_st.returncode != 0:
            msg = (p_st.stdout + "\n" + p_st.stderr).strip()[:240]
            return (rel, f"st=0 run failed (rc={p_st.returncode}): {msg}")
        return (rel, None)
    finally:
        for p in (obj, exe):
            try:
                if os.path.exists(p):
                    os.unlink(p)
            except OSError:
                pass

failures = []
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
    for rel, err in ex.map(run_one, enumerate(files)):
        if err is not None:
            failures.append((rel, err))

if failures:
    for rel, err in failures:
        print(f"    FAIL {rel}: {err}", file=sys.stderr)
    sys.exit(1)

print(f"    PASS: {label}: {len(files)}/{len(files)} (fmt=0 check=0 emit-obj=0 ns=0 st=0)")
PY
}

shopt -s nullglob

# 1. All 12 ZABI v1 ISA backend & OS plugin RTG suites
BE_PLUGIN_TESTS=("${REPO_ROOT}"/zed/backend/plugins/tests/be_*_rtg_tests.zed)
OS_PLUGIN_TESTS=("${REPO_ROOT}"/zed/backend/os_plugins/tests/os_*_rtg_tests.zed)
[ "${#BE_PLUGIN_TESTS[@]}" -eq 8 ] || die "expected 8 be_* plugin RTG tests, got ${#BE_PLUGIN_TESTS[@]}"
[ "${#OS_PLUGIN_TESTS[@]}" -eq 4 ] || die "expected 4 os_* plugin RTG tests, got ${#OS_PLUGIN_TESTS[@]}"
PLUGIN_TESTS=("${BE_PLUGIN_TESTS[@]}" "${OS_PLUGIN_TESTS[@]}")
run_zed_rtg_group "[1/9] ZABI v1 Backend+OS Plugins RTG" 12 "${PLUGIN_TESTS[@]}"

# 2. All dynlib & dynlib_v2 RTG suites
DYNLIB_V1_TESTS=("${REPO_ROOT}"/zed/lib/dynlib/tests/*.zed)
DYNLIB_V2_TESTS=("${REPO_ROOT}"/zed/lib/dynlib_v2/tests/*.zed)
[ "${#DYNLIB_V1_TESTS[@]}" -ge 15 ] || die "expected >=15 dynlib tests, got ${#DYNLIB_V1_TESTS[@]}"
[ "${#DYNLIB_V2_TESTS[@]}" -ge 6 ] || die "expected >=6 dynlib_v2 tests, got ${#DYNLIB_V2_TESTS[@]}"
DYNLIB_ALL_TESTS=("${DYNLIB_V1_TESTS[@]}" "${DYNLIB_V2_TESTS[@]}")
run_zed_rtg_group "[2/9] ZABI v1 Dynlib + Dynlib v2 RTG" 21 "${DYNLIB_ALL_TESTS[@]}"

# 3. All packaging_v2 RTG suites
PACKAGING_V2_TESTS=("${REPO_ROOT}"/zed/tooling/packaging_v2/tests/*.zed)
run_zed_rtg_group "[3/9] Two-Binary Packaging v2 Spec RTG" 4 "${PACKAGING_V2_TESTS[@]}"

# 4. All self_fuzz_v2 oracle RTG suites
SELF_FUZZ_V2_TESTS=("${REPO_ROOT}"/zed/tooling/self_fuzz_v2/tests/*.zed)
run_zed_rtg_group "[4/9] Self-Fuzz v2 Oracles RTG" 12 "${SELF_FUZZ_V2_TESTS[@]}"

# 5. All coreutils_parity RTG suites
COREUTILS_PARITY_TESTS=("${REPO_ROOT}"/zed/lib/coreutils_parity/tests/*.zed)
run_zed_rtg_group "[5/9] Coreutils Parity Suites RTG" 12 "${COREUTILS_PARITY_TESTS[@]}"

# 6. All w100 Kintex-7 circuit RTG suites
K7_CIRCUIT_TESTS=("${REPO_ROOT}"/zed/backend/fpga_kintex7/circuits/tests/*.zed)
run_zed_rtg_group "[6/9] Kintex-7 Circuits RTG" 11 "${K7_CIRCUIT_TESTS[@]}"

# 7. Live 12-plugin ELF/Wasm/Mach-O/PE ZABI v1 dlopen E2E harness
echo "==> [7/9] Live 12-Plugin ZABI v1 dlopen E2E (scripts/tests/test_two_binary_live_dlopen.sh)"
ZED_COMPILER="$ZED_COMPILER" bash "$LIVE_DLOPEN_SCRIPT"
echo "    PASS: [7/9] test_two_binary_live_dlopen.sh (1/1)"

# 8. Node packaging & site regression suites
PKG_MJS_TESTS=(
  "${REPO_ROOT}"/packaging/tests/*.mjs
  "${REPO_ROOT}/docs/site/runtime/test_packaging_regressions.mjs"
)
[ "${#PKG_MJS_TESTS[@]}" -ge 5 ] || die "expected >=5 Node packaging tests, got ${#PKG_MJS_TESTS[@]}"
echo "==> [8/9] Node Packaging & Site Regressions (${#PKG_MJS_TESTS[@]} test files)"
node --test "${PKG_MJS_TESTS[@]}"
echo "    PASS: [8/9] Node packaging & site tests (${#PKG_MJS_TESTS[@]}/${#PKG_MJS_TESTS[@]})"

# 9. Zero-trust Lean 4 proofs (--trust=0 -DwarningAsError=true + token audit + leanchecker + .olean)
GLOB_LEAN_CANDIDATES=(
  "${REPO_ROOT}"/verify/lean/*zabi*.lean
  "${REPO_ROOT}"/verify/lean/*host_only*.lean
  "${REPO_ROOT}"/verify/lean/*prefix_libdir*.lean
  "${REPO_ROOT}"/verify/lean/*installer*.lean
  "${REPO_ROOT}"/verify/lean/*v091*.lean
  "${REPO_ROOT}"/verify/lean/*k7_*.lean
  "${REPO_ROOT}"/verify/lean/*cdcl*.lean
  "${REPO_ROOT}"/verify/lean/*futamura*.lean
)
[ "${#GLOB_LEAN_CANDIDATES[@]}" -gt 0 ] || die "no glob-matched Lean proofs found"
mapfile -t GLOB_LEAN_UNIQUE < <(printf '%s\n' "${GLOB_LEAN_CANDIDATES[@]}" | LC_ALL=C sort -u)
ALL_NEW_LEAN_CANDIDATES=(
  "${GLOB_LEAN_UNIQUE[@]}"
  "${REPO_ROOT}"/verify/lean/*_proof.lean
)
mapfile -t LEAN_PROOFS < <(printf '%s\n' "${ALL_NEW_LEAN_CANDIDATES[@]}" | LC_ALL=C sort -u)
GLOB_LEAN_N="${#GLOB_LEAN_UNIQUE[@]}"
LEAN_TOTAL_N="${#LEAN_PROOFS[@]}"
[ "$GLOB_LEAN_N" -ge 34 ] || die "expected >=34 glob-matched Lean proofs, got ${GLOB_LEAN_N}"
[ "$LEAN_TOTAL_N" -ge 52 ] || die "expected >=52 total Lean proofs, got ${LEAN_TOTAL_N}"

echo "==> [9/9] Zero-Trust Lean 4 Proofs (${LEAN_TOTAL_N} files; ${GLOB_LEAN_N} glob + w98-w100)"
bash "$LEAN_CHECK_SCRIPT" --strict-axioms "${LEAN_PROOFS[@]}"
echo "    PASS: [9/9] Lean 4 zero-trust proofs (${LEAN_TOTAL_N}/${LEAN_TOTAL_N})"

DYN1_N="${#DYNLIB_V1_TESTS[@]}"
DYN2_N="${#DYNLIB_V2_TESTS[@]}"
DYN_ALL_N="${#DYNLIB_ALL_TESTS[@]}"
TOTAL_ZED_RTG=$((
  ${#PLUGIN_TESTS[@]} + DYN_ALL_N + ${#PACKAGING_V2_TESTS[@]} +
  ${#SELF_FUZZ_V2_TESTS[@]} + ${#COREUTILS_PARITY_TESTS[@]} + ${#K7_CIRCUIT_TESTS[@]}
))
echo "================================================================"
echo "V091_OPTION2_FULL_MATRIX_SUMMARY:"
echo "  1. Backend+OS Plugins RTG : ${#PLUGIN_TESTS[@]}/${#PLUGIN_TESTS[@]} PASS (8 be_* + 4 os_*)"
echo "  2. Dynlib + Dynlib v2 RTG : ${DYN_ALL_N}/${DYN_ALL_N} PASS (${DYN1_N} v1 + ${DYN2_N} v2)"
echo "  3. Packaging v2 Specs RTG : ${#PACKAGING_V2_TESTS[@]}/${#PACKAGING_V2_TESTS[@]} PASS"
echo "  4. Self-Fuzz v2 RTG       : ${#SELF_FUZZ_V2_TESTS[@]}/${#SELF_FUZZ_V2_TESTS[@]} PASS"
echo "  5. Coreutils Parity RTG   : ${#COREUTILS_PARITY_TESTS[@]}/${#COREUTILS_PARITY_TESTS[@]} PASS"
echo "  6. Kintex-7 Circuits RTG  : ${#K7_CIRCUIT_TESTS[@]}/${#K7_CIRCUIT_TESTS[@]} PASS"
echo "  7. Live 12-Plugin dlopen  : 1/1 PASS (12/12 ELF .so + 12/12 Wasm + Mach-O/PE)"
echo "  8. Node Packaging Suites  : ${#PKG_MJS_TESTS[@]}/${#PKG_MJS_TESTS[@]} PASS"
echo "  9. Lean 4 Zero-Trust      : ${LEAN_TOTAL_N}/${LEAN_TOTAL_N} PASS (${GLOB_LEAN_N} glob + w98-w100)"
echo "  TOTAL ZED RTG EXECUTED    : ${TOTAL_ZED_RTG}/${TOTAL_ZED_RTG} PASS (ns=0 st=0)"
echo "PASS: test_v091_option2_full_matrix.sh"
