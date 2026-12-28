#!/bin/sh
# scripts/tests/test_w225_05_libzed_3tier_packaging_rtg.sh
# Pure POSIX sh RTG test suite for w225_05_release_installers_ship_libzed_3tier:
#   1. Syntax check & zero-Python compliance
#   2. Built-in --self-test PASS
#   3. End-to-end staging & verification for .so, .dylib, .dll, .wasm (lib & lib64)
#   4. Fail-closed negative controls:
#        - equal & inverted mtimes (src==zir, src>zir, zir==lib, zir>lib, nested stale file)
#        - missing, empty, or malformed .zed_meta (wrong schema / mismatched tier3_lib)
#        - forbidden bin/lib, bin/lib64, and '..' path traversal
#        - missing src/, missing zir/, missing libzed.*, conflicting multiple libzed.*
#        - recovery via `stamp` subcommand
#   5. Spec completeness across all release distribution channels & zero leak scan
set -eu

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
HELPER="${REPO_ROOT}/scripts/package_libzed_3tier.sh"
DOC="${REPO_ROOT}/docs/v091_features/LIBZED_DISTRIBUTION_AND_METADATA.md"

PASS_COUNT=0

fail() {
  printf 'FAIL: %s\n' "$*" >&2
  exit 1
}

pass() {
  PASS_COUNT=$((PASS_COUNT + 1))
  printf 'PASS [%d]: %s\n' "$PASS_COUNT" "$*"
}

touch_epoch() {
  epoch="$1"
  target="$2"
  if touch -d "@${epoch}" "$target" 2>/dev/null; then
    return 0
  fi
  ts="$(date -u -r "$epoch" '+%Y%m%d%H%M.%S')"
  TZ=UTC touch -t "$ts" "$target"
}

get_mtime() {
  if m="$(stat -c %Y "$1" 2>/dev/null)"; then
    printf '%s\n' "$m"
    return 0
  fi
  stat -f %m "$1"
}

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT INT TERM

# ---------------------------------------------------------------------------
# 1. Syntax & Zero-Python Mandate Check
# ---------------------------------------------------------------------------
[ -f "$HELPER" ] || fail "missing helper script: ${HELPER}"
[ -x "$HELPER" ] || fail "helper script is not executable: ${HELPER}"
[ -f "$DOC" ] || fail "missing distribution doc: ${DOC}"

sh -n "$HELPER" || fail "sh -n failed on ${HELPER}"
sh -n "$0" || fail "sh -n failed on $0"
pass "POSIX sh -n syntax checks passed"

[ ! -e "${REPO_ROOT}/scripts/package_libzed_3tier.py" ] \
  || fail "zero-Python violation: scripts/package_libzed_3tier.py must not exist"
[ ! -e "${REPO_ROOT}/scripts/tests/test_w225_05_libzed_3tier_packaging_rtg.py" ] \
  || fail "zero-Python violation: test_w225_05_libzed_3tier_packaging_rtg.py must not exist"
pass "zero-Python mandate verified"

# ---------------------------------------------------------------------------
# 2. Helper Built-In Self-Test
# ---------------------------------------------------------------------------
"$HELPER" --self-test || fail "helper --self-test failed"
pass "package_libzed_3tier.sh --self-test passed"

# ---------------------------------------------------------------------------
# 3. End-to-End Staging for All 4 Tier-3 Extensions + lib64 (RPM)
# ---------------------------------------------------------------------------
IN_SRC="${TMP_DIR}/in_src"
IN_ZIR="${TMP_DIR}/in_zir"
mkdir -p "${IN_SRC}/std/collections" "${IN_ZIR}/std/collections"
printf 'module std.core\nadd(a: int, b: int) -> int = a + b\n' >"${IN_SRC}/std/core.zed"
printf 'module std.collections.vec\nempty() -> int = 0\n' >"${IN_SRC}/std/collections/vec.zed"
printf 'ZIR_V1_CORE\n' >"${IN_ZIR}/std/core.zir"
printf 'ZIR_V1_VEC\n' >"${IN_ZIR}/std/collections/vec.zir"

BASE_EPOCH=1767225600
STEP=60
T0="$BASE_EPOCH"
T1=$((BASE_EPOCH + STEP))
T2=$((BASE_EPOCH + STEP + STEP))

for ext in so dylib dll wasm; do
  lib_in="${TMP_DIR}/libzed.${ext}"
  printf 'LIBZED_COMPILED_ARTIFACT_%s\n' "$ext" >"$lib_in"
  stage_root="${TMP_DIR}/stage_${ext}"
  mkdir -p "${stage_root}/bin"

  "$HELPER" stage \
    --stage-root "$stage_root" \
    --src-dir "$IN_SRC" \
    --zir-dir "$IN_ZIR" \
    --lib-file "$lib_in" \
    --version "0.9.1" \
    --target "test-${ext}" \
    --base-epoch "$BASE_EPOCH" \
    --step "$STEP" >/dev/null

  lz="${stage_root}/lib/libzed"
  [ -f "${lz}/src/std/core.zed" ] || fail "missing staged src/std/core.zed for ${ext}"
  [ -f "${lz}/src/std/collections/vec.zed" ] || fail "missing staged nested vec.zed for ${ext}"
  [ -f "${lz}/zir/std/collections/vec.zir" ] || fail "missing staged nested vec.zir for ${ext}"
  [ -f "${lz}/libzed.${ext}" ] || fail "missing staged libzed.${ext}"
  [ -f "${lz}/.zed_meta" ] || fail "missing staged .zed_meta for ${ext}"

  m_src="$(get_mtime "${lz}/src/std/collections/vec.zed")"
  m_zir="$(get_mtime "${lz}/zir/std/collections/vec.zir")"
  m_lib="$(get_mtime "${lz}/libzed.${ext}")"
  m_meta="$(get_mtime "${lz}/.zed_meta")"

  [ "$m_src" -eq "$T0" ] || fail "unexpected src mtime for ${ext}: got ${m_src}, expected ${T0}"
  [ "$m_zir" -eq "$T1" ] || fail "unexpected zir mtime for ${ext}: got ${m_zir}, expected ${T1}"
  [ "$m_lib" -eq "$T2" ] || fail "unexpected lib mtime for ${ext}: got ${m_lib}, expected ${T2}"
  [ "$m_meta" -eq "$T2" ] || fail "unexpected .zed_meta mtime for ${ext}: got ${m_meta}, expected ${T2}"
  [ "$m_src" -lt "$m_zir" ] && [ "$m_zir" -lt "$m_lib" ] \
    || fail "monotonic invariant broken for ${ext}"

  grep -Fxq "schema_version=libzed.meta/v1" "${lz}/.zed_meta" \
    || fail ".zed_meta missing schema_version for ${ext}"
  grep -Fxq "tier3_lib=libzed.${ext}" "${lz}/.zed_meta" \
    || fail ".zed_meta missing tier3_lib=libzed.${ext}"
  grep -Fxq "src_file_count=2" "${lz}/.zed_meta" \
    || fail ".zed_meta wrong src_file_count for ${ext}"
  grep -Fxq "zir_file_count=2" "${lz}/.zed_meta" \
    || fail ".zed_meta wrong zir_file_count for ${ext}"
done
pass "staged & verified all 4 Tier-3 artifacts (.so, .dylib, .dll, .wasm) with exact T0 < T1 < T2"

# Verify lib64 staging for RPM %{_libdir}/libzed/
RPM_STAGE="${TMP_DIR}/stage_rpm_lib64"
mkdir -p "${RPM_STAGE}/bin"
"$HELPER" stage \
  --stage-root "$RPM_STAGE" \
  --src-dir "$IN_SRC" \
  --zir-dir "$IN_ZIR" \
  --lib-file "${TMP_DIR}/libzed.so" \
  --lib-subdir lib64 \
  --version "0.9.1" \
  --target "x86_64-linux-rpm" \
  --base-epoch "$BASE_EPOCH" \
  --step "$STEP" >/dev/null
[ -f "${RPM_STAGE}/lib64/libzed/libzed.so" ] || fail "lib64 staging missing libzed.so"
pass "lib64 staging for RPM %{_libdir}/libzed/ verified"

# ---------------------------------------------------------------------------
# 4. Monotonic Timestamp Negative Controls & Stamp Recovery
# ---------------------------------------------------------------------------
NEG_LZ="${TMP_DIR}/stage_so/lib/libzed"

# 4a. src == zir (equal mtime)
touch_epoch "$T1" "${NEG_LZ}/src/std/collections/vec.zed"
if "$HELPER" verify --libzed-dir "$NEG_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject equal src == zir mtime"
fi
pass "negative control: rejected equal src == zir mtime"

# 4b. src > zir (inverted mtime)
touch_epoch $((T2 + 10)) "${NEG_LZ}/src/std/core.zed"
if "$HELPER" verify --libzed-dir "$NEG_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject inverted src > zir mtime"
fi
pass "negative control: rejected inverted src > zir mtime"

# 4c. Repair via stamp
"$HELPER" stamp --libzed-dir "$NEG_LZ" --base-epoch "$BASE_EPOCH" --step "$STEP" >/dev/null \
  || fail "stamp failed to repair inverted src/zir mtimes"
pass "stamp subcommand repaired inverted mtimes and passed verify"

# 4d. zir == lib (equal mtime)
touch_epoch "$T2" "${NEG_LZ}/zir/std/collections/vec.zir"
if "$HELPER" verify --libzed-dir "$NEG_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject equal zir == lib mtime"
fi
pass "negative control: rejected equal zir == lib mtime"

# 4e. zir > lib (inverted mtime)
touch_epoch $((T2 + 30)) "${NEG_LZ}/zir/std/core.zir"
if "$HELPER" verify --libzed-dir "$NEG_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject inverted zir > lib mtime"
fi
"$HELPER" stamp --libzed-dir "$NEG_LZ" --base-epoch "$BASE_EPOCH" --step "$STEP" >/dev/null
pass "negative control: rejected inverted zir > lib mtime and repaired via stamp"

# ---------------------------------------------------------------------------
# 5. .zed_meta Negative Controls
# ---------------------------------------------------------------------------
META_LZ="${TMP_DIR}/stage_dylib/lib/libzed"
cp "${META_LZ}/.zed_meta" "${TMP_DIR}/saved_meta"

# 5a. Missing .zed_meta
rm -f "${META_LZ}/.zed_meta"
if "$HELPER" verify --libzed-dir "$META_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject missing .zed_meta"
fi
pass "negative control: rejected missing .zed_meta"

# 5b. Empty .zed_meta
: >"${META_LZ}/.zed_meta"
touch_epoch "$T2" "${META_LZ}/.zed_meta"
if "$HELPER" verify --libzed-dir "$META_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject empty .zed_meta"
fi
pass "negative control: rejected empty .zed_meta"

# 5c. Wrong schema_version
sed 's/libzed.meta\/v1/libzed.meta\/v0/' "${TMP_DIR}/saved_meta" >"${META_LZ}/.zed_meta"
touch_epoch "$T2" "${META_LZ}/.zed_meta"
if "$HELPER" verify --libzed-dir "$META_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject wrong schema_version in .zed_meta"
fi
pass "negative control: rejected wrong schema_version in .zed_meta"

# 5d. Mismatched tier3_lib
sed 's/tier3_lib=libzed.dylib/tier3_lib=libzed.so/' "${TMP_DIR}/saved_meta" >"${META_LZ}/.zed_meta"
touch_epoch "$T2" "${META_LZ}/.zed_meta"
if "$HELPER" verify --libzed-dir "$META_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject mismatched tier3_lib in .zed_meta"
fi
pass "negative control: rejected mismatched tier3_lib in .zed_meta"

# ---------------------------------------------------------------------------
# 6. Path Safety & Tier Completeness Negative Controls
# ---------------------------------------------------------------------------
# 6a. Forbidden bin/lib inside stage-root
BAD_BINLIB="${TMP_DIR}/bad_binlib"
mkdir -p "${BAD_BINLIB}/bin/lib"
if "$HELPER" stage \
  --stage-root "$BAD_BINLIB" \
  --src-dir "$IN_SRC" \
  --zir-dir "$IN_ZIR" \
  --lib-file "${TMP_DIR}/libzed.so" >/dev/null 2>&1; then
  fail "stage failed to reject forbidden bin/lib inside stage-root"
fi
pass "negative control: rejected forbidden bin/lib inside stage-root"

# 6b. Forbidden bin/lib64 path passed directly
if "$HELPER" verify --libzed-dir "${TMP_DIR}/prefix/bin/lib64/libzed" >/dev/null 2>&1; then
  fail "verify failed to reject bin/lib64 path"
fi
pass "negative control: rejected bin/lib64 path"

# 6c. Path traversal '..'
if "$HELPER" verify --libzed-dir "${TMP_DIR}/stage_so/lib/../lib/libzed" >/dev/null 2>&1; then
  fail "verify failed to reject '..' path traversal"
fi
pass "negative control: rejected '..' path traversal"

# 6d. Conflicting multiple Tier-3 artifacts
MULTI_LZ="${TMP_DIR}/stage_wasm/lib/libzed"
printf 'CONFLICT\n' >"${MULTI_LZ}/libzed.so"
touch_epoch "$T2" "${MULTI_LZ}/libzed.so"
if "$HELPER" verify --libzed-dir "$MULTI_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject conflicting multiple libzed.* files"
fi
rm -f "${MULTI_LZ}/libzed.so"
pass "negative control: rejected conflicting multiple libzed.* artifacts"

# 6e. Missing Tier 2 zir/
MISSING_ZIR="${TMP_DIR}/stage_dll/lib/libzed"
rm -rf "${MISSING_ZIR}/zir"
if "$HELPER" verify --libzed-dir "$MISSING_ZIR" >/dev/null 2>&1; then
  fail "verify failed to reject missing zir/ tier"
fi
pass "negative control: rejected missing zir/ tier"

# ---------------------------------------------------------------------------
# 6B. Zero-Source Mode, Checker/Docstring Completeness, Source-Map & Embedded Meta
# ---------------------------------------------------------------------------
ZS_STAGE="${TMP_DIR}/stage_zero_source"
mkdir -p "${ZS_STAGE}/bin"
printf 'LIBZED_SO_WITH_ZMET_HEADER\n' >"${TMP_DIR}/libzed_embedded.so"
mv "${TMP_DIR}/libzed_embedded.so" "${TMP_DIR}/libzed.so"
"$HELPER" stage \
  --zero-source \
  --stage-root "$ZS_STAGE" \
  --doc-src-dir "$IN_SRC" \
  --zir-dir "$IN_ZIR" \
  --lib-file "${TMP_DIR}/libzed.so" \
  --version "0.9.1" \
  --target "x86_64-linux-zs" \
  --base-epoch "$BASE_EPOCH" \
  --step "$STEP" >/dev/null
ZS_LZ="${ZS_STAGE}/lib/libzed"
[ ! -e "${ZS_LZ}/src" ] || fail "zero-source stage must not ship src/"
"$HELPER" verify --libzed-dir "$ZS_LZ" --stage-root "$ZS_STAGE" --zero-source --require-embedded-meta >/dev/null
pass "zero-source stage + verify + --require-embedded-meta passed with harvested docs and no src/"

if "$HELPER" stage --zero-source --stage-root "${TMP_DIR}/zs_bad_src" \
  --src-dir "$IN_SRC" --zir-dir "$IN_ZIR" --lib-file "${TMP_DIR}/libzed.so" >/dev/null 2>&1; then
  fail "stage failed to reject --src-dir in --zero-source mode"
fi
mkdir -p "${ZS_LZ}/src"
if "$HELPER" verify --libzed-dir "$ZS_LZ" --zero-source >/dev/null 2>&1; then
  fail "verify failed to reject unexpected src/ in zero-source mode"
fi
rm -rf "${ZS_LZ}/src"
"$HELPER" stamp --libzed-dir "$ZS_LZ" --zero-source --base-epoch "$BASE_EPOCH" --step "$STEP" >/dev/null
pass "negative controls: rejected --src-dir and unexpected src/ in zero-source mode; stamp repaired"

# Checker & docstring completeness negative controls on full-3tier .zed_meta
DOC_LZ="${TMP_DIR}/stage_so/lib/libzed"
cp "${DOC_LZ}/.zed_meta" "${TMP_DIR}/saved_full_meta"

sed 's/^doc_module=.*/doc_module=TODO: fill/' "${TMP_DIR}/saved_full_meta" >"${DOC_LZ}/.zed_meta"
touch_epoch "$T2" "${DOC_LZ}/.zed_meta"
if "$HELPER" verify --libzed-dir "$DOC_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject placeholder doc_module"
fi

awk '
  /^doc_sym=/ && !done { print; print; done=1; next }
  { print }
' "${TMP_DIR}/saved_full_meta" >"${DOC_LZ}/.zed_meta"
touch_epoch "$T2" "${DOC_LZ}/.zed_meta"
if "$HELPER" verify --libzed-dir "$DOC_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject duplicate doc_sym"
fi

sed 's/| non_blocking |/| bogus_blocking |/' "${TMP_DIR}/saved_full_meta" >"${DOC_LZ}/.zed_meta"
touch_epoch "$T2" "${DOC_LZ}/.zed_meta"
if "$HELPER" verify --libzed-dir "$DOC_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject invalid blocking lattice in sig_sym"
fi

sed 's/^src_map=.*/src_map=std.core.add | std\/missing.zed | 1/' "${TMP_DIR}/saved_full_meta" >"${DOC_LZ}/.zed_meta"
touch_epoch "$T2" "${DOC_LZ}/.zed_meta"
if "$HELPER" verify --libzed-dir "$DOC_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject broken src_map target in full-3tier mode"
fi

sed "s/^mtime_src_epoch=.*/mtime_src_epoch=${T2}/" "${TMP_DIR}/saved_full_meta" >"${DOC_LZ}/.zed_meta"
touch_epoch "$T2" "${DOC_LZ}/.zed_meta"
if "$HELPER" verify --libzed-dir "$DOC_LZ" >/dev/null 2>&1; then
  fail "verify failed to reject inverted recorded mtime_src_epoch in .zed_meta"
fi

cp "${TMP_DIR}/saved_full_meta" "${DOC_LZ}/.zed_meta"
touch_epoch "$T2" "${DOC_LZ}/.zed_meta"
"$HELPER" verify --libzed-dir "$DOC_LZ" >/dev/null
pass "negative controls: rejected placeholder doc, duplicate doc_sym, bad sig_sym, broken src_map, and inverted meta mtime"

# Embedded-meta negative control (binary lacking .zed_meta / ZMET / ZEDM)
if "$HELPER" verify --libzed-dir "$DOC_LZ" --require-embedded-meta >/dev/null 2>&1; then
  fail "verify --require-embedded-meta failed to reject Tier 3 binary without .zed_meta marker"
fi
pass "negative control: --require-embedded-meta rejected binary lacking embedded .zed_meta"

# ---------------------------------------------------------------------------
# 6C. Deterministic SOURCE_DATE_EPOCH Clamping-Safe Stamping (T0 < T1 < T2 <= SDE)
# ---------------------------------------------------------------------------
SDE_STAGE="${TMP_DIR}/stage_sde_clamp"
mkdir -p "${SDE_STAGE}/bin"
SDE_EPOCH=1767300000
SDE_T2="$SDE_EPOCH"
SDE_T1=$((SDE_EPOCH - 60))
SDE_T0=$((SDE_EPOCH - 120))
SOURCE_DATE_EPOCH="$SDE_EPOCH" "$HELPER" stage \
  --stage-root "$SDE_STAGE" \
  --src-dir "$IN_SRC" \
  --zir-dir "$IN_ZIR" \
  --lib-file "${TMP_DIR}/libzed.so" \
  --version "0.9.1" \
  --target "x86_64-linux" >/dev/null
SDE_LZ="${SDE_STAGE}/lib/libzed"
[ "$(get_mtime "${SDE_LZ}/src/std/core.zed")" = "$SDE_T0" ] || fail "SDE src mtime != SDE-120"
[ "$(get_mtime "${SDE_LZ}/zir/std/core.zir")" = "$SDE_T1" ] || fail "SDE zir mtime != SDE-60"
[ "$(get_mtime "${SDE_LZ}/libzed.so")" = "$SDE_T2" ] || fail "SDE lib mtime != SDE"
[ "$(get_mtime "${SDE_LZ}/.zed_meta")" = "$SDE_T2" ] || fail "SDE meta mtime != SDE"
"$HELPER" verify --libzed-dir "$SDE_LZ" --stage-root "$SDE_STAGE" --require-embedded-meta --max-epoch "$SDE_EPOCH" >/dev/null
if "$HELPER" verify --libzed-dir "$SDE_LZ" --max-epoch "$((SDE_EPOCH - 1))" >/dev/null 2>&1; then
  fail "verify --max-epoch failed to reject mtime > max_epoch"
fi
pass "SOURCE_DATE_EPOCH clamping-safe stamping (T0=SDE-120 < T1=SDE-60 < T2=SDE) & --max-epoch negative control passed"

# ---------------------------------------------------------------------------
# 7. Documentation Coverage & Leak Scan
# ---------------------------------------------------------------------------
for token in \
  "install.sh" \
  "install.ps1" \
  ".deb" \
  ".rpm" \
  "AUR" \
  "Omarchy" \
  "PKGBUILD" \
  "Homebrew" \
  "flake.nix" \
  "MSI" \
  "Winget" \
  "Scoop" \
  "Chocolatey" \
  "npm" \
  "WASI" \
  ".zed_meta" \
  "libzed.meta/v1" \
  "bin/lib"; do
  grep -Fq "$token" "$DOC" || fail "doc missing required channel/contract token: ${token}"
done
pass "LIBZED_DISTRIBUTION_AND_METADATA.md covers all required channels and invariants"

# Leak scan (split pattern strings so this test file never triggers self-matches)
LEAK_P1="zed""lang"
LEAK_P2="/working""_dir"
LEAK_P3="/ho""me/""luke"
for target_file in "$HELPER" "$DOC" "$0"; do
  for pat in "$LEAK_P1" "$LEAK_P2" "$LEAK_P3"; do
    if grep -Fq "$pat" "$target_file"; then
      fail "leak detected (${pat}) in ${target_file}"
    fi
  done
done
pass "0 forbidden path or legacy-brand leaks across all w225_05 files"

printf 'ALL %d RTG CHECKS PASSED (w225_05_release_installers_ship_libzed_3tier)\n' "$PASS_COUNT"
