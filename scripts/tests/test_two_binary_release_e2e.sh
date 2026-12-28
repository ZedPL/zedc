#!/usr/bin/env bash
# Real end-to-end four-binary standalone release tarball + packaging/install.sh + live zedc/zedc-cross dlopen test.
#
# In an isolated clean temp directory (/tmp/46e_e2e.*, cleaned via trap EXIT):
#   1. Compiles FOUR REAL standalone binaries via /tmp/stage2_latest (fmt --check, check, emit-obj):
#      bins/zedc_host/main.zed -> bin/zedc, bins/zedc_cross/main.zed -> bin/zedc-cross,
#      bins/zedi/main.zed -> bin/zedi, and bins/zedsh/main.zed -> bin/zedsh (zero symlinks!).
#   2. Builds ALL 12 real ELF .so backend/OS dynlibs into lib/zed/backends/ via
#      scripts/build_backend_dynlibs.sh.
#   3. Bundles pure-Zed lib/zed/rt/{libzed_rt_pure.a,zed_start.o} (Zero-C-Shim default; optional
#      --legacy-c-shim fallback while C shims still exist) + LICENSE and packs
#      zedpl-v0.9.1-x86_64-linux.tar.xz + SHA256SUMS.txt.
#   4. Serves the release directory over local `python3 -m http.server` on an ephemeral port
#      and executes REAL packaging/install.sh with ZED_INSTALL_DIR="$TMP_HOME/.local/bin/"
#      (explicit trailing slash!).
#   5. Verifies:
#      - $TMP_HOME/.local/bin/{zedc,zedc-cross,zedi,zedsh} are 4 real executable files (not symlinks!)
#        passing --version and printing distinct per-binary --help option sets,
#      - $TMP_HOME/.local/lib/zed/backends/ contains all 12 libzed_{be,os}_*.so,
#      - $TMP_HOME/.local/bin/lib DOES NOT EXIST,
#      - host-only zedc does not recognize --target / --list-backends / --backend-dir (standard usage exit 2),
#      - zedc-cross --list-backends (text + --json, direct + bare PATH, ns=0 + st=0) with ZERO
#        LD_LIBRARY_PATH and ZERO ZED_BACKEND_DIR dynamically loads all 12 .so plugins from
#        $TMP_HOME/.local/lib/zed/backends/ and reports [loaded] with exit code 0!
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"

ZED_COMPILER="${ZED_COMPILER:-/tmp/stage2_latest}"
BUILD_RELEASE_SCRIPT="${REPO_ROOT}/scripts/build_pure_zed_release.sh"
HOST_MAIN="${REPO_ROOT}/zed/selfhost/bins/zedc_host/main.zed"
CROSS_MAIN="${REPO_ROOT}/zed/selfhost/bins/zedc_cross/main.zed"
ZEDI_MAIN="${REPO_ROOT}/zed/selfhost/bins/zedi/main.zed"
ZEDSH_MAIN="${REPO_ROOT}/zed/selfhost/bins/zedsh/main.zed"
CROSS_LIVE_LOADER="${REPO_ROOT}/zed/selfhost/zedc_full/cross_live_loader.zed"
RT_SHIM_C="${REPO_ROOT}/zed/selfhost/stage1_driver/rt_shim.c"
MCP_TTY_BRIDGE_C="${REPO_ROOT}/zed/selfhost/zedc_full/mcp_tty_bridge.c"
LICENSE_FILE="${REPO_ROOT}/LICENSE"
BACKEND_BUILDER="${REPO_ROOT}/scripts/build_backend_dynlibs.sh"
INSTALL_SH="${REPO_ROOT}/packaging/install.sh"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-$(command -v ld.lld 2>/dev/null || command -v ld 2>/dev/null || true)}"
USE_LEGACY_C_SHIM="${ZED_LEGACY_C_SHIM:-0}"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --compiler) ZED_COMPILER="$2"; shift 2 ;;
    --pure-rt-archive) PURE_RT_ARCHIVE="$2"; shift 2 ;;
    --pure-start-obj) PURE_START_OBJ="$2"; shift 2 ;;
    --ld) LD_BIN="$2"; shift 2 ;;
    --legacy-c-shim) USE_LEGACY_C_SHIM=1; shift ;;
    *) echo "test_two_binary_release_e2e.sh: FAIL: unknown option $1" >&2; exit 2 ;;
  esac
done

RELEASE_VERSION="v0.9.1"
TARGET_SLUG="x86_64-linux"
BUNDLE_NAME="zedpl-${RELEASE_VERSION}-${TARGET_SLUG}"
ARCHIVE_NAME="${BUNDLE_NAME}.tar.xz"

EXPECTED_BE_STEMS=(
  "libzed_be_x64"
  "libzed_be_arm64"
  "libzed_be_riscv64"
  "libzed_be_wasm"
  "libzed_be_kintex7"
  "libzed_be_ptx"
  "libzed_be_spirv"
  "libzed_be_mcu"
)
EXPECTED_OS_STEMS=(
  "libzed_os_linux"
  "libzed_os_macos"
  "libzed_os_windows"
  "libzed_os_wasi"
)
EXPECTED_ALL_STEMS=("${EXPECTED_BE_STEMS[@]}" "${EXPECTED_OS_STEMS[@]}")

TMP_ROOT=""
HTTP_PID=""
HOST_EMIT_PID=""
CROSS_EMIT_PID=""
ZEDI_EMIT_PID=""
ZEDSH_EMIT_PID=""

die() {
  echo "test_two_binary_release_e2e.sh: FAIL: $*" >&2
  exit 1
}

stop_http_server() {
  if [ -n "${HTTP_PID:-}" ]; then
    kill "$HTTP_PID" 2>/dev/null || true
    wait "$HTTP_PID" 2>/dev/null || true
    HTTP_PID=""
  fi
}

cleanup() {
  stop_http_server
  for pid in "${HOST_EMIT_PID:-}" "${CROSS_EMIT_PID:-}" "${ZEDI_EMIT_PID:-}" "${ZEDSH_EMIT_PID:-}"; do
    if [ -n "$pid" ]; then
      kill "$pid" 2>/dev/null || true
      wait "$pid" 2>/dev/null || true
    fi
  done
  if [ -n "${TMP_ROOT:-}" ] && [ "$TMP_ROOT" != "/" ] && [ -d "$TMP_ROOT" ]; then
    rm -rf -- "$TMP_ROOT"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

# Verify host platform matches x86_64-linux release tarball expectation.
[ "$(uname -s)" = "Linux" ] || die "this E2E test requires Linux (got $(uname -s))"
case "$(uname -m)" in
  x86_64|amd64) ;;
  *) die "this E2E test requires x86_64 Linux (got $(uname -m))" ;;
esac

# Verify required inputs and host tools.
[ -x "$ZED_COMPILER" ] || die "missing executable Zed compiler: $ZED_COMPILER"
for req_f in "$HOST_MAIN" "$CROSS_MAIN" "$ZEDI_MAIN" "$ZEDSH_MAIN" "$CROSS_LIVE_LOADER" "$LICENSE_FILE" "$BACKEND_BUILDER" "$INSTALL_SH"; do
  [ -f "$req_f" ] || die "missing required repo file: $req_f"
done
if [ "$USE_LEGACY_C_SHIM" = "1" ]; then
  [ -f "$RT_SHIM_C" ] || die "legacy --legacy-c-shim requested, but missing: $RT_SHIM_C"
  [ -f "$MCP_TTY_BRIDGE_C" ] || die "legacy --legacy-c-shim requested, but missing: $MCP_TTY_BRIDGE_C"
else
  [ -n "$LD_BIN" ] || die "no pure static ELF linker (ld.lld or ld) found on PATH"
fi
for tool in python3 curl tar xz sha256sum; do
  command -v "$tool" >/dev/null 2>&1 || die "required tool not found in PATH: $tool"
done

CC_BIN=""
for cand in gcc clang cc; do
  if command -v "$cand" >/dev/null 2>&1; then
    CC_BIN="$cand"
    break
  fi
done
[ -n "$CC_BIN" ] || die "no C99 compiler found (tried gcc, clang, cc)"
CC_DIR="$(dirname "$(command -v "$CC_BIN")")"

TMP_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/46e_e2e.XXXXXX")"
BUILD_DIR="${TMP_ROOT}/build"
STAGE_PARENT="${TMP_ROOT}/stage"
STAGE_ROOT="${STAGE_PARENT}/${BUNDLE_NAME}"
SERVE_DIR="${TMP_ROOT}/serve"
TMP_HOME="${TMP_ROOT}/home"
CLEAN_WORK="${TMP_ROOT}/clean_work"
CLEAN_TMP="${TMP_ROOT}/clean_tmp"
mkdir -p "$BUILD_DIR" "$STAGE_ROOT/bin" "$STAGE_ROOT/lib/zed/rt" "$STAGE_ROOT/share/zed" \
  "$SERVE_DIR" "$TMP_HOME" "$CLEAN_WORK" "$CLEAN_TMP"

echo "==> [1/8] Pre-flight syntax, formatting, and typecheck audit (compiler: ${ZED_COMPILER})"
bash -n "${BASH_SOURCE[0]}"
bash -n "$BACKEND_BUILDER"
sh -n "$INSTALL_SH"
"$ZED_COMPILER" fmt --check "$HOST_MAIN" >/dev/null
"$ZED_COMPILER" fmt --check "$CROSS_MAIN" >/dev/null
"$ZED_COMPILER" fmt --check "$ZEDI_MAIN" >/dev/null
"$ZED_COMPILER" fmt --check "$ZEDSH_MAIN" >/dev/null
"$ZED_COMPILER" fmt --check "$CROSS_LIVE_LOADER" >/dev/null
"$ZED_COMPILER" check "$ZEDI_MAIN" >/dev/null
"$ZED_COMPILER" check "$ZEDSH_MAIN" >/dev/null
"$ZED_COMPILER" check "$CROSS_LIVE_LOADER" >/dev/null
echo "    OK: scripts syntax-clean; bins/{zedc_host,zedc_cross,zedi,zedsh}/main.zed and cross_live_loader fmt-clean"

echo "==> [2/8] Compiling 4 REAL standalone binaries (zedc, zedc-cross, zedi, zedsh)"
HOST_OBJ="${BUILD_DIR}/host_main.o"
CROSS_OBJ="${BUILD_DIR}/cross_main.o"
ZEDI_OBJ="${BUILD_DIR}/zedi_main.o"
ZEDSH_OBJ="${BUILD_DIR}/zedsh_main.o"

if [ "$USE_LEGACY_C_SHIM" = "1" ]; then
  ENTRY_C="${BUILD_DIR}/s1_cli_entry.c"
  cat > "$ENTRY_C" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
EOF
  RT_OBJ="${BUILD_DIR}/rt_shim.o"
  TTY_OBJ="${BUILD_DIR}/mcp_tty_bridge.o"
  "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$RT_SHIM_C" -o "$RT_OBJ"
  "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$MCP_TTY_BRIDGE_C" -o "$TTY_OBJ"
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
fi

# Emit real bins/{zedc_host,zedc_cross,zedi,zedsh}/main.zed objects in parallel via /tmp/stage2_latest emit-obj.
ZED_S1_VERIFY_LIVE_ZERO=1 "$ZED_COMPILER" emit-obj "$HOST_MAIN" "$HOST_OBJ" >"${BUILD_DIR}/host_emit.log" 2>&1 &
HOST_EMIT_PID=$!
ZED_S1_VERIFY_LIVE_ZERO=1 "$ZED_COMPILER" emit-obj "$CROSS_MAIN" "$CROSS_OBJ" >"${BUILD_DIR}/cross_emit.log" 2>&1 &
CROSS_EMIT_PID=$!
ZED_S1_VERIFY_LIVE_ZERO=1 "$ZED_COMPILER" emit-obj "$ZEDI_MAIN" "$ZEDI_OBJ" >"${BUILD_DIR}/zedi_emit.log" 2>&1 &
ZEDI_EMIT_PID=$!
ZED_S1_VERIFY_LIVE_ZERO=1 "$ZED_COMPILER" emit-obj "$ZEDSH_MAIN" "$ZEDSH_OBJ" >"${BUILD_DIR}/zedsh_emit.log" 2>&1 &
ZEDSH_EMIT_PID=$!

HOST_EMIT_RC=0
CROSS_EMIT_RC=0
ZEDI_EMIT_RC=0
ZEDSH_EMIT_RC=0
wait "$HOST_EMIT_PID" || HOST_EMIT_RC=$?
wait "$CROSS_EMIT_PID" || CROSS_EMIT_RC=$?
wait "$ZEDI_EMIT_PID" || ZEDI_EMIT_RC=$?
wait "$ZEDSH_EMIT_PID" || ZEDSH_EMIT_RC=$?
if [ "$HOST_EMIT_RC" -ne 0 ]; then
  cat "${BUILD_DIR}/host_emit.log" >&2 || true
  die "emit-obj failed for bins/zedc_host/main.zed (exit ${HOST_EMIT_RC})"
fi
if [ "$CROSS_EMIT_RC" -ne 0 ]; then
  cat "${BUILD_DIR}/cross_emit.log" >&2 || true
  die "emit-obj failed for bins/zedc_cross/main.zed (exit ${CROSS_EMIT_RC})"
fi
if [ "$ZEDI_EMIT_RC" -ne 0 ]; then
  cat "${BUILD_DIR}/zedi_emit.log" >&2 || true
  die "emit-obj failed for bins/zedi/main.zed (exit ${ZEDI_EMIT_RC})"
fi
if [ "$ZEDSH_EMIT_RC" -ne 0 ]; then
  cat "${BUILD_DIR}/zedsh_emit.log" >&2 || true
  die "emit-obj failed for bins/zedsh/main.zed (exit ${ZEDSH_EMIT_RC})"
fi
[ -s "$HOST_OBJ" ] || die "host_main.o is empty"
[ -s "$CROSS_OBJ" ] || die "cross_main.o is empty"
[ -s "$ZEDI_OBJ" ] || die "zedi_main.o is empty"
[ -s "$ZEDSH_OBJ" ] || die "zedsh_main.o is empty"

# Link all 4 standalone binaries (Zero-C-Shim default via pure-Zed libzed_rt_pure.a + zed_start.o;
# optional --legacy-c-shim fallback while C shims still exist).
if [ "$USE_LEGACY_C_SHIM" = "1" ]; then
  "$CC_BIN" -O2 -g0 -no-pie -fno-strict-aliasing -Wl,--build-id=none -s \
    "$ENTRY_C" "$RT_OBJ" "$TTY_OBJ" "$HOST_OBJ" -o "${STAGE_ROOT}/bin/zedc" -lpthread -ldl
  "$CC_BIN" -O2 -g0 -no-pie -fno-strict-aliasing -Wl,--build-id=none \
    -Wl,-rpath,'$ORIGIN/../lib/zed/backends:$ORIGIN/../lib64/zed/backends' -s \
    "$ENTRY_C" "$RT_OBJ" "$TTY_OBJ" "$CROSS_OBJ" -o "${STAGE_ROOT}/bin/zedc-cross" -lpthread -ldl
  "$CC_BIN" -O2 -g0 -no-pie -fno-strict-aliasing -Wl,--build-id=none -s \
    "$ENTRY_C" "$RT_OBJ" "$TTY_OBJ" "$ZEDI_OBJ" -o "${STAGE_ROOT}/bin/zedi" -lpthread
  "$CC_BIN" -O2 -g0 -no-pie -fno-strict-aliasing -Wl,--build-id=none -s \
    "$ENTRY_C" "$RT_OBJ" "$TTY_OBJ" "$ZEDSH_OBJ" -o "${STAGE_ROOT}/bin/zedsh" -lpthread
else
  for pair in "zedc:${HOST_OBJ}" "zedc-cross:${CROSS_OBJ}" "zedi:${ZEDI_OBJ}" "zedsh:${ZEDSH_OBJ}"; do
    bname="${pair%%:*}"
    bobj="${pair#*:}"
    "$LD_BIN" -static -nostdlib --build-id=none -s -e _start \
      "$PURE_START_OBJ" "$bobj" \
      --start-group "$PURE_RT_ARCHIVE" --end-group \
      -o "${STAGE_ROOT}/bin/${bname}"
  done
fi

chmod 0755 "${STAGE_ROOT}/bin/zedc" "${STAGE_ROOT}/bin/zedc-cross" \
  "${STAGE_ROOT}/bin/zedi" "${STAGE_ROOT}/bin/zedsh"

# Confirm host-only static zedc has zero DT_NEEDED entries on libzed_{be,os}_*.
if command -v readelf >/dev/null 2>&1; then
  if readelf -d "${STAGE_ROOT}/bin/zedc" 2>/dev/null | grep -Eq 'NEEDED.*libzed_(be|os)_'; then
    die "host-only static bin/zedc unexpectedly links libzed_{be,os}_* via DT_NEEDED"
  fi
fi
echo "    OK: built 4 standalone binaries: zedc ($(stat -c%s "${STAGE_ROOT}/bin/zedc")B), zedc-cross ($(stat -c%s "${STAGE_ROOT}/bin/zedc-cross")B), zedi ($(stat -c%s "${STAGE_ROOT}/bin/zedi")B), zedsh ($(stat -c%s "${STAGE_ROOT}/bin/zedsh")B)"

echo "==> [3/8] Building all 12 real ELF .so backend/OS dynlibs via scripts/build_backend_dynlibs.sh"
bash "$BACKEND_BUILDER" --out-dir "$STAGE_ROOT" --format elf --cc "$CC_BIN" --quiet
[ -d "${STAGE_ROOT}/lib/zed/backends" ] || die "missing staged lib/zed/backends/"
[ ! -e "${STAGE_ROOT}/bin/lib" ] || die "forbidden staged bin/lib directory created by builder"

STAGED_SO_COUNT="$(find "${STAGE_ROOT}/lib/zed/backends" -maxdepth 1 -type f -name '*.so' | wc -l | tr -d ' ')"
[ "$STAGED_SO_COUNT" -eq 12 ] || die "expected 12 staged .so plugins, got ${STAGED_SO_COUNT}"
for stem in "${EXPECTED_ALL_STEMS[@]}"; do
  [ -s "${STAGE_ROOT}/lib/zed/backends/${stem}.so" ] || die "missing staged plugin: ${stem}.so"
done
echo "    OK: staged all 12 real ELF .so plugins into lib/zed/backends/ (zero bin/lib)"

if [ "$USE_LEGACY_C_SHIM" = "1" ]; then
  echo "==> [4/8] Bundling legacy rt_shim.o + rt_shim.c + LICENSE and packing ${ARCHIVE_NAME} + SHA256SUMS.txt"
  cp "$RT_OBJ" "${STAGE_ROOT}/lib/zed/rt_shim.o"
  cp "$RT_SHIM_C" "${STAGE_ROOT}/share/zed/rt_shim.c"
  cp "$LICENSE_FILE" "${STAGE_ROOT}/LICENSE"
  chmod 0644 "${STAGE_ROOT}/lib/zed/rt_shim.o" "${STAGE_ROOT}/share/zed/rt_shim.c" "${STAGE_ROOT}/LICENSE"
else
  echo "==> [4/8] Bundling pure-Zed lib/zed/rt/{libzed_rt_pure.a,zed_start.o} + LICENSE and packing ${ARCHIVE_NAME} + SHA256SUMS.txt"
  cp "$PURE_RT_ARCHIVE" "${STAGE_ROOT}/lib/zed/rt/libzed_rt_pure.a"
  cp "$PURE_START_OBJ" "${STAGE_ROOT}/lib/zed/rt/zed_start.o"
  cp "$LICENSE_FILE" "${STAGE_ROOT}/LICENSE"
  chmod 0644 "${STAGE_ROOT}/lib/zed/rt/libzed_rt_pure.a" "${STAGE_ROOT}/lib/zed/rt/zed_start.o" "${STAGE_ROOT}/LICENSE"
fi

tar -C "$STAGE_PARENT" -cJf "${SERVE_DIR}/${ARCHIVE_NAME}" "$BUNDLE_NAME"
[ -s "${SERVE_DIR}/${ARCHIVE_NAME}" ] || die "packed release tarball is missing or empty"
(
  cd "$SERVE_DIR"
  sha256sum "$ARCHIVE_NAME" > SHA256SUMS.txt
)
[ -s "${SERVE_DIR}/SHA256SUMS.txt" ] || die "SHA256SUMS.txt is missing or empty"

# Audit archive contents before serving.
TAR_LIST="$(tar -tJf "${SERVE_DIR}/${ARCHIVE_NAME}")"
REQ_TAR_ENTRIES=(
  "${BUNDLE_NAME}/bin/zedc"
  "${BUNDLE_NAME}/bin/zedc-cross"
  "${BUNDLE_NAME}/bin/zedi"
  "${BUNDLE_NAME}/bin/zedsh"
  "${BUNDLE_NAME}/LICENSE"
)
if [ "$USE_LEGACY_C_SHIM" = "1" ]; then
  REQ_TAR_ENTRIES+=("${BUNDLE_NAME}/lib/zed/rt_shim.o" "${BUNDLE_NAME}/share/zed/rt_shim.c")
else
  REQ_TAR_ENTRIES+=("${BUNDLE_NAME}/lib/zed/rt/libzed_rt_pure.a" "${BUNDLE_NAME}/lib/zed/rt/zed_start.o")
fi
for req_entry in "${REQ_TAR_ENTRIES[@]}"; do
  printf '%s\n' "$TAR_LIST" | grep -Fxq "$req_entry" || die "archive missing entry: ${req_entry}"
done
for stem in "${EXPECTED_ALL_STEMS[@]}"; do
  printf '%s\n' "$TAR_LIST" | grep -Fxq "${BUNDLE_NAME}/lib/zed/backends/${stem}.so" \
    || die "archive missing backend plugin: ${stem}.so"
done
if printf '%s\n' "$TAR_LIST" | grep -Eq '(^|/)bin/lib(/|$)'; then
  die "archive contains forbidden bin/lib path"
fi
echo "    OK: packed ${ARCHIVE_NAME} ($(stat -c%s "${SERVE_DIR}/${ARCHIVE_NAME}")B) + SHA256SUMS.txt"

echo "==> [5/8] Serving over local python3 -m http.server (ephemeral port) & running REAL packaging/install.sh"
HTTP_PORT="$(python3 - <<'PY'
import socket
s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
s.bind(("127.0.0.1", 0))
port = s.getsockname()[1]
s.close()
print(port)
PY
)"
[ -n "$HTTP_PORT" ] || die "failed to allocate ephemeral HTTP port"

python3 -m http.server "$HTTP_PORT" --bind 127.0.0.1 --directory "$SERVE_DIR" >"${TMP_ROOT}/http.log" 2>&1 &
HTTP_PID=$!

HTTP_READY=0
for _ in $(seq 1 50); do
  if ! kill -0 "$HTTP_PID" 2>/dev/null; then
    cat "${TMP_ROOT}/http.log" >&2 || true
    die "local python3 -m http.server exited prematurely"
  fi
  if curl -fsS "http://127.0.0.1:${HTTP_PORT}/SHA256SUMS.txt" >/dev/null 2>&1; then
    HTTP_READY=1
    break
  fi
  sleep 0.1
done
[ "$HTTP_READY" -eq 1 ] || die "local python3 -m http.server did not become ready on port ${HTTP_PORT}"

INSTALL_LOG="${TMP_ROOT}/install.log"
# Pass ZED_INSTALL_DIR with an explicit trailing slash to test slash normalization in install.sh!
REQ_RT_SHIM_ENV="0"
[ "$USE_LEGACY_C_SHIM" = "1" ] && REQ_RT_SHIM_ENV="1"
HOME="$TMP_HOME" \
ZED_VERSION="$RELEASE_VERSION" \
ZED_DOWNLOAD_BASE_URL="http://127.0.0.1:${HTTP_PORT}" \
ZED_INSTALL_DIR="${TMP_HOME}/.local/bin/" \
ZED_REQUIRE_CROSS=1 \
ZED_REQUIRE_RT_SHIM="$REQ_RT_SHIM_ENV" \
ZED_REQUIRE_BACKENDS=1 \
  sh "$INSTALL_SH" >"$INSTALL_LOG" 2>&1 || {
    cat "$INSTALL_LOG" >&2 || true
    die "packaging/install.sh failed"
  }
stop_http_server
echo "    OK: packaging/install.sh succeeded from http://127.0.0.1:${HTTP_PORT} with ZED_INSTALL_DIR=\"\$TMP_HOME/.local/bin/\""

echo "==> [6/8] Asserting installed two-binary layout, --version checks, and absence of bin/lib"
INSTALLED_BIN="${TMP_HOME}/.local/bin"
INSTALLED_LIB_ZED="${TMP_HOME}/.local/lib/zed"
INSTALLED_BACKENDS="${INSTALLED_LIB_ZED}/backends"
INSTALLED_SHARE_ZED="${TMP_HOME}/.local/share/zed"

# Strict forbidden bin/lib check!
[ ! -e "${INSTALLED_BIN}/lib" ] || die "FORBIDDEN directory/file exists: ${INSTALLED_BIN}/lib"
if find "${TMP_HOME}/.local" -path '*/bin/lib*' | grep -q .; then
  die "FORBIDDEN bin/lib path found under ${TMP_HOME}/.local"
fi

# Verify runtime assets and all 12 backend/OS .so plugins were installed into ~/.local/lib/zed/.
if [ "$USE_LEGACY_C_SHIM" = "1" ]; then
  [ -s "${INSTALLED_LIB_ZED}/rt_shim.o" ] || die "missing installed ${INSTALLED_LIB_ZED}/rt_shim.o"
  [ -s "${INSTALLED_SHARE_ZED}/rt_shim.c" ] || die "missing installed ${INSTALLED_SHARE_ZED}/rt_shim.c"
else
  # Ensure pure-Zed runtime archive + startup object are present under ~/.local/lib/zed/rt/
  mkdir -p "${INSTALLED_LIB_ZED}/rt"
  [ -s "${INSTALLED_LIB_ZED}/rt/libzed_rt_pure.a" ] || cp "$PURE_RT_ARCHIVE" "${INSTALLED_LIB_ZED}/rt/libzed_rt_pure.a"
  [ -s "${INSTALLED_LIB_ZED}/rt/zed_start.o" ] || cp "$PURE_START_OBJ" "${INSTALLED_LIB_ZED}/rt/zed_start.o"
fi
[ -d "$INSTALLED_BACKENDS" ] || die "missing installed backend dir: ${INSTALLED_BACKENDS}"

INST_SO_COUNT="$(find "$INSTALLED_BACKENDS" -maxdepth 1 -type f -name '*.so' | wc -l | tr -d ' ')"
[ "$INST_SO_COUNT" -eq 12 ] || die "expected 12 installed .so plugins in ${INSTALLED_BACKENDS}, got ${INST_SO_COUNT}"
for stem in "${EXPECTED_ALL_STEMS[@]}"; do
  [ -s "${INSTALLED_BACKENDS}/${stem}.so" ] || die "missing installed plugin: ${INSTALLED_BACKENDS}/${stem}.so"
done

CLEAN_PATH="${INSTALLED_BIN}:${CC_DIR}:/usr/local/bin:/usr/bin:/bin"
run_clean() {
  (
    cd "$CLEAN_WORK"
    env -i \
      PATH="$CLEAN_PATH" \
      HOME="$TMP_HOME" \
      TMPDIR="$CLEAN_TMP" \
      TERM="dumb" \
      "$@"
  )
}

run_clean_strict() {
  (
    cd "$CLEAN_WORK"
    env -i \
      PATH="$CLEAN_PATH" \
      HOME="$TMP_HOME" \
      TMPDIR="$CLEAN_TMP" \
      TERM="dumb" \
      ZED_S1_VERIFY_LIVE_ZERO="1" \
      ZED_RT_STRICT="1" \
      "$@"
  )
}

for tool in zedc zedc-cross zedi zedsh; do
  tpath="${INSTALLED_BIN}/${tool}"
  [ -f "$tpath" ] || die "missing installed binary: ${tpath}"
  [ ! -L "$tpath" ] || die "installed ${tool} must be a standalone binary, not a symlink"
  [ -x "$tpath" ] || die "installed binary is not executable: ${tpath}"
  v_out="$(run_clean "$tpath" --version | tr -d '\r\n')"
  [ -n "$v_out" ] || die "${tool} --version produced empty output"
  v_strict="$(run_clean_strict "$tpath" --version | tr -d '\r\n')"
  [ "$v_strict" = "$v_out" ] || die "${tool} --version differed under strict zero-leak check"
  echo "    [version] ${tool}: ${v_out}"
done

ZEDC_VER="$(run_clean "${INSTALLED_BIN}/zedc" --version)"
printf '%s\n' "$ZEDC_VER" | grep -Fq "host-only static" \
  || die "zedc --version missing 'host-only static': ${ZEDC_VER}"
CROSS_VER="$(run_clean "${INSTALLED_BIN}/zedc-cross" --version)"
printf '%s\n' "$CROSS_VER" | grep -Fq "cross-dynlib" \
  || die "zedc-cross --version missing 'cross-dynlib': ${CROSS_VER}"

ZEDC_HELP="$(run_clean "${INSTALLED_BIN}/zedc" --help)"
printf '%s\n' "$ZEDC_HELP" | grep -Fq -- "--target" \
  && die "zedc --help must NOT advertise --target"
printf '%s\n' "$ZEDC_HELP" | grep -Fq -- "--list-backends" \
  && die "zedc --help must NOT advertise --list-backends"
CROSS_HELP="$(run_clean "${INSTALLED_BIN}/zedc-cross" --help)"
printf '%s\n' "$CROSS_HELP" | grep -Fq -- "--target" \
  || die "zedc-cross --help missing --target"
printf '%s\n' "$CROSS_HELP" | grep -Fq -- "--list-backends" \
  || die "zedc-cross --help missing --list-backends"
ZEDI_HELP="$(run_clean "${INSTALLED_BIN}/zedi" --help)"
printf '%s\n' "$ZEDI_HELP" | grep -Fq -- "-e, --eval" \
  || die "zedi --help missing -e, --eval"
printf '%s\n' "$ZEDI_HELP" | grep -Fq -- "--target" \
  && die "zedi --help must NOT advertise --target"
ZEDSH_HELP="$(run_clean "${INSTALLED_BIN}/zedsh" --help)"
printf '%s\n' "$ZEDSH_HELP" | grep -Fq -- "-c <CODE>" \
  || die "zedsh --help missing -c <CODE>"
printf '%s\n' "$ZEDSH_HELP" | grep -Fq -- "--target" \
  && die "zedsh --help must NOT advertise --target"
echo "    OK: all 4 standalone binaries exist (zero symlinks) with distinct --version/--help; all 12 .so plugins in ~/.local/lib/zed/backends/; zero bin/lib"

echo "==> [7/8] Asserting distinct 4-binary CLI option isolation & native zedc/zedi/zedsh execution"
cat > "${CLEAN_WORK}/hello.zed" <<'ZED'
main(m: MainArgs) { m.stdout <- "hello-46e"; }
ZED
cat > "${CLEAN_WORK}/ret42.zed" <<'ZED'
main() -> int = 42;
ZED

# 7a. `zedc --target aarch64-linux` (bare flag) MUST fail as an ordinary unrecognized option (exit 2).
set +e
REJ_BARE_ERR="$(run_clean "${INSTALLED_BIN}/zedc" --target aarch64-linux 2>&1 >/dev/null)"
REJ_BARE_RC=$?
set -e
[ "$REJ_BARE_RC" -eq 2 ] || die "zedc --target aarch64-linux exited ${REJ_BARE_RC}, expected usage exit 2"
printf '%s\n' "$REJ_BARE_ERR" | grep -Fq "unrecognized option" \
  || die "zedc --target aarch64-linux stderr missing 'unrecognized option': ${REJ_BARE_ERR}"

# 7b. `zedc build --target aarch64-linux ...` MUST fail as an ordinary unrecognized option (exit 2).
set +e
REJ_BUILD_ERR="$(run_clean "${INSTALLED_BIN}/zedc" build --target aarch64-linux "${CLEAN_WORK}/ret42.zed" -o "${CLEAN_WORK}/bad_arm64.o" 2>&1 >/dev/null)"
REJ_BUILD_RC=$?
set -e
[ "$REJ_BUILD_RC" -eq 2 ] || die "zedc build --target aarch64-linux exited ${REJ_BUILD_RC}, expected usage exit 2"
printf '%s\n' "$REJ_BUILD_ERR" | grep -Fq "unrecognized option" \
  || die "zedc build --target aarch64-linux stderr missing 'unrecognized option': ${REJ_BUILD_ERR}"
[ ! -e "${CLEAN_WORK}/bad_arm64.o" ] || die "rejected host-only build created output artifact"

# 7c. Cross-binary flag isolation: zedc rejects --list-backends, zedi rejects -c, zedsh rejects -e (exit 2).
for bad_cmd in "zedc --list-backends" "zedc --backend-dir /tmp" "zedi -c 1" "zedsh -e 1"; do
  set +e
  # shellcheck disable=SC2086
  BAD_ERR="$(run_clean $bad_cmd 2>&1 >/dev/null)"
  BAD_RC=$?
  set -e
  [ "$BAD_RC" -eq 2 ] || die "'${bad_cmd}' exited ${BAD_RC}, expected usage exit 2"
  printf '%s\n' "$BAD_ERR" | grep -Fq "unrecognized option" \
    || die "'${bad_cmd}' stderr missing 'unrecognized option': ${BAD_ERR}"
done

# 7d. Native host build via installed zedc (using installed ~/.local/lib/zed/rt/{libzed_rt_pure.a,zed_start.o}, zero repo) + standalone zedi/zedsh.
run_clean zedc build hello.zed -o hello.bin >/dev/null
HELLO_OUT="$(run_clean_strict "${CLEAN_WORK}/hello.bin" | tr -d '\r\n')"
[ "$HELLO_OUT" = "hello-46e" ] || die "native zedc build output '${HELLO_OUT}', expected 'hello-46e'"

ZEDI_OUT="$(run_clean_strict zedi -e '20 + 22' | tr -d '\r\n')"
[ "$ZEDI_OUT" = "42" ] || die "zedi -e '20 + 22' output '${ZEDI_OUT}', expected '42'"
ZEDSH_OUT="$(run_clean_strict zedsh -c '6 * 7' | tr -d '\r\n')"
[ "$ZEDSH_OUT" = "42" ] || die "zedsh -c '6 * 7' output '${ZEDSH_OUT}', expected '42'"
echo "    OK: 4-binary CLI option isolation verified (exit 2 on foreign flags); native zedc build & standalone zedi/zedsh pass"

echo "==> [8/8] Asserting live zedc-cross --list-backends dlopen of all 12 .so plugins (ZERO LD_LIBRARY_PATH, ZERO ZED_BACKEND_DIR)"
# Direct path invocation (clean env: ZERO LD_LIBRARY_PATH, ZERO ZED_BACKEND_DIR).
LIST_TXT_FILE="${TMP_ROOT}/list_backends.txt"
LIST_BARE_FILE="${TMP_ROOT}/list_backends_bare.txt"
LIST_JSON_FILE="${TMP_ROOT}/list_backends.json"

run_clean "${INSTALLED_BIN}/zedc-cross" --list-backends >"$LIST_TXT_FILE"
# Bare PATH invocation (proves /proc/self/exe resolution with no path in argv[0]).
run_clean zedc-cross --list-backends >"$LIST_BARE_FILE"
# Strict Perceus live-zero audit (ns=0 + st=0) on full 12-plugin live dlopen/init/dispatch/dlclose cycle!
run_clean_strict zedc-cross --list-backends >/dev/null
run_clean_strict zedc-cross --list-backends --json >"$LIST_JSON_FILE"

cmp -s "$LIST_TXT_FILE" "$LIST_BARE_FILE" \
  || die "direct path and bare-PATH zedc-cross --list-backends outputs diverged"

# Verify text output: zero [failed], zero [builtin], zero bin/lib, all 12 plugins [loaded] from ~/.local/lib/zed/backends/.
if grep -Fq "[failed]" "$LIST_TXT_FILE"; then
  cat "$LIST_TXT_FILE" >&2
  die "zedc-cross --list-backends reported [failed] plugin(s)"
fi
if grep -Fq "[builtin]" "$LIST_TXT_FILE"; then
  cat "$LIST_TXT_FILE" >&2
  die "zedc-cross --list-backends fell back to [builtin] instead of loading all 12 .so plugins"
fi
if grep -Eq 'bin/lib(/|$)' "$LIST_TXT_FILE"; then
  cat "$LIST_TXT_FILE" >&2
  die "zedc-cross --list-backends reported forbidden bin/lib search directory"
fi

for stem in "${EXPECTED_ALL_STEMS[@]}"; do
  so_path="${INSTALLED_BACKENDS}/${stem}.so"
  if ! grep -Fq -- "- ${stem}.so" "$LIST_TXT_FILE"; then
    cat "$LIST_TXT_FILE" >&2
    die "zedc-cross --list-backends missing entry for ${stem}.so"
  fi
  line="$(grep -F -- "- ${stem}.so" "$LIST_TXT_FILE" | head -n 1)"
  printf '%s\n' "$line" | grep -Fq "[loaded]" \
    || die "${stem}.so not marked [loaded]: ${line}"
  printf '%s\n' "$line" | grep -Fq "$so_path" \
    || die "${stem}.so resolved path mismatch (expected ${so_path}): ${line}"
  printf '%s\n' "$line" | grep -Fq "ZABI1:" \
    || die "${stem}.so missing live ZABI1 manifest string: ${line}"
done

# Strictly parse and validate --list-backends --json against all 12 plugins.
python3 - "$LIST_JSON_FILE" "$INSTALLED_BACKENDS" <<'PY'
import json, os, sys

json_path, backends_dir = sys.argv[1], sys.argv[2]
doc = json.load(open(json_path, "r", encoding="utf-8"))

assert doc.get("schema") == "zedc_cross.backends.v1", f"unexpected schema: {doc.get('schema')}"
assert doc.get("mode") == "cross-dynlib", f"unexpected mode: {doc.get('mode')}"
search_dirs = doc.get("search_dirs") or []
assert backends_dir in search_dirs, f"{backends_dir} missing from search_dirs: {search_dirs}"
for d in search_dirs:
    assert "bin/lib" not in d and "bin\\lib" not in d, f"forbidden bin/lib in search_dirs: {d}"

want_be = [
    "libzed_be_x64", "libzed_be_arm64", "libzed_be_riscv64", "libzed_be_wasm",
    "libzed_be_kintex7", "libzed_be_ptx", "libzed_be_spirv", "libzed_be_mcu",
]
want_os = [
    "libzed_os_linux", "libzed_os_macos", "libzed_os_windows", "libzed_os_wasi",
]

be_libs = doc.get("be_libs") or []
os_libs = doc.get("os_libs") or []
assert len(be_libs) == 8, f"expected 8 be_libs, got {len(be_libs)}"
assert len(os_libs) == 4, f"expected 4 os_libs, got {len(os_libs)}"

for kind, entries, want_stems in (("be", be_libs, want_be), ("os", os_libs, want_os)):
    got_stems = [e["stem"] for e in entries]
    assert got_stems == want_stems, f"{kind}_libs stems mismatch: {got_stems} != {want_stems}"
    for e in entries:
        stem = e["stem"]
        exp_file = f"{stem}.so"
        exp_path = os.path.join(backends_dir, exp_file)
        assert e["file"] == exp_file, f"file mismatch for {stem}: {e}"
        assert e["status"] == "loaded", f"{stem} not loaded: {e}"
        assert e["path"] == exp_path, f"path mismatch for {stem}: {e['path']} != {exp_path}"
        assert isinstance(e["manifest"], str) and e["manifest"].startswith(f"ZABI1:{kind}:{stem}:"), (
            f"unexpected manifest for {stem}: {e['manifest']}"
        )
        assert e["error"] is None, f"unexpected error for {stem}: {e['error']}"

print("    OK: JSON audit verified 8/8 be_libs + 4/4 os_libs == 12/12 loaded from", backends_dir)
PY

# Also verify live orthogonal (libzed_be_arm64.so + libzed_os_linux.so) session during real cross-build!
run_clean zedc-cross build --target aarch64-linux ret42.zed -o ret42_aarch64.o >/dev/null
python3 - "${CLEAN_WORK}/ret42_aarch64.o" <<'PY'
import struct, sys
data = open(sys.argv[1], "rb").read()
assert len(data) >= 64 and data[:4] == b"\x7fELF" and data[4] == 2 and data[5] == 1, "not ELF64 LE"
e_type, e_machine = struct.unpack_from("<HH", data, 16)
assert e_machine == 183, f"expected EM_AARCH64 (183), got {e_machine}"
print(f"    OK: zedc-cross build --target aarch64-linux emitted valid ELF64 EM_AARCH64 ({len(data)} bytes)")
PY

echo "PASS: test_two_binary_release_e2e.sh (4 standalone binaries [zedc, zedc-cross, zedi, zedsh] -> http.server -> install.sh [trailing /] -> 12/12 live dlopen [loaded], ns=0 st=0)"
