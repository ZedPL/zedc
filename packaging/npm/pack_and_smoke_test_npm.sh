#!/usr/bin/env bash
# Single source of truth for building, packing (.tgz preserving 0755 permissions),
# and pre-publish smoke testing @zedpl/cli + 6 platform npm packages (P1 & P14).
#
# Usage:
#   packaging/npm/pack_and_smoke_test_npm.sh <tag> <extracted_binaries_dir> <out_npm_dir> <out_tarballs_dir> \
#     [--require-pure-rt] [--require-cross] [--require-backends] [--require-libzed]
set -euo pipefail

die() {
  echo "pack_and_smoke_test_npm: ERROR: $*" >&2
  exit 1
}

REQUIRE_PURE_RT="${ZED_REQUIRE_PURE_RT:-0}"
REQUIRE_CROSS="${ZED_REQUIRE_CROSS:-0}"
REQUIRE_BACKENDS="${ZED_REQUIRE_BACKENDS:-0}"
REQUIRE_LIBZED="${ZED_REQUIRE_LIBZED:-0}"
POSITIONAL=()
while [ $# -gt 0 ]; do
  case "$1" in
    --require-pure-rt) REQUIRE_PURE_RT=1; shift ;;
    --require-rt-shim) shift ;; # deprecated compat flag (no-op after Zero-C-Shim cutover)
    --require-cross) REQUIRE_CROSS=1; shift ;;
    --require-backends) REQUIRE_BACKENDS=1; shift ;;
    --require-libzed) REQUIRE_LIBZED=1; shift ;;
    *) POSITIONAL+=("$1"); shift ;;
  esac
done

[ "${#POSITIONAL[@]}" -eq 4 ] || die "Usage: $0 <tag> <extracted_binaries_dir> <out_npm_dir> <out_tarballs_dir> [--require-pure-rt] [--require-cross] [--require-backends] [--require-libzed]"

TAG_NAME="${POSITIONAL[0]}"
BINARIES_ROOT="${POSITIONAL[1]}"
OUT_NPM_DIR="${POSITIONAL[2]}"
OUT_TARBALLS_DIR="${POSITIONAL[3]}"

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"

BUILD_ARGS=("$TAG_NAME" "$BINARIES_ROOT" "$OUT_NPM_DIR")
if [ "$REQUIRE_PURE_RT" = "1" ]; then
  BUILD_ARGS+=(--require-pure-rt)
fi
if [ "$REQUIRE_CROSS" = "1" ]; then
  BUILD_ARGS+=(--require-cross)
fi
if [ "$REQUIRE_BACKENDS" = "1" ]; then
  BUILD_ARGS+=(--require-backends)
fi
if [ "$REQUIRE_LIBZED" = "1" ]; then
  BUILD_ARGS+=(--require-libzed)
fi
node "$REPO_ROOT/packaging/npm/build_npm_packages.mjs" "${BUILD_ARGS[@]}"

mkdir -p "${OUT_TARBALLS_DIR}/platforms" "${OUT_TARBALLS_DIR}/cli"
OUT_TARBALLS_ABS="$(cd "$OUT_TARBALLS_DIR" && pwd)"

shopt -s nullglob
PLAT_DIRS=("${OUT_NPM_DIR}"/pkg-*)
[ ${#PLAT_DIRS[@]} -gt 0 ] || die "no platform package directories generated under ${OUT_NPM_DIR}"

for pkg_dir in "${PLAT_DIRS[@]}"; do
  (cd "$pkg_dir" && npm pack --pack-destination "${OUT_TARBALLS_ABS}/platforms")
done
(cd "${OUT_NPM_DIR}/cli" && npm pack --pack-destination "${OUT_TARBALLS_ABS}/cli")

ls -lh "${OUT_TARBALLS_ABS}/platforms" "${OUT_TARBALLS_ABS}/cli"

HOST_OS="$(uname -s)"
HOST_ARCH="$(uname -m)"
case "$HOST_OS" in
  Linux)  NPM_OS="linux"; HOST_OS_TAG="linux"; HOST_DYLIB_EXT=".so" ;;
  Darwin) NPM_OS="darwin"; HOST_OS_TAG="macos"; HOST_DYLIB_EXT=".dylib" ;;
  *)      die "unsupported host OS for npm tarball smoke test: ${HOST_OS}" ;;
esac
case "$HOST_ARCH" in
  x86_64|amd64)   NPM_ARCH="x64"; HOST_ARCH_TAG="x86_64" ;;
  aarch64|arm64)  NPM_ARCH="arm64"; HOST_ARCH_TAG="aarch64" ;;
  *)              die "unsupported host arch for npm tarball smoke test: ${HOST_ARCH}" ;;
esac
HOST_BIN_DIR="${BINARIES_ROOT}/${HOST_ARCH_TAG}-${HOST_OS_TAG}"

CLI_TGZ_LIST=("${OUT_TARBALLS_ABS}/cli"/zedpl-cli-*.tgz)
HOST_TGZ_LIST=("${OUT_TARBALLS_ABS}/platforms"/zedpl-cli-"${NPM_OS}"-"${NPM_ARCH}"-*.tgz)
[ ${#CLI_TGZ_LIST[@]} -ge 1 ] || die "packed @zedpl/cli tarball not found in ${OUT_TARBALLS_ABS}/cli"
[ ${#HOST_TGZ_LIST[@]} -ge 1 ] || die "packed host platform tarball (${NPM_OS}-${NPM_ARCH}) not found in ${OUT_TARBALLS_ABS}/platforms"

CLI_TGZ="${CLI_TGZ_LIST[0]}"
HOST_TGZ="${HOST_TGZ_LIST[0]}"

CANONICAL_BACKEND_STEMS=(
  libzed_be_x64
  libzed_be_arm64
  libzed_be_riscv64
  libzed_be_wasm
  libzed_be_kintex7
  libzed_be_ptx
  libzed_be_spirv
  libzed_be_mcu
  libzed_os_linux
  libzed_os_macos
  libzed_os_windows
  libzed_os_wasi
)

# Verify zero forbidden package/bin/lib or package/bin/lib64 entries across ALL 6 packed platform tarballs.
for plat_tgz in "${OUT_TARBALLS_ABS}/platforms"/*.tgz; do
  if tar -tzf "$plat_tgz" | grep -Eq '^package/bin/lib(64)?(/|$)'; then
    die "forbidden package/bin/lib or package/bin/lib64 path present in ${plat_tgz}"
  fi
done

# Verify 0755 execute permission bits are preserved in the packed platform tarball.
TAR_LISTING="$(tar -tvzf "$HOST_TGZ")"
CHECK_BINS=(zedc zedi zedsh)
CHECK_CROSS=0
if [ "$REQUIRE_CROSS" = "1" ] || [ -e "${HOST_BIN_DIR}/bin/zedc-cross" ]; then
  CHECK_CROSS=1
  CHECK_BINS=(zedc zedc-cross zedi zedsh)
fi
for bin in "${CHECK_BINS[@]}"; do
  if ! printf '%s\n' "$TAR_LISTING" | grep -Eq "^-rwxr-xr-x .*package/bin/${bin}$"; then
    die "expected 0755 executable mode for package/bin/${bin} in ${HOST_TGZ}"
  fi
done

CHECK_PURE_RT=0
if [ "$REQUIRE_PURE_RT" = "1" ] || [ -s "${HOST_BIN_DIR}/lib/zed/rt/libzed_rt_pure.a" ] || [ -s "${HOST_BIN_DIR}/lib/zed/rt/zed_start.o" ]; then
  CHECK_PURE_RT=1
  if ! printf '%s\n' "$TAR_LISTING" | grep -Eq "package/lib/zed/rt/libzed_rt_pure\.a$"; then
    die "expected package/lib/zed/rt/libzed_rt_pure.a in ${HOST_TGZ}"
  fi
  if ! printf '%s\n' "$TAR_LISTING" | grep -Eq "package/lib/zed/rt/zed_start\.o$"; then
    die "expected package/lib/zed/rt/zed_start.o in ${HOST_TGZ}"
  fi
fi

CHECK_BACKENDS=0
HOST_BACKENDS=("${HOST_BIN_DIR}/lib/zed/backends"/libzed_*)
if [ "$REQUIRE_BACKENDS" = "1" ] || [ "${#HOST_BACKENDS[@]}" -gt 0 ]; then
  CHECK_BACKENDS=1
  if ! printf '%s\n' "$TAR_LISTING" | grep -Eq "^-rwxr-xr-x .*package/lib/zed/backends/libzed_"; then
    die "expected 0755 package/lib/zed/backends/libzed_* in ${HOST_TGZ}"
  fi
  if [ "$REQUIRE_BACKENDS" = "1" ]; then
    for stem in "${CANONICAL_BACKEND_STEMS[@]}"; do
      if ! printf '%s\n' "$TAR_LISTING" | grep -Eq "^-rwxr-xr-x .*package/lib/zed/backends/${stem}\\${HOST_DYLIB_EXT}$"; then
        die "expected 0755 package/lib/zed/backends/${stem}${HOST_DYLIB_EXT} in ${HOST_TGZ}"
      fi
    done
  fi
fi

CHECK_LIBZED=0
if [ "$REQUIRE_LIBZED" = "1" ] || [ -d "${HOST_BIN_DIR}/lib/libzed" ]; then
  CHECK_LIBZED=1
  if ! printf '%s\n' "$TAR_LISTING" | grep -Eq "package/lib/libzed/\\.zed_meta$"; then
    die "expected package/lib/libzed/.zed_meta in ${HOST_TGZ}"
  fi
  if ! printf '%s\n' "$TAR_LISTING" | grep -Eq "^-rwxr-xr-x .*package/lib/libzed/libzed\\${HOST_DYLIB_EXT}$"; then
    die "expected 0755 package/lib/libzed/libzed${HOST_DYLIB_EXT} in ${HOST_TGZ}"
  fi
  if ! printf '%s\n' "$TAR_LISTING" | grep -Eq "package/scripts/stamp_libzed\\.cjs$"; then
    die "expected package/scripts/stamp_libzed.cjs in ${HOST_TGZ}"
  fi
fi

SMOKE_DIR="$(mktemp -d)"
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'rm -rf "$SMOKE_DIR"' EXIT

npm --prefix "$SMOKE_DIR" install --no-audit --no-fund --omit=optional "$HOST_TGZ" "$CLI_TGZ"
"$SMOKE_DIR/node_modules/.bin/zedc" --version
if [ "$CHECK_CROSS" -eq 1 ]; then
  "$SMOKE_DIR/node_modules/.bin/zedc-cross" --version
fi
"$SMOKE_DIR/node_modules/.bin/zedi" --version
"$SMOKE_DIR/node_modules/.bin/zedsh" --version
HOST_PKG_DIR="${SMOKE_DIR}/node_modules/@zedpl/cli-${NPM_OS}-${NPM_ARCH}"
[ ! -e "${HOST_PKG_DIR}/bin/lib" ] || die "installed npm package contains forbidden bin/lib"
[ ! -e "${HOST_PKG_DIR}/bin/lib64" ] || die "installed npm package contains forbidden bin/lib64"
if [ "$CHECK_PURE_RT" -eq 1 ]; then
  [ -s "${HOST_PKG_DIR}/lib/zed/rt/libzed_rt_pure.a" ] || die "installed npm package missing lib/zed/rt/libzed_rt_pure.a"
  [ -s "${HOST_PKG_DIR}/lib/zed/rt/zed_start.o" ] || die "installed npm package missing lib/zed/rt/zed_start.o"
  # If installed zedc is a real native binary (not a mock shell script), smoke-test native build.
  if [ "$(head -c 2 "${HOST_PKG_DIR}/bin/zedc" 2>/dev/null || true)" != "#!" ]; then
    WORK_DIR="${SMOKE_DIR}/work"
    mkdir -p "$WORK_DIR"
    printf 'main(m: MainArgs) { m.stdout <- "hello"; }\n' > "${WORK_DIR}/one.zed"
    (cd "$WORK_DIR" && "$SMOKE_DIR/node_modules/.bin/zedc" build one.zed -o one.bin)
    BUILD_OUT="$("${WORK_DIR}/one.bin" | tr -d '\r\n')"
    [ "$BUILD_OUT" = "hello" ] || die "npm-installed zedc build output mismatch: expected 'hello', got '${BUILD_OUT}'"
  fi
fi
if [ "$CHECK_BACKENDS" -eq 1 ]; then
  INSTALLED_BACKENDS=("${HOST_PKG_DIR}/lib/zed/backends"/libzed_*)
  [ "${#INSTALLED_BACKENDS[@]}" -gt 0 ] || die "installed npm package missing lib/zed/backends/libzed_*"
  for be in "${INSTALLED_BACKENDS[@]}"; do
    [ -s "$be" ] || [ -L "$be" ] || die "installed npm package has empty backend dynlib: ${be}"
  done
  if [ "$REQUIRE_BACKENDS" = "1" ]; then
    for stem in "${CANONICAL_BACKEND_STEMS[@]}"; do
      [ -s "${HOST_PKG_DIR}/lib/zed/backends/${stem}${HOST_DYLIB_EXT}" ] \
        || die "installed npm package missing canonical backend dynlib: ${stem}${HOST_DYLIB_EXT}"
    done
  fi
fi
if [ "$CHECK_LIBZED" -eq 1 ]; then
  sh "${REPO_ROOT}/scripts/package_libzed_3tier.sh" verify \
    --libzed-dir "${HOST_PKG_DIR}/lib/libzed" \
    --stage-root "${HOST_PKG_DIR}" \
    --max-epoch "${SOURCE_DATE_EPOCH:-1767225600}" \
    || die "installed npm package failed 3-tier libzed verification in ${HOST_PKG_DIR}/lib/libzed"
fi
echo "==> Packed and smoke-tested npm tarballs for ${TAG_NAME} (${NPM_OS}-${NPM_ARCH})" >&2
