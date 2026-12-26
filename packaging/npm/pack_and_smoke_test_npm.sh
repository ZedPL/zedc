#!/usr/bin/env bash
# Single source of truth for building, packing (.tgz preserving 0755 permissions),
# and pre-publish smoke testing @zedpl/cli + 6 platform npm packages (P1 & P14).
#
# Usage:
#   packaging/npm/pack_and_smoke_test_npm.sh <tag> <extracted_binaries_dir> <out_npm_dir> <out_tarballs_dir>
set -euo pipefail

die() {
  echo "pack_and_smoke_test_npm: ERROR: $*" >&2
  exit 1
}

[ $# -eq 4 ] || die "Usage: $0 <tag> <extracted_binaries_dir> <out_npm_dir> <out_tarballs_dir>"

TAG_NAME="$1"
BINARIES_ROOT="$2"
OUT_NPM_DIR="$3"
OUT_TARBALLS_DIR="$4"

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"

node "$REPO_ROOT/packaging/npm/build_npm_packages.mjs" "$TAG_NAME" "$BINARIES_ROOT" "$OUT_NPM_DIR"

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
  Linux)  NPM_OS="linux" ;;
  Darwin) NPM_OS="darwin" ;;
  *)      die "unsupported host OS for npm tarball smoke test: ${HOST_OS}" ;;
esac
case "$HOST_ARCH" in
  x86_64|amd64)   NPM_ARCH="x64" ;;
  aarch64|arm64)  NPM_ARCH="arm64" ;;
  *)              die "unsupported host arch for npm tarball smoke test: ${HOST_ARCH}" ;;
esac

CLI_TGZ_LIST=("${OUT_TARBALLS_ABS}/cli"/zedpl-cli-*.tgz)
HOST_TGZ_LIST=("${OUT_TARBALLS_ABS}/platforms"/zedpl-cli-"${NPM_OS}"-"${NPM_ARCH}"-*.tgz)
[ ${#CLI_TGZ_LIST[@]} -ge 1 ] || die "packed @zedpl/cli tarball not found in ${OUT_TARBALLS_ABS}/cli"
[ ${#HOST_TGZ_LIST[@]} -ge 1 ] || die "packed host platform tarball (${NPM_OS}-${NPM_ARCH}) not found in ${OUT_TARBALLS_ABS}/platforms"

CLI_TGZ="${CLI_TGZ_LIST[0]}"
HOST_TGZ="${HOST_TGZ_LIST[0]}"

# Verify 0755 execute permission bits are preserved in the packed platform tarball.
TAR_LISTING="$(tar -tvzf "$HOST_TGZ")"
for bin in zedc zedi zedsh; do
  if ! printf '%s\n' "$TAR_LISTING" | grep -Eq "^-rwxr-xr-x .*package/bin/${bin}$"; then
    die "expected 0755 executable mode for package/bin/${bin} in ${HOST_TGZ}"
  fi
done

SMOKE_DIR="$(mktemp -d)"
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'rm -rf "$SMOKE_DIR"' EXIT

npm --prefix "$SMOKE_DIR" install --no-audit --no-fund --omit=optional "$HOST_TGZ" "$CLI_TGZ"
"$SMOKE_DIR/node_modules/.bin/zedc" --version
"$SMOKE_DIR/node_modules/.bin/zedi" --version
"$SMOKE_DIR/node_modules/.bin/zedsh" --version
echo "==> Packed and smoke-tested npm tarballs for ${TAG_NAME} (${NPM_OS}-${NPM_ARCH})" >&2
