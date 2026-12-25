#!/usr/bin/env bash
# Single source of truth for building Arch Linux / Omarchy `.pkg.tar.zst` packages
# (`x86_64` and `aarch64`) and pacman repository databases (`zedpl.db.tar.gz`) (P14).
#
# Preserves the single-binary multicall symlink layout (`zedc` + relative symlinks
# `zedi -> zedc` and `zedsh -> zedc`).
#
# Usage:
#   packaging/omarchy/build_arch_packages.sh --tag <tag> --bundle-dir <dir> --out-dir <dir> \
#     [--license <path>] [--mode docker|local] [--arch-image <ref>] [--require-repo-add]
#
# Environment:
#   ARCH_IMAGE_REF  Pinned Arch Linux container image reference (tag and/or @sha256 digest;
#                   floating :latest is rejected fail-closed).
set -euo pipefail

die() {
  echo "build_arch_packages: ERROR: $*" >&2
  exit 1
}

TAG_NAME=""
BUNDLE_DIR=""
OUT_DIR=""
LICENSE_PATH=""
MODE="docker"
REQUIRE_REPO_ADD=0
# P7: Pinned official library/archlinux base image (2026-12-20 OCI index digest)
ARCH_IMAGE_REF="${ARCH_IMAGE_REF:-archlinux:base-20261220.0.641360@sha256:ff915a70e9b20e35d4bd0b596df4d5955ad252c3df03b9fcc8f71890ea5ae334}"

while [ $# -gt 0 ]; do
  case "$1" in
    --tag) TAG_NAME="$2"; shift 2 ;;
    --bundle-dir) BUNDLE_DIR="$2"; shift 2 ;;
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --license) LICENSE_PATH="$2"; shift 2 ;;
    --mode) MODE="$2"; shift 2 ;;
    --arch-image) ARCH_IMAGE_REF="$2"; shift 2 ;;
    --require-repo-add) REQUIRE_REPO_ADD=1; shift 1 ;;
    *) die "unknown argument: $1" ;;
  esac
done

[ -n "$TAG_NAME" ] || die "--tag is required"
[ -n "$BUNDLE_DIR" ] || die "--bundle-dir is required"
[ -n "$OUT_DIR" ] || die "--out-dir is required"

SCRIPT_ABS="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"
REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
if [ -z "$LICENSE_PATH" ]; then
  LICENSE_PATH="${REPO_ROOT}/LICENSE"
fi

VER="${TAG_NAME#v}"
case "$VER" in
  ""|*[!0-9A-Za-z._+-]*)
    die "invalid release tag/version: ${TAG_NAME}"
    ;;
esac

[ -d "$BUNDLE_DIR" ] || die "bundle directory not found: ${BUNDLE_DIR}"
[ -f "$LICENSE_PATH" ] || die "LICENSE file not found: ${LICENSE_PATH}"

mkdir -p "${OUT_DIR}/x86_64" "${OUT_DIR}/aarch64"

if [ "$MODE" = "docker" ]; then
  case "$ARCH_IMAGE_REF" in
    ""|*:latest|*[[:space:]]*)
      die "ARCH_IMAGE_REF must be a pinned non-latest image reference: ${ARCH_IMAGE_REF}"
      ;;
    *@sha256:*|*:*)
      ;;
    *)
      die "ARCH_IMAGE_REF must specify a pinned tag or @sha256 digest: ${ARCH_IMAGE_REF}"
      ;;
  esac

  BUNDLE_ABS="$(cd "$BUNDLE_DIR" && pwd)"
  OUT_ABS="$(cd "$OUT_DIR" && pwd)"
  LICENSE_ABS="$(cd "$(dirname "$LICENSE_PATH")" && pwd)/$(basename "$LICENSE_PATH")"

  docker run --rm \
    -v "${BUNDLE_ABS}:/work/bundle:ro" \
    -v "${LICENSE_ABS}:/work/LICENSE:ro" \
    -v "${SCRIPT_ABS}:/work/build_arch_packages.sh:ro" \
    -v "${OUT_ABS}:/work/out" \
    "$ARCH_IMAGE_REF" bash -euo pipefail -c '
      pacman -Syu --noconfirm --needed zstd pacman-contrib
      exec bash /work/build_arch_packages.sh \
        --mode local \
        --require-repo-add \
        --tag "$1" \
        --bundle-dir /work/bundle \
        --license /work/LICENSE \
        --out-dir /work/out
    ' _ "${TAG_NAME}"
  exit 0
fi

[ "$MODE" = "local" ] || die "invalid --mode: ${MODE} (expected docker or local)"

INSTALL_HOOK="${BUNDLE_DIR}/dist-channels/omarchy/zedpl-bin.install"
[ -f "$INSTALL_HOOK" ] || die "missing Omarchy install hook: ${INSTALL_HOOK}"

ZED_ARCH_TMPDIR="$(mktemp -d)"
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'rm -rf "$ZED_ARCH_TMPDIR"' EXIT

build_pkg() {
  local arch="$1"
  local src="${BUNDLE_DIR}/extracted/${arch}-linux"
  local pkgroot="${ZED_ARCH_TMPDIR}/pkgroot_${arch}"

  [ -f "${src}/bin/zedc" ] || die "missing zedc binary for ${arch}: ${src}/bin/zedc"

  rm -rf "$pkgroot"
  mkdir -p "${pkgroot}/usr/bin" "${pkgroot}/usr/share/licenses/zedpl-bin"
  install -m755 "${src}/bin/zedc" "${pkgroot}/usr/bin/zedc"
  ln -sf zedc "${pkgroot}/usr/bin/zedi"
  ln -sf zedc "${pkgroot}/usr/bin/zedsh"
  install -m644 "$LICENSE_PATH" "${pkgroot}/usr/share/licenses/zedpl-bin/LICENSE"

  local sz
  sz="$(du -sb "$pkgroot" | cut -f1)"
  printf '%s\n' \
    "pkgname = zedpl-bin" \
    "pkgbase = zedpl-bin" \
    "pkgver = ${VER}-1" \
    "pkgdesc = Zed programming language toolchain (zedc compiler/LSP/MCP, zedi interpreter/JIT, zedsh shell)" \
    "url = https://zedpl.org/" \
    "builddate = $(date +%s)" \
    "packager = ZedPL Release Bot <release-bot@zedpl.org>" \
    "size = ${sz}" \
    "arch = ${arch}" \
    "license = MIT" \
    "provides = zedpl" \
    "provides = zedc" \
    "provides = zedi" \
    "provides = zedsh" \
    "conflict = zedpl" \
    > "${pkgroot}/.PKGINFO"

  cp "$INSTALL_HOOK" "${pkgroot}/.INSTALL"
  local pkgfile="${OUT_DIR}/${arch}/zedpl-bin-${VER}-1-${arch}.pkg.tar.zst"
  tar --zstd -cf "$pkgfile" -C "$pkgroot" .PKGINFO .INSTALL usr

  if command -v repo-add >/dev/null 2>&1; then
    repo-add "${OUT_DIR}/${arch}/zedpl.db.tar.gz" "$pkgfile"
  elif [ "$REQUIRE_REPO_ADD" -eq 1 ]; then
    die "repo-add not found on PATH (--require-repo-add set)"
  else
    echo "==> repo-add not installed locally; built ${pkgfile} without pacman DB update" >&2
  fi
}

build_pkg x86_64
build_pkg aarch64
echo "==> Built Arch/Omarchy packages for ${TAG_NAME} in ${OUT_DIR}" >&2
