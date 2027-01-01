#!/usr/bin/env bash
# Single source of truth for uploading Arch/Omarchy `.pkg.tar.zst` + `PKGBUILD`
# assets to GitHub Releases and syncing the Omarchy pacman repo & recipe to
# ZedPL/zedpl.github.io (P14).
#
# Usage:
#   packaging/omarchy/sync_omarchy_repo.sh --tag <tag> --arch-dir <dir> --bundle-dir <dir> \
#     [--upload-release] [--sync-site] [--repo ZedPL/zedc] [--site-repo ZedPL/zedpl.github.io]
set -euo pipefail

die() {
  echo "sync_omarchy_repo: ERROR: $*" >&2
  exit 1
}

TAG_NAME=""
ARCH_DIR=""
BUNDLE_DIR=""
UPLOAD_RELEASE=0
SYNC_SITE=0
RELEASE_REPO="ZedPL/zedc"
SITE_REPO="ZedPL/zedpl.github.io"

while [ $# -gt 0 ]; do
  case "$1" in
    --tag) TAG_NAME="$2"; shift 2 ;;
    --arch-dir) ARCH_DIR="$2"; shift 2 ;;
    --bundle-dir) BUNDLE_DIR="$2"; shift 2 ;;
    --upload-release) UPLOAD_RELEASE=1; shift 1 ;;
    --sync-site) SYNC_SITE=1; shift 1 ;;
    --repo) RELEASE_REPO="$2"; shift 2 ;;
    --site-repo) SITE_REPO="$2"; shift 2 ;;
    *) die "unknown argument: $1" ;;
  esac
done

[ -n "$TAG_NAME" ] || die "--tag is required"
[ -n "$ARCH_DIR" ] || die "--arch-dir is required"
[ -n "$BUNDLE_DIR" ] || die "--bundle-dir is required"

if [ "$UPLOAD_RELEASE" -eq 1 ]; then
  shopt -s nullglob
  X86_PKGS=("${ARCH_DIR}/x86_64"/zedpl-bin-*.pkg.tar.zst)
  ARM_PKGS=("${ARCH_DIR}/aarch64"/zedpl-bin-*.pkg.tar.zst)
  PKGBUILD_FILE="${BUNDLE_DIR}/dist-channels/omarchy/PKGBUILD"
  [ ${#X86_PKGS[@]} -gt 0 ] || die "no x86_64 .pkg.tar.zst files found in ${ARCH_DIR}/x86_64"
  [ ${#ARM_PKGS[@]} -gt 0 ] || die "no aarch64 .pkg.tar.zst files found in ${ARCH_DIR}/aarch64"
  [ -f "$PKGBUILD_FILE" ] || die "missing PKGBUILD: ${PKGBUILD_FILE}"
  gh release upload "$TAG_NAME" --repo "$RELEASE_REPO" --clobber \
    "${X86_PKGS[@]}" \
    "${ARM_PKGS[@]}" \
    "$PKGBUILD_FILE"
fi

if [ "$SYNC_SITE" -eq 1 ]; then
  if [ -z "${BOT_TOKEN:-}" ]; then
    echo "CHANNEL_BOT_PAT not configured; skipping Omarchy repo sync."
    exit 0
  fi
  export GIT_AUTHOR_NAME="ZedPL Release Bot" GIT_AUTHOR_EMAIL="release-bot@zedpl.org"
  export GIT_COMMITTER_NAME="$GIT_AUTHOR_NAME" GIT_COMMITTER_EMAIL="$GIT_AUTHOR_EMAIL"

  ZED_SITE_TMPDIR="$(mktemp -d)"
  trap 'exit 129' HUP
  trap 'exit 130' INT
  trap 'exit 143' TERM
  trap 'rm -rf "$ZED_SITE_TMPDIR"' EXIT
  SITE_DIR="${ZED_SITE_TMPDIR}/site"

  AUTH_B64="$(printf 'x-access-token:%s' "${BOT_TOKEN}" | base64 | tr -d '\r\n')"
  git_with_auth() {
    GIT_CONFIG_COUNT=1 \
    GIT_CONFIG_KEY_0="http.https://github.com/.extraHeader" \
    GIT_CONFIG_VALUE_0="Authorization: Basic ${AUTH_B64}" \
    git "$@"
  }
  git_with_auth clone "https://github.com/${SITE_REPO}.git" "$SITE_DIR"
  mkdir -p \
    "${SITE_DIR}/arch/x86_64" \
    "${SITE_DIR}/arch/aarch64" \
    "${SITE_DIR}/omarchy/zedpl-bin/.omarchy"
  shopt -s nullglob
  NEW_X86_PKGS=("${ARCH_DIR}/x86_64"/zedpl-bin-*.pkg.tar.zst)
  NEW_ARM_PKGS=("${ARCH_DIR}/aarch64"/zedpl-bin-*.pkg.tar.zst)
  [ ${#NEW_X86_PKGS[@]} -gt 0 ] || die "no x86_64 .pkg.tar.zst files found in ${ARCH_DIR}/x86_64"
  [ ${#NEW_ARM_PKGS[@]} -gt 0 ] || die "no aarch64 .pkg.tar.zst files found in ${ARCH_DIR}/aarch64"
  for arch_sub in x86_64 aarch64; do
    OLD_PKGS=(
      "${SITE_DIR}/arch/${arch_sub}"/zedpl-bin-*.pkg.tar.zst
      "${SITE_DIR}/arch/${arch_sub}"/zedpl-bin-*.pkg.tar.zst.sig
    )
    if [ ${#OLD_PKGS[@]} -gt 0 ]; then
      rm -f "${OLD_PKGS[@]}"
    fi
    rm -f "${SITE_DIR}/arch/${arch_sub}/zedpl.db" "${SITE_DIR}/arch/${arch_sub}/zedpl.files"
  done
  cp -Lf "${ARCH_DIR}/x86_64"/* "${SITE_DIR}/arch/x86_64/"
  cp -Lf "${ARCH_DIR}/aarch64"/* "${SITE_DIR}/arch/aarch64/"
  cp -f \
    "${BUNDLE_DIR}/dist-channels/omarchy/PKGBUILD" \
    "${BUNDLE_DIR}/dist-channels/omarchy/zedpl-bin.install" \
    "${SITE_DIR}/omarchy/zedpl-bin/"
  cp -f \
    "${BUNDLE_DIR}/dist-channels/omarchy/.omarchy/package.json" \
    "${SITE_DIR}/omarchy/zedpl-bin/.omarchy/package.json"
  (
    cd "$SITE_DIR"
    git add -A arch omarchy
    if ! git diff --cached --quiet; then
      git commit -m "chore(omarchy): publish zedpl-bin ${TAG_NAME} pacman repo & recipe"
      git_with_auth push origin HEAD
    fi
  )
fi
