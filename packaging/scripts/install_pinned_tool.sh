#!/usr/bin/env bash
# Single source of truth for downloading and SHA-256 verifying pinned third-party
# release binaries (nfpm, wasmtime) in CI workflows before extraction or execution.
#
# Usage:
#   packaging/scripts/install_pinned_tool.sh <nfpm|wasmtime> --out-dir <dir> \
#     [--version <ver>] [--sha256 <hex>] [--base-url <url>]
set -euo pipefail

die() {
  echo "install_pinned_tool: ERROR: $*" >&2
  exit 1
}

is_valid_sha256_hex() {
  case "$1" in
    [0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F])
      return 0
      ;;
    *)
      return 1
      ;;
  esac
}

sha256_file() {
  local f="$1"
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$f" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$f" | awk '{print $1}'
  else
    die "neither sha256sum nor shasum found on PATH"
  fi
}

TOOL="${1:-}"
[ -n "$TOOL" ] || die "expected tool name: nfpm | wasmtime"
shift

OUT_DIR=""
VERSION=""
EXPLICIT_SHA256=""
BASE_URL=""

while [ $# -gt 0 ]; do
  case "$1" in
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --version) VERSION="$2"; shift 2 ;;
    --sha256) EXPLICIT_SHA256="$2"; shift 2 ;;
    --base-url) BASE_URL="$2"; shift 2 ;;
    *) die "unknown argument: $1" ;;
  esac
done

[ -n "$OUT_DIR" ] || die "--out-dir is required"

DEFAULT_VER=""
DEFAULT_SHA256=""
ARCHIVE=""
DEFAULT_URL=""

case "$TOOL" in
  nfpm)
    DEFAULT_VER="2.41.1"
    DEFAULT_SHA256="b3cf95aa6dabed836d09ad7f0c190a13c74c5b1304db60846f0f702ee407f430"
    VERSION="${VERSION:-$DEFAULT_VER}"
    ARCHIVE="nfpm_${VERSION}_Linux_x86_64.tar.gz"
    DEFAULT_URL="https://github.com/goreleaser/nfpm/releases/download/v${VERSION}/${ARCHIVE}"
    ;;
  wasmtime)
    DEFAULT_VER="v50.0.1"
    DEFAULT_SHA256="685466455dd42a14774a86c36c8f2e45cbb9bd6d92a850139315df60a75498a5"
    VERSION="${VERSION:-$DEFAULT_VER}"
    ARCHIVE="wasmtime-${VERSION}-x86_64-linux.tar.xz"
    DEFAULT_URL="https://github.com/bytecodealliance/wasmtime/releases/download/${VERSION}/${ARCHIVE}"
    ;;
  *)
    die "unsupported tool: ${TOOL} (expected nfpm or wasmtime)"
    ;;
esac

if [ -n "$EXPLICIT_SHA256" ]; then
  is_valid_sha256_hex "$EXPLICIT_SHA256" || die "invalid --sha256 (expected 64 hex chars): ${EXPLICIT_SHA256}"
  EXPECTED_SHA256="$(printf '%s' "$EXPLICIT_SHA256" | tr '[:upper:]' '[:lower:]')"
  if [ -z "$BASE_URL" ] && [ "$VERSION" = "$DEFAULT_VER" ] && [ "$EXPECTED_SHA256" != "$DEFAULT_SHA256" ]; then
    die "--sha256 (${EXPECTED_SHA256}) disagrees with pinned ${TOOL} ${DEFAULT_VER} digest (${DEFAULT_SHA256})"
  fi
else
  if [ "$VERSION" != "$DEFAULT_VER" ]; then
    die "custom --version (${VERSION}) for ${TOOL} requires explicit --sha256"
  fi
  EXPECTED_SHA256="$DEFAULT_SHA256"
fi

if [ -n "$BASE_URL" ]; then
  URL="${BASE_URL%/}/${ARCHIVE}"
else
  URL="$DEFAULT_URL"
fi

ZED_TOOL_TMPDIR="$(mktemp -d)"
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'rm -rf "$ZED_TOOL_TMPDIR"' EXIT

ARCHIVE_PATH="${ZED_TOOL_TMPDIR}/${ARCHIVE}"
EXTRACT_DIR="${ZED_TOOL_TMPDIR}/extract"
mkdir -p "$EXTRACT_DIR"

echo "==> Downloading pinned ${TOOL} (${VERSION}) from ${URL}..." >&2
case "$URL" in
  https://*)
    curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --retry-delay 5 -o "$ARCHIVE_PATH" "$URL" \
      || die "failed to download ${TOOL} archive from ${URL}"
    ;;
  http://127.0.0.1:*|http://localhost:*)
    [ -n "$BASE_URL" ] || die "plain HTTP is only permitted with explicit local --base-url"
    curl -fsSL --retry 2 -o "$ARCHIVE_PATH" "$URL" \
      || die "failed to download ${TOOL} archive from ${URL}"
    ;;
  *)
    die "refusing insecure or unsupported download URL: ${URL}"
    ;;
esac

ACTUAL_SHA256="$(sha256_file "$ARCHIVE_PATH" | tr '[:upper:]' '[:lower:]')"
if [ "$ACTUAL_SHA256" != "$EXPECTED_SHA256" ]; then
  die "SHA-256 mismatch for ${ARCHIVE}: expected ${EXPECTED_SHA256}, got ${ACTUAL_SHA256}"
fi
echo "==> Verified SHA-256 for ${ARCHIVE}: ${ACTUAL_SHA256}" >&2

BIN_SRC=""
case "$TOOL" in
  nfpm)
    tar -xzf "$ARCHIVE_PATH" -C "$EXTRACT_DIR" nfpm
    BIN_SRC="${EXTRACT_DIR}/nfpm"
    ;;
  wasmtime)
    tar -xJf "$ARCHIVE_PATH" -C "$EXTRACT_DIR"
    if [ -f "${EXTRACT_DIR}/wasmtime-${VERSION}-x86_64-linux/wasmtime" ]; then
      BIN_SRC="${EXTRACT_DIR}/wasmtime-${VERSION}-x86_64-linux/wasmtime"
    else
      BIN_SRC="$(find "$EXTRACT_DIR" -maxdepth 2 -type f -name wasmtime | head -n 1)"
    fi
    ;;
esac

[ -n "$BIN_SRC" ] && [ -f "$BIN_SRC" ] || die "extracted binary '${TOOL}' not found in ${ARCHIVE}"

mkdir -p "$OUT_DIR"
install -m 0755 "$BIN_SRC" "${OUT_DIR}/${TOOL}"
echo "==> Installed verified ${TOOL} (${VERSION}) to ${OUT_DIR}/${TOOL}" >&2
