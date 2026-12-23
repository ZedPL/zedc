#!/usr/bin/env sh
# ZedPL Universal Installer for Linux and macOS (https://zedpl.org/install.sh)
# Installs zedc (compiler/LSP/MCP), zedi (interpreter/JIT/REPL), and zedsh (shell)
# with mandatory SHA-256 verification against SHA256SUMS.txt.
set -eu

REPO="ZedPL/zedc"
VERSION="${ZED_VERSION:-latest}"
INSTALL_DIR="${ZED_INSTALL_DIR:-$HOME/.local/bin}"

say() { printf 'zedpl-install: %s\n' "$*" >&2; }
die() { say "ERROR: $*"; exit 1; }

need_cmd() {
  command -v "$1" >/dev/null 2>&1 || die "required command not found: $1"
}

need_cmd curl
need_cmd tar
need_cmd uname

OS="$(uname -s)"
ARCH="$(uname -m)"

case "$OS" in
  Linux)  OS_TAG="linux" ;;
  Darwin) OS_TAG="macos" ;;
  *)      die "unsupported OS: $OS (use https://zedpl.org/install.ps1 on Windows)" ;;
esac

case "$ARCH" in
  x86_64|amd64)   ARCH_TAG="x86_64" ;;
  aarch64|arm64)  ARCH_TAG="aarch64" ;;
  *)              die "unsupported architecture: $ARCH" ;;
esac

TARGET="${ARCH_TAG}-${OS_TAG}"

if [ "$VERSION" = "latest" ]; then
  API_URL="https://api.github.com/repos/${REPO}/releases/latest"
  VERSION="$(curl -fsSL "$API_URL" | sed -n 's/.*"tag_name"[[:space:]]*:[[:space:]]*"\([^"]*\)".*/\1/p' | head -n 1)"
  [ -n "$VERSION" ] || die "could not determine latest release tag from GitHub"
fi

ARCHIVE="zedpl-${VERSION}-${TARGET}.tar.xz"
BASE_URL="https://github.com/${REPO}/releases/download/${VERSION}"

TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT INT TERM

say "Downloading ${ARCHIVE} (${VERSION})..."
curl -fsSL --retry 3 "${BASE_URL}/${ARCHIVE}" -o "${TMPDIR}/${ARCHIVE}"
curl -fsSL --retry 3 "${BASE_URL}/SHA256SUMS.txt" -o "${TMPDIR}/SHA256SUMS.txt"

EXPECTED="$(awk -v f="$ARCHIVE" '$2 == f || $2 == ("*" f) { print $1; exit }' "${TMPDIR}/SHA256SUMS.txt")"
[ -n "$EXPECTED" ] || die "checksum entry for ${ARCHIVE} not found in SHA256SUMS.txt"

if command -v sha256sum >/dev/null 2>&1; then
  ACTUAL="$(sha256sum "${TMPDIR}/${ARCHIVE}" | awk '{print $1}')"
elif command -v shasum >/dev/null 2>&1; then
  ACTUAL="$(shasum -a 256 "${TMPDIR}/${ARCHIVE}" | awk '{print $1}')"
else
  die "neither sha256sum nor shasum found to verify download integrity"
fi

[ "$ACTUAL" = "$EXPECTED" ] || die "SHA-256 mismatch for ${ARCHIVE}: expected ${EXPECTED}, got ${ACTUAL}"
say "SHA-256 verified (${ACTUAL})"

mkdir -p "$INSTALL_DIR"
tar -xJf "${TMPDIR}/${ARCHIVE}" -C "${TMPDIR}"

for bin in zedc zedi zedsh; do
  SRC="${TMPDIR}/zedpl-${VERSION}-${TARGET}/bin/${bin}"
  [ -f "$SRC" ] || die "expected binary missing from archive: ${bin}"
  install -m 0755 "$SRC" "${INSTALL_DIR}/${bin}"
done

say "Installed zedc, zedi, and zedsh to ${INSTALL_DIR}"
case ":${PATH}:" in
  *":${INSTALL_DIR}:"*) ;;
  *) say "Add ${INSTALL_DIR} to your PATH: export PATH=\"${INSTALL_DIR}:\$PATH\"" ;;
esac
"${INSTALL_DIR}/zedc" --version || true
