#!/usr/bin/env sh
# ZedPL Universal Installer for Linux and macOS (https://zedpl.org/install.sh)
# Installs zedc (compiler/LSP/MCP), zedi (interpreter/JIT/REPL), and zedsh (shell)
# with mandatory SHA-256 verification against SHA256SUMS.txt and pre-switch
# verification of all three binaries before moving staged binaries into place.
set -eu

REPO="ZedPL/zedc"

say() { printf 'zedpl-install: %s\n' "$*" >&2; }
die() { say "ERROR: $*"; exit 1; }

need_cmd() {
  command -v "$1" >/dev/null 2>&1 || die "required command not found: $1"
}

fetch_file() {
  url="$1"
  out="$2"
  case "$url" in
    https://*)
      curl --proto '=https' --tlsv1.2 -fsSL --retry 3 "$url" -o "$out" \
        || die "failed to download ${url}"
      ;;
    *)
      curl -fsSL --retry 3 "$url" -o "$out" \
        || die "failed to download ${url}"
      ;;
  esac
}

ZED_TMPDIR=""
STAGE_DIR=""
cleanup_on_exit() {
  [ -n "$STAGE_DIR" ] && rm -rf "$STAGE_DIR" || true
  [ -n "$ZED_TMPDIR" ] && rm -rf "$ZED_TMPDIR" || true
}

main() {
  VERSION="${ZED_VERSION:-latest}"
  INSTALL_DIR="${ZED_INSTALL_DIR:-$HOME/.local/bin}"

  need_cmd curl
  need_cmd tar
  need_cmd xz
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

  ZED_TMPDIR=""
  STAGE_DIR=""
  trap 'exit 129' HUP
  trap 'exit 130' INT
  trap 'exit 143' TERM
  trap cleanup_on_exit EXIT
  ZED_TMPDIR="$(mktemp -d)"

  if [ "$VERSION" = "latest" ]; then
    API_URL="${ZED_RELEASES_API_URL:-https://api.github.com/repos/${REPO}/releases/latest}"
    LATEST_JSON="${ZED_TMPDIR}/latest.json"
    fetch_file "$API_URL" "$LATEST_JSON"
    VERSION="$(sed -n 's/.*"tag_name"[[:space:]]*:[[:space:]]*"\([^"]*\)".*/\1/p' "$LATEST_JSON" | head -n 1)"
    [ -n "$VERSION" ] || die "could not determine latest release tag from GitHub"
  fi

  case "$VERSION" in
    v*) ;;
    *)  VERSION="v${VERSION}" ;;
  esac

  ARCHIVE="zedpl-${VERSION}-${TARGET}.tar.xz"
  BASE_URL="${ZED_DOWNLOAD_BASE_URL:-https://github.com/${REPO}/releases/download/${VERSION}}"

  say "Downloading ${ARCHIVE} (${VERSION})..."
  fetch_file "${BASE_URL}/${ARCHIVE}" "${ZED_TMPDIR}/${ARCHIVE}"
  fetch_file "${BASE_URL}/SHA256SUMS.txt" "${ZED_TMPDIR}/SHA256SUMS.txt"

  EXPECTED="$(awk -v f="$ARCHIVE" '$2 == f || $2 == ("*" f) { print $1; exit }' "${ZED_TMPDIR}/SHA256SUMS.txt")"
  [ -n "$EXPECTED" ] || die "checksum entry for ${ARCHIVE} not found in SHA256SUMS.txt"

  if command -v sha256sum >/dev/null 2>&1; then
    ACTUAL="$(sha256sum "${ZED_TMPDIR}/${ARCHIVE}" | awk '{print $1}')"
  elif command -v shasum >/dev/null 2>&1; then
    ACTUAL="$(shasum -a 256 "${ZED_TMPDIR}/${ARCHIVE}" | awk '{print $1}')"
  else
    die "neither sha256sum nor shasum found to verify download integrity"
  fi

  [ "$ACTUAL" = "$EXPECTED" ] || die "SHA-256 mismatch for ${ARCHIVE}: expected ${EXPECTED}, got ${ACTUAL}"
  say "SHA-256 verified (${ACTUAL})"

  EXTRACT_DIR="${ZED_TMPDIR}/extract"
  mkdir -p "$EXTRACT_DIR"
  tar -xJf "${ZED_TMPDIR}/${ARCHIVE}" -C "$EXTRACT_DIR"

  SRC_ROOT="${EXTRACT_DIR}/zedpl-${VERSION}-${TARGET}"
  SRC_BIN_DIR="${SRC_ROOT}/bin"
  SRC_RT_OBJ="${SRC_ROOT}/lib/zed/rt_shim.o"
  SRC_RT_C="${SRC_ROOT}/share/zed/rt_shim.c"
  for bin in zedc zedi zedsh; do
    SRC="${SRC_BIN_DIR}/${bin}"
    [ -e "$SRC" ] || die "expected binary missing from archive: ${bin}"
  done
  if [ "${ZED_REQUIRE_RT_SHIM:-0}" = "1" ]; then
    [ -s "$SRC_RT_OBJ" ] || die "expected runtime shim missing from archive: lib/zed/rt_shim.o"
    [ -s "$SRC_RT_C" ] || die "expected runtime shim missing from archive: share/zed/rt_shim.c"
  fi

  NORM_INSTALL_DIR="${INSTALL_DIR%/}"
  [ -n "$NORM_INSTALL_DIR" ] || NORM_INSTALL_DIR="/"
  case "$(basename "$NORM_INSTALL_DIR")" in
    bin) PREFIX_DIR="$(dirname "$NORM_INSTALL_DIR")" ;;
    *)   PREFIX_DIR="$NORM_INSTALL_DIR" ;;
  esac
  case "$PREFIX_DIR" in
    /)
      RT_LIB_DIR="/lib/zed"
      RT_SHARE_DIR="/share/zed"
      ;;
    *)
      RT_LIB_DIR="${PREFIX_DIR}/lib/zed"
      RT_SHARE_DIR="${PREFIX_DIR}/share/zed"
      ;;
  esac

  mkdir -p "$INSTALL_DIR"
  STAGE_DIR="$(mktemp -d "${INSTALL_DIR}/.zedpl-stage.XXXXXX")"

  for bin in zedc zedi zedsh; do
    SRC="${SRC_BIN_DIR}/${bin}"
    if [ -L "$SRC" ]; then
      cp -P "$SRC" "${STAGE_DIR}/${bin}"
    else
      install -m 0755 "$SRC" "${STAGE_DIR}/${bin}"
    fi
  done
  HAS_RT_OBJ=0
  HAS_RT_C=0
  if [ -s "$SRC_RT_OBJ" ]; then
    install -m 0644 "$SRC_RT_OBJ" "${STAGE_DIR}/rt_shim.o"
    HAS_RT_OBJ=1
  fi
  if [ -s "$SRC_RT_C" ]; then
    install -m 0644 "$SRC_RT_C" "${STAGE_DIR}/rt_shim.c"
    HAS_RT_C=1
  fi

  for bin in zedc zedi zedsh; do
    [ -x "${STAGE_DIR}/${bin}" ] || die "staged binary is not executable: ${bin}"
    if ! "${STAGE_DIR}/${bin}" --version >/dev/null 2>&1; then
      if [ "$OS_TAG" = "linux" ]; then
        die "pre-install verification failed for ${bin} --version (Linux prebuilt binaries require glibc 2.34+); active installation untouched"
      fi
      die "pre-install verification failed for ${bin} --version; active installation untouched"
    fi
  done

  if ! ZEDC_VER_OUT="$("${STAGE_DIR}/zedc" --version)"; then
    if [ "$OS_TAG" = "linux" ]; then
      die "pre-install verification failed for zedc --version (Linux prebuilt binaries require glibc 2.34+); active installation untouched"
    fi
    die "pre-install verification failed for zedc --version; active installation untouched"
  fi

  for bin in zedc zedi zedsh; do
    mv -f "${STAGE_DIR}/${bin}" "${INSTALL_DIR}/${bin}"
  done
  if [ "$HAS_RT_OBJ" -eq 1 ]; then
    mkdir -p "$RT_LIB_DIR"
    mv -f "${STAGE_DIR}/rt_shim.o" "${RT_LIB_DIR}/rt_shim.o"
  fi
  if [ "$HAS_RT_C" -eq 1 ]; then
    mkdir -p "$RT_SHARE_DIR"
    mv -f "${STAGE_DIR}/rt_shim.c" "${RT_SHARE_DIR}/rt_shim.c"
  fi
  rmdir "$STAGE_DIR" 2>/dev/null || true
  STAGE_DIR=""

  say "Installed zedc, zedi, and zedsh to ${INSTALL_DIR}"
  IN_PATH=0
  OLD_IFS="$IFS"
  set -f
  IFS=":"
  for entry in ${PATH:-}; do
    norm_entry="${entry%/}"
    [ -n "$norm_entry" ] || norm_entry="/"
    if [ "$norm_entry" = "$NORM_INSTALL_DIR" ]; then
      IN_PATH=1
      break
    fi
  done
  IFS="$OLD_IFS"
  set +f
  if [ "$IN_PATH" -eq 0 ]; then
    say "Add ${INSTALL_DIR} to your PATH: export PATH=\"${INSTALL_DIR}:\$PATH\""
  fi
  printf '%s\n' "$ZEDC_VER_OUT"
}

main "$@"
