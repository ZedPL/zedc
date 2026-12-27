#!/usr/bin/env sh
# ZedPL Universal Installer for Linux and macOS (https://zedpl.org/install.sh)
# Installs zedc (host-only static compiler/LSP/MCP), zedc-cross (cross-target driver),
# zedi (interpreter/JIT/REPL), zedsh (shell), runtime shims (lib/zed/rt_shim.o,
# share/zed/rt_shim.c), and orthogonal backend dynlibs (lib/zed/backends/libzed_*)
# with mandatory SHA-256 verification against SHA256SUMS.txt and pre-switch
# verification of all binaries before moving staged artifacts into place.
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
  SRC_BACKENDS_DIR="${SRC_ROOT}/lib/zed/backends"

  if [ -e "${SRC_BIN_DIR}/lib" ] || [ -L "${SRC_BIN_DIR}/lib" ]; then
    die "forbidden bin/lib directory present in archive: ${SRC_BIN_DIR}/lib"
  fi

  for bin in zedc zedi zedsh; do
    SRC="${SRC_BIN_DIR}/${bin}"
    [ -e "$SRC" ] || [ -L "$SRC" ] || die "expected binary missing from archive: ${bin}"
  done

  HAS_CROSS=0
  INSTALL_BINS="zedc zedi zedsh"
  if [ -e "${SRC_BIN_DIR}/zedc-cross" ] || [ -L "${SRC_BIN_DIR}/zedc-cross" ]; then
    HAS_CROSS=1
    INSTALL_BINS="zedc zedc-cross zedi zedsh"
  elif [ "${ZED_REQUIRE_CROSS:-0}" = "1" ]; then
    die "expected cross-compiler binary missing from archive: zedc-cross"
  fi

  if [ "${ZED_REQUIRE_RT_SHIM:-0}" = "1" ]; then
    [ -s "$SRC_RT_OBJ" ] || die "expected runtime shim missing from archive: lib/zed/rt_shim.o"
    [ -s "$SRC_RT_C" ] || die "expected runtime shim missing from archive: share/zed/rt_shim.c"
  fi

  HAS_BACKENDS=0
  if [ -d "$SRC_BACKENDS_DIR" ]; then
    for be_file in "${SRC_BACKENDS_DIR}"/libzed_*; do
      if [ -f "$be_file" ] || [ -L "$be_file" ]; then
        HAS_BACKENDS=1
        break
      fi
    done
  fi
  if [ "${ZED_REQUIRE_BACKENDS:-0}" = "1" ] && [ "$HAS_BACKENDS" -ne 1 ]; then
    die "expected backend dynlibs missing from archive: lib/zed/backends/libzed_*"
  fi

  # Strip ALL trailing slashes (POSIX while loop) so ~/.local/bin/ and ~/.local/bin///
  # normalize to ~/.local/bin and PREFIX_DIR resolves cleanly to ~/.local (NEVER bin/lib).
  NORM_INSTALL_DIR="$INSTALL_DIR"
  while [ "$NORM_INSTALL_DIR" != "/" ] && [ "${NORM_INSTALL_DIR%/}" != "$NORM_INSTALL_DIR" ]; do
    NORM_INSTALL_DIR="${NORM_INSTALL_DIR%/}"
  done
  [ -n "$NORM_INSTALL_DIR" ] || NORM_INSTALL_DIR="/"

  case "$(basename "$NORM_INSTALL_DIR")" in
    bin) PREFIX_DIR="$(dirname "$NORM_INSTALL_DIR")" ;;
    *)   PREFIX_DIR="$NORM_INSTALL_DIR" ;;
  esac
  case "$PREFIX_DIR" in
    /)
      RT_LIB_DIR="/lib/zed"
      RT_SHARE_DIR="/share/zed"
      DEFAULT_BACKENDS_DIR="/lib/zed/backends"
      ;;
    *)
      RT_LIB_DIR="${PREFIX_DIR}/lib/zed"
      RT_SHARE_DIR="${PREFIX_DIR}/share/zed"
      DEFAULT_BACKENDS_DIR="${PREFIX_DIR}/lib/zed/backends"
      ;;
  esac

  BACKENDS_DIR="${ZED_LIB_DIR:-$DEFAULT_BACKENDS_DIR}"
  while [ "$BACKENDS_DIR" != "/" ] && [ "${BACKENDS_DIR%/}" != "$BACKENDS_DIR" ]; do
    BACKENDS_DIR="${BACKENDS_DIR%/}"
  done
  [ -n "$BACKENDS_DIR" ] || BACKENDS_DIR="/"
  case "$BACKENDS_DIR" in
    bin/lib|bin/lib/*|*/bin/lib|*/bin/lib/*|bin/lib64|bin/lib64/*|*/bin/lib64|*/bin/lib64/*)
      die "refusing forbidden bin/lib backend directory: ${BACKENDS_DIR}"
      ;;
  esac

  NORM_RT_LIB_CHECK="$(printf '%s' "$RT_LIB_DIR" | tr -s '/')"
  case "$NORM_RT_LIB_CHECK" in
    bin/lib|bin/lib/*|*/bin/lib|*/bin/lib/*)
      die "refusing forbidden bin/lib runtime library directory: ${RT_LIB_DIR}"
      ;;
  esac
  NORM_BACKENDS_CHECK="$(printf '%s' "$BACKENDS_DIR" | tr -s '/')"
  case "$NORM_BACKENDS_CHECK" in
    bin/lib|bin/lib/*|*/bin/lib|*/bin/lib/*)
      die "refusing forbidden bin/lib backend directory: ${BACKENDS_DIR}"
      ;;
  esac

  NORM_RT_LIB_CHECK="$(printf '%s' "$RT_LIB_DIR" | tr -s '/')"
  case "$NORM_RT_LIB_CHECK" in
    bin/lib|bin/lib/*|*/bin/lib|*/bin/lib/*)
      die "refusing forbidden bin/lib runtime library directory: ${RT_LIB_DIR}"
      ;;
  esac
  NORM_BACKENDS_CHECK="$(printf '%s' "$BACKENDS_DIR" | tr -s '/')"
  case "$NORM_BACKENDS_CHECK" in
    bin/lib|bin/lib/*|*/bin/lib|*/bin/lib/*)
      die "refusing forbidden bin/lib backend directory: ${BACKENDS_DIR}"
      ;;
  esac

  mkdir -p "$NORM_INSTALL_DIR"
  STAGE_DIR="$(mktemp -d "${NORM_INSTALL_DIR}/.zedpl-stage.XXXXXX")"

  for bin in $INSTALL_BINS; do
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
  if [ "$HAS_BACKENDS" -eq 1 ]; then
    mkdir -p "${STAGE_DIR}/backends"
    for be_file in "${SRC_BACKENDS_DIR}"/libzed_*; do
      if [ -L "$be_file" ]; then
        cp -P "$be_file" "${STAGE_DIR}/backends/$(basename "$be_file")"
      elif [ -f "$be_file" ]; then
        [ -s "$be_file" ] || die "empty backend dynlib in archive: $(basename "$be_file")"
        install -m 0755 "$be_file" "${STAGE_DIR}/backends/$(basename "$be_file")"
      fi
    done
  fi

  for bin in $INSTALL_BINS; do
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

  for bin in $INSTALL_BINS; do
    mv -f "${STAGE_DIR}/${bin}" "${NORM_INSTALL_DIR}/${bin}"
  done
  if [ "$HAS_RT_OBJ" -eq 1 ]; then
    mkdir -p "$RT_LIB_DIR"
    mv -f "${STAGE_DIR}/rt_shim.o" "${RT_LIB_DIR}/rt_shim.o"
  fi
  if [ "$HAS_RT_C" -eq 1 ]; then
    mkdir -p "$RT_SHARE_DIR"
    mv -f "${STAGE_DIR}/rt_shim.c" "${RT_SHARE_DIR}/rt_shim.c"
  fi
  if [ "$HAS_BACKENDS" -eq 1 ]; then
    mkdir -p "$BACKENDS_DIR"
    for be_file in "${STAGE_DIR}/backends"/libzed_*; do
      if [ -e "$be_file" ] || [ -L "$be_file" ]; then
        be_name="$(basename "$be_file")"
        mv -f "$be_file" "${BACKENDS_DIR}/${be_name}"
      fi
    done
    rmdir "${STAGE_DIR}/backends" 2>/dev/null || true
  fi
  rmdir "$STAGE_DIR" 2>/dev/null || true
  STAGE_DIR=""

  if [ "$HAS_CROSS" -eq 1 ]; then
    say "Installed zedc, zedc-cross, zedi, and zedsh to ${NORM_INSTALL_DIR}"
  else
    say "Installed zedc, zedi, and zedsh to ${NORM_INSTALL_DIR}"
  fi
  if [ "$HAS_BACKENDS" -eq 1 ]; then
    say "Installed backend dynlibs to ${BACKENDS_DIR}"
  fi
  IN_PATH=0
  OLD_IFS="$IFS"
  set -f
  IFS=":"
  for entry in ${PATH:-}; do
    norm_entry="$entry"
    while [ "$norm_entry" != "/" ] && [ "${norm_entry%/}" != "$norm_entry" ]; do
      norm_entry="${norm_entry%/}"
    done
    [ -n "$norm_entry" ] || norm_entry="/"
    if [ "$norm_entry" = "$NORM_INSTALL_DIR" ]; then
      IN_PATH=1
      break
    fi
  done
  IFS="$OLD_IFS"
  set +f
  if [ "$IN_PATH" -eq 0 ]; then
    say "Add ${NORM_INSTALL_DIR} to your PATH: export PATH=\"${NORM_INSTALL_DIR}:\$PATH\""
  fi
  printf '%s\n' "$ZEDC_VER_OUT"
}

main "$@"
