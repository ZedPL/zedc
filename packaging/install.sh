#!/usr/bin/env sh
# ZedPL Universal Installer for Linux and macOS (https://zedpl.org/install.sh)
# Installs zedc (host-only static compiler/LSP/MCP), zedc-cross (cross-target driver),
# zedi (interpreter/JIT/REPL), zedsh (shell), pure-Zed runtime (lib/zed/rt/libzed_rt_pure.a,
# lib/zed/rt/zed_start.o), and orthogonal backend dynlibs (lib/zed/backends/libzed_*)
# with mandatory SHA-256 verification against SHA256SUMS.txt and pre-switch
# verification of all binaries before moving staged artifacts into place.
set -eu

REPO="ZedPL/zedc"

say() { printf 'zedpl-install: %s\n' "$*" >&2; }
die() { say "ERROR: $*"; exit 1; }

need_cmd() {
  command -v "$1" >/dev/null 2>&1 || die "required command not found: $1"
}

normalize_path_lexical() {
  # Collapse repeated slashes, remove /./ segments, and strip trailing /. and /
  _p="$(printf '%s' "$1" | tr -s '/' | sed -e ':a' -e 's|/\./|/|g' -e 't a' -e 's|/\.$||')"
  while [ "${_p#./}" != "$_p" ] && [ "$_p" != "." ]; do
    _p="${_p#./}"
  done
  while [ "$_p" != "/" ] && [ "${_p%/}" != "$_p" ]; do
    _p="${_p%/}"
  done
  [ -n "$_p" ] || _p="/"
  printf '%s' "$_p"
}

is_valid_sha256_hex() {
  case "$1" in
    [0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f])
      return 0
      ;;
    *)
      return 1
      ;;
  esac
}

assert_no_forbidden_bin_lib() {
  _label="$1"
  _raw_path="$2"
  _norm_path="$(normalize_path_lexical "$_raw_path")"
  _lower_path="$(printf '%s' "$_norm_path" | tr '[:upper:]' '[:lower:]')"
  case "$_lower_path" in
    ..|../*|*/..|*/../*)
      die "refusing path traversal in ${_label}: ${_raw_path}"
      ;;
    bin/lib|bin/lib/*|*/bin/lib|*/bin/lib/*|bin/lib64|bin/lib64/*|*/bin/lib64|*/bin/lib64/*)
      die "refusing forbidden bin/lib ${_label}: ${_raw_path}"
      ;;
  esac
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
BACKUP_DIR=""
cleanup_on_exit() {
  [ -n "$BACKUP_DIR" ] && rm -rf "$BACKUP_DIR" || true
  [ -n "$STAGE_DIR" ] && rm -rf "$STAGE_DIR" || true
  [ -n "$ZED_TMPDIR" ] && rm -rf "$ZED_TMPDIR" || true
}

rollback_update() {
  for _rb_bin in $MOVED_BINS; do
    if [ -e "${BACKUP_DIR}/bin/${_rb_bin}" ] || [ -L "${BACKUP_DIR}/bin/${_rb_bin}" ]; then
      mv -f "${BACKUP_DIR}/bin/${_rb_bin}" "${NORM_INSTALL_DIR}/${_rb_bin}" 2>/dev/null || true
    else
      rm -f "${NORM_INSTALL_DIR}/${_rb_bin}" 2>/dev/null || true
    fi
  done
  if [ "${MOVED_PURE_RT_ARCHIVE:-0}" -eq 1 ]; then
    if [ -e "${BACKUP_DIR}/libzed_rt_pure.a" ] || [ -L "${BACKUP_DIR}/libzed_rt_pure.a" ]; then
      mv -f "${BACKUP_DIR}/libzed_rt_pure.a" "${RT_PURE_DIR}/libzed_rt_pure.a" 2>/dev/null || true
    else
      rm -f "${RT_PURE_DIR}/libzed_rt_pure.a" 2>/dev/null || true
    fi
  fi
  if [ "${MOVED_PURE_START_OBJ:-0}" -eq 1 ]; then
    if [ -e "${BACKUP_DIR}/zed_start.o" ] || [ -L "${BACKUP_DIR}/zed_start.o" ]; then
      mv -f "${BACKUP_DIR}/zed_start.o" "${RT_PURE_DIR}/zed_start.o" 2>/dev/null || true
    else
      rm -f "${RT_PURE_DIR}/zed_start.o" 2>/dev/null || true
    fi
  fi
  for _rb_be in $MOVED_BACKENDS; do
    if [ -e "${BACKUP_DIR}/backends/${_rb_be}" ] || [ -L "${BACKUP_DIR}/backends/${_rb_be}" ]; then
      mv -f "${BACKUP_DIR}/backends/${_rb_be}" "${BACKENDS_DIR}/${_rb_be}" 2>/dev/null || true
    else
      rm -f "${BACKENDS_DIR}/${_rb_be}" 2>/dev/null || true
    fi
  done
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
  BACKUP_DIR=""
  MOVED_BINS=""
  MOVED_PURE_RT_ARCHIVE=0
  MOVED_PURE_START_OBJ=0
  MOVED_BACKENDS=""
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

  EXPECTED="$(awk -v f="$ARCHIVE" '
    {
      sub(/\r$/, "")
      if (NF == 2 && ($2 == f || $2 == ("*" f))) {
        h = tolower($1)
        if (seen && h != prev) { conflict = 1; exit }
        prev = h
        seen = 1
      }
    }
    END { if (conflict) print "CONFLICT"; else if (seen) print prev }
  ' "${ZED_TMPDIR}/SHA256SUMS.txt")"
  [ "$EXPECTED" != "CONFLICT" ] || die "conflicting SHA-256 entries for ${ARCHIVE} in SHA256SUMS.txt"
  [ -n "$EXPECTED" ] || die "checksum entry for ${ARCHIVE} not found in SHA256SUMS.txt"
  is_valid_sha256_hex "$EXPECTED" || die "malformed SHA-256 entry for ${ARCHIVE} in SHA256SUMS.txt: ${EXPECTED}"

  if command -v sha256sum >/dev/null 2>&1; then
    ACTUAL_RAW="$(sha256sum "${ZED_TMPDIR}/${ARCHIVE}")"       || die "sha256sum failed while verifying ${ARCHIVE}"
  elif command -v shasum >/dev/null 2>&1; then
    ACTUAL_RAW="$(shasum -a 256 "${ZED_TMPDIR}/${ARCHIVE}")"       || die "shasum failed while verifying ${ARCHIVE}"
  else
    die "neither sha256sum nor shasum found to verify download integrity"
  fi
  ACTUAL="$(printf '%s\n' "$ACTUAL_RAW" | awk '{print tolower($1)}')"
  is_valid_sha256_hex "$ACTUAL" || die "invalid computed SHA-256 digest for ${ARCHIVE}: ${ACTUAL}"

  [ "$ACTUAL" = "$EXPECTED" ] || die "SHA-256 mismatch for ${ARCHIVE}: expected ${EXPECTED}, got ${ACTUAL}"
  say "SHA-256 verified (${ACTUAL})"

  EXTRACT_DIR="${ZED_TMPDIR}/extract"
  mkdir -p "$EXTRACT_DIR"
  tar -xJf "${ZED_TMPDIR}/${ARCHIVE}" -C "$EXTRACT_DIR"

  SRC_ROOT="${EXTRACT_DIR}/zedpl-${VERSION}-${TARGET}"
  SRC_BIN_DIR="${SRC_ROOT}/bin"
  SRC_PURE_RT_ARCHIVE="${SRC_ROOT}/lib/zed/rt/libzed_rt_pure.a"
  SRC_PURE_START_OBJ="${SRC_ROOT}/lib/zed/rt/zed_start.o"
  SRC_BACKENDS_DIR="${SRC_ROOT}/lib/zed/backends"

  for _bad_sub in lib lib64 Lib Lib64 LIB LIB64; do
    if [ -e "${SRC_BIN_DIR}/${_bad_sub}" ] || [ -L "${SRC_BIN_DIR}/${_bad_sub}" ]; then
      die "forbidden bin/lib directory present in archive: ${SRC_BIN_DIR}/${_bad_sub}"
    fi
  done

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

  HAS_PURE_RT_ARCHIVE=0
  HAS_PURE_START_OBJ=0
  if [ "${ZED_REQUIRE_PURE_RT:-0}" = "1" ] \
    || [ -e "$SRC_PURE_RT_ARCHIVE" ] || [ -L "$SRC_PURE_RT_ARCHIVE" ] \
    || [ -e "$SRC_PURE_START_OBJ" ] || [ -L "$SRC_PURE_START_OBJ" ]; then
    [ -s "$SRC_PURE_RT_ARCHIVE" ] || die "expected pure-Zed runtime archive missing or empty in archive: lib/zed/rt/libzed_rt_pure.a"
    [ -s "$SRC_PURE_START_OBJ" ] || die "expected pure-Zed startup object missing or empty in archive: lib/zed/rt/zed_start.o"
    HAS_PURE_RT_ARCHIVE=1
    HAS_PURE_START_OBJ=1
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

  # Normalize INSTALL_DIR (repeated slashes, /./ segments, trailing slashes) so ~/.local/bin/
  # and ~/.local/bin/. resolve cleanly to ~/.local/bin and PREFIX_DIR to ~/.local (NEVER bin/lib).
  NORM_INSTALL_DIR="$(normalize_path_lexical "$INSTALL_DIR")"
  case "$NORM_INSTALL_DIR" in
    ..|../*|*/..|*/../*)
      die "refusing path traversal in install directory: ${INSTALL_DIR}"
      ;;
  esac

  case "$(basename "$NORM_INSTALL_DIR")" in
    bin) PREFIX_DIR="$(dirname "$NORM_INSTALL_DIR")" ;;
    [Bb][Ii][Nn]) PREFIX_DIR="$(dirname "$NORM_INSTALL_DIR")" ;;
    *)   PREFIX_DIR="$NORM_INSTALL_DIR" ;;
  esac
  case "$PREFIX_DIR" in
    /)
      RT_PURE_DIR="/lib/zed/rt"
      DEFAULT_BACKENDS_DIR="/lib/zed/backends"
      ;;
    *)
      RT_PURE_DIR="${PREFIX_DIR}/lib/zed/rt"
      DEFAULT_BACKENDS_DIR="${PREFIX_DIR}/lib/zed/backends"
      ;;
  esac

  BACKENDS_DIR="$(normalize_path_lexical "${ZED_LIB_DIR:-$DEFAULT_BACKENDS_DIR}")"
  assert_no_forbidden_bin_lib "pure-Zed runtime directory" "$RT_PURE_DIR"
  assert_no_forbidden_bin_lib "backend directory" "$BACKENDS_DIR"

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
  if [ "$HAS_PURE_RT_ARCHIVE" -eq 1 ]; then
    install -m 0644 "$SRC_PURE_RT_ARCHIVE" "${STAGE_DIR}/libzed_rt_pure.a"
  fi
  if [ "$HAS_PURE_START_OBJ" -eq 1 ]; then
    install -m 0644 "$SRC_PURE_START_OBJ" "${STAGE_DIR}/zed_start.o"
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

  BACKUP_DIR="$(mktemp -d "${NORM_INSTALL_DIR}/.zedpl-backup.XXXXXX")"
  mkdir -p "${BACKUP_DIR}/bin"
  for bin in $INSTALL_BINS; do
    DST="${NORM_INSTALL_DIR}/${bin}"
    if [ -L "$DST" ] || [ -f "$DST" ]; then
      cp -P "$DST" "${BACKUP_DIR}/bin/${bin}" \
        || die "failed to back up existing ${bin} before swap; active installation untouched"
    fi
  done
  if [ "$HAS_PURE_RT_ARCHIVE" -eq 1 ] && { [ -L "${RT_PURE_DIR}/libzed_rt_pure.a" ] || [ -f "${RT_PURE_DIR}/libzed_rt_pure.a" ]; }; then
    cp -P "${RT_PURE_DIR}/libzed_rt_pure.a" "${BACKUP_DIR}/libzed_rt_pure.a" \
      || die "failed to back up existing libzed_rt_pure.a before swap; active installation untouched"
  fi
  if [ "$HAS_PURE_START_OBJ" -eq 1 ] && { [ -L "${RT_PURE_DIR}/zed_start.o" ] || [ -f "${RT_PURE_DIR}/zed_start.o" ]; }; then
    cp -P "${RT_PURE_DIR}/zed_start.o" "${BACKUP_DIR}/zed_start.o" \
      || die "failed to back up existing zed_start.o before swap; active installation untouched"
  fi
  if [ "$HAS_BACKENDS" -eq 1 ]; then
    mkdir -p "${BACKUP_DIR}/backends"
    for be_file in "${STAGE_DIR}/backends"/libzed_*; do
      if [ -e "$be_file" ] || [ -L "$be_file" ]; then
        be_name="$(basename "$be_file")"
        if [ -L "${BACKENDS_DIR}/${be_name}" ] || [ -f "${BACKENDS_DIR}/${be_name}" ]; then
          cp -P "${BACKENDS_DIR}/${be_name}" "${BACKUP_DIR}/backends/${be_name}" \
            || die "failed to back up existing ${be_name} before swap; active installation untouched"
        fi
      fi
    done
  fi

  for bin in $INSTALL_BINS; do
    DST="${NORM_INSTALL_DIR}/${bin}"
    if { [ -d "$DST" ] && [ ! -L "$DST" ]; } || ! mv -f "${STAGE_DIR}/${bin}" "$DST"; then
      rollback_update
      die "failed to install ${bin} into ${NORM_INSTALL_DIR}; rolled back previous installation"
    fi
    MOVED_BINS="${MOVED_BINS} ${bin}"
  done
  if [ "$HAS_PURE_RT_ARCHIVE" -eq 1 ]; then
    DST="${RT_PURE_DIR}/libzed_rt_pure.a"
    if ! mkdir -p "$RT_PURE_DIR" || { [ -d "$DST" ] && [ ! -L "$DST" ]; } || ! mv -f "${STAGE_DIR}/libzed_rt_pure.a" "$DST"; then
      rollback_update
      die "failed to install libzed_rt_pure.a into ${RT_PURE_DIR}; rolled back previous installation"
    fi
    MOVED_PURE_RT_ARCHIVE=1
  fi
  if [ "$HAS_PURE_START_OBJ" -eq 1 ]; then
    DST="${RT_PURE_DIR}/zed_start.o"
    if ! mkdir -p "$RT_PURE_DIR" || { [ -d "$DST" ] && [ ! -L "$DST" ]; } || ! mv -f "${STAGE_DIR}/zed_start.o" "$DST"; then
      rollback_update
      die "failed to install zed_start.o into ${RT_PURE_DIR}; rolled back previous installation"
    fi
    MOVED_PURE_START_OBJ=1
  fi
  if [ "$HAS_BACKENDS" -eq 1 ]; then
    if ! mkdir -p "$BACKENDS_DIR"; then
      rollback_update
      die "failed to create backend directory ${BACKENDS_DIR}; rolled back previous installation"
    fi
    for be_file in "${STAGE_DIR}/backends"/libzed_*; do
      if [ -e "$be_file" ] || [ -L "$be_file" ]; then
        be_name="$(basename "$be_file")"
        DST="${BACKENDS_DIR}/${be_name}"
        if { [ -d "$DST" ] && [ ! -L "$DST" ]; } || ! mv -f "$be_file" "$DST"; then
          rollback_update
          die "failed to install backend dynlib ${be_name} into ${BACKENDS_DIR}; rolled back previous installation"
        fi
        MOVED_BACKENDS="${MOVED_BACKENDS} ${be_name}"
      fi
    done
    rmdir "${STAGE_DIR}/backends" 2>/dev/null || true
  fi
  rm -rf "$BACKUP_DIR"
  BACKUP_DIR=""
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
