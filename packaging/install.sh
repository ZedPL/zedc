#!/usr/bin/env sh
# ZedPL Universal Installer for Linux and macOS (https://zedpl.org/install.sh)
# Installs zedc (host-only static compiler/LSP/MCP), zedc-cross (cross-target driver),
# zedi (interpreter/JIT/REPL), zedsh (shell), pure-Zed runtime (lib/zed/rt/libzed_rt_pure.a,
# lib/zed/rt/zed_start.o), orthogonal backend dynlibs (lib/zed/backends/libzed_*),
# and 3-tier libzed standard library (lib/libzed/{src/,zir/,libzed.{so,dylib},.zed_meta})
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

is_libzed_source_checkout() {
  _target_dir="$1"
  if [ -d "$_target_dir" ]; then
    if [ -e "${_target_dir}/.git" ] || [ -L "${_target_dir}/.git" ] \
      || [ -e "${_target_dir}/zed.manifest" ] || [ -L "${_target_dir}/zed.manifest" ]; then
      return 0
    fi
  fi
  return 1
}

assert_not_libzed_source_checkout() {
  _target_dir="$1"
  if is_libzed_source_checkout "$_target_dir"; then
    say "error: refusing to overwrite libzed source checkout at '${_target_dir}' (contains .git or zed.manifest); unset ZED_LIBZED_DIR or choose an install directory"
    exit 1
  fi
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

file_mtime_epoch() {
  _f="$1"
  if _e="$(stat -c '%Y' "$_f" 2>/dev/null)" && [ -n "$_e" ]; then
    printf '%s' "$_e"
  elif _e="$(stat -f '%m' "$_f" 2>/dev/null)" && [ -n "$_e" ]; then
    printf '%s' "$_e"
  else
    say "ERROR: unable to read mtime for ${_f}"
    return 1
  fi
}

verify_libzed_3tier_tree() {
  _lz_root="$1"
  _lz_lib_name="$2"
  [ -d "$_lz_root" ] && [ ! -L "$_lz_root" ] || {
    say "ERROR: 3-tier libzed directory missing or symlinked: ${_lz_root}"
    return 1
  }
  _lz_syms="$(find "$_lz_root" -type l 2>/dev/null | head -n 1 || true)"
  if [ -n "$_lz_syms" ]; then
    say "ERROR: symlink forbidden inside 3-tier libzed tree: ${_lz_syms}"
    return 1
  fi
  _lz_meta="${_lz_root}/.zed_meta"
  _lz_lib="${_lz_root}/${_lz_lib_name}"
  [ -f "$_lz_meta" ] && [ -s "$_lz_meta" ] || {
    say "ERROR: 3-tier libzed .zed_meta missing or empty: ${_lz_meta}"
    return 1
  }
  [ -f "$_lz_lib" ] && [ -s "$_lz_lib" ] || {
    say "ERROR: 3-tier libzed library missing or empty: ${_lz_lib}"
    return 1
  }
  [ -d "${_lz_root}/zir" ] || {
    say "ERROR: 3-tier libzed zir/ missing: ${_lz_root}/zir"
    return 1
  }

  _lz_schema="$(awk -F= '$1=="schema_version"{sub(/\r$/,"",$2); print $2; exit}' "$_lz_meta")"
  _lz_t3="$(awk -F= '$1=="tier3_lib"{sub(/\r$/,"",$2); print $2; exit}' "$_lz_meta")"
  _lz_prof="$(awk -F= '$1=="profile"{sub(/\r$/,"",$2); print $2; exit}' "$_lz_meta")"
  [ "$_lz_schema" = "libzed.meta/v1" ] || {
    say "ERROR: invalid .zed_meta schema_version '${_lz_schema}' in ${_lz_meta}"
    return 1
  }
  [ "$_lz_t3" = "$_lz_lib_name" ] || {
    say "ERROR: .zed_meta tier3_lib '${_lz_t3}' does not match expected '${_lz_lib_name}'"
    return 1
  }

  _lz_list="${ZED_TMPDIR}/.libzed_files.$$"
  _lz_mode="$(awk -F= '$1=="tier_mode"{sub(/\r$/,"",$2); print $2; exit}' "$_lz_meta")"
  if [ "$_lz_mode" = "zero-source" ]; then
    [ ! -e "${_lz_root}/src" ] || { say "ERROR: unexpected src/ in zero-source libzed"; return 1; }
    : > "$_lz_list" || return 1
  else
    [ -d "${_lz_root}/src" ] || { say "ERROR: 3-tier libzed src/ missing: ${_lz_root}/src"; return 1; }
    find "${_lz_root}/src" -type f -name '*.zed' > "$_lz_list" || return 1
  fi
  _lz_src_cnt=0
  _lz_max_src=0
  while IFS= read -r _lz_f; do
    [ -n "$_lz_f" ] || continue
    [ -s "$_lz_f" ] || { rm -f "$_lz_list"; say "ERROR: empty Tier-1 .zed file: ${_lz_f}"; return 1; }
    _lz_m="$(file_mtime_epoch "$_lz_f")" || { rm -f "$_lz_list"; return 1; }
    if [ "$_lz_src_cnt" -eq 0 ] || [ "$_lz_m" -gt "$_lz_max_src" ]; then
      _lz_max_src="$_lz_m"
    fi
    _lz_src_cnt=$((_lz_src_cnt + 1))
  done < "$_lz_list"

  find "${_lz_root}/zir" -type f -name '*.zir' > "$_lz_list"
  _lz_zir_cnt=0
  _lz_min_zir=0
  _lz_max_zir=0
  while IFS= read -r _lz_f; do
    [ -n "$_lz_f" ] || continue
    [ -s "$_lz_f" ] || { rm -f "$_lz_list"; say "ERROR: empty Tier-2 .zir file: ${_lz_f}"; return 1; }
    _lz_m="$(file_mtime_epoch "$_lz_f")" || { rm -f "$_lz_list"; return 1; }
    if [ "$_lz_zir_cnt" -eq 0 ] || [ "$_lz_m" -lt "$_lz_min_zir" ]; then
      _lz_min_zir="$_lz_m"
    fi
    if [ "$_lz_zir_cnt" -eq 0 ] || [ "$_lz_m" -gt "$_lz_max_zir" ]; then
      _lz_max_zir="$_lz_m"
    fi
    _lz_zir_cnt=$((_lz_zir_cnt + 1))
  done < "$_lz_list"
  rm -f "$_lz_list"

  if [ "$_lz_mode" != "zero-source" ] && [ "$_lz_prof" != "zero-source" ] && [ "$_lz_src_cnt" -eq 0 ]; then
    say "ERROR: 3-tier libzed src/ has no .zed files in ${_lz_root}"
    return 1
  fi
  if [ "$_lz_zir_cnt" -eq 0 ]; then
    say "ERROR: 3-tier libzed zir/ has no .zir files in ${_lz_root}"
    return 1
  fi

  _lz_lib_m="$(file_mtime_epoch "$_lz_lib")" || return 1
  _lz_meta_m="$(file_mtime_epoch "$_lz_meta")" || return 1

  if [ "$_lz_src_cnt" -gt 0 ] && [ "$_lz_max_src" -ge "$_lz_min_zir" ]; then
    say "ERROR: 3-tier libzed monotonic mtime violation: max(src)=${_lz_max_src} >= min(zir)=${_lz_min_zir}"
    return 1
  fi
  if [ "$_lz_min_zir" -gt "$_lz_max_zir" ] || [ "$_lz_max_zir" -ge "$_lz_lib_m" ]; then
    say "ERROR: 3-tier libzed monotonic mtime violation: max(zir)=${_lz_max_zir} >= mtime(${_lz_lib_name})=${_lz_lib_m}"
    return 1
  fi
  if [ "$_lz_max_zir" -ge "$_lz_meta_m" ]; then
    say "ERROR: 3-tier libzed monotonic mtime violation: max(zir)=${_lz_max_zir} >= mtime(.zed_meta)=${_lz_meta_m}"
    return 1
  fi
  return 0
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
  if [ "${MOVED_LIBZED:-0}" -eq 1 ]; then
    rm -rf "$LIBZED_DIR" 2>/dev/null || true
    if [ -e "${BACKUP_DIR}/libzed" ] || [ -L "${BACKUP_DIR}/libzed" ]; then
      mv -f "${BACKUP_DIR}/libzed" "$LIBZED_DIR" 2>/dev/null \
        || cp -a "${BACKUP_DIR}/libzed" "$LIBZED_DIR" 2>/dev/null \
        || cp -Rp "${BACKUP_DIR}/libzed" "$LIBZED_DIR" 2>/dev/null || true
    fi
  fi
}

shell_single_quote() {
  printf "'%s'" "$(printf '%s' "$1" | sed "s/'/'\\\\''/g")"
}

append_path_to_profile() {
  _prof_file="$1"
  _prof_line="$2"
  _prof_dir="$(dirname "$_prof_file")"
  if [ ! -d "$_prof_dir" ]; then
    mkdir -p "$_prof_dir" 2>/dev/null || return 1
  fi
  [ -w "$_prof_dir" ] || return 1
  if [ -e "$_prof_file" ]; then
    [ -f "$_prof_file" ] && [ -r "$_prof_file" ] && [ -w "$_prof_file" ] || return 1
    if grep -Fq "$NORM_INSTALL_DIR" "$_prof_file" 2>/dev/null; then
      return 2
    fi
  fi
  _prof_tmp="$(mktemp "${_prof_dir}/.zedpl-rc.XXXXXX" 2>/dev/null)" || return 1
  if [ -f "$_prof_file" ]; then
    if ! cp -p "$_prof_file" "$_prof_tmp" 2>/dev/null && ! cat "$_prof_file" > "$_prof_tmp"; then
      rm -f "$_prof_tmp" 2>/dev/null || true
      return 1
    fi
    if [ -s "$_prof_tmp" ] && [ "$(tail -c 1 "$_prof_tmp" | wc -l | tr -d '[:space:]')" -eq 0 ]; then
      printf '\n' >> "$_prof_tmp" || { rm -f "$_prof_tmp" 2>/dev/null || true; return 1; }
    fi
  else
    chmod 0644 "$_prof_tmp" 2>/dev/null || true
  fi
  if ! printf '\n# Added by ZedPL installer\n%s\n' "$_prof_line" >> "$_prof_tmp"; then
    rm -f "$_prof_tmp" 2>/dev/null || true
    return 1
  fi
  if ! mv -f "$_prof_tmp" "$_prof_file"; then
    rm -f "$_prof_tmp" 2>/dev/null || true
    return 1
  fi
  return 0
}

ensure_install_dir_in_path() {
  if [ "${ZED_NO_MODIFY_PATH:-0}" = "1" ] || [ -z "${HOME:-}" ] || [ ! -d "$HOME" ]; then
    say "Add ${NORM_INSTALL_DIR} to your PATH: export PATH=\"${NORM_INSTALL_DIR}:\$PATH\""
    return 0
  fi
  _q_dir="$(shell_single_quote "$NORM_INSTALL_DIR")"
  _sh_line="export PATH=${_q_dir}:\"\$PATH\""
  _fish_line="if not contains -- ${_q_dir} \$PATH; set -gx PATH ${_q_dir} \$PATH; end"
  _shell_name="$(basename "${SHELL:-}")"
  _updated=""
  _already=""

  _try_profile() {
    _tp_file="$1"
    _tp_line="$2"
    _rc=0
    append_path_to_profile "$_tp_file" "$_tp_line" || _rc=$?
    if [ "$_rc" -eq 0 ]; then
      _updated="${_updated} ${_tp_file}"
    elif [ "$_rc" -eq 2 ]; then
      _already="${_already} ${_tp_file}"
    fi
  }

  case "$_shell_name" in
    fish)
      _fish_cfg="${XDG_CONFIG_HOME:-$HOME/.config}/fish/config.fish"
      _try_profile "$_fish_cfg" "$_fish_line"
      ;;
    zsh)
      _zsh_cfg="${ZDOTDIR:-$HOME}/.zshrc"
      _try_profile "$_zsh_cfg" "$_sh_line"
      ;;
    bash)
      if [ "$OS_TAG" = "macos" ]; then
        _try_profile "${HOME}/.bash_profile" "$_sh_line"
        if [ -f "${HOME}/.bashrc" ]; then
          _try_profile "${HOME}/.bashrc" "$_sh_line"
        fi
      else
        _try_profile "${HOME}/.bashrc" "$_sh_line"
        if [ ! -f "${HOME}/.bashrc" ] || [ -f "${HOME}/.profile" ]; then
          _try_profile "${HOME}/.profile" "$_sh_line"
        fi
      fi
      ;;
    *)
      if [ "$OS_TAG" = "macos" ]; then
        _try_profile "${ZDOTDIR:-$HOME}/.zshrc" "$_sh_line"
      fi
      _try_profile "${HOME}/.profile" "$_sh_line"
      if [ -f "${HOME}/.bashrc" ]; then
        _try_profile "${HOME}/.bashrc" "$_sh_line"
      fi
      ;;
  esac

  if [ -n "$_updated" ]; then
    say "Added ${NORM_INSTALL_DIR} to PATH in:${_updated}"
    say "Restart your shell or run: export PATH=\"${NORM_INSTALL_DIR}:\$PATH\""
  elif [ -n "$_already" ]; then
    say "${NORM_INSTALL_DIR} is already configured in:${_already}"
    say "Restart your shell or run: export PATH=\"${NORM_INSTALL_DIR}:\$PATH\""
  else
    say "Add ${NORM_INSTALL_DIR} to your PATH: export PATH=\"${NORM_INSTALL_DIR}:\$PATH\""
  fi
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
    Linux)  OS_TAG="linux"; DYLIB_EXT="so" ;;
    Darwin) OS_TAG="macos"; DYLIB_EXT="dylib" ;;
    *)      die "unsupported OS: $OS (use https://zedpl.org/install.ps1 on Windows)" ;;
  esac
  LIBZED_LIB_NAME="libzed.${DYLIB_EXT}"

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
  MOVED_LIBZED=0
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
  SRC_LIBZED_DIR="${SRC_ROOT}/lib/libzed"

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

  HAS_LIBZED=0
  if [ -e "$SRC_LIBZED_DIR" ] || [ -L "$SRC_LIBZED_DIR" ] || [ "${ZED_REQUIRE_LIBZED:-0}" = "1" ]; then
    verify_libzed_3tier_tree "$SRC_LIBZED_DIR" "$LIBZED_LIB_NAME" \
      || die "3-tier libzed verification failed in archive: ${SRC_LIBZED_DIR}"
    HAS_LIBZED=1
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
      DEFAULT_LIBZED_DIR="/lib/libzed"
      ;;
    *)
      RT_PURE_DIR="${PREFIX_DIR}/lib/zed/rt"
      DEFAULT_BACKENDS_DIR="${PREFIX_DIR}/lib/zed/backends"
      DEFAULT_LIBZED_DIR="${PREFIX_DIR}/lib/libzed"
      ;;
  esac

  BACKENDS_DIR="$(normalize_path_lexical "${ZED_LIB_DIR:-$DEFAULT_BACKENDS_DIR}")"
  LIBZED_DIR="$(normalize_path_lexical "${ZED_LIBZED_DIR:-$DEFAULT_LIBZED_DIR}")"
  assert_no_forbidden_bin_lib "pure-Zed runtime directory" "$RT_PURE_DIR"
  assert_no_forbidden_bin_lib "backend directory" "$BACKENDS_DIR"
  assert_no_forbidden_bin_lib "libzed directory" "$LIBZED_DIR"
  assert_not_libzed_source_checkout "$LIBZED_DIR"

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
  if [ "$HAS_LIBZED" -eq 1 ]; then
    (cp -a "$SRC_LIBZED_DIR" "${STAGE_DIR}/libzed" 2>/dev/null || cp -Rp "$SRC_LIBZED_DIR" "${STAGE_DIR}/libzed") \
      || die "failed to stage 3-tier libzed from ${SRC_LIBZED_DIR}"
    verify_libzed_3tier_tree "${STAGE_DIR}/libzed" "$LIBZED_LIB_NAME" \
      || die "staged 3-tier libzed failed timestamp/layout verification; active installation untouched"
  fi

  for bin in $INSTALL_BINS; do
    [ -x "${STAGE_DIR}/${bin}" ] || die "staged binary is not executable: ${bin}"
    if ! banner="$("${STAGE_DIR}/${bin}" --version)"; then
      if [ "$OS_TAG" = "linux" ]; then
        die "pre-install verification failed for ${bin} --version (Linux prebuilt binaries require glibc 2.34+); active installation untouched"
      fi
      die "pre-install verification failed for ${bin} --version; active installation untouched"
    fi
    reported_version="$(printf '%s\n' "$banner" | awk 'NR==1 { sub(/\r$/, ""); print $2; exit }')"
    if [ "${reported_version#v}" != "${VERSION#v}" ]; then
      die "pre-install verification failed for ${bin} --version: expected ${VERSION#v}, got '${banner}'"
    fi
    if [ "$bin" = "zedc" ]; then ZEDC_VER_OUT="$banner"; fi
  done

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
  if [ "$HAS_LIBZED" -eq 1 ] && { [ -e "$LIBZED_DIR" ] || [ -L "$LIBZED_DIR" ]; }; then
    (cp -a "$LIBZED_DIR" "${BACKUP_DIR}/libzed" 2>/dev/null || cp -Rp "$LIBZED_DIR" "${BACKUP_DIR}/libzed") \
      || die "failed to back up existing 3-tier libzed before swap; active installation untouched"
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
  if [ "$HAS_LIBZED" -eq 1 ]; then
    if is_libzed_source_checkout "$LIBZED_DIR"; then
      rollback_update
      say "error: refusing to overwrite libzed source checkout at '${LIBZED_DIR}' (contains .git or zed.manifest); unset ZED_LIBZED_DIR or choose an install directory"
      exit 1
    fi
    LIBZED_PARENT="$(dirname "$LIBZED_DIR")"
    if ! mkdir -p "$LIBZED_PARENT"; then
      rollback_update
      die "failed to create libzed parent directory ${LIBZED_PARENT}; rolled back previous installation"
    fi
    MOVED_LIBZED=1
    if [ -e "$LIBZED_DIR" ] || [ -L "$LIBZED_DIR" ]; then
      if ! rm -rf "$LIBZED_DIR"; then
        rollback_update
        die "failed to replace existing libzed directory ${LIBZED_DIR}; rolled back previous installation"
      fi
    fi
    if ! mv "${STAGE_DIR}/libzed" "$LIBZED_DIR"; then
      rollback_update
      die "failed to install 3-tier libzed into ${LIBZED_DIR}; rolled back previous installation"
    fi
    if ! verify_libzed_3tier_tree "$LIBZED_DIR" "$LIBZED_LIB_NAME"; then
      rollback_update
      die "post-install 3-tier libzed verification failed in ${LIBZED_DIR}; rolled back previous installation"
    fi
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
  if [ "$HAS_LIBZED" -eq 1 ]; then
    say "Installed 3-tier libzed to ${LIBZED_DIR}"
  fi
  IN_PATH=0
  OLD_IFS="$IFS"
  set -f
  IFS=":"
  for entry in ${PATH:-}; do
    case "$entry" in
      "~")   entry="${HOME:-$entry}" ;;
      "~/"*) entry="${HOME:-~}/${entry#\~/}" ;;
    esac
    norm_entry="$(normalize_path_lexical "$entry")"
    if [ "$norm_entry" = "$NORM_INSTALL_DIR" ]; then
      IN_PATH=1
      break
    fi
  done
  IFS="$OLD_IFS"
  set +f
  if [ "$IN_PATH" -eq 0 ]; then
    ensure_install_dir_in_path
  fi
  printf '%s\n' "$ZEDC_VER_OUT"
}

main "$@"
