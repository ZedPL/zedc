#!/bin/sh
# scripts/package_libzed_3tier.sh
# Pure POSIX sh helper for staging, monotonic mtime stamping, and verifying
# the 3-tier libzed distribution layout:
#   <prefix>/{lib,lib64}/libzed/
#     src/                       (Tier 1: pure-Zed .zed sources,     mtime T0)
#     zir/                       (Tier 2: pre-compiled .zir IR,      mtime T1)
#     libzed.{so,dylib,dll,wasm} (Tier 3: compiled shared lib/wasm,  mtime T2)
#     .zed_meta                  (libzed.meta/v1 manifest,           mtime T2)
#
# Invariant: max_mtime(src/) < min_mtime(zir/) <= max_mtime(zir/) < mtime(libzed.*)
#            and max_mtime(zir/) < mtime(.zed_meta)
# Security:  NEVER stages or accepts bin/lib, bin/lib64, or '..' path traversal.
set -eu

DEFAULT_BASE_EPOCH="${SOURCE_DATE_EPOCH:-1767225600}"
DEFAULT_STEP=60
SCHEMA_VERSION="libzed.meta/v1"

die() {
  printf 'ERROR: %s\n' "$*" >&2
  exit 1
}

usage() {
  cat <<'EOF'
Usage:
  package_libzed_3tier.sh stage --stage-root <dir> --src-dir <dir> --zir-dir <dir> --lib-file <file>
      [--lib-subdir lib|lib64] [--meta-file <file>] [--version <ver>] [--target <triple>]
      [--base-epoch <epoch>] [--step <seconds>]

  package_libzed_3tier.sh stamp --libzed-dir <dir> [--base-epoch <epoch>] [--step <seconds>]

  package_libzed_3tier.sh verify --libzed-dir <dir> [--stage-root <dir>]

  package_libzed_3tier.sh --self-test
EOF
}

is_uint() {
  case "$1" in
    ''|*[!0-9]*) return 1 ;;
    *) return 0 ;;
  esac
}

validate_safe_path() {
  p="$1"
  label="$2"
  [ -n "$p" ] || die "${label}: path must not be empty"
  # Normalize repeated slashes for lexical bin/lib check
  norm="$(printf '%s' "$p" | sed -e 's#//*#/#g' -e 's#/$##')"
  case "/$norm/" in
    */../*)
      die "${label}: path traversal ('..') is forbidden: ${p}"
      ;;
    */bin/lib/*|*/bin/lib64/*)
      die "${label}: forbidden bin/lib or bin/lib64 path: ${p}"
      ;;
  esac
}

check_no_bin_lib_under_root() {
  root="$1"
  for bad in lib lib64; do
    if [ -e "${root}/bin/${bad}" ] || [ -L "${root}/bin/${bad}" ]; then
      die "forbidden nested bin/${bad} directory present under stage root: ${root}/bin/${bad}"
    fi
  done
}

is_canonical_lib_name() {
  case "$1" in
    libzed.so|libzed.dylib|libzed.dll|libzed.wasm) return 0 ;;
    *) return 1 ;;
  esac
}

get_mtime() {
  target="$1"
  if m="$(stat -c %Y "$target" 2>/dev/null)"; then
    printf '%s\n' "$m"
    return 0
  fi
  if m="$(stat -f %m "$target" 2>/dev/null)"; then
    printf '%s\n' "$m"
    return 0
  fi
  die "unable to read mtime via stat for: ${target}"
}

touch_epoch() {
  epoch="$1"
  target="$2"
  if touch -d "@${epoch}" "$target" 2>/dev/null; then
    return 0
  fi
  if ts="$(date -u -r "$epoch" '+%Y%m%d%H%M.%S' 2>/dev/null)"; then
    TZ=UTC touch -t "$ts" "$target"
    return 0
  fi
  die "unable to set mtime epoch ${epoch} on: ${target}"
}

stamp_tree_epoch() {
  dir="$1"
  epoch="$2"
  # Stamp regular files first, then directories deepest-first so dir mtimes stick.
  find "$dir" -type f | while IFS= read -r f; do
    touch_epoch "$epoch" "$f"
  done
  find "$dir" -depth -type d | while IFS= read -r d; do
    touch_epoch "$epoch" "$d"
  done
}

detect_single_lib_file() {
  libzed_dir="$1"
  found=""
  count=0
  for cand in libzed.so libzed.dylib libzed.dll libzed.wasm; do
    if [ -e "${libzed_dir}/${cand}" ] || [ -L "${libzed_dir}/${cand}" ]; then
      count=$((count + 1))
      found="$cand"
    fi
  done
  if [ "$count" -eq 0 ]; then
    die "missing Tier 3 library in ${libzed_dir} (expected one of libzed.{so,dylib,dll,wasm})"
  fi
  if [ "$count" -gt 1 ]; then
    die "multiple conflicting Tier 3 libzed.* libraries found in ${libzed_dir}"
  fi
  printf '%s\n' "$found"
}

write_default_meta() {
  meta_out="$1"
  version="$2"
  target="$3"
  lib_name="$4"
  src_count="$5"
  zir_count="$6"
  t0="$7"
  t1="$8"
  t2="$9"
  cat >"$meta_out" <<EOF
schema_version=${SCHEMA_VERSION}
package=libzed
version=${version}
target=${target}
tier1_src=src
tier2_zir=zir
tier3_lib=${lib_name}
src_file_count=${src_count}
zir_file_count=${zir_count}
mtime_src_epoch=${t0}
mtime_zir_epoch=${t1}
mtime_lib_epoch=${t2}
mtime_meta_epoch=${t2}
monotonic_invariant=src<zir<lib
EOF
}

update_meta_epochs_if_present() {
  meta_file="$1"
  t0="$2"
  t1="$3"
  t2="$4"
  [ -f "$meta_file" ] || return 0
  tmp_meta="${meta_file}.tmp.$$"
  sed \
    -e "s/^mtime_src_epoch=.*/mtime_src_epoch=${t0}/" \
    -e "s/^mtime_zir_epoch=.*/mtime_zir_epoch=${t1}/" \
    -e "s/^mtime_lib_epoch=.*/mtime_lib_epoch=${t2}/" \
    -e "s/^mtime_meta_epoch=.*/mtime_meta_epoch=${t2}/" \
    "$meta_file" >"$tmp_meta"
  mv "$tmp_meta" "$meta_file"
}

cmd_stamp() {
  libzed_dir=""
  base_epoch="$DEFAULT_BASE_EPOCH"
  step="$DEFAULT_STEP"

  while [ $# -gt 0 ]; do
    case "$1" in
      --libzed-dir)
        [ $# -ge 2 ] || die "--libzed-dir requires a value"
        libzed_dir="$2"
        shift 2
        ;;
      --base-epoch)
        [ $# -ge 2 ] || die "--base-epoch requires a value"
        base_epoch="$2"
        shift 2
        ;;
      --step)
        [ $# -ge 2 ] || die "--step requires a value"
        step="$2"
        shift 2
        ;;
      *)
        die "unknown option for stamp: $1"
        ;;
    esac
  done

  [ -n "$libzed_dir" ] || die "stamp requires --libzed-dir <dir>"
  validate_safe_path "$libzed_dir" "libzed-dir"
  is_uint "$base_epoch" || die "--base-epoch must be a non-negative integer: ${base_epoch}"
  is_uint "$step" || die "--step must be a positive integer: ${step}"
  [ "$step" -gt 0 ] || die "--step must be > 0"
  [ -d "$libzed_dir" ] || die "libzed directory does not exist: ${libzed_dir}"
  [ -d "${libzed_dir}/src" ] || die "missing Tier 1 directory: ${libzed_dir}/src"
  [ -d "${libzed_dir}/zir" ] || die "missing Tier 2 directory: ${libzed_dir}/zir"

  lib_name="$(detect_single_lib_file "$libzed_dir")"
  meta_file="${libzed_dir}/.zed_meta"
  [ -f "$meta_file" ] || die "missing required metadata file: ${meta_file}"

  t0="$base_epoch"
  t1=$((base_epoch + step))
  t2=$((base_epoch + step + step))

  update_meta_epochs_if_present "$meta_file" "$t0" "$t1" "$t2"
  stamp_tree_epoch "${libzed_dir}/src" "$t0"
  stamp_tree_epoch "${libzed_dir}/zir" "$t1"
  touch_epoch "$t2" "${libzed_dir}/${lib_name}"
  touch_epoch "$t2" "$meta_file"
  touch_epoch "$t2" "$libzed_dir"

  cmd_verify --libzed-dir "$libzed_dir"
}

cmd_verify() {
  libzed_dir=""
  stage_root=""

  while [ $# -gt 0 ]; do
    case "$1" in
      --libzed-dir)
        [ $# -ge 2 ] || die "--libzed-dir requires a value"
        libzed_dir="$2"
        shift 2
        ;;
      --stage-root)
        [ $# -ge 2 ] || die "--stage-root requires a value"
        stage_root="$2"
        shift 2
        ;;
      *)
        die "unknown option for verify: $1"
        ;;
    esac
  done

  [ -n "$libzed_dir" ] || die "verify requires --libzed-dir <dir>"
  validate_safe_path "$libzed_dir" "libzed-dir"
  if [ -n "$stage_root" ]; then
    validate_safe_path "$stage_root" "stage-root"
    check_no_bin_lib_under_root "$stage_root"
  fi

  [ -d "$libzed_dir" ] && [ ! -L "$libzed_dir" ] || die "libzed dir missing or symlink: ${libzed_dir}"
  [ -d "${libzed_dir}/src" ] && [ ! -L "${libzed_dir}/src" ] || die "Tier 1 src/ missing or symlink: ${libzed_dir}/src"
  [ -d "${libzed_dir}/zir" ] && [ ! -L "${libzed_dir}/zir" ] || die "Tier 2 zir/ missing or symlink: ${libzed_dir}/zir"

  # Reject any symlinks inside src/ or zir/
  if [ -n "$(find "${libzed_dir}/src" "${libzed_dir}/zir" -type l 2>/dev/null)" ]; then
    die "symlinks are forbidden inside ${libzed_dir}/src or ${libzed_dir}/zir"
  fi

  lib_name="$(detect_single_lib_file "$libzed_dir")"
  lib_path="${libzed_dir}/${lib_name}"
  if [ ! -f "$lib_path" ] || [ -L "$lib_path" ] || [ ! -s "$lib_path" ]; then
    die "Tier 3 library must be a non-empty regular file (not symlink): ${lib_path}"
  fi

  meta_file="${libzed_dir}/.zed_meta"
  if [ ! -f "$meta_file" ] || [ -L "$meta_file" ] || [ ! -s "$meta_file" ]; then
    die "required .zed_meta missing, empty, or symlink: ${meta_file}"
  fi

  grep -Fxq "schema_version=${SCHEMA_VERSION}" "$meta_file" \
    || die ".zed_meta missing required schema_version=${SCHEMA_VERSION}"
  grep -Fxq "package=libzed" "$meta_file" \
    || die ".zed_meta missing required package=libzed"
  grep -Fxq "tier1_src=src" "$meta_file" \
    || die ".zed_meta missing required tier1_src=src"
  grep -Fxq "tier2_zir=zir" "$meta_file" \
    || die ".zed_meta missing required tier2_zir=zir"
  grep -Fxq "tier3_lib=${lib_name}" "$meta_file" \
    || die ".zed_meta tier3_lib does not match staged library ${lib_name}"

  # Collect src/ stats: require >= 1 non-empty .zed file, compute max mtime across all files
  src_list="$(find "${libzed_dir}/src" -type f)"
  [ -n "$src_list" ] || die "Tier 1 src/ contains no files"
  src_zed_count=0
  max_src_mtime=""
  tmp_src_stats="$(mktemp)"
  find "${libzed_dir}/src" -type f >"$tmp_src_stats"
  while IFS= read -r f; do
    [ -s "$f" ] || { rm -f "$tmp_src_stats"; die "empty file in Tier 1 src/: ${f}"; }
    case "$f" in
      *.zed) src_zed_count=$((src_zed_count + 1)) ;;
    esac
    m="$(get_mtime "$f")"
    if [ -z "$max_src_mtime" ] || [ "$m" -gt "$max_src_mtime" ]; then
      max_src_mtime="$m"
    fi
  done <"$tmp_src_stats"
  rm -f "$tmp_src_stats"
  [ "$src_zed_count" -ge 1 ] || die "Tier 1 src/ must contain at least one .zed source file"

  # Collect zir/ stats: require >= 1 non-empty .zir file, compute min and max mtime
  zir_list="$(find "${libzed_dir}/zir" -type f)"
  [ -n "$zir_list" ] || die "Tier 2 zir/ contains no files"
  zir_file_count=0
  min_zir_mtime=""
  max_zir_mtime=""
  tmp_zir_stats="$(mktemp)"
  find "${libzed_dir}/zir" -type f >"$tmp_zir_stats"
  while IFS= read -r f; do
    [ -s "$f" ] || { rm -f "$tmp_zir_stats"; die "empty file in Tier 2 zir/: ${f}"; }
    case "$f" in
      *.zir) zir_file_count=$((zir_file_count + 1)) ;;
    esac
    m="$(get_mtime "$f")"
    if [ -z "$min_zir_mtime" ] || [ "$m" -lt "$min_zir_mtime" ]; then
      min_zir_mtime="$m"
    fi
    if [ -z "$max_zir_mtime" ] || [ "$m" -gt "$max_zir_mtime" ]; then
      max_zir_mtime="$m"
    fi
  done <"$tmp_zir_stats"
  rm -f "$tmp_zir_stats"
  [ "$zir_file_count" -ge 1 ] || die "Tier 2 zir/ must contain at least one .zir file"

  lib_mtime="$(get_mtime "$lib_path")"
  meta_mtime="$(get_mtime "$meta_file")"

  # Enforce strict monotonic ordering: max(src) < min(zir) <= max(zir) < lib_mtime
  if [ "$max_src_mtime" -ge "$min_zir_mtime" ]; then
    die "monotonic mtime violation: max(src)=${max_src_mtime} >= min(zir)=${min_zir_mtime} (require src < zir)"
  fi
  if [ "$max_zir_mtime" -ge "$lib_mtime" ]; then
    die "monotonic mtime violation: max(zir)=${max_zir_mtime} >= mtime(${lib_name})=${lib_mtime} (require zir < lib)"
  fi
  if [ "$max_zir_mtime" -ge "$meta_mtime" ]; then
    die "monotonic mtime violation: max(zir)=${max_zir_mtime} >= mtime(.zed_meta)=${meta_mtime} (require zir < .zed_meta)"
  fi

  printf 'OK: libzed 3-tier verified (%s): src_zed=%d (max=%s) < zir=%d (min=%s,max=%s) < %s (%s), .zed_meta (%s)\n' \
    "$libzed_dir" "$src_zed_count" "$max_src_mtime" "$zir_file_count" "$min_zir_mtime" "$max_zir_mtime" \
    "$lib_name" "$lib_mtime" "$meta_mtime"
}

cmd_stage() {
  stage_root=""
  src_dir=""
  zir_dir=""
  lib_file=""
  lib_subdir="lib"
  meta_file=""
  version="0.9.1"
  target="unknown"
  base_epoch="$DEFAULT_BASE_EPOCH"
  step="$DEFAULT_STEP"

  while [ $# -gt 0 ]; do
    case "$1" in
      --stage-root)
        [ $# -ge 2 ] || die "--stage-root requires a value"
        stage_root="$2"
        shift 2
        ;;
      --src-dir)
        [ $# -ge 2 ] || die "--src-dir requires a value"
        src_dir="$2"
        shift 2
        ;;
      --zir-dir)
        [ $# -ge 2 ] || die "--zir-dir requires a value"
        zir_dir="$2"
        shift 2
        ;;
      --lib-file)
        [ $# -ge 2 ] || die "--lib-file requires a value"
        lib_file="$2"
        shift 2
        ;;
      --lib-subdir)
        [ $# -ge 2 ] || die "--lib-subdir requires a value"
        lib_subdir="$2"
        shift 2
        ;;
      --meta-file)
        [ $# -ge 2 ] || die "--meta-file requires a value"
        meta_file="$2"
        shift 2
        ;;
      --version)
        [ $# -ge 2 ] || die "--version requires a value"
        version="$2"
        shift 2
        ;;
      --target)
        [ $# -ge 2 ] || die "--target requires a value"
        target="$2"
        shift 2
        ;;
      --base-epoch)
        [ $# -ge 2 ] || die "--base-epoch requires a value"
        base_epoch="$2"
        shift 2
        ;;
      --step)
        [ $# -ge 2 ] || die "--step requires a value"
        step="$2"
        shift 2
        ;;
      *)
        die "unknown option for stage: $1"
        ;;
    esac
  done

  [ -n "$stage_root" ] || die "stage requires --stage-root <dir>"
  [ -n "$src_dir" ] || die "stage requires --src-dir <dir>"
  [ -n "$zir_dir" ] || die "stage requires --zir-dir <dir>"
  [ -n "$lib_file" ] || die "stage requires --lib-file <file>"

  case "$lib_subdir" in
    lib|lib64) ;;
    *) die "--lib-subdir must be 'lib' or 'lib64' (got: ${lib_subdir})" ;;
  esac

  validate_safe_path "$stage_root" "stage-root"
  validate_safe_path "$src_dir" "src-dir"
  validate_safe_path "$zir_dir" "zir-dir"
  validate_safe_path "$lib_file" "lib-file"
  is_uint "$base_epoch" || die "--base-epoch must be a non-negative integer: ${base_epoch}"
  is_uint "$step" || die "--step must be a positive integer: ${step}"
  [ "$step" -gt 0 ] || die "--step must be > 0"

  [ -d "$src_dir" ] || die "--src-dir does not exist: ${src_dir}"
  [ -d "$zir_dir" ] || die "--zir-dir does not exist: ${zir_dir}"
  [ -f "$lib_file" ] && [ ! -L "$lib_file" ] && [ -s "$lib_file" ] \
    || die "--lib-file must be a non-empty regular file (not symlink): ${lib_file}"

  lib_name="$(basename "$lib_file")"
  is_canonical_lib_name "$lib_name" \
    || die "--lib-file basename must be libzed.so, libzed.dylib, libzed.dll, or libzed.wasm (got: ${lib_name})"

  check_no_bin_lib_under_root "$stage_root"

  dest_dir="${stage_root}/${lib_subdir}/libzed"
  validate_safe_path "$dest_dir" "dest-dir"

  rm -rf "$dest_dir"
  mkdir -p "${dest_dir}/src" "${dest_dir}/zir"

  cp -R "${src_dir}/." "${dest_dir}/src/"
  cp -R "${zir_dir}/." "${dest_dir}/zir/"
  cp "$lib_file" "${dest_dir}/${lib_name}"

  case "$lib_name" in
    libzed.wasm) chmod 0644 "${dest_dir}/${lib_name}" ;;
    *)           chmod 0755 "${dest_dir}/${lib_name}" ;;
  esac

  src_count="$(find "${dest_dir}/src" -type f -name '*.zed' | wc -l | tr -d ' ')"
  zir_count="$(find "${dest_dir}/zir" -type f -name '*.zir' | wc -l | tr -d ' ')"

  t0="$base_epoch"
  t1=$((base_epoch + step))
  t2=$((base_epoch + step + step))

  if [ -n "$meta_file" ]; then
    [ -f "$meta_file" ] && [ ! -L "$meta_file" ] && [ -s "$meta_file" ] \
      || die "--meta-file must be a non-empty regular file: ${meta_file}"
    cp "$meta_file" "${dest_dir}/.zed_meta"
    chmod 0644 "${dest_dir}/.zed_meta"
  else
    write_default_meta "${dest_dir}/.zed_meta" "$version" "$target" "$lib_name" \
      "$src_count" "$zir_count" "$t0" "$t1" "$t2"
    chmod 0644 "${dest_dir}/.zed_meta"
  fi

  stamp_tree_epoch "${dest_dir}/src" "$t0"
  stamp_tree_epoch "${dest_dir}/zir" "$t1"
  touch_epoch "$t2" "${dest_dir}/${lib_name}"
  touch_epoch "$t2" "${dest_dir}/.zed_meta"
  touch_epoch "$t2" "$dest_dir"

  cmd_verify --libzed-dir "$dest_dir" --stage-root "$stage_root"
}

cmd_self_test() {
  tmp_root="$(mktemp -d)"
  trap 'rm -rf "$tmp_root"' EXIT INT TERM

  mkdir -p "${tmp_root}/in_src/std" "${tmp_root}/in_zir/std"
  printf 'module std.core\nid(x: int) -> int = x\n' >"${tmp_root}/in_src/std/core.zed"
  printf 'ZIR_V1_CORE_PAYLOAD\n' >"${tmp_root}/in_zir/std/core.zir"

  for ext in so dylib dll wasm; do
    lib_in="${tmp_root}/libzed.${ext}"
    printf 'LIBZED_BINARY_%s\n' "$ext" >"$lib_in"
    stage_dir="${tmp_root}/stage_${ext}"
    mkdir -p "${stage_dir}/bin"
    cmd_stage \
      --stage-root "$stage_dir" \
      --src-dir "${tmp_root}/in_src" \
      --zir-dir "${tmp_root}/in_zir" \
      --lib-file "$lib_in" \
      --version "0.9.1" \
      --target "self-test-${ext}" \
      --base-epoch 1767225600 \
      --step 60 >/dev/null
  done

  # Negative control 1: equal mtime (src == zir) must fail verify
  touch_epoch 1767225660 "${tmp_root}/stage_so/lib/libzed/src/std/core.zed"
  if ( cmd_verify --libzed-dir "${tmp_root}/stage_so/lib/libzed" ) >/dev/null 2>&1; then
    die "self-test failed: equal src/zir mtime was not rejected"
  fi

  # Repair via stamp and re-verify
  cmd_stamp --libzed-dir "${tmp_root}/stage_so/lib/libzed" --base-epoch 1767225600 --step 60 >/dev/null

  # Negative control 2: missing .zed_meta must fail verify
  rm -f "${tmp_root}/stage_dylib/lib/libzed/.zed_meta"
  if ( cmd_verify --libzed-dir "${tmp_root}/stage_dylib/lib/libzed" ) >/dev/null 2>&1; then
    die "self-test failed: missing .zed_meta was not rejected"
  fi

  # Negative control 3: forbidden bin/lib must fail verify
  mkdir -p "${tmp_root}/stage_wasm/bin/lib"
  if ( cmd_verify --libzed-dir "${tmp_root}/stage_wasm/lib/libzed" --stage-root "${tmp_root}/stage_wasm" ) >/dev/null 2>&1; then
    die "self-test failed: forbidden bin/lib under stage-root was not rejected"
  fi

  printf 'PASS: package_libzed_3tier.sh self-test passed (so, dylib, dll, wasm + negative controls)\n'
}

if [ $# -lt 1 ]; then
  usage >&2
  exit 2
fi

subcmd="$1"
shift
case "$subcmd" in
  stage)       cmd_stage "$@" ;;
  stamp)       cmd_stamp "$@" ;;
  verify)      cmd_verify "$@" ;;
  --self-test) cmd_self_test ;;
  -h|--help)   usage ;;
  *)           die "unknown subcommand: ${subcmd}" ;;
esac
