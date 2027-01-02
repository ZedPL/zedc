#!/usr/bin/env bash
# Zero-Rust pure-Zed release build, hermetic Stage 2 -> Stage 3 -> Stage 4 fixpoint
# verification, four-binary standalone release staging (`bin/{zedc,zedc-cross,zedi,zedsh}`,
# `lib/zed/backends/libzed_{be,os}_*.{so,dylib,dll}`, plus pure-Zed Zero-C-Shim
# `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}` static runtime bundle — DEFAULT, fail-closed
# against legacy C shims), full pure-Zed test runner (native + riscv64 QEMU), and
# WASI/WASM bundle builder.
#
# Usage:
#   scripts/build_pure_zed_release.sh resolve-tag
#   scripts/build_pure_zed_release.sh resolve-commit
#   scripts/build_pure_zed_release.sh check-version-sync [--flake <path>] [--version-file <path>]
#   scripts/build_pure_zed_release.sh sync-version --tag <tag> [--version-file <path>]
#   scripts/build_pure_zed_release.sh sync-commit --commit <commit> [--cli-targets-file <path>] [--cli-parse-flags-file <path>]
#   scripts/build_pure_zed_release.sh bootstrap [--bootstrap-tag <tag>] [--bootstrap-sha256 <hex>] [--allow-latest] [--out <path>]
#   scripts/build_pure_zed_release.sh stage-pure-rt --stage-dir <dir> [--compiler <bin>] [--v21-compiler <bin>] [--target <id>] [--pure-rt-archive <path>] [--pure-start-obj <path>] [--valgrind-slab] [--jobs <N>] [--strict-compiler-env] [--dry-run]
#   scripts/build_pure_zed_release.sh boot-fixpoint --stage0 <bin> --out-dir <dir> [--jobs <N>] [--selfhost-timeout <secs>] [--timeout <secs>] [--ld <bin>] [--allow-shim-present] [--dry-run] [--json] [--keep-workdir]
#   scripts/build_pure_zed_release.sh build-native --target <id> --tag <tag> [--mode bins|full] [--zero-c-shim] [--skip-plugins|--pure-zed-plugins|--allow-c-plugins] [--ld <bin>] [--pure-rt-archive <path>] [--pure-start-obj <path>] [options]
#     NOTE: Standalone `bins/*` entrypoints (`--mode bins`, matching BOOT v27 Stage 5:
#           `zed/selfhost/bins/{zedc_host,zedc_cross,zedi,zedsh}/main.zed`) and Pure-Zed
#           Zero-C-Shim (`--zero-c-shim`) are DEFAULT and mandatory for release builds:
#           links against libzed_rt_pure.a + zed_start.o via ld.lld/ld -static -nostdlib,
#           fails closed if any legacy C shim or unresolved @foreign("c") libc import enters
#           release binaries, and refuses silent C-template compilation of the 12 native
#           backend plugins unless --skip-plugins (0 C compiler), --pure-zed-plugins (0 C
#           compiler on x86_64-linux/wasm32-wasi), or --allow-c-plugins is passed.
#           Pass `--mode full` to opt into legacy `zedc_full/*_main.zed` entrypoints.
#   scripts/build_pure_zed_release.sh build-stage1 --target <id> --tag <tag> [--zero-c-shim] [--ld <bin>] [--pure-rt-archive <path>] [--pure-start-obj <path>] [options]
#   scripts/build_pure_zed_release.sh stage-backends --target <id> --stage-dir <dir> [--cc <bin>] [--ld <bin>] [--tag <tag>] [--compiler <bin>] [--zero-c-shim] [--pure-zed-plugins|--allow-c-plugins]
#   scripts/build_pure_zed_release.sh stage-libzed-3tier --target <id> --tag <tag> --stage-dir <dir> [--libzed-dir <dir>] [--libzed-src-dir <dir>] [--libzed-zir-dir <dir>] [--libzed-lib-file <file>] [--lib-subdir lib|lib64] [--ld <bin>]
#   scripts/build_pure_zed_release.sh stage-wasi-bundle --tag <tag> --zedc-wasm <path> --cross-wasm <path> [--stage-dir <dir>] [--out-dir <dir>] [--libzed-dir <dir>] [--require-libzed|--skip-libzed] [--package-archive]
#   scripts/build_pure_zed_release.sh package-archive --target <id> --tag <tag> --stage-dir <dir> [--out-dir <dir>] [--zero-c-shim] [--skip-plugins] [--require-libzed]
#   scripts/build_pure_zed_release.sh test-manifest [--out <path>] [--json]
#   scripts/build_pure_zed_release.sh test-suite --bin-dir <dir> [--target <id>] [--runner <cmd>] [--ext <.exe>] [--tag <tag>] [--zero-c-shim] [--ld <bin>] [--pure-rt-archive <path>] [--pure-start-obj <path>] [--timeout <secs>] [--jobs <N>] [--skip-rtg] [--full-suites] [--suite <name>] [--shard <K/N>] [--expected-fail-manifest <path>] [--manifest-out <path>]
#   scripts/build_pure_zed_release.sh build-wasi --tag <tag> [--bootstrap-bin <path>] [--bootstrap-tag <tag>] [--bootstrap-sha256 <hex>] [--allow-latest] [--out-dir <dir>] [--stage-dir <dir>] [--no-archive]
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]:-$0}")/.." && pwd)"
DEFAULT_BUILD_MODE="bins"
BINS_HOST_MAIN="$REPO_ROOT/zed/selfhost/bins/zedc_host/main.zed"
BINS_CROSS_MAIN="$REPO_ROOT/zed/selfhost/bins/zedc_cross/main.zed"
BINS_ZEDI_MAIN="$REPO_ROOT/zed/selfhost/bins/zedi/main.zed"
BINS_ZEDSH_MAIN="$REPO_ROOT/zed/selfhost/bins/zedsh/main.zed"
HOST_MAIN="$BINS_HOST_MAIN"
CROSS_MAIN="$BINS_CROSS_MAIN"
ZEDI_MAIN="$BINS_ZEDI_MAIN"
ZEDSH_MAIN="$BINS_ZEDSH_MAIN"
BOOT_MAIN="$REPO_ROOT/zed/selfhost/zedc_full/boot_main.zed"
FULL_HOST_MAIN="$REPO_ROOT/zed/selfhost/zedc_full/host_main.zed"
FULL_CROSS_MAIN="$REPO_ROOT/zed/selfhost/zedc_full/cross_main.zed"
FULL_ZEDI_MAIN="$REPO_ROOT/zed/selfhost/zedc_full/zedi_main.zed"
FULL_ZEDSH_MAIN="$REPO_ROOT/zed/selfhost/zedc_full/zedsh_main.zed"
STAGE1_MAIN="$REPO_ROOT/zed/selfhost/stage1_driver/main.zed"
CLI_TARGETS_ZED="$REPO_ROOT/zed/selfhost/stage1_driver/cli_targets.zed"
CLI_PARSE_FLAGS_ZED="$REPO_ROOT/zed/selfhost/zedc_full/cli_parse_flags.zed"
VERSION_INFO_ZED="$REPO_ROOT/zed/selfhost/zedc/version_info.zed"
BUILD_BACKEND_DYNLIBS_SCRIPT="$REPO_ROOT/scripts/build_backend_dynlibs.sh"
PACKAGE_LIBZED_3TIER_SCRIPT="$REPO_ROOT/scripts/package_libzed_3tier.sh"
UNIFIED_PURE_RT_BUILDER="$REPO_ROOT/zed/selfhost/tooling/py_migrated/tests_s2/unified_rt_pure_driver.zed"
PURE_RT_GAP_DIR="$REPO_ROOT/zed/prelude/rt_exports_s1_gap"
PURE_RT_ECS_DIR="$REPO_ROOT/zed/prelude/rt_exports_s1_ecs"
PURE_RT_TAIL_DIR="$REPO_ROOT/zed/prelude/rt_exports_s1_tail"
PURE_RT_OS_DIR="$REPO_ROOT/zed/prelude/rt_exports_s1_os"
CROSS_RT_OBJ_EMITTER="$REPO_ROOT/zed/selfhost/tooling/py_migrated/tests_s4/emit_cross_target_rt_objs.zed"
DEFAULT_BOOTSTRAP_TAG="bootstrap-v0.9.1-seed"

CANONICAL_BACKEND_DYLIB_STEMS=(
  libzed_be_x64
  libzed_be_arm64
  libzed_be_riscv64
  libzed_be_wasm
  libzed_be_kintex7
  libzed_be_ptx
  libzed_be_spirv
  libzed_be_mcu
)
CANONICAL_OS_DYLIB_STEMS=(
  libzed_os_linux
  libzed_os_macos
  libzed_os_windows
  libzed_os_wasi
)

_CLEANUP_WASI_STAGE=""
_CLEANUP_SRC_STAGE=""
_CLEANUP_PURE_RT_WORK=""
_CLEANUP_BOOT_FIXPOINT_WORK=""

die() {
  echo "error: $*" >&2
  exit 1
}

is_release_version() {
  local LC_ALL=C
  local number='(0|[1-9][0-9]*)'
  local prerelease_id="($number|[0-9]*[A-Za-z-][0-9A-Za-z-]*)"
  local build_id='[0-9A-Za-z-]+'
  local version_re="^${number}\.${number}\.${number}(-${prerelease_id}(\.${prerelease_id})*)?(\+${build_id}(\.${build_id})*)?$"
  [[ "$1" =~ $version_re ]]
}

validate_release_tag() {
  local raw_tag="${1:-}"
  local ver="${raw_tag#v}"
  if ! is_release_version "$ver"; then
    die "invalid release tag '${raw_tag}' (expected SemVer like v0.9.1 or 0.9.1-rc.1)"
  fi
  printf '%s\n' "$ver"
}

resolve_source_tag() {
  local ver=""
  if [ -n "${GITHUB_REF:-}" ]; then
    case "$GITHUB_REF" in
      refs/tags/v*)
        local ref_tag="${GITHUB_REF#refs/tags/}"
        if is_release_version "${ref_tag#v}"; then
          printf '%s\n' "$ref_tag"
          return 0
        fi
        ;;
    esac
  fi
  if [ -f "$REPO_ROOT/flake.nix" ]; then
    ver="$(sed -n 's/^[[:space:]]*version[[:space:]]*=[[:space:]]*"\([^"]*\)".*/\1/p' "$REPO_ROOT/flake.nix" | awk 'NR==1{p=$0} END{if(p!="") print p}')"
  fi
  if [ -z "$ver" ] && [ -f "$VERSION_INFO_ZED" ]; then
    ver="$(sed -n 's/^ZED_TOOL_VERSION:[[:space:]]*Utf8String[[:space:]]*=[[:space:]]*"\([^"]*\)";.*/\1/p' "$VERSION_INFO_ZED" | awk 'NR==1{p=$0} END{if(p!="") print p}')"
  fi
  if [ -n "$ver" ]; then
    printf 'v%s\n' "${ver#v}"
  else
    git -C "$REPO_ROOT" describe --tags --abbrev=0 2>/dev/null || echo "v0.0.0-dev"
  fi
}

replace_stamped_source() {
  local tmp_file="$1" target_file="$2" mode
  mode="$(stat -c '%a' "$target_file" 2>/dev/null || stat -f '%Lp' "$target_file")" || return 1
  chmod "$mode" "$tmp_file" && mv -f "$tmp_file" "$target_file"
}

sync_tool_version() {
  local tag_name="$1"
  local target_file="${2:-$VERSION_INFO_ZED}"
  local ver matches tmp_file
  ver="$(validate_release_tag "$tag_name")"
  [ -f "$target_file" ] || die "version source file not found: ${target_file}"
  matches="$(grep -Ec '^ZED_TOOL_VERSION:[[:space:]]*Utf8String[[:space:]]*=[[:space:]]*"[^"]*";[[:space:]]*$' "$target_file" || true)"
  if [ "$matches" -ne 1 ]; then
    die "expected exactly 1 ZED_TOOL_VERSION declaration in ${target_file}, found ${matches}"
  fi
  tmp_file="$(mktemp "$(dirname "$target_file")/.version_info.XXXXXX")"
  awk -v ver="$ver" '
    /^ZED_TOOL_VERSION:[[:space:]]*Utf8String[[:space:]]*=[[:space:]]*"[^"]*";[[:space:]]*$/ {
      print "ZED_TOOL_VERSION: Utf8String = \"" ver "\";"
      next
    }
    { print }
  ' "$target_file" > "$tmp_file"
  if ! grep -Fxq "ZED_TOOL_VERSION: Utf8String = \"${ver}\";" "$tmp_file"; then
    rm -f "$tmp_file"
    die "failed to verify injected ZED_TOOL_VERSION=\"${ver}\" in ${target_file}"
  fi
  if grep -Eq '^ZED_RELEASE_VERSION[[:space:]]*[:=]' "$tmp_file" \
    && ! grep -Fxq 'ZED_RELEASE_VERSION: Utf8String = ZED_TOOL_VERSION;' "$tmp_file"; then
    rm -f "$tmp_file"
    die "ZED_RELEASE_VERSION in ${target_file} must alias ZED_TOOL_VERSION (single-source R5 invariant)"
  fi
  replace_stamped_source "$tmp_file" "$target_file"
  echo "==> Synced R5 ZED_TOOL_VERSION/ZED_RELEASE_VERSION=\"${ver}\" in ${target_file}" >&2
}

validate_build_commit() {
  local raw_commit="${1:-}"
  if [ "$raw_commit" = "unknown" ]; then
    printf 'unknown\n'
    return 0
  fi
  if ! printf '%s' "$raw_commit" | grep -Eq '^[0-9a-f]{7,40}(-dirty)?$'; then
    die "invalid build commit '${raw_commit}' (expected 7-40 lowercase hex chars with optional -dirty, or 'unknown')"
  fi
  printf '%s\n' "$raw_commit"
}

resolve_build_commit() {
  local rev dirty
  if ! rev="$(git -C "$REPO_ROOT" rev-parse --short=12 HEAD 2>/dev/null)" || [ -z "$rev" ]; then
    printf 'unknown\n'
    return 0
  fi
  dirty="$(git -C "$REPO_ROOT" status --porcelain --untracked-files=no 2>/dev/null || true)"
  if [ -n "$dirty" ]; then
    printf '%s-dirty\n' "$rev"
  else
    printf '%s\n' "$rev"
  fi
}

sync_build_commit() {
  local raw_commit="$1"
  local target_file="${2:-$CLI_TARGETS_ZED}"
  local commit matches tmp_file
  commit="$(validate_build_commit "$raw_commit")"
  [ -f "$target_file" ] || die "cli_targets source file not found: ${target_file}"
  matches="$(grep -Ec '^ZED_BUILD_COMMIT:[[:space:]]*Utf8String[[:space:]]*=[[:space:]]*"[^"]*";[[:space:]]*$' "$target_file" || true)"
  if [ "$matches" -ne 1 ]; then
    die "expected exactly 1 ZED_BUILD_COMMIT declaration in ${target_file}, found ${matches}"
  fi
  tmp_file="$(mktemp "$(dirname "$target_file")/.cli_targets.XXXXXX")"
  awk -v commit="$commit" '
    /^ZED_BUILD_COMMIT:[[:space:]]*Utf8String[[:space:]]*=[[:space:]]*"[^"]*";[[:space:]]*$/ {
      print "ZED_BUILD_COMMIT: Utf8String = \"" commit "\";"
      next
    }
    { print }
  ' "$target_file" > "$tmp_file"
  if ! grep -Fxq "ZED_BUILD_COMMIT: Utf8String = \"${commit}\";" "$tmp_file"; then
    rm -f "$tmp_file"
    die "failed to verify injected ZED_BUILD_COMMIT=\"${commit}\" in ${target_file}"
  fi
  replace_stamped_source "$tmp_file" "$target_file"
  echo "==> Stamped B16 ZED_BUILD_COMMIT=\"${commit}\" in ${target_file}" >&2
}

sync_zedc_full_build_commit() {
  local raw_commit="$1"
  local target_file="${2:-$CLI_PARSE_FLAGS_ZED}"
  local commit matches tmp_file
  commit="$(validate_build_commit "$raw_commit")"
  [ -f "$target_file" ] || die "cli_parse_flags source file not found: ${target_file}"
  matches="$(grep -Ec '^ZEDC_FULL_BUILD_COMMIT:[[:space:]]*Utf8String[[:space:]]*=[[:space:]]*"[^"]*";[[:space:]]*$' "$target_file" || true)"
  if [ "$matches" -ne 1 ]; then
    die "expected exactly 1 ZEDC_FULL_BUILD_COMMIT declaration in ${target_file}, found ${matches}"
  fi
  tmp_file="$(mktemp "$(dirname "$target_file")/.cli_parse_flags.XXXXXX")"
  awk -v commit="$commit" '
    /^ZEDC_FULL_BUILD_COMMIT:[[:space:]]*Utf8String[[:space:]]*=[[:space:]]*"[^"]*";[[:space:]]*$/ {
      print "ZEDC_FULL_BUILD_COMMIT: Utf8String = \"" commit "\";"
      next
    }
    { print }
  ' "$target_file" > "$tmp_file"
  if ! grep -Fxq "ZEDC_FULL_BUILD_COMMIT: Utf8String = \"${commit}\";" "$tmp_file"; then
    rm -f "$tmp_file"
    die "failed to verify injected ZEDC_FULL_BUILD_COMMIT=\"${commit}\" in ${target_file}"
  fi
  replace_stamped_source "$tmp_file" "$target_file"
  echo "==> Stamped ZED-004 ZEDC_FULL_BUILD_COMMIT=\"${commit}\" in ${target_file}" >&2
}

cleanup_on_exit() {
  if [ -n "${_CLEANUP_BOOT_FIXPOINT_WORK:-}" ]; then
    cleanup_wasi_stage "$_CLEANUP_BOOT_FIXPOINT_WORK"
    _CLEANUP_BOOT_FIXPOINT_WORK=""
  fi
  if [ -n "${_CLEANUP_PURE_RT_WORK:-}" ]; then
    cleanup_wasi_stage "$_CLEANUP_PURE_RT_WORK"
    _CLEANUP_PURE_RT_WORK=""
  fi
  if [ -n "${_CLEANUP_SRC_STAGE:-}" ]; then
    cleanup_wasi_stage "$_CLEANUP_SRC_STAGE"
    _CLEANUP_SRC_STAGE=""
  fi
  if [ -n "${_CLEANUP_WASI_STAGE:-}" ]; then
    cleanup_wasi_stage "$_CLEANUP_WASI_STAGE"
    _CLEANUP_WASI_STAGE=""
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup_on_exit EXIT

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

normalize_sha256_hex() {
  local raw="$1"
  if ! is_valid_sha256_hex "$raw"; then
    die "invalid --bootstrap-sha256 value (expected 64 hex chars): $raw"
  fi
  printf '%s' "$raw" | tr '[:upper:]' '[:lower:]'
}

json_escape() {
  printf '%s' "$1" | sed 's/\\/\\\\/g; s/"/\\"/g' | tr '\r\n' '  '
}

# Canonical identity-keyed cache path: tag + host + verified lowercase SHA-256 digest.
bootstrap_identity_cache_path() {
  local cache_tag="$1"
  local host_tgt="$2"
  local sha256_hex="$3"
  local host_asset="$4"
  printf '%s/dist/bootstrap/by-identity/%s/%s/%s/%s\n' \
    "$REPO_ROOT" "$cache_tag" "$host_tgt" "$sha256_hex" "$host_asset"
}

# Pinned per-host SHA-256 table for sealed bootstrap release tags.
# Verified against official GitHub Release `SHA256SUMS.txt` assets.
pinned_bootstrap_sha256() {
  local tag="$1"
  local host_tgt="$2"
  case "${tag}:${host_tgt}" in
    v0.9.0:x86_64-linux)   echo "c6e2fe4a0c2be3b0300652653b7dd4cb5a8204857aef3591bbd20670b2797164" ;;
    v0.9.0:aarch64-linux)  echo "6126c2371925511dcabc5aa10b7e30d248017a6a97815222ff7037327ede14de" ;;
    v0.9.0:x86_64-macos)   echo "1d33270c222d18fc2340db6d6f6404ecfa3918b310fc1a54672ae37cfcce2e2e" ;;
    v0.9.0:aarch64-macos)  echo "8f733aa7fa909dacd48fea2ca631bce135a4cca8805e644078a8f6f5359ba79e" ;;
    v0.9.0:x86_64-windows) echo "8144b2efd0c16fa5360e3d2812abcac6e8a7d7068e2e8a2342e0b84857dbf81a" ;;
    v0.9.0:aarch64-windows) echo "b0cceb77ff777d8d91c76551953b4c2870e1f431364be9dd9322e8dc90a22dd0" ;;
    bootstrap-v0.9.1-seed:x86_64-linux)   echo "fb2248d44121e98666366df47b61a5a9893f6fe125478837f82dbe5b217585b4" ;;
    bootstrap-v0.9.1-seed:aarch64-linux)  echo "7794f75b56b72a7017d0871aa2c5bfb3c75976447f9d6b866f56e23442ed2664" ;;
    bootstrap-v0.9.1-seed:x86_64-macos)   echo "00646989cb643e6804953742119667bc7249dbc26c176c229566e3543084f5af" ;;
    bootstrap-v0.9.1-seed:aarch64-macos)  echo "711a6e85fd017a475ff295ea8aff75521fa1269ed569102bf89dda4666e10751" ;;
    bootstrap-v0.9.1-seed:x86_64-windows) echo "3c442cea90812874b4ce3fb841e8bcbf2b2924e52a27e95f1050b60058f4b938" ;;
    bootstrap-v0.9.1-seed:aarch64-windows) echo "b6f184f112e1d779becc2a2910450d5b0b1c083a3e44e98afc67a50149846790" ;;
    *) return 1 ;;
  esac
}

verify_sha256_file() {
  local file_path="$1"
  local expected="$2"
  local actual expected_lc actual_lc
  actual="$(sha256_file "$file_path")"
  expected_lc="$(printf '%s' "$expected" | tr '[:upper:]' '[:lower:]')"
  actual_lc="$(printf '%s' "$actual" | tr '[:upper:]' '[:lower:]')"
  if [ "$actual_lc" != "$expected_lc" ]; then
    echo "error: SHA-256 mismatch for ${file_path}: expected ${expected_lc}, got ${actual_lc}" >&2
    return 1
  fi
  return 0
}

# Verifies an explicitly supplied local bootstrap binary (--bootstrap-bin / ZED_BOOTSTRAP_BIN)
# against --bootstrap-sha256 / ZED_BOOTSTRAP_SHA256 (or pinned --bootstrap-tag digest) BEFORE
# any chmod +x or execution. Prints "verified:<sha256>" or "unpinned:<sha256>".
verify_local_bootstrap_binary() {
  local bin_path="$1"
  local bootstrap_tag="${2:-}"
  local explicit_sha256="${3:-${ZED_BOOTSTRAP_SHA256:-}}"
  local host_tgt="${4:-$(detect_host_target_id)}"
  local expected_sha256="" actual_sha256=""

  [ -f "$bin_path" ] || die "bootstrap binary not found: ${bin_path}"
  if [ -n "$explicit_sha256" ]; then
    expected_sha256="$(normalize_sha256_hex "$explicit_sha256")"
  elif [ -n "$bootstrap_tag" ] && expected_sha256="$(pinned_bootstrap_sha256 "$bootstrap_tag" "$host_tgt")"; then
    expected_sha256="$(normalize_sha256_hex "$expected_sha256")"
  fi

  if [ -n "$expected_sha256" ]; then
    if ! verify_sha256_file "$bin_path" "$expected_sha256"; then
      die "bootstrap binary (${bin_path}) failed SHA-256 verification before execution"
    fi
    printf 'verified:%s\n' "$expected_sha256"
  else
    actual_sha256="$(sha256_file "$bin_path" | tr '[:upper:]' '[:lower:]')"
    printf 'unpinned:%s\n' "$actual_sha256"
  fi
}

# Records bootstrap seed provenance JSON alongside build outputs (R2).
record_bootstrap_seed_provenance() {
  local out_json="$1"
  local host_tgt="$2"
  local target_id="$3"
  local release_tag="$4"
  local seed_source="$5"
  local seed_tag="$6"
  local seed_path="$7"
  local seed_sha256="$8"
  local seed_verified="$9"
  local seed_emit_mode="${10}"
  local seed_version="${11}"
  local fixpoint_ok="${12}"
  local fixpoint_obj_sha="${13}"
  local output_artifact="${14}"
  local output_sha256="${15}"
  local verified_json="false" fixpoint_json="false" tmp_json
  [ "$seed_verified" = "1" ] && verified_json="true"
  [ "$fixpoint_ok" = "1" ] && fixpoint_json="true"
  mkdir -p "$(dirname "$out_json")"
  tmp_json="$(mktemp "$(dirname "$out_json")/.seed_json.XXXXXX")"
  cat > "$tmp_json" <<EOF
{
  "schema": "zed.bootstrap.seed.v1",
  "host": "$(json_escape "$host_tgt")",
  "target": "$(json_escape "$target_id")",
  "release_tag": "$(json_escape "$release_tag")",
  "seed_source": "$(json_escape "$seed_source")",
  "seed_tag": "$(json_escape "$seed_tag")",
  "seed_path": "$(json_escape "$seed_path")",
  "seed_sha256": "$(json_escape "$seed_sha256")",
  "seed_sha256_verified": ${verified_json},
  "seed_emit_mode": "$(json_escape "$seed_emit_mode")",
  "seed_version": "$(json_escape "$seed_version")",
  "fixpoint_verified": ${fixpoint_json},
  "fixpoint_stage3_obj_sha256": "$(json_escape "$fixpoint_obj_sha")",
  "output_artifact": "$(json_escape "$output_artifact")",
  "output_sha256": "$(json_escape "$output_sha256")"
}
EOF
  chmod 0644 "$tmp_json"
  mv -f "$tmp_json" "$out_json"
}

stage_verified_bootstrap_copy() {
  local src_path="$1"
  local dst_path="$2"
  local expected_sha="$3"
  local host_tgt="$4"
  local tmp_copy
  mkdir -p "$(dirname "$dst_path")"
  tmp_copy="$(mktemp "$(dirname "$dst_path")/.bootstrap.XXXXXX")"
  chmod 0600 "$tmp_copy"
  cat "$src_path" > "$tmp_copy"
  if ! verify_sha256_file "$tmp_copy" "$expected_sha"; then
    rm -f "$tmp_copy"
    die "staged bootstrap copy failed SHA-256 verification before chmod +x"
  fi
  if ! is_windows_target "$host_tgt"; then
    chmod 0755 "$tmp_copy"
  fi
  mv -f "$tmp_copy" "$dst_path"
}

fetch_release_sha256() {
  local sums_url="$1"
  local host_asset="$2"
  shift 2
  local sums_content hash
  sums_content="$(curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --retry-delay 5 "$@" "$sums_url")" \
    || die "failed to download SHA256SUMS.txt from ${sums_url}; pass --bootstrap-sha256 <hex> to verify explicitly"
  hash="$(printf '%s\n' "$sums_content" | awk -v asset="$host_asset" '$2 == asset || $2 == ("*" asset) { print $1; exit }')"
  if [ -z "$hash" ] || ! is_valid_sha256_hex "$hash"; then
    die "no valid SHA-256 entry for ${host_asset} in ${sums_url}; pass --bootstrap-sha256 <hex>"
  fi
  echo "$hash"
}

detect_host_target_id() {
  local os arch
  os="$(uname -s)"
  arch="$(uname -m)"
  case "$os" in
    MINGW*|MSYS*|CYGWIN*|Windows_NT)
      case "${RUNNER_ARCH:-}:${PROCESSOR_ARCHITEW6432:-}:${PROCESSOR_ARCHITECTURE:-}:${PROCESSOR_IDENTIFIER:-}" in
        *ARM64*|*arm64*|*AARCH64*|*aarch64*|*ARMv8*|*ARMv9*) arch="aarch64" ;;
      esac
      ;;
  esac
  case "$arch" in
    x86_64|amd64|AMD64) arch="x86_64" ;;
    aarch64|arm64|ARM64) arch="aarch64" ;;
    *) die "unsupported host architecture: $arch" ;;
  esac
  case "$os" in
    Linux) echo "${arch}-linux" ;;
    Darwin) echo "${arch}-macos" ;;
    MINGW*|MSYS*|CYGWIN*|Windows_NT) echo "${arch}-windows" ;;
    *) die "unsupported host OS: $os" ;;
  esac
}

validate_supported_target() {
  local tgt="${1:-}"
  case "$tgt" in
    x86_64-linux|aarch64-linux|riscv64-linux|x86_64-macos|aarch64-macos|x86_64-windows|aarch64-windows|wasm32-wasi|wasm32-wasip1)
      return 0
      ;;
    *)
      die "unsupported target '${tgt}' (supported: x86_64-linux, aarch64-linux, riscv64-linux, x86_64-macos, aarch64-macos, x86_64-windows, aarch64-windows, wasm32-wasi, wasm32-wasip1)"
      ;;
  esac
}

artifact_name_for_target() {
  local tgt="$1"
  case "$tgt" in
    x86_64-windows|aarch64-windows) echo "zedc-${tgt}.exe" ;;
    wasm32-wasi) echo "zedc-wasm32-wasi.wasm" ;;
    *) echo "zedc-${tgt}" ;;
  esac
}

cross_artifact_name_for_target() {
  local tgt="$1"
  case "$tgt" in
    x86_64-windows|aarch64-windows) echo "zedc-cross-${tgt}.exe" ;;
    wasm32-wasi) echo "zedc-cross-wasm32-wasi.wasm" ;;
    *) echo "zedc-cross-${tgt}" ;;
  esac
}

is_windows_target() {
  case "$1" in
    *-windows) return 0 ;;
    *) return 1 ;;
  esac
}

is_macos_target() {
  case "$1" in
    *-macos) return 0 ;;
    *) return 1 ;;
  esac
}

is_wasi_target() {
  case "$1" in
    wasm32-*|wasm32) return 0 ;;
    *) return 1 ;;
  esac
}

dylib_ext_for_target() {
  local tgt="$1"
  case "$tgt" in
    *-macos) echo ".dylib" ;;
    *-windows) echo ".dll" ;;
    wasm32-*|wasm32) echo ".wasm" ;;
    *) echo ".so" ;;
  esac
}

backend_dynlib_format_for_target() {
  local tgt="$1"
  case "$tgt" in
    *-linux) echo "elf" ;;
    *-macos) echo "macho" ;;
    *-windows) echo "pe" ;;
    wasm32-*|wasm32) echo "wasm" ;;
    *) die "unsupported backend dynlib format for target: ${tgt}" ;;
  esac
}

backend_dynlib_arch_for_target() {
  local tgt="$1"
  case "$tgt" in
    x86_64-*|x64-*) echo "x86_64" ;;
    aarch64-*|arm64-*) echo "arm64" ;;
    riscv64-*) echo "riscv64" ;;
    wasm32-*|wasm32) echo "auto" ;;
    *) die "unsupported backend dynlib arch for target: ${tgt}" ;;
  esac
}

zabi_isa_id_for_target() {
  local tgt="$1"
  case "$tgt" in
    x86_64-*|x64-*) echo "1" ;;
    aarch64-*|arm64-*) echo "2" ;;
    riscv64-*) echo "3" ;;
    wasm32-*|wasm32) echo "4" ;;
    *) die "unsupported ZABI v1 ISA target: ${tgt}" ;;
  esac
}

zabi_os_id_for_target() {
  local tgt="$1"
  case "$tgt" in
    *-linux) echo "1" ;;
    *-macos) echo "2" ;;
    *-windows) echo "3" ;;
    wasm32-*|wasm32) echo "4" ;;
    *) die "unsupported ZABI v1 OS target: ${tgt}" ;;
  esac
}

sha256_str() {
  local s="$1"
  if command -v sha256sum >/dev/null 2>&1; then
    printf '%s' "$s" | sha256sum | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    printf '%s' "$s" | shasum -a 256 | awk '{print $1}'
  else
    die "neither sha256sum nor shasum found on PATH"
  fi
}

pick_c_compiler() {
  local override="${1:-}"
  local target_id="${2:-}"
  if [ -n "$override" ]; then
    echo "$override"
    return 0
  fi
  if [ "$target_id" = "riscv64-linux" ]; then
    command -v riscv64-linux-gnu-gcc >/dev/null 2>&1 && { echo "riscv64-linux-gnu-gcc"; return 0; }
    die "riscv64-linux-gnu-gcc not found for target riscv64-linux"
  fi
  if [ -n "${CC:-}" ] && command -v "$CC" >/dev/null 2>&1; then
    echo "$CC"
    return 0
  fi
  for cand in gcc clang cc; do
    if command -v "$cand" >/dev/null 2>&1; then
      echo "$cand"
      return 0
    fi
  done
  die "no C99 compiler (gcc/clang/cc) found on PATH"
}

download_bootstrap_binary() {
  local bootstrap_tag="${1:-}"
  local out_path="${2:-}"
  local allow_latest="${3:-0}"
  local explicit_sha256="${4:-${ZED_BOOTSTRAP_SHA256:-}}"
  local target_override="${5:-}"
  local host_tgt host_asset effective_tag cache_tag url sums_url expected_sha256 identity_cache tmp_path

  if [ -n "$bootstrap_tag" ] && [ "$allow_latest" -eq 1 ]; then
    die "--allow-latest cannot be combined with --bootstrap-tag (${bootstrap_tag})"
  fi
  if [ -n "$explicit_sha256" ]; then
    explicit_sha256="$(normalize_sha256_hex "$explicit_sha256")"
  fi

  if [ -n "$target_override" ]; then
    validate_supported_target "$target_override"
    host_tgt="$target_override"
  else
    host_tgt="$(detect_host_target_id)"
  fi
  host_asset="$(artifact_name_for_target "$host_tgt")"

  if [ "$allow_latest" -eq 1 ]; then
    effective_tag=""
    cache_tag="latest"
  else
    effective_tag="${bootstrap_tag:-$DEFAULT_BOOTSTRAP_TAG}"
    cache_tag="$effective_tag"
  fi

  if [ -n "${ZED_BOOTSTRAP_BIN:-}" ]; then
    [ -f "$ZED_BOOTSTRAP_BIN" ] || die "ZED_BOOTSTRAP_BIN does not exist: ${ZED_BOOTSTRAP_BIN}"
    local local_check actual_sha
    local_check="$(verify_local_bootstrap_binary "$ZED_BOOTSTRAP_BIN" "$bootstrap_tag" "$explicit_sha256" "$host_tgt")"
    actual_sha="${local_check#*:}"
    identity_cache="$(bootstrap_identity_cache_path "${bootstrap_tag:-local}" "$host_tgt" "$actual_sha" "$host_asset")"
    if [ -z "$out_path" ]; then
      out_path="$identity_cache"
    fi
    echo "==> Using pre-supplied bootstrap zedc (${local_check}): $ZED_BOOTSTRAP_BIN" >&2
    stage_verified_bootstrap_copy "$ZED_BOOTSTRAP_BIN" "$out_path" "$actual_sha" "$host_tgt"
    echo "$out_path"
    return 0
  fi

  local -a auth_hdr=()
  local tok="${GH_TOKEN:-${GITHUB_TOKEN:-}}"
  if [ -n "$tok" ]; then
    auth_hdr=(-H "Authorization: Bearer ${tok}")
  fi

  if [ -n "$effective_tag" ]; then
    url="https://github.com/ZedPL/zedc/releases/download/${effective_tag}/${host_asset}"
    sums_url="https://github.com/ZedPL/zedc/releases/download/${effective_tag}/SHA256SUMS.txt"
  else
    url="https://github.com/ZedPL/zedc/releases/latest/download/${host_asset}"
    sums_url="https://github.com/ZedPL/zedc/releases/latest/download/SHA256SUMS.txt"
  fi

  if [ -n "$explicit_sha256" ]; then
    expected_sha256="$explicit_sha256"
  elif [ -n "$effective_tag" ] && expected_sha256="$(pinned_bootstrap_sha256 "$effective_tag" "$host_tgt")"; then
    expected_sha256="$(normalize_sha256_hex "$expected_sha256")"
  else
    expected_sha256="$(normalize_sha256_hex "$(fetch_release_sha256 "$sums_url" "$host_asset" "${auth_hdr[@]}")")"
  fi

  identity_cache="$(bootstrap_identity_cache_path "$cache_tag" "$host_tgt" "$expected_sha256" "$host_asset")"
  if [ -z "$out_path" ]; then
    out_path="$identity_cache"
  fi
  mkdir -p "$(dirname "$identity_cache")" "$(dirname "$out_path")"

  if [ -f "$out_path" ]; then
    if verify_sha256_file "$out_path" "$expected_sha256"; then
      if [ "$out_path" != "$identity_cache" ] && [ ! -f "$identity_cache" ]; then
        stage_verified_bootstrap_copy "$out_path" "$identity_cache" "$expected_sha256" "$host_tgt"
      fi
      if ! is_windows_target "$host_tgt"; then chmod 0755 "$out_path"; fi
      if "$out_path" --version >/dev/null 2>&1; then
        echo "==> Reusing SHA-256 verified cached bootstrap zedc (${cache_tag}/${host_tgt}/${expected_sha256}): $out_path" >&2
        echo "$out_path"
        return 0
      fi
    fi
    echo "==> Stale or mismatched cached bootstrap zedc at ${out_path} failed SHA-256 verification; purging without executing..." >&2
    rm -f "$out_path"
  fi

  if [ "$identity_cache" != "$out_path" ] && [ -f "$identity_cache" ]; then
    if verify_sha256_file "$identity_cache" "$expected_sha256"; then
      stage_verified_bootstrap_copy "$identity_cache" "$out_path" "$expected_sha256" "$host_tgt"
      if "$out_path" --version >/dev/null 2>&1; then
        echo "==> Reusing SHA-256 verified identity-cached bootstrap zedc (${cache_tag}/${host_tgt}/${expected_sha256}): $out_path" >&2
        echo "$out_path"
        return 0
      fi
    fi
    echo "==> Identity-cached bootstrap zedc at ${identity_cache} failed SHA-256 verification; purging without executing..." >&2
    rm -f "$identity_cache"
  fi

  tmp_path="$(mktemp "$(dirname "$identity_cache")/.bootstrap.XXXXXX")"
  chmod 0600 "$tmp_path"
  if [ -n "$effective_tag" ]; then
    echo "==> Downloading pinned bootstrap zedc (${effective_tag}/${host_tgt}): $url" >&2
  else
    echo "==> Downloading latest bootstrap zedc (--allow-latest, ${host_tgt}): $url" >&2
  fi
  if ! curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --retry-delay 5 \
    "${auth_hdr[@]}" -o "$tmp_path" "$url"; then
    rm -f "$tmp_path"
    die "failed to download bootstrap zedc from $url"
  fi

  if ! verify_sha256_file "$tmp_path" "$expected_sha256"; then
    rm -f "$tmp_path"
    die "downloaded bootstrap zedc failed SHA-256 verification before chmod +x"
  fi

  if ! is_windows_target "$host_tgt"; then
    chmod 0755 "$tmp_path"
  fi
  mv -f "$tmp_path" "$identity_cache"
  if [ "$out_path" != "$identity_cache" ]; then
    stage_verified_bootstrap_copy "$identity_cache" "$out_path" "$expected_sha256" "$host_tgt"
  fi
  echo "==> SHA-256 verified bootstrap zedc (${expected_sha256}): $out_path" >&2
  "$out_path" --version >&2
  echo "$out_path"
}

verify_probe_object_abi() {
  local obj_path="$1"
  local target_id="${2:-$(detect_host_target_id)}"
  [ -s "$obj_path" ] || return 1

  local magic="" etype="" emach=""
  if command -v od >/dev/null 2>&1; then
    magic="$(od -An -tx1 -N4 "$obj_path" | tr -d ' \t\r\n' | tr '[:upper:]' '[:lower:]')"
  fi
  if [ -n "$magic" ]; then
    case "$target_id" in
      *-linux)
        [ "$magic" = "7f454c46" ] || return 1
        etype="$(od -An -tx1 -j16 -N2 "$obj_path" | tr -d ' \t\r\n' | tr '[:upper:]' '[:lower:]')"
        [ "$etype" = "0100" ] || return 1
        emach="$(od -An -tx1 -j18 -N2 "$obj_path" | tr -d ' \t\r\n' | tr '[:upper:]' '[:lower:]')"
        case "$target_id" in
          x86_64-linux)  [ "$emach" = "3e00" ] || return 1 ;;
          aarch64-linux) [ "$emach" = "b700" ] || return 1 ;;
          riscv64-linux) [ "$emach" = "f300" ] || return 1 ;;
        esac
        ;;
      *-macos)
        local cputype="" filetype=""
        cputype="$(od -An -tx1 -j4 -N4 "$obj_path" | tr -d ' \t\r\n' | tr '[:upper:]' '[:lower:]')"
        filetype="$(od -An -tx1 -j12 -N4 "$obj_path" | tr -d ' \t\r\n' | tr '[:upper:]' '[:lower:]')"
        case "$magic" in
          cffaedfe)
            [ "$filetype" = "01000000" ] || return 1
            case "$target_id" in
              x86_64-macos)  [ "$cputype" = "07000001" ] || return 1 ;;
              aarch64-macos) [ "$cputype" = "0c000001" ] || return 1 ;;
            esac
            ;;
          feedfacf)
            [ "$filetype" = "00000001" ] || return 1
            case "$target_id" in
              x86_64-macos)  [ "$cputype" = "01000007" ] || return 1 ;;
              aarch64-macos) [ "$cputype" = "0100000c" ] || return 1 ;;
            esac
            ;;
          *) return 1 ;;
        esac
        ;;
      x86_64-windows)
        case "$magic" in
          6486*) ;;
          *) return 1 ;;
        esac
        ;;
      aarch64-windows)
        case "$magic" in
          64aa*) ;;
          *) return 1 ;;
        esac
        ;;
    esac
  fi

  local nm_bin=""
  if command -v llvm-nm >/dev/null 2>&1; then
    nm_bin="llvm-nm"
  elif command -v nm >/dev/null 2>&1; then
    nm_bin="nm"
  fi
  if [ -n "$nm_bin" ]; then
    "$nm_bin" -g "$obj_path" 2>/dev/null | awk '
      NF >= 3 && ($2 == "T" || $2 == "t") && ($3 == "zed_main" || $3 == "_zed_main") { found = 1 }
      END { exit(found ? 0 : 1) }
    ' || return 1
  elif command -v readelf >/dev/null 2>&1; then
    readelf -Ws "$obj_path" 2>/dev/null | awk '
      $4 == "FUNC" && $5 == "GLOBAL" && $7 != "UND" && ($8 == "zed_main" || $8 == "_zed_main") { found = 1 }
      END { exit(found ? 0 : 1) }
    ' || return 1
  fi
  return 0
}

detect_emit_obj_mode() {
  local compiler_bin="$1"
  local target_id="${2:-}"
  local host_tgt eff_target probe_dir probe_src probe_obj probe_log mode="" abi_mismatch=0 probe_rc=0

  [ -f "$compiler_bin" ] || die "bootstrap compiler not found: $compiler_bin"
  host_tgt="$(detect_host_target_id)"
  eff_target="${target_id:-$host_tgt}"
  probe_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_emit_probe.XXXXXX")"
  probe_src="$probe_dir/probe.zed"
  probe_obj="$probe_dir/probe.o"
  probe_log="$probe_dir/probe.log"
  : > "$probe_log"
  printf 'main() -> int = 0;\n' > "$probe_src"

  local -a host_emit_args=() host_build_args=() emit_args=() build_args=() build_tgt_args=() direct_isa_args=()
  local direct_isa_mode=""
  if [ "$eff_target" = "$host_tgt" ]; then
    host_emit_args=(emit-obj "$probe_src" "$probe_obj")
    host_build_args=(build --emit-obj "$probe_src" -o "$probe_obj")
  fi
  if [ "$eff_target" != "x86_64-linux" ] || [ "$eff_target" != "$host_tgt" ]; then
    emit_args=(emit-obj --target "$eff_target" "$probe_src" "$probe_obj")
    build_args=(build --emit-obj --target "$eff_target" "$probe_src" -o "$probe_obj")
    build_tgt_args=(build --target "$eff_target" "$probe_src" -o "$probe_obj")
    case "$eff_target" in
      aarch64-linux) direct_isa_mode="emit-arm64";   direct_isa_args=(emit-arm64 "$probe_src" "$probe_obj") ;;
      riscv64-linux) direct_isa_mode="emit-riscv64"; direct_isa_args=(emit-riscv64 "$probe_src" "$probe_obj") ;;
    esac
  fi

  if [ -z "$mode" ] && [ "${#host_emit_args[@]}" -gt 0 ]; then
    rm -f "$probe_obj"
    printf '=== probe emit-obj: %s %s ===\n' "$compiler_bin" "${host_emit_args[*]}" >> "$probe_log"
    probe_rc=0
    "$compiler_bin" "${host_emit_args[@]}" >> "$probe_log" 2>&1 || probe_rc=$?
    printf '[exit=%d obj_exists=%d]\n' "$probe_rc" "$([ -s "$probe_obj" ] && echo 1 || echo 0)" >> "$probe_log"
    if [ "$probe_rc" -eq 0 ] && [ -s "$probe_obj" ]; then
      if verify_probe_object_abi "$probe_obj" "$eff_target"; then
        mode="emit-obj"
      else
        abi_mismatch=1
        printf '[abi_mismatch target=%s]\n' "$eff_target" >> "$probe_log"
      fi
    fi
  fi

  if [ -z "$mode" ] && [ "${#host_build_args[@]}" -gt 0 ]; then
    rm -f "$probe_obj"
    printf '=== probe build-emit-obj: %s %s ===\n' "$compiler_bin" "${host_build_args[*]}" >> "$probe_log"
    probe_rc=0
    "$compiler_bin" "${host_build_args[@]}" >> "$probe_log" 2>&1 || probe_rc=$?
    printf '[exit=%d obj_exists=%d]\n' "$probe_rc" "$([ -s "$probe_obj" ] && echo 1 || echo 0)" >> "$probe_log"
    if [ "$probe_rc" -eq 0 ] && [ -s "$probe_obj" ]; then
      if verify_probe_object_abi "$probe_obj" "$eff_target"; then
        mode="build-emit-obj"
      else
        abi_mismatch=1
        printf '[abi_mismatch target=%s]\n' "$eff_target" >> "$probe_log"
      fi
    fi
  fi

  if [ -z "$mode" ] && [ "${#emit_args[@]}" -gt 0 ]; then
    rm -f "$probe_obj"
    printf '=== probe emit-obj-target: %s %s ===\n' "$compiler_bin" "${emit_args[*]}" >> "$probe_log"
    probe_rc=0
    "$compiler_bin" "${emit_args[@]}" >> "$probe_log" 2>&1 || probe_rc=$?
    printf '[exit=%d obj_exists=%d]\n' "$probe_rc" "$([ -s "$probe_obj" ] && echo 1 || echo 0)" >> "$probe_log"
    if [ "$probe_rc" -eq 0 ] && [ -s "$probe_obj" ]; then
      if verify_probe_object_abi "$probe_obj" "$eff_target"; then
        mode="emit-obj-target"
      else
        abi_mismatch=1
        printf '[abi_mismatch target=%s]\n' "$eff_target" >> "$probe_log"
      fi
    fi
  fi

  if [ -z "$mode" ] && [ "${#build_args[@]}" -gt 0 ]; then
    rm -f "$probe_obj"
    printf '=== probe build-emit-obj-target: %s %s ===\n' "$compiler_bin" "${build_args[*]}" >> "$probe_log"
    probe_rc=0
    "$compiler_bin" "${build_args[@]}" >> "$probe_log" 2>&1 || probe_rc=$?
    printf '[exit=%d obj_exists=%d]\n' "$probe_rc" "$([ -s "$probe_obj" ] && echo 1 || echo 0)" >> "$probe_log"
    if [ "$probe_rc" -eq 0 ] && [ -s "$probe_obj" ]; then
      if verify_probe_object_abi "$probe_obj" "$eff_target"; then
        mode="build-emit-obj-target"
      else
        abi_mismatch=1
        printf '[abi_mismatch target=%s]\n' "$eff_target" >> "$probe_log"
      fi
    fi
  fi

  if [ -z "$mode" ] && [ "${#build_tgt_args[@]}" -gt 0 ]; then
    rm -f "$probe_obj"
    printf '=== probe build-target-obj: %s %s ===\n' "$compiler_bin" "${build_tgt_args[*]}" >> "$probe_log"
    probe_rc=0
    "$compiler_bin" "${build_tgt_args[@]}" >> "$probe_log" 2>&1 || probe_rc=$?
    printf '[exit=%d obj_exists=%d]\n' "$probe_rc" "$([ -s "$probe_obj" ] && echo 1 || echo 0)" >> "$probe_log"
    if [ "$probe_rc" -eq 0 ] && [ -s "$probe_obj" ]; then
      if verify_probe_object_abi "$probe_obj" "$eff_target"; then
        mode="build-target-obj"
      else
        abi_mismatch=1
        printf '[abi_mismatch target=%s]\n' "$eff_target" >> "$probe_log"
      fi
    fi
  fi

  if [ -z "$mode" ] && [ -n "$direct_isa_mode" ]; then
    rm -f "$probe_obj"
    printf '=== probe %s: %s %s ===\n' "$direct_isa_mode" "$compiler_bin" "${direct_isa_args[*]}" >> "$probe_log"
    probe_rc=0
    "$compiler_bin" "${direct_isa_args[@]}" >> "$probe_log" 2>&1 || probe_rc=$?
    printf '[exit=%d obj_exists=%d]\n' "$probe_rc" "$([ -s "$probe_obj" ] && echo 1 || echo 0)" >> "$probe_log"
    if [ "$probe_rc" -eq 0 ] && [ -s "$probe_obj" ]; then
      if verify_probe_object_abi "$probe_obj" "$eff_target"; then
        mode="$direct_isa_mode"
      else
        abi_mismatch=1
        printf '[abi_mismatch target=%s]\n' "$eff_target" >> "$probe_log"
      fi
    fi
  fi

  if [ -z "$mode" ]; then
    if [ -s "$probe_log" ]; then
      echo "==> detect_emit_obj_mode(${eff_target}) probe failure log (last 20 lines):" >&2
      tail -n 20 "$probe_log" >&2 || true
    fi
    rm -rf -- "$probe_dir"
    if [ "$abi_mismatch" -eq 1 ]; then
      die "bootstrap compiler ($compiler_bin) emitted an object for ${eff_target} that failed relocatable object / zed_main ABI verification; aborting before multi-stage build"
    fi
    die "bootstrap compiler ($compiler_bin) supports neither 'emit-obj' nor 'build --emit-obj' for ${eff_target}; aborting before multi-stage build"
  fi
  rm -rf -- "$probe_dir"
  echo "==> Verified bootstrap compiler object emission mode (${eff_target}, zed_main ABI): ${mode}" >&2
  echo "$mode"
}

# Fail-closed guard: legacy C runtime shims are forbidden in Zero-C-Shim release builds.
forbid_legacy_c_shim_in_release() {
  local reason="${1:-legacy C shim}"
  die "Zero-C-Shim release policy forbids linking or staging legacy C shims (${reason}); use pure-Zed libzed_rt_pure.a + zed_start.o"
}

# Zero-xcode-tools ad-hoc Mach-O 64 LC_CODE_SIGNATURE + Hardened Runtime JIT entitlements signer.
# Mirrors zed/backend/link/macho_codesign_entitlements.zed byte-for-byte so `strip -x` on macOS
# never leaves an invalid/unentitled signature that triggers SIGKILL on `zedc run` (MAP_JIT).
sign_macos_macho_adhoc_entitlements() {
  local macho_path="$1"
  local ident="${2:-org.zedpl.$(basename "$macho_path")}"
  local ent_plist="${3:-$REPO_ROOT/packaging/macos/entitlements.plist}"
  [ -f "$macho_path" ] || die "sign_macos_macho_adhoc_entitlements: missing file: $macho_path"
  command -v node >/dev/null 2>&1 || die "node is required for zero-xcode ad-hoc Mach-O JIT signing"
  node - "$macho_path" "$ident" "$ent_plist" <<'NODE'
const crypto = require("node:crypto");
const fs = require("node:fs");

const [machoPath, ident, entPlist] = process.argv.slice(2);
const fail = (msg) => {
  console.error(msg);
  process.exit(1);
};

let raw = fs.readFileSync(machoPath);

// Non-Mach-O mock executables in unit tests: no-op gracefully.
if (raw.length < 32 || raw.readUInt32LE(0) !== 0xfeedfacf) {
  process.exit(0);
}

let xmlBytes;
if (entPlist && fs.existsSync(entPlist) && fs.statSync(entPlist).isFile()) {
  xmlBytes = fs.readFileSync(entPlist);
} else {
  xmlBytes = Buffer.from(
    '<?xml version="1.0" encoding="UTF-8"?>\n' +
      '<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" ' +
      '"http://www.apple.com/DTDs/PropertyList-1.0.dtd">\n' +
      '<plist version="1.0">\n<dict>\n' +
      "    <key>com.apple.security.cs.allow-jit</key>\n    <true/>\n" +
      "    <key>com.apple.security.cs.allow-unsigned-executable-memory</key>\n    <true/>\n" +
      "    <key>com.apple.security.cs.disable-library-validation</key>\n    <true/>\n" +
      "</dict>\n</plist>\n",
    "utf8",
  );
}

const ncmds = raw.readUInt32LE(16);
const sizeofcmds = raw.readUInt32LE(20);
const endCmds = 32 + sizeofcmds;
if (endCmds > raw.length) {
  fail("invalid Mach-O 64 load commands bounds");
}

let csLcOff = null;
let csDataoff = null;
let textFileoff = 0n;
let textFilesize = 0n;
let leLcOff = null;
let leFileoff = null;
let minSectOff = raw.length;

let off = 32;
for (let i = 0; i < ncmds; i++) {
  if (off + 8 > endCmds) break;
  const cmd = raw.readUInt32LE(off);
  const csz = raw.readUInt32LE(off + 4);
  if (csz < 8 || off + csz > endCmds) break;
  if (cmd === 0x1d && csz >= 16) {
    csLcOff = off;
    csDataoff = raw.readUInt32LE(off + 8);
  } else if (cmd === 0x19 && csz >= 72) {
    const segRaw = raw.subarray(off + 8, off + 24);
    const nulIdx = segRaw.indexOf(0);
    const segname = (nulIdx >= 0 ? segRaw.subarray(0, nulIdx) : segRaw).toString("utf8");
    const fileoff = raw.readBigUInt64LE(off + 40);
    const filesize = raw.readBigUInt64LE(off + 48);
    const nsects = raw.readUInt32LE(off + 64);
    if (filesize > 0n && fileoff > 0n && Number(fileoff) < minSectOff) {
      minSectOff = Number(fileoff);
    }
    if (segname === "__TEXT") {
      textFileoff = fileoff;
      textFilesize = filesize;
      for (let s = 0; s < nsects; s++) {
        const soff = off + 72 + s * 80;
        if (soff + 80 <= off + csz) {
          const secFoff = raw.readUInt32LE(soff + 48);
          if (secFoff > 0 && secFoff < minSectOff) {
            minSectOff = secFoff;
          }
        }
      }
    } else if (segname === "__LINKEDIT") {
      leLcOff = off;
      leFileoff = fileoff;
    }
  }
  off += csz;
}

if (leLcOff === null || leFileoff === null) {
  fail("Mach-O 64 missing __LINKEDIT segment");
}

const alignUp = (v, a) => Math.floor((v + a - 1) / a) * a;
const alignUpBig = (v, a) => ((v + a - 1n) / a) * a;

if (csLcOff === null) {
  if (endCmds + 16 > minSectOff) {
    fail("Mach-O 64 has insufficient header padding to append LC_CODE_SIGNATURE");
  }
  csDataoff = alignUp(raw.length, 16);
  if (csDataoff > raw.length) {
    raw = Buffer.concat([raw, Buffer.alloc(csDataoff - raw.length)]);
  }
  csLcOff = endCmds;
  raw.writeUInt32LE(0x1d, csLcOff);
  raw.writeUInt32LE(16, csLcOff + 4);
  raw.writeUInt32LE(csDataoff, csLcOff + 8);
  raw.writeUInt32LE(0, csLcOff + 12);
  raw.writeUInt32LE(ncmds + 1, 16);
  raw.writeUInt32LE(sizeofcmds + 16, 20);
} else {
  if (
    csDataoff <= 0 ||
    csDataoff > raw.length ||
    csDataoff % 16 !== 0 ||
    csDataoff < endCmds ||
    BigInt(csDataoff) < leFileoff
  ) {
    fail("Mach-O 64 invalid LC_CODE_SIGNATURE dataoff");
  }
  raw = Buffer.from(raw.subarray(0, csDataoff));
}

const codeLimit = csDataoff;
const pageSize = 4096;
const nCodeSlots = Math.floor((codeLimit + pageSize - 1) / pageSize);
const nSpecialSlots = 5;
const identBytes = Buffer.concat([Buffer.from(ident, "utf8"), Buffer.from([0])]);
const entHdr = Buffer.alloc(8);
entHdr.writeUInt32BE(0xfade7171, 0);
entHdr.writeUInt32BE(8 + xmlBytes.length, 4);
const entBlob = Buffer.concat([entHdr, xmlBytes]);
const entHash = crypto.createHash("sha256").update(entBlob).digest();
const hashOff = 88 + identBytes.length + 32 * nSpecialSlots;
const cdLen = hashOff + 32 * nCodeSlots;
const sbHdr = 28;
const sbLen = sbHdr + cdLen + entBlob.length;
const sigSize = alignUp(sbLen, 16);

const newLeFsz = BigInt(codeLimit) + BigInt(sigSize) - leFileoff;
const newLeVsz = alignUpBig(newLeFsz, 16384n);
raw.writeUInt32LE(sigSize, csLcOff + 12);
raw.writeBigUInt64LE(newLeFsz, leLcOff + 48);
raw.writeBigUInt64LE(newLeVsz, leLcOff + 32);

const xmlStr = xmlBytes.toString("utf8");
if (!xmlStr.includes("<plist") || !xmlStr.includes("<dict>")) {
  fail("invalid Mach-O entitlements plist root");
}
const plistHasTrue = (key) =>
  new RegExp(`<key>\\s*${key.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}\\s*</key>\\s*<true\\s*/>`).test(xmlStr);

const filetype = raw.readUInt32LE(12);
const csFlags = 0x00010002; // CS_ADHOC | CS_RUNTIME
let execsegFlags = filetype === 2 ? 0x0001n : 0n; // CS_EXECSEG_MAIN_BINARY for MH_EXECUTE
if (filetype === 2) {
  if (plistHasTrue("com.apple.security.cs.allow-jit")) {
    execsegFlags |= 0x0040n; // CS_EXECSEG_JIT
  }
  if (plistHasTrue("com.apple.security.cs.allow-unsigned-executable-memory")) {
    execsegFlags |= 0x0010n; // CS_EXECSEG_ALLOW_UNSIGNED
  }
}

const sbTop = Buffer.alloc(sbHdr + 88);
let p = 0;
sbTop.writeUInt32BE(0xfade0cc0, p); p += 4;
sbTop.writeUInt32BE(sbLen, p); p += 4;
sbTop.writeUInt32BE(2, p); p += 4;
sbTop.writeUInt32BE(0, p); p += 4;
sbTop.writeUInt32BE(sbHdr, p); p += 4;
sbTop.writeUInt32BE(5, p); p += 4;
sbTop.writeUInt32BE(sbHdr + cdLen, p); p += 4;
// CodeDirectory (88 bytes)
sbTop.writeUInt32BE(0xfade0c02, p); p += 4;
sbTop.writeUInt32BE(cdLen, p); p += 4;
sbTop.writeUInt32BE(0x00020400, p); p += 4;
sbTop.writeUInt32BE(csFlags, p); p += 4;
sbTop.writeUInt32BE(hashOff, p); p += 4;
sbTop.writeUInt32BE(88, p); p += 4;
sbTop.writeUInt32BE(nSpecialSlots, p); p += 4;
sbTop.writeUInt32BE(nCodeSlots, p); p += 4;
sbTop.writeUInt32BE(codeLimit, p); p += 4;
sbTop.writeUInt8(32, p++);
sbTop.writeUInt8(2, p++);
sbTop.writeUInt8(0, p++);
sbTop.writeUInt8(12, p++);
sbTop.writeUInt32BE(0, p); p += 4;
sbTop.writeUInt32BE(0, p); p += 4;
sbTop.writeUInt32BE(0, p); p += 4;
sbTop.writeUInt32BE(0, p); p += 4;
sbTop.writeBigUInt64BE(0n, p); p += 8;
sbTop.writeBigUInt64BE(textFileoff, p); p += 8;
sbTop.writeBigUInt64BE(textFilesize, p); p += 8;
sbTop.writeBigUInt64BE(execsegFlags, p); p += 8;

const sbParts = [sbTop, identBytes, entHash, Buffer.alloc(32 * (nSpecialSlots - 1))];
const zeroPage = Buffer.alloc(pageSize);
const zeroPageSha = crypto.createHash("sha256").update(zeroPage).digest();
for (let slot = 0; slot < nCodeSlots; slot++) {
  const start = slot * pageSize;
  const chunk = raw.subarray(start, Math.min(start + pageSize, codeLimit));
  if (chunk.length === pageSize && chunk.equals(zeroPage)) {
    sbParts.push(zeroPageSha);
  } else {
    sbParts.push(crypto.createHash("sha256").update(chunk).digest());
  }
}
sbParts.push(entBlob);
const sbRaw = Buffer.concat(sbParts);
const sbPadded = sbRaw.length < sigSize ? Buffer.concat([sbRaw, Buffer.alloc(sigSize - sbRaw.length)]) : sbRaw;

const finalBuf = Buffer.concat([raw, sbPadded]);
const tmpPath = `${machoPath}.zedsign.${process.pid}.tmp`;
fs.writeFileSync(tmpPath, finalBuf);
fs.chmodSync(tmpPath, 0o755);
fs.renameSync(tmpPath, machoPath);
NODE
}

is_supported_zero_c_shim_target() {
  case "${1:-}" in
    x86_64-linux|aarch64-linux|riscv64-linux|x86_64-macos|aarch64-macos|x86_64-windows|aarch64-windows)
      return 0 ;;
    *)
      return 1 ;;
  esac
}

verify_zero_c_shim_release_elf() {
  local exe_path="$1"
  local target_id="${2:-x86_64-linux}"
  [ -s "$exe_path" ] || die "missing linked release binary for Zero-C-Shim audit: ${exe_path}"
  local readelf_bin="" nm_bin=""
  if command -v llvm-readelf >/dev/null 2>&1; then
    readelf_bin="llvm-readelf"
  elif command -v readelf >/dev/null 2>&1; then
    readelf_bin="readelf"
  fi
  if command -v llvm-nm >/dev/null 2>&1; then
    nm_bin="llvm-nm"
  elif command -v nm >/dev/null 2>&1; then
    nm_bin="nm"
  fi
  if [ -n "$readelf_bin" ]; then
    local hdr dyn phdrs
    hdr="$("$readelf_bin" -h "$exe_path" 2>&1 || true)"
    case "$target_id" in
      x86_64-linux)  printf '%s\n' "$hdr" | grep -Eq 'X86-64|AMD x86-64' || die "Zero-C-Shim ELF ${exe_path} wrong machine for ${target_id}" ;;
      aarch64-linux) printf '%s\n' "$hdr" | grep -Eq 'AArch64' || die "Zero-C-Shim ELF ${exe_path} wrong machine for ${target_id}" ;;
      riscv64-linux) printf '%s\n' "$hdr" | grep -Eq 'RISC-V' || die "Zero-C-Shim ELF ${exe_path} wrong machine for ${target_id}" ;;
    esac
    dyn="$("$readelf_bin" -d "$exe_path" 2>&1 || true)"
    if printf '%s\n' "$dyn" | grep -Fq "NEEDED"; then
      die "Zero-C-Shim release binary ${exe_path} has forbidden dynamic NEEDED dependencies"
    fi
    phdrs="$("$readelf_bin" -l "$exe_path" 2>&1 || true)"
    if printf '%s\n' "$phdrs" | grep -Eq 'INTERP|DYNAMIC'; then
      die "Zero-C-Shim release binary ${exe_path} has forbidden PT_INTERP/PT_DYNAMIC"
    fi
  fi
  if [ -n "$nm_bin" ]; then
    local undefs bad_syms
    undefs="$("$nm_bin" -u "$exe_path" 2>/dev/null || true)"
    if [ -n "$undefs" ]; then
      die "Zero-C-Shim release binary ${exe_path} has unresolved undefined symbols"
    fi
    bad_syms="$("$nm_bin" "$exe_path" 2>/dev/null | awk '{print $NF}' | grep -E '(^|_)(rt_shim|mcp_tty_bridge|main_shim)($|_)|^__libc_start_main$' || true)"
    if [ -n "$bad_syms" ]; then
      die "Zero-C-Shim release binary ${exe_path} linked forbidden legacy C-shim/libc symbol(s): ${bad_syms}"
    fi
  fi
}

verify_zero_c_shim_release_macho() {
  local exe_path="$1"
  local target_id="$2"
  [ -s "$exe_path" ] || die "missing linked macOS Zero-C-Shim binary for audit: ${exe_path}"
  node - "$exe_path" "$target_id" <<'NODE'
const fs = require("node:fs");

const [exePath, targetId] = process.argv.slice(2);
const fail = (msg) => {
  console.error(msg);
  process.exit(1);
};
const raw = fs.readFileSync(exePath);
if (raw.length < 32) {
  fail(`Mach-O 64 binary too small: ${exePath}`);
}
const magic = raw.readUInt32LE(0);
const cputype = raw.readUInt32LE(4);
const filetype = raw.readUInt32LE(12);
const ncmds = raw.readUInt32LE(16);
const sizeofcmds = raw.readUInt32LE(20);
if (magic !== 0xfeedfacf || filetype !== 2) {
  fail(`${exePath}: expected Mach-O 64 MH_EXECUTE (magic=0x${magic.toString(16)}, filetype=${filetype})`);
}
const wantCpu = targetId === "x86_64-macos" ? 0x01000007 : 0x0100000c;
if (cputype !== wantCpu) {
  fail(`${exePath}: cputype mismatch for ${targetId} (got 0x${cputype.toString(16)}, want 0x${wantCpu.toString(16)})`);
}

let off = 32;
const endCmds = 32 + sizeofcmds;
const dylibs = [];
let hasMain = false;
let csOff = 0;
let csSz = 0;
let symOff = 0;
let nSyms = 0;
let strOff = 0;
let strSz = 0;
for (let i = 0; i < ncmds; i++) {
  if (off + 8 > endCmds) break;
  const cmd = raw.readUInt32LE(off);
  const csz = raw.readUInt32LE(off + 4);
  if (csz < 8 || off + csz > endCmds) break;
  if (cmd === 0x80000028) {
    hasMain = true;
  } else if (cmd === 0x02 && csz >= 24) {
    symOff = raw.readUInt32LE(off + 8);
    nSyms = raw.readUInt32LE(off + 12);
    strOff = raw.readUInt32LE(off + 16);
    strSz = raw.readUInt32LE(off + 20);
  } else if (cmd === 0x0c && csz >= 24) {
    const nameOff = raw.readUInt32LE(off + 8);
    if (nameOff < csz) {
      const slice = raw.subarray(off + nameOff, off + csz);
      const nul = slice.indexOf(0);
      dylibs.push((nul >= 0 ? slice.subarray(0, nul) : slice).toString("utf8"));
    }
  } else if (cmd === 0x1d && csz >= 16) {
    csOff = raw.readUInt32LE(off + 8);
    csSz = raw.readUInt32LE(off + 12);
  }
  off += csz;
}

if (!hasMain) fail(`${exePath}: missing LC_MAIN load command`);
if (dylibs.length !== 1 || dylibs[0] !== "/usr/lib/libSystem.B.dylib") {
  fail(`${exePath}: Zero-C-Shim macOS binary must link ONLY /usr/lib/libSystem.B.dylib (got: ${JSON.stringify(dylibs)})`);
}
if (csOff <= 0 || csSz <= 0 || csOff + csSz > raw.length) {
  fail(`${exePath}: missing valid LC_CODE_SIGNATURE (Hardened Runtime JIT)`);
}
const sig = raw.subarray(csOff, csOff + csSz);
if (!sig.includes(Buffer.from("com.apple.security.cs.allow-jit"))) {
  fail(`${exePath}: LC_CODE_SIGNATURE missing com.apple.security.cs.allow-jit entitlement`);
}
const cdPos = sig.indexOf(Buffer.from([0xfa, 0xde, 0x0c, 0x02]));
if (cdPos < 0 || cdPos + 16 > sig.length) {
  fail(`${exePath}: LC_CODE_SIGNATURE missing CodeDirectory (0xFADE0C02)`);
}
const csFlags = sig.readUInt32BE(cdPos + 12);
if ((csFlags & 0x00010002) !== 0x00010002) {
  fail(`${exePath}: CodeDirectory missing CS_ADHOC|CS_RUNTIME flags (got 0x${csFlags.toString(16)})`);
}
// Inspect Mach-O LC_SYMTAB symbol names (never raw .rodata strings, which in self-hosted
// compiler binaries legitimately contain diagnostic messages referencing retired C-shim names).
if (nSyms > 0 && symOff > 0 && strOff > 0 && strOff + strSz <= raw.length) {
  const symTabEnd = Math.min(raw.length, symOff + nSyms * 16);
  for (let p = symOff; p + 16 <= symTabEnd; p += 16) {
    const strx = raw.readUInt32LE(p);
    if (strx === 0 || strx >= strSz) continue;
    const sStart = strOff + strx;
    const nul = raw.indexOf(0, sStart);
    const symName = raw.subarray(sStart, nul >= 0 && nul <= strOff + strSz ? nul : strOff + strSz).toString("utf8").toLowerCase();
    if (symName.includes("$") || symName.includes("__zed__")) continue;
    for (const bad of ["rt_shim", "main_shim", "mcp_tty_bridge"]) {
      if (symName.includes(bad)) {
        fail(`${exePath}: forbidden C-shim symbol '${symName}' found in macOS LC_SYMTAB`);
      }
    }
  }
}
NODE
}

verify_zero_c_shim_release_pe() {
  local exe_path="$1"
  local target_id="$2"
  [ -s "$exe_path" ] || die "missing linked Windows Zero-C-Shim PE binary for audit: ${exe_path}"
  node - "$exe_path" "$target_id" <<'NODE'
const fs = require("node:fs");

const [exePath, targetId] = process.argv.slice(2);
const fail = (msg) => {
  console.error(msg);
  process.exit(1);
};
const raw = fs.readFileSync(exePath);
if (raw.length < 0x100 || raw[0] !== 0x4d || raw[1] !== 0x5a) {
  fail(`${exePath}: invalid PE DOS magic`);
}
const peOff = raw.readUInt32LE(0x3c);
if (peOff + 24 > raw.length || !raw.subarray(peOff, peOff + 4).equals(Buffer.from("PE\0\0"))) {
  fail(`${exePath}: missing PE signature`);
}
const machine = raw.readUInt16LE(peOff + 4);
const nsect = raw.readUInt16LE(peOff + 6);
const coffSymPtr = raw.readUInt32LE(peOff + 12);
const coffSymCnt = raw.readUInt32LE(peOff + 16);
const optSz = raw.readUInt16LE(peOff + 20);
const wantMach = targetId === "x86_64-windows" ? 0x8664 : 0xaa64;
if (machine !== wantMach) {
  fail(`${exePath}: PE machine mismatch for ${targetId} (got 0x${machine.toString(16)}, want 0x${wantMach.toString(16)})`);
}
const optOff = peOff + 24;
const optMagic = raw.readUInt16LE(optOff);
if (optMagic !== 0x020b) {
  fail(`${exePath}: expected PE32+ (0x020B), got 0x${optMagic.toString(16)}`);
}
const impRva = raw.readUInt32LE(optOff + 112 + 8);
const impSz = raw.readUInt32LE(optOff + 112 + 12);
const sectOff = optOff + optSz;
const sects = [];
for (let i = 0; i < nsect; i++) {
  const so = sectOff + i * 40;
  const vsz = raw.readUInt32LE(so + 8);
  const vrva = raw.readUInt32LE(so + 12);
  const rsz = raw.readUInt32LE(so + 16);
  const rptr = raw.readUInt32LE(so + 20);
  sects.push([vrva, Math.max(vsz, rsz), rptr]);
}

const rvaToOff = (rva) => {
  for (const [vrva, span, rptr] of sects) {
    if (vrva <= rva && rva < vrva + span) return rptr + (rva - vrva);
  }
  return -1;
};

const allowedDlls = new Set(["kernel32.dll", "ws2_32.dll", "bcrypt.dll"]);
const forbiddenSyms = ["msvcrt", "ucrtbase", "vcruntime", "api-ms-win-crt", "rt_shim", "main_shim", "mcp_tty_bridge"];
const dlls = [];
const impSyms = [];
if (impRva && impSz) {
  let ioff = rvaToOff(impRva);
  while (ioff >= 0 && ioff + 20 <= raw.length) {
    const origFt = raw.readUInt32LE(ioff);
    const nameRva = raw.readUInt32LE(ioff + 12);
    const ft = raw.readUInt32LE(ioff + 16);
    if (origFt === 0 && nameRva === 0 && ft === 0) break;
    const noff = rvaToOff(nameRva);
    if (noff >= 0) {
      const end = raw.indexOf(0, noff);
      const dll = raw.subarray(noff, end >= 0 ? end : raw.length).toString("latin1").toLowerCase();
      dlls.push(dll);
    }
    const thunkRva = origFt || ft;
    let toff = thunkRva ? rvaToOff(thunkRva) : -1;
    while (toff >= 0 && toff + 8 <= raw.length) {
      const entry = raw.readBigUInt64LE(toff);
      if (entry === 0n) break;
      if ((entry & (1n << 63n)) === 0n) {
        const hnOff = rvaToOff(Number(entry & 0x7fffffffn));
        if (hnOff >= 0 && hnOff + 2 < raw.length) {
          const end = raw.indexOf(0, hnOff + 2);
          impSyms.push(raw.subarray(hnOff + 2, end >= 0 ? end : raw.length).toString("latin1").toLowerCase());
        }
      }
      toff += 8;
    }
    ioff += 20;
  }
}

if (dlls.length === 0 || !dlls.includes("kernel32.dll")) {
  fail(`${exePath}: PE32+ import table missing kernel32.dll (got: ${JSON.stringify(dlls)})`);
}
const badDlls = dlls.filter((d) => !allowedDlls.has(d));
if (badDlls.length > 0) {
  fail(`${exePath}: PE32+ binary imports forbidden non-Zero-C-Shim DLL(s): ${JSON.stringify(badDlls)} (allowed: ${JSON.stringify([...allowedDlls].sort())})`);
}
for (const symName of impSyms) {
  for (const bad of forbiddenSyms) {
    if (symName.includes(bad)) {
      fail(`${exePath}: forbidden CRT/C-shim imported symbol '${symName}' in PE32+ binary`);
    }
  }
}
if (coffSymPtr > 0 && coffSymCnt > 0 && coffSymPtr + coffSymCnt * 18 <= raw.length) {
  const strTabOff = coffSymPtr + coffSymCnt * 18;
  const strTabSz = strTabOff + 4 <= raw.length ? raw.readUInt32LE(strTabOff) : 0;
  for (let i = 0; i < coffSymCnt; i++) {
    const p = coffSymPtr + i * 18;
    let symName = "";
    if (raw.readUInt32LE(p) === 0) {
      const so = raw.readUInt32LE(p + 4);
      if (so >= 4 && so < strTabSz && strTabOff + so < raw.length) {
        const end = raw.indexOf(0, strTabOff + so);
        symName = raw.subarray(strTabOff + so, end >= 0 ? end : strTabOff + strTabSz).toString("latin1").toLowerCase();
      }
    } else {
      const end = raw.indexOf(0, p);
      symName = raw.subarray(p, end >= 0 && end < p + 8 ? end : p + 8).toString("latin1").toLowerCase();
    }
    if (symName.includes("$") || symName.includes("__zed__")) { i += raw[p + 17]; continue; }
    for (const bad of forbiddenSyms) {
      if (symName.includes(bad)) {
        fail(`${exePath}: forbidden CRT/C-shim symbol '${symName}' in PE32+ COFF symtab`);
      }
    }
    i += raw[p + 17];
  }
}
NODE
}

is_forbidden_zero_c_shim_token() {
  local raw="${1:-}"
  local target_id="${2:-}"
  local norm base
  [ -n "$raw" ] || return 0
  norm="$(printf '%s' "$raw" | tr '\\' '/' | tr '[:upper:]' '[:lower:]')"
  base="$(basename "$norm")"
  # Target-aware OS system library allowlist (ZERO C compiler / ZERO C shims / ZERO CRT):
  # macOS links directly against Apple's /usr/lib/libSystem.B.dylib;
  # Windows links directly against kernel32.lib / ws2_32.lib / bcrypt.lib.
  case "$target_id" in
    x86_64-macos|aarch64-macos)
      case "$norm" in
        -lsystem|*/libsystem.b.dylib|*/libsystem.b.tbd|libsystem.b.dylib|libsystem.b.tbd)
          return 1 ;;
      esac
      ;;
    x86_64-windows|aarch64-windows)
      case "$base" in
        kernel32.lib|ws2_32.lib|bcrypt.lib)
          return 1 ;;
      esac
      ;;
  esac
  # P84(1): Match linker flags only on tokens starting with '-', and forbidden names on basename only
  # so a valid build directory like `/work/x-libc/` never rejects clean inputs.
  case "$norm" in
    -l*|-*dynamic-linker*|-*libc*)
      return 0 ;;
  esac
  case "$base" in
    *rt_shim*|*mcp_tty_bridge*|*main_shim*|*zed-entry.c*|*libc.so*|*libc.a*|*libcmt*|*msvcrt*|*ucrtbase*|*vcruntime*|*api-ms-win-crt*)
      return 0 ;;
    *.c|*.h|cc|gcc|clang|c++|g++|clang++|tcc|cl.exe|crt0.o|crt1.o|scrt1.o|rcrt1.o|gcrt1.o|crti.o|crtn.o|crtbegin.o|crtend.o|libc.a|libc.so|libc.so.6|libcmt.lib)
      return 0 ;;
  esac
  return 1
}

assert_not_bin_lib_prefix() {
  local raw_dir="${1:-}"
  local norm_dir="$raw_dir"
  while [ "$norm_dir" != "/" ] && [ "${norm_dir%/}" != "$norm_dir" ]; do
    norm_dir="${norm_dir%/}"
  done
  [ -n "$norm_dir" ] || norm_dir="/"
  local low_dir
  low_dir="$(printf '%s' "$norm_dir" | tr '\\' '/' | tr '[:upper:]' '[:lower:]')"
  case "$low_dir" in
    bin|./bin|*/bin|*/bin/lib|*/bin/lib/*|*/bin/lib64|*/bin/lib64/*|bin/lib|bin/lib/*|bin/lib64|bin/lib64/*)
      die "refusing forbidden bin/ or bin/lib/ staging prefix (pass release prefix, not bin/): ${raw_dir}"
      ;;
  esac
}

pick_zero_c_shim_linker() {
  local override="${1:-${ZED_LD:-}}"
  local target_id="${2:-x86_64-linux}"
  local cand base
  if [ -n "$override" ]; then
    if is_forbidden_zero_c_shim_token "$override" "$target_id"; then
      die "--zero-c-shim forbids C compiler / C-shim linker '${override}' for ${target_id}"
    fi
    base="$(basename "$(printf '%s' "$override" | tr '\\' '/' | tr '[:upper:]' '[:lower:]')")"
    case "$target_id" in
      x86_64-macos|aarch64-macos)
        case "$base" in
          ld64.lld|ld64.lld-*|ld) ;;
          *) die "--zero-c-shim for ${target_id} requires ld64.lld or ld, refusing '${override}'" ;;
        esac
        ;;
      x86_64-windows|aarch64-windows)
        case "$base" in
          lld-link|lld-link.exe|lld-link-*|link.exe|link) ;;
          *) die "--zero-c-shim for ${target_id} requires lld-link or link.exe, refusing '${override}'" ;;
        esac
        ;;
      *)
        case "$base" in
          ld.lld|ld|ld.bfd|ld.lld-*) ;;
          *) die "--zero-c-shim requires ld.lld or ld, refusing '${override}'" ;;
        esac
        ;;
    esac
    command -v "$override" >/dev/null 2>&1 || die "--zero-c-shim linker not found on PATH: ${override}"
    printf '%s\n' "$override"
    return 0
  fi
  case "$target_id" in
    x86_64-macos|aarch64-macos)
      for cand in ld64.lld ld; do
        if command -v "$cand" >/dev/null 2>&1; then
          printf '%s\n' "$cand"
          return 0
        fi
      done
      die "no pure Mach-O linker (ld64.lld or ld) found on PATH for --zero-c-shim (${target_id})"
      ;;
    x86_64-windows|aarch64-windows)
      for cand in lld-link lld-link.exe link.exe; do
        if command -v "$cand" >/dev/null 2>&1; then
          printf '%s\n' "$cand"
          return 0
        fi
      done
      die "no pure PE32+ linker (lld-link or link.exe) found on PATH for --zero-c-shim (${target_id})"
      ;;
    *)
      for cand in ld.lld ld; do
        if command -v "$cand" >/dev/null 2>&1; then
          printf '%s\n' "$cand"
          return 0
        fi
      done
      die "no pure static ELF linker (ld.lld or ld) found on PATH for --zero-c-shim"
      ;;
  esac
}

pick_pure_rt_compiler() {
  local override="${1:-}"
  local chosen="" source_label="" sha=""
  # P81: Fail closed if an explicit --compiler or ZED_STAGE2_COMPILER path is missing/non-executable;
  # never silently fall back to a fixed /tmp/stage2_latest path; always log chosen path + SHA-256.
  if [ -n "$override" ]; then
    if [ ! -f "$override" ] || [ ! -x "$override" ]; then
      die "explicit --compiler binary not found or not executable: ${override}"
    fi
    chosen="$override"
    source_label="explicit --compiler"
  elif [ -n "${ZED_STAGE2_COMPILER:-}" ]; then
    if [ ! -f "$ZED_STAGE2_COMPILER" ] || [ ! -x "$ZED_STAGE2_COMPILER" ]; then
      die "ZED_STAGE2_COMPILER binary not found or not executable: ${ZED_STAGE2_COMPILER}"
    fi
    chosen="$ZED_STAGE2_COMPILER"
    source_label="ZED_STAGE2_COMPILER"
  elif command -v zedc >/dev/null 2>&1; then
    chosen="$(command -v zedc)"
    source_label="PATH(zedc)"
  else
    die "no executable pure-Zed compiler found for stage-pure-rt (pass --compiler <path> or set ZED_STAGE2_COMPILER; refusing fixed /tmp/stage2_latest default)"
  fi
  sha="$(sha256_file "$chosen" | tr '[:upper:]' '[:lower:]')"
  echo "==> Selected pure-RT compiler (${source_label}): ${chosen} (sha256=${sha})" >&2
  printf '%s\n' "$chosen"
}

audit_pure_rt_archive_and_start() {
  local archive_a="$1"
  local start_o="$2"
  local target_id="${3:-x86_64-linux}"
  local tier0_only="${4:-0}"
  local valgrind_slab="${5:-0}"
  if is_forbidden_zero_c_shim_token "$archive_a" "$target_id"; then
    die "--zero-c-shim forbids C-shim/libc archive path: ${archive_a}"
  fi
  if is_forbidden_zero_c_shim_token "$start_o" "$target_id"; then
    die "--zero-c-shim forbids C-shim/CRT startup object path: ${start_o}"
  fi
  [ -s "$archive_a" ] || die "missing or empty pure-Zed runtime archive: ${archive_a}"
  [ -s "$start_o" ] || die "missing or empty pure-Zed startup object: ${start_o}"
  command -v node >/dev/null 2>&1 || die "node is required to audit pure-Zed runtime archive"
  node - "$archive_a" "$start_o" "$target_id" "$tier0_only" "$valgrind_slab" <<'NODE'
const { spawnSync } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");

const [archiveA, startO, targetId, tier0Str, vgSlabStr] = process.argv.slice(2);
const tier0Only = tier0Str === "1";
const valgrindSlab = vgSlabStr === "1";
const fail = (msg) => {
  console.error(msg);
  process.exit(1);
};

function which(...names) {
  const dirs = (process.env.PATH || "").split(path.delimiter).filter(Boolean);
  for (const name of names) {
    for (const dir of dirs) {
      for (const ext of process.platform === "win32" ? ["", ".exe"] : [""]) {
        const cand = path.join(dir, name + ext);
        try {
          fs.accessSync(cand, fs.constants.X_OK);
          if (fs.statSync(cand).isFile()) return cand;
        } catch (_) {}
      }
    }
  }
  return null;
}

const arBin = which("llvm-ar", "ar");
const nmBin = which("llvm-nm", "nm");
const readelfBin = which("llvm-readelf", "readelf");
if (!arBin || !nmBin) fail("missing ar/llvm-ar or nm/llvm-nm for pure-Zed runtime audit");

const FORBIDDEN_SUBSTRS = [
  "rt_shim", "main_shim", "mcp_tty_bridge", "libc", "__libc_start_main",
  "crt1", "scrt1", "glibc", "msvcrt", "ucrtbase", "vcruntime", "api-ms-win-crt",
];
const FORBIDDEN_EXACT_ELF = new Set([
  "malloc", "calloc", "realloc", "free", "printf", "fprintf",
  // Pure-Zed `s1_gap_os_cli.zed` exports `@export_c("abort")` via Linux `SYS_exit_group(134)` (0 libc).
  "puts", "fopen", "fclose", "exit", "_exit", "main", "dlopen",
]);
const FORBIDDEN_EXACT_NON_ELF = new Set([
  "malloc", "_malloc", "calloc", "_calloc", "realloc", "_realloc", "free", "_free",
  "printf", "_printf", "fprintf", "_fprintf", "puts", "_puts", "fopen", "_fopen",
  // Pure-Zed `s1_gap_os_cli.zed` exports `@export_c("abort")` via `__rt_sys_exit_group(134)` (0 libc).
  "fclose", "_fclose",
]);
const PURE_PREDICATES = new Set(["rt_kernel_ext_rtke_os_portable_raw__is_libc_crt"]);
const MACOS_ALLOWED_LIBSYSTEM = new Set([
  "__exit", "_mmap", "_munmap", "_mprotect", "_write", "_read", "_pread", "_open", "_openat",
  "_close", "_ioctl", "_clock_gettime", "_pthread_jit_write_protect_np", "___error",
  "_fstat", "_stat", "_lstat", "_fstatat",
  "_stat$INODE64", "_lstat$INODE64", "_fstat$INODE64", "_fstatat$INODE64",
  "_mkdir", "_unlink", "_rmdir", "_rename", "_getcwd", "_fork", "_execve", "_waitpid",
  "_pipe", "_dup2", "_fcntl", "_access", "_getenv", "_poll", "_mincore", "__NSGetExecutablePath",
  "_getpid", "_nanosleep", "_sched_yield", "_mach_absolute_time", "_fsync", "_readlink",
  "_chmod", "_opendir", "_readdir", "_closedir", "_dlopen", "_dlsym", "_dlclose", "_dlerror",
]);
const WIN_ALLOWED_OS_IMPORTS = new Set([
  "ExitProcess", "VirtualAlloc", "VirtualFree", "VirtualProtect", "VirtualQuery", "WriteFile", "ReadFile",
  "GetStdHandle", "CreateFileA", "CloseHandle", "GetCurrentProcessId", "GetLastError",
  "Sleep", "SwitchToThread", "QueryPerformanceCounter", "QueryPerformanceFrequency",
  "GetCommandLineA", "GetCommandLineW", "GetEnvironmentVariableA", "GetModuleFileNameA",
  "GetFileAttributesA", "GetFileAttributesExA", "GetFileSizeEx", "SetFilePointerEx",
  "LoadLibraryA", "GetProcAddress", "FreeLibrary", "GetConsoleMode", "SetConsoleMode",
  "GetConsoleScreenBufferInfo", "FlushFileBuffers", "GetCurrentDirectoryA",
  "CreateDirectoryA", "DeleteFileA", "RemoveDirectoryA", "MoveFileExA",
  "CreateProcessA", "WaitForSingleObject", "GetExitCodeProcess",
  "FindFirstFileA", "FindNextFileA", "FindClose",
  "WSAStartup", "WSACleanup", "socket", "closesocket", "connect", "bind", "listen",
  "accept", "send", "recv", "BCryptGenRandom",
]);

function run(cmd) {
  const r = spawnSync(cmd[0], cmd.slice(1), { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  if (r.status !== 0) {
    fail(`audit command failed (${cmd.join(" ")}): ${(r.stderr || "").trim()}`);
  }
  return r.stdout || "";
}

const arHead = Buffer.alloc(8);
const arFd = fs.openSync(archiveA, "r");
fs.readSync(arFd, arHead, 0, 8, 0);
fs.closeSync(arFd);
if (!arHead.equals(Buffer.from("!<arch>\n"))) {
  fail(`invalid archive magic in ${archiveA}`);
}
const members = run([arBin, "t", archiveA]).split(/\r?\n/).map((l) => l.trim()).filter(Boolean);
if (members.length === 0) fail(`empty pure-Zed archive: ${archiveA}`);
const armapOut = run([nmBin, "--print-armap", archiveA]);
if (!armapOut.includes("Archive map") && !armapOut.includes("Archive index:")) {
  fail(`missing symbol index in ${archiveA}`);
}

const startBytes = fs.readFileSync(startO);
const isLinux = targetId.endsWith("-linux");
const isMacos = targetId.endsWith("-macos");
const isWin = targetId.endsWith("-windows");
let wantEntry = "";

if (isLinux) {
  if (!readelfBin) fail("readelf/llvm-readelf required to audit Linux ELF64 startup object");
  const hdr = run([readelfBin, "-h", startO]);
  for (const tok of ["ELF64", "REL (Relocatable file)"]) {
    if (!hdr.includes(tok)) fail(`${startO}: invalid ELF64 relocatable header (missing ${tok})`);
  }
  if (targetId === "aarch64-linux" && !hdr.includes("AArch64")) {
    fail(`${startO}: expected AArch64 ELF64 header`);
  }
  if (targetId === "riscv64-linux") {
    if (!hdr.includes("RISC-V")) fail(`${startO}: expected RISC-V ELF64 header`);
    const eflags = startBytes.readUInt32LE(48);
    if ((eflags & 0x6) !== 0x4) {
      fail(`${startO}: expected RISC-V double-float ABI e_flags=0x4 (got 0x${eflags.toString(16)})`);
    }
  }
  wantEntry = "_start";
} else if (isMacos) {
  if (startBytes.length < 32) fail(`${startO}: Mach-O 64 startup object too small`);
  const magic = startBytes.readUInt32LE(0);
  const cputype = startBytes.readUInt32LE(4);
  const ftype = startBytes.readUInt32LE(12);
  const wantCpu = targetId === "x86_64-macos" ? 0x01000007 : 0x0100000c;
  if (magic !== 0xfeedfacf || ftype !== 1 || cputype !== wantCpu) {
    fail(`${startO}: invalid Mach-O 64 MH_OBJECT for ${targetId} (magic=0x${magic.toString(16)}, cpu=0x${cputype.toString(16)}, type=${ftype})`);
  }
  wantEntry = "_main";
} else if (isWin) {
  if (startBytes.length < 20) fail(`${startO}: COFF64 startup object too small`);
  const mach = startBytes.readUInt16LE(0);
  const wantMach = targetId === "x86_64-windows" ? 0x8664 : 0xaa64;
  if (mach !== wantMach) {
    fail(`${startO}: invalid COFF64 machine for ${targetId} (got 0x${mach.toString(16)}, want 0x${wantMach.toString(16)})`);
  }
  wantEntry = "mainCRTStartup";
} else {
  fail(`unsupported target for pure-Zed runtime audit: ${targetId}`);
}

const DEF_TYPES = new Set(["T", "D", "R", "B", "W", "S"]);
const owners = new Map();
let cur = "";
for (const line of run([nmBin, "-g", "--defined-only", archiveA]).split(/\r?\n/)) {
  const s = line.trim();
  if (!s) continue;
  if (s.endsWith(":")) {
    cur = s.slice(0, -1);
    continue;
  }
  const parts = s.split(/\s+/);
  if (parts.length >= 3 && DEF_TYPES.has(parts[1])) {
    if (!owners.has(parts[2])) owners.set(parts[2], []);
    owners.get(parts[2]).push(cur);
  }
}

const dups = {};
for (const [k, v] of owners) {
  if (v.length > 1) dups[k] = v;
}
if (Object.keys(dups).length > 0) {
  fail(`duplicate global definitions in ${archiveA}: ${JSON.stringify(dups)}`);
}

const startDefs = new Set();
for (const line of run([nmBin, "-g", "--defined-only", startO]).split(/\r?\n/)) {
  const parts = line.trim().split(/\s+/);
  if (parts.length >= 3 && DEF_TYPES.has(parts[1])) startDefs.add(parts[2]);
}
if (!startDefs.has(wantEntry)) fail(`${startO}: missing required ${wantEntry} symbol`);

const overlap = [...startDefs].filter((s) => owners.has(s)).sort();
if (overlap.length > 0) fail(`${startO} overlaps symbols in ${archiveA}: ${JSON.stringify(overlap)}`);

const undefs = new Set();
for (const p of [archiveA, startO]) {
  for (const line of run([nmBin, "-u", p]).split(/\r?\n/)) {
    const parts = line.trim().split(/\s+/).filter(Boolean);
    if (parts.length === 2 && parts[0] === "U") undefs.add(parts[1]);
    else if (parts.length === 1 && parts[0] !== "U" && !parts[0].endsWith(":")) undefs.add(parts[0]);
  }
}

const allSyms = new Set([...owners.keys(), ...startDefs, ...undefs]);
const forbExact = isLinux ? FORBIDDEN_EXACT_ELF : FORBIDDEN_EXACT_NON_ELF;
const bad = [...allSyms]
  .filter(
    (s) =>
      !PURE_PREDICATES.has(s) &&
      !(isMacos && MACOS_ALLOWED_LIBSYSTEM.has(s)) &&
      (forbExact.has(s) || FORBIDDEN_SUBSTRS.some((tok) => s.toLowerCase().includes(tok))),
  )
  .sort();
if (bad.length > 0) {
  fail(`forbidden C-shim/libc/CRT symbols found in pure-Zed runtime (${targetId}): ${JSON.stringify(bad.slice(0, 20))}`);
}

const pfx = isMacos ? "_" : "";
const req = tier0Only
  ? [`${pfx}g_s1_live_objects`, `${pfx}g_s1_bigint_active`, `${pfx}s1_int_return_main`, `${pfx}__rt_syscall6`]
  : [`${pfx}s1_init_argv`, `${pfx}s1_verify_live_zero`, `${pfx}g_s1_live_objects`, `${pfx}s1_int_return_main`];
const miss = req.filter((r) => !owners.has(r));
if (miss.length > 0) {
  fail(`${archiveA}: missing required pure-Zed runtime symbols (${targetId}): ${JSON.stringify(miss)}`);
}

const allowedExt = new Set([`${pfx}zed_main`]);
if (isMacos) for (const s of MACOS_ALLOWED_LIBSYSTEM) allowedExt.add(s);
else if (isWin) for (const s of WIN_ALLOWED_OS_IMPORTS) allowedExt.add(s);
if (tier0Only) {
  allowedExt.add(`${pfx}s1_init_argv`);
  allowedExt.add(`${pfx}s1_verify_live_zero`);
  for (const s of undefs) if (s.startsWith(`${pfx}rtu_bi_`)) allowedExt.add(s);
}

const unresolvedInternal = [...undefs]
  .filter((s) => !owners.has(s) && !startDefs.has(s) && !allowedExt.has(s))
  .sort();
if (unresolvedInternal.length > 0) {
  fail(`${archiveA}: unresolved internal runtime symbols (${targetId}): ${JSON.stringify(unresolvedInternal.slice(0, 20))}`);
}

if (isLinux && !tier0Only && owners.has(`${pfx}__rt_sys_mmap`)) {
  for (const wrapSym of ["__wrap___rt_sys_mmap", "__wrap___rt_sys_munmap"]) {
    if (!owners.has(wrapSym)) {
      fail(`${archiveA}: missing required slab interposition wrapper symbol: ${wrapSym}`);
    }
  }
}

let vgSymCount = 0;
let vgMagicNopCount = 0;
if (targetId === "x86_64-linux" && !tier0Only) {
  const VG_MAGIC_NOP = Buffer.from([
    0x48, 0xc1, 0xc7, 0x03,
    0x48, 0xc1, 0xc7, 0x0d,
    0x48, 0xc1, 0xc7, 0x3d,
    0x48, 0xc1, 0xc7, 0x33,
    0x48, 0x87, 0xdb,
  ]);
  const archiveBytes = fs.readFileSync(archiveA);
  let pos = 0;
  while (pos >= 0 && pos <= archiveBytes.length - VG_MAGIC_NOP.length) {
    const hit = archiveBytes.indexOf(VG_MAGIC_NOP, pos);
    if (hit < 0) break;
    vgMagicNopCount += 1;
    pos = hit + VG_MAGIC_NOP.length;
  }
  const RT_VG_SYM_RE = /^(__rt_vg_client_req|__rt_vg_req5)$|s1_vg_slab|vg_client_req/i;
  const rtVgDefs = [...owners.keys()].filter((s) => RT_VG_SYM_RE.test(s)).sort();
  const rtVgUndefs = [...undefs].filter((s) => RT_VG_SYM_RE.test(s)).sort();
  const hasVgMember = members.includes("z20a_vg_client_req.o");
  vgSymCount = rtVgDefs.length;

  if (valgrindSlab) {
    if (!hasVgMember) {
      fail(`Archive Control 0 FAILED (${archiveA}): --valgrind-slab archive missing z20a_vg_client_req.o`);
    }
    if (vgSymCount !== 2 || !owners.has("__rt_vg_client_req") || !owners.has("__rt_vg_req5")) {
      fail(
        `Archive Control 0 FAILED (${archiveA}): --valgrind-slab archive expected exactly 2 runtime VG syms ` +
          `(__rt_vg_client_req, __rt_vg_req5), got ${vgSymCount}: ${JSON.stringify(rtVgDefs)}`,
      );
    }
    if (vgMagicNopCount !== 1) {
      fail(
        `Archive Control 0 FAILED (${archiveA}): --valgrind-slab archive expected exactly 1 Valgrind magic NOP, ` +
          `got ${vgMagicNopCount}`,
      );
    }
  } else {
    if (hasVgMember || vgSymCount !== 0 || rtVgUndefs.length !== 0 || vgMagicNopCount !== 0) {
      fail(
        `Archive Control 0 FAILED (${archiveA}): default archive must contain 0 VG members, 0 runtime VG syms, ` +
          `and 0 magic NOPs (got member=${hasVgMember}, defs=${JSON.stringify(rtVgDefs)}, ` +
          `undefs=${JSON.stringify(rtVgUndefs)}, magic_nops=${vgMagicNopCount})`,
      );
    }
  }
}

console.log(
  `PURE_RT_AUDIT_OK: target=${targetId} members=${members.length} globals=${owners.size} ` +
    `archive_bytes=${fs.statSync(archiveA).size} start_bytes=${fs.statSync(startO).size} ` +
    `duplicates=0 forbidden_c_shim_syms=0 unresolved_internal=0 ` +
    `valgrind_slab=${valgrindSlab ? 1 : 0} vg_syms=${vgSymCount} vg_magic_nops=${vgMagicNopCount}`,
);
NODE
}

check_zero_c_shim_precompile_symbols() {
  local archive_a="$1"
  local start_o="$2"
  local target_id="x86_64-linux"
  if [ "${3:-}" = "--target" ]; then
    target_id="$4"
    shift 4
  else
    shift 2
  fi
  [ $# -gt 0 ] || return 0
  [ -s "$archive_a" ] || die "missing pure-Zed runtime archive for pre-compile symbol check: ${archive_a}"
  [ -s "$start_o" ] || die "missing pure-Zed startup object for pre-compile symbol check: ${start_o}"
  command -v node >/dev/null 2>&1 || die "node is required for --zero-c-shim pre-compile symbol audit"
  node - "$REPO_ROOT" "$archive_a" "$start_o" "$target_id" "$@" <<'NODE'
const { spawnSync } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");

const [repoRoot, archiveA, startO, targetId, ...entryArgs] = process.argv.slice(2);
const entries = entryArgs.filter(Boolean);
const fail = (msg) => {
  console.error(msg);
  process.exit(1);
};

function which(...names) {
  const dirs = (process.env.PATH || "").split(path.delimiter).filter(Boolean);
  for (const name of names) {
    for (const dir of dirs) {
      for (const ext of process.platform === "win32" ? ["", ".exe"] : [""]) {
        const cand = path.join(dir, name + ext);
        try {
          fs.accessSync(cand, fs.constants.X_OK);
          if (fs.statSync(cand).isFile()) return cand;
        } catch (_) {}
      }
    }
  }
  return names[names.length - 1];
}

const nmBin = which("llvm-nm", "nm");
const DEF_TYPES = new Set(["T", "D", "R", "B", "W", "S"]);

function nmDefined(p) {
  const r = spawnSync(nmBin, ["-g", "--defined-only", p], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  if (r.status !== 0) fail(`nm failed on ${p}: ${(r.stderr || "").trim()}`);
  const out = new Set();
  for (const line of (r.stdout || "").split(/\r?\n/)) {
    const parts = line.trim().split(/\s+/);
    if (parts.length >= 3 && DEF_TYPES.has(parts[1])) {
      const sym = parts[2];
      out.add(sym);
      if (targetId.endsWith("-macos") && sym.startsWith("_")) out.add(sym.slice(1));
    }
  }
  return out;
}

const definedAll = new Set([...nmDefined(archiveA), ...nmDefined(startO)]);
const commentRe = /\/\/[^\n]*|\/\*[\s\S]*?\*\//g;
const importRe = /^[ \t]*import\s+([A-Za-z0-9_.]+)/gm;
const foreignRe = /@foreign\s*\(\s*"c"\s*,\s*"([^"]+)"\s*\)/g;

function resolveMod(srcRoot, cur, mod) {
  const parts = mod.replace(/\.+$/, "").split(".").filter(Boolean);
  if (parts.length === 0) return null;
  for (const base of [
    path.join(srcRoot, "zed/selfhost"),
    path.join(srcRoot, "zed/prelude"),
    path.dirname(cur),
    path.join(srcRoot, "zed/lib"),
  ]) {
    const cand = path.join(base, ...parts) + ".zed";
    if (fs.existsSync(cand) && fs.statSync(cand).isFile()) return cand;
  }
  return null;
}

const failures = [];
for (const entry of entries) {
  if (!fs.existsSync(entry) || !fs.statSync(entry).isFile()) continue;
  let srcRoot = repoRoot;
  const ep = path.resolve(entry);
  let anc = path.dirname(ep);
  while (true) {
    if (fs.existsSync(path.join(anc, "zed/selfhost")) && fs.statSync(path.join(anc, "zed/selfhost")).isDirectory()) {
      srcRoot = anc;
      break;
    }
    const parent = path.dirname(anc);
    if (parent === anc) break;
    anc = parent;
  }
  const visited = new Set();
  const stack = [ep];
  const foreigns = new Set();
  while (stack.length > 0) {
    const cur = stack.pop();
    if (visited.has(cur) || !fs.existsSync(cur) || !fs.statSync(cur).isFile()) continue;
    visited.add(cur);
    const txt = fs.readFileSync(cur, "utf8").replace(commentRe, "");
    for (const m of txt.matchAll(foreignRe)) foreigns.add(m[1]);
    for (const m of txt.matchAll(importRe)) {
      const tgt = resolveMod(srcRoot, cur, m[1]);
      if (tgt) {
        const rt = path.resolve(tgt);
        if (!visited.has(rt)) stack.push(rt);
      }
    }
  }
  const missing = [...foreigns].filter((s) => !definedAll.has(s)).sort();
  if (missing.length > 0) failures.push([path.basename(entry), missing]);
}

if (failures.length > 0) {
  const lines = [
    "P80 pre-compile --zero-c-shim symbol audit FAILED before compilation:",
    `  --zero-c-shim (${targetId}) links pure-Zed/zero-libc programs only; the target program(s)`,
    '  require @foreign("c", ...) symbols not defined in libzed_rt_pure.a + zed_start.o:',
  ];
  for (const [name, miss] of failures) {
    lines.push(`  - ${name}: ${miss.length} unresolved symbol(s): ${miss.join(", ")}`);
  }
  fail(lines.join("\n"));
}
NODE
}

check_zero_c_shim_obj_symbols() {
  local archive_a="$1"
  local start_o="$2"
  local target_id="x86_64-linux"
  if [ "${3:-}" = "--target" ]; then
    target_id="$4"
    shift 4
  else
    shift 2
  fi
  [ $# -gt 0 ] || return 0
  command -v node >/dev/null 2>&1 || die "node is required for --zero-c-shim pre-link symbol audit"
  node - "$archive_a" "$start_o" "$target_id" "$@" <<'NODE'
const { spawnSync } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");

const [archiveA, startO, targetId, ...userObjs] = process.argv.slice(2);
const fail = (msg) => {
  console.error(msg);
  process.exit(1);
};

function which(...names) {
  const dirs = (process.env.PATH || "").split(path.delimiter).filter(Boolean);
  for (const name of names) {
    for (const dir of dirs) {
      for (const ext of process.platform === "win32" ? ["", ".exe"] : [""]) {
        const cand = path.join(dir, name + ext);
        try {
          fs.accessSync(cand, fs.constants.X_OK);
          if (fs.statSync(cand).isFile()) return cand;
        } catch (_) {}
      }
    }
  }
  return names[names.length - 1];
}

const nmBin = which("llvm-nm", "nm");
const DEF_TYPES = new Set(["T", "D", "R", "B", "W", "S"]);

const MACOS_ALLOWED = [
  "__exit", "_mmap", "_munmap", "_mprotect", "_write", "_read", "_pread", "_open", "_openat",
  "_close", "_ioctl", "_clock_gettime", "_pthread_jit_write_protect_np", "___error",
  "_fstat", "_stat", "_lstat", "_fstatat",
  "_stat$INODE64", "_lstat$INODE64", "_fstat$INODE64", "_fstatat$INODE64",
  "_mkdir", "_unlink", "_rmdir", "_rename", "_getcwd", "_fork", "_execve", "_waitpid",
  "_pipe", "_dup2", "_fcntl", "_access", "_getenv", "_poll", "_mincore", "__NSGetExecutablePath",
  "_getpid", "_nanosleep", "_sched_yield", "_mach_absolute_time", "_fsync", "_readlink",
  "_chmod", "_opendir", "_readdir", "_closedir", "_dlopen", "_dlsym", "_dlclose", "_dlerror",
];
const WIN_ALLOWED = [
  "ExitProcess", "VirtualAlloc", "VirtualFree", "VirtualProtect", "VirtualQuery", "WriteFile", "ReadFile",
  "GetStdHandle", "CreateFileA", "CloseHandle", "GetCurrentProcessId", "GetLastError",
  "Sleep", "SwitchToThread", "QueryPerformanceCounter", "QueryPerformanceFrequency",
  "GetCommandLineA", "GetCommandLineW", "GetEnvironmentVariableA", "GetModuleFileNameA",
  "GetFileAttributesA", "GetFileAttributesExA", "GetFileSizeEx", "SetFilePointerEx",
  "LoadLibraryA", "GetProcAddress", "FreeLibrary", "GetConsoleMode", "SetConsoleMode",
  "GetConsoleScreenBufferInfo", "FlushFileBuffers", "GetCurrentDirectoryA",
  "CreateDirectoryA", "DeleteFileA", "RemoveDirectoryA", "MoveFileExA",
  "CreateProcessA", "WaitForSingleObject", "GetExitCodeProcess",
  "FindFirstFileA", "FindNextFileA", "FindClose",
  "WSAStartup", "WSACleanup", "socket", "closesocket", "connect", "bind", "listen",
  "accept", "send", "recv", "BCryptGenRandom",
];

function nmDefined(p) {
  const r = spawnSync(nmBin, ["-g", "--defined-only", p], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  if (r.status !== 0) fail(`nm failed on ${p}: ${(r.stderr || "").trim()}`);
  const out = new Set();
  for (const line of (r.stdout || "").split(/\r?\n/)) {
    const parts = line.trim().split(/\s+/);
    if (parts.length >= 3 && DEF_TYPES.has(parts[1])) out.add(parts[2]);
  }
  return out;
}

function nmUndefs(p) {
  const r = spawnSync(nmBin, ["-u", p], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  if (r.status !== 0) fail(`nm -u failed on ${p}: ${(r.stderr || "").trim()}`);
  const out = new Set();
  for (const line of (r.stdout || "").split(/\r?\n/)) {
    const parts = line.trim().split(/\s+/).filter(Boolean);
    if (parts.length === 2 && parts[0] === "U") out.add(parts[1]);
    else if (parts.length === 1 && parts[0] !== "U" && !parts[0].endsWith(":")) out.add(parts[0]);
  }
  return out;
}

const provided = new Set([...nmDefined(archiveA), ...nmDefined(startO)]);
if (targetId.endsWith("-macos")) for (const s of MACOS_ALLOWED) provided.add(s);
else if (targetId.endsWith("-windows")) for (const s of WIN_ALLOWED) provided.add(s);

const needed = new Set();
for (const uo of userObjs) {
  for (const s of nmDefined(uo)) provided.add(s);
  for (const s of nmUndefs(uo)) needed.add(s);
}

const missing = [...needed].filter((s) => !provided.has(s)).sort();
if (missing.length > 0) {
  fail(
    `P80 pre-link --zero-c-shim symbol audit FAILED (${userObjs.map((u) => path.basename(u)).join(", ")}): ` +
      `${missing.length} undefined symbol(s) missing from ${path.basename(archiveA)} + ${path.basename(startO)}: ` +
      `${missing.join(", ")}`,
  );
}
NODE
}

resolve_macos_sdk_path() {
  if [ -n "${SDKROOT:-}" ] && [ -d "$SDKROOT" ]; then
    printf '%s\n' "$SDKROOT"
    return 0
  fi
  if command -v xcrun >/dev/null 2>&1; then
    local p
    p="$(xcrun --show-sdk-path 2>/dev/null || true)"
    if [ -n "$p" ] && [ -d "$p" ]; then
      printf '%s\n' "$p"
      return 0
    fi
  fi
  local cand
  for cand in /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk /Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk; do
    if [ -d "$cand" ]; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  return 1
}

format_zero_c_shim_link_cmd() {
  local ld_bin="$1"
  local target_id="$2"
  local start_obj="$3"
  local pure_archive="$4"
  local zed_obj="$5"
  local out_exe="$6"
  local strip_flag="${7:-1}"
  local tok

  is_supported_zero_c_shim_target "$target_id" \
    || die "--zero-c-shim unsupported target '${target_id}' (supported: x86_64-linux, aarch64-linux, riscv64-linux, x86_64-macos, aarch64-macos, x86_64-windows, aarch64-windows)"
  ld_bin="$(pick_zero_c_shim_linker "$ld_bin" "$target_id")"
  for tok in "$start_obj" "$pure_archive" "$zed_obj" "$out_exe"; do
    if is_forbidden_zero_c_shim_token "$tok" "$target_id"; then
      die "--zero-c-shim link refused forbidden C-shim/libc/CRT argument: ${tok}"
    fi
  done
  case "$target_id" in
    x86_64-linux)
      printf '%s -static -nostdlib --build-id=none%s -e _start --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap %s %s --start-group %s --end-group -o %s\n' \
        "$ld_bin" "$([ "$strip_flag" = "1" ] && printf ' -s')" "$start_obj" "$zed_obj" "$pure_archive" "$out_exe"
      ;;
    aarch64-linux)
      printf '%s -m aarch64linux -static -nostdlib --build-id=none%s -e _start --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap %s %s --start-group %s --end-group -o %s\n' \
        "$ld_bin" "$([ "$strip_flag" = "1" ] && printf ' -s')" "$start_obj" "$zed_obj" "$pure_archive" "$out_exe"
      ;;
    riscv64-linux)
      printf '%s -m elf64lriscv -static -nostdlib --build-id=none%s -e _start --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap %s %s --start-group %s --end-group -o %s\n' \
        "$ld_bin" "$([ "$strip_flag" = "1" ] && printf ' -s')" "$start_obj" "$zed_obj" "$pure_archive" "$out_exe"
      ;;
    x86_64-macos)
      printf '%s -arch x86_64 -platform_version macos 12.0 12.0 -e _main %s %s %s -lSystem -o %s # +sign-macos-jit(CS_ADHOC+com.apple.security.cs.allow-jit)\n' \
        "$ld_bin" "$start_obj" "$zed_obj" "$pure_archive" "$out_exe"
      ;;
    aarch64-macos)
      printf '%s -arch arm64 -platform_version macos 12.0 12.0 -e _main %s %s %s -lSystem -o %s # +sign-macos-jit(CS_ADHOC+com.apple.security.cs.allow-jit)\n' \
        "$ld_bin" "$start_obj" "$zed_obj" "$pure_archive" "$out_exe"
      ;;
    x86_64-windows)
      printf '%s /machine:x64 /subsystem:console /nodefaultlib /entry:mainCRTStartup %s %s %s kernel32.lib ws2_32.lib bcrypt.lib /out:%s\n' \
        "$ld_bin" "$start_obj" "$zed_obj" "$pure_archive" "$out_exe"
      ;;
    aarch64-windows)
      printf '%s /machine:arm64 /subsystem:console /nodefaultlib /entry:mainCRTStartup %s %s %s kernel32.lib ws2_32.lib bcrypt.lib /out:%s\n' \
        "$ld_bin" "$start_obj" "$zed_obj" "$pure_archive" "$out_exe"
      ;;
  esac
}

# Ensures a host pure-Zed runtime archive + startup object exist before invoking
# `scripts/lib_zed_repo_gate.sh run emit-cross-rt`, breaking the clean-runner
# chicken-and-egg where bare `dist/bootstrap/zedc` has no sibling `../lib/zed/rt/`
# nor `~/.local/lib/zed/rt/` yet. Sets `_ENSURED_HOST_RT_ARCHIVE`, `_ENSURED_HOST_RT_START`,
# and `_ENSURED_HOST_RT_COMPILER`.
ensure_host_pure_rt_for_emit_cross_rt() {
  local compiler_bin="${1:-}"
  local target_id="${2:-}"
  local fallback_ar="${3:-}"
  local fallback_start="${4:-}"
  local cand_ar="" cand_st="" sib_rt="" host_tgt="" host_rt_cache="" eff_comp=""

  _ENSURED_HOST_RT_ARCHIVE=""
  _ENSURED_HOST_RT_START=""
  _ENSURED_HOST_RT_COMPILER=""

  eff_comp="$compiler_bin"
  if [ -z "$eff_comp" ]; then
    eff_comp="${ZED_COMPILER:-${ZEDC:-${ZEDC_BIN:-$(command -v zedc 2>/dev/null || command -v zedc-cross 2>/dev/null || true)}}}"
  fi
  _ENSURED_HOST_RT_COMPILER="$eff_comp"

  cand_ar="${ZED_PURE_RT_ARCHIVE:-${ZED_RT_PURE_ARCHIVE:-}}"
  cand_st="${ZED_START_OBJ:-${ZED_PURE_RT_START:-}}"
  if [ -n "$cand_ar" ] && [ -s "$cand_ar" ]; then
    if [ -z "$cand_st" ] || [ ! -s "$cand_st" ]; then
      cand_st="$(dirname "$cand_ar")/zed_start.o"
    fi
    if [ -s "$cand_st" ]; then
      _ENSURED_HOST_RT_ARCHIVE="$cand_ar"
      _ENSURED_HOST_RT_START="$cand_st"
      return 0
    fi
  fi

  if [ -n "$eff_comp" ] && [ -e "$eff_comp" ]; then
    sib_rt="$(cd "$(dirname "$eff_comp")/.." 2>/dev/null && pwd)/lib/zed/rt"
    if [ -s "${sib_rt}/libzed_rt_pure.a" ] && [ -s "${sib_rt}/zed_start.o" ]; then
      _ENSURED_HOST_RT_ARCHIVE="${sib_rt}/libzed_rt_pure.a"
      _ENSURED_HOST_RT_START="${sib_rt}/zed_start.o"
      return 0
    fi
    if [ -s "${sib_rt}/libzed_rt_pure_full.a" ] && [ -s "${sib_rt}/zed_start.o" ]; then
      _ENSURED_HOST_RT_ARCHIVE="${sib_rt}/libzed_rt_pure_full.a"
      _ENSURED_HOST_RT_START="${sib_rt}/zed_start.o"
      return 0
    fi
  fi

  if [ -n "${HOME:-}" ] && [ -s "${HOME}/.local/lib/zed/rt/libzed_rt_pure.a" ] && [ -s "${HOME}/.local/lib/zed/rt/zed_start.o" ]; then
    _ENSURED_HOST_RT_ARCHIVE="${HOME}/.local/lib/zed/rt/libzed_rt_pure.a"
    _ENSURED_HOST_RT_START="${HOME}/.local/lib/zed/rt/zed_start.o"
    return 0
  fi

  host_tgt="$(detect_host_target_id)"
  host_rt_cache="${ZED_HOST_RT_CACHE_DIR:-$REPO_ROOT/dist/pure_zed_build/host_rt_cache}"
  if [ -s "${host_rt_cache}/lib/zed/rt/libzed_rt_pure.a" ] && [ -s "${host_rt_cache}/lib/zed/rt/zed_start.o" ]; then
    _ENSURED_HOST_RT_ARCHIVE="${host_rt_cache}/lib/zed/rt/libzed_rt_pure.a"
    _ENSURED_HOST_RT_START="${host_rt_cache}/lib/zed/rt/zed_start.o"
    return 0
  fi

  if [ "$target_id" = "$host_tgt" ] && [ -n "$fallback_ar" ] && [ -s "$fallback_ar" ] && [ -n "$fallback_start" ] && [ -s "$fallback_start" ]; then
    _ENSURED_HOST_RT_ARCHIVE="$fallback_ar"
    _ENSURED_HOST_RT_START="$fallback_start"
    return 0
  fi

  if [ "${_ZED_BUILDING_HOST_RT_CACHE:-0}" = "1" ] || [ "$target_id" = "$host_tgt" ]; then
    return 0
  fi
  if [ -z "$eff_comp" ] || [ ! -x "$eff_comp" ]; then
    eff_comp="$(pick_pure_rt_compiler "")"
    _ENSURED_HOST_RT_COMPILER="$eff_comp"
  fi
  echo "==> Clean runner detected (no host pure-Zed RT found); bootstrapping host ${host_tgt} pure-Zed RT into ${host_rt_cache}..." >&2
  mkdir -p "$host_rt_cache"
  (
    export _ZED_BUILDING_HOST_RT_CACHE=1
    stage_pure_rt_bundle "$host_rt_cache" "$eff_comp" "" "" "" 0 "$host_tgt" 0 0 "" 0
  ) >&2
  if [ -s "${host_rt_cache}/lib/zed/rt/libzed_rt_pure.a" ] && [ -s "${host_rt_cache}/lib/zed/rt/zed_start.o" ]; then
    _ENSURED_HOST_RT_ARCHIVE="${host_rt_cache}/lib/zed/rt/libzed_rt_pure.a"
    _ENSURED_HOST_RT_START="${host_rt_cache}/lib/zed/rt/zed_start.o"
  fi
  return 0
}

link_stage_binary_zero_c_shim() {
  local ld_bin="$1"
  local target_id="$2"
  local start_obj="$3"
  local pure_archive="$4"
  local zed_obj="$5"
  local out_exe="$6"
  local strip_flag="${7:-1}"
  local tok

  is_supported_zero_c_shim_target "$target_id" \
    || die "--zero-c-shim unsupported target '${target_id}' (supported: x86_64-linux, aarch64-linux, riscv64-linux, x86_64-macos, aarch64-macos, x86_64-windows, aarch64-windows)"
  ld_bin="$(pick_zero_c_shim_linker "$ld_bin" "$target_id")"
  for tok in "$start_obj" "$pure_archive" "$zed_obj" "$out_exe"; do
    if is_forbidden_zero_c_shim_token "$tok" "$target_id"; then
      die "--zero-c-shim link refused forbidden C-shim/libc argument: ${tok}"
    fi
  done
  [ -s "$start_obj" ] || die "missing pure-Zed startup object for --zero-c-shim link: ${start_obj}"
  [ -s "$pure_archive" ] || die "missing pure-Zed runtime archive for --zero-c-shim link: ${pure_archive}"
  [ -s "$zed_obj" ] || die "missing compiled Zed object for --zero-c-shim link: ${zed_obj}"
  check_zero_c_shim_obj_symbols "$pure_archive" "$start_obj" --target "$target_id" "$zed_obj"

  case "$target_id" in
    x86_64-linux)
      local -a ld_args=(-static -nostdlib --build-id=none)
      if [ "$strip_flag" = "1" ]; then
        ld_args+=(-s)
      fi
      ld_args+=(-e _start --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap "$start_obj" "$zed_obj" --start-group "$pure_archive" --end-group -o "$out_exe")
      "$ld_bin" "${ld_args[@]}"
      chmod 0755 "$out_exe"
      verify_zero_c_shim_release_elf "$out_exe" "x86_64-linux"
      ;;
    aarch64-linux|riscv64-linux)
      local emul="aarch64linux"
      if [ "$target_id" = "riscv64-linux" ]; then emul="elf64lriscv"; fi
      local -a ld_args=(-m "$emul" -static -nostdlib --build-id=none)
      if [ "$strip_flag" = "1" ]; then
        ld_args+=(-s)
      fi
      ld_args+=(-e _start --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap "$start_obj" "$zed_obj" --start-group "$pure_archive" --end-group -o "$out_exe")
      "$ld_bin" "${ld_args[@]}"
      chmod 0755 "$out_exe"
      verify_zero_c_shim_release_elf "$out_exe" "$target_id"
      ;;
    x86_64-macos|aarch64-macos)
      local mac_arch="x86_64"
      if [ "$target_id" = "aarch64-macos" ]; then mac_arch="arm64"; fi
      local -a ld_args=(-arch "$mac_arch" -platform_version macos 13.0 13.0 -e _main)
      if [ "$target_id" = "aarch64-macos" ]; then
        case "$(basename "$ld_bin")" in
          ld64.lld|ld64.lld-*)
            ld_args+=(--slop_scale=2048)
            ;;
        esac
      fi
      ld_args+=("$start_obj" "$zed_obj" "$pure_archive")
      local mac_stub_dir="" sdk_path=""
      if sdk_path="$(resolve_macos_sdk_path 2>/dev/null)"; then
        ld_args+=(-syslibroot "$sdk_path" -lSystem)
      elif [ -f /usr/lib/libSystem.B.dylib ]; then
        ld_args+=(/usr/lib/libSystem.B.dylib)
      else
        mac_stub_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_macos_tbd.XXXXXX")"
        local mac_gate_comp="${ZED_COMPILER:-${bootstrap_bin:-}}"
        ensure_host_pure_rt_for_emit_cross_rt "$mac_gate_comp" "$target_id" "$pure_archive" "$start_obj"
        local -a mac_gate_env=()
        [ -n "${_ENSURED_HOST_RT_COMPILER:-}" ] && mac_gate_env+=(ZED_COMPILER="$_ENSURED_HOST_RT_COMPILER")
        if [ -n "${_ENSURED_HOST_RT_ARCHIVE:-}" ] && [ -n "${_ENSURED_HOST_RT_START:-}" ]; then
          mac_gate_env+=(
            ZED_PURE_RT_ARCHIVE="$_ENSURED_HOST_RT_ARCHIVE"
            ZED_RT_PURE_ARCHIVE="$_ENSURED_HOST_RT_ARCHIVE"
            ZED_START_OBJ="$_ENSURED_HOST_RT_START"
            ZED_PURE_RT_START="$_ENSURED_HOST_RT_START"
          )
        fi
        env ${mac_gate_env[@]+"${mac_gate_env[@]}"} bash "$REPO_ROOT/scripts/lib_zed_repo_gate.sh" run emit-cross-rt -- --target "$target_id" --out-dir "$mac_stub_dir" --emit-sys-stubs >/dev/null
        ld_args+=("${mac_stub_dir}/libSystem.B.tbd")
      fi
      ld_args+=(-o "$out_exe")
      "$ld_bin" "${ld_args[@]}"
      [ -z "$mac_stub_dir" ] || rm -rf -- "$mac_stub_dir"
      chmod 0755 "$out_exe"
      sign_macos_macho_adhoc_entitlements "$out_exe"
      verify_zero_c_shim_release_macho "$out_exe" "$target_id"
      ;;
    x86_64-windows|aarch64-windows)
      local win_mach="x64"
      if [ "$target_id" = "aarch64-windows" ]; then win_mach="arm64"; fi
      local win_stub_dir=""
      local k32_lib="kernel32.lib" ws2_lib="ws2_32.lib" bcr_lib="bcrypt.lib"
      local have_sdk_libs=0
      if [ -n "${LIB:-}" ]; then
        local _old_ifs="$IFS" _d
        IFS=';:'
        for _d in $LIB; do
          if [ -f "${_d}/kernel32.lib" ] || [ -f "${_d}/Kernel32.Lib" ]; then
            have_sdk_libs=1
            break
          fi
        done
        IFS="$_old_ifs"
      fi
      if [ "$have_sdk_libs" -eq 0 ]; then
        win_stub_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_win_implibs.XXXXXX")"
        local win_gate_comp="${ZED_COMPILER:-${bootstrap_bin:-}}"
        ensure_host_pure_rt_for_emit_cross_rt "$win_gate_comp" "$target_id" "$pure_archive" "$start_obj"
        local -a win_gate_env=()
        [ -n "${_ENSURED_HOST_RT_COMPILER:-}" ] && win_gate_env+=(ZED_COMPILER="$_ENSURED_HOST_RT_COMPILER")
        if [ -n "${_ENSURED_HOST_RT_ARCHIVE:-}" ] && [ -n "${_ENSURED_HOST_RT_START:-}" ]; then
          win_gate_env+=(
            ZED_PURE_RT_ARCHIVE="$_ENSURED_HOST_RT_ARCHIVE"
            ZED_RT_PURE_ARCHIVE="$_ENSURED_HOST_RT_ARCHIVE"
            ZED_START_OBJ="$_ENSURED_HOST_RT_START"
            ZED_PURE_RT_START="$_ENSURED_HOST_RT_START"
          )
        fi
        env ${win_gate_env[@]+"${win_gate_env[@]}"} bash "$REPO_ROOT/scripts/lib_zed_repo_gate.sh" run emit-cross-rt -- --target "$target_id" --out-dir "$win_stub_dir" --emit-sys-stubs >/dev/null
        local _stem
        for _stem in kernel32 ws2_32 bcrypt; do
          "$ld_bin" "/def:${win_stub_dir}/${_stem}.def" "/machine:${win_mach}" "/out:${win_stub_dir}/${_stem}.lib" >/dev/null
        done
        k32_lib="${win_stub_dir}/kernel32.lib"
        ws2_lib="${win_stub_dir}/ws2_32.lib"
        bcr_lib="${win_stub_dir}/bcrypt.lib"
      fi
      "$ld_bin" "/machine:${win_mach}" /subsystem:console /nodefaultlib /entry:mainCRTStartup \
        /stack:16777216 "$start_obj" "$zed_obj" "$pure_archive" "$k32_lib" "$ws2_lib" "$bcr_lib" "/out:${out_exe}"
      [ -z "$win_stub_dir" ] || rm -rf -- "$win_stub_dir"
      verify_zero_c_shim_release_pe "$out_exe" "$target_id"
      ;;
  esac
}

# Emits pure-Zed relocatable object z20d_rt_ctx.o defining __rt_zabi_ctx_v1_ptr() -> &g_zed_rt_ctx_v1
# (immutable 160-byte ZedRtContextV1 struct with relocated pointers to all 14 real host s1_* callbacks)
# for ELF64 (x86_64/aarch64/riscv64), Mach-O 64 (x86_64/aarch64), and COFF64 (x86_64/aarch64).
emit_zabi_rt_ctx_v1_obj() {
  local target_id="$1"
  local out_path="$2"
  command -v node >/dev/null 2>&1 || die "node required to emit z20d_rt_ctx.o"
  node - "$target_id" "$out_path" <<'NODE'
const fs = require("node:fs");

const [targetId, outPath] = process.argv.slice(2);
const CB_NAMES = [
  "s1_box_alloc",
  "s1_box_alloc_big",
  "s1_heap_alloc",
  "s1_rc_inc",
  "s1_rc_dup",
  "s1_rc_drop",
  "s1_str_from_bytes",
  "s1_str_from_raw",
  "s1_bytes_from_raw",
  "s1_str_concat",
  "s1_arr_new",
  "s1_arr_push_rc",
  "s1_arr_len",
  "s1_live_objects",
];

function alignUp(v, a) {
  const r = v % a;
  return r === 0 ? v : v + (a - r);
}

function wordsToBuf(ws) {
  const b = Buffer.alloc(ws.length * 4);
  for (let i = 0; i < ws.length; i += 1) b.writeUInt32LE(ws[i] >>> 0, i * 4);
  return b;
}

// 160-byte ZedRtContextV1 image (header populated; 14 callback slots at +48..+152 filled by linker relocs).
const ctxData = Buffer.alloc(160);
ctxData.writeBigUInt64LE(0x5a41424931000001n, 0);  // ZED_RT_CTX_V1_MAGIC
ctxData.writeBigUInt64LE(1n, 8);                    // version = 1
ctxData.writeBigUInt64LE(160n, 16);                 // struct_size = 160
ctxData.writeBigUInt64LE(1n, 24);                   // rc_layout_version = 1
ctxData.writeBigUInt64LE(16n, 32);                  // rc_hdr_bytes = 16
ctxData.writeBigUInt64LE(0n, 40);                   // flags = 0

if (targetId.endsWith("-linux")) {
  const arch = targetId.startsWith("aarch64") ? "arm64" : targetId.startsWith("riscv64") ? "riscv64" : "x86_64";
  const eMachine = arch === "x86_64" ? 62 : arch === "arm64" ? 183 : 243;
  const eFlags = arch === "riscv64" ? 4 : 0;
  const text = arch === "x86_64"
    ? Buffer.from([0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3])
    : arch === "arm64"
      ? wordsToBuf([0x90000000, 0x91000000, 0xd65f03c0])
      : wordsToBuf([0x00000517, 0x00050513, 0x00008067]);

  function packSym(noff, info, other, shndx, val, sz) {
    const b = Buffer.alloc(24);
    b.writeUInt32LE(noff, 0);
    b.writeUInt8(info, 4);
    b.writeUInt8(other, 5);
    b.writeUInt16LE(shndx, 6);
    b.writeBigUInt64LE(BigInt(val), 8);
    b.writeBigUInt64LE(BigInt(sz), 16);
    return b;
  }
  function packRela(offset, symIdx, rType, addend) {
    const b = Buffer.alloc(24);
    b.writeBigUInt64LE(BigInt(offset), 0);
    b.writeBigUInt64LE((BigInt(symIdx) << 32n) | BigInt(rType >>> 0), 8);
    b.writeBigInt64LE(BigInt(addend), 16);
    return b;
  }

  const strParts = [Buffer.from([0])];
  let strLen = 1;
  function addStr(s) {
    const off = strLen;
    const nb = Buffer.concat([Buffer.from(s, "ascii"), Buffer.from([0])]);
    strParts.push(nb);
    strLen += nb.length;
    return off;
  }

  // Local syms: [0]=NULL, [1]=SECTION .data.rel.ro (sec 2), optional [2]=.Lctx (riscv64)
  const localSyms = [
    packSym(0, 0, 0, 0, 0, 0),
    packSym(0, 3, 0, 2, 0, 0),
  ];
  if (arch === "riscv64") {
    localSyms.push(packSym(addStr(".Lctx"), 0, 0, 1, 0, 0));
  }
  const firstGlobal = localSyms.length;
  const gSyms = [
    packSym(addStr("__rt_zabi_ctx_v1_ptr"), 18, 0, 1, 0, text.length),
  ];
  const cbSymStart = firstGlobal + gSyms.length;
  for (const cb of CB_NAMES) {
    gSyms.push(packSym(addStr(cb), 16, 0, 0, 0, 0)); // STB_GLOBAL, STT_NOTYPE, SHN_UNDEF
  }
  const symtab = Buffer.concat([...localSyms, ...gSyms]);
  const strtab = Buffer.concat(strParts);

  const relaText = arch === "x86_64"
    ? packRela(3, 1, 2, -4)
    : arch === "arm64"
      ? Buffer.concat([packRela(0, 1, 275, 0), packRela(4, 1, 277, 0)])
      : Buffer.concat([packRela(0, 1, 23, 0), packRela(4, 2, 24, 0)]);
  const abs64Type = arch === "x86_64" ? 1 : arch === "arm64" ? 257 : 2;
  const relaData = Buffer.concat(
    CB_NAMES.map((_, i) => packRela(48 + i * 8, cbSymStart + i, abs64Type, 0)),
  );

  const shnames = ["", ".text", ".data.rel.ro", ".rela.text", ".rela.data.rel.ro", ".symtab", ".strtab", ".shstrtab", ".note.GNU-stack"];
  const shstrParts = [];
  const shOffs = [];
  let shstrLen = 0;
  for (const nm of shnames) {
    shOffs.push(shstrLen);
    const nb = Buffer.concat([Buffer.from(nm, "ascii"), Buffer.from([0])]);
    shstrParts.push(nb);
    shstrLen += nb.length;
  }
  const shstrtab = Buffer.concat(shstrParts);

  const parts = [Buffer.alloc(64)];
  let cur = 64;
  function app(b) { parts.push(b); cur += b.length; }
  function pad(a) { const r = cur % a; if (r !== 0) app(Buffer.alloc(a - r)); }
  pad(16); const textOff = cur; app(text);
  pad(16); const dataOff = cur; app(ctxData);
  pad(8);  const rtOff = cur; app(relaText);
  pad(8);  const rdOff = cur; app(relaData);
  pad(8);  const symOff = cur; app(symtab);
  const strOff = cur; app(strtab);
  const shstrOff = cur; app(shstrtab);
  pad(8);  const shOff = cur;

  const eh = parts[0];
  Buffer.from([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]).copy(eh, 0);
  eh.writeUInt16LE(1, 16);
  eh.writeUInt16LE(eMachine, 18);
  eh.writeUInt32LE(1, 20);
  eh.writeBigUInt64LE(BigInt(shOff), 40);
  eh.writeUInt32LE(eFlags, 48);
  eh.writeUInt16LE(64, 52);
  eh.writeUInt16LE(64, 58);
  eh.writeUInt16LE(9, 60);
  eh.writeUInt16LE(7, 62);

  function shdr(noff, typ, flg, off, sz, lnk, inf, alg, esz) {
    const b = Buffer.alloc(64);
    b.writeUInt32LE(noff, 0);
    b.writeUInt32LE(typ, 4);
    b.writeBigUInt64LE(BigInt(flg), 8);
    b.writeBigUInt64LE(BigInt(off), 24);
    b.writeBigUInt64LE(BigInt(sz), 32);
    b.writeUInt32LE(lnk, 40);
    b.writeUInt32LE(inf, 44);
    b.writeBigUInt64LE(BigInt(alg), 48);
    b.writeBigUInt64LE(BigInt(esz), 56);
    return b;
  }
  const shdrs = Buffer.concat([
    shdr(shOffs[0], 0, 0, 0, 0, 0, 0, 0, 0),
    shdr(shOffs[1], 1, 6, textOff, text.length, 0, 0, 16, 0),
    shdr(shOffs[2], 1, 3, dataOff, ctxData.length, 0, 0, 16, 0),
    shdr(shOffs[3], 4, 64, rtOff, relaText.length, 5, 1, 8, 24),
    shdr(shOffs[4], 4, 64, rdOff, relaData.length, 5, 2, 8, 24),
    shdr(shOffs[5], 2, 0, symOff, symtab.length, 6, firstGlobal, 8, 24),
    shdr(shOffs[6], 3, 0, strOff, strtab.length, 0, 0, 1, 0),
    shdr(shOffs[7], 3, 0, shstrOff, shstrtab.length, 0, 0, 1, 0),
    shdr(shOffs[8], 1, 0, shOff, 0, 0, 0, 1, 0),
  ]);
  fs.writeFileSync(outPath, Buffer.concat([...parts, shdrs]));
  process.exit(0);
}

if (targetId.endsWith("-macos")) {
  const isArm = targetId.startsWith("aarch64");
  const cputype = isArm ? 0x0100000c : 0x01000007;
  const cpusubtype = isArm ? 0 : 3;
  const text = isArm
    ? wordsToBuf([0x90000000, 0x91000000, 0xd65f03c0])
    : Buffer.from([0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3]);

  const nsects = 2; // (__TEXT,__text), (__DATA_CONST,__const)
  const segCmdSize = 72 + nsects * 80;
  const sizeofcmds = segCmdSize + 24 + 24;
  const textOff = alignUp(32 + sizeofcmds, 16);
  const dataOff = alignUp(textOff + text.length, 16);
  const fileEnd = dataOff + ctxData.length;
  const filesize = fileEnd - textOff;
  const dataVm = dataOff - textOff;

  // Syms: [0]=___rt_zabi_ctx_v1_ptr (0x0f, sec=1, 0), [1]=_g_zed_rt_ctx_v1 (0x1f PEXT, sec=2, dataVm), [2..15]=_s1_* (0x01 UNDEF)
  const syms = [
    ["___rt_zabi_ctx_v1_ptr", 0x0f, 1, 0],
    ["_g_zed_rt_ctx_v1",      0x1f, 2, dataVm],
    ...CB_NAMES.map((cb) => ["_" + cb, 0x01, 0, 0]),
  ];

  function packRel(off, symIdx, pcrel, rlen, rtype) {
    const b = Buffer.alloc(8);
    b.writeInt32LE(off, 0);
    const info = (symIdx & 0xffffff) | ((pcrel ? 1 : 0) << 24) | ((rlen & 3) << 25) | (1 << 27) | ((rtype & 0xf) << 28);
    b.writeUInt32LE(info >>> 0, 4);
    return b;
  }
  const textRel = isArm
    ? Buffer.concat([packRel(0, 1, 1, 2, 3), packRel(4, 1, 0, 2, 4)])
    : packRel(3, 1, 1, 2, 1);
  const nTextRel = isArm ? 2 : 1;
  const dataRel = Buffer.concat(
    CB_NAMES.map((_, i) => packRel(48 + i * 8, 2 + i, 0, 3, 0)), // UNSIGNED 8-byte ptr reloc
  );

  const textRelOff = alignUp(fileEnd, 8);
  const dataRelOff = alignUp(textRelOff + textRel.length, 8);
  const symOff = alignUp(dataRelOff + dataRel.length, 8);

  const strParts = [Buffer.from([0])];
  let strLen = 1;
  const nlParts = [];
  for (const [nm, nt, ns, nv] of syms) {
    const noff = strLen;
    const nb = Buffer.concat([Buffer.from(nm, "ascii"), Buffer.from([0])]);
    strParts.push(nb);
    strLen += nb.length;
    const nl = Buffer.alloc(16);
    nl.writeUInt32LE(noff, 0);
    nl.writeUInt8(nt, 4);
    nl.writeUInt8(ns, 5);
    nl.writeBigUInt64LE(BigInt(nv), 8);
    nlParts.push(nl);
  }
  const nlBs = Buffer.concat(nlParts);
  const strBs = Buffer.concat(strParts);
  const strOff = symOff + nlBs.length;

  function f16(s) { const b = Buffer.alloc(16); Buffer.from(s, "ascii").copy(b, 0, 0, Math.min(16, s.length)); return b; }
  function sect64(sn, sg, addr, sz, off, al, roff, nrel, flg) {
    const b = Buffer.alloc(80);
    f16(sn).copy(b, 0); f16(sg).copy(b, 16);
    b.writeBigUInt64LE(BigInt(addr), 32); b.writeBigUInt64LE(BigInt(sz), 40);
    b.writeUInt32LE(off, 48); b.writeUInt32LE(al, 52);
    b.writeUInt32LE(roff, 56); b.writeUInt32LE(nrel, 60); b.writeUInt32LE(flg >>> 0, 64);
    return b;
  }

  const hdr = Buffer.alloc(32);
  hdr.writeUInt32LE(0xfeedfacf, 0); hdr.writeUInt32LE(cputype >>> 0, 4);
  hdr.writeUInt32LE(cpusubtype >>> 0, 8); hdr.writeUInt32LE(1, 12);
  hdr.writeUInt32LE(3, 16); hdr.writeUInt32LE(sizeofcmds, 20);

  const seg = Buffer.alloc(72);
  seg.writeUInt32LE(0x19, 0); seg.writeUInt32LE(segCmdSize, 4);
  seg.writeBigUInt64LE(BigInt(filesize), 32);
  seg.writeBigUInt64LE(BigInt(textOff), 40); seg.writeBigUInt64LE(BigInt(filesize), 48);
  seg.writeUInt32LE(7, 56); seg.writeUInt32LE(7, 60); seg.writeUInt32LE(nsects, 64);

  const sText = sect64("__text", "__TEXT", 0, text.length, textOff, 4, textRelOff, nTextRel, 0x80000400);
  const sData = sect64("__const", "__DATA_CONST", dataVm, ctxData.length, dataOff, 4, dataRelOff, CB_NAMES.length, 0);

  const bv = Buffer.alloc(24);
  bv.writeUInt32LE(0x32, 0); bv.writeUInt32LE(24, 4); bv.writeUInt32LE(1, 8);
  bv.writeUInt32LE(0x000d0000, 12); bv.writeUInt32LE(0x000e0000, 16);

  const st = Buffer.alloc(24);
  st.writeUInt32LE(0x02, 0); st.writeUInt32LE(24, 4);
  st.writeUInt32LE(symOff, 8); st.writeUInt32LE(syms.length, 12);
  st.writeUInt32LE(strOff, 16); st.writeUInt32LE(strBs.length, 20);

  const parts = [hdr, seg, sText, sData, bv, st];
  let cur = 32 + sizeofcmds;
  function padTo(t) { if (t > cur) { parts.push(Buffer.alloc(t - cur)); cur = t; } }
  padTo(textOff); parts.push(text); cur += text.length;
  padTo(dataOff); parts.push(ctxData); cur += ctxData.length;
  padTo(textRelOff); parts.push(textRel); cur += textRel.length;
  padTo(dataRelOff); parts.push(dataRel); cur += dataRel.length;
  padTo(symOff); parts.push(nlBs); cur += nlBs.length;
  parts.push(strBs);
  fs.writeFileSync(outPath, Buffer.concat(parts));
  process.exit(0);
}

if (targetId.endsWith("-windows")) {
  const isArm = targetId.startsWith("aarch64");
  const machine = isArm ? 0xaa64 : 0x8664;
  const text = isArm
    ? wordsToBuf([0x90000000, 0x91000000, 0xd65f03c0])
    : Buffer.from([0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3]);

  const syms = [
    ["__rt_zabi_ctx_v1_ptr", 1, 0, true],
    ["g_zed_rt_ctx_v1",      2, 0, false],
    ...CB_NAMES.map((cb) => [cb, 0, 0, false]),
  ];
  function packRel(off, symIdx, rt) {
    const b = Buffer.alloc(10);
    b.writeUInt32LE(off, 0); b.writeUInt32LE(symIdx, 4); b.writeUInt16LE(rt, 8);
    return b;
  }
  const textRel = isArm
    ? Buffer.concat([packRel(0, 1, 4), packRel(4, 1, 6)])
    : packRel(3, 1, 4);
  const nTextRel = isArm ? 2 : 1;
  const dataRel = Buffer.concat(
    CB_NAMES.map((_, i) => packRel(48 + i * 8, 2 + i, 1)), // IMAGE_REL_{AMD64,ARM64}_ADDR64 = 1
  );

  const nsects = 2; // .text, .rdata
  const textOff = alignUp(20 + nsects * 40, 16);
  const textRelOff = alignUp(textOff + text.length, 4);
  const dataOff = alignUp(textRelOff + textRel.length, 16);
  const dataRelOff = alignUp(dataOff + ctxData.length, 4);
  const symOff = alignUp(dataRelOff + dataRel.length, 4);

  const strParts = [Buffer.alloc(4)];
  let strLen = 4;
  const symParts = [];
  for (const [nm, sec, val, isFn] of syms) {
    const s = Buffer.alloc(18);
    const nb = Buffer.from(nm, "ascii");
    if (nb.length <= 8) {
      nb.copy(s, 0);
    } else {
      s.writeUInt32LE(0, 0); s.writeUInt32LE(strLen, 4);
      const nul = Buffer.concat([nb, Buffer.from([0])]);
      strParts.push(nul); strLen += nul.length;
    }
    s.writeUInt32LE(val, 8); s.writeUInt16LE(sec, 12);
    s.writeUInt16LE(isFn ? 0x20 : 0, 14);
    s.writeUInt8(2, 16);
    symParts.push(s);
  }
  strParts[0].writeUInt32LE(strLen, 0);
  const symBs = Buffer.concat(symParts);
  const strBs = Buffer.concat(strParts);

  const hdr = Buffer.alloc(20);
  hdr.writeUInt16LE(machine, 0); hdr.writeUInt16LE(nsects, 2);
  hdr.writeUInt32LE(symOff, 8); hdr.writeUInt32LE(syms.length, 12);

  function coffSec(nm, sz, off, roff, nrel, chars) {
    const b = Buffer.alloc(40);
    Buffer.from(nm, "ascii").copy(b, 0, 0, Math.min(8, nm.length));
    b.writeUInt32LE(sz, 16); b.writeUInt32LE(off, 20);
    b.writeUInt32LE(roff, 24); b.writeUInt16LE(nrel, 32);
    b.writeUInt32LE(chars >>> 0, 36);
    return b;
  }
  const sText = coffSec(".text", text.length, textOff, textRelOff, nTextRel, 0x60500020);
  const sRdata = coffSec(".rdata", ctxData.length, dataOff, dataRelOff, CB_NAMES.length, 0x40500040);

  const parts = [hdr, sText, sRdata];
  let cur = 20 + nsects * 40;
  function padTo(t) { if (t > cur) { parts.push(Buffer.alloc(t - cur)); cur = t; } }
  padTo(textOff); parts.push(text); cur += text.length;
  padTo(textRelOff); parts.push(textRel); cur += textRel.length;
  padTo(dataOff); parts.push(ctxData); cur += ctxData.length;
  padTo(dataRelOff); parts.push(dataRel); cur += dataRel.length;
  padTo(symOff); parts.push(symBs); cur += symBs.length;
  parts.push(strBs);
  fs.writeFileSync(outPath, Buffer.concat(parts));
  process.exit(0);
}

throw new Error(`emit_zabi_rt_ctx_v1_obj: unsupported target ${targetId}`);
NODE
}

# Emits pure-Zed relocatable object z20d_stack_guard_stub.o providing static .bss 64 KiB alternate
# signal stack (__rt_sig_altstack_ptr), static .text x86-64 rt_sigreturn restorer
# (__rt_sig_restorer_addr), static link-time C-ABI handler pointer (__rt_stack_guard_handler_addr ->
# s1_stack_guard_sigaction on Linux), and per-ISA ucontext_t SP offset (__rt_stack_guard_sp_offset).
# Non-Linux targets (macOS/Windows) return 0 for all four hooks with zero external references.
emit_stack_guard_stub_obj() {
  local target_id="$1"
  local out_path="$2"
  command -v node >/dev/null 2>&1 || die "node required to emit z20d_stack_guard_stub.o"
  node - "$target_id" "$out_path" <<'NODE'
const fs = require("node:fs");

const [targetId, outPath] = process.argv.slice(2);
const ALTSTACK_BYTES = 65536;

function alignUp(v, a) {
  const r = v % a;
  return r === 0 ? v : v + (a - r);
}

function wordsToBuf(ws) {
  const b = Buffer.alloc(ws.length * 4);
  for (let i = 0; i < ws.length; i += 1) b.writeUInt32LE(ws[i] >>> 0, i * 4);
  return b;
}

if (targetId.endsWith("-linux")) {
  const arch = targetId.startsWith("aarch64") ? "arm64" : targetId.startsWith("riscv64") ? "riscv64" : "x86_64";
  const eMachine = arch === "x86_64" ? 62 : arch === "arm64" ? 183 : 243;
  const eFlags = arch === "riscv64" ? 4 : 0;

  let text;
  let fnLayout;
  if (arch === "x86_64") {
    text = Buffer.from([
      0x48, 0x8d, 0x05, 0x00, 0x00, 0x00, 0x00, 0xc3, // +0:  __rt_sig_altstack_ptr (lea .bss(%rip), %rax; ret)
      0x48, 0x8d, 0x05, 0x11, 0x00, 0x00, 0x00, 0xc3, // +8:  __rt_sig_restorer_addr (lea +32(%rip), %rax; ret)
      0x48, 0x8d, 0x05, 0x00, 0x00, 0x00, 0x00, 0xc3, // +16: __rt_stack_guard_handler_addr
      0xb8, 0xa0, 0x00, 0x00, 0x00, 0xc3, 0x90, 0x90, // +24: __rt_stack_guard_sp_offset (160)
      0xb8, 0x0f, 0x00, 0x00, 0x00, 0x0f, 0x05, 0x0f, // +32: __rt_sig_restorer (mov $15,%eax; syscall; ud2)
      0x0b, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90,
    ]);
    fnLayout = [
      ["__rt_sig_altstack_ptr", 0, 8],
      ["__rt_sig_restorer_addr", 8, 8],
      ["__rt_stack_guard_handler_addr", 16, 8],
      ["__rt_stack_guard_sp_offset", 24, 6],
    ];
  } else if (arch === "arm64") {
    text = wordsToBuf([
      0x90000000, 0x91000000, 0xd65f03c0, // +0:  __rt_sig_altstack_ptr
      0xd2800000, 0xd65f03c0,             // +12: __rt_sig_restorer_addr (0)
      0x90000000, 0x91000000, 0xd65f03c0, // +20: __rt_stack_guard_handler_addr
      0xd2803600, 0xd65f03c0,             // +32: __rt_stack_guard_sp_offset (432)
    ]);
    fnLayout = [
      ["__rt_sig_altstack_ptr", 0, 12],
      ["__rt_sig_restorer_addr", 12, 8],
      ["__rt_stack_guard_handler_addr", 20, 12],
      ["__rt_stack_guard_sp_offset", 32, 8],
    ];
  } else {
    text = wordsToBuf([
      0x00000517, 0x00050513, 0x00008067, // +0:  __rt_sig_altstack_ptr
      0x00000513, 0x00008067,             // +12: __rt_sig_restorer_addr (0)
      0x00000517, 0x00050513, 0x00008067, // +20: __rt_stack_guard_handler_addr
      0x0c000513, 0x00008067,             // +32: __rt_stack_guard_sp_offset (192)
    ]);
    fnLayout = [
      ["__rt_sig_altstack_ptr", 0, 12],
      ["__rt_sig_restorer_addr", 12, 8],
      ["__rt_stack_guard_handler_addr", 20, 12],
      ["__rt_stack_guard_sp_offset", 32, 8],
    ];
  }

  function packSym(noff, info, other, shndx, val, sz) {
    const b = Buffer.alloc(24);
    b.writeUInt32LE(noff, 0);
    b.writeUInt8(info, 4);
    b.writeUInt8(other, 5);
    b.writeUInt16LE(shndx, 6);
    b.writeBigUInt64LE(BigInt(val), 8);
    b.writeBigUInt64LE(BigInt(sz), 16);
    return b;
  }
  function packRela(offset, symIdx, rType, addend) {
    const b = Buffer.alloc(24);
    b.writeBigUInt64LE(BigInt(offset), 0);
    b.writeBigUInt64LE((BigInt(symIdx) << 32n) | BigInt(rType >>> 0), 8);
    b.writeBigInt64LE(BigInt(addend), 16);
    return b;
  }

  const strParts = [Buffer.from([0])];
  let strLen = 1;
  function addStr(s) {
    const off = strLen;
    const nb = Buffer.concat([Buffer.from(s, "ascii"), Buffer.from([0])]);
    strParts.push(nb);
    strLen += nb.length;
    return off;
  }

  const localSyms = [
    packSym(0, 0, 0, 0, 0, 0),
    packSym(0, 3, 0, 2, 0, 0), // [1] SECTION .bss (sec 2)
  ];
  if (arch === "riscv64") {
    localSyms.push(packSym(addStr(".Lalt"), 0, 0, 1, 0, 0));  // [2]
    localSyms.push(packSym(addStr(".Lhdl"), 0, 0, 1, 20, 0)); // [3]
  }
  const firstGlobal = localSyms.length;
  const gSyms = fnLayout.map(([nm, off, sz]) => packSym(addStr(nm), 18, 0, 1, off, sz));
  const hdlSymIdx = firstGlobal + gSyms.length;
  gSyms.push(packSym(addStr("s1_stack_guard_sigaction"), 16, 0, 0, 0, 0));
  const symtab = Buffer.concat([...localSyms, ...gSyms]);
  const strtab = Buffer.concat(strParts);

  const relaText = arch === "x86_64"
    ? Buffer.concat([
        packRela(3, 1, 2, -4),
        packRela(19, hdlSymIdx, 2, -4),
      ])
    : arch === "arm64"
      ? Buffer.concat([
          packRela(0, 1, 275, 0),
          packRela(4, 1, 277, 0),
          packRela(20, hdlSymIdx, 275, 0),
          packRela(24, hdlSymIdx, 277, 0),
        ])
      : Buffer.concat([
          packRela(0, 1, 23, 0),
          packRela(4, 2, 24, 0),
          packRela(20, hdlSymIdx, 23, 0),
          packRela(24, 3, 24, 0),
        ]);

  const shnames = ["", ".text", ".bss", ".rela.text", ".symtab", ".strtab", ".shstrtab", ".note.GNU-stack"];
  const shstrParts = [];
  const shOffs = [];
  let shstrLen = 0;
  for (const nm of shnames) {
    shOffs.push(shstrLen);
    const nb = Buffer.concat([Buffer.from(nm, "ascii"), Buffer.from([0])]);
    shstrParts.push(nb);
    shstrLen += nb.length;
  }
  const shstrtab = Buffer.concat(shstrParts);

  const parts = [Buffer.alloc(64)];
  let cur = 64;
  function app(b) { parts.push(b); cur += b.length; }
  function pad(a) { const r = cur % a; if (r !== 0) app(Buffer.alloc(a - r)); }
  pad(16); const textOff = cur; app(text);
  pad(8);  const rtOff = cur; app(relaText);
  pad(8);  const symOff = cur; app(symtab);
  const strOff = cur; app(strtab);
  const shstrOff = cur; app(shstrtab);
  pad(8);  const shOff = cur;

  const eh = parts[0];
  Buffer.from([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]).copy(eh, 0);
  eh.writeUInt16LE(1, 16);
  eh.writeUInt16LE(eMachine, 18);
  eh.writeUInt32LE(1, 20);
  eh.writeBigUInt64LE(BigInt(shOff), 40);
  eh.writeUInt32LE(eFlags, 48);
  eh.writeUInt16LE(64, 52);
  eh.writeUInt16LE(64, 58);
  eh.writeUInt16LE(8, 60);
  eh.writeUInt16LE(6, 62);

  function shdr(noff, typ, flg, off, sz, lnk, inf, alg, esz) {
    const b = Buffer.alloc(64);
    b.writeUInt32LE(noff, 0);
    b.writeUInt32LE(typ, 4);
    b.writeBigUInt64LE(BigInt(flg), 8);
    b.writeBigUInt64LE(BigInt(off), 24);
    b.writeBigUInt64LE(BigInt(sz), 32);
    b.writeUInt32LE(lnk, 40);
    b.writeUInt32LE(inf, 44);
    b.writeBigUInt64LE(BigInt(alg), 48);
    b.writeBigUInt64LE(BigInt(esz), 56);
    return b;
  }
  const shdrs = Buffer.concat([
    shdr(shOffs[0], 0, 0, 0, 0, 0, 0, 0, 0),
    shdr(shOffs[1], 1, 6, textOff, text.length, 0, 0, 16, 0),
    shdr(shOffs[2], 8, 3, rtOff, ALTSTACK_BYTES, 0, 0, 16, 0),
    shdr(shOffs[3], 4, 64, rtOff, relaText.length, 4, 1, 8, 24),
    shdr(shOffs[4], 2, 0, symOff, symtab.length, 5, firstGlobal, 8, 24),
    shdr(shOffs[5], 3, 0, strOff, strtab.length, 0, 0, 1, 0),
    shdr(shOffs[6], 3, 0, shstrOff, shstrtab.length, 0, 0, 1, 0),
    shdr(shOffs[7], 1, 0, shOff, 0, 0, 0, 1, 0),
  ]);
  fs.writeFileSync(outPath, Buffer.concat([...parts, shdrs]));
  process.exit(0);
}

const STUB_NAMES = [
  "__rt_sig_altstack_ptr",
  "__rt_sig_restorer_addr",
  "__rt_stack_guard_handler_addr",
  "__rt_stack_guard_sp_offset",
];

if (targetId.endsWith("-macos")) {
  const isArm = targetId.startsWith("aarch64");
  const cputype = isArm ? 0x0100000c : 0x01000007;
  const cpusubtype = isArm ? 0 : 3;
  const stride = isArm ? 8 : 4;
  const text = isArm
    ? wordsToBuf([
        0xd2800000, 0xd65f03c0,
        0xd2800000, 0xd65f03c0,
        0xd2800000, 0xd65f03c0,
        0xd2800000, 0xd65f03c0,
      ])
    : Buffer.from([
        0x31, 0xc0, 0xc3, 0x90,
        0x31, 0xc0, 0xc3, 0x90,
        0x31, 0xc0, 0xc3, 0x90,
        0x31, 0xc0, 0xc3, 0x90,
      ]);

  const segCmdSize = 72 + 80;
  const sizeofcmds = segCmdSize + 24 + 24;
  const textOff = alignUp(32 + sizeofcmds, 16);
  const symOff = alignUp(textOff + text.length, 8);
  const syms = STUB_NAMES.map((nm, i) => ["_" + nm, 0x0f, 1, i * stride]);

  const strParts = [Buffer.from([0])];
  let strLen = 1;
  const nlParts = [];
  for (const [nm, nt, ns, nv] of syms) {
    const noff = strLen;
    const nb = Buffer.concat([Buffer.from(nm, "ascii"), Buffer.from([0])]);
    strParts.push(nb);
    strLen += nb.length;
    const nl = Buffer.alloc(16);
    nl.writeUInt32LE(noff, 0);
    nl.writeUInt8(nt, 4);
    nl.writeUInt8(ns, 5);
    nl.writeBigUInt64LE(BigInt(nv), 8);
    nlParts.push(nl);
  }
  const nlBs = Buffer.concat(nlParts);
  const strBs = Buffer.concat(strParts);
  const strOff = symOff + nlBs.length;

  function f16(s) { const b = Buffer.alloc(16); Buffer.from(s, "ascii").copy(b, 0, 0, Math.min(16, s.length)); return b; }
  const hdr = Buffer.alloc(32);
  hdr.writeUInt32LE(0xfeedfacf, 0); hdr.writeUInt32LE(cputype >>> 0, 4);
  hdr.writeUInt32LE(cpusubtype >>> 0, 8); hdr.writeUInt32LE(1, 12);
  hdr.writeUInt32LE(3, 16); hdr.writeUInt32LE(sizeofcmds, 20);

  const seg = Buffer.alloc(72);
  seg.writeUInt32LE(0x19, 0); seg.writeUInt32LE(segCmdSize, 4);
  seg.writeBigUInt64LE(BigInt(text.length), 32);
  seg.writeUInt32LE(textOff, 40); seg.writeBigUInt64LE(BigInt(text.length), 48);
  seg.writeUInt32LE(7, 56); seg.writeUInt32LE(7, 60); seg.writeUInt32LE(1, 64);

  const sText = Buffer.alloc(80);
  f16("__text").copy(sText, 0); f16("__TEXT").copy(sText, 16);
  sText.writeBigUInt64LE(0n, 32); sText.writeBigUInt64LE(BigInt(text.length), 40);
  sText.writeUInt32LE(textOff, 48); sText.writeUInt32LE(4, 52);
  sText.writeUInt32LE(0x80000400 >>> 0, 64);

  const bv = Buffer.alloc(24);
  bv.writeUInt32LE(0x32, 0); bv.writeUInt32LE(24, 4); bv.writeUInt32LE(1, 8);
  bv.writeUInt32LE(0x000d0000, 12); bv.writeUInt32LE(0x000e0000, 16);

  const st = Buffer.alloc(24);
  st.writeUInt32LE(0x02, 0); st.writeUInt32LE(24, 4);
  st.writeUInt32LE(symOff, 8); st.writeUInt32LE(syms.length, 12);
  st.writeUInt32LE(strOff, 16); st.writeUInt32LE(strBs.length, 20);

  const parts = [hdr, seg, sText, bv, st];
  let cur = 32 + sizeofcmds;
  function padTo(t) { if (t > cur) { parts.push(Buffer.alloc(t - cur)); cur = t; } }
  padTo(textOff); parts.push(text); cur += text.length;
  padTo(symOff); parts.push(nlBs); cur += nlBs.length;
  parts.push(strBs);
  fs.writeFileSync(outPath, Buffer.concat(parts));
  process.exit(0);
}

if (targetId.endsWith("-windows")) {
  const isArm = targetId.startsWith("aarch64");
  const machine = isArm ? 0xaa64 : 0x8664;
  const stride = isArm ? 8 : 4;
  const text = isArm
    ? wordsToBuf([
        0xd2800000, 0xd65f03c0,
        0xd2800000, 0xd65f03c0,
        0xd2800000, 0xd65f03c0,
        0xd2800000, 0xd65f03c0,
      ])
    : Buffer.from([
        0x31, 0xc0, 0xc3, 0x90,
        0x31, 0xc0, 0xc3, 0x90,
        0x31, 0xc0, 0xc3, 0x90,
        0x31, 0xc0, 0xc3, 0x90,
      ]);

  const textOff = alignUp(20 + 40, 16);
  const symOff = alignUp(textOff + text.length, 4);
  const strParts = [Buffer.alloc(4)];
  let strLen = 4;
  const symParts = [];
  for (let i = 0; i < STUB_NAMES.length; i += 1) {
    const nm = STUB_NAMES[i];
    const s = Buffer.alloc(18);
    s.writeUInt32LE(0, 0); s.writeUInt32LE(strLen, 4);
    const nul = Buffer.concat([Buffer.from(nm, "ascii"), Buffer.from([0])]);
    strParts.push(nul); strLen += nul.length;
    s.writeUInt32LE(i * stride, 8); s.writeUInt16LE(1, 12);
    s.writeUInt16LE(0x20, 14); s.writeUInt8(2, 16);
    symParts.push(s);
  }
  strParts[0].writeUInt32LE(strLen, 0);
  const symBs = Buffer.concat(symParts);
  const strBs = Buffer.concat(strParts);

  const hdr = Buffer.alloc(20);
  hdr.writeUInt16LE(machine, 0); hdr.writeUInt16LE(1, 2);
  hdr.writeUInt32LE(symOff, 8); hdr.writeUInt32LE(STUB_NAMES.length, 12);

  const sText = Buffer.alloc(40);
  Buffer.from(".text", "ascii").copy(sText, 0);
  sText.writeUInt32LE(text.length, 16); sText.writeUInt32LE(textOff, 20);
  sText.writeUInt32LE(0x60500020, 36);

  const parts = [hdr, sText];
  let cur = 60;
  function padTo(t) { if (t > cur) { parts.push(Buffer.alloc(t - cur)); cur = t; } }
  padTo(textOff); parts.push(text); cur += text.length;
  padTo(symOff); parts.push(symBs); cur += symBs.length;
  parts.push(strBs);
  fs.writeFileSync(outPath, Buffer.concat(parts));
  process.exit(0);
}

throw new Error(`emit_stack_guard_stub_obj: unsupported target ${targetId}`);
NODE
}

# Emits canonical 19-symbol Stage Z20a BigInt trampoline object (`z20a_bi_trampolines.o`) with inline
# i64 fast paths + "ZEDBI" guard + overflow guard + tail-branch to `rtu_bi_*` for all 6 cross targets
# (aarch64-linux, riscv64-linux, x86_64-macos, aarch64-macos, x86_64-windows, aarch64-windows), plus
# the macOS/Windows Tier-0 prims extension (`z20a_prims_ext.o`: __rt_empty_{arr,str}_ptr,
# s1_f64_{to,from}_bits, __rt_i64_to_f64, __rt_syscall6).
emit_cross_z20a_tramp_and_prims_ext_objs() {
  local target_id="$1"
  local tramp_out="$2"
  local prims_ext_out="${3:-}"
  local skip_syscall6="${4:-0}"
  command -v node >/dev/null 2>&1 || die "node required to emit cross-target Z20a trampolines"
  node - "$target_id" "$tramp_out" "$prims_ext_out" "$skip_syscall6" <<'NODE'
const fs = require("node:fs");

const [targetId, trampOut, primsExtOut, skipSyscall6Str] = process.argv.slice(2);
const skipSyscall6 = skipSyscall6Str === "1";
const alignUp = (v, a) => (v + a - 1) & ~(a - 1);
const wordsToBuf = (ws) => {
  const b = Buffer.alloc(ws.length * 4);
  for (let i = 0; i < ws.length; i++) b.writeUInt32LE(ws[i] >>> 0, i * 4);
  return b;
};

function writeElf64TextObj(outPath, eMachine, eFlags, text, defs, relas, extraLocals = []) {
  const strParts = [Buffer.from([0])];
  let strLen = 1;
  function addStr(s) {
    const off = strLen;
    const nb = Buffer.concat([Buffer.from(s, "ascii"), Buffer.from([0])]);
    strParts.push(nb);
    strLen += nb.length;
    return off;
  }
  function packSym(noff, info, shndx, val, sz) {
    const b = Buffer.alloc(24);
    b.writeUInt32LE(noff, 0);
    b.writeUInt8(info, 4);
    b.writeUInt16LE(shndx, 6);
    b.writeBigUInt64LE(BigInt(val), 8);
    b.writeBigUInt64LE(BigInt(sz), 16);
    return b;
  }
  function packRela(offset, symIdx, rType, addend) {
    const b = Buffer.alloc(24);
    b.writeBigUInt64LE(BigInt(offset), 0);
    b.writeBigUInt64LE((BigInt(symIdx) << 32n) | BigInt(rType >>> 0), 8);
    b.writeBigInt64LE(BigInt(addend), 16);
    return b;
  }

  const symIdxMap = new Map();
  const localSyms = [packSym(0, 0, 0, 0, 0)];
  for (const [nm, off] of extraLocals) {
    symIdxMap.set(nm, localSyms.length);
    localSyms.push(packSym(addStr(nm), 0, 1, off, 0));
  }
  const firstGlobal = localSyms.length;
  const gSyms = [];
  for (const [nm, off, sz] of defs) {
    symIdxMap.set(nm, firstGlobal + gSyms.length);
    gSyms.push(packSym(addStr(nm), 18, 1, off, sz)); // STB_GLOBAL | STT_FUNC
  }
  for (const [, nm] of relas) {
    if (!symIdxMap.has(nm)) {
      symIdxMap.set(nm, firstGlobal + gSyms.length);
      gSyms.push(packSym(addStr(nm), 16, 0, 0, 0)); // STB_GLOBAL | STT_NOTYPE, SHN_UNDEF
    }
  }
  const symtab = Buffer.concat([...localSyms, ...gSyms]);
  const strtab = Buffer.concat(strParts);
  const relaText = Buffer.concat(
    relas.map(([off, nm, rType, addend]) => packRela(off, symIdxMap.get(nm), rType, addend)),
  );

  const shnames = ["", ".text", ".rela.text", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab"];
  const shstrParts = [];
  const shOffs = [];
  let shstrLen = 0;
  for (const nm of shnames) {
    shOffs.push(shstrLen);
    const nb = Buffer.concat([Buffer.from(nm, "ascii"), Buffer.from([0])]);
    shstrParts.push(nb);
    shstrLen += nb.length;
  }
  const shstrtab = Buffer.concat(shstrParts);

  const parts = [Buffer.alloc(64)];
  let cur = 64;
  const app = (b) => { parts.push(b); cur += b.length; };
  const pad = (a) => { const r = cur % a; if (r !== 0) app(Buffer.alloc(a - r)); };
  pad(16); const textOff = cur; app(text);
  pad(8);  const rtOff = cur; app(relaText);
  pad(8);  const symOff = cur; app(symtab);
  const strOff = cur; app(strtab);
  const shstrOff = cur; app(shstrtab);
  pad(8);  const shOff = cur;

  const eh = parts[0];
  Buffer.from([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]).copy(eh, 0);
  eh.writeUInt16LE(1, 16);
  eh.writeUInt16LE(eMachine, 18);
  eh.writeUInt32LE(1, 20);
  eh.writeBigUInt64LE(BigInt(shOff), 40);
  eh.writeUInt32LE(eFlags >>> 0, 48);
  eh.writeUInt16LE(64, 52);
  eh.writeUInt16LE(64, 58);
  eh.writeUInt16LE(7, 60);
  eh.writeUInt16LE(6, 62);

  function shdr(noff, typ, flg, off, sz, lnk, inf, alg, esz) {
    const b = Buffer.alloc(64);
    b.writeUInt32LE(noff, 0);
    b.writeUInt32LE(typ, 4);
    b.writeBigUInt64LE(BigInt(flg), 8);
    b.writeBigUInt64LE(BigInt(off), 24);
    b.writeBigUInt64LE(BigInt(sz), 32);
    b.writeUInt32LE(lnk, 40);
    b.writeUInt32LE(inf, 44);
    b.writeBigUInt64LE(BigInt(alg), 48);
    b.writeBigUInt64LE(BigInt(esz), 56);
    return b;
  }
  const shdrs = Buffer.concat([
    shdr(shOffs[0], 0, 0, 0, 0, 0, 0, 0, 0),
    shdr(shOffs[1], 1, 6, textOff, text.length, 0, 0, 16, 0),
    shdr(shOffs[2], 4, 64, rtOff, relaText.length, 4, 1, 8, 24),
    shdr(shOffs[3], 1, 0, symOff, 0, 0, 0, 1, 0),
    shdr(shOffs[4], 2, 0, symOff, symtab.length, 5, firstGlobal, 8, 24),
    shdr(shOffs[5], 3, 0, strOff, strtab.length, 0, 0, 1, 0),
    shdr(shOffs[6], 3, 0, shstrOff, shstrtab.length, 0, 0, 1, 0),
  ]);
  fs.writeFileSync(outPath, Buffer.concat([...parts, shdrs]));
}

function writeMacho64TextObj(outPath, cputype, cpusubtype, text, defs, relocs) {
  const syms = [];
  const symIdxMap = new Map();
  for (const [nm, off] of defs) {
    symIdxMap.set(nm, syms.length);
    syms.push([nm, 0x0f, 1, off]);
  }
  for (const [, nm] of relocs) {
    if (!symIdxMap.has(nm)) {
      symIdxMap.set(nm, syms.length);
      syms.push([nm, 0x01, 0, 0]);
    }
  }
  const relBs = Buffer.concat(
    relocs.map(([off, nm, rType, pcrel]) => {
      const b = Buffer.alloc(8);
      b.writeInt32LE(off, 0);
      const sidx = symIdxMap.get(nm);
      const info = (sidx & 0xffffff) | ((pcrel ? 1 : 0) << 24) | (2 << 25) | (1 << 27) | ((rType & 0xf) << 28);
      b.writeUInt32LE(info >>> 0, 4);
      return b;
    }),
  );
  const strParts = [Buffer.from([0])];
  let strLen = 1;
  const nlParts = [];
  for (const [nm, nt, ns, nv] of syms) {
    const noff = strLen;
    const nb = Buffer.concat([Buffer.from(nm, "ascii"), Buffer.from([0])]);
    strParts.push(nb);
    strLen += nb.length;
    const nl = Buffer.alloc(16);
    nl.writeUInt32LE(noff, 0);
    nl.writeUInt8(nt, 4);
    nl.writeUInt8(ns, 5);
    nl.writeBigUInt64LE(BigInt(nv), 8);
    nlParts.push(nl);
  }
  const nlBs = Buffer.concat(nlParts);
  const strBs = Buffer.concat(strParts);

  const segCmdSize = 72 + 80;
  const sizeofcmds = segCmdSize + 24 + 24;
  const textOff = alignUp(32 + sizeofcmds, 16);
  const relOff = alignUp(textOff + text.length, 8);
  const symOff = alignUp(relOff + relBs.length, 8);
  const strOff = symOff + nlBs.length;

  const f16 = (s) => { const b = Buffer.alloc(16); Buffer.from(s, "ascii").copy(b, 0, 0, Math.min(16, s.length)); return b; };
  const hdr = Buffer.alloc(32);
  hdr.writeUInt32LE(0xfeedfacf, 0); hdr.writeUInt32LE(cputype >>> 0, 4);
  hdr.writeUInt32LE(cpusubtype >>> 0, 8); hdr.writeUInt32LE(1, 12);
  hdr.writeUInt32LE(3, 16); hdr.writeUInt32LE(sizeofcmds, 20);

  const seg = Buffer.alloc(72);
  seg.writeUInt32LE(0x19, 0); seg.writeUInt32LE(segCmdSize, 4);
  seg.writeBigUInt64LE(BigInt(text.length), 32);
  seg.writeBigUInt64LE(BigInt(textOff), 40); seg.writeBigUInt64LE(BigInt(text.length), 48);
  seg.writeUInt32LE(7, 56); seg.writeUInt32LE(7, 60); seg.writeUInt32LE(1, 64);

  const sText = Buffer.alloc(80);
  f16("__text").copy(sText, 0); f16("__TEXT").copy(sText, 16);
  sText.writeBigUInt64LE(BigInt(text.length), 40);
  sText.writeUInt32LE(textOff, 48); sText.writeUInt32LE(4, 52);
  sText.writeUInt32LE(relOff, 56); sText.writeUInt32LE(relocs.length, 60);
  sText.writeUInt32LE(0x80000400 >>> 0, 64);

  const bv = Buffer.alloc(24);
  bv.writeUInt32LE(0x32, 0); bv.writeUInt32LE(24, 4); bv.writeUInt32LE(1, 8);
  bv.writeUInt32LE(0x000d0000, 12); bv.writeUInt32LE(0x000e0000, 16);

  const st = Buffer.alloc(24);
  st.writeUInt32LE(0x02, 0); st.writeUInt32LE(24, 4);
  st.writeUInt32LE(symOff, 8); st.writeUInt32LE(syms.length, 12);
  st.writeUInt32LE(strOff, 16); st.writeUInt32LE(strBs.length, 20);

  const parts = [hdr, seg, sText, bv, st];
  let cur = 32 + sizeofcmds;
  const padTo = (t) => { if (t > cur) { parts.push(Buffer.alloc(t - cur)); cur = t; } };
  padTo(textOff); parts.push(text); cur += text.length;
  padTo(relOff); parts.push(relBs); cur += relBs.length;
  padTo(symOff); parts.push(nlBs); cur += nlBs.length;
  parts.push(strBs);
  fs.writeFileSync(outPath, Buffer.concat(parts));
}

function writeCoff64TextObj(outPath, machine, text, defs, relocs) {
  const syms = [];
  const symIdxMap = new Map();
  for (const [nm, off] of defs) {
    symIdxMap.set(nm, syms.length);
    syms.push([nm, 1, off, true]);
  }
  for (const [, nm] of relocs) {
    if (!symIdxMap.has(nm)) {
      symIdxMap.set(nm, syms.length);
      syms.push([nm, 0, 0, false]);
    }
  }
  const relBs = Buffer.concat(
    relocs.map(([off, nm, rType]) => {
      const b = Buffer.alloc(10);
      b.writeUInt32LE(off, 0);
      b.writeUInt32LE(symIdxMap.get(nm), 4);
      b.writeUInt16LE(rType, 8);
      return b;
    }),
  );
  const strParts = [Buffer.alloc(4)];
  let strLen = 4;
  const symParts = [];
  for (const [nm, sec, val, isFn] of syms) {
    const s = Buffer.alloc(18);
    const nb = Buffer.from(nm, "ascii");
    if (nb.length <= 8) {
      nb.copy(s, 0);
    } else {
      s.writeUInt32LE(0, 0); s.writeUInt32LE(strLen, 4);
      const nul = Buffer.concat([nb, Buffer.from([0])]);
      strParts.push(nul); strLen += nul.length;
    }
    s.writeUInt32LE(val, 8);
    s.writeUInt16LE(sec, 12);
    s.writeUInt16LE(isFn ? 0x20 : 0, 14);
    s.writeUInt8(2, 16);
    symParts.push(s);
  }
  strParts[0].writeUInt32LE(strLen, 0);
  const symBs = Buffer.concat(symParts);
  const strBs = Buffer.concat(strParts);

  const textOff = alignUp(20 + 40, 16);
  const relOff = alignUp(textOff + text.length, 4);
  const symOff = alignUp(relOff + relBs.length, 4);

  const hdr = Buffer.alloc(20);
  hdr.writeUInt16LE(machine, 0); hdr.writeUInt16LE(1, 2);
  hdr.writeUInt32LE(symOff, 8); hdr.writeUInt32LE(syms.length, 12);

  const sText = Buffer.alloc(40);
  Buffer.from(".text", "ascii").copy(sText, 0);
  sText.writeUInt32LE(text.length, 16);
  sText.writeUInt32LE(textOff, 20);
  sText.writeUInt32LE(relOff, 24);
  sText.writeUInt16LE(relocs.length, 32);
  sText.writeUInt32LE(0x60500020 >>> 0, 36);

  const parts = [hdr, sText];
  let cur = 60;
  const padTo = (t) => { if (t > cur) { parts.push(Buffer.alloc(t - cur)); cur = t; } };
  padTo(textOff); parts.push(text); cur += text.length;
  padTo(relOff); parts.push(relBs); cur += relBs.length;
  padTo(symOff); parts.push(symBs); cur += symBs.length;
  parts.push(strBs);
  fs.writeFileSync(outPath, Buffer.concat(parts));
}

// --- AArch64 assembler with label patching ---
function makeA64Asm(pfx, brRelType, pgRelType, loRelType) {
  const ws = [];
  const defs = [];
  const relocs = [];
  const labels = new Map();
  const fixups = [];
  const emit = (...xs) => { for (const w of xs) ws.push(w >>> 0); };
  const label = (nm) => { labels.set(nm, ws.length); };
  const fnStart = (nm) => { const start = ws.length * 4; return { nm: pfx + nm, start }; };
  const fnEnd = (f) => { defs.push([f.nm, f.start, ws.length * 4 - f.start]); };
  const tailCall = (targetNm) => {
    const off = ws.length * 4;
    emit(0x14000000);
    relocs.push([off, pfx + targetNm, brRelType, true]);
  };
  const bcond = (cond, lbl) => { fixups.push([ws.length, "bcond", cond, lbl]); emit(0x54000000 | (cond & 15)); };
  const cbz = (rt, lbl) => { fixups.push([ws.length, "cb", rt, lbl]); emit(0xB4000000 | rt); };
  const cbnz = (rt, lbl) => { fixups.push([ws.length, "cb", rt, lbl]); emit(0xB5000000 | rt); };
  const tbnz63 = (rt, lbl) => { fixups.push([ws.length, "tb", rt, lbl]); emit(0xB7F80000 | rt); };
  const br = (lbl) => { fixups.push([ws.length, "b", 0, lbl]); emit(0x14000000); };
  const adrpAdd = (rd, symNm) => {
    const off = ws.length * 4;
    emit(0x90000000 | rd, 0x91000000 | (rd << 5) | rd);
    relocs.push([off, pfx + symNm, pgRelType, true]);
    relocs.push([off + 4, pfx + symNm, loRelType, false]);
  };
  const finish = () => {
    for (const [wi, kind, _arg, lbl] of fixups) {
      if (!labels.has(lbl)) throw new Error(`A64 unresolved label: ${lbl}`);
      const d = labels.get(lbl) - wi;
      if (kind === "bcond" || kind === "cb") ws[wi] = (ws[wi] | ((d & 0x7ffff) << 5)) >>> 0;
      else if (kind === "tb") ws[wi] = (ws[wi] | ((d & 0x3fff) << 5)) >>> 0;
      else if (kind === "b") ws[wi] = (ws[wi] | (d & 0x3ffffff)) >>> 0;
    }
    return { text: wordsToBuf(ws), defs, relocs };
  };
  const movz = (rd, imm16, hw = 0) => (0xD2800000 | (hw << 21) | ((imm16 & 0xffff) << 5) | rd) >>> 0;
  const movk = (rd, imm16, hw = 0) => (0xF2800000 | (hw << 21) | ((imm16 & 0xffff) << 5) | rd) >>> 0;
  const movn = (rd, imm16, hw = 0) => (0x92800000 | (hw << 21) | ((imm16 & 0xffff) << 5) | rd) >>> 0;
  const movr = (rd, rm) => (0xAA0003E0 | (rm << 16) | rd) >>> 0;
  const addi = (rd, rn, imm12) => (0x91000000 | ((imm12 & 0xfff) << 10) | (rn << 5) | rd) >>> 0;
  const cmpi = (rn, imm12) => (0xF100001F | ((imm12 & 0xfff) << 10) | (rn << 5)) >>> 0;
  const cmni = (rn, imm12) => (0xB100001F | ((imm12 & 0xfff) << 10) | (rn << 5)) >>> 0;
  const cmpr = (rn, rm) => (0xEB00001F | (rm << 16) | (rn << 5)) >>> 0;
  const cmpAsr63 = (rn, rm) => (0xEB80FC1F | (rm << 16) | (rn << 5)) >>> 0;
  const lsr24 = (rd, rn) => (0xD358FC00 | (rn << 5) | rd) >>> 0;
  const asr63 = (rd, rn) => (0x937FFC00 | (rn << 5) | rd) >>> 0;
  const adds = (rd, rn, rm) => (0xAB000000 | (rm << 16) | (rn << 5) | rd) >>> 0;
  const subs = (rd, rn, rm) => (0xEB000000 | (rm << 16) | (rn << 5) | rd) >>> 0;
  const negs = (rd, rm) => (0xEB0003E0 | (rm << 16) | rd) >>> 0;
  const mul = (rd, rn, rm) => (0x9B007C00 | (rm << 16) | (rn << 5) | rd) >>> 0;
  const smulh = (rd, rn, rm) => (0x9B407C00 | (rm << 16) | (rn << 5) | rd) >>> 0;
  const sdiv = (rd, rn, rm) => (0x9AC00C00 | (rm << 16) | (rn << 5) | rd) >>> 0;
  const msub = (rd, rn, rm, ra) => (0x9B008000 | (rm << 16) | (ra << 10) | (rn << 5) | rd) >>> 0;
  const andr = (rd, rn, rm) => (0x8A000000 | (rm << 16) | (rn << 5) | rd) >>> 0;
  const orrr = (rd, rn, rm) => (0xAA000000 | (rm << 16) | (rn << 5) | rd) >>> 0;
  const eorr = (rd, rn, rm) => (0xCA000000 | (rm << 16) | (rn << 5) | rd) >>> 0;
  const lslv = (rd, rn, rm) => (0x9AC02000 | (rm << 16) | (rn << 5) | rd) >>> 0;
  const asrv = (rd, rn, rm) => (0x9AC02800 | (rm << 16) | (rn << 5) | rd) >>> 0;
  const cset = (rd, cond) => (0x9A9F07E0 | (((cond ^ 1) & 15) << 12) | rd) >>> 0;
  const RET = 0xD65F03C0;
  const loadTagX11 = () => emit(movz(11, 0x4249, 0), movk(11, 0x4544, 1), movk(11, 0x005A, 2));
  const checkTag = (reg, lbl) => { emit(lsr24(10, reg), cmpr(10, 11)); bcond(0, lbl); };
  return {
    emit, label, fnStart, fnEnd, tailCall, bcond, cbz, cbnz, tbnz63, br, adrpAdd, finish,
    movz, movk, movn, movr, addi, cmpi, cmni, cmpr, cmpAsr63, lsr24, asr63, adds, subs, negs,
    mul, smulh, sdiv, msub, andr, orrr, eorr, lslv, asrv, cset, RET, loadTagX11, checkTag,
  };
}

function buildArm64BiTramps(pfx, brRelType) {
  const a = makeA64Asm(pfx, brRelType, 0, 0);
  const direct = [
    ["s1_int_from_lit_str", "rtu_bi_from_lit_str"],
    ["s1_int_to_dec", "rtu_bi_to_dec"],
    ["s1_int_pow", "rtu_bi_pow"],
    ["s1_int_return_main", "rtu_bi_return_main"],
    ["s1_bi_box_if_reserved", "rtu_bi_box_if_reserved"],
  ];
  for (const [fn, dst] of direct) { const f = a.fnStart(fn); a.tailCall(dst); a.fnEnd(f); }
  { // s1_int_dup
    const f = a.fnStart("s1_int_dup");
    a.loadTagX11(); a.checkTag(0, "dup_s"); a.emit(a.RET);
    a.label("dup_s"); a.tailCall("rtu_bi_dup"); a.fnEnd(f);
  }
  { // s1_int_drop
    const f = a.fnStart("s1_int_drop");
    a.loadTagX11(); a.checkTag(0, "drop_s"); a.emit(a.movz(0, 0), a.RET);
    a.label("drop_s"); a.tailCall("rtu_bi_drop"); a.fnEnd(f);
  }
  for (const [fn, dst, kind] of [
    ["s1_int_add_slow", "rtu_bi_add", "add"],
    ["s1_int_sub_slow", "rtu_bi_sub", "sub"],
    ["s1_int_mul_slow", "rtu_bi_mul", "mul"],
  ]) {
    const f = a.fnStart(fn); const sl = `${kind}_s`;
    a.loadTagX11(); a.checkTag(0, sl); a.checkTag(1, sl);
    if (kind === "add") { a.emit(a.adds(9, 0, 1)); a.bcond(6, sl); }
    else if (kind === "sub") { a.emit(a.subs(9, 0, 1)); a.bcond(6, sl); }
    else { a.emit(a.mul(9, 0, 1), a.smulh(10, 0, 1), a.cmpAsr63(10, 9)); a.bcond(1, sl); }
    a.checkTag(9, sl); a.emit(a.movr(0, 9), a.RET);
    a.label(sl); a.tailCall(dst); a.fnEnd(f);
  }
  { // s1_int_neg_slow
    const f = a.fnStart("s1_int_neg_slow");
    a.loadTagX11(); a.checkTag(0, "neg_s");
    a.emit(a.negs(9, 0)); a.bcond(6, "neg_s");
    a.checkTag(9, "neg_s"); a.emit(a.movr(0, 9), a.RET);
    a.label("neg_s"); a.tailCall("rtu_bi_neg"); a.fnEnd(f);
  }
  { // s1_int_div_slow
    const f = a.fnStart("s1_int_div_slow");
    a.loadTagX11(); a.checkTag(0, "div_s"); a.checkTag(1, "div_s");
    a.cbnz(1, "div_nz"); a.emit(a.movz(0, 0), a.RET);
    a.label("div_nz"); a.emit(a.cmni(1, 1)); a.bcond(1, "div_go");
    a.emit(a.movz(10, 0x8000, 3), a.cmpr(0, 10)); a.bcond(0, "div_s");
    a.label("div_go"); a.emit(a.sdiv(9, 0, 1)); a.checkTag(9, "div_s");
    a.emit(a.movr(0, 9), a.RET);
    a.label("div_s"); a.tailCall("rtu_bi_div"); a.fnEnd(f);
  }
  { // s1_int_mod_slow
    const f = a.fnStart("s1_int_mod_slow");
    a.loadTagX11(); a.checkTag(0, "mod_s"); a.checkTag(1, "mod_s");
    a.cbnz(1, "mod_nz"); a.emit(a.movz(0, 0), a.RET);
    a.label("mod_nz"); a.emit(a.cmni(1, 1)); a.bcond(1, "mod_go");
    a.emit(a.movz(10, 0x8000, 3), a.cmpr(0, 10)); a.bcond(1, "mod_go");
    a.emit(a.movz(0, 0), a.RET);
    a.label("mod_go"); a.emit(a.sdiv(9, 0, 1), a.msub(9, 9, 1, 0)); a.checkTag(9, "mod_s");
    a.emit(a.movr(0, 9), a.RET);
    a.label("mod_s"); a.tailCall("rtu_bi_mod"); a.fnEnd(f);
  }
  { // s1_int_cmp_slow
    const f = a.fnStart("s1_int_cmp_slow");
    a.loadTagX11(); a.checkTag(0, "cmp_s"); a.checkTag(1, "cmp_s");
    const cases = [[4, 0, "c_eq"], [5, 1, "c_ne"], [12, 11, "c_lt"], [13, 10, "c_ge"], [14, 13, "c_le"], [15, 12, "c_gt"]];
    for (let i = 0; i < cases.length; i++) {
      const [cc, cond, nm] = cases[i];
      const nxt = i + 1 < cases.length ? cases[i + 1][2] : "c_def";
      a.label(nm); a.emit(a.cmpi(2, cc)); a.bcond(1, nxt);
      a.emit(a.cmpr(0, 1), a.cset(0, cond), a.RET);
    }
    a.label("c_def"); a.emit(a.movz(0, 0), a.RET);
    a.label("cmp_s"); a.tailCall("rtu_bi_cmp"); a.fnEnd(f);
  }
  for (const [fn, dst, op] of [
    ["s1_int_bitand", "rtu_bi_and", "and"],
    ["s1_int_bitor", "rtu_bi_or", "or"],
    ["s1_int_bitxor", "rtu_bi_xor", "xor"],
  ]) {
    const f = a.fnStart(fn); const sl = `${op}_s`;
    a.loadTagX11(); a.checkTag(0, sl); a.checkTag(1, sl);
    a.emit(op === "and" ? a.andr(9, 0, 1) : op === "or" ? a.orrr(9, 0, 1) : a.eorr(9, 0, 1));
    a.checkTag(9, sl); a.emit(a.movr(0, 9), a.RET);
    a.label(sl); a.tailCall(dst); a.fnEnd(f);
  }
  { // s1_int_shl
    const f = a.fnStart("s1_int_shl");
    a.loadTagX11(); a.checkTag(0, "shl_s"); a.checkTag(1, "shl_s");
    a.cbz(0, "shl_ret0"); a.cbz(1, "shl_ret0");
    a.emit(a.cmpi(1, 63)); a.bcond(2, "shl_s"); // b.hs
    a.emit(a.lslv(9, 0, 1), a.asrv(10, 9, 1), a.cmpr(10, 0)); a.bcond(1, "shl_s");
    a.checkTag(9, "shl_s"); a.emit(a.movr(0, 9), a.RET);
    a.label("shl_ret0"); a.emit(a.RET);
    a.label("shl_s"); a.tailCall("rtu_bi_shl"); a.fnEnd(f);
  }
  { // s1_int_shr
    const f = a.fnStart("s1_int_shr");
    a.loadTagX11(); a.checkTag(0, "shr_s"); a.checkTag(1, "shr_s");
    a.tbnz63(1, "shr_s");
    a.emit(a.cmpi(1, 63)); a.bcond(3, "shr_go"); // b.lo
    a.emit(a.asr63(0, 0), a.RET);
    a.label("shr_go"); a.emit(a.asrv(9, 0, 1)); a.checkTag(9, "shr_s");
    a.emit(a.movr(0, 9), a.RET);
    a.label("shr_s"); a.tailCall("rtu_bi_shr"); a.fnEnd(f);
  }
  return a.finish();
}

function buildArm64PrimsExt(isMacos, pfx, brRelType, pgRelType, loRelType, skipSyscall6 = false) {
  const a = makeA64Asm(pfx, brRelType, pgRelType, loRelType);
  {
    const f = a.fnStart("__rt_empty_arr_ptr");
    a.adrpAdd(0, "g_z13_empty_arr"); a.emit(a.addi(0, 0, 16), a.RET); a.fnEnd(f);
  }
  {
    const f = a.fnStart("__rt_empty_str_ptr");
    a.adrpAdd(0, "g_z13_empty_str"); a.emit(a.addi(0, 0, 16), a.RET); a.fnEnd(f);
  }
  { const f = a.fnStart("s1_f64_to_bits"); a.emit(0x9E660000, a.RET); a.fnEnd(f); }
  { const f = a.fnStart("s1_f64_from_bits"); a.emit(0x9E670000, a.RET); a.fnEnd(f); }
  { const f = a.fnStart("__rt_i64_to_f64"); a.emit(0x9E620000, a.RET); a.fnEnd(f); }
  if (!skipSyscall6) {
    const f = a.fnStart("__rt_syscall6");
    a.emit(a.movr(9, 0), a.movr(0, 1), a.movr(1, 2), a.movr(2, 3), a.movr(3, 4), a.movr(4, 5), a.movr(5, 6));
    a.emit(a.cmpi(9, 9)); a.bcond(1, "s_munmap");
    if (isMacos) {
      a.emit(a.cmpi(3, 34)); a.bcond(1, "s_mmap_go");
      a.emit(a.movz(3, 0x1002, 0));
      a.label("s_mmap_go");
    }
    a.tailCall("__rt_sys_mmap");
    a.label("s_munmap"); a.emit(a.cmpi(9, 11)); a.bcond(1, "s_mprot"); a.tailCall("__rt_sys_munmap");
    a.label("s_mprot"); a.emit(a.cmpi(9, 10)); a.bcond(1, "s_write"); a.tailCall("__rt_sys_mprotect");
    a.label("s_write"); a.emit(a.cmpi(9, 1)); a.bcond(1, isMacos ? "s_read" : "s_exit"); a.tailCall("__rt_sys_write");
    if (isMacos) {
      a.label("s_read"); a.emit(a.cmpi(9, 0)); a.bcond(1, "s_close"); a.tailCall("__rt_sys_read");
      a.label("s_close"); a.emit(a.cmpi(9, 3)); a.bcond(1, "s_exit"); a.tailCall("__rt_sys_close");
    }
    a.label("s_exit"); a.emit(a.cmpi(9, 231)); a.bcond(1, "s_yield"); a.tailCall("__rt_sys_exit_group");
    a.label("s_yield"); a.emit(a.cmpi(9, 24)); a.bcond(1, "s_enosys"); a.tailCall("__rt_sched_yield");
    a.label("s_enosys"); a.emit(a.movn(0, 37, 0), a.RET); // -38 = -ENOSYS
    a.fnEnd(f);
  }
  {
    const f = a.fnStart(isMacos ? "__chkstk_darwin" : "__chkstk");
    a.emit(0xA9BF2FEA, 0x910043EA); // stp x10, x11, [sp, #-16]!; add x10, sp, #16 (caller sp)
    a.emit(isMacos ? a.movr(11, 9) : 0xD37CEDEB); // x11 = x9 (darwin bytes) | x15 << 4 (win64 16B units)
    a.label("chk_loop");
    a.emit(0xF140057F); a.bcond(3, "chk_done"); // cmp x11, #4096; b.lo chk_done
    a.emit(0xD140054A, 0xF940015F, 0xD140056B); // sub x10, x10, #4096; ldr xzr, [x10]; sub x11, x11, #4096
    a.br("chk_loop");
    a.label("chk_done");
    a.emit(0xCB0B014A, 0xF940015F, 0xA8C12FEA, a.RET); // sub x10, x10, x11; ldr xzr, [x10]; ldp x10, x11, [sp], #16; ret
    a.fnEnd(f);
  }
  return a.finish();
}

// --- RISC-V 64 assembler with label patching ---
function buildRv64BiTramps() {
  const ws = [];
  const defs = [];
  const relas = [];
  const locals = [];
  const labels = new Map();
  const fixups = [];
  let tailSeq = 0;
  const emit = (...xs) => { for (const w of xs) ws.push(w >>> 0); };
  const label = (nm) => { labels.set(nm, ws.length * 4); };
  const rtype = (op, rd, f3, r1, r2, f7) => (((f7 & 0x7f) << 25) | (r2 << 20) | (r1 << 15) | (f3 << 12) | (rd << 7) | op) >>> 0;
  const itype = (op, rd, f3, r1, imm) => (((imm & 0xfff) << 20) | (r1 << 15) | (f3 << 12) | (rd << 7) | op) >>> 0;
  const addi = (rd, r1, imm) => itype(0x13, rd, 0, r1, imm);
  const slti = (rd, r1, imm) => itype(0x13, rd, 2, r1, imm);
  const sltiu = (rd, r1, imm) => itype(0x13, rd, 3, r1, imm);
  const xori = (rd, r1, imm) => itype(0x13, rd, 4, r1, imm);
  const slli = (rd, r1, sh) => itype(0x13, rd, 1, r1, sh & 63);
  const srli = (rd, r1, sh) => itype(0x13, rd, 5, r1, sh & 63);
  const srai = (rd, r1, sh) => itype(0x13, rd, 5, r1, 0x400 | (sh & 63));
  const add = (rd, r1, r2) => rtype(0x33, rd, 0, r1, r2, 0x00);
  const sub = (rd, r1, r2) => rtype(0x33, rd, 0, r1, r2, 0x20);
  const sll = (rd, r1, r2) => rtype(0x33, rd, 1, r1, r2, 0x00);
  const slt = (rd, r1, r2) => rtype(0x33, rd, 2, r1, r2, 0x00);
  const sltu = (rd, r1, r2) => rtype(0x33, rd, 3, r1, r2, 0x00);
  const xorr = (rd, r1, r2) => rtype(0x33, rd, 4, r1, r2, 0x00);
  const sra = (rd, r1, r2) => rtype(0x33, rd, 5, r1, r2, 0x20);
  const orr = (rd, r1, r2) => rtype(0x33, rd, 6, r1, r2, 0x00);
  const andr = (rd, r1, r2) => rtype(0x33, rd, 7, r1, r2, 0x00);
  const mul = (rd, r1, r2) => rtype(0x33, rd, 0, r1, r2, 0x01);
  const mulh = (rd, r1, r2) => rtype(0x33, rd, 1, r1, r2, 0x01);
  const divr = (rd, r1, r2) => rtype(0x33, rd, 4, r1, r2, 0x01);
  const remr = (rd, r1, r2) => rtype(0x33, rd, 6, r1, r2, 0x01);
  const RET = 0x00008067;
  const br = (f3, r1, r2, lbl) => { fixups.push([ws.length, f3, r1, r2, lbl]); emit(0x63); };
  const tailCall = (dst) => {
    const off = ws.length * 4;
    const loc = `.Lt${tailSeq++}`;
    locals.push([loc, off]);
    emit(0x00000297, 0x00028067); // auipc t0, 0; jalr x0, 0(t0)
    relas.push([off, dst, 23, 0]);     // R_RISCV_PCREL_HI20
    relas.push([off + 4, loc, 24, 0]); // R_RISCV_PCREL_LO12_I
  };
  const fnStart = (nm) => ({ nm, start: ws.length * 4 });
  const fnEnd = (f) => { defs.push([f.nm, f.start, ws.length * 4 - f.start]); };
  // Load 0x5A45444249 into t1(x6); check reg via t0(x5)
  const loadTagT1 = () => emit(
    addi(6, 0, 0x5a4), slli(6, 6, 12), addi(6, 6, 0x544), slli(6, 6, 12),
    addi(6, 6, 0x424), slli(6, 6, 4), addi(6, 6, 9),
  );
  const checkTag = (reg, lbl) => { emit(srli(5, reg, 24)); br(0, 5, 6, lbl); };

  for (const [fn, dst] of [
    ["s1_int_from_lit_str", "rtu_bi_from_lit_str"],
    ["s1_int_to_dec", "rtu_bi_to_dec"],
    ["s1_int_pow", "rtu_bi_pow"],
    ["s1_int_return_main", "rtu_bi_return_main"],
    ["s1_bi_box_if_reserved", "rtu_bi_box_if_reserved"],
  ]) { const f = fnStart(fn); tailCall(dst); fnEnd(f); }
  {
    const f = fnStart("s1_int_dup");
    loadTagT1(); checkTag(10, "dup_s"); emit(RET);
    label("dup_s"); tailCall("rtu_bi_dup"); fnEnd(f);
  }
  {
    const f = fnStart("s1_int_drop");
    loadTagT1(); checkTag(10, "drop_s"); emit(addi(10, 0, 0), RET);
    label("drop_s"); tailCall("rtu_bi_drop"); fnEnd(f);
  }
  { // add
    const f = fnStart("s1_int_add_slow");
    loadTagT1(); checkTag(10, "add_s"); checkTag(11, "add_s");
    emit(add(7, 10, 11), slti(28, 11, 0), slt(29, 7, 10)); br(1, 28, 29, "add_s");
    checkTag(7, "add_s"); emit(addi(10, 7, 0), RET);
    label("add_s"); tailCall("rtu_bi_add"); fnEnd(f);
  }
  { // sub
    const f = fnStart("s1_int_sub_slow");
    loadTagT1(); checkTag(10, "sub_s"); checkTag(11, "sub_s");
    emit(sub(7, 10, 11), slti(28, 11, 0), slt(29, 10, 7)); br(1, 28, 29, "sub_s");
    checkTag(7, "sub_s"); emit(addi(10, 7, 0), RET);
    label("sub_s"); tailCall("rtu_bi_sub"); fnEnd(f);
  }
  { // mul
    const f = fnStart("s1_int_mul_slow");
    loadTagT1(); checkTag(10, "mul_s"); checkTag(11, "mul_s");
    emit(mul(7, 10, 11), mulh(28, 10, 11), srai(29, 7, 63)); br(1, 28, 29, "mul_s");
    checkTag(7, "mul_s"); emit(addi(10, 7, 0), RET);
    label("mul_s"); tailCall("rtu_bi_mul"); fnEnd(f);
  }
  { // neg
    const f = fnStart("s1_int_neg_slow");
    loadTagT1(); checkTag(10, "neg_s");
    emit(addi(28, 0, 1), slli(28, 28, 63)); br(0, 10, 28, "neg_s");
    emit(sub(7, 0, 10)); checkTag(7, "neg_s"); emit(addi(10, 7, 0), RET);
    label("neg_s"); tailCall("rtu_bi_neg"); fnEnd(f);
  }
  { // div
    const f = fnStart("s1_int_div_slow");
    loadTagT1(); checkTag(10, "div_s"); checkTag(11, "div_s");
    br(1, 11, 0, "div_nz"); emit(addi(10, 0, 0), RET);
    label("div_nz"); emit(addi(28, 0, -1)); br(1, 11, 28, "div_go");
    emit(addi(28, 0, 1), slli(28, 28, 63)); br(0, 10, 28, "div_s");
    label("div_go"); emit(divr(7, 10, 11)); checkTag(7, "div_s"); emit(addi(10, 7, 0), RET);
    label("div_s"); tailCall("rtu_bi_div"); fnEnd(f);
  }
  { // mod
    const f = fnStart("s1_int_mod_slow");
    loadTagT1(); checkTag(10, "mod_s"); checkTag(11, "mod_s");
    br(1, 11, 0, "mod_nz"); emit(addi(10, 0, 0), RET);
    label("mod_nz"); emit(addi(28, 0, -1)); br(1, 11, 28, "mod_go");
    emit(addi(28, 0, 1), slli(28, 28, 63)); br(1, 10, 28, "mod_go");
    emit(addi(10, 0, 0), RET);
    label("mod_go"); emit(remr(7, 10, 11)); checkTag(7, "mod_s"); emit(addi(10, 7, 0), RET);
    label("mod_s"); tailCall("rtu_bi_mod"); fnEnd(f);
  }
  { // cmp
    const f = fnStart("s1_int_cmp_slow");
    loadTagT1(); checkTag(10, "cmp_s"); checkTag(11, "cmp_s");
    emit(addi(28, 0, 4)); br(1, 12, 28, "rc_ne"); emit(sub(10, 10, 11), sltiu(10, 10, 1), RET);
    label("rc_ne"); emit(addi(28, 0, 5)); br(1, 12, 28, "rc_lt"); emit(sub(10, 10, 11), sltu(10, 0, 10), RET);
    label("rc_lt"); emit(addi(28, 0, 12)); br(1, 12, 28, "rc_ge"); emit(slt(10, 10, 11), RET);
    label("rc_ge"); emit(addi(28, 0, 13)); br(1, 12, 28, "rc_le"); emit(slt(10, 10, 11), xori(10, 10, 1), RET);
    label("rc_le"); emit(addi(28, 0, 14)); br(1, 12, 28, "rc_gt"); emit(slt(10, 11, 10), xori(10, 10, 1), RET);
    label("rc_gt"); emit(addi(28, 0, 15)); br(1, 12, 28, "rc_def"); emit(slt(10, 11, 10), RET);
    label("rc_def"); emit(addi(10, 0, 0), RET);
    label("cmp_s"); tailCall("rtu_bi_cmp"); fnEnd(f);
  }
  for (const [fn, dst, op] of [
    ["s1_int_bitand", "rtu_bi_and", "and"],
    ["s1_int_bitor", "rtu_bi_or", "or"],
    ["s1_int_bitxor", "rtu_bi_xor", "xor"],
  ]) {
    const f = fnStart(fn); const sl = `${op}_s`;
    loadTagT1(); checkTag(10, sl); checkTag(11, sl);
    emit(op === "and" ? andr(7, 10, 11) : op === "or" ? orr(7, 10, 11) : xorr(7, 10, 11));
    checkTag(7, sl); emit(addi(10, 7, 0), RET);
    label(sl); tailCall(dst); fnEnd(f);
  }
  { // shl
    const f = fnStart("s1_int_shl");
    loadTagT1(); checkTag(10, "shl_s"); checkTag(11, "shl_s");
    br(0, 10, 0, "shl_ret0"); br(0, 11, 0, "shl_ret0");
    emit(addi(28, 0, 63)); br(7, 11, 28, "shl_s"); // bgeu a1, 63
    emit(sll(7, 10, 11), sra(28, 7, 11)); br(1, 28, 10, "shl_s");
    checkTag(7, "shl_s"); emit(addi(10, 7, 0), RET);
    label("shl_ret0"); emit(RET);
    label("shl_s"); tailCall("rtu_bi_shl"); fnEnd(f);
  }
  { // shr
    const f = fnStart("s1_int_shr");
    loadTagT1(); checkTag(10, "shr_s"); checkTag(11, "shr_s");
    br(4, 11, 0, "shr_s"); // blt a1, 0
    emit(addi(28, 0, 63)); br(6, 11, 28, "shr_go"); // bltu a1, 63
    emit(srai(10, 10, 63), RET);
    label("shr_go"); emit(sra(7, 10, 11)); checkTag(7, "shr_s"); emit(addi(10, 7, 0), RET);
    label("shr_s"); tailCall("rtu_bi_shr"); fnEnd(f);
  }
  for (const [wi, f3, r1, r2, lbl] of fixups) {
    if (!labels.has(lbl)) throw new Error(`RV64 unresolved label: ${lbl}`);
    const d = labels.get(lbl) - wi * 4;
    ws[wi] = (
      (((d >> 12) & 1) << 31) |
      (((d >> 5) & 0x3f) << 25) |
      (r2 << 20) |
      (r1 << 15) |
      (f3 << 12) |
      (((d >> 1) & 0xf) << 8) |
      (((d >> 11) & 1) << 7) |
      0x63
    ) >>> 0;
  }
  return { text: wordsToBuf(ws), defs, relas, locals };
}

// --- x86_64 assembler with label patching (SysV & Win64) ---
function makeX64Asm(pfx, brRelType, signedRelType) {
  const bs = [];
  const defs = [];
  const relocs = [];
  const labels = new Map();
  const fixups = [];
  const emit = (...xs) => { for (const b of xs) bs.push(b & 0xff); };
  const label = (nm) => { labels.set(nm, bs.length); };
  const fnStart = (nm) => ({ nm: pfx + nm, start: bs.length });
  const fnEnd = (f) => { defs.push([f.nm, f.start, bs.length - f.start]); };
  const tailCall = (dst) => {
    emit(0xe9);
    const off = bs.length;
    emit(0, 0, 0, 0);
    relocs.push([off, pfx + dst, brRelType, true]);
  };
  const leaRip = (symNm) => {
    emit(0x48, 0x8d, 0x05);
    const off = bs.length;
    emit(0, 0, 0, 0);
    relocs.push([off, pfx + symNm, signedRelType, true]);
  };
  const jcc32 = (op2, lbl) => { emit(0x0f, op2); fixups.push([bs.length, lbl]); emit(0, 0, 0, 0); };
  const jmp32 = (lbl) => { emit(0xe9); fixups.push([bs.length, lbl]); emit(0, 0, 0, 0); };
  const loadTagR11 = () => emit(0x49, 0xbb, 0x49, 0x42, 0x44, 0x45, 0x5a, 0, 0, 0);
  const checkTagRax = (lbl) => { emit(0x49, 0x89, 0xc2, 0x49, 0xc1, 0xea, 0x18, 0x4d, 0x39, 0xda); jcc32(0x84, lbl); };
  const finish = () => {
    const buf = Buffer.from(bs);
    for (const [off, lbl] of fixups) {
      if (!labels.has(lbl)) throw new Error(`X64 unresolved label: ${lbl}`);
      buf.writeInt32LE(labels.get(lbl) - (off + 4), off);
    }
    return { text: buf, defs, relocs };
  };
  return { emit, label, fnStart, fnEnd, tailCall, leaRip, jcc32, jmp32, loadTagR11, checkTagRax, finish };
}

function buildX64BiTramps(isWin64, pfx, brRelType) {
  const x = makeX64Asm(pfx, brRelType, 0);
  const checkArg0 = (lbl) => {
    x.emit(...(isWin64 ? [0x49, 0x89, 0xca] : [0x49, 0x89, 0xfa]), 0x49, 0xc1, 0xea, 0x18, 0x4d, 0x39, 0xda);
    x.jcc32(0x84, lbl);
  };
  const checkArg1 = (lbl) => {
    x.emit(...(isWin64 ? [0x49, 0x89, 0xd2] : [0x49, 0x89, 0xf2]), 0x49, 0xc1, 0xea, 0x18, 0x4d, 0x39, 0xda);
    x.jcc32(0x84, lbl);
  };
  const movRaxArg0 = () => x.emit(...(isWin64 ? [0x48, 0x89, 0xc8] : [0x48, 0x89, 0xf8]));

  for (const [fn, dst] of [
    ["s1_int_from_lit_str", "rtu_bi_from_lit_str"],
    ["s1_int_to_dec", "rtu_bi_to_dec"],
    ["s1_int_pow", "rtu_bi_pow"],
    ["s1_int_return_main", "rtu_bi_return_main"],
    ["s1_bi_box_if_reserved", "rtu_bi_box_if_reserved"],
  ]) { const f = x.fnStart(fn); x.tailCall(dst); x.fnEnd(f); }
  {
    const f = x.fnStart("s1_int_dup");
    x.loadTagR11(); checkArg0("dup_s"); movRaxArg0(); x.emit(0xc3);
    x.label("dup_s"); x.tailCall("rtu_bi_dup"); x.fnEnd(f);
  }
  {
    const f = x.fnStart("s1_int_drop");
    x.loadTagR11(); checkArg0("drop_s"); x.emit(0x31, 0xc0, 0xc3);
    x.label("drop_s"); x.tailCall("rtu_bi_drop"); x.fnEnd(f);
  }
  for (const [fn, dst, op] of [
    ["s1_int_add_slow", "rtu_bi_add", "add"],
    ["s1_int_sub_slow", "rtu_bi_sub", "sub"],
    ["s1_int_mul_slow", "rtu_bi_mul", "mul"],
  ]) {
    const f = x.fnStart(fn); const sl = `${op}_s`;
    x.loadTagR11(); checkArg0(sl); checkArg1(sl); movRaxArg0();
    if (op === "add") x.emit(...(isWin64 ? [0x48, 0x01, 0xd0] : [0x48, 0x01, 0xf0]));
    else if (op === "sub") x.emit(...(isWin64 ? [0x48, 0x29, 0xd0] : [0x48, 0x29, 0xf0]));
    else x.emit(...(isWin64 ? [0x48, 0x0f, 0xaf, 0xc2] : [0x48, 0x0f, 0xaf, 0xc6]));
    x.jcc32(0x80, sl); // jo
    x.checkTagRax(sl); x.emit(0xc3);
    x.label(sl); x.tailCall(dst); x.fnEnd(f);
  }
  { // neg
    const f = x.fnStart("s1_int_neg_slow");
    x.loadTagR11(); checkArg0("neg_s"); movRaxArg0();
    x.emit(0x48, 0xf7, 0xd8); x.jcc32(0x80, "neg_s");
    x.checkTagRax("neg_s"); x.emit(0xc3);
    x.label("neg_s"); x.tailCall("rtu_bi_neg"); x.fnEnd(f);
  }
  { // div
    const f = x.fnStart("s1_int_div_slow");
    x.loadTagR11(); checkArg0("div_s"); checkArg1("div_s");
    x.emit(0x31, 0xc0, ...(isWin64 ? [0x48, 0x85, 0xd2] : [0x48, 0x85, 0xf6]));
    x.jcc32(0x85, "div_nz"); x.emit(0xc3);
    x.label("div_nz");
    x.emit(...(isWin64 ? [0x48, 0x83, 0xfa, 0xff] : [0x48, 0x83, 0xfe, 0xff]));
    x.jcc32(0x85, "div_go");
    x.emit(0x49, 0xba, 0, 0, 0, 0, 0, 0, 0, 0x80, ...(isWin64 ? [0x4c, 0x39, 0xd1] : [0x4c, 0x39, 0xd7]));
    x.jcc32(0x84, "div_s");
    x.label("div_go");
    if (isWin64) {
      x.emit(0x49, 0x89, 0xd1, 0x48, 0x89, 0xc8, 0x48, 0x99, 0x49, 0xf7, 0xf9); // r9=rdx; rax=rcx; cqo; idiv r9
      x.checkTagRax("div_rest"); x.emit(0xc3);
      x.label("div_rest"); x.emit(0x4c, 0x89, 0xca); // rdx=r9
    } else {
      x.emit(0x48, 0x89, 0xf8, 0x48, 0x99, 0x48, 0xf7, 0xfe);
      x.checkTagRax("div_s"); x.emit(0xc3);
    }
    x.label("div_s"); x.tailCall("rtu_bi_div"); x.fnEnd(f);
  }
  { // mod
    const f = x.fnStart("s1_int_mod_slow");
    x.loadTagR11(); checkArg0("mod_s"); checkArg1("mod_s");
    x.emit(0x31, 0xc0, ...(isWin64 ? [0x48, 0x85, 0xd2] : [0x48, 0x85, 0xf6]));
    x.jcc32(0x85, "mod_nz"); x.emit(0xc3);
    x.label("mod_nz");
    x.emit(...(isWin64 ? [0x48, 0x83, 0xfa, 0xff] : [0x48, 0x83, 0xfe, 0xff]));
    x.jcc32(0x85, "mod_go");
    x.emit(0x49, 0xba, 0, 0, 0, 0, 0, 0, 0, 0x80, ...(isWin64 ? [0x4c, 0x39, 0xd1] : [0x4c, 0x39, 0xd7]));
    x.jcc32(0x85, "mod_go"); x.emit(0xc3);
    x.label("mod_go");
    if (isWin64) {
      x.emit(0x49, 0x89, 0xd1, 0x48, 0x89, 0xc8, 0x48, 0x99, 0x49, 0xf7, 0xf9, 0x48, 0x89, 0xd0);
      x.checkTagRax("mod_rest"); x.emit(0xc3);
      x.label("mod_rest"); x.emit(0x4c, 0x89, 0xca);
    } else {
      x.emit(0x48, 0x89, 0xf8, 0x48, 0x99, 0x48, 0xf7, 0xfe, 0x48, 0x89, 0xd0);
      x.checkTagRax("mod_s"); x.emit(0xc3);
    }
    x.label("mod_s"); x.tailCall("rtu_bi_mod"); x.fnEnd(f);
  }
  { // cmp
    const f = x.fnStart("s1_int_cmp_slow");
    x.loadTagR11(); checkArg0("cmp_s"); checkArg1("cmp_s");
    x.emit(0x31, 0xc0);
    const cmpArgs = isWin64 ? [0x48, 0x39, 0xd1] : [0x48, 0x39, 0xf7];
    const cases = [[4, 0x94, "xc_eq"], [5, 0x95, "xc_ne"], [12, 0x9c, "xc_lt"], [13, 0x9d, "xc_ge"], [14, 0x9e, "xc_le"], [15, 0x9f, "xc_gt"]];
    for (let i = 0; i < cases.length; i++) {
      const [cc, setOp, nm] = cases[i];
      const nxt = i + 1 < cases.length ? cases[i + 1][2] : "xc_def";
      x.label(nm);
      x.emit(...(isWin64 ? [0x41, 0x83, 0xf8, cc] : [0x83, 0xfa, cc]));
      x.jcc32(0x85, nxt);
      x.emit(...cmpArgs, 0x0f, setOp, 0xc0, 0xc3);
    }
    x.label("xc_def"); x.emit(0xc3);
    x.label("cmp_s"); x.tailCall("rtu_bi_cmp"); x.fnEnd(f);
  }
  for (const [fn, dst, op] of [
    ["s1_int_bitand", "rtu_bi_and", "and"],
    ["s1_int_bitor", "rtu_bi_or", "or"],
    ["s1_int_bitxor", "rtu_bi_xor", "xor"],
  ]) {
    const f = x.fnStart(fn); const sl = `${op}_s`;
    x.loadTagR11(); checkArg0(sl); checkArg1(sl); movRaxArg0();
    if (op === "and") x.emit(...(isWin64 ? [0x48, 0x21, 0xd0] : [0x48, 0x21, 0xf0]));
    else if (op === "or") x.emit(...(isWin64 ? [0x48, 0x09, 0xd0] : [0x48, 0x09, 0xf0]));
    else x.emit(...(isWin64 ? [0x48, 0x31, 0xd0] : [0x48, 0x31, 0xf0]));
    x.checkTagRax(sl); x.emit(0xc3);
    x.label(sl); x.tailCall(dst); x.fnEnd(f);
  }
  { // shl
    const f = x.fnStart("s1_int_shl");
    x.loadTagR11(); checkArg0("shl_s"); checkArg1("shl_s");
    x.emit(...(isWin64 ? [0x48, 0x85, 0xc9] : [0x48, 0x85, 0xff])); x.jcc32(0x84, "shl_ret0");
    x.emit(...(isWin64 ? [0x48, 0x85, 0xd2] : [0x48, 0x85, 0xf6])); x.jcc32(0x84, "shl_ret0");
    x.emit(...(isWin64 ? [0x48, 0x83, 0xfa, 0x3f] : [0x48, 0x83, 0xfe, 0x3f])); x.jcc32(0x83, "shl_s"); // jae
    if (isWin64) {
      x.emit(0x49, 0x89, 0xc9, 0x48, 0x89, 0xc8, 0x48, 0x89, 0xd1); // r9=rcx; rax=rcx; rcx=rdx
      x.emit(0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc2, 0x49, 0xd3, 0xfa, 0x4c, 0x89, 0xc9); // shl rax,cl; r10=rax; sar r10,cl; rcx=r9
      x.emit(0x49, 0x39, 0xca); x.jcc32(0x85, "shl_s"); // cmp r10, rcx
    } else {
      x.emit(0x48, 0x89, 0xf8, 0x48, 0x89, 0xf1, 0x48, 0xd3, 0xe0);
      x.emit(0x49, 0x89, 0xc2, 0x49, 0xd3, 0xfa, 0x49, 0x39, 0xfa); x.jcc32(0x85, "shl_s");
    }
    x.checkTagRax("shl_s"); x.emit(0xc3);
    x.label("shl_ret0"); movRaxArg0(); x.emit(0xc3);
    x.label("shl_s"); x.tailCall("rtu_bi_shl"); x.fnEnd(f);
  }
  { // shr
    const f = x.fnStart("s1_int_shr");
    x.loadTagR11(); checkArg0("shr_s"); checkArg1("shr_s");
    x.emit(...(isWin64 ? [0x48, 0x85, 0xd2] : [0x48, 0x85, 0xf6])); x.jcc32(0x88, "shr_s"); // js
    movRaxArg0();
    x.emit(...(isWin64 ? [0x48, 0x83, 0xfa, 0x3f] : [0x48, 0x83, 0xfe, 0x3f])); x.jcc32(0x82, "shr_go"); // jb
    x.emit(0x48, 0xc1, 0xf8, 0x3f, 0xc3);
    x.label("shr_go");
    if (isWin64) {
      x.emit(0x49, 0x89, 0xc9, 0x48, 0x89, 0xd1, 0x48, 0xd3, 0xf8, 0x4c, 0x89, 0xc9);
    } else {
      x.emit(0x48, 0x89, 0xf1, 0x48, 0xd3, 0xf8);
    }
    x.checkTagRax("shr_s"); x.emit(0xc3);
    x.label("shr_s"); x.tailCall("rtu_bi_shr"); x.fnEnd(f);
  }
  return x.finish();
}

function buildX64PrimsExt(isWin64, pfx, brRelType, signedRelType, skipSyscall6 = false) {
  const x = makeX64Asm(pfx, brRelType, signedRelType);
  {
    const f = x.fnStart("__rt_empty_arr_ptr");
    x.leaRip("g_z13_empty_arr"); x.emit(0x48, 0x83, 0xc0, 0x10, 0xc3); x.fnEnd(f);
  }
  {
    const f = x.fnStart("__rt_empty_str_ptr");
    x.leaRip("g_z13_empty_str"); x.emit(0x48, 0x83, 0xc0, 0x10, 0xc3); x.fnEnd(f);
  }
  { const f = x.fnStart("s1_f64_to_bits"); x.emit(0x66, 0x48, 0x0f, 0x7e, 0xc0, 0xc3); x.fnEnd(f); }
  {
    const f = x.fnStart("s1_f64_from_bits");
    x.emit(...(isWin64 ? [0x66, 0x48, 0x0f, 0x6e, 0xc1, 0xc3] : [0x66, 0x48, 0x0f, 0x6e, 0xc7, 0xc3]));
    x.fnEnd(f);
  }
  {
    const f = x.fnStart("__rt_i64_to_f64");
    x.emit(...(isWin64 ? [0xf2, 0x48, 0x0f, 0x2a, 0xc1, 0xc3] : [0xf2, 0x48, 0x0f, 0x2a, 0xc7, 0xc3]));
    x.fnEnd(f);
  }
  if (!skipSyscall6) {
    const f = x.fnStart("__rt_syscall6");
    if (isWin64) {
      // Win64: rcx=nr, rdx=a0, r8=a1, r9=a2, [rsp+40]=a3 -> rax=nr, rcx=a0, rdx=a1, r8=a2, r9=a3
      x.emit(0x48, 0x89, 0xc8, 0x48, 0x89, 0xd1, 0x4c, 0x89, 0xc2, 0x4d, 0x89, 0xc8, 0x4c, 0x8b, 0x4c, 0x24, 0x28);
    } else {
      // SysV: rdi=nr, rsi=a0, rdx=a1, rcx=a2, r8=a3, r9=a4, [rsp+8]=a5
      x.emit(0x48, 0x89, 0xf8, 0x48, 0x89, 0xf7, 0x48, 0x89, 0xd6, 0x48, 0x89, 0xca, 0x4c, 0x89, 0xc1, 0x4d, 0x89, 0xc8, 0x4c, 0x8b, 0x4c, 0x24, 0x08);
    }
    x.emit(0x48, 0x83, 0xf8, 9); x.jcc32(0x85, "xs_munmap");
    if (!isWin64) {
      x.emit(0x48, 0x83, 0xf9, 34); x.jcc32(0x85, "xs_mmap_go");
      x.emit(0xb9, 0x02, 0x10, 0x00, 0x00); // mov ecx, 0x1002 (MAP_PRIVATE|MAP_ANON)
      x.label("xs_mmap_go");
    }
    x.tailCall("__rt_sys_mmap");
    x.label("xs_munmap"); x.emit(0x48, 0x83, 0xf8, 11); x.jcc32(0x85, "xs_mprot"); x.tailCall("__rt_sys_munmap");
    x.label("xs_mprot"); x.emit(0x48, 0x83, 0xf8, 10); x.jcc32(0x85, "xs_write"); x.tailCall("__rt_sys_mprotect");
    x.label("xs_write"); x.emit(0x48, 0x83, 0xf8, 1); x.jcc32(0x85, isWin64 ? "xs_exit" : "xs_read"); x.tailCall("__rt_sys_write");
    if (!isWin64) {
      x.label("xs_read"); x.emit(0x48, 0x85, 0xc0); x.jcc32(0x85, "xs_close"); x.tailCall("__rt_sys_read");
      x.label("xs_close"); x.emit(0x48, 0x83, 0xf8, 3); x.jcc32(0x85, "xs_exit"); x.tailCall("__rt_sys_close");
    }
    x.label("xs_exit"); x.emit(0x48, 0x3d, 231, 0, 0, 0); x.jcc32(0x85, "xs_yield"); x.tailCall("__rt_sys_exit_group");
    x.label("xs_yield"); x.emit(0x48, 0x83, 0xf8, 24); x.jcc32(0x85, "xs_enosys"); x.tailCall("__rt_sched_yield");
    x.label("xs_enosys"); x.emit(0x48, 0xc7, 0xc0, 0xda, 0xff, 0xff, 0xff, 0xc3); // mov rax, -38; ret
    x.fnEnd(f);
  }
  {
    const f = x.fnStart(isWin64 ? "__chkstk" : "__chkstk_darwin");
    x.emit(0x51, 0x50, 0x48, 0x8d, 0x4c, 0x24, 0x18); // push rcx; push rax; lea rcx, [rsp+24]
    x.emit(0x48, 0x3d, 0x00, 0x10, 0x00, 0x00); x.jcc32(0x82, "xchk_done"); // cmp rax, 0x1000; jb done
    x.label("xchk_loop");
    x.emit(0x48, 0x81, 0xe9, 0x00, 0x10, 0x00, 0x00, 0x48, 0x85, 0x09); // sub rcx, 0x1000; test [rcx], rcx
    x.emit(0x48, 0x2d, 0x00, 0x10, 0x00, 0x00, 0x48, 0x3d, 0x00, 0x10, 0x00, 0x00); // sub rax, 0x1000; cmp rax, 0x1000
    x.jcc32(0x87, "xchk_loop"); // ja loop
    x.label("xchk_done");
    x.emit(0x48, 0x29, 0xc1, 0x48, 0x85, 0x09, 0x58, 0x59, 0xc3); // sub rcx, rax; test [rcx], rcx; pop rax; pop rcx; ret
    x.fnEnd(f);
  }
  return x.finish();
}

if (targetId === "aarch64-linux") {
  const tr = buildArm64BiTramps("", 282);
  writeElf64TextObj(trampOut, 183, 0, tr.text, tr.defs, tr.relocs.map(([o, n, t]) => [o, n, t, 0]));
  process.exit(0);
}
if (targetId === "riscv64-linux") {
  const tr = buildRv64BiTramps();
  writeElf64TextObj(trampOut, 243, 4, tr.text, tr.defs, tr.relas, tr.locals);
  process.exit(0);
}
if (targetId === "x86_64-macos") {
  const tr = buildX64BiTramps(false, "_", 2);
  writeMacho64TextObj(trampOut, 0x01000007, 3, tr.text, tr.defs, tr.relocs);
  if (primsExtOut) {
    const pe = buildX64PrimsExt(false, "_", 2, 1, skipSyscall6);
    writeMacho64TextObj(primsExtOut, 0x01000007, 3, pe.text, pe.defs, pe.relocs);
  }
  process.exit(0);
}
if (targetId === "aarch64-macos") {
  const tr = buildArm64BiTramps("_", 2);
  writeMacho64TextObj(trampOut, 0x0100000c, 0, tr.text, tr.defs, tr.relocs);
  if (primsExtOut) {
    const pe = buildArm64PrimsExt(true, "_", 2, 3, 4, skipSyscall6);
    writeMacho64TextObj(primsExtOut, 0x0100000c, 0, pe.text, pe.defs, pe.relocs);
  }
  process.exit(0);
}
if (targetId === "x86_64-windows") {
  const tr = buildX64BiTramps(true, "", 4);
  writeCoff64TextObj(trampOut, 0x8664, tr.text, tr.defs, tr.relocs);
  if (primsExtOut) {
    const pe = buildX64PrimsExt(true, "", 4, 4, skipSyscall6);
    writeCoff64TextObj(primsExtOut, 0x8664, pe.text, pe.defs, pe.relocs);
  }
  process.exit(0);
}
if (targetId === "aarch64-windows") {
  const tr = buildArm64BiTramps("", 3);
  writeCoff64TextObj(trampOut, 0xaa64, tr.text, tr.defs, tr.relocs);
  if (primsExtOut) {
    const pe = buildArm64PrimsExt(false, "", 3, 4, 6, skipSyscall6);
    writeCoff64TextObj(primsExtOut, 0xaa64, pe.text, pe.defs, pe.relocs);
  }
  process.exit(0);
}
throw new Error(`emit_cross_z20a_tramp_and_prims_ext_objs: unsupported target ${targetId}`);
NODE
}

stage_pure_rt_bundle_cross_target() {
  local target_id="$1"
  local compiler_bin="$2"
  local final_ar="$3"
  local start_o="$4"
  local tmp_work="$5"
  local tier0_only="${6:-0}"
  local jobs_override="${7:-}"
  local strict_compiler_env="${8:-0}"

  [ -f "$CROSS_RT_OBJ_EMITTER" ] || die "missing cross-target pure-Zed RT object emitter: ${CROSS_RT_OBJ_EMITTER}"
  local rt_emit_mode=""
  if [ "$tier0_only" = "0" ]; then
    rt_emit_mode="$(detect_emit_obj_mode "$compiler_bin" "$target_id")"
  fi

  ensure_host_pure_rt_for_emit_cross_rt "$compiler_bin" "$target_id"
  local host_rt_ar="${_ENSURED_HOST_RT_ARCHIVE:-}"
  local host_rt_start="${_ENSURED_HOST_RT_START:-}"
  local host_gate_comp="${_ENSURED_HOST_RT_COMPILER:-$compiler_bin}"

  echo "==> Building cross-target pure-Zed runtime archive (${target_id}, tier0_only=${tier0_only}, emit=${rt_emit_mode:-tier0})..." >&2
  node - "$REPO_ROOT" "$compiler_bin" "$final_ar" "$start_o" "$PURE_RT_GAP_DIR" "$PURE_RT_ECS_DIR" "$PURE_RT_TAIL_DIR" "$PURE_RT_OS_DIR" "$tmp_work" "$target_id" "$rt_emit_mode" "$tier0_only" "$jobs_override" "$strict_compiler_env" "$host_rt_ar" "$host_rt_start" "$host_gate_comp" >&2 <<'NODE'
const { execFile } = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");

const [
  repoRoot, compiler, finalAr, startO, gapDir, ecsDir, tailDir, osDir,
  workDir, targetId, emitMode, tier0Str, jobsStr, strictEnvStr,
  hostRtArchive, hostRtStart, hostGateCompiler,
] = process.argv.slice(2);
const tier0Only = tier0Str === "1";
const strictCompilerEnv = strictEnvStr === "1";
const requestedJobs = jobsStr ? Number(jobsStr) : 0;

function which(...names) {
  const dirs = (process.env.PATH || "").split(path.delimiter).filter(Boolean);
  for (const name of names) {
    for (const dir of dirs) {
      for (const ext of process.platform === "win32" ? ["", ".exe"] : [""]) {
        const cand = path.join(dir, name + ext);
        try {
          fs.accessSync(cand, fs.constants.X_OK);
          if (fs.statSync(cand).isFile()) return cand;
        } catch (_) {}
      }
    }
  }
  return null;
}

const archToolPfx = targetId === "riscv64-linux" ? "riscv64-linux-gnu-"
  : (targetId === "aarch64-linux" ? "aarch64-linux-gnu-" : "");
const arBin = which("llvm-ar", ...(archToolPfx ? [archToolPfx + "ar"] : []), "ar");
const nmBin = which("llvm-nm", ...(archToolPfx ? [archToolPfx + "nm"] : []), "nm");
const objcopyBin = which("llvm-objcopy", ...(archToolPfx ? [archToolPfx + "objcopy"] : []), "objcopy");
if (!arBin || !nmBin) {
  throw new Error("missing llvm-ar/ar or llvm-nm/nm for cross-target pure-Zed runtime staging");
}

const Z20A_UNITS = [
  ["z13_slab_rc.o", "zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed", false,
    [
      ["s1_int_dup", "s1_z13_int_dup"],
      ["s1_int_drop", "s1_z13_int_drop"],
      ["s1_int_return_main", "s1_z13_int_return_main"],
      ["slab_wrap_sys_mmap", "__wrap___rt_sys_mmap"],
      ["slab_wrap_sys_munmap", "__wrap___rt_sys_munmap"],
    ], []],
  ["z13_arr_str_math.o", "zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed", false,
    [["s1_int_pow", "s1_z13_int_pow"]], []],
  ["z14_coll_map_set.o", "zed/prelude/rt_exports_s1_coll/s1_coll_map_set_abi.zed", true,
    [["s1_map_get", "s1_rtk_map_get"], ["s1_map_len", "s1_rtk_map_len"]], []],
  ["z14_coll_clo_io.o", "zed/prelude/rt_exports_s1_coll/s1_coll_clo_io_abi.zed", true, [], ["sys_retry"]],
  ["z18_gap_exports.o", "zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed", false, [], []],
  ["z15_num_bigint_alg.o", "zed/prelude/rt_exports_s1_num/s1_num_bigint_alg_abi.zed", true, [], ["ba_fl", "ba_ld", "ba_ok", "ba_st"]],
  ["z15_num_ad_zset.o", "zed/prelude/rt_exports_s1_num/s1_num_ad_zset_abi.zed", true, [], []],
  ["z15_num_bytes_any.o", "zed/prelude/rt_exports_s1_num/s1_num_bytes_any_abi.zed", true,
    [["s1_const_cache_get", "s1_rtk_const_cache_get"], ["s1_const_cache_put", "s1_rtk_const_cache_put"]],
    ["ba_fl", "ba_ld", "ba_ok", "ba_st"]],
  ["z9_os_tty_replace.o", "zed/prelude/rt_exports_num/rt_exp_os_tty_replace.zed", true, [], ["sys_retry"]],
  ["z20a_bigint_abi.o", "zed/prelude/rt_unified_pure/rt_unified_bigint_abi.zed", false, [], []],
  ["z20a_bigint_bit_abi.o", "zed/prelude/rt_unified_pure/rt_unified_bigint_bit_abi.zed", true, [], []],
  ["z20a_gap_abi.o", "zed/prelude/rt_unified_pure/rt_unified_gap_abi.zed", false, [], []],
  ["z20a_math_str_abi.o", "zed/prelude/rt_unified_pure/rt_unified_math_str_abi.zed", false, [], []],
];
const AUTO_DISCOVER_SKIP_SUFFIXES = [
  "_rtg_tests", "_tests", "_test", "_hw_harness", "_harness",
  "_showcase_app", "_showcase", "_real_app", "_app",
  "_elf_glue", "_elf_stubs", "_manifest", "_manifest_table",
];
const ECS_UNITS = [
  "s1_ecs_v091_abi", "s1_ecs_v091_unboxed", "s1_ecs_v091_aux", "s1_ecs_v091_gen_dense",
  "s1_ecs_v091_cabi_p1", "s1_ecs_v091_cabi_p2", "s1_ecs_v091_cabi_p34",
];
const Z14_GAP_REDEFS = [
  ["s1_argc", "s1_rtk_argc"], ["s1_flush_stdout", "s1_rtk_flush_stdout"],
  ["s1_clock_now", "s1_rtk_clock_now"], ["s1_io_read_file", "s1_rtk_io_read_file"],
  ["s1_io_write_file", "s1_rtk_io_write_file"], ["s1_fs_file_exists", "s1_rtk_fs_file_exists"],
  ["s1_fs_read_file", "s1_rtk_fs_read_file"],
];
const Z15_BYTES_REDEFS = [
  ["s1_bytes_empty", "s1_rtk_bytes_empty"], ["s1_bytes_single", "s1_rtk_bytes_single"],
  ["s1_bytes_from_words", "s1_rtk_bytes_from_words"], ["s1_any_len", "s1_rtk_any_len"],
  ["s1_rat_gcd", "s1_rtk_rat_gcd"], ["s1_rat_new", "s1_rtk_rat_new"],
  ["s1_rat_neg", "s1_rtk_rat_neg"], ["s1_rat_add", "s1_rtk_rat_add"],
  ["s1_rat_sub", "s1_rtk_rat_sub"], ["s1_rat_mul", "s1_rtk_rat_mul"],
  ["s1_rat_div", "s1_rtk_rat_div"], ["s1_rat_cmp", "s1_rtk_rat_cmp"],
  ["s1_rat_to_f64", "s1_rtk_rat_to_f64"],
];
const EXPORT_C_FN_RE = /@export_c\(\s*"([^"]+)"\s*\)\s*(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s*)*(?:local\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\(/gm;
const TOP_DECL_RE = /^(?:local\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:\(|=|:)/gm;
const DEF_TYPES = new Set(["T", "D", "R", "B", "W", "S"]);

function makeCompilerEnv() {
  const env = { ...process.env };
  if (strictCompilerEnv) {
    env.ZED_S1_VERIFY_LIVE_ZERO = "1";
    env.ZED_RT_STRICT = "1";
  } else {
    delete env.ZED_S1_VERIFY_LIVE_ZERO;
  }
  return env;
}

function run(cmd, cwd, env) {
  return new Promise((resolve, reject) => {
    execFile(cmd[0], cmd.slice(1), { cwd: cwd || undefined, env: env || undefined, maxBuffer: 64 * 1024 * 1024 }, (err, stdout, stderr) => {
      if (err) {
        reject(new Error(`command failed (${cmd.join(" ")}):\n${stdout || ""}\n${stderr || ""}`));
      } else {
        resolve(stdout || "");
      }
    });
  });
}

function stripZedComments(src, stripStrings) {
  const out = [];
  let i = 0;
  const n = src.length;
  let blockDepth = 0;
  let inStr = false;
  while (i < n) {
    const ch = src[i];
    const nxt = i + 1 < n ? src[i + 1] : "";
    if (blockDepth > 0) {
      if (ch === "/" && nxt === "*") { blockDepth += 1; out.push("  "); i += 2; }
      else if (ch === "*" && nxt === "/") { blockDepth -= 1; out.push("  "); i += 2; }
      else { out.push(ch === "\n" ? "\n" : " "); i += 1; }
    } else if (inStr) {
      if (ch === "\\" && i + 1 < n) {
        out.push(stripStrings ? "  " : src.slice(i, i + 2));
        i += 2;
      } else if (ch === '"') {
        inStr = false;
        out.push('"');
        i += 1;
      } else {
        out.push(stripStrings ? (ch === "\n" ? "\n" : " ") : ch);
        i += 1;
      }
    } else if (ch === "/" && nxt === "/") {
      while (i < n && src[i] !== "\n") { out.push(" "); i += 1; }
    } else if (ch === "/" && nxt === "*") {
      blockDepth = 1; out.push("  "); i += 2;
    } else if (ch === '"') {
      inStr = true; out.push('"'); i += 1;
    } else {
      out.push(ch); i += 1;
    }
  }
  return out.join("");
}

function redefineDefinedElf64Syms(objPath, pairs) {
  if (pairs.length === 0) return true;
  const orig = fs.readFileSync(objPath);
  if (orig.length < 64 || orig[0] !== 0x7f || orig[1] !== 0x45 || orig[2] !== 0x4c || orig[3] !== 0x46) {
    return false;
  }
  const shoff = Number(orig.readBigUInt64LE(40));
  const shentsize = orig.readUInt16LE(58);
  const shnum = orig.readUInt16LE(60);
  let symIdx = -1;
  for (let i = 0; i < shnum; i++) {
    if (orig.readUInt32LE(shoff + i * shentsize + 4) === 2) { symIdx = i; break; }
  }
  if (symIdx < 0) return true;
  const symOff = Number(orig.readBigUInt64LE(shoff + symIdx * shentsize + 24));
  const symSz = Number(orig.readBigUInt64LE(shoff + symIdx * shentsize + 32));
  const strIdx = orig.readUInt32LE(shoff + symIdx * shentsize + 40);
  const strHdr = shoff + strIdx * shentsize;
  const strOff = Number(orig.readBigUInt64LE(strHdr + 24));
  const strSz = Number(orig.readBigUInt64LE(strHdr + 32));
  const renameMap = new Map(pairs);
  const strChunks = [orig.subarray(strOff, strOff + strSz)];
  let curStrLen = strSz;
  const newOffs = new Map();
  const out = Buffer.from(orig);
  let changed = false;
  for (let off = symOff; off + 24 <= symOff + symSz; off += 24) {
    const stShndx = out.readUInt16LE(off + 6);
    if (stShndx === 0) continue;
    const stName = out.readUInt32LE(off);
    let end = strOff + stName;
    while (end < strOff + strSz && orig[end] !== 0) end++;
    const nm = orig.toString("utf8", strOff + stName, end);
    const dst = renameMap.get(nm);
    if (!dst) continue;
    let dstOff = newOffs.get(dst);
    if (dstOff === undefined) {
      dstOff = curStrLen;
      const b = Buffer.from(dst + "\0", "utf8");
      strChunks.push(b);
      curStrLen += b.length;
      newOffs.set(dst, dstOff);
    }
    out.writeUInt32LE(dstOff, off);
    changed = true;
  }
  if (!changed) return true;
  const newStr = Buffer.concat(strChunks);
  const newStrOff = out.length;
  out.writeBigUInt64LE(BigInt(newStrOff), strHdr + 24);
  out.writeBigUInt64LE(BigInt(newStr.length), strHdr + 32);
  fs.writeFileSync(objPath, Buffer.concat([out, newStr]));
  return true;
}

function redefineDefinedMacho64Syms(objPath, pairs) {
  if (pairs.length === 0) return true;
  const orig = fs.readFileSync(objPath);
  if (orig.length < 32 || orig.readUInt32LE(0) !== 0xfeedfacf) return false;
  const ncmds = orig.readUInt32LE(16);
  const sizeofcmds = orig.readUInt32LE(20);
  let symCmdOff = -1;
  let off = 32;
  const endCmds = Math.min(orig.length, 32 + sizeofcmds);
  for (let i = 0; i < ncmds && off + 8 <= endCmds; i++) {
    const cmd = orig.readUInt32LE(off);
    const sz = orig.readUInt32LE(off + 4);
    if (sz < 8 || off + sz > endCmds) break;
    if (cmd === 0x02 && sz >= 24) { symCmdOff = off; break; }
    off += sz;
  }
  if (symCmdOff < 0) return false;
  const symOff = orig.readUInt32LE(symCmdOff + 8);
  const nsyms = orig.readUInt32LE(symCmdOff + 12);
  const strOff = orig.readUInt32LE(symCmdOff + 16);
  const strSz = orig.readUInt32LE(symCmdOff + 20);
  if (strOff + strSz !== orig.length) return false;
  const renameMap = new Map(pairs);
  const out = Buffer.from(orig);
  const extraStrs = [];
  let curStrLen = strSz;
  const newOffs = new Map();
  let changed = false;
  for (let i = 0; i < nsyms; i++) {
    const nlOff = symOff + i * 16;
    const nType = out.readUInt8(nlOff + 4);
    const nSect = out.readUInt8(nlOff + 5);
    if ((nType & 0x0e) !== 0x0e || nSect === 0) continue; // defined N_SECT only
    const nStrx = out.readUInt32LE(nlOff);
    let end = strOff + nStrx;
    while (end < strOff + strSz && orig[end] !== 0) end++;
    const nm = orig.toString("utf8", strOff + nStrx, end);
    const dst = renameMap.get(nm);
    if (!dst) continue;
    let dstOff = newOffs.get(dst);
    if (dstOff === undefined) {
      dstOff = curStrLen;
      const b = Buffer.from(dst + "\0", "utf8");
      extraStrs.push(b);
      curStrLen += b.length;
      newOffs.set(dst, dstOff);
    }
    out.writeUInt32LE(dstOff, nlOff);
    changed = true;
  }
  if (!changed) return true;
  out.writeUInt32LE(curStrLen, symCmdOff + 20);
  fs.writeFileSync(objPath, Buffer.concat([out, ...extraStrs]));
  return true;
}

function patchCoff64Syms(objPath, allRedefPairs, localizeSet, defRedefPairs) {
  const orig = fs.readFileSync(objPath);
  if (orig.length < 20) return false;
  const mach = orig.readUInt16LE(0);
  if (mach !== 0x8664 && mach !== 0xaa64) return false;
  const symOff = orig.readUInt32LE(8);
  const nsyms = orig.readUInt32LE(12);
  const strOff = symOff + nsyms * 18;
  if (strOff + 4 > orig.length) return false;
  const strSz = orig.readUInt32LE(strOff);
  if (strOff + strSz !== orig.length) return false;
  const allMap = new Map(allRedefPairs);
  const defMap = new Map(defRedefPairs);
  const out = Buffer.from(orig);
  const extraStrs = [];
  let curStrLen = strSz;
  const newOffs = new Map();
  let changed = false;
  const writeName = (off, dst) => {
    const nb = Buffer.from(dst, "utf8");
    if (nb.length <= 8) {
      out.fill(0, off, off + 8);
      nb.copy(out, off);
    } else {
      let dstOff = newOffs.get(dst);
      if (dstOff === undefined) {
        dstOff = curStrLen;
        const b = Buffer.from(dst + "\0", "utf8");
        extraStrs.push(b);
        curStrLen += b.length;
        newOffs.set(dst, dstOff);
      }
      out.writeUInt32LE(0, off);
      out.writeUInt32LE(dstOff, off + 4);
    }
    changed = true;
  };
  for (let i = 0; i < nsyms; i++) {
    const off = symOff + i * 18;
    const sec = out.readInt16LE(off + 12);
    const cls = out.readUInt8(off + 16);
    const aux = out.readUInt8(off + 17);
    let nm;
    if (orig.readUInt32LE(off) === 0) {
      const sRel = orig.readUInt32LE(off + 4);
      let end = strOff + sRel;
      while (end < strOff + strSz && orig[end] !== 0) end++;
      nm = orig.toString("utf8", strOff + sRel, end);
    } else {
      let end = off;
      while (end < off + 8 && orig[end] !== 0) end++;
      nm = orig.toString("utf8", off, end);
    }
    let curNm = nm;
    if (allMap.has(curNm)) {
      curNm = allMap.get(curNm);
      writeName(off, curNm);
    }
    let localized = false;
    if (sec > 0 && cls === 2 && localizeSet.has(curNm)) {
      out.writeUInt8(3, off + 16); // IMAGE_SYM_CLASS_STATIC
      localized = true;
      changed = true;
    }
    if (!localized && sec > 0 && defMap.has(curNm)) {
      curNm = defMap.get(curNm);
      writeName(off, curNm);
    }
    i += aux;
  }
  if (!changed) return true;
  if (extraStrs.length > 0) {
    out.writeUInt32LE(curStrLen, strOff);
    fs.writeFileSync(objPath, Buffer.concat([out, ...extraStrs]));
  } else {
    fs.writeFileSync(objPath, out);
  }
  return true;
}

function discoverOptionalRuntimeUnits(dirPath) {
  if (!fs.existsSync(dirPath) || !fs.statSync(dirPath).isDirectory()) return [];
  const entries = fs.readdirSync(dirPath).filter((f) => f.endsWith(".zed")).sort();
  const out = [];
  for (const fname of entries) {
    const stem = fname.slice(0, -4);
    if (AUTO_DISCOVER_SKIP_SUFFIXES.some((suf) => stem.endsWith(suf))) continue;
    const full = path.join(dirPath, fname);
    if (!fs.statSync(full).isFile()) continue;
    const cleaned = stripZedComments(fs.readFileSync(full, "utf8"), true);
    if (/^[ \t]*main\s*\(/m.test(cleaned)) continue;
    out.push({ stem, fullPath: full });
  }
  return out;
}

function parseOwnDeclaredSymbols(zedSrc, redefs, pfx) {
  const cleaned = stripZedComments(zedSrc, false);
  const own = new Set();
  for (const m of cleaned.matchAll(EXPORT_C_FN_RE)) {
    own.add(`${pfx}${m[1]}`);
    own.add(`${pfx}${m[2]}`);
  }
  for (const m of cleaned.matchAll(TOP_DECL_RE)) {
    own.add(`${pfx}${m[1]}`);
  }
  for (const [oldS, newS] of redefs) {
    own.add(`${pfx}${oldS}`);
    own.add(`${pfx}${newS}`);
  }
  return own;
}

async function nmDefined(obj) {
  const out = await run([nmBin, "-g", "--defined-only", obj]);
  const set = new Set();
  for (const line of out.split(/\r?\n/)) {
    const parts = line.trim().split(/\s+/);
    if (parts.length >= 3 && DEF_TYPES.has(parts[1])) set.add(parts[2]);
  }
  return set;
}

async function mapPool(items, concurrency, fn) {
  const results = new Array(items.length);
  let next = 0;
  async function worker() {
    while (true) {
      const idx = next++;
      if (idx >= items.length) return;
      results[idx] = await fn(items[idx]);
    }
  }
  await Promise.all(Array.from({ length: Math.min(concurrency, items.length || 1) }, worker));
  return results;
}

(async () => {
  const objDir = path.join(workDir, "merged_objs");
  fs.mkdirSync(objDir, { recursive: true });
  const tier0Dir = path.join(workDir, "tier0_objs");
  const gateEnv = { ...process.env, ZED_COMPILER: hostGateCompiler || compiler };
  if (hostRtArchive && hostRtStart) {
    gateEnv.ZED_PURE_RT_ARCHIVE = hostRtArchive;
    gateEnv.ZED_RT_PURE_ARCHIVE = hostRtArchive;
    gateEnv.ZED_START_OBJ = hostRtStart;
    gateEnv.ZED_PURE_RT_START = hostRtStart;
  }
  await run(
    ["bash", path.join(repoRoot, "scripts/lib_zed_repo_gate.sh"), "run", "emit-cross-rt", "--", "--target", targetId, "--out-dir", tier0Dir],
    repoRoot,
    gateEnv,
  );
  fs.copyFileSync(path.join(tier0Dir, "zed_start.o"), startO);
  const primsO = path.join(objDir, "z20a_prims.o");
  const trampO = path.join(objDir, "z20a_bi_trampolines.o");
  const isMacos = targetId.endsWith("-macos");
  const isWin = targetId.endsWith("-windows");
  const needPrimsExt = isMacos || isWin;
  const primsExtO = needPrimsExt ? path.join(objDir, "z20a_prims_ext.o") : "";
  const isFile = (p) => fs.existsSync(p) && fs.statSync(p).isFile();
  const isDir = (p) => fs.existsSync(p) && fs.statSync(p).isDirectory();
  const macosSyscall6Src = path.join(osDir, "s1_os_macos_syscall6.zed");
  const winArgvSrc = path.join(osDir, "s1_os_windows_argv.zed");
  const winSyscall6Src = path.join(osDir, "s1_os_windows_syscall6.zed");
  const useMacosSyscall6 = !tier0Only && isMacos && isFile(macosSyscall6Src);
  const useWinArgv = !tier0Only && isWin && isFile(winArgvSrc);
  const useWinSyscall6 = !tier0Only && isWin && isFile(winSyscall6Src);
  const skipPrimsExtSyscall6 = (useMacosSyscall6 || useWinSyscall6) ? "1" : "0";
  fs.copyFileSync(path.join(tier0Dir, "z20a_prims.o"), primsO);
  await run(
    ["bash", "-c", 'ZED_BUILD_RELEASE_SOURCE_ONLY=1 source "$1" && emit_cross_z20a_tramp_and_prims_ext_objs "$2" "$3" "$4" "$5"', "_", path.join(repoRoot, "scripts/build_pure_zed_release.sh"), targetId, trampO, primsExtO, skipPrimsExtSyscall6],
    repoRoot,
  );

  if (tier0Only) {
    const allMembers = [path.basename(primsO), ...(needPrimsExt ? [path.basename(primsExtO)] : []), path.basename(trampO)];
    await run([arBin, "rcs", finalAr, ...allMembers], objDir);
    console.log(`==> Built cross-target Tier-0 pure-Zed archive (${targetId}): members=${allMembers.length} (${fs.statSync(finalAr).size} bytes)`);
    return;
  }

  const isCoff = isWin;
  if (!isCoff && !objcopyBin) throw new Error("missing llvm-objcopy/objcopy for cross-target pure-Zed runtime compilation");

  const pfx = isMacos ? "_" : "";
  const primsHasBiZero = (await nmDefined(primsO)).has(`${pfx}g_s1_bigint_zero`);
  const gapDiscovered = discoverOptionalRuntimeUnits(gapDir);
  const ecsPresent = isDir(ecsDir) ? ECS_UNITS.filter((u) => isFile(path.join(ecsDir, `${u}.zed`))) : [];
  const tailDiscovered = discoverOptionalRuntimeUnits(tailDir);
  const hasTailBytes = tailDiscovered.some((u) => u.stem === "s1_tail_bytes_abi");

  function fileExportCSyms(zedPath) {
    const cleaned = stripZedComments(fs.readFileSync(zedPath, "utf8"), false);
    const out = new Set();
    for (const m of cleaned.matchAll(EXPORT_C_FN_RE)) out.add(m[1]);
    return out;
  }
  const macosOsExports = useMacosSyscall6 ? fileExportCSyms(macosSyscall6Src) : new Set();
  const winArgvExports = useWinArgv ? fileExportCSyms(winArgvSrc) : new Set();

  const jobs = [];
  for (const [oname, zrel, locM, baseRedefs, baseLocEx] of Z20A_UNITS) {
    let redefs = [...baseRedefs];
    const locEx = [...baseLocEx];
    if (oname === "z13_slab_rc.o" && useWinArgv && winArgvExports.has("s1_init_argv")) {
      locEx.push("s1_init_argv");
    }
    if (oname === "z14_coll_clo_io.o" && gapDiscovered.length > 0) {
      const seen = new Set(redefs.map((p) => p[0]));
      redefs = [...redefs, ...Z14_GAP_REDEFS.filter((p) => !seen.has(p[0]))];
    } else if (oname === "z15_num_bytes_any.o" && hasTailBytes) {
      const seen = new Set(redefs.map((p) => p[0]));
      redefs = [...redefs, ...Z15_BYTES_REDEFS.filter((p) => !seen.has(p[0]))];
    }
    jobs.push([oname, path.join(repoRoot, zrel), locM, redefs, locEx]);
  }
  for (const u of gapDiscovered) {
    const redefs = u.stem === "s1_gap_misc" ? [["s1_box_pair_taglist", "s1_z20b_box_pair_taglist"]] : [];
    const locEx = [];
    if (u.stem === "s1_gap_os_cli") {
      if (macosOsExports.has("s1_os_getenv") || winArgvExports.has("s1_os_getenv")) locEx.push("s1_os_getenv");
      if (macosOsExports.has("s1_getenv") || winArgvExports.has("s1_getenv")) locEx.push("s1_getenv");
    }
    jobs.push([`z20d_gap_${u.stem}.o`, u.fullPath, true, redefs, locEx]);
  }
  for (const u of ecsPresent) {
    jobs.push([`z17_${u}.o`, path.join(ecsDir, `${u}.zed`), true, [], []]);
  }
  for (const u of tailDiscovered) {
    jobs.push([`z20d_tail_${u.stem}.o`, u.fullPath, true, [], []]);
  }
  const ttyBridge = path.join(osDir, "s1_os_tty_bridge.zed");
  if (isFile(ttyBridge)) jobs.push(["z16_tty_bridge.o", ttyBridge, true, [], []]);
  if (useMacosSyscall6) jobs.push(["z16_macos_syscall6.o", macosSyscall6Src, true, [], []]);
  if (useWinArgv) jobs.push(["z16_win_argv.o", winArgvSrc, true, [], []]);
  if (useWinSyscall6) jobs.push(["z16_win_syscall6.o", winSyscall6Src, true, [], []]);

  const compEnv = makeCompilerEnv();
  const RAW_I64_RT_UNITS = new Set([
    "z13_slab_rc.o", "z20d_gap_s1_gap_map_borrow.o", "z20d_gap_s1_gap_par_pool.o",
    "z16_macos_syscall6.o", "z16_win_argv.o", "z16_win_syscall6.o",
  ]);

  async function compileOne([oname, zpath, locMangled, redefs, locExact]) {
    const outO = path.join(objDir, oname);
    const unitEnv = RAW_I64_RT_UNITS.has(oname) ? { ...compEnv, ZED_RT_RAW_I64: "1" } : compEnv;
    if (emitMode === "build-emit-obj") {
      await run([compiler, "build", "--emit-obj", zpath, "-o", outO], repoRoot, unitEnv);
    } else if (emitMode === "build-emit-obj-target") {
      await run([compiler, "build", "--emit-obj", "--target", targetId, zpath, "-o", outO], repoRoot, unitEnv);
    } else if (emitMode === "build-target-obj") {
      await run([compiler, "build", "--target", targetId, zpath, "-o", outO], repoRoot, unitEnv);
    } else if (emitMode === "emit-arm64" || emitMode === "emit-riscv64") {
      await run([compiler, emitMode, zpath, outO], repoRoot, unitEnv);
    } else if (emitMode === "emit-obj-target") {
      await run([compiler, "emit-obj", "--target", targetId, zpath, outO], repoRoot, unitEnv);
    } else {
      await run([compiler, "emit-obj", zpath, outO], repoRoot, unitEnv);
    }

    const defs = await nmDefined(outO);
    const srcTxt = fs.readFileSync(zpath, "utf8");
    const redefMap = new Map();
    for (const [oldS, newS] of redefs) {
      if (oldS !== newS && !redefMap.has(`${pfx}${oldS}`)) redefMap.set(`${pfx}${oldS}`, `${pfx}${newS}`);
    }
    if (oname.startsWith("z14_") || oname.startsWith("z15_")) {
      const rtkFnRe = /(?:@export_c\(\s*"([^"]+)"\s*\)\s*(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s*)*)?(?:local\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)/gm;
      let rm;
      while ((rm = rtkFnRe.exec(srcTxt)) !== null) {
        if (!rm[3].includes("RtkMem")) continue;
        const sym = rm[1] || rm[2];
        if (sym.startsWith("s1_") && !sym.startsWith("s1_rtk_") && !sym.startsWith("s1_coll_") && !redefMap.has(`${pfx}${sym}`)) {
          redefMap.set(`${pfx}${sym}`, `${pfx}s1_rtk_${sym.slice(3)}`);
        }
      }
    }
    const locExactSet = new Set(locExact.map((x) => `${pfx}${x}`));
    const entryRedefs = [];
    const entryLocalize = new Set();
    const postEntryDefs = new Set(defs);
    const entryPfx = `${pfx}zed$entry$`;
    const entrySyms = [...defs].filter((s) => s.startsWith(entryPfx)).sort();
    if (entrySyms.length > 0) {
      const cleaned = stripZedComments(srcTxt, false);
      const ecMap = new Map();
      for (const m of cleaned.matchAll(EXPORT_C_FN_RE)) ecMap.set(m[2], m[1]);
      const claimed = new Set(defs);
      for (const sym of entrySyms) {
        const fn = sym.slice(entryPfx.length);
        if (!fn || fn.includes("$")) {
          entryLocalize.add(sym);
          continue;
        }
        const bare = `${pfx}${ecMap.get(fn) || fn}`;
        const pfn = `${pfx}${fn}`;
        if (defs.has(bare) || defs.has(pfn) || locExactSet.has(pfn) || locExactSet.has(bare)) {
          entryLocalize.add(sym);
          continue;
        }
        const target = redefMap.has(bare) ? redefMap.get(bare) : redefMap.has(pfn) ? redefMap.get(pfn) : bare;
        if (claimed.has(target)) {
          entryLocalize.add(sym);
          continue;
        }
        entryRedefs.push([sym, target]);
        claimed.add(target);
        postEntryDefs.delete(sym);
        postEntryDefs.add(target);
      }
    } else {
      const cleaned = stripZedComments(srcTxt, false);
      for (const m of cleaned.matchAll(EXPORT_C_FN_RE)) {
        const expName = `${pfx}${m[1]}`;
        const fnName = `${pfx}${m[2]}`;
        if (expName !== fnName && defs.has(fnName) && !defs.has(expName) && !redefMap.has(fnName)) {
          redefMap.set(fnName, redefMap.get(expName) || expName);
        }
      }
    }

    const toLoc = new Set();
    for (const s of [...locExactSet, ...entryLocalize]) {
      if (postEntryDefs.has(s)) toLoc.add(s);
    }
    for (const s of postEntryDefs) {
      if (s.includes("$") || s.startsWith(`${pfx}__s1_clo_`)) toLoc.add(s);
    }
    if (locMangled) {
      const ownDeclared = parseOwnDeclaredSymbols(srcTxt, redefs, pfx);
      for (const s of postEntryDefs) {
        if (s.includes("__") && !s.startsWith(`${pfx}__rt_`)) toLoc.add(s);
        if (!ownDeclared.has(s) && s !== `${pfx}_start` && s !== `${pfx}main`) toLoc.add(s);
      }
    }
    const bareRedefs = [...redefMap.entries()].filter(([oldS]) => postEntryDefs.has(oldS) && !toLoc.has(oldS));
    const needBiZeroPatch =
      (RAW_I64_RT_UNITS.has(oname) ||
        oname === "z20a_bigint_abi.o" ||
        oname === "z20a_bigint_bit_abi.o") &&
      primsHasBiZero;
    const biAct = `${pfx}g_s1_bigint_active`;
    const biZero = `${pfx}g_s1_bigint_zero`;

    if (isCoff) {
      const allRedefs = [...entryRedefs];
      if (needBiZeroPatch) {
        const uOut = await run([nmBin, "-u", outO]);
        if (uOut.split(/\r?\n/).some((ln) => ln.trim().split(/\s+/).pop() === biAct)) {
          allRedefs.push([biAct, biZero]);
        }
      }
      if (!patchCoff64Syms(outO, allRedefs, toLoc, bareRedefs)) {
        throw new Error(`patchCoff64Syms failed on ${outO}`);
      }
    } else {
      if (entryRedefs.length > 0) {
        const ocEnt = [objcopyBin];
        for (const [oldS, newS] of entryRedefs) ocEnt.push("--redefine-sym", `${oldS}=${newS}`);
        ocEnt.push(outO);
        await run(ocEnt);
      }
      if (toLoc.size > 0) {
        const lf = path.join(objDir, `${oname}.localize`);
        fs.writeFileSync(lf, [...toLoc].sort().join("\n") + "\n", "utf8");
        await run([objcopyBin, `--localize-symbols=${lf}`, outO]);
      }
      if (bareRedefs.length > 0 && !redefineDefinedElf64Syms(outO, bareRedefs) && !redefineDefinedMacho64Syms(outO, bareRedefs)) {
        const oc = [objcopyBin];
        for (const [oldS, newS] of bareRedefs) oc.push("--redefine-sym", `${oldS}=${newS}`);
        oc.push(outO);
        await run(oc);
      }
      if (needBiZeroPatch) {
        const uOut = await run([nmBin, "-u", outO]);
        if (uOut.split(/\r?\n/).some((ln) => ln.trim().split(/\s+/).pop() === biAct)) {
          await run([objcopyBin, "--redefine-sym", `${biAct}=${biZero}`, outO]);
        }
      }
    }
    return oname;
  }

  const maxWorkers = requestedJobs > 0 ? requestedJobs : Math.min(8, (os.cpus() || []).length || 4);
  const compiledMembers = await mapPool(jobs, maxWorkers, compileOne);
  const rtCtxO = path.join(objDir, "z20d_rt_ctx.o");
  const sgStubO = path.join(objDir, "z20d_stack_guard_stub.o");
  await run(
    ["bash", "-c", 'ZED_BUILD_RELEASE_SOURCE_ONLY=1 source "$1" && emit_zabi_rt_ctx_v1_obj "$2" "$3" && emit_stack_guard_stub_obj "$2" "$4"', "_", path.join(repoRoot, "scripts/build_pure_zed_release.sh"), targetId, rtCtxO, sgStubO],
    repoRoot,
  );
  const allMembers = [
    ...compiledMembers,
    path.basename(primsO),
    ...(needPrimsExt ? [path.basename(primsExtO)] : []),
    path.basename(trampO),
    path.basename(rtCtxO),
    path.basename(sgStubO),
  ];
  await run([arBin, "rcs", finalAr, ...allMembers], objDir);
  console.log(
    `==> Built cross-target unified pure-Zed archive (${targetId}): ` +
      `members=${allMembers.length} (${fs.statSync(finalAr).size} bytes)`,
  );
})().catch((err) => {
  console.error(err.message || err);
  process.exit(1);
});
NODE
}

stage_pure_rt_bundle() {
  local stage_dir="$1"
  local compiler_override="${2:-}"
  local v21_override="${3:-}"
  local prebuilt_archive="${4:-}"
  local prebuilt_start="${5:-}"
  local dry_run="${6:-0}"
  local target_id="${7:-x86_64-linux}"
  local tier0_only="${8:-0}"
  local valgrind_slab="${9:-0}"
  local jobs_override="${10:-}"
  local strict_compiler_env="${11:-0}"
  local norm_stage_dir rt_dir tmp_work archive_basename

  is_supported_zero_c_shim_target "$target_id" \
    || die "stage-pure-rt unsupported target '${target_id}' (supported: x86_64-linux, aarch64-linux, riscv64-linux, x86_64-macos, aarch64-macos, x86_64-windows, aarch64-windows)"
  if [ "$valgrind_slab" = "1" ]; then
    [ "$target_id" = "x86_64-linux" ] \
      || die "--valgrind-slab is supported on x86_64-linux only (got: ${target_id})"
    [ "$tier0_only" = "0" ] \
      || die "--valgrind-slab cannot be combined with --tier0-only"
    archive_basename="libzed_rt_pure_valgrind.a"
  else
    archive_basename="libzed_rt_pure.a"
  fi
  assert_not_bin_lib_prefix "$stage_dir"
  norm_stage_dir="$stage_dir"
  while [ "$norm_stage_dir" != "/" ] && [ "${norm_stage_dir%/}" != "$norm_stage_dir" ]; do
    norm_stage_dir="${norm_stage_dir%/}"
  done
  [ -n "$norm_stage_dir" ] || norm_stage_dir="/"
  rt_dir="${norm_stage_dir}/lib/zed/rt"

  if [ -n "$prebuilt_archive" ] || [ -n "$prebuilt_start" ]; then
    if [ -n "$prebuilt_archive" ] && is_forbidden_zero_c_shim_token "$prebuilt_archive" "$target_id"; then
      die "--zero-c-shim forbids C-shim/libc archive override: ${prebuilt_archive}"
    fi
    if [ -n "$prebuilt_start" ] && is_forbidden_zero_c_shim_token "$prebuilt_start" "$target_id"; then
      die "--zero-c-shim forbids C-shim/CRT startup override: ${prebuilt_start}"
    fi
    if [ -n "$prebuilt_archive" ] && [ -z "$prebuilt_start" ]; then
      prebuilt_start="$(dirname "$prebuilt_archive")/zed_start.o"
    elif [ -z "$prebuilt_archive" ] && [ -n "$prebuilt_start" ]; then
      prebuilt_archive="$(dirname "$prebuilt_start")/${archive_basename}"
    fi
    [ -s "$prebuilt_archive" ] || die "missing pure-Zed runtime archive: ${prebuilt_archive}"
    [ -s "$prebuilt_start" ] || die "missing pure-Zed startup object: ${prebuilt_start}"
    if [ "$dry_run" = "1" ]; then
      echo "STAGE_PURE_RT_DRY_RUN_OK: target=${target_id} valgrind_slab=${valgrind_slab} archive=${archive_basename} prebuilt archive=${prebuilt_archive} start=${prebuilt_start} dest=${rt_dir}"
      return 0
    fi
    audit_pure_rt_archive_and_start "$prebuilt_archive" "$prebuilt_start" "$target_id" "$tier0_only" "$valgrind_slab" >&2
    mkdir -p "$rt_dir"
    cp "$prebuilt_archive" "${rt_dir}/${archive_basename}"
    cp "$prebuilt_start" "${rt_dir}/zed_start.o"
    chmod 0644 "${rt_dir}/${archive_basename}" "${rt_dir}/zed_start.o"
    [ ! -e "${norm_stage_dir}/bin/lib" ] || die "forbidden bin/lib directory present in ${norm_stage_dir}"
    echo "==> Staged verified prebuilt pure-Zed runtime bundle (${target_id}, valgrind_slab=${valgrind_slab}): ${rt_dir}/{${archive_basename},zed_start.o}" >&2
    return 0
  fi

  [ -f "$UNIFIED_PURE_RT_BUILDER" ] || die "missing unified pure-Zed RT builder: ${UNIFIED_PURE_RT_BUILDER}"
  local compiler_bin=""
  if [ "$tier0_only" = "0" ] || [ -n "$compiler_override" ]; then
    compiler_bin="$(pick_pure_rt_compiler "$compiler_override")"
  fi
  if [ -n "$v21_override" ] && { [ ! -f "$v21_override" ] || [ ! -x "$v21_override" ]; }; then
    die "explicit --v21-compiler binary not found or not executable: ${v21_override}"
  fi
  if [ "$dry_run" = "1" ]; then
    echo "STAGE_PURE_RT_DRY_RUN_OK: target=${target_id} valgrind_slab=${valgrind_slab} archive=${archive_basename} compiler=${compiler_bin:-tier0} dest=${rt_dir} gap=$([ -d "$PURE_RT_GAP_DIR" ] && echo 1 || echo 0) ecs=$([ -d "$PURE_RT_ECS_DIR" ] && echo 1 || echo 0) tail=$([ -d "$PURE_RT_TAIL_DIR" ] && echo 1 || echo 0)"
    return 0
  fi

  tmp_work="$(mktemp -d "${TMPDIR:-/tmp}/zed_stage_pure_rt.XXXXXX")"
  _CLEANUP_PURE_RT_WORK="$tmp_work"

  local start_o="${tmp_work}/zed_start.o"
  local final_ar="${tmp_work}/${archive_basename}"

  if [ "$target_id" != "x86_64-linux" ]; then
    if ! stage_pure_rt_bundle_cross_target "$target_id" "$compiler_bin" "$final_ar" "$start_o" "$tmp_work" "$tier0_only" "$jobs_override" "$strict_compiler_env"; then
      die "failed to build cross-target pure-Zed ${archive_basename} + zed_start.o (${target_id})"
    fi
    audit_pure_rt_archive_and_start "$final_ar" "$start_o" "$target_id" "$tier0_only" 0 >&2
    mkdir -p "$rt_dir"
    cp "$final_ar" "${rt_dir}/${archive_basename}"
    cp "$start_o" "${rt_dir}/zed_start.o"
    chmod 0644 "${rt_dir}/${archive_basename}" "${rt_dir}/zed_start.o"
    cleanup_wasi_stage "$_CLEANUP_PURE_RT_WORK"
    _CLEANUP_PURE_RT_WORK=""
    [ ! -e "${norm_stage_dir}/bin/lib" ] || die "forbidden bin/lib directory present in ${norm_stage_dir}"
    [ -s "${rt_dir}/${archive_basename}" ] || die "failed to stage ${rt_dir}/${archive_basename}"
    [ -s "${rt_dir}/zed_start.o" ] || die "failed to stage ${rt_dir}/zed_start.o"
    echo "==> Staged cross-target pure-Zed zero-C-shim runtime bundle (${target_id}): ${rt_dir}/{${archive_basename},zed_start.o}" >&2
    return 0
  fi

  local rt_emit_mode
  rt_emit_mode="$(detect_emit_obj_mode "$compiler_bin" "x86_64-linux")"

  echo "==> Building unified pure-Zed runtime archive (${archive_basename}, valgrind_slab=${valgrind_slab}; Z20a + Z17 ECS + auto-discovered gap & tail)..." >&2
  if ! node - "$REPO_ROOT" "$compiler_bin" "$final_ar" "$start_o" "$PURE_RT_GAP_DIR" "$PURE_RT_ECS_DIR" "$PURE_RT_TAIL_DIR" "$tmp_work" "$rt_emit_mode" "$valgrind_slab" "$jobs_override" "$strict_compiler_env" >&2 <<'NODE'
const { execFile } = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");

const [
  repoRoot, compiler, finalAr, startO, gapDir, ecsDir, tailDir,
  workDir, emitMode, vgSlabStr, jobsStr, strictEnvStr,
] = process.argv.slice(2);
const valgrindSlab = vgSlabStr === "1";
const strictCompilerEnv = strictEnvStr === "1";
const requestedJobs = jobsStr ? Number(jobsStr) : 0;

const Z20A_UNITS = [
  ["z13_slab_rc.o", "zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed", false,
    [
      ["s1_int_dup", "s1_z13_int_dup"],
      ["s1_int_drop", "s1_z13_int_drop"],
      ["s1_int_return_main", "s1_z13_int_return_main"],
      ["slab_wrap_sys_mmap", "__wrap___rt_sys_mmap"],
      ["slab_wrap_sys_munmap", "__wrap___rt_sys_munmap"],
    ], []],
  ["z13_arr_str_math.o", "zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed", false,
    [["s1_int_pow", "s1_z13_int_pow"]], []],
  ["z14_coll_map_set.o", "zed/prelude/rt_exports_s1_coll/s1_coll_map_set_abi.zed", true,
    [["s1_map_get", "s1_rtk_map_get"], ["s1_map_len", "s1_rtk_map_len"]], []],
  ["z14_coll_clo_io.o", "zed/prelude/rt_exports_s1_coll/s1_coll_clo_io_abi.zed", true, [], ["sys_retry"]],
  ["z18_gap_exports.o", "zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed", false, [], []],
  ["z15_num_bigint_alg.o", "zed/prelude/rt_exports_s1_num/s1_num_bigint_alg_abi.zed", true, [], ["ba_fl", "ba_ld", "ba_ok", "ba_st"]],
  ["z15_num_ad_zset.o", "zed/prelude/rt_exports_s1_num/s1_num_ad_zset_abi.zed", true, [], []],
  ["z15_num_bytes_any.o", "zed/prelude/rt_exports_s1_num/s1_num_bytes_any_abi.zed", true,
    [["s1_const_cache_get", "s1_rtk_const_cache_get"], ["s1_const_cache_put", "s1_rtk_const_cache_put"]],
    ["ba_fl", "ba_ld", "ba_ok", "ba_st"]],
  ["z9_os_tty_replace.o", "zed/prelude/rt_exports_num/rt_exp_os_tty_replace.zed", true, [], ["sys_retry"]],
  ["z20a_bigint_abi.o", "zed/prelude/rt_unified_pure/rt_unified_bigint_abi.zed", false, [], []],
  ["z20a_bigint_bit_abi.o", "zed/prelude/rt_unified_pure/rt_unified_bigint_bit_abi.zed", true, [], []],
  ["z20a_gap_abi.o", "zed/prelude/rt_unified_pure/rt_unified_gap_abi.zed", false, [], []],
  ["z20a_math_str_abi.o", "zed/prelude/rt_unified_pure/rt_unified_math_str_abi.zed", false, [], []],
];
const Z16_TTY_LOCALIZE_STUBS = [
  "__rt_load_u8", "__rt_store_u8", "s1_arr_from_words_rc", "s1_arr_get_checked",
  "s1_arr_set_checked_rc", "s1_box_alloc", "s1_box_set", "s1_box_take_field",
  "s1_heap_alloc", "s1_rc_drop_tagged", "s1_str_byte_at",
];
const AUTO_DISCOVER_SKIP_SUFFIXES = [
  "_rtg_tests", "_tests", "_test", "_hw_harness", "_harness",
  "_showcase_app", "_showcase", "_real_app", "_app",
  "_elf_glue", "_elf_stubs", "_manifest", "_manifest_table",
];
const ECS_UNITS = [
  "s1_ecs_v091_abi", "s1_ecs_v091_unboxed", "s1_ecs_v091_aux", "s1_ecs_v091_gen_dense",
  "s1_ecs_v091_cabi_p1", "s1_ecs_v091_cabi_p2", "s1_ecs_v091_cabi_p34",
];
const Z14_GAP_REDEFS = [
  ["s1_argc", "s1_rtk_argc"], ["s1_flush_stdout", "s1_rtk_flush_stdout"],
  ["s1_clock_now", "s1_rtk_clock_now"], ["s1_io_read_file", "s1_rtk_io_read_file"],
  ["s1_io_write_file", "s1_rtk_io_write_file"], ["s1_fs_file_exists", "s1_rtk_fs_file_exists"],
  ["s1_fs_read_file", "s1_rtk_fs_read_file"],
];
const Z15_BYTES_REDEFS = [
  ["s1_bytes_empty", "s1_rtk_bytes_empty"], ["s1_bytes_single", "s1_rtk_bytes_single"],
  ["s1_bytes_from_words", "s1_rtk_bytes_from_words"], ["s1_any_len", "s1_rtk_any_len"],
  ["s1_rat_gcd", "s1_rtk_rat_gcd"], ["s1_rat_new", "s1_rtk_rat_new"],
  ["s1_rat_neg", "s1_rtk_rat_neg"], ["s1_rat_add", "s1_rtk_rat_add"],
  ["s1_rat_sub", "s1_rtk_rat_sub"], ["s1_rat_mul", "s1_rtk_rat_mul"],
  ["s1_rat_div", "s1_rtk_rat_div"], ["s1_rat_cmp", "s1_rtk_rat_cmp"],
  ["s1_rat_to_f64", "s1_rtk_rat_to_f64"],
];
const REQUIRED_TAIL_SYMS = [
  "s1_bytes_empty", "s1_bytes_single",
  "s1_dl_open", "s1_dl_sym", "s1_dl_close", "s1_dl_last_error",
  "s1_zabi_call_init", "s1_zabi_call_backend_v1",
  "s1_arr_all", "s1_arr_any", "s1_arr_find", "s1_arr_map_rc", "s1_int_in_ranges",
  "s1_arr_sort_cmp", "s1_nat_key_cmp",
];
const DEF_TYPES = new Set(["T", "D", "R", "B", "W"]);
const EXPORT_C_FN_RE = /@export_c\(\s*"([^"]+)"\s*\)\s*(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s*)*(?:local\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\(/gm;
const TOP_DECL_RE = /^(?:local\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:\(|=|:)/gm;

function makeCompilerEnv() {
  const env = { ...process.env };
  if (strictCompilerEnv) {
    env.ZED_S1_VERIFY_LIVE_ZERO = "1";
    env.ZED_RT_STRICT = "1";
  } else {
    delete env.ZED_S1_VERIFY_LIVE_ZERO;
  }
  return env;
}

function run(cmd, cwd, env) {
  return new Promise((resolve, reject) => {
    execFile(cmd[0], cmd.slice(1), { cwd: cwd || undefined, env: env || undefined, maxBuffer: 64 * 1024 * 1024 }, (err, stdout, stderr) => {
      if (err) {
        reject(new Error(`command failed (${cmd.join(" ")}):\n${stdout || ""}\n${stderr || ""}`));
      } else {
        resolve(stdout || "");
      }
    });
  });
}

async function nmDefined(obj) {
  const out = await run(["nm", "-g", "--defined-only", obj]);
  const set = new Set();
  for (const line of out.split(/\r?\n/)) {
    const parts = line.trim().split(/\s+/);
    if (parts.length >= 3 && DEF_TYPES.has(parts[1])) set.add(parts[2]);
  }
  return set;
}

function bigIntToLittleEndianBytes(val) {
  if (val < 0n) throw new Error("negative packed ELF64 value");
  if (val === 0n) return Buffer.alloc(0);
  let hex = val.toString(16);
  if (hex.length % 2 !== 0) hex = "0" + hex;
  const buf = Buffer.from(hex, "hex");
  buf.reverse();
  return buf;
}

const compEnv = makeCompilerEnv();

async function emitPackedElf64(zedRel, fnName, exactLen, runnerZed, outObj) {
  const src = fs.readFileSync(path.join(repoRoot, zedRel), "utf8");
  fs.writeFileSync(runnerZed, `${src}\nmain() -> int = ${fnName}();\n`, "utf8");
  let out = "";
  const voOut = await new Promise((resolve) => {
    execFile(compiler, ["run", "--verified-only", runnerZed], { cwd: repoRoot, env: compEnv, maxBuffer: 64 * 1024 * 1024 }, (_err, stdout) => {
      resolve((stdout || "").trim());
    });
  });
  if (/(?:ok:\s*(?:main\(\)\s*=>\s*|run\s+result=)|^)(-?\d+)(?:\s+engine=\S+)?$/m.test(voOut)) {
    out = voOut;
  } else {
    out = (await run([compiler, "run", runnerZed], repoRoot, compEnv)).trim();
  }
  const mRes = out.match(/(?:ok:\s*(?:main\(\)\s*=>\s*|run\s+result=)|^)(-?\d+)(?:\s+engine=\S+)?$/m);
  if (!mRes) throw new Error(`unexpected pure-Zed emitter output for ${zedRel}: ${JSON.stringify(out)}`);
  const packedVal = BigInt(mRes[1]);
  const raw = bigIntToLittleEndianBytes(packedVal);
  if (raw.length < exactLen + 1 || raw[raw.length - 1] !== 1) {
    throw new Error(`${zedRel}: bad MSB sentinel or short output (${raw.length} < ${exactLen + 1})`);
  }
  fs.writeFileSync(outObj, raw.subarray(0, exactLen));
  const hdr = await run(["readelf", "-h", outObj]);
  for (const tok of ["ELF64", "REL (Relocatable file)", "X86-64"]) {
    if (!hdr.includes(tok)) throw new Error(`${outObj}: readelf -h missing ${JSON.stringify(tok)}`);
  }
}

function stripZedComments(src, stripStrings) {
  const out = [];
  let i = 0;
  const n = src.length;
  let blockDepth = 0;
  let inStr = false;
  while (i < n) {
    const ch = src[i];
    const nxt = i + 1 < n ? src[i + 1] : "";
    if (blockDepth > 0) {
      if (ch === "/" && nxt === "*") { blockDepth += 1; out.push("  "); i += 2; }
      else if (ch === "*" && nxt === "/") { blockDepth -= 1; out.push("  "); i += 2; }
      else { out.push(ch === "\n" ? "\n" : " "); i += 1; }
    } else if (inStr) {
      if (ch === "\\" && i + 1 < n) {
        out.push(stripStrings ? "  " : src.slice(i, i + 2));
        i += 2;
      } else if (ch === '"') {
        inStr = false;
        out.push('"');
        i += 1;
      } else {
        out.push(stripStrings ? (ch === "\n" ? "\n" : " ") : ch);
        i += 1;
      }
    } else if (ch === "/" && nxt === "/") {
      while (i < n && src[i] !== "\n") { out.push(" "); i += 1; }
    } else if (ch === "/" && nxt === "*") {
      blockDepth = 1; out.push("  "); i += 2;
    } else if (ch === '"') {
      inStr = true; out.push('"'); i += 1;
    } else {
      out.push(ch); i += 1;
    }
  }
  return out.join("");
}

function redefineDefinedElf64Syms(objPath, pairs) {
  if (pairs.length === 0) return true;
  const orig = fs.readFileSync(objPath);
  if (orig.length < 64 || orig[0] !== 0x7f || orig[1] !== 0x45 || orig[2] !== 0x4c || orig[3] !== 0x46) {
    return false;
  }
  const shoff = Number(orig.readBigUInt64LE(40));
  const shentsize = orig.readUInt16LE(58);
  const shnum = orig.readUInt16LE(60);
  let symIdx = -1;
  for (let i = 0; i < shnum; i++) {
    if (orig.readUInt32LE(shoff + i * shentsize + 4) === 2) { symIdx = i; break; }
  }
  if (symIdx < 0) return true;
  const symOff = Number(orig.readBigUInt64LE(shoff + symIdx * shentsize + 24));
  const symSz = Number(orig.readBigUInt64LE(shoff + symIdx * shentsize + 32));
  const strIdx = orig.readUInt32LE(shoff + symIdx * shentsize + 40);
  const strHdr = shoff + strIdx * shentsize;
  const strOff = Number(orig.readBigUInt64LE(strHdr + 24));
  const strSz = Number(orig.readBigUInt64LE(strHdr + 32));
  const renameMap = new Map(pairs);
  const strChunks = [orig.subarray(strOff, strOff + strSz)];
  let curStrLen = strSz;
  const newOffs = new Map();
  const out = Buffer.from(orig);
  let changed = false;
  for (let off = symOff; off + 24 <= symOff + symSz; off += 24) {
    const stShndx = out.readUInt16LE(off + 6);
    if (stShndx === 0) continue;
    const stName = out.readUInt32LE(off);
    let end = strOff + stName;
    while (end < strOff + strSz && orig[end] !== 0) end++;
    const nm = orig.toString("utf8", strOff + stName, end);
    const dst = renameMap.get(nm);
    if (!dst) continue;
    let dstOff = newOffs.get(dst);
    if (dstOff === undefined) {
      dstOff = curStrLen;
      const b = Buffer.from(dst + "\0", "utf8");
      strChunks.push(b);
      curStrLen += b.length;
      newOffs.set(dst, dstOff);
    }
    out.writeUInt32LE(dstOff, off);
    changed = true;
  }
  if (!changed) return true;
  const newStr = Buffer.concat(strChunks);
  const newStrOff = out.length;
  out.writeBigUInt64LE(BigInt(newStrOff), strHdr + 24);
  out.writeBigUInt64LE(BigInt(newStr.length), strHdr + 32);
  fs.writeFileSync(objPath, Buffer.concat([out, newStr]));
  return true;
}

function discoverOptionalRuntimeUnits(dirPath) {
  if (!fs.existsSync(dirPath) || !fs.statSync(dirPath).isDirectory()) return [];
  const entries = fs.readdirSync(dirPath).filter((f) => f.endsWith(".zed")).sort();
  const out = [];
  for (const fname of entries) {
    const stem = fname.slice(0, -4);
    if (AUTO_DISCOVER_SKIP_SUFFIXES.some((suf) => stem.endsWith(suf))) continue;
    const full = path.join(dirPath, fname);
    if (!fs.statSync(full).isFile()) continue;
    const cleaned = stripZedComments(fs.readFileSync(full, "utf8"), true);
    if (/^[ \t]*main\s*\(/m.test(cleaned)) continue;
    out.push({ stem, fullPath: full });
  }
  return out;
}

function parseOwnDeclaredSymbols(zedSrc, redefs) {
  const cleaned = stripZedComments(zedSrc, false);
  const own = new Set();
  for (const m of cleaned.matchAll(EXPORT_C_FN_RE)) {
    own.add(m[1]);
    own.add(m[2]);
  }
  for (const m of cleaned.matchAll(TOP_DECL_RE)) {
    own.add(m[1]);
  }
  for (const [oldS, newS] of redefs) {
    own.add(oldS);
    own.add(newS);
  }
  return own;
}

async function runPool(tasks, concurrency) {
  const results = new Array(tasks.length);
  let next = 0;
  async function worker() {
    while (true) {
      const idx = next++;
      if (idx >= tasks.length) return;
      results[idx] = await tasks[idx]();
    }
  }
  await Promise.all(Array.from({ length: Math.min(concurrency, tasks.length || 1) }, worker));
  return results;
}

(async () => {
  const objDir = path.join(workDir, "merged_objs");
  fs.mkdirSync(objDir, { recursive: true });
  const isFile = (p) => fs.existsSync(p) && fs.statSync(p).isFile();
  const isDir = (p) => fs.existsSync(p) && fs.statSync(p).isDirectory();
  const gapDiscovered = discoverOptionalRuntimeUnits(gapDir);
  const ecsPresent = isDir(ecsDir) ? ECS_UNITS.filter((u) => isFile(path.join(ecsDir, `${u}.zed`))) : [];
  const tailDiscovered = discoverOptionalRuntimeUnits(tailDir);
  const hasTailBytes = tailDiscovered.some((u) => u.stem === "s1_tail_bytes_abi");

  let vgSlabSrc = null;
  if (valgrindSlab) {
    const abiDir = path.join(repoRoot, "zed/prelude/rt_exports_s1_abi");
    const vgStage = path.join(workDir, "vg_slab_stage");
    fs.mkdirSync(vgStage, { recursive: true });
    for (const fname of ["zed.manifest", "s1_abi_slab_rc.zed", "s1_abi_slab_aux.zed", "s1_abi_slab_pool.zed", "s1_abi_slab_tls.zed", "s1_abi_stack_guard.zed", "s1_abi_graph_pin.zed", "s1_abi_heap_probe.zed", "s1_abi_map_sort_idx.zed"]) {
      fs.copyFileSync(path.join(abiDir, fname), path.join(vgStage, fname));
    }
    fs.copyFileSync(path.join(abiDir, "s1_vg_slab_enabled.zed"), path.join(vgStage, "s1_abi_slab_hooks.zed"));
    vgSlabSrc = path.resolve(vgStage, "s1_abi_slab_rc.zed");
  }

  const jobs = [];
  for (const [oname, zrel, locM, baseRedefs, locEx] of Z20A_UNITS) {
    let redefs = [...baseRedefs];
    if (oname === "z14_coll_clo_io.o" && gapDiscovered.length > 0) {
      const seen = new Set(redefs.map((p) => p[0]));
      redefs = [...redefs, ...Z14_GAP_REDEFS.filter((p) => !seen.has(p[0]))];
    } else if (oname === "z15_num_bytes_any.o" && hasTailBytes) {
      const seen = new Set(redefs.map((p) => p[0]));
      redefs = [...redefs, ...Z15_BYTES_REDEFS.filter((p) => !seen.has(p[0]))];
    }
    const srcPath = oname === "z13_slab_rc.o" && vgSlabSrc ? vgSlabSrc : path.join(repoRoot, zrel);
    jobs.push([oname, srcPath, locM, redefs, locEx]);
  }
  for (const u of gapDiscovered) {
    const redefs = u.stem === "s1_gap_misc" ? [["s1_box_pair_taglist", "s1_z20b_box_pair_taglist"]] : [];
    jobs.push([`z20d_gap_${u.stem}.o`, u.fullPath, true, redefs, []]);
  }
  for (const u of ecsPresent) {
    jobs.push([`z17_${u}.o`, path.join(ecsDir, `${u}.zed`), true, [], []]);
  }
  for (const u of tailDiscovered) {
    jobs.push([`z20d_tail_${u.stem}.o`, u.fullPath, true, [], []]);
  }

  const RAW_I64_RT_UNITS = new Set([
    "z13_slab_rc.o", "z20d_gap_s1_gap_map_borrow.o", "z20d_gap_s1_gap_par_pool.o",
  ]);

  async function compileOne([oname, zpath, locMangled, redefs, locExact]) {
    const outO = path.join(objDir, oname);
    const unitEnv = RAW_I64_RT_UNITS.has(oname) ? { ...compEnv, ZED_RT_RAW_I64: "1" } : compEnv;
    if (emitMode === "build-emit-obj") {
      await run([compiler, "build", "--emit-obj", zpath, "-o", outO], repoRoot, unitEnv);
    } else {
      await run([compiler, "emit-obj", zpath, outO], repoRoot, unitEnv);
    }
    const hdr = await run(["readelf", "-h", outO]);
    for (const tok of ["ELF64", "REL (Relocatable file)", "X86-64"]) {
      if (!hdr.includes(tok)) throw new Error(`${outO}: readelf -h missing ${JSON.stringify(tok)}`);
    }
    const defs = await nmDefined(outO);
    const zedSrc = fs.readFileSync(zpath, "utf8");
    const redefMap = new Map();
    for (const [oldS, newS] of redefs) {
      if (oldS !== newS && !redefMap.has(oldS)) redefMap.set(oldS, newS);
    }
    if (oname.startsWith("z14_") || oname.startsWith("z15_")) {
      const rtkFnRe = /(?:@export_c\(\s*"([^"]+)"\s*\)\s*(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s*)*)?(?:local\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)/gm;
      let rm;
      while ((rm = rtkFnRe.exec(zedSrc)) !== null) {
        if (!rm[3].includes("RtkMem")) continue;
        const sym = rm[1] || rm[2];
        if (sym.startsWith("s1_") && !sym.startsWith("s1_rtk_") && !sym.startsWith("s1_coll_") && !redefMap.has(sym)) {
          redefMap.set(sym, `s1_rtk_${sym.slice(3)}`);
        }
      }
    }
    const locExactSet = new Set(locExact);
    const entryRedefs = [];
    const entryLocalize = new Set();
    const postEntryDefs = new Set(defs);
    const entrySyms = [...defs].filter((s) => s.startsWith("zed$entry$")).sort();
    if (entrySyms.length > 0) {
      const cleaned = stripZedComments(zedSrc, false);
      const ecMap = new Map();
      for (const m of cleaned.matchAll(EXPORT_C_FN_RE)) ecMap.set(m[2], m[1]);
      const claimed = new Set(defs);
      for (const sym of entrySyms) {
        const fn = sym.slice("zed$entry$".length);
        if (!fn || fn.includes("$")) {
          entryLocalize.add(sym);
          continue;
        }
        const bare = ecMap.get(fn) || fn;
        if (defs.has(bare) || defs.has(fn) || locExactSet.has(fn) || locExactSet.has(bare)) {
          entryLocalize.add(sym);
          continue;
        }
        const target = redefMap.has(bare) ? redefMap.get(bare) : redefMap.has(fn) ? redefMap.get(fn) : bare;
        if (claimed.has(target)) {
          entryLocalize.add(sym);
          continue;
        }
        entryRedefs.push([sym, target]);
        claimed.add(target);
        postEntryDefs.delete(sym);
        postEntryDefs.add(target);
      }
    } else {
      const cleaned = stripZedComments(zedSrc, false);
      for (const m of cleaned.matchAll(EXPORT_C_FN_RE)) {
        const expName = m[1];
        const fnName = m[2];
        if (expName !== fnName && defs.has(fnName) && !defs.has(expName) && !redefMap.has(fnName)) {
          redefMap.set(fnName, redefMap.get(expName) || expName);
        }
      }
    }

    const toLoc = new Set();
    for (const s of [...locExactSet, ...entryLocalize]) {
      if (postEntryDefs.has(s)) toLoc.add(s);
    }
    for (const s of postEntryDefs) {
      if (s.includes("$") || s.startsWith("__s1_clo_")) toLoc.add(s);
    }
    if (locMangled) {
      const ownDeclared = parseOwnDeclaredSymbols(zedSrc, redefs);
      for (const s of postEntryDefs) {
        if (s.includes("__") && !s.startsWith("__rt_")) toLoc.add(s);
        if (!ownDeclared.has(s) && s !== "_start" && s !== "main") toLoc.add(s);
      }
    }
    if (entryRedefs.length > 0) {
      const ocEnt = ["objcopy"];
      for (const [oldS, newS] of entryRedefs) ocEnt.push("--redefine-sym", `${oldS}=${newS}`);
      ocEnt.push(outO);
      await run(ocEnt);
    }
    if (toLoc.size > 0) {
      const lf = path.join(objDir, `${oname}.localize`);
      fs.writeFileSync(lf, [...toLoc].sort().join("\n") + "\n", "utf8");
      await run(["objcopy", `--localize-symbols=${lf}`, outO]);
    }
    const bareRedefs = [...redefMap.entries()].filter(([oldS]) => postEntryDefs.has(oldS) && !toLoc.has(oldS));
    if (bareRedefs.length > 0) {
      redefineDefinedElf64Syms(outO, bareRedefs);
    }
    if (
      oname === "z13_slab_rc.o" ||
      oname === "z20a_bigint_abi.o" ||
      oname === "z20a_bigint_bit_abi.o" ||
      oname === "z20d_gap_s1_gap_map_borrow.o" ||
      oname === "z20d_gap_s1_gap_par_pool.o"
    ) {
      const uOut = await run(["nm", "-u", outO]);
      if (uOut.split(/\r?\n/).some((ln) => ln.trim().split(/\s+/).pop() === "g_s1_bigint_active")) {
        await run(["objcopy", "--redefine-sym", "g_s1_bigint_active=g_s1_bigint_zero", outO]);
      }
    }
    return oname;
  }

  const ttyRel = "zed/selfhost/stage1_driver/zero_shim_cli/zero_shim_tty_elf_emit.zed";
  const mTty = fs.readFileSync(path.join(repoRoot, ttyRel), "utf8").match(/TTY_RT_OBJ_BYTES\s*=\s*(\d+)\s*;/);
  if (!mTty) throw new Error(`missing TTY_RT_OBJ_BYTES in ${ttyRel}`);
  const stubsRel = "zed/prelude/rt_unified_pure/rt_unified_elf_stubs.zed";
  const stubsTxt = fs.readFileSync(path.join(repoRoot, stubsRel), "utf8");
  const lens = {};
  for (const cn of ["Z20A_PRIMS_OBJ_BYTES", "Z20A_START_OBJ_BYTES", "Z20A_TRAMP_OBJ_BYTES"]) {
    const ml = stubsTxt.match(new RegExp(`${cn}\\s*=\\s*(\\d+)\\s*;`));
    if (!ml) throw new Error(`missing ${cn} in ${stubsRel}`);
    lens[cn] = Number(ml[1]);
  }

  const ttyO = path.join(objDir, "z16_tty_linux_x64.o");
  const primsO = path.join(objDir, "z20a_prims.o");
  const trampO = path.join(objDir, "z20a_bi_trampolines.o");
  const vgReqO = path.join(objDir, "z20a_vg_client_req.o");

  const tasks = [
    ...jobs.map((spec) => () => compileOne(spec)),
    async () => {
      await emitPackedElf64(ttyRel, "emit_tty_rt_obj_packed", Number(mTty[1]), path.join(workDir, "run_tty.zed"), ttyO);
      const ttyLoc = path.join(objDir, "z16_tty_linux_x64.o.localize");
      fs.writeFileSync(ttyLoc, Z16_TTY_LOCALIZE_STUBS.join("\n") + "\n", "utf8");
      await run(["objcopy", `--localize-symbols=${ttyLoc}`, ttyO]);
      return null;
    },
    () => emitPackedElf64(stubsRel, "emit_z20a_prims_obj_packed", lens.Z20A_PRIMS_OBJ_BYTES, path.join(workDir, "run_prims.zed"), primsO).then(() => null),
    () => emitPackedElf64(stubsRel, "emit_z20a_tramp_obj_packed", lens.Z20A_TRAMP_OBJ_BYTES, path.join(workDir, "run_tramp.zed"), trampO).then(() => null),
    () => emitPackedElf64(stubsRel, "emit_z20a_start_obj_packed", lens.Z20A_START_OBJ_BYTES, path.join(workDir, "run_start.zed"), startO).then(() => null),
  ];
  if (valgrindSlab) {
    const vgRel = "zed/prelude/rt_exports_s1_abi/s1_vg_client_req_elf.zed";
    const mVg = fs.readFileSync(path.join(repoRoot, vgRel), "utf8").match(/VG_CLIENT_REQ_OBJ_BYTES\s*=\s*(\d+)\s*;/);
    if (!mVg) throw new Error(`missing VG_CLIENT_REQ_OBJ_BYTES in ${vgRel}`);
    tasks.push(() => emitPackedElf64(vgRel, "emit_vg_client_req_obj_packed", Number(mVg[1]), path.join(workDir, "run_vg_req.zed"), vgReqO).then(() => null));
  }

  const maxWorkers = requestedJobs > 0 ? requestedJobs : Math.min(8, (os.cpus() || []).length || 4);
  const res = await runPool(tasks, maxWorkers);
  const compiledMembers = res.slice(0, jobs.length);
  const rtCtxO = path.join(objDir, "z20d_rt_ctx.o");
  const sgStubO = path.join(objDir, "z20d_stack_guard_stub.o");
  await run(
    ["bash", "-c", 'ZED_BUILD_RELEASE_SOURCE_ONLY=1 source "$1" && emit_zabi_rt_ctx_v1_obj "x86_64-linux" "$2" && emit_stack_guard_stub_obj "x86_64-linux" "$3"', "_", path.join(repoRoot, "scripts/build_pure_zed_release.sh"), rtCtxO, sgStubO],
    repoRoot,
  );
  const allMembers = [...compiledMembers, path.basename(ttyO), path.basename(primsO), path.basename(trampO), path.basename(rtCtxO), path.basename(sgStubO)];
  if (valgrindSlab) allMembers.push(path.basename(vgReqO));

  await run(["ar", "rcs", finalAr, ...allMembers], objDir);
  const mergedDefs = await nmDefined(finalAr);
  for (const wrapSym of ["__wrap___rt_sys_mmap", "__wrap___rt_sys_munmap"]) {
    if (!mergedDefs.has(wrapSym)) {
      throw new Error(`merged pure-Zed archive missing required slab interposition symbol: ${wrapSym}`);
    }
  }
  if (tailDiscovered.length > 0) {
    const missTail = REQUIRED_TAIL_SYMS.filter((s) => !mergedDefs.has(s));
    if (missTail.length > 0) {
      throw new Error(`merged pure-Zed archive missing required rt_exports_s1_tail exports: ${JSON.stringify(missTail)}`);
    }
  }
  console.log(
    `==> Built unified pure-Zed archive (${path.basename(finalAr)}): base=${Z20A_UNITS.length + 3} + gap=${gapDiscovered.length} ` +
      `+ ecs=${ecsPresent.length} + tail=${tailDiscovered.length}${valgrindSlab ? " + vg=1" : ""} = ${allMembers.length} members ` +
      `(${mergedDefs.size} globals, ${fs.statSync(finalAr).size} bytes)`,
  );
})().catch((err) => {
  console.error(err.message || err);
  process.exit(1);
});
NODE
  then
    die "failed to build unified pure-Zed ${archive_basename} + zed_start.o"
  fi

  audit_pure_rt_archive_and_start "$final_ar" "$start_o" "x86_64-linux" 0 "$valgrind_slab" >&2

  mkdir -p "$rt_dir"
  cp "$final_ar" "${rt_dir}/${archive_basename}"
  cp "$start_o" "${rt_dir}/zed_start.o"
  chmod 0644 "${rt_dir}/${archive_basename}" "${rt_dir}/zed_start.o"
  cleanup_wasi_stage "$_CLEANUP_PURE_RT_WORK"
  _CLEANUP_PURE_RT_WORK=""

  [ ! -e "${norm_stage_dir}/bin/lib" ] || die "forbidden bin/lib directory present in ${norm_stage_dir}"
  [ -s "${rt_dir}/${archive_basename}" ] || die "failed to stage ${rt_dir}/${archive_basename}"
  [ -s "${rt_dir}/zed_start.o" ] || die "failed to stage ${rt_dir}/zed_start.o"
  echo "==> Staged pure-Zed zero-C-shim runtime bundle: ${rt_dir}/{${archive_basename},zed_start.o}" >&2
}

emit_boot_obj() {
  local compiler_bin="$1"
  local target_id="$2"
  local out_obj="$3"
  local hermetic="${4:-0}"
  local emit_mode="${5:-emit-obj}"
  local boot_main_path="${6:-$BOOT_MAIN}"
  local host_tgt
  host_tgt="$(detect_host_target_id)"

  local -a emit_args=()
  case "$emit_mode" in
    emit-obj)
      if [ "$target_id" = "$host_tgt" ] || [ "$hermetic" = "1" ]; then
        emit_args=(emit-obj "$boot_main_path" "$out_obj")
      else
        emit_args=(emit-obj --target "$target_id" "$boot_main_path" "$out_obj")
      fi
      ;;
    emit-obj-target)
      emit_args=(emit-obj --target "$target_id" "$boot_main_path" "$out_obj")
      ;;
    build-emit-obj)
      if [ "$target_id" = "$host_tgt" ] || [ "$hermetic" = "1" ]; then
        emit_args=(build --emit-obj "$boot_main_path" -o "$out_obj")
      else
        emit_args=(build --emit-obj --target "$target_id" "$boot_main_path" -o "$out_obj")
      fi
      ;;
    build-emit-obj-target)
      emit_args=(build --emit-obj --target "$target_id" "$boot_main_path" -o "$out_obj")
      ;;
    build-target-obj)
      emit_args=(build --target "$target_id" "$boot_main_path" -o "$out_obj")
      ;;
    emit-arm64)
      emit_args=(emit-arm64 "$boot_main_path" "$out_obj")
      ;;
    emit-riscv64)
      emit_args=(emit-riscv64 "$boot_main_path" "$out_obj")
      ;;
    *)
      die "unknown emit_mode: $emit_mode"
      ;;
  esac

  local boot_jobs="${ZED_JOBS:-${jobs:-8}}"
  if [ "$hermetic" = "1" ]; then
    env -i PATH=/nonexistent ${ZED_LIBZED_DIR:+ZED_LIBZED_DIR="$ZED_LIBZED_DIR"} ZED_JOBS="$boot_jobs" ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$compiler_bin" "${emit_args[@]}"
  else
    ZED_JOBS="$boot_jobs" ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$compiler_bin" "${emit_args[@]}"
  fi
}

link_or_copy_entry() {
  local src="$1"
  local dst="$2"
  local err=""
  if err="$(ln -s "$src" "$dst" 2>&1)"; then
    return 0
  fi
  echo "warning: symlink failed (${src} -> ${dst}: ${err}); falling back to cp -R" >&2
  cp -R "$src" "$dst"
}

verify_cli_version_output() {
  local tool_bin="$1"
  local expected_ver="$2"
  local runner_cmd="${3:-}"
  local out=""
  if [ -n "$runner_cmd" ]; then
    # shellcheck disable=SC2086
    out="$(ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "$tool_bin" --version | tr -d '\r\n')"
  else
    out="$(ZED_S1_VERIFY_LIVE_ZERO=1 "$tool_bin" --version | tr -d '\r\n')"
  fi
  echo "  [version] $(basename "$tool_bin"): ${out}"
  case "$out" in
    *" ${expected_ver}"|*" ${expected_ver} "*) return 0 ;;
    *)
      die "$(basename "$tool_bin") --version printed '${out}', which does not match expected tag version '${expected_ver}'"
      ;;
  esac
}

verify_multicall_versions() {
  local bin_dir="$1"
  local expected_ver="$2"
  local runner_cmd="${3:-}"
  local ext="${4:-}"
  local tool zedc_bin ver_json mcp_init lsp_req lsp_init
  for tool in zedc zedi zedsh; do
    verify_cli_version_output "${bin_dir}/${tool}${ext}" "$expected_ver" "$runner_cmd"
  done
  if [ -e "${bin_dir}/zedc-cross${ext}" ]; then
    verify_cli_version_output "${bin_dir}/zedc-cross${ext}" "$expected_ver" "$runner_cmd"
  fi
  zedc_bin="${bin_dir}/zedc${ext}"
  lsp_req='{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}'
  local framed_req lsp_rc=0
  framed_req="$(printf 'Content-Length: %d\r\n\r\n%s' "${#lsp_req}" "$lsp_req")"
  if [ -n "$runner_cmd" ]; then
    # shellcheck disable=SC2086
    ver_json="$(ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "$zedc_bin" version --json | tr -d '\r\n')"
    # shellcheck disable=SC2086
    mcp_init="$(printf '%s\n' "$lsp_req" | ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "$zedc_bin" mcp --once | tr -d '\r\n' || true)"
    if [ -z "$mcp_init" ]; then
      # shellcheck disable=SC2086
      mcp_init="$(printf '%s' "$framed_req" | ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "$zedc_bin" mcp --once | tr -d '\r\n' || true)"
    fi
    set +e
    # shellcheck disable=SC2086
    lsp_init="$(printf '%s' "$framed_req" | ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "$zedc_bin" lsp --once 2>&1 | tr -d '\r\n')"
    lsp_rc=$?
    set -e
  else
    ver_json="$(ZED_S1_VERIFY_LIVE_ZERO=1 "$zedc_bin" version --json | tr -d '\r\n')"
    mcp_init="$(printf '%s\n' "$lsp_req" | ZED_S1_VERIFY_LIVE_ZERO=1 "$zedc_bin" mcp --once | tr -d '\r\n' || true)"
    if [ -z "$mcp_init" ]; then
      mcp_init="$(printf '%s' "$framed_req" | ZED_S1_VERIFY_LIVE_ZERO=1 "$zedc_bin" mcp --once | tr -d '\r\n' || true)"
    fi
    set +e
    lsp_init="$(printf '%s' "$framed_req" | ZED_S1_VERIFY_LIVE_ZERO=1 "$zedc_bin" lsp --once 2>&1 | tr -d '\r\n')"
    lsp_rc=$?
    set -e
  fi
  if ! printf '%s\n' "$ver_json" | grep -Fq "\"version\":\"${expected_ver}\""; then
    die "zedc version --json printed '${ver_json}', which does not match expected tag version '${expected_ver}'"
  fi
  if ! printf '%s\n' "$mcp_init" | grep -Fq "\"serverInfo\":{\"name\":\"zedc-mcp\",\"version\":\"${expected_ver}\"}"; then
    die "zedc mcp initialize printed '${mcp_init}', which does not match expected tag version '${expected_ver}'"
  fi
  if [ "$lsp_rc" -eq 0 ]; then
    if ! printf '%s\n' "$lsp_init" | grep -Fq "\"serverInfo\":{\"name\":\"zedc-lsp\",\"version\":\"${expected_ver}\"}"; then
      die "zedc lsp initialize printed '${lsp_init}', which does not match expected tag version '${expected_ver}'"
    fi
    echo "  [version] zedc version --json, lsp & mcp initialize: ${expected_ver}"
  elif printf '%s\n' "$lsp_init" | grep -Fq "subcommand 'lsp' is not available in host-only"; then
    echo "  [version] zedc version --json & mcp initialize: ${expected_ver} (slim bins/zedc_host omits standalone lsp)"
  else
    die "zedc lsp initialize failed (rc=${lsp_rc}): '${lsp_init}'"
  fi
}

verify_stage1_commit_output() {
  local tool_bin="$1"
  local expected_commit="$2"
  local runner_cmd="${3:-}"
  local ver_out ver_json
  if [ -n "$runner_cmd" ]; then
    # shellcheck disable=SC2086
    ver_out="$(ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "$tool_bin" version | tr -d '\r\n')"
    # shellcheck disable=SC2086
    ver_json="$(ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "$tool_bin" version --json | tr -d '\r\n')"
  else
    ver_out="$(ZED_S1_VERIFY_LIVE_ZERO=1 "$tool_bin" version | tr -d '\r\n')"
    ver_json="$(ZED_S1_VERIFY_LIVE_ZERO=1 "$tool_bin" version --json | tr -d '\r\n')"
  fi
  echo "  [commit] $(basename "$tool_bin") version: ${ver_out}"
  if ! printf '%s\n' "$ver_out" | grep -Fq "commit ${expected_commit}"; then
    die "$(basename "$tool_bin") version printed '${ver_out}', which does not contain expected build commit '${expected_commit}'"
  fi
  if ! printf '%s\n' "$ver_json" | grep -Fq "\"commit\":\"${expected_commit}\""; then
    die "$(basename "$tool_bin") version --json printed '${ver_json}', which does not contain expected build commit '${expected_commit}'"
  fi
}

infer_expected_ver_from_bin_dir() {
  local bin_dir="${1%/}"
  local parent_name tag_cand
  parent_name="$(basename "$(dirname "$bin_dir")")"
  case "$parent_name" in
    zedpl-v*-*-*|zedpl-[0-9]*-*-*)
      tag_cand="${parent_name#zedpl-}"
      tag_cand="${tag_cand%-*-*}"
      if [ -n "$tag_cand" ] && printf '%s' "${tag_cand#v}" | grep -Eq '^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?(\+[0-9A-Za-z.-]+)?$'; then
        printf '%s\n' "${tag_cand#v}"
      fi
      ;;
  esac
}

infer_target_from_bin_dir() {
  local bin_dir="${1%/}"
  local runner_cmd="${2:-}"
  local parent_name
  if [ -n "$runner_cmd" ]; then
    case "$runner_cmd" in
      *qemu-riscv64*) printf 'riscv64-linux\n'; return 0 ;;
    esac
  fi
  parent_name="$(basename "$(dirname "$bin_dir")")"
  case "$parent_name" in
    *-x86_64-linux) printf 'x86_64-linux\n' ;;
    *-aarch64-linux) printf 'aarch64-linux\n' ;;
    *-riscv64-linux) printf 'riscv64-linux\n' ;;
    *-x86_64-macos) printf 'x86_64-macos\n' ;;
    *-aarch64-macos) printf 'aarch64-macos\n' ;;
    *-x86_64-windows) printf 'x86_64-windows\n' ;;
    *-aarch64-windows) printf 'aarch64-windows\n' ;;
    *) detect_host_target_id ;;
  esac
}

detect_cpu_jobs() {
  if [ -n "${ZED_TEST_JOBS:-}" ]; then
    printf '%s\n' "$ZED_TEST_JOBS"
  elif command -v nproc >/dev/null 2>&1; then
    nproc
  elif command -v sysctl >/dev/null 2>&1 && sysctl -n hw.ncpu >/dev/null 2>&1; then
    sysctl -n hw.ncpu
  else
    printf '4\n'
  fi
}

stamp_staged_host_profile_and_backend() {
  local target_id="$1"
  local stage_zedc_full="$2"
  local stage_bins="$3"
  local profile_var="" emit_import="" emit_call="" is_x64_opt="false" elf_mach=""

  case "$target_id" in
    x86_64-linux) return 0 ;;
    aarch64-linux)
      profile_var="#aarch64Linux"
      emit_import="import stage1_driver.arm64_elf64_emit.{emit_units_arm64_elf64};"
      emit_call="emit_units_arm64_elf64(all_fns, opt, exts, rd)"
      elf_mach="183"
      ;;
    riscv64-linux)
      profile_var=""
      emit_import="import stage1_driver.riscv64_elf64_emit.{emit_units_riscv64_elf64};"
      emit_call="emit_units_riscv64_elf64(all_fns, opt, exts, rd)"
      elf_mach="243"
      ;;
    x86_64-macos)
      profile_var="#x86_64Macos"
      emit_import="import stage1_driver.target_obj_router.{route_ir_to_target_obj};"
      emit_call="route_ir_to_target_obj(#x64MacosMacho, all_fns, opt, exts, rd)"
      is_x64_opt="true"
      ;;
    aarch64-macos)
      profile_var="#aarch64Macos"
      emit_import="import stage1_driver.target_obj_router_emit.{emit_arm64_macho64_units};"
      emit_call="emit_arm64_macho64_units(all_fns, opt, exts, rd)"
      ;;
    x86_64-windows)
      profile_var="#x86_64Windows"
      emit_import="import stage1_driver.target_obj_router.{route_ir_to_target_obj};"
      emit_call="route_ir_to_target_obj(#x64WindowsCoff, all_fns, opt, exts, rd)"
      is_x64_opt="false"
      ;;
    aarch64-windows)
      profile_var="#aarch64Windows"
      emit_import="import stage1_driver.target_obj_router_emit.{emit_arm64_coff64_units};"
      emit_call="emit_arm64_coff64_units(all_fns, opt, exts, rd)"
      ;;
    wasm32-wasi|wasm32-wasip1|wasm32-standalone|wasm32)
      profile_var="#wasm32"
      ;;
    *) return 0 ;;
  esac

  if [ -n "$profile_var" ] && [ -f "$REPO_ROOT/zed/selfhost/zedc_full/host_only_dispatch.zed" ]; then
    rm -f "$stage_zedc_full/host_only_dispatch.zed"
    cp "$REPO_ROOT/zed/selfhost/zedc_full/host_only_dispatch.zed" "$stage_zedc_full/host_only_dispatch.zed"
    sed -i.bak "s|^compiled_host_profile() -> HostProfile = #x86_64Linux;|compiled_host_profile() -> HostProfile = ${profile_var};|" \
      "$stage_zedc_full/host_only_dispatch.zed"
    rm -f "$stage_zedc_full/host_only_dispatch.zed.bak"
  fi

  if [ "$target_id" != "x86_64-linux" ] && [ -f "$REPO_ROOT/zed/selfhost/zedc_full/ws_eval_jit_x64.zed" ]; then
    rm -f "$stage_zedc_full/ws_eval_jit_x64.zed"
    cp "$REPO_ROOT/zed/selfhost/zedc_full/ws_eval_jit_x64.zed" "$stage_zedc_full/ws_eval_jit_x64.zed"
    sed -i.bak "s|^local jit_x64_host_supported() -> bool = true;|local jit_x64_host_supported() -> bool = false;|" \
      "$stage_zedc_full/ws_eval_jit_x64.zed"
    rm -f "$stage_zedc_full/ws_eval_jit_x64.zed.bak"
  fi

  if [ -z "$emit_import" ]; then
    return 0
  fi

  if [ -d "$stage_bins/zedc_host" ] && [ -f "$REPO_ROOT/zed/selfhost/bins/zedc_host/host_x64_emit.zed" ]; then
    rm -f "$stage_bins/zedc_host/host_x64_emit.zed"
    cat > "$stage_bins/zedc_host/host_x64_emit.zed" <<EOF
//! Staged single-target host backend for ${target_id} (100% statically tree-shaken).

PortCaps = [];

import bytes_util.{si};
import ir.{IrFunc};
import opt.lowzir_peep.bool_dag_synth.{bool_dag_build_table};
import opt.lowzir_peep.string_hash_inline.{RodataStrEntry};
import stage1_driver.check_infer_v4_ext.{v4_optimize_workspace};
import stage1_driver.closure_plan.{FnRefPlan, plan_workspace_closures};
import stage1_driver.compiler_lower_par.{emit_all_fnref_thunks_par_flat};
import stage1_driver.compiler_static_gate as csg;
import stage1_driver.ir_opt_lowzir_canon.{optimize_lowzir_canon_fn_no_outline};
import stage1_driver.ir_opt_pipeline.{optimize_workspace_full_for_target_jobs};
import stage1_driver.ir_opt_pipeline_par.{plan_ir_funcs_for_jobs, run_par_ir_fn_transform_plan};
import stage1_driver.ir_opt_v4_inline_batch.{fast_opt_workspace_tier};
import stage1_driver.ir_opt_wave_l3_peep.{optimize_wave_l3_peep_with_table, wave_l3_peep_config_default};
import stage1_driver.lower_cli_args.{maybe_wrap_cli_main_ir};
import stage1_driver.lower_expr.{lower_closure_to_ir_full_ws};
import stage1_driver.lower_frames.{ExtPool, PendingClosure, UnitView, ext_pool_intern, ext_pool_new};
import stage1_driver.lower_main_exit.{check_entry_main_ret_type};
import stage1_driver.mod_graph.{WorkspaceEnv, build_workspace_env};
import stage1_driver.rodata.{RodataPool, rodata_pool_new};
import stage1_driver.s1_incr_cache.{IncrCacheStats, cache_resolve_jobs};
import stage1_driver.s1_incr_cache_io as cio;
import stage1_driver.types.{CheckSummary, CompileErr, FnSig, compile_err_message};
${emit_import}

local struct DrainOut { irs: [IrFunc], pres: [int], exts: ExtPool, rd: RodataPool }

local drain_wave_seq(
    ws: WorkspaceEnv, uviews: [UnitView], wave: [PendingClosure],
    irs0: [IrFunc], pres0: [int], exts0: ExtPool, rd0: RodataPool,
) -> ([IrFunc], [int], [PendingClosure], ExtPool, RodataPool) | CompileErr {
    st = loop k {
        initial .irs = irs0; initial .pres = pres0; initial .nxt: [PendingClosure] = [];
        initial .exts = exts0; initial .rd = rd0; initial .err: CompileErr | #none = #none;
        while k < wave.len && .err is #none;
        pc = wave[k];
        match csg.validate_pending_closure(ws, pc) {
            #err(e) -> { .err' = #err(e); },
            (unit, cs) -> match lower_closure_to_ir_full_ws(
                unit.arena, unit.it, unit.scope, pc, uviews, .exts, .rd,
            ) {
                #err(e) -> { .err' = #err(e); },
                out -> {
                    (.irs', .pres') = (
                        .irs.set(pc.sym_idx, out.irf) else #outOfBounds -> @sentinel .irs,
                        si(.pres, pc.sym_idx, 1),
                    );
                    (.exts', .rd', .nxt') = (out.exts, out.rd, csg.push_pending_closures(.nxt, out.closures));
                },
            },
        };
    };
    match st.err { #err(e) -> #err(e), #none -> (st.irs, st.pres, st.nxt, st.exts, st.rd) }
}

local drain_pending_closures(
    ws: WorkspaceEnv, uviews: [UnitView], irs0: [IrFunc], pres0: [int],
    q0: [PendingClosure], exts0: ExtPool, rd0: RodataPool,
) -> DrainOut | CompileErr {
    st = loop {
        initial .irs = irs0; initial .pres = pres0; initial .wave = q0;
        initial .exts = exts0; initial .rd = rd0; initial .err: CompileErr | #none = #none;
        while .wave.len > 0 && .err is #none;
        match csg.lower_closure_wave_par_flat(ws, uviews, .wave, .irs, .pres, .exts, .rd) {
            #err(e) -> { .err' = #err(e); },
            (irs1, pres1, nxt, ex1, rd1) -> { (.irs', .pres', .wave', .exts', .rd') = (irs1, pres1, nxt, ex1, rd1); },
            #useSeq -> match drain_wave_seq(ws, uviews, .wave, .irs, .pres, .exts, .rd) {
                #err(e) -> { .err' = #err(e); },
                (irs1, pres1, nxt, ex1, rd1) -> { (.irs', .pres', .wave', .exts', .rd') = (irs1, pres1, nxt, ex1, rd1); },
            },
        };
    };
    match st.err { #err(e) -> #err(e), #none -> DrainOut(irs: st.irs, pres: st.pres, exts: st.exts, rd: st.rd) }
}

local emit_all_fnref_thunks(
    ws: WorkspaceEnv, fnrefs: [FnRefPlan], irs0: [IrFunc], pres0: [int], exts0: ExtPool, rd0: RodataPool,
) -> DrainOut | CompileErr = match emit_all_fnref_thunks_par_flat(ws, fnrefs, irs0, pres0, exts0, rd0) {
    #err(e) -> #err(e),
    (irs, pres, exts, rd) -> DrainOut(irs:, pres:, exts:, rd:),
};

lower_host_workspace_fns(ws0: WorkspaceEnv) -> ([FnSig], [IrFunc], ExtPool, RodataPool) | CompileErr {
    orig_fc = ws0.fns.len;
    plan = plan_workspace_closures(ws0);
    match csg.lower_workspace_user_fns_flat(plan.ws, orig_fc, ext_pool_new(), rodata_pool_new()) {
        #err(e) -> #err(e),
        uf -> match drain_pending_closures(uf.ws, uf.uviews, uf.irs, uf.pres, uf.queue, uf.exts, uf.rd) {
            #err(e) -> #err(e),
            dr -> match emit_all_fnref_thunks(uf.ws, plan.fnrefs, dr.irs, dr.pres, dr.exts, dr.rd) {
                #err(e) -> #err(e),
                tk -> match csg.verify_ordered_irs_flat(uf.ws.fns, orig_fc, tk.irs, tk.pres) {
                    #err(e) -> #err(e),
                    ordered -> match maybe_wrap_cli_main_ir(uf.ws, uf.ws.fns, ordered, tk.exts, tk.rd) {
                        #err(e) -> #err(e),
                        (fns2, irs2, exts2, rd2) -> {
                            fc2 = fns2.len;
                            e1 = if exts2.by_name.contains("s1_arr_get_unchecked") {
                                ext_pool_intern(exts2, fc2, "s1_arr_get_unchecked_borrowed")[0]
                            } else { exts2 };
                            e2 = if e1.by_name.contains("s1_arr_get_checked") {
                                ext_pool_intern(e1, fc2, "s1_arr_get_checked_borrowed")[0]
                            } else { e1 };
                            (fns2, irs2, e2, rd2)
                        },
                    },
                },
            },
        },
    }
}

local rodata_entries_from_pool(rd: RodataPool) -> [RodataStrEntry] {
    ks = rd.str_offs.keys();
    raw = loop i {
        initial .out: [RodataStrEntry] = [];
        while i < ks.len;
        k = ks[i];
        .out' = match rd.str_offs.get(k) {
            #notFound -> .out,
            off -> .out.push(RodataStrEntry(rodata_id: off, text: k, safe_8b_read: true)),
        };
    }.out;
    raw.sortWith((a, b) -> if a.rodata_id < b.rodata_id then -1 else if a.rodata_id > b.rodata_id then 1 else 0)
}

local opt_host_l2_l3_par(s2: [IrFunc], en: [Utf8String], rd: RodataPool, jobs: int) -> [IrFunc] {
    fc = s2.len;
    plan = plan_ir_funcs_for_jobs(s2, jobs);
    cfg = wave_l3_peep_config_default() with { rodata_strs = rodata_entries_from_pool(rd) };
    bdt = bool_dag_build_table();
    run_par_ir_fn_transform_plan(
        s2, plan,
        (fi: int, f0: IrFunc) -> {
            f1 = optimize_lowzir_canon_fn_no_outline(f0, fc, en)[0];
            (optimize_wave_l3_peep_with_table(f1, fc, en, cfg, bdt)[0], fi * 0, 0, 0, 0)
        },
    )[0]
}

local compile_native_target_core(
    sources: Map(Utf8String, Utf8String), entry_name: Utf8String,
    jobs_in: int, opt_tier: int, exe_mode: bool,
) -> ([int[0..=255]], IncrCacheStats) | CompileErr {
    jobs = if jobs_in > 0 then jobs_in else cache_resolve_jobs();
    match build_workspace_env(sources, entry_name) {
        #err(e) -> #err(e),
        ws -> match (if exe_mode then check_entry_main_ret_type(ws) else #ok) {
            #err(e) -> #err(e),
            #ok -> match csg.run_workspace_static_checks(ws) {
                #err(e) -> #err(e),
                #ok -> match lower_host_workspace_fns(ws) {
                    #err(e) -> #err(e),
                    (all_fns, irs, exts, rd) -> {
                        opt = if opt_tier <= 1 {
                            fast_opt_workspace_tier(irs, exts, opt_tier)
                        } else {
                            s1 = optimize_workspace_full_for_target_jobs(all_fns, irs, exts, ${is_x64_opt}, jobs);
                            s2 = v4_optimize_workspace(all_fns, s1, exts);
                            opt_host_l2_l3_par(s2, exts.names, rd, jobs)
                        };
                        match ${emit_call} {
                            #err(e) -> #err(e),
                            bs -> (bs, cio.IncrCacheStats(hits: 0, misses: 0, corrupt_recompiled: 0, bypassed: true, ws_fast_hit: false)),
                        }
                    },
                },
            },
        },
    }
}

compile_host_x64_elf64_at_root(
    sources: Map(Utf8String, Utf8String), entry_name: Utf8String, _zfc_root: Utf8String,
    jobs_in: int, opt_tier: int,
) -> ([int[0..=255]], IncrCacheStats) | CompileErr = compile_native_target_core(sources, entry_name, jobs_in, opt_tier, false);

compile_host_x64_exe_elf64_at_root(
    sources: Map(Utf8String, Utf8String), entry_name: Utf8String, _zfc_root: Utf8String,
    jobs_in: int, opt_tier: int,
) -> ([int[0..=255]], IncrCacheStats) | CompileErr = compile_native_target_core(sources, entry_name, jobs_in, opt_tier, true);

compile_host_x64_elf64_obj(
    sources: Map(Utf8String, Utf8String), entry_name: Utf8String, _no_cache: bool,
    jobs_in: int, opt_tier: int,
) -> #ok([int[0..=255]]) | #err(Utf8String) = match compile_native_target_core(sources, entry_name, jobs_in, opt_tier, false) {
    #err(d) -> #err(compile_err_message(#err(d))),
    (bs, _) -> #ok(bs),
};

compile_host_x64_exe_elf64_obj(
    sources: Map(Utf8String, Utf8String), entry_name: Utf8String, _no_cache: bool,
    jobs_in: int, opt_tier: int,
) -> #ok([int[0..=255]]) | #err(Utf8String) = match compile_native_target_core(sources, entry_name, jobs_in, opt_tier, true) {
    #err(d) -> #err(compile_err_message(#err(d))),
    (bs, _) -> #ok(bs),
};

validate_host_checked_ir(ws: WorkspaceEnv, all_fns: [FnSig], irs: [IrFunc]) -> CheckSummary
    | CompileErr = csg.validate_checked_ir_par(ws, all_fns, irs);

check_host_stage1_ir_ws(ws: WorkspaceEnv) -> CheckSummary | CompileErr =
    match csg.run_workspace_static_checks(ws) {
        #err(e) -> #err(e),
        #ok -> match lower_host_workspace_fns(ws) {
            #err(e) -> #err(e),
            (all_fns, irs, _, _) -> validate_host_checked_ir(ws, all_fns, irs),
        },
    };

check_host_stage1_ir(sources: Map(Utf8String, Utf8String), entry_name: Utf8String) -> CheckSummary
    | CompileErr = match build_workspace_env(sources, entry_name) {
    #err(e) -> #err(e),
    ws -> check_host_stage1_ir_ws(ws),
};
EOF
  fi

  if [ -n "$elf_mach" ] && [ -f "$REPO_ROOT/zed/selfhost/bins/zedc_host/host_link_aux.zed" ]; then
    rm -f "$stage_bins/zedc_host/host_link_aux.zed"
    cp "$REPO_ROOT/zed/selfhost/bins/zedc_host/host_link_aux.zed" "$stage_bins/zedc_host/host_link_aux.zed"
    sed -i.bak "s|zsle.audit_zero_shim_linked_elf64(bytes)|zsle.audit_zero_shim_linked_elf64_for_machine(bytes, ${elf_mach})|" \
      "$stage_bins/zedc_host/host_link_aux.zed"
    rm -f "$stage_bins/zedc_host/host_link_aux.zed.bak"
  elif [ -z "$elf_mach" ] && [ -f "$REPO_ROOT/zed/selfhost/bins/zedc_host/host_build_run.zed" ]; then
    rm -f "$stage_bins/zedc_host/host_build_run.zed"
    cp "$REPO_ROOT/zed/selfhost/bins/zedc_host/host_build_run.zed" "$stage_bins/zedc_host/host_build_run.zed"
    case "$target_id" in
      x86_64-windows|aarch64-windows)
        sed -i.bak 's|^local host_run_is_windows() -> bool = false;|local host_run_is_windows() -> bool = true;|' \
          "$stage_bins/zedc_host/host_build_run.zed"
        rm -f "$stage_bins/zedc_host/host_build_run.zed.bak"
        if [ -f "$REPO_ROOT/zed/selfhost/bins/zedc_host/host_test_run.zed" ]; then
          rm -f "$stage_bins/zedc_host/host_test_run.zed"
          cp "$REPO_ROOT/zed/selfhost/bins/zedc_host/host_test_run.zed" "$stage_bins/zedc_host/host_test_run.zed"
          sed -i.bak 's|^local host_test_is_windows() -> bool = false;|local host_test_is_windows() -> bool = true;|' \
            "$stage_bins/zedc_host/host_test_run.zed"
          rm -f "$stage_bins/zedc_host/host_test_run.zed.bak"
        fi
        ;;
    esac
    node - "$stage_bins/zedc_host/host_build_run.zed" "$target_id" <<'NODE'
const fs = require("node:fs");
const [file, tgt] = process.argv.slice(2);
let txt = fs.readFileSync(file, "utf8");
txt = txt.replace(
  'import bins.zedc_host.host_link_aux as aux;',
  'import bins.zedc_cross.cross_link_rt_io.{link_cross_exe_with_staged_rt};\nimport bins.zedc_host.host_link_aux as aux;',
);
const re = /(?:local )?link_host_x64_exe\(opts: HostBuildOpts, obj_bytes: \[int\[0\.\.=255\]\], raw_argv: \[Str\]\) -> HostCliOut \{[\s\S]*?\n\}/;
if (!re.test(txt)) { console.error("failed to patch link_host_x64_exe"); process.exit(1); }
const repl = `link_host_x64_exe(opts: HostBuildOpts, obj_bytes: [int[0..=255]], _raw_argv: [Str]) -> HostCliOut {
    _ = hio.host_os_mkdir_parents(opts.out_path);
    match link_cross_exe_with_staged_rt("${tgt}", obj_bytes, "org.zedpl.app") {
        #err(d) -> host_out_fail(HB_ERR, "error: " ++ compile_err_message(#err(d)) ++ "\\n"),
        eb -> if opts.size_budget > 0 && eb.len > opts.size_budget {
            host_out_fail(HB_ERR, "error: emitted binary exceeds --max-size-bytes\\n")
        } else {
            match hio.host_os_write_bin_atomic(opts.out_path, eb) {
                #err(wm) -> host_out_fail(HB_ERR, "error: " ++ wm ++ "\\n"),
                #ok -> {
                    _ = hio.host_os_chmod_exec(opts.out_path);
                    emit_ok_msg(opts, "ok: built " ++ span_int_to_dec(eb.len) ++ " bytes to " ++ opts.out_path ++ "\\n")
                },
            }
        },
    }
}`;
txt = txt.replace(re, repl);
fs.writeFileSync(file, txt, "utf8");
NODE
  fi
}

stage_versioned_source_tree() {
  local tag_name="$1"
  local parent_dir="$2"
  local commit_stamp="${3:-$(resolve_build_commit)}"
  local target_id="${4:-x86_64-linux}"
  local stage_root="$parent_dir/src_stage"
  local stage_zed="$stage_root/zed"
  local stage_selfhost="$stage_zed/selfhost"
  local stage_bins="$stage_selfhost/bins"
  local stage_zedc="$stage_selfhost/zedc"
  local stage_zedc_full="$stage_selfhost/zedc_full"
  local stage_s1="$stage_selfhost/stage1_driver"
  local entry sub_entry base

  rm -rf "$stage_root"
  mkdir -p "$stage_bins" "$stage_zedc" "$stage_zedc_full" "$stage_s1"

  shopt -s nullglob
  for entry in "$REPO_ROOT/zed"/*; do
    base="$(basename "$entry")"
    [ "$base" = "selfhost" ] && continue
    link_or_copy_entry "$entry" "$stage_zed/$base"
  done
  for entry in "$REPO_ROOT/zed/selfhost"/*; do
    base="$(basename "$entry")"
    case "$base" in
      bins|zedc|zedc_full|stage1_driver) continue ;;
    esac
    link_or_copy_entry "$entry" "$stage_selfhost/$base"
  done
  if [ -d "$REPO_ROOT/zed/selfhost/bins" ]; then
    for entry in "$REPO_ROOT/zed/selfhost/bins"/*; do
      base="$(basename "$entry")"
      if [ -d "$entry" ]; then
        mkdir -p "$stage_bins/$base"
        for sub_entry in "$entry"/*; do
          link_or_copy_entry "$sub_entry" "$stage_bins/$base/$(basename "$sub_entry")"
        done
      else
        link_or_copy_entry "$entry" "$stage_bins/$base"
      fi
    done
  fi
  for entry in "$REPO_ROOT/zed/selfhost/zedc_full"/*; do
    base="$(basename "$entry")"
    [ "$base" = "cli_parse_flags.zed" ] && continue
    link_or_copy_entry "$entry" "$stage_zedc_full/$base"
  done
  for entry in "$REPO_ROOT/zed/selfhost/stage1_driver"/*; do
    base="$(basename "$entry")"
    [ "$base" = "cli_targets.zed" ] && continue
    link_or_copy_entry "$entry" "$stage_s1/$base"
  done
  for entry in "$REPO_ROOT/zed/selfhost/zedc"/*; do
    base="$(basename "$entry")"
    [ "$base" = "version_info.zed" ] && continue
    link_or_copy_entry "$entry" "$stage_zedc/$base"
  done
  shopt -u nullglob

  cp "$VERSION_INFO_ZED" "$stage_zedc/version_info.zed"
  sync_tool_version "$tag_name" "$stage_zedc/version_info.zed"
  if [ -f "$CLI_TARGETS_ZED" ]; then
    cp "$CLI_TARGETS_ZED" "$stage_s1/cli_targets.zed"
    sync_build_commit "$commit_stamp" "$stage_s1/cli_targets.zed"
  fi
  if [ -f "$CLI_PARSE_FLAGS_ZED" ]; then
    cp "$CLI_PARSE_FLAGS_ZED" "$stage_zedc_full/cli_parse_flags.zed"
    sync_zedc_full_build_commit "$commit_stamp" "$stage_zedc_full/cli_parse_flags.zed"
  fi
  stamp_staged_host_profile_and_backend "$target_id" "$stage_zedc_full" "$stage_bins"
  printf '%s\n' "$stage_root"
}

verify_standalone_four_binaries() {
  local bin_dir="$1"
  local target_id="$2"
  local ext="" tool bpath
  if is_windows_target "$target_id"; then ext=".exe"; fi
  for tool in zedc zedc-cross zedi zedsh; do
    bpath="${bin_dir}/${tool}${ext}"
    [ -f "$bpath" ] || die "missing standalone binary: ${bpath}"
    [ ! -L "$bpath" ] || die "standalone binary must not be a symlink: ${bpath}"
    [ -s "$bpath" ] || die "empty standalone binary: ${bpath}"
    if ! is_windows_target "$target_id"; then
      [ -x "$bpath" ] || die "standalone binary is not executable: ${bpath}"
    fi
  done
}

verify_standalone_help_isolation() {
  local bin_dir="$1"
  local runner_cmd="${2:-}"
  local ext="${3:-}"
  local zedc_h cross_h zedi_h zedsh_h
  if [ -n "$runner_cmd" ]; then
    # shellcheck disable=SC2086
    zedc_h="$(ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "${bin_dir}/zedc${ext}" --help)"
    # shellcheck disable=SC2086
    cross_h="$(ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "${bin_dir}/zedc-cross${ext}" --help)"
    # shellcheck disable=SC2086
    zedi_h="$(ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "${bin_dir}/zedi${ext}" --help)"
    # shellcheck disable=SC2086
    zedsh_h="$(ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "${bin_dir}/zedsh${ext}" --help)"
  else
    zedc_h="$(ZED_S1_VERIFY_LIVE_ZERO=1 "${bin_dir}/zedc${ext}" --help)"
    cross_h="$(ZED_S1_VERIFY_LIVE_ZERO=1 "${bin_dir}/zedc-cross${ext}" --help)"
    zedi_h="$(ZED_S1_VERIFY_LIVE_ZERO=1 "${bin_dir}/zedi${ext}" --help)"
    zedsh_h="$(ZED_S1_VERIFY_LIVE_ZERO=1 "${bin_dir}/zedsh${ext}" --help)"
  fi
  if printf '%s\n' "$zedc_h" | grep -Fq -- "--target"; then
    die "zedc --help must NOT advertise --target"
  fi
  if printf '%s\n' "$zedc_h" | grep -Fq -- "--list-backends"; then
    die "zedc --help must NOT advertise --list-backends"
  fi
  if ! printf '%s\n' "$cross_h" | grep -Fq -- "--target" \
    || ! printf '%s\n' "$cross_h" | grep -Fq -- "--list-backends"; then
    die "zedc-cross --help must advertise --target and --list-backends"
  fi
  if ! printf '%s\n' "$zedi_h" | grep -Fq -- "-e, --eval" \
    || printf '%s\n' "$zedi_h" | grep -Fq -- "--target"; then
    die "zedi --help must advertise -e, --eval and omit --target"
  fi
  if ! printf '%s\n' "$zedsh_h" | grep -Fq -- "-c <CODE>" \
    || printf '%s\n' "$zedsh_h" | grep -Fq -- "--target"; then
    die "zedsh --help must advertise -c <CODE> and omit --target"
  fi
  echo "  [help] verified distinct 4-binary CLI option sets (zedc, zedc-cross, zedi, zedsh)"
}

write_zabi_backend_stub_c() {
  local stem="$1"
  local target_id="$2"
  local out_c="$3"
  local isa_id os_id hash_hex hash_bytes i
  isa_id="$(zabi_isa_id_for_target "$target_id")"
  os_id="$(zabi_os_id_for_target "$target_id")"
  hash_hex="$(sha256_str "zabi_v1:${stem}:${target_id}")"
  hash_bytes=""
  for i in 0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62; do
    hash_bytes="${hash_bytes}0x${hash_hex:$i:2}u, "
  done

  cat > "$out_c" <<EOF
#include <stdint.h>
#include <stddef.h>

#if defined(_WIN32)
#define ZED_ZABI_EXPORT __declspec(dllexport)
#else
#define ZED_ZABI_EXPORT __attribute__((visibility("default")))
#endif

static const char zed_zabi_internal_stem[] = "${stem}";

/* Immutable 96-byte ZABI v1 header (80 bytes) + .zed_abi magic trailer (16 bytes). */
ZED_ZABI_EXPORT const uint8_t __zed_zabi_v1_manifest[96] = {
    0x5Au, 0x41u, 0x42u, 0x49u, 0x00u, 0x01u, 0x00u, 0x00u, /* magic: ZABI\\0\\1\\0\\0 */
    0x01u, 0x00u,                                           /* abi_major = 1 */
    0x00u, 0x00u,                                           /* abi_minor = 0 */
    ${isa_id}u, 0x00u,                                      /* isa_id */
    ${os_id}u, 0x00u,                                       /* os_id */
    0x01u, 0x00u,                                           /* rc_layout_version = 1 */
    0x09u, 0x00u,                                           /* flags = PIE | DETERMINISTIC */
    0x50u, 0x00u, 0x00u, 0x00u,                             /* header_size = 80 */
    0x50u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, /* symtab_offset = 80 */
    0x00u, 0x00u, 0x00u, 0x00u,                             /* symtab_count = 0 */
    0x00u, 0x00u, 0x00u, 0x00u,                             /* reserved = 0 */
    0x60u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, /* image_size = 96 */
    ${hash_bytes}
    0x5Au, 0x41u, 0x42u, 0x49u, 0x00u, 0x00u, 0x00u, 0x00u, /* .zed_abi magic trailer */
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u
};

ZED_ZABI_EXPORT int32_t __zed_zabi_v1_init(void *rt_ctx) {
    return (rt_ctx != NULL && zed_zabi_internal_stem[0] != '\\0') ? 0 : -1;
}
EOF
}

build_backend_dynlib_cc_fallback() {
  local cc_bin="$1"
  local target_id="$2"
  local stem="$3"
  local stub_dir="$4"
  local out_dir="$5"
  local dylib_ext lib_file stub_c out_lib
  dylib_ext="$(dylib_ext_for_target "$target_id")"
  lib_file="${stem}${dylib_ext}"
  stub_c="${stub_dir}/${stem}.c"
  out_lib="${out_dir}/${lib_file}"

  write_zabi_backend_stub_c "$stem" "$target_id" "$stub_c"
  if is_macos_target "$target_id"; then
    "$cc_bin" -O2 -g0 -shared -fPIC -fvisibility=hidden -fno-strict-aliasing \
      -Wl,-install_name,"@rpath/${lib_file}" "$stub_c" -o "$out_lib"
    chmod 0755 "$out_lib"
  elif is_windows_target "$target_id"; then
    "$cc_bin" -O2 -g0 -shared -fPIC -fvisibility=hidden -fno-strict-aliasing -s \
      "$stub_c" -o "$out_lib"
  else
    "$cc_bin" -O2 -g0 -shared -fPIC -fvisibility=hidden -fno-strict-aliasing \
      -Wl,--build-id=none -Wl,-soname,"${lib_file}" -s "$stub_c" -o "$out_lib"
    chmod 0755 "$out_lib"
  fi
}

emit_wasm_zabi_dylib_module() {
  local stem="$1"
  local out_wasm="$2"
  command -v node >/dev/null 2>&1 || die "node is required to emit ZABI v1 .wasm backend modules"
  node - "$stem" "$out_wasm" <<'NODE'
const crypto = require("node:crypto");
const fs = require("node:fs");

const [stem, outPath] = process.argv.slice(2);

function uleb(n) {
  const out = [];
  do {
    let b = n & 0x7f;
    n >>>= 7;
    if (n) b |= 0x80;
    out.push(b);
  } while (n);
  return Buffer.from(out);
}

function wsec(secId, body) {
  return Buffer.concat([Buffer.from([secId]), uleb(body.length), body]);
}

function wnm(s) {
  const b = Buffer.from(s, "utf8");
  return Buffer.concat([uleb(b.length), b]);
}

const digest = crypto.createHash("sha256").update(`zabi_v1:${stem}:wasm32-wasi`, "utf8").digest();
const hdr1 = Buffer.alloc(12);
hdr1.writeUInt16LE(1, 0);
hdr1.writeUInt16LE(0, 2);
hdr1.writeUInt16LE(4, 4);
hdr1.writeUInt16LE(4, 6);
hdr1.writeUInt16LE(1, 8);
hdr1.writeUInt16LE(9, 10);
const hdr2 = Buffer.alloc(28);
hdr2.writeUInt32LE(80, 0);
hdr2.writeBigUInt64LE(80n, 4);
hdr2.writeUInt32LE(0, 12);
hdr2.writeUInt32LE(0, 16);
hdr2.writeBigUInt64LE(96n, 20);
const manifest = Buffer.concat([
  Buffer.from([0x5a, 0x41, 0x42, 0x49, 0x00, 0x01, 0x00, 0x00]),
  hdr1,
  hdr2,
  digest,
  Buffer.from("ZABI", "utf8"),
  Buffer.alloc(12),
]);
if (manifest.length !== 96) {
  throw new Error(`manifest length mismatch: ${manifest.length}`);
}

const typeBody = Buffer.from([2, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 0, 1, 0x7f]);
const funcBody = Buffer.from([2, 0, 1]);
const memBody = Buffer.from([1, 0, 1]);
const expBody = Buffer.concat([
  uleb(3),
  wnm("memory"), Buffer.from([2, 0]),
  wnm("__zed_zabi_v1_init"), Buffer.from([0, 0]),
  wnm("__zed_zabi_v1_manifest"), Buffer.from([0, 1]),
]);
const fn0 = Buffer.from([0, 0x20, 0, 0x45, 0x04, 0x7f, 0x41, 0x7f, 0x05, 0x41, 0, 0x0b, 0x0b]);
const fn1 = Buffer.from([0, 0x41, 0x80, 0x08, 0x0b]);
const codeBody = Buffer.concat([uleb(2), uleb(fn0.length), fn0, uleb(fn1.length), fn1]);
const dataBody = Buffer.concat([Buffer.from([1, 0, 0x41, 0x80, 0x08, 0x0b]), uleb(manifest.length), manifest]);
const customBody = Buffer.concat([wnm("zed_abi"), manifest]);

const wasm = Buffer.concat([
  Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]),
  wsec(1, typeBody),
  wsec(3, funcBody),
  wsec(5, memBody),
  wsec(7, expBody),
  wsec(10, codeBody),
  wsec(11, dataBody),
  wsec(0, customBody),
]);
fs.writeFileSync(outPath, wasm);
NODE
  chmod 0644 "$out_wasm"
  if command -v wasm-validate >/dev/null 2>&1; then
    wasm-validate "$out_wasm"
  fi
}

verify_canonical_backends_staged() {
  local backends_dir="$1"
  local dylib_ext="$2"
  local stem f count=0
  for stem in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}" "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
    f="${backends_dir}/${stem}${dylib_ext}"
    [ -s "$f" ] || die "missing or empty canonical backend/OS dylib: ${f}"
    count=$((count + 1))
  done
  [ "$count" -eq 12 ] || die "expected 12 canonical backend/OS dylibs in ${backends_dir}, found ${count}"
}

stage_backend_dynlibs_bundle() {
  local stage_dir="$1"
  local target_id="$2"
  local cc_bin="${3:-}"
  local build_dir="$4"
  local tag_name="${5:-}"
  local compiler_bin="${6:-}"
  local zero_c_shim="${7:-0}"
  local allow_c_plugins="${8:-0}"
  local pure_zed_plugins="${9:-0}"
  local ld_bin="${10:-}"
  local dylib_ext norm_stage_dir backends_dir stub_dir stem
  if [ "$zero_c_shim" -eq 1 ] && ! is_wasi_target "$target_id"; then
    if [ "$allow_c_plugins" -eq 1 ]; then
      die "C-template backend plugin compilation has been removed; all 12 backend/OS plugins compile directly from pure-Zed sources via --pure-zed-plugins"
    fi
    echo "==> Building 12 pure-Zed ZABI v1 backend/OS plugins (${target_id}, 0 C compiler invocations) via scripts/build_backend_dynlibs.sh --zero-c-shim..." >&2
  fi
  norm_stage_dir="$stage_dir"
  while [ "$norm_stage_dir" != "/" ] && [ "${norm_stage_dir%/}" != "$norm_stage_dir" ]; do
    norm_stage_dir="${norm_stage_dir%/}"
  done
  [ -n "$norm_stage_dir" ] || norm_stage_dir="/"
  case "$norm_stage_dir" in
    bin|./bin|*/bin)
      die "refusing to stage backend dynlibs under bin/lib/zed/backends (pass release prefix, not bin/: ${stage_dir})"
      ;;
  esac
  dylib_ext="$(dylib_ext_for_target "$target_id")"
  backends_dir="${norm_stage_dir}/lib/zed/backends"
  stub_dir="${build_dir}/backend_dynlibs_src"
  mkdir -p "$backends_dir" "$stub_dir"

  if [ -f "$BUILD_BACKEND_DYNLIBS_SCRIPT" ] \
    && { ! is_wasi_target "$target_id" || grep -q -- '--format' "$BUILD_BACKEND_DYNLIBS_SCRIPT"; }; then
    local bd_format bd_arch
    bd_format="$(backend_dynlib_format_for_target "$target_id")"
    bd_arch="$(backend_dynlib_arch_for_target "$target_id")"
    echo "==> Building 12 canonical backend/OS dylibs (${target_id}, format=${bd_format}, arch=${bd_arch}) via scripts/build_backend_dynlibs.sh..." >&2
    local -a bd_args=(--out-dir "$norm_stage_dir" --format "$bd_format")
    if [ "$bd_arch" != "auto" ] && grep -q -- '--arch' "$BUILD_BACKEND_DYNLIBS_SCRIPT"; then
      bd_args+=(--arch "$bd_arch")
    fi
    if [ "$pure_zed_plugins" -eq 1 ] || { [ "$zero_c_shim" -eq 1 ] && is_wasi_target "$target_id"; }; then
      bd_args+=(--zero-c-shim)
      if [ -n "$ld_bin" ] && ! is_wasi_target "$target_id"; then
        bd_args+=(--ld "$ld_bin")
      fi
    elif [ -n "$cc_bin" ] && grep -q -- '--cc' "$BUILD_BACKEND_DYNLIBS_SCRIPT"; then
      bd_args+=(--cc "$cc_bin")
    fi
    if [ -n "$compiler_bin" ] && grep -q -- '--compiler' "$BUILD_BACKEND_DYNLIBS_SCRIPT"; then
      bd_args+=(--compiler "$compiler_bin")
    fi
    if [ -n "$tag_name" ] && grep -q -- '--tag' "$BUILD_BACKEND_DYNLIBS_SCRIPT"; then
      bd_args+=(--tag "$tag_name")
    fi
    local bd_path="$PATH"
    local real_clang=""
    if [ "$bd_format" = "macho" ] && [ "$(uname -s 2>/dev/null || echo Linux)" != "Darwin" ] \
      && real_clang="$(command -v clang 2>/dev/null)"; then
      # Upstream Clang enables -fstack-protector by default for *-apple-darwin targets even
      # under -ffreestanding; inject -fno-stack-protector so freestanding ld64.lld -dylib links
      # cleanly without libSystem ___stack_chk_{fail,guard}.
      local wrap_dir="${stub_dir}/macho_clang_wrap"
      mkdir -p "$wrap_dir"
      cat > "${wrap_dir}/clang" <<'EOF'
#!/usr/bin/env sh
exec "$ZED_REAL_CLANG_FOR_MACHO_DYNLIB" -fno-stack-protector "$@"
EOF
      chmod 0755 "${wrap_dir}/clang"
      bd_path="${wrap_dir}:${PATH}"
    fi
    PATH="$bd_path" \
    ZED_REAL_CLANG_FOR_MACHO_DYNLIB="$real_clang" \
    ZED_TARGET="$target_id" \
    ZED_BACKENDS_OUT_DIR="$backends_dir" \
    ZED_COMPILER="$compiler_bin" \
    CC="$cc_bin" \
      bash "$BUILD_BACKEND_DYNLIBS_SCRIPT" "${bd_args[@]}" >&2
  elif is_wasi_target "$target_id"; then
    echo "==> Staging 12 canonical ZABI v1 .wasm backend/OS modules into ${backends_dir}..." >&2
    for stem in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}" "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
      emit_wasm_zabi_dylib_module "$stem" "${backends_dir}/${stem}.wasm"
    done
  else
    [ -n "$cc_bin" ] || cc_bin="$(pick_c_compiler "" "$target_id")"
    echo "==> Building 12 canonical backend/OS dylibs (${target_id}) via ${cc_bin} -shared -fPIC -fvisibility=hidden..." >&2
    for stem in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}" "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
      build_backend_dynlib_cc_fallback "$cc_bin" "$target_id" "$stem" "$stub_dir" "$backends_dir"
    done
  fi

  [ ! -e "${norm_stage_dir}/bin/lib" ] || die "forbidden bin/lib directory present in ${norm_stage_dir}"
  verify_canonical_backends_staged "$backends_dir" "$dylib_ext"
  echo "==> Staged 12 canonical backend/OS dylibs (${target_id}): ${backends_dir}/libzed_{be,os}_*${dylib_ext}" >&2
}

dir_has_files_with_ext() {
  local dir="$1"
  local ext="$2"
  [ -d "$dir" ] || return 1
  find "$dir" -type f -name "*${ext}" -print -quit 2>/dev/null | grep -q .
}

resolve_libzed_src_dir() {
  local explicit_src="${1:-}"
  local explicit_root="${2:-}"
  if [ -n "$explicit_src" ]; then
    dir_has_files_with_ext "$explicit_src" ".zed" || die "--libzed-src-dir contains no .zed files: ${explicit_src}"
    (cd "$explicit_src" && pwd -P)
    return 0
  fi
  local cand
  for cand in \
    "${explicit_root:+${explicit_root}/src}" \
    "$explicit_root" \
    "${ZED_LIBZED_DIR:+${ZED_LIBZED_DIR}/src}" \
    "${ZED_LIBZED_DIR:-}" \
    "${REPO_ROOT}/../libzed/src" \
    "${REPO_ROOT}/zed/lib"; do
    [ -n "$cand" ] || continue
    if dir_has_files_with_ext "$cand" ".zed"; then
      (cd "$cand" && pwd -P)
      return 0
    fi
  done
  return 1
}

synthesize_libzed_zir_tree() {
  local src_dir="$1"
  local zir_dir="$2"
  local target_id="$3"
  local expected_ver="$4"
  local compiler_bin="${5:-${ZED_EMIT_ZIR_BIN:-}}"
  rm -rf "$zir_dir"
  mkdir -p "$zir_dir"
  if [ -n "$compiler_bin" ] && [ -x "$compiler_bin" ] && "$compiler_bin" emit-zir --help >/dev/null 2>&1; then
    local f rel zir_rel out_f mod_name emitted_cnt=0
    local -a zed_files=()
    local -a non_test_files=()
    while IFS= read -r f; do
      [ -n "$f" ] || continue
      zed_files+=("$f")
      rel="${f#"${src_dir%/}/"}"
      case "$rel" in
        tests/*|*/tests/*|*_test.zed|*_tests.zed) ;;
        *) non_test_files+=("$f") ;;
      esac
    done < <(find "$src_dir" -type f -name '*.zed' | LC_ALL=C sort)
    local -a chosen_files=()
    if [ "${#non_test_files[@]}" -gt 0 ]; then
      chosen_files=("${non_test_files[@]}")
    else
      chosen_files=("${zed_files[@]}")
    fi
    [ "${#chosen_files[@]}" -gt 0 ] || die "synthesize_libzed_zir_tree: no .zed files in ${src_dir}"
    for f in "${chosen_files[@]}"; do
      rel="${f#"${src_dir%/}/"}"
      zir_rel="${rel%.zed}.zir"
      out_f="${zir_dir}/${zir_rel}"
      mkdir -p "$(dirname "$out_f")"
      mod_name="$(printf '%s' "${rel%.zed}" | tr '/' '.')"
      "$compiler_bin" emit-zir --module "$mod_name" "$f" "$out_f" >/dev/null \
        || die "synthesize_libzed_zir_tree: emit-zir failed for ${f}"
      chmod 0644 "$out_f"
      emitted_cnt=$((emitted_cnt + 1))
    done
    [ "$emitted_cnt" -gt 0 ] || die "synthesize_libzed_zir_tree: emitted 0 .zir files"
  else
    die "synthesize_libzed_zir_tree: real compiler binary with emit-zir is required (synthetic ZIR\0v1 fallback removed; pass compiler_bin or set ZED_EMIT_ZIR_BIN)"
  fi
  dir_has_files_with_ext "$zir_dir" ".zir" || die "failed to synthesize Tier 2 zir/ tree in ${zir_dir}"
}

emit_libzed_tier3_artifact() {
  local target_id="$1"
  local expected_ver="$2"
  local build_dir="$3"
  local out_lib="$4"
  local ld_override="${5:-}"
  local src_dir="${6:-}"
  local compiler_bin="${7:-${ZED_EMIT_ZIR_BIN:-}}"
  mkdir -p "$(dirname "$out_lib")"

  local entry_zed=""
  if [ -n "$src_dir" ]; then
    case "$target_id" in
      wasm32*)
        if [ -f "${src_dir}/lib_wasi.zed" ]; then
          entry_zed="${src_dir}/lib_wasi.zed"
        elif [ -f "${src_dir}/lib.zed" ]; then
          entry_zed="${src_dir}/lib.zed"
        fi
        ;;
      *)
        if [ -f "${src_dir}/lib.zed" ]; then
          entry_zed="${src_dir}/lib.zed"
        fi
        ;;
    esac
    if [ -z "$entry_zed" ]; then
      entry_zed="$(find "$src_dir" -type f -name '*.zed' ! -path '*/tests/*' ! -name '*_test.zed' ! -name '*_tests.zed' | LC_ALL=C sort | awk 'NR==1{p=$0} END{if(p!="") print p}')"
    fi
  fi
  [ -n "$entry_zed" ] && [ -f "$entry_zed" ] \
    || die "emit_libzed_tier3_artifact: missing libzed .zed entry under '${src_dir}' (Node/C99 stubs removed)"

  local dylib_builder="$compiler_bin"
  if [ -n "$compiler_bin" ]; then
    local sib_dir real_bin real_dir
    sib_dir="$(dirname "$compiler_bin")"
    real_bin="$(readlink -f "$compiler_bin" 2>/dev/null || printf '%s' "$compiler_bin")"
    real_dir="$(dirname "$real_bin")"
    if [ -x "${sib_dir}/zedc-cross" ]; then
      dylib_builder="${sib_dir}/zedc-cross"
    elif [ -x "${sib_dir}/zedc-cross.exe" ]; then
      dylib_builder="${sib_dir}/zedc-cross.exe"
    elif [ -x "${real_dir}/zedc-cross" ]; then
      dylib_builder="${real_dir}/zedc-cross"
    elif [ -x "${real_dir}/zedc-cross.exe" ]; then
      dylib_builder="${real_dir}/zedc-cross.exe"
    elif [ -x "${HOME}/.local/bin/zedc-cross" ]; then
      dylib_builder="${HOME}/.local/bin/zedc-cross"
    elif command -v zedc-cross >/dev/null 2>&1; then
      dylib_builder="$(command -v zedc-cross)"
    fi
  fi
  [ -n "$dylib_builder" ] && [ -x "$dylib_builder" ] \
    || die "emit_libzed_tier3_artifact: real pure-Zed compiler binary required to compile Tier 3 libzed for ${target_id} (Node/C99 stubs removed)"

  local target_args=(--target "$target_id")
  if ! "$dylib_builder" --help 2>/dev/null | grep -Fq -- "--target"; then
    target_args=()
  fi
  if [ -n "$ld_override" ]; then
    ZED_LD="$ld_override" "$dylib_builder" build --emit=dylib ${target_args[@]+"${target_args[@]}"} "$entry_zed" -o "$out_lib" \
      || die "emit_libzed_tier3_artifact: pure-Zed build --emit=dylib failed for ${target_id}"
  else
    "$dylib_builder" build --emit=dylib ${target_args[@]+"${target_args[@]}"} "$entry_zed" -o "$out_lib" \
      || die "emit_libzed_tier3_artifact: pure-Zed build --emit=dylib failed for ${target_id}"
  fi
  case "$target_id" in
    wasm32*) chmod 0644 "$out_lib" ;;
    *)       chmod 0755 "$out_lib" ;;
  esac
  [ -s "$out_lib" ] || die "failed to produce Tier 3 libzed artifact: ${out_lib}"
}

stage_libzed_3tier_bundle() {
  local stage_dir="$1"
  local target_id="$2"
  local tag_name="$3"
  local build_dir="$4"
  local libzed_dir="${5:-}"
  local explicit_src="${6:-}"
  local explicit_zir="${7:-}"
  local explicit_lib="${8:-}"
  local lib_subdir="${9:-lib}"
  local ld_override="${10:-}"
  local compiler_bin="${11:-${ZED_EMIT_ZIR_BIN:-}}"

  [ -f "$PACKAGE_LIBZED_3TIER_SCRIPT" ] || die "missing 3-tier libzed helper: ${PACKAGE_LIBZED_3TIER_SCRIPT}"
  local norm_stage_dir="$stage_dir"
  while [ "$norm_stage_dir" != "/" ] && [ "${norm_stage_dir%/}" != "$norm_stage_dir" ]; do
    norm_stage_dir="${norm_stage_dir%/}"
  done
  [ -n "$norm_stage_dir" ] || norm_stage_dir="/"
  assert_not_bin_lib_prefix "$norm_stage_dir"

  local expected_ver dylib_ext lib_name resolved_src resolved_zir resolved_lib sde
  expected_ver="$(validate_release_tag "$tag_name")"
  dylib_ext="$(dylib_ext_for_target "$target_id")"
  lib_name="libzed${dylib_ext}"
  sde="${SOURCE_DATE_EPOCH:-1767225600}"

  resolved_src="$(resolve_libzed_src_dir "$explicit_src" "$libzed_dir")" \
    || die "unable to locate libzed .zed sources (set ZED_LIBZED_DIR or pass --libzed-dir / --libzed-src-dir)"

  if [ -n "$explicit_zir" ]; then
    dir_has_files_with_ext "$explicit_zir" ".zir" || die "--libzed-zir-dir contains no .zir files: ${explicit_zir}"
    resolved_zir="$explicit_zir"
  elif [ -n "$libzed_dir" ] && dir_has_files_with_ext "${libzed_dir}/zir" ".zir"; then
    resolved_zir="${libzed_dir}/zir"
  elif [ -n "${ZED_LIBZED_DIR:-}" ] && dir_has_files_with_ext "${ZED_LIBZED_DIR}/zir" ".zir"; then
    resolved_zir="${ZED_LIBZED_DIR}/zir"
  else
    resolved_zir="${build_dir}/libzed_zir_${target_id}"
    synthesize_libzed_zir_tree "$resolved_src" "$resolved_zir" "$target_id" "$expected_ver" "$compiler_bin"
  fi

  if [ -n "$explicit_lib" ]; then
    [ -f "$explicit_lib" ] && [ ! -L "$explicit_lib" ] && [ -s "$explicit_lib" ] \
      || die "--libzed-lib-file must be a non-empty regular file: ${explicit_lib}"
    if [ "$(basename "$explicit_lib")" != "$lib_name" ]; then
      resolved_lib="${build_dir}/${lib_name}"
      cp "$explicit_lib" "$resolved_lib"
    else
      resolved_lib="$explicit_lib"
    fi
  elif [ -n "$libzed_dir" ] && [ -f "${libzed_dir}/${lib_name}" ] && [ ! -L "${libzed_dir}/${lib_name}" ] && [ -s "${libzed_dir}/${lib_name}" ]; then
    resolved_lib="${libzed_dir}/${lib_name}"
  elif [ -n "$libzed_dir" ] && [ -f "${libzed_dir}/dist/${lib_name}" ] && [ ! -L "${libzed_dir}/dist/${lib_name}" ] && [ -s "${libzed_dir}/dist/${lib_name}" ]; then
    resolved_lib="${libzed_dir}/dist/${lib_name}"
  elif [ -n "${ZED_LIBZED_DIR:-}" ] && [ -f "${ZED_LIBZED_DIR}/${lib_name}" ] && [ ! -L "${ZED_LIBZED_DIR}/${lib_name}" ] && [ -s "${ZED_LIBZED_DIR}/${lib_name}" ]; then
    resolved_lib="${ZED_LIBZED_DIR}/${lib_name}"
  else
    resolved_lib="${build_dir}/libzed_tier3_${target_id}/${lib_name}"
    emit_libzed_tier3_artifact "$target_id" "$expected_ver" "$build_dir" "$resolved_lib" "$ld_override" "$resolved_src" "$compiler_bin"
  fi

  echo "==> Staging 3-tier libzed (${target_id}, SOURCE_DATE_EPOCH=${sde}, T0<T1<T2<=SDE) into ${norm_stage_dir}/${lib_subdir}/libzed..." >&2
  sh "$PACKAGE_LIBZED_3TIER_SCRIPT" stage \
    --stage-root "$norm_stage_dir" \
    --src-dir "$resolved_src" \
    --zir-dir "$resolved_zir" \
    --lib-file "$resolved_lib" \
    --lib-subdir "$lib_subdir" \
    --version "$expected_ver" \
    --target "$target_id" \
    --source-date-epoch "$sde" \
    --step 60 >&2
  sh "$PACKAGE_LIBZED_3TIER_SCRIPT" verify \
    --libzed-dir "${norm_stage_dir}/${lib_subdir}/libzed" \
    --stage-root "$norm_stage_dir" \
    --max-epoch "$sde" >&2
}

stage_wasi_bundle() {
  local wasi_bundle_dir="$1"
  local zedc_wasm="$2"
  local cross_wasm="${3:-}"
  local tag_name="$4"
  local build_dir="$5"
  local seed_json="${6:-}"
  local libzed_dir="${7:-}"
  local require_libzed="${8:-0}"
  local skip_libzed="${9:-0}"
  local compiler_bin="${10:-${ZED_EMIT_ZIR_BIN:-}}"
  [ -s "$zedc_wasm" ] || die "missing zedc.wasm artifact: ${zedc_wasm}"
  mkdir -p "$wasi_bundle_dir/bin" "$wasi_bundle_dir/lib/zed/backends" "$wasi_bundle_dir/share/zed"

  if cmp -s "$zedc_wasm" "$cross_wasm"; then
    die "zedc-cross.wasm (${cross_wasm}) is byte-identical to zedc.wasm (${zedc_wasm}); refusing to stage duplicate binary"
  fi
  cp "$zedc_wasm" "$wasi_bundle_dir/bin/zedc.wasm"
  chmod 0644 "$wasi_bundle_dir/bin/zedc.wasm"
  if [ -n "$cross_wasm" ] && [ -s "$cross_wasm" ]; then
    cp "$cross_wasm" "$wasi_bundle_dir/bin/zedc-cross.wasm"
  else
    die "missing zedc-cross.wasm artifact (${cross_wasm:-unset}); refusing to alias zedc.wasm as zedc-cross.wasm"
  fi
  chmod 0644 "$wasi_bundle_dir/bin/zedc-cross.wasm"

  if command -v wasm-validate >/dev/null 2>&1; then
    wasm-validate "$wasi_bundle_dir/bin/zedc.wasm"
    wasm-validate "$wasi_bundle_dir/bin/zedc-cross.wasm"
  fi

  stage_backend_dynlibs_bundle "$wasi_bundle_dir" "wasm32-wasi" "" "$build_dir" "$tag_name" "$compiler_bin" 1 0 1
  if [ "$skip_libzed" -eq 0 ]; then
    if [ "$require_libzed" -eq 1 ]; then
      stage_libzed_3tier_bundle "$wasi_bundle_dir" "wasm32-wasi" "$tag_name" "$build_dir" "$libzed_dir" "" "" "" "lib" "" "$compiler_bin"
    elif [ -f "$PACKAGE_LIBZED_3TIER_SCRIPT" ] && resolve_libzed_src_dir "" "$libzed_dir" >/dev/null 2>&1; then
      stage_libzed_3tier_bundle "$wasi_bundle_dir" "wasm32-wasi" "$tag_name" "$build_dir" "$libzed_dir" "" "" "" "lib" "" "$compiler_bin"
    fi
    if [ -s "$wasi_bundle_dir/lib/libzed/libzed.wasm" ] && command -v wasm-validate >/dev/null 2>&1; then
      wasm-validate "$wasi_bundle_dir/lib/libzed/libzed.wasm"
    fi
  fi
  [ -f "$REPO_ROOT/LICENSE" ] && cp "$REPO_ROOT/LICENSE" "$wasi_bundle_dir/"
  [ -f "$REPO_ROOT/README.md" ] && cp "$REPO_ROOT/README.md" "$wasi_bundle_dir/"
  if [ -n "$seed_json" ] && [ -s "$seed_json" ]; then
    cp "$seed_json" "$wasi_bundle_dir/share/zed/bootstrap_seed.json"
    chmod 0644 "$wasi_bundle_dir/share/zed/bootstrap_seed.json"
  fi
  echo "==> Staged WASM release bundle: ${wasi_bundle_dir} (bin/{zedc.wasm,zedc-cross.wasm} + 12 lib/zed/backends/*.wasm + lib/libzed)" >&2
}

package_release_archive() {
  local stage_dir="$1"
  local target_id="$2"
  local tag_name="$3"
  local out_dir="$4"
  local zero_c_shim="${5:-1}"
  local skip_plugins="${6:-0}"
  local require_libzed="${7:-0}"
  local stage_parent stage_base ext="" dylib_ext archive_path stem has_libzed=0
  [ "$zero_c_shim" -eq 1 ] || forbid_legacy_c_shim_in_release "package-archive legacy mode"
  while [ "$stage_dir" != "/" ] && [ "${stage_dir%/}" != "$stage_dir" ]; do
    stage_dir="${stage_dir%/}"
  done
  [ -d "$stage_dir" ] || die "stage directory not found: ${stage_dir}"
  [ ! -e "$stage_dir/bin/lib" ] || die "forbidden bin/lib directory present in ${stage_dir}"
  [ ! -e "$stage_dir/bin/lib64" ] || die "forbidden bin/lib64 directory present in ${stage_dir}"
  mkdir -p "$out_dir"
  out_dir="$(cd "$out_dir" && pwd)"

  dylib_ext="$(dylib_ext_for_target "$target_id")"
  local -a tools=(zedc zedc-cross zedi zedsh)
  local tool tool_path
  if is_wasi_target "$target_id"; then
    ext=".wasm"
    tools=(zedc zedc-cross)
  elif is_windows_target "$target_id"; then
    ext=".exe"
  fi
  for tool in "${tools[@]}"; do
    tool_path="$stage_dir/bin/${tool}${ext}"
    [ -f "$tool_path" ] && [ ! -L "$tool_path" ] && [ -s "$tool_path" ] \
      || die "missing or invalid standalone bin/${tool}${ext} in ${stage_dir}"
  done
  if is_wasi_target "$target_id"; then
    verify_canonical_backends_staged "$stage_dir/lib/zed/backends" ".wasm"
  else
    [ -s "$stage_dir/lib/zed/rt/libzed_rt_pure.a" ] || die "missing lib/zed/rt/libzed_rt_pure.a in ${stage_dir} (--zero-c-shim)"
    [ -s "$stage_dir/lib/zed/rt/zed_start.o" ] || die "missing lib/zed/rt/zed_start.o in ${stage_dir} (--zero-c-shim)"
    if find "$stage_dir" -maxdepth 4 \( -name 'rt_shim.o' -o -name 'rt_shim.c' -o -name 'rt_shim_ecs_v091.h' -o -name 'mcp_tty_bridge.c' \) | grep -q .; then # forbidden legacy C-shim guard
      die "forbidden legacy C shim (rt_shim.o/rt_shim.c/mcp_tty_bridge.c) present in ${stage_dir} (--zero-c-shim)"
    fi
    if [ "$skip_plugins" -eq 0 ]; then
      verify_canonical_backends_staged "$stage_dir/lib/zed/backends" "$dylib_ext"
    fi
  fi

  if [ -d "$stage_dir/lib/libzed" ] || [ -L "$stage_dir/lib/libzed" ] || [ "$require_libzed" -eq 1 ]; then
    [ -d "$stage_dir/lib/libzed" ] && [ ! -L "$stage_dir/lib/libzed" ] \
      || die "missing 3-tier libzed directory in ${stage_dir}/lib/libzed"
    if [ -f "$PACKAGE_LIBZED_3TIER_SCRIPT" ]; then
      sh "$PACKAGE_LIBZED_3TIER_SCRIPT" verify \
        --libzed-dir "$stage_dir/lib/libzed" \
        --stage-root "$stage_dir" >&2
    fi
    has_libzed=1
  fi

  stage_parent="$(dirname "$stage_dir")"
  stage_base="$(basename "$stage_dir")"
  if is_windows_target "$target_id"; then
    archive_path="${out_dir}/zedpl-${tag_name}-${target_id}.zip"
    rm -f "$archive_path"
    if command -v zip >/dev/null 2>&1; then
      (cd "$stage_parent" && zip -qr "$archive_path" "$stage_base")
    elif command -v pwsh >/dev/null 2>&1; then
      ZED_ZIP_STAGE="$stage_dir" ZED_ZIP_OUT="$archive_path" pwsh -NoProfile -Command '
        $ErrorActionPreference = "Stop"
        [System.IO.Compression.ZipFile]::CreateFromDirectory(
          $env:ZED_ZIP_STAGE, $env:ZED_ZIP_OUT,
          [System.IO.Compression.CompressionLevel]::Optimal, $true)
      '
    elif command -v node >/dev/null 2>&1; then
      node - "$stage_parent" "$stage_base" "$archive_path" <<'NODE'
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");

const [parent, base, outZip] = process.argv.slice(2);
const root = path.join(parent, base);
const crcTable = new Uint32Array(256);
for (let i = 0; i < 256; i++) {
  let c = i;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
  crcTable[i] = c >>> 0;
}
function crc32(buf) {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = crcTable[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function toDosDateTime(mtimeMs) {
  const d = new Date(mtimeMs);
  const year = Math.max(1980, Math.min(2107, d.getUTCFullYear()));
  const month = d.getUTCMonth() + 1;
  const day = d.getUTCDate();
  const hours = d.getUTCHours();
  const minutes = d.getUTCMinutes();
  const seconds = Math.floor(d.getUTCSeconds() / 2);
  const dosTime = ((hours & 0x1f) << 11) | ((minutes & 0x3f) << 5) | (seconds & 0x1f);
  const dosDate = (((year - 1980) & 0x7f) << 9) | ((month & 0x0f) << 5) | (day & 0x1f);
  return { dosTime, dosDate };
}
function walk(dir, acc) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true }).sort((a, b) => a.name.localeCompare(b.name))) {
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) walk(full, acc);
    else if (ent.isFile()) acc.push(full);
  }
}
const files = [];
walk(root, files);
const utf8NameFlag = 1 << 11;
const localParts = [];
const centralParts = [];
let offset = 0;
for (const full of files) {
  const rel = path.relative(parent, full).split(path.sep).join("/");
  const nameBuf = Buffer.from(rel, "utf8");
  const data = fs.readFileSync(full);
  const st = fs.statSync(full);
  const mode = (st.mode & 0o777) | 0o100000;
  const { dosTime, dosDate } = toDosDateTime(st.mtimeMs);
  const crc = crc32(data);
  const deflated = zlib.deflateRawSync(data, { level: 6 });
  const useDeflate = deflated.length < data.length;
  const method = useDeflate ? 8 : 0;
  const payload = useDeflate ? deflated : data;

  const lfh = Buffer.alloc(30);
  lfh.writeUInt32LE(0x04034b50, 0);
  lfh.writeUInt16LE(20, 4);
  lfh.writeUInt16LE(utf8NameFlag, 6);
  lfh.writeUInt16LE(method, 8);
  lfh.writeUInt16LE(dosTime, 10);
  lfh.writeUInt16LE(dosDate, 12);
  lfh.writeUInt32LE(crc, 14);
  lfh.writeUInt32LE(payload.length, 18);
  lfh.writeUInt32LE(data.length, 22);
  lfh.writeUInt16LE(nameBuf.length, 26);
  lfh.writeUInt16LE(0, 28);
  localParts.push(lfh, nameBuf, payload);

  const cdh = Buffer.alloc(46);
  cdh.writeUInt32LE(0x02014b50, 0);
  cdh.writeUInt16LE((3 << 8) | 20, 4);
  cdh.writeUInt16LE(20, 6);
  cdh.writeUInt16LE(utf8NameFlag, 8);
  cdh.writeUInt16LE(method, 10);
  cdh.writeUInt16LE(dosTime, 12);
  cdh.writeUInt16LE(dosDate, 14);
  cdh.writeUInt32LE(crc, 16);
  cdh.writeUInt32LE(payload.length, 20);
  cdh.writeUInt32LE(data.length, 24);
  cdh.writeUInt16LE(nameBuf.length, 28);
  cdh.writeUInt16LE(0, 30);
  cdh.writeUInt16LE(0, 32);
  cdh.writeUInt16LE(0, 34);
  cdh.writeUInt16LE(0, 36);
  cdh.writeUInt32LE((mode << 16) >>> 0, 38);
  cdh.writeUInt32LE(offset, 42);
  centralParts.push(cdh, nameBuf);

  offset += lfh.length + nameBuf.length + payload.length;
}
const centralBuf = Buffer.concat(centralParts);
const eocd = Buffer.alloc(22);
eocd.writeUInt32LE(0x06054b50, 0);
eocd.writeUInt16LE(0, 4);
eocd.writeUInt16LE(0, 6);
eocd.writeUInt16LE(files.length, 8);
eocd.writeUInt16LE(files.length, 10);
eocd.writeUInt32LE(centralBuf.length, 12);
eocd.writeUInt32LE(offset, 16);
eocd.writeUInt16LE(0, 20);
fs.writeFileSync(outZip, Buffer.concat([...localParts, centralBuf, eocd]));
NODE
    else
      die "no zip/pwsh/node available to create ${archive_path}"
    fi
  else
    archive_path="${out_dir}/zedpl-${tag_name}-${target_id}.tar.xz"
    rm -f "$archive_path"
    # NEVER pass a single global --mtime= here: preserves per-tier T0 < T1 < T2 mtimes in lib/libzed/.
    tar -C "$stage_parent" -cJf "$archive_path" "$stage_base"
  fi
  [ -s "$archive_path" ] || die "failed to create release archive: ${archive_path}"
  if is_windows_target "$target_id"; then
    if command -v unzip >/dev/null 2>&1; then
      local zip_list
      zip_list="$(unzip -Z1 "$archive_path")" || die "cannot read release ZIP listing: ${archive_path}"
      if grep -Eq '(^|/)bin/lib(64)?(/|$)' <<< "$zip_list"; then
        die "archive contains forbidden bin/lib path: ${archive_path}"
      fi
      grep -Fxq "${stage_base}/bin/zedc.exe" <<< "$zip_list" || die "archive missing bin/zedc.exe: ${archive_path}"
      grep -Fxq "${stage_base}/bin/zedc-cross.exe" <<< "$zip_list" || die "archive missing bin/zedc-cross.exe: ${archive_path}"
      grep -Fxq "${stage_base}/bin/zedi.exe" <<< "$zip_list" || die "archive missing bin/zedi.exe: ${archive_path}"
      grep -Fxq "${stage_base}/bin/zedsh.exe" <<< "$zip_list" || die "archive missing bin/zedsh.exe: ${archive_path}"
      grep -Fxq "${stage_base}/lib/zed/rt/libzed_rt_pure.a" <<< "$zip_list" || die "archive missing lib/zed/rt/libzed_rt_pure.a: ${archive_path}"
      grep -Fxq "${stage_base}/lib/zed/rt/zed_start.o" <<< "$zip_list" || die "archive missing lib/zed/rt/zed_start.o: ${archive_path}"
      if grep -Eq '(^|/)(rt_shim\.(o|c)|rt_shim_ecs_v091\.h|mcp_tty_bridge\.c)$' <<< "$zip_list"; then
        die "archive contains forbidden legacy C shim in --zero-c-shim mode: ${archive_path}"
      fi
      if [ "$skip_plugins" -eq 0 ]; then
        for stem in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}" "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
          grep -Fxq "${stage_base}/lib/zed/backends/${stem}.dll" <<< "$zip_list" \
            || die "archive missing canonical backend/OS dylib ${stem}.dll: ${archive_path}"
        done
      fi
      if [ "$has_libzed" -eq 1 ]; then
        grep -Fxq "${stage_base}/lib/libzed/.zed_meta" <<< "$zip_list" || die "archive missing lib/libzed/.zed_meta: ${archive_path}"
        grep -Fxq "${stage_base}/lib/libzed/libzed.dll" <<< "$zip_list" || die "archive missing lib/libzed/libzed.dll: ${archive_path}"
        if [ -d "$stage_dir/lib/libzed/src" ]; then
          grep -Eq "^${stage_base}/lib/libzed/src/.*\\.zed$" <<< "$zip_list" || die "archive missing lib/libzed/src/*.zed: ${archive_path}"
        fi
        grep -Eq "^${stage_base}/lib/libzed/zir/.*\\.zir$" <<< "$zip_list" || die "archive missing lib/libzed/zir/*.zir: ${archive_path}"
      fi
    fi
  else
    local tar_list
    tar_list="$(tar -tJf "$archive_path")"
    if grep -Eq '(^|/)bin/lib(64)?(/|$)' <<< "$tar_list"; then
      die "archive contains forbidden bin/lib path: ${archive_path}"
    fi
    if is_wasi_target "$target_id"; then
      grep -Fxq "${stage_base}/bin/zedc.wasm" <<< "$tar_list" || die "archive missing bin/zedc.wasm: ${archive_path}"
      grep -Fxq "${stage_base}/bin/zedc-cross.wasm" <<< "$tar_list" || die "archive missing bin/zedc-cross.wasm: ${archive_path}"
      for stem in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}" "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
        grep -Fxq "${stage_base}/lib/zed/backends/${stem}.wasm" <<< "$tar_list" \
          || die "archive missing canonical backend/OS wasm ${stem}.wasm: ${archive_path}"
      done
    else
      grep -Fxq "${stage_base}/bin/zedc" <<< "$tar_list" || die "archive missing bin/zedc: ${archive_path}"
      grep -Fxq "${stage_base}/bin/zedc-cross" <<< "$tar_list" || die "archive missing bin/zedc-cross: ${archive_path}"
      grep -Fxq "${stage_base}/bin/zedi" <<< "$tar_list" || die "archive missing bin/zedi: ${archive_path}"
      grep -Fxq "${stage_base}/bin/zedsh" <<< "$tar_list" || die "archive missing bin/zedsh: ${archive_path}"
      grep -Fxq "${stage_base}/lib/zed/rt/libzed_rt_pure.a" <<< "$tar_list" || die "archive missing lib/zed/rt/libzed_rt_pure.a: ${archive_path}"
      grep -Fxq "${stage_base}/lib/zed/rt/zed_start.o" <<< "$tar_list" || die "archive missing lib/zed/rt/zed_start.o: ${archive_path}"
      if grep -Eq '(^|/)(rt_shim\.(o|c)|rt_shim_ecs_v091\.h|mcp_tty_bridge\.c)$' <<< "$tar_list"; then
        die "archive contains forbidden legacy C shim in --zero-c-shim mode: ${archive_path}"
      fi
      if [ "$skip_plugins" -eq 0 ]; then
        for stem in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}" "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
          grep -Fxq "${stage_base}/lib/zed/backends/${stem}${dylib_ext}" <<< "$tar_list" \
            || die "archive missing canonical backend/OS dylib ${stem}${dylib_ext}: ${archive_path}"
        done
      fi
    fi
    if [ "$has_libzed" -eq 1 ]; then
      grep -Fxq "${stage_base}/lib/libzed/.zed_meta" <<< "$tar_list" || die "archive missing lib/libzed/.zed_meta: ${archive_path}"
      grep -Fxq "${stage_base}/lib/libzed/libzed${dylib_ext}" <<< "$tar_list" || die "archive missing lib/libzed/libzed${dylib_ext}: ${archive_path}"
      if [ -d "$stage_dir/lib/libzed/src" ]; then
        grep -Eq "^${stage_base}/lib/libzed/src/.*\\.zed$" <<< "$tar_list" || die "archive missing lib/libzed/src/*.zed: ${archive_path}"
      fi
      grep -Eq "^${stage_base}/lib/libzed/zir/.*\\.zir$" <<< "$tar_list" || die "archive missing lib/libzed/zir/*.zir: ${archive_path}"
    fi
  fi
  echo "==> Packaged release archive (${target_id}): ${archive_path}" >&2
  printf '%s\n' "$archive_path"
}

cleanup_wasi_stage() {
  local d="${1:-}"
  if [ -n "$d" ] && [ "$d" != "/" ] && [ -d "$d" ]; then
    if rm --version >/dev/null 2>&1; then
      rm -rf --one-file-system --preserve-root=all -- "$d"
    else
      rm -rf -- "$d"
    fi
  fi
}

cmd_bootstrap() {
  local bootstrap_tag="" out_path="" bootstrap_sha256="" target_override="" allow_latest=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --bootstrap-tag) bootstrap_tag="$2"; shift 2 ;;
      --bootstrap-sha256) bootstrap_sha256="$2"; shift 2 ;;
      --target) target_override="$2"; shift 2 ;;
      --allow-latest) allow_latest=1; shift 1 ;;
      --out) out_path="$2"; shift 2 ;;
      *) die "unknown bootstrap argument: $1" ;;
    esac
  done
  download_bootstrap_binary "$bootstrap_tag" "$out_path" "$allow_latest" "$bootstrap_sha256" "$target_override"
}

cmd_build_native() {
  local target_id="" tag_name="" bootstrap_bin="" bootstrap_tag="" bootstrap_sha256="" cc_override=""
  local out_dir="$REPO_ROOT/dist/out" stage_dir="" run_fixpoint=0 allow_latest=0 package_archive=0
  local verify_stage1_commit=0
  local zero_c_shim=1 ld_override="" pure_rt_archive="${ZED_RT_PURE_ARCHIVE:-}" pure_start_obj="${ZED_START_OBJ:-}"
  local skip_plugins=0 allow_c_plugins=0 pure_zed_plugins=0
  local libzed_dir="" libzed_src_dir="" libzed_zir_dir="" libzed_lib_file="" require_libzed=0 skip_libzed=0
  local build_mode="$DEFAULT_BUILD_MODE"
  while [ $# -gt 0 ]; do
    case "$1" in
      --target) target_id="$2"; shift 2 ;;
      --tag) tag_name="$2"; shift 2 ;;
      --mode) build_mode="$2"; shift 2 ;;
      --bootstrap-bin) bootstrap_bin="$2"; shift 2 ;;
      --bootstrap-tag) bootstrap_tag="$2"; shift 2 ;;
      --bootstrap-sha256) bootstrap_sha256="$2"; shift 2 ;;
      --allow-latest) allow_latest=1; shift 1 ;;
      --cc) cc_override="$2"; shift 2 ;;
      --ld) ld_override="$2"; shift 2 ;;
      --zero-c-shim) zero_c_shim=1; shift 1 ;;
      --legacy-c-shim|--rt-shim) forbid_legacy_c_shim_in_release "$1" ;;
      --skip-plugins) skip_plugins=1; shift 1 ;;
      --pure-zed-plugins) pure_zed_plugins=1; shift 1 ;;
      --allow-c-plugins) allow_c_plugins=1; shift 1 ;;
      --pure-rt-archive) pure_rt_archive="$2"; shift 2 ;;
      --pure-start-obj) pure_start_obj="$2"; shift 2 ;;
      --libzed-dir) libzed_dir="$2"; shift 2 ;;
      --libzed-src-dir) libzed_src_dir="$2"; shift 2 ;;
      --libzed-zir-dir) libzed_zir_dir="$2"; shift 2 ;;
      --libzed-lib-file) libzed_lib_file="$2"; shift 2 ;;
      --require-libzed) require_libzed=1; shift 1 ;;
      --skip-libzed) skip_libzed=1; shift 1 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      --stage-dir) stage_dir="$2"; shift 2 ;;
      --fixpoint) run_fixpoint=1; shift 1 ;;
      --verify-stage1-commit) verify_stage1_commit=1; shift 1 ;;
      --package-archive) package_archive=1; shift 1 ;;
      *) die "unknown build-native argument: $1" ;;
    esac
  done

  case "$build_mode" in
    bins|full) ;;
    *) die "unsupported build-native --mode '${build_mode}' (expected: bins|full)" ;;
  esac

  [ -n "$target_id" ] || die "--target is required"
  validate_supported_target "$target_id"
  [ -n "$tag_name" ] || die "--tag is required"
  local expected_ver
  expected_ver="$(validate_release_tag "$tag_name")"

  local ext=""
  if is_windows_target "$target_id"; then ext=".exe"; fi
  if [ -z "$stage_dir" ]; then
    stage_dir="$REPO_ROOT/dist/stage/zedpl-${tag_name}-${target_id}"
  fi
  if [ "$skip_plugins" -eq 1 ] && [ "$allow_c_plugins" -eq 1 ]; then
    die "--skip-plugins and --allow-c-plugins cannot be combined"
  fi
  if [ "$pure_zed_plugins" -eq 1 ] && { [ "$skip_plugins" -eq 1 ] || [ "$allow_c_plugins" -eq 1 ]; }; then
    die "--pure-zed-plugins cannot be combined with --skip-plugins or --allow-c-plugins"
  fi
  [ "$zero_c_shim" -eq 1 ] || forbid_legacy_c_shim_in_release "build-native"
  assert_not_bin_lib_prefix "$stage_dir"
  is_supported_zero_c_shim_target "$target_id" \
    || die "--zero-c-shim pure-Zed runtime units support native ELF/Mach-O/PE targets only (got: ${target_id})"
  if [ -n "$cc_override" ]; then
    die "--zero-c-shim forbids --cc '${cc_override}' (use --ld ld.lld, ld64.lld, or lld-link)"
  fi

  local artifact_name cc_bin="" ld_bin="" build_dir boot_emit_mode host_tgt
  local seed_source="" seed_tag="" seed_sha256="" seed_verified=0 seed_version=""
  local fixpoint_obj_sha=""
  host_tgt="$(detect_host_target_id)"
  artifact_name="$(artifact_name_for_target "$target_id")"
  ld_bin="$(pick_zero_c_shim_linker "$ld_override" "$target_id")"
  if [ "$skip_plugins" -eq 0 ] && [ "$allow_c_plugins" -eq 0 ] && [ "$pure_zed_plugins" -eq 0 ]; then
    die "--zero-c-shim refuses silent C-template compilation of 12 backend plugins via scripts/build_backend_dynlibs.sh (pass --skip-plugins to omit plugins with 0 C compiler invocations, --pure-zed-plugins for pure-Zed plugins, or --allow-c-plugins to explicitly allow C-compiled plugins)"
  fi
  build_dir="$REPO_ROOT/dist/pure_zed_build/${target_id}"
  rm -rf "$build_dir"
  mkdir -p "$build_dir" "$stage_dir/bin" "$out_dir"

  if [ -z "$bootstrap_bin" ]; then
    bootstrap_bin="$(download_bootstrap_binary "$bootstrap_tag" "" "$allow_latest" "$bootstrap_sha256")"
    seed_sha256="$(sha256_file "$bootstrap_bin" | tr '[:upper:]' '[:lower:]')"
    if [ -n "${ZED_BOOTSTRAP_BIN:-}" ]; then
      seed_source="env-bin"
      seed_tag="${bootstrap_tag:-local}"
      if [ -n "${bootstrap_sha256:-${ZED_BOOTSTRAP_SHA256:-}}" ] \
        || { [ -n "$bootstrap_tag" ] && pinned_bootstrap_sha256 "$bootstrap_tag" "$host_tgt" >/dev/null 2>&1; }; then
        seed_verified=1
      fi
    elif [ "$allow_latest" -eq 1 ]; then
      seed_source="allow-latest"
      seed_tag="latest"
      seed_verified=1
    else
      seed_source="pinned-tag"
      seed_tag="${bootstrap_tag:-$DEFAULT_BOOTSTRAP_TAG}"
      seed_verified=1
    fi
  else
    if [ -n "$bootstrap_tag" ] && [ "$allow_latest" -eq 1 ]; then
      die "--allow-latest cannot be combined with --bootstrap-tag (${bootstrap_tag})"
    fi
    local local_seed_check
    local_seed_check="$(verify_local_bootstrap_binary "$bootstrap_bin" "$bootstrap_tag" "$bootstrap_sha256" "$host_tgt")"
    seed_source="explicit-bin"
    seed_tag="${bootstrap_tag:-local}"
    seed_sha256="${local_seed_check#*:}"
    if [ "${local_seed_check%%:*}" = "verified" ]; then
      seed_verified=1
    fi
  fi

  boot_emit_mode="$(detect_emit_obj_mode "$bootstrap_bin" "$target_id")"
  seed_version="$("$bootstrap_bin" --version 2>/dev/null | awk 'NR==1{gsub(/\r/,""); p=$0} END{if(p!="") print p}' || true)"

  local staged_pure_ar="" staged_pure_start=""
  stage_pure_rt_bundle "$stage_dir" "$bootstrap_bin" "" "$pure_rt_archive" "$pure_start_obj" 0 "$target_id"
  staged_pure_ar="$stage_dir/lib/zed/rt/libzed_rt_pure.a"
  staged_pure_start="$stage_dir/lib/zed/rt/zed_start.o"

  # R5/P16/B16: Register cleanup path BEFORE staging starts, then build a symlink-overlay
  # source tree inside build_dir and inject the validated release version + build commit
  # ONLY into the staged copies of version_info.zed and cli_targets.zed so tracked
  # repository files are never mutated.
  local staged_src staged_boot_main staged_host_main staged_cross_main staged_zedi_main staged_zedsh_main
  local zedc_entry_main zedc_entry_label cross_entry_label zedi_entry_label zedsh_entry_label
  local check_host_main check_cross_main check_zedi_main check_zedsh_main
  local expected_commit
  expected_commit="$(resolve_build_commit)"
  _CLEANUP_SRC_STAGE="$build_dir/src_stage"
  staged_src="$(stage_versioned_source_tree "$tag_name" "$build_dir" "$expected_commit" "$target_id")"
  staged_boot_main="$staged_src/zed/selfhost/zedc_full/boot_main.zed"
  if [ "$build_mode" = "bins" ]; then
    staged_host_main="$staged_src/zed/selfhost/bins/zedc_host/main.zed"
    staged_cross_main="$staged_src/zed/selfhost/bins/zedc_cross/main.zed"
    staged_zedi_main="$staged_src/zed/selfhost/bins/zedi/main.zed"
    staged_zedsh_main="$staged_src/zed/selfhost/bins/zedsh/main.zed"
    check_host_main="$BINS_HOST_MAIN"
    check_cross_main="$BINS_CROSS_MAIN"
    check_zedi_main="$BINS_ZEDI_MAIN"
    check_zedsh_main="$BINS_ZEDSH_MAIN"
    [ -f "$staged_host_main" ] \
      || die "missing bins/zedc_host/main.zed entry file (${staged_host_main}); pass --mode full for legacy zedc_full/*_main.zed"
    zedc_entry_main="$staged_host_main"
    zedc_entry_label="bins/zedc_host/main.zed"
    cross_entry_label="bins/zedc_cross/main.zed"
    zedi_entry_label="bins/zedi/main.zed"
    zedsh_entry_label="bins/zedsh/main.zed"
  else
    staged_host_main="$staged_src/zed/selfhost/zedc_full/host_main.zed"
    staged_cross_main="$staged_src/zed/selfhost/zedc_full/cross_main.zed"
    staged_zedi_main="$staged_src/zed/selfhost/zedc_full/zedi_main.zed"
    staged_zedsh_main="$staged_src/zed/selfhost/zedc_full/zedsh_main.zed"
    check_host_main="$FULL_HOST_MAIN"
    check_cross_main="$FULL_CROSS_MAIN"
    check_zedi_main="$FULL_ZEDI_MAIN"
    check_zedsh_main="$FULL_ZEDSH_MAIN"
    if [ -f "$staged_host_main" ]; then
      zedc_entry_main="$staged_host_main"
      zedc_entry_label="zedc_full/host_main.zed"
    else
      zedc_entry_main="$staged_boot_main"
      zedc_entry_label="zedc_full/boot_main.zed"
    fi
    cross_entry_label="zedc_full/cross_main.zed"
    zedi_entry_label="zedc_full/zedi_main.zed"
    zedsh_entry_label="zedc_full/zedsh_main.zed"
  fi
  echo "==> P80 pre-compile audit (mode=${build_mode}): verifying pure-Zed symbol closure against libzed_rt_pure.a + zed_start.o..." >&2
  check_zero_c_shim_precompile_symbols "$staged_pure_ar" "$staged_pure_start" --target "$target_id" \
    "$zedc_entry_main" "$staged_cross_main" "$staged_zedi_main" "$staged_zedsh_main"

  echo "==> Stage 2 (mode=${build_mode}): compiling ${zedc_entry_label} for ${target_id} via bootstrap zedc (${boot_emit_mode})..."
  emit_boot_obj "$bootstrap_bin" "$target_id" "$build_dir/s2.o" 0 "$boot_emit_mode" "$zedc_entry_main"
  link_stage_binary_zero_c_shim "$ld_bin" "$target_id" "$staged_pure_start" "$staged_pure_ar" "$build_dir/s2.o" "$build_dir/s2_zedc${ext}"
  local final_bin="$build_dir/s2_zedc${ext}"

  if [ "$run_fixpoint" -eq 1 ]; then
    echo "==> Stage 3 (hermetic): s2_zedc -> s3.o -> s3_zedc (ZED_S1_VERIFY_LIVE_ZERO=1)..."
    emit_boot_obj "$build_dir/s2_zedc${ext}" "$target_id" "$build_dir/s3.o" 1 "emit-obj" "$zedc_entry_main"
    link_stage_binary_zero_c_shim "$ld_bin" "$target_id" "$staged_pure_start" "$staged_pure_ar" "$build_dir/s3.o" "$build_dir/s3_zedc${ext}"

    echo "==> Stage 4 (hermetic): s3_zedc -> s4.o (ZED_S1_VERIFY_LIVE_ZERO=1)..."
    emit_boot_obj "$build_dir/s3_zedc${ext}" "$target_id" "$build_dir/s4.o" 1 "emit-obj" "$zedc_entry_main"

    local sha_s3 sha_s4
    sha_s3="$(sha256_file "$build_dir/s3.o")"
    sha_s4="$(sha256_file "$build_dir/s4.o")"
    echo "sha256(s3.o) = ${sha_s3}"
    echo "sha256(s4.o) = ${sha_s4}"
    if [ "$sha_s3" != "$sha_s4" ]; then
      die "Stage 3 == Stage 4 hermetic fixpoint MISMATCH: ${sha_s3} != ${sha_s4}"
    fi
    echo "FIXPOINT_OK sha256(s3.o)==sha256(s4.o)=${sha_s3}"
    fixpoint_obj_sha="$sha_s3"
    final_bin="$build_dir/s3_zedc${ext}"
  fi

  local aux_compiler="$bootstrap_bin" aux_hermetic=0 aux_emit_mode="$boot_emit_mode"
  if [ "$run_fixpoint" -eq 1 ] && [ "$target_id" = "$host_tgt" ]; then
    aux_compiler="$final_bin"
    aux_hermetic=1
    aux_emit_mode="emit-obj"
  fi

  local final_cross_bin=""
  if [ -f "$staged_cross_main" ]; then
    echo "==> Compiling ${cross_entry_label} -> zedc-cross${ext} for ${target_id}..."
    emit_boot_obj "$aux_compiler" "$target_id" "$build_dir/cross.o" "$aux_hermetic" "$aux_emit_mode" "$staged_cross_main"
    link_stage_binary_zero_c_shim "$ld_bin" "$target_id" "$staged_pure_start" "$staged_pure_ar" "$build_dir/cross.o" "$build_dir/s2_zedc_cross${ext}"
    final_cross_bin="$build_dir/s2_zedc_cross${ext}"
  else
    die "missing ${cross_entry_label} entry file (${staged_cross_main}); refusing to alias zedc${ext} as zedc-cross${ext}"
  fi

  local final_zedi_bin="" final_zedsh_bin=""
  [ -f "$staged_zedi_main" ] \
    || die "missing ${zedi_entry_label} entry file (${staged_zedi_main}); refusing to alias zedc${ext} as zedi${ext}"
  [ -f "$staged_zedsh_main" ] \
    || die "missing ${zedsh_entry_label} entry file (${staged_zedsh_main}); refusing to alias zedc${ext} as zedsh${ext}"
  if [ "${ZED_PARALLEL_AUX:-1}" != "0" ]; then
    echo "==> Compiling ${zedi_entry_label} -> zedi${ext} and ${zedsh_entry_label} -> zedsh${ext} in parallel for ${target_id}..."
    local _aux_rc_zedi=0 _aux_rc_zedsh=0 _pid_zedi _pid_zedsh
    (
      emit_boot_obj "$aux_compiler" "$target_id" "$build_dir/zedi.o" "$aux_hermetic" "$aux_emit_mode" "$staged_zedi_main"
      link_stage_binary_zero_c_shim "$ld_bin" "$target_id" "$staged_pure_start" "$staged_pure_ar" "$build_dir/zedi.o" "$build_dir/s2_zedi${ext}"
    ) &
    _pid_zedi=$!
    (
      emit_boot_obj "$aux_compiler" "$target_id" "$build_dir/zedsh.o" "$aux_hermetic" "$aux_emit_mode" "$staged_zedsh_main"
      link_stage_binary_zero_c_shim "$ld_bin" "$target_id" "$staged_pure_start" "$staged_pure_ar" "$build_dir/zedsh.o" "$build_dir/s2_zedsh${ext}"
    ) &
    _pid_zedsh=$!
    wait "$_pid_zedi" || _aux_rc_zedi=$?
    wait "$_pid_zedsh" || _aux_rc_zedsh=$?
    [ "$_aux_rc_zedi" -eq 0 ] || die "failed to compile/link zedi${ext} (rc=${_aux_rc_zedi})"
    [ "$_aux_rc_zedsh" -eq 0 ] || die "failed to compile/link zedsh${ext} (rc=${_aux_rc_zedsh})"
    final_zedi_bin="$build_dir/s2_zedi${ext}"
    final_zedsh_bin="$build_dir/s2_zedsh${ext}"
  else
    echo "==> Compiling ${zedi_entry_label} -> zedi${ext} for ${target_id}..."
    emit_boot_obj "$aux_compiler" "$target_id" "$build_dir/zedi.o" "$aux_hermetic" "$aux_emit_mode" "$staged_zedi_main"
    link_stage_binary_zero_c_shim "$ld_bin" "$target_id" "$staged_pure_start" "$staged_pure_ar" "$build_dir/zedi.o" "$build_dir/s2_zedi${ext}"
    final_zedi_bin="$build_dir/s2_zedi${ext}"

    echo "==> Compiling ${zedsh_entry_label} -> zedsh${ext} for ${target_id}..."
    emit_boot_obj "$aux_compiler" "$target_id" "$build_dir/zedsh.o" "$aux_hermetic" "$aux_emit_mode" "$staged_zedsh_main"
    link_stage_binary_zero_c_shim "$ld_bin" "$target_id" "$staged_pure_start" "$staged_pure_ar" "$build_dir/zedsh.o" "$build_dir/s2_zedsh${ext}"
    final_zedsh_bin="$build_dir/s2_zedsh${ext}"
  fi

  if [ "$verify_stage1_commit" -eq 1 ] || [ "$build_mode" != "bins" ]; then
    if [ "$target_id" = "$(detect_host_target_id)" ] \
      && [ -f "$staged_src/zed/selfhost/stage1_driver/main.zed" ] \
      && [ -f "$staged_src/zed/selfhost/stage1_driver/cli_targets.zed" ]; then
      if [ "$verify_stage1_commit" -eq 1 ] \
        || [ "$run_fixpoint" -eq 1 ] \
        || { [ -f "$BOOT_MAIN" ] && grep -q 'zedc_full\.main' "$BOOT_MAIN"; } \
        || { [ -f "$check_host_main" ] && grep -q 'zedc_full\.' "$check_host_main"; }; then
        echo "==> Verifying B16 stage1 build commit (${expected_commit}) in version output..."
        emit_boot_obj "$bootstrap_bin" "$target_id" "$build_dir/s1_commit_verify.o" 0 "$boot_emit_mode" \
          "$staged_src/zed/selfhost/stage1_driver/main.zed"
        link_stage_binary_zero_c_shim "$ld_bin" "$target_id" "$staged_pure_start" "$staged_pure_ar" \
          "$build_dir/s1_commit_verify.o" "$build_dir/s1_commit_verify${ext}"
        verify_stage1_commit_output "$build_dir/s1_commit_verify${ext}" "$expected_commit"
      fi
    fi
  fi

  cleanup_wasi_stage "$_CLEANUP_SRC_STAGE"
  _CLEANUP_SRC_STAGE=""

  cp "$final_bin" "$stage_dir/bin/zedc${ext}"
  cp "$final_cross_bin" "$stage_dir/bin/zedc-cross${ext}"
  cp "$final_zedi_bin" "$stage_dir/bin/zedi${ext}"
  cp "$final_zedsh_bin" "$stage_dir/bin/zedsh${ext}"
  if ! is_windows_target "$target_id"; then
    chmod 0755 "$stage_dir/bin/zedc${ext}" "$stage_dir/bin/zedc-cross${ext}" \
      "$stage_dir/bin/zedi${ext}" "$stage_dir/bin/zedsh${ext}"
  fi
  verify_standalone_four_binaries "$stage_dir/bin" "$target_id"
  local host_stage_compiler="$bootstrap_bin"
  if [ "$target_id" = "$host_tgt" ]; then
    host_stage_compiler="$stage_dir/bin/zedc${ext}"
  fi
  if [ "$skip_plugins" -eq 1 ]; then
    echo "==> Omitting 12 C-template backend plugins under --zero-c-shim --skip-plugins (0 C compiler invocations)" >&2
  elif [ "$pure_zed_plugins" -eq 1 ]; then
    stage_backend_dynlibs_bundle "$stage_dir" "$target_id" "" "$build_dir" "$tag_name" "$host_stage_compiler" 1 0 1 "$ld_bin"
  else
    cc_bin="$(pick_c_compiler "" "$target_id")"
    stage_backend_dynlibs_bundle "$stage_dir" "$target_id" "$cc_bin" "$build_dir" "$tag_name" "$host_stage_compiler" 1 "$allow_c_plugins" 0 "$ld_bin"
  fi
  if [ "$skip_libzed" -eq 0 ]; then
    if [ "$require_libzed" -eq 1 ]; then
      stage_libzed_3tier_bundle "$stage_dir" "$target_id" "$tag_name" "$build_dir" \
        "$libzed_dir" "$libzed_src_dir" "$libzed_zir_dir" "$libzed_lib_file" "lib" "$ld_bin" "$host_stage_compiler"
    elif [ -f "$PACKAGE_LIBZED_3TIER_SCRIPT" ] && resolve_libzed_src_dir "$libzed_src_dir" "$libzed_dir" >/dev/null 2>&1; then
      stage_libzed_3tier_bundle "$stage_dir" "$target_id" "$tag_name" "$build_dir" \
        "$libzed_dir" "$libzed_src_dir" "$libzed_zir_dir" "$libzed_lib_file" "lib" "$ld_bin" "$host_stage_compiler"
    fi
  fi
  local staged_archive_ver
  staged_archive_ver="$(infer_expected_ver_from_bin_dir "$stage_dir/bin")"
  if [ -n "$staged_archive_ver" ] && [ "$staged_archive_ver" != "$expected_ver" ]; then
    die "staged archive directory '${stage_dir}' encodes version '${staged_archive_ver}', expected '${expected_ver}'"
  fi
  if [ "$target_id" = "$(detect_host_target_id)" ]; then
    if [ "$run_fixpoint" -eq 1 ] \
      || { [ -f "$BOOT_MAIN" ] && grep -q 'zedc_full\.main' "$BOOT_MAIN"; } \
      || { [ -f "$check_host_main" ] && grep -q 'zedc_full\.' "$check_host_main"; }; then
      echo "==> Verifying staged CLI & MCP versions match release tag (${expected_ver})..."
      verify_multicall_versions "$stage_dir/bin" "$expected_ver" "" "$ext"
      if [ -f "$check_host_main" ] && [ -f "$check_cross_main" ] && [ -f "$check_zedi_main" ] && [ -f "$check_zedsh_main" ]; then
        verify_standalone_help_isolation "$stage_dir/bin" "" "$ext"
      fi
    fi
  fi
  cp "$REPO_ROOT/LICENSE" "$REPO_ROOT/README.md" "$stage_dir/"
  cp "$stage_dir/bin/zedc${ext}" "$out_dir/${artifact_name}"
  local cross_artifact_name
  cross_artifact_name="$(cross_artifact_name_for_target "$target_id")"
  cp "$stage_dir/bin/zedc-cross${ext}" "$out_dir/${cross_artifact_name}"
  local out_sha256
  out_sha256="$(sha256_file "$out_dir/${artifact_name}" | tr '[:upper:]' '[:lower:]')"
  record_bootstrap_seed_provenance \
    "$stage_dir/share/zed/bootstrap_seed.json" \
    "$host_tgt" "$target_id" "$tag_name" \
    "$seed_source" "$seed_tag" "$bootstrap_bin" "$seed_sha256" "$seed_verified" \
    "$boot_emit_mode" "$seed_version" "$run_fixpoint" "$fixpoint_obj_sha" \
    "$artifact_name" "$out_sha256"
  cp "$stage_dir/share/zed/bootstrap_seed.json" "$out_dir/${artifact_name}.seed.json"
  echo "==> Recorded bootstrap seed provenance (${seed_source}/${seed_tag}, sha256=${seed_sha256}): $stage_dir/share/zed/bootstrap_seed.json" >&2
  if [ "$package_archive" -eq 1 ]; then
    package_release_archive "$stage_dir" "$target_id" "$tag_name" "$out_dir" 1 "$skip_plugins" "$require_libzed" >/dev/null
  fi
  if [ "$skip_plugins" -eq 1 ]; then
    ls -lh "$stage_dir/bin/" "$stage_dir/lib/zed/rt/" "$stage_dir/share/zed/"
  else
    ls -lh "$stage_dir/bin/" "$stage_dir/lib/zed/rt/" "$stage_dir/lib/zed/backends/" "$stage_dir/share/zed/"
  fi
}

# Q1 curated release smoke suite selection (single source of truth shared by
# `test-manifest` and `test-suite` so discovered-vs-executed accounting never drifts).
RELEASE_CORE_CHECK_ONLY=(
  zed/backend/abi/spec.zed
  zed/selfhost/span/types.zed
)
RELEASE_CORE_CHECK_AND_TEST=(
  zed/lib/arch/arch_test.zed
  zed/tests/cross_os_isa/syscalls_and_intrinsics_test.zed
  zed/selfhost/rt/tests/win_path_tests.zed
  zed/lib/lattices/tests/calm_lattices_tests.zed
  zed/selfhost/stage1_driver/tests/riscv64_emit_obj_tests.zed
)
RELEASE_SMOKE_LANG_DIRS=(
  zed/tests/syntax
  zed/tests/types_domains
  zed/tests/loops_gen
  zed/tests/parallel_rc
  zed/tests/stage_pe
  zed/tests/ad_calculus
  zed/tests/effects_caps
  zed/tests/effects_caps/granted_ports
  zed/tests/bench_pmu
  zed/tests/bench_pmu/port_harness
  zed/tests
)
RELEASE_SMOKE_SELFHOST_DIRS=(
  zed/tests/selfhost_suite
  zed/tests/selfhost_suite_part2
  zed/tests/selfhost_suite_part3
  zed/tests/selfhost_suite_part4
  zed/tests/selfhost_suite_part5
  zed/tests/selfhost_suite_part6
  zed/tests/selfhost_suite_part7
  zed/tests/selfhost_suite_part8
  zed/tests/selfhost_suite_part9
  zed/tests/selfhost_suite_part10
  zed/tests/selfhost_suite_part11
  zed/tests/selfhost_suite_part12
  zed/tests/selfhost_suite_part13
  zed/tests/selfhost_suite_part14
  zed/tests/selfhost_suite_part15
  zed/tests/selfhost_bench_suite
  zed/tests/pure_zed_gap_closure
  zed/tests/pure_zed_pre_retire_parity
)

# Q2 fail-closed guard: asserts test output never reports 0 executed tests.
assert_nonzero_test_output() {
  local suite="$1"
  local out="$2"
  if printf '%s\n' "$out" | grep -Eqi \
    '\(0[[:space:]]+tests?\)|\b0[[:space:]]+passed\b|\btotal_tests"?[[:space:]]*[:=][[:space:]]*0\b|\btests_run"?[[:space:]]*[:=][[:space:]]*0\b|\bexecuted[[:space:]]*[:=][[:space:]]*0\b|no tests (found|discovered|ran|executed)'; then
    die "Q2 fail-closed violation: test command reported 0 executed tests for ${suite}"
  fi
}

# Emits the deterministic sorted list of files checked+tested by the curated release smoke suite.
collect_curated_smoke_tested_files() {
  local f dir cnt
  (
    cd "$REPO_ROOT"
    [ "${#RELEASE_CORE_CHECK_AND_TEST[@]}" -gt 0 ] || die "Q2: RELEASE_CORE_CHECK_AND_TEST is empty"
    for f in "${RELEASE_CORE_CHECK_AND_TEST[@]}"; do
      [ -f "$f" ] || die "Q1: required curated smoke test missing: $f"
      printf '%s\n' "$f"
    done
    [ "${#RELEASE_SMOKE_LANG_DIRS[@]}" -gt 0 ] || die "Q2: RELEASE_SMOKE_LANG_DIRS is empty"
    for dir in "${RELEASE_SMOKE_LANG_DIRS[@]}"; do
      [ -d "$dir" ] || die "Q1: required smoke suite directory missing: $dir"
      cnt=0
      while IFS= read -r f; do
        [ -n "$f" ] || continue
        printf '%s\n' "$f"
        cnt=$((cnt + 1))
      done < <(find "$dir" -maxdepth 1 -type f -name '*.zed' ! -name '*_rtg_tests.zed' | LC_ALL=C sort)
      [ "$cnt" -gt 0 ] || die "Q2: smoke suite directory matched 0 files: $dir"
    done
    [ -d "zed/tests/diagnostics" ] || die "Q1: required diagnostics directory missing: zed/tests/diagnostics"
    cnt=0
    while IFS= read -r f; do
      [ -n "$f" ] || continue
      printf '%s\n' "$f"
      cnt=$((cnt + 1))
    done < <(find "zed/tests/diagnostics" -maxdepth 1 -type f -name 'repaired_*.zed' | LC_ALL=C sort)
    [ "$cnt" -gt 0 ] || die "Q2: zed/tests/diagnostics (repaired_*.zed) matched 0 files"
    [ "${#RELEASE_SMOKE_SELFHOST_DIRS[@]}" -gt 0 ] || die "Q2: RELEASE_SMOKE_SELFHOST_DIRS is empty"
    for dir in "${RELEASE_SMOKE_SELFHOST_DIRS[@]}"; do
      [ -d "$dir" ] || die "Q1: required selfhost smoke directory missing: $dir"
      cnt=0
      while IFS= read -r f; do
        [ -n "$f" ] || continue
        printf '%s\n' "$f"
        cnt=$((cnt + 1))
      done < <(find "$dir" -maxdepth 1 -type f -name '*.zed' ! -name '*_rtg_tests.zed' | LC_ALL=C sort)
      [ "$cnt" -gt 0 ] || die "Q2: selfhost smoke directory matched 0 files: $dir"
    done
  ) | LC_ALL=C sort -u
}

# Emits the deterministic sorted list of discovered RTG & stdlib regression tests executed
# via `scripts/check_all_test_suites.sh --run-rtg` (B11/Q1: aligned 1:1 with
# check_all_test_suites.sh discovery patterns so manifest and execution never drift).
collect_discovered_rtg_files() {
  local f cnt
  (
    cd "$REPO_ROOT"
    for spec in \
      "zed/tests:name:*_rtg_tests.zed" \
      "zed/selfhost:name:*_rtg_tests.zed" \
      "zed/backend:name:*_rtg_tests.zed" \
      "zed/lib:lib_all:*/tests/*_tests.zed"; do
      local root="${spec%%:*}"
      local rest="${spec#*:}"
      local mode="${rest%%:*}"
      local pat="${rest#*:}"
      [ -d "$root" ] || die "Q1: required discovery root missing: $root"
      cnt=0
      if [ "$mode" = "name" ]; then
        while IFS= read -r f; do
          [ -n "$f" ] || continue
          printf '%s\n' "$f"
          cnt=$((cnt + 1))
        done < <(find "$root" -type f -name "$pat" | LC_ALL=C sort)
      elif [ "$mode" = "lib_all" ]; then
        while IFS= read -r f; do
          [ -n "$f" ] || continue
          printf '%s\n' "$f"
          cnt=$((cnt + 1))
        done < <(find "$root" -type f \( -path "$pat" -o -name '*_rtg_tests.zed' \) | LC_ALL=C sort -u)
      else
        while IFS= read -r f; do
          [ -n "$f" ] || continue
          printf '%s\n' "$f"
          cnt=$((cnt + 1))
        done < <(find "$root" -type f -path "$pat" | LC_ALL=C sort)
      fi
      [ "$cnt" -gt 0 ] || die "Q2: discovery pattern ${root} (${pat}) matched 0 files"
    done
  ) | LC_ALL=C sort -u
}

# Q1: Ensure the canonical full-repo test discovery harness is present and aligned.
require_check_all_test_suites() {
  local harness="$REPO_ROOT/scripts/check_all_test_suites.sh"
  [ -f "$harness" ] || die "Q1 fail-closed: missing full test discovery harness: $harness"
}

# Q1: Verify every tests/ directory under zed/selfhost, zed/backend, zed/lib and every leaf
# directory under zed/tests contains >= 1 .zed file; prints four space-separated counts:
#   <tests_leaf_dirs> <selfhost_test_dirs> <backend_test_dirs> <lib_test_dirs>
audit_nonempty_test_directories() {
  local d n direct_zed sub_dirs
  local tests_leaf_dirs=0 selfhost_test_dirs=0 backend_test_dirs=0 lib_test_dirs=0
  (
    cd "$REPO_ROOT"
    [ -d "zed/tests" ] || die "Q1: missing test root zed/tests"
    while IFS= read -r d; do
      [ -n "$d" ] || continue
      direct_zed="$(find "$d" -maxdepth 1 -type f -name '*.zed' | wc -l | tr -d '[:space:]')"
      sub_dirs="$(find "$d" -mindepth 1 -maxdepth 1 -type d ! -name build | wc -l | tr -d '[:space:]')"
      if [ "$direct_zed" -eq 0 ] && [ "$sub_dirs" -gt 0 ]; then
        continue
      fi
      [ "$direct_zed" -gt 0 ] || die "Q1/Q2 fail-closed: leaf test directory contains 0 .zed files: $d"
      tests_leaf_dirs=$((tests_leaf_dirs + 1))
    done < <(find zed/tests -type d -name build -prune -o -type d -print | LC_ALL=C sort)
    [ "$tests_leaf_dirs" -gt 0 ] || die "Q1/Q2 fail-closed: discovered 0 leaf test directories under zed/tests/"

    for root in zed/selfhost zed/backend zed/lib; do
      [ -d "$root" ] || die "Q1: missing test root $root"
      local dir_cnt=0
      while IFS= read -r d; do
        [ -n "$d" ] || continue
        n="$(find "$d" -maxdepth 1 -type f -name '*.zed' | wc -l | tr -d '[:space:]')"
        [ "$n" -gt 0 ] || die "Q1/Q2 fail-closed: discovered empty tests/ directory (0 .zed files): $d"
        dir_cnt=$((dir_cnt + 1))
      done < <(find "$root" -type d -name build -prune -o -type d -name tests -print | LC_ALL=C sort)
      [ "$dir_cnt" -gt 0 ] || die "Q1/Q2 fail-closed: discovered 0 tests/ directories under ${root}/"
      case "$root" in
        zed/selfhost) selfhost_test_dirs="$dir_cnt" ;;
        zed/backend) backend_test_dirs="$dir_cnt" ;;
        zed/lib) lib_test_dirs="$dir_cnt" ;;
      esac
    done
    printf '%d %d %d %d\n' "$tests_leaf_dirs" "$selfhost_test_dirs" "$backend_test_dirs" "$lib_test_dirs"
  )
}

# Emits the deterministic sorted list of discovered check-only files verified during release smoke runs
# (files without standalone runnable test entrypoints: core modules and stdin/MainArgs corpus programs).
collect_discovered_check_only_files() {
  local f cnt
  (
    cd "$REPO_ROOT"
    [ "${#RELEASE_CORE_CHECK_ONLY[@]}" -gt 0 ] || die "Q2: RELEASE_CORE_CHECK_ONLY is empty"
    for f in "${RELEASE_CORE_CHECK_ONLY[@]}"; do
      [ -f "$f" ] || die "Q1: required core check-only file missing: $f"
      printf '%s\n' "$f"
    done
    [ -d "zed/corpus" ] || die "Q1: required corpus directory missing: zed/corpus"
    cnt=0
    while IFS= read -r f; do
      [ -n "$f" ] || continue
      printf '%s\n' "$f"
      cnt=$((cnt + 1))
    done < <(
      {
        find zed/corpus -maxdepth 1 -type f -name '*.zed'
        find zed/corpus -mindepth 2 -maxdepth 2 -type f -name 'main.zed'
      } | LC_ALL=C sort
    )
    [ "$cnt" -gt 0 ] || die "Q2: zed/corpus discovery matched 0 files"
  ) | LC_ALL=C sort -u
}

# Q1 deterministic discovered-vs-executed release test manifest generator.
# Fails closed if any expected suite root or tests/ directory is empty, if any
# discovered file is unaccounted for, if check_all_test_suites.sh is missing or
# disagrees on suite totals, or if required direct targets are missing.
generate_release_test_manifest() {
  local out_path="${1:-}"
  local json_mode="${2:-0}"
  require_check_all_test_suites
  local tmp_dir
  tmp_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_test_manifest.XXXXXX")"

  local dir_counts_line tests_leaf_dirs selfhost_test_dirs backend_test_dirs lib_test_dirs
  if ! dir_counts_line="$(audit_nonempty_test_directories)"; then
    rm -rf "$tmp_dir"
    exit 1
  fi
  read -r tests_leaf_dirs selfhost_test_dirs backend_test_dirs lib_test_dirs <<< "$dir_counts_line"

  local harness_counts="$tmp_dir/harness_counts.txt"
  if ! bash "$REPO_ROOT/scripts/check_all_test_suites.sh" --list-counts > "$harness_counts"; then
    rm -rf "$tmp_dir"
    die "Q1 fail-closed: scripts/check_all_test_suites.sh --list-counts failed"
  fi

  local smoke_list="$tmp_dir/smoke_tested.txt"
  local rtg_all="$tmp_dir/rtg_all.txt"
  local rtg_runnable="$tmp_dir/rtg_runnable.txt"
  local rtg_nomain="$tmp_dir/rtg_nomain.txt"
  local rtg_exec="$tmp_dir/rtg_exec.txt"
  local check_raw="$tmp_dir/check_raw.txt"
  local check_only="$tmp_dir/check_only.txt"
  local compile_fail="$tmp_dir/compile_fail.txt"
  collect_curated_smoke_tested_files > "$smoke_list"
  collect_discovered_rtg_files > "$rtg_all"
  : > "$rtg_runnable"
  : > "$rtg_nomain"
  local rf
  while IFS= read -r rf; do
    [ -n "$rf" ] || continue
    if grep -Eq '^main[[:space:]]*\([^)]*\)[[:space:]]*->[[:space:]]*int\b' "$REPO_ROOT/$rf"; then
      printf '%s\n' "$rf" >> "$rtg_runnable"
    else
      printf '%s\n' "$rf" >> "$rtg_nomain"
    fi
  done < "$rtg_all"
  LC_ALL=C comm -23 "$rtg_runnable" "$smoke_list" > "$rtg_exec"
  {
    collect_discovered_check_only_files
    cat "$rtg_nomain"
  } | LC_ALL=C sort -u > "$check_raw"
  LC_ALL=C comm -23 "$check_raw" "$smoke_list" > "$check_only"

  # Verify Q1 direct inclusions are present in the executed curated smoke manifest.
  local req_target
  for req_target in \
    zed/lib/lattices/tests/calm_lattices_tests.zed \
    zed/selfhost/stage1_driver/tests/riscv64_emit_obj_tests.zed; do
    if ! grep -Fxq "$req_target" "$smoke_list"; then
      rm -rf "$tmp_dir"
      die "Q1 manifest violation: required direct target missing from curated smoke set: $req_target"
    fi
  done

  (
    cd "$REPO_ROOT"
    {
      find zed/tests -type f -path '*/reject/*.zed' 2>/dev/null || true
      [ -d zed/tests/diagnostics ] && find zed/tests/diagnostics -type f -name '*.zed' ! -name 'repaired_*.zed' || true
    } | LC_ALL=C sort -u
  ) > "$compile_fail"

  local pkg root cand_file pkg_smoke pkg_rtg pkg_chk pkg_cf pkg_def
  local tot_disc=0 tot_smoke=0 tot_rtg=0 tot_chk=0 tot_cf=0 tot_def=0 tot_unacc=0
  local rows_txt="" rows_json=""

  for pkg in tests selfhost backend lib corpus; do
    root="zed/${pkg}"
    [ -d "$REPO_ROOT/$root" ] || { rm -rf "$tmp_dir"; die "Q1: missing test root $root"; }
    cand_file="$tmp_dir/cand_${pkg}.txt"
    (
      cd "$REPO_ROOT"
      case "$pkg" in
        tests)
          find zed/tests -type f -name '*.zed' | LC_ALL=C sort -u
          ;;
        corpus)
          {
            find zed/corpus -maxdepth 1 -type f -name '*.zed'
            find zed/corpus -mindepth 2 -maxdepth 2 -type f -name 'main.zed'
          } | LC_ALL=C sort -u
          ;;
        *)
          find "$root" -type f \( -path '*/tests/*.zed' -o -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \) | LC_ALL=C sort -u
          ;;
      esac
    ) > "$cand_file"

    local n_disc n_smoke n_rtg n_chk n_cf n_def n_unacc harness_n
    n_disc="$(wc -l < "$cand_file" | tr -d ' ')"
    [ "$n_disc" -gt 0 ] || { rm -rf "$tmp_dir"; die "Q2: discovered 0 candidate test files under $root"; }

    if [ "$pkg" != "corpus" ]; then
      harness_n="$(awk -v lbl="${root}/:" '$1 == "SUBTOTAL" && $2 == lbl { print $3; exit }' "$harness_counts")"
      if [ -z "$harness_n" ] || [ "$harness_n" != "$n_disc" ]; then
        rm -rf "$tmp_dir"
        die "Q1 fail-closed: discovery drift for ${root}: manifest=${n_disc} vs check_all_test_suites.sh=${harness_n:-missing}"
      fi
    fi

    pkg_smoke="$tmp_dir/smoke_${pkg}.txt"
    pkg_rtg="$tmp_dir/rtg_${pkg}.txt"
    pkg_chk="$tmp_dir/chk_${pkg}.txt"
    pkg_cf="$tmp_dir/cf_${pkg}.txt"
    pkg_def="$tmp_dir/def_${pkg}.txt"
    LC_ALL=C comm -12 "$cand_file" "$smoke_list" > "$pkg_smoke"
    LC_ALL=C comm -12 "$cand_file" "$rtg_exec" > "$pkg_rtg"
    LC_ALL=C comm -12 "$cand_file" "$check_only" > "$pkg_chk"
    LC_ALL=C comm -12 "$cand_file" "$compile_fail" > "$pkg_cf"
    cat "$pkg_smoke" "$pkg_rtg" "$pkg_chk" "$pkg_cf" | LC_ALL=C sort -u > "$tmp_dir/covered_${pkg}.txt"
    LC_ALL=C comm -23 "$cand_file" "$tmp_dir/covered_${pkg}.txt" > "$pkg_def"

    n_smoke="$(wc -l < "$pkg_smoke" | tr -d ' ')"
    n_rtg="$(wc -l < "$pkg_rtg" | tr -d ' ')"
    n_chk="$(wc -l < "$pkg_chk" | tr -d ' ')"
    n_cf="$(wc -l < "$pkg_cf" | tr -d ' ')"
    n_def="$(wc -l < "$pkg_def" | tr -d ' ')"
    n_unacc=$((n_disc - (n_smoke + n_rtg + n_chk + n_cf + n_def)))
    if [ "$n_unacc" -ne 0 ]; then
      rm -rf "$tmp_dir"
      die "Q1 fail-closed: accounting mismatch for ${root} (discovered=${n_disc}, unaccounted=${n_unacc})"
    fi

    tot_disc=$((tot_disc + n_disc))
    tot_smoke=$((tot_smoke + n_smoke))
    tot_rtg=$((tot_rtg + n_rtg))
    tot_chk=$((tot_chk + n_chk))
    tot_cf=$((tot_cf + n_cf))
    tot_def=$((tot_def + n_def))
    tot_unacc=$((tot_unacc + n_unacc))

    rows_txt="${rows_txt}$(printf '  %-10s discovered=%-4d smoke_executed=%-4d rtg_executed=%-4d checked_only=%-4d compile_fail=%-3d deferred_full_harness=%-4d unaccounted=%d\n' "$root" "$n_disc" "$n_smoke" "$n_rtg" "$n_chk" "$n_cf" "$n_def" "$n_unacc")"$'\n'
    local jrow
    jrow="$(printf '{"package":"%s","discovered":%d,"smoke_executed":%d,"rtg_executed":%d,"discovered_checked":%d,"compile_fail_fixtures":%d,"deferred_full_harness":%d,"unaccounted":%d}' "$root" "$n_disc" "$n_smoke" "$n_rtg" "$n_chk" "$n_cf" "$n_def" "$n_unacc")"
    if [ -n "$rows_json" ]; then rows_json="${rows_json},${jrow}"; else rows_json="$jrow"; fi
  done

  [ "$tot_smoke" -gt 0 ] || { rm -rf "$tmp_dir"; die "Q2: curated release smoke manifest has 0 executed files"; }
  [ "$tot_rtg" -gt 0 ] || { rm -rf "$tmp_dir"; die "Q2: release manifest has 0 runnable RTG/stdlib test files"; }
  [ "$tot_chk" -gt 0 ] || { rm -rf "$tmp_dir"; die "Q2: release manifest has 0 discovered check-only files"; }
  [ "$tot_unacc" -eq 0 ] || { rm -rf "$tmp_dir"; die "Q1 fail-closed: total unaccounted files=${tot_unacc}"; }

  local smoke_total_all rtg_total_all check_only_total_all
  smoke_total_all="$(wc -l < "$smoke_list" | tr -d ' ')"
  rtg_total_all="$(wc -l < "$rtg_exec" | tr -d ' ')"
  check_only_total_all="$(wc -l < "$check_only" | tr -d ' ')"

  local rendered=""
  if [ "$json_mode" -eq 1 ]; then
    local smoke_json_arr
    smoke_json_arr="$(awk 'BEGIN{printf "["} NR>1{printf ","} {gsub(/\\/,"\\\\"); gsub(/"/,"\\\""); printf "\"%s\"", $0} END{printf "]"}' "$smoke_list")"
    rendered="$(printf '{"schema":"zed.release_test_manifest.v1","suite_kind":"curated-release-smoke+rtg-exec","full_harness_owner":"scripts/check_all_test_suites.sh","exclusions":[{"category":"compile_fail_fixtures","owner":"diagnostics-suite","reason":"expected-diagnostic compile-fail fixtures under zed/tests/reject and zed/tests/diagnostics"},{"category":"deferred_full_harness","owner":"scripts/check_all_test_suites.sh","reason":"outside curated release smoke + RTG subset; executed by full discovery harness"}],"test_directories":{"tests_leaf_dirs":%d,"selfhost_test_dirs":%d,"backend_test_dirs":%d,"lib_test_dirs":%d},"totals":{"discovered_candidates":%d,"smoke_executed":%d,"smoke_executed_unique":%d,"rtg_executed":%d,"rtg_executed_unique":%d,"discovered_checked":%d,"discovered_checked_unique":%d,"compile_fail_fixtures":%d,"deferred_full_harness":%d,"unaccounted":%d},"packages":[%s],"smoke_executed_files":%s}\n' \
      "$tests_leaf_dirs" "$selfhost_test_dirs" "$backend_test_dirs" "$lib_test_dirs" \
      "$tot_disc" "$tot_smoke" "$smoke_total_all" "$tot_rtg" "$rtg_total_all" "$tot_chk" "$check_only_total_all" "$tot_cf" "$tot_def" "$tot_unacc" "$rows_json" "$smoke_json_arr")"
  else
    rendered="==> Release Smoke & RTG Test Manifest (Q1/B11 discovered-vs-executed accounting; dirs: tests=${tests_leaf_dirs}, selfhost=${selfhost_test_dirs}, backend=${backend_test_dirs}, lib=${lib_test_dirs})"$'\n'
    rendered="${rendered}${rows_txt}"
    rendered="${rendered}$(printf '  TOTAL      discovered=%-4d smoke_executed=%-4d rtg_executed=%-4d checked_only=%-4d compile_fail=%-3d deferred_full_harness=%-4d unaccounted=%d\n' "$tot_disc" "$tot_smoke" "$tot_rtg" "$tot_chk" "$tot_cf" "$tot_def" "$tot_unacc")"$'\n'
    rendered="${rendered}  NOTE: rtg_executed runs via scripts/check_all_test_suites.sh --run-rtg (compile+link+run); checked_only covers corpus/no-main files; deferred_full_harness owner: scripts/check_all_test_suites.sh (pass --full-suites to run all suites)."
  fi

  rm -rf "$tmp_dir"
  if [ -n "$out_path" ]; then
    mkdir -p "$(dirname "$out_path")"
    printf '%s\n' "$rendered" > "$out_path"
  else
    printf '%s\n' "$rendered"
  fi
}

cmd_test_manifest() {
  local out_path="" json_mode=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --out) out_path="$2"; shift 2 ;;
      --json) json_mode=1; shift 1 ;;
      *) die "unknown test-manifest argument: $1" ;;
    esac
  done
  generate_release_test_manifest "$out_path" "$json_mode"
}

cmd_test_suite() {
  local bin_dir="" runner="" ext="" expected_tag="" manifest_out=""
  local suite_target="" suite_cc="" suite_ld="" suite_timeout="${ZED_TEST_TIMEOUT:-600}" suite_jobs="" run_rtg=1 full_suites=0
  local suite_name="all" suite_explicit=0 suite_shard="" suite_shard_idx=0 suite_shard_total=0
  local suite_expected_fail_manifest=""
  local zero_c_shim=1 zero_c_shim_explicit=0 suite_pure_rt_archive="${ZED_RT_PURE_ARCHIVE:-}" suite_pure_start_obj="${ZED_START_OBJ:-}"
  while [ $# -gt 0 ]; do
    case "$1" in
      --bin-dir) bin_dir="$2"; shift 2 ;;
      --target) suite_target="$2"; shift 2 ;;
      --runner) runner="$2"; shift 2 ;;
      --ext) ext="$2"; shift 2 ;;
      --tag|--expected-version) expected_tag="$2"; shift 2 ;;
      --cc) suite_cc="$2"; shift 2 ;;
      --ld) suite_ld="$2"; shift 2 ;;
      --zero-c-shim) zero_c_shim=1; zero_c_shim_explicit=1; shift 1 ;;
      --legacy-c-shim|--rt-shim) forbid_legacy_c_shim_in_release "$1" ;;
      --pure-rt-archive) suite_pure_rt_archive="$2"; shift 2 ;;
      --pure-start-obj) suite_pure_start_obj="$2"; shift 2 ;;
      --timeout) suite_timeout="$2"; shift 2 ;;
      --jobs) suite_jobs="$2"; shift 2 ;;
      --skip-rtg) run_rtg=0; shift 1 ;;
      --full-suites) full_suites=1; shift 1 ;;
      --suite)
        [ $# -ge 2 ] || die "--suite requires a value"
        [ -n "$2" ] || die "--suite requires a non-empty value"
        suite_name="$2"
        suite_explicit=1
        shift 2
        ;;
      --shard)
        [ $# -ge 2 ] || die "--shard requires a K/N value"
        [ -n "$2" ] || die "--shard requires a non-empty K/N value"
        suite_shard="$2"
        shift 2
        ;;
      --expected-fail-manifest)
        [ $# -ge 2 ] || die "--expected-fail-manifest requires a path"
        [ -n "$2" ] || die "--expected-fail-manifest requires a non-empty path"
        suite_expected_fail_manifest="$2"
        shift 2
        ;;
      --manifest-out) manifest_out="$2"; shift 2 ;;
      *) die "unknown test-suite argument: $1" ;;
    esac
  done
  [ -n "$bin_dir" ] || die "--bin-dir is required"
  if [ -n "$suite_target" ]; then
    validate_supported_target "$suite_target"
  fi
  if [ "$zero_c_shim" -eq 1 ] && [ -n "$suite_cc" ]; then
    die "--zero-c-shim forbids --cc '${suite_cc}' on test-suite (use --ld ld.lld or --ld ld)"
  fi
  if [ "$full_suites" -eq 1 ] && [ "$run_rtg" -eq 0 ]; then
    die "--skip-rtg cannot be combined with --full-suites (--full-suites runs scripts/check_all_test_suites.sh --run-tests)"
  fi
  if [ "$suite_explicit" -eq 1 ] && [ "$full_suites" -eq 0 ]; then
    die "--suite '${suite_name}' has no effect without --full-suites (pass --full-suites --suite '${suite_name}')"
  fi
  if [ -n "$suite_shard" ] && [ "$full_suites" -eq 0 ] && [ "$run_rtg" -eq 0 ]; then
    die "--shard '${suite_shard}' has no effect with --skip-rtg (no delegated scripts/check_all_test_suites.sh run to shard)"
  fi
  if [ -n "$suite_expected_fail_manifest" ] && [ "$full_suites" -eq 0 ] && [ "$run_rtg" -eq 0 ]; then
    die "--expected-fail-manifest '${suite_expected_fail_manifest}' has no effect with --skip-rtg (no delegated scripts/check_all_test_suites.sh run)"
  fi
  if [ -n "$suite_shard" ]; then
    if ! printf '%s' "$suite_shard" | grep -Eq '^[1-9][0-9]{0,5}/[1-9][0-9]{0,5}$'; then
      die "--shard must be K/N with positive integers (up to 6 digits) 1 <= K <= N, got: '${suite_shard}'"
    fi
    suite_shard_idx="${suite_shard%%/*}"
    suite_shard_total="${suite_shard#*/}"
    if [ "$suite_shard_idx" -lt 1 ] || [ "$suite_shard_idx" -gt "$suite_shard_total" ]; then
      die "--shard index K must satisfy 1 <= K <= N, got: '${suite_shard}'"
    fi
  fi
  case "$bin_dir" in
    /*) ;;
    *)
      if [ -d "$bin_dir" ]; then
        bin_dir="$(cd "$bin_dir" && pwd)"
      elif [ -d "$REPO_ROOT/$bin_dir" ]; then
        bin_dir="$(cd "$REPO_ROOT/$bin_dir" && pwd)"
      fi
      ;;
  esac
  if [ -z "$suite_target" ]; then
    suite_target="$(infer_target_from_bin_dir "$bin_dir" "$runner")"
  fi
  validate_supported_target "$suite_target"
  if [ "$zero_c_shim" -eq 1 ] && ! is_supported_zero_c_shim_target "$suite_target" \
    && { [ "$zero_c_shim_explicit" -eq 1 ] || [ "$full_suites" -eq 1 ] || [ "$run_rtg" -eq 1 ]; }; then
    die "--zero-c-shim pure-Zed runtime units support native ELF/Mach-O/PE targets only (got: ${suite_target})"
  fi
  if [ -z "$suite_jobs" ]; then
    suite_jobs="$(detect_cpu_jobs)"
  fi

  local expected_ver=""
  if [ -n "$expected_tag" ]; then
    expected_ver="$(validate_release_tag "$expected_tag")"
  else
    expected_ver="$(infer_expected_ver_from_bin_dir "$bin_dir")"
  fi

  local bin="$bin_dir/zedc${ext}"
  local zedi="$bin_dir/zedi${ext}"
  local zedsh="$bin_dir/zedsh${ext}"
  [ -e "$bin" ] || die "missing zedc binary at $bin"
  [ -e "$zedi" ] || die "missing zedi binary at $zedi"
  [ -e "$zedsh" ] || die "missing zedsh binary at $zedsh"

  local timeout_cmd=""
  if command -v timeout >/dev/null 2>&1; then
    timeout_cmd="timeout"
  elif command -v gtimeout >/dev/null 2>&1; then
    timeout_cmd="gtimeout"
  fi

  run_tool() {
    local tool="$1"
    shift
    if [ -n "$runner" ]; then
      # shellcheck disable=SC2086
      ZED_S1_VERIFY_LIVE_ZERO=1 $runner "$tool" "$@"
    else
      ZED_S1_VERIFY_LIVE_ZERO=1 "$tool" "$@"
    fi
  }

  run_tool_timeout() {
    local tool="$1"
    shift
    if [ -n "$timeout_cmd" ]; then
      if [ -n "$runner" ]; then
        # shellcheck disable=SC2086
        ZED_S1_VERIFY_LIVE_ZERO=1 "$timeout_cmd" --kill-after=5 "$suite_timeout" $runner "$tool" "$@"
      else
        ZED_S1_VERIFY_LIVE_ZERO=1 "$timeout_cmd" --kill-after=5 "$suite_timeout" "$tool" "$@"
      fi
    else
      run_tool "$tool" "$@"
    fi
  }

  local total_test_invocations=0

  run_nonzero_test_file() {
    local suite="$1"
    local test_out rc
    set +e
    test_out="$(run_tool_timeout "$bin" test --no-cache --dot-assign "$suite" 2>&1)"
    rc=$?
    set -e
    printf '%s\n' "$test_out"
    if [ "$rc" -ne 0 ]; then
      die "Q2: test execution failed for ${suite} (exit ${rc})"
    fi
    assert_nonzero_test_output "$suite" "$test_out"
    total_test_invocations=$((total_test_invocations + 1))
  }

  assert_exact_stdout() {
    local label="$1"
    local expected="$2"
    shift 2
    local actual
    actual="$(run_tool_timeout "$@" | tr -d '\r')"
    if ! printf '%s\n' "$actual" | grep -qx -- "$expected" || [ "$actual" != "$expected" ]; then
      die "${label}: expected exact stdout '${expected}', got '${actual}'"
    fi
  }

  local total_suite_files=0
  local total_discovered_files=0

  run_suite_dir_check_and_test() {
    local dir="$1"
    local pattern="${2:-*.zed}"
    local exclude_pat="${3:-}"
    [ -d "$dir" ] || die "expected curated smoke suite directory is missing: $dir"
    local count=0
    local suite
    local -a find_cmd=(find "$dir" -maxdepth 1 -type f -name "$pattern")
    if [ -n "$exclude_pat" ]; then
      find_cmd+=(! -name "$exclude_pat")
    fi
    while IFS= read -r suite; do
      [ -n "$suite" ] || continue
      run_tool_timeout "$bin" check --deny-warnings --dot-assign "$suite"
      run_nonzero_test_file "$suite"
      count=$((count + 1))
    done < <("${find_cmd[@]}" | LC_ALL=C sort)
    [ "$count" -gt 0 ] || die "Q2 fail-closed: curated smoke suite directory ran 0 files: ${dir} (${pattern})"
    echo "  [smoke-suite] ${dir} (${pattern}): ${count} files checked+tested"
    total_suite_files=$((total_suite_files + count))
  }

  cd "$REPO_ROOT"
  if [ "$zero_c_shim" -eq 1 ]; then
    local sib_rt_dir_pre
    sib_rt_dir_pre="$(dirname "$bin_dir")/lib/zed/rt"
    if [ -z "$suite_pure_rt_archive" ] && [ -s "${sib_rt_dir_pre}/libzed_rt_pure.a" ]; then
      suite_pure_rt_archive="${sib_rt_dir_pre}/libzed_rt_pure.a"
    fi
    if [ -z "$suite_pure_start_obj" ] && [ -s "${sib_rt_dir_pre}/zed_start.o" ]; then
      suite_pure_start_obj="${sib_rt_dir_pre}/zed_start.o"
    fi
    if [ -n "$suite_pure_rt_archive" ]; then
      export ZED_RT_PURE_ARCHIVE="$suite_pure_rt_archive"
      export ZED_PURE_RT_ARCHIVE="$suite_pure_rt_archive"
    fi
    if [ -n "$suite_pure_start_obj" ]; then
      export ZED_START_OBJ="$suite_pure_start_obj"
    fi
  fi
  echo "==> Verifying multicall personas (zedc, zedi, zedsh)..."
  if [ -n "$expected_ver" ]; then
    verify_multicall_versions "$bin_dir" "$expected_ver" "$runner" "$ext"
  else
    run_tool "$bin" --version
    run_tool "$zedi" --version
    run_tool "$zedsh" --version
  fi
  run_tool "$bin" info --json
  run_tool "$bin" targets
  assert_exact_stdout "zedi -e '20 + 22'" "42" "$zedi" -e '20 + 22'
  assert_exact_stdout "zedsh -c '6 * 7'" "42" "$zedsh" -c '6 * 7'

  # Q1: Generate and verify deterministic discovered-vs-executed manifest upfront.
  generate_release_test_manifest "" 0
  if [ -n "$manifest_out" ]; then
    generate_release_test_manifest "$manifest_out" 1
    echo "  [manifest] wrote JSON release test manifest to ${manifest_out}"
  fi

  local run_smoke_loops=1
  if [ -n "$suite_shard" ] && [ "$suite_shard_idx" -gt 1 ]; then
    run_smoke_loops=0
  fi

  local core_check_only=0
  local core_check_and_test=0
  if [ "$run_smoke_loops" -eq 1 ]; then
    echo "==> Running curated release smoke core ABI, arch, lattices, RV64, and syscall targets..."
    local core_f
    for core_f in "${RELEASE_CORE_CHECK_ONLY[@]}"; do
      [ -f "$core_f" ] || die "expected core check file missing: $core_f"
      run_tool_timeout "$bin" check --deny-warnings --dot-assign "$core_f"
      echo "  checked only: ${core_f}"
      core_check_only=$((core_check_only + 1))
    done
    [ "$core_check_only" -gt 0 ] || die "Q2 fail-closed: core check-only loop ran 0 files"
    for core_f in "${RELEASE_CORE_CHECK_AND_TEST[@]}"; do
      [ -f "$core_f" ] || die "expected curated smoke test file missing: $core_f"
      run_tool_timeout "$bin" check --deny-warnings --dot-assign "$core_f"
      run_nonzero_test_file "$core_f"
      core_check_and_test=$((core_check_and_test + 1))
    done
    [ "$core_check_and_test" -gt 0 ] || die "Q2 fail-closed: core check+test loop ran 0 files"
    echo "  [smoke-core] ${core_check_only} checked only + ${core_check_and_test} checked+tested"

    echo "==> Running curated release smoke language and selfhost suites..."
    local suite_dir lang_dirs_run=0
    for suite_dir in "${RELEASE_SMOKE_LANG_DIRS[@]}"; do
      run_suite_dir_check_and_test "$suite_dir" "*.zed" "*_rtg_tests.zed"
      lang_dirs_run=$((lang_dirs_run + 1))
    done
    [ "$lang_dirs_run" -gt 0 ] || die "Q2 fail-closed: language smoke loop ran 0 directories"
    run_suite_dir_check_and_test "zed/tests/diagnostics" "repaired_*.zed"

    local selfhost_dir selfhost_dirs_run=0
    for selfhost_dir in "${RELEASE_SMOKE_SELFHOST_DIRS[@]}"; do
      run_suite_dir_check_and_test "$selfhost_dir" "*.zed"
      selfhost_dirs_run=$((selfhost_dirs_run + 1))
    done
    [ "$selfhost_dirs_run" -gt 0 ] || die "Q2 fail-closed: selfhost smoke loop ran 0 directories"
  else
    echo "==> Skipping curated smoke loops on secondary shard ${suite_shard} (covered by shard 1/${suite_shard_total})"
  fi

  if [ "$zero_c_shim" -eq 1 ]; then
    local sib_rt_dir
    sib_rt_dir="$(dirname "$bin_dir")/lib/zed/rt"
    if [ -z "$suite_pure_rt_archive" ] && [ -s "${sib_rt_dir}/libzed_rt_pure.a" ]; then
      suite_pure_rt_archive="${sib_rt_dir}/libzed_rt_pure.a"
    fi
    if [ -z "$suite_pure_start_obj" ] && [ -s "${sib_rt_dir}/zed_start.o" ]; then
      suite_pure_start_obj="${sib_rt_dir}/zed_start.o"
    fi
  fi

  if [ "$full_suites" -eq 1 ]; then
    echo "==> Executing FULL discovered repository test suites via scripts/check_all_test_suites.sh --run-tests --suite ${suite_name} (Q1/T24)..."
    local -a full_args=(
      --run-tests
      --suite "$suite_name"
      --manifest
      --compiler "$bin"
      --target "$suite_target"
      --timeout "$suite_timeout"
      --jobs "$suite_jobs"
    )
    if [ "$zero_c_shim" -eq 1 ]; then
      local suite_ld_bin
      suite_ld_bin="$(pick_zero_c_shim_linker "$suite_ld" "$suite_target")"
      full_args+=(--zero-c-shim --ld "$suite_ld_bin")
      [ -n "$suite_pure_rt_archive" ] && full_args+=(--pure-rt-archive "$suite_pure_rt_archive")
      [ -n "$suite_pure_start_obj" ] && full_args+=(--pure-start-obj "$suite_pure_start_obj")
    else
      local suite_cc_bin
      suite_cc_bin="$(pick_c_compiler "$suite_cc" "$suite_target")"
      full_args+=(--cc "$suite_cc_bin")
    fi
    if [ -n "$suite_shard" ]; then
      full_args+=(--shard "$suite_shard")
    fi
    if [ -n "$suite_expected_fail_manifest" ]; then
      full_args+=(--expected-fail-manifest "$suite_expected_fail_manifest")
    fi
    if [ -n "$runner" ]; then
      full_args+=(--runner "$runner")
    fi
    if [ -n "$ext" ]; then
      full_args+=(--ext "$ext")
    fi
    bash "$REPO_ROOT/scripts/check_all_test_suites.sh" "${full_args[@]}"
  elif [ "$run_rtg" -eq 1 ]; then
    echo "==> Executing discovered RTG & stdlib regression suites via scripts/check_all_test_suites.sh --run-rtg (B11)..."
    local -a rtg_args=(
      --run-rtg
      --compiler "$bin"
      --target "$suite_target"
      --timeout "$suite_timeout"
      --jobs "$suite_jobs"
    )
    if [ "$zero_c_shim" -eq 1 ]; then
      local suite_ld_bin
      suite_ld_bin="$(pick_zero_c_shim_linker "$suite_ld" "$suite_target")"
      rtg_args+=(--zero-c-shim --ld "$suite_ld_bin")
      [ -n "$suite_pure_rt_archive" ] && rtg_args+=(--pure-rt-archive "$suite_pure_rt_archive")
      [ -n "$suite_pure_start_obj" ] && rtg_args+=(--pure-start-obj "$suite_pure_start_obj")
    else
      local suite_cc_bin
      suite_cc_bin="$(pick_c_compiler "$suite_cc" "$suite_target")"
      rtg_args+=(--cc "$suite_cc_bin")
    fi
    if [ -n "$suite_shard" ]; then
      rtg_args+=(--shard "$suite_shard")
    fi
    if [ -n "$suite_expected_fail_manifest" ]; then
      rtg_args+=(--expected-fail-manifest "$suite_expected_fail_manifest")
    fi
    if [ -n "$runner" ]; then
      rtg_args+=(--runner "$runner")
    fi
    if [ -n "$ext" ]; then
      rtg_args+=(--ext "$ext")
    fi
    bash "$REPO_ROOT/scripts/check_all_test_suites.sh" "${rtg_args[@]}"
  else
    echo "==> Skipping inline --run-rtg (--skip-rtg specified; caller invokes scripts/check_all_test_suites.sh --run-rtg separately)"
  fi

  if [ "$run_smoke_loops" -eq 1 ]; then
    echo "==> Checking discovered corpus entrypoints (checked only: stdin/MainArgs programs)..."
    [ -d "zed/corpus" ] || die "expected corpus directory is missing: zed/corpus"
    local corpus_count=0
    local corpus_file
    while IFS= read -r corpus_file; do
      [ -n "$corpus_file" ] || continue
      run_tool_timeout "$bin" check --deny-warnings --dot-assign "$corpus_file"
      corpus_count=$((corpus_count + 1))
    done < <(
      {
        find zed/corpus -maxdepth 1 -type f -name '*.zed'
        find zed/corpus -mindepth 2 -maxdepth 2 -type f -name 'main.zed'
      } | LC_ALL=C sort
    )
    [ "$corpus_count" -gt 0 ] || die "Q2 fail-closed: discovered check loop 'zed/corpus' ran 0 files"
    echo "  [discover-check] zed/corpus entrypoints: ${corpus_count} files checked only"
    total_discovered_files=$((total_discovered_files + corpus_count))

    [ "$total_suite_files" -gt 0 ] || die "Q2 fail-closed: total curated smoke suite files executed == 0"
    [ "$total_test_invocations" -gt 0 ] || die "Q2 fail-closed: total test invocations executed == 0"
    [ "$total_discovered_files" -gt 0 ] || die "Q2 fail-closed: total discovered check-only files == 0"
  else
    echo "==> Skipping discovered corpus check loop on secondary shard ${suite_shard} (covered by shard 1/${suite_shard_total})"
  fi

  echo "==> Release test suite passed! (smoke_tested_files=$((total_suite_files + core_check_and_test)), test_invocations=${total_test_invocations}, rtg_executed=${run_rtg}, corpus_checked_only=${total_discovered_files}, core_checked_only=${core_check_only}, shard=${suite_shard:-none}; full repo harness: scripts/check_all_test_suites.sh)"
}

cmd_build_wasi() {
  local tag_name="" bootstrap_bin="" bootstrap_tag="" bootstrap_sha256="" allow_latest=0
  local out_dir="$REPO_ROOT/dist/out" wasi_bundle_stage="" no_archive=0
  local libzed_dir="" require_libzed=0 skip_libzed=0 use_bootstrap_host=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --tag) tag_name="$2"; shift 2 ;;
      --bootstrap-bin) bootstrap_bin="$2"; shift 2 ;;
      --bootstrap-tag) bootstrap_tag="$2"; shift 2 ;;
      --bootstrap-sha256) bootstrap_sha256="$2"; shift 2 ;;
      --allow-latest) allow_latest=1; shift 1 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      --stage-dir) wasi_bundle_stage="$2"; shift 2 ;;
      --libzed-dir) libzed_dir="$2"; shift 2 ;;
      --require-libzed) require_libzed=1; shift 1 ;;
      --skip-libzed) skip_libzed=1; shift 1 ;;
      --use-bootstrap-host) use_bootstrap_host=1; shift 1 ;;
      --no-archive) no_archive=1; shift 1 ;;
      *) die "unknown build-wasi argument: $1" ;;
    esac
  done
  [ -n "$tag_name" ] || die "--tag is required"
  if [ -z "$wasi_bundle_stage" ]; then
    wasi_bundle_stage="$REPO_ROOT/dist/stage/zedpl-${tag_name}-wasm32-wasi"
  fi

  mkdir -p "$REPO_ROOT/dist" "$out_dir"
  local stage_dir
  stage_dir="$(mktemp -d "$REPO_ROOT/dist/wasi_stage.XXXXXX")"
  _CLEANUP_WASI_STAGE="$stage_dir"

  local host_tgt host_stage host_out host_zedc host_zedc_cross
  host_tgt="$(detect_host_target_id)"
  host_stage="$stage_dir/host_stage"
  host_out="$stage_dir/host_out"

  if [ "$use_bootstrap_host" -eq 1 ]; then
    if [ -z "$bootstrap_bin" ]; then
      bootstrap_bin="$(download_bootstrap_binary "$bootstrap_tag" "" "$allow_latest" "$bootstrap_sha256")"
    else
      verify_local_bootstrap_binary "$bootstrap_bin" "$bootstrap_tag" "$bootstrap_sha256" "$host_tgt" >/dev/null
    fi
    host_zedc="$bootstrap_bin"
    host_zedc_cross="$bootstrap_bin"
    echo "==> Using fully bootstrapped host compiler directly for WASI build (--use-bootstrap-host): ${host_zedc_cross}" >&2
  else
    local -a native_args=(
      --target "$host_tgt"
      --tag "$tag_name"
      --zero-c-shim
      --skip-plugins
      --stage-dir "$host_stage"
      --out-dir "$host_out"
    )
    [ -n "$bootstrap_bin" ] && native_args+=(--bootstrap-bin "$bootstrap_bin")
    [ -n "$bootstrap_tag" ] && native_args+=(--bootstrap-tag "$bootstrap_tag")
    [ -n "$bootstrap_sha256" ] && native_args+=(--bootstrap-sha256 "$bootstrap_sha256")
    [ "$allow_latest" -eq 1 ] && native_args+=(--allow-latest)

    cmd_build_native "${native_args[@]}"
    host_zedc="$host_stage/bin/zedc"
    host_zedc_cross="$host_stage/bin/zedc-cross"
    [ -x "$host_zedc_cross" ] || host_zedc_cross="$host_zedc"
  fi

  cd "$REPO_ROOT"
  local wasi_src
  wasi_src="$(stage_versioned_source_tree "$tag_name" "$stage_dir")"
  local wasi_main="$wasi_src/zed/selfhost/stage1_driver/wasi_main.zed"
  local wasi_cross_main=""
  if [ -f "$wasi_src/zed/selfhost/stage1_driver/wasi_cross_main.zed" ]; then
    wasi_cross_main="$wasi_src/zed/selfhost/stage1_driver/wasi_cross_main.zed"
  elif [ -f "$wasi_src/zed/selfhost/zedc_full/wasi_cross_main.zed" ]; then
    wasi_cross_main="$wasi_src/zed/selfhost/zedc_full/wasi_cross_main.zed"
  fi

  local out_wasm="$out_dir/zedc-wasm32-wasi.wasm"
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" check --deny-warnings --dot-assign "$wasi_main"
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc_cross" build --target wasm32-wasip1 --wasi --dot-assign \
    "$wasi_main" -o "$out_wasm"
  wasm-validate "$out_wasm"

  if [ -z "$wasi_cross_main" ]; then
    die "missing required wasi_cross_main.zed entry file; refusing to alias zedc.wasm as zedc-cross.wasm"
  fi
  local cross_wasm="$stage_dir/zedc-cross.wasm"
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" check --deny-warnings --dot-assign "$wasi_cross_main"
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc_cross" build --target wasm32-wasip1 --wasi --dot-assign \
    "$wasi_cross_main" -o "$cross_wasm"
  wasm-validate "$cross_wasm"

  local expected_ver wasi_ver wasi_ver_json
  expected_ver="$(validate_release_tag "$tag_name")"
  wasi_ver="$(wasmtime run "$out_wasm" version | tr -d '\r\n')"
  echo "wasi_ver=$wasi_ver"
  if [ "$wasi_ver" != "zed-wasi ${expected_ver} (pure-zed wasm32-wasip1)" ]; then
    die "WASI binary printed version '${wasi_ver}' which does not match expected tag version '${expected_ver}'"
  fi
  wasi_ver_json="$(wasmtime run "$out_wasm" version --json | tr -d '\r\n')"
  if ! printf '%s\n' "$wasi_ver_json" | grep -Fq "\"version\":\"${expected_ver}\""; then
    die "WASI binary JSON version '${wasi_ver_json}' does not match expected tag version '${expected_ver}'"
  fi

  # Run cross-OS/ISA syscall tests and WASI smoke execution under wasmtime (Q2 fail-closed on 0 tests).
  local -a wasi_test_env=(ZED_S1_VERIFY_LIVE_ZERO=1)
  if [ "$use_bootstrap_host" -eq 1 ]; then
    ensure_host_pure_rt_for_emit_cross_rt "$host_zedc" "wasm32-wasi"
    if [ -n "${_ENSURED_HOST_RT_ARCHIVE:-}" ] && [ -n "${_ENSURED_HOST_RT_START:-}" ]; then
      wasi_test_env+=(
        ZED_PURE_RT_ARCHIVE="$_ENSURED_HOST_RT_ARCHIVE"
        ZED_RT_PURE_ARCHIVE="$_ENSURED_HOST_RT_ARCHIVE"
        ZED_START_OBJ="$_ENSURED_HOST_RT_START"
        ZED_PURE_RT_START="$_ENSURED_HOST_RT_START"
      )
    fi
  fi
  local wasi_test_f wasi_test_out wasi_test_cnt=0
  for wasi_test_f in \
    zed/tests/cross_os_isa/syscalls_and_intrinsics_test.zed \
    zed/lib/arch/arch_test.zed; do
    env "${wasi_test_env[@]}" "$host_zedc" check --deny-warnings --dot-assign "$wasi_test_f"
    wasi_test_out="$(env "${wasi_test_env[@]}" "$host_zedc" test --no-cache --dot-assign "$wasi_test_f" 2>&1)"
    printf '%s\n' "$wasi_test_out"
    assert_nonzero_test_output "$wasi_test_f" "$wasi_test_out"
    wasi_test_cnt=$((wasi_test_cnt + 1))
  done
  [ "$wasi_test_cnt" -gt 0 ] || die "Q2 fail-closed: WASI pre-smoke test loop ran 0 files"

  local wasi_smoke_zed="$stage_dir/wasi_smoke.zed"
  local wasi_smoke_wasm="$stage_dir/wasi_smoke.wasm"
  printf 'main() -> int = bitXor(6 * 7, 0);\n' > "$wasi_smoke_zed"
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc_cross" build --target wasm32-wasip1 --wasi --dot-assign \
    "$wasi_smoke_zed" -o "$wasi_smoke_wasm"
  wasm-validate "$wasi_smoke_wasm"
  local wasi_smoke="" wasi_smoke_rc=0
  wasi_smoke="$(wasmtime run "$wasi_smoke_wasm" | tr -d '\r\n')" || wasi_smoke_rc=$?
  echo "wasi_smoke=${wasi_smoke:-$wasi_smoke_rc} (rc=${wasi_smoke_rc})"
  if [ "$wasi_smoke_rc" -eq 0 ]; then
    [ "$wasi_smoke" = "42" ] || die "WASI smoke check failed: expected stdout '42' on rc=0 (got '${wasi_smoke}')"
  elif [ "$wasi_smoke_rc" -ne 42 ] || [ -n "$wasi_smoke" ]; then
    die "WASI smoke check failed: expected exit code 42 with empty stdout (got stdout='${wasi_smoke}', rc=${wasi_smoke_rc})"
  fi

  # Run pure-Zed WASI test suite via freshly built host zedc + wasmtime validation
  # (skip redundant native 4-bin test-suite when --use-bootstrap-host is set; native-os-isa covers it).
  if [ "$use_bootstrap_host" -eq 0 ]; then
    cmd_test_suite --bin-dir "$host_stage/bin" --tag "$tag_name"
  fi
  if [ -f "$host_stage/share/zed/bootstrap_seed.json" ] || [ "$use_bootstrap_host" -eq 1 ]; then
    local wasi_sha256 host_seed_sha256 host_seed_ver host_seed_src
    wasi_sha256="$(sha256_file "$out_wasm" | tr '[:upper:]' '[:lower:]')"
    host_seed_sha256="$(sha256_file "$host_zedc" | tr '[:upper:]' '[:lower:]')"
    host_seed_ver="$("$host_zedc" --version 2>/dev/null | awk 'NR==1{gsub(/\r/,""); p=$0} END{if(p!="") print p}' || true)"
    host_seed_src="staged-host-zedc"
    [ "$use_bootstrap_host" -eq 1 ] && host_seed_src="bootstrap-host-zedc"
    record_bootstrap_seed_provenance \
      "${out_wasm}.seed.json" \
      "$host_tgt" "wasm32-wasip1" "$tag_name" \
      "$host_seed_src" "$tag_name" "$host_zedc" "$host_seed_sha256" 1 \
      "build-wasi" "$host_seed_ver" 0 "" \
      "$(basename "$out_wasm")" "$wasi_sha256"
  fi

  stage_wasi_bundle "$wasi_bundle_stage" "$out_wasm" "$cross_wasm" "$tag_name" "$stage_dir" "${out_wasm}.seed.json" "$libzed_dir" "$require_libzed" "$skip_libzed" "$host_zedc"
  local out_cross_wasm="$out_dir/zedc-cross-wasm32-wasi.wasm"
  cp "$wasi_bundle_stage/bin/zedc-cross.wasm" "$out_cross_wasm"
  chmod 0644 "$out_cross_wasm"
  wasm-validate "$out_cross_wasm"
  if [ "$no_archive" -eq 0 ] && command -v tar >/dev/null 2>&1; then
    package_release_archive "$wasi_bundle_stage" "wasm32-wasi" "$tag_name" "$out_dir" 1 0 "$require_libzed" >/dev/null
  fi
}

cmd_stage_libzed_3tier() {
  local target_id="" tag_name="" stage_dir="" libzed_dir="" src_dir="" zir_dir="" lib_file="" lib_subdir="lib" ld_override=""
  while [ $# -gt 0 ]; do
    case "$1" in
      --target) target_id="$2"; shift 2 ;;
      --tag) tag_name="$2"; shift 2 ;;
      --stage-dir) stage_dir="$2"; shift 2 ;;
      --libzed-dir) libzed_dir="$2"; shift 2 ;;
      --libzed-src-dir|--src-dir) src_dir="$2"; shift 2 ;;
      --libzed-zir-dir|--zir-dir) zir_dir="$2"; shift 2 ;;
      --libzed-lib-file|--lib-file) lib_file="$2"; shift 2 ;;
      --lib-subdir) lib_subdir="$2"; shift 2 ;;
      --ld) ld_override="$2"; shift 2 ;;
      *) die "unknown stage-libzed-3tier argument: $1" ;;
    esac
  done
  [ -n "$target_id" ] || target_id="$(detect_host_target_id)"
  validate_supported_target "$target_id"
  [ -n "$tag_name" ] || tag_name="$(resolve_source_tag)"
  [ -n "$stage_dir" ] || die "--stage-dir is required for stage-libzed-3tier"
  local tmp_build
  tmp_build="$(mktemp -d "${TMPDIR:-/tmp}/zed_stage_libzed_3tier.XXXXXX")"
  _CLEANUP_SRC_STAGE="$tmp_build"
  stage_libzed_3tier_bundle "$stage_dir" "$target_id" "$tag_name" "$tmp_build" \
    "$libzed_dir" "$src_dir" "$zir_dir" "$lib_file" "$lib_subdir" "$ld_override"
  cleanup_wasi_stage "$_CLEANUP_SRC_STAGE"
  _CLEANUP_SRC_STAGE=""
}

cmd_stage_backends() {
  local target_id="" stage_dir="" cc_override="" ld_override="" tag_name="" compiler_bin=""
  local zero_c_shim=1 allow_c_plugins=0 pure_zed_plugins=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --target) target_id="$2"; shift 2 ;;
      --stage-dir) stage_dir="$2"; shift 2 ;;
      --cc) cc_override="$2"; shift 2 ;;
      --ld) ld_override="$2"; shift 2 ;;
      --tag) tag_name="$2"; shift 2 ;;
      --compiler) compiler_bin="$2"; shift 2 ;;
      --zero-c-shim) zero_c_shim=1; shift 1 ;;
      --legacy-c-shim|--rt-shim) forbid_legacy_c_shim_in_release "$1" ;;
      --pure-zed-plugins) pure_zed_plugins=1; shift 1 ;;
      --allow-c-plugins) allow_c_plugins=1; shift 1 ;;
      *) die "unknown stage-backends argument: $1" ;;
    esac
  done
  [ -n "$target_id" ] || target_id="$(detect_host_target_id)"
  validate_supported_target "$target_id"
  [ -n "$stage_dir" ] || die "--stage-dir is required"
  if [ "$pure_zed_plugins" -eq 1 ] && [ "$allow_c_plugins" -eq 1 ]; then
    die "--pure-zed-plugins and --allow-c-plugins cannot be combined"
  fi
  if [ "$zero_c_shim" -eq 1 ] && ! is_wasi_target "$target_id" && [ "$allow_c_plugins" -ne 1 ] && [ "$pure_zed_plugins" -ne 1 ]; then
    die "--zero-c-shim refuses C-template backend plugin compilation via scripts/build_backend_dynlibs.sh (12 native ZABI v1 plugins still require a C compiler; omit plugins, pass --pure-zed-plugins, or pass --allow-c-plugins to opt in explicitly)"
  fi
  local cc_bin="" ld_bin="" tmp_build
  if [ "$pure_zed_plugins" -eq 1 ]; then
    if [ -n "$cc_override" ]; then
      die "--pure-zed-plugins forbids --cc '${cc_override}' (0 C compiler invocations)"
    fi
    if ! is_wasi_target "$target_id"; then
      ld_bin="$(pick_zero_c_shim_linker "$ld_override" "$target_id")"
    fi
  elif ! is_wasi_target "$target_id"; then
    cc_bin="$(pick_c_compiler "$cc_override" "$target_id")"
  fi
  tmp_build="$(mktemp -d "${TMPDIR:-/tmp}/zed_stage_backends.XXXXXX")"
  _CLEANUP_SRC_STAGE="$tmp_build"
  stage_backend_dynlibs_bundle "$stage_dir" "$target_id" "$cc_bin" "$tmp_build" "$tag_name" "$compiler_bin" "$zero_c_shim" "$allow_c_plugins" "$pure_zed_plugins" "$ld_bin"
  cleanup_wasi_stage "$_CLEANUP_SRC_STAGE"
  _CLEANUP_SRC_STAGE=""
}

cmd_stage_wasi_bundle() {
  local tag_name="" zedc_wasm="" cross_wasm="" stage_dir="" out_dir="$REPO_ROOT/dist/out"
  local package_archive=0 seed_json="" libzed_dir="" require_libzed=0 skip_libzed=0
  local compiler_bin="${ZED_EMIT_ZIR_BIN:-${ZED_COMPILER:-${ZEDC:-}}}"
  while [ $# -gt 0 ]; do
    case "$1" in
      --tag) tag_name="$2"; shift 2 ;;
      --zedc-wasm) zedc_wasm="$2"; shift 2 ;;
      --cross-wasm) cross_wasm="$2"; shift 2 ;;
      --stage-dir) stage_dir="$2"; shift 2 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      --seed-json) seed_json="$2"; shift 2 ;;
      --libzed-dir) libzed_dir="$2"; shift 2 ;;
      --compiler) compiler_bin="$2"; shift 2 ;;
      --require-libzed) require_libzed=1; shift 1 ;;
      --skip-libzed) skip_libzed=1; shift 1 ;;
      --package-archive) package_archive=1; shift 1 ;;
      *) die "unknown stage-wasi-bundle argument: $1" ;;
    esac
  done
  [ -n "$tag_name" ] || die "--tag is required"
  [ -n "$zedc_wasm" ] || die "--zedc-wasm is required"
  [ -n "$cross_wasm" ] || die "--cross-wasm is required"
  validate_release_tag "$tag_name" >/dev/null
  if [ -z "$stage_dir" ]; then
    stage_dir="$REPO_ROOT/dist/stage/zedpl-${tag_name}-wasm32-wasi"
  fi
  local tmp_build
  tmp_build="$(mktemp -d "${TMPDIR:-/tmp}/zed_stage_wasi_bundle.XXXXXX")"
  _CLEANUP_SRC_STAGE="$tmp_build"
  stage_wasi_bundle "$stage_dir" "$zedc_wasm" "$cross_wasm" "$tag_name" "$tmp_build" "$seed_json" "$libzed_dir" "$require_libzed" "$skip_libzed" "$compiler_bin"
  cleanup_wasi_stage "$_CLEANUP_SRC_STAGE"
  _CLEANUP_SRC_STAGE=""
  if [ "$package_archive" -eq 1 ]; then
    package_release_archive "$stage_dir" "wasm32-wasi" "$tag_name" "$out_dir" 1 0 "$require_libzed"
  fi
}

cmd_stage_pure_rt() {
  local stage_dir="" compiler_bin="" v21_compiler="" target_id=""
  local pure_rt_archive="" pure_start_obj="" dry_run=0 tier0_only=0
  local valgrind_slab=0 jobs_override="" strict_compiler_env=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --stage-dir|--out-dir) stage_dir="$2"; shift 2 ;;
      --compiler) compiler_bin="$2"; shift 2 ;;
      --v21-compiler) v21_compiler="$2"; shift 2 ;;
      --target) target_id="$2"; shift 2 ;;
      --pure-rt-archive) pure_rt_archive="$2"; shift 2 ;;
      --pure-start-obj) pure_start_obj="$2"; shift 2 ;;
      --valgrind-slab) valgrind_slab=1; shift 1 ;;
      --jobs) jobs_override="$2"; shift 2 ;;
      --strict-compiler-env) strict_compiler_env=1; shift 1 ;;
      --dry-run) dry_run=1; shift 1 ;;
      --tier0-only) tier0_only=1; shift 1 ;;
      *) die "unknown stage-pure-rt argument: $1" ;;
    esac
  done
  [ -n "$stage_dir" ] || die "--stage-dir is required for stage-pure-rt"
  if [ -n "$jobs_override" ]; then
    case "$jobs_override" in
      ''|*[!0-9]*|0) die "--jobs must be a positive integer (got: ${jobs_override})" ;;
    esac
  fi
  [ -n "$target_id" ] || target_id="$(detect_host_target_id)"
  validate_supported_target "$target_id"
  is_supported_zero_c_shim_target "$target_id" \
    || die "stage-pure-rt pure-Zed runtime units support native ELF/Mach-O/PE targets only (got: ${target_id})"
  stage_pure_rt_bundle "$stage_dir" "$compiler_bin" "$v21_compiler" "$pure_rt_archive" "$pure_start_obj" "$dry_run" "$target_id" "$tier0_only" "$valgrind_slab" "$jobs_override" "$strict_compiler_env"
}

cmd_print_link_cmd() {
  local target_id="" ld_override="" start_obj="" pure_archive="" zed_obj="" out_exe="" strip_flag=1
  while [ $# -gt 0 ]; do
    case "$1" in
      --target) target_id="$2"; shift 2 ;;
      --ld) ld_override="$2"; shift 2 ;;
      --start-obj) start_obj="$2"; shift 2 ;;
      --pure-rt-archive) pure_archive="$2"; shift 2 ;;
      --obj) zed_obj="$2"; shift 2 ;;
      --out) out_exe="$2"; shift 2 ;;
      --no-strip) strip_flag=0; shift 1 ;;
      --cc) die "--zero-c-shim forbids --cc '${2:-}' on print-link-cmd" ;;
      *) die "unknown print-link-cmd argument: $1" ;;
    esac
  done
  [ -n "$target_id" ] || target_id="$(detect_host_target_id)"
  validate_supported_target "$target_id"
  [ -n "$start_obj" ] || start_obj="lib/zed/rt/zed_start.o"
  [ -n "$pure_archive" ] || pure_archive="lib/zed/rt/libzed_rt_pure.a"
  [ -n "$zed_obj" ] || zed_obj="app.o"
  if [ -z "$out_exe" ]; then
    if is_windows_target "$target_id"; then out_exe="app.exe"; else out_exe="app"; fi
  fi
  format_zero_c_shim_link_cmd "$ld_override" "$target_id" "$start_obj" "$pure_archive" "$zed_obj" "$out_exe" "$strip_flag"
}

cmd_link_zero_c_shim() {
  local target_id="" ld_override="" start_obj="" pure_archive="" zed_obj="" out_exe="" strip_flag=1
  while [ $# -gt 0 ]; do
    case "$1" in
      --target) target_id="$2"; shift 2 ;;
      --ld) ld_override="$2"; shift 2 ;;
      --start-obj) start_obj="$2"; shift 2 ;;
      --pure-rt-archive) pure_archive="$2"; shift 2 ;;
      --obj) zed_obj="$2"; shift 2 ;;
      --out) out_exe="$2"; shift 2 ;;
      --no-strip) strip_flag=0; shift 1 ;;
      --cc) die "--zero-c-shim forbids --cc '${2:-}' on link-zero-c-shim" ;;
      *) die "unknown link-zero-c-shim argument: $1" ;;
    esac
  done
  [ -n "$target_id" ] || target_id="$(detect_host_target_id)"
  validate_supported_target "$target_id"
  [ -n "$start_obj" ] || die "--start-obj is required for link-zero-c-shim"
  [ -n "$pure_archive" ] || die "--pure-rt-archive is required for link-zero-c-shim"
  [ -n "$zed_obj" ] || die "--obj is required for link-zero-c-shim"
  [ -n "$out_exe" ] || die "--out is required for link-zero-c-shim"
  link_stage_binary_zero_c_shim "$ld_override" "$target_id" "$start_obj" "$pure_archive" "$zed_obj" "$out_exe" "$strip_flag"
}

cmd_package_archive() {
  local target_id="" tag_name="" stage_dir="" out_dir="$REPO_ROOT/dist/out" zero_c_shim=1 skip_plugins=0 require_libzed=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --target) target_id="$2"; shift 2 ;;
      --tag) tag_name="$2"; shift 2 ;;
      --stage-dir) stage_dir="$2"; shift 2 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      --zero-c-shim) zero_c_shim=1; shift 1 ;;
      --legacy-c-shim|--rt-shim) forbid_legacy_c_shim_in_release "$1" ;;
      --skip-plugins) skip_plugins=1; shift 1 ;;
      --require-libzed) require_libzed=1; shift 1 ;;
      *) die "unknown package-archive argument: $1" ;;
    esac
  done
  [ -n "$target_id" ] || die "--target is required"
  validate_supported_target "$target_id"
  [ -n "$tag_name" ] || die "--tag is required"
  validate_release_tag "$tag_name" >/dev/null
  if [ -z "$stage_dir" ]; then
    stage_dir="$REPO_ROOT/dist/stage/zedpl-${tag_name}-${target_id}"
  fi
  package_release_archive "$stage_dir" "$target_id" "$tag_name" "$out_dir" "$zero_c_shim" "$skip_plugins" "$require_libzed"
}

cmd_resolve_tag() {
  [ $# -eq 0 ] || die "resolve-tag accepts no arguments"
  resolve_source_tag
}

cmd_resolve_commit() {
  [ $# -eq 0 ] || die "resolve-commit accepts no arguments"
  resolve_build_commit
}

cmd_sync_commit() {
  local commit_val="" cli_targets_file="" cli_parse_flags_file=""
  while [ $# -gt 0 ]; do
    case "$1" in
      --commit) commit_val="$2"; shift 2 ;;
      --cli-targets-file) cli_targets_file="$2"; shift 2 ;;
      --cli-parse-flags-file) cli_parse_flags_file="$2"; shift 2 ;;
      *) die "unknown sync-commit argument: $1" ;;
    esac
  done
  [ -n "$commit_val" ] || commit_val="$(resolve_build_commit)"
  if [ -z "$cli_targets_file" ] && [ -z "$cli_parse_flags_file" ]; then
    sync_build_commit "$commit_val" "$CLI_TARGETS_ZED"
    if [ -f "$CLI_PARSE_FLAGS_ZED" ]; then
      sync_zedc_full_build_commit "$commit_val" "$CLI_PARSE_FLAGS_ZED"
    fi
  else
    if [ -n "$cli_targets_file" ]; then
      sync_build_commit "$commit_val" "$cli_targets_file"
    fi
    if [ -n "$cli_parse_flags_file" ]; then
      sync_zedc_full_build_commit "$commit_val" "$cli_parse_flags_file"
    fi
  fi
}

cmd_build_stage1() {
  local target_id="" tag_name="" bootstrap_bin="" bootstrap_tag="" bootstrap_sha256="" cc_override=""
  local out_bin="" allow_latest=0 commit_override=""
  local zero_c_shim=1 ld_override="" pure_rt_archive="${ZED_RT_PURE_ARCHIVE:-}" pure_start_obj="${ZED_START_OBJ:-}"
  while [ $# -gt 0 ]; do
    case "$1" in
      --target) target_id="$2"; shift 2 ;;
      --tag) tag_name="$2"; shift 2 ;;
      --commit) commit_override="$2"; shift 2 ;;
      --bootstrap-bin) bootstrap_bin="$2"; shift 2 ;;
      --bootstrap-tag) bootstrap_tag="$2"; shift 2 ;;
      --bootstrap-sha256) bootstrap_sha256="$2"; shift 2 ;;
      --allow-latest) allow_latest=1; shift 1 ;;
      --cc) cc_override="$2"; shift 2 ;;
      --ld) ld_override="$2"; shift 2 ;;
      --zero-c-shim) zero_c_shim=1; shift 1 ;;
      --legacy-c-shim|--rt-shim) forbid_legacy_c_shim_in_release "$1" ;;
      --pure-rt-archive) pure_rt_archive="$2"; shift 2 ;;
      --pure-start-obj) pure_start_obj="$2"; shift 2 ;;
      --out) out_bin="$2"; shift 2 ;;
      *) die "unknown build-stage1 argument: $1" ;;
    esac
  done
  [ -n "$target_id" ] || target_id="$(detect_host_target_id)"
  validate_supported_target "$target_id"
  [ -n "$tag_name" ] || tag_name="$(resolve_source_tag)"
  [ "$zero_c_shim" -eq 1 ] || forbid_legacy_c_shim_in_release "build-stage1"
  is_supported_zero_c_shim_target "$target_id" \
    || die "--zero-c-shim pure-Zed runtime units support native ELF/Mach-O/PE targets only (got: ${target_id})"
  if [ -n "$cc_override" ]; then
    die "--zero-c-shim forbids --cc '${cc_override}' on build-stage1 (use --ld ld.lld, ld64.lld, or lld-link)"
  fi
  local expected_ver expected_commit ext=""
  expected_ver="$(validate_release_tag "$tag_name")"
  if [ -n "$commit_override" ]; then
    expected_commit="$(validate_build_commit "$commit_override")"
  else
    expected_commit="$(resolve_build_commit)"
  fi
  if is_windows_target "$target_id"; then ext=".exe"; fi
  if [ -z "$out_bin" ]; then
    out_bin="$REPO_ROOT/dist/out/zed-stage1-${target_id}${ext}"
  fi
  [ -f "$STAGE1_MAIN" ] || die "stage1 main source not found: ${STAGE1_MAIN}"

  local ld_bin build_dir boot_emit_mode host_tgt
  local seed_source="" seed_tag="" seed_sha256="" seed_verified=0 seed_version=""
  host_tgt="$(detect_host_target_id)"
  ld_bin="$(pick_zero_c_shim_linker "$ld_override" "$target_id")"
  build_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_stage1_build.XXXXXX")"
  mkdir -p "$(dirname "$out_bin")"

  if [ -z "$bootstrap_bin" ]; then
    bootstrap_bin="$(download_bootstrap_binary "$bootstrap_tag" "" "$allow_latest" "$bootstrap_sha256")"
    seed_sha256="$(sha256_file "$bootstrap_bin" | tr '[:upper:]' '[:lower:]')"
    if [ -n "${ZED_BOOTSTRAP_BIN:-}" ]; then
      seed_source="env-bin"
      seed_tag="${bootstrap_tag:-local}"
      if [ -n "${bootstrap_sha256:-${ZED_BOOTSTRAP_SHA256:-}}" ] \
        || { [ -n "$bootstrap_tag" ] && pinned_bootstrap_sha256 "$bootstrap_tag" "$host_tgt" >/dev/null 2>&1; }; then
        seed_verified=1
      fi
    elif [ "$allow_latest" -eq 1 ]; then
      seed_source="allow-latest"
      seed_tag="latest"
      seed_verified=1
    else
      seed_source="pinned-tag"
      seed_tag="${bootstrap_tag:-$DEFAULT_BOOTSTRAP_TAG}"
      seed_verified=1
    fi
  else
    if [ -n "$bootstrap_tag" ] && [ "$allow_latest" -eq 1 ]; then
      die "--allow-latest cannot be combined with --bootstrap-tag (${bootstrap_tag})"
    fi
    local local_seed_check
    local_seed_check="$(verify_local_bootstrap_binary "$bootstrap_bin" "$bootstrap_tag" "$bootstrap_sha256" "$host_tgt")"
    seed_source="explicit-bin"
    seed_tag="${bootstrap_tag:-local}"
    seed_sha256="${local_seed_check#*:}"
    if [ "${local_seed_check%%:*}" = "verified" ]; then
      seed_verified=1
    fi
  fi
  boot_emit_mode="$(detect_emit_obj_mode "$bootstrap_bin" "$target_id")"
  seed_version="$("$bootstrap_bin" --version 2>/dev/null | awk 'NR==1{gsub(/\r/,""); p=$0} END{if(p!="") print p}' || true)"

  local pure_rt_stage="$build_dir/pure_rt_stage"
  _CLEANUP_SRC_STAGE="$build_dir"
  stage_pure_rt_bundle "$pure_rt_stage" "$bootstrap_bin" "" "$pure_rt_archive" "$pure_start_obj" 0 "$target_id"
  local staged_pure_ar="$pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
  local staged_pure_start="$pure_rt_stage/lib/zed/rt/zed_start.o"

  local staged_src staged_s1_main
  staged_src="$(stage_versioned_source_tree "$tag_name" "$build_dir" "$expected_commit" "$target_id")"
  staged_s1_main="$staged_src/zed/selfhost/stage1_driver/main.zed"
  check_zero_c_shim_precompile_symbols "$staged_pure_ar" "$staged_pure_start" --target "$target_id" "$staged_s1_main"

  echo "==> Building pure-Zed Zero-C-Shim stage1 (${expected_ver}, commit ${expected_commit}) for ${target_id}..."
  emit_boot_obj "$bootstrap_bin" "$target_id" "$build_dir/stage1.o" 0 "$boot_emit_mode" "$staged_s1_main"
  link_stage_binary_zero_c_shim "$ld_bin" "$target_id" "$staged_pure_start" "$staged_pure_ar" "$build_dir/stage1.o" "$out_bin"

  cleanup_wasi_stage "$_CLEANUP_SRC_STAGE"
  _CLEANUP_SRC_STAGE=""

  if [ "$target_id" = "$(detect_host_target_id)" ]; then
    verify_cli_version_output "$out_bin" "$expected_ver"
    verify_stage1_commit_output "$out_bin" "$expected_commit"
  fi
  local out_s1_sha256
  out_s1_sha256="$(sha256_file "$out_bin" | tr '[:upper:]' '[:lower:]')"
  record_bootstrap_seed_provenance \
    "${out_bin}.seed.json" \
    "$host_tgt" "$target_id" "$tag_name" \
    "$seed_source" "$seed_tag" "$bootstrap_bin" "$seed_sha256" "$seed_verified" \
    "$boot_emit_mode" "$seed_version" 0 "" \
    "$(basename "$out_bin")" "$out_s1_sha256"
  echo "==> Built verified pure-Zed Zero-C-Shim stage1 binary: ${out_bin} (version=${expected_ver}, commit=${expected_commit}, seed_sha256=${seed_sha256})"
}

cmd_check_version_sync() {
  local flake_file="$REPO_ROOT/flake.nix"
  local version_file="$VERSION_INFO_ZED"
  local homebrew_tmpl="$REPO_ROOT/packaging/homebrew/zedpl.rb.tmpl"
  while [ $# -gt 0 ]; do
    case "$1" in
      --flake) flake_file="$2"; shift 2 ;;
      --version-file) version_file="$2"; shift 2 ;;
      --homebrew-tmpl) homebrew_tmpl="$2"; shift 2 ;;
      *) die "unknown check-version-sync argument: $1" ;;
    esac
  done
  [ -f "$flake_file" ] || die "flake.nix not found: ${flake_file}"
  [ -f "$version_file" ] || die "version_info.zed not found: ${version_file}"
  local flake_ver zed_ver
  flake_ver="$(sed -n 's/^[[:space:]]*version[[:space:]]*=[[:space:]]*"\([^"]*\)".*/\1/p' "$flake_file" | awk 'NR==1{p=$0} END{if(p!="") print p}')"
  zed_ver="$(sed -n 's/^ZED_TOOL_VERSION:[[:space:]]*Utf8String[[:space:]]*=[[:space:]]*"\([^"]*\)";.*/\1/p' "$version_file" | awk 'NR==1{p=$0} END{if(p!="") print p}')"
  [ -n "$flake_ver" ] || die "could not extract version from ${flake_file}"
  [ -n "$zed_ver" ] || die "could not extract ZED_TOOL_VERSION from ${version_file}"
  validate_release_tag "$flake_ver" >/dev/null
  validate_release_tag "$zed_ver" >/dev/null
  if [ "$flake_ver" != "$zed_ver" ]; then
    die "version mismatch: ${flake_file} has '${flake_ver}' but ${version_file} has '${zed_ver}'"
  fi
  if [ -f "$homebrew_tmpl" ]; then
    if ! grep -Eq '^[[:space:]]*version[[:space:]]+"__VERSION__"[[:space:]]*$' "$homebrew_tmpl"; then
      die "R5: ${homebrew_tmpl} must derive version from __VERSION__ template placeholder (not a hardcoded version)"
    fi
    if ! grep -Fq 'v__VERSION__/zedpl-v__VERSION__-' "$homebrew_tmpl"; then
      die "R5: ${homebrew_tmpl} release URLs must derive tag from v__VERSION__"
    fi
    if grep -Eq '^[[:space:]]*version[[:space:]]+"[0-9]+\.[0-9]+' "$homebrew_tmpl"; then
      die "R5: ${homebrew_tmpl} must not hardcode a numeric SemVer version"
    fi
  fi
  echo "VERSION_SYNC_OK (${flake_ver})"
}

cmd_sync_version() {
  local tag_name="" version_file="$VERSION_INFO_ZED"
  while [ $# -gt 0 ]; do
    case "$1" in
      --tag) tag_name="$2"; shift 2 ;;
      --version-file) version_file="$2"; shift 2 ;;
      *) die "unknown sync-version argument: $1" ;;
    esac
  done
  [ -n "$tag_name" ] || die "--tag is required"
  sync_tool_version "$tag_name" "$version_file"
}

# ==============================================================================
# BOOT v28 Full 6-Stage Zero-C-Shim Fixpoint & Release Pipeline (B3 + B7)
# ==============================================================================

BOOT_LEGACY_C_SHIM_FILES=(
  "zed/selfhost/stage1_driver/rt_shim.c"
  "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h"
  "zed/selfhost/zedc_full/mcp_tty_bridge.c"
  "zed/selfhost/stage1_driver/mcp_tty_bridge.c"
  "zed/selfhost/stage1_driver/main_shim.c"
  "main_shim.c"
)

boot_run_with_timeout() {
  local secs="$1"
  shift
  if [ "$secs" -gt 0 ] && command -v timeout >/dev/null 2>&1; then
    timeout "$secs" "$@"
  else
    "$@"
  fi
}

boot_check_legacy_c_shims_absent() {
  local allow_shim_present="${1:-0}"
  local repo_root="${2:-$REPO_ROOT}"
  local -a present=()
  local rel
  for rel in "${BOOT_LEGACY_C_SHIM_FILES[@]}"; do
    if [ -e "${repo_root}/${rel}" ]; then
      present+=("$rel")
    fi
  done
  if [ "${#present[@]}" -gt 0 ] && [ "$allow_shim_present" != "1" ]; then
    die "Stage 1 FAIL-CLOSED: ${#present[@]} legacy C shim file(s) still present on disk: ${present[*]} (remove them or pass --allow-shim-present)"
  fi
  printf '%d\n' "${#present[@]}"
}

boot_audit_readelf_rc_relocs() {
  local target_path="$1"
  local out_json="$2"
  [ -s "$target_path" ] || die "boot_audit_readelf_rc_relocs: missing artifact: ${target_path}"
  command -v readelf >/dev/null 2>&1 || die "readelf is required for Perceus RC relocation telemetry"
  command -v node >/dev/null 2>&1 || die "node is required for Perceus RC relocation telemetry"
  node - "$target_path" "$out_json" <<'NODE'
const { spawn } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");
const readline = require("node:readline");

const [targetPath, outJson] = process.argv.slice(2);
const CORE_SYMS = ["s1_rc_dup", "s1_rc_drop", "s1_int_drop", "s1_box_alloc"];
const EXT_SYMS = [
  "s1_rc_inc", "s1_rc_dup_tagged", "s1_rc_drop_tagged",
  "s1_rc_dup_taglist", "s1_rc_drop_taglist", "s1_int_dup",
  "s1_box_alloc_big", "s1_box_clone", "s1_box_set", "s1_box_take_field",
];
const ALL_SYMS = [...CORE_SYMS, ...EXT_SYMS];
const ALL_SET = new Set(ALL_SYMS);

const makeZero = () => Object.fromEntries(ALL_SYMS.map((s) => [s, 0]));
const perSymbol = makeZero();
const byMemberRaw = new Map();
let curMember = path.basename(targetPath);
let totalRelocs = 0;

const RELA_FILE_RE = /^File:\s+.*\(([^)]+)\)\s*$/;
const RELA_SYM_RE = /^\s*[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+\S+\s+[0-9a-fA-F]+\s+([A-Za-z0-9_.$@]+)/;

const child = spawn("readelf", ["-r", "-W", targetPath], { stdio: ["ignore", "pipe", "pipe"] });
let stderrBuf = "";
child.stderr.on("data", (chunk) => {
  if (stderrBuf.length < 65536) stderrBuf += chunk.toString("utf8");
});
child.on("error", (err) => {
  console.error(`readelf -r -W spawn failed on ${targetPath}: ${err.message}`);
  process.exit(1);
});

const rl = readline.createInterface({ input: child.stdout, crlfDelay: Infinity });
rl.on("line", (line) => {
  const mf = line.match(RELA_FILE_RE);
  if (mf) {
    curMember = mf[1];
    if (!byMemberRaw.has(curMember)) byMemberRaw.set(curMember, makeZero());
    return;
  }
  const ms = line.match(RELA_SYM_RE);
  if (!ms) return;
  totalRelocs += 1;
  const sym = ms[1].split("@", 1)[0];
  if (ALL_SET.has(sym)) {
    perSymbol[sym] += 1;
    if (!byMemberRaw.has(curMember)) byMemberRaw.set(curMember, makeZero());
    byMemberRaw.get(curMember)[sym] += 1;
  }
});

let rlDone = false;
let exitCode = null;
const finish = () => {
  if (!rlDone || exitCode === null) return;
  if (exitCode !== 0) {
    console.error(`readelf -r -W failed on ${targetPath} (rc=${exitCode}): ${stderrBuf.trim()}`);
    process.exit(1);
  }
  const coreTotal = CORE_SYMS.reduce((acc, s) => acc + perSymbol[s], 0);
  const allTotal = ALL_SYMS.reduce((acc, s) => acc + perSymbol[s], 0);
  const byMember = {};
  for (const m of [...byMemberRaw.keys()].sort()) {
    const cnts = byMemberRaw.get(m);
    const nonZero = {};
    for (const s of ALL_SYMS) if (cnts[s] > 0) nonZero[s] = cnts[s];
    byMember[m] = {
      core_rc_total: CORE_SYMS.reduce((acc, s) => acc + cnts[s], 0),
      all_rc_box_total: ALL_SYMS.reduce((acc, s) => acc + cnts[s], 0),
      per_symbol: nonZero,
    };
  }
  const payload = {
    artifact: path.basename(targetPath),
    per_symbol: perSymbol,
    core_rc_total: coreTotal,
    all_rc_box_total: allTotal,
    total_relocations: totalRelocs,
    member_count: byMemberRaw.size > 0 ? byMemberRaw.size : 1,
    by_member: byMember,
  };
  fs.writeFileSync(outJson, JSON.stringify(payload, null, 2) + "\n", "utf8");
};
rl.on("close", () => { rlDone = true; finish(); });
child.on("close", (code) => { exitCode = code === null ? 1 : code; finish(); });
NODE
}

boot_compute_rc_reloc_delta() {
  local base_json="$1"
  local cand_json="$2"
  local base_label="$3"
  local cand_label="$4"
  local out_json="$5"
  node - "$base_json" "$cand_json" "$base_label" "$cand_label" "$out_json" <<'NODE'
const fs = require("node:fs");
const [baseJson, candJson, baseLabel, candLabel, outJson] = process.argv.slice(2);
const base = JSON.parse(fs.readFileSync(baseJson, "utf8"));
const cand = JSON.parse(fs.readFileSync(candJson, "utf8"));

const pctDelta = (b, c) => (b === 0 ? (c === 0 ? 0.0 : null) : Math.round((10000 * (c - b)) / b) / 100);
const allSyms = Object.keys(base.per_symbol || {});
const deltaBySym = {};
const pctBySym = {};
for (const sym of allSyms) {
  const b = (base.per_symbol || {})[sym] || 0;
  const c = (cand.per_symbol || {})[sym] || 0;
  deltaBySym[sym] = c - b;
  pctBySym[sym] = pctDelta(b, c);
}

const bMembers = base.by_member || {};
const cMembers = cand.by_member || {};
const allMembers = [...new Set([...Object.keys(bMembers), ...Object.keys(cMembers)])].sort();
const changed = [];
for (const m of allMembers) {
  const bm = bMembers[m] || { core_rc_total: 0, all_rc_box_total: 0 };
  const cm = cMembers[m] || { core_rc_total: 0, all_rc_box_total: 0 };
  const cd = cm.core_rc_total - bm.core_rc_total;
  const ad = cm.all_rc_box_total - bm.all_rc_box_total;
  if (cd !== 0 || ad !== 0) {
    changed.push({
      member: m,
      baseline_core_rc: bm.core_rc_total,
      candidate_core_rc: cm.core_rc_total,
      core_rc_delta: cd,
      baseline_all_rc_box: bm.all_rc_box_total,
      candidate_all_rc_box: cm.all_rc_box_total,
      all_rc_box_delta: ad,
    });
  }
}
changed.sort((a, b) => (a.core_rc_delta - b.core_rc_delta) || (a.all_rc_box_delta - b.all_rc_box_delta) || a.member.localeCompare(b.member));

const payload = {
  baseline_label: baseLabel,
  candidate_label: candLabel,
  baseline_per_symbol: base.per_symbol,
  candidate_per_symbol: cand.per_symbol,
  delta_by_symbol: deltaBySym,
  pct_delta_by_symbol: pctBySym,
  baseline_core_rc_total: base.core_rc_total,
  candidate_core_rc_total: cand.core_rc_total,
  core_rc_delta: cand.core_rc_total - base.core_rc_total,
  core_rc_pct_delta: pctDelta(base.core_rc_total, cand.core_rc_total),
  baseline_all_rc_box_total: base.all_rc_box_total,
  candidate_all_rc_box_total: cand.all_rc_box_total,
  all_rc_box_delta: cand.all_rc_box_total - base.all_rc_box_total,
  all_rc_box_pct_delta: pctDelta(base.all_rc_box_total, cand.all_rc_box_total),
  baseline_total_relocations: base.total_relocations,
  candidate_total_relocations: cand.total_relocations,
  total_relocations_delta: cand.total_relocations - base.total_relocations,
  changed_member_count: changed.length,
  top_member_deltas: changed.slice(0, 20),
};
fs.writeFileSync(outJson, JSON.stringify(payload, null, 2) + "\n", "utf8");
NODE
}

boot_audit_static_zero_shim_elf() {
  local label="$1"
  local exe_path="$2"
  local forbid_legacy_token="${3:-0}"
  local out_json="$4"
  node - "$label" "$exe_path" "$forbid_legacy_token" "$out_json" <<'NODE'
const { spawnSync } = require("node:child_process");
const crypto = require("node:crypto");
const fs = require("node:fs");

const [label, exePath, forbidLegacyStr, outJson] = process.argv.slice(2);
const forbidLegacy = forbidLegacyStr === "1";
const fail = (msg) => {
  console.error(`[${label}] ${msg}`);
  process.exit(1);
};

if (!fs.existsSync(exePath)) fail(`missing binary: ${exePath}`);
const st = fs.lstatSync(exePath);
if (st.isSymbolicLink() || !st.isFile() || st.size === 0) {
  fail(`expected non-empty regular non-symlink binary: ${exePath}`);
}

function run(cmd, allowFail = false) {
  const r = spawnSync(cmd[0], cmd.slice(1), { encoding: "utf8", maxBuffer: 128 * 1024 * 1024 });
  if (!allowFail && r.status !== 0) {
    fail(`command failed (${cmd.join(" ")}): ${(r.stderr || r.stdout || "").trim()}`);
  }
  return r;
}

const hdr = run(["readelf", "-h", exePath]).stdout;
for (const tok of ["ELF64", "EXEC (Executable file)", "X86-64"]) {
  if (!hdr.includes(tok)) fail(`readelf -h missing ${JSON.stringify(tok)}`);
}

const dyn = run(["readelf", "-d", exePath]).stdout;
const needed = dyn.split(/\r?\n/).filter((l) => l.includes("NEEDED"));
if (!dyn.toLowerCase().includes("no dynamic section") || needed.length > 0) {
  fail(`dynamic section / NEEDED entries forbidden (found ${needed.length})`);
}

const phdrs = run(["readelf", "-l", exePath]).stdout;
if (phdrs.includes("INTERP") || phdrs.includes("DYNAMIC")) {
  fail("forbidden PT_INTERP or PT_DYNAMIC program header present");
}

const lddProc = run(["ldd", exePath], true);
const lddOut = `${lddProc.stdout || ""}\n${lddProc.stderr || ""}`.toLowerCase();
if (!lddOut.includes("not a dynamic executable") && !lddOut.includes("statically linked")) {
  fail(`ldd did not confirm static executable: ${lddOut.trim()}`);
}

const nmU = run(["nm", "-u", exePath]).stdout;
const undefs = [];
for (const line of nmU.split(/\r?\n/)) {
  const parts = line.trim().split(/\s+/).filter(Boolean);
  if (parts.length === 2 && parts[0] === "U") undefs.push(parts[1]);
}
if (undefs.length > 0) {
  fail(`nm -u reported ${undefs.length} undefined symbol(s): ${undefs.slice(0, 15).join(", ")}`);
}

const nmProc = run(["nm", exePath], true);
if (nmProc.status !== 0) {
  fail(`nm failed (unstripped binary required for pre-strip audit): ${(nmProc.stderr || "").trim()}`);
}
const definedSyms = new Set();
const allSyms = new Set();
for (const line of (nmProc.stdout || "").split(/\r?\n/)) {
  const parts = line.trim().split(/\s+/).filter(Boolean);
  if (parts.length >= 3) {
    allSyms.add(parts[2]);
    if (parts[1] !== "U") definedSyms.add(parts[2]);
  } else if (parts.length === 2) {
    allSyms.add(parts[1]);
  }
}

for (const req of ["_start", "zed_main", "s1_init_argv", "s1_int_return_main", "g_s1_live_objects", "s1_verify_live_zero"]) {
  if (!definedSyms.has(req)) fail(`missing required runtime symbol: ${req}`);
}

const FORB_SUBSTRS = ["rt_shim", "main_shim", "mcp_tty_bridge", "libc", "__libc_start_main", "crt1", "scrt1", "glibc", "dlopen"];
const FORB_EXACT = new Set(["malloc", "calloc", "realloc", "free", "printf", "fprintf", "puts", "fopen", "fclose", "exit", "_exit", "main"]);
const PURE_PREDICATES = new Set(["rt_kernel_ext_rtke_os_portable_raw__is_libc_crt"]);
const forbidden = [];
for (const sym of [...allSyms].sort()) {
  if (PURE_PREDICATES.has(sym)) continue;
  if (sym.includes("$") && !sym.startsWith("zed$entry$")) continue;
  if (FORB_EXACT.has(sym) || FORB_SUBSTRS.some((tok) => sym.toLowerCase().includes(tok))) {
    forbidden.push(sym);
  }
}
if (forbidden.length > 0) {
  fail(`forbidden C-shim/libc symbol(s) found: ${forbidden.slice(0, 20).join(", ")}`);
}

const startDis = run(["objdump", "-d", "--disassemble=_start", exePath]).stdout;
for (const tok of ["<_start>:", "syscall", "$0xe7"]) {
  if (!startDis.includes(tok)) fail(`objdump _start missing ${JSON.stringify(tok)}`);
}
const zedMainDis = run(["objdump", "-d", "--disassemble=zed_main", exePath]).stdout;
if (!zedMainDis.includes("<zed_main>:")) fail("objdump missing <zed_main>:");
const verifyDis = run(["objdump", "-d", "--disassemble=s1_verify_live_zero", exePath]).stdout;
if (!verifyDis.includes("<s1_verify_live_zero>:")) fail("objdump missing <s1_verify_live_zero>:");

const raw = fs.readFileSync(exePath);
const legacyToken = "E_HOST_ONLY_" + "COMPILER";
let legacyHits = 0;
if (forbidLegacy) {
  const needle = Buffer.from(legacyToken, "utf8");
  let pos = 0;
  while (pos >= 0 && pos <= raw.length - needle.length) {
    const hit = raw.indexOf(needle, pos);
    if (hit < 0) break;
    legacyHits += 1;
    pos = hit + needle.length;
  }
  if (legacyHits > 0) {
    fail(`forbidden legacy token ${legacyToken} leaked into ${exePath} (${legacyHits} hit(s))`);
  }
}

let textBytes = 0;
const secOut = run(["readelf", "-S", "-W", exePath]).stdout;
for (const line of secOut.split(/\r?\n/)) {
  const m = line.match(/\.text\s+PROGBITS\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+([0-9a-fA-F]+)/);
  if (m) { textBytes = parseInt(m[1], 16); break; }
}

const sha256 = crypto.createHash("sha256").update(raw).digest("hex");
const payload = {
  path: exePath,
  bytes: st.size,
  text_bytes: textBytes,
  sha256,
  needed_count: 0,
  pt_interp_count: 0,
  pt_dynamic_count: 0,
  undef_count: 0,
  defined_symbol_count: definedSyms.size,
  forbidden_sym_count: 0,
  legacy_host_token_hits: legacyHits,
};
fs.writeFileSync(outJson, JSON.stringify(payload, null, 2) + "\n", "utf8");
NODE
}

boot_audit_4bin_nm_tree_shake() {
  local bin_name="$1"
  local artifact_path="$2"
  local out_json="$3"
  node - "$bin_name" "$artifact_path" "$out_json" <<'NODE'
const { spawnSync } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");

const [binName, artifactPath, outJson] = process.argv.slice(2);
const SPECS = {
  zedc: {
    forbidden: [
      "fpga_kintex7", "be_kintex7", "kintex7_bitstream", "emit_kintex7",
      "ptx", "spirv", "be_mcu", "libzed_be_", "os_dynlib",
      "cross_live_loader", "cross_dynlib_dispatch", "cross_main",
      "zedi_main", "zedsh_main", "repl_tty",
    ],
  },
  "zedc-cross": {
    forbidden: ["zedi_main", "zedsh_main", "repl_tty", "dispatch_zedi_repl", "dispatch_zedsh_shell"],
  },
  zedi: {
    forbidden: [
      "kintex7", "ptx", "spirv", "be_mcu", "libzed_be_", "os_dynlib",
      "cross_live_loader", "stage1_driver$compiler", "lower_expr", "ir_opt_",
      "x64_full", "elf64_emit", "arm64_", "riscv64_", "wasm_", "compiler_cli_core",
      "zedsh_main", "dispatch_zedsh_shell",
    ],
  },
  zedsh: {
    forbidden: [
      "kintex7", "ptx", "spirv", "be_mcu", "libzed_be_", "os_dynlib",
      "cross_live_loader", "stage1_driver$compiler", "lower_expr", "ir_opt_",
      "x64_full", "elf64_emit", "arm64_", "riscv64_", "wasm_", "compiler_cli_core",
      "zedi_main", "dispatch_zedi_repl",
    ],
  },
};

const spec = SPECS[binName];
if (!spec) {
  console.error(`unknown standalone binary for tree-shake audit: ${binName}`);
  process.exit(1);
}
const r = spawnSync("nm", ["--defined-only", artifactPath], { encoding: "utf8", maxBuffer: 128 * 1024 * 1024 });
if (r.status !== 0) {
  console.error(`nm --defined-only failed on ${artifactPath}: ${(r.stderr || "").trim()}`);
  process.exit(1);
}
const syms = new Set();
for (const line of (r.stdout || "").split(/\r?\n/)) {
  const parts = line.trim().split(/\s+/).filter(Boolean);
  if (parts.length >= 3) syms.add(parts[2]);
}
const hits = [];
const metaNotes = [];
for (const sym of [...syms].sort()) {
  const low = sym.toLowerCase();
  if (spec.forbidden.some((tok) => low.includes(tok))) {
    hits.push(sym);
  }
}
if (hits.length > 0) {
  console.error(
    `tree-shake nm symbol separation FAILED for ${binName} (${path.basename(artifactPath)}): ` +
      `forbidden symbol(s): ${hits.slice(0, 15).join(", ")}`,
  );
  process.exit(1);
}
const payload = {
  binary: binName,
  artifact: path.basename(artifactPath),
  defined_symbol_count: syms.size,
  forbidden_hits: 0,
  inert_metadata_symbols: metaNotes,
  ok: true,
};
fs.writeFileSync(outJson, JSON.stringify(payload, null, 2) + "\n", "utf8");
NODE
}

boot_verify_fixpoint_equal() {
  local s3_o="$1"
  local s4_o="$2"
  local s3_exe="$3"
  local s4_exe="$4"
  local s2_o="${5:-}"
  local out_json="$6"
  node - "$s3_o" "$s4_o" "$s3_exe" "$s4_exe" "$s2_o" "$out_json" <<'NODE'
const crypto = require("node:crypto");
const fs = require("node:fs");

const [s3O, s4O, s3Exe, s4Exe, s2O, outJson] = process.argv.slice(2);
const fail = (msg) => { console.error(msg); process.exit(1); };

function firstDiff(pa, pb) {
  const a = fs.readFileSync(pa);
  const b = fs.readFileSync(pb);
  const lim = Math.min(a.length, b.length);
  for (let i = 0; i < lim; i++) if (a[i] !== b[i]) return i;
  return a.length === b.length ? -1 : lim;
}
function digest(p) {
  if (!fs.existsSync(p) || fs.statSync(p).size === 0) fail(`fixpoint missing/empty artifact: ${p}`);
  const buf = fs.readFileSync(p);
  return { bytes: buf.length, sha256: crypto.createHash("sha256").update(buf).digest("hex") };
}

const d3o = digest(s3O);
const d4o = digest(s4O);
if (d3o.sha256 !== d4o.sha256 || d3o.bytes !== d4o.bytes) {
  fail(
    `BOOT v28 FIXPOINT FAILURE: s3.o != s4.o! ` +
      `s3.o=(${d3o.bytes}B sha256=${d3o.sha256}) vs s4.o=(${d4o.bytes}B sha256=${d4o.sha256}), ` +
      `first_diff_offset=${firstDiff(s3O, s4O)}`,
  );
}

const d3e = digest(s3Exe);
const d4e = digest(s4Exe);
if (d3e.sha256 !== d4e.sha256 || d3e.bytes !== d4e.bytes) {
  fail(
    `BOOT v28 FIXPOINT FAILURE: linked s3 != s4! ` +
      `s3=(${d3e.bytes}B sha256=${d3e.sha256}) vs s4=(${d4e.bytes}B sha256=${d4e.sha256}), ` +
      `first_diff_offset=${firstDiff(s3Exe, s4Exe)}`,
  );
}

const res = {
  s3_o_sha256: d3o.sha256,
  s4_o_sha256: d4o.sha256,
  s3_o_bytes: d3o.bytes,
  s4_o_bytes: d4o.bytes,
  s3_o_eq_s4_o: true,
  s3_sha256: d3e.sha256,
  s4_sha256: d4e.sha256,
  s3_bytes: d3e.bytes,
  s4_bytes: d4e.bytes,
  s3_eq_s4: true,
  zero_leak_strict_env: true,
};
if (s2O && fs.existsSync(s2O) && fs.statSync(s2O).size > 0) {
  const d2o = digest(s2O);
  res.s2_o_sha256 = d2o.sha256;
  res.s2_o_bytes = d2o.bytes;
  res.s2_o_eq_s3_o = d2o.sha256 === d3o.sha256;
}
fs.writeFileSync(outJson, JSON.stringify(res, null, 2) + "\n", "utf8");
NODE
}

boot_audit_4bin_cli_and_size() {
  local bin_dir="$1"
  local boot_dir="$2"
  local timeout_secs="${3:-300}"
  local out_json="$4"
  node - "$bin_dir" "$boot_dir" "$timeout_secs" "$out_json" <<'NODE'
const { spawnSync } = require("node:child_process");
const crypto = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");

const [binDir, bootDir, timeoutStr, outJson] = process.argv.slice(2);
const timeoutMs = Number(timeoutStr) * 1000;
const LEGACY_TOKEN = "E_HOST_ONLY_" + "COMPILER";
const fail = (msg) => { console.error(msg); process.exit(1); };

function hasForbiddenBinLib(p) {
  const norm = String(p).replace(/\\/g, "/").replace(/\/+/g, "/").toLowerCase();
  const padded = `/${norm.replace(/^\/+|\/+$/g, "")}/`;
  return padded.includes("/bin/lib/") || padded.includes("/bin/lib64/");
}

const strictEnv = { ZED_S1_VERIFY_LIVE_ZERO: "1", ZED_RT_STRICT: "1" };
function execBin(name, argv, expectRc) {
  const exe = path.join(binDir, name);
  if (!fs.existsSync(exe)) fail(`missing executable for CLI audit: ${exe}`);
  const r = spawnSync(exe, argv, { encoding: "utf8", env: strictEnv, timeout: timeoutMs, maxBuffer: 16 * 1024 * 1024 });
  if (r.error) fail(`${name} ${argv.join(" ")} failed to run: ${r.error.message}`);
  if (r.status === 86) fail(`LEAK TRAP (rc=86, g_s1_live_objects != 0) running ${name} ${argv.join(" ")}`);
  const out = r.stdout || "";
  const err = r.stderr || "";
  if (out.includes(LEGACY_TOKEN) || err.includes(LEGACY_TOKEN)) {
    fail(`forbidden legacy token ${LEGACY_TOKEN} leaked in output of ${name} ${argv.join(" ")}`);
  }
  if (expectRc !== null && r.status !== expectRc) {
    fail(`${name} ${argv.join(" ")} returned rc=${r.status}, expected ${expectRc}\nstdout:\n${out}\nstderr:\n${err}`);
  }
  return { status: r.status, stdout: out, stderr: err };
}

// Distinct SHA-256 + tree-shake size delta
const binBytes = {};
const objBytes = {};
const exeShas = new Set();
for (const name of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
  const ep = path.join(binDir, name);
  const op = path.join(bootDir, `${name}.o`);
  if (!fs.existsSync(ep) || fs.statSync(ep).size === 0) fail(`missing/empty binary: ${ep}`);
  binBytes[name] = fs.statSync(ep).size;
  exeShas.add(crypto.createHash("sha256").update(fs.readFileSync(ep)).digest("hex"));
  if (fs.existsSync(op) && fs.statSync(op).size > 0) objBytes[name] = fs.statSync(op).size;
}
if (exeShas.size !== 4) fail("4 standalone binaries did not produce 4 distinct SHA-256 digests");
if (binBytes["zedc"] >= binBytes["zedc-cross"]) {
  fail(`tree-shaking size regression: zedc (${binBytes["zedc"]}B) >= zedc-cross (${binBytes["zedc-cross"]}B)`);
}
if (objBytes["zedc"] && objBytes["zedc-cross"] && objBytes["zedc"] >= objBytes["zedc-cross"]) {
  fail(`tree-shaking .o size regression: zedc.o (${objBytes["zedc"]}B) >= zedc-cross.o (${objBytes["zedc-cross"]}B)`);
}

// 1. zedc
const vZedc = execBin("zedc", ["--version"], 0);
const hZedc = execBin("zedc", ["--help"], 0);
const tZedc = execBin("zedc", ["build", "--target", "aarch64-linux", "a.zed"], 2);
if (vZedc.stderr || !vZedc.stdout.includes("host-only static")) fail(`unexpected zedc --version: ${JSON.stringify(vZedc)}`);
if (hZedc.stderr) fail(`zedc --help wrote stderr: ${hZedc.stderr}`);
for (const flag of ["--target", "--backend-dir", "--list-backends", "--part", "--emit"]) {
  if (hZedc.stdout.includes(flag)) fail(`host-only zedc --help leaked cross flag ${flag}`);
}
if (!tZedc.stderr.toLowerCase().includes("unrecognized option")) {
  fail(`host-only zedc build --target did not reject as unrecognized option: ${tZedc.stderr}`);
}

// 2. zedc-cross
const vCross = execBin("zedc-cross", ["--version"], 0);
const hCross = execBin("zedc-cross", ["--help"], 0);
const lbCross = execBin("zedc-cross", ["--list-backends", "--json"], 0);
if (vCross.stderr || !vCross.stdout.includes("zedc-cross")) fail(`unexpected zedc-cross --version: ${JSON.stringify(vCross)}`);
if (hCross.stderr) fail(`zedc-cross --help wrote stderr: ${hCross.stderr}`);
for (const flag of ["--target", "--backend-dir", "--list-backends", "--part", "--emit"]) {
  if (!hCross.stdout.includes(flag)) fail(`zedc-cross --help missing required cross flag ${flag}`);
}
if (lbCross.stderr) fail(`zedc-cross --list-backends --json wrote stderr: ${lbCross.stderr}`);
let lbData;
try {
  lbData = JSON.parse(lbCross.stdout);
} catch (e) {
  fail(`zedc-cross --list-backends --json emitted invalid JSON: ${e.message}\n${lbCross.stdout}`);
}
const searchDirs = lbData.search_dirs || lbData.dirs || [];
for (const d of searchDirs) {
  if (hasForbiddenBinLib(d)) fail(`zedc-cross --list-backends search_dir violates non-bin/lib invariant: ${d}`);
}
const beCount = Array.isArray(lbData.be_libs) ? lbData.be_libs.length : Number(lbData.be_count || 0);
const osCount = Array.isArray(lbData.os_libs) ? lbData.os_libs.length : Number(lbData.os_count || 0);
if (beCount !== 8 || osCount !== 4) {
  fail(`zedc-cross --list-backends --json expected 8 be + 4 os libs, got be=${beCount} os=${osCount}`);
}

// 3. zedi
const vZedi = execBin("zedi", ["--version"], 0);
const hZedi = execBin("zedi", ["--help"], 0);
const tZedi = execBin("zedi", ["--target", "x86_64-linux"], 2);
const eZedi = execBin("zedi", ["-e", "21 * 2"], 0);
if (vZedi.stderr || !vZedi.stdout.includes("zedi")) fail(`unexpected zedi --version: ${JSON.stringify(vZedi)}`);
if (hZedi.stderr || !hZedi.stdout.includes("--eval") || hZedi.stdout.includes("--target") || hZedi.stdout.includes("-c <CODE>") || hZedi.stdout.includes("--list-backends")) {
  fail(`zedi --help failed CLI isolation check`);
}
if (eZedi.stderr || eZedi.stdout !== "42\n") fail(`zedi -e '21 * 2' expected '42\\n', got ${JSON.stringify(eZedi)}`);

// 4. zedsh
const vZedsh = execBin("zedsh", ["--version"], 0);
const hZedsh = execBin("zedsh", ["--help"], 0);
const tZedsh = execBin("zedsh", ["--target", "x86_64-linux"], 2);
const cZedsh = execBin("zedsh", ["-c", "21 * 2"], 0);
if (vZedsh.stderr || !vZedsh.stdout.includes("zedsh")) fail(`unexpected zedsh --version: ${JSON.stringify(vZedsh)}`);
if (hZedsh.stderr || !hZedsh.stdout.includes("-c") || hZedsh.stdout.includes("--target") || hZedsh.stdout.includes("--eval") || hZedsh.stdout.includes("--list-backends")) {
  fail(`zedsh --help failed CLI isolation check`);
}
if (cZedsh.stderr || cZedsh.stdout !== "42\n") fail(`zedsh -c '21 * 2' expected '42\\n', got ${JSON.stringify(cZedsh)}`);

if (new Set([hZedc.stdout, hCross.stdout, hZedi.stdout, hZedsh.stdout]).size !== 4) {
  fail("4 standalone binaries did not emit 4 distinct --help banners");
}

const savedBytes = binBytes["zedc-cross"] - binBytes["zedc"];
const savedPct = Math.round((10000 * savedBytes) / binBytes["zedc-cross"]) / 100;
const payload = {
  cli_disjointness: {
    ok: true,
    zero_leaks_verified: true,
    zero_legacy_host_only_token: true,
    distinct_help_banners: 4,
    zedc: { version: vZedc.stdout.trim(), has_target_in_help: false, target_reject_rc: tZedc.status },
    "zedc-cross": { version: vCross.stdout.trim(), has_target_in_help: true, be_count: beCount, os_count: osCount, search_dirs: searchDirs },
    zedi: { version: vZedi.stdout.trim(), has_target_in_help: false, target_reject_rc: tZedi.status, eval_smoke_ok: true },
    zedsh: { version: vZedsh.stdout.trim(), has_target_in_help: false, target_reject_rc: tZedsh.status, cmd_smoke_ok: true },
  },
  tree_shake_size_delta: {
    bin_bytes: binBytes,
    obj_bytes: objBytes,
    zedc_smaller_than_zedc_cross: true,
    zedc_vs_zedc_cross_saved_bytes: savedBytes,
    zedc_vs_zedc_cross_saved_pct: savedPct,
    zedi_vs_zedc_cross_saved_bytes: binBytes["zedc-cross"] - binBytes["zedi"],
    zedsh_vs_zedc_cross_saved_bytes: binBytes["zedc-cross"] - binBytes["zedsh"],
  },
};
fs.writeFileSync(outJson, JSON.stringify(payload, null, 2) + "\n", "utf8");
NODE
}

boot_audit_12_zabi_plugins() {
  local out_dir="$1"
  local out_json="$2"
  node - "$out_dir" "$out_json" <<'NODE'
const { spawnSync } = require("node:child_process");
const crypto = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");

const [outDir, outJson] = process.argv.slice(2);
const fail = (msg) => { console.error(msg); process.exit(1); };

const CANONICAL_BE = [
  "libzed_be_x64", "libzed_be_arm64", "libzed_be_riscv64", "libzed_be_wasm",
  "libzed_be_kintex7", "libzed_be_ptx", "libzed_be_spirv", "libzed_be_mcu",
];
const CANONICAL_OS = [
  "libzed_os_linux", "libzed_os_macos", "libzed_os_windows", "libzed_os_wasi",
];
const CANONICAL_12 = [...CANONICAL_BE, ...CANONICAL_OS];
const REQ_EXPORTS = ["__zed_zabi_v1_dispatch", "__zed_zabi_v1_init", "__zed_zabi_v1_manifest"];
const MAGIC = Buffer.from([0x5a, 0x41, 0x42, 0x49, 0x00, 0x01, 0x00, 0x00]); // ZABI\0\1\0\0

function hasForbiddenBinLib(p) {
  const norm = String(p).replace(/\\/g, "/").replace(/\/+/g, "/").toLowerCase();
  const padded = `/${norm.replace(/^\/+|\/+$/g, "")}/`;
  return padded.includes("/bin/lib/") || padded.includes("/bin/lib64/");
}

function walkCheckNoBinLib(root, cur) {
  for (const ent of fs.readdirSync(cur, { withFileTypes: true })) {
    const full = path.join(cur, ent.name);
    const rel = path.relative(root, full);
    if (hasForbiddenBinLib(rel)) fail(`forbidden bin/lib layout artifact discovered: ${full}`);
    if (ent.isDirectory() && !ent.isSymbolicLink()) walkCheckNoBinLib(root, full);
  }
}

walkCheckNoBinLib(outDir, outDir);
for (const bad of [path.join(outDir, "bin/lib"), path.join(outDir, "bin/lib64")]) {
  if (fs.existsSync(bad)) fail(`forbidden bin/lib directory exists: ${bad}`);
}

const backendsDir = path.join(outDir, "lib/zed/backends");
if (!fs.existsSync(backendsDir) || !fs.statSync(backendsDir).isDirectory()) {
  fail(`missing backends plugin directory: ${backendsDir}`);
}

function run(cmd) {
  const r = spawnSync(cmd[0], cmd.slice(1), { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  if (r.status !== 0) fail(`command failed (${cmd.join(" ")}): ${(r.stderr || "").trim()}`);
  return r.stdout || "";
}

const plugins = [];
for (const stem of CANONICAL_12) {
  const soPath = path.join(backendsDir, `${stem}.so`);
  if (!fs.existsSync(soPath) || fs.statSync(soPath).size === 0) fail(`missing or empty ZABI v1 plugin: ${soPath}`);
  const hdr = run(["readelf", "-h", soPath]);
  for (const tok of ["ELF64", "DYN (Shared object file)", "X86-64"]) {
    if (!hdr.includes(tok)) fail(`[${stem}] readelf -h missing ${JSON.stringify(tok)}`);
  }
  const dyn = run(["readelf", "-d", soPath]);
  const needed = dyn.split(/\r?\n/).filter((l) => l.includes("NEEDED"));
  if (needed.length > 0) fail(`[${stem}] pure-Zed ZABI v1 plugin has forbidden NEEDED deps: ${needed.join("; ")}`);
  if (!dyn.includes(`[${stem}.so]`)) fail(`[${stem}] readelf -d missing SONAME [${stem}.so]`);
  const phdrs = run(["readelf", "-l", soPath]);
  if (phdrs.includes("INTERP")) fail(`[${stem}] plugin has forbidden PT_INTERP`);

  const nmDef = run(["nm", "-D", "--defined-only", soPath]);
  const exported = [...new Set(
    nmDef.split(/\r?\n/).map((l) => l.trim().split(/\s+/)).filter((p) => p.length >= 3).map((p) => p[2]),
  )].sort();
  if (exported.length !== 3 || REQ_EXPORTS.some((s, i) => exported[i] !== s)) {
    fail(`[${stem}] ZABI v1 export contract violation: expected=${JSON.stringify(REQ_EXPORTS)} got=${JSON.stringify(exported)}`);
  }

  const nmU = run(["nm", "-D", "-u", soPath]);
  const undefs = nmU.split(/\r?\n/).map((l) => l.trim().split(/\s+/)).filter((p) => p.length === 2 && p[0] === "U").map((p) => p[1]);
  if (undefs.length > 0) fail(`[${stem}] ZABI v1 plugin has unresolved dynamic symbols: ${undefs.join(", ")}`);

  const raw = fs.readFileSync(soPath);
  if (!raw.includes(MAGIC)) fail(`[${stem}] plugin missing 8-byte ZABI\\0\\1\\0\\0 manifest magic`);

  plugins.push({
    stem,
    kind: stem.startsWith("libzed_be_") ? "be" : "os",
    path: soPath,
    bytes: raw.length,
    sha256: crypto.createHash("sha256").update(raw).digest("hex"),
    soname: `${stem}.so`,
    needed_count: 0,
    pt_interp_count: 0,
    undef_count: 0,
    zabi_exports: exported,
    manifest_magic_ok: true,
  });
}

const payload = {
  backends_dir: backendsDir,
  zero_bin_lib_layout: true,
  c_compiler_invocations: 0,
  plugin_count: plugins.length,
  be_count: plugins.filter((p) => p.kind === "be").length,
  os_count: plugins.filter((p) => p.kind === "os").length,
  plugins,
};
fs.writeFileSync(outJson, JSON.stringify(payload, null, 2) + "\n", "utf8");
NODE
}

boot_write_json_atomic() {
  local dst_path="$1"
  local src_json_file="$2"
  local parent tmp_file
  parent="$(dirname "$dst_path")"
  mkdir -p "$parent"
  tmp_file="$(mktemp "${parent}/.$(basename "$dst_path").XXXXXX")"
  cp "$src_json_file" "$tmp_file"
  chmod 0644 "$tmp_file"
  mv -f "$tmp_file" "$dst_path"
}

cmd_boot_fixpoint() {
  local stage0="" out_dir="" jobs="" selfhost_timeout=1800 cmd_timeout=300
  local ld_override="" allow_shim_present=0 dry_run=0 json_mode=0 keep_workdir=0
  local reuse_s2_obj=""
  while [ $# -gt 0 ]; do
    case "$1" in
      --stage0) stage0="$2"; shift 2 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      --jobs) jobs="$2"; shift 2 ;;
      --selfhost-timeout) selfhost_timeout="$2"; shift 2 ;;
      --timeout) cmd_timeout="$2"; shift 2 ;;
      --ld) ld_override="$2"; shift 2 ;;
      --reuse-s2-obj) reuse_s2_obj="$2"; shift 2 ;;
      --allow-shim-present) allow_shim_present=1; shift 1 ;;
      --dry-run) dry_run=1; shift 1 ;;
      --json) json_mode=1; shift 1 ;;
      --keep-workdir) keep_workdir=1; shift 1 ;;
      *) die "unknown boot-fixpoint argument: $1" ;;
    esac
  done

  [ -n "$stage0" ] || die "--stage0 is required for boot-fixpoint"
  [ -n "$out_dir" ] || die "--out-dir is required for boot-fixpoint"
  if [ -z "$jobs" ]; then
    jobs="$(detect_cpu_jobs)"
    if [ "$jobs" -gt 8 ]; then jobs=8; fi
  fi
  case "$jobs" in ''|*[!0-9]*|0) die "--jobs must be a positive integer (got: ${jobs})" ;; esac
  case "$selfhost_timeout" in ''|*[!0-9]*|0) die "--selfhost-timeout must be a positive integer (got: ${selfhost_timeout})" ;; esac
  case "$cmd_timeout" in ''|*[!0-9]*|0) die "--timeout must be a positive integer (got: ${cmd_timeout})" ;; esac

  local host_tgt
  host_tgt="$(detect_host_target_id)"
  [ "$host_tgt" = "x86_64-linux" ] || die "boot-fixpoint requires Linux x86_64 host (got: ${host_tgt})"
  [ -f "$stage0" ] && [ -x "$stage0" ] || die "executable --stage0 compiler not found: ${stage0}"
  assert_not_bin_lib_prefix "$out_dir"
  local norm_out="$out_dir"
  while [ "$norm_out" != "/" ] && [ "${norm_out%/}" != "$norm_out" ]; do
    norm_out="${norm_out%/}"
  done
  case "$norm_out" in
    bin|./bin|*/bin)
      die "refusing bin/ as --out-dir (pass install prefix, never bin/): ${out_dir}"
      ;;
  esac
  local ld_bin
  ld_bin="$(pick_zero_c_shim_linker "$ld_override" "x86_64-linux")"
  local req_tool
  for req_tool in ar objcopy readelf nm ldd objdump bash node; do
    command -v "$req_tool" >/dev/null 2>&1 || die "required host tool missing on PATH for boot-fixpoint: ${req_tool}"
  done

  local req_src
  for req_src in \
    zed/selfhost/stage1_driver/main.zed \
    scripts/build_backend_dynlibs.sh \
    zed/backend/zabi_v1/zabi_v1_manifest_table.zed \
    zed/backend/zabi_v1/zabi_v1_plugin_abi.zed \
    zed/backend/zabi_v1/zabi_v1_elf64_emit.zed \
    zed/selfhost/bins/zedc_host/main.zed \
    zed/selfhost/bins/zedc_cross/main.zed \
    zed/selfhost/bins/zedi/main.zed \
    zed/selfhost/bins/zedsh/main.zed; do
    [ -f "${REPO_ROOT}/${req_src}" ] || die "required repository source missing for boot-fixpoint: ${req_src}"
  done
  local stem
  for stem in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}"; do
    [ -f "${REPO_ROOT}/zed/backend/plugins/be_${stem#libzed_be_}_plugin.zed" ] \
      || die "missing backend plugin source: zed/backend/plugins/be_${stem#libzed_be_}_plugin.zed"
  done
  for stem in "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
    [ -f "${REPO_ROOT}/zed/backend/os_plugins/os_${stem#libzed_os_}_plugin.zed" ] \
      || die "missing OS plugin source: zed/backend/os_plugins/os_${stem#libzed_os_}_plugin.zed"
  done

  local present_shims
  present_shims="$(boot_check_legacy_c_shims_absent "$allow_shim_present" "$REPO_ROOT")"
  local stage0_sha stage0_bytes
  stage0_sha="$(sha256_file "$stage0" | tr '[:upper:]' '[:lower:]')"
  stage0_bytes="$(wc -c < "$stage0" | tr -d '[:space:]')"

  if [ "$dry_run" -eq 1 ]; then
    node - "$REPO_ROOT" "$norm_out" "$stage0" "$stage0_sha" "$stage0_bytes" "$ld_bin" "$jobs" "$selfhost_timeout" "$cmd_timeout" "$present_shims" "$allow_shim_present" <<'NODE'
const path = require("node:path");
const [
  repoRoot, outDir, stage0, stage0Sha, stage0Bytes, ldBin,
  jobs, selfhostTimeout, cmdTimeout, presentShims, allowShim,
] = process.argv.slice(2);
const resolvedOut = path.resolve(outDir);
const bootDir = path.join(resolvedOut, "boot");
const binDir = path.join(resolvedOut, "bin");
const rtDir = path.join(resolvedOut, "lib/zed/rt");
const beDir = path.join(resolvedOut, "lib/zed/backends");
const plan = {
  schema: "zed.boot_v28.zero_c_shim_release_dry_run.v1",
  dry_run: true,
  ok: true,
  repo_root: repoRoot,
  out_dir: resolvedOut,
  jobs: Number(jobs),
  selfhost_timeout_sec: Number(selfhostTimeout),
  cmd_timeout_sec: Number(cmdTimeout),
  linker: ldBin,
  wrap_flags: ["--wrap=__rt_sys_mmap", "--wrap=__rt_sys_munmap"],
  c_compiler_invocations: 0,
  zero_c_shim: true,
  strict_zero_leak_env: { ZED_S1_VERIFY_LIVE_ZERO: "1", ZED_RT_STRICT: "1" },
  stage0: { path: path.resolve(stage0), sha256: stage0Sha, bytes: Number(stage0Bytes) },
  stages: {
    stage1_rt_stage0: {
      legacy_c_shims_present: Number(presentShims),
      allow_shim_present: allowShim === "1",
      outputs: [
        path.join(bootDir, "rt_stage0/lib/zed/rt/libzed_rt_pure.a"),
        path.join(bootDir, "rt_stage0/lib/zed/rt/libzed_rt_pure_valgrind.a"),
        path.join(bootDir, "rt_stage0/lib/zed/rt/zed_start.o"),
      ],
      archive_control_0: { default_vg_syms: 0, default_magic_nops: 0, valgrind_vg_syms: 2, valgrind_magic_nops: 1 },
      captures_readelf_r_rc_baseline: true,
    },
    stage2_s2: {
      entrypoint: "zed/selfhost/stage1_driver/main.zed",
      obj: path.join(bootDir, "s2.o"),
      exe: path.join(bootDir, "s2"),
      wrap_flags: ["--wrap=__rt_sys_mmap", "--wrap=__rt_sys_munmap"],
    },
    stage3_rt_s2: {
      rebuild_rt_with: path.join(bootDir, "s2"),
      strict_compiler_env: true,
      outputs: [
        path.join(rtDir, "libzed_rt_pure.a"),
        path.join(rtDir, "libzed_rt_pure_valgrind.a"),
        path.join(rtDir, "zed_start.o"),
      ],
      captures_readelf_r_rc_delta_vs_stage0: true,
    },
    stage4_fixpoint_s3_s4: {
      entrypoint: "zed/selfhost/stage1_driver/main.zed",
      s3_obj: path.join(bootDir, "s3.o"),
      s3_exe: path.join(bootDir, "s3"),
      s4_obj: path.join(bootDir, "s4.o"),
      s4_exe: path.join(bootDir, "s4"),
      fixpoint_assertions: ["sha256(s3.o) == sha256(s4.o)", "sha256(s3) == sha256(s4)"],
    },
    stage5_standalone_4bins: {
      bin_dir: binDir,
      binaries: ["zedc", "zedc-cross", "zedi", "zedsh"],
      audits: [
        "pre-strip nm tree-shake symbol separation",
        "size(zedc) < size(zedc-cross)",
        "zero legacy host-only compiler token byte scan",
        "0 NEEDED, 0 PT_INTERP, 0 leaks, 4 distinct SHA-256",
      ],
    },
    stage6_zabi_v1_plugins: {
      backends_dir: beDir,
      forbids_bin_lib: true,
      plugin_count: 12,
      audits: ["0 NEEDED", "exact 3 __zed_zabi_v1_* exports", "ZABI\\0\\1\\0\\0 magic", "zedc-cross --list-backends --json"],
      receipt_path: path.join(resolvedOut, "boot_receipt.json"),
    },
  },
};
console.log(JSON.stringify(plan, null, 2));
NODE
    return 0
  fi

  local resolved_out
  mkdir -p "$norm_out"
  resolved_out="$(cd "$norm_out" && pwd)"
  local boot_dir="${resolved_out}/boot"
  local bin_dir="${resolved_out}/bin"
  local rt_dir="${resolved_out}/lib/zed/rt"
  local backends_dir="${resolved_out}/lib/zed/backends"
  local rt_s0_stage="${boot_dir}/rt_stage0"
  local rt_s2_stage="${boot_dir}/rt_s2"
  mkdir -p "$boot_dir" "$bin_dir" "$rt_dir"

  local work_dir
  work_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_boot_fixpoint.XXXXXX")"
  if [ "$keep_workdir" -eq 0 ]; then
    _CLEANUP_BOOT_FIXPOINT_WORK="$work_dir"
  fi

  local t_all_start t1_start t2_start t3_start t4_start t5_start t6_start
  local sec_s1 sec_s2 sec_s3 sec_s4 sec_s5 sec_s6 sec_total
  t_all_start="$(date +%s)"

  local boot_log_fd=1
  if [ "$json_mode" -eq 1 ]; then boot_log_fd=2; fi
  _bf_log() {
    if [ "$json_mode" -eq 1 ]; then
      echo "$*" >&2
    else
      echo "$*"
    fi
  }

  local stage0_ver
  stage0_ver="$("$stage0" --version 2>/dev/null | awk 'NR==1{gsub(/\r/,""); p=$0} END{if(p!="") print p}' || true)"

  local boot_libzed_dir=""
  for cand in \
    "${ZED_LIBZED_DIR:-}" \
    "${REPO_ROOT}/../libzed" \
    "${HOME:-}/.local/lib/libzed" \
    "/usr/lib/libzed" \
    "/usr/lib64/libzed"; do
    [ -n "$cand" ] || continue
    if [ -f "${cand}/zed.manifest" ] || [ -f "${cand}/.zed_meta" ] || [ -f "${cand}/src/sys/cli/args.zed" ]; then
      boot_libzed_dir="$(cd "$cand" && pwd)"
      break
    fi
  done

  # Stage 1: Build RT_stage0 (default + --valgrind-slab) with stage0 + readelf -r RC baseline
  t1_start="$(date +%s)"
  _bf_log "[Stage 1/6] Building RT_stage0 (default + --valgrind-slab) with stage0=${stage0} (jobs=${jobs})..."
  stage_pure_rt_bundle "$rt_s0_stage" "$stage0" "" "" "" 0 "x86_64-linux" 0 0 "$jobs" 0
  stage_pure_rt_bundle "$rt_s0_stage" "$stage0" "" "" "" 0 "x86_64-linux" 0 1 "$jobs" 0
  local s0_ar="${rt_s0_stage}/lib/zed/rt/libzed_rt_pure.a"
  local s0_vg_ar="${rt_s0_stage}/lib/zed/rt/libzed_rt_pure_valgrind.a"
  local s0_start="${rt_s0_stage}/lib/zed/rt/zed_start.o"
  boot_audit_readelf_rc_relocs "$s0_ar" "${work_dir}/s1_rt_relocs.json"
  sec_s1=$(( $(date +%s) - t1_start ))
  _bf_log "[Stage 1/6] PASS: RT_stage0 default + valgrind archives verified [${sec_s1}s]"

  # Stage 2: Build s2 from stage1_driver/main.zed via stage0 + --wrap=__rt_sys_mmap/munmap
  t2_start="$(date +%s)"
  local s2_o="${boot_dir}/s2.o"
  local s2_exe="${boot_dir}/s2"
  if [ -n "$reuse_s2_obj" ]; then
    [ -s "$reuse_s2_obj" ] || die "--reuse-s2-obj file missing or empty: ${reuse_s2_obj}"
    _bf_log "[Stage 2/6] Reusing pre-emitted s2.o from ${reuse_s2_obj}..."
    if [ "$(cd "$(dirname "$reuse_s2_obj")" && pwd)/$(basename "$reuse_s2_obj")" != "$s2_o" ]; then
      cp "$reuse_s2_obj" "$s2_o"
    fi
  else
    _bf_log "[Stage 2/6] Emitting zed/selfhost/stage1_driver/main.zed -> s2.o via stage0..."
    (
      cd "$REPO_ROOT"
      boot_run_with_timeout "$selfhost_timeout" env -u ZED_S1_VERIFY_LIVE_ZERO ZED_JOBS="${jobs:-8}" "$stage0" emit-obj "zed/selfhost/stage1_driver/main.zed" "$s2_o"
    )
  fi
  boot_audit_readelf_rc_relocs "$s2_o" "${work_dir}/s2_o_relocs.json"
  link_stage_binary_zero_c_shim "$ld_bin" "x86_64-linux" "$s0_start" "$s0_ar" "$s2_o" "$s2_exe" 0
  boot_audit_static_zero_shim_elf "stage2/s2" "$s2_exe" 0 "${work_dir}/s2_elf_audit.json"
  local s2_ver
  s2_ver="$(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 boot_run_with_timeout "$cmd_timeout" "$s2_exe" --version)"
  sec_s2=$(( $(date +%s) - t2_start ))
  _bf_log "[Stage 2/6] PASS: s2 built & audited (version=${s2_ver}) [${sec_s2}s]"

  # Stage 3: Rebuild RT_s2 (default + --valgrind-slab) using s2 under strict zero-leak env + RC reloc delta
  t3_start="$(date +%s)"
  _bf_log "[Stage 3/6] Rebuilding RT_s2 (default + --valgrind-slab) using s2 (ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1)..."
  stage_pure_rt_bundle "$rt_s2_stage" "$s2_exe" "" "" "" 0 "x86_64-linux" 0 0 "$jobs" 1
  stage_pure_rt_bundle "$rt_s2_stage" "$s2_exe" "" "" "" 0 "x86_64-linux" 0 1 "$jobs" 1
  local s2_ar="${rt_s2_stage}/lib/zed/rt/libzed_rt_pure.a"
  local s2_vg_ar="${rt_s2_stage}/lib/zed/rt/libzed_rt_pure_valgrind.a"
  local s2_start="${rt_s2_stage}/lib/zed/rt/zed_start.o"
  cp "$s2_ar" "${rt_dir}/libzed_rt_pure.a"
  cp "$s2_vg_ar" "${rt_dir}/libzed_rt_pure_valgrind.a"
  cp "$s2_start" "${rt_dir}/zed_start.o"
  chmod 0644 "${rt_dir}/libzed_rt_pure.a" "${rt_dir}/libzed_rt_pure_valgrind.a" "${rt_dir}/zed_start.o"
  boot_audit_readelf_rc_relocs "$s2_ar" "${work_dir}/s3_rt_relocs.json"
  boot_compute_rc_reloc_delta "${work_dir}/s1_rt_relocs.json" "${work_dir}/s3_rt_relocs.json" \
    "stage0:libzed_rt_pure.a" "s2:libzed_rt_pure.a" "${work_dir}/rt_rc_delta.json"
  link_stage_binary_zero_c_shim "$ld_bin" "x86_64-linux" "$s2_start" "$s2_ar" "$s2_o" "$s2_exe" 0
  boot_audit_static_zero_shim_elf "stage3/s2_rt_s2" "$s2_exe" 0 "${work_dir}/s2_rt_s2_elf_audit.json"
  s2_ver="$(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 boot_run_with_timeout "$cmd_timeout" "$s2_exe" --version)"
  sec_s3=$(( $(date +%s) - t3_start ))
  _bf_log "[Stage 3/6] PASS: RT_s2 default + valgrind rebuilt, s2 relinked with RT_s2 & staged into ${rt_dir} [${sec_s3}s]"

  # Stage 4: Fixpoint s3 (via s2) & s4 (via s3) from stage1_driver/main.zed -> sha256(s3.o)==sha256(s4.o) & sha256(s3)==sha256(s4)
  t4_start="$(date +%s)"
  local s3_o="${boot_dir}/s3.o"
  local s3_exe="${boot_dir}/s3"
  local s4_o="${boot_dir}/s4.o"
  local s4_exe="${boot_dir}/s4"
  _bf_log "[Stage 4/6] Emitting s3.o via s2 (hermetic strict 0-leak env)..."
  (
    cd "$REPO_ROOT"
    boot_run_with_timeout "$selfhost_timeout" env -i PATH=/nonexistent \
      ZED_JOBS="${jobs:-8}" \
      ${boot_libzed_dir:+ZED_LIBZED_DIR="$boot_libzed_dir"} \
      ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 \
      "$s2_exe" emit-obj "zed/selfhost/stage1_driver/main.zed" "$s3_o"
  )
  boot_audit_readelf_rc_relocs "$s3_o" "${work_dir}/s3_o_relocs.json"
  boot_compute_rc_reloc_delta "${work_dir}/s2_o_relocs.json" "${work_dir}/s3_o_relocs.json" \
    "stage0:s2.o" "s2:s3.o" "${work_dir}/selfhost_rc_delta.json"
  link_stage_binary_zero_c_shim "$ld_bin" "x86_64-linux" "$s2_start" "$s2_ar" "$s3_o" "$s3_exe" 0
  boot_audit_static_zero_shim_elf "stage4/s3" "$s3_exe" 0 "${work_dir}/s3_elf_audit.json"
  local s3_ver
  s3_ver="$(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 boot_run_with_timeout "$cmd_timeout" "$s3_exe" --version)"

  _bf_log "[Stage 4/6] Emitting s4.o via s3 (hermetic strict 0-leak env)..."
  (
    cd "$REPO_ROOT"
    boot_run_with_timeout "$selfhost_timeout" env -i PATH=/nonexistent \
      ZED_JOBS="${jobs:-8}" \
      ${boot_libzed_dir:+ZED_LIBZED_DIR="$boot_libzed_dir"} \
      ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 \
      "$s3_exe" emit-obj "zed/selfhost/stage1_driver/main.zed" "$s4_o"
  )
  boot_audit_readelf_rc_relocs "$s4_o" "${work_dir}/s4_o_relocs.json"
  link_stage_binary_zero_c_shim "$ld_bin" "x86_64-linux" "$s2_start" "$s2_ar" "$s4_o" "$s4_exe" 0
  boot_audit_static_zero_shim_elf "stage4/s4" "$s4_exe" 0 "${work_dir}/s4_elf_audit.json"
  local s4_ver
  s4_ver="$(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 boot_run_with_timeout "$cmd_timeout" "$s4_exe" --version)"

  boot_verify_fixpoint_equal "$s3_o" "$s4_o" "$s3_exe" "$s4_exe" "$s2_o" "${work_dir}/fixpoint.json"
  sec_s4=$(( $(date +%s) - t4_start ))
  _bf_log "[Stage 4/6] FIXPOINT PASS: sha256(s3.o)==sha256(s4.o) & sha256(s3)==sha256(s4) [${sec_s4}s]"

  # Stage 5: 4 standalone tree-shaken binaries (zedc, zedc-cross, zedi, zedsh) + pre-strip nm audit + 0 legacy token
  t5_start="$(date +%s)"
  _bf_log "[Stage 5/6] Emitting & linking 4 standalone tree-shaken binaries via s3 + RT_s2..."
  local -a bin_specs=(
    "zedc|zed/selfhost/bins/zedc_host/main.zed"
    "zedc-cross|zed/selfhost/bins/zedc_cross/main.zed"
    "zedi|zed/selfhost/bins/zedi/main.zed"
    "zedsh|zed/selfhost/bins/zedsh/main.zed"
  )
  local -a emit_pids=()
  local spec bname bsrc bobj bexe
  for spec in "${bin_specs[@]}"; do
    IFS='|' read -r bname bsrc <<< "$spec"
    bobj="${boot_dir}/${bname}.o"
    (
      cd "$REPO_ROOT"
      boot_run_with_timeout "$selfhost_timeout" env \
        ZED_JOBS="${jobs:-8}" \
        ${boot_libzed_dir:+ZED_LIBZED_DIR="$boot_libzed_dir"} \
        ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 \
        "$s3_exe" emit-obj "$bsrc" "$bobj"
    ) &
    emit_pids+=("$!")
    if [ "${#emit_pids[@]}" -ge "$jobs" ]; then
      wait "${emit_pids[0]}" || die "Stage 5 emit-obj failed for one of the 4 standalone binaries"
      emit_pids=("${emit_pids[@]:1}")
    fi
  done
  local pid
  for pid in "${emit_pids[@]}"; do
    wait "$pid" || die "Stage 5 emit-obj failed for one of the 4 standalone binaries"
  done

  for spec in "${bin_specs[@]}"; do
    IFS='|' read -r bname bsrc <<< "$spec"
    bobj="${boot_dir}/${bname}.o"
    bexe="${bin_dir}/${bname}"
    boot_audit_readelf_rc_relocs "$bobj" "${work_dir}/bin_${bname}_o_relocs.json"
    boot_audit_4bin_nm_tree_shake "$bname" "$bobj" "${work_dir}/bin_${bname}_nm_obj.json"
    link_stage_binary_zero_c_shim "$ld_bin" "x86_64-linux" "$s2_start" "$s2_ar" "$bobj" "$bexe" 0
    boot_audit_static_zero_shim_elf "stage5/${bname}" "$bexe" 1 "${work_dir}/bin_${bname}_elf.json"
    boot_audit_4bin_nm_tree_shake "$bname" "$bexe" "${work_dir}/bin_${bname}_nm_exe.json"
  done
  sec_s5=$(( $(date +%s) - t5_start ))
  _bf_log "[Stage 5/6] PASS: 4 standalone binaries built & pre-strip audited [${sec_s5}s]"

  # Stage 6: 12 pure-Zed ZABI v1 plugins + ELF/ZABI/magic audit + zedc-cross --list-backends --json + atomic boot_receipt.json
  t6_start="$(date +%s)"
  _bf_log "[Stage 6/6] Building & auditing 12 pure-Zed ZABI v1 plugins into ${backends_dir}..."
  (
    cd "$REPO_ROOT"
    ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 boot_run_with_timeout "$cmd_timeout" \
      bash "$BUILD_BACKEND_DYNLIBS_SCRIPT" \
        --out-dir "$resolved_out" \
        --format elf \
        --arch x86_64 \
        --zero-c-shim \
        --compiler "$s3_exe" \
        --ld "$ld_bin" \
        --quiet
  )
  boot_audit_12_zabi_plugins "$resolved_out" "${work_dir}/plugins_audit.json"
  boot_audit_4bin_cli_and_size "$bin_dir" "$boot_dir" "$cmd_timeout" "${work_dir}/cli_and_size.json"
  sec_s6=$(( $(date +%s) - t6_start ))
  sec_total=$(( $(date +%s) - t_all_start ))

  local git_head
  git_head="$(git -C "$REPO_ROOT" rev-parse --short=12 HEAD 2>/dev/null || echo unknown)"
  local receipt_tmp="${work_dir}/boot_receipt.json"
  local receipt_dst="${resolved_out}/boot_receipt.json"

  node - "$work_dir" "$receipt_tmp" "$REPO_ROOT" "$resolved_out" "$git_head" "$jobs" "$ld_bin" \
    "$stage0" "$stage0_sha" "$stage0_bytes" "$stage0_ver" \
    "$s0_ar" "$s0_vg_ar" "$s0_start" "$s2_ar" "$s2_vg_ar" "$s2_start" \
    "$s2_ver" "$s3_ver" "$s4_ver" "$present_shims" "$allow_shim_present" \
    "$sec_s1" "$sec_s2" "$sec_s3" "$sec_s4" "$sec_s5" "$sec_s6" "$sec_total" <<'NODE'
const crypto = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");

const [
  workDir, receiptTmp, repoRoot, resolvedOut, gitHead, jobs, ldBin,
  stage0, stage0Sha, stage0Bytes, stage0Ver,
  s0Ar, s0VgAr, s0Start, s2Ar, s2VgAr, s2Start,
  s2Ver, s3Ver, s4Ver, presentShims, allowShim,
  secS1, secS2, secS3, secS4, secS5, secS6, secTotal,
] = process.argv.slice(2);

const readJ = (name) => JSON.parse(fs.readFileSync(path.join(workDir, name), "utf8"));
const fileMeta = (p) => {
  const buf = fs.readFileSync(p);
  return { path: p, bytes: buf.length, sha256: crypto.createHash("sha256").update(buf).digest("hex") };
};

const cliAndSize = readJ("cli_and_size.json");
const fourBins = {};
for (const bname of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
  fourBins[bname] = {
    elf_audit: readJ(`bin_${bname}_elf.json`),
    nm_obj_separation: readJ(`bin_${bname}_nm_obj.json`),
    nm_exe_separation: readJ(`bin_${bname}_nm_exe.json`),
    rc_relocs: readJ(`bin_${bname}_o_relocs.json`),
  };
}

const receipt = {
  schema: "zed.boot_v28.zero_c_shim_release_receipt.v1",
  status: "PASS",
  generated_utc: new Date().toISOString().replace(/\.\d{3}Z$/, "Z"),
  host: { system: "Linux", machine: "x86_64" },
  git_commit: gitHead,
  repo_root: repoRoot,
  out_dir: resolvedOut,
  jobs: Number(jobs),
  linker: ldBin,
  wrap_flags: ["--wrap=__rt_sys_mmap", "--wrap=__rt_sys_munmap"],
  c_compiler_invocations: 0,
  stage0: { path: path.resolve(stage0), sha256: stage0Sha, bytes: Number(stage0Bytes), version: stage0Ver },
  stage1_rt_stage0: {
    legacy_c_shims_present: Number(presentShims),
    allow_shim_present: allowShim === "1",
    libzed_rt_pure_a: fileMeta(s0Ar),
    libzed_rt_pure_valgrind_a: fileMeta(s0VgAr),
    zed_start_o: fileMeta(s0Start),
    rc_relocs: readJ("s1_rt_relocs.json"),
  },
  stage2_s2: {
    entrypoint: "zed/selfhost/stage1_driver/main.zed",
    s2_o_rc_relocs: readJ("s2_o_relocs.json"),
    s2: { version: s2Ver, elf_audit: readJ("s2_elf_audit.json") },
  },
  stage3_rt_s2: {
    libzed_rt_pure_a: fileMeta(s2Ar),
    libzed_rt_pure_valgrind_a: fileMeta(s2VgAr),
    zed_start_o: fileMeta(s2Start),
    staged_rt_dir: path.join(resolvedOut, "lib/zed/rt"),
    rc_relocs: readJ("s3_rt_relocs.json"),
    rt_archive_rc_reloc_delta: readJ("rt_rc_delta.json"),
  },
  stage4_fixpoint_s3_s4: {
    selfhost_obj_rc_reloc_delta: readJ("selfhost_rc_delta.json"),
    s3_o_rc_relocs: readJ("s3_o_relocs.json"),
    s3: { version: s3Ver, elf_audit: readJ("s3_elf_audit.json") },
    s4_o_rc_relocs: readJ("s4_o_relocs.json"),
    s4: { version: s4Ver, elf_audit: readJ("s4_elf_audit.json") },
    fixpoint: readJ("fixpoint.json"),
  },
  stage5_standalone_4bins: {
    bin_dir: path.join(resolvedOut, "bin"),
    zero_legacy_host_only_token: true,
    distinct_sha256: true,
    binaries: fourBins,
    cli_disjointness: cliAndSize.cli_disjointness,
    tree_shake_size_delta: cliAndSize.tree_shake_size_delta,
  },
  stage6_zabi_v1_plugins: readJ("plugins_audit.json"),
  timings_sec: {
    stage1_sec: Number(secS1),
    stage2_sec: Number(secS2),
    stage3_sec: Number(secS3),
    stage4_sec: Number(secS4),
    stage5_sec: Number(secS5),
    stage6_sec: Number(secS6),
    total_sec: Number(secTotal),
  },
};
fs.writeFileSync(receiptTmp, JSON.stringify(receipt, null, 2) + "\n", "utf8");
NODE

  boot_write_json_atomic "$receipt_dst" "$receipt_tmp"

  if [ "$keep_workdir" -eq 0 ]; then
    cleanup_wasi_stage "$_CLEANUP_BOOT_FIXPOINT_WORK"
    _CLEANUP_BOOT_FIXPOINT_WORK=""
  else
    _bf_log "[boot-fixpoint] Preserved workdir: ${work_dir}"
  fi

  if [ "$json_mode" -eq 1 ]; then
    cat "$receipt_dst"
  else
    _bf_log "[Stage 6/6] PASS: 12 ZABI v1 plugins + zedc-cross --list-backends --json verified -> ${receipt_dst} [total ${sec_total}s]"
    echo "BOOT_V28_FIXPOINT_PIPELINE_PASS: receipt=${receipt_dst}"
  fi
}

if [ "${ZED_BUILD_RELEASE_SOURCE_ONLY:-0}" != "1" ]; then
SUBCMD="${1:-}"
[ -n "$SUBCMD" ] || die "expected subcommand: resolve-tag | resolve-commit | check-version-sync | sync-version | sync-commit | bootstrap | stage-pure-rt | boot-fixpoint | build-native | build-stage1 | stage-backends | stage-libzed-3tier | stage-wasi-bundle | package-archive | test-manifest | test-suite | build-wasi"
shift
case "$SUBCMD" in
  resolve-tag) cmd_resolve_tag "$@" ;;
  resolve-commit) cmd_resolve_commit "$@" ;;
  check-version-sync) cmd_check_version_sync "$@" ;;
  sync-version) cmd_sync_version "$@" ;;
  sync-commit) cmd_sync_commit "$@" ;;
  bootstrap) cmd_bootstrap "$@" ;;
  stage-pure-rt) cmd_stage_pure_rt "$@" ;;
  boot-fixpoint) cmd_boot_fixpoint "$@" ;;
  build-native) cmd_build_native "$@" ;;
  build-stage1) cmd_build_stage1 "$@" ;;
  stage-backends) cmd_stage_backends "$@" ;;
  stage-libzed-3tier) cmd_stage_libzed_3tier "$@" ;;
  stage-wasi-bundle) cmd_stage_wasi_bundle "$@" ;;
  package-archive) cmd_package_archive "$@" ;;
  test-manifest) cmd_test_manifest "$@" ;;
  test-suite) cmd_test_suite "$@" ;;
  build-wasi) cmd_build_wasi "$@" ;;
  sign-macos-jit) sign_macos_macho_adhoc_entitlements "$@" ;;
  print-link-cmd) cmd_print_link_cmd "$@" ;;
  link-zero-c-shim) cmd_link_zero_c_shim "$@" ;;
  *) die "unknown subcommand: $SUBCMD" ;;
esac
fi
