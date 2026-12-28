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
#   scripts/build_pure_zed_release.sh stage-pure-rt --stage-dir <dir> [--compiler <bin>] [--v21-compiler <bin>] [--target <id>] [--pure-rt-archive <path>] [--pure-start-obj <path>] [--dry-run]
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
#   scripts/build_pure_zed_release.sh stage-wasi-bundle --tag <tag> --zedc-wasm <path> --cross-wasm <path> [--stage-dir <dir>] [--out-dir <dir>] [--package-archive]
#   scripts/build_pure_zed_release.sh package-archive --target <id> --tag <tag> --stage-dir <dir> [--out-dir <dir>] [--zero-c-shim] [--skip-plugins]
#   scripts/build_pure_zed_release.sh test-manifest [--out <path>] [--json]
#   scripts/build_pure_zed_release.sh test-suite --bin-dir <dir> [--target <id>] [--runner <cmd>] [--ext <.exe>] [--tag <tag>] [--zero-c-shim] [--ld <bin>] [--pure-rt-archive <path>] [--pure-start-obj <path>] [--timeout <secs>] [--jobs <N>] [--skip-rtg] [--full-suites] [--suite <name>] [--shard <K/N>] [--expected-fail-manifest <path>] [--manifest-out <path>]
#   scripts/build_pure_zed_release.sh build-wasi --tag <tag> [--bootstrap-bin <path>] [--bootstrap-tag <tag>] [--bootstrap-sha256 <hex>] [--allow-latest] [--out-dir <dir>] [--stage-dir <dir>] [--no-archive]
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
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
UNIFIED_PURE_RT_BUILDER="$REPO_ROOT/zed/selfhost/tooling/py_migrated/tests_s2/unified_rt_pure_driver.zed"
PURE_RT_GAP_DIR="$REPO_ROOT/zed/prelude/rt_exports_s1_gap"
PURE_RT_ECS_DIR="$REPO_ROOT/zed/prelude/rt_exports_s1_ecs"
PURE_RT_TAIL_DIR="$REPO_ROOT/zed/prelude/rt_exports_s1_tail"
PURE_RT_OS_DIR="$REPO_ROOT/zed/prelude/rt_exports_s1_os"
CROSS_RT_OBJ_EMITTER="$REPO_ROOT/zed/selfhost/tooling/py_migrated/tests_s4/emit_cross_target_rt_objs.zed"
DEFAULT_BOOTSTRAP_TAG="v0.9.0"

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

die() {
  echo "error: $*" >&2
  exit 1
}

validate_release_tag() {
  local raw_tag="${1:-}"
  local ver="${raw_tag#v}"
  if ! printf '%s' "$ver" | grep -Eq '^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?(\+[0-9A-Za-z.-]+)?$'; then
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
        if printf '%s' "${ref_tag#v}" | grep -Eq '^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?(\+[0-9A-Za-z.-]+)?$'; then
          printf '%s\n' "$ref_tag"
          return 0
        fi
        ;;
    esac
  fi
  if [ -f "$REPO_ROOT/flake.nix" ]; then
    ver="$(sed -n 's/^[[:space:]]*version[[:space:]]*=[[:space:]]*"\([^"]*\)".*/\1/p' "$REPO_ROOT/flake.nix" | head -n 1)"
  fi
  if [ -z "$ver" ] && [ -f "$VERSION_INFO_ZED" ]; then
    ver="$(sed -n 's/^ZED_TOOL_VERSION:[[:space:]]*Utf8String[[:space:]]*=[[:space:]]*"\([^"]*\)";.*/\1/p' "$VERSION_INFO_ZED" | head -n 1)"
  fi
  if [ -n "$ver" ]; then
    printf 'v%s\n' "${ver#v}"
  else
    git -C "$REPO_ROOT" describe --tags --abbrev=0 2>/dev/null || echo "v0.0.0-dev"
  fi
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
  mv -f "$tmp_file" "$target_file"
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
  mv -f "$tmp_file" "$target_file"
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
  mv -f "$tmp_file" "$target_file"
  echo "==> Stamped ZED-004 ZEDC_FULL_BUILD_COMMIT=\"${commit}\" in ${target_file}" >&2
}

cleanup_on_exit() {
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
  local host_tgt host_asset effective_tag cache_tag url sums_url expected_sha256 identity_cache tmp_path

  if [ -n "$bootstrap_tag" ] && [ "$allow_latest" -eq 1 ]; then
    die "--allow-latest cannot be combined with --bootstrap-tag (${bootstrap_tag})"
  fi
  if [ -n "$explicit_sha256" ]; then
    explicit_sha256="$(normalize_sha256_hex "$explicit_sha256")"
  fi

  host_tgt="$(detect_host_target_id)"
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
  local host_tgt eff_target probe_dir probe_src probe_obj mode="" abi_mismatch=0

  [ -f "$compiler_bin" ] || die "bootstrap compiler not found: $compiler_bin"
  host_tgt="$(detect_host_target_id)"
  eff_target="${target_id:-$host_tgt}"
  probe_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_emit_probe.XXXXXX")"
  probe_src="$probe_dir/probe.zed"
  probe_obj="$probe_dir/probe.o"
  printf 'main() -> int = 0;\n' > "$probe_src"

  local -a emit_args=() build_args=() build_tgt_args=() direct_isa_args=()
  local direct_isa_mode=""
  if [ "$eff_target" = "$host_tgt" ] && [ "$eff_target" = "x86_64-linux" ]; then
    emit_args=(emit-obj "$probe_src" "$probe_obj")
    build_args=(build --emit-obj "$probe_src" -o "$probe_obj")
  else
    emit_args=(emit-obj --target "$eff_target" "$probe_src" "$probe_obj")
    build_args=(build --emit-obj --target "$eff_target" "$probe_src" -o "$probe_obj")
    build_tgt_args=(build --target "$eff_target" "$probe_src" -o "$probe_obj")
    case "$eff_target" in
      aarch64-linux) direct_isa_mode="emit-arm64";   direct_isa_args=(emit-arm64 "$probe_src" "$probe_obj") ;;
      riscv64-linux) direct_isa_mode="emit-riscv64"; direct_isa_args=(emit-riscv64 "$probe_src" "$probe_obj") ;;
    esac
  fi

  if "$compiler_bin" "${emit_args[@]}" >/dev/null 2>&1 && [ -s "$probe_obj" ]; then
    if verify_probe_object_abi "$probe_obj" "$eff_target"; then
      mode="emit-obj"
    else
      abi_mismatch=1
    fi
  fi

  if [ -z "$mode" ]; then
    rm -f "$probe_obj"
    if "$compiler_bin" "${build_args[@]}" >/dev/null 2>&1 && [ -s "$probe_obj" ]; then
      if verify_probe_object_abi "$probe_obj" "$eff_target"; then
        mode="build-emit-obj"
      else
        abi_mismatch=1
      fi
    fi
  fi

  if [ -z "$mode" ] && [ "${#build_tgt_args[@]}" -gt 0 ]; then
    rm -f "$probe_obj"
    if "$compiler_bin" "${build_tgt_args[@]}" >/dev/null 2>&1 && [ -s "$probe_obj" ]; then
      if verify_probe_object_abi "$probe_obj" "$eff_target"; then
        mode="build-target-obj"
      else
        abi_mismatch=1
      fi
    fi
  fi

  if [ -z "$mode" ] && [ -n "$direct_isa_mode" ]; then
    rm -f "$probe_obj"
    if "$compiler_bin" "${direct_isa_args[@]}" >/dev/null 2>&1 && [ -s "$probe_obj" ]; then
      if verify_probe_object_abi "$probe_obj" "$eff_target"; then
        mode="$direct_isa_mode"
      else
        abi_mismatch=1
      fi
    fi
  fi

  rm -rf -- "$probe_dir"
  if [ -z "$mode" ]; then
    if [ "$abi_mismatch" -eq 1 ]; then
      die "bootstrap compiler ($compiler_bin) emitted an object for ${eff_target} that failed relocatable object / zed_main ABI verification; aborting before multi-stage build"
    fi
    die "bootstrap compiler ($compiler_bin) supports neither 'emit-obj' nor 'build --emit-obj' for ${eff_target}; aborting before multi-stage build"
  fi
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
  command -v python3 >/dev/null 2>&1 || die "python3 is required for zero-xcode ad-hoc Mach-O JIT signing"
  python3 - "$macho_path" "$ident" "$ent_plist" <<'PY'
import hashlib, os, plistlib, stat, struct, sys

macho_path, ident, ent_plist = sys.argv[1], sys.argv[2], sys.argv[3]
with open(macho_path, "rb") as f:
    raw = bytearray(f.read())

# Non-Mach-O mock executables in unit tests: no-op gracefully.
if len(raw) < 32 or struct.unpack_from("<I", raw, 0)[0] != 0xFEEDFACF:
    sys.exit(0)

if os.path.isfile(ent_plist):
    with open(ent_plist, "rb") as ef:
        xml_bytes = ef.read()
else:
    xml_bytes = (
        b'<?xml version="1.0" encoding="UTF-8"?>\n'
        b'<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" '
        b'"http://www.apple.com/DTDs/PropertyList-1.0.dtd">\n'
        b'<plist version="1.0">\n<dict>\n'
        b'    <key>com.apple.security.cs.allow-jit</key>\n    <true/>\n'
        b'    <key>com.apple.security.cs.allow-unsigned-executable-memory</key>\n    <true/>\n'
        b'    <key>com.apple.security.cs.disable-library-validation</key>\n    <true/>\n'
        b'</dict>\n</plist>\n'
    )

ncmds, sizeofcmds = struct.unpack_from("<II", raw, 16)
end_cmds = 32 + sizeofcmds
if end_cmds > len(raw):
    sys.exit("invalid Mach-O 64 load commands bounds")

cs_lc_off = None
cs_dataoff = None
text_fileoff = 0
text_filesize = 0
le_lc_off = None
le_fileoff = None
min_sect_off = len(raw)

off = 32
for _ in range(ncmds):
    if off + 8 > end_cmds:
        break
    cmd, csz = struct.unpack_from("<II", raw, off)
    if csz < 8 or off + csz > end_cmds:
        break
    if cmd == 0x1D and csz >= 16:  # LC_CODE_SIGNATURE
        cs_lc_off = off
        cs_dataoff = struct.unpack_from("<I", raw, off + 8)[0]
    elif cmd == 0x19 and csz >= 72:  # LC_SEGMENT_64
        segname = bytes(raw[off + 8 : off + 24]).split(b"\x00", 1)[0]
        fileoff, filesize = struct.unpack_from("<QQ", raw, off + 40)
        nsects = struct.unpack_from("<I", raw, off + 64)[0]
        if filesize > 0 and fileoff > 0 and fileoff < min_sect_off:
            min_sect_off = fileoff
        if segname == b"__TEXT":
            text_fileoff, text_filesize = fileoff, filesize
            for s in range(nsects):
                soff = off + 72 + s * 80
                if soff + 80 <= off + csz:
                    sec_foff = struct.unpack_from("<I", raw, soff + 48)[0]
                    if sec_foff > 0 and sec_foff < min_sect_off:
                        min_sect_off = sec_foff
        elif segname == b"__LINKEDIT":
            le_lc_off = off
            le_fileoff = fileoff
    off += csz

if le_lc_off is None or le_fileoff is None:
    sys.exit("Mach-O 64 missing __LINKEDIT segment")

def align_up(v: int, a: int) -> int:
    return (v + a - 1) // a * a

if cs_lc_off is None:
    if end_cmds + 16 > min_sect_off:
        sys.exit("Mach-O 64 has insufficient header padding to append LC_CODE_SIGNATURE")
    cs_dataoff = align_up(len(raw), 16)
    if cs_dataoff > len(raw):
        raw.extend(b"\x00" * (cs_dataoff - len(raw)))
    cs_lc_off = end_cmds
    struct.pack_into("<IIII", raw, cs_lc_off, 0x1D, 16, cs_dataoff, 0)
    struct.pack_into("<II", raw, 16, ncmds + 1, sizeofcmds + 16)
else:
    if (
        cs_dataoff <= 0
        or cs_dataoff > len(raw)
        or (cs_dataoff % 16) != 0
        or cs_dataoff < end_cmds
        or cs_dataoff < le_fileoff
    ):
        sys.exit("Mach-O 64 invalid LC_CODE_SIGNATURE dataoff")
    del raw[cs_dataoff:]

code_limit = cs_dataoff
page_size = 4096
n_code_slots = (code_limit + page_size - 1) // page_size
n_special_slots = 5
ident_bytes = ident.encode("utf-8") + b"\x00"
ent_blob = struct.pack(">II", 0xFADE7171, 8 + len(xml_bytes)) + xml_bytes
ent_hash = hashlib.sha256(ent_blob).digest()
hash_off = 88 + len(ident_bytes) + 32 * n_special_slots
cd_len = hash_off + 32 * n_code_slots
sb_hdr = 28
sb_len = sb_hdr + cd_len + len(ent_blob)
sig_size = align_up(sb_len, 16)

new_le_fsz = code_limit + sig_size - le_fileoff
new_le_vsz = align_up(new_le_fsz, 16384)
struct.pack_into("<I", raw, cs_lc_off + 12, sig_size)
struct.pack_into("<Q", raw, le_lc_off + 48, new_le_fsz)
struct.pack_into("<Q", raw, le_lc_off + 32, new_le_vsz)

try:
    ent_dict = plistlib.loads(xml_bytes)
    if not isinstance(ent_dict, dict):
        sys.exit("invalid Mach-O entitlements plist root")
except Exception as exc:
    sys.exit(f"invalid Mach-O entitlements plist: {exc}")

filetype = struct.unpack_from("<I", raw, 12)[0]
cs_flags = 0x00010002  # CS_ADHOC | CS_RUNTIME
execseg_flags = 0x0001 if filetype == 2 else 0  # CS_EXECSEG_MAIN_BINARY for MH_EXECUTE
if filetype == 2:
    if ent_dict.get("com.apple.security.cs.allow-jit") is True:
        execseg_flags |= 0x0040  # CS_EXECSEG_JIT
    if ent_dict.get("com.apple.security.cs.allow-unsigned-executable-memory") is True:
        execseg_flags |= 0x0010  # CS_EXECSEG_ALLOW_UNSIGNED

sb = bytearray()
sb += struct.pack(">III", 0xFADE0CC0, sb_len, 2)
sb += struct.pack(">II", 0, sb_hdr)
sb += struct.pack(">II", 5, sb_hdr + cd_len)
sb += struct.pack(
    ">IIIIIIIIIBBBBIIIIQQQQ",
    0xFADE0C02, cd_len, 0x00020400, cs_flags,
    hash_off, 88, n_special_slots, n_code_slots, code_limit,
    32, 2, 0, 12,
    0, 0, 0, 0,
    0, text_fileoff, text_filesize, execseg_flags,
)
sb += ident_bytes
sb += ent_hash
sb += b"\x00" * (32 * (n_special_slots - 1))

zero_page_sha = hashlib.sha256(b"\x00" * page_size).digest()
zero_page = b"\x00" * page_size
for p in range(n_code_slots):
    start = p * page_size
    chunk = bytes(raw[start : min(start + page_size, code_limit)])
    if len(chunk) == page_size and chunk == zero_page:
        sb += zero_page_sha
    else:
        sb += hashlib.sha256(chunk).digest()

sb += ent_blob
if len(sb) < sig_size:
    sb += b"\x00" * (sig_size - len(sb))

raw += sb
tmp_path = f"{macho_path}.zedsign.{os.getpid()}.tmp"
with open(tmp_path, "wb") as out:
    out.write(raw)
os.chmod(tmp_path, stat.S_IRWXU | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)
os.replace(tmp_path, macho_path)
PY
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
  python3 - "$exe_path" "$target_id" <<'PY'
import struct, sys
from pathlib import Path

exe_path, target_id = Path(sys.argv[1]), sys.argv[2]
raw = exe_path.read_bytes()
if len(raw) < 32:
    sys.exit(f"Mach-O 64 binary too small: {exe_path}")
magic, cputype, _sub, filetype, ncmds, sizeofcmds, _flags, _res = struct.unpack_from("<IIIIIIII", raw, 0)
if magic != 0xFEEDFACF or filetype != 2:
    sys.exit(f"{exe_path}: expected Mach-O 64 MH_EXECUTE (magic={magic:#x}, filetype={filetype})")
want_cpu = 0x01000007 if target_id == "x86_64-macos" else 0x0100000C
if cputype != want_cpu:
    sys.exit(f"{exe_path}: cputype mismatch for {target_id} (got {cputype:#x}, want {want_cpu:#x})")

off = 32
end_cmds = 32 + sizeofcmds
dylibs = []
has_main = False
cs_off = cs_sz = 0
for _ in range(ncmds):
    if off + 8 > end_cmds:
        break
    cmd, csz = struct.unpack_from("<II", raw, off)
    if csz < 8 or off + csz > end_cmds:
        break
    if cmd == 0x80000028:  # LC_MAIN
        has_main = True
    elif cmd == 0x0C and csz >= 24:  # LC_LOAD_DYLIB
        name_off = struct.unpack_from("<I", raw, off + 8)[0]
        if name_off < csz:
            nm = raw[off + name_off : off + csz].split(b"\x00", 1)[0].decode("utf-8", "replace")
            dylibs.append(nm)
    elif cmd == 0x1D and csz >= 16:  # LC_CODE_SIGNATURE
        cs_off, cs_sz = struct.unpack_from("<II", raw, off + 8)
    off += csz

if not has_main:
    sys.exit(f"{exe_path}: missing LC_MAIN load command")
if dylibs != ["/usr/lib/libSystem.B.dylib"]:
    sys.exit(f"{exe_path}: Zero-C-Shim macOS binary must link ONLY /usr/lib/libSystem.B.dylib (got: {dylibs})")
if cs_off <= 0 or cs_sz <= 0 or cs_off + cs_sz > len(raw):
    sys.exit(f"{exe_path}: missing valid LC_CODE_SIGNATURE (Hardened Runtime JIT)")
sig = raw[cs_off : cs_off + cs_sz]
if b"com.apple.security.cs.allow-jit" not in sig:
    sys.exit(f"{exe_path}: LC_CODE_SIGNATURE missing com.apple.security.cs.allow-jit entitlement")
# Verify CS_ADHOC (0x2) & CS_RUNTIME (0x10000) inside CodeDirectory blob
cd_pos = sig.find(b"\xfa\xde\x0c\x02")
if cd_pos < 0 or cd_pos + 16 > len(sig):
    sys.exit(f"{exe_path}: LC_CODE_SIGNATURE missing CodeDirectory (0xFADE0C02)")
cs_flags = struct.unpack_from(">I", sig, cd_pos + 12)[0]
if (cs_flags & 0x00010002) != 0x00010002:
    sys.exit(f"{exe_path}: CodeDirectory missing CS_ADHOC|CS_RUNTIME flags (got {cs_flags:#x})")
for bad in (b"rt_shim", b"main_shim", b"mcp_tty_bridge"):
    if bad in raw:
        sys.exit(f"{exe_path}: forbidden C-shim marker {bad!r} found in macOS binary")
PY
}

verify_zero_c_shim_release_pe() {
  local exe_path="$1"
  local target_id="$2"
  [ -s "$exe_path" ] || die "missing linked Windows Zero-C-Shim PE binary for audit: ${exe_path}"
  python3 - "$exe_path" "$target_id" <<'PY'
import struct, sys
from pathlib import Path

exe_path, target_id = Path(sys.argv[1]), sys.argv[2]
raw = exe_path.read_bytes()
if len(raw) < 0x100 or raw[:2] != b"MZ":
    sys.exit(f"{exe_path}: invalid PE DOS magic")
pe_off = struct.unpack_from("<I", raw, 0x3C)[0]
if pe_off + 24 > len(raw) or raw[pe_off : pe_off + 4] != b"PE\x00\x00":
    sys.exit(f"{exe_path}: missing PE signature")
machine, nsect, _ts, _sp, _ns, opt_sz, _chars = struct.unpack_from("<HHIIIHH", raw, pe_off + 4)
want_mach = 0x8664 if target_id == "x86_64-windows" else 0xAA64
if machine != want_mach:
    sys.exit(f"{exe_path}: PE machine mismatch for {target_id} (got {machine:#x}, want {want_mach:#x})")
opt_off = pe_off + 24
opt_magic = struct.unpack_from("<H", raw, opt_off)[0]
if opt_magic != 0x020B:
    sys.exit(f"{exe_path}: expected PE32+ (0x020B), got {opt_magic:#x}")
imp_rva, imp_sz = struct.unpack_from("<II", raw, opt_off + 112 + 8)
sect_off = opt_off + opt_sz
sects = []
for i in range(nsect):
    so = sect_off + i * 40
    vsz, vrva, rsz, rptr = struct.unpack_from("<IIII", raw, so + 8)
    sects.append((vrva, max(vsz, rsz), rptr))

def rva_to_off(rva: int) -> int:
    for vrva, span, rptr in sects:
        if vrva <= rva < vrva + span:
            return rptr + (rva - vrva)
    return -1

allowed_dlls = {"kernel32.dll", "ws2_32.dll", "bcrypt.dll"}
dlls = []
if imp_rva and imp_sz:
    ioff = rva_to_off(imp_rva)
    while ioff >= 0 and ioff + 20 <= len(raw):
        orig_ft, ts, fwd, name_rva, ft = struct.unpack_from("<IIIII", raw, ioff)
        if orig_ft == 0 and name_rva == 0 and ft == 0:
            break
        noff = rva_to_off(name_rva)
        if noff >= 0:
            dll = raw[noff : raw.find(b"\x00", noff)].decode("ascii", "replace").lower()
            dlls.append(dll)
        ioff += 20

if not dlls or "kernel32.dll" not in dlls:
    sys.exit(f"{exe_path}: PE32+ import table missing kernel32.dll (got: {dlls})")
bad_dlls = [d for d in dlls if d not in allowed_dlls]
if bad_dlls:
    sys.exit(f"{exe_path}: PE32+ binary imports forbidden non-Zero-C-Shim DLL(s): {bad_dlls} (allowed: {sorted(allowed_dlls)})")
for bad in (b"msvcrt", b"ucrtbase", b"vcruntime", b"api-ms-win-crt", b"rt_shim", b"main_shim"):
    if bad in raw.lower():
        sys.exit(f"{exe_path}: forbidden CRT/C-shim marker {bad!r} in PE32+ binary")
PY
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
  if is_forbidden_zero_c_shim_token "$archive_a" "$target_id"; then
    die "--zero-c-shim forbids C-shim/libc archive path: ${archive_a}"
  fi
  if is_forbidden_zero_c_shim_token "$start_o" "$target_id"; then
    die "--zero-c-shim forbids C-shim/CRT startup object path: ${start_o}"
  fi
  [ -s "$archive_a" ] || die "missing or empty pure-Zed runtime archive: ${archive_a}"
  [ -s "$start_o" ] || die "missing or empty pure-Zed startup object: ${start_o}"
  command -v python3 >/dev/null 2>&1 || die "python3 is required to audit pure-Zed runtime archive"
  python3 - "$archive_a" "$start_o" "$target_id" "$tier0_only" <<'PY'
import shutil, struct, subprocess, sys
from pathlib import Path

archive_a = Path(sys.argv[1])
start_o = Path(sys.argv[2])
target_id = sys.argv[3]
tier0_only = sys.argv[4] == "1"

ar_bin = shutil.which("llvm-ar") or shutil.which("ar")
nm_bin = shutil.which("llvm-nm") or shutil.which("nm")
readelf_bin = shutil.which("llvm-readelf") or shutil.which("readelf")
if not ar_bin or not nm_bin:
    sys.exit("missing ar/llvm-ar or nm/llvm-nm for pure-Zed runtime audit")

FORBIDDEN_SUBSTRS = (
    "rt_shim", "main_shim", "mcp_tty_bridge", "libc", "__libc_start_main",
    "crt1", "scrt1", "glibc", "msvcrt", "ucrtbase", "vcruntime", "api-ms-win-crt",
)
FORBIDDEN_EXACT_ELF = frozenset({
    "malloc", "calloc", "realloc", "free", "printf", "fprintf",
    # Pure-Zed `s1_gap_os_cli.zed` exports `@export_c("abort")` via Linux `SYS_exit_group(134)` (0 libc).
    "puts", "fopen", "fclose", "exit", "_exit", "main", "dlopen",
})
FORBIDDEN_EXACT_NON_ELF = frozenset({
    "malloc", "_malloc", "calloc", "_calloc", "realloc", "_realloc", "free", "_free",
    "printf", "_printf", "fprintf", "_fprintf", "puts", "_puts", "fopen", "_fopen",
    "fclose", "_fclose", "abort", "_abort",
})
PURE_PREDICATES = frozenset({"rt_kernel_ext_rtke_os_portable_raw__is_libc_crt"})
MACOS_ALLOWED_LIBSYSTEM = frozenset({
    "__exit", "_mmap", "_munmap", "_mprotect", "_write", "_read", "_open", "_close",
    "_ioctl", "_clock_gettime", "_pthread_jit_write_protect_np", "___error", "_fstat",
    "_stat", "_mkdir", "_unlink", "_rename", "_getcwd", "_fork", "_execve", "_waitpid",
    "_getpid", "_nanosleep", "_fsync", "_readlink", "_chmod", "_dlopen", "_dlsym",
    "_dlclose", "_dlerror",
})
WIN_ALLOWED_OS_IMPORTS = frozenset({
    "ExitProcess", "VirtualAlloc", "VirtualFree", "VirtualProtect", "WriteFile", "ReadFile",
    "GetStdHandle", "CreateFileA", "CloseHandle", "GetCurrentProcessId", "GetLastError",
    "Sleep", "QueryPerformanceCounter", "QueryPerformanceFrequency", "GetCommandLineW",
    "LoadLibraryA", "GetProcAddress", "FreeLibrary", "GetConsoleMode", "SetConsoleMode",
    "GetConsoleScreenBufferInfo", "FlushFileBuffers", "GetCurrentDirectoryA",
    "CreateDirectoryA", "DeleteFileA", "MoveFileExA", "WSAStartup", "WSACleanup", "socket",
    "closesocket", "connect", "bind", "listen", "accept", "send", "recv", "BCryptGenRandom",
})

def run(cmd):
    p = subprocess.run(cmd, text=True, capture_output=True, check=False)
    if p.returncode != 0:
        sys.exit(f"audit command failed ({' '.join(cmd)}): {p.stderr.strip()}")
    return p.stdout

if archive_a.read_bytes()[:8] != b"!<arch>\n":
    sys.exit(f"invalid archive magic in {archive_a}")
members = [l.strip() for l in run([ar_bin, "t", str(archive_a)]).splitlines() if l.strip()]
if not members:
    sys.exit(f"empty pure-Zed archive: {archive_a}")
armap_out = run([nm_bin, "--print-armap", str(archive_a)])
if "Archive map" not in armap_out and "Archive index:" not in armap_out:
    sys.exit(f"missing symbol index in {archive_a}")

start_bytes = start_o.read_bytes()
is_linux = target_id.endswith("-linux")
is_macos = target_id.endswith("-macos")
is_win = target_id.endswith("-windows")

if is_linux:
    if not readelf_bin:
        sys.exit("readelf/llvm-readelf required to audit Linux ELF64 startup object")
    hdr = run([readelf_bin, "-h", str(start_o)])
    for tok in ("ELF64", "REL (Relocatable file)"):
        if tok not in hdr:
            sys.exit(f"{start_o}: invalid ELF64 relocatable header (missing {tok})")
    if target_id == "aarch64-linux" and "AArch64" not in hdr:
        sys.exit(f"{start_o}: expected AArch64 ELF64 header")
    if target_id == "riscv64-linux":
        if "RISC-V" not in hdr:
            sys.exit(f"{start_o}: expected RISC-V ELF64 header")
        eflags = struct.unpack_from("<I", start_bytes, 48)[0]
        if (eflags & 0x6) != 0x4:
            sys.exit(f"{start_o}: expected RISC-V double-float ABI e_flags=0x4 (got {eflags:#x})")
    want_entry = "_start"
elif is_macos:
    if len(start_bytes) < 32:
        sys.exit(f"{start_o}: Mach-O 64 startup object too small")
    magic, cputype, _sub, ftype = struct.unpack_from("<IIII", start_bytes, 0)
    want_cpu = 0x01000007 if target_id == "x86_64-macos" else 0x0100000C
    if magic != 0xFEEDFACF or ftype != 1 or cputype != want_cpu:
        sys.exit(f"{start_o}: invalid Mach-O 64 MH_OBJECT for {target_id} (magic={magic:#x}, cpu={cputype:#x}, type={ftype})")
    want_entry = "_main"
elif is_win:
    if len(start_bytes) < 20:
        sys.exit(f"{start_o}: COFF64 startup object too small")
    mach = struct.unpack_from("<H", start_bytes, 0)[0]
    want_mach = 0x8664 if target_id == "x86_64-windows" else 0xAA64
    if mach != want_mach:
        sys.exit(f"{start_o}: invalid COFF64 machine for {target_id} (got {mach:#x}, want {want_mach:#x})")
    want_entry = "mainCRTStartup"
else:
    sys.exit(f"unsupported target for pure-Zed runtime audit: {target_id}")

owners = {}
cur = ""
for line in run([nm_bin, "-g", "--defined-only", str(archive_a)]).splitlines():
    s = line.strip()
    if not s:
        continue
    if s.endswith(":"):
        cur = s[:-1]
        continue
    parts = s.split()
    if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W", "S"}:
        owners.setdefault(parts[2], []).append(cur)

dups = {k: v for k, v in owners.items() if len(v) > 1}
if dups:
    sys.exit(f"duplicate global definitions in {archive_a}: {dups}")

start_defs = set()
for line in run([nm_bin, "-g", "--defined-only", str(start_o)]).splitlines():
    parts = line.split()
    if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W", "S"}:
        start_defs.add(parts[2])
if want_entry not in start_defs:
    sys.exit(f"{start_o}: missing required {want_entry} symbol")

overlap = sorted(set(owners) & start_defs)
if overlap:
    sys.exit(f"{start_o} overlaps symbols in {archive_a}: {overlap}")

undefs = set()
for p in (archive_a, start_o):
    for line in run([nm_bin, "-u", str(p)]).splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] == "U":
            undefs.add(parts[1])
        elif len(parts) == 1 and parts[0] != "U" and not parts[0].endswith(":"):
            undefs.add(parts[0])

all_syms = set(owners) | start_defs | undefs
forb_exact = FORBIDDEN_EXACT_ELF if is_linux else FORBIDDEN_EXACT_NON_ELF
bad = sorted(
    s for s in all_syms
    if s not in PURE_PREDICATES
    and not (is_macos and s in MACOS_ALLOWED_LIBSYSTEM)
    and (s in forb_exact or any(tok in s.lower() for tok in FORBIDDEN_SUBSTRS))
)
if bad:
    sys.exit(f"forbidden C-shim/libc/CRT symbols found in pure-Zed runtime ({target_id}): {bad[:20]}")

pfx = "_" if is_macos else ""
if tier0_only:
    req = (f"{pfx}g_s1_live_objects", f"{pfx}g_s1_bigint_active", f"{pfx}s1_int_return_main", f"{pfx}__rt_syscall6")
else:
    req = (f"{pfx}s1_init_argv", f"{pfx}s1_verify_live_zero", f"{pfx}g_s1_live_objects", f"{pfx}s1_int_return_main")
miss = [r for r in req if r not in owners]
if miss:
    sys.exit(f"{archive_a}: missing required pure-Zed runtime symbols ({target_id}): {miss}")

allowed_ext = {f"{pfx}zed_main"}
if is_macos:
    allowed_ext |= MACOS_ALLOWED_LIBSYSTEM
elif is_win:
    allowed_ext |= WIN_ALLOWED_OS_IMPORTS
if tier0_only:
    allowed_ext |= {f"{pfx}s1_init_argv", f"{pfx}s1_verify_live_zero"} | {
        s for s in undefs if s.startswith(f"{pfx}rtu_bi_")
    }

unresolved_internal = sorted((undefs - set(owners) - start_defs) - allowed_ext)
if unresolved_internal:
    sys.exit(f"{archive_a}: unresolved internal runtime symbols ({target_id}): {unresolved_internal[:20]}")

print(
    f"PURE_RT_AUDIT_OK: target={target_id} members={len(members)} globals={len(owners)} "
    f"archive_bytes={archive_a.stat().st_size} start_bytes={start_o.stat().st_size} "
    f"duplicates=0 forbidden_c_shim_syms=0 unresolved_internal=0"
)
PY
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
  command -v python3 >/dev/null 2>&1 || die "python3 is required for --zero-c-shim pre-compile symbol audit"
  python3 - "$REPO_ROOT" "$archive_a" "$start_o" "$target_id" "$@" <<'PY'
import re, shutil, subprocess, sys
from pathlib import Path

repo_root = Path(sys.argv[1])
archive_a = Path(sys.argv[2])
start_o = Path(sys.argv[3])
target_id = sys.argv[4]
entries = [Path(p) for p in sys.argv[5:] if p]
nm_bin = shutil.which("llvm-nm") or shutil.which("nm") or "nm"

def nm_defined(path: Path) -> set[str]:
    p = subprocess.run([nm_bin, "-g", "--defined-only", str(path)], text=True, capture_output=True, check=False)
    if p.returncode != 0:
        sys.exit(f"nm failed on {path}: {p.stderr.strip()}")
    out = set()
    for line in p.stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W", "S"}:
            sym = parts[2]
            out.add(sym)
            if target_id.endswith("-macos") and sym.startswith("_"):
                out.add(sym[1:])
    return out

defined_all = nm_defined(archive_a) | nm_defined(start_o)
comment_re = re.compile(r"//[^\n]*|/\*.*?\*/", re.S)
import_re = re.compile(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)")
foreign_re = re.compile(r'@foreign\s*\(\s*"c"\s*,\s*"([^"]+)"\s*\)')

def resolve_mod(src_root: Path, cur: Path, mod: str) -> Path | None:
    parts = mod.rstrip(".").split(".")
    if not parts:
        return None
    for base in (src_root / "zed/selfhost", src_root / "zed/prelude", cur.parent, src_root / "zed/lib"):
        cand = base.joinpath(*parts).with_suffix(".zed")
        if cand.is_file():
            return cand
    return None

failures = []
for entry in entries:
    if not entry.is_file():
        continue
    src_root = repo_root
    ep = entry.resolve()
    for anc in ep.parents:
        if (anc / "zed/selfhost").is_dir():
            src_root = anc
            break
    visited: set[Path] = set()
    stack: list[Path] = [ep]
    foreigns: set[str] = set()
    while stack:
        cur = stack.pop()
        if cur in visited or not cur.is_file():
            continue
        visited.add(cur)
        txt = comment_re.sub("", cur.read_text(encoding="utf-8", errors="ignore"))
        foreigns.update(foreign_re.findall(txt))
        for mod in import_re.findall(txt):
            tgt = resolve_mod(src_root, cur, mod)
            if tgt is not None:
                rt = tgt.resolve()
                if rt not in visited:
                    stack.append(rt)
    missing = sorted(foreigns - defined_all)
    if missing:
        failures.append((entry.name, missing))

if failures:
    lines = [
        "P80 pre-compile --zero-c-shim symbol audit FAILED before compilation:",
        f"  --zero-c-shim ({target_id}) links pure-Zed/zero-libc programs only; the target program(s)",
        "  require @foreign(\"c\", ...) symbols not defined in libzed_rt_pure.a + zed_start.o:",
    ]
    for name, miss in failures:
        lines.append(f"  - {name}: {len(miss)} unresolved symbol(s): {', '.join(miss)}")
    sys.exit("\n".join(lines))
PY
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
  command -v python3 >/dev/null 2>&1 || die "python3 is required for --zero-c-shim pre-link symbol audit"
  python3 - "$archive_a" "$start_o" "$target_id" "$@" <<'PY'
import shutil, subprocess, sys
from pathlib import Path

archive_a = Path(sys.argv[1])
start_o = Path(sys.argv[2])
target_id = sys.argv[3]
user_objs = [Path(p) for p in sys.argv[4:]]
nm_bin = shutil.which("llvm-nm") or shutil.which("nm") or "nm"

MACOS_ALLOWED = frozenset({
    "__exit", "_mmap", "_munmap", "_mprotect", "_write", "_read", "_open", "_close",
    "_ioctl", "_clock_gettime", "_pthread_jit_write_protect_np", "___error", "_fstat",
    "_stat", "_mkdir", "_unlink", "_rename", "_getcwd", "_fork", "_execve", "_waitpid",
    "_getpid", "_nanosleep", "_fsync", "_readlink", "_chmod", "_dlopen", "_dlsym",
    "_dlclose", "_dlerror",
})
WIN_ALLOWED = frozenset({
    "ExitProcess", "VirtualAlloc", "VirtualFree", "VirtualProtect", "WriteFile", "ReadFile",
    "GetStdHandle", "CreateFileA", "CloseHandle", "GetCurrentProcessId", "GetLastError",
    "Sleep", "QueryPerformanceCounter", "QueryPerformanceFrequency", "GetCommandLineW",
    "LoadLibraryA", "GetProcAddress", "FreeLibrary", "GetConsoleMode", "SetConsoleMode",
    "GetConsoleScreenBufferInfo", "FlushFileBuffers", "GetCurrentDirectoryA",
    "CreateDirectoryA", "DeleteFileA", "MoveFileExA", "WSAStartup", "WSACleanup", "socket",
    "closesocket", "connect", "bind", "listen", "accept", "send", "recv", "BCryptGenRandom",
})

def nm_defined(path: Path) -> set[str]:
    p = subprocess.run([nm_bin, "-g", "--defined-only", str(path)], text=True, capture_output=True, check=False)
    if p.returncode != 0:
        sys.exit(f"nm failed on {path}: {p.stderr.strip()}")
    return {
        parts[2] for line in p.stdout.splitlines()
        if len(parts := line.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W", "S"}
    }

def nm_undefs(path: Path) -> set[str]:
    p = subprocess.run([nm_bin, "-u", str(path)], text=True, capture_output=True, check=False)
    if p.returncode != 0:
        sys.exit(f"nm -u failed on {path}: {p.stderr.strip()}")
    out: set[str] = set()
    for line in p.stdout.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] == "U":
            out.add(parts[1])
        elif len(parts) == 1 and parts[0] != "U" and not parts[0].endswith(":"):
            out.add(parts[0])
    return out

provided = nm_defined(archive_a) | nm_defined(start_o)
if target_id.endswith("-macos"):
    provided |= MACOS_ALLOWED
elif target_id.endswith("-windows"):
    provided |= WIN_ALLOWED
needed: set[str] = set()
for uo in user_objs:
    provided |= nm_defined(uo)
    needed |= nm_undefs(uo)

missing = sorted(needed - provided)
if missing:
    sys.exit(
        f"P80 pre-link --zero-c-shim symbol audit FAILED ({', '.join(u.name for u in user_objs)}): "
        f"{len(missing)} undefined symbol(s) missing from {archive_a.name} + {start_o.name}: "
        f"{', '.join(missing)}"
    )
PY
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
      printf '%s -static -nostdlib --build-id=none%s -e _start %s %s --start-group %s --end-group -o %s\n' \
        "$ld_bin" "$([ "$strip_flag" = "1" ] && printf ' -s')" "$start_obj" "$zed_obj" "$pure_archive" "$out_exe"
      ;;
    aarch64-linux)
      printf '%s -m aarch64linux -static -nostdlib --build-id=none%s -e _start %s %s --start-group %s --end-group -o %s\n' \
        "$ld_bin" "$([ "$strip_flag" = "1" ] && printf ' -s')" "$start_obj" "$zed_obj" "$pure_archive" "$out_exe"
      ;;
    riscv64-linux)
      printf '%s -m elf64lriscv -static -nostdlib --build-id=none%s -e _start %s %s --start-group %s --end-group -o %s\n' \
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
      ld_args+=(-e _start "$start_obj" "$zed_obj" --start-group "$pure_archive" --end-group -o "$out_exe")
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
      ld_args+=(-e _start "$start_obj" "$zed_obj" --start-group "$pure_archive" --end-group -o "$out_exe")
      "$ld_bin" "${ld_args[@]}"
      chmod 0755 "$out_exe"
      verify_zero_c_shim_release_elf "$out_exe" "$target_id"
      ;;
    x86_64-macos|aarch64-macos)
      local mac_arch="x86_64"
      if [ "$target_id" = "aarch64-macos" ]; then mac_arch="arm64"; fi
      local -a ld_args=(-arch "$mac_arch" -platform_version macos 12.0 12.0 -e _main "$start_obj" "$zed_obj" "$pure_archive")
      local mac_stub_dir="" sdk_path=""
      if sdk_path="$(resolve_macos_sdk_path 2>/dev/null)"; then
        ld_args+=(-syslibroot "$sdk_path" -lSystem)
      elif [ -f /usr/lib/libSystem.B.dylib ]; then
        ld_args+=(/usr/lib/libSystem.B.dylib)
      else
        mac_stub_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_macos_tbd.XXXXXX")"
        bash "$REPO_ROOT/scripts/lib_zed_repo_gate.sh" run emit-cross-rt -- --target "$target_id" --out-dir "$mac_stub_dir" --emit-sys-stubs >/dev/null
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
        bash "$REPO_ROOT/scripts/lib_zed_repo_gate.sh" run emit-cross-rt -- --target "$target_id" --out-dir "$win_stub_dir" --emit-sys-stubs >/dev/null
        local _stem
        for _stem in kernel32 ws2_32 bcrypt; do
          "$ld_bin" "/def:${win_stub_dir}/${_stem}.def" "/machine:${win_mach}" "/out:${win_stub_dir}/${_stem}.lib" >/dev/null
        done
        k32_lib="${win_stub_dir}/kernel32.lib"
        ws2_lib="${win_stub_dir}/ws2_32.lib"
        bcr_lib="${win_stub_dir}/bcrypt.lib"
      fi
      "$ld_bin" "/machine:${win_mach}" /subsystem:console /nodefaultlib /entry:mainCRTStartup \
        "$start_obj" "$zed_obj" "$pure_archive" "$k32_lib" "$ws2_lib" "$bcr_lib" "/out:${out_exe}"
      [ -z "$win_stub_dir" ] || rm -rf -- "$win_stub_dir"
      verify_zero_c_shim_release_pe "$out_exe" "$target_id"
      ;;
  esac
}

stage_pure_rt_bundle_cross_target() {
  local target_id="$1"
  local compiler_bin="$2"
  local final_ar="$3"
  local start_o="$4"
  local tmp_work="$5"
  local tier0_only="${6:-0}"

  [ -f "$CROSS_RT_OBJ_EMITTER" ] || die "missing cross-target pure-Zed RT object emitter: ${CROSS_RT_OBJ_EMITTER}"
  local rt_emit_mode=""
  if [ "$tier0_only" = "0" ]; then
    rt_emit_mode="$(detect_emit_obj_mode "$compiler_bin" "$target_id")"
  fi

  echo "==> Building cross-target pure-Zed runtime archive (${target_id}, tier0_only=${tier0_only}, emit=${rt_emit_mode:-tier0})..." >&2
  python3 - "$REPO_ROOT" "$compiler_bin" "$final_ar" "$start_o" "$PURE_RT_GAP_DIR" "$PURE_RT_ECS_DIR" "$PURE_RT_TAIL_DIR" "$PURE_RT_OS_DIR" "$tmp_work" "$target_id" "$rt_emit_mode" "$tier0_only" "$CROSS_RT_OBJ_EMITTER" >&2 <<'PY'
import concurrent.futures, os, re, shutil, subprocess, sys
from pathlib import Path

repo_root = Path(sys.argv[1])
compiler = Path(sys.argv[2]) if sys.argv[2] else None
final_ar = Path(sys.argv[3])
start_o = Path(sys.argv[4])
gap_dir = Path(sys.argv[5])
ecs_dir = Path(sys.argv[6])
tail_dir = Path(sys.argv[7])
os_dir = Path(sys.argv[8])
work_dir = Path(sys.argv[9])
target_id = sys.argv[10]
emit_mode = sys.argv[11]
tier0_only = sys.argv[12] == "1"
emitter_py = Path(sys.argv[13])

ar_bin = shutil.which("llvm-ar") or shutil.which("ar")
nm_bin = shutil.which("llvm-nm") or shutil.which("nm")
objcopy_bin = shutil.which("llvm-objcopy") or shutil.which("objcopy")
if not ar_bin or not nm_bin:
    raise RuntimeError("missing llvm-ar/ar or llvm-nm/nm for cross-target pure-Zed runtime staging")

Z20A_UNITS = (
    (
        "z13_slab_rc.o",
        "zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed",
        False,
        (
            ("s1_int_dup", "s1_z13_int_dup"),
            ("s1_int_drop", "s1_z13_int_drop"),
            ("s1_int_return_main", "s1_z13_int_return_main"),
        ),
        (),
    ),
    (
        "z13_arr_str_math.o",
        "zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed",
        False,
        (("s1_int_pow", "s1_z13_int_pow"),),
        (),
    ),
    (
        "z14_coll_map_set.o",
        "zed/prelude/rt_exports_s1_coll/s1_coll_map_set_abi.zed",
        True,
        (("s1_map_get", "s1_rtk_map_get"), ("s1_map_len", "s1_rtk_map_len")),
        (),
    ),
    (
        "z14_coll_clo_io.o",
        "zed/prelude/rt_exports_s1_coll/s1_coll_clo_io_abi.zed",
        True,
        (),
        ("sys_retry",),
    ),
    (
        "z18_gap_exports.o",
        "zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed",
        False,
        (),
        (),
    ),
    (
        "z15_num_bigint_alg.o",
        "zed/prelude/rt_exports_s1_num/s1_num_bigint_alg_abi.zed",
        True,
        (),
        ("ba_fl", "ba_ld", "ba_ok", "ba_st"),
    ),
    (
        "z15_num_ad_zset.o",
        "zed/prelude/rt_exports_s1_num/s1_num_ad_zset_abi.zed",
        True,
        (),
        (),
    ),
    (
        "z15_num_bytes_any.o",
        "zed/prelude/rt_exports_s1_num/s1_num_bytes_any_abi.zed",
        True,
        (
            ("s1_const_cache_get", "s1_rtk_const_cache_get"),
            ("s1_const_cache_put", "s1_rtk_const_cache_put"),
        ),
        ("ba_fl", "ba_ld", "ba_ok", "ba_st"),
    ),
    (
        "z9_os_tty_replace.o",
        "zed/prelude/rt_exports_num/rt_exp_os_tty_replace.zed",
        True,
        (),
        ("sys_retry",),
    ),
    (
        "z20a_bigint_abi.o",
        "zed/prelude/rt_unified_pure/rt_unified_bigint_abi.zed",
        False,
        (),
        (),
    ),
    (
        "z20a_bigint_bit_abi.o",
        "zed/prelude/rt_unified_pure/rt_unified_bigint_bit_abi.zed",
        True,
        (),
        (),
    ),
    (
        "z20a_gap_abi.o",
        "zed/prelude/rt_unified_pure/rt_unified_gap_abi.zed",
        False,
        (),
        (),
    ),
    (
        "z20a_math_str_abi.o",
        "zed/prelude/rt_unified_pure/rt_unified_math_str_abi.zed",
        False,
        (),
        (),
    ),
)
GAP_UNITS = (
    "s1_gap_fs", "s1_gap_fs_dir", "s1_gap_os_cli", "s1_gap_os_proc",
    "s1_gap_tty", "s1_gap_f64_core", "s1_gap_f64_trig", "s1_gap_int_math",
    "s1_gap_str", "s1_gap_str_ops", "s1_gap_arr", "s1_gap_misc",
    "s1_gap_net", "s1_gap_net_dgram", "s1_gap_store",
)
ECS_UNITS = (
    "s1_ecs_v091_abi", "s1_ecs_v091_unboxed", "s1_ecs_v091_aux", "s1_ecs_v091_gen_dense",
    "s1_ecs_v091_cabi_p1", "s1_ecs_v091_cabi_p2", "s1_ecs_v091_cabi_p34",
)
Z14_GAP_REDEFS = (
    ("s1_argc", "s1_rtk_argc"),
    ("s1_flush_stdout", "s1_rtk_flush_stdout"),
    ("s1_clock_now", "s1_rtk_clock_now"),
    ("s1_io_read_file", "s1_rtk_io_read_file"),
    ("s1_io_write_file", "s1_rtk_io_write_file"),
    ("s1_fs_file_exists", "s1_rtk_fs_file_exists"),
    ("s1_fs_read_file", "s1_rtk_fs_read_file"),
)
Z15_BYTES_REDEFS = (
    ("s1_bytes_empty", "s1_rtk_bytes_empty"),
    ("s1_bytes_single", "s1_rtk_bytes_single"),
    ("s1_bytes_from_words", "s1_rtk_bytes_from_words"),
    ("s1_any_len", "s1_rtk_any_len"),
    ("s1_rat_gcd", "s1_rtk_rat_gcd"),
    ("s1_rat_new", "s1_rtk_rat_new"),
    ("s1_rat_neg", "s1_rtk_rat_neg"),
    ("s1_rat_add", "s1_rtk_rat_add"),
    ("s1_rat_sub", "s1_rtk_rat_sub"),
    ("s1_rat_mul", "s1_rtk_rat_mul"),
    ("s1_rat_div", "s1_rtk_rat_div"),
    ("s1_rat_cmp", "s1_rtk_rat_cmp"),
    ("s1_rat_to_f64", "s1_rtk_rat_to_f64"),
)
EXPORT_C_RE = re.compile(r'@export_c\s*\(\s*"([^"]+)"\s*\)\s*(?:local\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\(', re.S)

def run(cmd, cwd=None):
    p = subprocess.run(cmd, cwd=str(cwd) if cwd else None, text=True, capture_output=True, check=False)
    if p.returncode != 0:
        raise RuntimeError(f"command failed ({' '.join(cmd)}):\n{p.stdout}\n{p.stderr}")
    return p.stdout

def nm_defined(obj):
    out = run([nm_bin, "-g", "--defined-only", str(obj)])
    return {
        parts[2] for line in out.splitlines()
        if len(parts := line.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W", "S"}
    }

obj_dir = work_dir / "merged_objs"
obj_dir.mkdir(parents=True, exist_ok=True)
tier0_dir = work_dir / "tier0_objs"
run(["bash", str(repo_root / "scripts/lib_zed_repo_gate.sh"), "run", "emit-cross-rt", "--", "--target", target_id, "--out-dir", str(tier0_dir)], cwd=repo_root)
shutil.copy2(tier0_dir / "zed_start.o", start_o)
prims_o = obj_dir / "z20a_prims.o"
tramp_o = obj_dir / "z20a_bi_trampolines.o"
shutil.copy2(tier0_dir / "z20a_prims.o", prims_o)
shutil.copy2(tier0_dir / "z20a_bi_trampolines.o", tramp_o)

if tier0_only:
    all_members = [prims_o.name, tramp_o.name]
    run([ar_bin, "rcs", str(final_ar), *all_members], cwd=obj_dir)
    print(f"==> Built cross-target Tier-0 pure-Zed archive ({target_id}): members={len(all_members)} ({final_ar.stat().st_size} bytes)")
    sys.exit(0)

if not objcopy_bin:
    raise RuntimeError("missing llvm-objcopy/objcopy for cross-target pure-Zed runtime compilation")

pfx = "_" if target_id.endswith("-macos") else ""
gap_present = [u for u in GAP_UNITS if gap_dir.is_dir() and (gap_dir / f"{u}.zed").is_file()]
ecs_present = [u for u in ECS_UNITS if ecs_dir.is_dir() and (ecs_dir / f"{u}.zed").is_file()]
tail_paths = sorted(tail_dir.glob("s1_tail_*_abi.zed")) if tail_dir.is_dir() else []
has_tail_bytes = any(p.stem == "s1_tail_bytes_abi" for p in tail_paths)

jobs = []
for oname, zrel, loc_m, redefs, loc_ex in Z20A_UNITS:
    if oname == "z14_coll_clo_io.o" and gap_present:
        redefs = (*redefs, *Z14_GAP_REDEFS)
    elif oname == "z15_num_bytes_any.o" and has_tail_bytes:
        redefs = (*redefs, *Z15_BYTES_REDEFS)
    jobs.append((oname, repo_root / zrel, loc_m, redefs, loc_ex))

for u in gap_present:
    redefs = (("s1_box_pair_taglist", "s1_z20b_box_pair_taglist"),) if u == "s1_gap_misc" else ()
    jobs.append((f"z20b_{u}.o", gap_dir / f"{u}.zed", True, redefs, ()))

for u in ecs_present:
    jobs.append((f"z17_{u}.o", ecs_dir / f"{u}.zed", True, (), ()))

for zp in tail_paths:
    jobs.append((f"z20b2_{zp.stem}.o", zp, True, (), ()))

tty_bridge = os_dir / "s1_os_tty_bridge.zed"
if tty_bridge.is_file():
    jobs.append(("z16_tty_bridge.o", tty_bridge, True, (), ()))

def compile_one(spec):
    oname, zpath, loc_mangled, redefs, loc_exact = spec
    out_o = obj_dir / oname
    if emit_mode == "build-emit-obj":
        run([str(compiler), "build", "--emit-obj", "--target", target_id, str(zpath), "-o", str(out_o)], cwd=repo_root)
    elif emit_mode == "build-target-obj":
        run([str(compiler), "build", "--target", target_id, str(zpath), "-o", str(out_o)], cwd=repo_root)
    elif emit_mode in ("emit-arm64", "emit-riscv64"):
        run([str(compiler), emit_mode, str(zpath), str(out_o)], cwd=repo_root)
    else:
        run([str(compiler), "emit-obj", "--target", target_id, str(zpath), str(out_o)], cwd=repo_root)

    defs = nm_defined(out_o)
    # Support stage1_driver `zed$entry$<fn>` naming alongside zedc_full direct @export_c naming.
    entry_pfx = f"{pfx}zed$entry$"
    entry_syms = [s for s in defs if s.startswith(entry_pfx)]
    if entry_syms:
        src_txt = zpath.read_text(encoding="utf-8", errors="ignore")
        ec_map = {fn: cn for cn, fn in EXPORT_C_RE.findall(src_txt)}
        oc_ent = [objcopy_bin]
        for s in sorted(entry_syms):
            fn = s[len(entry_pfx):]
            target_sym = f"{pfx}{ec_map.get(fn, fn)}"
            oc_ent.extend(["--redefine-sym", f"{s}={target_sym}"])
        if len(oc_ent) > 1:
            oc_ent.append(str(out_o))
            run(oc_ent)
            defs = nm_defined(out_o)

    to_loc = {f"{pfx}{x}" for x in loc_exact} & defs
    # Always localize `$`-mangled imported module helpers and synthetic closures across units so 0 collisions occur
    to_loc |= {s for s in defs if "$" in s or s.startswith(f"{pfx}__s1_clo_")}
    if loc_mangled:
        to_loc |= {s for s in defs if "__" in s and not s.startswith(f"{pfx}__rt_")}
    if to_loc:
        lf = obj_dir / f"{oname}.localize"
        lf.write_text("\n".join(sorted(to_loc)) + "\n", encoding="utf-8")
        run([objcopy_bin, f"--localize-symbols={lf}", str(out_o)])
        defs = nm_defined(out_o)
    if redefs:
        oc = [objcopy_bin]
        for old, new in redefs:
            pold, pnew = f"{pfx}{old}", f"{pfx}{new}"
            if pold in defs:
                oc.extend(["--redefine-sym", f"{pold}={pnew}"])
        if len(oc) > 1:
            oc.append(str(out_o))
            run(oc)
    return oname

with concurrent.futures.ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 4)) as ex:
    compiled_members = list(ex.map(compile_one, jobs))

all_members = compiled_members + [prims_o.name, tramp_o.name]
run([ar_bin, "rcs", str(final_ar), *all_members], cwd=obj_dir)
print(
    f"==> Built cross-target unified pure-Zed archive ({target_id}): "
    f"members={len(all_members)} ({final_ar.stat().st_size} bytes)"
)
PY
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
  local norm_stage_dir rt_dir tmp_work

  is_supported_zero_c_shim_target "$target_id" \
    || die "stage-pure-rt unsupported target '${target_id}' (supported: x86_64-linux, aarch64-linux, riscv64-linux, x86_64-macos, aarch64-macos, x86_64-windows, aarch64-windows)"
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
      prebuilt_archive="$(dirname "$prebuilt_start")/libzed_rt_pure.a"
    fi
    [ -s "$prebuilt_archive" ] || die "missing pure-Zed runtime archive: ${prebuilt_archive}"
    [ -s "$prebuilt_start" ] || die "missing pure-Zed startup object: ${prebuilt_start}"
    if [ "$dry_run" = "1" ]; then
      echo "STAGE_PURE_RT_DRY_RUN_OK: target=${target_id} prebuilt archive=${prebuilt_archive} start=${prebuilt_start} dest=${rt_dir}"
      return 0
    fi
    audit_pure_rt_archive_and_start "$prebuilt_archive" "$prebuilt_start" "$target_id" "$tier0_only" >&2
    mkdir -p "$rt_dir"
    cp "$prebuilt_archive" "${rt_dir}/libzed_rt_pure.a"
    cp "$prebuilt_start" "${rt_dir}/zed_start.o"
    chmod 0644 "${rt_dir}/libzed_rt_pure.a" "${rt_dir}/zed_start.o"
    [ ! -e "${norm_stage_dir}/bin/lib" ] || die "forbidden bin/lib directory present in ${norm_stage_dir}"
    echo "==> Staged verified prebuilt pure-Zed runtime bundle (${target_id}): ${rt_dir}/{libzed_rt_pure.a,zed_start.o}" >&2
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
    echo "STAGE_PURE_RT_DRY_RUN_OK: target=${target_id} compiler=${compiler_bin:-tier0} dest=${rt_dir} gap=$([ -d "$PURE_RT_GAP_DIR" ] && echo 1 || echo 0) ecs=$([ -d "$PURE_RT_ECS_DIR" ] && echo 1 || echo 0) tail=$([ -d "$PURE_RT_TAIL_DIR" ] && echo 1 || echo 0)"
    return 0
  fi

  tmp_work="$(mktemp -d "${TMPDIR:-/tmp}/zed_stage_pure_rt.XXXXXX")"
  _CLEANUP_PURE_RT_WORK="$tmp_work"

  local start_o="${tmp_work}/zed_start.o"
  local final_ar="${tmp_work}/libzed_rt_pure.a"

  if [ "$target_id" != "x86_64-linux" ]; then
    if ! stage_pure_rt_bundle_cross_target "$target_id" "$compiler_bin" "$final_ar" "$start_o" "$tmp_work" "$tier0_only"; then
      die "failed to build cross-target pure-Zed libzed_rt_pure.a + zed_start.o (${target_id})"
    fi
    audit_pure_rt_archive_and_start "$final_ar" "$start_o" "$target_id" "$tier0_only" >&2
    mkdir -p "$rt_dir"
    cp "$final_ar" "${rt_dir}/libzed_rt_pure.a"
    cp "$start_o" "${rt_dir}/zed_start.o"
    chmod 0644 "${rt_dir}/libzed_rt_pure.a" "${rt_dir}/zed_start.o"
    cleanup_wasi_stage "$_CLEANUP_PURE_RT_WORK"
    _CLEANUP_PURE_RT_WORK=""
    [ ! -e "${norm_stage_dir}/bin/lib" ] || die "forbidden bin/lib directory present in ${norm_stage_dir}"
    [ -s "${rt_dir}/libzed_rt_pure.a" ] || die "failed to stage ${rt_dir}/libzed_rt_pure.a"
    [ -s "${rt_dir}/zed_start.o" ] || die "failed to stage ${rt_dir}/zed_start.o"
    echo "==> Staged cross-target pure-Zed zero-C-shim runtime bundle (${target_id}): ${rt_dir}/{libzed_rt_pure.a,zed_start.o}" >&2
    return 0
  fi

  local rt_emit_mode
  rt_emit_mode="$(detect_emit_obj_mode "$compiler_bin" "x86_64-linux")"

  echo "==> Building unified pure-Zed runtime archive (Z20a + Z17 ECS + Z20b gap + Z20b-2 tail) directly from pure-Zed sources..." >&2
  if ! python3 - "$REPO_ROOT" "$compiler_bin" "$final_ar" "$start_o" "$PURE_RT_GAP_DIR" "$PURE_RT_ECS_DIR" "$PURE_RT_TAIL_DIR" "$tmp_work" "$rt_emit_mode" >&2 <<'PY'
import concurrent.futures, os, re, subprocess, sys
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(65536)

repo_root = Path(sys.argv[1])
compiler = Path(sys.argv[2])
final_ar = Path(sys.argv[3])
start_o = Path(sys.argv[4])
gap_dir = Path(sys.argv[5])
ecs_dir = Path(sys.argv[6])
tail_dir = Path(sys.argv[7])
work_dir = Path(sys.argv[8])
emit_mode = sys.argv[9]

Z20A_UNITS = (
    (
        "z13_slab_rc.o",
        "zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed",
        False,
        (
            ("s1_int_dup", "s1_z13_int_dup"),
            ("s1_int_drop", "s1_z13_int_drop"),
            ("s1_int_return_main", "s1_z13_int_return_main"),
        ),
        (),
    ),
    (
        "z13_arr_str_math.o",
        "zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed",
        False,
        (("s1_int_pow", "s1_z13_int_pow"),),
        (),
    ),
    (
        "z14_coll_map_set.o",
        "zed/prelude/rt_exports_s1_coll/s1_coll_map_set_abi.zed",
        True,
        (("s1_map_get", "s1_rtk_map_get"), ("s1_map_len", "s1_rtk_map_len")),
        (),
    ),
    (
        "z14_coll_clo_io.o",
        "zed/prelude/rt_exports_s1_coll/s1_coll_clo_io_abi.zed",
        True,
        (),
        ("sys_retry",),
    ),
    (
        "z18_gap_exports.o",
        "zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed",
        False,
        (),
        (),
    ),
    (
        "z15_num_bigint_alg.o",
        "zed/prelude/rt_exports_s1_num/s1_num_bigint_alg_abi.zed",
        True,
        (),
        ("ba_fl", "ba_ld", "ba_ok", "ba_st"),
    ),
    (
        "z15_num_ad_zset.o",
        "zed/prelude/rt_exports_s1_num/s1_num_ad_zset_abi.zed",
        True,
        (),
        (),
    ),
    (
        "z15_num_bytes_any.o",
        "zed/prelude/rt_exports_s1_num/s1_num_bytes_any_abi.zed",
        True,
        (
            ("s1_const_cache_get", "s1_rtk_const_cache_get"),
            ("s1_const_cache_put", "s1_rtk_const_cache_put"),
        ),
        ("ba_fl", "ba_ld", "ba_ok", "ba_st"),
    ),
    (
        "z9_os_tty_replace.o",
        "zed/prelude/rt_exports_num/rt_exp_os_tty_replace.zed",
        True,
        (),
        ("sys_retry",),
    ),
    (
        "z20a_bigint_abi.o",
        "zed/prelude/rt_unified_pure/rt_unified_bigint_abi.zed",
        False,
        (),
        (),
    ),
    (
        "z20a_bigint_bit_abi.o",
        "zed/prelude/rt_unified_pure/rt_unified_bigint_bit_abi.zed",
        True,
        (),
        (),
    ),
    (
        "z20a_gap_abi.o",
        "zed/prelude/rt_unified_pure/rt_unified_gap_abi.zed",
        False,
        (),
        (),
    ),
    (
        "z20a_math_str_abi.o",
        "zed/prelude/rt_unified_pure/rt_unified_math_str_abi.zed",
        False,
        (),
        (),
    ),
)

Z16_TTY_LOCALIZE_STUBS = (
    "__rt_load_u8",
    "__rt_store_u8",
    "s1_arr_from_words_rc",
    "s1_arr_get_checked",
    "s1_arr_set_checked_rc",
    "s1_box_alloc",
    "s1_box_set",
    "s1_box_take_field",
    "s1_heap_alloc",
    "s1_rc_drop_tagged",
    "s1_str_byte_at",
)

GAP_UNITS = (
    "s1_gap_fs", "s1_gap_fs_dir", "s1_gap_os_cli", "s1_gap_os_proc",
    "s1_gap_tty", "s1_gap_f64_core", "s1_gap_f64_trig", "s1_gap_int_math",
    "s1_gap_str", "s1_gap_str_ops", "s1_gap_arr", "s1_gap_misc",
    "s1_gap_net", "s1_gap_net_dgram", "s1_gap_store",
)
ECS_UNITS = (
    "s1_ecs_v091_abi", "s1_ecs_v091_unboxed", "s1_ecs_v091_aux", "s1_ecs_v091_gen_dense",
    "s1_ecs_v091_cabi_p1", "s1_ecs_v091_cabi_p2", "s1_ecs_v091_cabi_p34",
)
Z14_GAP_REDEFS = (
    ("s1_argc", "s1_rtk_argc"),
    ("s1_flush_stdout", "s1_rtk_flush_stdout"),
    ("s1_clock_now", "s1_rtk_clock_now"),
    ("s1_io_read_file", "s1_rtk_io_read_file"),
    ("s1_io_write_file", "s1_rtk_io_write_file"),
    ("s1_fs_file_exists", "s1_rtk_fs_file_exists"),
    ("s1_fs_read_file", "s1_rtk_fs_read_file"),
)
Z15_BYTES_REDEFS = (
    ("s1_bytes_empty", "s1_rtk_bytes_empty"),
    ("s1_bytes_single", "s1_rtk_bytes_single"),
    ("s1_bytes_from_words", "s1_rtk_bytes_from_words"),
    ("s1_any_len", "s1_rtk_any_len"),
    ("s1_rat_gcd", "s1_rtk_rat_gcd"),
    ("s1_rat_new", "s1_rtk_rat_new"),
    ("s1_rat_neg", "s1_rtk_rat_neg"),
    ("s1_rat_add", "s1_rtk_rat_add"),
    ("s1_rat_sub", "s1_rtk_rat_sub"),
    ("s1_rat_mul", "s1_rtk_rat_mul"),
    ("s1_rat_div", "s1_rtk_rat_div"),
    ("s1_rat_cmp", "s1_rtk_rat_cmp"),
    ("s1_rat_to_f64", "s1_rtk_rat_to_f64"),
)
REQUIRED_TAIL_SYMS = (
    "s1_bytes_empty", "s1_bytes_single",
    "s1_dl_open", "s1_dl_sym", "s1_dl_close", "s1_dl_last_error",
    "s1_zabi_call_init", "s1_zabi_call_backend_v1",
    "s1_arr_all", "s1_arr_any", "s1_arr_find", "s1_arr_map_rc", "s1_int_in_ranges",
)

def run(cmd, cwd=None):
    p = subprocess.run(cmd, cwd=str(cwd) if cwd else None, text=True, capture_output=True, check=False)
    if p.returncode != 0:
        raise RuntimeError(f"command failed ({' '.join(cmd)}):\n{p.stdout}\n{p.stderr}")
    return p.stdout

def nm_defined(obj):
    out = run(["nm", "-g", "--defined-only", str(obj)])
    return {
        parts[2] for line in out.splitlines()
        if len(parts := line.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
    }

def emit_packed_elf64(zed_rel: str, fn_name: str, exact_len: int, runner_zed: Path, out_obj: Path):
    src = (repo_root / zed_rel).read_text(encoding="utf-8")
    runner_zed.write_text(src + f"\nmain() -> int = {fn_name}();\n", encoding="utf-8")
    out = run([str(compiler), "run", str(runner_zed)], cwd=repo_root).strip()
    m_res = re.search(r"ok:\s*(?:main\(\)\s*=>\s*|run\s+result=)(-?\d+)", out)
    if not m_res:
        raise RuntimeError(f"unexpected pure-Zed emitter output for {zed_rel}: {out!r}")
    packed_val = int(m_res.group(1))
    raw = packed_val.to_bytes((packed_val.bit_length() + 7) // 8, "little")
    if len(raw) < exact_len + 1 or raw[-1] != 1:
        raise RuntimeError(f"{zed_rel}: bad MSB sentinel or short output ({len(raw)} < {exact_len + 1})")
    out_obj.write_bytes(raw[:exact_len])

obj_dir = work_dir / "merged_objs"
obj_dir.mkdir(parents=True, exist_ok=True)

gap_present = [u for u in GAP_UNITS if gap_dir.is_dir() and (gap_dir / f"{u}.zed").is_file()]
ecs_present = [u for u in ECS_UNITS if ecs_dir.is_dir() and (ecs_dir / f"{u}.zed").is_file()]
tail_paths = sorted(tail_dir.glob("s1_tail_*_abi.zed")) if tail_dir.is_dir() else []
has_tail_bytes = any(p.stem == "s1_tail_bytes_abi" for p in tail_paths)

jobs = []
for oname, zrel, loc_m, redefs, loc_ex in Z20A_UNITS:
    if oname == "z14_coll_clo_io.o" and gap_present:
        redefs = (*redefs, *Z14_GAP_REDEFS)
    elif oname == "z15_num_bytes_any.o" and has_tail_bytes:
        redefs = (*redefs, *Z15_BYTES_REDEFS)
    jobs.append((oname, repo_root / zrel, loc_m, redefs, loc_ex))

for u in gap_present:
    redefs = (("s1_box_pair_taglist", "s1_z20b_box_pair_taglist"),) if u == "s1_gap_misc" else ()
    jobs.append((f"z20b_{u}.o", gap_dir / f"{u}.zed", True, redefs, ()))

for u in ecs_present:
    jobs.append((f"z17_{u}.o", ecs_dir / f"{u}.zed", True, (), ()))

for zp in tail_paths:
    jobs.append((f"z20b2_{zp.stem}.o", zp, True, (), ()))

EXPORT_C_FN_RE = re.compile(
    r'@export_c\(\s*"([^"]+)"\s*\)\s*'
    r"(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s*)*"
    r"(?:local\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\(",
    re.MULTILINE,
)

def strip_zed_comments_keep_strings(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    in_str = False
    while i < n:
        ch = src[i]
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "/" and i + 1 < n and src[i + 1] == "/":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and i + 1 < n and src[i + 1] == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "*":
                    depth += 1
                    i += 2
                elif src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(" ")
        else:
            out.append(ch)
            i += 1
    return "".join(out)

def compile_one(spec):
    oname, zpath, loc_mangled, redefs, loc_exact = spec
    out_o = obj_dir / oname
    if emit_mode == "build-emit-obj":
        run([str(compiler), "build", "--emit-obj", str(zpath), "-o", str(out_o)], cwd=repo_root)
    else:
        run([str(compiler), "emit-obj", str(zpath), str(out_o)], cwd=repo_root)

    defs = nm_defined(out_o)
    redef_map = {}
    for old, new in redefs:
        if old != new:
            redef_map.setdefault(old, new)
    loc_exact_set = set(loc_exact)

    entry_redefs = []
    entry_localize = set()
    post_entry_defs = set(defs)
    entry_syms = sorted(s for s in defs if s.startswith("zed$entry$"))
    if entry_syms:
        cleaned = strip_zed_comments_keep_strings(zpath.read_text(encoding="utf-8", errors="ignore"))
        ec_map = {fn: cn for cn, fn in EXPORT_C_FN_RE.findall(cleaned)}
        claimed = set(defs)
        for sym in entry_syms:
            fn = sym[len("zed$entry$"):]
            if not fn or "$" in fn:
                entry_localize.add(sym)
                continue
            bare = ec_map.get(fn, fn)
            if bare in defs or fn in defs or fn in loc_exact_set or bare in loc_exact_set:
                entry_localize.add(sym)
                continue
            target = redef_map[bare] if bare in redef_map else (redef_map[fn] if fn in redef_map else bare)
            if target in claimed:
                entry_localize.add(sym)
                continue
            entry_redefs.append((sym, target))
            claimed.add(target)
            post_entry_defs.discard(sym)
            post_entry_defs.add(target)

    to_loc = (loc_exact_set | entry_localize) & post_entry_defs
    to_loc |= {s for s in post_entry_defs if "$" in s or s.startswith("__s1_clo_")}
    if loc_mangled:
        to_loc |= {s for s in post_entry_defs if "__" in s and not s.startswith("__rt_")}

    if entry_redefs:
        oc_ent = ["objcopy"]
        for old, new in entry_redefs:
            oc_ent.extend(["--redefine-sym", f"{old}={new}"])
        oc_ent.append(str(out_o))
        run(oc_ent)
    if to_loc:
        lf = obj_dir / f"{oname}.localize"
        lf.write_text("\n".join(sorted(to_loc)) + "\n", encoding="utf-8")
        run(["objcopy", f"--localize-symbols={lf}", str(out_o)])
    remaining_globals = post_entry_defs - to_loc
    bare_redefs = [(old, new) for old, new in redef_map.items() if old in remaining_globals]
    if bare_redefs:
        oc = ["objcopy"]
        for old, new in bare_redefs:
            oc.extend(["--redefine-sym", f"{old}={new}"])
        oc.append(str(out_o))
        run(oc)
    return oname

tty_rel = "zed/selfhost/stage1_driver/zero_shim_cli/zero_shim_tty_elf_emit.zed"
m_tty = re.search(r"TTY_RT_OBJ_BYTES\s*=\s*(\d+)\s*;", (repo_root / tty_rel).read_text(encoding="utf-8"))
if not m_tty:
    raise RuntimeError(f"missing TTY_RT_OBJ_BYTES in {tty_rel}")
stubs_rel = "zed/prelude/rt_unified_pure/rt_unified_elf_stubs.zed"
stubs_txt = (repo_root / stubs_rel).read_text(encoding="utf-8")
lens = {}
for cn in ("Z20A_PRIMS_OBJ_BYTES", "Z20A_START_OBJ_BYTES", "Z20A_TRAMP_OBJ_BYTES"):
    ml = re.search(rf"{cn}\s*=\s*(\d+)\s*;", stubs_txt)
    if not ml:
        raise RuntimeError(f"missing {cn} in {stubs_rel}")
    lens[cn] = int(ml.group(1))

tty_o = obj_dir / "z16_tty_linux_x64.o"
prims_o = obj_dir / "z20a_prims.o"
tramp_o = obj_dir / "z20a_bi_trampolines.o"

with concurrent.futures.ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 4)) as ex:
    futs = [ex.submit(compile_one, spec) for spec in jobs]
    f_tty = ex.submit(emit_packed_elf64, tty_rel, "emit_tty_rt_obj_packed", int(m_tty.group(1)), work_dir / "run_tty.zed", tty_o)
    f_pr = ex.submit(emit_packed_elf64, stubs_rel, "emit_z20a_prims_obj_packed", lens["Z20A_PRIMS_OBJ_BYTES"], work_dir / "run_prims.zed", prims_o)
    f_tr = ex.submit(emit_packed_elf64, stubs_rel, "emit_z20a_tramp_obj_packed", lens["Z20A_TRAMP_OBJ_BYTES"], work_dir / "run_tramp.zed", tramp_o)
    f_st = ex.submit(emit_packed_elf64, stubs_rel, "emit_z20a_start_obj_packed", lens["Z20A_START_OBJ_BYTES"], work_dir / "run_start.zed", start_o)
    compiled_members = [f.result() for f in futs]
    f_tty.result()
    tty_loc = obj_dir / "z16_tty_linux_x64.o.localize"
    tty_loc.write_text("\n".join(Z16_TTY_LOCALIZE_STUBS) + "\n", encoding="utf-8")
    run(["objcopy", f"--localize-symbols={tty_loc}", str(tty_o)])
    f_pr.result()
    f_tr.result()
    f_st.result()

all_members = compiled_members + [tty_o.name, prims_o.name, tramp_o.name]
run(["ar", "rcs", str(final_ar), *all_members], cwd=obj_dir)
if tail_paths:
    merged_defs = nm_defined(final_ar)
    miss_tail = [s for s in REQUIRED_TAIL_SYMS if s not in merged_defs]
    if miss_tail:
        raise RuntimeError(f"merged pure-Zed archive missing required rt_exports_s1_tail exports: {miss_tail}")
print(
    f"==> Built unified pure-Zed archive: base={len(Z20A_UNITS) + 3} + gap={len(gap_present)} "
    f"+ ecs={len(ecs_present)} + tail={len(tail_paths)} = {len(all_members)} members ({final_ar.stat().st_size} bytes)"
)
PY
  then
    die "failed to build unified pure-Zed libzed_rt_pure.a + zed_start.o"
  fi

  audit_pure_rt_archive_and_start "$final_ar" "$start_o" >&2

  mkdir -p "$rt_dir"
  cp "$final_ar" "${rt_dir}/libzed_rt_pure.a"
  cp "$start_o" "${rt_dir}/zed_start.o"
  chmod 0644 "${rt_dir}/libzed_rt_pure.a" "${rt_dir}/zed_start.o"
  cleanup_wasi_stage "$_CLEANUP_PURE_RT_WORK"
  _CLEANUP_PURE_RT_WORK=""

  [ ! -e "${norm_stage_dir}/bin/lib" ] || die "forbidden bin/lib directory present in ${norm_stage_dir}"
  [ -s "${rt_dir}/libzed_rt_pure.a" ] || die "failed to stage ${rt_dir}/libzed_rt_pure.a"
  [ -s "${rt_dir}/zed_start.o" ] || die "failed to stage ${rt_dir}/zed_start.o"
  echo "==> Staged pure-Zed zero-C-shim runtime bundle: ${rt_dir}/{libzed_rt_pure.a,zed_start.o}" >&2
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
      if [ "$target_id" = "$host_tgt" ] && { [ "$target_id" = "x86_64-linux" ] || [ "$hermetic" = "1" ]; }; then
        emit_args=(emit-obj "$boot_main_path" "$out_obj")
      else
        emit_args=(emit-obj --target "$target_id" "$boot_main_path" "$out_obj")
      fi
      ;;
    build-emit-obj)
      if [ "$target_id" = "$host_tgt" ] && { [ "$target_id" = "x86_64-linux" ] || [ "$hermetic" = "1" ]; }; then
        emit_args=(build --emit-obj "$boot_main_path" -o "$out_obj")
      else
        emit_args=(build --emit-obj --target "$target_id" "$boot_main_path" -o "$out_obj")
      fi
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

  if [ "$hermetic" = "1" ]; then
    env -i PATH=/nonexistent ZED_S1_VERIFY_LIVE_ZERO=1 "$compiler_bin" "${emit_args[@]}"
  else
    ZED_S1_VERIFY_LIVE_ZERO=1 "$compiler_bin" "${emit_args[@]}"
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

stage_versioned_source_tree() {
  local tag_name="$1"
  local parent_dir="$2"
  local commit_stamp="${3:-$(resolve_build_commit)}"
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
  command -v python3 >/dev/null 2>&1 || die "python3 is required to emit ZABI v1 .wasm backend modules"
  python3 - "$stem" "$out_wasm" <<'PY'
import hashlib, struct, sys

stem, out_path = sys.argv[1], sys.argv[2]

def uleb(n: int) -> bytes:
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            break
    return bytes(out)

def wsec(sec_id: int, body: bytes) -> bytes:
    return bytes([sec_id]) + uleb(len(body)) + body

def wnm(s: str) -> bytes:
    b = s.encode("utf-8")
    return uleb(len(b)) + b

digest = hashlib.sha256(f"zabi_v1:{stem}:wasm32-wasi".encode("utf-8")).digest()
manifest = (
    b"ZABI\x00\x01\x00\x00"
    + struct.pack("<HHHHHH", 1, 0, 4, 4, 1, 9)
    + struct.pack("<IQIIQ", 80, 80, 0, 0, 96)
    + digest
    + b"ZABI" + bytes(12)
)
assert len(manifest) == 96

# Matches zed/selfhost/zedc_full/target_emit_dylib.zed emit_wasm layout:
# exports: memory, __zed_zabi_v1_init(i32)->i32, __zed_zabi_v1_manifest()->i32
type_body = bytes([2, 0x60, 1, 0x7F, 1, 0x7F, 0x60, 0, 1, 0x7F])
func_body = bytes([2, 0, 1])
mem_body = bytes([1, 0, 1])
exp_body = (
    uleb(3)
    + wnm("memory") + bytes([2, 0])
    + wnm("__zed_zabi_v1_init") + bytes([0, 0])
    + wnm("__zed_zabi_v1_manifest") + bytes([0, 1])
)
fn0 = bytes([0, 0x20, 0, 0x45, 0x04, 0x7F, 0x41, 0x7F, 0x05, 0x41, 0, 0x0B, 0x0B])
fn1 = bytes([0, 0x41, 0x80, 0x08, 0x0B])
code_body = uleb(2) + uleb(len(fn0)) + fn0 + uleb(len(fn1)) + fn1
data_body = bytes([1, 0, 0x41, 0x80, 0x08, 0x0B]) + uleb(len(manifest)) + manifest
custom_body = wnm("zed_abi") + manifest

wasm = (
    b"\x00asm\x01\x00\x00\x00"
    + wsec(1, type_body)
    + wsec(3, func_body)
    + wsec(5, mem_body)
    + wsec(7, exp_body)
    + wsec(10, code_body)
    + wsec(11, data_body)
    + wsec(0, custom_body)
)
with open(out_path, "wb") as f:
    f.write(wasm)
PY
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
    if [ "$pure_zed_plugins" -eq 1 ]; then
      if [ "$target_id" != "x86_64-linux" ]; then
        die "--pure-zed-plugins currently supports x86_64-linux and wasm32-wasi (got: ${target_id})"
      fi
      echo "==> Building 12 pure-Zed ZABI v1 backend/OS plugins (${target_id}, 0 C compiler invocations) via scripts/build_backend_dynlibs.sh --zero-c-shim..." >&2
    elif [ "$allow_c_plugins" -ne 1 ]; then
      die "--zero-c-shim refuses C-template backend plugin compilation via scripts/build_backend_dynlibs.sh (12 native ZABI v1 plugins still require a C compiler; omit plugins with --skip-plugins or opt in explicitly with --allow-c-plugins)"
    else
      echo "==> NOTE (--zero-c-shim --allow-c-plugins): compiling 12 ZABI v1 backend plugins from C template via scripts/build_backend_dynlibs.sh (C compiler still required for plugins)" >&2
    fi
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

stage_wasi_bundle() {
  local wasi_bundle_dir="$1"
  local zedc_wasm="$2"
  local cross_wasm="${3:-}"
  local tag_name="$4"
  local build_dir="$5"
  local seed_json="${6:-}"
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

  stage_backend_dynlibs_bundle "$wasi_bundle_dir" "wasm32-wasi" "" "$build_dir" "$tag_name" "" 1 0 1
  [ -f "$REPO_ROOT/LICENSE" ] && cp "$REPO_ROOT/LICENSE" "$wasi_bundle_dir/"
  [ -f "$REPO_ROOT/README.md" ] && cp "$REPO_ROOT/README.md" "$wasi_bundle_dir/"
  if [ -n "$seed_json" ] && [ -s "$seed_json" ]; then
    cp "$seed_json" "$wasi_bundle_dir/share/zed/bootstrap_seed.json"
    chmod 0644 "$wasi_bundle_dir/share/zed/bootstrap_seed.json"
  fi
  echo "==> Staged WASM release bundle: ${wasi_bundle_dir} (bin/{zedc.wasm,zedc-cross.wasm} + 12 lib/zed/backends/*.wasm)" >&2
}

package_release_archive() {
  local stage_dir="$1"
  local target_id="$2"
  local tag_name="$3"
  local out_dir="$4"
  local zero_c_shim="${5:-1}"
  local skip_plugins="${6:-0}"
  local stage_parent stage_base ext="" dylib_ext archive_path stem
  [ "$zero_c_shim" -eq 1 ] || forbid_legacy_c_shim_in_release "package-archive legacy mode"
  while [ "$stage_dir" != "/" ] && [ "${stage_dir%/}" != "$stage_dir" ]; do
    stage_dir="${stage_dir%/}"
  done
  [ -d "$stage_dir" ] || die "stage directory not found: ${stage_dir}"
  [ ! -e "$stage_dir/bin/lib" ] || die "forbidden bin/lib directory present in ${stage_dir}"
  mkdir -p "$out_dir"
  out_dir="$(cd "$out_dir" && pwd)"

  dylib_ext="$(dylib_ext_for_target "$target_id")"
  if is_wasi_target "$target_id"; then
    [ -s "$stage_dir/bin/zedc.wasm" ] || die "missing bin/zedc.wasm in ${stage_dir}"
    [ -s "$stage_dir/bin/zedc-cross.wasm" ] || die "missing bin/zedc-cross.wasm in ${stage_dir}"
    verify_canonical_backends_staged "$stage_dir/lib/zed/backends" ".wasm"
  else
    if is_windows_target "$target_id"; then ext=".exe"; fi
    [ -s "$stage_dir/bin/zedc${ext}" ] || die "missing bin/zedc${ext} in ${stage_dir}"
    [ -s "$stage_dir/bin/zedc-cross${ext}" ] || die "missing bin/zedc-cross${ext} in ${stage_dir}"
    [ -e "$stage_dir/bin/zedi${ext}" ] || die "missing bin/zedi${ext} in ${stage_dir}"
    [ -e "$stage_dir/bin/zedsh${ext}" ] || die "missing bin/zedsh${ext} in ${stage_dir}"
    [ -s "$stage_dir/lib/zed/rt/libzed_rt_pure.a" ] || die "missing lib/zed/rt/libzed_rt_pure.a in ${stage_dir} (--zero-c-shim)"
    [ -s "$stage_dir/lib/zed/rt/zed_start.o" ] || die "missing lib/zed/rt/zed_start.o in ${stage_dir} (--zero-c-shim)"
    if find "$stage_dir" -maxdepth 4 \( -name 'rt_shim.o' -o -name 'rt_shim.c' -o -name 'rt_shim_ecs_v091.h' -o -name 'mcp_tty_bridge.c' \) | grep -q .; then # forbidden legacy C-shim guard
      die "forbidden legacy C shim (rt_shim.o/rt_shim.c/mcp_tty_bridge.c) present in ${stage_dir} (--zero-c-shim)"
    fi
    if [ "$skip_plugins" -eq 0 ]; then
      verify_canonical_backends_staged "$stage_dir/lib/zed/backends" "$dylib_ext"
    fi
  fi

  stage_parent="$(dirname "$stage_dir")"
  stage_base="$(basename "$stage_dir")"
  if is_windows_target "$target_id"; then
    archive_path="${out_dir}/zedpl-${tag_name}-${target_id}.zip"
    rm -f "$archive_path"
    if command -v zip >/dev/null 2>&1; then
      (cd "$stage_parent" && zip -qr "$archive_path" "$stage_base")
    elif command -v pwsh >/dev/null 2>&1; then
      pwsh -NoProfile -Command "Compress-Archive -Path '${stage_dir}' -DestinationPath '${archive_path}' -Force"
    elif command -v python3 >/dev/null 2>&1; then
      python3 - "$stage_parent" "$stage_base" "$archive_path" <<'PY'
import os, sys, zipfile
parent, base, out_zip = sys.argv[1:4]
root = os.path.join(parent, base)
with zipfile.ZipFile(out_zip, "w", compression=zipfile.ZIP_DEFLATED) as zf:
    for dp, _, fns in os.walk(root):
        for fn in sorted(fns):
            full = os.path.join(dp, fn)
            zf.write(full, os.path.relpath(full, parent))
PY
    else
      die "no zip/pwsh/python3 available to create ${archive_path}"
    fi
  else
    archive_path="${out_dir}/zedpl-${tag_name}-${target_id}.tar.xz"
    rm -f "$archive_path"
    tar -C "$stage_parent" -cJf "$archive_path" "$stage_base"
  fi
  [ -s "$archive_path" ] || die "failed to create release archive: ${archive_path}"
  if is_windows_target "$target_id"; then
    if command -v unzip >/dev/null 2>&1; then
      local zip_list
      zip_list="$(unzip -Z1 "$archive_path" 2>/dev/null || true)"
      if [ -n "$zip_list" ]; then
        if printf '%s\n' "$zip_list" | grep -Eq '(^|/)bin/lib(/|$)'; then
          die "archive contains forbidden bin/lib path: ${archive_path}"
        fi
        printf '%s\n' "$zip_list" | grep -Fxq "${stage_base}/bin/zedc.exe" || die "archive missing bin/zedc.exe: ${archive_path}"
        printf '%s\n' "$zip_list" | grep -Fxq "${stage_base}/bin/zedc-cross.exe" || die "archive missing bin/zedc-cross.exe: ${archive_path}"
        printf '%s\n' "$zip_list" | grep -Fxq "${stage_base}/bin/zedi.exe" || die "archive missing bin/zedi.exe: ${archive_path}"
        printf '%s\n' "$zip_list" | grep -Fxq "${stage_base}/bin/zedsh.exe" || die "archive missing bin/zedsh.exe: ${archive_path}"
        printf '%s\n' "$zip_list" | grep -Fxq "${stage_base}/lib/zed/rt/libzed_rt_pure.a" || die "archive missing lib/zed/rt/libzed_rt_pure.a: ${archive_path}"
        printf '%s\n' "$zip_list" | grep -Fxq "${stage_base}/lib/zed/rt/zed_start.o" || die "archive missing lib/zed/rt/zed_start.o: ${archive_path}"
        if printf '%s\n' "$zip_list" | grep -Eq '(^|/)(rt_shim\.(o|c)|rt_shim_ecs_v091\.h|mcp_tty_bridge\.c)$'; then
          die "archive contains forbidden legacy C shim in --zero-c-shim mode: ${archive_path}"
        fi
        if [ "$skip_plugins" -eq 0 ]; then
          for stem in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}" "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
            printf '%s\n' "$zip_list" | grep -Fxq "${stage_base}/lib/zed/backends/${stem}.dll" \
              || die "archive missing canonical backend/OS dylib ${stem}.dll: ${archive_path}"
          done
        fi
      fi
    fi
  else
    local tar_list
    tar_list="$(tar -tJf "$archive_path")"
    if printf '%s\n' "$tar_list" | grep -Eq '(^|/)bin/lib(/|$)'; then
      die "archive contains forbidden bin/lib path: ${archive_path}"
    fi
    if is_wasi_target "$target_id"; then
      printf '%s\n' "$tar_list" | grep -Fxq "${stage_base}/bin/zedc.wasm" || die "archive missing bin/zedc.wasm: ${archive_path}"
      printf '%s\n' "$tar_list" | grep -Fxq "${stage_base}/bin/zedc-cross.wasm" || die "archive missing bin/zedc-cross.wasm: ${archive_path}"
      for stem in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}" "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
        printf '%s\n' "$tar_list" | grep -Fxq "${stage_base}/lib/zed/backends/${stem}.wasm" \
          || die "archive missing canonical backend/OS wasm ${stem}.wasm: ${archive_path}"
      done
    else
      printf '%s\n' "$tar_list" | grep -Fxq "${stage_base}/bin/zedc" || die "archive missing bin/zedc: ${archive_path}"
      printf '%s\n' "$tar_list" | grep -Fxq "${stage_base}/bin/zedc-cross" || die "archive missing bin/zedc-cross: ${archive_path}"
      printf '%s\n' "$tar_list" | grep -Fxq "${stage_base}/bin/zedi" || die "archive missing bin/zedi: ${archive_path}"
      printf '%s\n' "$tar_list" | grep -Fxq "${stage_base}/bin/zedsh" || die "archive missing bin/zedsh: ${archive_path}"
      printf '%s\n' "$tar_list" | grep -Fxq "${stage_base}/lib/zed/rt/libzed_rt_pure.a" || die "archive missing lib/zed/rt/libzed_rt_pure.a: ${archive_path}"
      printf '%s\n' "$tar_list" | grep -Fxq "${stage_base}/lib/zed/rt/zed_start.o" || die "archive missing lib/zed/rt/zed_start.o: ${archive_path}"
      if printf '%s\n' "$tar_list" | grep -Eq '(^|/)(rt_shim\.(o|c)|rt_shim_ecs_v091\.h|mcp_tty_bridge\.c)$'; then
        die "archive contains forbidden legacy C shim in --zero-c-shim mode: ${archive_path}"
      fi
      if [ "$skip_plugins" -eq 0 ]; then
        for stem in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}" "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
          printf '%s\n' "$tar_list" | grep -Fxq "${stage_base}/lib/zed/backends/${stem}${dylib_ext}" \
            || die "archive missing canonical backend/OS dylib ${stem}${dylib_ext}: ${archive_path}"
        done
      fi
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
  local bootstrap_tag="" out_path="" bootstrap_sha256="" allow_latest=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --bootstrap-tag) bootstrap_tag="$2"; shift 2 ;;
      --bootstrap-sha256) bootstrap_sha256="$2"; shift 2 ;;
      --allow-latest) allow_latest=1; shift 1 ;;
      --out) out_path="$2"; shift 2 ;;
      *) die "unknown bootstrap argument: $1" ;;
    esac
  done
  download_bootstrap_binary "$bootstrap_tag" "$out_path" "$allow_latest" "$bootstrap_sha256"
}

cmd_build_native() {
  local target_id="" tag_name="" bootstrap_bin="" bootstrap_tag="" bootstrap_sha256="" cc_override=""
  local out_dir="$REPO_ROOT/dist/out" stage_dir="" run_fixpoint=0 allow_latest=0 package_archive=0
  local zero_c_shim=1 ld_override="" pure_rt_archive="${ZED_RT_PURE_ARCHIVE:-}" pure_start_obj="${ZED_START_OBJ:-}"
  local skip_plugins=0 allow_c_plugins=0 pure_zed_plugins=0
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
      --out-dir) out_dir="$2"; shift 2 ;;
      --stage-dir) stage_dir="$2"; shift 2 ;;
      --fixpoint) run_fixpoint=1; shift 1 ;;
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
  seed_version="$("$bootstrap_bin" --version 2>/dev/null | head -n 1 | tr -d '\r\n' || true)"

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
  staged_src="$(stage_versioned_source_tree "$tag_name" "$build_dir" "$expected_commit")"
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

  local final_zedi_bin=""
  if [ -f "$staged_zedi_main" ]; then
    echo "==> Compiling ${zedi_entry_label} -> zedi${ext} for ${target_id}..."
    emit_boot_obj "$aux_compiler" "$target_id" "$build_dir/zedi.o" "$aux_hermetic" "$aux_emit_mode" "$staged_zedi_main"
    link_stage_binary_zero_c_shim "$ld_bin" "$target_id" "$staged_pure_start" "$staged_pure_ar" "$build_dir/zedi.o" "$build_dir/s2_zedi${ext}"
    final_zedi_bin="$build_dir/s2_zedi${ext}"
  else
    die "missing ${zedi_entry_label} entry file (${staged_zedi_main}); refusing to alias zedc${ext} as zedi${ext}"
  fi

  local final_zedsh_bin=""
  if [ -f "$staged_zedsh_main" ]; then
    echo "==> Compiling ${zedsh_entry_label} -> zedsh${ext} for ${target_id}..."
    emit_boot_obj "$aux_compiler" "$target_id" "$build_dir/zedsh.o" "$aux_hermetic" "$aux_emit_mode" "$staged_zedsh_main"
    link_stage_binary_zero_c_shim "$ld_bin" "$target_id" "$staged_pure_start" "$staged_pure_ar" "$build_dir/zedsh.o" "$build_dir/s2_zedsh${ext}"
    final_zedsh_bin="$build_dir/s2_zedsh${ext}"
  else
    die "missing ${zedsh_entry_label} entry file (${staged_zedsh_main}); refusing to alias zedc${ext} as zedsh${ext}"
  fi

  if [ "$target_id" = "$(detect_host_target_id)" ] \
    && [ -f "$staged_src/zed/selfhost/stage1_driver/main.zed" ] \
    && [ -f "$staged_src/zed/selfhost/stage1_driver/cli_targets.zed" ]; then
    if [ "$run_fixpoint" -eq 1 ] \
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
  if [ "$skip_plugins" -eq 1 ]; then
    echo "==> Omitting 12 C-template backend plugins under --zero-c-shim --skip-plugins (0 C compiler invocations)" >&2
  elif [ "$pure_zed_plugins" -eq 1 ]; then
    stage_backend_dynlibs_bundle "$stage_dir" "$target_id" "" "$build_dir" "$tag_name" "$final_bin" 1 0 1 "$ld_bin"
  else
    cc_bin="$(pick_c_compiler "" "$target_id")"
    stage_backend_dynlibs_bundle "$stage_dir" "$target_id" "$cc_bin" "$build_dir" "$tag_name" "$final_bin" 1 "$allow_c_plugins" 0 "$ld_bin"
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
    package_release_archive "$stage_dir" "$target_id" "$tag_name" "$out_dir" 1 "$skip_plugins" >/dev/null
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
      done < <(find "$dir" -maxdepth 1 -type f -name '*.zed' | LC_ALL=C sort)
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
      done < <(find "$dir" -maxdepth 1 -type f -name '*.zed' | LC_ALL=C sort)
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
      sub_dirs="$(find "$d" -mindepth 1 -maxdepth 1 -type d | wc -l | tr -d '[:space:]')"
      if [ "$direct_zed" -eq 0 ] && [ "$sub_dirs" -gt 0 ]; then
        continue
      fi
      [ "$direct_zed" -gt 0 ] || die "Q1/Q2 fail-closed: leaf test directory contains 0 .zed files: $d"
      tests_leaf_dirs=$((tests_leaf_dirs + 1))
    done < <(find zed/tests -type d | LC_ALL=C sort)
    [ "$tests_leaf_dirs" -gt 0 ] || die "Q1/Q2 fail-closed: discovered 0 leaf test directories under zed/tests/"

    for root in zed/selfhost zed/backend zed/lib; do
      [ -d "$root" ] || die "Q1: missing test root $root"
      local dir_cnt=0
      while IFS= read -r d; do
        [ -n "$d" ] || continue
        n="$(find "$d" -maxdepth 1 -type f -name '*.zed' | wc -l | tr -d '[:space:]')"
        [ "$n" -gt 0 ] || die "Q1/Q2 fail-closed: discovered empty tests/ directory (0 .zed files): $d"
        dir_cnt=$((dir_cnt + 1))
      done < <(find "$root" -type d -name tests | LC_ALL=C sort)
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
  local suite_target="" suite_cc="" suite_ld="" suite_timeout="${ZED_TEST_TIMEOUT:-120}" suite_jobs="" run_rtg=1 full_suites=0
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
  if [ "$zero_c_shim_explicit" -eq 1 ] && [ "$full_suites" -eq 0 ] && [ "$run_rtg" -eq 0 ]; then
    die "--zero-c-shim has no effect with --skip-rtg (no delegated link/run step)"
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
    [ -d "$dir" ] || die "expected curated smoke suite directory is missing: $dir"
    local count=0
    local suite
    while IFS= read -r suite; do
      [ -n "$suite" ] || continue
      run_tool_timeout "$bin" check --deny-warnings --dot-assign "$suite"
      run_nonzero_test_file "$suite"
      count=$((count + 1))
    done < <(find "$dir" -maxdepth 1 -type f -name "$pattern" | LC_ALL=C sort)
    [ "$count" -gt 0 ] || die "Q2 fail-closed: curated smoke suite directory ran 0 files: ${dir} (${pattern})"
    echo "  [smoke-suite] ${dir} (${pattern}): ${count} files checked+tested"
    total_suite_files=$((total_suite_files + count))
  }

  cd "$REPO_ROOT"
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
      run_suite_dir_check_and_test "$suite_dir" "*.zed"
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
  while [ $# -gt 0 ]; do
    case "$1" in
      --tag) tag_name="$2"; shift 2 ;;
      --bootstrap-bin) bootstrap_bin="$2"; shift 2 ;;
      --bootstrap-tag) bootstrap_tag="$2"; shift 2 ;;
      --bootstrap-sha256) bootstrap_sha256="$2"; shift 2 ;;
      --allow-latest) allow_latest=1; shift 1 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      --stage-dir) wasi_bundle_stage="$2"; shift 2 ;;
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

  local host_tgt host_stage host_out host_zedc
  host_tgt="$(detect_host_target_id)"
  host_stage="$stage_dir/host_stage"
  host_out="$stage_dir/host_out"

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
  local host_zedc_cross="$host_stage/bin/zedc-cross"
  [ -x "$host_zedc_cross" ] || host_zedc_cross="$host_zedc"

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
  local wasi_test_f wasi_test_out wasi_test_cnt=0
  for wasi_test_f in \
    zed/tests/cross_os_isa/syscalls_and_intrinsics_test.zed \
    zed/lib/arch/arch_test.zed; do
    ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" check --deny-warnings --dot-assign "$wasi_test_f"
    wasi_test_out="$(ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" test --no-cache --dot-assign "$wasi_test_f" 2>&1)"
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
  local wasi_smoke
  wasi_smoke="$(wasmtime run "$wasi_smoke_wasm" | tr -d '\r\n')"
  echo "wasi_smoke=$wasi_smoke"
  test "$wasi_smoke" = "42"

  # Run pure-Zed WASI test suite via freshly built host zedc + wasmtime validation.
  cmd_test_suite --bin-dir "$host_stage/bin" --tag "$tag_name"
  if [ -f "$host_stage/share/zed/bootstrap_seed.json" ]; then
    local wasi_sha256 host_seed_sha256 host_seed_ver
    wasi_sha256="$(sha256_file "$out_wasm" | tr '[:upper:]' '[:lower:]')"
    host_seed_sha256="$(sha256_file "$host_zedc" | tr '[:upper:]' '[:lower:]')"
    host_seed_ver="$("$host_zedc" --version 2>/dev/null | head -n 1 | tr -d '\r\n' || true)"
    record_bootstrap_seed_provenance \
      "${out_wasm}.seed.json" \
      "$host_tgt" "wasm32-wasip1" "$tag_name" \
      "staged-host-zedc" "$tag_name" "$host_zedc" "$host_seed_sha256" 1 \
      "build-wasi" "$host_seed_ver" 0 "" \
      "$(basename "$out_wasm")" "$wasi_sha256"
  fi

  stage_wasi_bundle "$wasi_bundle_stage" "$out_wasm" "$cross_wasm" "$tag_name" "$stage_dir" "${out_wasm}.seed.json"
  local out_cross_wasm="$out_dir/zedc-cross-wasm32-wasi.wasm"
  cp "$wasi_bundle_stage/bin/zedc-cross.wasm" "$out_cross_wasm"
  chmod 0644 "$out_cross_wasm"
  wasm-validate "$out_cross_wasm"
  if [ "$no_archive" -eq 0 ] && command -v tar >/dev/null 2>&1; then
    package_release_archive "$wasi_bundle_stage" "wasm32-wasi" "$tag_name" "$out_dir" >/dev/null
  fi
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
  local package_archive=0 seed_json=""
  while [ $# -gt 0 ]; do
    case "$1" in
      --tag) tag_name="$2"; shift 2 ;;
      --zedc-wasm) zedc_wasm="$2"; shift 2 ;;
      --cross-wasm) cross_wasm="$2"; shift 2 ;;
      --stage-dir) stage_dir="$2"; shift 2 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      --seed-json) seed_json="$2"; shift 2 ;;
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
  stage_wasi_bundle "$stage_dir" "$zedc_wasm" "$cross_wasm" "$tag_name" "$tmp_build" "$seed_json"
  cleanup_wasi_stage "$_CLEANUP_SRC_STAGE"
  _CLEANUP_SRC_STAGE=""
  if [ "$package_archive" -eq 1 ]; then
    package_release_archive "$stage_dir" "wasm32-wasi" "$tag_name" "$out_dir"
  fi
}

cmd_stage_pure_rt() {
  local stage_dir="" compiler_bin="" v21_compiler="" target_id=""
  local pure_rt_archive="" pure_start_obj="" dry_run=0 tier0_only=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --stage-dir|--out-dir) stage_dir="$2"; shift 2 ;;
      --compiler) compiler_bin="$2"; shift 2 ;;
      --v21-compiler) v21_compiler="$2"; shift 2 ;;
      --target) target_id="$2"; shift 2 ;;
      --pure-rt-archive) pure_rt_archive="$2"; shift 2 ;;
      --pure-start-obj) pure_start_obj="$2"; shift 2 ;;
      --dry-run) dry_run=1; shift 1 ;;
      --tier0-only) tier0_only=1; shift 1 ;;
      *) die "unknown stage-pure-rt argument: $1" ;;
    esac
  done
  [ -n "$stage_dir" ] || die "--stage-dir is required for stage-pure-rt"
  [ -n "$target_id" ] || target_id="$(detect_host_target_id)"
  validate_supported_target "$target_id"
  is_supported_zero_c_shim_target "$target_id" \
    || die "stage-pure-rt pure-Zed runtime units support native ELF/Mach-O/PE targets only (got: ${target_id})"
  stage_pure_rt_bundle "$stage_dir" "$compiler_bin" "$v21_compiler" "$pure_rt_archive" "$pure_start_obj" "$dry_run" "$target_id" "$tier0_only"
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
  local target_id="" tag_name="" stage_dir="" out_dir="$REPO_ROOT/dist/out" zero_c_shim=1 skip_plugins=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --target) target_id="$2"; shift 2 ;;
      --tag) tag_name="$2"; shift 2 ;;
      --stage-dir) stage_dir="$2"; shift 2 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      --zero-c-shim) zero_c_shim=1; shift 1 ;;
      --legacy-c-shim|--rt-shim) forbid_legacy_c_shim_in_release "$1" ;;
      --skip-plugins) skip_plugins=1; shift 1 ;;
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
  package_release_archive "$stage_dir" "$target_id" "$tag_name" "$out_dir" "$zero_c_shim" "$skip_plugins"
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
    [ -n "$cli_targets_file" ] && sync_build_commit "$commit_val" "$cli_targets_file"
    [ -n "$cli_parse_flags_file" ] && sync_zedc_full_build_commit "$commit_val" "$cli_parse_flags_file"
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
  seed_version="$("$bootstrap_bin" --version 2>/dev/null | head -n 1 | tr -d '\r\n' || true)"

  local pure_rt_stage="$build_dir/pure_rt_stage"
  _CLEANUP_SRC_STAGE="$build_dir"
  stage_pure_rt_bundle "$pure_rt_stage" "$bootstrap_bin" "" "$pure_rt_archive" "$pure_start_obj" 0 "$target_id"
  local staged_pure_ar="$pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
  local staged_pure_start="$pure_rt_stage/lib/zed/rt/zed_start.o"

  local staged_src staged_s1_main
  staged_src="$(stage_versioned_source_tree "$tag_name" "$build_dir" "$expected_commit")"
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
  flake_ver="$(sed -n 's/^[[:space:]]*version[[:space:]]*=[[:space:]]*"\([^"]*\)".*/\1/p' "$flake_file" | head -n 1)"
  zed_ver="$(sed -n 's/^ZED_TOOL_VERSION:[[:space:]]*Utf8String[[:space:]]*=[[:space:]]*"\([^"]*\)";.*/\1/p' "$version_file" | head -n 1)"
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

SUBCMD="${1:-}"
[ -n "$SUBCMD" ] || die "expected subcommand: resolve-tag | resolve-commit | check-version-sync | sync-version | sync-commit | bootstrap | stage-pure-rt | build-native | build-stage1 | stage-backends | stage-wasi-bundle | package-archive | test-manifest | test-suite | build-wasi"
shift
case "$SUBCMD" in
  resolve-tag) cmd_resolve_tag "$@" ;;
  resolve-commit) cmd_resolve_commit "$@" ;;
  check-version-sync) cmd_check_version_sync "$@" ;;
  sync-version) cmd_sync_version "$@" ;;
  sync-commit) cmd_sync_commit "$@" ;;
  bootstrap) cmd_bootstrap "$@" ;;
  stage-pure-rt) cmd_stage_pure_rt "$@" ;;
  build-native) cmd_build_native "$@" ;;
  build-stage1) cmd_build_stage1 "$@" ;;
  stage-backends) cmd_stage_backends "$@" ;;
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
