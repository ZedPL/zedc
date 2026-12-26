#!/usr/bin/env bash
# Zero-Rust pure-Zed release build, hermetic Stage 2 -> Stage 3 -> Stage 4 fixpoint
# verification, single-binary multicall staging (`zedc` + `zedi`/`zedsh` links plus
# self-contained `lib/zed/rt_shim.o` & `share/zed/rt_shim.c` runtime shim bundle),
# full pure-Zed test runner (native + riscv64 QEMU), and WASI builder.
#
# Usage:
#   scripts/build_pure_zed_release.sh resolve-tag
#   scripts/build_pure_zed_release.sh resolve-commit
#   scripts/build_pure_zed_release.sh check-version-sync [--flake <path>] [--version-file <path>]
#   scripts/build_pure_zed_release.sh sync-version --tag <tag> [--version-file <path>]
#   scripts/build_pure_zed_release.sh sync-commit --commit <commit> [--cli-targets-file <path>] [--cli-parse-flags-file <path>]
#   scripts/build_pure_zed_release.sh bootstrap [--bootstrap-tag <tag>] [--bootstrap-sha256 <hex>] [--allow-latest] [--out <path>]
#   scripts/build_pure_zed_release.sh build-native --target <id> --tag <tag> [options]
#   scripts/build_pure_zed_release.sh build-stage1 --target <id> --tag <tag> [options]
#   scripts/build_pure_zed_release.sh test-manifest [--out <path>] [--json]
#   scripts/build_pure_zed_release.sh test-suite --bin-dir <dir> [--target <id>] [--runner <cmd>] [--ext <.exe>] [--tag <tag>] [--cc <bin>] [--timeout <secs>] [--jobs <N>] [--skip-rtg] [--full-suites] [--manifest-out <path>]
#   scripts/build_pure_zed_release.sh build-wasi --tag <tag> [--bootstrap-bin <path>] [--bootstrap-tag <tag>] [--bootstrap-sha256 <hex>] [--allow-latest] [--out-dir <dir>]
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BOOT_MAIN="$REPO_ROOT/zed/selfhost/zedc_full/boot_main.zed"
STAGE1_MAIN="$REPO_ROOT/zed/selfhost/stage1_driver/main.zed"
CLI_TARGETS_ZED="$REPO_ROOT/zed/selfhost/stage1_driver/cli_targets.zed"
CLI_PARSE_FLAGS_ZED="$REPO_ROOT/zed/selfhost/zedc_full/cli_parse_flags.zed"
RT_SHIM="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"
MCP_TTY_BRIDGE="$REPO_ROOT/zed/selfhost/zedc_full/mcp_tty_bridge.c"
VERSION_INFO_ZED="$REPO_ROOT/zed/selfhost/zedc/version_info.zed"
DEFAULT_BOOTSTRAP_TAG="v0.9.0"

_CLEANUP_WASI_STAGE=""
_CLEANUP_SRC_STAGE=""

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

artifact_name_for_target() {
  local tgt="$1"
  case "$tgt" in
    x86_64-windows|aarch64-windows) echo "zedc-${tgt}.exe" ;;
    wasm32-wasi) echo "zedc-wasm32-wasi.wasm" ;;
    *) echo "zedc-${tgt}" ;;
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

detect_emit_obj_mode() {
  local compiler_bin="$1"
  local probe_dir probe_src probe_obj mode=""

  [ -f "$compiler_bin" ] || die "bootstrap compiler not found: $compiler_bin"
  probe_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_emit_probe.XXXXXX")"
  probe_src="$probe_dir/probe.zed"
  probe_obj="$probe_dir/probe.o"
  printf 'main() -> int = 0;\n' > "$probe_src"

  if "$compiler_bin" emit-obj "$probe_src" "$probe_obj" >/dev/null 2>&1 && [ -s "$probe_obj" ]; then
    mode="emit-obj"
  else
    rm -f "$probe_obj"
    if "$compiler_bin" build --emit-obj "$probe_src" -o "$probe_obj" >/dev/null 2>&1 && [ -s "$probe_obj" ]; then
      mode="build-emit-obj"
    fi
  fi

  rm -rf -- "$probe_dir"
  if [ -z "$mode" ]; then
    die "bootstrap compiler ($compiler_bin) supports neither 'emit-obj' nor 'build --emit-obj'; aborting before multi-stage build"
  fi
  echo "==> Verified bootstrap compiler object emission mode: ${mode}" >&2
  echo "$mode"
}

write_cli_entry_c() {
  local entry_c="$1"
  cat > "$entry_c" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
EOF
}

compile_rt_shim_zero_libm() {
  local cc_bin="$1"
  local out_obj="$2"
  echo "==> Compiling rt_shim.c (zero -lm, strict -Wall -Wextra -Werror) with $cc_bin..."
  "$cc_bin" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$RT_SHIM" -o "$out_obj"
}

compile_mcp_tty_bridge() {
  local cc_bin="$1"
  local out_obj="$2"
  [ -f "$MCP_TTY_BRIDGE" ] || die "missing TTY bridge C source: $MCP_TTY_BRIDGE"
  echo "==> Compiling mcp_tty_bridge.c (strict -Wall -Wextra -Werror) with $cc_bin..."
  "$cc_bin" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$MCP_TTY_BRIDGE" -o "$out_obj"
}

link_stage_binary() {
  local cc_bin="$1"
  local target_id="$2"
  local entry_c="$3"
  local rt_obj="$4"
  local tty_obj="$5"
  local zed_obj="$6"
  local out_exe="$7"

  # Strictly zero `-lm`: rt_shim.c and mcp_tty_bridge.c have zero <math.h> dependencies.
  if is_macos_target "$target_id"; then
    "$cc_bin" -O2 -g0 -fno-strict-aliasing "$entry_c" "$rt_obj" "$tty_obj" "$zed_obj" -o "$out_exe"
    strip -x "$out_exe"
  elif is_windows_target "$target_id"; then
    "$cc_bin" -O2 -g0 -fno-strict-aliasing -s "$entry_c" "$rt_obj" "$tty_obj" "$zed_obj" -o "$out_exe"
  else
    "$cc_bin" -O2 -g0 -no-pie -fno-strict-aliasing -Wl,--build-id=none -s \
      "$entry_c" "$rt_obj" "$tty_obj" "$zed_obj" -o "$out_exe"
  fi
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
      if [ "$target_id" = "x86_64-linux" ] && [ "$host_tgt" = "x86_64-linux" ]; then
        emit_args=(emit-obj "$boot_main_path" "$out_obj")
      else
        emit_args=(emit-obj --target "$target_id" "$boot_main_path" "$out_obj")
      fi
      ;;
    build-emit-obj)
      if [ "$target_id" = "x86_64-linux" ] && [ "$host_tgt" = "x86_64-linux" ]; then
        emit_args=(build --emit-obj "$boot_main_path" -o "$out_obj")
      else
        emit_args=(build --emit-obj --target "$target_id" "$boot_main_path" -o "$out_obj")
      fi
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
  local tool zedc_bin ver_json mcp_init
  for tool in zedc zedi zedsh; do
    verify_cli_version_output "${bin_dir}/${tool}${ext}" "$expected_ver" "$runner_cmd"
  done
  zedc_bin="${bin_dir}/zedc${ext}"
  if [ -n "$runner_cmd" ]; then
    # shellcheck disable=SC2086
    ver_json="$(ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "$zedc_bin" version --json | tr -d '\r\n')"
    # shellcheck disable=SC2086
    mcp_init="$(printf '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}\n' | ZED_S1_VERIFY_LIVE_ZERO=1 $runner_cmd "$zedc_bin" mcp --once | tr -d '\r\n')"
  else
    ver_json="$(ZED_S1_VERIFY_LIVE_ZERO=1 "$zedc_bin" version --json | tr -d '\r\n')"
    mcp_init="$(printf '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}\n' | ZED_S1_VERIFY_LIVE_ZERO=1 "$zedc_bin" mcp --once | tr -d '\r\n')"
  fi
  if ! printf '%s\n' "$ver_json" | grep -Fq "\"version\":\"${expected_ver}\""; then
    die "zedc version --json printed '${ver_json}', which does not match expected tag version '${expected_ver}'"
  fi
  if ! printf '%s\n' "$mcp_init" | grep -Fq "\"serverInfo\":{\"name\":\"zedc-mcp\",\"version\":\"${expected_ver}\"}"; then
    die "zedc mcp initialize printed '${mcp_init}', which does not match expected tag version '${expected_ver}'"
  fi
  echo "  [version] zedc version --json & mcp initialize: ${expected_ver}"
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
  local stage_zedc="$stage_selfhost/zedc"
  local stage_zedc_full="$stage_selfhost/zedc_full"
  local stage_s1="$stage_selfhost/stage1_driver"
  local entry base

  rm -rf "$stage_root"
  mkdir -p "$stage_zedc" "$stage_zedc_full" "$stage_s1"

  shopt -s nullglob
  for entry in "$REPO_ROOT/zed"/*; do
    base="$(basename "$entry")"
    [ "$base" = "selfhost" ] && continue
    link_or_copy_entry "$entry" "$stage_zed/$base"
  done
  for entry in "$REPO_ROOT/zed/selfhost"/*; do
    base="$(basename "$entry")"
    case "$base" in
      zedc|zedc_full|stage1_driver) continue ;;
    esac
    link_or_copy_entry "$entry" "$stage_selfhost/$base"
  done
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

install_multicall_links() {
  local bin_dir="$1"
  local target_id="$2"
  if is_windows_target "$target_id"; then
    for alias_bin in zedi zedsh; do
      rm -f "$bin_dir/${alias_bin}.exe"
      if ! ln "$bin_dir/zedc.exe" "$bin_dir/${alias_bin}.exe" 2>/dev/null; then
        cp "$bin_dir/zedc.exe" "$bin_dir/${alias_bin}.exe"
      fi
    done
  else
    chmod +x "$bin_dir/zedc"
    ln -sf zedc "$bin_dir/zedi"
    ln -sf zedc "$bin_dir/zedsh"
  fi
}

stage_runtime_shim_bundle() {
  local stage_dir="$1"
  local rt_obj="$2"
  local target_id="$3"
  [ -s "$rt_obj" ] || die "missing precompiled target runtime shim object: ${rt_obj}"
  [ -s "$RT_SHIM" ] || die "missing runtime shim C fallback source: ${RT_SHIM}"
  mkdir -p "$stage_dir/lib/zed" "$stage_dir/share/zed"
  cp "$rt_obj" "$stage_dir/lib/zed/rt_shim.o"
  cp "$RT_SHIM" "$stage_dir/share/zed/rt_shim.c"
  if ! is_windows_target "$target_id"; then
    chmod 0644 "$stage_dir/lib/zed/rt_shim.o" "$stage_dir/share/zed/rt_shim.c"
  fi
  [ -s "$stage_dir/lib/zed/rt_shim.o" ] || die "failed to stage lib/zed/rt_shim.o in ${stage_dir}"
  [ -s "$stage_dir/share/zed/rt_shim.c" ] || die "failed to stage share/zed/rt_shim.c in ${stage_dir}"
  echo "==> Staged self-contained runtime shim bundle (${target_id}): lib/zed/rt_shim.o + share/zed/rt_shim.c" >&2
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
  local out_dir="$REPO_ROOT/dist/out" stage_dir="" run_fixpoint=0 allow_latest=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --target) target_id="$2"; shift 2 ;;
      --tag) tag_name="$2"; shift 2 ;;
      --bootstrap-bin) bootstrap_bin="$2"; shift 2 ;;
      --bootstrap-tag) bootstrap_tag="$2"; shift 2 ;;
      --bootstrap-sha256) bootstrap_sha256="$2"; shift 2 ;;
      --allow-latest) allow_latest=1; shift 1 ;;
      --cc) cc_override="$2"; shift 2 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      --stage-dir) stage_dir="$2"; shift 2 ;;
      --fixpoint) run_fixpoint=1; shift 1 ;;
      *) die "unknown build-native argument: $1" ;;
    esac
  done

  [ -n "$target_id" ] || die "--target is required"
  [ -n "$tag_name" ] || die "--tag is required"
  local expected_ver
  expected_ver="$(validate_release_tag "$tag_name")"

  local ext=""
  if is_windows_target "$target_id"; then ext=".exe"; fi
  if [ -z "$stage_dir" ]; then
    stage_dir="$REPO_ROOT/dist/stage/zedpl-${tag_name}-${target_id}"
  fi

  local artifact_name cc_bin build_dir boot_emit_mode host_tgt
  local seed_source="" seed_tag="" seed_sha256="" seed_verified=0 seed_version=""
  local fixpoint_obj_sha=""
  host_tgt="$(detect_host_target_id)"
  artifact_name="$(artifact_name_for_target "$target_id")"
  cc_bin="$(pick_c_compiler "$cc_override" "$target_id")"
  build_dir="$REPO_ROOT/dist/pure_zed_build/${target_id}"
  rm -rf "$build_dir"
  mkdir -p "$build_dir" "$stage_dir/bin" "$out_dir"

  if [ -z "$bootstrap_bin" ]; then
    bootstrap_bin="$(download_bootstrap_binary "$bootstrap_tag" "" "$allow_latest" "$bootstrap_sha256")"
    seed_sha256="$(sha256_file "$bootstrap_bin" | tr '[:upper:]' '[:lower:]')"
    if [ -n "${ZED_BOOTSTRAP_BIN:-}" ]; then
      seed_source="env-bin"
      seed_tag="${bootstrap_tag:-local}"
      if [ -n "${bootstrap_sha256:-${ZED_BOOTSTRAP_SHA256:-}}" ] || [ -n "$bootstrap_tag" ]; then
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

  boot_emit_mode="$(detect_emit_obj_mode "$bootstrap_bin")"
  seed_version="$("$bootstrap_bin" --version 2>/dev/null | head -n 1 | tr -d '\r\n' || true)"

  local entry_c="$build_dir/s1_cli_entry.c"
  local rt_obj="$build_dir/rt_shim.o"
  local tty_obj="$build_dir/mcp_tty_bridge.o"
  write_cli_entry_c "$entry_c"
  compile_rt_shim_zero_libm "$cc_bin" "$rt_obj"
  compile_mcp_tty_bridge "$cc_bin" "$tty_obj"

  # R5/P16/B16: Register cleanup path BEFORE staging starts, then build a symlink-overlay
  # source tree inside build_dir and inject the validated release version + build commit
  # ONLY into the staged copies of version_info.zed and cli_targets.zed so tracked
  # repository files are never mutated.
  local staged_src staged_boot_main expected_commit
  expected_commit="$(resolve_build_commit)"
  _CLEANUP_SRC_STAGE="$build_dir/src_stage"
  staged_src="$(stage_versioned_source_tree "$tag_name" "$build_dir" "$expected_commit")"
  staged_boot_main="$staged_src/zed/selfhost/zedc_full/boot_main.zed"

  echo "==> Stage 2: compiling boot_main.zed for ${target_id} via bootstrap zedc (${boot_emit_mode})..."
  emit_boot_obj "$bootstrap_bin" "$target_id" "$build_dir/s2.o" 0 "$boot_emit_mode" "$staged_boot_main"
  link_stage_binary "$cc_bin" "$target_id" "$entry_c" "$rt_obj" "$tty_obj" "$build_dir/s2.o" "$build_dir/s2_zedc${ext}"
  local final_bin="$build_dir/s2_zedc${ext}"

  if [ "$run_fixpoint" -eq 1 ]; then
    echo "==> Stage 3 (hermetic): s2_zedc -> s3.o -> s3_zedc (ZED_S1_VERIFY_LIVE_ZERO=1)..."
    emit_boot_obj "$build_dir/s2_zedc${ext}" "$target_id" "$build_dir/s3.o" 1 "emit-obj" "$staged_boot_main"
    link_stage_binary "$cc_bin" "$target_id" "$entry_c" "$rt_obj" "$tty_obj" "$build_dir/s3.o" "$build_dir/s3_zedc${ext}"

    echo "==> Stage 4 (hermetic): s3_zedc -> s4.o (ZED_S1_VERIFY_LIVE_ZERO=1)..."
    emit_boot_obj "$build_dir/s3_zedc${ext}" "$target_id" "$build_dir/s4.o" 1 "emit-obj" "$staged_boot_main"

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

  if [ "$target_id" = "$(detect_host_target_id)" ] \
    && [ -f "$staged_src/zed/selfhost/stage1_driver/main.zed" ] \
    && [ -f "$staged_src/zed/selfhost/stage1_driver/cli_targets.zed" ]; then
    if [ "$run_fixpoint" -eq 1 ] || grep -q 'zedc_full\.main' "$BOOT_MAIN"; then
      echo "==> Verifying B16 stage1 build commit (${expected_commit}) in version output..."
      emit_boot_obj "$bootstrap_bin" "$target_id" "$build_dir/s1_commit_verify.o" 0 "$boot_emit_mode" \
        "$staged_src/zed/selfhost/stage1_driver/main.zed"
      link_stage_binary "$cc_bin" "$target_id" "$entry_c" "$rt_obj" "$tty_obj" \
        "$build_dir/s1_commit_verify.o" "$build_dir/s1_commit_verify${ext}"
      verify_stage1_commit_output "$build_dir/s1_commit_verify${ext}" "$expected_commit"
    fi
  fi

  cleanup_wasi_stage "$_CLEANUP_SRC_STAGE"
  _CLEANUP_SRC_STAGE=""

  cp "$final_bin" "$stage_dir/bin/zedc${ext}"
  install_multicall_links "$stage_dir/bin" "$target_id"
  stage_runtime_shim_bundle "$stage_dir" "$rt_obj" "$target_id"
  local staged_archive_ver
  staged_archive_ver="$(infer_expected_ver_from_bin_dir "$stage_dir/bin")"
  if [ -n "$staged_archive_ver" ] && [ "$staged_archive_ver" != "$expected_ver" ]; then
    die "staged archive directory '${stage_dir}' encodes version '${staged_archive_ver}', expected '${expected_ver}'"
  fi
  if [ "$target_id" = "$(detect_host_target_id)" ]; then
    if [ "$run_fixpoint" -eq 1 ] || grep -q 'zedc_full\.main' "$BOOT_MAIN"; then
      echo "==> Verifying staged CLI & MCP versions match release tag (${expected_ver})..."
      verify_multicall_versions "$stage_dir/bin" "$expected_ver" "" "$ext"
    fi
  fi
  cp "$REPO_ROOT/LICENSE" "$REPO_ROOT/README.md" "$stage_dir/"
  cp "$stage_dir/bin/zedc${ext}" "$out_dir/${artifact_name}"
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
  ls -lh "$stage_dir/bin/" "$stage_dir/lib/zed/" "$stage_dir/share/zed/"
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
      "zed/lib:path:*/tests/*_tests.zed"; do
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
  local suite_target="" suite_cc="" suite_timeout="${ZED_TEST_TIMEOUT:-120}" suite_jobs="" run_rtg=1 full_suites=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --bin-dir) bin_dir="$2"; shift 2 ;;
      --target) suite_target="$2"; shift 2 ;;
      --runner) runner="$2"; shift 2 ;;
      --ext) ext="$2"; shift 2 ;;
      --tag|--expected-version) expected_tag="$2"; shift 2 ;;
      --cc) suite_cc="$2"; shift 2 ;;
      --timeout) suite_timeout="$2"; shift 2 ;;
      --jobs) suite_jobs="$2"; shift 2 ;;
      --skip-rtg) run_rtg=0; shift 1 ;;
      --full-suites) full_suites=1; shift 1 ;;
      --manifest-out) manifest_out="$2"; shift 2 ;;
      *) die "unknown test-suite argument: $1" ;;
    esac
  done
  [ -n "$bin_dir" ] || die "--bin-dir is required"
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
  [ -e "$zedi" ] || die "missing zedi multicall link at $zedi"
  [ -e "$zedsh" ] || die "missing zedsh multicall link at $zedsh"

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

  echo "==> Running curated release smoke core ABI, arch, lattices, RV64, and syscall targets..."
  local core_check_only=0
  local core_check_and_test=0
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

  if [ "$full_suites" -eq 1 ]; then
    echo "==> Executing FULL discovered repository test suites via scripts/check_all_test_suites.sh --run-tests --suite all (Q1)..."
    local suite_cc_bin
    suite_cc_bin="$(pick_c_compiler "$suite_cc" "$suite_target")"
    local -a full_args=(
      --run-tests
      --suite all
      --manifest
      --compiler "$bin"
      --target "$suite_target"
      --cc "$suite_cc_bin"
      --timeout "$suite_timeout"
      --jobs "$suite_jobs"
    )
    if [ -n "$runner" ]; then
      full_args+=(--runner "$runner")
    fi
    if [ -n "$ext" ]; then
      full_args+=(--ext "$ext")
    fi
    bash "$REPO_ROOT/scripts/check_all_test_suites.sh" "${full_args[@]}"
  elif [ "$run_rtg" -eq 1 ]; then
    echo "==> Executing discovered RTG & stdlib regression suites via scripts/check_all_test_suites.sh --run-rtg (B11)..."
    local suite_cc_bin
    suite_cc_bin="$(pick_c_compiler "$suite_cc" "$suite_target")"
    local -a rtg_args=(
      --run-rtg
      --compiler "$bin"
      --target "$suite_target"
      --cc "$suite_cc_bin"
      --timeout "$suite_timeout"
      --jobs "$suite_jobs"
    )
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

  echo "==> Release test suite passed! (smoke_tested_files=$((total_suite_files + core_check_and_test)), test_invocations=${total_test_invocations}, rtg_executed=${run_rtg}, corpus_checked_only=${total_discovered_files}, core_checked_only=${core_check_only}; full repo harness: scripts/check_all_test_suites.sh)"
}

cmd_build_wasi() {
  local tag_name="" bootstrap_bin="" bootstrap_tag="" bootstrap_sha256="" allow_latest=0
  local out_dir="$REPO_ROOT/dist/out"
  while [ $# -gt 0 ]; do
    case "$1" in
      --tag) tag_name="$2"; shift 2 ;;
      --bootstrap-bin) bootstrap_bin="$2"; shift 2 ;;
      --bootstrap-tag) bootstrap_tag="$2"; shift 2 ;;
      --bootstrap-sha256) bootstrap_sha256="$2"; shift 2 ;;
      --allow-latest) allow_latest=1; shift 1 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      *) die "unknown build-wasi argument: $1" ;;
    esac
  done
  [ -n "$tag_name" ] || die "--tag is required"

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
    --stage-dir "$host_stage"
    --out-dir "$host_out"
  )
  [ -n "$bootstrap_bin" ] && native_args+=(--bootstrap-bin "$bootstrap_bin")
  [ -n "$bootstrap_tag" ] && native_args+=(--bootstrap-tag "$bootstrap_tag")
  [ -n "$bootstrap_sha256" ] && native_args+=(--bootstrap-sha256 "$bootstrap_sha256")
  [ "$allow_latest" -eq 1 ] && native_args+=(--allow-latest)

  cmd_build_native "${native_args[@]}"
  host_zedc="$host_stage/bin/zedc"

  cd "$REPO_ROOT"
  local wasi_src
  wasi_src="$(stage_versioned_source_tree "$tag_name" "$stage_dir")"
  local wasi_main="$wasi_src/zed/selfhost/stage1_driver/wasi_main.zed"

  local out_wasm="$out_dir/zedc-wasm32-wasi.wasm"
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" check --deny-warnings --dot-assign "$wasi_main"
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" build --target wasm32-wasip1 --wasi --dot-assign \
    "$wasi_main" -o "$out_wasm"
  wasm-validate "$out_wasm"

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
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" build --target wasm32-wasip1 --wasi --dot-assign \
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
      --out) out_bin="$2"; shift 2 ;;
      *) die "unknown build-stage1 argument: $1" ;;
    esac
  done
  [ -n "$target_id" ] || target_id="$(detect_host_target_id)"
  [ -n "$tag_name" ] || tag_name="$(resolve_source_tag)"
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

  local cc_bin build_dir boot_emit_mode host_tgt
  local seed_source="" seed_tag="" seed_sha256="" seed_verified=0 seed_version=""
  host_tgt="$(detect_host_target_id)"
  cc_bin="$(pick_c_compiler "$cc_override" "$target_id")"
  build_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_stage1_build.XXXXXX")"
  mkdir -p "$(dirname "$out_bin")"

  if [ -z "$bootstrap_bin" ]; then
    bootstrap_bin="$(download_bootstrap_binary "$bootstrap_tag" "" "$allow_latest" "$bootstrap_sha256")"
    seed_sha256="$(sha256_file "$bootstrap_bin" | tr '[:upper:]' '[:lower:]')"
    if [ -n "${ZED_BOOTSTRAP_BIN:-}" ]; then
      seed_source="env-bin"
      seed_tag="${bootstrap_tag:-local}"
      if [ -n "${bootstrap_sha256:-${ZED_BOOTSTRAP_SHA256:-}}" ] || [ -n "$bootstrap_tag" ]; then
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
  boot_emit_mode="$(detect_emit_obj_mode "$bootstrap_bin")"
  seed_version="$("$bootstrap_bin" --version 2>/dev/null | head -n 1 | tr -d '\r\n' || true)"

  local entry_c="$build_dir/s1_cli_entry.c"
  local rt_obj="$build_dir/rt_shim.o"
  local tty_obj="$build_dir/mcp_tty_bridge.o"
  write_cli_entry_c "$entry_c"
  compile_rt_shim_zero_libm "$cc_bin" "$rt_obj"
  compile_mcp_tty_bridge "$cc_bin" "$tty_obj"

  local staged_src staged_s1_main
  _CLEANUP_SRC_STAGE="$build_dir"
  staged_src="$(stage_versioned_source_tree "$tag_name" "$build_dir" "$expected_commit")"
  staged_s1_main="$staged_src/zed/selfhost/stage1_driver/main.zed"

  echo "==> Building stage1 (${expected_ver}, commit ${expected_commit}) for ${target_id}..."
  emit_boot_obj "$bootstrap_bin" "$target_id" "$build_dir/stage1.o" 0 "$boot_emit_mode" "$staged_s1_main"
  link_stage_binary "$cc_bin" "$target_id" "$entry_c" "$rt_obj" "$tty_obj" "$build_dir/stage1.o" "$out_bin"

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
  echo "==> Built verified stage1 binary: ${out_bin} (version=${expected_ver}, commit=${expected_commit}, seed_sha256=${seed_sha256})"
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
[ -n "$SUBCMD" ] || die "expected subcommand: resolve-tag | resolve-commit | check-version-sync | sync-version | sync-commit | bootstrap | build-native | build-stage1 | test-manifest | test-suite | build-wasi"
shift
case "$SUBCMD" in
  resolve-tag) cmd_resolve_tag "$@" ;;
  resolve-commit) cmd_resolve_commit "$@" ;;
  check-version-sync) cmd_check_version_sync "$@" ;;
  sync-version) cmd_sync_version "$@" ;;
  sync-commit) cmd_sync_commit "$@" ;;
  bootstrap) cmd_bootstrap "$@" ;;
  build-native) cmd_build_native "$@" ;;
  build-stage1) cmd_build_stage1 "$@" ;;
  test-manifest) cmd_test_manifest "$@" ;;
  test-suite) cmd_test_suite "$@" ;;
  build-wasi) cmd_build_wasi "$@" ;;
  *) die "unknown subcommand: $SUBCMD" ;;
esac
