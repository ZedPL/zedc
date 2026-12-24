#!/usr/bin/env bash
# Zero-Rust pure-Zed release build, hermetic Stage 2 -> Stage 3 -> Stage 4 fixpoint
# verification, single-binary multicall staging (`zedc` + `zedi`/`zedsh` links),
# full pure-Zed test runner (native + riscv64 QEMU), and WASI builder.
#
# Usage:
#   scripts/build_pure_zed_release.sh bootstrap [--bootstrap-tag <tag>] [--out <path>]
#   scripts/build_pure_zed_release.sh build-native --target <id> --tag <tag> [options]
#   scripts/build_pure_zed_release.sh test-suite --bin-dir <dir> [--runner <cmd>] [--ext <.exe>]
#   scripts/build_pure_zed_release.sh build-wasi --tag <tag> [--bootstrap-bin <path>] [--out-dir <dir>]
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BOOT_MAIN="$REPO_ROOT/zed/selfhost/zedc_full/boot_main.zed"
RT_SHIM="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"
DEFAULT_FALLBACK_TAG="v0.9.0"

die() {
  echo "error: $*" >&2
  exit 1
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
  local host_tgt host_asset url fallback_url
  host_tgt="$(detect_host_target_id)"
  host_asset="$(artifact_name_for_target "$host_tgt")"
  if [ -z "$out_path" ]; then
    out_path="$REPO_ROOT/dist/bootstrap/${host_asset}"
  fi
  mkdir -p "$(dirname "$out_path")"

  if [ -n "${ZED_BOOTSTRAP_BIN:-}" ] && [ -f "$ZED_BOOTSTRAP_BIN" ]; then
    echo "==> Using pre-supplied bootstrap zedc: $ZED_BOOTSTRAP_BIN" >&2
    cp "$ZED_BOOTSTRAP_BIN" "$out_path"
    if ! is_windows_target "$host_tgt"; then chmod +x "$out_path"; fi
    echo "$out_path"
    return 0
  fi

  if [ -x "$out_path" ] && "$out_path" --version >/dev/null 2>&1; then
    echo "==> Reusing cached bootstrap zedc: $out_path" >&2
    echo "$out_path"
    return 0
  fi

  local -a auth_hdr=()
  local tok="${GH_TOKEN:-${GITHUB_TOKEN:-}}"
  if [ -n "$tok" ]; then
    auth_hdr=(-H "Authorization: Bearer ${tok}")
  fi

  if [ -n "$bootstrap_tag" ]; then
    url="https://github.com/ZedPL/zedc/releases/download/${bootstrap_tag}/${host_asset}"
    echo "==> Downloading bootstrap zedc (${bootstrap_tag}): $url" >&2
    curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --retry-delay 5 \
      "${auth_hdr[@]}" -o "$out_path" "$url"
  else
    url="https://github.com/ZedPL/zedc/releases/latest/download/${host_asset}"
    fallback_url="https://github.com/ZedPL/zedc/releases/download/${DEFAULT_FALLBACK_TAG}/${host_asset}"
    echo "==> Downloading latest bootstrap zedc: $url" >&2
    if ! curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --retry-delay 5 \
      "${auth_hdr[@]}" -o "$out_path" "$url"; then
      echo "==> Latest release asset unavailable; falling back to ${DEFAULT_FALLBACK_TAG}: $fallback_url" >&2
      curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --retry-delay 5 \
        "${auth_hdr[@]}" -o "$out_path" "$fallback_url"
    fi
  fi

  if ! is_windows_target "$host_tgt"; then
    chmod +x "$out_path"
  fi
  "$out_path" --version >&2
  echo "$out_path"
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
  echo "==> Compiling rt_shim.c (zero -lm, strict -Wall -Wextra) with $cc_bin..."
  "$cc_bin" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$RT_SHIM" -o "$out_obj"
}

link_stage_binary() {
  local cc_bin="$1"
  local target_id="$2"
  local entry_c="$3"
  local rt_obj="$4"
  local zed_obj="$5"
  local out_exe="$6"

  # Strictly zero `-lm`: rt_shim.c has zero <math.h> dependencies.
  if is_macos_target "$target_id"; then
    "$cc_bin" -O2 -g0 -fno-strict-aliasing "$entry_c" "$rt_obj" "$zed_obj" -o "$out_exe"
    strip -x "$out_exe"
  elif is_windows_target "$target_id"; then
    "$cc_bin" -O2 -g0 -fno-strict-aliasing -s "$entry_c" "$rt_obj" "$zed_obj" -o "$out_exe"
  else
    "$cc_bin" -O2 -g0 -no-pie -fno-strict-aliasing -Wl,--build-id=none -s \
      "$entry_c" "$rt_obj" "$zed_obj" -o "$out_exe"
  fi
}

emit_boot_obj() {
  local compiler_bin="$1"
  local target_id="$2"
  local out_obj="$3"
  local hermetic="${4:-0}"
  local host_tgt
  host_tgt="$(detect_host_target_id)"

  local -a emit_args=()
  if [ "$target_id" = "x86_64-linux" ] && [ "$host_tgt" = "x86_64-linux" ]; then
    emit_args=(emit-obj "$BOOT_MAIN" "$out_obj")
  else
    emit_args=(emit-obj --target "$target_id" "$BOOT_MAIN" "$out_obj")
  fi

  if [ "$hermetic" = "1" ]; then
    env -i PATH=/nonexistent ZED_S1_VERIFY_LIVE_ZERO=1 "$compiler_bin" "${emit_args[@]}"
  else
    ZED_S1_VERIFY_LIVE_ZERO=1 "$compiler_bin" "${emit_args[@]}"
  fi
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

cmd_bootstrap() {
  local bootstrap_tag="" out_path=""
  while [ $# -gt 0 ]; do
    case "$1" in
      --bootstrap-tag) bootstrap_tag="$2"; shift 2 ;;
      --out) out_path="$2"; shift 2 ;;
      *) die "unknown bootstrap argument: $1" ;;
    esac
  done
  download_bootstrap_binary "$bootstrap_tag" "$out_path"
}

cmd_build_native() {
  local target_id="" tag_name="" bootstrap_bin="" bootstrap_tag="" cc_override=""
  local out_dir="$REPO_ROOT/dist/out" stage_dir="" run_fixpoint=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --target) target_id="$2"; shift 2 ;;
      --tag) tag_name="$2"; shift 2 ;;
      --bootstrap-bin) bootstrap_bin="$2"; shift 2 ;;
      --bootstrap-tag) bootstrap_tag="$2"; shift 2 ;;
      --cc) cc_override="$2"; shift 2 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      --stage-dir) stage_dir="$2"; shift 2 ;;
      --fixpoint) run_fixpoint=1; shift 1 ;;
      *) die "unknown build-native argument: $1" ;;
    esac
  done

  [ -n "$target_id" ] || die "--target is required"
  [ -n "$tag_name" ] || die "--tag is required"

  local ext=""
  if is_windows_target "$target_id"; then ext=".exe"; fi
  if [ -z "$stage_dir" ]; then
    stage_dir="$REPO_ROOT/dist/stage/zedpl-${tag_name}-${target_id}"
  fi

  local artifact_name cc_bin build_dir
  artifact_name="$(artifact_name_for_target "$target_id")"
  cc_bin="$(pick_c_compiler "$cc_override" "$target_id")"
  build_dir="$REPO_ROOT/dist/pure_zed_build/${target_id}"
  rm -rf "$build_dir"
  mkdir -p "$build_dir" "$stage_dir/bin" "$out_dir"

  if [ -z "$bootstrap_bin" ]; then
    bootstrap_bin="$(download_bootstrap_binary "$bootstrap_tag" "")"
  fi

  local entry_c="$build_dir/s1_cli_entry.c"
  local rt_obj="$build_dir/rt_shim.o"
  write_cli_entry_c "$entry_c"
  compile_rt_shim_zero_libm "$cc_bin" "$rt_obj"

  echo "==> Stage 2: compiling boot_main.zed for ${target_id} via bootstrap zedc..."
  emit_boot_obj "$bootstrap_bin" "$target_id" "$build_dir/s2.o" 0
  link_stage_binary "$cc_bin" "$target_id" "$entry_c" "$rt_obj" "$build_dir/s2.o" "$build_dir/s2_zedc${ext}"
  local final_bin="$build_dir/s2_zedc${ext}"

  if [ "$run_fixpoint" -eq 1 ]; then
    echo "==> Stage 3 (hermetic): s2_zedc -> s3.o -> s3_zedc (ZED_S1_VERIFY_LIVE_ZERO=1)..."
    emit_boot_obj "$build_dir/s2_zedc${ext}" "$target_id" "$build_dir/s3.o" 1
    link_stage_binary "$cc_bin" "$target_id" "$entry_c" "$rt_obj" "$build_dir/s3.o" "$build_dir/s3_zedc${ext}"

    echo "==> Stage 4 (hermetic): s3_zedc -> s4.o (ZED_S1_VERIFY_LIVE_ZERO=1)..."
    emit_boot_obj "$build_dir/s3_zedc${ext}" "$target_id" "$build_dir/s4.o" 1

    local sha_s3 sha_s4
    sha_s3="$(sha256_file "$build_dir/s3.o")"
    sha_s4="$(sha256_file "$build_dir/s4.o")"
    echo "sha256(s3.o) = ${sha_s3}"
    echo "sha256(s4.o) = ${sha_s4}"
    if [ "$sha_s3" != "$sha_s4" ]; then
      die "Stage 3 == Stage 4 hermetic fixpoint MISMATCH: ${sha_s3} != ${sha_s4}"
    fi
    echo "FIXPOINT_OK sha256(s3.o)==sha256(s4.o)=${sha_s3}"
    final_bin="$build_dir/s3_zedc${ext}"
  fi

  cp "$final_bin" "$stage_dir/bin/zedc${ext}"
  install_multicall_links "$stage_dir/bin" "$target_id"
  cp "$REPO_ROOT/LICENSE" "$REPO_ROOT/README.md" "$stage_dir/"
  cp "$stage_dir/bin/zedc${ext}" "$out_dir/${artifact_name}"
  ls -lh "$stage_dir/bin/"
}

cmd_test_suite() {
  local bin_dir="" runner="" ext=""
  while [ $# -gt 0 ]; do
    case "$1" in
      --bin-dir) bin_dir="$2"; shift 2 ;;
      --runner) runner="$2"; shift 2 ;;
      --ext) ext="$2"; shift 2 ;;
      *) die "unknown test-suite argument: $1" ;;
    esac
  done
  [ -n "$bin_dir" ] || die "--bin-dir is required"

  local bin="$bin_dir/zedc${ext}"
  local zedi="$bin_dir/zedi${ext}"
  local zedsh="$bin_dir/zedsh${ext}"
  [ -e "$bin" ] || die "missing zedc binary at $bin"
  [ -e "$zedi" ] || die "missing zedi multicall link at $zedi"
  [ -e "$zedsh" ] || die "missing zedsh multicall link at $zedsh"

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

  cd "$REPO_ROOT"
  echo "==> Verifying multicall personas (zedc, zedi, zedsh)..."
  run_tool "$bin" --version
  run_tool "$zedi" --version
  run_tool "$zedsh" --version
  run_tool "$bin" info --json
  run_tool "$bin" targets
  run_tool "$zedi" -e '20 + 22' | grep -q "42"
  run_tool "$zedsh" -c '6 * 7' | grep -q "42"

  echo "==> Running core ABI, arch, and cross-OS/ISA syscall suites..."
  run_tool "$bin" check --deny-warnings --dot-assign zed/backend/abi/spec.zed
  run_tool "$bin" check --deny-warnings --dot-assign zed/selfhost/span/types.zed
  run_tool "$bin" check --deny-warnings --dot-assign zed/lib/arch/arch_test.zed
  run_tool "$bin" test --no-cache --dot-assign zed/lib/arch/arch_test.zed
  run_tool "$bin" check --deny-warnings --dot-assign zed/tests/cross_os_isa/syscalls_and_intrinsics_test.zed
  run_tool "$bin" test --no-cache --dot-assign zed/tests/cross_os_isa/syscalls_and_intrinsics_test.zed
  run_tool "$bin" check --deny-warnings --dot-assign zed/selfhost/rt/tests/win_path_tests.zed
  run_tool "$bin" test --no-cache --dot-assign zed/selfhost/rt/tests/win_path_tests.zed

  echo "==> Running full pure-Zed language and selfhost test suites..."
  local suite selfhost_dir
  for suite in \
    zed/tests/syntax/*.zed \
    zed/tests/types_domains/*.zed \
    zed/tests/loops_gen/*.zed \
    zed/tests/parallel_rc/*.zed \
    zed/tests/stage_pe/*.zed \
    zed/tests/ad_calculus/*.zed \
    zed/tests/effects_caps/*.zed \
    zed/tests/effects_caps/granted_ports/*.zed \
    zed/tests/bench_pmu/*.zed \
    zed/tests/bench_pmu/port_harness/*.zed \
    zed/tests/diagnostics/repaired_*.zed \
    zed/tests/*.zed; do
    [ -f "$suite" ] || continue
    run_tool "$bin" check --deny-warnings --dot-assign "$suite"
    run_tool "$bin" test --no-cache --dot-assign "$suite"
  done

  for selfhost_dir in \
    zed/tests/selfhost_suite \
    zed/tests/selfhost_suite_part2 \
    zed/tests/selfhost_suite_part3 \
    zed/tests/selfhost_suite_part4 \
    zed/tests/selfhost_suite_part5 \
    zed/tests/selfhost_suite_part6 \
    zed/tests/selfhost_suite_part7 \
    zed/tests/selfhost_suite_part8 \
    zed/tests/selfhost_suite_part9 \
    zed/tests/selfhost_suite_part10 \
    zed/tests/selfhost_suite_part11 \
    zed/tests/selfhost_suite_part12 \
    zed/tests/selfhost_suite_part13 \
    zed/tests/selfhost_suite_part14 \
    zed/tests/selfhost_suite_part15 \
    zed/tests/selfhost_bench_suite \
    zed/tests/pure_zed_gap_closure \
    zed/tests/pure_zed_pre_retire_parity; do
    for suite in "$selfhost_dir"/*.zed; do
      [ -f "$suite" ] || continue
      run_tool "$bin" check --deny-warnings --dot-assign "$suite"
      run_tool "$bin" test --no-cache --dot-assign "$suite"
    done
  done
  echo "==> Full pure-Zed test suite passed!"
}

cmd_build_wasi() {
  local tag_name="" bootstrap_bin="" bootstrap_tag="" out_dir="$REPO_ROOT/dist/out"
  while [ $# -gt 0 ]; do
    case "$1" in
      --tag) tag_name="$2"; shift 2 ;;
      --bootstrap-bin) bootstrap_bin="$2"; shift 2 ;;
      --bootstrap-tag) bootstrap_tag="$2"; shift 2 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      *) die "unknown build-wasi argument: $1" ;;
    esac
  done
  [ -n "$tag_name" ] || die "--tag is required"

  local host_tgt host_stage host_zedc
  host_tgt="$(detect_host_target_id)"
  host_stage="$REPO_ROOT/dist/wasi_host_stage"
  cmd_build_native \
    --target "$host_tgt" \
    --tag "$tag_name" \
    --bootstrap-bin "$bootstrap_bin" \
    --bootstrap-tag "$bootstrap_tag" \
    --stage-dir "$host_stage" \
    --out-dir "$REPO_ROOT/dist/wasi_host_out"
  host_zedc="$host_stage/bin/zedc"

  cd "$REPO_ROOT"
  mkdir -p "$out_dir"
  local wasi_ws="$REPO_ROOT/dist/wasi_stage1_ws"
  rm -rf "$wasi_ws" && mkdir -p "$wasi_ws"
  cp zed/selfhost/stage1_driver/zed.manifest "$wasi_ws/zed.manifest"
  local pkg
  for pkg in span intern hash ds syntax stage1_driver; do
    cp -R "zed/selfhost/$pkg" "$wasi_ws/$pkg"
  done
  rm -f "$wasi_ws/stage1_driver/zed.manifest"
  cp zed/backend/x64_full/*.zed "$wasi_ws/"

  local out_wasm="$out_dir/zedc-wasm32-wasi.wasm"
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" check --deny-warnings --dot-assign "$wasi_ws/stage1_driver/wasi_main.zed"
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" build --target wasm32-wasip1 --wasi --dot-assign \
    "$wasi_ws/stage1_driver/wasi_main.zed" -o "$out_wasm"
  wasm-validate "$out_wasm"

  local wasi_ver
  wasi_ver="$(wasmtime run "$out_wasm" version | tr -d '\r\n')"
  echo "wasi_ver=$wasi_ver"
  echo "$wasi_ver" | grep -q "zed-wasi"

  # Run cross-OS/ISA syscall tests and WASI smoke execution under wasmtime.
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" check --deny-warnings --dot-assign zed/tests/cross_os_isa/syscalls_and_intrinsics_test.zed
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" test --no-cache --dot-assign zed/tests/cross_os_isa/syscalls_and_intrinsics_test.zed
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" check --deny-warnings --dot-assign zed/lib/arch/arch_test.zed
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" test --no-cache --dot-assign zed/lib/arch/arch_test.zed

  printf 'main() -> int = bitXor(6 * 7, 0);\n' > "$REPO_ROOT/dist/wasi_smoke.zed"
  ZED_S1_VERIFY_LIVE_ZERO=1 "$host_zedc" build --target wasm32-wasip1 --wasi --dot-assign \
    "$REPO_ROOT/dist/wasi_smoke.zed" -o "$REPO_ROOT/dist/wasi_smoke.wasm"
  wasm-validate "$REPO_ROOT/dist/wasi_smoke.wasm"
  local wasi_smoke
  wasi_smoke="$(wasmtime run "$REPO_ROOT/dist/wasi_smoke.wasm" | tr -d '\r\n')"
  echo "wasi_smoke=$wasi_smoke"
  test "$wasi_smoke" = "42"

  # Run pure-Zed WASI test suite via freshly built host zedc + wasmtime validation.
  cmd_test_suite --bin-dir "$host_stage/bin"
  rm -rf "$wasi_ws" "$REPO_ROOT/dist/wasi_smoke.zed" "$REPO_ROOT/dist/wasi_smoke.wasm" "$host_stage" "$REPO_ROOT/dist/wasi_host_out"
}

SUBCMD="${1:-}"
[ -n "$SUBCMD" ] || die "expected subcommand: bootstrap | build-native | test-suite | build-wasi"
shift
case "$SUBCMD" in
  bootstrap) cmd_bootstrap "$@" ;;
  build-native) cmd_build_native "$@" ;;
  test-suite) cmd_test_suite "$@" ;;
  build-wasi) cmd_build_wasi "$@" ;;
  *) die "unknown subcommand: $SUBCMD" ;;
esac
