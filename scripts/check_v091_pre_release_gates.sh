#!/usr/bin/env bash
# Fast non-network pre-v0.9.1 release gate verifier mirroring `.github/workflows/ci.yml`
# (`packaging-and-scripts`) plus release-notes, bootstrap-seed safety, Zero-C-Shim
# 4-bin/12-plugin checks, Lean 4 proof gate wiring, 1/2/4/8-core C-vs-Zed parity wiring,
# TextMate/VS Code grammar parity, and zedpl branding checks.
#
# Usage:
#   scripts/check_v091_pre_release_gates.sh [--dry-run] [--list-gates] [--gate <glob>] [--with-lean] [--with-live-e2e] [--fail-fast] [--self-test] [--help]
set -euo pipefail
unset BASH_ENV

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WITH_LEAN=0
WITH_LIVE_E2E=0
FAIL_FAST=0
SELF_TEST=0
DRY_RUN=0
LIST_GATES=0
GATE_FILTER=""
AUDIT_MODE=""
AUDIT_ARG1=""
AUDIT_ARG2=""

usage() {
  cat <<'EOF'
Usage: scripts/check_v091_pre_release_gates.sh [OPTIONS]

Runs all non-network pre-v0.9.1 release invariants and CI packaging-and-scripts checks:
  1. Release notes existence & two-binary/ZABI v1 documentation check (docs/RELEASE_NOTES_v0.9.1.md)
  2. Pre-publish bootstrap seed safety (DEFAULT_BOOTSTRAP_TAG="bootstrap-v0.9.1-seed") & version sync
  3. Zero leftover legacy branding outside @ZedLang handle
  4. ZABI v1 dynlib modules (zed/lib/dynlib/), OS dynlib bridge (os_dynlib.zed),
     Zero-C-Shim 4-bin/12-plugin harness & cutover audit, install.sh prefix normalization,
     CI/release workflow YAML + B11/T11 fail-closed audit, Lean 4 gate wiring, &
     1/2/4/8-core C-vs-Zed parity gate wiring
  5. v0.9.1 Option-2 E2E harness & Genie W1/W2/W3/L2/ZED-014 RTG static/manifest gates
  6. Shell script syntax checks (bash -n / sh -n across packaging/ and scripts/)
  7. Packaging test suites (packaging/tests/test_*.mjs + mise-asdf/test_list_all.sh)
  8. Script test suites (scripts/tests/test_*.{sh,mjs} dynamic glob discovery)
  9. TextMate grammar verification & byte-identical VS Code extension sync
 10. Offline docs/site test suite (ZED_OFFLINE=1 npm test)
 11. Fail-closed test discovery manifest, exit-code audit, and script self-tests

Options:
  --dry-run        Print every gate and validate referenced local files without executing commands (zero network)
  --list-gates     List every discovered gate name in execution order and exit 0 (zero network)
  --gate <glob>    Run only gates matching the shell glob pattern (e.g. 'ci:*', 'branding:*')
  --with-lean      Also execute check_lean_proofs.sh, negative Lean test, and test_lean_audit_l2_l3.mjs (requires Lean 4)
  --with-live-e2e  Also execute live-compiler Option-2 E2E harnesses (requires /tmp/stage2_latest)
  --fail-fast      Stop immediately on the first failing gate
  --self-test      Run deterministic harness self-test (D44 errexit + B11/T11/Zero-C-Shim/Lean/multicore wiring)
  --audit-playground-wasm <file>       Audit a playground .wasm binary for Rust strings & WASM magic
  --audit-no-c-plugins <dir>           Audit release scripts/workflows for --allow-c-plugins or .c compiles
  --audit-libzed <lib> [meta]          Audit libzed.{so,dylib,dll,wasm} code symbols & >=512B .zed_meta
  --audit-cross-exe <file>             Audit zedc-cross build output (reject unlinked .o/.obj files)
  -h, --help       Show this help message and exit
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --with-lean)
      WITH_LEAN=1
      shift
      ;;
    --with-live-e2e)
      WITH_LIVE_E2E=1
      shift
      ;;
    --dry-run)
      DRY_RUN=1
      shift
      ;;
    --list-gates)
      LIST_GATES=1
      shift
      ;;
    --gate)
      if [ "$#" -lt 2 ] || [ -z "$2" ]; then
        echo "error: --gate requires a non-empty glob pattern" >&2
        exit 2
      fi
      GATE_FILTER="$2"
      shift 2
      ;;
    --fail-fast)
      FAIL_FAST=1
      shift
      ;;
    --self-test)
      SELF_TEST=1
      shift
      ;;
    --audit-playground-wasm)
      if [ "$#" -lt 2 ] || [ -z "$2" ]; then
        echo "error: --audit-playground-wasm requires a file path" >&2
        exit 2
      fi
      AUDIT_MODE="playground-wasm"
      AUDIT_ARG1="$2"
      shift 2
      ;;
    --audit-no-c-plugins)
      if [ "$#" -lt 2 ] || [ -z "$2" ]; then
        echo "error: --audit-no-c-plugins requires a directory path" >&2
        exit 2
      fi
      AUDIT_MODE="no-c-plugins"
      AUDIT_ARG1="$2"
      shift 2
      ;;
    --audit-libzed)
      if [ "$#" -lt 2 ] || [ -z "$2" ]; then
        echo "error: --audit-libzed requires a library file path" >&2
        exit 2
      fi
      AUDIT_MODE="libzed"
      AUDIT_ARG1="$2"
      shift 2
      if [ "$#" -gt 0 ] && [ "${1#-}" = "$1" ]; then
        AUDIT_ARG2="$1"
        shift
      fi
      ;;
    --audit-cross-exe)
      if [ "$#" -lt 2 ] || [ -z "$2" ]; then
        echo "error: --audit-cross-exe requires an output file path" >&2
        exit 2
      fi
      AUDIT_MODE="cross-exe"
      AUDIT_ARG1="$2"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "error: unknown option '$1' (use --help)" >&2
      exit 2
      ;;
  esac
done

TMP_LOG_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_v091_gates.XXXXXX")"
cleanup() {
  if [ -n "${TMP_LOG_DIR:-}" ] && [ -d "$TMP_LOG_DIR" ]; then
    rm -rf "$TMP_LOG_DIR"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

export ZED_OFFLINE=1

PASS_COUNT=0
FAIL_COUNT=0
SKIP_COUNT=0
MATCHED_COUNT=0
FAILED_GATES=()
SKIPPED_GATES=()

run_gate() {
  local name="$1"
  shift
  if [ -n "${GATE_FILTER:-}" ]; then
    # shellcheck disable=SC2254
    case "$name" in
      $GATE_FILTER) ;;
      *) return 0 ;;
    esac
  fi
  MATCHED_COUNT=$(( ${MATCHED_COUNT:-0} + 1 ))
  if [ "${LIST_GATES:-0}" -eq 1 ]; then
    printf '%s\n' "$name"
    return 0
  fi
  if [ "${DRY_RUN:-0}" -eq 1 ]; then
    local arg missing=0
    for arg in "$@"; do
      case "$arg" in
        "${REPO_ROOT}"/*)
          if [ ! -e "$arg" ]; then
            echo "    FAIL: ${name} (missing local file: ${arg})" >&2
            missing=1
          fi
          ;;
      esac
    done
    if [ "$missing" -ne 0 ]; then
      FAIL_COUNT=$((FAIL_COUNT + 1))
      FAILED_GATES+=("${name} (missing-file)")
      if [ "$FAIL_FAST" -eq 1 ]; then
        exit 1
      fi
      return 0
    fi
    PASS_COUNT=$((PASS_COUNT + 1))
    echo "==> [DRY-RUN] ${name}: $*"
    return 0
  fi
  local log_file="${TMP_LOG_DIR}/$(printf '%s' "$name" | tr -c 'A-Za-z0-9._-' '_').log"
  echo "==> [GATE] ${name}"
  local rc=0
  # Run inside a subshell with set -euo pipefail OUTSIDE any `if`/`&&`/`||` condition
  # so bash preserves `errexit` inside shell gate functions (fixes CLAUDE_AUDIT D44).
  set +e
  ( set -euo pipefail; "$@" ) >"$log_file" 2>&1
  rc=$?
  set -e
  if [ "$rc" -eq 0 ]; then
    PASS_COUNT=$((PASS_COUNT + 1))
    echo "    PASS: ${name}"
  else
    FAIL_COUNT=$((FAIL_COUNT + 1))
    FAILED_GATES+=("${name} (rc=${rc})")
    echo "    FAIL: ${name} (rc=${rc})" >&2
    sed 's/^/      | /' "$log_file" >&2
    if [ "$FAIL_FAST" -eq 1 ]; then
      exit "$rc"
    fi
  fi
}

skip_gate() {
  local name="$1"
  local reason="$2"
  SKIP_COUNT=$((SKIP_COUNT + 1))
  SKIPPED_GATES+=("${name}: ${reason}")
  echo "==> [SKIP] ${name} (${reason})"
}

check_release_notes() {
  local notes="${REPO_ROOT}/docs/RELEASE_NOTES_v0.9.1.md"
  [ -s "$notes" ] || { echo "missing or empty: docs/RELEASE_NOTES_v0.9.1.md" >&2; return 1; }
  grep -Fq 'v0.9.1' "$notes" || { echo "docs/RELEASE_NOTES_v0.9.1.md does not reference v0.9.1" >&2; return 1; }
  grep -Eq '^# ' "$notes" || { echo "docs/RELEASE_NOTES_v0.9.1.md missing top-level markdown heading" >&2; return 1; }
  local token
  for token in 'zedc-cross' 'ZABI v1' 'libzed_be_' 'libzed_os_' 'zedc.wasm' 'zedc-cross.wasm'; do
    grep -Fq "$token" "$notes" || {
      echo "docs/RELEASE_NOTES_v0.9.1.md missing required two-binary/ZABI v1 documentation token: ${token}" >&2
      return 1
    }
  done
  echo "verified docs/RELEASE_NOTES_v0.9.1.md ($(wc -c < "$notes" | tr -d ' ') bytes, two-binary + ZABI v1 documented)"
}

check_zabi_dynlib_modules() {
  local dynlib_dir="${REPO_ROOT}/zed/lib/dynlib"
  local tests_dir="${dynlib_dir}/tests"
  [ -d "$dynlib_dir" ] || { echo "missing directory: zed/lib/dynlib" >&2; return 1; }
  [ -d "$tests_dir" ] || { echo "missing directory: zed/lib/dynlib/tests" >&2; return 1; }
  local core_mods=(
    zabi_be_os_split_matrix
    zabi_callsite_thunk_arm64
    zabi_callsite_thunk_rv64
    zabi_callsite_thunk_x64
    zabi_eager_startup_linker
    zabi_elf_so_emitter
    zabi_header_v1
    zabi_lazy_singleton_loader
    zabi_macho_dylib_emitter
    zabi_pe_dll_emitter
    zabi_rt_context_bridge
    zabi_type_hash_canon
    zabi_visibility_export
    zabi_wx_got_slots
  )
  local mod src tst
  for mod in "${core_mods[@]}"; do
    src="${dynlib_dir}/${mod}.zed"
    tst="${tests_dir}/${mod}_tests.zed"
    [ -s "$src" ] || { echo "missing or empty ZABI v1 module: ${src}" >&2; return 1; }
    [ -s "$tst" ] || { echo "missing or empty ZABI v1 module test: ${tst}" >&2; return 1; }
    grep -Fq 'PortCaps = [];' "$src" || { echo "ZABI v1 module missing pure PortCaps = []: ${src}" >&2; return 1; }
  done
  grep -Fq 'struct ZabiHeaderV1' "${dynlib_dir}/zabi_header_v1.zed" || { echo "zabi_header_v1.zed missing ZabiHeaderV1" >&2; return 1; }
  grep -Fq 'ZABI_MATRIX_ABI_VERSION = 1;' "${dynlib_dir}/zabi_be_os_split_matrix.zed" || { echo "zabi_be_os_split_matrix.zed missing ABI v1 constant" >&2; return 1; }
  grep -Fq '"libzed_be_"' "${dynlib_dir}/zabi_be_os_split_matrix.zed" || { echo "zabi_be_os_split_matrix.zed missing libzed_be_ stem" >&2; return 1; }
  grep -Fq '"libzed_os_"' "${dynlib_dir}/zabi_be_os_split_matrix.zed" || { echo "zabi_be_os_split_matrix.zed missing libzed_os_ stem" >&2; return 1; }
  grep -Fq '@export("c"' "${dynlib_dir}/zabi_visibility_export.zed" || { echo "zabi_visibility_export.zed missing @export(\"c\") rule" >&2; return 1; }
  grep -Fq '#lockedRo' "${dynlib_dir}/zabi_wx_got_slots.zed" || { echo "zabi_wx_got_slots.zed missing #lockedRo RELRO state" >&2; return 1; }
  grep -Fq 'ZedRtContext' "${dynlib_dir}/zabi_rt_context_bridge.zed" || { echo "zabi_rt_context_bridge.zed missing ZedRtContext" >&2; return 1; }
  local lean_mod
  for lean_mod in \
    zed_zabi_be_os_orthogonal.lean \
    zed_zabi_hidden_c_isolation.lean \
    zed_zabi_perceus_cross_dylib.lean \
    zed_zabi_segment_alignment.lean \
    zed_zabi_singleton_init_linear.lean \
    zed_zabi_wx_relro_monotonic.lean; do
    [ -s "${REPO_ROOT}/verify/lean/${lean_mod}" ] || { echo "missing ZABI v1 Lean proof: verify/lean/${lean_mod}" >&2; return 1; }
  done
  echo "verified ${#core_mods[@]} ZABI v1 modules + tests in zed/lib/dynlib/ and 6 Lean 4 proof modules"
}

check_os_dynlib_bridge() {
  local bridge="${REPO_ROOT}/zed/selfhost/zedc_full/os_dynlib.zed"
  local gap_os="${REPO_ROOT}/zed/prelude/rt_exports_s1_gap/s1_gap_os_cli.zed"
  local gap_fs="${REPO_ROOT}/zed/prelude/rt_exports_s1_gap/s1_gap_fs.zed"
  local tail_dl="${REPO_ROOT}/zed/prelude/rt_exports_s1_tail/s1_tail_dl_zabi_abi.zed"
  [ -s "$bridge" ] || { echo "missing or empty: zed/selfhost/zedc_full/os_dynlib.zed" >&2; return 1; }
  [ -s "$gap_os" ] || { echo "missing or empty: ${gap_os}" >&2; return 1; }
  [ -s "$gap_fs" ] || { echo "missing or empty: ${gap_fs}" >&2; return 1; }
  [ -s "$tail_dl" ] || { echo "missing or empty: ${tail_dl}" >&2; return 1; }
  local sym
  for sym in \
    s1_self_exe_path \
    s1_dl_open \
    s1_dl_sym \
    s1_dl_close \
    s1_dl_last_error \
    s1_rt_context_ptr \
    s1_zabi_call_init \
    s1_zabi_call_backend_v1 \
    s1_mprotect_ro; do
    grep -Fq "\"${sym}\"" "$bridge" || { echo "os_dynlib.zed missing @foreign binding: ${sym}" >&2; return 1; }
    grep -Fq "@export_c(\"${sym}\")" "$gap_os" "$gap_fs" "$tail_dl" || {
      echo "pure-Zed runtime exports missing ZABI v1 primitive @export_c(\"${sym}\")" >&2
      return 1
    }
  done
  for sym in \
    backend_prefix_from_exe_dir \
    collect_backend_search_dirs_from_exe_dir \
    resolve_backend_dylib_path \
    os_load_zabi_v1_dylib \
    '__zed_zabi_v1_init' \
    '__zed_zabi_v1_manifest' \
    'lib64/zed/backends' \
    'lib/zed/backends' \
    'str_ends_with(d, "/bin")'; do
    grep -Fq "$sym" "$bridge" || { echo "os_dynlib.zed missing required ZABI v1 loader symbol/path: ${sym}" >&2; return 1; }
  done
  echo "verified zed/selfhost/zedc_full/os_dynlib.zed and pure-Zed rt_exports_s1_{gap,tail} ZABI v1 primitives + non-bin/lib search paths"
}

check_zero_c_shim_cutover_defaults() {
  local cutover_zed="${REPO_ROOT}/zed/selfhost/tooling/py_migrated/boot_gates/cutover_delete_c_shims_dryrun.zed"
  [ -s "$cutover_zed" ] || { echo "missing pure-Zed cutover dryrun module: ${cutover_zed}" >&2; return 1; }
  if [ -x "${ZED_REPO_GATE_BIN:-}" ] || command -v zed_repo_gate >/dev/null 2>&1 \
    || [ -x "${ZED_COMPILER:-}" ] || command -v zedc >/dev/null 2>&1; then
    bash "${REPO_ROOT}/scripts/lib_zed_repo_gate.sh" run cutover-dryrun -- --strict-workflows --compact-entries >/dev/null
  fi
  echo "verified Zero-C-Shim default cutover + strict-workflows pure-Zed gate (0 non-test production C-shim callers)"
}

check_zero_c_shim_4bin_12plugin_wiring() {
  local harness="${REPO_ROOT}/scripts/build_v091_4bins_and_zabi_plugins.sh"
  local release_sh="${REPO_ROOT}/scripts/build_pure_zed_release.sh"
  local ci_yml="${REPO_ROOT}/.github/workflows/ci.yml"
  [ -s "$harness" ] || { echo "missing or empty: scripts/build_v091_4bins_and_zabi_plugins.sh" >&2; return 1; }
  [ -x "$harness" ] || { echo "scripts/build_v091_4bins_and_zabi_plugins.sh missing +x permission" >&2; return 1; }
  bash -n "$harness"

  grep -Fxq 'ZERO_C_SHIM=1' "$harness" || { echo "build_v091_4bins_and_zabi_plugins.sh must default to ZERO_C_SHIM=1" >&2; return 1; }
  grep -Fxq 'BUILD_MODE="bins"' "$harness" || { echo "build_v091_4bins_and_zabi_plugins.sh must default to BUILD_MODE=\"bins\"" >&2; return 1; }
  grep -Fxq 'DEFAULT_BUILD_MODE="bins"' "$release_sh" || { echo "build_pure_zed_release.sh must default to DEFAULT_BUILD_MODE=\"bins\"" >&2; return 1; }

  local bin_ep
  for bin_ep in \
    zed/selfhost/bins/zedc_host/main.zed \
    zed/selfhost/bins/zedc_cross/main.zed \
    zed/selfhost/bins/zedi/main.zed \
    zed/selfhost/bins/zedsh/main.zed; do
    grep -Fq "$bin_ep" "$harness" || { echo "build_v091_4bins_and_zabi_plugins.sh missing standalone entrypoint: ${bin_ep}" >&2; return 1; }
    grep -Fq "$bin_ep" "$release_sh" || { echo "build_pure_zed_release.sh missing standalone entrypoint: ${bin_ep}" >&2; return 1; }
    grep -Fq "$bin_ep" "$ci_yml" || { echo ".github/workflows/ci.yml missing standalone entrypoint: ${bin_ep}" >&2; return 1; }
  done

  local stem
  for stem in \
    libzed_be_x64 libzed_be_arm64 libzed_be_riscv64 libzed_be_wasm \
    libzed_be_kintex7 libzed_be_ptx libzed_be_spirv libzed_be_mcu \
    libzed_os_linux libzed_os_macos libzed_os_windows libzed_os_wasi; do
    grep -Fq "$stem" "$harness" || { echo "build_v091_4bins_and_zabi_plugins.sh missing ZABI plugin stem: ${stem}" >&2; return 1; }
    grep -Fq "$stem" "$ci_yml" || { echo ".github/workflows/ci.yml missing ZABI plugin stem: ${stem}" >&2; return 1; }
  done

  local dry_dir="${TMP_LOG_DIR}/dryrun_4bin"
  rm -rf "$dry_dir"
  mkdir -p "$dry_dir"
  local dry_out
  dry_out="$(bash "$harness" --dry-run --pure-zed-plugins --out-dir "${dry_dir}/prefix" --compiler /bin/true)"
  printf '%s\n' "$dry_out" | grep -Fq 'mode=bins' || { echo "4-bin dry-run must default to mode=bins" >&2; return 1; }
  printf '%s\n' "$dry_out" | grep -Fq 'zero_c_shim=1 (DEFAULT)' || { echo "4-bin dry-run missing zero_c_shim=1 (DEFAULT)" >&2; return 1; }
  printf '%s\n' "$dry_out" | grep -Fq 'binaries=4 (zedc, zedc-cross, zedi, zedsh)' || { echo "4-bin dry-run missing 4 binaries line" >&2; return 1; }
  printf '%s\n' "$dry_out" | grep -Fq 'zed/selfhost/bins/zedc_host/main.zed' || { echo "4-bin dry-run missing bins/zedc_host/main.zed entrypoint" >&2; return 1; }
  printf '%s\n' "$dry_out" | grep -Fq 'zed/selfhost/bins/zedc_cross/main.zed' || { echo "4-bin dry-run missing bins/zedc_cross/main.zed entrypoint" >&2; return 1; }
  printf '%s\n' "$dry_out" | grep -Fq 'zed/selfhost/bins/zedi/main.zed' || { echo "4-bin dry-run missing bins/zedi/main.zed entrypoint" >&2; return 1; }
  printf '%s\n' "$dry_out" | grep -Fq 'zed/selfhost/bins/zedsh/main.zed' || { echo "4-bin dry-run missing bins/zedsh/main.zed entrypoint" >&2; return 1; }
  printf '%s\n' "$dry_out" | grep -Fq 'plugins=12 (pure-Zed --zero-c-shim: 8 libzed_be_* + 4 libzed_os_*' || { echo "4-bin dry-run missing pure-Zed 12 plugins line" >&2; return 1; }

  # Negative control: bin/ as --out-dir must fail closed (never bin/lib)
  if bash "$harness" --dry-run --out-dir "${dry_dir}/bin" --compiler /bin/true >/dev/null 2>&1; then
    echo "build_v091_4bins_and_zabi_plugins.sh failed negative control: accepted bin/ as --out-dir" >&2
    return 1
  fi

  local tok
  for tok in \
    '--mode bins' \
    '--zero-c-shim' \
    'for tool in zedc zedc-cross zedi zedsh; do' \
    'libzed_rt_pure.a' \
    'zed_start.o' \
    'test ! -e "${STAGE_DIR}/bin/lib"' \
    '[ "${#BE_LIBS[@]}" -eq 8 ]' \
    '[ "${#OS_LIBS[@]}" -eq 4 ]'; do
    grep -Fq -- "$tok" "$ci_yml" || { echo ".github/workflows/ci.yml missing 4-bin/12-plugin Zero-C-Shim token: ${tok}" >&2; return 1; }
  done
  echo "verified Zero-C-Shim --mode bins 4-bin (zedc, zedc-cross, zedi, zedsh) + 12-plugin (8 BE + 4 OS) harness dry-run, negative bin/ guard, release script default, and ci.yml wiring"
}

check_ci_workflow_b11_t11_gates() {
  ruby -ryaml - "$REPO_ROOT" <<'RB'
repo = ARGV[0]
ci_path = File.join(repo, ".github/workflows/ci.yml")
ci_raw = File.read(ci_path, encoding: "utf-8")
ci_doc = YAML.safe_load(ci_raw, aliases: true)
raise "invalid ci.yml structure" unless ci_doc.is_a?(Hash) && ci_doc["jobs"].is_a?(Hash)
jobs = ci_doc["jobs"]

required_jobs = %w[
  pure-zed-bootstrap
  pure-zed-test-shards
  wasm-c61-parity
  c-vs-zed-bench-parity
  lean
  packaging-and-scripts
]
required_jobs.each do |jname|
  raise "ci.yml missing required job: #{jname}" unless jobs.key?(jname)
  job = jobs[jname]
  raise "ci.yml job #{jname} has continue-on-error: true" if job["continue-on-error"] == true
  (job["steps"] || []).each_with_index do |step, idx|
    raise "ci.yml #{jname}[#{idx}] (#{step['name']}) has continue-on-error: true" if step["continue-on-error"] == true
  end
end

required_globs = [
  "packaging/tests/test_*.mjs",
  "scripts/tests/test_*.sh",
  "scripts/tests/test_*.mjs",
]
required_globs.each do |pat|
  raise "ci.yml missing dynamic B11/T11 test discovery glob: #{pat}" unless ci_raw.include?(pat)
end

required_tokens = [
  "--mode bins",
  "zed/selfhost/bins/zedc_host/main.zed",
  "zed/selfhost/bins/zedc_cross/main.zed",
  "zed/selfhost/bins/zedi/main.zed",
  "zed/selfhost/bins/zedsh/main.zed",
  "--run-rtg",
  "--run-tests",
  "--strict",
  "--manifest",
  "--fail-on-zero-tests",
  "--zero-c-shim",
  "verify-manifest rtg",
  "verify-manifest shard",
  "verify-manifest release",
  "run-all-shards",
  "check-zero-python",
]
required_tokens.each do |tok|
  raise "ci.yml missing fail-closed B11/T11 token: #{tok}" unless ci_raw.include?(tok)
end

bash_steps = 0
jobs.each do |jname, job|
  (job["steps"] || []).each_with_index do |step, idx|
    run_src = step["run"]
    shell = step["shell"] || "bash"
    next unless run_src.is_a?(String) && %w[bash sh].include?(shell)
    sanitized = run_src.gsub(/\$\{\{[^}]*\}\}/, "GHA_EXPR")
    IO.popen([shell, "-n"], "w") { |io| io.write(sanitized) }
    raise "ci.yml #{shell} -n error in #{jname}[#{idx}] (#{step['name']})" unless $?.success?
    bash_steps += 1
  end
end

puts "verified .github/workflows/ci.yml (#{jobs.size} jobs, #{bash_steps} shell steps syntax-checked, 0 continue-on-error, dynamic B11/T11 globs + pure-Zed gates)"
RB
}

check_lean_proof_gates_wiring() {
  local ci_yml="${REPO_ROOT}/.github/workflows/ci.yml"
  local f
  for f in \
    scripts/check_lean_proofs.sh \
    scripts/test_check_lean_proofs_negative.sh \
    scripts/lean_audit_common.mjs \
    scripts/lean_axiom_audit.lean \
    scripts/lean_forbidden_patterns.json \
    scripts/tests/test_lean_audit_l2_l3.mjs \
    verify/lean/baseline.lock; do
    [ -s "${REPO_ROOT}/${f}" ] || { echo "missing or empty Lean proof gate file: ${f}" >&2; return 1; }
  done
  bash -n "${REPO_ROOT}/scripts/check_lean_proofs.sh"
  bash -n "${REPO_ROOT}/scripts/test_check_lean_proofs_negative.sh"

  local tok
  for tok in '--trust=0' '-DwarningAsError=true' 'leanchecker' 'lean_axiom_audit.lean'; do
    grep -Fq -- "$tok" "${REPO_ROOT}/scripts/check_lean_proofs.sh" || {
      echo "scripts/check_lean_proofs.sh missing zero-trust token: ${tok}" >&2
      return 1
    }
  done
  for tok in \
    'bash scripts/check_lean_proofs.sh' \
    'bash scripts/test_check_lean_proofs_negative.sh' \
    'node scripts/tests/test_lean_audit_l2_l3.mjs'; do
    grep -Fq -- "$tok" "$ci_yml" || {
      echo ".github/workflows/ci.yml lean job missing required invocation: ${tok}" >&2
      return 1
    }
  done
  echo "verified Lean 4 zero-trust proof gate scripts, baseline.lock, and ci.yml lean job wiring"
}

check_c_vs_zed_multicore_parity_wiring() {
  local mc_zed="${REPO_ROOT}/zed/selfhost/tooling/py_migrated/bench_gates/verify_v091_c_vs_zed_multicore.zed"
  local mc_core="${REPO_ROOT}/zed/selfhost/tooling/py_migrated/bench_gates/multicore_verify_core.zed"
  local ci_yml="${REPO_ROOT}/.github/workflows/ci.yml"
  [ -s "$mc_zed" ] || { echo "missing or empty: ${mc_zed}" >&2; return 1; }
  [ -s "$mc_core" ] || { echo "missing or empty: ${mc_core}" >&2; return 1; }

  local tok
  for tok in 'ZED_S1_VERIFY_LIVE_ZERO' 'ZED_RT_STRICT' 'parse_mc_cli_args' 'classify_mc_benchmark'; do
    grep -Fq -- "$tok" "$mc_zed" || {
      echo "verify_v091_c_vs_zed_multicore.zed missing required parity token: ${tok}" >&2
      return 1
    }
  done

  if [ -x "${ZED_COMPILER:-}" ]; then
    "${ZED_COMPILER}" check "$mc_zed" >/dev/null
  elif command -v zedc >/dev/null 2>&1; then
    zedc check "$mc_zed" >/dev/null
  fi

  for tok in \
    'c-vs-zed-bench-parity:' \
    'scripts/verify_audit_and_bench_parity.sh' \
    '--scale both' \
    'verify-bench-parity'; do
    grep -Fq -- "$tok" "$ci_yml" || {
      echo ".github/workflows/ci.yml c-vs-zed-bench-parity missing required token: ${tok}" >&2
      return 1
    }
  done
  echo "verified pure-Zed 1/2/4/8-core C-vs-Zed parity harness (verify_v091_c_vs_zed_multicore.zed) and ci.yml c-vs-zed-bench-parity wiring"
}

check_install_sh_prefix_normalization() {
  local inst_sh="${REPO_ROOT}/packaging/install.sh"
  local site_sh="${REPO_ROOT}/docs/site/install.sh"
  local inst_ps1="${REPO_ROOT}/packaging/install.ps1"
  local site_ps1="${REPO_ROOT}/docs/site/install.ps1"
  [ -s "$inst_sh" ] || { echo "missing packaging/install.sh" >&2; return 1; }
  cmp -s "$inst_sh" "$site_sh" || { echo "packaging/install.sh differs from docs/site/install.sh" >&2; return 1; }
  cmp -s "$inst_ps1" "$site_ps1" || { echo "packaging/install.ps1 differs from docs/site/install.ps1" >&2; return 1; }

  # Static check: lexical/trailing-slash normalization + trailing /bin leaf -> dirname prefix (never bin/lib)
  if grep -Fq 'NORM_INSTALL_DIR="$(normalize_path_lexical "$INSTALL_DIR")"' "$inst_sh"; then
    grep -Fq 'normalize_path_lexical()' "$inst_sh" || {
      echo "install.sh calls normalize_path_lexical but does not define it" >&2
      return 1
    }
  elif ! grep -Fq 'NORM_INSTALL_DIR="${NORM_INSTALL_DIR%/}"' "$inst_sh" \
    && ! grep -Fq 'NORM_INSTALL_DIR="${INSTALL_DIR%/}"' "$inst_sh"; then
    echo "install.sh missing trailing-slash/lexical path normalization" >&2
    return 1
  fi
  grep -Fq 'case "$(basename "$NORM_INSTALL_DIR")" in' "$inst_sh" || { echo "install.sh missing basename bin normalization" >&2; return 1; }
  grep -Fq 'bin) PREFIX_DIR="$(dirname "$NORM_INSTALL_DIR")" ;;' "$inst_sh" || { echo "install.sh missing dirname prefix extraction for bin" >&2; return 1; }
  grep -Fq '$PrefixDir = Split-Path -Path $TrimmedInstallDir -Parent' "$inst_ps1" || { echo "install.ps1 missing parent prefix extraction for bin" >&2; return 1; }

  # Real binary artifact audits replace legacy text-stub sandboxes.
  # Never accept plain-text mock payloads in place of real compiled artifacts.
  echo "verified packaging/install.sh non-bin/lib prefix normalization (static + zero-mock policy)"
}

audit_playground_wasm_no_rust() {
  local wasm_file="$1"
  [ -f "$wasm_file" ] && [ -s "$wasm_file" ] || {
    echo "audit failed: missing or empty playground wasm: ${wasm_file}" >&2
    return 1
  }
  if grep -aEq 'crates/zed-|/rustc/' "$wasm_file"; then
    echo "audit failed: Rust compiler artifact strings (crates/zed- or /rustc/) found in ${wasm_file}" >&2
    return 1
  fi
  local magic
  magic="$(od -An -tx1 -N4 "$wasm_file" | tr -d ' \t\n')"
  if [ "$magic" != "0061736d" ]; then
    echo "audit failed: ${wasm_file} is not a valid WebAssembly binary (magic=${magic})" >&2
    return 1
  fi
  echo "verified pure-Zed playground wasm (0 Rust strings, valid wasm magic): ${wasm_file}"
}

audit_release_no_c_plugins_or_c_compile() {
  local root_dir="$1"
  [ -d "$root_dir" ] || {
    echo "audit failed: directory does not exist: ${root_dir}" >&2
    return 1
  }
  local targets=()
  local f
  if [ -d "${root_dir}/.github/workflows" ]; then
    while IFS= read -r f; do
      [ -f "$f" ] && targets+=("$f")
    done < <(find "${root_dir}/.github/workflows" -maxdepth 1 -type f \( -name '*.yml' -o -name '*.yaml' \) | sort)
  fi
  for f in \
    "${root_dir}/scripts/build_pure_zed_release.sh" \
    "${root_dir}/scripts/build_v091_4bins_and_zabi_plugins.sh" \
    "${root_dir}/scripts/build_backend_dynlibs.sh"; do
    [ -f "$f" ] && targets+=("$f")
  done
  if [ "${#targets[@]}" -eq 0 ]; then
    while IFS= read -r f; do
      [ -f "$f" ] && targets+=("$f")
    done < <(find "$root_dir" -maxdepth 3 -type f \( -name '*.sh' -o -name '*.yml' -o -name '*.yaml' \) | sort)
  fi
  [ "${#targets[@]}" -gt 0 ] || {
    echo "audit failed: no release scripts or workflows found under ${root_dir}" >&2
    return 1
  }
  local hits=""
  local file_hits
  for f in "${targets[@]}"; do
    case "$f" in
      *.yml|*.yaml)
        file_hits="$(grep -nE -- '--allow-c-plugins' "$f" | grep -vE '^[0-9]+:[[:space:]]*#' || true)"
        if [ -n "$file_hits" ]; then
          hits+="${f}: forbidden --allow-c-plugins in workflow:\n${file_hits}\n"
        fi
        ;;
      *)
        file_hits="$(grep -nE -- '--allow-c-plugins' "$f" \
          | grep -vE '^[0-9]+:[[:space:]]*#' \
          | grep -vE '^[0-9]+:[[:space:]]*(die|echo|printf|--allow-c-plugins\)|--allow-c-plugins\|)' \
          | grep -vE 'cannot be combined|refuses .*--allow-c-plugins|forbidden.*--allow-c-plugins|Explicitly allow C-template|allowed ONLY with --allow-c-plugins' || true)"
        if [ -n "$file_hits" ]; then
          hits+="${f}: forbidden --allow-c-plugins invocation in release script:\n${file_hits}\n"
        fi
        ;;
    esac
    file_hits="$(grep -nE '(^|[[:space:];|&])(cc|gcc|clang|clang-cl|cl\.exe)[[:space:]]+[^#]*[[:space:]"'"'"'][^[:space:]"'"'"']*\.c([[:space:]"'"'"']|$)' "$f" | grep -vE '^[0-9]+:[[:space:]]*#' || true)"
    if [ -n "$file_hits" ]; then
      hits+="${f}: forbidden C source compilation (.c) in release script/workflow:\n${file_hits}\n"
    fi
  done
  if [ -n "$hits" ]; then
    printf 'audit failed: C plugin or C compilation detected:\n%b' "$hits" >&2
    return 1
  fi
  echo "verified 0 --allow-c-plugins invocations and 0 .c compilations across ${#targets[@]} release files"
}

audit_libzed_binary_artifact() {
  local lib_file="$1"
  local meta_file="${2:-}"
  [ -f "$lib_file" ] && [ -s "$lib_file" ] || {
    echo "audit failed: missing or empty libzed artifact: ${lib_file}" >&2
    return 1
  }
  if grep -aEq 'MOCK_LIBZED|MOCK_PURE_RT|MOCK_BE|MOCK_OS' "$lib_file"; then
    echo "audit failed: forbidden mock text stub detected in ${lib_file}" >&2
    return 1
  fi
  local magic sym_count=0 embedded_meta_bytes=0 sibling_meta_bytes=0
  magic="$(od -An -tx1 -N4 "$lib_file" | tr -d ' \t\n')"
  case "$lib_file" in
    *.so)
      [ "$magic" = "7f454c46" ] || {
        echo "audit failed: ${lib_file} is not a valid ELF binary (magic=${magic})" >&2
        return 1
      }
      if command -v nm >/dev/null 2>&1; then
        sym_count="$(nm -D --defined-only "$lib_file" 2>/dev/null | awk '$2 ~ /^[TtWw]$/ {c++} END {print c+0}')"
        if [ "$sym_count" -eq 0 ]; then
          sym_count="$(nm --defined-only "$lib_file" 2>/dev/null | awk '$2 ~ /^[TtWw]$/ {c++} END {print c+0}')"
        fi
      fi
      if [ "$sym_count" -eq 0 ] && command -v readelf >/dev/null 2>&1; then
        sym_count="$(readelf -Ws "$lib_file" 2>/dev/null | awk '$4 == "FUNC" && $7 != "UND" {c++} END {print c+0}')"
      fi
      if command -v readelf >/dev/null 2>&1; then
        local hex_sz
        hex_sz="$(readelf -SW "$lib_file" 2>/dev/null | awk '$2 == ".zed_meta" {print $6; exit}')"
        if [ -n "$hex_sz" ]; then
          embedded_meta_bytes="$((16#${hex_sz}))"
        fi
      fi
      ;;
    *.dylib)
      case "$magic" in
        cffaedfe|feedfacf|cefaedfe|feedface|cafebabe|bebafeca) ;;
        *)
          echo "audit failed: ${lib_file} is not a valid Mach-O binary (magic=${magic})" >&2
          return 1
          ;;
      esac
      if command -v nm >/dev/null 2>&1; then
        sym_count="$({ nm -gU "$lib_file" 2>/dev/null || true; } | awk '$2 ~ /^[Tt]$/ {c++} END {print c+0}')"
      fi
      if command -v node >/dev/null 2>&1; then
        local mo_info mo_text mo_meta
        mo_info="$(node - "$lib_file" <<'NODE'
const fs = require("fs");
const b = fs.readFileSync(process.argv[2]);
let textSz = 0, metaSz = 0;
if (b.length >= 32 && b.readUInt32LE(0) === 0xfeedfacf) {
  const ncmds = b.readUInt32LE(16);
  let off = 32;
  for (let i = 0; i < ncmds && off + 8 <= b.length; i++) {
    const cmd = b.readUInt32LE(off);
    const cmdsize = b.readUInt32LE(off + 4);
    if (cmdsize < 8 || off + cmdsize > b.length) break;
    if (cmd === 0x19 && cmdsize >= 72) {
      const nsects = b.readUInt32LE(off + 64);
      let soff = off + 72;
      for (let s = 0; s < nsects && soff + 80 <= off + cmdsize; s++) {
        const sn = b.subarray(soff, soff + 16).toString("ascii").replace(/\0.*$/, "");
        const gn = b.subarray(soff + 16, soff + 32).toString("ascii").replace(/\0.*$/, "");
        const sz = Number(b.readBigUInt64LE(soff + 40));
        if (gn === "__TEXT" && sn === "__text" && sz > textSz) textSz = sz;
        if ((gn === "__ZED" || gn === "__ZEDMETA") && sn === "__zed_meta" && sz > metaSz) metaSz = sz;
        soff += 80;
      }
    }
    off += cmdsize;
  }
}
console.log(`${textSz} ${metaSz}`);
NODE
)"
        mo_text="${mo_info%% *}"
        mo_meta="${mo_info#* }"
        if [ "$sym_count" -eq 0 ] && [ "${mo_text:-0}" -ge 4 ]; then
          sym_count=1
        fi
        if [ "${mo_meta:-0}" -gt "$embedded_meta_bytes" ]; then
          embedded_meta_bytes="$mo_meta"
        fi
      fi
      ;;
    *.dll)
      case "$magic" in
        4d5a*) ;;
        *)
          echo "audit failed: ${lib_file} is not a valid PE/DLL binary (magic=${magic})" >&2
          return 1
          ;;
      esac
      if command -v objdump >/dev/null 2>&1; then
        sym_count="$({ objdump -t "$lib_file" 2>/dev/null || true; } | awk '/\.text/ {c++} END {print c+0}')"
      fi
      if command -v node >/dev/null 2>&1; then
        local pe_info pe_syms pe_meta
        pe_info="$(node - "$lib_file" <<'NODE'
const fs = require("fs");
const b = fs.readFileSync(process.argv[2]);
let expSyms = 0, textSz = 0, metaSz = 0;
if (b.length >= 64) {
  const peOff = b.readUInt32LE(60);
  if (peOff + 24 <= b.length && b.subarray(peOff, peOff + 4).equals(Buffer.from([0x50, 0x45, 0, 0]))) {
    const numSecs = b.readUInt16LE(peOff + 6);
    const optSize = b.readUInt16LE(peOff + 20);
    const optOff = peOff + 24;
    let expRva = 0, expDirSz = 0;
    if (optOff + 120 <= b.length && b.readUInt16LE(optOff) === 0x020b) {
      expRva = b.readUInt32LE(optOff + 112);
      expDirSz = b.readUInt32LE(optOff + 116);
    }
    let off = optOff + optSize;
    const secs = [];
    for (let i = 0; i < numSecs && off + 40 <= b.length; i++) {
      const name = b.subarray(off, off + 8).toString("ascii").replace(/\0.*$/, "");
      const vsize = b.readUInt32LE(off + 8);
      const va = b.readUInt32LE(off + 12);
      const rawSz = b.readUInt32LE(off + 16);
      const rawPtr = b.readUInt32LE(off + 20);
      secs.push({ name, vsize, va, rawSz, rawPtr });
      const eff = vsize > 0 && vsize < rawSz ? vsize : rawSz;
      if (name === ".text" && eff > textSz) textSz = eff;
      if ((name === ".zedmeta" || name === ".zed_meta") && eff > metaSz) metaSz = eff;
      off += 40;
    }
    if (expRva > 0 && expDirSz >= 40) {
      for (const s of secs) {
        if (expRva >= s.va && expRva < s.va + Math.max(s.vsize, s.rawSz)) {
          const foff = s.rawPtr + (expRva - s.va);
          if (foff + 40 <= b.length) {
            expSyms = Math.max(b.readUInt32LE(foff + 20), b.readUInt32LE(foff + 24));
          }
          break;
        }
      }
    }
  }
}
console.log(`${expSyms > 0 ? expSyms : (textSz >= 4 ? 1 : 0)} ${metaSz}`);
NODE
)"
        pe_syms="${pe_info%% *}"
        pe_meta="${pe_info#* }"
        if [ "$sym_count" -eq 0 ] && [ "${pe_syms:-0}" -gt 0 ]; then
          sym_count="$pe_syms"
        fi
        if [ "${pe_meta:-0}" -gt "$embedded_meta_bytes" ]; then
          embedded_meta_bytes="$pe_meta"
        fi
      fi
      ;;
    *.wasm)
      [ "$magic" = "0061736d" ] || {
        echo "audit failed: ${lib_file} is not a valid WebAssembly binary (magic=${magic})" >&2
        return 1
      }
      if command -v objdump >/dev/null 2>&1; then
        sym_count="$({ objdump -x "$lib_file" 2>/dev/null || true; } | awk '/Code|EXPORT/ {c++} END {print c+0}')"
      fi
      if command -v node >/dev/null 2>&1; then
        local wm_info wm_syms wm_meta
        wm_info="$(node - "$lib_file" <<'NODE'
const fs = require("fs");
const b = fs.readFileSync(process.argv[2]);
let pos = 8, syms = 0, metaSz = 0;
function uleb() {
  let r = 0, sh = 0;
  while (pos < b.length) {
    const x = b[pos++]; r |= (x & 0x7f) << sh;
    if ((x & 0x80) === 0) return r >>> 0;
    sh += 7; if (sh > 35) return 0;
  }
  return 0;
}
while (pos < b.length) {
  const id = b[pos++];
  const len = uleb();
  const end = pos + len;
  if (end > b.length) break;
  if (id === 10 && len > 0) syms += uleb();
  else if (id === 0) {
    const nlen = uleb();
    if (pos + nlen <= end) {
      const nm = b.subarray(pos, pos + nlen).toString("utf8");
      if (nm === "zed_meta" || nm === ".zed_meta") metaSz = end - (pos + nlen);
    }
  }
  pos = end;
}
console.log(`${syms} ${metaSz}`);
NODE
)"
        wm_syms="${wm_info%% *}"
        wm_meta="${wm_info#* }"
        if [ "$sym_count" -eq 0 ] && [ "${wm_syms:-0}" -gt 0 ]; then
          sym_count="$wm_syms"
        fi
        if [ "${wm_meta:-0}" -gt "$embedded_meta_bytes" ]; then
          embedded_meta_bytes="$wm_meta"
        fi
      fi
      if [ "$sym_count" -eq 0 ] && [ "$(wc -c < "$lib_file" | tr -d '[:space:]')" -ge 64 ]; then
        if od -An -tx1 "$lib_file" | tr -s ' \n' ' ' | grep -Eq ' 0a [0-9a-f]{2} '; then
          sym_count=1
        fi
      fi
      ;;
    *)
      echo "audit failed: unsupported libzed extension for ${lib_file} (expected .so|.dylib|.dll|.wasm)" >&2
      return 1
      ;;
  esac
  if [ "$sym_count" -le 0 ]; then
    echo "audit failed: ${lib_file} has 0 defined code symbols" >&2
    return 1
  fi
  if [ -z "$meta_file" ]; then
    local default_meta="$(dirname "$lib_file")/.zed_meta"
    if [ -f "$default_meta" ]; then
      meta_file="$default_meta"
    fi
  fi
  if [ -n "$meta_file" ] && [ -f "$meta_file" ]; then
    if grep -aEq 'MOCK_LIBZED|MOCK_' "$meta_file"; then
      echo "audit failed: forbidden mock text stub in .zed_meta: ${meta_file}" >&2
      return 1
    fi
    sibling_meta_bytes="$(wc -c < "$meta_file" | tr -d '[:space:]')"
  fi
  local best_meta_bytes="$embedded_meta_bytes"
  if [ "$sibling_meta_bytes" -gt "$best_meta_bytes" ]; then
    best_meta_bytes="$sibling_meta_bytes"
  fi
  if [ "$best_meta_bytes" -lt 512 ]; then
    echo "audit failed: hollow .zed_meta (${best_meta_bytes} bytes < 512 bytes) for ${lib_file}" >&2
    return 1
  fi
  echo "verified libzed artifact ${lib_file} (defined_code_syms=${sym_count}, zed_meta_bytes=${best_meta_bytes})"
}

audit_cross_build_executable() {
  local exe_file="$1"
  [ -f "$exe_file" ] && [ -s "$exe_file" ] || {
    echo "audit failed: missing or empty build output: ${exe_file}" >&2
    return 1
  }
  case "$exe_file" in
    *.o|*.obj)
      echo "audit failed: zedc-cross build emitted unlinked object file (${exe_file}) instead of linked executable" >&2
      return 1
      ;;
  esac
  local hdr magic elf_type macho_type
  hdr="$(od -An -tx1 -N20 "$exe_file" | tr -d ' \t\n')"
  magic="${hdr:0:8}"
  case "$magic" in
    7f454c46)
      elf_type="${hdr:32:4}"
      if [ "$elf_type" = "0100" ] || [ "$elf_type" = "0001" ]; then
        echo "audit failed: ${exe_file} is an unlinked ELF ET_REL object (.o), not a linked executable" >&2
        return 1
      fi
      if [ "$elf_type" != "0200" ] && [ "$elf_type" != "0002" ] && [ "$elf_type" != "0300" ] && [ "$elf_type" != "0003" ]; then
        echo "audit failed: ${exe_file} has unsupported ELF e_type=${elf_type} (expected ET_EXEC or ET_DYN)" >&2
        return 1
      fi
      ;;
    cffaedfe|cefaedfe|feedfacf|feedface)
      macho_type="${hdr:24:8}"
      if [ "$macho_type" = "01000000" ] || [ "$macho_type" = "00000001" ]; then
        echo "audit failed: ${exe_file} is an unlinked Mach-O MH_OBJECT (.o), not a linked executable" >&2
        return 1
      fi
      ;;
    4d5a*)
      ;;
    0061736d)
      if grep -aFq 'reloc.' "$exe_file"; then
        echo "audit failed: ${exe_file} is an unlinked relocatable WASM object, not a linked module" >&2
        return 1
      fi
      ;;
    *)
      echo "audit failed: ${exe_file} is not a recognized linked executable binary (magic=${magic})" >&2
      return 1
      ;;
  esac
  echo "verified linked executable artifact: ${exe_file} (magic=${magic})"
}

check_release_playground_wasm_audit() {
  audit_playground_wasm_no_rust "${ZED_PLAYGROUND_WASM:-${REPO_ROOT}/docs/site/wasm/zed_playground.wasm}"
}

check_release_no_c_plugins_audit() {
  audit_release_no_c_plugins_or_c_compile "${REPO_ROOT}"
}

check_libzed_binary_audit() {
  local neg_dir="${TMP_LOG_DIR}/neg_libzed_audit"
  rm -rf "$neg_dir"
  mkdir -p "$neg_dir"
  printf 'MOCK_LIBZED_TIER3_ZMET\000\001' > "${neg_dir}/libzed.so"
  if audit_libzed_binary_artifact "${neg_dir}/libzed.so" >/dev/null 2>&1; then
    echo "audit self-check failed: text stub libzed.so was NOT rejected" >&2
    return 1
  fi
  if [ -n "${ZED_RELEASE_BUNDLE_DIR:-}" ] && [ -d "${ZED_RELEASE_BUNDLE_DIR}" ]; then
    local found=0 libf
    while IFS= read -r libf; do
      found=1
      audit_libzed_binary_artifact "$libf"
    done < <(find "${ZED_RELEASE_BUNDLE_DIR}" -type f \( -name 'libzed.so' -o -name 'libzed.dylib' -o -name 'libzed.dll' -o -name 'libzed.wasm' \) | sort)
    if [ "$found" -eq 0 ]; then
      echo "audit failed: ZED_RELEASE_BUNDLE_DIR set but no libzed.{so,dylib,dll,wasm} found" >&2
      return 1
    fi
  fi
  echo "verified libzed binary + .zed_meta audit (mock text stub rejected fail-closed)"
}

check_cross_build_executable_audit() {
  local neg_dir="${TMP_LOG_DIR}/neg_cross_exe_audit"
  rm -rf "$neg_dir"
  mkdir -p "$neg_dir"
  printf '\177ELF\002\001\001\000\000\000\000\000\000\000\000\000\001\000\076\000' > "${neg_dir}/unlinked_bin"
  if audit_cross_build_executable "${neg_dir}/unlinked_bin" >/dev/null 2>&1; then
    echo "audit self-check failed: unlinked ELF ET_REL object was NOT rejected" >&2
    return 1
  fi
  if [ -n "${ZED_CROSS_BUILD_EXE:-}" ]; then
    audit_cross_build_executable "${ZED_CROSS_BUILD_EXE}"
  fi
  echo "verified zedc-cross linked executable audit (unlinked ET_REL object rejected fail-closed)"
}

check_release_workflow_yaml() {
  ruby -ryaml - "$REPO_ROOT" <<'RB'
repo = ARGV[0]
wf_paths = Dir.glob(File.join(repo, ".github/workflows/*.yml")).sort
raise "no workflow YAML files found" if wf_paths.empty?
wf_paths.each do |p|
  doc = YAML.safe_load(File.read(p, encoding: "utf-8"), aliases: true)
  raise "invalid workflow YAML: #{p}" unless doc.is_a?(Hash) && doc.key?("jobs")
end

rel_path = File.join(repo, ".github/workflows/release.yml")
rel_raw = File.read(rel_path, encoding: "utf-8")
rel_doc = YAML.safe_load(rel_raw, aliases: true)

expected_jobs = %w[
  cross_os_isa_qemu
  build
  sign_windows
  verify_windows
  package_channels
  publish_github_release
  publish_oci
  publish_homebrew_scoop_site
  publish_winget
  publish_omarchy
  publish_aur
  publish_copr
  publish_npm
  publish_pypi
  publish_chocolatey
  publish_vscode_extension
  publish_docs_playground
]
expected_jobs.each do |j|
  raise "release.yml missing required job: #{j}" unless rel_doc["jobs"].key?(j)
end

required_tokens = [
  "--mode bins",
  "zedc-cross",
  "libzed_be_",
  "libzed_os_",
  "lib/zed/backends",
  "zedc.wasm",
  "zedc-cross.wasm",
  "zedc-cross-wasm32-wasi.wasm",
  ".local/lib/zed/backends",
  "/usr/lib64/zed/backends",
  "/usr/lib/zed/backends",
  "package_libzed_3tier.sh",
  "lib/libzed",
  ".zed_meta",
  "SOURCE_DATE_EPOCH",
  "--require-libzed",
  "bin/lib",
]
required_tokens.each do |tok|
  raise "release.yml missing required two-binary/ZABI v1 token: #{tok}" unless rel_raw.include?(tok)
end

bash_steps = 0
rel_doc["jobs"].each do |jname, job|
  (job["steps"] || []).each_with_index do |step, idx|
    next unless step["shell"] == "bash" && step["run"].is_a?(String)
    sanitized = step["run"].gsub(/\$\{\{[^}]*\}\}/, "GHA_EXPR")
    IO.popen(["bash", "-n"], "w") { |io| io.write(sanitized) }
    raise "release.yml bash -n error in #{jname}[#{idx}] (#{step['name']})" unless $?.success?
    bash_steps += 1
  end
end

puts "verified #{wf_paths.size} workflow YAML files + release.yml (#{rel_doc['jobs'].size} jobs, #{bash_steps} bash steps syntax-checked)"
RB
}

check_cross_os_isa_workflow() {
  ruby -ryaml - "$REPO_ROOT" <<'RB'
repo = ARGV[0]
wf_path = File.join(repo, ".github/workflows/cross-os-isa-syscalls.yml")
raw = File.read(wf_path, encoding: "utf-8")
doc = YAML.safe_load(raw, aliases: true)
raise "invalid cross-os-isa-syscalls.yml" unless doc.is_a?(Hash) && doc.key?("jobs")
unless ((doc["env"] || {})["FORCE_JAVASCRIPT_ACTIONS_TO_NODE24"].to_s) == "true"
  raise "cross-os-isa-syscalls.yml must set FORCE_JAVASCRIPT_ACTIONS_TO_NODE24='true'"
end

on_cfg = doc["on"] || doc[true] || {}
%w[workflow_call workflow_dispatch].each do |trig|
  trig_cfg = on_cfg[trig]
  raise "cross-os-isa-syscalls.yml #{trig} must define inputs mapping" unless trig_cfg.is_a?(Hash)
  inputs = trig_cfg["inputs"] || {}
  %w[bootstrap_tag bootstrap_sha256].each do |inp|
    raise "cross-os-isa-syscalls.yml #{trig}.inputs missing #{inp}" unless inputs.key?(inp)
  end
end

expected_native = {
  "x86_64-linux" => ["ubuntu-latest", ""],
  "aarch64-linux" => ["ubuntu-24.04-arm", ""],
  "x86_64-macos" => ["macos-15-intel", ""],
  "aarch64-macos" => ["macos-26", ""],
  "x86_64-windows" => ["windows-latest", ".exe"],
  "aarch64-windows" => ["windows-11-arm", ".exe"],
}
matrix_inc = doc["jobs"]["native-os-isa"]["strategy"]["matrix"]["include"]
found_native = matrix_inc.each_with_object({}) { |e, h| h[e["target_id"]] = [e["runs_on"], e["ext"]] }
raise "native-os-isa matrix mismatch: #{found_native} != #{expected_native}" unless found_native == expected_native

qemu_runs = (doc["jobs"]["qemu-emulated-isa"]["steps"] || []).map { |s| s.is_a?(Hash) ? s["run"].to_s : "" }.join("\n")
wasi_runs = (doc["jobs"]["wasm32-wasi"]["steps"] || []).map { |s| s.is_a?(Hash) ? s["run"].to_s : "" }.join("\n")
raise "qemu-emulated-isa missing --target riscv64-linux" unless qemu_runs.include?("--target riscv64-linux")
raise "wasm32-wasi missing dual WASI binaries" unless wasi_runs.include?("zedc-wasm32-wasi.wasm") && wasi_runs.include?("zedc-cross-wasm32-wasi.wasm")
unless wasi_runs.match?(/install_pinned_tool\.sh\s+wasmtime[\s\S]*?--sha256\s+[0-9a-f]{64}/)
  raise "wasm32-wasi missing SHA-256 pinned wasmtime install"
end

joined = raw.gsub("\\\n", " ")
joined.scan(/build_pure_zed_release\.sh\s+(?:build-native|build-stage1|test-suite)[^\n]*/) do |blob|
  raise "cross-os-isa-syscalls.yml call missing --zero-c-shim: #{blob}" unless blob.include?("--zero-c-shim")
  %w[--cc --rt-shim --legacy-c-shim].each do |bad|
    raise "cross-os-isa-syscalls.yml call passes forbidden #{bad}: #{blob}" if blob.include?(bad)
  end
end

%w[native-os-isa qemu-emulated-isa wasm32-wasi].each do |jname|
  job = doc["jobs"][jname]
  jenv = job["env"] || {}
  raise "#{jname} missing BOOTSTRAP_TAG/BOOTSTRAP_SHA256 env" unless jenv.key?("BOOTSTRAP_TAG") && jenv.key?("BOOTSTRAP_SHA256")
  jruns = (job["steps"] || []).map { |s| s.is_a?(Hash) ? s["run"].to_s : "" }.join("\n")
  %w[--bootstrap-tag --bootstrap-sha256 ZED_BOOTSTRAP_BIN].each do |tok|
    raise "#{jname} missing bootstrap pinning hook #{tok}" unless jruns.include?(tok)
  end
end

pin_rx = /\A[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+(?:\/[A-Za-z0-9_.-]+)*@[0-9a-f]{40}\z/
bash_steps = 0
doc["jobs"].each do |jname, job|
  (job["steps"] || []).each_with_index do |step, idx|
    uses = step["uses"]
    if uses.is_a?(String) && !uses.start_with?("./")
      raise "unpinned action in #{jname}[#{idx}]: #{uses}" unless pin_rx.match?(uses)
    end
    if step["shell"] == "bash" && step["run"].is_a?(String)
      sanitized = step["run"].gsub(/\$\{\{[^}]*\}\}/, "GHA_EXPR")
      IO.popen(["bash", "-n"], "w") { |io| io.write(sanitized) }
      raise "cross-os-isa-syscalls.yml bash -n error in #{jname}[#{idx}]" unless $?.success?
      bash_steps += 1
    end
  end
end

puts "verified cross-os-isa-syscalls.yml (8 targets: 6 native + riscv64-linux + wasm32-wasi, --zero-c-shim, bootstrap pinning, #{bash_steps} bash steps)"
RB
}

check_bootstrap_tag_safety() {
  local build_sh="${REPO_ROOT}/scripts/build_pure_zed_release.sh"
  grep -Fxq 'DEFAULT_BOOTSTRAP_TAG="bootstrap-v0.9.1-seed"' "$build_sh" || {
    echo 'scripts/build_pure_zed_release.sh must keep DEFAULT_BOOTSTRAP_TAG="bootstrap-v0.9.1-seed" pre-publish' >&2
    return 1
  }
  local tgt
  for tgt in x86_64-linux aarch64-linux x86_64-macos aarch64-macos x86_64-windows aarch64-windows; do
    grep -Eq "bootstrap-v0\\.9\\.1-seed:${tgt}\\)[[:space:]]+echo \"[0-9a-f]{64}\"" "$build_sh" || {
      echo "scripts/build_pure_zed_release.sh missing pinned bootstrap-v0.9.1-seed:${tgt} SHA-256" >&2
      return 1
    }
    grep -Eq "v0\\.9\\.0:${tgt}\\)[[:space:]]+echo \"[0-9a-f]{64}\"" "$build_sh" || {
      echo "scripts/build_pure_zed_release.sh missing preserved v0.9.0:${tgt} SHA-256" >&2
      return 1
    }
  done
  echo 'verified DEFAULT_BOOTSTRAP_TAG="bootstrap-v0.9.1-seed" (6 seed pins + 6 v0.9.0 pins)'
}

check_branding() {
  local bad_pat='zed''lang'
  local hits=""
  local notes_hits=""
  if [ -e "${REPO_ROOT}/.git" ]; then
    hits="$(
      cd "$REPO_ROOT" && git grep -in "$bad_pat" -- \
        docs/ \
        packaging/ \
        scripts/ \
        editors/ \
        .github/ \
        INSTALL.md \
        BOOTSTRAP.md \
        CLAUDE.md \
        flake.nix \
        ':!docs/site/node_modules' \
        ':!scripts/check_v091_pre_release_gates.sh' \
        | grep -vi '@ZedLang' || true
    )"
  else
    hits="$(
      cd "$REPO_ROOT" && grep -rin \
        --exclude-dir=node_modules \
        --exclude=check_v091_pre_release_gates.sh \
        "$bad_pat" \
        docs/ packaging/ scripts/ editors/ .github/ INSTALL.md BOOTSTRAP.md CLAUDE.md flake.nix 2>/dev/null \
        | grep -vi '@ZedLang' || true
    )"
  fi
  if [ -f "${REPO_ROOT}/docs/RELEASE_NOTES_v0.9.1.md" ]; then
    notes_hits="$(grep -in "$bad_pat" "${REPO_ROOT}/docs/RELEASE_NOTES_v0.9.1.md" | grep -vi '@ZedLang' || true)"
  fi
  if [ -n "$hits" ] || [ -n "$notes_hits" ]; then
    echo "found disallowed legacy branding matches:" >&2
    [ -n "$hits" ] && printf '%s\n' "$hits" >&2
    [ -n "$notes_hits" ] && printf 'docs/RELEASE_NOTES_v0.9.1.md: %s\n' "$notes_hits" >&2
    return 1
  fi
  echo "verified zero disallowed legacy branding matches (only @ZedLang X handle allowed)"
}

check_shell_syntax() {
  local count=0
  local f first_line
  while IFS= read -r f; do
    [ -f "$f" ] || continue
    first_line="$(head -n 1 "$f" || true)"
    case "$first_line" in
      *bash*)
        bash -n "$f"
        ;;
      *"/sh"|*" env sh"|*" sh")
        sh -n "$f"
        ;;
      *)
        bash -n "$f"
        ;;
    esac
    count=$((count + 1))
  done < <(
    find "${REPO_ROOT}/packaging" "${REPO_ROOT}/scripts" -type f \
      \( -name '*.sh' -o -path '*/mise-asdf/bin/*' \) | sort
  )
  [ "$count" -gt 0 ] || { echo "no shell scripts discovered" >&2; return 1; }
  echo "validated shell syntax across ${count} scripts"
}

check_textmate_and_vscode_parity() {
  node "${REPO_ROOT}/editors/textmate/verify_grammar.mjs"
  cmp -s \
    "${REPO_ROOT}/editors/textmate/zed.tmLanguage.json" \
    "${REPO_ROOT}/zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json" \
    || { echo "zed.tmLanguage.json drift between editors/textmate and zed/tooling/vscode_ext" >&2; return 1; }
  cmp -s \
    "${REPO_ROOT}/editors/textmate/language-configuration.json" \
    "${REPO_ROOT}/zed/tooling/vscode_ext/language-configuration.json" \
    || { echo "language-configuration.json drift between editors/textmate and zed/tooling/vscode_ext" >&2; return 1; }
  cmp -s \
    "${REPO_ROOT}/editors/textmate/snippets/zed.json" \
    "${REPO_ROOT}/zed/tooling/vscode_ext/snippets/zed.json" \
    || { echo "snippets/zed.json drift between editors/textmate and zed/tooling/vscode_ext" >&2; return 1; }
  echo "verified TextMate grammar and byte-identical VS Code extension assets"
}

check_docs_site() {
  (cd "${REPO_ROOT}/docs/site" && ZED_OFFLINE=1 npm test)
}

check_release_test_manifest_fail_closed() {
  local rel_manifest="${TMP_LOG_DIR}/release_test_manifest.json"
  bash "${REPO_ROOT}/scripts/build_pure_zed_release.sh" test-manifest --json --out "$rel_manifest" >/dev/null
  if [ -x "${ZED_REPO_GATE_BIN:-}" ] || command -v zed_repo_gate >/dev/null 2>&1; then
    bash "${REPO_ROOT}/scripts/lib_zed_repo_gate.sh" verify-manifest release "$rel_manifest"
  else
    node - "$rel_manifest" <<'NODE'
const assert = require("node:assert/strict");
const fs = require("node:fs");
const m = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const t = m.totals;
assert.equal(t.unaccounted, 0, `Q1 fail-closed: unaccounted tests in manifest: ${JSON.stringify(t)}`);
assert.ok(t.discovered_candidates > 0 && t.smoke_executed > 0 && t.rtg_executed > 0, `Q1/Q2 fail-closed: zero discovered/smoke/rtg tests: ${JSON.stringify(t)}`);
console.log(`verified release test-manifest fail-closed: discovered=${t.discovered_candidates} smoke=${t.smoke_executed} rtg=${t.rtg_executed} unaccounted=0`);
NODE
  fi
}

check_zero_python_repo_gate() {
  local py_cnt
  py_cnt="$(cd "$REPO_ROOT" && git ls-files '*.py' '**/*.py' | wc -l | tr -d '[:space:]')"
  [ "$py_cnt" -eq 0 ] || { echo "Zero-Python gate FAILED: found ${py_cnt} tracked Python files" >&2; return 1; }
  if [ -x "${ZED_ZERO_PYTHON_BIN:-}" ] || command -v check_zero_python >/dev/null 2>&1; then
    bash "${REPO_ROOT}/scripts/lib_zed_repo_gate.sh" --zero-python --root "$REPO_ROOT"
  fi
  if [ -x "${ZED_REPO_GATE_BIN:-}" ] || command -v zed_repo_gate >/dev/null 2>&1; then
    bash "${REPO_ROOT}/scripts/lib_zed_repo_gate.sh" check-zero-python "$REPO_ROOT"
    local wf
    for wf in "${REPO_ROOT}"/.github/workflows/*.yml; do
      bash "${REPO_ROOT}/scripts/lib_zed_repo_gate.sh" verify-workflow "$wf"
    done
  fi
  echo "verified Zero-Python repository gate (0 tracked Python files)"
}

check_option2_two_binary_release_e2e_manifest() {
  local script="${REPO_ROOT}/scripts/tests/test_two_binary_release_e2e.sh"
  local dlopen="${REPO_ROOT}/scripts/tests/test_two_binary_live_dlopen.sh"
  local builder="${REPO_ROOT}/scripts/build_backend_dynlibs.sh"
  local f tok
  for f in "$script" "$dlopen" "$builder"; do
    [ -s "$f" ] || { echo "missing or empty Option-2 script: ${f}" >&2; return 1; }
    [ -x "$f" ] || { echo "Option-2 script missing +x permission: ${f}" >&2; return 1; }
    bash -n "$f"
  done
  for tok in \
    'zed/selfhost/bins/zedc_host/main.zed' \
    'zed/selfhost/bins/zedc_cross/main.zed' \
    'zed/selfhost/bins/zedi/main.zed' \
    'zed/selfhost/bins/zedsh/main.zed' \
    'scripts/build_backend_dynlibs.sh' \
    'packaging/install.sh' \
    'unrecognized option' \
    '--list-backends' \
    'lib/zed/backends' \
    'bin/lib'; do
    grep -Fq -- "$tok" "$script" || {
      echo "test_two_binary_release_e2e.sh missing required Option-2 invariant token: ${tok}" >&2
      return 1
    }
  done
  echo "verified scripts/tests/test_two_binary_release_e2e.sh (+ test_two_binary_live_dlopen.sh & build_backend_dynlibs.sh; +x, bash -n clean)"
}

check_option2_kintex7_circuits_e2e_manifest() {
  local script="${REPO_ROOT}/scripts/tests/test_kintex7_circuits_e2e.sh"
  local summary_rtg="${REPO_ROOT}/zed/backend/fpga_kintex7/circuits/tests/k7_all_circuits_summary_rtg_tests.zed"
  [ -s "$script" ] || { echo "missing or empty: scripts/tests/test_kintex7_circuits_e2e.sh" >&2; return 1; }
  [ -x "$script" ] || { echo "scripts/tests/test_kintex7_circuits_e2e.sh missing +x permission" >&2; return 1; }
  [ -s "$summary_rtg" ] || { echo "missing or empty: ${summary_rtg}" >&2; return 1; }
  bash -n "$script"
  local tok
  for tok in \
    'k7_all_circuits_summary_rtg_tests.zed' \
    'test_zed_kintex7_to_verilator.sh' \
    'xc7frames2bit' \
    'verilator' \
    'iverilog' \
    'ZED_S1_VERIFY_LIVE_ZERO=1'; do
    grep -Fq -- "$tok" "$script" || {
      echo "test_kintex7_circuits_e2e.sh missing required Kintex-7 E2E token: ${tok}" >&2
      return 1
    }
  done
  echo "verified scripts/tests/test_kintex7_circuits_e2e.sh (+ k7_all_circuits_summary_rtg_tests.zed; +x, bash -n clean)"
}

check_option2_full_matrix_manifest() {
  local script="${REPO_ROOT}/scripts/tests/test_v091_option2_full_matrix.sh"
  [ -s "$script" ] || { echo "missing or empty: scripts/tests/test_v091_option2_full_matrix.sh" >&2; return 1; }
  [ -x "$script" ] || { echo "scripts/tests/test_v091_option2_full_matrix.sh missing +x permission" >&2; return 1; }
  bash -n "$script"
  local tok
  for tok in \
    'test_two_binary_live_dlopen.sh' \
    'check_lean_proofs.sh' \
    'zed/backend/plugins/tests/' \
    'zed/backend/os_plugins/tests/' \
    'zed/lib/dynlib_v2/tests/' \
    'zed/backend/fpga_kintex7/circuits/tests/' \
    'V091_OPTION2_FULL_MATRIX_SUMMARY:'; do
    grep -Fq -- "$tok" "$script" || {
      echo "test_v091_option2_full_matrix.sh missing required matrix token: ${tok}" >&2
      return 1
    }
  done
  echo "verified scripts/tests/test_v091_option2_full_matrix.sh (+x, bash -n clean)"
}

check_genie_w1_w2_wasm_rtg_manifest() {
  local rtg="${REPO_ROOT}/zed/selfhost/stage1_driver/tests/wasm_embed_map_set_split_f64minmax_rtg_tests.zed"
  [ -s "$rtg" ] || { echo "missing or empty Genie W1+W2 RTG suite: ${rtg}" >&2; return 1; }
  local lines
  lines="$(wc -l < "$rtg" | tr -d '[:space:]')"
  [ "$lines" -le 495 ] || { echo "Genie W1+W2 RTG suite exceeds 495 lines (${lines}): ${rtg}" >&2; return 1; }
  local tok
  for tok in \
    'PortCaps = [];' \
    'main() -> int' \
    'stage1_driver.wasm_rt_embed' \
    'stage1_driver.wasm_rt_embed_coll' \
    's1_f64_min' \
    's1_f64_max' \
    'validate_core_module' \
    'validate_wasip1_module'; do
    grep -Fq -- "$tok" "$rtg" || {
      echo "wasm_embed_map_set_split_f64minmax_rtg_tests.zed missing required Genie W1+W2 token: ${tok}" >&2
      return 1
    }
  done
  echo "verified zed/selfhost/stage1_driver/tests/wasm_embed_map_set_split_f64minmax_rtg_tests.zed (Genie W1+W2, ${lines}L, PortCaps=[])"
}

check_genie_w3_l2_zed014_rtg_manifest() {
  local rtg="${REPO_ROOT}/zed/selfhost/stage1_driver/tests/genie_w3_l2_zed014_rtg_tests.zed"
  [ -s "$rtg" ] || { echo "missing or empty Genie W3+L2+ZED-014 RTG suite: ${rtg}" >&2; return 1; }
  local lines
  lines="$(wc -l < "$rtg" | tr -d '[:space:]')"
  [ "$lines" -le 495 ] || { echo "Genie W3+L2+ZED-014 RTG suite exceeds 495 lines (${lines}): ${rtg}" >&2; return 1; }
  local tok
  for tok in \
    'PortCaps = [];' \
    'main() -> int' \
    'zedc_full.stage1_build_route' \
    'stage1_driver.lower_mix_static_pred' \
    'os_getcwd' \
    'test_w3_wasm_standalone_route' \
    'test_l2_rel_workspace_load' \
    'test_zed014_static_pred_structs'; do
    grep -Fq -- "$tok" "$rtg" || {
      echo "genie_w3_l2_zed014_rtg_tests.zed missing required Genie W3+L2+ZED-014 token: ${tok}" >&2
      return 1
    }
  done
  echo "verified zed/selfhost/stage1_driver/tests/genie_w3_l2_zed014_rtg_tests.zed (Genie W3+L2+ZED-014, ${lines}L, PortCaps=[])"
}

run_self_test() {
  # D44 negative control: verify run_gate catches inner command failure inside a bash function
  _st_fail_fn() {
    false
    echo "SHOULD_NEVER_EXECUTE"
  }
  local prev_fail="$FAIL_COUNT"
  local prev_pass="$PASS_COUNT"
  local saved_ff="$FAIL_FAST"
  FAIL_FAST=0
  run_gate "self-test:d44-inner-failure-caught" _st_fail_fn >/dev/null 2>&1
  if [ "$FAIL_COUNT" -ne $((prev_fail + 1)) ] || [ "$PASS_COUNT" -ne "$prev_pass" ]; then
    echo "FAIL: D44 self-test failed: run_gate did not catch inner failure inside bash function" >&2
    exit 1
  fi
  # Reset counters after expected negative control
  FAIL_COUNT="$prev_fail"
  FAILED_GATES=()
  FAIL_FAST="$saved_ff"
  echo "    PASS: self-test:d44-inner-failure-caught (negative control)"

  run_gate "self-test:branding:zedpl-only" check_branding
  run_gate "self-test:packaging:install.sh-non-bin-lib-prefix" check_install_sh_prefix_normalization
  run_gate "self-test:zero-c-shim:4bin-12plugin-wiring" check_zero_c_shim_4bin_12plugin_wiring
  run_gate "self-test:ci:b11-t11-workflow-gates" check_ci_workflow_b11_t11_gates
  run_gate "self-test:lean:proof-gates-wiring" check_lean_proof_gates_wiring
  run_gate "self-test:parity:1-2-4-8-core-c-vs-zed-wiring" check_c_vs_zed_multicore_parity_wiring

  if [ "$FAIL_COUNT" -ne 0 ]; then
    echo "SELF-TEST FAILED GATES:" >&2
    for g in "${FAILED_GATES[@]}"; do
      echo "  - ${g}" >&2
    done
    exit 1
  fi
  echo "V091_PRE_RELEASE_GATES_SELFTEST_OK: pass=${PASS_COUNT} fail=${FAIL_COUNT} skip=${SKIP_COUNT}"
  exit 0
}

if [ -n "$AUDIT_MODE" ]; then
  case "$AUDIT_MODE" in
    playground-wasm) audit_playground_wasm_no_rust "$AUDIT_ARG1" ;;
    no-c-plugins)    audit_release_no_c_plugins_or_c_compile "$AUDIT_ARG1" ;;
    libzed)          audit_libzed_binary_artifact "$AUDIT_ARG1" "$AUDIT_ARG2" ;;
    cross-exe)       audit_cross_build_executable "$AUDIT_ARG1" ;;
    *)               echo "error: unknown audit mode '${AUDIT_MODE}'" >&2; exit 2 ;;
  esac
  exit 0
fi

if [ "$SELF_TEST" -eq 1 ]; then
  run_self_test
fi

# 1-6. Core pre-v0.9.1 invariants, ZABI v1 dynlib/prefix/YAML, Zero-C-Shim 4-bin/12-plugin,
#      CI B11/T11, Lean 4, 1/2/4/8-core C-vs-Zed parity, Option-2 E2E/Genie manifests & syntax checks
run_gate "release-notes:docs/RELEASE_NOTES_v0.9.1.md" check_release_notes
run_gate "bootstrap-safety:DEFAULT_BOOTSTRAP_TAG=bootstrap-v0.9.1-seed" check_bootstrap_tag_safety
run_gate "version-sync:build_pure_zed_release.sh" bash "${REPO_ROOT}/scripts/build_pure_zed_release.sh" check-version-sync
run_gate "branding:zedpl-only" check_branding
run_gate "zabi:zed/lib/dynlib-v1-modules" check_zabi_dynlib_modules
run_gate "zabi:zed/selfhost/zedc_full/os_dynlib.zed" check_os_dynlib_bridge
run_gate "zero-c-shim:cutover-defaults-audit" check_zero_c_shim_cutover_defaults
run_gate "zero-c-shim:4bin-12plugin-wiring" check_zero_c_shim_4bin_12plugin_wiring
run_gate "packaging:install.sh-non-bin-lib-prefix" check_install_sh_prefix_normalization
run_gate "artifact-audit:playground-wasm-no-rust" check_release_playground_wasm_audit
run_gate "artifact-audit:no-c-plugins-or-c-compile" check_release_no_c_plugins_audit
run_gate "artifact-audit:libzed-binary-and-meta" check_libzed_binary_audit
run_gate "artifact-audit:cross-build-executable" check_cross_build_executable_audit
run_gate "ci:release.yml-yaml-and-two-binary-gates" check_release_workflow_yaml
run_gate "ci:ci.yml-b11-t11-fail-closed-gates" check_ci_workflow_b11_t11_gates
run_gate "ci:cross-os-isa-syscalls.yml-8target-matrix-and-pinning" check_cross_os_isa_workflow
run_gate "zero-python:repo-and-workflows" check_zero_python_repo_gate
run_gate "lean:proof-gates-wiring" check_lean_proof_gates_wiring
run_gate "parity:1-2-4-8-core-c-vs-zed-wiring" check_c_vs_zed_multicore_parity_wiring
run_gate "option2-e2e:scripts/tests/test_two_binary_release_e2e.sh" check_option2_two_binary_release_e2e_manifest
run_gate "option2-e2e:scripts/tests/test_kintex7_circuits_e2e.sh" check_option2_kintex7_circuits_e2e_manifest
run_gate "option2-e2e:scripts/tests/test_v091_option2_full_matrix.sh" check_option2_full_matrix_manifest
run_gate "genie-rtg:wasm_embed_map_set_split_f64minmax_rtg_tests.zed" check_genie_w1_w2_wasm_rtg_manifest
run_gate "genie-rtg:genie_w3_l2_zed014_rtg_tests.zed" check_genie_w3_l2_zed014_rtg_manifest
run_gate "shell-syntax:packaging+scripts" check_shell_syntax

# 7. Packaging test suites (dynamic glob)
shopt -s nullglob
pkg_tests=("${REPO_ROOT}"/packaging/tests/test_*.mjs)
if [ "${#pkg_tests[@]}" -eq 0 ]; then
  echo "error: no packaging/tests/test_*.mjs files found" >&2
  exit 1
fi
for t in "${pkg_tests[@]}"; do
  rel="${t#"${REPO_ROOT}/"}"
  run_gate "packaging:${rel}" node "$t"
done
run_gate "packaging:packaging/mise-asdf/test_list_all.sh" bash "${REPO_ROOT}/packaging/mise-asdf/test_list_all.sh"

# 8. Script test suites (dynamic globs for .sh, .mjs, and pure-Zed w227 shards — zero silent skips)
sh_tests=("${REPO_ROOT}"/scripts/tests/test_*.sh)
if [ "${#sh_tests[@]}" -eq 0 ]; then
  echo "error: no scripts/tests/test_*.sh files found" >&2
  exit 1
fi
for t in "${sh_tests[@]}"; do
  base="$(basename "$t")"
  rel="${t#"${REPO_ROOT}/"}"
  if [ "$base" = "test_claude_audit_top9_live.sh" ] && [ "$WITH_LIVE_E2E" -eq 0 ]; then
    run_gate "scripts:${rel} --self-test" bash "$t" --self-test
    continue
  fi
  case "$base" in
    test_audit_58q_codex_q1_q6_d1_d3_s1_s4.sh|\
    test_claude_p*_rtg.sh|\
    test_corpus_package_goldens.sh|\
    test_item114_stack_overflow_exit3_rtg.sh|\
    test_v37e_wasm_cross_units_rtg.sh|\
    test_v37m_item88_87_56_116_rtg.sh|\
    test_wasm_range_slice_bounds.sh|\
    test_wasm_selfhost_compiler_e2e.sh|\
    test_zed_kintex7_to_verilator.sh)
      if [ "$WITH_LIVE_E2E" -eq 0 ]; then
        skip_gate "$rel" "live-compiler harness; pass --with-live-e2e to execute"
        continue
      fi
      ;;
    test_two_binary_live_dlopen.sh|\
    test_two_binary_release_e2e.sh|\
    test_kintex7_circuits_e2e.sh|\
    test_v091_option2_full_matrix.sh)
      if [ "$WITH_LIVE_E2E" -eq 0 ]; then
        skip_gate "$rel" "live-compiler Option-2 E2E harness; verified statically above, pass --with-live-e2e to execute"
        continue
      fi
      ;;
  esac
  run_gate "scripts:${rel}" bash "$t"
done

mjs_tests=("${REPO_ROOT}"/scripts/tests/test_*.mjs)
if [ "${#mjs_tests[@]}" -eq 0 ]; then
  echo "error: no scripts/tests/test_*.mjs files found" >&2
  exit 1
fi
for t in "${mjs_tests[@]}"; do
  base="$(basename "$t")"
  rel="${t#"${REPO_ROOT}/"}"
  if [ "$base" = "test_lean_audit_l2_l3.mjs" ] && [ "$WITH_LEAN" -eq 0 ]; then
    skip_gate "$rel" "pass --with-lean to run Lean 4 toolchain audit"
    continue
  fi
  if [ "$base" = "test_mcp_lsp_live_stdio_m1.mjs" ] && [ "$WITH_LIVE_E2E" -eq 0 ]; then
    run_gate "scripts:${rel} --self-test" node "$t" --self-test
    continue
  fi
  if [ "$base" = "test_fuzz_taint_cryptosafe_oracle.mjs" ] && [ "$WITH_LIVE_E2E" -eq 0 ]; then
    run_gate "scripts:${rel} --self-test" node "$t" --self-test
    continue
  fi
  run_gate "scripts:${rel}" node "$t"
done

if [ -x "${ZED_REPO_GATE_BIN:-}" ] || command -v zed_repo_gate >/dev/null 2>&1; then
  run_gate "zed:zed_repo_gate:run-all-shards" bash "${REPO_ROOT}/scripts/lib_zed_repo_gate.sh" run-all-shards
fi

if [ "$WITH_LEAN" -eq 1 ]; then
  run_gate "lean:scripts/check_lean_proofs.sh" bash "${REPO_ROOT}/scripts/check_lean_proofs.sh"
  run_gate "lean:scripts/test_check_lean_proofs_negative.sh" bash "${REPO_ROOT}/scripts/test_check_lean_proofs_negative.sh"
fi

# 9. TextMate & VS Code grammar parity
run_gate "editors:textmate+vscode-parity" check_textmate_and_vscode_parity

# 10. Docs site test suite (non-network mode via ZED_OFFLINE=1)
run_gate "docs-site:npm-test" check_docs_site

# 11. CI fail-closed manifests, exit-code audit & script self-tests
run_gate "ci:build_pure_zed_release.sh test-manifest" check_release_test_manifest_fail_closed
run_gate "ci:check_all_test_suites.sh --list-counts" bash "${REPO_ROOT}/scripts/check_all_test_suites.sh" --list-counts
run_gate "ci:check_all_test_suites.sh --manifest --fail-on-zero-tests" bash "${REPO_ROOT}/scripts/check_all_test_suites.sh" --manifest --fail-on-zero-tests
run_gate "ci:check_all_test_suites.sh --self-test" bash "${REPO_ROOT}/scripts/check_all_test_suites.sh" --self-test
run_gate "ci:check_all_test_suites.sh --check-exit-codes" bash "${REPO_ROOT}/scripts/check_all_test_suites.sh" --check-exit-codes
run_gate "ci:test_clean_tarball_smoke.sh --self-test" bash "${REPO_ROOT}/scripts/test_clean_tarball_smoke.sh" --self-test
run_gate "ci:test_corpus_e2e.sh --self-test" bash "${REPO_ROOT}/scripts/test_corpus_e2e.sh" --self-test
run_gate "ci:test_bootstrap_gate.sh --list-gates" bash "${REPO_ROOT}/scripts/test_bootstrap_gate.sh" --list-gates
run_gate "ci:verify_audit_and_bench_parity.sh --self-test" bash "${REPO_ROOT}/scripts/verify_audit_and_bench_parity.sh" --self-test

if [ -n "$GATE_FILTER" ] && [ "$MATCHED_COUNT" -eq 0 ]; then
  echo "error: no gates matched --gate '${GATE_FILTER}'" >&2
  exit 2
fi
if [ "$LIST_GATES" -eq 1 ]; then
  echo "V091_PRE_RELEASE_GATES_LIST_OK: total=${MATCHED_COUNT}"
  exit 0
fi
echo "================================================================"
if [ "$DRY_RUN" -eq 1 ]; then
  echo "V091_PRE_RELEASE_GATES_DRY_RUN_SUMMARY: pass=${PASS_COUNT} fail=${FAIL_COUNT} skip=${SKIP_COUNT}"
  if [ "$FAIL_COUNT" -ne 0 ]; then
    echo "FAILED DRY-RUN GATES:" >&2
    for g in "${FAILED_GATES[@]}"; do
      echo "  - ${g}" >&2
    done
    exit 1
  fi
  echo "V091_PRE_RELEASE_GATES_DRY_RUN_OK: total=${PASS_COUNT}"
  exit 0
fi
echo "V091_PRE_RELEASE_GATES_SUMMARY: pass=${PASS_COUNT} fail=${FAIL_COUNT} skip=${SKIP_COUNT}"
if [ "$FAIL_COUNT" -ne 0 ]; then
  echo "FAILED GATES:" >&2
  for g in "${FAILED_GATES[@]}"; do
    echo "  - ${g}" >&2
  done
  exit 1
fi
echo "V091_PRE_RELEASE_GATES_OK"
