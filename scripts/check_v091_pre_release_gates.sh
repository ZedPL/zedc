#!/usr/bin/env bash
# Fast non-network pre-v0.9.1 release gate verifier mirroring `.github/workflows/ci.yml`
# (`packaging-and-scripts`) plus release-notes, bootstrap-seed safety, TextMate/VS Code
# grammar parity, and zedpl branding checks.
#
# Usage:
#   scripts/check_v091_pre_release_gates.sh [--with-lean] [--with-live-e2e] [--fail-fast] [--help]
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WITH_LEAN=0
WITH_LIVE_E2E=0
FAIL_FAST=0

usage() {
  cat <<'EOF'
Usage: scripts/check_v091_pre_release_gates.sh [OPTIONS]

Runs all non-network pre-v0.9.1 release invariants and CI packaging-and-scripts checks:
  1. Release notes existence & two-binary/ZABI v1 documentation check (docs/RELEASE_NOTES_v0.9.1.md)
  2. Pre-publish bootstrap seed safety (DEFAULT_BOOTSTRAP_TAG="v0.9.0") & version sync
  3. Zero leftover legacy branding outside @ZedLang handle
  4. ZABI v1 dynlib modules (zed/lib/dynlib/), OS dynlib bridge (os_dynlib.zed),
     packaging/install.sh non-bin/lib prefix normalization, & release.yml YAML validity
  5. v0.9.1 Option-2 E2E harness & Genie W1/W2/W3/L2/ZED-014 RTG static/manifest gates
  6. Shell script syntax checks (bash -n / sh -n across packaging/ and scripts/)
  7. Packaging test suites (packaging/tests/test_*.mjs + mise-asdf/test_list_all.sh)
  8. Script test suites (scripts/tests/test_*.{sh,mjs} + test_codemod_v091_grammar.py)
  9. TextMate grammar verification & byte-identical VS Code extension sync
 10. Offline docs/site test suite (ZED_OFFLINE=1 npm test)
 11. Fail-closed test discovery manifest, exit-code audit, and script self-tests

Options:
  --with-lean      Also execute scripts/tests/test_lean_audit_l2_l3.mjs (requires Lean 4)
  --with-live-e2e  Also execute live-compiler Option-2 E2E harnesses (requires /tmp/stage2_latest)
  --fail-fast      Stop immediately on the first failing gate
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
    --fail-fast)
      FAIL_FAST=1
      shift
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
FAILED_GATES=()

run_gate() {
  local name="$1"
  shift
  local log_file="${TMP_LOG_DIR}/$(printf '%s' "$name" | tr -c 'A-Za-z0-9._-' '_').log"
  echo "==> [GATE] ${name}"
  if "$@" >"$log_file" 2>&1; then
    PASS_COUNT=$((PASS_COUNT + 1))
    echo "    PASS: ${name}"
  else
    local rc=$?
    FAIL_COUNT=$((FAIL_COUNT + 1))
    FAILED_GATES+=("${name} (rc=${rc})")
    echo "    FAIL: ${name} (rc=${rc})" >&2
    sed 's/^/      | /' "$log_file" >&2
    if [ "$FAIL_FAST" -eq 1 ]; then
      exit "$rc"
    fi
  fi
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
  python3 "${REPO_ROOT}/scripts/cutover_delete_c_shims_dryrun.py" --audit-only --compact-entries >/dev/null
  echo "verified Zero-C-Shim default cutover audit (0 non-test production C-shim callers across zed/selfhost/** and scripts/**)"
}

check_install_sh_prefix_normalization() {
  local inst_sh="${REPO_ROOT}/packaging/install.sh"
  local site_sh="${REPO_ROOT}/docs/site/install.sh"
  local inst_ps1="${REPO_ROOT}/packaging/install.ps1"
  local site_ps1="${REPO_ROOT}/docs/site/install.ps1"
  [ -s "$inst_sh" ] || { echo "missing packaging/install.sh" >&2; return 1; }
  cmp -s "$inst_sh" "$site_sh" || { echo "packaging/install.sh differs from docs/site/install.sh" >&2; return 1; }
  cmp -s "$inst_ps1" "$site_ps1" || { echo "packaging/install.ps1 differs from docs/site/install.ps1" >&2; return 1; }

  # Static check: trailing slash stripping + trailing /bin leaf -> dirname prefix (never bin/lib)
  if ! grep -Fq 'NORM_INSTALL_DIR="${NORM_INSTALL_DIR%/}"' "$inst_sh" \
    && ! grep -Fq 'NORM_INSTALL_DIR="${INSTALL_DIR%/}"' "$inst_sh"; then
    echo "install.sh missing trailing-slash normalization" >&2
    return 1
  fi
  grep -Fq 'case "$(basename "$NORM_INSTALL_DIR")" in' "$inst_sh" || { echo "install.sh missing basename bin normalization" >&2; return 1; }
  grep -Fq 'bin) PREFIX_DIR="$(dirname "$NORM_INSTALL_DIR")" ;;' "$inst_sh" || { echo "install.sh missing dirname prefix extraction for bin" >&2; return 1; }
  grep -Fq '$PrefixDir = Split-Path -Path $TrimmedInstallDir -Parent' "$inst_ps1" || { echo "install.ps1 missing parent prefix extraction for bin" >&2; return 1; }

  # Empirical check: installing into ~/.local/bin and custom/bin/ places lib/zed under sibling prefix, NEVER bin/lib
  local sandbox="${TMP_LOG_DIR}/install_prefix_sandbox"
  rm -rf "$sandbox"
  mkdir -p "$sandbox/pkg" "$sandbox/srv"
  local os_tag arch_tag dylib_ext target archive_name
  case "$(uname -s)" in
    Linux)  os_tag="linux"; dylib_ext=".so" ;;
    Darwin) os_tag="macos"; dylib_ext=".dylib" ;;
    *)      echo "unsupported host OS for install.sh sandbox check: $(uname -s)" >&2; return 1 ;;
  esac
  case "$(uname -m)" in
    x86_64|amd64)  arch_tag="x86_64" ;;
    aarch64|arm64) arch_tag="aarch64" ;;
    *)             echo "unsupported host arch for install.sh sandbox check: $(uname -m)" >&2; return 1 ;;
  esac
  target="${arch_tag}-${os_tag}"
  archive_name="zedpl-v0.9.1-${target}.tar.xz"
  local stage_root="${sandbox}/pkg/zedpl-v0.9.1-${target}"
  mkdir -p "${stage_root}/bin" "${stage_root}/lib/zed/backends" "${stage_root}/lib/zed/rt"
  local bin_name
  for bin_name in zedc zedc-cross zedi zedsh; do
    printf '#!/usr/bin/env sh\necho "%s 0.9.1"\n' "$bin_name" > "${stage_root}/bin/${bin_name}"
    chmod 0755 "${stage_root}/bin/${bin_name}"
  done
  printf '!<arch>\nMOCK_PURE_RT_ARCHIVE' > "${stage_root}/lib/zed/rt/libzed_rt_pure.a"
  printf 'MOCK_PURE_START_OBJ' > "${stage_root}/lib/zed/rt/zed_start.o"
  printf 'MOCK_BE' > "${stage_root}/lib/zed/backends/libzed_be_x64${dylib_ext}"
  printf 'MOCK_OS' > "${stage_root}/lib/zed/backends/libzed_os_linux${dylib_ext}"
  tar -C "${sandbox}/pkg" -cJf "${sandbox}/srv/${archive_name}" "zedpl-v0.9.1-${target}"
  local sha
  if command -v sha256sum >/dev/null 2>&1; then
    sha="$(sha256sum "${sandbox}/srv/${archive_name}" | awk '{print $1}')"
  else
    sha="$(shasum -a 256 "${sandbox}/srv/${archive_name}" | awk '{print $1}')"
  fi
  printf '%s  %s\n' "$sha" "$archive_name" > "${sandbox}/srv/SHA256SUMS.txt"

  local case_spec inst_dir expected_prefix
  for case_spec in \
    "${sandbox}/home/.local/bin:${sandbox}/home/.local" \
    "${sandbox}/custom/bin/:${sandbox}/custom" \
    "${sandbox}/multi/bin///:${sandbox}/multi"; do
    inst_dir="${case_spec%%:*}"
    expected_prefix="${case_spec##*:}"
    HOME="${sandbox}/home" \
    ZED_VERSION="v0.9.1" \
    ZED_INSTALL_DIR="$inst_dir" \
    ZED_DOWNLOAD_BASE_URL="file://${sandbox}/srv" \
    ZED_REQUIRE_CROSS=1 \
    ZED_REQUIRE_BACKENDS=1 \
      sh "$inst_sh" >/dev/null
    [ -x "${expected_prefix}/bin/zedc" ] || { echo "missing installed ${expected_prefix}/bin/zedc" >&2; return 1; }
    [ ! -e "${expected_prefix}/bin/lib" ] || { echo "FORBIDDEN bin/lib directory created under ${expected_prefix}/bin/lib" >&2; return 1; }
    [ ! -e "${expected_prefix}/bin/lib64" ] || { echo "FORBIDDEN bin/lib64 directory created under ${expected_prefix}/bin/lib64" >&2; return 1; }
    if [ -d "${expected_prefix}/lib/zed/backends" ]; then
      [ -s "${expected_prefix}/lib/zed/backends/libzed_be_x64${dylib_ext}" ] || { echo "missing installed backend in ${expected_prefix}/lib/zed/backends" >&2; return 1; }
      [ -s "${expected_prefix}/lib/zed/backends/libzed_os_linux${dylib_ext}" ] || { echo "missing installed OS dylib in ${expected_prefix}/lib/zed/backends" >&2; return 1; }
    fi
  done
  echo "verified packaging/install.sh non-bin/lib prefix normalization (~/.local/bin -> ~/.local/lib/zed, custom/bin/ -> custom/lib/zed)"
}

check_release_workflow_yaml() {
  python3 - "$REPO_ROOT" <<'PY'
import glob, os, re, subprocess, sys, yaml

repo = sys.argv[1]
wf_paths = sorted(glob.glob(os.path.join(repo, ".github/workflows/*.yml")))
assert wf_paths, "no workflow YAML files found"
for p in wf_paths:
    doc = yaml.safe_load(open(p, "r", encoding="utf-8"))
    assert isinstance(doc, dict) and "jobs" in doc, f"invalid workflow YAML: {p}"

rel_path = os.path.join(repo, ".github/workflows/release.yml")
rel_raw = open(rel_path, "r", encoding="utf-8").read()
rel_doc = yaml.safe_load(rel_raw)

expected_jobs = [
    "cross_os_isa_qemu",
    "build",
    "sign_windows",
    "verify_windows",
    "package_channels",
    "publish_github_release",
    "publish_oci",
    "publish_homebrew_scoop_site",
    "publish_winget",
    "publish_omarchy",
    "publish_aur",
    "publish_copr",
    "publish_npm",
    "publish_pypi",
    "publish_chocolatey",
    "publish_vscode_extension",
    "publish_docs_playground",
]
for j in expected_jobs:
    assert j in rel_doc["jobs"], f"release.yml missing required job: {j}"

required_tokens = [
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
    "bin/lib",
]
for tok in required_tokens:
    assert tok in rel_raw, f"release.yml missing required two-binary/ZABI v1 token: {tok}"

bash_steps = 0
for jname, job in rel_doc["jobs"].items():
    for idx, step in enumerate(job.get("steps") or []):
        if step.get("shell") == "bash" and isinstance(step.get("run"), str):
            sanitized = re.sub(r"\$\{\{[^}]*\}\}", "GHA_EXPR", step["run"])
            res = subprocess.run(["bash", "-n"], input=sanitized, text=True, capture_output=True)
            assert res.returncode == 0, f"release.yml bash -n error in {jname}[{idx}] ({step.get('name')}): {res.stderr}"
            bash_steps += 1

print(f"verified {len(wf_paths)} workflow YAML files + release.yml ({len(rel_doc['jobs'])} jobs, {bash_steps} bash steps syntax-checked)")
PY
}

check_bootstrap_tag_safety() {
  local build_sh="${REPO_ROOT}/scripts/build_pure_zed_release.sh"
  grep -Fxq 'DEFAULT_BOOTSTRAP_TAG="v0.9.0"' "$build_sh" || {
    echo 'scripts/build_pure_zed_release.sh must keep DEFAULT_BOOTSTRAP_TAG="v0.9.0" pre-publish' >&2
    return 1
  }
  echo 'verified DEFAULT_BOOTSTRAP_TAG="v0.9.0"'
}

check_branding() {
  local bad_pat='zed''lang'
  local hits=""
  local notes_hits=""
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
    'host_main.zed' \
    'cross_main.zed' \
    'zedi_main.zed' \
    'zedsh_main.zed' \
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

# 1-6. Core pre-v0.9.1 invariants, ZABI v1 dynlib/prefix/YAML, Option-2 E2E/Genie manifests & syntax checks
run_gate "release-notes:docs/RELEASE_NOTES_v0.9.1.md" check_release_notes
run_gate "bootstrap-safety:DEFAULT_BOOTSTRAP_TAG=v0.9.0" check_bootstrap_tag_safety
run_gate "version-sync:build_pure_zed_release.sh" bash "${REPO_ROOT}/scripts/build_pure_zed_release.sh" check-version-sync
run_gate "branding:zedpl-only" check_branding
run_gate "zabi:zed/lib/dynlib-v1-modules" check_zabi_dynlib_modules
run_gate "zabi:zed/selfhost/zedc_full/os_dynlib.zed" check_os_dynlib_bridge
run_gate "zero-c-shim:cutover-defaults-audit" check_zero_c_shim_cutover_defaults
run_gate "packaging:install.sh-non-bin-lib-prefix" check_install_sh_prefix_normalization
run_gate "ci:release.yml-yaml-and-two-binary-gates" check_release_workflow_yaml
run_gate "option2-e2e:scripts/tests/test_two_binary_release_e2e.sh" check_option2_two_binary_release_e2e_manifest
run_gate "option2-e2e:scripts/tests/test_kintex7_circuits_e2e.sh" check_option2_kintex7_circuits_e2e_manifest
run_gate "option2-e2e:scripts/tests/test_v091_option2_full_matrix.sh" check_option2_full_matrix_manifest
run_gate "genie-rtg:wasm_embed_map_set_split_f64minmax_rtg_tests.zed" check_genie_w1_w2_wasm_rtg_manifest
run_gate "genie-rtg:genie_w3_l2_zed014_rtg_tests.zed" check_genie_w3_l2_zed014_rtg_manifest
run_gate "shell-syntax:packaging+scripts" check_shell_syntax

# 5. Packaging test suites (dynamic glob)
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

# 8. Script test suites (dynamic glob + codemod Python suite)
sh_tests=("${REPO_ROOT}"/scripts/tests/test_*.sh)
if [ "${#sh_tests[@]}" -eq 0 ]; then
  echo "error: no scripts/tests/test_*.sh files found" >&2
  exit 1
fi
for t in "${sh_tests[@]}"; do
  base="$(basename "$t")"
  rel="${t#"${REPO_ROOT}/"}"
  case "$base" in
    test_two_binary_live_dlopen.sh|\
    test_two_binary_release_e2e.sh|\
    test_kintex7_circuits_e2e.sh|\
    test_v091_option2_full_matrix.sh)
      if [ "$WITH_LIVE_E2E" -eq 0 ]; then
        echo "==> [SKIP] ${rel} (live-compiler Option-2 E2E harness; verified statically above, pass --with-live-e2e to execute)"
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
    echo "==> [SKIP] ${rel} (pass --with-lean to run Lean 4 toolchain audit)"
    continue
  fi
  if [ "$base" = "test_mcp_lsp_live_stdio_m1.mjs" ]; then
    run_gate "scripts:${rel} --self-test" node "$t" --self-test
    continue
  fi
  run_gate "scripts:${rel}" node "$t"
done

run_gate "scripts:scripts/tests/test_codemod_v091_grammar.py" python3 "${REPO_ROOT}/scripts/tests/test_codemod_v091_grammar.py"

# 7. TextMate & VS Code grammar parity
run_gate "editors:textmate+vscode-parity" check_textmate_and_vscode_parity

# 8. Docs site test suite (non-network mode via ZED_OFFLINE=1)
run_gate "docs-site:npm-test" check_docs_site

# 9. CI fail-closed manifests, exit-code audit & script self-tests
run_gate "ci:build_pure_zed_release.sh test-manifest" bash "${REPO_ROOT}/scripts/build_pure_zed_release.sh" test-manifest
run_gate "ci:check_all_test_suites.sh --list-counts" bash "${REPO_ROOT}/scripts/check_all_test_suites.sh" --list-counts
run_gate "ci:check_all_test_suites.sh --manifest" bash "${REPO_ROOT}/scripts/check_all_test_suites.sh" --manifest
run_gate "ci:check_all_test_suites.sh --self-test" bash "${REPO_ROOT}/scripts/check_all_test_suites.sh" --self-test
run_gate "ci:check_all_test_suites.sh --check-exit-codes" bash "${REPO_ROOT}/scripts/check_all_test_suites.sh" --check-exit-codes
run_gate "ci:test_clean_tarball_smoke.sh --self-test" bash "${REPO_ROOT}/scripts/test_clean_tarball_smoke.sh" --self-test
run_gate "ci:test_corpus_e2e.sh --self-test" bash "${REPO_ROOT}/scripts/test_corpus_e2e.sh" --self-test
run_gate "ci:test_bootstrap_gate.sh --list-gates" bash "${REPO_ROOT}/scripts/test_bootstrap_gate.sh" --list-gates
run_gate "ci:verify_audit_and_bench_parity.sh --self-test" bash "${REPO_ROOT}/scripts/verify_audit_and_bench_parity.sh" --self-test

echo "================================================================"
echo "V091_PRE_RELEASE_GATES_SUMMARY: pass=${PASS_COUNT} fail=${FAIL_COUNT}"
if [ "$FAIL_COUNT" -ne 0 ]; then
  echo "FAILED GATES:" >&2
  for g in "${FAILED_GATES[@]}"; do
    echo "  - ${g}" >&2
  done
  exit 1
fi
echo "V091_PRE_RELEASE_GATES_OK"
