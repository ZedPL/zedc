#!/usr/bin/env bash
# Fast non-network pre-v0.9.1 release gate verifier mirroring `.github/workflows/ci.yml`
# (`packaging-and-scripts`) plus release-notes, bootstrap-seed safety, TextMate/VS Code
# grammar parity, and zedpl branding checks.
#
# Usage:
#   scripts/check_v091_pre_release_gates.sh [--with-lean] [--fail-fast] [--help]
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WITH_LEAN=0
FAIL_FAST=0

usage() {
  cat <<'EOF'
Usage: scripts/check_v091_pre_release_gates.sh [OPTIONS]

Runs all non-network pre-v0.9.1 release invariants and CI packaging-and-scripts checks:
  1. Release notes existence & non-empty check (docs/RELEASE_NOTES_v0.9.1.md)
  2. Pre-publish bootstrap seed safety (DEFAULT_BOOTSTRAP_TAG="v0.9.0") & version sync
  3. Zero leftover legacy branding outside @ZedLang handle
  4. Shell script syntax checks (bash -n / sh -n across packaging/ and scripts/)
  5. Packaging test suites (packaging/tests/test_*.mjs + mise-asdf/test_list_all.sh)
  6. Script test suites (scripts/tests/test_*.{sh,mjs} + test_codemod_v091_grammar.py)
  7. TextMate grammar verification & byte-identical VS Code extension sync
  8. Offline docs/site test suite (ZED_OFFLINE=1 npm test)
  9. Fail-closed test discovery manifest, exit-code audit, and script self-tests

Options:
  --with-lean   Also execute scripts/tests/test_lean_audit_l2_l3.mjs (requires Lean 4)
  --fail-fast   Stop immediately on the first failing gate
  -h, --help    Show this help message and exit
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --with-lean)
      WITH_LEAN=1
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
  echo "verified docs/RELEASE_NOTES_v0.9.1.md ($(wc -c < "$notes" | tr -d ' ') bytes)"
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

# 1-4. Core pre-v0.9.1 invariants & syntax checks
run_gate "release-notes:docs/RELEASE_NOTES_v0.9.1.md" check_release_notes
run_gate "bootstrap-safety:DEFAULT_BOOTSTRAP_TAG=v0.9.0" check_bootstrap_tag_safety
run_gate "version-sync:build_pure_zed_release.sh" bash "${REPO_ROOT}/scripts/build_pure_zed_release.sh" check-version-sync
run_gate "branding:zedpl-only" check_branding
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

# 6. Script test suites (dynamic glob + codemod Python suite)
sh_tests=("${REPO_ROOT}"/scripts/tests/test_*.sh)
if [ "${#sh_tests[@]}" -eq 0 ]; then
  echo "error: no scripts/tests/test_*.sh files found" >&2
  exit 1
fi
for t in "${sh_tests[@]}"; do
  rel="${t#"${REPO_ROOT}/"}"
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
