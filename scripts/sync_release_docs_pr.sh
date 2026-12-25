#!/usr/bin/env bash
# sync_release_docs_pr.sh — Syncs freshly generated `docs/site/api/` and `docs/site/wasm/`
# release artifacts onto a PR branch based on `origin/<base>` so subsequent pushes to `main`
# (deploy-docs-firebase.yml) never overwrite live API docs or playground WASM with older files
# (closes CLAUDE_AUDIT.md P6).
#
# Usage:
#   scripts/sync_release_docs_pr.sh --tag <vX.Y.Z> [--base main] [--remote origin] [--repo-dir <dir>]
set -euo pipefail

die() {
  echo "sync_release_docs_pr: ERROR: $*" >&2
  exit 1
}

TAG_NAME=""
BASE_BRANCH="main"
REMOTE_NAME="origin"
REPO_DIR="$(cd "$(dirname "$0")/.." && pwd)"

while [ $# -gt 0 ]; do
  case "$1" in
    --tag) TAG_NAME="$2"; shift 2 ;;
    --base) BASE_BRANCH="$2"; shift 2 ;;
    --remote) REMOTE_NAME="$2"; shift 2 ;;
    --repo-dir) REPO_DIR="$2"; shift 2 ;;
    *) die "unknown argument: $1" ;;
  esac
done

[ -n "$TAG_NAME" ] || die "--tag is required (e.g. v0.9.1)"
[ -d "${REPO_DIR}/docs/site/api" ] || die "generated API docs directory missing: ${REPO_DIR}/docs/site/api"
[ -d "${REPO_DIR}/docs/site/wasm" ] || die "playground WASM directory missing: ${REPO_DIR}/docs/site/wasm"

SYNC_TMPDIR=""
cleanup() {
  if [ -n "${SYNC_TMPDIR:-}" ] && [ -d "${SYNC_TMPDIR}" ]; then
    rm -rf -- "${SYNC_TMPDIR}"
    SYNC_TMPDIR=""
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

SYNC_TMPDIR="$(mktemp -d "${TMPDIR:-/tmp}/zed-docs-sync-XXXXXX")"
WORK_CLONE="${SYNC_TMPDIR}/repo"

REMOTE_URL="$(git -C "${REPO_DIR}" remote get-url "${REMOTE_NAME}")"
[ -n "$REMOTE_URL" ] || die "could not determine URL for git remote '${REMOTE_NAME}'"

TOKEN="${BOT_TOKEN:-${GH_TOKEN:-}}"
AUTH_B64=""
if [ -n "$TOKEN" ]; then
  case "$REMOTE_URL" in
    https://github.com/*)
      AUTH_B64="$(printf 'x-access-token:%s' "$TOKEN" | base64 | tr -d '\r\n')"
      ;;
  esac
fi

git_with_auth() {
  if [ -n "$AUTH_B64" ]; then
    GIT_CONFIG_COUNT=1 \
    GIT_CONFIG_KEY_0="http.https://github.com/.extraHeader" \
    GIT_CONFIG_VALUE_0="Authorization: Basic ${AUTH_B64}" \
    git "$@"
  else
    git "$@"
  fi
}

SYNC_BRANCH="chore/docs-sync-${TAG_NAME}"
git_with_auth clone --depth 1 --branch "${BASE_BRANCH}" --single-branch "${REMOTE_URL}" "${WORK_CLONE}"
git -C "${WORK_CLONE}" checkout -B "${SYNC_BRANCH}"

# Copy ONLY generated release docs (`docs/site/api/` and `docs/site/wasm/*.wasm`) onto base branch so
# any newer edits to `docs/site/index.html` or other pages on `main` are preserved untouched.
rm -rf "${WORK_CLONE}/docs/site/api"
mkdir -p "${WORK_CLONE}/docs/site/api" "${WORK_CLONE}/docs/site/wasm"
cp -R "${REPO_DIR}/docs/site/api/." "${WORK_CLONE}/docs/site/api/"
for wasm_file in zed_playground.wasm zedc-wasm32-wasi.wasm; do
  if [ -f "${REPO_DIR}/docs/site/wasm/${wasm_file}" ]; then
    cp -f "${REPO_DIR}/docs/site/wasm/${wasm_file}" "${WORK_CLONE}/docs/site/wasm/${wasm_file}"
  fi
done

git -C "${WORK_CLONE}" add -A docs/site/api docs/site/wasm
if git -C "${WORK_CLONE}" diff --cached --quiet; then
  echo "==> docs/site/api and docs/site/wasm already match ${BASE_BRANCH} for ${TAG_NAME}; no sync PR needed."
  exit 0
fi

git -C "${WORK_CLONE}" config user.name "ZedPL Release Bot"
git -C "${WORK_CLONE}" config user.email "release-bot@zedpl.org"
git -C "${WORK_CLONE}" commit -m "chore(docs): sync generated API docs & playground WASM for ${TAG_NAME}"
git_with_auth -C "${WORK_CLONE}" push --force origin "HEAD:refs/heads/${SYNC_BRANCH}"

if ! command -v gh >/dev/null 2>&1; then
  echo "==> Pushed ${SYNC_BRANCH} (gh CLI not installed; skipping automatic PR creation)."
  exit 0
fi

EXISTING_PR="$(
  cd "${WORK_CLONE}"
  gh pr list --base "${BASE_BRANCH}" --head "${SYNC_BRANCH}" --state open --json url --jq '.[0].url // ""'
)"
if [ -n "${EXISTING_PR}" ]; then
  echo "==> Updated existing docs sync PR for ${TAG_NAME}: ${EXISTING_PR}"
  exit 0
fi

PR_URL="$(
  cd "${WORK_CLONE}"
  gh pr create \
    --base "${BASE_BRANCH}" \
    --head "${SYNC_BRANCH}" \
    --title "chore(docs): sync generated API docs & playground WASM for ${TAG_NAME}" \
    --body "Automated release sync for \`${TAG_NAME}\` (P6).

Updates \`docs/site/api/\` and \`docs/site/wasm/\` on \`${BASE_BRANCH}\` to match the freshly deployed release artifacts so subsequent \`deploy-docs-firebase.yml\` runs cannot overwrite live API documentation or playground WASM with older files."
)"
echo "==> Opened docs sync PR for ${TAG_NAME}: ${PR_URL}"
