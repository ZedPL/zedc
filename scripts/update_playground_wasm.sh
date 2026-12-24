#!/usr/bin/env bash
# Wrapper delegating docs-site playground WASM + HTML API docs refresh to the
# zero-Rust pure-Zed Channel 16 updater (`scripts/update_docs_site_release.sh`).
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TAG_NAME="${1:-v0.9.1}"
shift || true
exec bash "$REPO_ROOT/scripts/update_docs_site_release.sh" --tag "$TAG_NAME" "$@"
