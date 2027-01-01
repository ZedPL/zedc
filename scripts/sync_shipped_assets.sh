#!/usr/bin/env bash
# Single canonical generator & parity verifier for shipped distribution copies (CODEX_AUDIT S4):
#   Canonical sources:
#     - packaging/install.sh                          -> docs/site/install.sh
#     - packaging/install.ps1                         -> docs/site/install.ps1
#     - editors/textmate/zed.tmLanguage.json          -> zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json
#     - editors/textmate/language-configuration.json  -> zed/tooling/vscode_ext/language-configuration.json
#     - editors/textmate/snippets/zed.json            -> zed/tooling/vscode_ext/snippets/zed.json
#
# Usage:
#   scripts/sync_shipped_assets.sh --write [--installers-only|--ext-only] [--root <dir>]
#   scripts/sync_shipped_assets.sh --check [--installers-only|--ext-only] [--root <dir>]
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
MODE="check"
SCOPE="all"

die() {
  echo "sync_shipped_assets: error: $*" >&2
  exit 1
}

while [ $# -gt 0 ]; do
  case "$1" in
    --write|--sync) MODE="write"; shift ;;
    --check) MODE="check"; shift ;;
    --installers-only) SCOPE="installers"; shift ;;
    --ext-only) SCOPE="ext"; shift ;;
    --root)
      [ $# -ge 2 ] || die "--root requires a directory argument"
      REPO_ROOT="$2"
      shift 2
      ;;
    -h|--help)
      sed -n '2,13p' "$0"
      exit 0
      ;;
    *) die "unknown argument: $1" ;;
  esac
done

[ -d "$REPO_ROOT" ] || die "root directory not found: $REPO_ROOT"

declare -a PAIRS=()
if [ "$SCOPE" = "all" ] || [ "$SCOPE" = "installers" ]; then
  PAIRS+=(
    "packaging/install.sh:docs/site/install.sh:0755"
    "packaging/install.ps1:docs/site/install.ps1:0644"
  )
fi
if [ "$SCOPE" = "all" ] || [ "$SCOPE" = "ext" ]; then
  PAIRS+=(
    "editors/textmate/zed.tmLanguage.json:zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json:0644"
    "editors/textmate/language-configuration.json:zed/tooling/vscode_ext/language-configuration.json:0644"
    "editors/textmate/snippets/zed.json:zed/tooling/vscode_ext/snippets/zed.json:0644"
  )
fi

sync_or_check_pair() {
  local src_rel="$1"
  local dst_rel="$2"
  local mode_oct="$3"
  local src="$REPO_ROOT/$src_rel"
  local dst="$REPO_ROOT/$dst_rel"

  [ -f "$src" ] || die "canonical source missing: $src_rel"
  if [ "$MODE" = "write" ]; then
    local dst_dir tmp_dst
    dst_dir="$(dirname "$dst")"
    mkdir -p "$dst_dir" || return 1
    tmp_dst="$(mktemp "$dst_dir/.sync_asset.XXXXXX")" || return 1
    if ! cp "$src" "$tmp_dst" || ! chmod "$mode_oct" "$tmp_dst" || ! mv -f "$tmp_dst" "$dst"; then
      rm -f "$tmp_dst"
      return 1
    fi
    echo "synced: $src_rel -> $dst_rel"
  else
    [ -f "$dst" ] || die "derived copy missing: $dst_rel (run scripts/sync_shipped_assets.sh --write)"
    if ! cmp -s "$src" "$dst"; then
      echo "drift detected: $src_rel != $dst_rel (run scripts/sync_shipped_assets.sh --write)" >&2
      diff -u "$src" "$dst" >&2 || true
      return 1
    fi
  fi
}

failures=0
for entry in "${PAIRS[@]}"; do
  IFS=':' read -r src_rel dst_rel mode_oct <<< "$entry"
  if ! sync_or_check_pair "$src_rel" "$dst_rel" "$mode_oct"; then
    failures=$((failures + 1))
  fi
done

if [ "$failures" -ne 0 ]; then
  die "${failures} shipped asset pair(s) out of sync"
fi

echo "sync_shipped_assets: OK (mode=${MODE}, scope=${SCOPE}, pairs=${#PAIRS[@]})"
