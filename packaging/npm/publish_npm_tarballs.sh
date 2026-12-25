#!/usr/bin/env bash
# Single source of truth for idempotent publishing of packed @zedpl/cli and
# platform .tgz tarballs via OIDC Trusted Publishing or staged NPM_TOKEN
# (P1, P7, P9, P14).
#
# Usage:
#   packaging/npm/publish_npm_tarballs.sh <tarballs_dir> [--dry-run]
set -euo pipefail

die() {
  echo "publish_npm_tarballs: ERROR: $*" >&2
  exit 1
}

TARBALLS_DIR="${1:-}"
[ -n "$TARBALLS_DIR" ] || die "Usage: $0 <tarballs_dir> [--dry-run]"
shift

DRY_RUN=0
while [ $# -gt 0 ]; do
  case "$1" in
    --dry-run) DRY_RUN=1; shift 1 ;;
    *) die "unknown argument: $1" ;;
  esac
done

# Pinned exact npm CLI version required for `npm stage publish` when NODE_AUTH_TOKEN is set.
NPM_STAGE_VERSION="12.2.3"

shopt -s nullglob
PLATFORM_TGZS=("${TARBALLS_DIR}/platforms"/*.tgz)
CLI_TGZS=("${TARBALLS_DIR}/cli"/*.tgz)

[ ${#PLATFORM_TGZS[@]} -gt 0 ] || die "no platform .tgz tarballs found under ${TARBALLS_DIR}/platforms"
[ ${#CLI_TGZS[@]} -gt 0 ] || die "no cli .tgz tarballs found under ${TARBALLS_DIR}/cli"

publish_if_missing() {
  local tgz="$1"
  local mode="$2"
  local meta pkg ver
  meta="$(node -e '
    const cp = require("node:child_process");
    const raw = cp.execFileSync("tar", ["-xOf", process.argv[1], "package/package.json"], { encoding: "utf8" });
    const p = JSON.parse(raw);
    if (!p.name || !p.version) throw new Error("missing name/version in " + process.argv[1]);
    process.stdout.write(p.name + "\t" + p.version);
  ' "$tgz")"
  pkg="${meta%%$'\t'*}"
  ver="${meta#*$'\t'}"

  if [ "$DRY_RUN" -eq 1 ]; then
    echo "DRY_RUN: would publish ${pkg}@${ver} (${tgz}) mode=${mode}"
    return 0
  fi

  local published_ver=""
  if published_ver="$(npm view "${pkg}@${ver}" version 2>/dev/null)" && [ "${published_ver%$'\r'}" = "$ver" ]; then
    echo "Skipping ${pkg}@${ver} (already published on npm)"
    return 0
  fi

  if [ "$mode" = "stage" ]; then
    npm stage publish "$tgz" --provenance --access public
  else
    npm publish "$tgz" --provenance --access public
  fi
}

if [ -n "${NODE_AUTH_TOKEN:-}" ]; then
  if [ "$DRY_RUN" -eq 0 ]; then
    printf '//registry.npmjs.org/:_authToken=%s\n' "$NODE_AUTH_TOKEN" > ~/.npmrc
    chmod 600 ~/.npmrc
    npm install -g "npm@${NPM_STAGE_VERSION}" # `npm stage` requires npm 12+
  fi
  for tgz in "${PLATFORM_TGZS[@]}"; do
    publish_if_missing "$tgz" stage
  done
  for tgz in "${CLI_TGZS[@]}"; do
    publish_if_missing "$tgz" stage
  done
  echo "::notice::npm packages are staged, not public. Approve the platform packages first, then @zedpl/cli."
else
  # OIDC Trusted Publishing mode (no NPM_TOKEN secret, no _authToken in .npmrc, Node 24 / npm 11.5.1+)
  for tgz in "${PLATFORM_TGZS[@]}"; do
    publish_if_missing "$tgz" publish
  done
  for tgz in "${CLI_TGZS[@]}"; do
    publish_if_missing "$tgz" publish
  done
fi
