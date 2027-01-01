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

# Verify all packed platform tarballs and @zedpl/cli agree on one valid SemVer version
# and that @zedpl/cli optionalDependencies pin every platform package to that exact version.
node -e '
  const cp = require("node:child_process");
  const sep = process.argv.indexOf("--");
  const platTgzs = process.argv.slice(1, sep);
  const cliTgzs = process.argv.slice(sep + 1);
  const semverRe = /^\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?(?:\+[0-9A-Za-z.-]+)?$/;
  const readPkg = (tgz) => {
    const raw = cp.execFileSync("tar", ["-xOf", tgz, "package/package.json"], { encoding: "utf8" });
    const p = JSON.parse(raw);
    if (!p.name || !p.version || !semverRe.test(p.version)) {
      throw new Error("invalid name/version in " + tgz + ": " + p.name + "@" + p.version);
    }
    return p;
  };
  const platPkgs = new Map();
  let expectedVer = null;
  for (const tgz of platTgzs) {
    const p = readPkg(tgz);
    if (expectedVer === null) expectedVer = p.version;
    else if (p.version !== expectedVer) {
      throw new Error("platform tarball version skew: " + p.name + "@" + p.version + " != " + expectedVer);
    }
    platPkgs.set(p.name, p.version);
  }
  for (const tgz of cliTgzs) {
    const p = readPkg(tgz);
    if (p.version !== expectedVer) {
      throw new Error("cli tarball version skew: " + p.name + "@" + p.version + " != " + expectedVer);
    }
    const opt = p.optionalDependencies || {};
    for (const depName of Object.keys(opt)) {
      if (!platPkgs.has(depName)) {
        throw new Error("missing platform tarball for " + depName);
      }
    }
    for (const [depName, depVer] of platPkgs.entries()) {
      if (opt[depName] !== depVer) {
        throw new Error(p.name + " optionalDependencies[" + depName + "] = " + opt[depName] + " != " + depVer);
      }
    }
  }
' "${PLATFORM_TGZS[@]}" -- "${CLI_TGZS[@]}" || die "tarball version consistency check failed"

STAGED_COUNT=0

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
    STAGED_COUNT=$((STAGED_COUNT + 1))
  else
    npm publish "$tgz" --provenance --access public
  fi
}

if [ -n "${NODE_AUTH_TOKEN:-}" ]; then
  if [ "$DRY_RUN" -eq 0 ]; then
    original_config="${npm_config_userconfig:-${NPM_CONFIG_USERCONFIG:-$HOME/.npmrc}}"
    temp_config="$(mktemp "${TMPDIR:-/tmp}/zedpl-npmrc.XXXXXX")"
    trap 'rm -f -- "$temp_config"' EXIT
    trap 'exit 129' HUP
    trap 'exit 130' INT
    trap 'exit 143' TERM
    if [ -f "$original_config" ]; then
      cat "$original_config" > "$temp_config"
    fi
    printf '\n//registry.npmjs.org/:_authToken=${NODE_AUTH_TOKEN}\n' >> "$temp_config"
    export npm_config_userconfig="$temp_config" NPM_CONFIG_USERCONFIG="$temp_config"
    npm install -g "npm@${NPM_STAGE_VERSION}" # `npm stage` requires npm 12+
  fi
  for tgz in "${PLATFORM_TGZS[@]}"; do
    publish_if_missing "$tgz" stage
  done
  for tgz in "${CLI_TGZS[@]}"; do
    publish_if_missing "$tgz" stage
  done
  if [ "$DRY_RUN" -eq 0 ] && [ "$STAGED_COUNT" -gt 0 ]; then
    echo "::notice::npm packages are staged, not public. Approve the platform packages first, then @zedpl/cli."
  fi
else
  # OIDC Trusted Publishing mode (no NPM_TOKEN secret, no _authToken in .npmrc, Node 24 / npm 11.5.1+)
  for tgz in "${PLATFORM_TGZS[@]}"; do
    publish_if_missing "$tgz" publish
  done
  for tgz in "${CLI_TGZS[@]}"; do
    publish_if_missing "$tgz" publish
  done
fi
