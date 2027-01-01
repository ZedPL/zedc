#!/usr/bin/env bash
# Exercise the release gate using locally packed manifests. Never contact npm.
set -euo pipefail

publisher="$(dirname "$0")/../npm/publish_npm_tarballs.sh"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp"/{platforms,cli,package}
pack() {
  printf '%s\n' "$2" > "$tmp/package/package.json"
  tar -czf "$tmp/$1.tgz" -C "$tmp" package/package.json
}
pack cli/main '{"name":"@zedpl/cli","version":"1.0.0","optionalDependencies":{"@zedpl/cli-linux-x64":"1.0.0","@zedpl/cli-linux-arm64":"1.0.0"}}'
pack platforms/x64 '{"name":"@zedpl/cli-linux-x64","version":"1.0.0"}'
if bash "$publisher" "$tmp" --dry-run > "$tmp/out" 2>&1; then
  echo 'publisher accepted a missing ARM64 tarball' >&2
  exit 1
fi
grep -F '@zedpl/cli-linux-arm64' "$tmp/out" >/dev/null
pack platforms/arm64 '{"name":"@zedpl/cli-linux-arm64","version":"1.0.0"}'
bash "$publisher" "$tmp" --dry-run
