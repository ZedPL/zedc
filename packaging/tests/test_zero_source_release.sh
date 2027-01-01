#!/usr/bin/env bash
# Check distribution of canonical tier_mode=zero-source libzed packages.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

for os in linux macos windows; do
  suffix=
  case "$os" in linux) dylib=so;; macos) dylib=dylib;; windows) dylib=dll; suffix=.exe;; esac
  for arch in x86_64 aarch64; do
    dir="$tmp/inputs/$arch-$os"
    lib="$dir/lib/libzed"
    mkdir -p "$dir/bin" "$lib/zir"
    for name in zedc zedi zedsh; do
      printf 'mock native executable\n' > "$dir/bin/$name$suffix"
    done
    printf 'ir\n' > "$lib/zir/module.zir"
    printf 'mock native library\n' > "$lib/libzed.$dylib"
    printf '%s\n' 'schema_version=libzed.meta/v1' 'tier_mode=zero-source' 'tier1_src=none' \
      'mtime_src_epoch=0' "tier3_lib=libzed.$dylib" > "$lib/.zed_meta"
  done
done

node "$root/packaging/npm/build_npm_packages.mjs" v1.0.0 "$tmp/inputs" "$tmp/npm" --require-libzed
grep -Fx 'mtime_src_epoch=0' "$tmp/npm/pkg-cli-linux-x64/lib/libzed/.zed_meta"
node "$root/packaging/pypi/build_wheels.mjs" v1.0.0 "$tmp/inputs" "$tmp/wheels" --require-libzed
node "$root/packaging/pypi/verify_wheels.mjs" v1.0.0 "$tmp/wheels" --require-libzed

mkdir "$tmp/inputs/x86_64-linux/lib/libzed/src"
for builder in npm/build_npm_packages pypi/build_wheels; do
  if node "$root/packaging/$builder.mjs" v1.0.0 "$tmp/inputs" "$tmp/invalid" --require-libzed; then
    echo "$builder accepted a src/ directory in a zero-source release" >&2
    exit 1
  fi
done
