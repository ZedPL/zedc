#!/usr/bin/env bash
# Exercise the platform packager with SDK-free Mach-O executables.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work"/{assets,ext,out,bin}
echo fixture > "$work/ext/package.json"

# Stand in only for VSCE's zip writer so the real binary and content audits run.
cat > "$work/vsce" <<'VSCE'
#!/usr/bin/env bash
set -eu
while [[ "$1" != --out ]]; do shift; done
bundle=$(mktemp -d)
trap 'rm -rf "$bundle"' EXIT
mkdir "$bundle/extension"
cp -R . "$bundle/extension"
(cd "$bundle" && zip -qr "$2" extension)
VSCE
chmod +x "$work/vsce"

for arch in x86_64 arm64; do
  echo 'int main(void) { return 0; }' |
    clang -target "$arch-apple-macos11" -x c -c - -o "$work/$arch.o"
  ld64.lld -arch "$arch" -platform_version macos 11.0 11.0 -e _main \
    "$work/$arch.o" -o "$work/$arch"
done

package() {
  tar -cJf "$work/assets/zedpl-v1-x86_64-macos.tar.xz" -C "$work" bin
  bash "$root/scripts/package_vscode_platform_vsix.sh" --version 1 --allow-partial \
    --assets-dir "$work/assets" --ext-dir "$work/ext" --out-dir "$work/out" --vsce "$work/vsce"
}

llvm-lipo -create "$work/arm64" -output "$work/bin/zedc"
if package > "$work/rejected.log" 2>&1; then
  echo 'packaged an arm64-only fat executable for darwin-x64' >&2
  exit 1
fi
grep -F 'darwin-x64: missing matching Mach-O slice' "$work/rejected.log"
llvm-lipo -create "$work/arm64" "$work/x86_64" -output "$work/bin/zedc"
package
