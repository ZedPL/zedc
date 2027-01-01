#!/usr/bin/env bash
# w132_07_installers_4bin_non_binlib_verify RTG suite
# Audits ALL ZedPL installers and packaging channels to enforce:
#   1. All 4 binaries (zedc, zedc-cross, zedi, zedsh) are packaged/installed.
#   2. All 12 canonical orthogonal backend dynlibs (libzed_{be,os}_*) live in
#      sibling lib/zed/backends/ or lib64/zed/backends/ (NEVER bin/lib).
#   3. Live fail-closed negative controls reject ZED_LIB_DIR=.../bin/lib (and
#      duplicate-slash .../bin//lib) as well as poisoned bin/lib archives.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"

PASS_COUNT=0
fail() {
  printf 'FAIL: %s\n' "$*" >&2
  exit 1
}
pass() {
  PASS_COUNT=$((PASS_COUNT + 1))
  printf 'PASS [%d]: %s\n' "$PASS_COUNT" "$*"
}

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

CANONICAL_STEMS=(
  libzed_be_x64
  libzed_be_arm64
  libzed_be_riscv64
  libzed_be_wasm
  libzed_be_kintex7
  libzed_be_ptx
  libzed_be_spirv
  libzed_be_mcu
  libzed_os_linux
  libzed_os_macos
  libzed_os_windows
  libzed_os_wasi
)

HOST_OS="$(uname -s)"
HOST_ARCH="$(uname -m)"
case "$HOST_OS" in
  Linux)  OS_TAG="linux"; DYLIB_EXT=".so" ;;
  Darwin) OS_TAG="macos"; DYLIB_EXT=".dylib" ;;
  *)      fail "unsupported host OS: ${HOST_OS}" ;;
esac
case "$HOST_ARCH" in
  x86_64|amd64)  ARCH_TAG="x86_64" ;;
  aarch64|arm64) ARCH_TAG="aarch64" ;;
  *)             fail "unsupported host arch: ${HOST_ARCH}" ;;
esac
TARGET="${ARCH_TAG}-${OS_TAG}"

# ---------------------------------------------------------------------------
# 1. Static audit of ALL installers & packaging channels
# ---------------------------------------------------------------------------
sh -n "${REPO_ROOT}/packaging/install.sh" || fail "packaging/install.sh failed sh -n"
sh -n "${REPO_ROOT}/packaging/mise-asdf/bin/install" || fail "packaging/mise-asdf/bin/install failed sh -n"
cmp -s "${REPO_ROOT}/packaging/install.sh" "${REPO_ROOT}/docs/site/install.sh" \
  || fail "packaging/install.sh differs from docs/site/install.sh"
cmp -s "${REPO_ROOT}/packaging/install.ps1" "${REPO_ROOT}/docs/site/install.ps1" \
  || fail "packaging/install.ps1 differs from docs/site/install.ps1"

# install.sh & install.ps1 must guard against bin/lib in both archive and ZED_LIB_DIR
grep -Fq 'refusing forbidden bin/lib' "${REPO_ROOT}/packaging/install.sh" \
  || fail "packaging/install.sh missing fail-closed bin/lib guard on BACKENDS_DIR/ZED_LIB_DIR"
grep -Fq 'forbidden bin/lib directory present in archive' "${REPO_ROOT}/packaging/install.sh" \
  || fail "packaging/install.sh missing fail-closed bin/lib guard on extracted archive"
grep -Fq 'Refusing forbidden bin\lib' "${REPO_ROOT}/packaging/install.ps1" \
  || fail "packaging/install.ps1 missing fail-closed bin\\lib guard on BackendsDir/ZED_LIB_DIR"
grep -Fq 'Forbidden bin\lib directory present in archive' "${REPO_ROOT}/packaging/install.ps1" \
  || fail "packaging/install.ps1 missing fail-closed bin\\lib guard on extracted archive"

for bin in zedc zedc-cross zedi zedsh; do
  grep -Fq "$bin" "${REPO_ROOT}/packaging/install.sh" || fail "install.sh omits ${bin}"
  grep -Fq "${bin}.exe" "${REPO_ROOT}/packaging/install.ps1" || fail "install.ps1 omits ${bin}.exe"
  grep -Fq "$bin" "${REPO_ROOT}/packaging/homebrew/zedpl.rb.tmpl" || fail "homebrew omits ${bin}"
  grep -Fq "$bin" "${REPO_ROOT}/packaging/aur/PKGBUILD.tmpl" || fail "aur omits ${bin}"
  grep -Fq "$bin" "${REPO_ROOT}/packaging/omarchy/PKGBUILD.tmpl" || fail "omarchy omits ${bin}"
  grep -Fq "$bin" "${REPO_ROOT}/packaging/copr/zedpl.spec.tmpl" || fail "copr rpm omits ${bin}"
  grep -Fq "$bin" "${REPO_ROOT}/packaging/nfpm.yaml" || fail "nfpm deb/rpm omits ${bin}"
  grep -Fq "${bin}.exe" "${REPO_ROOT}/packaging/scoop/zedpl.json.tmpl" || fail "scoop omits ${bin}.exe"
  grep -Fq "${bin}.exe" "${REPO_ROOT}/packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl" || fail "choco omits ${bin}.exe"
  grep -Fq "$bin" "${REPO_ROOT}/packaging/Dockerfile" || fail "Dockerfile omits ${bin}"
  grep -Fq "$bin" "${REPO_ROOT}/packaging/mise-asdf/bin/install" || fail "mise-asdf omits ${bin}"
  grep -Fq "$bin" "${REPO_ROOT}/packaging/npm/build_npm_packages.mjs" || fail "npm omits ${bin}"
done

# All 12 canonical backend stems must be present in static manifests/recipes
for manifest in \
  packaging/homebrew/zedpl.rb.tmpl \
  packaging/aur/PKGBUILD.tmpl \
  packaging/omarchy/PKGBUILD.tmpl \
  packaging/copr/zedpl.spec.tmpl \
  packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl \
  packaging/Dockerfile \
  packaging/mise-asdf/bin/install \
  packaging/npm/build_npm_packages.mjs; do
  for stem in "${CANONICAL_STEMS[@]}"; do
    grep -Fq "$stem" "${REPO_ROOT}/${manifest}" \
      || fail "${manifest} missing canonical backend stem ${stem}"
  done
done

# Verify non-bin/lib backend destination dirs across all channels
grep -Fq '(lib/"zed/backends").install' "${REPO_ROOT}/packaging/homebrew/zedpl.rb.tmpl" \
  || fail "homebrew must install backends to lib/zed/backends"
grep -Fq '${pkgdir}/usr/lib/zed/backends/' "${REPO_ROOT}/packaging/aur/PKGBUILD.tmpl" \
  || fail "aur must install backends to /usr/lib/zed/backends/"
grep -Fq '%{buildroot}%{_libdir}/zed/backends/' "${REPO_ROOT}/packaging/copr/zedpl.spec.tmpl" \
  || fail "copr rpm must install backends to %{_libdir}/zed/backends/"
grep -Fq 'dst: "/usr/lib/zed/backends/"' "${REPO_ROOT}/packaging/nfpm.yaml" \
  || fail "nfpm deb must install backends to /usr/lib/zed/backends/"
grep -Fq 'dst: "/usr/lib64/zed/backends/"' "${REPO_ROOT}/packaging/nfpm.yaml" \
  || fail "nfpm rpm must install backends to /usr/lib64/zed/backends/"
grep -Fq '$dir\\lib\\zed\\backends' "${REPO_ROOT}/packaging/scoop/zedpl.json.tmpl" \
  || fail "scoop must reference \$dir\\lib\\zed\\backends"
grep -Fq "Join-Path \$extractDir 'lib\\zed\\backends'" "${REPO_ROOT}/packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl" \
  || fail "chocolatey must verify lib\\zed\\backends"
grep -Fq '/usr/local/lib/zed/backends/' "${REPO_ROOT}/packaging/Dockerfile" \
  || fail "Dockerfile must verify /usr/local/lib/zed/backends/"
! grep -Fq '/usr/local/bin/lib' "${REPO_ROOT}/packaging/Dockerfile" \
  || fail "Dockerfile must not reference /usr/local/bin/lib"
grep -Fq 'publish_winget:' "${REPO_ROOT}/.github/workflows/release.yml" \
  || fail "release.yml missing publish_winget job"
grep -Fq 'zedpl-v.*-windows\.zip$' "${REPO_ROOT}/.github/workflows/release.yml" \
  || fail "release.yml publish_winget missing Windows zip pattern"
pass "static audit across all installers (install.sh, install.ps1, homebrew, aur, omarchy, copr/rpm, nfpm deb+rpm, scoop, winget, choco, docker, mise-asdf, npm)"

# ---------------------------------------------------------------------------
# 2. Render all channel manifests and verify zero bin/lib + 4 binaries
# ---------------------------------------------------------------------------
MOCK_SUMS="${TMP_DIR}/SHA256SUMS.txt"
cat > "$MOCK_SUMS" <<'EOF'
0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef  zedpl-v0.9.1-x86_64-linux.tar.xz
1123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef  zedpl-v0.9.1-aarch64-linux.tar.xz
2123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef  zedpl-v0.9.1-x86_64-macos.tar.xz
3123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef  zedpl-v0.9.1-aarch64-macos.tar.xz
4123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef  zedpl-v0.9.1-x86_64-windows.zip
5123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef  zedpl-v0.9.1-aarch64-windows.zip
EOF
RENDER_OUT="${TMP_DIR}/rendered"
(cd "$REPO_ROOT" && node packaging/render_channel_manifests.mjs v0.9.1 "$MOCK_SUMS" "$RENDER_OUT" >/dev/null)
for rel in \
  homebrew/Formula/zedpl.rb \
  scoop/bucket/zedpl.json \
  aur/PKGBUILD \
  omarchy/PKGBUILD \
  copr/zedpl.spec \
  chocolatey/tools/chocolateyinstall.ps1; do
  [ -s "${RENDER_OUT}/${rel}" ] || fail "rendered manifest missing: ${rel}"
  ! grep -Eiq '(^|[^A-Za-z0-9_])bin[/\\]lib([/\\]|$)|/usr/bin/lib|%\{_bindir\}/lib' "${RENDER_OUT}/${rel}" \
    || fail "rendered manifest contains forbidden bin/lib path: ${rel}"
done
pass "render_channel_manifests.mjs rendered all channel manifests with zero bin/lib"

# ---------------------------------------------------------------------------
# Helper: build mock release archive in a local file:// server dir
# ---------------------------------------------------------------------------
make_mock_archive() {
  local srv_dir="$1"
  local include_cross="$2"
  local poison_bin_lib="$3"
  local pkg_dir="${srv_dir}/pkg"
  local root="${pkg_dir}/zedpl-v0.9.1-${TARGET}"
  local archive="zedpl-v0.9.1-${TARGET}.tar.xz"
  rm -rf "$srv_dir"
  mkdir -p "${root}/bin" "${root}/lib/zed/rt" "${root}/lib/zed/backends"
  local bins=(zedc zedi zedsh)
  if [ "$include_cross" = "1" ]; then
    bins+=(zedc-cross)
  fi
  local b
  for b in "${bins[@]}"; do
    printf '#!/usr/bin/env sh\necho "%s 0.9.1"\n' "$b" > "${root}/bin/${b}"
    chmod 0755 "${root}/bin/${b}"
  done
  printf '!<arch>\nMOCK_PURE_RT_ARCHIVE\n' > "${root}/lib/zed/rt/libzed_rt_pure.a"
  printf 'MOCK_ZED_START_OBJ\n' > "${root}/lib/zed/rt/zed_start.o"
  local stem
  for stem in "${CANONICAL_STEMS[@]}"; do
    printf 'MOCK_BACKEND_%s\n' "$stem" > "${root}/lib/zed/backends/${stem}${DYLIB_EXT}"
    chmod 0755 "${root}/lib/zed/backends/${stem}${DYLIB_EXT}"
  done
  if [ "$poison_bin_lib" = "1" ]; then
    mkdir -p "${root}/bin/lib/zed/backends"
    printf 'POISON\n' > "${root}/bin/lib/zed/backends/libzed_be_x64${DYLIB_EXT}"
  fi
  tar -C "$pkg_dir" -cJf "${srv_dir}/${archive}" "zedpl-v0.9.1-${TARGET}"
  local sha
  if command -v sha256sum >/dev/null 2>&1; then
    sha="$(sha256sum "${srv_dir}/${archive}" | awk '{print $1}')"
  else
    sha="$(shasum -a 256 "${srv_dir}/${archive}" | awk '{print $1}')"
  fi
  printf '%s  %s\n' "$sha" "$archive" > "${srv_dir}/SHA256SUMS.txt"
}

SRV_GOOD="${TMP_DIR}/srv_good"
make_mock_archive "$SRV_GOOD" 1 0

# ---------------------------------------------------------------------------
# 3. Live packaging/install.sh positive tests (default, trailing ///, lib64)
# ---------------------------------------------------------------------------
verify_4bin_and_12backends() {
  local bin_dir="$1"
  local backends_dir="$2"
  local b stem
  [ ! -e "${bin_dir}/lib" ] || fail "forbidden ${bin_dir}/lib exists"
  for b in zedc zedc-cross zedi zedsh; do
    [ -x "${bin_dir}/${b}" ] || fail "missing executable ${bin_dir}/${b}"
    "${bin_dir}/${b}" --version | grep -Fq "0.9.1" || fail "${bin_dir}/${b} --version mismatch"
  done
  for stem in "${CANONICAL_STEMS[@]}"; do
    [ -s "${backends_dir}/${stem}${DYLIB_EXT}" ] \
      || fail "missing canonical backend ${backends_dir}/${stem}${DYLIB_EXT}"
  done
}

# 3a: Default ~/.local/bin -> ~/.local/lib/zed/backends
HOME_DEFAULT="${TMP_DIR}/home_default"
mkdir -p "$HOME_DEFAULT"
HOME="$HOME_DEFAULT" \
ZED_VERSION="v0.9.1" \
ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
ZED_REQUIRE_CROSS=1 \
ZED_REQUIRE_PURE_RT=1 \
ZED_REQUIRE_BACKENDS=1 \
  sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1
verify_4bin_and_12backends "${HOME_DEFAULT}/.local/bin" "${HOME_DEFAULT}/.local/lib/zed/backends"
[ -s "${HOME_DEFAULT}/.local/lib/zed/rt/libzed_rt_pure.a" ] || fail "missing ~/.local/lib/zed/rt/libzed_rt_pure.a"
[ -s "${HOME_DEFAULT}/.local/lib/zed/rt/zed_start.o" ] || fail "missing ~/.local/lib/zed/rt/zed_start.o"
pass "install.sh default install places 4 bins in ~/.local/bin and 12 backends in ~/.local/lib/zed/backends"

# 3b: Trailing slashes custom/bin/// -> custom/lib/zed/backends
CUSTOM_PREFIX="${TMP_DIR}/custom_slash"
HOME="$HOME_DEFAULT" \
ZED_VERSION="v0.9.1" \
ZED_INSTALL_DIR="${CUSTOM_PREFIX}/bin///" \
ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
ZED_REQUIRE_CROSS=1 \
ZED_REQUIRE_BACKENDS=1 \
  sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1
verify_4bin_and_12backends "${CUSTOM_PREFIX}/bin" "${CUSTOM_PREFIX}/lib/zed/backends"
pass "install.sh normalizes trailing /// on ZED_INSTALL_DIR without creating bin/lib"

# 3c: Explicit /usr/local/lib64/zed/backends-style ZED_LIB_DIR override
LIB64_PREFIX="${TMP_DIR}/usr_local_sim"
HOME="$HOME_DEFAULT" \
ZED_VERSION="v0.9.1" \
ZED_INSTALL_DIR="${LIB64_PREFIX}/bin" \
ZED_LIB_DIR="${LIB64_PREFIX}/lib64/zed/backends" \
ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
ZED_REQUIRE_CROSS=1 \
ZED_REQUIRE_BACKENDS=1 \
  sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1
verify_4bin_and_12backends "${LIB64_PREFIX}/bin" "${LIB64_PREFIX}/lib64/zed/backends"
pass "install.sh supports lib64/zed/backends via ZED_LIB_DIR with zero bin/lib"

# ---------------------------------------------------------------------------
# 4. Live packaging/install.sh negative controls (MUST fail closed)
# ---------------------------------------------------------------------------
NEG_PREFIX="${TMP_DIR}/neg_binlib"
for bad_lib in \
  "${NEG_PREFIX}/bin/lib" \
  "${NEG_PREFIX}/bin/lib/zed/backends" \
  "${NEG_PREFIX}/bin//lib/zed/backends"; do
  if HOME="$HOME_DEFAULT" \
     ZED_VERSION="v0.9.1" \
     ZED_INSTALL_DIR="${NEG_PREFIX}/bin" \
     ZED_LIB_DIR="$bad_lib" \
     ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
     ZED_REQUIRE_CROSS=1 \
     ZED_REQUIRE_BACKENDS=1 \
       sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1; then
    fail "install.sh accepted forbidden ZED_LIB_DIR=${bad_lib}"
  fi
  [ ! -e "${NEG_PREFIX}/bin/lib" ] || fail "install.sh created ${NEG_PREFIX}/bin/lib on rejected ZED_LIB_DIR=${bad_lib}"
done
pass "install.sh fails closed on forbidden ZED_LIB_DIR=.../bin/lib (including duplicate //)"

SRV_POISON="${TMP_DIR}/srv_poison"
make_mock_archive "$SRV_POISON" 1 1
POISON_PREFIX="${TMP_DIR}/neg_poison_archive"
if HOME="$HOME_DEFAULT" \
   ZED_VERSION="v0.9.1" \
   ZED_INSTALL_DIR="${POISON_PREFIX}/bin" \
   ZED_DOWNLOAD_BASE_URL="file://${SRV_POISON}" \
   ZED_REQUIRE_CROSS=1 \
   ZED_REQUIRE_BACKENDS=1 \
     sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1; then
  fail "install.sh accepted poisoned archive containing bin/lib"
fi
[ ! -e "${POISON_PREFIX}/bin/lib" ] || fail "install.sh created bin/lib from poisoned archive"
pass "install.sh fails closed on poisoned archive containing bin/lib"

SRV_NOCROSS="${TMP_DIR}/srv_nocross"
make_mock_archive "$SRV_NOCROSS" 0 0
NOCROSS_PREFIX="${TMP_DIR}/neg_nocross"
if HOME="$HOME_DEFAULT" \
   ZED_VERSION="v0.9.1" \
   ZED_INSTALL_DIR="${NOCROSS_PREFIX}/bin" \
   ZED_DOWNLOAD_BASE_URL="file://${SRV_NOCROSS}" \
   ZED_REQUIRE_CROSS=1 \
     sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1; then
  fail "install.sh accepted archive missing zedc-cross when ZED_REQUIRE_CROSS=1"
fi
pass "install.sh fails closed when zedc-cross is missing under ZED_REQUIRE_CROSS=1"

# ---------------------------------------------------------------------------
# 5. Live packaging/mise-asdf/bin/install positive + negative controls
# ---------------------------------------------------------------------------
MISE_PATH="${TMP_DIR}/mise_install"
mkdir -p "$MISE_PATH"
ASDF_INSTALL_VERSION="0.9.1" \
ASDF_INSTALL_PATH="$MISE_PATH" \
ZED_INSTALLER_URL="file://${REPO_ROOT}/packaging/install.sh" \
ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
ZED_REQUIRE_CROSS=1 \
ZED_REQUIRE_BACKENDS=1 \
  sh "${REPO_ROOT}/packaging/mise-asdf/bin/install" >/dev/null 2>&1
verify_4bin_and_12backends "${MISE_PATH}/bin" "${MISE_PATH}/lib/zed/backends"
pass "mise-asdf/bin/install installs 4 bins + 12 backends in sibling lib/zed/backends"

MISE_NEG="${TMP_DIR}/mise_neg"
mkdir -p "$MISE_NEG"
for bad_lib in \
  "${MISE_NEG}/bin/lib/zed/backends" \
  "${MISE_NEG}/bin//lib/zed/backends"; do
  if ASDF_INSTALL_VERSION="0.9.1" \
     ASDF_INSTALL_PATH="$MISE_NEG" \
     ZED_INSTALLER_URL="file://${REPO_ROOT}/packaging/install.sh" \
     ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
     ZED_LIB_DIR="$bad_lib" \
     ZED_REQUIRE_CROSS=1 \
     ZED_REQUIRE_BACKENDS=1 \
       sh "${REPO_ROOT}/packaging/mise-asdf/bin/install" >/dev/null 2>&1; then
    fail "mise-asdf/bin/install accepted forbidden ZED_LIB_DIR=${bad_lib}"
  fi
  [ ! -e "${MISE_NEG}/bin/lib" ] || fail "mise-asdf created ${MISE_NEG}/bin/lib"
done
pass "mise-asdf/bin/install fails closed on forbidden bin/lib and bin//lib"

# ---------------------------------------------------------------------------
# 6. Automatic PATH registration RTG tests (install.sh, install.ps1, scoop)
# ---------------------------------------------------------------------------
# 6a: When install dir IS already in PATH (e.g. ~/.local/bin on Linux), install.sh must NOT modify rc files.
HOME_IN_PATH="${TMP_DIR}/home_in_path"
mkdir -p "$HOME_IN_PATH"
HOME="$HOME_IN_PATH" \
SHELL="/bin/bash" \
PATH="${HOME_IN_PATH}/.local/bin:${PATH}" \
ZED_VERSION="v0.9.1" \
ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
  sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1
[ ! -e "${HOME_IN_PATH}/.bashrc" ] || fail "install.sh modified ~/.bashrc even though ~/.local/bin was already in PATH"
[ ! -e "${HOME_IN_PATH}/.profile" ] || fail "install.sh modified ~/.profile even though ~/.local/bin was already in PATH"
pass "install.sh leaves shell profiles untouched when install dir is already in PATH"

# 6b: When install dir is NOT in PATH (bash, preserving missing trailing newline, idempotent on 2nd run).
HOME_BASH="${TMP_DIR}/home_bash_path"
mkdir -p "$HOME_BASH"
printf 'export FOO=bar' > "${HOME_BASH}/.bashrc" # intentionally no trailing newline
HOME="$HOME_BASH" \
SHELL="/bin/bash" \
ZED_VERSION="v0.9.1" \
ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
  sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1
grep -Fxq 'export FOO=bar' "${HOME_BASH}/.bashrc" || fail "install.sh corrupted line without trailing newline in ~/.bashrc"
grep -Fq "${HOME_BASH}/.local/bin" "${HOME_BASH}/.bashrc" || fail "install.sh did not add ~/.local/bin to ~/.bashrc"
RC_LINES_1="$(wc -l < "${HOME_BASH}/.bashrc" | tr -d '[:space:]')"
# Re-run: must be 100% idempotent (zero duplicate entries).
HOME="$HOME_BASH" \
SHELL="/bin/bash" \
ZED_VERSION="v0.9.1" \
ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
  sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1
RC_LINES_2="$(wc -l < "${HOME_BASH}/.bashrc" | tr -d '[:space:]')"
[ "$RC_LINES_1" -eq "$RC_LINES_2" ] || fail "install.sh duplicated PATH line in ~/.bashrc on re-run (${RC_LINES_1} -> ${RC_LINES_2})"
pass "install.sh adds missing bin dir to ~/.bashrc (preserves missing LF, idempotent on re-run)"

# 6c: zsh (~/.zshrc) and fish (~/.config/fish/config.fish) + ZED_NO_MODIFY_PATH=1 opt-out.
HOME_ZSH="${TMP_DIR}/home_zsh_path"
mkdir -p "$HOME_ZSH"
HOME="$HOME_ZSH" \
ZDOTDIR="" \
SHELL="/bin/zsh" \
ZED_VERSION="v0.9.1" \
ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
  sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1
grep -Fq "${HOME_ZSH}/.local/bin" "${HOME_ZSH}/.zshrc" || fail "install.sh did not add bin dir to ~/.zshrc"

HOME_FISH="${TMP_DIR}/home_fish_path"
mkdir -p "$HOME_FISH"
HOME="$HOME_FISH" \
XDG_CONFIG_HOME="${HOME_FISH}/.config" \
SHELL="/usr/bin/fish" \
ZED_VERSION="v0.9.1" \
ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
  sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1
grep -Fq "${HOME_FISH}/.local/bin" "${HOME_FISH}/.config/fish/config.fish" || fail "install.sh did not add bin dir to fish config"

HOME_NOMOD="${TMP_DIR}/home_nomod"
mkdir -p "$HOME_NOMOD"
HOME="$HOME_NOMOD" \
SHELL="/bin/bash" \
ZED_NO_MODIFY_PATH=1 \
ZED_VERSION="v0.9.1" \
ZED_DOWNLOAD_BASE_URL="file://${SRV_GOOD}" \
  sh "${REPO_ROOT}/packaging/install.sh" >/dev/null 2>&1
[ ! -e "${HOME_NOMOD}/.bashrc" ] || fail "install.sh modified ~/.bashrc despite ZED_NO_MODIFY_PATH=1"
pass "install.sh updates zsh/fish profiles when missing from PATH and honors ZED_NO_MODIFY_PATH=1"

# 6d: Static verification of install.ps1 (Machine + User + process PATH) and Scoop env_add_path.
grep -Fq 'AlreadyInMachinePath' "${REPO_ROOT}/packaging/install.ps1" || fail "install.ps1 missing Machine PATH check"
grep -Fq 'InProcPath' "${REPO_ROOT}/packaging/install.ps1" || fail "install.ps1 missing current-session PATH update"
grep -Fq '"env_add_path": "bin"' "${REPO_ROOT}/packaging/scoop/zedpl.json.tmpl" || fail "scoop manifest missing env_add_path: bin"
pass "install.ps1 (Machine+User+session PATH) and Scoop (env_add_path: bin) verified"

printf 'ALL_INSTALLERS_4BIN_LIBDIRS_RTG_PASSED (%d checks)\n' "$PASS_COUNT"
