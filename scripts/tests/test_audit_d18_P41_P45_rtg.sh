#!/usr/bin/env bash
# Delta-18 P41-P45 RED-then-GREEN verification suite:
#   P41: build_v091_4bins_and_zabi_plugins.sh --mode bins uses real main.zed entrypoints & pure-Zed libzed_rt_pure.a (s1_tty_is_tty)
#   P42: build_v091_4bins_and_zabi_plugins.sh & build_backend_dynlibs.sh refuse host-only cross-target
#        fallback and verify ELF/PE/Mach-O/Wasm header magic + machine/cputype
#   P43: zabi_plugin_manifest.zed audit_platform_install_layout verifies prefix + lib/lib64 sibling layout
#        (compiled & executed natively under ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, Zero-C-Shim)
#   P44: build_v091_4bins_and_zabi_plugins.sh --allow-c-plugins fails when nm is absent unless --skip-plugin-verify is passed
#   P45: packaging/mise-asdf/bin/install refuses all 8 bin/lib and bin/lib64 patterns before calling install.sh
unset BASH_ENV
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"

STAGE2="${ZED_STAGE2_COMPILER:-${ZEDC:-${ZED_COMPILER:-}}}"
if [ -z "$STAGE2" ]; then
  for cand in /working_dir/stage2_latest /tmp/stage2_latest "$(command -v zedc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      STAGE2="$cand"
      break
    fi
  done
fi

PASS_COUNT=0
FAIL_COUNT=0

pass() {
  PASS_COUNT=$((PASS_COUNT + 1))
  printf 'PASS [%d]: %s\n' "$PASS_COUNT" "$*"
}

fail() {
  FAIL_COUNT=$((FAIL_COUNT + 1))
  printf 'FAIL [%d]: %s\n' "$FAIL_COUNT" "$*" >&2
}

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/test_d18_p41_p45.XXXXXX")"
P43_TMP_ZED="${REPO_ROOT}/zed/selfhost/bins/.tmp_p43_rtg_test_$$.zed"
cleanup() {
  rm -rf "$TMP_DIR"
  rm -f "$P43_TMP_ZED"
}
trap cleanup EXIT

# Build a fast mock Zed compiler for exercising build_v091_4bins_and_zabi_plugins.sh end-to-end
# without needing multi-GB RAM for compiling full compiler graphs. It records every emit-obj
# source path and emits a real freestanding host ELF object referencing s1_tty_is_tty (resolved
# from pure-Zed libzed_rt_pure.a with ZERO C shims).
MOCK_ZEDC="${TMP_DIR}/mock_zedc"
MOCK_LOG="${TMP_DIR}/mock_zedc.log"
cat > "$MOCK_ZEDC" <<'EOF'
#!/usr/bin/env bash
unset BASH_ENV
set -euo pipefail
cmd="${1:-}"
shift || true
if [ "$cmd" = "emit-obj" ]; then
  src="$1"
  out="$2"
  printf 'emit-obj|%s|%s\n' "$src" "$out" >> "${MOCK_ZEDC_LOG}"
  cfile="${out}.c"
  if [ "${MOCK_REQUIRE_TTY:-0}" = "1" ]; then
    cat > "$cfile" <<'CEOF'
#include <stdint.h>
extern int64_t s1_tty_is_tty(void);
int64_t zed_main(int64_t m) {
    (void)m;
    volatile int64_t t = s1_tty_is_tty();
    (void)t;
    return 0;
}
CEOF
  else
    cat > "$cfile" <<'CEOF'
#include <stdint.h>
int64_t zed_main(int64_t m) { (void)m; return 0; }
CEOF
  fi
  cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "$cfile" -o "$out"
  rm -f "$cfile"
  exit 0
fi
if [ "$cmd" = "check" ]; then
  exit 0
fi
exit 0
EOF
chmod +x "$MOCK_ZEDC"

# Build a fast hermetic freestanding pure-Zed mock runtime bundle (libzed_rt_pure.a + zed_start.o)
# with ZERO rt_shim.c / mcp_tty_bridge.c dependency for P41/P42/P44 mock-compiler tests.
MOCK_PURE_RT_DIR="${TMP_DIR}/mock_pure_rt"
mkdir -p "$MOCK_PURE_RT_DIR"
cat > "${MOCK_PURE_RT_DIR}/zed_start.c" <<'EOF'
#include <stdint.h>
extern int64_t zed_main(int64_t m);
void _start(void) {
    int64_t rc = zed_main(0);
    long code = (rc == 0) ? 0 : ((rc >= 1 && rc <= 123) ? (long)rc : 123);
    __asm__ volatile("syscall" :: "a"(231L), "D"(code) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
EOF
cat > "${MOCK_PURE_RT_DIR}/tty_pure.c" <<'EOF'
#include <stdint.h>
int64_t g_s1_live_objects = 0;
void s1_init_argv(int argc, char **argv) { (void)argc; (void)argv; }
int64_t s1_verify_live_zero(void) { return 0; }
int64_t s1_int_return_main(int64_t v) { return v; }
int64_t s1_tty_is_tty(void) { return 0; }
EOF
cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables \
  -c "${MOCK_PURE_RT_DIR}/zed_start.c" -o "${MOCK_PURE_RT_DIR}/zed_start.o"
cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables \
  -c "${MOCK_PURE_RT_DIR}/tty_pure.c" -o "${MOCK_PURE_RT_DIR}/tty_pure.o"
ar rcs "${MOCK_PURE_RT_DIR}/libzed_rt_pure.a" "${MOCK_PURE_RT_DIR}/tty_pure.o"
MOCK_PURE_AR="${MOCK_PURE_RT_DIR}/libzed_rt_pure.a"
MOCK_PURE_START="${MOCK_PURE_RT_DIR}/zed_start.o"

# ---------------------------------------------------------------------------
# P41: default mode (and explicit --mode bins) must use real bins/*/main.zed
#      entrypoints (never *_rtg_tests.zed) and link s1_tty_is_tty cleanly from
#      pure-Zed libzed_rt_pure.a (Zero-C-Shim).
# ---------------------------------------------------------------------------
: > "$MOCK_LOG"
P41_OUT="${TMP_DIR}/p41_out"
if MOCK_REQUIRE_TTY=1 MOCK_ZEDC_LOG="$MOCK_LOG" bash "${REPO_ROOT}/scripts/build_v091_4bins_and_zabi_plugins.sh" \
    --out-dir "$P41_OUT" \
    --compiler "$MOCK_ZEDC" \
    --pure-rt-archive "$MOCK_PURE_AR" \
    --pure-start-obj "$MOCK_PURE_START" >"${TMP_DIR}/p41.log" 2>&1; then
  if grep -Fq "zed/selfhost/bins/zedc_host/main.zed|" "$MOCK_LOG" \
      && ! grep -Fq "zedc_host_rtg_tests.zed" "$MOCK_LOG" \
      && grep -Fq "zed/selfhost/bins/zedc_cross/main.zed|" "$MOCK_LOG" \
      && grep -Fq "zed/selfhost/bins/zedi/main.zed|" "$MOCK_LOG" \
      && grep -Fq "zed/selfhost/bins/zedsh/main.zed|" "$MOCK_LOG"; then
    pass "P41: default build mode compiles all 4 real bins/*/main.zed entrypoints and links pure-Zed libzed_rt_pure.a (s1_tty_is_tty)"
  else
    fail "P41: default build mode used wrong entrypoint(s): $(cat "$MOCK_LOG")"
  fi
else
  fail "P41: default build mode build/link failed (missing pure-Zed s1_tty_is_tty or broken entry): $(tail -n 5 "${TMP_DIR}/p41.log")"
fi

# ---------------------------------------------------------------------------
# P42: Foreign --target must fail closed (never emit host ELF under foreign name),
#      and build_backend_dynlibs.sh must refuse foreign arch without cross-cc
#      and reject mismatched binary headers.
# ---------------------------------------------------------------------------
HOST_M="$(uname -m)"
if [ "$HOST_M" = "x86_64" ] || [ "$HOST_M" = "amd64" ]; then
  FOREIGN_LINUX_TARGET="aarch64-linux"
  FOREIGN_DYNLIB_ARCH="arm64"
else
  FOREIGN_LINUX_TARGET="x86_64-linux"
  FOREIGN_DYNLIB_ARCH="x86_64"
fi

P42_OUT_A="${TMP_DIR}/p42_out_a"
if MOCK_ZEDC_LOG="$MOCK_LOG" bash "${REPO_ROOT}/scripts/build_v091_4bins_and_zabi_plugins.sh" \
    --out-dir "$P42_OUT_A" \
    --mode bins \
    --target "$FOREIGN_LINUX_TARGET" \
    --compiler "$MOCK_ZEDC" \
    --pure-rt-archive "$MOCK_PURE_AR" \
    --pure-start-obj "$MOCK_PURE_START" >"${TMP_DIR}/p42a.log" 2>&1; then
  fail "P42a: build_v091_4bins_and_zabi_plugins.sh accepted foreign target ${FOREIGN_LINUX_TARGET} on ${HOST_M} host"
else
  pass "P42a: build_v091_4bins_and_zabi_plugins.sh rejected foreign target ${FOREIGN_LINUX_TARGET}"
fi

P42_OUT_B="${TMP_DIR}/p42_out_b"
if MOCK_ZEDC_LOG="$MOCK_LOG" bash "${REPO_ROOT}/scripts/build_v091_4bins_and_zabi_plugins.sh" \
    --out-dir "$P42_OUT_B" \
    --mode bins \
    --target x86_64-windows \
    --compiler "$MOCK_ZEDC" \
    --pure-rt-archive "$MOCK_PURE_AR" \
    --pure-start-obj "$MOCK_PURE_START" >"${TMP_DIR}/p42b.log" 2>&1; then
  fail "P42b: build_v091_4bins_and_zabi_plugins.sh accepted foreign target x86_64-windows on Linux host"
else
  pass "P42b: build_v091_4bins_and_zabi_plugins.sh rejected foreign target x86_64-windows"
fi

P42_OUT_C="${TMP_DIR}/p42_out_c"
if bash "${REPO_ROOT}/scripts/build_backend_dynlibs.sh" \
    --out-dir "$P42_OUT_C" \
    --format elf \
    --arch "$FOREIGN_DYNLIB_ARCH" \
    -q >"${TMP_DIR}/p42c.log" 2>&1; then
  fail "P42c: build_backend_dynlibs.sh --format elf --arch ${FOREIGN_DYNLIB_ARCH} succeeded on ${HOST_M} host without cross-cc"
else
  pass "P42c: build_backend_dynlibs.sh rejected foreign ELF arch ${FOREIGN_DYNLIB_ARCH} without cross-cc"
fi

# P42d: Even if caller passes a bogus --cc that silently emits host-arch ELF when arm64 was requested,
# binary header/machine verification must catch it and fail closed.
FAKE_CROSS_CC="${TMP_DIR}/fake_cross_cc"
cat > "$FAKE_CROSS_CC" <<'EOF'
#!/usr/bin/env sh
exec cc "$@"
EOF
chmod +x "$FAKE_CROSS_CC"
P42_OUT_D="${TMP_DIR}/p42_out_d"
if bash "${REPO_ROOT}/scripts/build_backend_dynlibs.sh" \
    --out-dir "$P42_OUT_D" \
    --format elf \
    --arch "$FOREIGN_DYNLIB_ARCH" \
    --cc "$FAKE_CROSS_CC" \
    -q >"${TMP_DIR}/p42d.log" 2>&1; then
  fail "P42d: build_backend_dynlibs.sh failed to catch e_machine mismatch from spoofed --cc"
else
  pass "P42d: build_backend_dynlibs.sh caught e_machine mismatch from spoofed --cc"
fi

# ---------------------------------------------------------------------------
# P43: Native pure-Zed RTG test for zabi_plugin_manifest.audit_platform_install_layout
#      running under ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 (0 leaks).
# ---------------------------------------------------------------------------
if [ -n "$STAGE2" ] && [ -x "$STAGE2" ]; then
  cat > "$P43_TMP_ZED" <<'EOF'
//! Native RTG test for P43 (`zabi_plugin_manifest.audit_platform_install_layout`).

PortCaps = [];

import bins.zabi_plugin_manifest.{
    PlatformInstallLayout,
    audit_platform_install_layout,
    platform_install_layout,
};

main() -> int {
    l_loc = platform_install_layout(#platLinuxLocal, "/opt/localuser");
    l_deb = platform_install_layout(#platLinuxDeb, "/usr");
    l_rpm = platform_install_layout(#platLinuxRpm, "/usr");
    l_mac = platform_install_layout(#platMacosLocal, "/Users/dev");
    l_brw = platform_install_layout(#platMacosHomebrew, "/opt/homebrew");
    l_win = platform_install_layout(#platWindowsSibling, "C:\\Program Files\\zedpl");
    l_was = platform_install_layout(#platWasiBundle, "/opt/zed-wasi");
    if !audit_platform_install_layout(l_loc)
        || !audit_platform_install_layout(l_deb)
        || !audit_platform_install_layout(l_rpm)
        || !audit_platform_install_layout(l_mac)
        || !audit_platform_install_layout(l_brw)
        || !audit_platform_install_layout(l_win)
        || !audit_platform_install_layout(l_was) {
        return 10;
    }
    bad_other = PlatformInstallLayout(
        platform: #platLinuxDeb,
        bin_dir: "/usr/bin",
        backends_dir: "/srv/other/backends",
        dylib_ext: ".so",
        exe_ext: "",
        requires_macos_jit_entitlement: false,
    );
    bad_prefix = PlatformInstallLayout(
        platform: #platLinuxDeb,
        bin_dir: "/usr/bin",
        backends_dir: "/opt/lib/zed/backends",
        dylib_ext: ".so",
        exe_ext: "",
        requires_macos_jit_entitlement: false,
    );
    bad_subpath = PlatformInstallLayout(
        platform: #platLinuxDeb,
        bin_dir: "/usr/bin",
        backends_dir: "/usr/lib/other",
        dylib_ext: ".so",
        exe_ext: "",
        requires_macos_jit_entitlement: false,
    );
    bad_win = PlatformInstallLayout(
        platform: #platWindowsSibling,
        bin_dir: "C:\\Program Files\\zedpl\\bin",
        backends_dir: "D:\\other\\lib\\zed\\backends",
        dylib_ext: ".dll",
        exe_ext: ".exe",
        requires_macos_jit_entitlement: false,
    );
    if audit_platform_install_layout(bad_other) {
        return 21;
    }
    if audit_platform_install_layout(bad_prefix) {
        return 22;
    }
    if audit_platform_install_layout(bad_subpath) {
        return 23;
    }
    if audit_platform_install_layout(bad_win) {
        return 24;
    }
    0
}
EOF
  P43_PURE_AR="${ZED_RT_PURE_ARCHIVE:-}"
  P43_PURE_START="${ZED_START_OBJ:-}"
  P43_LD="${ZED_LD:-$(command -v ld.lld 2>/dev/null || command -v ld 2>/dev/null || true)}"
  if [ -z "$P43_PURE_AR" ] && [ -z "$P43_PURE_START" ]; then
    SIB_RT="$(cd "$(dirname "$STAGE2")/.." 2>/dev/null && pwd)/lib/zed/rt"
    if [ -s "${SIB_RT}/libzed_rt_pure.a" ] && [ -s "${SIB_RT}/zed_start.o" ]; then
      P43_PURE_AR="${SIB_RT}/libzed_rt_pure.a"
      P43_PURE_START="${SIB_RT}/zed_start.o"
    else
      bash "${REPO_ROOT}/scripts/build_pure_zed_release.sh" stage-pure-rt \
        --stage-dir "${TMP_DIR}/p43_pure_rt" \
        --compiler "$STAGE2" >"${TMP_DIR}/p43_rt.log" 2>&1
      P43_PURE_AR="${TMP_DIR}/p43_pure_rt/lib/zed/rt/libzed_rt_pure.a"
      P43_PURE_START="${TMP_DIR}/p43_pure_rt/lib/zed/rt/zed_start.o"
    fi
  fi
  if [ -n "$P43_LD" ] && "$STAGE2" emit-obj "$P43_TMP_ZED" "${TMP_DIR}/p43.o" >"${TMP_DIR}/p43_compile.log" 2>&1 \
      && "$P43_LD" -static -nostdlib --build-id=none --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap -e _start \
           "$P43_PURE_START" "${TMP_DIR}/p43.o" \
           --start-group "$P43_PURE_AR" --end-group \
           -o "${TMP_DIR}/p43_bin" \
      && chmod 0755 "${TMP_DIR}/p43_bin" \
      && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "${TMP_DIR}/p43_bin"; then
    pass "P43: native RTG zabi_plugin_manifest.audit_platform_install_layout rejects non-sibling layouts (Zero-C-Shim, 0 leaks)"
  else
    fail "P43: native RTG zabi_plugin_manifest.audit_platform_install_layout failed (rc=$?)"
  fi
else
  fail "P43: ZED_STAGE2_COMPILER not available for native RTG test"
fi

# ---------------------------------------------------------------------------
# P44: Missing nm must fail closed unless --skip-plugin-verify is passed.
# ---------------------------------------------------------------------------
NO_NM_BIN="${TMP_DIR}/no_nm_bin"
mkdir -p "$NO_NM_BIN"
for tool in bash sh awk sed grep tr sort wc cp rm mkdir chmod mktemp uname cat basename dirname \
            cc gcc clang ld ld.lld as ar strip sha256sum shasum python3 od head tail env readelf find; do
  if p="$(command -v "$tool" 2>/dev/null || true)" && [ -n "$p" ]; then
    ln -sf "$p" "${NO_NM_BIN}/${tool}"
  fi
done

P44_OUT_A="${TMP_DIR}/p44_out_a"
if PATH="$NO_NM_BIN" MOCK_ZEDC_LOG="$MOCK_LOG" bash "${REPO_ROOT}/scripts/build_v091_4bins_and_zabi_plugins.sh" \
    --out-dir "$P44_OUT_A" \
    --mode bins \
    --allow-c-plugins \
    --compiler "$MOCK_ZEDC" \
    --pure-rt-archive "$MOCK_PURE_AR" \
    --pure-start-obj "$MOCK_PURE_START" >"${TMP_DIR}/p44a.log" 2>&1; then
  fail "P44a: build_v091_4bins_and_zabi_plugins.sh silently passed when nm is missing"
else
  pass "P44a: build_v091_4bins_and_zabi_plugins.sh failed closed when nm is missing"
fi

P44_OUT_B="${TMP_DIR}/p44_out_b"
if PATH="$NO_NM_BIN" MOCK_ZEDC_LOG="$MOCK_LOG" bash "${REPO_ROOT}/scripts/build_v091_4bins_and_zabi_plugins.sh" \
    --out-dir "$P44_OUT_B" \
    --mode bins \
    --skip-plugin-verify \
    --compiler "$MOCK_ZEDC" \
    --pure-rt-archive "$MOCK_PURE_AR" \
    --pure-start-obj "$MOCK_PURE_START" >"${TMP_DIR}/p44b.log" 2>&1; then
  pass "P44b: build_v091_4bins_and_zabi_plugins.sh succeeded when nm is missing and --skip-plugin-verify is set"
else
  fail "P44b: build_v091_4bins_and_zabi_plugins.sh failed even with --skip-plugin-verify: $(tail -n 5 "${TMP_DIR}/p44b.log")"
fi

# ---------------------------------------------------------------------------
# P45: packaging/mise-asdf/bin/install must refuse all 8 bin/lib + bin/lib64
#      patterns BEFORE invoking install.sh.
# ---------------------------------------------------------------------------
MOCK_INSTALL_SH="${TMP_DIR}/mock_install.sh"
cat > "$MOCK_INSTALL_SH" <<'EOF'
#!/usr/bin/env sh
echo "ERROR: mock install.sh should never have been invoked for ZED_LIB_DIR=$ZED_LIB_DIR" >&2
exit 99
EOF
chmod +x "$MOCK_INSTALL_SH"

P45_OK=1
for bad_dir in \
  "bin/lib" \
  "bin/lib/zed/backends" \
  "/opt/x/bin/lib" \
  "/opt/x/bin/lib/zed/backends" \
  "bin/lib64" \
  "bin/lib64/zed/backends" \
  "/opt/x/bin/lib64" \
  "/opt/x/bin/lib64/zed" \
  "/opt/x/bin//lib64/zed/backends"; do
  set +e
  ASDF_INSTALL_VERSION=0.9.1 \
  ASDF_INSTALL_PATH="${TMP_DIR}/mise_dst" \
  ZED_INSTALLER_URL="file://${MOCK_INSTALL_SH}" \
  ZED_LIB_DIR="$bad_dir" \
    sh "${REPO_ROOT}/packaging/mise-asdf/bin/install" >"${TMP_DIR}/p45.log" 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ]; then
    fail "P45: mise-asdf installer did not refuse ZED_LIB_DIR=${bad_dir} before install.sh (rc=${rc})"
    P45_OK=0
  fi
done
if [ "$P45_OK" -eq 1 ]; then
  pass "P45: packaging/mise-asdf/bin/install refused all bin/lib and bin/lib64 patterns before calling install.sh"
fi

echo "==> Summary: PASS=${PASS_COUNT} FAIL=${FAIL_COUNT}"
[ "$FAIL_COUNT" -eq 0 ]
