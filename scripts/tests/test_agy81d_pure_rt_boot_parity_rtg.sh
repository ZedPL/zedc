#!/usr/bin/env bash
# RED->GREEN regression suite for agy81d (BOOT v28 pure-RT & release bootstrap parity):
#   - B1: Dynamic auto-discovery of ALL zed/prelude/rt_exports_s1_{gap,tail}/*.zed units (85 members)
#   - B2: parseOwnDeclaredSymbols + objcopy --localize-symbols eliminating s2/s3 duplicate globals
#   - B3: emit_boot_obj ZED_RT_STRICT=1 + 6-stage boot-fixpoint subcommand & dry-run / negative controls
#   - B4: slab_wrap_sys_mmap/munmap -> __wrap___rt_sys_mmap/munmap + --wrap flags in both linkers
#   - B5: --valgrind-slab opt-in archive builder (86 members) + Archive Control 0 enforcement
#   - B7: readelf -r Perceus RC reloc telemetry + delta, pre-strip nm tree-shake audit, zero
#         E_HOST_ONLY_COMPILER byte scan, 12 ZABI v1 plugin audit, fixpoint check, atomic receipt
#   - pi80g B3: packaging/omarchy/sync_omarchy_repo.sh prunes stale zedpl-bin-*.pkg.tar.zst blobs
set -euo pipefail
unset BASH_ENV

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
BUILD_SH="${REPO_ROOT}/scripts/build_pure_zed_release.sh"
FOUR_BINS_SH="${REPO_ROOT}/scripts/build_v091_4bins_and_zabi_plugins.sh"
OMARCHY_SYNC_SH="${REPO_ROOT}/packaging/omarchy/sync_omarchy_repo.sh"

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

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/test_agy81d_rtg.XXXXXX")"
cleanup() {
  rm -rf "$TMP_DIR"
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

# ----------------------------------------------------------------------------
# T0: Bash syntax + zero python3 mandate across all touched scripts
# ----------------------------------------------------------------------------
if bash -n "$BUILD_SH" && bash -n "$FOUR_BINS_SH" && bash -n "$OMARCHY_SYNC_SH"; then
  pass "T0a: bash -n syntax checks pass on all 3 scripts"
else
  fail "T0a: bash -n syntax failure"
fi

if ! grep -Eq '\bpython3\b' "$BUILD_SH" "$OMARCHY_SYNC_SH"; then
  pass "T0b: zero python3 invocations in build_pure_zed_release.sh and sync_omarchy_repo.sh"
else
  fail "T0b: unexpected python3 token found"
fi

# ----------------------------------------------------------------------------
# T1 (B1): No hardcoded stale GAP_UNITS list; dynamic auto-discovery finds 39 gap + 23 tail
# ----------------------------------------------------------------------------
if grep -Fq 'const GAP_UNITS = [' "$BUILD_SH"; then
  fail "T1a: stale hardcoded GAP_UNITS array still present in build_pure_zed_release.sh"
else
  pass "T1a: stale hardcoded GAP_UNITS removed from build_pure_zed_release.sh"
fi

DISC_OUT="$(node - "$REPO_ROOT" <<'NODE'
const fs = require("node:fs");
const path = require("node:path");
const [repoRoot] = process.argv.slice(2);
const SKIP = [
  "_rtg_tests", "_tests", "_test", "_hw_harness", "_harness",
  "_showcase_app", "_showcase", "_real_app", "_app",
  "_elf_glue", "_elf_stubs", "_manifest", "_manifest_table",
];
function strip(src) {
  let out = "", i = 0, n = src.length, bd = 0, inS = false;
  while (i < n) {
    const c = src[i], nx = i + 1 < n ? src[i + 1] : "";
    if (bd > 0) {
      if (c === "/" && nx === "*") { bd++; out += "  "; i += 2; }
      else if (c === "*" && nx === "/") { bd--; out += "  "; i += 2; }
      else { out += c === "\n" ? "\n" : " "; i++; }
    } else if (inS) {
      if (c === "\\" && i + 1 < n) { out += "  "; i += 2; }
      else if (c === '"') { inS = false; out += '"'; i++; }
      else { out += c === "\n" ? "\n" : " "; i++; }
    } else if (c === "/" && nx === "/") {
      while (i < n && src[i] !== "\n") { out += " "; i++; }
    } else if (c === "/" && nx === "*") {
      bd = 1; out += "  "; i += 2;
    } else if (c === '"') {
      inS = true; out += '"'; i++;
    } else {
      out += c; i++;
    }
  }
  return out;
}
function disc(rel) {
  const d = path.join(repoRoot, rel);
  return fs.readdirSync(d).filter((f) => f.endsWith(".zed")).sort().filter((f) => {
    const stem = f.slice(0, -4);
    if (SKIP.some((s) => stem.endsWith(s))) return false;
    const cleaned = strip(fs.readFileSync(path.join(d, f), "utf8"));
    return !/^[ \t]*main\s*\(/m.test(cleaned);
  });
}
const gaps = disc("zed/prelude/rt_exports_s1_gap");
const tails = disc("zed/prelude/rt_exports_s1_tail");
console.log(JSON.stringify({
  gapCount: gaps.length,
  tailCount: tails.length,
  totalDefaultMembers: 16 + 7 + gaps.length + tails.length,
  hasMapBorrow: gaps.includes("s1_gap_map_borrow.zed"),
  hasFsMeta: gaps.includes("s1_gap_fs_meta.zed"),
  hasNetDns: gaps.includes("s1_gap_net_dns.zed"),
  hasSchedPark: gaps.includes("s1_gap_sched_park.zed"),
  hasStmRt: gaps.includes("s1_gap_stm_rt.zed"),
  hasParPool: gaps.includes("s1_gap_par_pool.zed"),
  hasActorChan: gaps.includes("s1_gap_actor_chan.zed"),
  hasUserDl: gaps.includes("s1_gap_zabi_user_dl.zed"),
  skippedMiniDriver: !gaps.includes("s1_gap_mini_driver.zed"),
}));
NODE
)"
if printf '%s\n' "$DISC_OUT" | grep -Fq '"gapCount":39' \
  && printf '%s\n' "$DISC_OUT" | grep -Fq '"tailCount":23' \
  && printf '%s\n' "$DISC_OUT" | grep -Fq '"totalDefaultMembers":85' \
  && printf '%s\n' "$DISC_OUT" | grep -Fq '"hasMapBorrow":true' \
  && printf '%s\n' "$DISC_OUT" | grep -Fq '"hasFsMeta":true' \
  && printf '%s\n' "$DISC_OUT" | grep -Fq '"hasNetDns":true' \
  && printf '%s\n' "$DISC_OUT" | grep -Fq '"hasSchedPark":true' \
  && printf '%s\n' "$DISC_OUT" | grep -Fq '"hasStmRt":true' \
  && printf '%s\n' "$DISC_OUT" | grep -Fq '"hasParPool":true' \
  && printf '%s\n' "$DISC_OUT" | grep -Fq '"hasActorChan":true' \
  && printf '%s\n' "$DISC_OUT" | grep -Fq '"hasUserDl":true' \
  && printf '%s\n' "$DISC_OUT" | grep -Fq '"skippedMiniDriver":true'; then
  pass "T1b: dynamic auto-discovery finds 39 gap + 23 tail -> 85 members (including map_borrow, fs_meta, net_dns, sched, stm, par, chan, user_dl)"
else
  fail "T1b: unexpected auto-discovery counts: ${DISC_OUT}"
fi

# ----------------------------------------------------------------------------
# T2 (B2): parseOwnDeclaredSymbols + bare-symbol localization present in build_pure_zed_release.sh
# ----------------------------------------------------------------------------
if grep -Fq 'function parseOwnDeclaredSymbols(' "$BUILD_SH" \
  && grep -Fq '!ownDeclared.has(s)' "$BUILD_SH"; then
  pass "T2: parseOwnDeclaredSymbols + bare-symbol localization wired in compileOne"
else
  fail "T2: parseOwnDeclaredSymbols missing in build_pure_zed_release.sh"
fi

# ----------------------------------------------------------------------------
# T3 (B3/B4): --wrap=__rt_sys_mmap/munmap, slab_wrap_sys_m* redefs, ZED_RT_STRICT=1
# ----------------------------------------------------------------------------
LINK_CMD_OUT="$(bash "$BUILD_SH" print-link-cmd --target x86_64-linux --ld ld.lld)"
if printf '%s\n' "$LINK_CMD_OUT" | grep -Fq -- '--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap'; then
  pass "T3a: print-link-cmd emits --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap"
else
  fail "T3a: print-link-cmd missing --wrap flags: ${LINK_CMD_OUT}"
fi

if grep -Fq '["slab_wrap_sys_mmap", "__wrap___rt_sys_mmap"]' "$BUILD_SH" \
  && grep -Fq '["slab_wrap_sys_munmap", "__wrap___rt_sys_munmap"]' "$BUILD_SH" \
  && grep -Fq -- '--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap' "$FOUR_BINS_SH" \
  && grep -Fq 'ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1' "$BUILD_SH" \
  && grep -Fq 'ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1' "$FOUR_BINS_SH"; then
  pass "T3b: slab_wrap_sys_m* redefs, --wrap flags, and ZED_RT_STRICT=1 present in both build scripts"
else
  fail "T3b: missing slab_wrap_sys_m* redefs, --wrap flags, or ZED_RT_STRICT=1"
fi

# ----------------------------------------------------------------------------
# T4 (B5): --valgrind-slab CLI dry-run + Archive Control 0 RED->GREEN enforcement
# ----------------------------------------------------------------------------
MOCK_COMP="${TMP_DIR}/mock_comp"
printf '#!/usr/bin/env bash\necho "mock-zed 0.9.1"\n' > "$MOCK_COMP"
chmod +x "$MOCK_COMP"

VG_DRY="$(bash "$BUILD_SH" stage-pure-rt --stage-dir "${TMP_DIR}/vg_dry" --compiler "$MOCK_COMP" --valgrind-slab --dry-run)"
if printf '%s\n' "$VG_DRY" | grep -Fq 'valgrind_slab=1 archive=libzed_rt_pure_valgrind.a'; then
  pass "T4a: stage-pure-rt --valgrind-slab --dry-run selects libzed_rt_pure_valgrind.a"
else
  fail "T4a: unexpected --valgrind-slab dry-run output: ${VG_DRY}"
fi

if bash "$BUILD_SH" stage-pure-rt --stage-dir "${TMP_DIR}/vg_bad_tgt" --compiler "$MOCK_COMP" --target aarch64-linux --valgrind-slab --dry-run >/dev/null 2>&1; then
  fail "T4b: --valgrind-slab accepted non-x86_64-linux target"
else
  pass "T4b: --valgrind-slab rejected non-x86_64-linux target"
fi

if bash "$BUILD_SH" stage-pure-rt --stage-dir "${TMP_DIR}/vg_bad_t0" --compiler "$MOCK_COMP" --tier0-only --valgrind-slab --dry-run >/dev/null 2>&1; then
  fail "T4c: --valgrind-slab accepted --tier0-only"
else
  pass "T4c: --valgrind-slab rejected --tier0-only"
fi

# Build tiny real ELF64 archive fixtures to verify Archive Control 0 RED->GREEN
AC0_DIR="${TMP_DIR}/ac0"
mkdir -p "$AC0_DIR"
cat > "${AC0_DIR}/start.c" <<'EOF'
#include <stdint.h>
extern int64_t zed_main(int64_t);
void _start(void) {
  int64_t rc = zed_main(0);
  __asm__ volatile("syscall" :: "a"(231L), "D"(rc) : "rcx", "r11", "memory");
  __builtin_unreachable();
}
EOF
cat > "${AC0_DIR}/rt_base.c" <<'EOF'
#include <stdint.h>
int64_t g_s1_live_objects = 0;
void s1_init_argv(int64_t a, int64_t b) { (void)a; (void)b; }
int64_t s1_verify_live_zero(void) { return 0; }
int64_t s1_int_return_main(int64_t v) { return v; }
int64_t __rt_sys_mmap(void) { return 0; }
int64_t __wrap___rt_sys_mmap(void) { return 0; }
int64_t __wrap___rt_sys_munmap(void) { return 0; }
EOF
cat > "${AC0_DIR}/vg_req.c" <<'EOF'
#include <stdint.h>
__attribute__((noinline))
int64_t __rt_vg_client_req(int64_t a, int64_t d) {
  __asm__ volatile(
    ".byte 0x48,0xc1,0xc7,0x03,0x48,0xc1,0xc7,0x0d,0x48,0xc1,0xc7,0x3d,0x48,0xc1,0xc7,0x33,0x48,0x87,0xdb"
    ::: "memory"
  );
  return a + d;
}
int64_t __rt_vg_req5(int64_t r) { return __rt_vg_client_req(r, 0); }
EOF
cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "${AC0_DIR}/start.c" -o "${AC0_DIR}/zed_start.o"
cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "${AC0_DIR}/rt_base.c" -o "${AC0_DIR}/rt_base.o"
cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "${AC0_DIR}/vg_req.c" -o "${AC0_DIR}/z20a_vg_client_req.o"
ar rcs "${AC0_DIR}/libzed_rt_pure.a" "${AC0_DIR}/rt_base.o"
ar rcs "${AC0_DIR}/libzed_rt_pure_valgrind.a" "${AC0_DIR}/rt_base.o" "${AC0_DIR}/z20a_vg_client_req.o"

T4D_OUT="$(bash "$BUILD_SH" stage-pure-rt --stage-dir "${AC0_DIR}/st_def" \
  --pure-rt-archive "${AC0_DIR}/libzed_rt_pure.a" --pure-start-obj "${AC0_DIR}/zed_start.o" 2>&1)"
if printf '%s\n' "$T4D_OUT" | grep -Fq 'valgrind_slab=0 vg_syms=0 vg_magic_nops=0'; then
  pass "T4d: Archive Control 0 PASS on clean default archive (0 VG syms, 0 magic NOPs)"
else
  fail "T4d: Archive Control 0 failed on clean default archive: ${T4D_OUT}"
fi

if bash "$BUILD_SH" stage-pure-rt --stage-dir "${AC0_DIR}/st_def_poison" \
  --pure-rt-archive "${AC0_DIR}/libzed_rt_pure_valgrind.a" --pure-start-obj "${AC0_DIR}/zed_start.o" >/dev/null 2>&1; then
  fail "T4e: Archive Control 0 NEGATIVE failed: default mode accepted VG-instrumented archive"
else
  pass "T4e: Archive Control 0 NEGATIVE PASS: default mode rejected VG-instrumented archive"
fi

T4F_OUT="$(bash "$BUILD_SH" stage-pure-rt --stage-dir "${AC0_DIR}/st_vg" --valgrind-slab \
  --pure-rt-archive "${AC0_DIR}/libzed_rt_pure_valgrind.a" --pure-start-obj "${AC0_DIR}/zed_start.o" 2>&1)"
if printf '%s\n' "$T4F_OUT" | grep -Fq 'valgrind_slab=1 vg_syms=2 vg_magic_nops=1'; then
  pass "T4f: Archive Control 0 PASS on --valgrind-slab archive (2 VG syms, 1 magic NOP)"
else
  fail "T4f: Archive Control 0 failed on --valgrind-slab archive: ${T4F_OUT}"
fi

if bash "$BUILD_SH" stage-pure-rt --stage-dir "${AC0_DIR}/st_vg_neg" --valgrind-slab \
  --pure-rt-archive "${AC0_DIR}/libzed_rt_pure.a" --pure-start-obj "${AC0_DIR}/zed_start.o" >/dev/null 2>&1; then
  fail "T4g: Archive Control 0 NEGATIVE failed: --valgrind-slab accepted uninstrumented archive"
else
  pass "T4g: Archive Control 0 NEGATIVE PASS: --valgrind-slab rejected uninstrumented archive"
fi

# ----------------------------------------------------------------------------
# T5 (B3 + B7): boot-fixpoint --dry-run, negative controls, & direct B7 audit helpers
# ----------------------------------------------------------------------------
BF_DRY="$(bash "$BUILD_SH" boot-fixpoint --stage0 "$MOCK_COMP" --out-dir "${TMP_DIR}/bf_out" --jobs 4 --selfhost-timeout 900 --dry-run)"
if printf '%s\n' "$BF_DRY" | grep -Fq '"schema": "zed.boot_v28.zero_c_shim_release_dry_run.v1"' \
  && printf '%s\n' "$BF_DRY" | grep -Fq '"--wrap=__rt_sys_mmap"' \
  && printf '%s\n' "$BF_DRY" | grep -Fq '"--wrap=__rt_sys_munmap"' \
  && printf '%s\n' "$BF_DRY" | grep -Fq '"sha256(s3.o) == sha256(s4.o)"' \
  && printf '%s\n' "$BF_DRY" | grep -Fq '"sha256(s3) == sha256(s4)"' \
  && printf '%s\n' "$BF_DRY" | grep -Fq 'boot_receipt.json'; then
  pass "T5a: boot-fixpoint --dry-run emits complete 6-stage BOOT v28 plan JSON"
else
  fail "T5a: boot-fixpoint --dry-run output invalid: ${BF_DRY}"
fi

if bash "$BUILD_SH" boot-fixpoint --stage0 "$MOCK_COMP" --out-dir "${TMP_DIR}/bad/bin" --dry-run >/dev/null 2>&1; then
  fail "T5b: boot-fixpoint accepted bin/ as --out-dir"
else
  pass "T5b: boot-fixpoint rejected bin/ as --out-dir"
fi

if bash "$BUILD_SH" boot-fixpoint --stage0 "$MOCK_COMP" --out-dir "${TMP_DIR}/bad/bin/lib" --dry-run >/dev/null 2>&1; then
  fail "T5c: boot-fixpoint accepted bin/lib as --out-dir"
else
  pass "T5c: boot-fixpoint rejected bin/lib as --out-dir"
fi

if bash "$BUILD_SH" boot-fixpoint --stage0 "$MOCK_COMP" --out-dir "${TMP_DIR}/bf_bad_ld" --ld gcc --dry-run >/dev/null 2>&1; then
  fail "T5d: boot-fixpoint accepted C compiler --ld gcc"
else
  pass "T5d: boot-fixpoint rejected C compiler --ld gcc"
fi

# Direct B7 helper RED->GREEN verification via sourced helpers
B7_DIR="${TMP_DIR}/b7"
mkdir -p "$B7_DIR"
cat > "${B7_DIR}/rc_a.c" <<'EOF'
#include <stdint.h>
extern void s1_rc_dup(int64_t);
extern void s1_rc_drop(int64_t);
extern int64_t s1_box_alloc(int64_t);
int64_t zed_main(int64_t x) {
  int64_t p = s1_box_alloc(2);
  s1_rc_dup(p);
  s1_rc_drop(p);
  return x;
}
EOF
cat > "${B7_DIR}/rc_b.c" <<'EOF'
#include <stdint.h>
extern int64_t s1_box_alloc(int64_t);
int64_t zed_main(int64_t x) { return s1_box_alloc(2) + x; }
int64_t fpga_kintex7_bad_leak(void) { return 1; }
EOF
cat > "${B7_DIR}/rc_host_token.c" <<'EOF'
#include <stdint.h>
extern int64_t s1_verify_live_zero(void);
const char msg[] = "E_HOST_ONLY_" "COMPILER";
int64_t zed_main(int64_t x) { return (int64_t)msg[0] + s1_verify_live_zero() + x; }
EOF
cat > "${B7_DIR}/rc_clean_exe.c" <<'EOF'
#include <stdint.h>
extern int64_t s1_verify_live_zero(void);
int64_t target_emit_options_kintex7(void) { return 0; }
int64_t zed_main(int64_t x) { return s1_verify_live_zero() + target_emit_options_kintex7() + x; }
EOF
cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "${B7_DIR}/rc_a.c" -o "${B7_DIR}/rc_a.o"
cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "${B7_DIR}/rc_b.c" -o "${B7_DIR}/rc_b.o"
cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "${B7_DIR}/rc_host_token.c" -o "${B7_DIR}/rc_host_token.o"
cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "${B7_DIR}/rc_clean_exe.c" -o "${B7_DIR}/rc_clean_exe.o"

LD_BIN="$(command -v ld.lld || command -v ld)"
"$LD_BIN" -static -nostdlib --build-id=none -e _start --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap \
  "${AC0_DIR}/zed_start.o" "${B7_DIR}/rc_clean_exe.o" --start-group "${AC0_DIR}/libzed_rt_pure.a" --end-group -o "${B7_DIR}/clean_exe"
"$LD_BIN" -static -nostdlib --build-id=none -e _start --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap \
  "${AC0_DIR}/zed_start.o" "${B7_DIR}/rc_host_token.o" --start-group "${AC0_DIR}/libzed_rt_pure.a" --end-group -o "${B7_DIR}/bad_tok_exe"

(
  ZED_BUILD_RELEASE_SOURCE_ONLY=1
  # shellcheck disable=SC1090
  source "$BUILD_SH"

  # B7.1: readelf -r RC relocation telemetry + delta
  boot_audit_readelf_rc_relocs "${B7_DIR}/rc_a.o" "${B7_DIR}/rel_a.json"
  boot_audit_readelf_rc_relocs "${B7_DIR}/rc_b.o" "${B7_DIR}/rel_b.json"
  boot_compute_rc_reloc_delta "${B7_DIR}/rel_a.json" "${B7_DIR}/rel_b.json" "a" "b" "${B7_DIR}/rel_delta.json"
  grep -Fq '"core_rc_total": 3' "${B7_DIR}/rel_a.json"
  grep -Fq '"core_rc_total": 1' "${B7_DIR}/rel_b.json"
  grep -Fq '"core_rc_delta": -2' "${B7_DIR}/rel_delta.json"

  # B7.2: pre-strip nm tree-shake audit (PASS w/ inert metadata, FAIL on fpga_kintex7)
  boot_audit_4bin_nm_tree_shake "zedc" "${B7_DIR}/clean_exe" "${B7_DIR}/nm_ok.json"
  if boot_audit_4bin_nm_tree_shake "zedc" "${B7_DIR}/rc_b.o" "${B7_DIR}/nm_bad.json" >/dev/null 2>&1; then
    exit 41
  fi

  # B7.3: static ELF audit + zero legacy host-only compiler token byte scan
  boot_audit_static_zero_shim_elf "clean" "${B7_DIR}/clean_exe" 1 "${B7_DIR}/elf_ok.json"
  if boot_audit_static_zero_shim_elf "bad_tok" "${B7_DIR}/bad_tok_exe" 1 "${B7_DIR}/elf_bad.json" >/dev/null 2>&1; then
    exit 42
  fi

  # B7.4: fixpoint byte equality + mismatch detection
  cp "${B7_DIR}/rc_a.o" "${B7_DIR}/rc_a_copy.o"
  cp "${B7_DIR}/clean_exe" "${B7_DIR}/clean_exe_copy"
  boot_verify_fixpoint_equal "${B7_DIR}/rc_a.o" "${B7_DIR}/rc_a_copy.o" "${B7_DIR}/clean_exe" "${B7_DIR}/clean_exe_copy" "" "${B7_DIR}/fx_ok.json"
  if boot_verify_fixpoint_equal "${B7_DIR}/rc_a.o" "${B7_DIR}/rc_b.o" "${B7_DIR}/clean_exe" "${B7_DIR}/clean_exe_copy" "" "${B7_DIR}/fx_bad.json" >/dev/null 2>&1; then
    exit 43
  fi

  # B7.5: legacy C-shim guard RED->GREEN
  mkdir -p "${B7_DIR}/fake_repo"
  touch "${B7_DIR}/fake_repo/main_shim.c"
  if (boot_check_legacy_c_shims_absent 0 "${B7_DIR}/fake_repo") >/dev/null 2>&1; then
    exit 44
  fi
  [ "$(boot_check_legacy_c_shims_absent 1 "${B7_DIR}/fake_repo")" = "1" ]

  # B7.6: atomic receipt writer
  boot_write_json_atomic "${B7_DIR}/receipt_out/boot_receipt.json" "${B7_DIR}/fx_ok.json"
  [ -s "${B7_DIR}/receipt_out/boot_receipt.json" ]
) && pass "T5e: B7 readelf-r RC delta, pre-strip nm tree-shake, legacy-token byte scan, fixpoint equality, shim guard, and atomic receipt PASS" \
  || fail "T5e: B7 audit helper verification failed (rc=$?)"

# ----------------------------------------------------------------------------
# T6 (pi80g B3): packaging/omarchy/sync_omarchy_repo.sh prunes stale zedpl-bin-*.pkg.tar.zst
# ----------------------------------------------------------------------------
OM_DIR="${TMP_DIR}/omarchy_prune"
mkdir -p "${OM_DIR}/remote.git" "${OM_DIR}/seed" "${OM_DIR}/arch_new/x86_64" "${OM_DIR}/arch_new/aarch64" \
  "${OM_DIR}/bundle/dist-channels/omarchy/.omarchy" "${OM_DIR}/mock_bin"
git init --bare -q "${OM_DIR}/remote.git"
git clone -q "${OM_DIR}/remote.git" "${OM_DIR}/seed"
(
  cd "${OM_DIR}/seed"
  git config user.name "Test"
  git config user.email "test@zedpl.org"
  mkdir -p arch/x86_64 arch/aarch64 omarchy/zedpl-bin/.omarchy
  printf 'OLD_X86_090' > arch/x86_64/zedpl-bin-0.9.0-1-x86_64.pkg.tar.zst
  printf 'OLD_X86_SIG' > arch/x86_64/zedpl-bin-0.9.0-1-x86_64.pkg.tar.zst.sig
  printf 'OLD_DB'      > arch/x86_64/zedpl.db.tar.gz
  printf 'KEEP_ME'     > arch/x86_64/README.txt
  printf 'OLD_ARM_090' > arch/aarch64/zedpl-bin-0.9.0-1-aarch64.pkg.tar.zst
  printf 'OLD_ARM_DB'  > arch/aarch64/zedpl.db.tar.gz
  git add -A
  git commit -q -m "seed 0.9.0 stale blobs"
  git push -q origin HEAD
)

printf 'NEW_X86_091' > "${OM_DIR}/arch_new/x86_64/zedpl-bin-0.9.1-1-x86_64.pkg.tar.zst"
printf 'NEW_X86_DB'  > "${OM_DIR}/arch_new/x86_64/zedpl.db.tar.gz"
printf 'NEW_ARM_091' > "${OM_DIR}/arch_new/aarch64/zedpl-bin-0.9.1-1-aarch64.pkg.tar.zst"
printf 'NEW_ARM_DB'  > "${OM_DIR}/arch_new/aarch64/zedpl.db.tar.gz"
printf 'pkgver=0.9.1\n' > "${OM_DIR}/bundle/dist-channels/omarchy/PKGBUILD"
printf 'post_install() {}\n' > "${OM_DIR}/bundle/dist-channels/omarchy/zedpl-bin.install"
printf '{}\n' > "${OM_DIR}/bundle/dist-channels/omarchy/.omarchy/package.json"

REAL_GIT="$(command -v git)"
cat > "${OM_DIR}/mock_bin/git" <<EOF
#!/usr/bin/env bash
set -euo pipefail
# Redirect github clone URL to local bare remote; ignore global user config mutations.
if [ "\${1:-}" = "config" ] && [ "\${2:-}" = "--global" ]; then
  exit 0
fi
args=()
for a in "\$@"; do
  if [ "\$a" = "https://github.com/ZedPL/zedpl.github.io.git" ]; then
    args+=("${OM_DIR}/remote.git")
  else
    args+=("\$a")
  fi
done
exec "$REAL_GIT" "\${args[@]}"
EOF
chmod +x "${OM_DIR}/mock_bin/git"

# Negative control: missing .pkg.tar.zst fails closed without pruning remote!
mkdir -p "${OM_DIR}/arch_empty/x86_64" "${OM_DIR}/arch_empty/aarch64"
if PATH="${OM_DIR}/mock_bin:${PATH}" BOT_TOKEN="test_tok_123" \
  bash "$OMARCHY_SYNC_SH" --tag v0.9.1 --arch-dir "${OM_DIR}/arch_empty" --bundle-dir "${OM_DIR}/bundle" --sync-site >/dev/null 2>&1; then
  fail "T6a: sync_omarchy_repo.sh did not fail closed on missing .pkg.tar.zst"
else
  pass "T6a: sync_omarchy_repo.sh failed closed when new .pkg.tar.zst is absent"
fi

# Positive pruning test: stale 0.9.0-1 blobs + .sig are pruned, 0.9.1-1 blobs & README.txt preserved!
if PATH="${OM_DIR}/mock_bin:${PATH}" BOT_TOKEN="test_tok_123" \
  GIT_AUTHOR_NAME="ZedPL Bot" GIT_AUTHOR_EMAIL="bot@zedpl.org" \
  GIT_COMMITTER_NAME="ZedPL Bot" GIT_COMMITTER_EMAIL="bot@zedpl.org" \
  bash "$OMARCHY_SYNC_SH" --tag v0.9.1 --arch-dir "${OM_DIR}/arch_new" --bundle-dir "${OM_DIR}/bundle" --sync-site >"${OM_DIR}/sync.log" 2>&1; then
  TREE_FILES="$(git --git-dir="${OM_DIR}/remote.git" ls-tree -r --name-only HEAD)"
  if ! printf '%s\n' "$TREE_FILES" | grep -Fq 'zedpl-bin-0.9.0-1-' \
    && printf '%s\n' "$TREE_FILES" | grep -Fxq 'arch/x86_64/zedpl-bin-0.9.1-1-x86_64.pkg.tar.zst' \
    && printf '%s\n' "$TREE_FILES" | grep -Fxq 'arch/aarch64/zedpl-bin-0.9.1-1-aarch64.pkg.tar.zst' \
    && printf '%s\n' "$TREE_FILES" | grep -Fxq 'arch/x86_64/README.txt'; then
    pass "T6b: sync_omarchy_repo.sh pruned stale 0.9.0-1 .pkg.tar.zst/.sig blobs while preserving 0.9.1-1 & non-pkg files"
  else
    fail "T6b: unexpected repo tree after sync_omarchy_repo.sh:\n${TREE_FILES}"
  fi
else
  fail "T6b: sync_omarchy_repo.sh --sync-site failed: $(cat "${OM_DIR}/sync.log")"
fi

# ----------------------------------------------------------------------------
# T7 (Optional live pure-RT + 12-plugin audit when ZED_TEST_LIVE_PURE_RT=1)
# ----------------------------------------------------------------------------
if [ "${ZED_TEST_LIVE_PURE_RT:-0}" = "1" ] && [ -x /tmp/s1_v25 ]; then
  LIVE_DEF="${TMP_DIR}/live_def"
  LIVE_VG="${TMP_DIR}/live_vg"
  LIVE_PLG="${TMP_DIR}/live_plugins"
  bash "$BUILD_SH" stage-pure-rt --stage-dir "$LIVE_DEF" --compiler /tmp/s1_v25 >/dev/null
  bash "$BUILD_SH" stage-pure-rt --stage-dir "$LIVE_VG" --compiler /tmp/s1_v25 --valgrind-slab >/dev/null
  DEF_M="$(ar t "${LIVE_DEF}/lib/zed/rt/libzed_rt_pure.a" | wc -l | tr -d ' ')"
  VG_M="$(ar t "${LIVE_VG}/lib/zed/rt/libzed_rt_pure_valgrind.a" | wc -l | tr -d ' ')"
  DEF_G="$(nm -g --defined-only "${LIVE_DEF}/lib/zed/rt/libzed_rt_pure.a" | awk 'NF>=3 && $2 ~ /^[TDRBW]$/ {print $3}' | sort -u | wc -l | tr -d ' ')"
  bash "${REPO_ROOT}/scripts/build_backend_dynlibs.sh" --out-dir "$LIVE_PLG" --format elf --arch x86_64 --zero-c-shim --compiler /tmp/s1_v25 --ld "$LD_BIN" --quiet
  (
    ZED_BUILD_RELEASE_SOURCE_ONLY=1
    # shellcheck disable=SC1090
    source "$BUILD_SH"
    boot_audit_12_zabi_plugins "$LIVE_PLG" "${TMP_DIR}/live_plugins.json"
  )
  if [ "$DEF_M" -eq 85 ] && [ "$VG_M" -eq 86 ] && [ "$DEF_G" -ge 2228 ]; then
    pass "T7: live pure-RT (85 def / 86 vg / ${DEF_G} globals) + 12 ZABI v1 plugins audit PASS"
  else
    fail "T7: live pure-RT mismatch def_m=${DEF_M} vg_m=${VG_M} def_g=${DEF_G}"
  fi
fi

printf 'SUMMARY: pass=%d fail=%d\n' "$PASS_COUNT" "$FAIL_COUNT"
[ "$FAIL_COUNT" -eq 0 ]
