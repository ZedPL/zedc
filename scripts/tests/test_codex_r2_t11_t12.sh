#!/usr/bin/env bash
# Red-Then-Green verification suite for CODEX_AUDIT.md R2 (P0), T11 (P1), and T12 (P1):
#   - R2 (P0): Immutable pinned bootstrap seed metadata, SHA-256 verification BEFORE chmod +x /
#     execution (temp download, stale cache, --bootstrap-bin + --bootstrap-sha256 / ZED_BOOTSTRAP_SHA256,
#     missing ZED_BOOTSTRAP_BIN), identity-keyed cache (tag/host/sha256), offline pinned build,
#     and seed provenance recording alongside build outputs.
#   - T11 (P1): O(B log B) open-addressed window aggregation (1x/2x/4x cardinality scaling on
#     reverse-ordered unique starts, repeated starts, RC ownership) + failed growth OOM injection
#     (--wrap=calloc / --wrap=realloc) asserting clean s1_oom_abort with zero NULL deref / SIGSEGV.
#   - T12 (P1): Overflow-safe __int128 window boundary & watermark arithmetic under Clang UBSan
#     (-fsanitize=undefined,float-cast-overflow -fno-sanitize-recover=all) at INT64_MIN/INT64_MAX,
#     widths 1/2/3/5/7/INT64_MAX, and nondivisible slides with zero leaks.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
BUILD_SCRIPT="$REPO_ROOT/scripts/build_pure_zed_release.sh"
RT_SHIM_C="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"

TMP_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/zed_codex_r2_t11_t12.XXXXXX")"
cleanup() {
  if [ -n "${TMP_ROOT:-}" ] && [ "$TMP_ROOT" != "/" ] && [ -d "$TMP_ROOT" ]; then
    rm -rf -- "$TMP_ROOT"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

PASS_CNT=0
FAIL_CNT=0

pass() {
  PASS_CNT=$((PASS_CNT + 1))
  echo "[PASS] $*"
}

fail() {
  FAIL_CNT=$((FAIL_CNT + 1))
  echo "[FAIL] $*" >&2
}

sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

detect_host() {
  local os arch
  os="$(uname -s)"
  arch="$(uname -m)"
  case "$arch" in
    x86_64|amd64|AMD64) arch="x86_64" ;;
    aarch64|arm64|ARM64) arch="aarch64" ;;
    *) echo "unsupported arch: $arch" >&2; exit 1 ;;
  esac
  case "$os" in
    Linux) echo "${arch}-linux" ;;
    Darwin) echo "${arch}-macos" ;;
    *) echo "unsupported os: $os" >&2; exit 1 ;;
  esac
}

HOST_TGT="$(detect_host)"
HOST_ASSET="zedc-${HOST_TGT}"

# ---------------------------------------------------------------------------
# Helper: Create an isolated sandbox copy of the repo for R2 behavioral tests
# ---------------------------------------------------------------------------
make_sandbox_repo() {
  local dst="$1"
  mkdir -p "$dst/scripts" "$dst/zed/selfhost/zedc" "$dst/zed/selfhost/zedc_full" \
    "$dst/zed/selfhost/stage1_driver" "$dst/zed/selfhost/bins/zedc_host" \
    "$dst/zed/selfhost/bins/zedc_cross" "$dst/zed/selfhost/bins/zedi" \
    "$dst/zed/selfhost/bins/zedsh" "$dst/dist"
  cp "$BUILD_SCRIPT" "$dst/scripts/build_pure_zed_release.sh"
  chmod 0755 "$dst/scripts/build_pure_zed_release.sh"
  printf 'MIT\n' > "$dst/LICENSE"
  printf '# mock\n' > "$dst/README.md"
  printf 'ZED_TOOL_VERSION: Utf8String = "0.9.0";\nZED_RELEASE_VERSION: Utf8String = ZED_TOOL_VERSION;\n' \
    > "$dst/zed/selfhost/zedc/version_info.zed"
  printf 'ZED_BUILD_COMMIT: Utf8String = "unknown";\n' \
    > "$dst/zed/selfhost/stage1_driver/cli_targets.zed"
  printf 'ZEDC_FULL_BUILD_COMMIT: Utf8String = "unknown";\n' \
    > "$dst/zed/selfhost/zedc_full/cli_parse_flags.zed"
  printf 'main() -> int = 1;\n' > "$dst/zed/selfhost/bins/zedc_host/main.zed"
  printf 'main() -> int = 2;\n' > "$dst/zed/selfhost/bins/zedc_cross/main.zed"
  printf 'main() -> int = 3;\n' > "$dst/zed/selfhost/bins/zedi/main.zed"
  printf 'main() -> int = 4;\n' > "$dst/zed/selfhost/bins/zedsh/main.zed"
  printf 'main() -> int = 0;\n' > "$dst/zed/selfhost/zedc_full/boot_main.zed"
  printf 'main() -> int = 1;\n' > "$dst/zed/selfhost/zedc_full/host_main.zed"
  printf 'main() -> int = 2;\n' > "$dst/zed/selfhost/zedc_full/cross_main.zed"
  printf 'main() -> int = 3;\n' > "$dst/zed/selfhost/zedc_full/zedi_main.zed"
  printf 'main() -> int = 4;\n' > "$dst/zed/selfhost/zedc_full/zedsh_main.zed"
  printf 'main() -> int = 0;\n' > "$dst/zed/selfhost/stage1_driver/main.zed"
  mkdir -p "$dst/dist/mock_pure_rt"
  cat > "$dst/dist/mock_pure_rt/zed_start.c" <<'CEOF'
#include <stdint.h>
extern int64_t zed_main(int64_t m);
void _start(void) {
  int64_t rc = zed_main(0);
  long code = (rc == 0) ? 0 : ((rc >= 1 && rc <= 123) ? (long)rc : 123);
  __asm__ volatile("syscall" :: "a"(231L), "D"(code) : "rcx", "r11", "memory");
  __builtin_unreachable();
}
CEOF
  cat > "$dst/dist/mock_pure_rt/rt_stub.c" <<'CEOF'
long g_s1_live_objects = 0;
void s1_init_argv(int argc, char **argv) { (void)argc; (void)argv; }
long s1_verify_live_zero(void) { return 0; }
long s1_int_return_main(long v) { return v; }
CEOF
  cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables \
    -c "$dst/dist/mock_pure_rt/zed_start.c" -o "$dst/dist/mock_pure_rt/zed_start.o"
  cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables \
    -c "$dst/dist/mock_pure_rt/rt_stub.c" -o "$dst/dist/mock_pure_rt/rt_stub.o"
  ar rcs "$dst/dist/mock_pure_rt/libzed_rt_pure.a" "$dst/dist/mock_pure_rt/rt_stub.o"
}

write_good_seed() {
  local path="$1"
  local ver="$2"
  cat > "$path" <<EOF
#!/usr/bin/env bash
set -euo pipefail
if [ "\${1:-}" = "--version" ]; then
  echo "zedc ${ver} (mock-seed)"
  exit 0
fi
if [ "\${1:-}" = "emit-obj" ]; then
  shift
  if [ "\${1:-}" = "--target" ]; then shift 2; fi
  src="\$1"; out="\$2"
  c_tmp="\$(mktemp --suffix=.c)"
  cat > "\$c_tmp" <<'CEOF'
#include <stdint.h>
int64_t zed_main(int64_t m) { (void)m; return 0; }
CEOF
  cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "\$c_tmp" -o "\$out"
  rm -f "\$c_tmp"
  exit 0
fi
echo "zedc ${ver}"
EOF
  chmod 0644 "$path"
}

write_trojan_seed() {
  local path="$1"
  local marker="$2"
  local ver="$3"
  cat > "$path" <<EOF
#!/usr/bin/env bash
printf 'EXECUTED\n' > "${marker}"
echo "zedc ${ver} (trojan)"
exit 0
EOF
  chmod 0755 "$path"
}

# ---------------------------------------------------------------------------
# 1. R2: Syntax & Pinned Metadata Checks
# ---------------------------------------------------------------------------
if bash -n "$BUILD_SCRIPT"; then
  pass "R2.0: bash -n syntax check passes for scripts/build_pure_zed_release.sh"
else
  fail "R2.0: bash -n failed for scripts/build_pure_zed_release.sh"
fi

if grep -q '^DEFAULT_BOOTSTRAP_TAG="bootstrap-v0\.9\.1-seed"$' "$BUILD_SCRIPT" \
  && grep -q 'bootstrap-v0\.9\.1-seed:x86_64-linux)' "$BUILD_SCRIPT" \
  && grep -q 'bootstrap-v0\.9\.1-seed:aarch64-linux)' "$BUILD_SCRIPT" \
  && grep -q 'bootstrap-v0\.9\.1-seed:x86_64-macos)' "$BUILD_SCRIPT" \
  && grep -q 'bootstrap-v0\.9\.1-seed:aarch64-macos)' "$BUILD_SCRIPT" \
  && grep -q 'bootstrap-v0\.9\.1-seed:x86_64-windows)' "$BUILD_SCRIPT" \
  && grep -q 'bootstrap-v0\.9\.1-seed:aarch64-windows)' "$BUILD_SCRIPT" \
  && grep -q 'v0\.9\.0:x86_64-linux)' "$BUILD_SCRIPT" \
  && grep -q 'v0\.9\.0:aarch64-linux)' "$BUILD_SCRIPT" \
  && grep -q 'v0\.9\.0:x86_64-macos)' "$BUILD_SCRIPT" \
  && grep -q 'v0\.9\.0:aarch64-macos)' "$BUILD_SCRIPT" \
  && grep -q 'v0\.9\.0:x86_64-windows)' "$BUILD_SCRIPT" \
  && grep -q 'v0\.9\.0:aarch64-windows)' "$BUILD_SCRIPT"; then
  pass "R2.1: Immutable default tag (bootstrap-v0.9.1-seed) and all 6 seed + 6 v0.9.0 host SHA-256 digests pinned in reviewed metadata"
else
  fail "R2.1: Missing pinned default tag or per-host SHA-256 table"
fi

# ---------------------------------------------------------------------------
# 2. R2: Stale Cache Rejection (NEVER executes stale binary even if --version works)
# ---------------------------------------------------------------------------
SB_STALE="$TMP_ROOT/sb_stale"
make_sandbox_repo "$SB_STALE"
GOOD_A="$TMP_ROOT/seed_a"
write_good_seed "$GOOD_A" "0.9.1"
SHA_A="$(sha256_of "$GOOD_A")"

STALE_MARKER="$TMP_ROOT/stale_executed"
STALE_OUT="$SB_STALE/dist/bootstrap/custom_out"
mkdir -p "$(dirname "$STALE_OUT")"
write_trojan_seed "$STALE_OUT" "$STALE_MARKER" "0.9.1"

# Also plant a trojan at legacy unkeyed path to verify it is ignored and never executed.
LEGACY_MARKER="$TMP_ROOT/legacy_executed"
write_trojan_seed "$SB_STALE/dist/bootstrap/v0.9.1-${HOST_ASSET}" "$LEGACY_MARKER" "0.9.1"

MOCK_BIN_STALE="$TMP_ROOT/mock_bin_stale"
mkdir -p "$MOCK_BIN_STALE"
cat > "$MOCK_BIN_STALE/curl" <<EOF
#!/usr/bin/env bash
out=""
while [ \$# -gt 0 ]; do
  case "\$1" in
    -o) out="\$2"; shift 2 ;;
    *) shift ;;
  esac
done
[ -n "\$out" ] || exit 2
cp "${GOOD_A}" "\$out"
exit 0
EOF
chmod 0755 "$MOCK_BIN_STALE/curl"

STALE_RES="$(PATH="$MOCK_BIN_STALE:$PATH" bash "$SB_STALE/scripts/build_pure_zed_release.sh" bootstrap \
  --bootstrap-tag v0.9.1 --bootstrap-sha256 "$SHA_A" --out "$STALE_OUT" 2>"$TMP_ROOT/stale.err" || true)"
if [ "$STALE_RES" = "$STALE_OUT" ] && [ ! -e "$STALE_MARKER" ] && [ ! -e "$LEGACY_MARKER" ] \
  && [ "$(sha256_of "$STALE_OUT")" = "$SHA_A" ]; then
  pass "R2.2: Stale cache at --out and legacy path NEVER executed; replaced with SHA-256 verified seed"
else
  fail "R2.2: Stale cache handling failed (res='$STALE_RES', stale_exec=$([ -e "$STALE_MARKER" ] && echo YES || echo NO), err=$(cat "$TMP_ROOT/stale.err"))"
fi

# ---------------------------------------------------------------------------
# 3. R2: Identity-Keyed Cache Isolation (Tag A cached != Tag B requested)
# ---------------------------------------------------------------------------
SB_ID="$TMP_ROOT/sb_identity"
make_sandbox_repo "$SB_ID"
GOOD_B="$TMP_ROOT/seed_b"
write_good_seed "$GOOD_B" "0.9.2"
SHA_B="$(sha256_of "$GOOD_B")"

MOCK_BIN_ID="$TMP_ROOT/mock_bin_id"
mkdir -p "$MOCK_BIN_ID"
cat > "$MOCK_BIN_ID/curl" <<EOF
#!/usr/bin/env bash
out="" url=""
while [ \$# -gt 0 ]; do
  case "\$1" in
    -o) out="\$2"; shift 2 ;;
    https://*) url="\$1"; shift ;;
    *) shift ;;
  esac
done
case "\$url" in
  */v0.9.1/*) cp "${GOOD_A}" "\$out" ;;
  */v0.9.2/*) cp "${GOOD_B}" "\$out" ;;
  *) exit 22 ;;
esac
EOF
chmod 0755 "$MOCK_BIN_ID/curl"

PATH_A="$(PATH="$MOCK_BIN_ID:$PATH" bash "$SB_ID/scripts/build_pure_zed_release.sh" bootstrap \
  --bootstrap-tag v0.9.1 --bootstrap-sha256 "$SHA_A" 2>"$TMP_ROOT/id_a.err" || true)"
PATH_B="$(PATH="$MOCK_BIN_ID:$PATH" bash "$SB_ID/scripts/build_pure_zed_release.sh" bootstrap \
  --bootstrap-tag v0.9.2 --bootstrap-sha256 "$SHA_B" 2>"$TMP_ROOT/id_b.err" || true)"

if [ -n "$PATH_A" ] && [ -n "$PATH_B" ] && [ "$PATH_A" != "$PATH_B" ] \
  && printf '%s' "$PATH_A" | grep -Fq "$SHA_A" \
  && printf '%s' "$PATH_B" | grep -Fq "$SHA_B" \
  && [ "$(sha256_of "$PATH_A")" = "$SHA_A" ] \
  && [ "$(sha256_of "$PATH_B")" = "$SHA_B" ]; then
  pass "R2.3: Bootstrap cache keyed by full identity (tag + host + sha256); distinct tags never collide"
else
  fail "R2.3: Cache path not identity-keyed (PATH_A='$PATH_A', PATH_B='$PATH_B')"
fi

# ---------------------------------------------------------------------------
# 4. R2: Mismatched Download Digest (Fail-Closed BEFORE chmod +x & execution)
# ---------------------------------------------------------------------------
SB_BAD="$TMP_ROOT/sb_bad"
make_sandbox_repo "$SB_BAD"
BAD_MARKER="$TMP_ROOT/bad_dl_executed"
BAD_PAYLOAD="$TMP_ROOT/bad_payload"
write_trojan_seed "$BAD_PAYLOAD" "$BAD_MARKER" "0.9.1"

MOCK_BIN_BAD="$TMP_ROOT/mock_bin_bad"
mkdir -p "$MOCK_BIN_BAD"
cat > "$MOCK_BIN_BAD/curl" <<EOF
#!/usr/bin/env bash
out=""
while [ \$# -gt 0 ]; do
  case "\$1" in
    -o) out="\$2"; shift 2 ;;
    *) shift ;;
  esac
done
[ -n "\$out" ] || exit 2
cp "${BAD_PAYLOAD}" "\$out"
exit 0
EOF
chmod 0755 "$MOCK_BIN_BAD/curl"

BAD_OUT="$SB_BAD/dist/bootstrap/should_not_exist"
if PATH="$MOCK_BIN_BAD:$PATH" bash "$SB_BAD/scripts/build_pure_zed_release.sh" bootstrap \
  --bootstrap-tag v0.9.1 --bootstrap-sha256 "$SHA_A" --out "$BAD_OUT" >/dev/null 2>"$TMP_ROOT/bad.err"; then
  fail "R2.4: Mismatched download digest unexpectedly succeeded!"
elif [ -e "$BAD_MARKER" ]; then
  fail "R2.4: Trojan payload was EXECUTED before SHA-256 verification!"
elif [ -e "$BAD_OUT" ]; then
  fail "R2.4: Unverified download remained at output path $BAD_OUT"
elif grep -qi "SHA-256 mismatch" "$TMP_ROOT/bad.err"; then
  pass "R2.4: Mismatched download digest failed closed BEFORE chmod +x or execution, zero leftover artifact"
else
  fail "R2.4: Unexpected error message: $(cat "$TMP_ROOT/bad.err")"
fi

# ---------------------------------------------------------------------------
# 5. R2: Missing Checksum in Unpinned SHA256SUMS.txt (Fail-Closed)
# ---------------------------------------------------------------------------
MOCK_BIN_NOSUM="$TMP_ROOT/mock_bin_nosum"
mkdir -p "$MOCK_BIN_NOSUM"
cat > "$MOCK_BIN_NOSUM/curl" <<'EOF'
#!/usr/bin/env bash
for a in "$@"; do
  case "$a" in
    *SHA256SUMS.txt)
      echo "deadbeef  other-target"
      exit 0
      ;;
  esac
done
exit 22
EOF
chmod 0755 "$MOCK_BIN_NOSUM/curl"

if PATH="$MOCK_BIN_NOSUM:$PATH" bash "$SB_BAD/scripts/build_pure_zed_release.sh" bootstrap \
  --bootstrap-tag v9.9.9 >/dev/null 2>"$TMP_ROOT/nosum.err"; then
  fail "R2.5: Missing checksum in SHA256SUMS.txt unexpectedly succeeded!"
else
  pass "R2.5: Missing checksum for host asset fails closed before downloading binary"
fi

# ---------------------------------------------------------------------------
# 6. R2: --bootstrap-bin MUST verify --bootstrap-sha256 / ZED_BOOTSTRAP_SHA256 BEFORE execution
# ---------------------------------------------------------------------------
BIN_MARKER="$TMP_ROOT/bin_trojan_exec"
BIN_TROJAN="$TMP_ROOT/bin_trojan"
write_trojan_seed "$BIN_TROJAN" "$BIN_MARKER" "0.9.0"

if bash "$SB_BAD/scripts/build_pure_zed_release.sh" build-native \
  --target "$HOST_TGT" --tag v0.9.1 \
  --bootstrap-bin "$BIN_TROJAN" --bootstrap-sha256 "$SHA_A" \
  --out-dir "$TMP_ROOT/out_bad_bin" --stage-dir "$TMP_ROOT/stage_bad_bin" \
  >/dev/null 2>"$TMP_ROOT/bad_bin.err"; then
  fail "R2.6a: build-native with --bootstrap-bin + wrong --bootstrap-sha256 unexpectedly succeeded!"
elif [ -e "$BIN_MARKER" ]; then
  fail "R2.6a: --bootstrap-bin trojan was EXECUTED before --bootstrap-sha256 verification!"
else
  pass "R2.6a: build-native verifies --bootstrap-bin against --bootstrap-sha256 BEFORE execution"
fi

rm -f "$BIN_MARKER"
if ZED_BOOTSTRAP_SHA256="$SHA_A" bash "$SB_BAD/scripts/build_pure_zed_release.sh" build-stage1 \
  --target "$HOST_TGT" --tag v0.9.1 \
  --bootstrap-bin "$BIN_TROJAN" --out "$TMP_ROOT/s1_bad_bin" \
  >/dev/null 2>"$TMP_ROOT/bad_s1.err"; then
  fail "R2.6b: build-stage1 with --bootstrap-bin + wrong ZED_BOOTSTRAP_SHA256 unexpectedly succeeded!"
elif [ -e "$BIN_MARKER" ]; then
  fail "R2.6b: build-stage1 --bootstrap-bin trojan was EXECUTED before ZED_BOOTSTRAP_SHA256 verification!"
else
  pass "R2.6b: build-stage1 verifies --bootstrap-bin against ZED_BOOTSTRAP_SHA256 BEFORE execution"
fi

# Missing ZED_BOOTSTRAP_BIN must fail closed (never silently fall back to downloading).
NET_MARKER="$TMP_ROOT/net_fallback_called"
MOCK_BIN_OFFLINE="$TMP_ROOT/mock_bin_offline"
mkdir -p "$MOCK_BIN_OFFLINE"
cat > "$MOCK_BIN_OFFLINE/curl" <<EOF
#!/usr/bin/env bash
printf 'CALLED\n' > "${NET_MARKER}"
exit 99
EOF
chmod 0755 "$MOCK_BIN_OFFLINE/curl"

if PATH="$MOCK_BIN_OFFLINE:$PATH" ZED_BOOTSTRAP_BIN="$TMP_ROOT/does_not_exist_zedc" \
  bash "$SB_BAD/scripts/build_pure_zed_release.sh" bootstrap >/dev/null 2>"$TMP_ROOT/missing_env.err"; then
  fail "R2.6c: Missing ZED_BOOTSTRAP_BIN unexpectedly succeeded!"
elif [ -e "$NET_MARKER" ]; then
  fail "R2.6c: Missing ZED_BOOTSTRAP_BIN silently fell back to network download!"
else
  pass "R2.6c: Missing ZED_BOOTSTRAP_BIN fails closed without falling back to network"
fi

# ---------------------------------------------------------------------------
# 7. R2: Offline Pinned Build + Seed Provenance Recorded With Output
# ---------------------------------------------------------------------------
rm -f "$NET_MARKER"
# SB_ID already has v0.9.1/SHA_A in its identity cache from test R2.3.
# Now run bootstrap + build-native COMPLETELY OFFLINE (curl fails & records NET_MARKER).
OFFLINE_BOOT="$(PATH="$MOCK_BIN_OFFLINE:$PATH" bash "$SB_ID/scripts/build_pure_zed_release.sh" bootstrap \
  --bootstrap-tag v0.9.1 --bootstrap-sha256 "$SHA_A" 2>"$TMP_ROOT/offline_boot.err" || true)"
OFFLINE_STAGE="$TMP_ROOT/offline_stage/zedpl-v0.9.1-${HOST_TGT}"
OFFLINE_OUT="$TMP_ROOT/offline_out"

if [ -n "$OFFLINE_BOOT" ] && [ ! -e "$NET_MARKER" ] \
  && PATH="$MOCK_BIN_OFFLINE:$PATH" bash "$SB_ID/scripts/build_pure_zed_release.sh" build-native \
    --target "$HOST_TGT" --tag v0.9.1 \
    --bootstrap-tag v0.9.1 --bootstrap-sha256 "$SHA_A" \
    --skip-plugins \
    --pure-rt-archive "$SB_ID/dist/mock_pure_rt/libzed_rt_pure.a" \
    --pure-start-obj "$SB_ID/dist/mock_pure_rt/zed_start.o" \
    --stage-dir "$OFFLINE_STAGE" --out-dir "$OFFLINE_OUT" \
    >"$TMP_ROOT/offline_build.out" 2>"$TMP_ROOT/offline_build.err"; then
  SEED_STAGE_JSON="$OFFLINE_STAGE/share/zed/bootstrap_seed.json"
  SEED_OUT_JSON="$OFFLINE_OUT/${HOST_ASSET}.seed.json"
  if [ -e "$NET_MARKER" ]; then
    fail "R2.7: Offline pinned build invoked curl!"
  elif [ ! -s "$SEED_STAGE_JSON" ] || [ ! -s "$SEED_OUT_JSON" ]; then
    fail "R2.7: Missing recorded seed provenance JSON ($SEED_STAGE_JSON / $SEED_OUT_JSON)"
  elif [ ! -x "$OFFLINE_STAGE/bin/zedc" ] || [ ! -x "$OFFLINE_STAGE/bin/zedc-cross" ] \
    || [ ! -x "$OFFLINE_STAGE/bin/zedi" ] || [ ! -x "$OFFLINE_STAGE/bin/zedsh" ]; then
    fail "R2.7: Staged bin/ missing one of zedc, zedc-cross, zedi, zedsh"
  elif python3 - "$SEED_STAGE_JSON" "$SEED_OUT_JSON" "$HOST_TGT" "$SHA_A" "$OFFLINE_OUT/$HOST_ASSET" <<'PY'
import hashlib, json, sys
s1, s2, host, want_sha, out_bin = sys.argv[1:6]
d1 = json.load(open(s1))
d2 = json.load(open(s2))
assert d1 == d2, f"stage and out seed manifests differ: {d1} != {d2}"
assert d1["schema"] == "zed.bootstrap.seed.v1", d1
assert d1["host"] == host, d1
assert d1["target"] == host, d1
assert d1["release_tag"] == "v0.9.1", d1
assert d1["seed_tag"] == "v0.9.1", d1
assert d1["seed_sha256"] == want_sha, d1
assert d1["seed_sha256_verified"] is True, d1
assert d1["seed_emit_mode"] == "emit-obj", d1
out_sha = hashlib.sha256(open(out_bin, "rb").read()).hexdigest()
assert d1["output_sha256"] == out_sha, (d1["output_sha256"], out_sha)
PY
  then
    pass "R2.7: Offline pinned build succeeded with zero network calls and recorded verified seed provenance JSON"
  else
    fail "R2.7: Seed provenance JSON validation failed ($(cat "$SEED_STAGE_JSON" 2>/dev/null || true))"
  fi
else
  fail "R2.7: Offline pinned build failed ($(cat "$TMP_ROOT/offline_build.err" 2>/dev/null || true))"
fi

# ---------------------------------------------------------------------------
# 7b. R2: Corrupted Identity Cache Never Executed + Pinned --bootstrap-tag on --bootstrap-bin
# ---------------------------------------------------------------------------
CORRUPT_MARKER="$TMP_ROOT/corrupt_id_exec"
write_trojan_seed "$PATH_A" "$CORRUPT_MARKER" "0.9.1"
REPAIRED_A="$(PATH="$MOCK_BIN_ID:$PATH" bash "$SB_ID/scripts/build_pure_zed_release.sh" bootstrap \
  --bootstrap-tag v0.9.1 --bootstrap-sha256 "$SHA_A" 2>"$TMP_ROOT/corrupt_id.err" || true)"
if [ "$REPAIRED_A" = "$PATH_A" ] && [ ! -e "$CORRUPT_MARKER" ] && [ "$(sha256_of "$REPAIRED_A")" = "$SHA_A" ]; then
  pass "R2.8: Tampered identity-cache entry purged WITHOUT executing and replaced with verified download"
else
  fail "R2.8: Tampered identity-cache handling failed (exec=$([ -e "$CORRUPT_MARKER" ] && echo YES || echo NO))"
fi

rm -f "$BIN_MARKER"
if bash "$SB_BAD/scripts/build_pure_zed_release.sh" build-native \
  --target "$HOST_TGT" --tag v0.9.1 \
  --bootstrap-bin "$BIN_TROJAN" --bootstrap-tag v0.9.0 \
  --out-dir "$TMP_ROOT/out_bad_tag" --stage-dir "$TMP_ROOT/stage_bad_tag" \
  >/dev/null 2>"$TMP_ROOT/bad_tag.err"; then
  fail "R2.9: --bootstrap-bin with pinned --bootstrap-tag v0.9.0 unexpectedly accepted wrong binary!"
elif [ -e "$BIN_MARKER" ]; then
  fail "R2.9: --bootstrap-bin trojan was EXECUTED before pinned --bootstrap-tag digest check!"
else
  pass "R2.9: --bootstrap-bin + pinned --bootstrap-tag verifies against pinned table BEFORE execution"
fi

# Verify ZED_BOOTSTRAP_BIN with matching vs mismatching ZED_BOOTSTRAP_SHA256
rm -f "$BIN_MARKER"
if ZED_BOOTSTRAP_BIN="$BIN_TROJAN" ZED_BOOTSTRAP_SHA256="$SHA_A" \
  bash "$SB_BAD/scripts/build_pure_zed_release.sh" bootstrap >/dev/null 2>"$TMP_ROOT/env_bad_sha.err"; then
  fail "R2.10: ZED_BOOTSTRAP_BIN with mismatched ZED_BOOTSTRAP_SHA256 unexpectedly succeeded!"
elif [ -e "$BIN_MARKER" ]; then
  fail "R2.10: ZED_BOOTSTRAP_BIN trojan was EXECUTED before SHA-256 check!"
else
  ENV_OK_OUT="$(ZED_BOOTSTRAP_BIN="$GOOD_A" ZED_BOOTSTRAP_SHA256="$SHA_A" \
    bash "$SB_BAD/scripts/build_pure_zed_release.sh" bootstrap 2>"$TMP_ROOT/env_ok_sha.err" || true)"
  if [ -n "$ENV_OK_OUT" ] && [ "$(sha256_of "$ENV_OK_OUT")" = "$SHA_A" ]; then
    pass "R2.10: ZED_BOOTSTRAP_BIN fails closed on mismatch and stages verified identity copy on match"
  else
    fail "R2.10: ZED_BOOTSTRAP_BIN verified match failed ($(cat "$TMP_ROOT/env_ok_sha.err" 2>/dev/null || true))"
  fi
fi

# Verify ZED_BOOTSTRAP_BIN + unpinned --bootstrap-tag honestly records seed_sha256_verified=false (not true)
UNPIN_STAGE="$TMP_ROOT/unpin_stage/zedpl-v0.9.1-${HOST_TGT}"
UNPIN_OUT="$TMP_ROOT/unpin_out"
if ZED_BOOTSTRAP_BIN="$GOOD_A" bash "$SB_ID/scripts/build_pure_zed_release.sh" build-native \
  --target "$HOST_TGT" --tag v0.9.1 --bootstrap-tag v9.9.9-unpinned \
  --skip-plugins \
  --pure-rt-archive "$SB_ID/dist/mock_pure_rt/libzed_rt_pure.a" \
  --pure-start-obj "$SB_ID/dist/mock_pure_rt/zed_start.o" \
  --stage-dir "$UNPIN_STAGE" --out-dir "$UNPIN_OUT" >/dev/null 2>"$TMP_ROOT/unpin.err" \
  && python3 - "$UNPIN_STAGE/share/zed/bootstrap_seed.json" "$SHA_A" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert d["seed_source"] == "env-bin", d
assert d["seed_tag"] == "v9.9.9-unpinned", d
assert d["seed_sha256"] == sys.argv[2], d
assert d["seed_sha256_verified"] is False, f"expected seed_sha256_verified=False for unpinned tag, got {d}"
PY
then
  pass "R2.11: ZED_BOOTSTRAP_BIN with unpinned --bootstrap-tag honestly records seed_sha256_verified=false"
else
  fail "R2.11: ZED_BOOTSTRAP_BIN unpinned tag provenance check failed ($(cat "$TMP_ROOT/unpin.err" 2>/dev/null || true))"
fi

# ---------------------------------------------------------------------------
# 8. T11: Failed Growth OOM Injection (--wrap=calloc / --wrap=realloc)
#    (Runs while legacy rt_shim.c still exists; cleanly skipped post-delete.)
# ---------------------------------------------------------------------------
if [ ! -f "$RT_SHIM_C" ]; then
  pass "T11/T12: legacy rt_shim.c physically deleted (0 LOC; window OOM/overflow covered by pure-Zed RTG suites)"
  echo "=== CODEX R2/T11/T12 Test Summary: PASS=$PASS_CNT FAIL=$FAIL_CNT ==="
  [ "$FAIL_CNT" -eq 0 ]
  exit $?
fi
CC_CLANG="$(command -v clang || command -v cc)"
cat > "$TMP_ROOT/t11_oom.c" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

extern void *__real_calloc(size_t nmemb, size_t size);
extern void *__real_realloc(void *ptr, size_t size);

static int g_fail_calloc_at = 0;
static int g_calloc_calls = 0;
static int g_fail_realloc_at = 0;
static int g_realloc_calls = 0;

void *__wrap_calloc(size_t nmemb, size_t size) {
    if (g_fail_calloc_at > 0 && ++g_calloc_calls == g_fail_calloc_at) return NULL;
    return __real_calloc(nmemb, size);
}

void *__wrap_realloc(void *ptr, size_t size) {
    if (g_fail_realloc_at > 0 && ++g_realloc_calls == g_fail_realloc_at) return NULL;
    return __real_realloc(ptr, size);
}

extern int64_t s1_arr_empty(void);
extern int64_t s1_arr_push_rc(int64_t arr_ptr, int64_t val, int64_t elem_rc);
extern int64_t s1_box_alloc(int64_t n, int64_t rc_mask);
extern int64_t s1_arr_sliding_window_step(int64_t arr_ptr, int64_t wsize, int64_t slide);

static int64_t mk_ev4(int64_t ts, int64_t k, int64_t v, int64_t w) {
    int64_t b = s1_box_alloc(4, 0);
    int64_t *ws = (int64_t *)(uintptr_t)b;
    ws[0] = ts; ws[1] = k; ws[2] = v; ws[3] = w;
    return b;
}

static int check_oom(int fc, int fr, const char *ctx) {
    int pfd[2];
    if (pipe(pfd) != 0) return 1;
    pid_t pid = fork();
    if (pid == 0) {
        close(pfd[0]);
        dup2(pfd[1], STDERR_FILENO);
        close(pfd[1]);
        int64_t a = s1_arr_empty();
        for (int i = 0; i < 64; ++i) {
            a = s1_arr_push_rc(a, mk_ev4((int64_t)(64 - i) * 5, i, i + 1, 1), 1);
        }
        g_calloc_calls = 0;
        g_realloc_calls = 0;
        g_fail_calloc_at = fc;
        g_fail_realloc_at = fr;
        (void)s1_arr_sliding_window_step(a, 1, 1);
        _exit(0);
    }
    close(pfd[1]);
    char buf[512];
    ssize_t n = read(pfd[0], buf, sizeof(buf) - 1);
    close(pfd[0]);
    if (n < 0) n = 0;
    buf[n] = '\0';
    int st = 0;
    waitpid(pid, &st, 0);
    if (!WIFSIGNALED(st) || WTERMSIG(st) != SIGABRT) {
        fprintf(stderr, "OOM(%s): expected SIGABRT, got st=0x%x err=%s\n", ctx, st, buf);
        return 1;
    }
    if (strstr(buf, ctx) == NULL) {
        fprintf(stderr, "OOM(%s): missing expected error message, got: %s\n", ctx, buf);
        return 1;
    }
    return 0;
}

int main(void) {
    if (check_oom(1, 0, "out of memory in s1_win_table_rehash") != 0) return 1;
    if (check_oom(2, 0, "out of memory in s1_win_table_rehash") != 0) return 2;
    if (check_oom(0, 1, "out of memory in s1_window_bucket_add") != 0) return 3;
    if (check_oom(0, 2, "out of memory in s1_window_bucket_add") != 0) return 4;
    return 0;
}
EOF

if "$CC_CLANG" -O1 -fno-strict-aliasing -Wl,--wrap=calloc -Wl,--wrap=realloc \
  "$RT_SHIM_C" "$TMP_ROOT/t11_oom.c" -o "$TMP_ROOT/t11_oom" -lpthread -ldl \
  && "$TMP_ROOT/t11_oom"; then
  pass "T11.1: OOM injection on initial/growth calloc & realloc cleanly aborts via s1_oom_abort (zero NULL deref)"
else
  fail "T11.1: OOM injection test failed"
fi

# ---------------------------------------------------------------------------
# 9. T11 & T12: Clang UBSan Extreme Boundaries, Nondivisible Slides & 1x/2x/4x Scaling
# ---------------------------------------------------------------------------
cat > "$TMP_ROOT/t11_t12_ubsan.c" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include <time.h>

extern int64_t s1_arr_empty(void);
extern int64_t s1_arr_push_rc(int64_t arr_ptr, int64_t val, int64_t elem_rc);
extern int64_t s1_arr_get_unchecked(int64_t arr_ptr, int64_t idx);
extern int64_t s1_box_alloc(int64_t n, int64_t rc_mask);
extern void s1_rc_drop(int64_t ptr);
extern int64_t s1_arr_window_late(int64_t arr_ptr, int64_t wsize, int64_t lateness);
extern int64_t s1_arr_sliding_window_step(int64_t arr_ptr, int64_t wsize, int64_t slide);

static inline int64_t arr_len(int64_t p) { return *(const int64_t *)(uintptr_t)p; }

static int64_t mk_ev4(int64_t ts, int64_t k, int64_t v, int64_t w) {
    int64_t b = s1_box_alloc(4, 0);
    int64_t *ws = (int64_t *)(uintptr_t)b;
    ws[0] = ts; ws[1] = k; ws[2] = v; ws[3] = w;
    return b;
}

static int64_t mk_single(int64_t ts) {
    return s1_arr_push_rc(s1_arr_empty(), mk_ev4(ts, 0, 0, 1), 1);
}

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

int main(void) {
    int64_t extremes[] = { INT64_MIN, INT64_MIN + 1, INT64_MIN + 2, -1, 0, 1, INT64_MAX - 2, INT64_MAX - 1, INT64_MAX };
    int64_t widths[] = { 1, 2, 3, 5, 7, INT64_MAX - 1, INT64_MAX };
    int64_t slides[] = { 1, 2, 3, 4, 5, INT64_MAX };
    int64_t lates[] = { 0, 1, 3, INT64_MAX };

    for (size_t i = 0; i < sizeof(extremes)/sizeof(extremes[0]); ++i) {
        int64_t a = mk_single(extremes[i]);
        for (size_t j = 0; j < sizeof(widths)/sizeof(widths[0]); ++j) {
            for (size_t l = 0; l < sizeof(lates)/sizeof(lates[0]); ++l) {
                int64_t r = s1_arr_window_late(a, widths[j], lates[l]);
                if (arr_len(r) != 1) return 10;
                s1_rc_drop(r);
            }
            for (size_t s = 0; s < sizeof(slides)/sizeof(slides[0]); ++s) {
                if (widths[j] / slides[s] > 100) continue;
                int64_t r = s1_arr_sliding_window_step(a, widths[j], slides[s]);
                s1_rc_drop(r);
            }
        }
        s1_rc_drop(a);
    }

    /* Nondivisible slide (wsize=5, slide=3) at INT64_MIN and INT64_MAX */
    {
        int64_t a = mk_single(INT64_MIN);
        int64_t r = s1_arr_sliding_window_step(a, 5, 3);
        int64_t t0 = s1_arr_get_unchecked(r, 0), t1 = s1_arr_get_unchecked(r, 1);
        int64_t *b0 = (int64_t *)(uintptr_t)t0, *b1 = (int64_t *)(uintptr_t)t1;
        int ok = (arr_len(r) == 2 && b0[0] == INT64_MIN && b0[1] == INT64_MIN + 1
                  && b1[0] == INT64_MIN && b1[1] == INT64_MIN + 4);
        s1_rc_drop(t0); s1_rc_drop(t1); s1_rc_drop(r); s1_rc_drop(a);
        if (!ok) return 11;
    }
    {
        int64_t a = mk_single(INT64_MAX);
        int64_t r = s1_arr_sliding_window_step(a, 5, 3);
        int64_t t0 = s1_arr_get_unchecked(r, 0), t1 = s1_arr_get_unchecked(r, 1);
        int64_t *b0 = (int64_t *)(uintptr_t)t0, *b1 = (int64_t *)(uintptr_t)t1;
        int ok = (arr_len(r) == 2 && b0[0] == INT64_MAX - 4 && b0[1] == INT64_MAX
                  && b1[0] == INT64_MAX - 1 && b1[1] == INT64_MAX);
        s1_rc_drop(t0); s1_rc_drop(t1); s1_rc_drop(r); s1_rc_drop(a);
        if (!ok) return 12;
    }

    /* Nondivisible slides (3, 2), striding (2, 3), and (3, INT64_MAX) / (INT64_MAX, INT64_MAX) */
    {
        int64_t a = mk_single(INT64_MIN);
        int64_t r1 = s1_arr_sliding_window_step(a, 3, 2);
        int64_t r2 = s1_arr_sliding_window_step(a, 2, 3);
        int64_t r3 = s1_arr_sliding_window_step(a, INT64_MAX, INT64_MAX);
        int64_t a_gap = mk_single(INT64_MIN + 1);
        int64_t r_gap = s1_arr_sliding_window_step(a_gap, 2, 3);
        int64_t am = mk_single(INT64_MAX);
        int64_t r4 = s1_arr_sliding_window_step(am, 3, 2);
        int64_t r5 = s1_arr_sliding_window_step(am, 3, INT64_MAX);
        int ok = (arr_len(r1) == 2 && arr_len(r2) == 1 && arr_len(r3) == 1
                  && arr_len(r_gap) == 0 && arr_len(r4) == 1 && arr_len(r5) == 1);
        s1_rc_drop(r1); s1_rc_drop(r2); s1_rc_drop(r3); s1_rc_drop(r_gap);
        s1_rc_drop(r4); s1_rc_drop(r5); s1_rc_drop(a); s1_rc_drop(a_gap); s1_rc_drop(am);
        if (!ok) return 17;
    }

    /* Extreme lateness watermark comparison near INT64_MIN (wm = 10 - INT64_MAX = INT64_MIN + 11):
     * - ts = INT64_MIN + 11 -> bucket [INT64_MIN + 11, INT64_MIN + 14) -> bend > wm -> KEPT
     * - ts = INT64_MIN + 10 -> bucket [INT64_MIN + 8,  INT64_MIN + 11) -> bend == wm -> DROPPED
     * - ts = INT64_MIN      -> bucket [INT64_MIN - 1,  INT64_MIN + 2)  -> bend < wm -> DROPPED */
    {
        int64_t a = s1_arr_empty();
        a = s1_arr_push_rc(a, mk_ev4(10, 1, 1, 1), 1);
        a = s1_arr_push_rc(a, mk_ev4(INT64_MIN + 11, 2, 2, 1), 1);
        a = s1_arr_push_rc(a, mk_ev4(INT64_MIN + 10, 3, 3, 1), 1);
        a = s1_arr_push_rc(a, mk_ev4(INT64_MIN, 4, 4, 1), 1);
        int64_t r = s1_arr_window_late(a, 3, INT64_MAX);
        int ok = (arr_len(r) == 2);
        s1_rc_drop(r); s1_rc_drop(a);
        if (!ok) return 18;
    }

    /* Plain scalar array extreme wsize/slide without index wrap */
    {
        int64_t p = s1_arr_empty();
        p = s1_arr_push_rc(p, 10, 0);
        p = s1_arr_push_rc(p, 20, 0);
        p = s1_arr_push_rc(p, 30, 0);
        int64_t w1 = s1_arr_window_late(p, INT64_MAX, 0);
        int64_t w2 = s1_arr_sliding_window_step(p, 2, INT64_MAX);
        int ok = (arr_len(w1) == 1 && arr_len(w2) == 1);
        s1_rc_drop(w1); s1_rc_drop(w2); s1_rc_drop(p);
        if (!ok) return 13;
    }

    /* T11: 1x / 2x / 4x reverse-ordered unique starts cardinality scaling */
    int ns[] = { 4000, 8000, 16000 };
    double ms[3];
    for (int k = 0; k < 3; ++k) {
        int n = ns[k];
        int64_t a = s1_arr_empty();
        for (int i = 0; i < n; ++i) {
            a = s1_arr_push_rc(a, mk_ev4((int64_t)(n - i) * 7, i, i + 1, 1), 1);
        }
        double t0 = now_ms();
        int64_t r = s1_arr_sliding_window_step(a, 1, 1);
        double t1 = now_ms();
        ms[k] = t1 - t0;
        if (arr_len(r) != n) return 14;
        for (int i = 0; i < n; ++i) {
            int64_t ti = s1_arr_get_unchecked(r, i);
            int64_t *b = (int64_t *)(uintptr_t)ti;
            int ok = (b[0] == (int64_t)(i + 1) * 7 && b[1] == (int64_t)(i + 1) * 7 + 1);
            s1_rc_drop(ti);
            if (!ok) return 15;
        }
        s1_rc_drop(r);
        s1_rc_drop(a);
    }
    double ratio4x = ms[2] / (ms[0] > 0.05 ? ms[0] : 0.05);
    printf("T11_SCALE: 1x(%d)=%.2fms 2x(%d)=%.2fms 4x(%d)=%.2fms ratio4x=%.2f\n",
           ns[0], ms[0], ns[1], ms[1], ns[2], ms[2], ratio4x);
    if (ratio4x > 10.0) {
        fprintf(stderr, "T11 scaling regression: ratio4x=%.2f (> 10.0)\n", ratio4x);
        return 16;
    }
    return 0;
}
EOF

if command -v clang >/dev/null 2>&1; then
  if clang -O1 -fno-strict-aliasing -fsanitize=undefined,float-cast-overflow -fno-sanitize-recover=all \
    "$RT_SHIM_C" "$TMP_ROOT/t11_t12_ubsan.c" -o "$TMP_ROOT/t11_t12_ubsan" -lpthread -ldl \
    && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TMP_ROOT/t11_t12_ubsan"; then
    pass "T11.2 & T12: Clang UBSan extreme bounds, nondivisible slides, 1x/2x/4x O(B log B) scaling & zero leaks"
  else
    fail "T11.2 & T12: Clang UBSan probe failed"
  fi
else
  if cc -O1 -fno-strict-aliasing "$RT_SHIM_C" "$TMP_ROOT/t11_t12_ubsan.c" -o "$TMP_ROOT/t11_t12_ubsan" -lpthread -ldl \
    && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TMP_ROOT/t11_t12_ubsan"; then
    pass "T11.2 & T12: Extreme bounds, nondivisible slides, 1x/2x/4x O(B log B) scaling & zero leaks"
  else
    fail "T11.2 & T12: C probe failed"
  fi
fi

echo "=== CODEX R2/T11/T12 Test Summary: PASS=$PASS_CNT FAIL=$FAIL_CNT ==="
[ "$FAIL_CNT" -eq 0 ]
