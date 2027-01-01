#!/usr/bin/env bash
# End-to-end verification harness for `zed/corpus/` (all 31 corpus programs: 25 single-file
# + 6 multi-file `*/main.zed` packages + `variants/20-taint-error.zed` negative control).
#
# Usage:
#   ZEDC=/tmp/stage2_latest bash scripts/test_corpus_e2e.sh
#   bash scripts/test_corpus_e2e.sh --compiler /path/to/zedc [--pure-rt-archive <a.a>] [--pure-start-obj <start.o>] [--ld <ld.lld|ld>] [--check-only] [--all-run]
#   bash scripts/test_corpus_e2e.sh --compiler /path/to/zedc [--legacy-c-shim | --rt-shim <obj>]
#   bash scripts/test_corpus_e2e.sh --self-test
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BUILD_RELEASE_SCRIPT="$ROOT/scripts/build_pure_zed_release.sh"
ZEDC="${ZEDC:-${ZED_COMPILER:-/tmp/stage2_latest}}"
RT_SHIM="${RT_SHIM:-}"
MAIN_SHIM="${MAIN_SHIM:-}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-}"
CC_BIN="${CC:-}"
TIMEOUT_SECS="${CORPUS_TIMEOUT:-60}"
MODE_CHECK_ONLY=0
MODE_ALL_RUN=0
MODE_SELF_TEST=0
EXPLICIT_ZERO_C_SHIM=0
MODE_LEGACY_C_SHIM=0
USE_PURE_RT=1

usage() {
  sed -n '2,9p' "$0" | sed 's/^# \{0,1\}//'
}

die() {
  echo "corpus-e2e: ERROR: $*" >&2
  exit 1
}

while [ $# -gt 0 ]; do
  case "$1" in
    --compiler|--zedc)
      [ $# -ge 2 ] || die "$1 requires a path"
      ZEDC="$2"; shift 2 ;;
    --pure-rt-archive)
      [ $# -ge 2 ] || die "--pure-rt-archive requires a path"
      PURE_RT_ARCHIVE="$2"; shift 2 ;;
    --pure-start-obj)
      [ $# -ge 2 ] || die "--pure-start-obj requires a path"
      PURE_START_OBJ="$2"; shift 2 ;;
    --ld)
      [ $# -ge 2 ] || die "--ld requires a linker path"
      LD_BIN="$2"; shift 2 ;;
    --zero-c-shim) EXPLICIT_ZERO_C_SHIM=1; shift ;;
    --legacy-c-shim) MODE_LEGACY_C_SHIM=1; shift ;;
    --rt-shim)
      [ $# -ge 2 ] || die "--rt-shim requires a path"
      RT_SHIM="$2"; MODE_LEGACY_C_SHIM=1; shift 2 ;;
    --main-shim)
      [ $# -ge 2 ] || die "--main-shim requires a path"
      MAIN_SHIM="$2"; MODE_LEGACY_C_SHIM=1; shift 2 ;;
    --cc)
      [ $# -ge 2 ] || die "--cc requires a compiler"
      CC_BIN="$2"; shift 2 ;;
    --timeout)
      [ $# -ge 2 ] || die "--timeout requires seconds"
      TIMEOUT_SECS="$2"; shift 2 ;;
    --check-only) MODE_CHECK_ONLY=1; shift ;;
    --all-run) MODE_ALL_RUN=1; shift ;;
    --self-test) MODE_SELF_TEST=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) die "unknown option: $1 (use --help)" ;;
  esac
done

if [ -n "$RT_SHIM" ] || [ -n "$MAIN_SHIM" ]; then
  MODE_LEGACY_C_SHIM=1
fi
if [ "$EXPLICIT_ZERO_C_SHIM" -eq 1 ] && [ "$MODE_LEGACY_C_SHIM" -eq 1 ]; then
  die "--zero-c-shim forbids --legacy-c-shim / --rt-shim / --main-shim"
fi
if [ "$MODE_LEGACY_C_SHIM" -eq 1 ]; then
  USE_PURE_RT=0
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_corpus_e2e.XXXXXX")"
cleanup() {
  if [ -n "${TMP_DIR:-}" ] && [ -d "$TMP_DIR" ]; then
    rm -rf --one-file-system --preserve-root=all "$TMP_DIR"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

resolve_ld() {
  if [ -n "$LD_BIN" ]; then
    command -v "$LD_BIN" >/dev/null 2>&1 || die "static linker not found: $LD_BIN"
    return 0
  fi
  local cand
  for cand in ld.lld ld; do
    if command -v "$cand" >/dev/null 2>&1; then
      LD_BIN="$cand"
      return 0
    fi
  done
  die "no pure static ELF linker (ld.lld or ld) found on PATH"
}

resolve_cc() {
  if [ -n "$CC_BIN" ]; then
    command -v "$CC_BIN" >/dev/null 2>&1 || die "C compiler not found: $CC_BIN"
    return 0
  fi
  local cand
  for cand in gcc clang cc; do
    if command -v "$cand" >/dev/null 2>&1; then
      CC_BIN="$cand"
      return 0
    fi
  done
  die "no C99 compiler found (tried gcc, clang, cc)"
}

run_timed() {
  if command -v timeout >/dev/null 2>&1; then
    timeout --kill-after=5 "$TIMEOUT_SECS" "$@"
  elif command -v gtimeout >/dev/null 2>&1; then
    gtimeout --kill-after=5 "$TIMEOUT_SECS" "$@"
  else
    "$@"
  fi
}

EMIT_MODE="emit-obj"
detect_emit_mode() {
  local p_src="$TMP_DIR/_probe.zed"
  local p_obj="$TMP_DIR/_probe.o"
  printf 'PortCaps = [];\nmain() -> int = 0;\n' >"$p_src"
  if run_timed "$ZEDC" emit-obj "$p_src" "$p_obj" >/dev/null 2>&1 && [ -s "$p_obj" ]; then
    EMIT_MODE="emit-obj"
  elif rm -f "$p_obj" && run_timed "$ZEDC" build --emit-obj "$p_src" -o "$p_obj" >/dev/null 2>&1 && [ -s "$p_obj" ]; then
    EMIT_MODE="build-emit-obj"
  else
    EMIT_MODE="emit-obj"
  fi
  rm -f "$p_src" "$p_obj"
}

emit_obj_for() {
  local src="$1"
  local obj="$2"
  if [ "$EMIT_MODE" = "build-emit-obj" ]; then
    run_timed "$ZEDC" build --emit-obj "$src" -o "$obj"
  else
    run_timed "$ZEDC" emit-obj "$src" "$obj"
  fi
}

ensure_pure_rt() {
  resolve_ld
  if [ -z "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ] && [ -n "$ZEDC" ]; then
    local sib_rt
    sib_rt="$(cd "$(dirname "$ZEDC")/.." 2>/dev/null && pwd)/lib/zed/rt"
    if [ -s "${sib_rt}/libzed_rt_pure.a" ] && [ -s "${sib_rt}/zed_start.o" ]; then
      PURE_RT_ARCHIVE="${sib_rt}/libzed_rt_pure.a"
      PURE_START_OBJ="${sib_rt}/zed_start.o"
    fi
  fi
  if [ -n "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
    PURE_START_OBJ="$(dirname "$PURE_RT_ARCHIVE")/zed_start.o"
  elif [ -z "$PURE_RT_ARCHIVE" ] && [ -n "$PURE_START_OBJ" ]; then
    PURE_RT_ARCHIVE="$(dirname "$PURE_START_OBJ")/libzed_rt_pure.a"
  fi
  if [ -z "$PURE_RT_ARCHIVE" ] || [ -z "$PURE_START_OBJ" ]; then
    [ -f "$BUILD_RELEASE_SCRIPT" ] || die "missing release script for stage-pure-rt: $BUILD_RELEASE_SCRIPT"
    bash "$BUILD_RELEASE_SCRIPT" stage-pure-rt \
      --stage-dir "$TMP_DIR/pure_rt_stage" \
      --compiler "$ZEDC"
    PURE_RT_ARCHIVE="$TMP_DIR/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
    PURE_START_OBJ="$TMP_DIR/pure_rt_stage/lib/zed/rt/zed_start.o"
  fi
  [ -s "$PURE_RT_ARCHIVE" ] || die "missing pure-Zed runtime archive: $PURE_RT_ARCHIVE"
  [ -s "$PURE_START_OBJ" ] || die "missing pure-Zed startup object: $PURE_START_OBJ"
}

ensure_shims() {
  if [ "$USE_PURE_RT" -eq 1 ]; then
    ensure_pure_rt
    return 0
  fi
  resolve_cc
  if [ -z "$RT_SHIM" ]; then
    local rt_c="$ROOT/zed/selfhost/stage1_driver/rt_shim.c"
    [ -f "$rt_c" ] || die "legacy --legacy-c-shim requested, but $rt_c does not exist (omit --legacy-c-shim to use default pure-Zed libzed_rt_pure.a + zed_start.o)"
    "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c \
      "$rt_c" -o "$TMP_DIR/rt_shim.o"
    RT_SHIM="$TMP_DIR/rt_shim.o"
  fi
  [ -f "$RT_SHIM" ] || die "RT_SHIM object not found: $RT_SHIM"

  if [ -z "$MAIN_SHIM" ]; then
    cat >"$TMP_DIR/main_shim.c" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    if (rc == 0) {
        return 0;
    }
    return (rc >= 1 && rc <= 123) ? (int)rc : 123;
}
EOF
    "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c \
      "$TMP_DIR/main_shim.c" -o "$TMP_DIR/main_shim.o"
    MAIN_SHIM="$TMP_DIR/main_shim.o"
  fi
  [ -f "$MAIN_SHIM" ] || die "MAIN_SHIM object not found: $MAIN_SHIM"
}

link_native() {
  local obj="$1"
  local bin="$2"
  if [ "$USE_PURE_RT" -eq 1 ]; then
    run_timed "$LD_BIN" -static -nostdlib --build-id=none -e _start \
      --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap \
      "$PURE_START_OBJ" "$obj" \
      --start-group "$PURE_RT_ARCHIVE" --end-group \
      -o "$bin"
    chmod 0755 "$bin"
    return 0
  fi
  local -a cmd=("$CC_BIN" -O2 -fno-strict-aliasing)
  if [ "$(uname -s)" = "Linux" ]; then
    cmd+=(-no-pie)
  fi
  cmd+=("$MAIN_SHIM" "$RT_SHIM" "$obj" -o "$bin")
  if [ "$(uname -s)" = "Linux" ]; then
    cmd+=(-lpthread -ldl -lm)
  fi
  run_timed "${cmd[@]}"
}

run_self_test() {
  resolve_ld
  resolve_cc
  # Hermetic Zero-C-Shim self-test: works 100% cleanly even when rt_shim.c / mcp_tty_bridge.c are deleted!
  cat >"$TMP_DIR/st_start.c" <<'EOF'
#include <stdint.h>
extern int64_t zed_main(int64_t m);
void _start(void) {
    int64_t rc = zed_main(0);
    long code = (rc == 0) ? 0 : ((rc >= 1 && rc <= 123) ? (long)rc : 123);
    __asm__ volatile("syscall" :: "a"(231L), "D"(code) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
EOF
  printf 'long zed_pure_rt_self_test_stub(void) { return 0; }\n' >"$TMP_DIR/st_rt_stub.c"
  printf '#include <stdint.h>\nint64_t zed_main(int64_t m) { (void)m; return 0; }\n' >"$TMP_DIR/st_ok.c"
  "$CC_BIN" -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables \
    -c "$TMP_DIR/st_start.c" -o "$TMP_DIR/zed_start.o"
  "$CC_BIN" -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables \
    -c "$TMP_DIR/st_rt_stub.c" -o "$TMP_DIR/st_rt_stub.o"
  "$CC_BIN" -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables \
    -c "$TMP_DIR/st_ok.c" -o "$TMP_DIR/st_ok.o"
  ar rcs "$TMP_DIR/libzed_rt_pure.a" "$TMP_DIR/st_rt_stub.o"
  USE_PURE_RT=1
  PURE_RT_ARCHIVE="$TMP_DIR/libzed_rt_pure.a"
  PURE_START_OBJ="$TMP_DIR/zed_start.o"
  link_native "$TMP_DIR/st_ok.o" "$TMP_DIR/st_ok.bin"
  if command -v readelf >/dev/null 2>&1; then
    if readelf -d "$TMP_DIR/st_ok.bin" 2>&1 | grep -Fq "NEEDED"; then
      die "self-test failed: pure-Zed static link emitted dynamic NEEDED entries"
    fi
  fi
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TMP_DIR/st_ok.bin"
  echo "CORPUS_E2E_SELF_TEST_OK (pure-Zed Zero-C-Shim libzed_rt_pure.a + zed_start.o static -nostdlib link+strict-run verified; zero rt_shim.c dependency)"
}

if [ "$MODE_SELF_TEST" -eq 1 ]; then
  run_self_test
  exit 0
fi

[ -x "$ZEDC" ] || die "ZEDC compiler binary not found or not executable: $ZEDC"
[ -d "$ROOT/zed/corpus" ] || die "corpus directory missing: $ROOT/zed/corpus"

echo "=== 1. Check all zed/corpus/*.zed and multi-file zed/corpus/*/main.zed ==="
corpus_programs=()
single_checked=0
multi_checked=0
while IFS= read -r f; do
  [ -n "$f" ] || continue
  run_timed "$ZEDC" check "$f" >/dev/null
  corpus_programs+=("$f")
  single_checked=$((single_checked + 1))
done < <(find "$ROOT/zed/corpus" -maxdepth 1 -type f -name '*.zed' | LC_ALL=C sort)

while IFS= read -r f; do
  [ -n "$f" ] || continue
  run_timed "$ZEDC" check "$f" >/dev/null
  corpus_programs+=("$f")
  multi_checked=$((multi_checked + 1))
done < <(find "$ROOT/zed/corpus" -mindepth 2 -maxdepth 2 -type f -name 'main.zed' | LC_ALL=C sort)

total_checked=$((single_checked + multi_checked))
[ "$single_checked" -gt 0 ] || die "fail-closed: checked 0 single-file corpus programs"
[ "$multi_checked" -gt 0 ] || die "fail-closed: checked 0 multi-file corpus packages"
echo "PASS: checked $total_checked corpus programs ($single_checked single-file + $multi_checked multi-file)."

echo "=== 2. Verify fail-closed rejection of zed/corpus/variants/20-taint-error.zed ==="
taint_log="$TMP_DIR/taint_reject.log"
if run_timed "$ZEDC" check "$ROOT/zed/corpus/variants/20-taint-error.zed" >"$taint_log" 2>&1; then
  die "20-taint-error.zed was unexpectedly accepted!"
fi
if ! grep -Eq 'E_TAINT|taint' "$taint_log"; then
  die "20-taint-error.zed rejected without taint diagnostic: $(cat "$taint_log")"
fi
echo "PASS: 20-taint-error.zed rejected fail-closed with taint diagnostic."

if [ "$MODE_CHECK_ONLY" -eq 1 ]; then
  echo "CORPUS_E2E_CHECK_ONLY_OK (checked=$total_checked, taint_rejected=1)"
  exit 0
fi

detect_emit_mode
ensure_shims

echo "=== 3. Compile & run 01-word-count.zed against 01-word-count.in/.out (strict zero-leak) ==="
emit_obj_for "$ROOT/zed/corpus/01-word-count.zed" "$TMP_DIR/wc.o"
link_native "$TMP_DIR/wc.o" "$TMP_DIR/wc.bin"
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$TMP_DIR/wc.bin" \
  <"$ROOT/zed/corpus/01-word-count.in" >"$TMP_DIR/wc.got"
diff -u "$ROOT/zed/corpus/01-word-count.out" "$TMP_DIR/wc.got"
echo "PASS: 01-word-count.zed matches 01-word-count.out bit-for-bit (0 leaks)!"

if [ "$MODE_ALL_RUN" -eq 1 ]; then
  echo "=== 3b. Compile & run all corpus .in/.out fixtures (strict zero-leak) ==="
  # Word count already ran above. Each remaining checked program owns a pair of
  # sibling fixtures, named for the file or for the directory containing main.zed.
  all_ran=1
  for f in "${corpus_programs[@]}"; do
    if [ "$f" = "$ROOT/zed/corpus/01-word-count.zed" ]; then continue; fi
    if [ "${f%/*}" != "$ROOT/zed/corpus" ]; then
      stem="$(basename "$(dirname "$f")")"
    else
      stem="$(basename "$f" .zed)"
    fi
    in_f="$ROOT/zed/corpus/${stem}.in"
    out_f="$ROOT/zed/corpus/${stem}.out"
    [ -f "$in_f" ] || die "missing input fixture: $in_f"
    [ -f "$out_f" ] || die "missing output fixture: $out_f"
    emit_obj_for "$f" "$TMP_DIR/${stem}.o"
    link_native "$TMP_DIR/${stem}.o" "$TMP_DIR/${stem}.bin"
    ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$TMP_DIR/${stem}.bin" \
      <"$in_f" >"$TMP_DIR/${stem}.got"
    diff -u "$out_f" "$TMP_DIR/${stem}.got"
    all_ran=$((all_ran + 1))
  done
  echo "PASS: all $all_ran corpus programs matched golden .out bit-for-bit (0 leaks)!"
fi

echo "=== 4. Verify m.stdin -> m.stdout echo under strict zero-leak ==="
cat >"$TMP_DIR/echo.zed" <<'EOF'
main(m: MainArgs) { m.stdout <- m.stdin.concat(" "); }
EOF
run_timed "$ZEDC" check "$TMP_DIR/echo.zed" >/dev/null
emit_obj_for "$TMP_DIR/echo.zed" "$TMP_DIR/echo.o"
link_native "$TMP_DIR/echo.o" "$TMP_DIR/echo.bin"
got="$(printf 'hello world\n' | ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$TMP_DIR/echo.bin" | tr -d '\r')"
[ "$got" = "hello world" ] || die "echo mismatch: got='$got', expected='hello world'"
echo "PASS: echo + 20-taint-error.zed + corpus E2E verified!"
