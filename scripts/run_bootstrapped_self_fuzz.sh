#!/usr/bin/env bash
# Bootstrapped multi-core self-fuzzing orchestrator driving:
#   1. Deterministic pure-Zed self-fuzzing harnesses in `zed/tooling/self_fuzz/`,
#      `zed/tooling/self_fuzz_v2/` (auto-discovered if present), domain v0.9.1 harnesses
#      (`ZABI v1`, `Wasm32 linear memory`, `Kintex-7 ECC`), and `libzed/src/fuzz_smt/tests/`, AND
#   2. Live multi-core compiler self-fuzzing via bootstrapped `zed_fuzz_cli.zed`,
#      `unified_corpus_runner.zed`, and all 16 pure-Zed generators (`zed/tooling/self_fuzz/gen_*.zed`
#      + `zed/tooling/self_fuzz/fuzz_ecs_4_pillars_gen.zed` + `libzed/src/fuzz_smt/zed_fuzz_gen.zed`)
#      against `${ZEDC_BIN:-/tmp/stage2_latest}`.
#
# Usage:
#   [ZEDC_BIN=/tmp/stage2_latest] [FUZZ_ITERS=200] bash scripts/run_bootstrapped_self_fuzz.sh \
#     [--zedc /path/to/zedc] \
#     [--libzed-dir /home/luke/Work/libzed] \
#     [--jobs N] [--iters M] [--seed S] [--out-dir DIR] \
#     [--timeout SECS] [--harness-timeout SECS] \
#     [--wasm-target wasm32-wasi|wasm32-standalone|none] [--no-wasm] \
#     [--skip-harnesses] [--skip-live-generators] [--harnesses-only] \
#     [--pure-rt-archive A] [--pure-start-obj O] [--ld LD] [--zero-c-shim] \
#     [--legacy-c-shim] [--rt-shim OBJ] [--main-shim OBJ] [--cc CC] \
#     [--smoke] [--dry-run] [-h|--help]
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BUILD_RELEASE_SCRIPT="$ROOT/scripts/build_pure_zed_release.sh"
ZEDC="${ZEDC_BIN:-${ZEDC:-}}"
LIBZED_DIR="${LIBZED_DIR:-/home/luke/Work/libzed}"
JOBS="${FUZZ_JOBS:-}"
ITERS=""
ENV_FUZZ_ITERS="${FUZZ_ITERS:-}"
SEED="${FUZZ_SEED:-1337}"
OUT_DIR=""
TIMEOUT_SECS="${SELF_FUZZ_TIMEOUT:-30}"
HARNESS_TIMEOUT_SECS="${SELF_FUZZ_HARNESS_TIMEOUT:-}"
WASM_TARGET="wasm32-wasi"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-}"
RT_SHIM="${RT_SHIM:-}"
MAIN_SHIM="${MAIN_SHIM:-}"
CC_BIN="${CC:-}"
EXPLICIT_ZERO_C_SHIM=0
MODE_LEGACY_C_SHIM=0
USE_PURE_RT=1
SMOKE=0
DRY_RUN=0
SKIP_HARNESSES=0
SKIP_LIVE_GENS=0
HARNESSES_ONLY=0
UCR_BUDGET="32"

usage() {
  sed -n '2,21p' "$0" | sed 's/^# \{0,1\}//'
}

die() {
  echo "bootstrapped-self-fuzz: ERROR: $*" >&2
  exit 2
}

is_pos_int() {
  [[ "${1:-}" =~ ^[1-9][0-9]*$ ]]
}

detect_default_jobs() {
  local n=4
  if command -v nproc >/dev/null 2>&1; then
    n="$(nproc 2>/dev/null || echo 4)"
  elif command -v getconf >/dev/null 2>&1; then
    n="$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)"
  fi
  if ! is_pos_int "$n"; then
    n=4
  fi
  if [ "$n" -gt 8 ]; then
    n=8
  fi
  echo "$n"
}

while [ $# -gt 0 ]; do
  case "$1" in
    --zedc|--compiler)
      [ $# -ge 2 ] || die "$1 requires a binary path"
      ZEDC="$2"; shift 2 ;;
    --libzed-dir)
      [ $# -ge 2 ] || die "--libzed-dir requires a directory path"
      LIBZED_DIR="$2"; shift 2 ;;
    --jobs|-j)
      [ $# -ge 2 ] || die "$1 requires a positive integer"
      JOBS="$2"; shift 2 ;;
    --iters)
      [ $# -ge 2 ] || die "--iters requires a positive integer"
      ITERS="$2"; shift 2 ;;
    --seed)
      [ $# -ge 2 ] || die "--seed requires a positive integer"
      SEED="$2"; shift 2 ;;
    --out-dir)
      [ $# -ge 2 ] || die "--out-dir requires a directory path"
      OUT_DIR="$2"; shift 2 ;;
    --timeout)
      [ $# -ge 2 ] || die "--timeout requires a positive integer"
      TIMEOUT_SECS="$2"; shift 2 ;;
    --harness-timeout)
      [ $# -ge 2 ] || die "--harness-timeout requires a positive integer"
      HARNESS_TIMEOUT_SECS="$2"; shift 2 ;;
    --wasm-target)
      [ $# -ge 2 ] || die "--wasm-target requires a target name (or 'none')"
      WASM_TARGET="$2"; shift 2 ;;
    --no-wasm)
      WASM_TARGET="none"; shift ;;
    --skip-harnesses)
      SKIP_HARNESSES=1; shift ;;
    --skip-live-generators)
      SKIP_LIVE_GENS=1; shift ;;
    --harnesses-only)
      HARNESSES_ONLY=1; shift ;;
    --pure-rt-archive)
      [ $# -ge 2 ] || die "--pure-rt-archive requires a path"
      PURE_RT_ARCHIVE="$2"; shift 2 ;;
    --pure-start-obj)
      [ $# -ge 2 ] || die "--pure-start-obj requires a path"
      PURE_START_OBJ="$2"; shift 2 ;;
    --ld)
      [ $# -ge 2 ] || die "--ld requires a linker path"
      LD_BIN="$2"; shift 2 ;;
    --zero-c-shim)
      EXPLICIT_ZERO_C_SHIM=1; shift ;;
    --legacy-c-shim)
      MODE_LEGACY_C_SHIM=1; shift ;;
    --rt-shim)
      [ $# -ge 2 ] || die "--rt-shim requires an object path"
      RT_SHIM="$2"; MODE_LEGACY_C_SHIM=1; shift 2 ;;
    --main-shim)
      [ $# -ge 2 ] || die "--main-shim requires an object path"
      MAIN_SHIM="$2"; MODE_LEGACY_C_SHIM=1; shift 2 ;;
    --cc)
      [ $# -ge 2 ] || die "--cc requires a C compiler"
      CC_BIN="$2"; shift 2 ;;
    --smoke)
      SMOKE=1; shift ;;
    --dry-run)
      DRY_RUN=1; shift ;;
    -h|--help)
      usage; exit 0 ;;
    *)
      die "unknown option: $1 (use --help)" ;;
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

if [ "$SMOKE" -eq 1 ]; then
  [ -n "$JOBS" ] || JOBS="2"
  [ -n "$ITERS" ] || ITERS="6"
  UCR_BUDGET="16"
else
  [ -n "$JOBS" ] || JOBS="$(detect_default_jobs)"
  if [ -z "$ITERS" ]; then
    ITERS="${ENV_FUZZ_ITERS:-40}"
  fi
fi

if [ -z "$HARNESS_TIMEOUT_SECS" ]; then
  if [ "$TIMEOUT_SECS" -lt 180 ]; then
    HARNESS_TIMEOUT_SECS="180"
  else
    HARNESS_TIMEOUT_SECS="$TIMEOUT_SECS"
  fi
fi

if [ -z "$ZEDC" ]; then
  if [ -x /tmp/stage2_latest ]; then
    ZEDC="/tmp/stage2_latest"
  elif [ -x /home/luke/.local/bin/zedc ]; then
    ZEDC="/home/luke/.local/bin/zedc"
  elif command -v zedc >/dev/null 2>&1; then
    ZEDC="$(command -v zedc)"
  fi
fi

if [ -z "$OUT_DIR" ]; then
  OUT_DIR="$ROOT/target/bootstrapped_self_fuzz"
fi

is_pos_int "$JOBS" || die "--jobs must be a positive integer (got '$JOBS')"
is_pos_int "$ITERS" || die "--iters must be a positive integer (got '$ITERS')"
is_pos_int "$SEED" || die "--seed must be a positive integer (got '$SEED')"
is_pos_int "$TIMEOUT_SECS" || die "--timeout must be a positive integer (got '$TIMEOUT_SECS')"
is_pos_int "$HARNESS_TIMEOUT_SECS" || die "--harness-timeout must be a positive integer (got '$HARNESS_TIMEOUT_SECS')"

case "$WASM_TARGET" in
  wasm32-wasi|wasm32-standalone|none) ;;
  *) die "--wasm-target must be one of: wasm32-wasi, wasm32-standalone, none (got '$WASM_TARGET')" ;;
esac

[ -n "$ZEDC" ] || die "--zedc not provided and no default zedc found"
[ -x "$ZEDC" ] || die "zedc binary not found or not executable: $ZEDC"
[ -d "$LIBZED_DIR" ] || die "libzed directory not found: $LIBZED_DIR"
[ -f "$LIBZED_DIR/src/fuzz_smt/zed_fuzz_cli.zed" ] || \
  die "missing $LIBZED_DIR/src/fuzz_smt/zed_fuzz_cli.zed"
[ -f "$LIBZED_DIR/src/fuzz_smt/unified_corpus_runner.zed" ] || \
  die "missing $LIBZED_DIR/src/fuzz_smt/unified_corpus_runner.zed"

# Normalize paths to absolute without requiring OUT_DIR to exist yet.
ZEDC="$(cd "$(dirname "$ZEDC")" && pwd)/$(basename "$ZEDC")"
LIBZED_DIR="$(cd "$LIBZED_DIR" && pwd)"

# Discover deterministic pure-Zed self-fuzzing & domain harnesses in canonical sorted order.
declare -a HARNESS_DIRS=()
declare -a HARNESS_FILES=()
declare -a HARNESS_LABELS=()
declare -a SELF_FUZZ_V2_CHECKS=()
SELF_FUZZ_V2_COUNT=0
HARNESSES_MISSING=0
HARNESSES_MISSING_REPO=0

add_harness() {
  local workdir="$1"
  local rel="$2"
  local label="$3"
  if [ -f "$workdir/$rel" ]; then
    HARNESS_DIRS+=("$workdir")
    HARNESS_FILES+=("$rel")
    HARNESS_LABELS+=("$label")
  else
    HARNESSES_MISSING=$((HARNESSES_MISSING + 1))
    if [ "$workdir" = "$ROOT" ]; then
      HARNESSES_MISSING_REPO=$((HARNESSES_MISSING_REPO + 1))
    fi
    echo "WARN: listed harness missing: $workdir/$rel ($label)" >&2
  fi
}

discover_harnesses() {
  local f rel base
  HARNESS_DIRS=()
  HARNESS_FILES=()
  HARNESS_LABELS=()
  SELF_FUZZ_V2_CHECKS=()
  SELF_FUZZ_V2_COUNT=0
  HARNESSES_MISSING=0
  HARNESSES_MISSING_REPO=0

  # 1. Master v0.9.1 campaign suite + all landed `zed/tooling/self_fuzz/` RTG tests.
  add_harness "$ROOT" "zed/tooling/self_fuzz/v091_self_fuzz_campaign_rtg_tests.zed" \
    "sf_v091_campaign"
  if [ -d "$ROOT/zed/tooling/self_fuzz/tests" ]; then
    while IFS= read -r f; do
      [ -n "$f" ] || continue
      rel="${f#"$ROOT/"}"
      base="$(basename "$f" .zed)"
      add_harness "$ROOT" "$rel" "sf_${base}"
    done < <(find "$ROOT/zed/tooling/self_fuzz/tests" -maxdepth 1 -type f -name '*.zed' | LC_ALL=C sort)
  fi

  # 2. Auto-discovered `zed/tooling/self_fuzz_v2/` modules and tests (when landed).
  if [ -d "$ROOT/zed/tooling/self_fuzz_v2" ]; then
    while IFS= read -r f; do
      [ -n "$f" ] || continue
      rel="${f#"$ROOT/"}"
      base="$(basename "$f" .zed)"
      SELF_FUZZ_V2_COUNT=$((SELF_FUZZ_V2_COUNT + 1))
      case "$rel" in
        zed/tooling/self_fuzz_v2/tests/*)
          add_harness "$ROOT" "$rel" "sfv2_${base}"
          ;;
        *)
          case "$base" in
            *_tests|*_rtg_tests)
              add_harness "$ROOT" "$rel" "sfv2_${base}"
              ;;
            *_test)
              if grep -Eq '^[[:space:]]*main[[:space:]]*\(' "$f"; then
                add_harness "$ROOT" "$rel" "sfv2_${base}"
              else
                SELF_FUZZ_V2_CHECKS+=("$rel")
              fi
              ;;
            *)
              SELF_FUZZ_V2_CHECKS+=("$rel")
              ;;
          esac
          ;;
      esac
    done < <(find "$ROOT/zed/tooling/self_fuzz_v2" -maxdepth 2 -type f -name '*.zed' | LC_ALL=C sort)
  fi

  # 3. Domain v0.9.1 pure-Zed harnesses: ZABI v1 manifests, Wasm32 linear memory, Kintex-7 ECC, fuzz_smt.
  add_harness "$ROOT" "zed/lib/dynlib/tests/zabi_header_v1_tests.zed" "domain_zabi_header_v1"
  add_harness "$ROOT" "zed/lib/dynlib/tests/zabi_dynlib_e2e_rtg_tests.zed" "domain_zabi_dynlib_e2e"
  add_harness "$ROOT" "zed/backend/wasm_full/tests/wasm_playground_linear_mem_abi_rtg_tests.zed" \
    "domain_wasm32_linear_mem"
  add_harness "$ROOT" "zed/backend/fpga_kintex7/tests/k7_bram36_ecc_rtg_tests.zed" \
    "domain_kintex7_bram36_ecc"
  add_harness "$ROOT" "zed/lib/fpga/tests/fpga_hamming_secded_rtg_tests.zed" \
    "domain_kintex7_hamming_ecc"
  add_harness "$ROOT" "zed/lib/fuzz_smt/tests/unified_corpus_runner_rtg_tests.zed" \
    "domain_zed_lib_ucr"

  # 4. Passing `libzed/src/fuzz_smt/tests/` RTG harnesses.
  add_harness "$LIBZED_DIR" "src/fuzz_smt/tests/unified_corpus_runner_rtg_tests.zed" "libzed_ucr_rtg"
  add_harness "$LIBZED_DIR" "src/fuzz_smt/tests/zed_fuzz_gen_tests.zed" "libzed_fuzz_gen_tests"
  add_harness "$LIBZED_DIR" "src/fuzz_smt/tests/zed_fuzz_tests.zed" "libzed_fuzz_tests"
}

discover_harnesses

# Deterministic shard partitioning: active_jobs = min(JOBS, ITERS).
ACTIVE_JOBS="$JOBS"
if [ "$ACTIVE_JOBS" -gt "$ITERS" ]; then
  ACTIVE_JOBS="$ITERS"
fi

declare -a SHARD_SEEDS=()
declare -a SHARD_COUNTS=()
declare -a SHARD_ENDS=()

compute_shard_plan() {
  local base=$((ITERS / ACTIVE_JOBS))
  local rem=$((ITERS % ACTIVE_JOBS))
  local offset=0
  local j cnt s_start s_end
  SHARD_SEEDS=()
  SHARD_COUNTS=()
  SHARD_ENDS=()
  for ((j = 0; j < ACTIVE_JOBS; j++)); do
    cnt="$base"
    if [ "$j" -lt "$rem" ]; then
      cnt=$((cnt + 1))
    fi
    s_start=$((SEED + offset))
    s_end=$((s_start + cnt - 1))
    SHARD_SEEDS+=("$s_start")
    SHARD_COUNTS+=("$cnt")
    SHARD_ENDS+=("$s_end")
    offset=$((offset + cnt))
  done
}

compute_shard_plan

if [ "$DRY_RUN" -eq 1 ]; then
  echo "DRY_RUN: bootstrapped self-fuzz plan"
  echo "  zedc: $ZEDC"
  echo "  libzed_dir: $LIBZED_DIR"
  echo "  jobs_requested: $JOBS"
  echo "  active_shards: $ACTIVE_JOBS"
  echo "  iters: $ITERS"
  echo "  seed: $SEED"
  echo "  out_dir: $OUT_DIR"
  echo "  timeout_secs: $TIMEOUT_SECS"
  echo "  harness_timeout_secs: $HARNESS_TIMEOUT_SECS"
  echo "  wasm_target: $WASM_TARGET"
  echo "  smoke: $SMOKE"
  echo "  skip_harnesses: $SKIP_HARNESSES"
  echo "  skip_live_generators: $SKIP_LIVE_GENS"
  echo "  harnesses_only: $HARNESSES_ONLY"
  echo "  strict_env: ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1"
  echo "  bootstrap_targets:"
  echo "    - $LIBZED_DIR/src/fuzz_smt/zed_fuzz_cli.zed"
  echo "    - $LIBZED_DIR/src/fuzz_smt/unified_corpus_runner.zed"
  if [ -d "$ROOT/zed/tooling/self_fuzz" ]; then
    echo "    - $ROOT/zed/tooling/self_fuzz/ (16-generator live corpus emitter, incl. fuzz_ecs_4_pillars_gen.zed)"
  fi
  echo "  pure_zed_harnesses: ${#HARNESS_FILES[@]} (self_fuzz_v2_files=$SELF_FUZZ_V2_COUNT)"
  for ((j = 0; j < ${#HARNESS_FILES[@]}; j++)); do
    echo "    - [${HARNESS_LABELS[$j]}] ${HARNESS_FILES[$j]}"
  done
  echo "  shard_plan:"
  for ((j = 0; j < ACTIVE_JOBS; j++)); do
    echo "    shard=$j seed_start=${SHARD_SEEDS[$j]} count=${SHARD_COUNTS[$j]} seed_end=${SHARD_ENDS[$j]}"
  done
  exit 0
fi

# Workspace setup + fail-safe cleanup.
WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_self_fuzz.XXXXXX")"
declare -a CHILD_PIDS=()

cleanup() {
  local pid
  for pid in "${CHILD_PIDS[@]:-}"; do
    if [ -n "$pid" ] && kill -0 "$pid" 2>/dev/null; then
      kill "$pid" 2>/dev/null || true
    fi
  done
  wait 2>/dev/null || true
  if [ -n "${WORK_DIR:-}" ] && [ -d "$WORK_DIR" ]; then
    rm -rf --one-file-system --preserve-root=all "$WORK_DIR"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

mkdir -p "$OUT_DIR" "$OUT_DIR/reproducers" "$WORK_DIR/bin" "$WORK_DIR/obj" \
  "$WORK_DIR/probe" "$WORK_DIR/shards" "$WORK_DIR/harnesses" "$WORK_DIR/sf_emit"
# Read-only symlink into libzed/src so generated driver files in WORK_DIR can import
# `src.fuzz_smt.*` without ever writing a single file inside LIBZED_DIR.
ln -sfn "$LIBZED_DIR/src" "$WORK_DIR/src"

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

run_timed_secs() {
  local secs="$1"
  shift
  if command -v timeout >/dev/null 2>&1; then
    timeout --kill-after=5 "$secs" "$@"
  elif command -v gtimeout >/dev/null 2>&1; then
    gtimeout --kill-after=5 "$secs" "$@"
  else
    "$@"
  fi
}

run_timed() {
  run_timed_secs "$TIMEOUT_SECS" "$@"
}

run_strict_timed() {
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$@"
}

run_strict_harness_timed() {
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed_secs "$HARNESS_TIMEOUT_SECS" "$@"
}

ensure_shims() {
  if [ "$USE_PURE_RT" -eq 1 ]; then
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
        --stage-dir "$WORK_DIR/pure_rt_stage" \
        --compiler "$ZEDC"
      PURE_RT_ARCHIVE="$WORK_DIR/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
      PURE_START_OBJ="$WORK_DIR/pure_rt_stage/lib/zed/rt/zed_start.o"
    fi
    [ -s "$PURE_RT_ARCHIVE" ] || die "missing pure-Zed runtime archive: $PURE_RT_ARCHIVE"
    [ -s "$PURE_START_OBJ" ] || die "missing pure-Zed startup object: $PURE_START_OBJ"
    return 0
  fi

  resolve_cc
  if [ -z "$RT_SHIM" ]; then
    [ -f "$ROOT/zed/selfhost/stage1_driver/rt_shim.c" ] || \
      die "legacy --legacy-c-shim requested, but missing $ROOT/zed/selfhost/stage1_driver/rt_shim.c (omit --legacy-c-shim to use default pure-Zed libzed_rt_pure.a + zed_start.o)"
    "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c \
      "$ROOT/zed/selfhost/stage1_driver/rt_shim.c" -o "$WORK_DIR/obj/rt_shim.o"
    RT_SHIM="$WORK_DIR/obj/rt_shim.o"
  fi
  [ -f "$RT_SHIM" ] || die "RT_SHIM object not found: $RT_SHIM"

  if [ -z "$MAIN_SHIM" ]; then
    cat >"$WORK_DIR/obj/main_shim.c" <<'EOF'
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
      "$WORK_DIR/obj/main_shim.c" -o "$WORK_DIR/obj/main_shim.o"
    MAIN_SHIM="$WORK_DIR/obj/main_shim.o"
  fi
  [ -f "$MAIN_SHIM" ] || die "MAIN_SHIM object not found: $MAIN_SHIM"
}

link_native() {
  local obj="$1"
  local bin="$2"
  if [ "$USE_PURE_RT" -eq 1 ]; then
    run_timed "$LD_BIN" -static -nostdlib --build-id=none -e _start \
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

EMIT_MODE="emit-obj"
DIALECT_DOT_ACC=0
DIALECT_FORBID_CTRL_SEMI=0
DIALECT_HAS_MIX=0
DIALECT_ECS_PILLARS_MASK=0
DIALECT_ECS_REJECT_MASK=0
WASM_EMIT_SUPPORTED=0

check_wasm_magic() {
  local wf="$1"
  [ -s "$wf" ] || return 1
  local magic
  magic="$(od -An -tx1 -N4 "$wf" 2>/dev/null | tr -d ' \n\r\t')"
  [ "$magic" = "0061736d" ]
}

detect_compiler_dialect() {
  local p_src="$WORK_DIR/probe/emit_probe.zed"
  local p_obj="$WORK_DIR/probe/emit_probe.o"
  printf 'PortCaps = [];\nmain() -> int = 0;\n' >"$p_src"
  if run_strict_timed "$ZEDC" emit-obj "$p_src" "$p_obj" >/dev/null 2>&1 && [ -s "$p_obj" ]; then
    EMIT_MODE="emit-obj"
  elif rm -f "$p_obj" && run_strict_timed "$ZEDC" build --emit-obj "$p_src" -o "$p_obj" >/dev/null 2>&1 && [ -s "$p_obj" ]; then
    EMIT_MODE="build-emit-obj"
  else
    EMIT_MODE="emit-obj"
  fi

  local dot_src="$WORK_DIR/probe/dot_acc_probe.zed"
  cat >"$dot_src" <<'EOF'
PortCaps = [];
main() -> int {
    st = loop i {
        initial .acc = 0;
        while i < 3;
        .acc' = .acc + i;
    };
    if st.acc == 3 { 0 } else { 1 }
}
EOF
  if run_strict_timed "$ZEDC" check "$dot_src" >/dev/null 2>&1; then
    DIALECT_DOT_ACC=1
  else
    DIALECT_DOT_ACC=0
  fi

  local semi_src="$WORK_DIR/probe/ctrl_semi_probe.zed"
  local semi_log="$WORK_DIR/probe/ctrl_semi_probe.log"
  if [ "$DIALECT_DOT_ACC" -eq 1 ]; then
    cat >"$semi_src" <<'EOF'
PortCaps = [];
main() -> int {
    st = loop i {
        initial .acc = 0;
        while i < 3;
        if i == 1 {
            .acc' = .acc + 1;
        };
    };
    if st.acc == 1 { 0 } else { 1 }
}
EOF
  else
    cat >"$semi_src" <<'EOF'
PortCaps = [];
main() -> int {
    st = loop i {
        initial .acc = 0;
        while i < 3;
        if i == 1 {
            acc' = acc + 1;
        };
    };
    if st.acc == 1 { 0 } else { 1 }
}
EOF
  fi
  if run_strict_timed "$ZEDC" check "$semi_src" >"$semi_log" 2>&1; then
    DIALECT_FORBID_CTRL_SEMI=0
  else
    if grep -Eq 'E_(SYN_)?EMPTY_STMT' "$semi_log"; then
      DIALECT_FORBID_CTRL_SEMI=1
    else
      DIALECT_FORBID_CTRL_SEMI=0
    fi
  fi

  local mix_src="$WORK_DIR/probe/mix_probe.zed"
  cat >"$mix_src" <<'EOF'
PortCaps = [];
poly(x: int) -> int = mix(x + 1);
main() -> int = if poly(2) == 3 { 0 } else { 1 };
EOF
  if run_strict_timed "$ZEDC" check "$mix_src" >/dev/null 2>&1; then
    DIALECT_HAS_MIX=1
  else
    DIALECT_HAS_MIX=0
  fi

  # Probe each of the 5 `@min_aws` / ECS & FFI pillars (valid + static-reject enforcement)
  # so `fuzz_ecs_4_pillars_gen.zed` runs full valid/reject verification on supported pillars
  # and crash/leak-free stress verification on not-yet-landed bootstrap dialect pillars.
  DIALECT_ECS_PILLARS_MASK=0
  DIALECT_ECS_REJECT_MASK=0
  local ecs_p0="$WORK_DIR/probe/ecs_p0_generic.zed"
  local ecs_p0r="$WORK_DIR/probe/ecs_p0_generic_rej.zed"
  cat >"$ecs_p0" <<'EOF'
PortCaps = [];
struct Handle(T) { id: int, payload: T }
struct Assets(T) { count: int, root: Handle(T) }
main() -> int {
    h: Handle(int) = Handle(id: 1, payload: 2);
    a: Assets(int) = Assets(count: 1, root: h);
    if a.root.id == 1 { 0 } else { 1 }
}
EOF
  cat >"$ecs_p0r" <<'EOF'
PortCaps = [];
struct Handle(T) { id: int, payload: T }
main() -> int {
    h: Handle(int) = Handle(id: 1, payload: 2);
    bad: Handle(Utf8String) = h;
    bad.id
}
EOF
  if run_strict_timed "$ZEDC" check "$ecs_p0" >/dev/null 2>&1; then
    DIALECT_ECS_PILLARS_MASK=$((DIALECT_ECS_PILLARS_MASK | 1))
    if ! run_strict_timed "$ZEDC" check "$ecs_p0r" >/dev/null 2>&1; then
      DIALECT_ECS_REJECT_MASK=$((DIALECT_ECS_REJECT_MASK | 1))
    fi
  fi

  local ecs_p1="$WORK_DIR/probe/ecs_p1_unboxed.zed"
  local ecs_p1r="$WORK_DIR/probe/ecs_p1_unboxed_rej.zed"
  cat >"$ecs_p1" <<'EOF'
PortCaps = [];
@unboxed
struct Vec3 { x: f32, y: f32, z: f32 }
main() -> int {
    v = Vec3(x: 1.0, y: 2.0, z: 3.0);
    pts: [Vec3] = [v];
    if pts.len == 1 { 0 } else { 1 }
}
EOF
  cat >"$ecs_p1r" <<'EOF'
PortCaps = [];
@unboxed
struct Vec3 { x: f32, y: f32, z: f32 }
@unboxed
struct BadUnboxed { label: Utf8String, v: Vec3 }
main() -> int = 0;
EOF
  if run_strict_timed "$ZEDC" check "$ecs_p1" >/dev/null 2>&1; then
    DIALECT_ECS_PILLARS_MASK=$((DIALECT_ECS_PILLARS_MASK | 2))
    if ! run_strict_timed "$ZEDC" check "$ecs_p1r" >/dev/null 2>&1; then
      DIALECT_ECS_REJECT_MASK=$((DIALECT_ECS_REJECT_MASK | 2))
    fi
  fi

  local ecs_p2="$WORK_DIR/probe/ecs_p2_f32.zed"
  local ecs_p2r="$WORK_DIR/probe/ecs_p2_f32_rej.zed"
  cat >"$ecs_p2" <<'EOF'
PortCaps = [];
main() -> int {
    xs: [f32] = loop i { initial .a: [f32] = []; while i < 2; a' = a.push((1 + i) as f32); }.a;
    if xs.len == 2 { 0 } else { 1 }
}
EOF
  cat >"$ecs_p2r" <<'EOF'
PortCaps = [];
main() -> int {
    xs: [f32] = ["oops"];
    xs.len
}
EOF
  if run_strict_timed "$ZEDC" check "$ecs_p2" >/dev/null 2>&1; then
    DIALECT_ECS_PILLARS_MASK=$((DIALECT_ECS_PILLARS_MASK | 4))
    if ! run_strict_timed "$ZEDC" check "$ecs_p2r" >/dev/null 2>&1; then
      DIALECT_ECS_REJECT_MASK=$((DIALECT_ECS_REJECT_MASK | 4))
    fi
  fi

  local ecs_p3="$WORK_DIR/probe/ecs_p3_swapout.zed"
  local ecs_p3r="$WORK_DIR/probe/ecs_p3_swapout_rej.zed"
  cat >"$ecs_p3" <<'EOF'
PortCaps = [];
struct ChunkRec { vals: [f64], gen: int }
ChunkRec.bump(self, d: int) -> ChunkRec = self with { gen = self.gen + d };
main() -> int {
    cs: [[f64]] = [[1.0, 2.0]];
    recs: [ChunkRec] = [ChunkRec(vals: [1.0], gen: 0)];
    cs[0]*.push(3.0);
    recs[0]*.bump(1);
    fb = cs[4]*.set(0, 9.0) else #outOfBounds -> 0;
    if cs.len == 1 && fb == 0 { 0 } else { 1 }
}
EOF
  cat >"$ecs_p3r" <<'EOF'
PortCaps = [];
main() -> int {
    cs: [[f64]] = [[1.0, 2.0]];
    cs[4]*.set(0, 9.0);
    0
}
EOF
  if run_strict_timed "$ZEDC" check "$ecs_p3" >/dev/null 2>&1; then
    DIALECT_ECS_PILLARS_MASK=$((DIALECT_ECS_PILLARS_MASK | 8))
    if ! run_strict_timed "$ZEDC" check "$ecs_p3r" >/dev/null 2>&1; then
      DIALECT_ECS_REJECT_MASK=$((DIALECT_ECS_REJECT_MASK | 8))
    fi
  fi

  local ecs_p4="$WORK_DIR/probe/ecs_p4_borrowed.zed"
  local ecs_p4r="$WORK_DIR/probe/ecs_p4_borrowed_rej.zed"
  cat >"$ecs_p4" <<'EOF'
PortCaps = [];
@foreign("c", "c_f32_dot_slice")
f32DotSlice: (@borrowed a: [f32], @borrowed b: [f32]) -> f32 with commutes(#all);
main() -> int = 0;
EOF
  cat >"$ecs_p4r" <<'EOF'
PortCaps = [];
@foreign("c", "c_bad_borrowed_ret")
badRet: (@borrowed a: [f32]) -> @borrowed [f32] with commutes(#all);
main() -> int = 0;
EOF
  if run_strict_timed "$ZEDC" check "$ecs_p4" >/dev/null 2>&1; then
    DIALECT_ECS_PILLARS_MASK=$((DIALECT_ECS_PILLARS_MASK | 16))
    if ! run_strict_timed "$ZEDC" check "$ecs_p4r" >/dev/null 2>&1; then
      DIALECT_ECS_REJECT_MASK=$((DIALECT_ECS_REJECT_MASK | 16))
    fi
  fi

  if [ "$WASM_TARGET" != "none" ]; then
    local w_out="$WORK_DIR/probe/wasm_probe.wasm"
    if run_strict_timed "$ZEDC" emit-obj --target="$WASM_TARGET" "$p_src" "$w_out" >/dev/null 2>&1 \
      && check_wasm_magic "$w_out"; then
      WASM_EMIT_SUPPORTED=1
    else
      WASM_EMIT_SUPPORTED=0
    fi
  fi
}

emit_obj_strict() {
  local src="$1"
  local obj="$2"
  if [ "$EMIT_MODE" = "build-emit-obj" ]; then
    run_strict_timed "$ZEDC" build --emit-obj "$src" -o "$obj"
  else
    run_strict_timed "$ZEDC" emit-obj "$src" "$obj"
  fi
}

emit_obj_strict_harness() {
  local src="$1"
  local obj="$2"
  if [ "$EMIT_MODE" = "build-emit-obj" ]; then
    run_strict_harness_timed "$ZEDC" build --emit-obj "$src" -o "$obj"
  else
    run_strict_harness_timed "$ZEDC" emit-obj "$src" "$obj"
  fi
}

# Detect fatal compiler/runtime failure signatures (crash, ICE, segfault, leak, strict-rt, timeout).
is_fatal_rc_or_log() {
  local rc="$1"
  local logf="$2"
  # 124 = timeout, 86 = leak (ZED_S1_VERIFY_LIVE_ZERO), 87 = UAF/double-drop (ZED_RT_STRICT), >=128 = signal
  if [ "$rc" -eq 124 ] || [ "$rc" -eq 86 ] || [ "$rc" -eq 87 ] || [ "$rc" -ge 128 ]; then
    return 0
  fi
  if [ -f "$logf" ] && grep -Eiq \
    'zed-rt-strict|zed-s1-rc: leak|internal compiler error|\bICE\b|segmentation fault|SIGSEGV|SIGABRT|SIGBUS|SIGFPE|SIGILL|AddressSanitizer|UndefinedBehaviorSanitizer|panicked at|assertion failed' \
    "$logf"; then
    return 0
  fi
  return 1
}

# Classify fatal exit-code/log signatures so shrinkers preserve exact crash classes (D416).
classify_fatal_rc() {
  local rc="$1"
  local logf="$2"
  if [ "$rc" -ge 128 ]; then
    printf 'sig:%s' "$rc"
  elif [ "$rc" -eq 124 ]; then
    printf 'timeout:124'
  elif [ "$rc" -eq 86 ]; then
    printf 'leak:86'
  elif [ "$rc" -eq 87 ]; then
    printf 'uaf:87'
  elif is_fatal_rc_or_log "$rc" "$logf"; then
    printf 'log_fatal'
  else
    printf 'nonfatal'
  fi
}

# Verify compiler diagnostic output matches expected diagnostic code without accepting unrelated parse errors (D418).
diag_matches_output() {
  local diag="$1"
  local logf="$2"
  [ -n "$diag" ] || return 1
  [ -f "$logf" ] || return 1
  if grep -Fq "$diag" "$logf"; then
    return 0
  fi
  case "$diag" in
    E_SYN_EMPTY_STMT)
      grep -Eq 'E_(SYN_)?EMPTY_STMT' "$logf"
      ;;
    E_SYN_UNDOTTED_FIELD_REF)
      grep -Eiq 'E_(SYN_)?UNDOTTED_FIELD_REF|undotted' "$logf"
      ;;
    E_PARSE_DUPLICATE_ELSE)
      grep -Eiq 'E_PARSE_DUPLICATE_ELSE|duplicate.*else|unexpected.*else|parse error' "$logf"
      ;;
    E_TYPE_MISMATCH)
      ! grep -Eiq '^parse error:' "$logf" && grep -Eiq 'E_TYPE_MISMATCH|type mismatch|cannot assign|expected.*got|incompatible|check error' "$logf"
      ;;
    E_UNREACHABLE_MATCH_ARM)
      ! grep -Eiq '^parse error:' "$logf" && grep -Eiq 'E_UNREACHABLE_MATCH_ARM|unreachable|redundant.*arm|check error' "$logf"
      ;;
    E_CAPABILITY_*)
      ! grep -Eiq '^parse error:' "$logf" && grep -Eiq 'E_CAPABILITY_|capability|PortCaps|main.*value|check error' "$logf"
      ;;
    E_TAINT_*|E_CRYPTOSAFE_*)
      ! grep -Eiq '^parse error:' "$logf" && grep -Eiq 'E_TAINT_|E_CRYPTOSAFE_|cryptosafe|taint|secret|unbounded|check error' "$logf"
      ;;
    E_STATIC_REJECT)
      ! grep -Eiq '^parse error:' "$logf" && grep -Eiq 'check error|bounds|width|overflow|range|static|E_' "$logf"
      ;;
    *)
      return 1
      ;;
  esac
}

# Save and bounded ddmin-minimize a failing reproducer into OUT_DIR/reproducers/.
repro_still_fails() {
  local kind="$1"
  local cand="$2"
  local scratch="$3"
  local exp_exit="${4:-0}"
  local orig_fatal_class="${5:-}"
  local orig_out_file="${6:-}"
  local out_log="$scratch/m.out"
  local err_log="$scratch/m.err"
  local rc=0

  case "$kind" in
    check_fail|check_crash|neg_compiler_crash)
      rc=0
      run_strict_timed "$ZEDC" check "$cand" >"$out_log" 2>"$err_log" || rc=$?
      if [ "$kind" = "check_crash" ] || [ "$kind" = "neg_compiler_crash" ]; then
        cat "$out_log" "$err_log" >"$scratch/m.both"
        local cur_cls
        cur_cls="$(classify_fatal_rc "$rc" "$scratch/m.both")"
        [ "$cur_cls" != "nonfatal" ] && { [ -z "$orig_fatal_class" ] || [ "$cur_cls" = "$orig_fatal_class" ]; }
      else
        [ "$rc" -ne 0 ]
      fi
      ;;
    reject_accepted)
      rc=0
      run_strict_timed "$ZEDC" check "$cand" >"$out_log" 2>"$err_log" || rc=$?
      [ "$rc" -eq 0 ]
      ;;
    neg_expected_empty_stmt)
      rc=0
      run_strict_timed "$ZEDC" check "$cand" >"$out_log" 2>"$err_log" || rc=$?
      cat "$out_log" "$err_log" >"$scratch/m.both"
      if [ "$rc" -eq 0 ] || ! grep -Eq 'E_(SYN_)?EMPTY_STMT' "$scratch/m.both"; then
        return 0
      fi
      return 1
      ;;
    fmt_fail|fmt_crash)
      rc=0
      run_strict_timed "$ZEDC" fmt "$cand" >"$out_log" 2>"$err_log" || rc=$?
      if [ "$kind" = "fmt_crash" ]; then
        cat "$out_log" "$err_log" >"$scratch/m.both"
        local cur_cls
        cur_cls="$(classify_fatal_rc "$rc" "$scratch/m.both")"
        [ "$cur_cls" != "nonfatal" ] && { [ -z "$orig_fatal_class" ] || [ "$cur_cls" = "$orig_fatal_class" ]; }
      else
        [ "$rc" -ne 0 ]
      fi
      ;;
    fmt_idempotency)
      local f1="$scratch/m.fmt1.zed"
      local f2="$scratch/m.fmt2.zed"
      run_strict_timed "$ZEDC" fmt "$cand" >"$f1" 2>"$err_log" || return 1
      run_strict_timed "$ZEDC" fmt "$f1" >"$f2" 2>>"$err_log" || return 1
      ! cmp -s "$f1" "$f2"
      ;;
    fmt_recheck)
      local f1="$scratch/m.fmt1.zed"
      run_strict_timed "$ZEDC" fmt "$cand" >"$f1" 2>"$err_log" || return 1
      rc=0
      run_strict_timed "$ZEDC" check "$f1" >"$out_log" 2>"$err_log" || rc=$?
      [ "$rc" -ne 0 ]
      ;;
    emit_obj_fail)
      rc=0
      emit_obj_strict "$cand" "$scratch/m.o" >"$out_log" 2>"$err_log" || rc=$?
      [ "$rc" -ne 0 ]
      ;;
    link_fail)
      emit_obj_strict "$cand" "$scratch/m.o" >/dev/null 2>&1 || return 1
      rc=0
      link_native "$scratch/m.o" "$scratch/m.bin" >"$out_log" 2>"$err_log" || rc=$?
      [ "$rc" -ne 0 ]
      ;;
    native_runtime_or_leak)
      emit_obj_strict "$cand" "$scratch/m.o" >/dev/null 2>&1 || return 1
      link_native "$scratch/m.o" "$scratch/m.bin" >/dev/null 2>&1 || return 1
      rc=0
      run_strict_timed "$scratch/m.bin" >"$out_log" 2>"$err_log" || rc=$?
      cat "$out_log" "$err_log" >"$scratch/m.both"
      [ "$rc" -ne "$exp_exit" ] || is_fatal_rc_or_log "$rc" "$scratch/m.both"
      ;;
    diff_fmt_divergence)
      local f1="$scratch/m.fmt1.zed"
      run_strict_timed "$ZEDC" fmt "$cand" >"$f1" 2>/dev/null || return 1
      emit_obj_strict "$cand" "$scratch/m1.o" >/dev/null 2>&1 || return 1
      emit_obj_strict "$f1" "$scratch/m2.o" >/dev/null 2>&1 || return 1
      link_native "$scratch/m1.o" "$scratch/m1.bin" >/dev/null 2>&1 || return 1
      link_native "$scratch/m2.o" "$scratch/m2.bin" >/dev/null 2>&1 || return 1
      local rc1=0 rc2=0
      run_strict_timed "$scratch/m1.bin" >"$scratch/m1.out" 2>/dev/null || rc1=$?
      run_strict_timed "$scratch/m2.bin" >"$scratch/m2.out" 2>/dev/null || rc2=$?
      [ "$rc1" -ne "$rc2" ] || ! cmp -s "$scratch/m1.out" "$scratch/m2.out"
      ;;
    stdout_mismatch)
      [ -n "$orig_out_file" ] && [ -f "$orig_out_file" ] || return 1
      emit_obj_strict "$cand" "$scratch/m.o" >/dev/null 2>&1 || return 1
      link_native "$scratch/m.o" "$scratch/m.bin" >/dev/null 2>&1 || return 1
      rc=0
      run_strict_timed "$scratch/m.bin" >"$out_log" 2>"$err_log" || rc=$?
      cat "$out_log" "$err_log" >"$scratch/m.both"
      [ "$rc" -eq "$exp_exit" ] && ! is_fatal_rc_or_log "$rc" "$scratch/m.both" && cmp -s "$out_log" "$orig_out_file"
      ;;
    wasm_emit_fail)
      rc=0
      run_strict_timed "$ZEDC" emit-obj --target="$WASM_TARGET" "$cand" "$scratch/m.wasm" \
        >"$out_log" 2>"$err_log" || rc=$?
      [ "$rc" -ne 0 ] || ! check_wasm_magic "$scratch/m.wasm"
      ;;
    *)
      return 1
      ;;
  esac
}

minimize_and_save_repro() {
  local shard="$1"
  local seed_k="$2"
  local tag="$3"
  local kind="$4"
  local src="$5"
  local exit_code="$6"
  local cmd_desc="$7"
  local out_log="$8"
  local err_log="$9"
  local scratch="${10}"
  local exp_exit="${11:-0}"
  local do_ddmin="${12:-1}"

  local rdir="$OUT_DIR/reproducers/repro_shard${shard}_seed${seed_k}_${tag}_${kind}"
  mkdir -p "$rdir"
  cp "$src" "$rdir/original.zed"
  [ -f "$out_log" ] && cp "$out_log" "$rdir/stdout.log" || : >"$rdir/stdout.log"
  [ -f "$err_log" ] && cp "$err_log" "$rdir/stderr.log" || : >"$rdir/stderr.log"

  local cur="$scratch/ddmin_cur.zed"
  local cand="$scratch/ddmin_cand.zed"
  cp "$src" "$cur"

  local orig_both="$scratch/ddmin_orig.both"
  cat "$rdir/stdout.log" "$rdir/stderr.log" >"$orig_both"
  local orig_fatal_class
  orig_fatal_class="$(classify_fatal_rc "$exit_code" "$orig_both")"

  local orig_lines cur_lines probes=0 max_probes=48
  orig_lines="$(wc -l <"$cur" | tr -d ' ')"
  cur_lines="$orig_lines"

  # Bounded line-level ddmin (chunk deletion, n = 2, 4, 8, ...) for first occurrence per bucket.
  if [ "$do_ddmin" -eq 1 ] && [ "$kind" != "reject_accepted" ]; then
    local n=2
    while [ "$cur_lines" -gt 1 ] && [ "$probes" -lt "$max_probes" ]; do
      local chunk=$(( (cur_lines + n - 1) / n ))
      local reduced=0
      local start=1
      while [ "$start" -le "$cur_lines" ] && [ "$probes" -lt "$max_probes" ]; do
        local end=$((start + chunk - 1))
        if [ "$end" -gt "$cur_lines" ]; then
          end="$cur_lines"
        fi
        awk -v s="$start" -v e="$end" 'NR < s || NR > e { print }' "$cur" >"$cand"
        if [ -s "$cand" ]; then
          probes=$((probes + 1))
          if repro_still_fails "$kind" "$cand" "$scratch" "$exp_exit" "$orig_fatal_class" "$rdir/stdout.log"; then
            mv "$cand" "$cur"
            cur_lines="$(wc -l <"$cur" | tr -d ' ')"
            reduced=1
            break
          fi
        fi
        start=$((end + 1))
      done
      if [ "$reduced" -eq 1 ]; then
        if [ "$n" -gt 2 ]; then
          n=$((n - 1))
        fi
      else
        if [ "$n" -ge "$cur_lines" ]; then
          break
        fi
        n=$((n * 2))
        if [ "$n" -gt "$cur_lines" ]; then
          n="$cur_lines"
        fi
      fi
    done
  fi

  cp "$cur" "$rdir/minimized.zed"
  cat >"$rdir/meta.txt" <<EOF
shard=$shard
seed=$seed_k
tag=$tag
kind=$kind
exit_code=$exit_code
expected_exit=$exp_exit
cmd=$cmd_desc
zedc=$ZEDC
original_lines=$orig_lines
minimized_lines=$cur_lines
ddmin_probes=$probes
EOF
}

# Deterministic 62-bit xorshift PRNG step (mirrors `unified_corpus_runner.zed`).
rng_next() {
  local s="$1"
  local mask=4611686018427387903
  if [ "$s" -le 0 ]; then
    s=1
  else
    s=$(( s & mask ))
  fi
  s=$(( (s ^ ((s << 13) & mask)) & mask ))
  s=$(( s ^ (s >> 7) ))
  s=$(( (s ^ ((s << 17) & mask)) & mask ))
  if [ "$s" -eq 0 ]; then
    s=1
  fi
  echo "$s"
}

# Heal a raw `zed_fuzz_cli`-emitted program so it typechecks, compiles, and runs natively.
heal_fuzz_cli_program() {
  local in_file="$1"
  local out_file="$2"
  if [ "$DIALECT_DOT_ACC" -eq 1 ]; then
    awk '
      {
        gsub(/v_arr = xs1\[1\];/, "v_arr = xs1[1] else #outOfBounds -> @sentinel 0;");
        gsub(/v_map = mp1\[3\];/, "v_map = mp1[3] else #notFound -> @sentinel 0;");
        gsub(/sum'\'' = sum \+ next_v;/, ".sum'\'' = .sum + next_v;");
        gsub(/arr'\'' = arr\.push\(next_v\);/, ".arr'\'' = .arr.push(next_v);");
        gsub(/mp'\'' = mp\.set\(k, next_v\);/, ".mp'\'' = .mp.set(k, next_v);");
        gsub(/if sum \+ next_v >/, "if .sum + next_v >");
        if ($0 ~ /^[[:space:]]*};$/ && prev ~ /break;/) {
          sub(/};$/, "}");
        }
        print;
        prev = $0;
      }
    ' "$in_file" >"$out_file"
  else
    awk '
      {
        gsub(/v_arr = xs1\[1\];/, "v_arr = xs1[1] else #outOfBounds -> @sentinel 0;");
        gsub(/v_map = mp1\[3\];/, "v_map = mp1[3] else #notFound -> @sentinel 0;");
        if ($0 ~ /^[[:space:]]*};$/ && prev ~ /break;/) {
          sub(/};$/, "}");
        }
        print;
        prev = $0;
      }
    ' "$in_file" >"$out_file"
  fi
  printf '\nmain() -> int = if fuzz_run() == fuzz_run() then 0 else 1;\n' >>"$out_file"
}

# Generate a deterministic multi-feature Zed program covering expressions, loops, `.acc`/`.acc'`,
# `for`, `match`, `is`, failure atoms, structs, `with`, maps, arrays, sets, generics, BigInt, `@cryptosafe`.
generate_grammar_mutant() {
  local seed_k="$1"
  local out_file="$2"
  local s="$seed_k"
  s="$(rng_next "$s")"; local c1=$(( (s % 19) + 1 ))
  s="$(rng_next "$s")"; local c2=$(( (s % 13) + 2 ))
  s="$(rng_next "$s")"; local c3=$(( (s % 7) + 3 ))
  s="$(rng_next "$s")"; local mask_v=$(( (s % 251) + 1 ))
  s="$(rng_next "$s")"; local use_guard=$(( s % 2 ))
  s="$(rng_next "$s")"; local secret_bit=$(( s % 2 ))
  s="$(rng_next "$s")"; local tag_sel=$(( s % 3 ))

  local acc_r="acc"
  local acc_w="acc'"
  local arr_r="arr"
  local arr_w="arr'"
  if [ "$DIALECT_DOT_ACC" -eq 1 ]; then
    acc_r=".acc"
    acc_w=".acc'"
    arr_r=".arr"
    arr_w=".arr'"
  fi

  local tag_init="#alpha"
  if [ "$tag_sel" -eq 1 ]; then
    tag_init="#beta"
  elif [ "$tag_sel" -eq 2 ]; then
    tag_init="#gamma"
  fi

  local for_line="ys = for k in 0..=${c3} { k * ${c1} + ${c2} };"
  if [ "$use_guard" -eq 1 ]; then
    for_line="ys = for k in 0..=${c3} where k > 0 { k * ${c1} + ${c2} };"
  fi

  cat >"$out_file" <<EOF
//! Deterministic grammar-mutator fuzz program (seed=${seed_k}).
PortCaps = [];

type Maybe(T) = #some(T) | #none;
type Res(T) = #ok(T) | #missing;
struct Box(T) { val: T }
struct TaggedRec { id: int, tag: #alpha | #beta | #gamma = ${tag_init} }

unwrap_maybe(m: Maybe(int), fallback: int) -> int = match m {
    #some(v) -> v,
    #none -> fallback,
};

score_tag(t: #alpha | #beta | #gamma) -> int = match t {
    (#alpha | #beta) -> ${c1},
    #gamma -> ${c2},
};

handle_res(r: Res(int)) -> int {
    raw: int | #missing = match r {
        #ok(v) -> v + ${c2},
        #missing -> #missing,
    };
    raw else #missing -> @sentinel ${c1}
}

@cryptosafe
ct_mix(
    bit: int[0..=1] with taint(#secret),
    a: int[0..=255] with taint(#secret),
    b: int[0..=255] with taint(#secret),
) -> int {
    m = 0 - bitAnd(bit, 1);
    sel = bitOr(bitAnd(m, a), bitAnd(bitXor(m, -1), b));
    bitAnd(bitXor(sel, ${mask_v}), 255)
}

run_kernel(n: int) -> int {
    st = loop i {
        initial .acc = ${c1};
        initial .arr: [int] = [];
        while i < n;
        delta = (i * ${c2}) - (if i > 1 then 1 else 0);
        if ${acc_r} < 5000 {
            ${acc_w} = ${acc_r} + delta;
            ${arr_w} = ${arr_r}.push(delta);
        }
    };
    ${for_line}
    mp0 = Map((0, st.acc), (1, ys.len));
    mp1 = mp0.set(2, st.arr.len).set(3, 0).remove(1);
    mp_zero = mp1[3] else #notFound -> @sentinel -77;
    mp_miss = mp1[1] else #notFound -> @sentinel 1;
    mp_has = if mp1.contains(3) && !mp1.contains(1) { 1 } else { 0 };
    s0 = Set(0, 1, 2);
    s1 = s0.insert(3).remove(1);
    set_alg = s0.union(s1).len + s0.intersect(s1).len + s0.diff(s1).len;
    has_key = if 2 in s0 then 1 else 0;
    m_val: Maybe(int) = if st.arr.len > 0 { #some(st.arr[0] else #outOfBounds -> @sentinel 0) } else { #none };
    is_hit = if m_val is #some(_) then 1 else 0;
    b0 = Box(val: unwrap_maybe(m_val, ${c2}));
    b1 = b0 with { val = b0.val + ${c1} };
    tr0 = TaggedRec(id: b1.val);
    tr1 = tr0 with { id = tr0.id + score_tag(tr0.tag), tag = #gamma };
    r_ok = handle_res(#ok(tr1.id));
    r_miss = handle_res(#missing);
    v_map = mp1[2] else #notFound -> @sentinel 0;
    big_base = 9_223_372_036_854_775_807 + ${c1};
    big_hi = big_base - 9_223_372_036_854_775_807;
    big_lo = ((0 - 9_223_372_036_854_775_807 - 1) - ${c1}) - (0 - 9_223_372_036_854_775_807 - 1);
    big_mul = if big_base * ${c2} > 9_223_372_036_854_775_807 { 1 } else { 0 };
    big_div = if big_base div ${c2} > 0 { 1 } else { 0 };
    big_mod = big_base mod ${c3};
    big_ok = big_hi + big_lo + big_mul + big_div + big_mod;
    ct = ct_mix(${secret_bit}, ${c1}, ${c2});
    st.acc + ys.len + v_map + mp_zero + mp_miss + mp_has + set_alg + has_key + is_hit + r_ok + r_miss + big_ok + ct
}

main() -> int {
    a = run_kernel(${c3});
    b = run_kernel(${c3});
    if a == b { 0 } else { 1 }
}
EOF
}

# Generate a Wasm-eligible pure numeric Zed program for `--target=$WASM_TARGET`.
generate_wasm_mutant() {
  local seed_k="$1"
  local out_file="$2"
  local s="$seed_k"
  s="$(rng_next "$s")"; local k1=$(( (s % 31) + 1 ))
  s="$(rng_next "$s")"; local k2=$(( (s % 17) + 2 ))
  s="$(rng_next "$s")"; local k3=$(( (s % 11) + 1 ))

  cat >"$out_file" <<EOF
//! Deterministic Wasm lowering fuzz program (seed=${seed_k}).
PortCaps = [];

mix_pair(a: int, b: int) -> int {
    t = a * ${k1} + b * ${k2};
    if t > 50 { t - ${k3} } else { t + ${k3} }
}

main() -> int {
    x = mix_pair(${k2}, ${k3});
    y = mix_pair(${k2}, ${k3});
    if x == y { 0 } else { 1 }
}
EOF
}

# Generate a deterministic negative/stress syntax mutant for fail-closed crash/leak testing.
generate_negative_mutant() {
  local seed_k="$1"
  local out_file="$2"
  local variant=$(( seed_k % 11 ))

  case "$variant" in
    0)
      if [ "$DIALECT_DOT_ACC" -eq 1 ]; then
        cat >"$out_file" <<'EOF'
PortCaps = [];
main() -> int {
    st = loop i {
        initial .acc = 0;
        while i < 3;
        if i == 1 {
            .acc' = .acc + 1;
        };
    };
    st.acc
}
EOF
      else
        cat >"$out_file" <<'EOF'
PortCaps = [];
main() -> int {
    st = loop i {
        initial .acc = 0;
        while i < 3;
        if i == 1 {
            acc' = acc + 1;
        };
    };
    st.acc
}
EOF
      fi
      echo "neg_trailing_if_semi"
      ;;
    1)
      cat >"$out_file" <<'EOF'
PortCaps = [];
main() -> int {
    ;
    0
}
EOF
      echo "neg_stray_empty_semi"
      ;;
    2)
      cat >"$out_file" <<'EOF'
PortCaps = [];
main() -> int {
    st = loop i {
        initial .acc = 0;
        while i < 4;
        .acc' = .acc + i;
    };
    if st.acc == 6 { 0 } else { 1 }
}
EOF
      echo "neg_dot_acc_stress"
      ;;
    3)
      cat >"$out_file" <<'EOF'
PortCaps = [];
fail_fn(x: int) -> int {
    if x > 0 { x } else { #missing }
}
main() -> int = fail_fn(1);
EOF
      echo "neg_unhandled_failure_atom"
      ;;
    4)
      cat >"$out_file" <<'EOF'
PortCaps = [];
main() -> int {
    x = 1;;
    x
}
EOF
      echo "neg_double_semi"
      ;;
    5)
      cat >"$out_file" <<'EOF'
PortCaps = [];
main() -> int {
    x = ((((((1 + 2) * 3) - 4;
    x
}
EOF
      echo "neg_unbalanced_parens"
      ;;
    6)
      cat >"$out_file" <<'EOF'
PortCaps = [];
main() -> int = match 1 {
    0 -> 1,
    1 ->
EOF
      echo "neg_truncated_match"
      ;;
    7)
      cat >"$out_file" <<'EOF'
PortCaps = [];
struct Bad { x: int, : bool }
main() -> int = 0;
EOF
      echo "neg_malformed_struct"
      ;;
    8)
      cat >"$out_file" <<'EOF'
PortCaps = [];
main() -> int {
    s = "unterminated string literal with ${x
    0
}
EOF
      echo "neg_unclosed_string"
      ;;
    9)
      cat >"$out_file" <<'EOF'
PortCaps = [];
type BadDensePtr = Ptr(@dense [bool]);
main() -> int = 0;
EOF
      echo "neg_dense_ptr_borrow"
      ;;
    *)
      cat >"$out_file" <<EOF
PortCaps = [];
main() -> int {
    a = ((((((${seed_k} + 1) * 2) - 3) + (if true { 4 } else { 5 }))));
    b = a div 0;
    b
}
EOF
      echo "neg_deep_expr_div0"
      ;;
  esac
}

# Build & bootstrap the 16-generator unified pure-Zed corpus emitter (`self_fuzz_emitter.zed`).
build_self_fuzz_emitter() {
  local emit_dir="$WORK_DIR/sf_emit"
  local emit_log="$WORK_DIR/boot_sf_emitter.log"
  if [ ! -d "$ROOT/zed/tooling/self_fuzz" ]; then
    return 1
  fi
  ln -sfn "$ROOT/zed/tooling/self_fuzz" "$emit_dir/self_fuzz"
  ln -sfn "$LIBZED_DIR/src" "$emit_dir/src"
  cat >"$emit_dir/zed.manifest" <<'EOF'
version = "0.1.0";
compiler = "0.1.0";
grants = "sf_emitter: stdio;";
EOF

  cat >"$emit_dir/sf_emitter.zed" <<'EOF'
//! Bootstrapped 16-generator live corpus emitter driving all landed `zed/tooling/self_fuzz/gen_*.zed`
//! modules, `zed/tooling/self_fuzz/fuzz_ecs_4_pillars_gen.zed` (all 5 `@min_aws` ECS & FFI pillars),
//! and `libzed/src/fuzz_smt/zed_fuzz_gen.zed`.

import self_fuzz.fuzz_common as fc;
import self_fuzz.fuzz_ecs_4_pillars_gen as g_ecs;
import self_fuzz.gen_algebraic_pe_mix as g_pe;
import self_fuzz.gen_bigint_map_set_adt_dense as g_5p;
import self_fuzz.gen_array_2d_slice_bounds as g_a2d;
import self_fuzz.gen_async_effect_rows as g_eff;
import self_fuzz.gen_closure_capture_rc as g_cl;
import self_fuzz.gen_cryptosafe_s80 as g_s80;
import self_fuzz.gen_f64_ieee754_edge as g_f64;
import self_fuzz.gen_fpga_kintex7_widths as g_k7;
import self_fuzz.gen_int_bounds_s76 as g_s76;
import self_fuzz.gen_loop_dot_fields_v091 as g_dl;
import self_fuzz.gen_map_dense_s87 as g_s87;
import self_fuzz.gen_perceus_rc_sroa as g_rc;
import self_fuzz.gen_union_adt_s86_s90 as g_uadt;
import self_fuzz.gen_v091_grammar_edge as g_gram;
import self_fuzz.gen_wasm_c61_genie as g_wasm;
import src.fuzz_smt.zed_fuzz_gen as g_tort;

local type Str = Utf8String;

struct EmitArgs {
    seed: int,
    count: int,
    dot_acc: bool,
    has_mix: bool,
    ecs_mask: int,
    ecs_rej_mask: int,
}

local parse_int(s: Str) -> int {
    n = s.byte_len;
    if n == 0 || n > 12 { -1 } else {
        st = loop i {
            initial .acc = 0;
            initial .ok = true;
            while i < n && ok;
            b = s.byte_at(i) else #outOfBounds -> -1;
            if b >= 48 && b <= 57 {
                acc' = acc * 10 + (b - 48);
            } else {
                ok' = false;
            }
        };
        if st.ok then st.acc else -1
    }
}

local parse_args(args: [Str]) -> EmitArgs {
    st = loop i {
        initial .seed = 1337;
        initial .count = 1;
        initial .dot_acc = false;
        initial .has_mix = false;
        initial .ecs_mask = 0;
        initial .ecs_rej_mask = 0;
        while i < args.len;
        a = args[i] else #outOfBounds -> "";
        nxt = args[i + 1] else #outOfBounds -> "";
        if a == "--seed" && i + 1 < args.len {
            v = parse_int(nxt);
            seed' = if v >= 1 { v } else { seed };
        } else if a == "--count" && i + 1 < args.len {
            v = parse_int(nxt);
            count' = if v >= 1 { v } else { count };
        } else if a == "--dot-acc" && i + 1 < args.len {
            dot_acc' = nxt == "1";
        } else if a == "--has-mix" && i + 1 < args.len {
            has_mix' = nxt == "1";
        } else if a == "--ecs-mask" && i + 1 < args.len {
            v = parse_int(nxt);
            ecs_mask' = if v >= 0 { v } else { ecs_mask };
        } else if a == "--ecs-rej-mask" && i + 1 < args.len {
            v = parse_int(nxt);
            ecs_rej_mask' = if v >= 0 { v } else { ecs_rej_mask };
        }
    };
    EmitArgs(
        seed: st.seed,
        count: st.count,
        dot_acc: st.dot_acc,
        has_mix: st.has_mix,
        ecs_mask: st.ecs_mask,
        ecs_rej_mask: st.ecs_rej_mask,
    )
}

local has_sub(hay: Str, needle: Str) -> bool {
    (n, h) = (needle.byte_len, hay.byte_len);
    if n <= 0 { true } else if h < n { false } else {
        loop i {
            initial .hit = false;
            while i + n <= h && !hit;
            hit' = loop j {
                initial .ok = true;
                while j < n && ok;
                hb = hay.byte_at(i + j) else #outOfBounds -> -1;
                nb = needle.byte_at(j) else #outOfBounds -> -2;
                ok' = hb == nb;
            }.ok;
        }.hit
    }
}

local emit_entry_full(
    seed_k: int,
    gen_name: Str,
    mode: Str,
    exp_exit: int,
    exp_out: Str,
    diag_code: Str,
    src: Str,
) -> Str =
    "===SF_CASE seed="
        ++ g_rc.perceus_int_to_str(seed_k)
        ++ " gen="
        ++ gen_name
        ++ " mode="
        ++ mode
        ++ " exp="
        ++ g_rc.perceus_int_to_str(exp_exit)
        ++ (if exp_out.byte_len > 0 { " exp_out=" ++ exp_out } else { "" })
        ++ (if diag_code.byte_len > 0 { " diag=" ++ diag_code } else { "" })
        ++ "===\n"
        ++ src
        ++ "\n===SF_END===\n";

local emit_entry(seed_k: int, gen_name: Str, mode: Str, exp_exit: int, src: Str) -> Str =
    emit_entry_full(seed_k, gen_name, mode, exp_exit, "", "", src);

local emit_one(seed_k: int, dot_acc: bool, has_mix: bool, ecs_mask: int, ecs_rej_mask: int) -> Str {
    slot = seed_k mod 17;
    q = seed_k div 17;
    qseed = fc.fuzz_rng_seed(q + 1);
    if slot == 0 {
        cs = g_s76.s76_generate_corpus(qseed, 6, true);
        idx = q mod cs.len;
        c = cs[idx] else #outOfBounds -> cs[0];
        md = if c.expect_compile_ok { "valid" } else { "reject" };
        dc = if md == "reject" { "E_STATIC_REJECT" } else { "" };
        emit_entry_full(seed_k, "s76_bounds", md, c.expected_exit, "", dc, c.source)
    } else if slot == 1 {
        v = q mod g_s87.gen_map_dense_s87_variant_count();
        c = g_s87.gen_map_dense_s87_case(qseed, v);
        emit_entry(seed_k, "s87_map_set", "valid", 0, c.source)
    } else if slot == 2 {
        wseed = fc.fuzz_rng_seed((seed_k div 96) + 1);
        cfg = g_wasm.WasmGenConfig(
            seed: wseed,
            max_depth: 3,
            include_trap_cases: true,
            category_hint: q mod 6,
        );
        match g_wasm.generate_wasm_c61_case(cfg) {
            (gc is g_wasm.GeneratedWasmCase) ->
                emit_entry_full(seed_k, "wasm_c61", "valid", 0, gc.expected_output, "", gc.source),
            _ -> "",
        }
    } else if slot == 3 {
        v = q mod g_eff.fuzz_variant_count();
        c = g_eff.gen_async_effect_case(qseed, v);
        md = if g_eff.case_is_accept(c) { "valid" } else { "reject" };
        exp = if g_eff.case_is_accept(c) { c.expected_exit } else { 0 };
        dc = if md == "reject" { c.expected_err } else { "" };
        emit_entry_full(seed_k, "async_effect", md, exp, "", dc, c.source)
    } else if slot == 4 {
        cs = g_k7.k7w_generate_corpus(qseed, 6, true);
        idx = q mod cs.len;
        c = cs[idx] else #outOfBounds -> cs[0];
        md = if c.expect_compile_ok { "valid" } else { "reject" };
        dc = if md == "reject" { "E_STATIC_REJECT" } else { "" };
        emit_entry_full(seed_k, "kintex7_widths", md, c.expected_exit, "", dc, c.source)
    } else if slot == 5 {
        cs = g_a2d.a2d_generate_corpus(qseed, 6, true);
        idx = q mod cs.len;
        c = cs[idx] else #outOfBounds -> cs[0];
        md = if c.expect_compile_ok { "valid" } else { "reject" };
        dc = if md == "reject" { "E_STATIC_REJECT" } else { "" };
        emit_entry_full(seed_k, "array_2d_bounds", md, c.expected_exit, "", dc, c.source)
    } else if slot == 6 {
        match g_f64.f64_generate_corpus(qseed, 6, false) {
            (cs is [g_f64.F64GeneratedCase]) -> {
                idx = q mod cs.len;
                c = cs[idx] else #outOfBounds -> cs[0];
                emit_entry(seed_k, "f64_ieee754", "valid", c.expected_exit, c.source)
            },
            _ -> "",
        }
    } else if slot == 7 {
        match g_tort.generate_torture_program(g_tort.default_fuzz_config(qseed)) {
            (tp is g_tort.GeneratedTorture) -> emit_entry(seed_k, "libzed_torture", "valid", 0, tp.source),
            _ -> "",
        }
    } else if slot == 8 {
        match g_s80.generate_corpus(g_s80.gen_config_default(qseed, 14)) {
            (corp is g_s80.FuzzCorpus) -> {
                idx = q mod corp.cases.len;
                c = corp.cases[idx] else #outOfBounds -> corp.cases[0];
                md = match c.verdict { #mustPass -> "valid", #mustReject -> "reject" };
                dc = if md == "reject" { g_s80.diag_name(c.expected_diag) } else { "" };
                emit_entry_full(seed_k, "s80_cryptosafe", md, 0, "", dc, c.source)
            },
            _ -> "",
        }
    } else if slot == 9 {
        cs = g_ecs.ecs_generate_corpus(qseed, 6, true);
        idx = (q + 1) mod cs.len;
        c = cs[idx] else #outOfBounds -> cs[0];
        req = bitAnd(c.pillar_mask, 31);
        md = if c.expect_compile_ok {
            if bitAnd(ecs_mask, req) == req { "valid" } else { "stress" }
        } else {
            if bitAnd(ecs_rej_mask, req) == req { "reject" } else { "stress" }
        };
        exp = if md == "valid" { c.expected_exit } else { 0 };
        dc = if md == "reject" { "E_STATIC_REJECT" } else { "" };
        emit_entry_full(seed_k, "ecs_" ++ g_ecs.ecs_pillar_name(c.pillar), md, exp, "", dc, c.source)
    } else if slot == 10 {
        match g_rc.generate_perceus_program(g_rc.perceus_config_default(qseed)) {
            (gp is g_rc.GeneratedProgram) -> emit_entry(seed_k, "perceus_rc", "valid", 0, gp.source),
            _ -> "",
        }
    } else if slot == 11 {
        match g_cl.generate_closure_rc_program(g_cl.closure_rc_config_default(qseed)) {
            (cp is g_cl.ClosureRcProgram) -> emit_entry(seed_k, "closure_rc", "valid", 0, cp.source),
            _ -> "",
        }
    } else if slot == 12 {
        cat_sel = if has_mix { q mod 5 } else { 1 + (q mod 3) };
        cfg = g_pe.GenConfig(seed: qseed, category: cat_sel, depth: 2, include_negative: false, emit_main: true);
        match g_pe.generate_program(cfg) {
            (gp is g_pe.GenProgram) -> {
                md = if gp.expect_check_ok { "valid" } else { "reject" };
                dc = if md == "reject" { "E_STATIC_REJECT" } else { "" };
                emit_entry_full(seed_k, "alg_pe_mix", md, 0, "", dc, gp.source)
            },
            _ -> "",
        }
    } else if slot == 13 {
        c = g_gram.gen_case(g_gram.edge_config_default(qseed));
        uses_dot = has_sub(c.source, ".acc'") || has_sub(c.source, ".s'") || has_sub(c.source, ".d'");
        md = if !dot_acc && uses_dot { "stress" } else if c.expected == #valid { "valid" } else { "reject" };
        dc = if md == "reject" { c.diag_code } else { "" };
        emit_entry_full(seed_k, "v091_grammar", md, 0, "", dc, c.source)
    } else if slot == 14 {
        c = g_dl.gen_dot_loop_case(g_dl.config_default(qseed));
        md = if !dot_acc { "stress" } else if c.verdict == #valid { "valid" } else { "reject" };
        dc = if md == "reject" { c.diag_code } else { "" };
        emit_entry_full(seed_k, "v091_dot_loop", md, 0, "", dc, c.source)
    } else if slot == 15 {
        v = q mod g_uadt.fuzz_variant_count();
        c = g_uadt.gen_union_adt_case(qseed, v);
        md = if g_uadt.case_oracle_is_accept(c) { "valid" } else { "reject" };
        exp = if g_uadt.case_oracle_is_accept(c) { c.expected_exit } else { 0 };
        dc = if md == "reject" { c.expected_err } else { "" };
        emit_entry_full(seed_k, "s86_s90_uadt", md, exp, "", dc, c.source)
    } else {
        p_idx = q mod g_5p.gen_5p_variant_count();
        want_rej = (q mod 10) >= 5;
        c = g_5p.gen_5p_case(qseed, p_idx, want_rej);
        md = if c.oracle == #expectAccept {
            if c.pillar == #pillarDense { "stress" } else { "valid" }
        } else { "reject" };
        exp = if md == "valid" { c.expected_exit } else { 0 };
        dc = if md == "reject" { c.expected_diag } else { "" };
        emit_entry_full(seed_k, "five_pillar_" ++ g_5p.gen_5p_pillar_name(c.pillar), md, exp, "", dc, c.source)
    }
}

main(m: MainArgs) -> int {
    a = parse_args(m.args);
    out = loop i {
        initial .chunks: [Str] = [];
        while i < a.count;
        chunks' = chunks.push(emit_one(a.seed + i, a.dot_acc, a.has_mix, a.ecs_mask, a.ecs_rej_mask));
    }.chunks.concat("");
    m.stdout <- out;
    0
}
EOF

  if (
    cd "$emit_dir" && \
    run_strict_harness_timed "$ZEDC" check sf_emitter.zed && \
    emit_obj_strict_harness sf_emitter.zed "$WORK_DIR/obj/sf_emitter.o"
  ) >"$emit_log" 2>&1 \
    && link_native "$WORK_DIR/obj/sf_emitter.o" "$WORK_DIR/bin/sf_emitter" >>"$emit_log" 2>&1; then
    return 0
  fi
  return 1
}

# Run a single deterministic pure-Zed harness (check + emit-obj + link + native + strict RC).
run_one_harness() {
  local idx="$1"
  local hdir="${HARNESS_DIRS[$idx]}"
  local hrel="${HARNESS_FILES[$idx]}"
  local hlabel="${HARNESS_LABELS[$idx]}"
  local hwork="$WORK_DIR/harnesses/h_${idx}_${hlabel}"
  mkdir -p "$hwork"

  local chk_log="$hwork/check.log"
  local emit_log="$hwork/emit.log"
  local link_log="$hwork/link.log"
  local run_out="$hwork/run.out"
  local run_err="$hwork/run.err"
  local both_log="$hwork/both.log"
  local obj="$hwork/harness.o"
  local bin="$hwork/harness.bin"
  local rc=0

  # 1. Strict typecheck
  rc=0
  (cd "$hdir" && run_strict_harness_timed "$ZEDC" check "$hrel") >"$chk_log" 2>&1 || rc=$?
  if [ "$rc" -ne 0 ] || is_fatal_rc_or_log "$rc" "$chk_log"; then
    local rdir="$OUT_DIR/reproducers/repro_harness_${hlabel}_check_fail"
    mkdir -p "$rdir"
    cp "$hdir/$hrel" "$rdir/original.zed"
    cp "$hdir/$hrel" "$rdir/minimized.zed"
    cp "$chk_log" "$rdir/stderr.log"
    : >"$rdir/stdout.log"
    printf 'shard=harness\nseed=0\ntag=%s\nkind=harness_check_fail\nexit_code=%s\nfile=%s\nzedc=%s\n' \
      "$hlabel" "$rc" "$hrel" "$ZEDC" >"$rdir/meta.txt"
    printf 'STATUS=FAIL\nLABEL=%s\nFILE=%s\nKIND=harness_check_fail\nRC=%s\n' \
      "$hlabel" "$hrel" "$rc" >"$hwork/result.env"
    return 1
  fi

  # 2. Strict emit-obj
  rc=0
  (cd "$hdir" && emit_obj_strict_harness "$hrel" "$obj") >"$emit_log" 2>&1 || rc=$?
  if [ "$rc" -ne 0 ] || [ ! -s "$obj" ] || is_fatal_rc_or_log "$rc" "$emit_log"; then
    local rdir="$OUT_DIR/reproducers/repro_harness_${hlabel}_emit_fail"
    mkdir -p "$rdir"
    cp "$hdir/$hrel" "$rdir/original.zed"
    cp "$hdir/$hrel" "$rdir/minimized.zed"
    cp "$emit_log" "$rdir/stderr.log"
    : >"$rdir/stdout.log"
    printf 'shard=harness\nseed=0\ntag=%s\nkind=harness_emit_fail\nexit_code=%s\nfile=%s\nzedc=%s\n' \
      "$hlabel" "$rc" "$hrel" "$ZEDC" >"$rdir/meta.txt"
    printf 'STATUS=FAIL\nLABEL=%s\nFILE=%s\nKIND=harness_emit_fail\nRC=%s\n' \
      "$hlabel" "$hrel" "$rc" >"$hwork/result.env"
    return 1
  fi

  # 3. Native C link
  rc=0
  link_native "$obj" "$bin" >"$link_log" 2>&1 || rc=$?
  if [ "$rc" -ne 0 ] || [ ! -x "$bin" ]; then
    local rdir="$OUT_DIR/reproducers/repro_harness_${hlabel}_link_fail"
    mkdir -p "$rdir"
    cp "$hdir/$hrel" "$rdir/original.zed"
    cp "$hdir/$hrel" "$rdir/minimized.zed"
    cp "$link_log" "$rdir/stderr.log"
    : >"$rdir/stdout.log"
    printf 'shard=harness\nseed=0\ntag=%s\nkind=harness_link_fail\nexit_code=%s\nfile=%s\nzedc=%s\n' \
      "$hlabel" "$rc" "$hrel" "$ZEDC" >"$rdir/meta.txt"
    printf 'STATUS=FAIL\nLABEL=%s\nFILE=%s\nKIND=harness_link_fail\nRC=%s\n' \
      "$hlabel" "$hrel" "$rc" >"$hwork/result.env"
    return 1
  fi

  # 4. Strict native execution (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`)
  rc=0
  run_strict_harness_timed "$bin" >"$run_out" 2>"$run_err" || rc=$?
  cat "$run_out" "$run_err" >"$both_log"
  if [ "$rc" -ne 0 ] || is_fatal_rc_or_log "$rc" "$both_log"; then
    local rdir="$OUT_DIR/reproducers/repro_harness_${hlabel}_run_fail"
    mkdir -p "$rdir"
    cp "$hdir/$hrel" "$rdir/original.zed"
    cp "$hdir/$hrel" "$rdir/minimized.zed"
    cp "$run_out" "$rdir/stdout.log"
    cp "$run_err" "$rdir/stderr.log"
    printf 'shard=harness\nseed=0\ntag=%s\nkind=harness_run_fail\nexit_code=%s\nfile=%s\nzedc=%s\n' \
      "$hlabel" "$rc" "$hrel" "$ZEDC" >"$rdir/meta.txt"
    printf 'STATUS=FAIL\nLABEL=%s\nFILE=%s\nKIND=harness_run_fail\nRC=%s\n' \
      "$hlabel" "$hrel" "$rc" >"$hwork/result.env"
    return 1
  fi

  printf 'STATUS=PASS\nLABEL=%s\nFILE=%s\nKIND=ok\nRC=0\n' "$hlabel" "$hrel" >"$hwork/result.env"
  return 0
}

# Run the complete compiler + fmt + native + differential pipeline on a valid Zed program.
verify_valid_program() {
  local shard="$1"
  local seed_k="$2"
  local tag="$3"
  local src="$4"
  local scratch="$5"
  local exp_exit="${6:-0}"
  local bucket_key="${7:-$tag}"
  local exp_out="${8:-}"

  local out_log="$scratch/${tag}.out"
  local err_log="$scratch/${tag}.err"
  local both_log="$scratch/${tag}.both"
  local fmt1="$scratch/${tag}.fmt1.zed"
  local fmt2="$scratch/${tag}.fmt2.zed"
  local obj1="$scratch/${tag}.1.o"
  local obj2="$scratch/${tag}.2.o"
  local bin1="$scratch/${tag}.1.bin"
  local bin2="$scratch/${tag}.2.bin"
  local run1_out="$scratch/${tag}.run1.out"
  local run2_out="$scratch/${tag}.run2.out"
  local rc=0

  local should_ddmin=1
  mark_ddmin_bucket() {
    local bk="${bucket_key}__$1"
    local f="$scratch/ddmin_seen_${bk}.flag"
    if [ -f "$f" ]; then
      should_ddmin=0
    else
      : >"$f"
      should_ddmin=1
    fi
  }

  # 1. `$ZEDC check` under strict leak/UAF verification.
  SH_CHECKED=$((SH_CHECKED + 1))
  rc=0
  run_strict_timed "$ZEDC" check "$src" >"$out_log" 2>"$err_log" || rc=$?
  cat "$out_log" "$err_log" >"$both_log"
  if [ "$rc" -ne 0 ] || is_fatal_rc_or_log "$rc" "$both_log"; then
    local fkind="check_fail"
    if is_fatal_rc_or_log "$rc" "$both_log"; then
      fkind="check_crash"
    fi
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    mark_ddmin_bucket "$fkind"
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "$fkind" "$src" "$rc" \
      "zedc check $src" "$out_log" "$err_log" "$scratch" "$exp_exit" "$should_ddmin"
    return 1
  fi

  # 2. `$ZEDC fmt` + idempotency (`fmt(fmt(P)) == fmt(P)`) + re-`check`.
  SH_FMT_CHECKED=$((SH_FMT_CHECKED + 1))
  rc=0
  run_strict_timed "$ZEDC" fmt "$src" >"$fmt1" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ] || is_fatal_rc_or_log "$rc" "$err_log"; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    mark_ddmin_bucket "fmt_fail"
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "fmt_fail" "$src" "$rc" \
      "zedc fmt $src" "$fmt1" "$err_log" "$scratch" "$exp_exit" "$should_ddmin"
    return 1
  fi

  rc=0
  run_strict_timed "$ZEDC" fmt "$fmt1" >"$fmt2" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ] || is_fatal_rc_or_log "$rc" "$err_log"; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    mark_ddmin_bucket "fmt_fail"
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "fmt_fail" "$src" "$rc" \
      "zedc fmt (pass 2) $fmt1" "$fmt2" "$err_log" "$scratch" "$exp_exit" "$should_ddmin"
    return 1
  fi

  if ! cmp -s "$fmt1" "$fmt2"; then
    diff -u "$fmt1" "$fmt2" >"$err_log" 2>&1 || true
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    mark_ddmin_bucket "fmt_idempotency"
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "fmt_idempotency" "$src" 1 \
      "cmp fmt1 fmt2 ($tag)" "$fmt1" "$err_log" "$scratch" "$exp_exit" "$should_ddmin"
    return 1
  fi
  SH_FMT_IDEMP_OK=$((SH_FMT_IDEMP_OK + 1))

  rc=0
  run_strict_timed "$ZEDC" check "$fmt1" >"$out_log" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ]; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    mark_ddmin_bucket "fmt_recheck"
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "fmt_recheck" "$src" "$rc" \
      "zedc check fmt1 ($tag)" "$out_log" "$err_log" "$scratch" "$exp_exit" "$should_ddmin"
    return 1
  fi

  # 3. Native lowering (`$ZEDC emit-obj`) + C link + strict runtime execution.
  rc=0
  emit_obj_strict "$src" "$obj1" >"$out_log" 2>"$err_log" || rc=$?
  cat "$out_log" "$err_log" >"$both_log"
  if [ "$rc" -ne 0 ] || [ ! -s "$obj1" ] || is_fatal_rc_or_log "$rc" "$both_log"; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    mark_ddmin_bucket "emit_obj_fail"
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "emit_obj_fail" "$src" "$rc" \
      "zedc emit-obj $src" "$out_log" "$err_log" "$scratch" "$exp_exit" "$should_ddmin"
    return 1
  fi
  SH_NATIVE_EMITTED=$((SH_NATIVE_EMITTED + 1))

  rc=0
  link_native "$obj1" "$bin1" >"$out_log" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ] || [ ! -x "$bin1" ]; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    mark_ddmin_bucket "link_fail"
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "link_fail" "$src" "$rc" \
      "link_native $obj1" "$out_log" "$err_log" "$scratch" "$exp_exit" "$should_ddmin"
    return 1
  fi

  local run1_rc=0
  run_strict_timed "$bin1" >"$run1_out" 2>"$err_log" || run1_rc=$?
  cat "$run1_out" "$err_log" >"$both_log"
  if [ "$run1_rc" -ne "$exp_exit" ] || is_fatal_rc_or_log "$run1_rc" "$both_log"; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    mark_ddmin_bucket "native_runtime_or_leak"
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "native_runtime_or_leak" "$src" "$run1_rc" \
      "ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 $bin1 (exp=$exp_exit)" "$run1_out" "$err_log" \
      "$scratch" "$exp_exit" "$should_ddmin"
    return 1
  fi
  if [ -n "$exp_out" ]; then
    local got_out
    got_out=$(tr -d '\r\n' <"$run1_out")
    if [ "$got_out" != "$exp_out" ]; then
      SH_FAILURES=$((SH_FAILURES + 1))
      SH_REPROS=$((SH_REPROS + 1))
      mark_ddmin_bucket "stdout_mismatch"
      minimize_and_save_repro "$shard" "$seed_k" "$tag" "stdout_mismatch" "$src" 1 \
        "stdout mismatch (exp=$exp_out got=$got_out)" "$run1_out" "$err_log" \
        "$scratch" "$exp_exit" "$should_ddmin"
      return 1
    fi
  fi
  SH_NATIVE_EXEC_OK=$((SH_NATIVE_EXEC_OK + 1))

  # 4. Differential parity: compile + link + strict-run formatted program `fmt1` and compare.
  rc=0
  emit_obj_strict "$fmt1" "$obj2" >"$out_log" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ] || [ ! -s "$obj2" ]; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    mark_ddmin_bucket "diff_fmt_divergence"
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "diff_fmt_divergence" "$src" "$rc" \
      "zedc emit-obj fmt1 ($tag)" "$out_log" "$err_log" "$scratch" "$exp_exit" "$should_ddmin"
    return 1
  fi
  rc=0
  link_native "$obj2" "$bin2" >"$out_log" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ] || [ ! -x "$bin2" ]; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    mark_ddmin_bucket "diff_fmt_divergence"
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "diff_fmt_divergence" "$src" "$rc" \
      "link_native fmt1 ($tag)" "$out_log" "$err_log" "$scratch" "$exp_exit" "$should_ddmin"
    return 1
  fi
  local run2_rc=0
  run_strict_timed "$bin2" >"$run2_out" 2>"$err_log" || run2_rc=$?
  if [ "$run2_rc" -ne "$run1_rc" ] || ! cmp -s "$run1_out" "$run2_out"; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    mark_ddmin_bucket "diff_fmt_divergence"
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "diff_fmt_divergence" "$src" "$run2_rc" \
      "diff run(orig) vs run(fmt1) ($tag)" "$run2_out" "$err_log" "$scratch" "$exp_exit" "$should_ddmin"
    return 1
  fi
  SH_DIFF_PARITY_OK=$((SH_DIFF_PARITY_OK + 1))
  return 0
}

run_shard() {
  local shard="$1"
  local s_start="$2"
  local s_count="$3"
  local sdir="$WORK_DIR/shards/shard_${shard}"
  local scratch="$sdir/scratch"
  mkdir -p "$sdir/cli_progs" "$sdir/sf_progs" "$scratch"
  # Symlink `self_fuzz` into shard dir & scratch so `gen_f64_ieee754_edge` emitted cases can resolve
  # `import self_fuzz.gen_f64_ieee754_edge_helpers`.
  if [ -d "$ROOT/zed/tooling/self_fuzz" ]; then
    ln -sfn "$ROOT/zed/tooling/self_fuzz" "$sdir/self_fuzz"
    ln -sfn "$ROOT/zed/tooling/self_fuzz" "$sdir/sf_progs/self_fuzz"
    ln -sfn "$ROOT/zed/tooling/self_fuzz" "$scratch/self_fuzz"
  fi

  local SH_GENERATED=0
  local SH_CHECKED=0
  local SH_FMT_CHECKED=0
  local SH_FMT_IDEMP_OK=0
  local SH_NATIVE_EMITTED=0
  local SH_NATIVE_EXEC_OK=0
  local SH_DIFF_PARITY_OK=0
  local SH_WASM_EMITTED_OK=0
  local SH_NEG_CHECKED=0
  local SH_CLI_ORACLE_OK=0
  local SH_SF_GENERATED=0
  local SH_SF_PASSED=0
  local SH_SF_BUGS=0
  local SH_FAILURES=0
  local SH_REPROS=0

  # Step 2a: Run bootstrapped `zed_fuzz_cli` in chunks <= 1000 under strict leak/UAF checking.
  local rem="$s_count"
  local cur_seed="$s_start"
  local chunk_idx=0
  while [ "$rem" -gt 0 ]; do
    local chunk="$rem"
    if [ "$chunk" -gt 1000 ]; then
      chunk=1000
    fi
    local cli_out="$sdir/cli_chunk_${chunk_idx}.out"
    local cli_err="$sdir/cli_chunk_${chunk_idx}.err"
    local cli_rc=0
    run_strict_timed "$WORK_DIR/bin/zed_fuzz_cli" --seed "$cur_seed" --count "$chunk" --shrink \
      >"$cli_out" 2>"$cli_err" || cli_rc=$?
    if [ "$cli_rc" -ne 0 ] || ! grep -q 'oracle_fail=0' "$cli_out"; then
      SH_FAILURES=$((SH_FAILURES + 1))
      SH_REPROS=$((SH_REPROS + 1))
      local rdir="$OUT_DIR/reproducers/repro_shard${shard}_seed${cur_seed}_zed_fuzz_cli_fail"
      mkdir -p "$rdir"
      cp "$cli_out" "$rdir/stdout.log" 2>/dev/null || : >"$rdir/stdout.log"
      cp "$cli_err" "$rdir/stderr.log" 2>/dev/null || : >"$rdir/stderr.log"
      printf 'shard=%s\nseed=%s\ntag=zed_fuzz_cli\ncount=%s\nexit_code=%s\nkind=zed_fuzz_cli_fail\n' \
        "$shard" "$cur_seed" "$chunk" "$cli_rc" >"$rdir/meta.txt"
    else
      SH_CLI_ORACLE_OK=$((SH_CLI_ORACLE_OK + chunk))
      awk -v outdir="$sdir/cli_progs" '
        /^\/\/ === zed-fuzz seed=/ {
          if (out != "") close(out);
          if (match($0, /seed=[0-9]+/)) {
            s = substr($0, RSTART + 5, RLENGTH - 5);
            out = outdir "/raw_" s ".zed";
            print $0 > out;
          }
          next;
        }
        /^zed-fuzz summary:/ {
          if (out != "") { close(out); out = ""; }
          next;
        }
        out != "" { print >> out; }
      ' "$cli_out"
    fi
    cur_seed=$((cur_seed + chunk))
    rem=$((rem - chunk))
    chunk_idx=$((chunk_idx + 1))
  done

  # Step 2b: Run bootstrapped 16-generator `sf_emitter` for this shard's seed range.
  if [ "$BOOTSTRAP_SF_EMITTER_OK" -eq 1 ] && [ "$SKIP_LIVE_GENS" -eq 0 ]; then
    local sf_out="$sdir/sf_batch.out"
    local sf_err="$sdir/sf_batch.err"
    local sf_rc=0
    run_strict_harness_timed "$WORK_DIR/bin/sf_emitter" \
      --seed "$s_start" --count "$s_count" \
      --dot-acc "$DIALECT_DOT_ACC" --has-mix "$DIALECT_HAS_MIX" \
      --ecs-mask "$DIALECT_ECS_PILLARS_MASK" --ecs-rej-mask "$DIALECT_ECS_REJECT_MASK" \
      >"$sf_out" 2>"$sf_err" || sf_rc=$?
    if [ "$sf_rc" -ne 0 ]; then
      SH_FAILURES=$((SH_FAILURES + 1))
      SH_REPROS=$((SH_REPROS + 1))
      local rdir="$OUT_DIR/reproducers/repro_shard${shard}_seed${s_start}_sf_emitter_fail"
      mkdir -p "$rdir"
      cp "$sf_out" "$rdir/stdout.log" 2>/dev/null || : >"$rdir/stdout.log"
      cp "$sf_err" "$rdir/stderr.log" 2>/dev/null || : >"$rdir/stderr.log"
      printf 'shard=%s\nseed=%s\ntag=sf_emitter\nexit_code=%s\nkind=sf_emitter_fail\n' \
        "$shard" "$s_start" "$sf_rc" >"$rdir/meta.txt"
    else
      awk -v outdir="$sdir/sf_progs" '
        /^===SF_CASE / {
          if (out != "") close(out);
          s=""; g=""; m=""; e="0"; eo=""; dg="";
          for (i = 2; i <= NF; i++) {
            tok = $i;
            sub(/===$/, "", tok);
            if (tok ~ /^seed=/) s = substr(tok, 6);
            else if (tok ~ /^gen=/) g = substr(tok, 5);
            else if (tok ~ /^mode=/) m = substr(tok, 6);
            else if (tok ~ /^exp=/) e = substr(tok, 5);
            else if (tok ~ /^exp_out=/) eo = substr(tok, 9);
            else if (tok ~ /^diag=/) dg = substr(tok, 6);
          }
          if (s != "") {
            out = outdir "/sf_" s ".zed";
            meta = outdir "/sf_" s ".meta";
            printf "SF_GEN=%s\nSF_MODE=%s\nSF_EXP=%s\nSF_EXP_OUT=%s\nSF_DIAG=%s\n", g, m, e, eo, dg > meta;
            close(meta);
          }
          next;
        }
        /^===SF_END===/ {
          if (out != "") { close(out); out = ""; }
          next;
        }
        out != "" { print > out; }
      ' "$sf_out"
    fi
  fi

  # Step 2c: Per-seed differential + grammar-mutator + 15-generator live corpus + Wasm + negative checks.
  local idx seed_k
  for ((idx = 0; idx < s_count; idx++)); do
    seed_k=$((s_start + idx))

    # (A) Bootstrapped `zed_fuzz_cli` generated program (healed for native execution).
    local raw_cli="$sdir/cli_progs/raw_${seed_k}.zed"
    if [ -s "$raw_cli" ]; then
      local cli_zed="$sdir/cli_${seed_k}.zed"
      heal_fuzz_cli_program "$raw_cli" "$cli_zed"
      SH_GENERATED=$((SH_GENERATED + 1))
      verify_valid_program "$shard" "$seed_k" "cli" "$cli_zed" "$scratch" 0 "cli" || true
    fi

    # (B) Deterministic grammar-mutator program.
    local mut_zed="$sdir/mut_${seed_k}.zed"
    generate_grammar_mutant "$seed_k" "$mut_zed"
    SH_GENERATED=$((SH_GENERATED + 1))
    verify_valid_program "$shard" "$seed_k" "mut" "$mut_zed" "$scratch" 0 "mut" || true

    # (C) Bootstrapped 16-generator `self_fuzz` (incl. `fuzz_ecs_4_pillars_gen.zed`) + `libzed_torture` live program.
    local sf_zed="$sdir/sf_progs/sf_${seed_k}.zed"
    local sf_meta="$sdir/sf_progs/sf_${seed_k}.meta"
    if [ -s "$sf_zed" ] && [ -f "$sf_meta" ]; then
      local SF_GEN="" SF_MODE="" SF_EXP="0" SF_EXP_OUT="" SF_DIAG=""
      local _sf_k="" _sf_v=""
      while IFS='=' read -r _sf_k _sf_v; do
        case "$_sf_k" in
          SF_GEN) SF_GEN="$_sf_v" ;;
          SF_MODE) SF_MODE="$_sf_v" ;;
          SF_EXP) SF_EXP="$_sf_v" ;;
          SF_EXP_OUT) SF_EXP_OUT="$_sf_v" ;;
          SF_DIAG) SF_DIAG="$_sf_v" ;;
        esac
      done <"$sf_meta"
      SH_GENERATED=$((SH_GENERATED + 1))
      SH_SF_GENERATED=$((SH_SF_GENERATED + 1))
      if [ "$SF_MODE" = "valid" ]; then
        if verify_valid_program "$shard" "$seed_k" "sf_${SF_GEN}" "$sf_zed" "$scratch" \
          "$SF_EXP" "sf_${SF_GEN}" "$SF_EXP_OUT"; then
          SH_SF_PASSED=$((SH_SF_PASSED + 1))
        else
          SH_SF_BUGS=$((SH_SF_BUGS + 1))
        fi
      elif [ "$SF_MODE" = "reject" ]; then
        SH_NEG_CHECKED=$((SH_NEG_CHECKED + 1))
        local sf_out_l="$scratch/sf_${SF_GEN}.out"
        local sf_err_l="$scratch/sf_${SF_GEN}.err"
        local sf_both="$scratch/sf_${SF_GEN}.both"
        local rc_r=0
        run_strict_timed "$ZEDC" check "$sf_zed" >"$sf_out_l" 2>"$sf_err_l" || rc_r=$?
        cat "$sf_out_l" "$sf_err_l" >"$sf_both"
        if is_fatal_rc_or_log "$rc_r" "$sf_both"; then
          SH_FAILURES=$((SH_FAILURES + 1))
          SH_REPROS=$((SH_REPROS + 1))
          SH_SF_BUGS=$((SH_SF_BUGS + 1))
          minimize_and_save_repro "$shard" "$seed_k" "sf_${SF_GEN}" "neg_compiler_crash" "$sf_zed" \
            "$rc_r" "zedc check $sf_zed (sf_${SF_GEN} reject)" "$sf_out_l" "$sf_err_l" "$scratch" 0 1
        elif [ "$rc_r" -eq 0 ]; then
          SH_FAILURES=$((SH_FAILURES + 1))
          SH_REPROS=$((SH_REPROS + 1))
          SH_SF_BUGS=$((SH_SF_BUGS + 1))
          minimize_and_save_repro "$shard" "$seed_k" "sf_${SF_GEN}" "reject_accepted" "$sf_zed" \
            "$rc_r" "expected static reject on sf_${SF_GEN}" "$sf_out_l" "$sf_err_l" "$scratch" 1 0
        elif [ -z "$SF_DIAG" ]; then
          SH_FAILURES=$((SH_FAILURES + 1))
          SH_REPROS=$((SH_REPROS + 1))
          SH_SF_BUGS=$((SH_SF_BUGS + 1))
          minimize_and_save_repro "$shard" "$seed_k" "sf_${SF_GEN}" "reject_missing_diag" "$sf_zed" \
            "$rc_r" "missing expected diag metadata on reject case sf_${SF_GEN}" "$sf_out_l" "$sf_err_l" "$scratch" 1 0
        elif ! diag_matches_output "$SF_DIAG" "$sf_both"; then
          SH_FAILURES=$((SH_FAILURES + 1))
          SH_REPROS=$((SH_REPROS + 1))
          SH_SF_BUGS=$((SH_SF_BUGS + 1))
          minimize_and_save_repro "$shard" "$seed_k" "sf_${SF_GEN}" "reject_wrong_diag" "$sf_zed" \
            "$rc_r" "expected diagnostic $SF_DIAG on sf_${SF_GEN}" "$sf_out_l" "$sf_err_l" "$scratch" 1 0
        else
          # Also check `fmt` does not crash or leak on rejected case.
          rc_r=0
          run_strict_timed "$ZEDC" fmt "$sf_zed" >"$sf_out_l" 2>"$sf_err_l" || rc_r=$?
          cat "$sf_out_l" "$sf_err_l" >"$sf_both"
          if is_fatal_rc_or_log "$rc_r" "$sf_both"; then
            SH_FAILURES=$((SH_FAILURES + 1))
            SH_REPROS=$((SH_REPROS + 1))
            SH_SF_BUGS=$((SH_SF_BUGS + 1))
            minimize_and_save_repro "$shard" "$seed_k" "sf_${SF_GEN}" "fmt_crash" "$sf_zed" \
              "$rc_r" "zedc fmt $sf_zed (sf_${SF_GEN})" "$sf_out_l" "$sf_err_l" "$scratch" 0 1
          else
            SH_SF_PASSED=$((SH_SF_PASSED + 1))
          fi
        fi
      else
        # `stress` mode (e.g., future `.acc'` syntax on v20 parser): must never crash, hang, or leak.
        SH_NEG_CHECKED=$((SH_NEG_CHECKED + 1))
        local sf_out_l="$scratch/sf_${SF_GEN}.out"
        local sf_err_l="$scratch/sf_${SF_GEN}.err"
        local sf_both="$scratch/sf_${SF_GEN}.both"
        local rc_s=0
        run_strict_timed "$ZEDC" check "$sf_zed" >"$sf_out_l" 2>"$sf_err_l" || rc_s=$?
        cat "$sf_out_l" "$sf_err_l" >"$sf_both"
        if is_fatal_rc_or_log "$rc_s" "$sf_both"; then
          SH_FAILURES=$((SH_FAILURES + 1))
          SH_REPROS=$((SH_REPROS + 1))
          SH_SF_BUGS=$((SH_SF_BUGS + 1))
          minimize_and_save_repro "$shard" "$seed_k" "sf_${SF_GEN}" "neg_compiler_crash" "$sf_zed" \
            "$rc_s" "zedc check $sf_zed (stress)" "$sf_out_l" "$sf_err_l" "$scratch" 0 1
        else
          rc_s=0
          run_strict_timed "$ZEDC" fmt "$sf_zed" >"$sf_out_l" 2>"$sf_err_l" || rc_s=$?
          cat "$sf_out_l" "$sf_err_l" >"$sf_both"
          if is_fatal_rc_or_log "$rc_s" "$sf_both"; then
            SH_FAILURES=$((SH_FAILURES + 1))
            SH_REPROS=$((SH_REPROS + 1))
            SH_SF_BUGS=$((SH_SF_BUGS + 1))
            minimize_and_save_repro "$shard" "$seed_k" "sf_${SF_GEN}" "fmt_crash" "$sf_zed" \
              "$rc_s" "zedc fmt $sf_zed (stress)" "$sf_out_l" "$sf_err_l" "$scratch" 0 1
          else
            SH_SF_PASSED=$((SH_SF_PASSED + 1))
          fi
        fi
      fi
    elif [ "$BOOTSTRAP_SF_EMITTER_OK" -eq 1 ]; then
      SH_FAILURES=$((SH_FAILURES + 1))
      SH_REPROS=$((SH_REPROS + 1))
      SH_SF_BUGS=$((SH_SF_BUGS + 1))
      local miss_rdir="$OUT_DIR/reproducers/repro_shard${shard}_seed${seed_k}_sf_emitter_missing_program"
      mkdir -p "$miss_rdir"
      printf 'shard=%s\nseed=%s\ntag=sf_emitter\nexit_code=1\nkind=sf_missing_program\n' \
        "$shard" "$seed_k" >"$miss_rdir/meta.txt"
    fi

    # (D) Wasm lowering check (`$ZEDC emit-obj --target=$WASM_TARGET` when supported, else native check).
    if [ "$WASM_TARGET" != "none" ]; then
      local wasm_zed="$sdir/wasm_${seed_k}.zed"
      generate_wasm_mutant "$seed_k" "$wasm_zed"
      SH_GENERATED=$((SH_GENERATED + 1))
      if [ "$WASM_EMIT_SUPPORTED" -eq 1 ]; then
        local wasm_out="$scratch/wasm_${seed_k}.wasm"
        local w_log="$scratch/wasm_${seed_k}.out"
        local w_err="$scratch/wasm_${seed_k}.err"
        local w_both="$scratch/wasm_${seed_k}.both"
        SH_CHECKED=$((SH_CHECKED + 1))
        local wrc=0
        run_strict_timed "$ZEDC" check "$wasm_zed" >"$w_log" 2>"$w_err" || wrc=$?
        cat "$w_log" "$w_err" >"$w_both"
        if [ "$wrc" -ne 0 ] || is_fatal_rc_or_log "$wrc" "$w_both"; then
          SH_FAILURES=$((SH_FAILURES + 1))
          SH_REPROS=$((SH_REPROS + 1))
          minimize_and_save_repro "$shard" "$seed_k" "wasm" "check_fail" "$wasm_zed" "$wrc" \
            "zedc check $wasm_zed" "$w_log" "$w_err" "$scratch" 0 1
        else
          wrc=0
          run_strict_timed "$ZEDC" emit-obj --target="$WASM_TARGET" "$wasm_zed" "$wasm_out" \
            >"$w_log" 2>"$w_err" || wrc=$?
          cat "$w_log" "$w_err" >"$w_both"
          if [ "$wrc" -ne 0 ] || ! check_wasm_magic "$wasm_out" || is_fatal_rc_or_log "$wrc" "$w_both"; then
            SH_FAILURES=$((SH_FAILURES + 1))
            SH_REPROS=$((SH_REPROS + 1))
            minimize_and_save_repro "$shard" "$seed_k" "wasm" "wasm_emit_fail" "$wasm_zed" "$wrc" \
              "zedc emit-obj --target=$WASM_TARGET $wasm_zed" "$w_log" "$w_err" "$scratch" 0 1
          else
            SH_WASM_EMITTED_OK=$((SH_WASM_EMITTED_OK + 1))
          fi
        fi
      else
        verify_valid_program "$shard" "$seed_k" "wasm_native" "$wasm_zed" "$scratch" 0 "wasm_native" || true
      fi
    fi

    # (E) Negative / syntax-mutation crash/leak stress check.
    local neg_zed="$sdir/neg_${seed_k}.zed"
    local neg_kind
    neg_kind="$(generate_negative_mutant "$seed_k" "$neg_zed")"
    local n_log="$scratch/neg_${seed_k}.out"
    local n_err="$scratch/neg_${seed_k}.err"
    local n_both="$scratch/neg_${seed_k}.both"
    SH_NEG_CHECKED=$((SH_NEG_CHECKED + 1))
    local nrc=0
    run_strict_timed "$ZEDC" check "$neg_zed" >"$n_log" 2>"$n_err" || nrc=$?
    cat "$n_log" "$n_err" >"$n_both"
    if is_fatal_rc_or_log "$nrc" "$n_both"; then
      SH_FAILURES=$((SH_FAILURES + 1))
      SH_REPROS=$((SH_REPROS + 1))
      minimize_and_save_repro "$shard" "$seed_k" "$neg_kind" "neg_compiler_crash" "$neg_zed" "$nrc" \
        "zedc check $neg_zed ($neg_kind)" "$n_log" "$n_err" "$scratch" 0 1
    elif [ "$neg_kind" = "neg_stray_empty_semi" ] || \
         { [ "$neg_kind" = "neg_trailing_if_semi" ] && [ "$DIALECT_FORBID_CTRL_SEMI" -eq 1 ]; }; then
      if [ "$nrc" -eq 0 ] || ! grep -Eq 'E_(SYN_)?EMPTY_STMT' "$n_both"; then
        SH_FAILURES=$((SH_FAILURES + 1))
        SH_REPROS=$((SH_REPROS + 1))
        minimize_and_save_repro "$shard" "$seed_k" "$neg_kind" "neg_expected_empty_stmt" "$neg_zed" "$nrc" \
          "expected E_(SYN_)?EMPTY_STMT on $neg_kind" "$n_log" "$n_err" "$scratch" 0 1
      fi
    fi
    nrc=0
    run_strict_timed "$ZEDC" fmt "$neg_zed" >"$n_log" 2>"$n_err" || nrc=$?
    cat "$n_log" "$n_err" >"$n_both"
    if is_fatal_rc_or_log "$nrc" "$n_both"; then
      SH_FAILURES=$((SH_FAILURES + 1))
      SH_REPROS=$((SH_REPROS + 1))
      minimize_and_save_repro "$shard" "$seed_k" "$neg_kind" "fmt_crash" "$neg_zed" "$nrc" \
        "zedc fmt $neg_zed ($neg_kind)" "$n_log" "$n_err" "$scratch" 0 1
    fi
  done

  cat >"$sdir/stats.env" <<EOF
SH_GENERATED=$SH_GENERATED
SH_CHECKED=$SH_CHECKED
SH_FMT_CHECKED=$SH_FMT_CHECKED
SH_FMT_IDEMP_OK=$SH_FMT_IDEMP_OK
SH_NATIVE_EMITTED=$SH_NATIVE_EMITTED
SH_NATIVE_EXEC_OK=$SH_NATIVE_EXEC_OK
SH_DIFF_PARITY_OK=$SH_DIFF_PARITY_OK
SH_WASM_EMITTED_OK=$SH_WASM_EMITTED_OK
SH_NEG_CHECKED=$SH_NEG_CHECKED
SH_CLI_ORACLE_OK=$SH_CLI_ORACLE_OK
SH_SF_GENERATED=$SH_SF_GENERATED
SH_SF_PASSED=$SH_SF_PASSED
SH_SF_BUGS=$SH_SF_BUGS
SH_FAILURES=$SH_FAILURES
SH_REPROS=$SH_REPROS
EOF
}

emit_triage_report() {
  local triage_file="$OUT_DIR/triage.txt"
  local -a metas=()
  local m
  for m in "$OUT_DIR"/reproducers/*/meta.txt; do
    [ -f "$m" ] && metas+=("$m")
  done
  if [ "${#metas[@]}" -eq 0 ]; then
    printf 'FUZZ_TRIAGE_BUCKETS=0\n' >"$triage_file"
    return 0
  fi
  awk '
    function flush_rec() {
      if (dir == "") return;
      if (tag == "") tag = "unknown";
      bkey = tag "|" kind "|rc=" ec;
      cnt[bkey]++;
      ml_num = (ml == "" ? 999999 : (ml + 0));
      if (!(bkey in first_dir) || ml_num < best_ml[bkey]) {
        first_dir[bkey] = dir;
        first_seed[bkey] = seed;
        best_ol[bkey] = ol;
        best_ml[bkey] = ml_num;
      }
    }
    FNR == 1 {
      if (NR > 1) flush_rec();
      dir = FILENAME;
      sub(/\/meta\.txt$/, "", dir);
      tag = ""; kind = ""; ec = ""; exp_rc = ""; seed = ""; ol = ""; ml = "";
    }
    /^tag=/ { tag = substr($0, 5); }
    /^kind=/ { kind = substr($0, 6); }
    /^exit_code=/ { ec = substr($0, 11); }
    /^expected_exit=/ { exp_rc = substr($0, 15); }
    /^seed=/ { seed = substr($0, 6); }
    /^original_lines=/ { ol = substr($0, 16); }
    /^minimized_lines=/ { ml = substr($0, 17); }
    END {
      flush_rec();
      n = 0;
      for (k in cnt) { n++; keys[n] = k; }
      for (i = 1; i <= n; i++) {
        for (j = i + 1; j <= n; j++) {
          if (keys[i] > keys[j]) { tmp = keys[i]; keys[i] = keys[j]; keys[j] = tmp; }
        }
      }
      printf "FUZZ_TRIAGE_BUCKETS=%d\n", n;
      for (i = 1; i <= n; i++) {
        k = keys[i];
        ml_disp = (best_ml[k] == 999999 ? "?" : best_ml[k]);
        ol_disp = (best_ol[k] == "" ? "?" : best_ol[k]);
        printf "  [%d] bucket=%s hits=%d seed=%s lines=%s->%s repro=%s\n",
          i, k, cnt[k], first_seed[k], ol_disp, ml_disp, first_dir[k];
      }
    }
  ' "${metas[@]}" >"$triage_file" 2>/dev/null || printf 'FUZZ_TRIAGE_BUCKETS=0\n' >"$triage_file"
}

# ==============================================================================
# Stage 0: Toolchain & Dialect Probe
# ==============================================================================
ensure_shims
detect_compiler_dialect

echo "==> Bootstrapped Self-Fuzz Orchestrator"
echo "    zedc=$ZEDC (emit_mode=$EMIT_MODE, dot_acc=$DIALECT_DOT_ACC, forbid_ctrl_semi=$DIALECT_FORBID_CTRL_SEMI, has_mix=$DIALECT_HAS_MIX, ecs_pillars_mask=$DIALECT_ECS_PILLARS_MASK, ecs_reject_mask=$DIALECT_ECS_REJECT_MASK, wasm_emit=$WASM_EMIT_SUPPORTED)"
echo "    libzed_dir=$LIBZED_DIR"
echo "    shards=$ACTIVE_JOBS iters=$ITERS seed=$SEED wasm_target=$WASM_TARGET harnesses=${#HARNESS_FILES[@]} out_dir=$OUT_DIR"

# ==============================================================================
# Stage 1: Deterministic Pure-Zed Harnesses + Bootstrapped Fuzz Drivers
# ==============================================================================
BOOTSTRAP_FUZZ_CLI_OK=0
BOOTSTRAP_UCR_OK=0
BOOTSTRAP_SF_EMITTER_OK=0
HARNESSES_PASSED=0
HARNESSES_FAILED=0
TOTAL_FAILURES=0
TOTAL_REPROS=0

# Stage 1a: Bootstrap `libzed/src/fuzz_smt/zed_fuzz_cli.zed`
echo "==> Stage 1a: Compiling libzed/src/fuzz_smt/zed_fuzz_cli.zed with bootstrapped zedc..."
cli_boot_log="$WORK_DIR/boot_zed_fuzz_cli.log"
if (
  cd "$LIBZED_DIR" && \
  run_strict_harness_timed "$ZEDC" check src/fuzz_smt/zed_fuzz_cli.zed && \
  emit_obj_strict_harness src/fuzz_smt/zed_fuzz_cli.zed "$WORK_DIR/obj/zed_fuzz_cli.o"
) >"$cli_boot_log" 2>&1 \
  && link_native "$WORK_DIR/obj/zed_fuzz_cli.o" "$WORK_DIR/bin/zed_fuzz_cli" >>"$cli_boot_log" 2>&1 \
  && run_strict_timed "$WORK_DIR/bin/zed_fuzz_cli" --help >>"$cli_boot_log" 2>&1; then
  BOOTSTRAP_FUZZ_CLI_OK=1
else
  TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
  TOTAL_REPROS=$((TOTAL_REPROS + 1))
  mkdir -p "$OUT_DIR/reproducers/repro_bootstrap_zed_fuzz_cli"
  cp "$cli_boot_log" "$OUT_DIR/reproducers/repro_bootstrap_zed_fuzz_cli/stderr.log" 2>/dev/null || true
  cp "$LIBZED_DIR/src/fuzz_smt/zed_fuzz_cli.zed" "$OUT_DIR/reproducers/repro_bootstrap_zed_fuzz_cli/original.zed"
  printf 'shard=boot\nseed=0\ntag=zed_fuzz_cli\nkind=bootstrap_fail\nexit_code=1\n' \
    >"$OUT_DIR/reproducers/repro_bootstrap_zed_fuzz_cli/meta.txt"
  echo "bootstrapped-self-fuzz: ERROR: failed to bootstrap zed_fuzz_cli.zed" >&2
fi

# Stage 1b: Bootstrap & run `libzed/src/fuzz_smt/unified_corpus_runner.zed`
echo "==> Stage 1b: Compiling & running libzed/src/fuzz_smt/unified_corpus_runner.zed concolic driver..."
cat >"$WORK_DIR/ucr_driver.zed" <<EOF
PortCaps = [];
import src.fuzz_smt.unified_corpus_runner.{
    BranchGuard,
    TargetOutcome,
    runner_config_default,
    run_unified_corpus,
};

eval_concolic_target(xs: [int]) -> TargetOutcome {
    a = xs[0] else #outOfBounds -> @sentinel 0;
    b = xs[1] else #outOfBounds -> @sentinel 0;
    hit_sum = if a + b == 10 { 1 } else { 0 };
    hit_diff = if a - b == 2 { 1 } else { 0 };
    edges: [int] = [100 + hit_sum, 200 + hit_diff];
    guards: [BranchGuard] = [
        BranchGuard(branch_id: 1, input_idx: 0, op: 0, rhs: 10 - b, taken: hit_sum == 1),
        BranchGuard(branch_id: 2, input_idx: 1, op: 0, rhs: a - 2, taken: hit_diff == 1),
    ];
    TargetOutcome(crashed: false, crash_code: 0, edges:, guards:)
}

eval_shrink_target(xs: [int]) -> TargetOutcome {
    a = xs[0] else #outOfBounds -> @sentinel 0;
    crashed = a == 77;
    edges: [int] = [if crashed { 301 } else { 300 }];
    guards: [BranchGuard] = [
        BranchGuard(branch_id: 3, input_idx: 0, op: 0, rhs: 77, taken: crashed),
    ];
    TargetOutcome(crashed:, crash_code: if crashed { 77 } else { 0 }, edges:, guards:)
}

main() -> int {
    cfg1 = runner_config_default(${SEED}, ${UCR_BUDGET});
    r1 = run_unified_corpus(eval_concolic_target, [[1, 2], [3, 4]], cfg1);
    ok1 = match r1 {
        (#invalidBudget | #invalidSeed | #invalidBitmapSize | #invalidMinLen | #invalidMaxLen | #invalidValueRange | #emptyCorpus) -> false,
        rep -> rep.executions > 0 && rep.edges_covered > 0 && !rep.crash_found,
    };
    cfg2 = runner_config_default(${SEED} + 1, ${UCR_BUDGET});
    r2 = run_unified_corpus(eval_shrink_target, [[77, 1, 2, 3]], cfg2);
    ok2 = match r2 {
        (#invalidBudget | #invalidSeed | #invalidBitmapSize | #invalidMinLen | #invalidMaxLen | #invalidValueRange | #emptyCorpus) -> false,
        rep -> rep.crash_found && rep.minimized_input.len <= rep.raw_crash_input.len && rep.minimized_input.len >= 1,
    };
    if ok1 && ok2 { 0 } else { 1 }
}
EOF

ucr_boot_log="$WORK_DIR/boot_ucr_driver.log"
if (
  cd "$LIBZED_DIR" && \
  run_strict_harness_timed "$ZEDC" check src/fuzz_smt/unified_corpus_runner.zed && \
  emit_obj_strict_harness src/fuzz_smt/unified_corpus_runner.zed "$WORK_DIR/obj/unified_corpus_runner.o"
) >"$ucr_boot_log" 2>&1 \
  && run_strict_harness_timed "$ZEDC" check "$WORK_DIR/ucr_driver.zed" >>"$ucr_boot_log" 2>&1 \
  && emit_obj_strict_harness "$WORK_DIR/ucr_driver.zed" "$WORK_DIR/obj/ucr_driver.o" >>"$ucr_boot_log" 2>&1 \
  && link_native "$WORK_DIR/obj/ucr_driver.o" "$WORK_DIR/bin/ucr_driver" >>"$ucr_boot_log" 2>&1 \
  && run_strict_timed "$WORK_DIR/bin/ucr_driver" >>"$ucr_boot_log" 2>&1; then
  BOOTSTRAP_UCR_OK=1
else
  TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
  TOTAL_REPROS=$((TOTAL_REPROS + 1))
  mkdir -p "$OUT_DIR/reproducers/repro_bootstrap_unified_corpus_runner"
  cp "$ucr_boot_log" "$OUT_DIR/reproducers/repro_bootstrap_unified_corpus_runner/stderr.log" 2>/dev/null || true
  cp "$WORK_DIR/ucr_driver.zed" "$OUT_DIR/reproducers/repro_bootstrap_unified_corpus_runner/original.zed"
  printf 'shard=boot\nseed=0\ntag=unified_corpus_runner\nkind=bootstrap_fail\nexit_code=1\n' \
    >"$OUT_DIR/reproducers/repro_bootstrap_unified_corpus_runner/meta.txt"
  echo "bootstrapped-self-fuzz: ERROR: failed to bootstrap/run unified_corpus_runner.zed" >&2
fi

# Stage 1c: Bootstrap unified 16-generator live corpus emitter (`zed/tooling/self_fuzz/gen_*.zed` + `fuzz_ecs_4_pillars_gen.zed` + `zed_fuzz_gen.zed`).
if [ "$HARNESSES_ONLY" -eq 0 ] && [ "$SKIP_LIVE_GENS" -eq 0 ] && [ -d "$ROOT/zed/tooling/self_fuzz" ]; then
  echo "==> Stage 1c: Compiling 16-generator live self-fuzz corpus emitter with bootstrapped zedc..."
  if build_self_fuzz_emitter; then
    BOOTSTRAP_SF_EMITTER_OK=1
  else
    TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
    TOTAL_REPROS=$((TOTAL_REPROS + 1))
    mkdir -p "$OUT_DIR/reproducers/repro_bootstrap_sf_emitter"
    cp "$WORK_DIR/boot_sf_emitter.log" "$OUT_DIR/reproducers/repro_bootstrap_sf_emitter/stderr.log" 2>/dev/null || true
    cp "$WORK_DIR/sf_emit/sf_emitter.zed" "$OUT_DIR/reproducers/repro_bootstrap_sf_emitter/original.zed" 2>/dev/null || true
    printf 'shard=boot\nseed=0\ntag=sf_emitter\nkind=bootstrap_fail\nexit_code=1\n' \
      >"$OUT_DIR/reproducers/repro_bootstrap_sf_emitter/meta.txt"
    echo "bootstrapped-self-fuzz: ERROR: failed to bootstrap sf_emitter.zed" >&2
  fi
fi

# Stage 1d: Run all deterministic pure-Zed self-fuzzing & domain harnesses in parallel across $JOBS cores.
if [ "$SKIP_HARNESSES" -eq 0 ] && [ "${#HARNESS_FILES[@]}" -gt 0 ]; then
  echo "==> Stage 1d: Running ${#HARNESS_FILES[@]} deterministic pure-Zed harnesses across $JOBS core(s)..."
  running=0
  declare -a H_PIDS=()
  for ((i = 0; i < ${#HARNESS_FILES[@]}; i++)); do
    run_one_harness "$i" &
    H_PIDS+=("$!")
    CHILD_PIDS+=("$!")
    running=$((running + 1))
    if [ "$running" -ge "$JOBS" ]; then
      wait "${H_PIDS[0]}" || true
      H_PIDS=("${H_PIDS[@]:1}")
      running=$((running - 1))
    fi
  done
  for pid in "${H_PIDS[@]:-}"; do
    [ -n "$pid" ] && wait "$pid" || true
  done
  CHILD_PIDS=()

  for ((i = 0; i < ${#HARNESS_FILES[@]}; i++)); do
    hlabel="${HARNESS_LABELS[$i]}"
    rfile="$WORK_DIR/harnesses/h_${i}_${hlabel}/result.env"
    if [ -f "$rfile" ]; then
      STATUS="" LABEL="" FILE="" KIND="" RC=""
      # shellcheck disable=SC1090
      source "$rfile"
      if [ "$STATUS" = "PASS" ]; then
        HARNESSES_PASSED=$((HARNESSES_PASSED + 1))
      else
        HARNESSES_FAILED=$((HARNESSES_FAILED + 1))
        TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
        TOTAL_REPROS=$((TOTAL_REPROS + 1))
        echo "    HARNESS_FAIL: [$LABEL] $FILE ($KIND rc=$RC)" >&2
      fi
    else
      HARNESSES_FAILED=$((HARNESSES_FAILED + 1))
      TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
    fi
  done
  echo "    pure-Zed harnesses: passed=$HARNESSES_PASSED/${#HARNESS_FILES[@]} failed=$HARNESSES_FAILED"

  # Also typecheck any non-test modules discovered in `zed/tooling/self_fuzz_v2/`.
  for v2_rel in "${SELF_FUZZ_V2_CHECKS[@]:-}"; do
    [ -n "$v2_rel" ] || continue
    v2_log="$WORK_DIR/harnesses/v2_$(basename "$v2_rel" .zed).log"
    if ! (cd "$ROOT" && run_strict_harness_timed "$ZEDC" check "$v2_rel") >"$v2_log" 2>&1; then
      HARNESSES_FAILED=$((HARNESSES_FAILED + 1))
      TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
      echo "    SELF_FUZZ_V2_CHECK_FAIL: $v2_rel" >&2
    fi
  done
fi

# ==============================================================================
# Stage 2: Parallel Multi-Core Live Compiler Self-Fuzzing Shards
# ==============================================================================
TOTAL_GENERATED=0
TOTAL_CHECKED=0
TOTAL_FMT_CHECKED=0
TOTAL_FMT_IDEMP_OK=0
TOTAL_NATIVE_EMITTED=0
TOTAL_NATIVE_EXEC_OK=0
TOTAL_DIFF_PARITY_OK=0
TOTAL_WASM_EMITTED_OK=0
TOTAL_NEG_CHECKED=0
TOTAL_CLI_ORACLE_OK=0
TOTAL_SF_GENERATED=0
TOTAL_SF_PASSED=0
TOTAL_SF_BUGS=0

if [ "$HARNESSES_ONLY" -eq 0 ] && [ "$BOOTSTRAP_FUZZ_CLI_OK" -eq 1 ]; then
  echo "==> Stage 2: Launching $ACTIVE_JOBS parallel live fuzzing shard(s) ($ITERS total iterations, seed=$SEED)..."
  for ((j = 0; j < ACTIVE_JOBS; j++)); do
    run_shard "$j" "${SHARD_SEEDS[$j]}" "${SHARD_COUNTS[$j]}" &
    CHILD_PIDS+=("$!")
  done

  shard_wait_rc=0
  for pid in "${CHILD_PIDS[@]}"; do
    if ! wait "$pid"; then
      shard_wait_rc=1
    fi
  done
  CHILD_PIDS=()

  for ((j = 0; j < ACTIVE_JOBS; j++)); do
    sfile="$WORK_DIR/shards/shard_${j}/stats.env"
    if [ ! -f "$sfile" ]; then
      TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
      continue
    fi
    # shellcheck disable=SC1090
    source "$sfile"
    TOTAL_GENERATED=$((TOTAL_GENERATED + SH_GENERATED))
    TOTAL_CHECKED=$((TOTAL_CHECKED + SH_CHECKED))
    TOTAL_FMT_CHECKED=$((TOTAL_FMT_CHECKED + SH_FMT_CHECKED))
    TOTAL_FMT_IDEMP_OK=$((TOTAL_FMT_IDEMP_OK + SH_FMT_IDEMP_OK))
    TOTAL_NATIVE_EMITTED=$((TOTAL_NATIVE_EMITTED + SH_NATIVE_EMITTED))
    TOTAL_NATIVE_EXEC_OK=$((TOTAL_NATIVE_EXEC_OK + SH_NATIVE_EXEC_OK))
    TOTAL_DIFF_PARITY_OK=$((TOTAL_DIFF_PARITY_OK + SH_DIFF_PARITY_OK))
    TOTAL_WASM_EMITTED_OK=$((TOTAL_WASM_EMITTED_OK + SH_WASM_EMITTED_OK))
    TOTAL_NEG_CHECKED=$((TOTAL_NEG_CHECKED + SH_NEG_CHECKED))
    TOTAL_CLI_ORACLE_OK=$((TOTAL_CLI_ORACLE_OK + SH_CLI_ORACLE_OK))
    TOTAL_SF_GENERATED=$((TOTAL_SF_GENERATED + SH_SF_GENERATED))
    TOTAL_SF_PASSED=$((TOTAL_SF_PASSED + SH_SF_PASSED))
    TOTAL_SF_BUGS=$((TOTAL_SF_BUGS + SH_SF_BUGS))
    TOTAL_FAILURES=$((TOTAL_FAILURES + SH_FAILURES))
    TOTAL_REPROS=$((TOTAL_REPROS + SH_REPROS))
  done

  if [ "$shard_wait_rc" -ne 0 ] && [ "$TOTAL_FAILURES" -eq 0 ]; then
    TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
  fi
fi

# Fail closed if zero programs AND zero harnesses were actually checked.
if [ "$TOTAL_CHECKED" -eq 0 ] && [ "$HARNESSES_PASSED" -eq 0 ]; then
  TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
fi

# Fail closed if live sf_emitter produced fewer programs than requested seeds (D414).
if [ "$HARNESSES_ONLY" -eq 0 ] && [ "$BOOTSTRAP_SF_EMITTER_OK" -eq 1 ] && [ "$ITERS" -gt 0 ] && [ "$TOTAL_SF_GENERATED" -lt "$ITERS" ]; then
  echo "ERROR: sf_emitter produced only $TOTAL_SF_GENERATED/$ITERS live programs" >&2
  TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
fi

# Fail closed if any listed repo harness was missing during a non-dry-run harness pass (D414).
if [ "$DRY_RUN" -eq 0 ] && [ "$SKIP_HARNESSES" -eq 0 ] && [ "$HARNESSES_MISSING_REPO" -gt 0 ]; then
  echo "ERROR: $HARNESSES_MISSING_REPO listed repo harness(es) missing" >&2
  TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
fi

# ==============================================================================
# Stage 3: Summary & Deduplicated Crash Triage Report
# ==============================================================================
TOTAL_DISTINCT_PROGRAMS=0
if [ -d "$WORK_DIR" ]; then
  TOTAL_DISTINCT_PROGRAMS=$(find "$WORK_DIR" -path '*/sf_progs/sf_*.zed' -type f -print0 2>/dev/null     | xargs -0 -r sha256sum 2>/dev/null | awk '{print $1}' | sort -u | wc -l | tr -d ' ')
fi
cat >"$OUT_DIR/summary.txt" <<EOF
zedc=$ZEDC
libzed_dir=$LIBZED_DIR
shards=$ACTIVE_JOBS
iters=$ITERS
seed=$SEED
wasm_target=$WASM_TARGET
wasm_emit_supported=$WASM_EMIT_SUPPORTED
dialect_dot_acc=$DIALECT_DOT_ACC
dialect_forbid_ctrl_semi=$DIALECT_FORBID_CTRL_SEMI
dialect_has_mix=$DIALECT_HAS_MIX
dialect_ecs_pillars_mask=$DIALECT_ECS_PILLARS_MASK
dialect_ecs_reject_mask=$DIALECT_ECS_REJECT_MASK
bootstrap_fuzz_cli_ok=$BOOTSTRAP_FUZZ_CLI_OK
bootstrap_ucr_ok=$BOOTSTRAP_UCR_OK
bootstrap_sf_emitter_ok=$BOOTSTRAP_SF_EMITTER_OK
harnesses_discovered=${#HARNESS_FILES[@]}
harnesses_passed=$HARNESSES_PASSED
harnesses_failed=$HARNESSES_FAILED
self_fuzz_v2_discovered=$SELF_FUZZ_V2_COUNT
cli_oracle_ok=$TOTAL_CLI_ORACLE_OK
sf_live_generated=$TOTAL_SF_GENERATED
distinct_programs=$TOTAL_DISTINCT_PROGRAMS
sf_live_passed=$TOTAL_SF_PASSED
sf_live_bugs=$TOTAL_SF_BUGS
generated=$TOTAL_GENERATED
checked=$TOTAL_CHECKED
fmt_checked=$TOTAL_FMT_CHECKED
fmt_idempotent_ok=$TOTAL_FMT_IDEMP_OK
native_emitted=$TOTAL_NATIVE_EMITTED
native_executed_ok=$TOTAL_NATIVE_EXEC_OK
diff_parity_ok=$TOTAL_DIFF_PARITY_OK
wasm_emitted_ok=$TOTAL_WASM_EMITTED_OK
negative_mutants_checked=$TOTAL_NEG_CHECKED
reproducers_saved=$TOTAL_REPROS
failures=$TOTAL_FAILURES
EOF

echo "==> Bootstrapped Self-Fuzz Summary ($OUT_DIR/summary.txt):"
sed 's/^/    /' "$OUT_DIR/summary.txt"

if [ "$TOTAL_REPROS" -gt 0 ]; then
  emit_triage_report
  if [ -s "$OUT_DIR/triage.txt" ]; then
    echo "==> Deduplicated Crash Triage ($OUT_DIR/triage.txt):"
    sed 's/^/    /' "$OUT_DIR/triage.txt"
  fi
fi

if [ "$TOTAL_FAILURES" -ne 0 ] || [ "$BOOTSTRAP_FUZZ_CLI_OK" -ne 1 ] || [ "$BOOTSTRAP_UCR_OK" -ne 1 ]; then
  echo "BOOTSTRAPPED_SELF_FUZZ_FAIL (failures=$TOTAL_FAILURES, harnesses=$HARNESSES_PASSED/${#HARNESS_FILES[@]}, sf_live_bugs=$TOTAL_SF_BUGS, reproducers=$OUT_DIR/reproducers)" >&2
  exit 1
fi

echo "BOOTSTRAPPED_SELF_FUZZ_PASS (shards=$ACTIVE_JOBS, iters=$ITERS, harnesses=$HARNESSES_PASSED/${#HARNESS_FILES[@]}, checked=$TOTAL_CHECKED, native_ok=$TOTAL_NATIVE_EXEC_OK, diff_parity=$TOTAL_DIFF_PARITY_OK, wasm_ok=$TOTAL_WASM_EMITTED_OK, neg_checked=$TOTAL_NEG_CHECKED, failures=0)"
exit 0
