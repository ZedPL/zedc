#!/usr/bin/env bash
# Bootstrapped multi-core self-fuzzing orchestrator driving `/home/luke/Work/libzed/src/fuzz_smt/`
# (`zed_fuzz_cli.zed` + `unified_corpus_runner.zed`) directly against the bootstrapped `$ZEDC` compiler.
#
# Usage:
#   bash scripts/run_bootstrapped_self_fuzz.sh \
#     --zedc /path/to/zedc \
#     [--libzed-dir /home/luke/Work/libzed] \
#     [--jobs N] [--iters M] [--seed S] [--out-dir DIR] \
#     [--timeout SECS] [--wasm-target wasm32-wasi|wasm32-standalone|none] [--no-wasm] \
#     [--rt-shim OBJ] [--main-shim OBJ] [--cc CC] \
#     [--smoke] [--dry-run] [-h|--help]
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
ZEDC="${ZEDC:-}"
LIBZED_DIR="${LIBZED_DIR:-/home/luke/Work/libzed}"
JOBS=""
ITERS=""
SEED="1337"
OUT_DIR=""
TIMEOUT_SECS="${SELF_FUZZ_TIMEOUT:-30}"
WASM_TARGET="wasm32-wasi"
RT_SHIM="${RT_SHIM:-}"
MAIN_SHIM="${MAIN_SHIM:-}"
CC_BIN="${CC:-}"
SMOKE=0
DRY_RUN=0
UCR_BUDGET="32"

usage() {
  sed -n '2,12p' "$0" | sed 's/^# \{0,1\}//'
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
    --wasm-target)
      [ $# -ge 2 ] || die "--wasm-target requires a target name (or 'none')"
      WASM_TARGET="$2"; shift 2 ;;
    --no-wasm)
      WASM_TARGET="none"; shift ;;
    --rt-shim)
      [ $# -ge 2 ] || die "--rt-shim requires an object path"
      RT_SHIM="$2"; shift 2 ;;
    --main-shim)
      [ $# -ge 2 ] || die "--main-shim requires an object path"
      MAIN_SHIM="$2"; shift 2 ;;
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

if [ "$SMOKE" -eq 1 ]; then
  [ -n "$JOBS" ] || JOBS="2"
  [ -n "$ITERS" ] || ITERS="6"
  UCR_BUDGET="16"
else
  [ -n "$JOBS" ] || JOBS="$(detect_default_jobs)"
  [ -n "$ITERS" ] || ITERS="40"
fi

if [ -z "$ZEDC" ]; then
  if [ -x /home/luke/.local/bin/zedc ]; then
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
  echo "  wasm_target: $WASM_TARGET"
  echo "  smoke: $SMOKE"
  echo "  strict_env: ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1"
  echo "  bootstrap_targets:"
  echo "    - $LIBZED_DIR/src/fuzz_smt/zed_fuzz_cli.zed"
  echo "    - $LIBZED_DIR/src/fuzz_smt/unified_corpus_runner.zed"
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

mkdir -p "$OUT_DIR" "$OUT_DIR/reproducers" "$WORK_DIR/bin" "$WORK_DIR/obj" "$WORK_DIR/probe" "$WORK_DIR/shards"
# Read-only symlink into libzed/src so generated driver files in WORK_DIR can import
# `src.fuzz_smt.*` without ever writing a single file inside LIBZED_DIR.
ln -sfn "$LIBZED_DIR/src" "$WORK_DIR/src"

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

run_strict_timed() {
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$@"
}

ensure_shims() {
  if [ -z "$RT_SHIM" ]; then
    [ -f "$ROOT/zed/selfhost/stage1_driver/rt_shim.c" ] || \
      die "missing $ROOT/zed/selfhost/stage1_driver/rt_shim.c"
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
    if grep -q 'E_SYN_EMPTY_STMT' "$semi_log"; then
      DIALECT_FORBID_CTRL_SEMI=1
    else
      DIALECT_FORBID_CTRL_SEMI=0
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

check_wasm_magic() {
  local wf="$1"
  [ -s "$wf" ] || return 1
  local magic
  magic="$(od -An -tx1 -N4 "$wf" 2>/dev/null | tr -d ' \n\r\t')"
  [ "$magic" = "0061736d" ]
}

# Save and ddmin-minimize a failing reproducer into OUT_DIR/reproducers/.
repro_still_fails() {
  local kind="$1"
  local cand="$2"
  local scratch="$3"
  local out_log="$scratch/m.out"
  local err_log="$scratch/m.err"
  local rc=0

  case "$kind" in
    check_fail|check_crash|neg_compiler_crash)
      rc=0
      run_strict_timed "$ZEDC" check "$cand" >"$out_log" 2>"$err_log" || rc=$?
      if [ "$kind" = "neg_compiler_crash" ]; then
        cat "$out_log" "$err_log" >"$scratch/m.both"
        is_fatal_rc_or_log "$rc" "$scratch/m.both"
      else
        [ "$rc" -ne 0 ]
      fi
      ;;
    neg_expected_empty_stmt)
      rc=0
      run_strict_timed "$ZEDC" check "$cand" >"$out_log" 2>"$err_log" || rc=$?
      cat "$out_log" "$err_log" >"$scratch/m.both"
      if [ "$rc" -eq 0 ] || ! grep -q 'E_SYN_EMPTY_STMT' "$scratch/m.both"; then
        return 0
      fi
      return 1
      ;;
    fmt_fail|fmt_crash)
      rc=0
      run_strict_timed "$ZEDC" fmt "$cand" >"$out_log" 2>"$err_log" || rc=$?
      [ "$rc" -ne 0 ]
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
      [ "$rc" -ne 0 ]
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

  local rdir="$OUT_DIR/reproducers/repro_shard${shard}_seed${seed_k}_${tag}_${kind}"
  mkdir -p "$rdir"
  cp "$src" "$rdir/original.zed"
  [ -f "$out_log" ] && cp "$out_log" "$rdir/stdout.log" || : >"$rdir/stdout.log"
  [ -f "$err_log" ] && cp "$err_log" "$rdir/stderr.log" || : >"$rdir/stderr.log"

  local cur="$scratch/ddmin_cur.zed"
  local cand="$scratch/ddmin_cand.zed"
  cp "$src" "$cur"

  local orig_lines cur_lines probes=0 max_probes=48
  orig_lines="$(wc -l <"$cur" | tr -d ' ')"
  cur_lines="$orig_lines"

  # Bounded line-level ddmin (chunk deletion, n = 2, 4, 8, ...).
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
      # Keep all lines outside [start, end].
      awk -v s="$start" -v e="$end" 'NR < s || NR > e { print }' "$cur" >"$cand"
      if [ -s "$cand" ]; then
        probes=$((probes + 1))
        if repro_still_fails "$kind" "$cand" "$scratch"; then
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

  cp "$cur" "$rdir/minimized.zed"
  cat >"$rdir/meta.txt" <<EOF
shard=$shard
seed=$seed_k
kind=$kind
exit_code=$exit_code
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
# `for`, `match`, `is`, failure atoms, structs, `with`, maps, arrays, sets, generics, `@cryptosafe`.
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
    mp1 = mp0.set(2, st.arr.len);
    s0 = Set(0, 1, 2);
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
    big_ok = (9_223_372_036_854_775_807 + ${c1}) - 9_223_372_036_854_775_807;
    ct = ct_mix(${secret_bit}, ${c1}, ${c2});
    st.acc + ys.len + v_map + has_key + is_hit + r_ok + r_miss + big_ok + ct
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
  local variant=$(( seed_k % 6 ))

  case "$variant" in
    0)
      # Trailing `;` after non-bound `if` (v0.9.1: E_SYN_EMPTY_STMT).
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
      # Standalone stray `;` (always E_SYN_EMPTY_STMT).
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
      # Explicit `.acc`/`.acc'` stress (valid in v0.9.1, parse diagnostic in v0.9.0; must never crash).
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
      # Unhandled failure atom `#missing`.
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
      # Trailing `;` after non-bound `for` + double `;;`.
      cat >"$out_file" <<'EOF'
PortCaps = [];
main() -> int {
    x = 1;;
    x
}
EOF
      echo "neg_double_semi"
      ;;
    *)
      # Deeply nested unbalanced syntax stress.
      cat >"$out_file" <<'EOF'
PortCaps = [];
main() -> int {
    x = ((((((1 + 2) * 3) - 4;
    x
}
EOF
      echo "neg_unbalanced_parens"
      ;;
  esac
}

# Run the complete compiler + fmt + native + differential pipeline on a valid Zed program.
verify_valid_program() {
  local shard="$1"
  local seed_k="$2"
  local tag="$3"
  local src="$4"
  local scratch="$5"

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
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "$fkind" "$src" "$rc" \
      "zedc check $src" "$out_log" "$err_log" "$scratch"
    return 1
  fi

  # 2. `$ZEDC fmt` + idempotency (`fmt(fmt(P)) == fmt(P)`) + re-`check`.
  SH_FMT_CHECKED=$((SH_FMT_CHECKED + 1))
  rc=0
  run_strict_timed "$ZEDC" fmt "$src" >"$fmt1" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ] || is_fatal_rc_or_log "$rc" "$err_log"; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "fmt_fail" "$src" "$rc" \
      "zedc fmt $src" "$fmt1" "$err_log" "$scratch"
    return 1
  fi

  rc=0
  run_strict_timed "$ZEDC" fmt "$fmt1" >"$fmt2" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ] || is_fatal_rc_or_log "$rc" "$err_log"; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "fmt_fail" "$src" "$rc" \
      "zedc fmt (pass 2) $fmt1" "$fmt2" "$err_log" "$scratch"
    return 1
  fi

  if ! cmp -s "$fmt1" "$fmt2"; then
    diff -u "$fmt1" "$fmt2" >"$err_log" 2>&1 || true
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "fmt_idempotency" "$src" 1 \
      "cmp fmt1 fmt2 ($tag)" "$fmt1" "$err_log" "$scratch"
    return 1
  fi
  SH_FMT_IDEMP_OK=$((SH_FMT_IDEMP_OK + 1))

  rc=0
  run_strict_timed "$ZEDC" check "$fmt1" >"$out_log" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ]; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "fmt_recheck" "$src" "$rc" \
      "zedc check fmt1 ($tag)" "$out_log" "$err_log" "$scratch"
    return 1
  fi

  # 3. Native lowering (`$ZEDC emit-obj`) + C link + strict runtime execution.
  rc=0
  emit_obj_strict "$src" "$obj1" >"$out_log" 2>"$err_log" || rc=$?
  cat "$out_log" "$err_log" >"$both_log"
  if [ "$rc" -ne 0 ] || [ ! -s "$obj1" ] || is_fatal_rc_or_log "$rc" "$both_log"; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "emit_obj_fail" "$src" "$rc" \
      "zedc emit-obj $src" "$out_log" "$err_log" "$scratch"
    return 1
  fi
  SH_NATIVE_EMITTED=$((SH_NATIVE_EMITTED + 1))

  rc=0
  link_native "$obj1" "$bin1" >"$out_log" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ] || [ ! -x "$bin1" ]; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "link_fail" "$src" "$rc" \
      "link_native $obj1" "$out_log" "$err_log" "$scratch"
    return 1
  fi

  local run1_rc=0
  run_strict_timed "$bin1" >"$run1_out" 2>"$err_log" || run1_rc=$?
  cat "$run1_out" "$err_log" >"$both_log"
  if [ "$run1_rc" -ne 0 ] || is_fatal_rc_or_log "$run1_rc" "$both_log"; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "native_runtime_or_leak" "$src" "$run1_rc" \
      "ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 $bin1" "$run1_out" "$err_log" "$scratch"
    return 1
  fi
  SH_NATIVE_EXEC_OK=$((SH_NATIVE_EXEC_OK + 1))

  # 4. Differential parity: compile + link + strict-run formatted program `fmt1` and compare.
  rc=0
  emit_obj_strict "$fmt1" "$obj2" >"$out_log" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ] || [ ! -s "$obj2" ]; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "diff_fmt_divergence" "$src" "$rc" \
      "zedc emit-obj fmt1 ($tag)" "$out_log" "$err_log" "$scratch"
    return 1
  fi
  rc=0
  link_native "$obj2" "$bin2" >"$out_log" 2>"$err_log" || rc=$?
  if [ "$rc" -ne 0 ] || [ ! -x "$bin2" ]; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "diff_fmt_divergence" "$src" "$rc" \
      "link_native fmt1 ($tag)" "$out_log" "$err_log" "$scratch"
    return 1
  fi
  local run2_rc=0
  run_strict_timed "$bin2" >"$run2_out" 2>"$err_log" || run2_rc=$?
  if [ "$run2_rc" -ne "$run1_rc" ] || ! cmp -s "$run1_out" "$run2_out"; then
    SH_FAILURES=$((SH_FAILURES + 1))
    SH_REPROS=$((SH_REPROS + 1))
    minimize_and_save_repro "$shard" "$seed_k" "$tag" "diff_fmt_divergence" "$src" "$run2_rc" \
      "diff run(orig) vs run(fmt1) ($tag)" "$run2_out" "$err_log" "$scratch"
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
  mkdir -p "$sdir/cli_progs" "$scratch"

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
      printf 'shard=%s\nseed=%s\ncount=%s\nexit_code=%s\nkind=zed_fuzz_cli_fail\n' \
        "$shard" "$cur_seed" "$chunk" "$cli_rc" >"$rdir/meta.txt"
    else
      SH_CLI_ORACLE_OK=$((SH_CLI_ORACLE_OK + chunk))
      # Split `// === zed-fuzz seed=<K> ... ===` blocks into individual `.zed` files.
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

  # Step 2b: Per-seed differential + grammar-mutator + Wasm + negative crash/leak checks.
  local idx seed_k
  for ((idx = 0; idx < s_count; idx++)); do
    seed_k=$((s_start + idx))

    # (A) Bootstrapped `zed_fuzz_cli` generated program (healed for native execution).
    local raw_cli="$sdir/cli_progs/raw_${seed_k}.zed"
    if [ -s "$raw_cli" ]; then
      local cli_zed="$sdir/cli_${seed_k}.zed"
      heal_fuzz_cli_program "$raw_cli" "$cli_zed"
      SH_GENERATED=$((SH_GENERATED + 1))
      verify_valid_program "$shard" "$seed_k" "cli" "$cli_zed" "$scratch" || true
    fi

    # (B) Deterministic grammar-mutator program (loops, `.acc`/`.acc'`, `for`, `match`, `is`,
    #     failure atoms, structs, maps, arrays, sets, generics, `@cryptosafe`).
    local mut_zed="$sdir/mut_${seed_k}.zed"
    generate_grammar_mutant "$seed_k" "$mut_zed"
    SH_GENERATED=$((SH_GENERATED + 1))
    verify_valid_program "$shard" "$seed_k" "mut" "$mut_zed" "$scratch" || true

    # (C) Wasm lowering check (`$ZEDC emit-obj --target=$WASM_TARGET`).
    if [ "$WASM_TARGET" != "none" ]; then
      local wasm_zed="$sdir/wasm_${seed_k}.zed"
      local wasm_out="$scratch/wasm_${seed_k}.wasm"
      local w_log="$scratch/wasm_${seed_k}.out"
      local w_err="$scratch/wasm_${seed_k}.err"
      local w_both="$scratch/wasm_${seed_k}.both"
      generate_wasm_mutant "$seed_k" "$wasm_zed"
      SH_GENERATED=$((SH_GENERATED + 1))
      SH_CHECKED=$((SH_CHECKED + 1))
      local wrc=0
      run_strict_timed "$ZEDC" check "$wasm_zed" >"$w_log" 2>"$w_err" || wrc=$?
      cat "$w_log" "$w_err" >"$w_both"
      if [ "$wrc" -ne 0 ] || is_fatal_rc_or_log "$wrc" "$w_both"; then
        SH_FAILURES=$((SH_FAILURES + 1))
        SH_REPROS=$((SH_REPROS + 1))
        minimize_and_save_repro "$shard" "$seed_k" "wasm" "check_fail" "$wasm_zed" "$wrc" \
          "zedc check $wasm_zed" "$w_log" "$w_err" "$scratch"
      else
        wrc=0
        run_strict_timed "$ZEDC" emit-obj --target="$WASM_TARGET" "$wasm_zed" "$wasm_out" \
          >"$w_log" 2>"$w_err" || wrc=$?
        cat "$w_log" "$w_err" >"$w_both"
        if [ "$wrc" -ne 0 ] || ! check_wasm_magic "$wasm_out" || is_fatal_rc_or_log "$wrc" "$w_both"; then
          SH_FAILURES=$((SH_FAILURES + 1))
          SH_REPROS=$((SH_REPROS + 1))
          minimize_and_save_repro "$shard" "$seed_k" "wasm" "wasm_emit_fail" "$wasm_zed" "$wrc" \
            "zedc emit-obj --target=$WASM_TARGET $wasm_zed" "$w_log" "$w_err" "$scratch"
        else
          SH_WASM_EMITTED_OK=$((SH_WASM_EMITTED_OK + 1))
        fi
      fi
    fi

    # (D) Negative / syntax-mutation crash/leak stress check.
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
        "zedc check $neg_zed ($neg_kind)" "$n_log" "$n_err" "$scratch"
    elif [ "$neg_kind" = "neg_stray_empty_semi" ] || \
         { [ "$neg_kind" = "neg_trailing_if_semi" ] && [ "$DIALECT_FORBID_CTRL_SEMI" -eq 1 ]; }; then
      if [ "$nrc" -eq 0 ] || ! grep -q 'E_SYN_EMPTY_STMT' "$n_both"; then
        SH_FAILURES=$((SH_FAILURES + 1))
        SH_REPROS=$((SH_REPROS + 1))
        minimize_and_save_repro "$shard" "$seed_k" "$neg_kind" "neg_expected_empty_stmt" "$neg_zed" "$nrc" \
          "expected E_SYN_EMPTY_STMT on $neg_kind" "$n_log" "$n_err" "$scratch"
      fi
    fi
    # Also verify `zedc fmt` never crashes or leaks on malformed syntax.
    nrc=0
    run_strict_timed "$ZEDC" fmt "$neg_zed" >"$n_log" 2>"$n_err" || nrc=$?
    cat "$n_log" "$n_err" >"$n_both"
    if is_fatal_rc_or_log "$nrc" "$n_both"; then
      SH_FAILURES=$((SH_FAILURES + 1))
      SH_REPROS=$((SH_REPROS + 1))
      minimize_and_save_repro "$shard" "$seed_k" "$neg_kind" "fmt_crash" "$neg_zed" "$nrc" \
        "zedc fmt $neg_zed ($neg_kind)" "$n_log" "$n_err" "$scratch"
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
SH_FAILURES=$SH_FAILURES
SH_REPROS=$SH_REPROS
EOF
}

# ==============================================================================
# Stage 0: Toolchain & Dialect Probe
# ==============================================================================
resolve_cc
ensure_shims
detect_compiler_dialect

echo "==> Bootstrapped Self-Fuzz Orchestrator"
echo "    zedc=$ZEDC (emit_mode=$EMIT_MODE, dot_acc=$DIALECT_DOT_ACC, forbid_ctrl_semi=$DIALECT_FORBID_CTRL_SEMI)"
echo "    libzed_dir=$LIBZED_DIR"
echo "    shards=$ACTIVE_JOBS iters=$ITERS seed=$SEED wasm_target=$WASM_TARGET out_dir=$OUT_DIR"

# ==============================================================================
# Stage 1: Compile & Verify `fuzz_smt` Runners WITH Bootstrapped `$ZEDC`
# ==============================================================================
BOOTSTRAP_FUZZ_CLI_OK=0
BOOTSTRAP_UCR_OK=0
TOTAL_FAILURES=0
TOTAL_REPROS=0

echo "==> Stage 1a: Compiling libzed/src/fuzz_smt/zed_fuzz_cli.zed with bootstrapped zedc..."
cli_boot_log="$WORK_DIR/boot_zed_fuzz_cli.log"
if (
  cd "$LIBZED_DIR" && \
  run_strict_timed "$ZEDC" check src/fuzz_smt/zed_fuzz_cli.zed && \
  emit_obj_strict src/fuzz_smt/zed_fuzz_cli.zed "$WORK_DIR/obj/zed_fuzz_cli.o"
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
  echo "bootstrapped-self-fuzz: ERROR: failed to bootstrap zed_fuzz_cli.zed (see $OUT_DIR/reproducers/repro_bootstrap_zed_fuzz_cli/)" >&2
fi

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
  run_strict_timed "$ZEDC" check src/fuzz_smt/unified_corpus_runner.zed && \
  emit_obj_strict src/fuzz_smt/unified_corpus_runner.zed "$WORK_DIR/obj/unified_corpus_runner.o"
) >"$ucr_boot_log" 2>&1 \
  && run_strict_timed "$ZEDC" check "$WORK_DIR/ucr_driver.zed" >>"$ucr_boot_log" 2>&1 \
  && emit_obj_strict "$WORK_DIR/ucr_driver.zed" "$WORK_DIR/obj/ucr_driver.o" >>"$ucr_boot_log" 2>&1 \
  && link_native "$WORK_DIR/obj/ucr_driver.o" "$WORK_DIR/bin/ucr_driver" >>"$ucr_boot_log" 2>&1 \
  && run_strict_timed "$WORK_DIR/bin/ucr_driver" >>"$ucr_boot_log" 2>&1; then
  BOOTSTRAP_UCR_OK=1
else
  TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
  TOTAL_REPROS=$((TOTAL_REPROS + 1))
  mkdir -p "$OUT_DIR/reproducers/repro_bootstrap_unified_corpus_runner"
  cp "$ucr_boot_log" "$OUT_DIR/reproducers/repro_bootstrap_unified_corpus_runner/stderr.log" 2>/dev/null || true
  cp "$WORK_DIR/ucr_driver.zed" "$OUT_DIR/reproducers/repro_bootstrap_unified_corpus_runner/original.zed"
  echo "bootstrapped-self-fuzz: ERROR: failed to bootstrap/run unified_corpus_runner.zed (see $OUT_DIR/reproducers/repro_bootstrap_unified_corpus_runner/)" >&2
fi

# ==============================================================================
# Stage 2: Parallel Multi-Core Fuzz Shards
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

if [ "$BOOTSTRAP_FUZZ_CLI_OK" -eq 1 ]; then
  echo "==> Stage 2: Launching $ACTIVE_JOBS parallel fuzzing shard(s) ($ITERS total iterations, seed=$SEED)..."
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
    TOTAL_FAILURES=$((TOTAL_FAILURES + SH_FAILURES))
    TOTAL_REPROS=$((TOTAL_REPROS + SH_REPROS))
  done

  if [ "$shard_wait_rc" -ne 0 ] && [ "$TOTAL_FAILURES" -eq 0 ]; then
    TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
  fi
fi

# Fail closed if zero programs were actually checked.
if [ "$TOTAL_CHECKED" -eq 0 ]; then
  TOTAL_FAILURES=$((TOTAL_FAILURES + 1))
fi

cat >"$OUT_DIR/summary.txt" <<EOF
zedc=$ZEDC
libzed_dir=$LIBZED_DIR
shards=$ACTIVE_JOBS
iters=$ITERS
seed=$SEED
wasm_target=$WASM_TARGET
dialect_dot_acc=$DIALECT_DOT_ACC
dialect_forbid_ctrl_semi=$DIALECT_FORBID_CTRL_SEMI
bootstrap_fuzz_cli_ok=$BOOTSTRAP_FUZZ_CLI_OK
bootstrap_ucr_ok=$BOOTSTRAP_UCR_OK
cli_oracle_ok=$TOTAL_CLI_ORACLE_OK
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

if [ "$TOTAL_FAILURES" -ne 0 ] || [ "$BOOTSTRAP_FUZZ_CLI_OK" -ne 1 ] || [ "$BOOTSTRAP_UCR_OK" -ne 1 ]; then
  echo "BOOTSTRAPPED_SELF_FUZZ_FAIL (failures=$TOTAL_FAILURES, reproducers=$OUT_DIR/reproducers)" >&2
  exit 1
fi

echo "BOOTSTRAPPED_SELF_FUZZ_PASS (shards=$ACTIVE_JOBS, iters=$ITERS, checked=$TOTAL_CHECKED, native_ok=$TOTAL_NATIVE_EXEC_OK, diff_parity=$TOTAL_DIFF_PARITY_OK, wasm_ok=$TOTAL_WASM_EMITTED_OK, neg_checked=$TOTAL_NEG_CHECKED, failures=0)"
exit 0
