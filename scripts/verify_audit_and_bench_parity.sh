#!/usr/bin/env bash
# Deterministic parallel checker for:
#   1. `benchmarks/c_vs_zed/` bit-exact C99-vs-Zed stdout parity & strict zero-leak verification
#      (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`), and
#   2. `verify/lean/` zero-trust Lean 4 formal proof verification (`--trust=0`, `baseline.lock`,
#      forbidden-token scan, `leanchecker` kernel replay, and external `.olean` axiom audit).
#
# Usage:
#   ZEDC=/tmp/stage2_latest scripts/verify_audit_and_bench_parity.sh [OPTIONS]
#   scripts/verify_audit_and_bench_parity.sh --bench-only --compiler /tmp/stage2_latest --only astar_grid
#   scripts/verify_audit_and_bench_parity.sh --lean-only --shard 1/16 --jobs 8
#   scripts/verify_audit_and_bench_parity.sh --list-counts
#   scripts/verify_audit_and_bench_parity.sh --self-test
#
# Options:
#   --bench-only            Run only `benchmarks/c_vs_zed/` bit-exact parity checks
#   --lean-only             Run only `verify/lean/` zero-trust Lean 4 proof checks
#   --list-counts           Print exact discovered benchmark-pair and Lean-proof counts
#   --compiler <path>       Pure-Zed compiler binary (or set ZEDC=<path>; required for benchmarks)
#   --zedc <path>           Alias for --compiler <path>
#   --cc <path>              C99 compiler for C references (and optional legacy shims; default: gcc/clang/cc)
#   --pure-rt-archive <path> Prebuilt pure-Zed libzed_rt_pure.a (default: auto-probed or staged)
#   --pure-start-obj <path>  Prebuilt pure-Zed CRT-free zed_start.o (default: auto-probed or staged)
#   --ld <path>              Pure static ELF linker for Zed benchmarks (default: ld.lld or ld)
#   --zero-c-shim            DEFAULT: link Zed benchmarks against pure-Zed libzed_rt_pure.a + zed_start.o
#   --legacy-c-shim          Explicitly opt in to legacy rt_shim.c linking while present on disk
#   --rt-shim <path>         Optional explicit legacy/mock rt_shim.o object (opts out of default pure-Zed RT)
#   --main-shim <path>       Optional explicit legacy/mock main_shim.o object (opts out of default pure-Zed RT)
#   --bench-dir <dir>       Override benchmark root directory (default: benchmarks/c_vs_zed)
#   --lean-dir <dir>        Override Lean proof root directory (default: verify/lean)
#   --only <pattern>        Filter benchmark keys or Lean proof paths by glob/substring (repeatable)
#   --shard <K/N>           Deterministic contiguous shard K of N (1 <= K <= N)
#   --scale <1x|8x|both>    Benchmark scale(s) to verify bit-exact parity on (default: 1x)
#   --no-strict             Skip strict ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 pass
#   --jobs <J>              Parallel worker count (default: nproc, capped at 16)
#   --timeout <secs>        Per-item timeout in seconds (default: 60)
#   --json-out <path>       Write machine-readable JSON verification summary
#   --self-test             Run fail-closed positive & negative self-tests
#   -h, --help              Show this help text
set -euo pipefail
export LC_ALL=C

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/.." && pwd)"
CALLER_PWD="$(pwd)"

BENCH_DIR="$REPO_ROOT/benchmarks/c_vs_zed"
LEAN_DIR="$REPO_ROOT/verify/lean"
LEAN_CHECKER_SCRIPT="$REPO_ROOT/scripts/check_lean_proofs.sh"
BUILD_RELEASE_SCRIPT="$REPO_ROOT/scripts/build_pure_zed_release.sh"
RT_SHIM_C="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"

COMPILER="${ZEDC:-}"
CC_BIN="${CC:-}"
LD_BIN="${ZED_LD:-}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
RT_SHIM_OBJ="${RT_SHIM_O:-}"
MAIN_SHIM_OBJ="${MAIN_SHIM_O:-}"
EXPLICIT_ZERO_C_SHIM=0
MODE_LEGACY_C_SHIM=0
USE_PURE_RT=1
RUN_BENCH=1
RUN_LEAN=1
MODE_LIST_COUNTS=0
MODE_SELF_TEST=0
STRICT_ZERO_LEAK=1
SCALE_MODE="1x"
SHARD_INDEX="0"
SHARD_TOTAL="0"
SHARD_SPEC=""
TIMEOUT_SECS="${PARITY_TIMEOUT:-60}"
JSON_OUT=""
DEFAULT_JOBS="$(nproc 2>/dev/null || echo 4)"
if [ "$DEFAULT_JOBS" -gt 16 ]; then
  DEFAULT_JOBS=16
fi
JOBS="${JOBS:-$DEFAULT_JOBS}"
declare -a ONLY_FILTERS=()

TMP_DIR=""
cleanup() {
  if [ -n "${TMP_DIR:-}" ] && [ -d "$TMP_DIR" ]; then
    rm -rf --one-file-system --preserve-root=all "$TMP_DIR"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

die() {
  printf 'verify-audit-bench-parity: ERROR: %s\n' "$*" >&2
  exit 1
}

usage() {
  sed -n '2,40p' "$0" | sed 's/^# \{0,1\}//'
}

resolve_path() {
  local p="$1"
  case "$p" in
    /*) printf '%s\n' "$p" ;;
    *)
      if [ -e "$CALLER_PWD/$p" ]; then
        printf '%s/%s\n' "$CALLER_PWD" "$p"
      elif [ -e "$REPO_ROOT/$p" ]; then
        printf '%s/%s\n' "$REPO_ROOT" "$p"
      else
        printf '%s/%s\n' "$CALLER_PWD" "$p"
      fi
      ;;
  esac
}

validate_positive_int() {
  local flag="$1"
  local val="$2"
  [[ "$val" =~ ^[1-9][0-9]*$ ]] || die "${flag} must be a positive integer, got: ${val}"
}

validate_shard_spec() {
  local spec="$1"
  if ! [[ "$spec" =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]]; then
    die "--shard must be K/N with positive integers 1 <= K <= N, got: ${spec}"
  fi
  local k="${BASH_REMATCH[1]}"
  local n="${BASH_REMATCH[2]}"
  if [ "$k" -lt 1 ] || [ "$k" -gt "$n" ]; then
    die "--shard index K must satisfy 1 <= K <= N, got: ${spec}"
  fi
  SHARD_INDEX="$k"
  SHARD_TOTAL="$n"
  SHARD_SPEC="${k}/${n}"
}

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

require_compiler() {
  [ -n "$COMPILER" ] || die "--compiler <path> (or ZEDC=<path>) is required for benchmark parity (refusing silent fallback)"
  if [[ "$COMPILER" != /* ]]; then
    if [ -e "$CALLER_PWD/$COMPILER" ]; then
      COMPILER="$CALLER_PWD/$COMPILER"
    elif [ -e "$REPO_ROOT/$COMPILER" ]; then
      COMPILER="$REPO_ROOT/$COMPILER"
    elif command -v "$COMPILER" >/dev/null 2>&1; then
      COMPILER="$(command -v "$COMPILER")"
    fi
  fi
  [ -x "$COMPILER" ] || die "compiler binary not found or not executable: $COMPILER"
}

ensure_shims() {
  local work_dir="$1"
  if [ "$USE_PURE_RT" -eq 1 ]; then
    resolve_ld
    if [ -z "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ] && [ -n "$COMPILER" ]; then
      local sib_rt
      sib_rt="$(cd "$(dirname "$COMPILER")/.." 2>/dev/null && pwd)/lib/zed/rt"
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
        --stage-dir "$work_dir/pure_rt_stage" \
        --compiler "$COMPILER"
      PURE_RT_ARCHIVE="$work_dir/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
      PURE_START_OBJ="$work_dir/pure_rt_stage/lib/zed/rt/zed_start.o"
    fi
    [ -s "$PURE_RT_ARCHIVE" ] || die "missing pure-Zed runtime archive: $PURE_RT_ARCHIVE"
    [ -s "$PURE_START_OBJ" ] || die "missing pure-Zed startup object: $PURE_START_OBJ"
    return 0
  fi

  if [ -n "$RT_SHIM_OBJ" ] && [ -f "$RT_SHIM_OBJ" ]; then
    :
  elif [ -n "$RT_SHIM_OBJ" ]; then
    die "RT_SHIM_OBJ not found: $RT_SHIM_OBJ"
  else
    [ -f "$RT_SHIM_C" ] || die "legacy --legacy-c-shim requested, but missing runtime shim source: $RT_SHIM_C (omit --legacy-c-shim to use default pure-Zed libzed_rt_pure.a + zed_start.o)"
    "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$RT_SHIM_C" -o "$work_dir/rt_shim.o"
    RT_SHIM_OBJ="$work_dir/rt_shim.o"
  fi

  if [ -n "$MAIN_SHIM_OBJ" ] && [ -f "$MAIN_SHIM_OBJ" ]; then
    :
  elif [ -n "$MAIN_SHIM_OBJ" ]; then
    die "MAIN_SHIM_OBJ not found: $MAIN_SHIM_OBJ"
  else
    local main_c="$work_dir/main_shim.c"
    cat >"$main_c" <<'EOF'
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
    "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$main_c" -o "$work_dir/main_shim.o"
    MAIN_SHIM_OBJ="$work_dir/main_shim.o"
  fi
}

discover_counts() {
  [ -d "$BENCH_DIR" ] || die "benchmark directory not found: $BENCH_DIR"
  [ -d "$LEAN_DIR" ] || die "Lean verification directory not found: $LEAN_DIR"
  python3 - "$BENCH_DIR" "$LEAN_DIR" <<'PYCNT'
import os, sys

bench_dir, lean_dir = sys.argv[1], sys.argv[2]

def discover_benches(root):
    pairs = []
    seen = set()
    for dp, _dn, fns in os.walk(root):
        if any(part.startswith(".") for part in os.path.relpath(dp, root).split(os.sep) if part != "."):
            continue
        # Special layout: <dir>/c/main.c + <dir>/zed/main.zed
        c_sub = os.path.join(dp, "c", "main.c")
        z_sub = os.path.join(dp, "zed", "main.zed")
        if os.path.isfile(c_sub) and os.path.isfile(z_sub):
            rel = os.path.relpath(c_sub, root).replace(os.sep, "/")[:-2]
            if rel not in seen:
                seen.add(rel)
                pairs.append(rel)
        for fn in sorted(fns):
            if not fn.endswith(".c") or fn.startswith(".") or fn == "zed_entry.c":
                continue
            stem = fn[:-2]
            z_f = os.path.join(dp, f"{stem}.zed")
            if os.path.isfile(z_f):
                rel = os.path.relpath(os.path.join(dp, fn), root).replace(os.sep, "/")[:-2]
                if rel not in seen:
                    seen.add(rel)
                    pairs.append(rel)
    return sorted(pairs)

benches = discover_benches(bench_dir)
leans = []
for dp, _dn, fns in os.walk(lean_dir):
    for fn in fns:
        if fn.endswith(".lean"):
            leans.append(os.path.relpath(os.path.join(dp, fn), lean_dir).replace(os.sep, "/"))
leans.sort()

if not benches:
    print(f"ERROR: discovered 0 paired C/Zed benchmarks under {bench_dir}", file=sys.stderr)
    sys.exit(1)
if not leans:
    print(f"ERROR: discovered 0 Lean proof files under {lean_dir}", file=sys.stderr)
    sys.exit(1)

print(f"BENCHMARK_C_VS_ZED_PAIRS={len(benches)}")
print(f"VERIFY_LEAN_PROOF_FILES={len(leans)}")
PYCNT
}

run_bench_parity() {
  local work_dir="$1"
  local bench_json="$2"
  [ -d "$BENCH_DIR" ] || die "benchmark directory not found: $BENCH_DIR"
  require_compiler
  resolve_cc
  ensure_shims "$work_dir"

  local filters_file="$work_dir/bench_filters.txt"
  : >"$filters_file"
  local pat
  for pat in "${ONLY_FILTERS[@]}"; do
    printf '%s\n' "$pat" >>"$filters_file"
  done

  python3 - \
    "$BENCH_DIR" \
    "$COMPILER" \
    "$CC_BIN" \
    "$RT_SHIM_OBJ" \
    "$MAIN_SHIM_OBJ" \
    "$work_dir" \
    "$filters_file" \
    "$SHARD_INDEX" \
    "$SHARD_TOTAL" \
    "$SCALE_MODE" \
    "$STRICT_ZERO_LEAK" \
    "$JOBS" \
    "$TIMEOUT_SECS" \
    "$bench_json" \
    "$USE_PURE_RT" \
    "$LD_BIN" \
    "$PURE_RT_ARCHIVE" \
    "$PURE_START_OBJ" <<'PYBENCH'
import concurrent.futures
import fnmatch
import hashlib
import json
import os
import platform
import shlex
import shutil
import subprocess
import sys

(
    bench_dir,
    compiler,
    cc_bin,
    rt_shim_o,
    main_shim_o,
    work_dir,
    filters_file,
    shard_index_s,
    shard_total_s,
    scale_mode,
    strict_s,
    jobs_s,
    timeout_s,
    json_out,
    use_pure_rt_s,
    ld_bin,
    pure_rt_archive,
    pure_start_obj,
) = sys.argv[1:19]

use_pure_rt = use_pure_rt_s == "1"

shard_index = int(shard_index_s)
shard_total = int(shard_total_s)
strict_zero_leak = strict_s == "1"
jobs = max(1, int(jobs_s))
timeout_secs = max(1, int(timeout_s))
timeout_bin = shutil.which("timeout") or shutil.which("gtimeout")
is_linux = platform.system() == "Linux"

filters = [ln.strip() for ln in open(filters_file, encoding="utf-8") if ln.strip()]

def matches_filter(key, short_name):
    if not filters:
        return True
    for pat in filters:
        if fnmatch.fnmatch(key, pat) or fnmatch.fnmatch(short_name, pat) or pat in key:
            return True
    return False

def find_conf(entry_dir, stem):
    for cand in (
        os.path.join(entry_dir, f"{stem}.conf"),
        os.path.join(entry_dir, "scale.conf"),
        os.path.join(entry_dir, "bench.conf"),
    ):
        if os.path.isfile(cand):
            return cand
    return ""

def load_conf(conf_path):
    cfg = {"SCALE_1X": "1", "SCALE_8X": "8", "EXTRA_CFLAGS": "", "EXTRA_ZED_FLAGS": ""}
    if not conf_path or not os.path.isfile(conf_path):
        return cfg
    with open(conf_path, encoding="utf-8", errors="replace") as fh:
        for raw in fh:
            line = raw.split("#", 1)[0].strip()
            if not line or "=" not in line:
                continue
            k, v = line.split("=", 1)
            k = k.strip()
            v = v.strip().strip('"').strip("'")
            if k in cfg:
                cfg[k] = v
    return cfg

def discover_benches(root):
    items = []
    seen = set()
    for dp, _dn, fns in os.walk(root):
        if any(part.startswith(".") for part in os.path.relpath(dp, root).split(os.sep) if part != "."):
            continue
        c_sub = os.path.join(dp, "c", "main.c")
        z_sub = os.path.join(dp, "zed", "main.zed")
        if os.path.isfile(c_sub) and os.path.isfile(z_sub):
            key = os.path.relpath(c_sub, root).replace(os.sep, "/")[:-2]
            short = os.path.basename(dp)
            if key not in seen and matches_filter(key, short):
                seen.add(key)
                items.append((key, c_sub, z_sub, find_conf(dp, short)))
        for fn in sorted(fns):
            if not fn.endswith(".c") or fn.startswith(".") or fn == "zed_entry.c":
                continue
            stem = fn[:-2]
            z_f = os.path.join(dp, f"{stem}.zed")
            if os.path.isfile(z_f):
                c_f = os.path.join(dp, fn)
                key = os.path.relpath(c_f, root).replace(os.sep, "/")[:-2]
                if key not in seen and matches_filter(key, stem):
                    seen.add(key)
                    items.append((key, c_f, z_f, find_conf(dp, stem)))
    items.sort(key=lambda t: t[0])
    return items

all_items = discover_benches(bench_dir)
if not all_items:
    print(f"ERROR: fail-closed: 0 paired C/Zed benchmarks matched in {bench_dir}", file=sys.stderr)
    sys.exit(1)

if shard_total > 0:
    m = len(all_items)
    s_start = ((shard_index - 1) * m) // shard_total
    s_end = (shard_index * m) // shard_total
    selected = all_items[s_start:s_end]
    if not selected:
        print(f"ERROR: fail-closed: benchmark --shard {shard_index}/{shard_total} selected 0 of {m} pairs", file=sys.stderr)
        sys.exit(1)
    print(f"[bench-parity] shard={shard_index}/{shard_total} selected={len(selected)} total_discovered={m} scale={scale_mode} jobs={jobs}")
else:
    selected = all_items
    print(f"[bench-parity] selected={len(selected)} total_discovered={len(all_items)} scale={scale_mode} jobs={jobs}")

def run_cmd_bytes(cmd, env=None):
    if timeout_bin:
        full_cmd = [timeout_bin, "--kill-after=5", str(timeout_secs)] + cmd
        p = subprocess.run(full_cmd, capture_output=True, env=env)
        return p.returncode, p.stdout, p.stderr
    try:
        p = subprocess.run(cmd, capture_output=True, env=env, timeout=timeout_secs)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as exc:
        return 124, exc.stdout or b"", exc.stderr or b""

def detect_emit_mode():
    psrc = os.path.join(work_dir, "_bench_emit_probe.zed")
    pobj = os.path.join(work_dir, "_bench_emit_probe.o")
    with open(psrc, "w", encoding="utf-8") as fh:
        fh.write("PortCaps = [];\nmain() -> int = 0;\n")
    try:
        rc, _, _ = run_cmd_bytes([compiler, "emit-obj", psrc, pobj])
        if rc == 0 and os.path.isfile(pobj) and os.path.getsize(pobj) > 0:
            return "emit-obj"
        if os.path.exists(pobj):
            os.unlink(pobj)
        rc, _, _ = run_cmd_bytes([compiler, "build", "--emit-obj", psrc, "-o", pobj])
        if rc == 0 and os.path.isfile(pobj) and os.path.getsize(pobj) > 0:
            return "build-emit-obj"
        return "emit-obj"
    finally:
        for p in (psrc, pobj):
            if os.path.exists(p):
                os.unlink(p)

emit_mode = detect_emit_mode()

def check_one_bench(args):
    idx, key, c_src, z_src, conf_path = args
    cfg = load_conf(conf_path)
    c_bin = os.path.join(work_dir, f"b_{idx}_c")
    z_obj = os.path.join(work_dir, f"b_{idx}_z.o")
    z_bin = os.path.join(work_dir, f"b_{idx}_z")
    scales = []
    if scale_mode in ("1x", "both"):
        scales.append(("1x", cfg["SCALE_1X"]))
    if scale_mode in ("8x", "both"):
        scales.append(("8x", cfg["SCALE_8X"]))
    try:
        extra_cflags = shlex.split(cfg["EXTRA_CFLAGS"]) if cfg["EXTRA_CFLAGS"] else []
        c_cmd = [cc_bin, "-std=c99", "-O3"] + extra_cflags + [c_src, "-o", c_bin, "-lm"]
        rc, out, err = run_cmd_bytes(c_cmd)
        if rc != 0:
            return {"key": key, "status": "C_COMPILE_FAIL", "detail": (out + err).decode("utf-8", "replace")[:240]}

        if emit_mode == "build-emit-obj":
            z_cmd = [compiler, "build", "--emit-obj", z_src, "-o", z_obj]
        else:
            z_cmd = [compiler, "emit-obj", z_src, z_obj]
        rc, out, err = run_cmd_bytes(z_cmd)
        if rc != 0 or not os.path.isfile(z_obj) or os.path.getsize(z_obj) == 0:
            return {"key": key, "status": "ZED_EMIT_FAIL", "detail": (out + err).decode("utf-8", "replace")[:240]}

        if use_pure_rt:
            link_cmd = [
                ld_bin,
                "-static",
                "-nostdlib",
                "--build-id=none",
                "-e",
                "_start",
                pure_start_obj,
                z_obj,
                "--start-group",
                pure_rt_archive,
                "--end-group",
                "-o",
                z_bin,
            ]
        else:
            link_cmd = [cc_bin, "-O2", "-fno-strict-aliasing"]
            if is_linux:
                link_cmd.append("-no-pie")
            link_cmd.extend([main_shim_o, rt_shim_o, z_obj, "-o", z_bin])
            if is_linux:
                link_cmd.extend(["-lpthread", "-ldl", "-lm"])
        rc, out, err = run_cmd_bytes(link_cmd)
        if rc != 0:
            return {"key": key, "status": "ZED_LINK_FAIL", "detail": (out + err).decode("utf-8", "replace")[:240]}
        if use_pure_rt:
            os.chmod(z_bin, 0o755)

        scale_hashes = {}
        for s_lbl, s_arg in scales:
            arg_list = shlex.split(s_arg) if s_arg else []
            rc_c, out_c, err_c = run_cmd_bytes([c_bin] + arg_list)
            if rc_c != 0:
                return {"key": key, "status": "C_RUN_FAIL", "detail": f"scale={s_lbl} rc={rc_c} {err_c.decode('utf-8','replace')[:180]}"}
            rc_z, out_z, err_z = run_cmd_bytes([z_bin] + arg_list)
            if rc_z != 0:
                return {"key": key, "status": "ZED_RUN_FAIL", "detail": f"scale={s_lbl} rc={rc_z} {err_z.decode('utf-8','replace')[:180]}"}
            sha_c = hashlib.sha256(out_c).hexdigest()
            sha_z = hashlib.sha256(out_z).hexdigest()
            if out_c != out_z:
                return {
                    "key": key,
                    "status": "PARITY_MISMATCH",
                    "detail": f"scale={s_lbl} c_sha256={sha_c[:16]} zed_sha256={sha_z[:16]} c={out_c[:80]!r} zed={out_z[:80]!r}",
                }
            if strict_zero_leak:
                s_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
                rc_s, out_s, err_s = run_cmd_bytes([z_bin] + arg_list, env=s_env)
                if rc_s != 0:
                    return {
                        "key": key,
                        "status": "STRICT_LEAK_FAIL",
                        "detail": f"scale={s_lbl} strict_rc={rc_s} {err_s.decode('utf-8','replace')[:180]}",
                    }
                if out_s != out_c:
                    return {
                        "key": key,
                        "status": "STRICT_PARITY_MISMATCH",
                        "detail": f"scale={s_lbl} strict stdout diverged from C reference",
                    }
            scale_hashes[s_lbl] = sha_z
        return {"key": key, "status": "PASS", "sha256": scale_hashes}
    finally:
        for p in (c_bin, z_obj, z_bin):
            try:
                if os.path.exists(p):
                    os.unlink(p)
            except OSError:
                pass

work_args = [(i, k, c, z, cf) for i, (k, c, z, cf) in enumerate(selected)]
results = []
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
    for res in ex.map(check_one_bench, work_args):
        results.append(res)

results.sort(key=lambda r: r["key"])
passed = [r for r in results if r["status"] == "PASS"]
failed = [r for r in results if r["status"] != "PASS"]

for r in failed[:50]:
    print(f"FAIL [{r['status']}] {r['key']}: {r.get('detail', '')}", file=sys.stderr)

summary = {
    "discovered": len(all_items),
    "selected": len(selected),
    "passed": len(passed),
    "failed": len(failed),
    "scale": scale_mode,
    "strict_zero_leak": strict_zero_leak,
    "shard": f"{shard_index}/{shard_total}" if shard_total > 0 else None,
    "results": results,
}
with open(json_out, "w", encoding="utf-8") as jf:
    json.dump(summary, jf, indent=2)
    jf.write("\n")

shard_sfx = f" shard={shard_index}/{shard_total}" if shard_total > 0 else ""
print(
    f"BENCH_PARITY_SUMMARY: discovered={len(all_items)} selected={len(selected)} "
    f"passed={len(passed)} failed={len(failed)} scale={scale_mode} "
    f"strict_zero_leak={1 if strict_zero_leak else 0}{shard_sfx}"
)
if failed or not passed:
    sys.exit(1)
PYBENCH
}

run_lean_proofs() {
  local work_dir="$1"
  local lean_json="$2"
  [ -d "$LEAN_DIR" ] || die "Lean directory not found: $LEAN_DIR"
  [ -x "$LEAN_CHECKER_SCRIPT" ] || [ -f "$LEAN_CHECKER_SCRIPT" ] || die "missing Lean checker script: $LEAN_CHECKER_SCRIPT"

  local filters_file="$work_dir/lean_filters.txt"
  local selected_file="$work_dir/lean_selected.txt"
  : >"$filters_file"
  local pat
  for pat in "${ONLY_FILTERS[@]}"; do
    printf '%s\n' "$pat" >>"$filters_file"
  done

  python3 - "$LEAN_DIR" "$filters_file" "$SHARD_INDEX" "$SHARD_TOTAL" "$selected_file" "$lean_json" <<'PYLEAN'
import fnmatch, json, os, sys

lean_dir, filters_file, shard_idx_s, shard_tot_s, out_list, json_out = sys.argv[1:7]
shard_idx = int(shard_idx_s)
shard_tot = int(shard_tot_s)
filters = [ln.strip() for ln in open(filters_file, encoding="utf-8") if ln.strip()]

all_lean = []
for dp, _dn, fns in os.walk(lean_dir):
    for fn in fns:
        if fn.endswith(".lean"):
            full = os.path.join(dp, fn)
            rel = os.path.relpath(full, lean_dir).replace(os.sep, "/")
            all_lean.append((rel, full))
all_lean.sort(key=lambda t: t[0])

if filters:
    matched = [
        (rel, full) for rel, full in all_lean
        if any(fnmatch.fnmatch(rel, p) or fnmatch.fnmatch(os.path.basename(rel), p) or p in rel for p in filters)
    ]
else:
    matched = all_lean

if not matched:
    print(f"ERROR: fail-closed: 0 Lean proof files matched under {lean_dir}", file=sys.stderr)
    sys.exit(1)

if shard_tot > 0:
    m = len(matched)
    s_start = ((shard_idx - 1) * m) // shard_tot
    s_end = (shard_idx * m) // shard_tot
    selected = matched[s_start:s_end]
    if not selected:
        print(f"ERROR: fail-closed: Lean --shard {shard_idx}/{shard_tot} selected 0 of {m} proofs", file=sys.stderr)
        sys.exit(1)
    print(f"[lean-zero-trust] shard={shard_idx}/{shard_tot} selected={len(selected)} total_discovered={len(all_lean)}")
else:
    selected = matched
    print(f"[lean-zero-trust] selected={len(selected)} total_discovered={len(all_lean)}")

with open(out_list, "w", encoding="utf-8") as fh:
    for _rel, full in selected:
        fh.write(full + "\n")

meta = {
    "discovered": len(all_lean),
    "selected": len(selected),
    "shard": f"{shard_idx}/{shard_tot}" if shard_tot > 0 else None,
    "files": [rel for rel, _ in selected],
}
with open(json_out, "w", encoding="utf-8") as jf:
    json.dump(meta, jf, indent=2)
    jf.write("\n")
PYLEAN

  local -a proof_files=()
  while IFS= read -r pf; do
    [ -n "$pf" ] || continue
    proof_files+=("$pf")
  done <"$selected_file"
  [ "${#proof_files[@]}" -gt 0 ] || die "fail-closed: 0 Lean proof files selected"

  # Always verify baseline.lock upfront, then run full zero-trust check (--strict-axioms, --trust=0,
  # leanchecker kernel replay, external .olean axiom audit) in parallel across selected proofs.
  bash "$LEAN_CHECKER_SCRIPT" --check-baseline-lock
  LEAN_JOBS="$JOBS" bash "$LEAN_CHECKER_SCRIPT" --strict-axioms "${proof_files[@]}"
  local shard_sfx=""
  [ -n "$SHARD_SPEC" ] && shard_sfx=" shard=${SHARD_SPEC}"
  printf 'LEAN_PROOF_SUMMARY: selected=%d status=PASS trust=0 strict_axioms=1%s\n' "${#proof_files[@]}" "$shard_sfx"
}

run_self_test() {
  resolve_cc
  TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/verify_audit_bench_selftest.XXXXXX")"

  # 1. Invalid --shard specs MUST fail closed
  for bad_sh in "0/4" "5/4" "1/0" "bad"; do
    if bash "$0" --list-counts --shard "$bad_sh" >/dev/null 2>&1; then
      die "self-test failed: invalid --shard '${bad_sh}' did not fail closed"
    fi
  done

  # 2. Missing compiler without ZEDC MUST fail closed for --bench-only
  if env -u ZEDC bash "$0" --bench-only --only astar_grid >/dev/null 2>&1; then
    die "self-test failed: --bench-only without --compiler/ZEDC did not fail closed"
  fi

  # 3. Live repo discovery counts MUST find >600 benchmark pairs and >100 Lean proofs
  local cnt_out
  cnt_out="$(bash "$0" --list-counts)"
  python3 - "$cnt_out" <<'PYST'
import re, sys
txt = sys.argv[1]
mb = re.search(r'BENCHMARK_C_VS_ZED_PAIRS=(\d+)', txt)
ml = re.search(r'VERIFY_LEAN_PROOF_FILES=(\d+)', txt)
assert mb and int(mb.group(1)) >= 600, f"expected >=600 bench pairs, got: {txt}"
assert ml and int(ml.group(1)) >= 100, f"expected >=100 lean proofs, got: {txt}"
PYST

  # 4. Synthetic benchmark parity positive + mismatch + strict-leak negative controls
  local mock_bdir="$TMP_DIR/mock_benches"
  mkdir -p "$mock_bdir/ok_bench" "$mock_bdir/mismatch_bench" "$mock_bdir/leak_bench"
  cat >"$mock_bdir/ok_bench/ok_bench.c" <<'EOF'
#include <stdio.h>
int main(int argc, char **argv) { printf("ok:%s\n", argc > 1 ? argv[1] : "1"); return 0; }
EOF
  printf '// MOCK_OUT:ok\nmain() -> int = 0;\n' >"$mock_bdir/ok_bench/ok_bench.zed"

  cat >"$mock_bdir/mismatch_bench/mismatch_bench.c" <<'EOF'
#include <stdio.h>
int main(void) { printf("expected_c_bytes\n"); return 0; }
EOF
  printf '// MOCK_OUT:wrong\nmain() -> int = 0;\n' >"$mock_bdir/mismatch_bench/mismatch_bench.zed"

  cat >"$mock_bdir/leak_bench/leak_bench.c" <<'EOF'
#include <stdio.h>
int main(void) { printf("clean_out\n"); return 0; }
EOF
  printf '// MOCK_OUT:leak\nmain() -> int = 0;\n' >"$mock_bdir/leak_bench/leak_bench.zed"

  local mock_rt_c="$TMP_DIR/mock_rt.c"
  local mock_main_c="$TMP_DIR/mock_main.c"
  printf 'static int g_argc; static char **g_argv;\nvoid s1_init_argv(int a, char **v) { g_argc = a; g_argv = v; }\nconst char *s1_get_arg1(void) { return g_argc > 1 ? g_argv[1] : "1"; }\n' >"$mock_rt_c"
  printf '#include <stdint.h>\nextern void s1_init_argv(int, char **);\nextern int64_t zed_main(int64_t);\nint main(int a, char **v) { s1_init_argv(a, v); return (int)zed_main(0); }\n' >"$mock_main_c"
  "$CC_BIN" -O2 -c "$mock_rt_c" -o "$TMP_DIR/mock_rt.o"
  "$CC_BIN" -O2 -c "$mock_main_c" -o "$TMP_DIR/mock_main.o"

  local mock_cc="$TMP_DIR/mock_zedc.sh"
  cat >"$mock_cc" <<EOF
#!/usr/bin/env bash
set -euo pipefail
cmd="\$1"; shift
if [ "\$cmd" = "emit-obj" ]; then
  src="\$1"; out="\$2"; tmpc="\${out}.c"
  if grep -q 'MOCK_OUT:wrong' "\$src"; then
    cat >"\$tmpc" <<'CEOF'
#include <stdint.h>
#include <stdio.h>
int64_t zed_main(int64_t m) { (void)m; printf("diverged_zed_bytes\n"); return 0; }
CEOF
  elif grep -q 'MOCK_OUT:leak' "\$src"; then
    cat >"\$tmpc" <<'CEOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int64_t zed_main(int64_t m) {
  (void)m;
  const char *a = getenv("ZED_S1_VERIFY_LIVE_ZERO");
  const char *b = getenv("ZED_RT_STRICT");
  if (a && b && strcmp(a, "1") == 0 && strcmp(b, "1") == 0) return 86;
  printf("clean_out\n");
  return 0;
}
CEOF
  else
    cat >"\$tmpc" <<'CEOF'
#include <stdint.h>
#include <stdio.h>
extern const char *s1_get_arg1(void);
int64_t zed_main(int64_t m) { (void)m; printf("ok:%s\n", s1_get_arg1()); return 0; }
CEOF
  fi
  "$CC_BIN" -O2 -c "\$tmpc" -o "\$out"
  rm -f "\$tmpc"
  exit 0
fi
exit 2
EOF
  chmod +x "$mock_cc"

  # 4a. Bit-exact pass + strict zero-leak + both scales + JSON out
  local st_json="$TMP_DIR/st_ok.json"
  bash "$0" --bench-only --bench-dir "$mock_bdir" --only ok_bench --scale both \
    --compiler "$mock_cc" --cc "$CC_BIN" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" \
    --json-out "$st_json" >/dev/null
  python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["schema"]=="zed.audit_bench_parity.v1" and d["benchmarks"]["passed"]==1 and d["benchmarks"]["failed"]==0' "$st_json"

  # 4b. Bit-exact stdout mismatch MUST fail closed
  local mis_out=""
  if mis_out="$(bash "$0" --bench-only --bench-dir "$mock_bdir" --only mismatch_bench \
    --compiler "$mock_cc" --cc "$CC_BIN" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" 2>&1)"; then
    die "self-test failed: stdout PARITY_MISMATCH did not fail closed"
  fi
  printf '%s\n' "$mis_out" | grep -q 'PARITY_MISMATCH' || die "self-test failed: missing PARITY_MISMATCH diagnostic: $mis_out"

  # 4c. Strict zero-leak failure MUST fail closed
  local lk_out=""
  if lk_out="$(bash "$0" --bench-only --bench-dir "$mock_bdir" --only leak_bench \
    --compiler "$mock_cc" --cc "$CC_BIN" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" 2>&1)"; then
    die "self-test failed: STRICT_LEAK_FAIL did not fail closed"
  fi
  printf '%s\n' "$lk_out" | grep -q 'STRICT_LEAK_FAIL' || die "self-test failed: missing STRICT_LEAK_FAIL diagnostic: $lk_out"

  # 4d. Default pure-Zed Zero-C-Shim link path (NO --rt-shim, NO --main-shim, ZERO rt_shim.c!)
  if [ "$(uname -s):$(uname -m)" = "Linux:x86_64" ] && { command -v ld.lld >/dev/null 2>&1 || command -v ld >/dev/null 2>&1; }; then
    local pure_dir="$TMP_DIR/mock_pure_rt"
    mkdir -p "$pure_dir" "$mock_bdir/pure_ok"
    cat >"$mock_bdir/pure_ok/pure_ok.c" <<'EOF'
#include <stdio.h>
int main(void) { printf("pure_zero_c_shim_ok\n"); return 0; }
EOF
    printf '// PURE_OK\nmain() -> int = 0;\n' >"$mock_bdir/pure_ok/pure_ok.zed"
    cat >"$pure_dir/zed_start.c" <<'EOF'
#include <stdint.h>
extern int64_t zed_main(int64_t m);
void _start(void) {
  int64_t rc = zed_main(0);
  long code = (rc == 0) ? 0 : ((rc >= 1 && rc <= 123) ? (long)rc : 123);
  __asm__ volatile("syscall" :: "a"(231L), "D"(code) : "rcx", "r11", "memory");
  __builtin_unreachable();
}
EOF
    printf 'long zed_pure_rt_bench_stub(void) { return 0; }\n' >"$pure_dir/rt_stub.c"
    "$CC_BIN" -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "$pure_dir/zed_start.c" -o "$pure_dir/zed_start.o"
    "$CC_BIN" -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "$pure_dir/rt_stub.c" -o "$pure_dir/rt_stub.o"
    ar rcs "$pure_dir/libzed_rt_pure.a" "$pure_dir/rt_stub.o"
    local mock_pure_cc="$TMP_DIR/mock_pure_zedc.sh"
    cat >"$mock_pure_cc" <<EOF
#!/usr/bin/env bash
set -euo pipefail
cmd="\$1"; shift
if [ "\$cmd" = "emit-obj" ]; then
  src="\$1"; out="\$2"; tmpc="\${out}.c"
  cat >"\$tmpc" <<'CEOF'
#include <stdint.h>
static const char msg[] = "pure_zero_c_shim_ok\n";
int64_t zed_main(int64_t m) {
  (void)m;
  long ret;
  __asm__ volatile("syscall" : "=a"(ret) : "a"(1L), "D"(1L), "S"(msg), "d"(20L) : "rcx", "r11", "memory");
  return 0;
}
CEOF
  "$CC_BIN" -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "\$tmpc" -o "\$out"
  rm -f "\$tmpc"
  exit 0
fi
exit 2
EOF
    chmod +x "$mock_pure_cc"
    bash "$0" --bench-only --bench-dir "$mock_bdir" --only pure_ok \
      --compiler "$mock_pure_cc" \
      --pure-rt-archive "$pure_dir/libzed_rt_pure.a" \
      --pure-start-obj "$pure_dir/zed_start.o" >/dev/null
  fi

  # 5. Live verify/lean/baseline.lock verification
  bash "$LEAN_CHECKER_SCRIPT" --check-baseline-lock >/dev/null

  echo "VERIFY_AUDIT_AND_BENCH_PARITY_SELF_TEST_OK (shard validation + missing-compiler guard + live counts + bit-exact parity + mismatch/leak negative controls + Lean baseline.lock verified)"
}

while [ $# -gt 0 ]; do
  case "$1" in
    --bench-only) RUN_BENCH=1; RUN_LEAN=0; shift ;;
    --lean-only) RUN_BENCH=0; RUN_LEAN=1; shift ;;
    --list-counts) MODE_LIST_COUNTS=1; shift ;;
    --self-test) MODE_SELF_TEST=1; shift ;;
    --compiler|--zedc)
      [ $# -ge 2 ] || die "$1 requires a path"
      COMPILER="$2"; shift 2 ;;
    --compiler=*|--zedc=*)
      COMPILER="${1#*=}"; shift ;;
    --cc)
      [ $# -ge 2 ] || die "--cc requires a compiler"
      CC_BIN="$2"; shift 2 ;;
    --ld)
      [ $# -ge 2 ] || die "--ld requires a linker"
      LD_BIN="$2"; shift 2 ;;
    --pure-rt-archive)
      [ $# -ge 2 ] || die "--pure-rt-archive requires a path"
      PURE_RT_ARCHIVE="$(resolve_path "$2")"; shift 2 ;;
    --pure-start-obj)
      [ $# -ge 2 ] || die "--pure-start-obj requires a path"
      PURE_START_OBJ="$(resolve_path "$2")"; shift 2 ;;
    --zero-c-shim) EXPLICIT_ZERO_C_SHIM=1; shift ;;
    --legacy-c-shim) MODE_LEGACY_C_SHIM=1; shift ;;
    --rt-shim)
      [ $# -ge 2 ] || die "--rt-shim requires a path"
      RT_SHIM_OBJ="$(resolve_path "$2")"; MODE_LEGACY_C_SHIM=1; shift 2 ;;
    --main-shim)
      [ $# -ge 2 ] || die "--main-shim requires a path"
      MAIN_SHIM_OBJ="$(resolve_path "$2")"; MODE_LEGACY_C_SHIM=1; shift 2 ;;
    --bench-dir)
      [ $# -ge 2 ] || die "--bench-dir requires a directory"
      BENCH_DIR="$(resolve_path "$2")"; shift 2 ;;
    --lean-dir)
      [ $# -ge 2 ] || die "--lean-dir requires a directory"
      LEAN_DIR="$(resolve_path "$2")"; shift 2 ;;
    --only)
      [ $# -ge 2 ] || die "--only requires a pattern"
      ONLY_FILTERS+=("$2"); shift 2 ;;
    --only=*)
      ONLY_FILTERS+=("${1#--only=}"); shift ;;
    --shard)
      [ $# -ge 2 ] || die "--shard requires K/N"
      validate_shard_spec "$2"; shift 2 ;;
    --shard=*)
      validate_shard_spec "${1#--shard=}"; shift ;;
    --scale)
      [ $# -ge 2 ] || die "--scale requires 1x|8x|both"
      SCALE_MODE="$2"
      [[ "$SCALE_MODE" == "1x" || "$SCALE_MODE" == "8x" || "$SCALE_MODE" == "both" ]] || die "--scale must be 1x|8x|both"
      shift 2 ;;
    --no-strict) STRICT_ZERO_LEAK=0; shift ;;
    --jobs)
      [ $# -ge 2 ] || die "--jobs requires an integer"
      validate_positive_int "--jobs" "$2"
      JOBS="$2"; shift 2 ;;
    --jobs=*)
      JOBS="${1#--jobs=}"
      validate_positive_int "--jobs" "$JOBS"; shift ;;
    --timeout)
      [ $# -ge 2 ] || die "--timeout requires seconds"
      validate_positive_int "--timeout" "$2"
      TIMEOUT_SECS="$2"; shift 2 ;;
    --json-out)
      [ $# -ge 2 ] || die "--json-out requires a path"
      JSON_OUT="$(resolve_path "$2")"; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) die "unknown option: $1 (use --help)" ;;
  esac
done

if [ -n "$RT_SHIM_OBJ" ] || [ -n "$MAIN_SHIM_OBJ" ]; then
  MODE_LEGACY_C_SHIM=1
fi
if [ "$EXPLICIT_ZERO_C_SHIM" -eq 1 ] && [ "$MODE_LEGACY_C_SHIM" -eq 1 ]; then
  die "--zero-c-shim forbids --legacy-c-shim / --rt-shim / --main-shim"
fi
if [ "$MODE_LEGACY_C_SHIM" -eq 1 ]; then
  USE_PURE_RT=0
fi

if [ "$MODE_SELF_TEST" -eq 1 ]; then
  run_self_test
  exit 0
fi

if [ "$MODE_LIST_COUNTS" -eq 1 ]; then
  discover_counts
  exit 0
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/verify_audit_bench_parity.XXXXXX")"
BENCH_JSON="$TMP_DIR/bench.json"
LEAN_JSON="$TMP_DIR/lean.json"
BENCH_RC=0
LEAN_RC=0

if [ "$RUN_BENCH" -eq 1 ]; then
  run_bench_parity "$TMP_DIR" "$BENCH_JSON" || BENCH_RC=$?
fi
if [ "$RUN_LEAN" -eq 1 ]; then
  run_lean_proofs "$TMP_DIR" "$LEAN_JSON" || LEAN_RC=$?
fi

if [ -n "$JSON_OUT" ]; then
  python3 - "$JSON_OUT" "$BENCH_JSON" "$LEAN_JSON" "$BENCH_RC" "$LEAN_RC" <<'PYOUT'
import json, os, sys
out_p, b_p, l_p, b_rc, l_rc = sys.argv[1:6]
payload = {
    "schema": "zed.audit_bench_parity.v1",
    "benchmarks": json.load(open(b_p)) if os.path.isfile(b_p) else None,
    "lean": json.load(open(l_p)) if os.path.isfile(l_p) else None,
    "bench_rc": int(b_rc),
    "lean_rc": int(l_rc),
}
out_dir = os.path.dirname(out_p)
if out_dir:
    os.makedirs(out_dir, exist_ok=True)
with open(out_p, "w", encoding="utf-8") as fh:
    json.dump(payload, fh, indent=2)
    fh.write("\n")
PYOUT
fi

if [ "$BENCH_RC" -ne 0 ] || [ "$LEAN_RC" -ne 0 ]; then
  exit 1
fi
echo "AUDIT_AND_BENCH_PARITY_OK"
exit 0
