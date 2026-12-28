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
  node - "$BENCH_DIR" "$LEAN_DIR" <<'NODE'
const fs = require("fs");
const path = require("path");

const [, , benchDir, leanDir] = process.argv;
const asciiCmp = (a, b) => (a < b ? -1 : a > b ? 1 : 0);

function isFile(p) {
  try {
    return fs.statSync(p).isFile();
  } catch {
    return false;
  }
}

function walkDirs(root, visit) {
  const stack = [root];
  while (stack.length > 0) {
    const dp = stack.pop();
    let entries;
    try {
      entries = fs.readdirSync(dp, { withFileTypes: true });
    } catch {
      continue;
    }
    const fns = [];
    const subdirs = [];
    for (const ent of entries) {
      if (ent.isDirectory()) subdirs.push(ent.name);
      else fns.push(ent.name);
    }
    visit(dp, subdirs, fns);
    for (let i = subdirs.length - 1; i >= 0; i--) {
      stack.push(path.join(dp, subdirs[i]));
    }
  }
}

function discoverBenches(root) {
  const pairs = [];
  const seen = new Set();
  walkDirs(root, (dp, _dn, fns) => {
    const relDp = path.relative(root, dp);
    if (relDp && relDp !== "." && relDp.split(path.sep).some((part) => part !== "." && part.startsWith("."))) {
      return;
    }
    // Special layout: <dir>/c/main.c + <dir>/zed/main.zed
    const cSub = path.join(dp, "c", "main.c");
    const zSub = path.join(dp, "zed", "main.zed");
    if (isFile(cSub) && isFile(zSub)) {
      const rel = path.relative(root, cSub).split(path.sep).join("/").slice(0, -2);
      if (!seen.has(rel)) {
        seen.add(rel);
        pairs.push(rel);
      }
    }
    for (const fn of [...fns].sort(asciiCmp)) {
      if (!fn.endsWith(".c") || fn.startsWith(".") || fn === "zed_entry.c") continue;
      const stem = fn.slice(0, -2);
      const zF = path.join(dp, `${stem}.zed`);
      if (isFile(zF)) {
        const rel = path.relative(root, path.join(dp, fn)).split(path.sep).join("/").slice(0, -2);
        if (!seen.has(rel)) {
          seen.add(rel);
          pairs.push(rel);
        }
      }
    }
  });
  return pairs.sort(asciiCmp);
}

const benches = discoverBenches(benchDir);
const leans = [];
walkDirs(leanDir, (dp, _dn, fns) => {
  for (const fn of fns) {
    if (fn.endsWith(".lean")) {
      leans.push(path.relative(leanDir, path.join(dp, fn)).split(path.sep).join("/"));
    }
  }
});
leans.sort(asciiCmp);

if (benches.length === 0) {
  console.error(`ERROR: discovered 0 paired C/Zed benchmarks under ${benchDir}`);
  process.exit(1);
}
if (leans.length === 0) {
  console.error(`ERROR: discovered 0 Lean proof files under ${leanDir}`);
  process.exit(1);
}

console.log(`BENCHMARK_C_VS_ZED_PAIRS=${benches.length}`);
console.log(`VERIFY_LEAN_PROOF_FILES=${leans.length}`);
NODE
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

  node - \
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
    "$PURE_START_OBJ" <<'NODE'
const crypto = require("crypto");
const fs = require("fs");
const path = require("path");
const { spawn } = require("child_process");

const [
  benchDir,
  compiler,
  ccBin,
  rtShimO,
  mainShimO,
  workDir,
  filtersFile,
  shardIndexS,
  shardTotalS,
  scaleMode,
  strictS,
  jobsS,
  timeoutS,
  jsonOut,
  usePureRtS,
  ldBin,
  pureRtArchive,
  pureStartObj,
] = process.argv.slice(2, 20);

const asciiCmp = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
const usePureRt = usePureRtS === "1";
const shardIndex = parseInt(shardIndexS, 10);
const shardTotal = parseInt(shardTotalS, 10);
const strictZeroLeak = strictS === "1";
const jobs = Math.max(1, parseInt(jobsS, 10));
const timeoutSecs = Math.max(1, parseInt(timeoutS, 10));
const isLinux = process.platform === "linux";

function which(cmd) {
  if (!cmd) return null;
  if (cmd.includes(path.sep)) {
    try {
      fs.accessSync(cmd, fs.constants.X_OK);
      return fs.statSync(cmd).isFile() ? cmd : null;
    } catch {
      return null;
    }
  }
  const pathEnv = process.env.PATH || "";
  for (const dir of pathEnv.split(path.delimiter)) {
    if (!dir) continue;
    const cand = path.join(dir, cmd);
    try {
      fs.accessSync(cand, fs.constants.X_OK);
      if (fs.statSync(cand).isFile()) return cand;
    } catch {}
  }
  return null;
}

const timeoutBin = which("timeout") || which("gtimeout");

function isFile(p) {
  try {
    return fs.statSync(p).isFile();
  } catch {
    return false;
  }
}

function fileSize(p) {
  try {
    const st = fs.statSync(p);
    return st.isFile() ? st.size : 0;
  } catch {
    return 0;
  }
}

function shlexSplit(str) {
  const out = [];
  let cur = "";
  let inToken = false;
  let quote = null;
  for (let i = 0; i < str.length; i++) {
    const ch = str[i];
    if (quote === "'") {
      if (ch === "'") quote = null;
      else cur += ch;
    } else if (quote === '"') {
      if (ch === '"') quote = null;
      else if (ch === "\\" && i + 1 < str.length && '"\\$`\n'.includes(str[i + 1])) {
        cur += str[++i];
      } else {
        cur += ch;
      }
    } else {
      if (ch === "'" || ch === '"') {
        quote = ch;
        inToken = true;
      } else if (ch === "\\" && i + 1 < str.length) {
        cur += str[++i];
        inToken = true;
      } else if (/\s/.test(ch)) {
        if (inToken) {
          out.push(cur);
          cur = "";
          inToken = false;
        }
      } else {
        cur += ch;
        inToken = true;
      }
    }
  }
  if (inToken) out.push(cur);
  return out;
}

function fnmatchToRegex(pat) {
  let i = 0;
  const n = pat.length;
  let res = "^";
  while (i < n) {
    const c = pat[i++];
    if (c === "*") {
      res += ".*";
    } else if (c === "?") {
      res += ".";
    } else if (c === "[") {
      let j = i;
      if (j < n && pat[j] === "!") j++;
      if (j < n && pat[j] === "]") j++;
      while (j < n && pat[j] !== "]") j++;
      if (j >= n) {
        res += "\\[";
      } else {
        let stuff = pat.slice(i, j).replace(/\\/g, "\\\\");
        i = j + 1;
        if (stuff[0] === "!") stuff = "^" + stuff.slice(1);
        else if (stuff[0] === "^") stuff = "\\" + stuff;
        res += "[" + stuff + "]";
      }
    } else {
      res += c.replace(/[.+^${}()|\\]/g, "\\$&");
    }
  }
  return new RegExp(res + "$", "s");
}

function fnmatch(str, pat) {
  return fnmatchToRegex(pat).test(str);
}

const filters = fs
  .readFileSync(filtersFile, "utf8")
  .split(/\r\n|\n|\r/)
  .map((ln) => ln.trim())
  .filter(Boolean);

function matchesFilter(key, shortName) {
  if (filters.length === 0) return true;
  for (const pat of filters) {
    if (fnmatch(key, pat) || fnmatch(shortName, pat) || key.includes(pat)) {
      return true;
    }
  }
  return false;
}

function findConf(entryDir, stem) {
  for (const cand of [
    path.join(entryDir, `${stem}.conf`),
    path.join(entryDir, "scale.conf"),
    path.join(entryDir, "bench.conf"),
  ]) {
    if (isFile(cand)) return cand;
  }
  return "";
}

function loadConf(confPath) {
  const cfg = { SCALE_1X: "1", SCALE_8X: "8", EXTRA_CFLAGS: "", EXTRA_ZED_FLAGS: "" };
  if (!confPath || !isFile(confPath)) return cfg;
  const txt = fs.readFileSync(confPath, "utf8");
  for (const raw of txt.split(/\r\n|\n|\r/)) {
    const line = raw.split("#", 1)[0].trim();
    const eq = line.indexOf("=");
    if (!line || eq === -1) continue;
    const k = line.slice(0, eq).trim();
    let v = line.slice(eq + 1).trim();
    v = v.replace(/^"+|"+$/g, "").replace(/^'+|'+$/g, "");
    if (Object.prototype.hasOwnProperty.call(cfg, k)) {
      cfg[k] = v;
    }
  }
  return cfg;
}

function walkDirs(root, visit) {
  const stack = [root];
  while (stack.length > 0) {
    const dp = stack.pop();
    let entries;
    try {
      entries = fs.readdirSync(dp, { withFileTypes: true });
    } catch {
      continue;
    }
    const fns = [];
    const subdirs = [];
    for (const ent of entries) {
      if (ent.isDirectory()) subdirs.push(ent.name);
      else fns.push(ent.name);
    }
    visit(dp, subdirs, fns);
    for (let i = subdirs.length - 1; i >= 0; i--) {
      stack.push(path.join(dp, subdirs[i]));
    }
  }
}

function discoverBenches(root) {
  const items = [];
  const seen = new Set();
  walkDirs(root, (dp, _dn, fns) => {
    const relDp = path.relative(root, dp);
    if (relDp && relDp !== "." && relDp.split(path.sep).some((part) => part !== "." && part.startsWith("."))) {
      return;
    }
    const cSub = path.join(dp, "c", "main.c");
    const zSub = path.join(dp, "zed", "main.zed");
    if (isFile(cSub) && isFile(zSub)) {
      const key = path.relative(root, cSub).split(path.sep).join("/").slice(0, -2);
      const shortName = path.basename(dp);
      if (!seen.has(key) && matchesFilter(key, shortName)) {
        seen.add(key);
        items.push([key, cSub, zSub, findConf(dp, shortName)]);
      }
    }
    for (const fn of [...fns].sort(asciiCmp)) {
      if (!fn.endsWith(".c") || fn.startsWith(".") || fn === "zed_entry.c") continue;
      const stem = fn.slice(0, -2);
      const zF = path.join(dp, `${stem}.zed`);
      if (isFile(zF)) {
        const cF = path.join(dp, fn);
        const key = path.relative(root, cF).split(path.sep).join("/").slice(0, -2);
        if (!seen.has(key) && matchesFilter(key, stem)) {
          seen.add(key);
          items.push([key, cF, zF, findConf(dp, stem)]);
        }
      }
    }
  });
  items.sort((a, b) => asciiCmp(a[0], b[0]));
  return items;
}

const allItems = discoverBenches(benchDir);
if (allItems.length === 0) {
  console.error(`ERROR: fail-closed: 0 paired C/Zed benchmarks matched in ${benchDir}`);
  process.exit(1);
}

let selected;
if (shardTotal > 0) {
  const m = allItems.length;
  const sStart = Math.floor(((shardIndex - 1) * m) / shardTotal);
  const sEnd = Math.floor((shardIndex * m) / shardTotal);
  selected = allItems.slice(sStart, sEnd);
  if (selected.length === 0) {
    console.error(`ERROR: fail-closed: benchmark --shard ${shardIndex}/${shardTotal} selected 0 of ${m} pairs`);
    process.exit(1);
  }
  console.log(`[bench-parity] shard=${shardIndex}/${shardTotal} selected=${selected.length} total_discovered=${m} scale=${scaleMode} jobs=${jobs}`);
} else {
  selected = allItems;
  console.log(`[bench-parity] selected=${selected.length} total_discovered=${allItems.length} scale=${scaleMode} jobs=${jobs}`);
}

function runCmdBytes(cmd, env) {
  return new Promise((resolve) => {
    const fullCmd = timeoutBin ? [timeoutBin, "--kill-after=5", String(timeoutSecs), ...cmd] : cmd;
    const child = spawn(fullCmd[0], fullCmd.slice(1), {
      env: env || process.env,
      stdio: ["ignore", "pipe", "pipe"],
    });
    const outChunks = [];
    const errChunks = [];
    let timedOut = false;
    let timer = null;
    let killTimer = null;

    if (!timeoutBin) {
      timer = setTimeout(() => {
        timedOut = true;
        try { child.kill("SIGTERM"); } catch {}
        killTimer = setTimeout(() => {
          try { child.kill("SIGKILL"); } catch {}
        }, 5000);
      }, timeoutSecs * 1000);
    }

    child.stdout.on("data", (d) => outChunks.push(d));
    child.stderr.on("data", (d) => errChunks.push(d));
    child.on("error", (err) => {
      if (timer) clearTimeout(timer);
      if (killTimer) clearTimeout(killTimer);
      resolve({ rc: 127, out: Buffer.concat(outChunks), err: Buffer.concat([...errChunks, Buffer.from(String(err))]) });
    });
    child.on("close", (code, signal) => {
      if (timer) clearTimeout(timer);
      if (killTimer) clearTimeout(killTimer);
      const rc = timedOut ? 124 : code !== null ? code : signal ? 128 : 1;
      resolve({ rc, out: Buffer.concat(outChunks), err: Buffer.concat(errChunks) });
    });
  });
}

async function detectEmitMode() {
  const psrc = path.join(workDir, "_bench_emit_probe.zed");
  const pobj = path.join(workDir, "_bench_emit_probe.o");
  fs.writeFileSync(psrc, "PortCaps = [];\nmain() -> int = 0;\n", "utf8");
  try {
    let r = await runCmdBytes([compiler, "emit-obj", psrc, pobj]);
    if (r.rc === 0 && fileSize(pobj) > 0) return "emit-obj";
    try { fs.unlinkSync(pobj); } catch {}
    r = await runCmdBytes([compiler, "build", "--emit-obj", psrc, "-o", pobj]);
    if (r.rc === 0 && fileSize(pobj) > 0) return "build-emit-obj";
    return "emit-obj";
  } finally {
    for (const p of [psrc, pobj]) {
      try { fs.unlinkSync(p); } catch {}
    }
  }
}

async function mapPool(items, concurrency, fn) {
  const results = new Array(items.length);
  let next = 0;
  async function worker() {
    while (true) {
      const i = next++;
      if (i >= items.length) break;
      results[i] = await fn(items[i]);
    }
  }
  const n = Math.min(concurrency, items.length);
  await Promise.all(Array.from({ length: n }, () => worker()));
  return results;
}

(async () => {
  const emitMode = await detectEmitMode();

  async function checkOneBench(args) {
    const [idx, key, cSrc, zSrc, confPath] = args;
    const cfg = loadConf(confPath);
    const cBin = path.join(workDir, `b_${idx}_c`);
    const zObj = path.join(workDir, `b_${idx}_z.o`);
    const zBin = path.join(workDir, `b_${idx}_z`);
    const scales = [];
    if (scaleMode === "1x" || scaleMode === "both") scales.push(["1x", cfg.SCALE_1X]);
    if (scaleMode === "8x" || scaleMode === "both") scales.push(["8x", cfg.SCALE_8X]);
    try {
      const extraCflags = cfg.EXTRA_CFLAGS ? shlexSplit(cfg.EXTRA_CFLAGS) : [];
      const cCmd = [ccBin, "-std=c99", "-O3", ...extraCflags, cSrc, "-o", cBin, "-lm"];
      let r = await runCmdBytes(cCmd);
      if (r.rc !== 0) {
        return { key, status: "C_COMPILE_FAIL", detail: Buffer.concat([r.out, r.err]).toString("utf8").slice(0, 240) };
      }

      const zCmd =
        emitMode === "build-emit-obj"
          ? [compiler, "build", "--emit-obj", zSrc, "-o", zObj]
          : [compiler, "emit-obj", zSrc, zObj];
      r = await runCmdBytes(zCmd);
      if (r.rc !== 0 || fileSize(zObj) === 0) {
        return { key, status: "ZED_EMIT_FAIL", detail: Buffer.concat([r.out, r.err]).toString("utf8").slice(0, 240) };
      }

      let linkCmd;
      if (usePureRt) {
        linkCmd = [
          ldBin,
          "-static",
          "-nostdlib",
          "--build-id=none",
          "-e",
          "_start",
          pureStartObj,
          zObj,
          "--start-group",
          pureRtArchive,
          "--end-group",
          "-o",
          zBin,
        ];
      } else {
        linkCmd = [ccBin, "-O2", "-fno-strict-aliasing"];
        if (isLinux) linkCmd.push("-no-pie");
        linkCmd.push(mainShimO, rtShimO, zObj, "-o", zBin);
        if (isLinux) linkCmd.push("-lpthread", "-ldl", "-lm");
      }
      r = await runCmdBytes(linkCmd);
      if (r.rc !== 0) {
        return { key, status: "ZED_LINK_FAIL", detail: Buffer.concat([r.out, r.err]).toString("utf8").slice(0, 240) };
      }
      if (usePureRt) {
        fs.chmodSync(zBin, 0o755);
      }

      const scaleHashes = {};
      for (const [sLbl, sArg] of scales) {
        const argList = sArg ? shlexSplit(sArg) : [];
        const rcC = await runCmdBytes([cBin, ...argList]);
        if (rcC.rc !== 0) {
          return { key, status: "C_RUN_FAIL", detail: `scale=${sLbl} rc=${rcC.rc} ${rcC.err.toString("utf8").slice(0, 180)}` };
        }
        const rcZ = await runCmdBytes([zBin, ...argList]);
        if (rcZ.rc !== 0) {
          return { key, status: "ZED_RUN_FAIL", detail: `scale=${sLbl} rc=${rcZ.rc} ${rcZ.err.toString("utf8").slice(0, 180)}` };
        }
        const shaC = crypto.createHash("sha256").update(rcC.out).digest("hex");
        const shaZ = crypto.createHash("sha256").update(rcZ.out).digest("hex");
        if (!rcC.out.equals(rcZ.out)) {
          return {
            key,
            status: "PARITY_MISMATCH",
            detail: `scale=${sLbl} c_sha256=${shaC.slice(0, 16)} zed_sha256=${shaZ.slice(0, 16)} c=${JSON.stringify(rcC.out.subarray(0, 80).toString("latin1"))} zed=${JSON.stringify(rcZ.out.subarray(0, 80).toString("latin1"))}`,
          };
        }
        if (strictZeroLeak) {
          const sEnv = { ...process.env, ZED_S1_VERIFY_LIVE_ZERO: "1", ZED_RT_STRICT: "1" };
          const rcS = await runCmdBytes([zBin, ...argList], sEnv);
          if (rcS.rc !== 0) {
            return {
              key,
              status: "STRICT_LEAK_FAIL",
              detail: `scale=${sLbl} strict_rc=${rcS.rc} ${rcS.err.toString("utf8").slice(0, 180)}`,
            };
          }
          if (!rcS.out.equals(rcC.out)) {
            return {
              key,
              status: "STRICT_PARITY_MISMATCH",
              detail: `scale=${sLbl} strict stdout diverged from C reference`,
            };
          }
        }
        scaleHashes[sLbl] = shaZ;
      }
      return { key, status: "PASS", sha256: scaleHashes };
    } finally {
      for (const p of [cBin, zObj, zBin]) {
        try { fs.unlinkSync(p); } catch {}
      }
    }
  }

  const workArgs = selected.map(([k, c, z, cf], i) => [i, k, c, z, cf]);
  const results = await mapPool(workArgs, jobs, checkOneBench);
  results.sort((a, b) => asciiCmp(a.key, b.key));
  const passed = results.filter((r) => r.status === "PASS");
  const failed = results.filter((r) => r.status !== "PASS");

  for (const r of failed.slice(0, 50)) {
    console.error(`FAIL [${r.status}] ${r.key}: ${r.detail || ""}`);
  }

  const summary = {
    discovered: allItems.length,
    selected: selected.length,
    passed: passed.length,
    failed: failed.length,
    scale: scaleMode,
    strict_zero_leak: strictZeroLeak,
    shard: shardTotal > 0 ? `${shardIndex}/${shardTotal}` : null,
    results,
  };
  fs.writeFileSync(jsonOut, JSON.stringify(summary, null, 2) + "\n", "utf8");

  const shardSfx = shardTotal > 0 ? ` shard=${shardIndex}/${shardTotal}` : "";
  console.log(
    `BENCH_PARITY_SUMMARY: discovered=${allItems.length} selected=${selected.length} ` +
      `passed=${passed.length} failed=${failed.length} scale=${scaleMode} ` +
      `strict_zero_leak=${strictZeroLeak ? 1 : 0}${shardSfx}`
  );
  if (failed.length > 0 || passed.length === 0) {
    process.exit(1);
  }
})();
NODE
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

  node - "$LEAN_DIR" "$filters_file" "$SHARD_INDEX" "$SHARD_TOTAL" "$selected_file" "$lean_json" <<'NODE'
const fs = require("fs");
const path = require("path");

const [leanDir, filtersFile, shardIdxS, shardTotS, outList, jsonOut] = process.argv.slice(2, 8);
const asciiCmp = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
const shardIdx = parseInt(shardIdxS, 10);
const shardTot = parseInt(shardTotS, 10);
const filters = fs
  .readFileSync(filtersFile, "utf8")
  .split(/\r\n|\n|\r/)
  .map((ln) => ln.trim())
  .filter(Boolean);

function fnmatch(str, pat) {
  let i = 0;
  const n = pat.length;
  let res = "^";
  while (i < n) {
    const c = pat[i++];
    if (c === "*") res += ".*";
    else if (c === "?") res += ".";
    else if (c === "[") {
      let j = i;
      if (j < n && pat[j] === "!") j++;
      if (j < n && pat[j] === "]") j++;
      while (j < n && pat[j] !== "]") j++;
      if (j >= n) res += "\\[";
      else {
        let stuff = pat.slice(i, j).replace(/\\/g, "\\\\");
        i = j + 1;
        if (stuff[0] === "!") stuff = "^" + stuff.slice(1);
        else if (stuff[0] === "^") stuff = "\\" + stuff;
        res += "[" + stuff + "]";
      }
    } else {
      res += c.replace(/[.+^${}()|\\]/g, "\\$&");
    }
  }
  return new RegExp(res + "$", "s").test(str);
}

const allLean = [];
const stack = [leanDir];
while (stack.length > 0) {
  const dp = stack.pop();
  let entries;
  try {
    entries = fs.readdirSync(dp, { withFileTypes: true });
  } catch {
    continue;
  }
  for (const ent of entries) {
    const full = path.join(dp, ent.name);
    if (ent.isDirectory()) stack.push(full);
    else if (ent.name.endsWith(".lean")) {
      const rel = path.relative(leanDir, full).split(path.sep).join("/");
      allLean.push([rel, full]);
    }
  }
}
allLean.sort((a, b) => asciiCmp(a[0], b[0]));

const matched =
  filters.length > 0
    ? allLean.filter(([rel]) =>
        filters.some((p) => fnmatch(rel, p) || fnmatch(path.posix.basename(rel), p) || rel.includes(p))
      )
    : allLean;

if (matched.length === 0) {
  console.error(`ERROR: fail-closed: 0 Lean proof files matched under ${leanDir}`);
  process.exit(1);
}

let selected;
if (shardTot > 0) {
  const m = matched.length;
  const sStart = Math.floor(((shardIdx - 1) * m) / shardTot);
  const sEnd = Math.floor((shardIdx * m) / shardTot);
  selected = matched.slice(sStart, sEnd);
  if (selected.length === 0) {
    console.error(`ERROR: fail-closed: Lean --shard ${shardIdx}/${shardTot} selected 0 of ${m} proofs`);
    process.exit(1);
  }
  console.log(`[lean-zero-trust] shard=${shardIdx}/${shardTot} selected=${selected.length} total_discovered=${allLean.length}`);
} else {
  selected = matched;
  console.log(`[lean-zero-trust] selected=${selected.length} total_discovered=${allLean.length}`);
}

fs.writeFileSync(outList, selected.map(([, full]) => full + "\n").join(""), "utf8");

const meta = {
  discovered: allLean.length,
  selected: selected.length,
  shard: shardTot > 0 ? `${shardIdx}/${shardTot}` : null,
  files: selected.map(([rel]) => rel),
};
fs.writeFileSync(jsonOut, JSON.stringify(meta, null, 2) + "\n", "utf8");
NODE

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
  node - "$cnt_out" <<'NODE'
const txt = process.argv[2] || "";
const mb = txt.match(/BENCHMARK_C_VS_ZED_PAIRS=(\d+)/);
const ml = txt.match(/VERIFY_LEAN_PROOF_FILES=(\d+)/);
if (!(mb && parseInt(mb[1], 10) >= 600)) {
  console.error(`expected >=600 bench pairs, got: ${txt}`);
  process.exit(1);
}
if (!(ml && parseInt(ml[1], 10) >= 100)) {
  console.error(`expected >=100 lean proofs, got: ${txt}`);
  process.exit(1);
}
NODE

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
  node -e 'const fs=require("fs"),d=JSON.parse(fs.readFileSync(process.argv[1],"utf8")); if(!(d.schema==="zed.audit_bench_parity.v1" && d.benchmarks && d.benchmarks.passed===1 && d.benchmarks.failed===0)) process.exit(1);' -- "$st_json"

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
  node - "$JSON_OUT" "$BENCH_JSON" "$LEAN_JSON" "$BENCH_RC" "$LEAN_RC" <<'NODE'
const fs = require("fs");
const path = require("path");

const [outP, bP, lP, bRc, lRc] = process.argv.slice(2, 7);
const isFile = (p) => {
  try { return fs.statSync(p).isFile(); } catch { return false; }
};
const payload = {
  schema: "zed.audit_bench_parity.v1",
  benchmarks: isFile(bP) ? JSON.parse(fs.readFileSync(bP, "utf8")) : null,
  lean: isFile(lP) ? JSON.parse(fs.readFileSync(lP, "utf8")) : null,
  bench_rc: parseInt(bRc, 10),
  lean_rc: parseInt(lRc, 10),
};
const outDir = path.dirname(outP);
if (outDir) fs.mkdirSync(outDir, { recursive: true });
fs.writeFileSync(outP, JSON.stringify(payload, null, 2) + "\n", "utf8");
NODE
fi

if [ "$BENCH_RC" -ne 0 ] || [ "$LEAN_RC" -ne 0 ]; then
  exit 1
fi
echo "AUDIT_AND_BENCH_PARITY_OK"
exit 0
