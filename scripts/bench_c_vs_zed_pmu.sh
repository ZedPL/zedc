#!/usr/bin/env bash
# Production Core-0 hardware-PMU + PGO comparison harness:
#   -O3 -march=native C99  vs.  Pure-Zed (`zedc`) binaries under `benchmarks/c_vs_zed/*`.
#
# Intended landing path (post-Rust-retirement): `scripts/bench_c_vs_zed_pmu.sh`
#
# Features:
#   - Compiles each C99 benchmark (`gcc`/`clang` `-std=c99 -O3 -march=native`, optional PGO
#     via `-fprofile-generate` / `-fprofile-use` and optional `-flto`) and its paired pure-Zed
#     benchmark via `zedc` (auto-detecting both direct-linked ELF executables and `ET_REL` `.o`
#     output linked cleanly against pure-Zed `libzed_rt_pure.a` + `zed_start.o` with zero C shims).
#   - Verifies bit-identical stdout SHA-256 checksums across C99 and Pure-Zed at both `1x` and
#     `8x` scales, plus `ZED_S1_VERIFY_LIVE_ZERO=1` zero-leak enforcement (exit 86 on leak).
#   - Runs pinned unloaded on a single core (`taskset -c 0`) with non-multiplexed split PMU
#     groups (100.00% counter active time enforced fail-closed, matching `zed_benchkit`):
#       * Group A: instructions:u, cycles:u, branches:u, branch-misses:u  (+ IPC)
#       * Group B: L1-dcache-load-misses:u, <LLC miss event auto-probed>
#     plus clean wall-clock ms (`CLOCK_MONOTONIC` native C launcher) and exact cumulative
#     heap bytes + peak RSS (`LD_PRELOAD` counting allocator pass isolated from PMU runs).
#   - Checks `1x -> 8x` scaling gates (`O(1) <= 1.5x`, `O(log n) <= 2.0x`, `O(n) <= 10.5x`,
#     `O(n log n) <= 16.0x`, `O(n^2) <= 75.0x`, `O(n^3) <= 600.0x`), rejecting unknown
#     complexity labels fail-closed, plus fair relative Zed-vs-C growth bound
#     (`zed_growth <= max(cap, c_growth * 1.15)`).
#   - Prints a Markdown scorecard explicitly flagging EVERY benchmark where Zed retired
#     instructions or cycles > C, alongside `perf record` / `perf report` top-5 hotspot functions.
#
# Usage:
#   scripts/bench_c_vs_zed_pmu.sh --compiler <path> [OPTIONS]
#
# Options:
#   --bench-dir <dir>         Benchmark root dir (default: <repo>/benchmarks/c_vs_zed)
#   --compiler <path>         Path to pure-Zed compiler binary (required; alias: --zedc)
#   --zedc <path>             Alias for --compiler <path>
#   --zed-mode <mode>         auto | build | emit-obj (default: auto)
#   --zed-flags <str>         Extra flags passed to zedc build (rejected in emit-obj mode)
#   --pure-rt-archive <path>  Prebuilt pure-Zed libzed_rt_pure.a (default: auto-probed or staged)
#   --pure-start-obj <path>   Prebuilt pure-Zed CRT-free zed_start.o (default: auto-probed or staged)
#   --ld <path>               Pure static ELF linker (default: ld.lld or ld)
#   --zero-c-shim             DEFAULT: link ET_REL .o against pure-Zed libzed_rt_pure.a + zed_start.o
#   --legacy-c-shim           Explicitly opt in to legacy rt_shim.c linking while present on disk
#   --rt-shim <path>          Optional explicit legacy rt_shim.c / rt_shim.o path
#   --cc <gcc|clang>          C99 compiler (default: gcc)
#   --cflags <str>            Extra C99 compiler flags
#   --c-lto                   Enable -flto on C99 builds
#   --pgo                     Enable PGO for C99 (and Zed if --zed-pgo-gen/--zed-pgo-use set)
#   --c-pgo                   Enable C99 PGO (-fprofile-generate / -fprofile-use)
#   --zed-pgo                 Enable Zed PGO (using --zed-pgo-gen / --zed-pgo-use flags)
#   --zed-pgo-gen <str>       Zed PGO generate flags (default: --pgo-generate)
#   --zed-pgo-use <str>       Zed PGO use flags (default: --pgo-use)
#   --pgo-train <1x|8x|both>  Scale(s) used to train PGO profiles (default: 1x)
#   --only <pattern>          Run only benchmarks matching shell glob (repeatable)
#   --scale-1x <arg>          Default 1x CLI arg if no scale.conf exists (default: 1)
#   --scale-8x <arg>          Default 8x CLI arg if no scale.conf exists (default: 8)
#   --core <id>               CPU core ID for taskset pinning (default: 0)
#   --warmup <N>              Untimed warmup runs per binary/scale (default: 1)
#   --samples <N>             Measured samples per pass (default: 5)
#   --stat <median|min>       Aggregator: median or min-work (default: median)
#   --llc-event <ev>          Override perf LLC miss event (default: auto-probe)
#   --top-hotspots <N>        Top N functions from perf report (default: 5)
#   --no-profile              Skip perf record / perf report hotspot profiling
#   --profile-both-scales     Profile both 1x and 8x (default: 8x only)
#   --require-pmu             Fail closed if hardware PMU unavailable or multiplexed (default)
#   --allow-wall-fallback     Allow wall-clock fallback when hardware PMU is unavailable
#   --strict-unloaded         Fail closed if 1-min host loadavg exceeds --max-load
#   --max-load <float>        Unloaded host 1-min loadavg threshold (default: 1.50)
#   --fail-on-zed-slower      Exit 1 if Zed retired instructions or cycles > C (requires hardware PMU)
#   --fail-fast               Abort immediately on first compile/parity/leak/PMU error
#   --out-md <path>           Write Markdown scorecard to file (also printed to stdout)
#   --out-json <path>         Write machine-readable JSON report to file
#   --keep-work <dir>         Keep temp build artifacts & perf.data in <dir>
#   -h, --help                Show this help message
#
# Environment:
#   ZED_BENCH_REQUIRE_PMU     Set to 1/true (default) to fail closed without PMU, 0 to allow fallback
#
# Declare both scale arguments (via config or CLI) to request a scaling comparison.
# Cases without a distinct declared pair are measured once as a baseline.
# Per-benchmark optional config (`<bench>/scale.conf` or `<bench>.conf`):
#   SCALE_1X=4096
#   SCALE_8X=32768
#   EXTRA_CFLAGS="-O3"
#   EXTRA_ZED_FLAGS=""
#   COMPLEXITY="O(n)"         # O(1) | O(log n) | O(n) | O(n log n) | O(n^2) | O(n^3)

set -euo pipefail
export LC_ALL=C

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
if [[ -d "$SCRIPT_DIR/../zed/selfhost" ]]; then
    ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
elif [[ -d "$PWD/zed/selfhost" ]]; then
    ROOT_DIR="$PWD"
else
    ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
fi

# ---------------------------------------------------------------------------
# Configuration defaults
# ---------------------------------------------------------------------------
BENCH_DIR="$ROOT_DIR/benchmarks/c_vs_zed"
BUILD_RELEASE_SCRIPT="$ROOT_DIR/scripts/build_pure_zed_release.sh"
ZEDC=""
ZED_MODE="auto"
ZED_FLAGS=""
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-}"
RT_SHIM=""
EXPLICIT_ZERO_C_SHIM=0
USE_LEGACY_RT_SHIM=0
PURE_RT_READY=0
CC_NAME="gcc"
EXTRA_CFLAGS_GLOBAL=""
C_LTO=0
C_PGO=0
ZED_PGO=0
ZED_PGO_GEN_FLAG="--pgo-generate"
ZED_PGO_USE_FLAG="--pgo-use"
PGO_TRAIN="1x"
DEFAULT_SCALE_1X="1"
DEFAULT_SCALE_8X="8"
CLI_DECLARED_1X=0
CLI_DECLARED_8X=0
PIN_CORE="0"
WARMUP=1
SAMPLES=5
STAT_MODE="median"
LLC_EVENT_OVERRIDE=""
TOP_HOTSPOTS=5
DO_PROFILE=1
PROFILE_BOTH=0
REQUIRE_PMU=1
STRICT_UNLOADED=0
MAX_LOAD="1.50"
FAIL_ON_ZED_SLOWER=0
FAIL_FAST=0
OUT_MD=""
OUT_JSON=""
KEEP_WORK=""
ONLY_FILTERS=()

if [[ "${ZED_BENCH_REQUIRE_PMU:-1}" =~ ^(0|false|FALSE|no|NO)$ ]]; then
    REQUIRE_PMU=0
fi

usage() {
    sed -n '2,80p' "$0" | sed 's/^# \{0,1\}//'
}

die() {
    echo "error: $*" >&2
    exit 2
}

warn() {
    echo "warning: $*" >&2
}

need_arg() {
    if [[ "$2" -lt 2 ]]; then
        die "option '$1' requires a value"
    fi
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --bench-dir)           need_arg "$1" "$#"; BENCH_DIR="$2"; shift 2 ;;
        --compiler|--zedc)     need_arg "$1" "$#"; ZEDC="$2"; shift 2 ;;
        --zed-mode)            need_arg "$1" "$#"; ZED_MODE="$2"; shift 2 ;;
        --zed-flags)           need_arg "$1" "$#"; ZED_FLAGS="$2"; shift 2 ;;
        --pure-rt-archive)     need_arg "$1" "$#"; PURE_RT_ARCHIVE="$2"; shift 2 ;;
        --pure-start-obj)      need_arg "$1" "$#"; PURE_START_OBJ="$2"; shift 2 ;;
        --ld)                  need_arg "$1" "$#"; LD_BIN="$2"; shift 2 ;;
        --zero-c-shim)         EXPLICIT_ZERO_C_SHIM=1; shift ;;
        --legacy-c-shim)       USE_LEGACY_RT_SHIM=1; shift ;;
        --rt-shim)             need_arg "$1" "$#"; RT_SHIM="$2"; USE_LEGACY_RT_SHIM=1; shift 2 ;;
        --cc)                  need_arg "$1" "$#"; CC_NAME="$2"; shift 2 ;;
        --cflags)              need_arg "$1" "$#"; EXTRA_CFLAGS_GLOBAL="$2"; shift 2 ;;
        --c-lto)               C_LTO=1; shift ;;
        --pgo)                 C_PGO=1; shift ;;
        --c-pgo)               C_PGO=1; shift ;;
        --zed-pgo)             ZED_PGO=1; shift ;;
        --zed-pgo-gen)         need_arg "$1" "$#"; ZED_PGO_GEN_FLAG="$2"; shift 2 ;;
        --zed-pgo-use)         need_arg "$1" "$#"; ZED_PGO_USE_FLAG="$2"; shift 2 ;;
        --pgo-train)           need_arg "$1" "$#"; PGO_TRAIN="$2"; shift 2 ;;
        --only)                need_arg "$1" "$#"; ONLY_FILTERS+=("$2"); shift 2 ;;
        --scale-1x)            need_arg "$1" "$#"; DEFAULT_SCALE_1X="$2"; CLI_DECLARED_1X=1; shift 2 ;;
        --scale-8x)            need_arg "$1" "$#"; DEFAULT_SCALE_8X="$2"; CLI_DECLARED_8X=1; shift 2 ;;
        --core)                need_arg "$1" "$#"; PIN_CORE="$2"; shift 2 ;;
        --warmup)              need_arg "$1" "$#"; WARMUP="$2"; shift 2 ;;
        --samples)             need_arg "$1" "$#"; SAMPLES="$2"; shift 2 ;;
        --stat)                need_arg "$1" "$#"; STAT_MODE="$2"; shift 2 ;;
        --llc-event)           need_arg "$1" "$#"; LLC_EVENT_OVERRIDE="$2"; shift 2 ;;
        --top-hotspots)        need_arg "$1" "$#"; TOP_HOTSPOTS="$2"; shift 2 ;;
        --no-profile)          DO_PROFILE=0; shift ;;
        --profile-both-scales) PROFILE_BOTH=1; shift ;;
        --require-pmu)         REQUIRE_PMU=1; shift ;;
        --allow-wall-fallback) REQUIRE_PMU=0; shift ;;
        --strict-unloaded)     STRICT_UNLOADED=1; shift ;;
        --max-load)            need_arg "$1" "$#"; MAX_LOAD="$2"; shift 2 ;;
        --fail-on-zed-slower)  FAIL_ON_ZED_SLOWER=1; shift ;;
        --fail-fast)           FAIL_FAST=1; shift ;;
        --out-md)              need_arg "$1" "$#"; OUT_MD="$2"; shift 2 ;;
        --out-json)            need_arg "$1" "$#"; OUT_JSON="$2"; shift 2 ;;
        --keep-work)           need_arg "$1" "$#"; KEEP_WORK="$2"; shift 2 ;;
        -h|--help)             usage; exit 0 ;;
        *)                     die "unknown option '$1' (run with --help)" ;;
    esac
done

# Validate explicit compiler requirement first (fail-closed; never fallback to PATH zedc)
[[ -n "$ZEDC" ]] || die "--compiler <path> is required (refusing silent fallback to ambient PATH zedc). Usage: $0 --compiler <path> [OPTIONS]"
[[ -f "$ZEDC" && -x "$ZEDC" ]] || die "pure-Zed compiler binary not found or not executable: $ZEDC"

# Validate scalar options
[[ "$CC_NAME" == "gcc" || "$CC_NAME" == "clang" ]] || die "--cc must be 'gcc' or 'clang'"
[[ "$ZED_MODE" == "auto" || "$ZED_MODE" == "build" || "$ZED_MODE" == "emit-obj" ]] \
    || die "--zed-mode must be auto|build|emit-obj"
[[ "$PGO_TRAIN" == "1x" || "$PGO_TRAIN" == "8x" || "$PGO_TRAIN" == "both" ]] \
    || die "--pgo-train must be 1x|8x|both"
[[ "$STAT_MODE" == "median" || "$STAT_MODE" == "min" ]] \
    || die "--stat must be median|min"
[[ "$PIN_CORE" =~ ^[0-9]+$ ]] || die "--core must be a non-negative integer"
[[ "$WARMUP" =~ ^[0-9]+$ ]] || die "--warmup must be a non-negative integer"
[[ "$SAMPLES" =~ ^[1-9][0-9]*$ ]] || die "--samples must be a positive integer"
[[ "$TOP_HOTSPOTS" =~ ^[1-9][0-9]*$ ]] || die "--top-hotspots must be a positive integer"
[[ -d "$BENCH_DIR" ]] || die "benchmark directory not found: $BENCH_DIR"
BENCH_DIR="$(cd "$BENCH_DIR" && pwd)"

if [[ "$ZED_MODE" == "emit-obj" ]]; then
    if [[ -n "$ZED_FLAGS" ]]; then
        die "--zed-mode emit-obj cannot honor --zed-flags ('$ZED_FLAGS'); use --zed-mode build"
    fi
    if [[ "$ZED_PGO" -eq 1 ]]; then
        die "--zed-mode emit-obj cannot honor --zed-pgo; use --zed-mode build"
    fi
fi

# ---------------------------------------------------------------------------
# Verify host tools
# ---------------------------------------------------------------------------
command -v "$CC_NAME" >/dev/null 2>&1 || die "C99 compiler '$CC_NAME' not found in PATH"
command -v taskset >/dev/null 2>&1 || die "'taskset' (util-linux) not found in PATH"
command -v sha256sum >/dev/null 2>&1 || die "'sha256sum' not found in PATH"
command -v awk >/dev/null 2>&1 || die "'awk' not found in PATH"

if [[ "$CC_NAME" == "clang" && "$C_PGO" -eq 1 ]]; then
    command -v llvm-profdata >/dev/null 2>&1 || die "clang PGO requires 'llvm-profdata' in PATH"
fi

# Verify Core pinning works
taskset -c "$PIN_CORE" true 2>/dev/null || die "cannot pin process to CPU core $PIN_CORE via taskset"

# ---------------------------------------------------------------------------
# Host environment & hardware PMU capability preflight
# ---------------------------------------------------------------------------
CPU_MODEL="$(awk -F: '/model name/ {gsub(/^[ \t]+/, "", $2); print $2; exit}' /proc/cpuinfo 2>/dev/null || uname -m)"
KERNEL_REL="$(uname -r)"
PARANOID="$(cat /proc/sys/kernel/perf_event_paranoid 2>/dev/null || echo unknown)"
NMI_WATCHDOG="$(cat /proc/sys/kernel/nmi_watchdog 2>/dev/null || echo unknown)"
CPU_GOV="$(cat "/sys/devices/system/cpu/cpu${PIN_CORE}/cpufreq/scaling_governor" 2>/dev/null || echo unknown)"
LOAD1="$(awk '{print $1}' /proc/loadavg 2>/dev/null || echo 0.00)"
CC_VERSION="$("$CC_NAME" --version 2>&1 | head -n 1)"
if zver_out="$("$ZEDC" version 2>&1)"; then
    ZEDC_VERSION="$(printf '%s\n' "$zver_out" | head -n 1)"
elif zver_out="$("$ZEDC" --version 2>&1)"; then
    ZEDC_VERSION="$(printf '%s\n' "$zver_out" | head -n 1)"
else
    ZEDC_VERSION="unknown"
fi

if [[ "$CPU_GOV" != "performance" && "$CPU_GOV" != "unknown" ]]; then
    warn "CPU${PIN_CORE} governor is '${CPU_GOV}' (not 'performance'); cycles/wall-ms may drift under DVFS (instructions:u stays frequency-invariant)"
fi

if awk -v l="$LOAD1" -v m="$MAX_LOAD" 'BEGIN { exit !(l > m) }'; then
    if [[ "$STRICT_UNLOADED" -eq 1 ]]; then
        die "host 1-min loadavg ($LOAD1) exceeds --max-load ($MAX_LOAD); aborting under --strict-unloaded"
    fi
    warn "host 1-min loadavg is $LOAD1 (> $MAX_LOAD); Core-$PIN_CORE timings may include contention"
fi

# Probe Linux perf hardware PMU & non-multiplexed event groups
PMU_OK=0
PMU_REASON="perf not found in PATH"
L1_EVENT="L1-dcache-load-misses:u"
LLC_EVENT=""
LLC_EVENT_DESC=""
HAVE_L1_EVENT=0
GROUP_B_SPLIT=1
HAVE_PERF_RECORD=0

probe_perf_events_non_mux() {
    local evs="$1"
    local out
    out="$(taskset -c "$PIN_CORE" perf stat -x, -e "$evs" -- /bin/true 2>&1)" || return 1
    # Every requested event line must have numeric count and 100.00% active time (no multiplexing)
    awk -F, -v need="$(awk -v s="$evs" 'BEGIN{print split(s,a,",")}')" '
        $1 ~ /^[0-9]+$/ && $5 ~ /^100\.00$/ { ok++ }
        END { exit !(ok == need) }
    ' <<< "$out"
}

if command -v perf >/dev/null 2>&1; then
    if probe_perf_events_non_mux "instructions:u,cycles:u,branches:u,branch-misses:u"; then
        PMU_OK=1
        PMU_REASON="ok (4-event Group A verified 100.00% non-multiplexed)"
    else
        PMU_REASON="perf stat Group A failed or multiplexed (perf_event_paranoid=${PARANOID}, nmi_watchdog=${NMI_WATCHDOG})"
    fi

    if [[ "$PMU_OK" -eq 1 ]]; then
        if probe_perf_events_non_mux "$L1_EVENT"; then
            HAVE_L1_EVENT=1
        fi
        if [[ -n "$LLC_EVENT_OVERRIDE" ]]; then
            if probe_perf_events_non_mux "$LLC_EVENT_OVERRIDE"; then
                LLC_EVENT="$LLC_EVENT_OVERRIDE"
                LLC_EVENT_DESC="user-specified"
            else
                die "--llc-event '$LLC_EVENT_OVERRIDE' unsupported or multiplexed on this host"
            fi
        else
            for cand in \
                "LLC-load-misses:u|legacy LLC load misses" \
                "ls_dmnd_fills_from_sys.mem_io_local:u|AMD Zen LLC->DRAM demand fills" \
                "cache-misses:u|hardware cache-misses fallback"; do
                ev="${cand%%|*}"
                desc="${cand#*|}"
                if probe_perf_events_non_mux "$ev"; then
                    LLC_EVENT="$ev"
                    LLC_EVENT_DESC="$desc"
                    break
                fi
            done
        fi
        # Confirm Group B pair runs together without multiplexing
        if [[ "$HAVE_L1_EVENT" -eq 1 && -n "$LLC_EVENT" ]]; then
            if ! probe_perf_events_non_mux "${L1_EVENT},${LLC_EVENT}"; then
                warn "Group B (${L1_EVENT},${LLC_EVENT}) multiplexed together; will run L1 and LLC in separate passes"
                GROUP_B_SPLIT=1
            else
                GROUP_B_SPLIT=0
            fi
        else
            GROUP_B_SPLIT=1
        fi
        if [[ "$DO_PROFILE" -eq 1 ]]; then
            HAVE_PERF_RECORD=1
        fi
    fi
fi

if [[ "$PMU_OK" -eq 0 ]]; then
    if [[ "$FAIL_ON_ZED_SLOWER" -eq 1 ]]; then
        die "--fail-on-zed-slower requires hardware PMU counters ($PMU_REASON)"
    fi
    if [[ "$REQUIRE_PMU" -eq 1 ]]; then
        die "hardware PMU unavailable ($PMU_REASON); pass --allow-wall-fallback to override"
    fi
    warn "hardware PMU unavailable ($PMU_REASON); running wall-clock + heap fallback only"
    DO_PROFILE=0
fi

# ---------------------------------------------------------------------------
# Workspace & native measurement helpers (monotime launcher + LD_PRELOAD heap probe)
# ---------------------------------------------------------------------------
if [[ -n "$KEEP_WORK" ]]; then
    mkdir -p "$KEEP_WORK"
    WORK_DIR="$(cd "$KEEP_WORK" && pwd)"
    CLEANUP_WORK=0
else
    WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_pmu_bench.XXXXXX")"
    CLEANUP_WORK=1
fi

cleanup() {
    if [[ "$CLEANUP_WORK" -eq 1 && -n "${WORK_DIR:-}" && -d "$WORK_DIR" ]]; then
        rm -rf --one-file-system --preserve-root=all "$WORK_DIR"
    fi
}
trap cleanup EXIT

mkdir -p "$WORK_DIR/helpers" "$WORK_DIR/bin" "$WORK_DIR/pgo" "$WORK_DIR/out" "$WORK_DIR/perf"

# 1. Native CLOCK_MONOTONIC subprocess timer (zero perf/interpreter overhead on wall-clock pass)
cat > "$WORK_DIR/helpers/monotime_run.c" <<'EOF'
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: monotime_run <ns_out_file> <stdout_file> <cmd> [args...]\n");
        return 2;
    }
    const char *ns_path = argv[1];
    const char *out_path = argv[2];
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    pid_t pid = fork();
    if (pid < 0) {
        perror("fork");
        return 2;
    }
    if (pid == 0) {
        int fd = open(out_path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
        if (fd < 0) _exit(126);
        if (dup2(fd, STDOUT_FILENO) < 0) _exit(126);
        close(fd);
        execvp(argv[3], &argv[3]);
        _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) return 2;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    uint64_t ns = (uint64_t)(t1.tv_sec - t0.tv_sec) * 1000000000ULL
                + (uint64_t)(t1.tv_nsec - t0.tv_nsec);
    FILE *f = fopen(ns_path, "w");
    if (f) {
        fprintf(f, "%llu\n", (unsigned long long)ns);
        fclose(f);
    }
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
    return 1;
}
EOF
"$CC_NAME" -O2 -std=c99 "$WORK_DIR/helpers/monotime_run.c" -o "$WORK_DIR/helpers/monotime_run"

# 2. LD_PRELOAD counting allocator interposer (isolated pass -> exact heap bytes + peak RSS)
cat > "$WORK_DIR/helpers/heap_probe.c" <<'EOF'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <unistd.h>

typedef void *(*malloc_fn)(size_t);
typedef void *(*calloc_fn)(size_t, size_t);
typedef void *(*realloc_fn)(void *, size_t);
typedef void (*free_fn)(void *);
typedef int (*posix_memalign_fn)(void **, size_t, size_t);
typedef void *(*aligned_alloc_fn)(size_t, size_t);

static malloc_fn real_malloc = NULL;
static calloc_fn real_calloc = NULL;
static realloc_fn real_realloc = NULL;
static free_fn real_free = NULL;
static posix_memalign_fn real_posix_memalign = NULL;
static aligned_alloc_fn real_aligned_alloc = NULL;

static unsigned char boot_buf[131072];
static size_t boot_off = 0;
static __thread int in_hook = 0;
static volatile uint64_t g_alloc_bytes = 0;
static volatile uint64_t g_alloc_calls = 0;

static void resolve_syms(void) {
    if (real_malloc) return;
    in_hook = 1;
    real_malloc = (malloc_fn)dlsym(RTLD_NEXT, "malloc");
    real_calloc = (calloc_fn)dlsym(RTLD_NEXT, "calloc");
    real_realloc = (realloc_fn)dlsym(RTLD_NEXT, "realloc");
    real_free = (free_fn)dlsym(RTLD_NEXT, "free");
    real_posix_memalign = (posix_memalign_fn)dlsym(RTLD_NEXT, "posix_memalign");
    real_aligned_alloc = (aligned_alloc_fn)dlsym(RTLD_NEXT, "aligned_alloc");
    in_hook = 0;
}

static void *boot_alloc(size_t sz) {
    size_t aligned = (sz + 15u) & ~(size_t)15u;
    if (aligned == 0) aligned = 16u;
    if (boot_off + aligned > sizeof(boot_buf)) return NULL;
    void *p = boot_buf + boot_off;
    boot_off += aligned;
    return p;
}

static int is_boot_ptr(void *p) {
    return (unsigned char *)p >= boot_buf && (unsigned char *)p < boot_buf + sizeof(boot_buf);
}

void *malloc(size_t size) {
    if (in_hook) return boot_alloc(size);
    if (!real_malloc) resolve_syms();
    if (!real_malloc) return boot_alloc(size);
    in_hook = 1;
    void *p = real_malloc(size);
    in_hook = 0;
    if (p) {
        __atomic_fetch_add(&g_alloc_bytes, (uint64_t)size, __ATOMIC_RELAXED);
        __atomic_fetch_add(&g_alloc_calls, 1ULL, __ATOMIC_RELAXED);
    }
    return p;
}

void *calloc(size_t nmemb, size_t size) {
    size_t tot = (size != 0 && nmemb > SIZE_MAX / size) ? 0 : nmemb * size;
    if (in_hook) {
        void *p = boot_alloc(tot);
        if (p && tot > 0) memset(p, 0, tot);
        return p;
    }
    if (!real_calloc) resolve_syms();
    if (!real_calloc) {
        void *p = boot_alloc(tot);
        if (p && tot > 0) memset(p, 0, tot);
        return p;
    }
    in_hook = 1;
    void *p = real_calloc(nmemb, size);
    in_hook = 0;
    if (p) {
        __atomic_fetch_add(&g_alloc_bytes, (uint64_t)tot, __ATOMIC_RELAXED);
        __atomic_fetch_add(&g_alloc_calls, 1ULL, __ATOMIC_RELAXED);
    }
    return p;
}

void *realloc(void *ptr, size_t size) {
    if (in_hook) return boot_alloc(size);
    if (is_boot_ptr(ptr)) return malloc(size);
    if (!real_realloc) resolve_syms();
    if (!real_realloc) return boot_alloc(size);
    in_hook = 1;
    void *p = real_realloc(ptr, size);
    in_hook = 0;
    if (p && size > 0) {
        __atomic_fetch_add(&g_alloc_bytes, (uint64_t)size, __ATOMIC_RELAXED);
        __atomic_fetch_add(&g_alloc_calls, 1ULL, __ATOMIC_RELAXED);
    }
    return p;
}

int posix_memalign(void **memptr, size_t alignment, size_t size) {
    if (in_hook) return 12;
    if (!real_posix_memalign) resolve_syms();
    if (!real_posix_memalign) return 12;
    in_hook = 1;
    int rc = real_posix_memalign(memptr, alignment, size);
    in_hook = 0;
    if (rc == 0 && *memptr) {
        __atomic_fetch_add(&g_alloc_bytes, (uint64_t)size, __ATOMIC_RELAXED);
        __atomic_fetch_add(&g_alloc_calls, 1ULL, __ATOMIC_RELAXED);
    }
    return rc;
}

void *aligned_alloc(size_t alignment, size_t size) {
    if (in_hook) return boot_alloc(size);
    if (!real_aligned_alloc) resolve_syms();
    if (!real_aligned_alloc) return boot_alloc(size);
    in_hook = 1;
    void *p = real_aligned_alloc(alignment, size);
    in_hook = 0;
    if (p) {
        __atomic_fetch_add(&g_alloc_bytes, (uint64_t)size, __ATOMIC_RELAXED);
        __atomic_fetch_add(&g_alloc_calls, 1ULL, __ATOMIC_RELAXED);
    }
    return p;
}

void free(void *ptr) {
    if (!ptr || is_boot_ptr(ptr)) return;
    if (in_hook) return;
    if (!real_free) resolve_syms();
    if (!real_free) return;
    in_hook = 1;
    real_free(ptr);
    in_hook = 0;
}

__attribute__((destructor))
static void heap_probe_fini(void) {
    const char *out = getenv("ZED_HEAP_PROBE_OUT");
    if (!out || !out[0]) return;
    in_hook = 1;
    struct rusage ru;
    long maxrss_kib = 0;
    if (getrusage(RUSAGE_SELF, &ru) == 0) maxrss_kib = ru.ru_maxrss;
    int fd = open(out, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd >= 0) {
        char buf[128];
        int len = snprintf(buf, sizeof(buf), "%llu %llu %ld\n",
                           (unsigned long long)g_alloc_bytes,
                           (unsigned long long)g_alloc_calls,
                           maxrss_kib);
        if (len > 0) {
            ssize_t ignored = write(fd, buf, (size_t)len);
            (void)ignored;
        }
        close(fd);
    }
    in_hook = 0;
}
EOF
HEAP_PROBE_SO="$WORK_DIR/helpers/libheap_probe.so"
"$CC_NAME" -O2 -shared -fPIC "$WORK_DIR/helpers/heap_probe.c" -o "$HEAP_PROBE_SO" -ldl

# 3. Minimal C argv entry wrapper used only when pure-Zed zedc emits ET_REL `.o`
S1_ENTRY_C="$WORK_DIR/helpers/s1_cli_entry.c"
cat > "$S1_ENTRY_C" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
EOF

# ---------------------------------------------------------------------------
# Benchmark discovery (supports subdir & flat paired layouts in benchmarks/c_vs_zed/*)
# ---------------------------------------------------------------------------
BENCH_NAMES=()
BENCH_SLUGS=()
BENCH_C_SRCS=()
BENCH_ZED_SRCS=()
BENCH_CONFS=()
declare -A SEEN_BENCH_KEYS=()
declare -A SEEN_BENCH_SLUGS=()

bench_rel_key() {
    local src_path="$1"
    local rel="${src_path#"$BENCH_DIR"/}"
    printf '%s' "${rel%.c}"
}

bench_slug() {
    local key="$1"
    # Injective slug encoding over [A-Za-z0-9_./-]: _ -> _u, / -> __, . -> _d
    local s="${key//_/_u}"
    s="${s//\//__}"
    s="${s//./_d}"
    printf '%s' "$s"
}

register_bench_pair() {
    local bkey="$1"
    local c_src="$2"
    local z_src="$3"
    local conf="$4"
    local slug
    slug="$(bench_slug "$bkey")"
    if [[ -n "${SEEN_BENCH_KEYS[$bkey]:-}" ]]; then
        die "duplicate benchmark relative key detected: $bkey"
    fi
    if [[ -n "${SEEN_BENCH_SLUGS[$slug]:-}" ]]; then
        die "duplicate benchmark artifact slug '$slug' for '$bkey' and '${SEEN_BENCH_SLUGS[$slug]}'"
    fi
    SEEN_BENCH_KEYS["$bkey"]=1
    SEEN_BENCH_SLUGS["$slug"]="$bkey"
    BENCH_NAMES+=("$bkey")
    BENCH_SLUGS+=("$slug")
    BENCH_C_SRCS+=("$c_src")
    BENCH_ZED_SRCS+=("$z_src")
    BENCH_CONFS+=("$conf")
}

matches_only_filters() {
    local name="$1"
    if [[ "${#ONLY_FILTERS[@]}" -eq 0 ]]; then
        return 0
    fi
    local pat
    for pat in "${ONLY_FILTERS[@]}"; do
        # shellcheck disable=SC2053
        if [[ "$name" == $pat || "$name" == *"$pat"* ]]; then
            return 0
        fi
    done
    return 1
}

# Layout A: subdirectories under BENCH_DIR (either single `<dir>/<dir>.{c,zed}`
# or category subdirs like `algorithms/`, `nn_train/`, `systems/` containing
# multiple paired `<name>.c` + `<name>.zed` + `<name>.conf` files).
# Keyed strictly by relative path (without `.c`) so same-basename benchmarks in
# different directories (e.g. `chess_alphabeta/chess_alphabeta` vs `games/chess_alphabeta`)
# never overwrite each other's binaries, logs, or scorecard rows.
while IFS= read -r entry; do
    [[ -d "$entry" ]] || continue
    bdir="$(basename "$entry")"
    [[ "$bdir" == .* ]] && continue

    c_src=""
    for cand in "$entry/${bdir}.c" "$entry/c/main.c" "$entry/main.c"; do
        if [[ -f "$cand" ]]; then c_src="$cand"; break; fi
    done
    zed_src=""
    for cand in "$entry/${bdir}.zed" "$entry/zed/main.zed" "$entry/main.zed"; do
        if [[ -f "$cand" ]]; then zed_src="$cand"; break; fi
    done
    if [[ -n "$c_src" && -n "$zed_src" ]]; then
        bkey="$(bench_rel_key "$c_src")"
        matches_only_filters "$bkey" || matches_only_filters "$bdir" || continue
        conf=""
        for cand in "$entry/scale.conf" "$entry/bench.conf" "$entry/${bdir}.conf"; do
            if [[ -f "$cand" ]]; then conf="$cand"; break; fi
        done
        register_bench_pair "$bkey" "$c_src" "$zed_src" "$conf"
    else
        while IFS= read -r c_file; do
            [[ -f "$c_file" ]] || continue
            stem="$(basename "$c_file" .c)"
            [[ "$stem" == .* || "$stem" == "zed_entry" ]] && continue
            z_file="$entry/${stem}.zed"
            [[ -f "$z_file" ]] || continue
            bkey="$(bench_rel_key "$c_file")"
            matches_only_filters "$bkey" || matches_only_filters "$stem" || continue
            conf=""
            for cand in "$entry/${stem}.conf" "$entry/scale.conf" "$entry/bench.conf"; do
                if [[ -f "$cand" ]]; then conf="$cand"; break; fi
            done
            register_bench_pair "$bkey" "$c_file" "$z_file" "$conf"
        done < <(find "$entry" -mindepth 1 -maxdepth 1 -type f -name '*.c' | sort)
    fi
done < <(find "$BENCH_DIR" -mindepth 1 -maxdepth 1 -type d | sort)

# Layout B: flat paired `<name>.c` + `<name>.zed` directly inside BENCH_DIR
while IFS= read -r c_file; do
    [[ -f "$c_file" ]] || continue
    bname="$(basename "$c_file" .c)"
    [[ "$bname" == .* ]] && continue
    bkey="$(bench_rel_key "$c_file")"
    matches_only_filters "$bkey" || matches_only_filters "$bname" || continue
    z_file="$BENCH_DIR/${bname}.zed"
    if [[ -f "$z_file" ]]; then
        conf=""
        [[ -f "$BENCH_DIR/${bname}.conf" ]] && conf="$BENCH_DIR/${bname}.conf"
        register_bench_pair "$bkey" "$c_file" "$z_file" "$conf"
    fi
done < <(find "$BENCH_DIR" -mindepth 1 -maxdepth 1 -type f -name '*.c' | sort)

if [[ "${#BENCH_NAMES[@]}" -eq 0 ]]; then
    die "no paired (.c + .zed) benchmarks found in $BENCH_DIR"
fi

# ---------------------------------------------------------------------------
# Utility helpers: config loading, ELF detection, stats, formatting, JSON
# ---------------------------------------------------------------------------
load_bench_conf() {
    local conf_path="$1"
    DECLARED_1X=$CLI_DECLARED_1X
    DECLARED_8X=$CLI_DECLARED_8X
    BENCH_SCALE_1X="$DEFAULT_SCALE_1X"
    BENCH_SCALE_8X="$DEFAULT_SCALE_8X"
    BENCH_EXTRA_CFLAGS=""
    BENCH_EXTRA_ZED_FLAGS=""
    BENCH_COMPLEXITY="O(n)"
    [[ -n "$conf_path" && -f "$conf_path" ]] || return 0
    local line key val
    while IFS= read -r line || [[ -n "$line" ]]; do
        line="${line%%#*}"
        [[ "$line" =~ ^[[:space:]]*$ ]] && continue
        key="${line%%=*}"
        val="${line#*=}"
        key="$(printf '%s' "$key" | tr -d '[:space:]')"
        val="$(printf '%s' "$val" | sed -e 's/^[[:space:]]*//' -e 's/[[:space:]]*$//' -e 's/^"//' -e 's/"$//' -e "s/^'//" -e "s/'$//")"
        case "$key" in
            SCALE_1X)        BENCH_SCALE_1X="$val"; DECLARED_1X=1 ;;
            SCALE_8X)        BENCH_SCALE_8X="$val"; DECLARED_8X=1 ;;
            EXTRA_CFLAGS)    BENCH_EXTRA_CFLAGS="$val" ;;
            EXTRA_ZED_FLAGS) BENCH_EXTRA_ZED_FLAGS="$val" ;;
            COMPLEXITY)      BENCH_COMPLEXITY="$val" ;;
        esac
    done < "$conf_path"
}

# Read ELF64 e_type (1 = ET_REL relocatable .o, 2 = ET_EXEC, 3 = ET_DYN)
elf_e_type() {
    local path="$1"
    local magic
    magic="$(od -An -tx1 -N4 "$path" 2>/dev/null | tr -d ' \n')"
    if [[ "$magic" != "7f454c46" ]]; then
        echo "0"
        return 0
    fi
    od -An -tu2 -j16 -N2 "$path" 2>/dev/null | tr -d ' \n'
}

# Compute median or min over newline-separated numeric values (integers or floats)
reduce_series() {
    local mode="$1"
    local file="$2"
    sort -g "$file" | awk -v mode="$mode" '
        NF > 0 { a[++n] = $1 }
        END {
            if (n == 0) { print "n/a"; exit }
            if (mode == "min") { printf "%.6f\n", a[1]; exit }
            if (n % 2 == 1) printf "%.6f\n", a[(n + 1) / 2]
            else printf "%.6f\n", (a[n / 2] + a[n / 2 + 1]) / 2.0
        }
    '
}

reduce_int_series() {
    local mode="$1"
    local file="$2"
    sort -n "$file" | awk -v mode="$mode" '
        NF > 0 && $1 ~ /^[0-9]+$/ { a[++n] = $1 }
        END {
            if (n == 0) { print "n/a"; exit }
            if (mode == "min") { printf "%.0f\n", a[1]; exit }
            if (n % 2 == 1) printf "%.0f\n", a[(n + 1) / 2]
            else printf "%.0f\n", (a[n / 2] + a[n / 2 + 1]) / 2.0
        }
    '
}

fmt_int() {
    local v="$1"
    if [[ ! "$v" =~ ^-?[0-9]+$ ]]; then
        printf '%s' "$v"
        return
    fi
    awk -v n="$v" 'BEGIN {
        s = n
        neg = ""
        if (substr(s, 1, 1) == "-") { neg = "-"; s = substr(s, 2) }
        out = ""
        while (length(s) > 3) {
            out = "," substr(s, length(s) - 2) out
            s = substr(s, 1, length(s) - 3)
        }
        printf "%s%s%s", neg, s, out
    }'
}

json_escape() {
    ZED_JSON_VALUE="$1" LC_ALL=C awk 'BEGIN {
        for (i = 1; i < 32; i++) escape[sprintf("%c", i)] = sprintf("\\u%04x", i)
        escape["\\"] = "\\\\"
        escape["\""] = "\\\""
        value = ENVIRON["ZED_JSON_VALUE"]
        for (i = 1; i <= length(value); i++) {
            ch = substr(value, i, 1)
            printf "%s", (ch in escape ? escape[ch] : ch)
        }
    }'
}

# ---------------------------------------------------------------------------
# Compilers: C99 (with optional GCC/Clang PGO) & Pure-Zed (`zedc`)
# ---------------------------------------------------------------------------
compile_c_bench() {
    local name="$1"
    local src="$2"
    local out_bin="$3"
    local s1x="$4"
    local s8x="$5"
    local log_file="$WORK_DIR/out/${name}_c_build.log"

    local -a base_flags=(-std=c99 -O3 -march=native -ffp-contract=off -fno-omit-frame-pointer)
    if [[ "$C_LTO" -eq 1 ]]; then
        base_flags+=(-flto)
    fi
    if [[ -n "$EXTRA_CFLAGS_GLOBAL" ]]; then
        # shellcheck disable=SC2206
        base_flags+=($EXTRA_CFLAGS_GLOBAL)
    fi
    if [[ -n "$BENCH_EXTRA_CFLAGS" ]]; then
        # shellcheck disable=SC2206
        base_flags+=($BENCH_EXTRA_CFLAGS)
    fi

    if [[ "$C_PGO" -eq 0 ]]; then
        if ! "$CC_NAME" "${base_flags[@]}" "$src" -o "$out_bin" -lm >"$log_file" 2>&1; then
            return 1
        fi
        return 0
    fi

    # PGO build: generate -> Core-0 train -> use (verifying profile consumption)
    local pgo_dir="$WORK_DIR/pgo/${name}_c"
    rm -rf --one-file-system --preserve-root=all "$pgo_dir"
    mkdir -p "$pgo_dir"

    if [[ "$CC_NAME" == "gcc" ]]; then
        # CRITICAL: GCC encodes the `-o` basename into `.gcda` filenames, so both
        # `-fprofile-generate` and `-fprofile-use` MUST target the exact same `-o` path.
        if ! gcc "${base_flags[@]}" "-fprofile-generate=$pgo_dir" "$src" -o "$out_bin" -lm >"$log_file" 2>&1; then
            return 1
        fi
        if [[ "$PGO_TRAIN" == "1x" || "$PGO_TRAIN" == "both" ]]; then
            # shellcheck disable=SC2086
            taskset -c "$PIN_CORE" "$out_bin" $s1x >/dev/null 2>>"$log_file" || return 1
        fi
        if [[ "$PGO_TRAIN" == "8x" || "$PGO_TRAIN" == "both" ]]; then
            # shellcheck disable=SC2086
            taskset -c "$PIN_CORE" "$out_bin" $s8x >/dev/null 2>>"$log_file" || return 1
        fi
        if ! find "$pgo_dir" -name '*.gcda' -print -quit | grep -q .; then
            echo "PGO error: no .gcda profile generated in $pgo_dir" >>"$log_file"
            return 1
        fi
        if ! gcc "${base_flags[@]}" "-fprofile-use=$pgo_dir" -fprofile-correction -Werror=missing-profile \
                "$src" -o "$out_bin" -lm >>"$log_file" 2>&1; then
            return 1
        fi
    else
        # Clang PGO
        if ! clang "${base_flags[@]}" "-fprofile-generate=$pgo_dir" "$src" -o "$out_bin" -lm >"$log_file" 2>&1; then
            return 1
        fi
        if [[ "$PGO_TRAIN" == "1x" || "$PGO_TRAIN" == "both" ]]; then
            # shellcheck disable=SC2086
            LLVM_PROFILE_FILE="$pgo_dir/train_1x_%p.profraw" \
                taskset -c "$PIN_CORE" "$out_bin" $s1x >/dev/null 2>>"$log_file" || return 1
        fi
        if [[ "$PGO_TRAIN" == "8x" || "$PGO_TRAIN" == "both" ]]; then
            # shellcheck disable=SC2086
            LLVM_PROFILE_FILE="$pgo_dir/train_8x_%p.profraw" \
                taskset -c "$PIN_CORE" "$out_bin" $s8x >/dev/null 2>>"$log_file" || return 1
        fi
        if ! llvm-profdata merge -output="$pgo_dir/merged.profdata" "$pgo_dir"/*.profraw >>"$log_file" 2>&1; then
            return 1
        fi
        if ! clang "${base_flags[@]}" "-fprofile-use=$pgo_dir/merged.profdata" \
                "$src" -o "$out_bin" -lm >>"$log_file" 2>&1; then
            return 1
        fi
    fi
}

ensure_pure_rt_for_bench() {
    local log_file="$1"
    if [[ "$PURE_RT_READY" -eq 1 ]]; then
        return 0
    fi
    if [[ -z "$LD_BIN" ]]; then
        local cand
        for cand in ld.lld ld; do
            if command -v "$cand" >/dev/null 2>&1; then
                LD_BIN="$cand"
                break
            fi
        done
    fi
    [[ -n "$LD_BIN" ]] || { echo "no pure static ELF linker (ld.lld or ld) found on PATH" >>"$log_file"; return 1; }
    if [[ -z "$PURE_RT_ARCHIVE" && -z "$PURE_START_OBJ" && -n "$ZEDC" ]]; then
        local sib_rt
        sib_rt="$(cd "$(dirname "$ZEDC")/.." 2>/dev/null && pwd)/lib/zed/rt"
        if [[ -s "${sib_rt}/libzed_rt_pure.a" && -s "${sib_rt}/zed_start.o" ]]; then
            PURE_RT_ARCHIVE="${sib_rt}/libzed_rt_pure.a"
            PURE_START_OBJ="${sib_rt}/zed_start.o"
        fi
    fi
    if [[ -n "$PURE_RT_ARCHIVE" && -z "$PURE_START_OBJ" ]]; then
        PURE_START_OBJ="$(dirname "$PURE_RT_ARCHIVE")/zed_start.o"
    elif [[ -z "$PURE_RT_ARCHIVE" && -n "$PURE_START_OBJ" ]]; then
        PURE_RT_ARCHIVE="$(dirname "$PURE_START_OBJ")/libzed_rt_pure.a"
    fi
    if [[ -z "$PURE_RT_ARCHIVE" || -z "$PURE_START_OBJ" ]]; then
        bash "$BUILD_RELEASE_SCRIPT" stage-pure-rt \
            --stage-dir "$WORK_DIR/pure_rt_stage" \
            --compiler "$ZEDC" >>"$log_file" 2>&1 || return 1
        PURE_RT_ARCHIVE="$WORK_DIR/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
        PURE_START_OBJ="$WORK_DIR/pure_rt_stage/lib/zed/rt/zed_start.o"
    fi
    [[ -s "$PURE_RT_ARCHIVE" ]] || { echo "missing pure-Zed runtime archive: $PURE_RT_ARCHIVE" >>"$log_file"; return 1; }
    [[ -s "$PURE_START_OBJ" ]] || { echo "missing pure-Zed startup object: $PURE_START_OBJ" >>"$log_file"; return 1; }
    PURE_RT_READY=1
}

link_zed_obj_with_shim() {
    local obj_path="$1"
    local out_bin="$2"
    local log_file="$3"
    if [[ "$EXPLICIT_ZERO_C_SHIM" -eq 1 && "$USE_LEGACY_RT_SHIM" -eq 1 ]]; then
        echo "--zero-c-shim forbids --legacy-c-shim / --rt-shim" >>"$log_file"
        return 1
    fi
    if [[ "$USE_LEGACY_RT_SHIM" -eq 0 ]]; then
        ensure_pure_rt_for_bench "$log_file" || return 1
        "$LD_BIN" -static -nostdlib --build-id=none -e _start \
            --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap \
            "$PURE_START_OBJ" "$obj_path" \
            --start-group "$PURE_RT_ARCHIVE" --end-group \
            -o "$out_bin" >>"$log_file" 2>&1 || return 1
        chmod 0755 "$out_bin"
        return 0
    fi
    local legacy_shim="${RT_SHIM:-$ROOT_DIR/zed/selfhost/stage1_driver/rt_shim.c}"
    [[ -f "$legacy_shim" ]] || { echo "legacy rt_shim not found at $legacy_shim (omit --legacy-c-shim to use default pure-Zed libzed_rt_pure.a + zed_start.o)" >>"$log_file"; return 1; }
    "$CC_NAME" -O3 -march=native -g0 -no-pie -fno-strict-aliasing -fno-omit-frame-pointer \
        -Wl,--build-id=none "$S1_ENTRY_C" "$legacy_shim" "$obj_path" -o "$out_bin" -lm >>"$log_file" 2>&1
}

compile_zed_once() {
    local src="$1"
    local out_bin="$2"
    local log_file="$3"
    shift 3
    local -a extra_pgo=("$@")

    local -a zflags=(--dot-assign --opt speed)
    local -a user_extra_flags=()
    if [[ -n "$ZED_FLAGS" ]]; then
        # shellcheck disable=SC2206
        zflags+=($ZED_FLAGS)
        # shellcheck disable=SC2206
        user_extra_flags+=($ZED_FLAGS)
    fi
    if [[ -n "$BENCH_EXTRA_ZED_FLAGS" ]]; then
        # shellcheck disable=SC2206
        zflags+=($BENCH_EXTRA_ZED_FLAGS)
        # shellcheck disable=SC2206
        user_extra_flags+=($BENCH_EXTRA_ZED_FLAGS)
    fi
    if [[ "${#extra_pgo[@]}" -gt 0 ]]; then
        zflags+=("${extra_pgo[@]}")
        user_extra_flags+=("${extra_pgo[@]}")
    fi

    if [[ "$ZED_MODE" == "emit-obj" ]]; then
        if [[ "${#user_extra_flags[@]}" -gt 0 ]]; then
            echo "error: emit-obj mode does not support extra Zed flags: ${user_extra_flags[*]}" >>"$log_file"
            warn "emit-obj mode does not support extra Zed flags (${user_extra_flags[*]}); refusing to ignore them"
            return 1
        fi
        local obj_path="${out_bin}.o"
        "$ZEDC" emit-obj "$src" "$obj_path" >>"$log_file" 2>&1 || return 1
        link_zed_obj_with_shim "$obj_path" "$out_bin" "$log_file" || return 1
        return 0
    fi

    # Keep symbols unstripped so `perf record`/`perf report` resolves Zed function names cleanly
    if "$ZEDC" build "${zflags[@]}" -o "$out_bin" "$src" >>"$log_file" 2>&1; then
        local etype
        etype="$(elf_e_type "$out_bin")"
        if [[ "$etype" == "1" ]]; then
            # Pure-Zed stage1/stage2 `build` emitted relocatable ELF64 `.o`; link against pure-Zed runtime (or explicit legacy shim)
            mv "$out_bin" "${out_bin}.o"
            link_zed_obj_with_shim "${out_bin}.o" "$out_bin" "$log_file" || return 1
        fi
        chmod +x "$out_bin"
        return 0
    fi

    if [[ "$ZED_MODE" == "auto" ]]; then
        if [[ "${#user_extra_flags[@]}" -gt 0 ]]; then
            echo "error: build failed and auto emit-obj fallback cannot honor extra Zed flags: ${user_extra_flags[*]}" >>"$log_file"
            warn "build failed and auto emit-obj fallback refuses to drop extra Zed flags: ${user_extra_flags[*]}"
            return 1
        fi
        local obj_path="${out_bin}.o"
        if "$ZEDC" emit-obj "$src" "$obj_path" >>"$log_file" 2>&1; then
            link_zed_obj_with_shim "$obj_path" "$out_bin" "$log_file" || return 1
            chmod +x "$out_bin"
            return 0
        fi
    fi
    return 1
}

compile_zed_bench() {
    local name="$1"
    local src="$2"
    local out_bin="$3"
    local s1x="$4"
    local s8x="$5"
    local log_file="$WORK_DIR/out/${name}_zed_build.log"
    : > "$log_file"

    if [[ "$ZED_PGO" -eq 0 ]]; then
        compile_zed_once "$src" "$out_bin" "$log_file"
        return $?
    fi

    local pgo_dir="$WORK_DIR/pgo/${name}_zed"
    rm -rf --one-file-system --preserve-root=all "$pgo_dir"
    mkdir -p "$pgo_dir"

    compile_zed_once "$src" "$out_bin" "$log_file" "${ZED_PGO_GEN_FLAG}=${pgo_dir}" || return 1
    if [[ "$PGO_TRAIN" == "1x" || "$PGO_TRAIN" == "both" ]]; then
        # shellcheck disable=SC2086
        LLVM_PROFILE_FILE="$pgo_dir/zed_1x_%p.profraw" \
            taskset -c "$PIN_CORE" "$out_bin" $s1x >/dev/null 2>>"$log_file" || return 1
    fi
    if [[ "$PGO_TRAIN" == "8x" || "$PGO_TRAIN" == "both" ]]; then
        # shellcheck disable=SC2086
        LLVM_PROFILE_FILE="$pgo_dir/zed_8x_%p.profraw" \
            taskset -c "$PIN_CORE" "$out_bin" $s8x >/dev/null 2>>"$log_file" || return 1
    fi
    local prof_target="$pgo_dir"
    if ls "$pgo_dir"/*.profraw >/dev/null 2>&1 && command -v llvm-profdata >/dev/null 2>&1; then
        llvm-profdata merge -output="$pgo_dir/merged.profdata" "$pgo_dir"/*.profraw >>"$log_file" 2>&1 || return 1
        prof_target="$pgo_dir/merged.profdata"
    fi
    compile_zed_once "$src" "$out_bin" "$log_file" "$ZED_PGO_USE_FLAG" "$prof_target"
}

# ---------------------------------------------------------------------------
# PMU, Wall-Clock, Heap-Byte, Parity & Hotspot Measurement Helpers
# ---------------------------------------------------------------------------
parse_perf_csv_val() {
    local csv="$1"
    local pat="$2"
    # Returns "<value>|<pct_running>" or "ERR|0"
    awk -F, -v pat="$pat" '
        $3 ~ pat {
            if ($1 ~ /^[0-9]+$/ && $5 ~ /^100\.00$/) {
                print $1 "|" $5
                found = 1
                exit
            }
        }
        END { if (!found) print "ERR|0" }
    ' "$csv"
}

# Run perf stat pinned on PIN_CORE with fail-closed 100.00% non-multiplexing enforcement
run_perf_stat_strict() {
    local events="$1"
    local csv_out="$2"
    local bin="$3"
    local arg_str="$4"
    local attempt=1
    local max_attempts=3
    local need_count
    need_count="$(awk -v s="$events" 'BEGIN{print split(s,a,",")}')"

    while [[ "$attempt" -le "$max_attempts" ]]; do
        : > "$csv_out"
        # Put `taskset` OUTSIDE `perf stat` so `taskset` itself contributes 0 PMU counts.
        # shellcheck disable=SC2086
        if ! taskset -c "$PIN_CORE" perf stat -x, -e "$events" -o "$csv_out" -- \
                "$bin" $arg_str >/dev/null 2>&1; then
            return 1
        fi
        # Verify every event is numeric AND 100.00% active (zero kernel multiplexing)
        if awk -F, -v need="$need_count" '
            $1 ~ /^[0-9]+$/ && $5 ~ /^100\.00$/ { ok++ }
            END { exit !(ok == need) }
        ' "$csv_out"; then
            return 0
        fi
        attempt=$((attempt + 1))
    done
    return 2
}

# Measure one (binary, scale_arg) pair across isolated passes:
#   Pass 0: Warmup (untimed)
#   Pass 1: Clean wall-clock ms (`monotime_run`, pinned Core 0, SAMPLES runs)
#   Pass 2: PMU Group A (`instructions:u,cycles:u,branches:u,branch-misses:u`, SAMPLES runs)
#   Pass 3: PMU Group B (`L1-dcache-load-misses:u` + LLC event, SAMPLES runs)
#   Pass 4: Heap bytes + Peak RSS (`LD_PRELOAD=libheap_probe.so`, 1 clean pass)
# Sets globals: M_INSNS M_CYCLES M_IPC M_BRANCHES M_BMISS M_BMISS_PCT M_L1MISS M_LLCMISS
#               M_HEAP_BYTES M_HEAP_CALLS M_RSS_KIB M_WALL_MS M_PMU_ERR
measure_binary_scale() {
    local tag="$1"
    local bin="$2"
    local arg_str="$3"

    M_INSNS="n/a"; M_CYCLES="n/a"; M_IPC="n/a"
    M_BRANCHES="n/a"; M_BMISS="n/a"; M_BMISS_PCT="n/a"
    M_L1MISS="n/a"; M_LLCMISS="n/a"
    M_HEAP_BYTES="n/a"; M_HEAP_CALLS="n/a"; M_RSS_KIB="n/a"
    M_WALL_MS="n/a"; M_PMU_ERR=0; M_PROBE_ERR=0; M_PROBE_MSG=""

    local tmp_pfx="$WORK_DIR/out/m_${tag}"
    local ns_list="${tmp_pfx}_ns.txt"
    local ins_list="${tmp_pfx}_ins.txt"
    local cyc_list="${tmp_pfx}_cyc.txt"
    local br_list="${tmp_pfx}_br.txt"
    local bm_list="${tmp_pfx}_bm.txt"
    local l1_list="${tmp_pfx}_l1.txt"
    local llc_list="${tmp_pfx}_llc.txt"
    : > "$ns_list"; : > "$ins_list"; : > "$cyc_list"; : > "$br_list"
    : > "$bm_list"; : > "$l1_list"; : > "$llc_list"

    # Pass 0: Untimed warmup on PIN_CORE
    local w=0
    while [[ "$w" -lt "$WARMUP" ]]; do
        # shellcheck disable=SC2086
        taskset -c "$PIN_CORE" "$bin" $arg_str >/dev/null 2>&1 || { M_PMU_ERR=1; return 1; }
        w=$((w + 1))
    done

    # Pass 1: Clean wall-clock measurement via native CLOCK_MONOTONIC launcher
    local s=1
    while [[ "$s" -le "$SAMPLES" ]]; do
        local ns_file="${tmp_pfx}_ns_${s}.txt"
        # shellcheck disable=SC2086
        taskset -c "$PIN_CORE" "$WORK_DIR/helpers/monotime_run" "$ns_file" /dev/null "$bin" $arg_str \
            2>/dev/null || { M_PMU_ERR=1; return 1; }
        cat "$ns_file" >> "$ns_list"
        s=$((s + 1))
    done
    local wall_ns
    wall_ns="$(reduce_series "$STAT_MODE" "$ns_list")"
    M_WALL_MS="$(awk -v ns="$wall_ns" 'BEGIN { if (ns ~ /^[0-9.]+$/) printf "%.3f", ns / 1000000.0; else print "n/a" }')"

    # Pass 2 & 3: Hardware PMU passes (split non-multiplexed groups)
    if [[ "$PMU_OK" -eq 1 ]]; then
        local csv="${tmp_pfx}_perf.csv"
        s=1
        while [[ "$s" -le "$SAMPLES" ]]; do
            if ! run_perf_stat_strict "instructions:u,cycles:u,branches:u,branch-misses:u" "$csv" "$bin" "$arg_str"; then
                M_PMU_ERR=2
                return 2
            fi
            local vi vc vb vm
            vi="$(parse_perf_csv_val "$csv" '^instructions')"
            vc="$(parse_perf_csv_val "$csv" '^cycles')"
            vb="$(parse_perf_csv_val "$csv" '^branches')"
            vm="$(parse_perf_csv_val "$csv" '^branch-misses')"
            if [[ ! "${vi%%|*}" =~ ^[0-9]+$ || ! "${vc%%|*}" =~ ^[0-9]+$ || ! "${vb%%|*}" =~ ^[0-9]+$ || ! "${vm%%|*}" =~ ^[0-9]+$ ]]; then
                M_PMU_ERR=2
                return 2
            fi
            echo "${vi%%|*}" >> "$ins_list"
            echo "${vc%%|*}" >> "$cyc_list"
            echo "${vb%%|*}" >> "$br_list"
            echo "${vm%%|*}" >> "$bm_list"
            s=$((s + 1))
        done

        # Coupled selection for min mode (take the sample index with min instructions), or median
        if [[ "$STAT_MODE" == "min" ]]; then
            local best_idx
            best_idx="$(awk 'NR == 1 || $1 < m { m = $1; idx = NR } END { print idx }' "$ins_list")"
            M_INSNS="$(sed -n "${best_idx}p" "$ins_list")"
            M_CYCLES="$(sed -n "${best_idx}p" "$cyc_list")"
            M_BRANCHES="$(sed -n "${best_idx}p" "$br_list")"
            M_BMISS="$(sed -n "${best_idx}p" "$bm_list")"
        else
            M_INSNS="$(reduce_int_series median "$ins_list")"
            M_CYCLES="$(reduce_int_series median "$cyc_list")"
            M_BRANCHES="$(reduce_int_series median "$br_list")"
            M_BMISS="$(reduce_int_series median "$bm_list")"
        fi

        M_IPC="$(awk -v i="$M_INSNS" -v c="$M_CYCLES" 'BEGIN {
            if (i ~ /^[0-9]+$/ && c ~ /^[0-9]+$/ && c > 0) printf "%.2f", i / c; else print "n/a"
        }')"
        M_BMISS_PCT="$(awk -v m="$M_BMISS" -v b="$M_BRANCHES" 'BEGIN {
            if (m ~ /^[0-9]+$/ && b ~ /^[0-9]+$/ && b > 0) printf "%.2f%%", (m * 100.0) / b; else print "n/a"
        }')"

        # Group B: Cache hierarchy misses (L1d + LLC)
        if [[ "$HAVE_L1_EVENT" -eq 1 || -n "$LLC_EVENT" ]]; then
            s=1
            while [[ "$s" -le "$SAMPLES" ]]; do
                if [[ "$GROUP_B_SPLIT" -eq 0 ]]; then
                    if ! run_perf_stat_strict "${L1_EVENT},${LLC_EVENT}" "$csv" "$bin" "$arg_str"; then
                        M_PMU_ERR=2
                        return 2
                    fi
                    local vl1 vllc
                    vl1="$(parse_perf_csv_val "$csv" 'L1-dcache-load-misses')"
                    vllc="$(parse_perf_csv_val "$csv" "${LLC_EVENT%%:*}")"
                    echo "${vl1%%|*}" >> "$l1_list"
                    echo "${vllc%%|*}" >> "$llc_list"
                else
                    if [[ "$HAVE_L1_EVENT" -eq 1 ]]; then
                        if ! run_perf_stat_strict "$L1_EVENT" "$csv" "$bin" "$arg_str"; then
                            M_PMU_ERR=2
                            return 2
                        fi
                        local vl1
                        vl1="$(parse_perf_csv_val "$csv" 'L1-dcache-load-misses')"
                        echo "${vl1%%|*}" >> "$l1_list"
                    fi
                    if [[ -n "$LLC_EVENT" ]]; then
                        if ! run_perf_stat_strict "$LLC_EVENT" "$csv" "$bin" "$arg_str"; then
                            M_PMU_ERR=2
                            return 2
                        fi
                        local vllc
                        vllc="$(parse_perf_csv_val "$csv" "${LLC_EVENT%%:*}")"
                        echo "${vllc%%|*}" >> "$llc_list"
                    fi
                fi
                s=$((s + 1))
            done
            [[ -s "$l1_list" ]] && M_L1MISS="$(reduce_int_series "$STAT_MODE" "$l1_list")"
            [[ -s "$llc_list" ]] && M_LLCMISS="$(reduce_int_series "$STAT_MODE" "$llc_list")"
        fi
    fi

    # Pass 4: Exact heap bytes + peak RSS (isolated from PMU/wall passes; fail-visible, never swallowed)
    local heap_out="${tmp_pfx}_heap.txt"
    local heap_err="${tmp_pfx}_heap.err"
    rm -f "$heap_out" "$heap_err"
    local heap_rc=0
    # shellcheck disable=SC2086
    ZED_HEAP_PROBE_OUT="$heap_out" LD_PRELOAD="$HEAP_PROBE_SO" \
        taskset -c "$PIN_CORE" "$bin" $arg_str >/dev/null 2>"$heap_err" || heap_rc=$?
    if [[ "$heap_rc" -eq 0 && -s "$heap_out" ]]; then
        local hb_raw hc_raw rss_raw
        read -r hb_raw hc_raw rss_raw < "$heap_out"
        if [[ "$hb_raw" =~ ^[0-9]+$ && "$hc_raw" =~ ^[0-9]+$ && "$rss_raw" =~ ^[0-9]+$ ]]; then
            M_HEAP_BYTES="$hb_raw"
            M_HEAP_CALLS="$hc_raw"
            M_RSS_KIB="$rss_raw"
        else
            M_PROBE_ERR=1
            M_PROBE_MSG="LD_PRELOAD heap probe wrote malformed output: '$hb_raw $hc_raw $rss_raw'"
            warn "[${tag}] ${M_PROBE_MSG}"
        fi
    else
        M_PROBE_ERR=1
        local heap_detail
        heap_detail="$(head -n 1 "$heap_err" 2>/dev/null || true)"
        M_PROBE_MSG="LD_PRELOAD heap probe failed (rc=${heap_rc}${heap_detail:+: $heap_detail})"
        warn "[${tag}] ${M_PROBE_MSG}"
        if [[ -x /usr/bin/time ]]; then
            local tfile="${tmp_pfx}_rss.txt"
            local terr="${tmp_pfx}_rss.err"
            local time_rc=0
            # shellcheck disable=SC2086
            /usr/bin/time -v -o "$tfile" taskset -c "$PIN_CORE" "$bin" $arg_str >/dev/null 2>"$terr" || time_rc=$?
            if [[ "$time_rc" -eq 0 && -s "$tfile" ]]; then
                M_RSS_KIB="$(awk -F: '/Maximum resident set size/ {gsub(/[^0-9]/,"",$2); print $2; exit}' "$tfile")"
                M_RSS_KIB="${M_RSS_KIB:-n/a}"
            else
                warn "[${tag}] /usr/bin/time RSS fallback failed (rc=${time_rc})"
            fi
        fi
    fi
    return 0
}

# Profile a binary on PIN_CORE with adaptive sample period (~2000 instruction samples)
# and extract top-N hotspot functions via `perf report --stdio`.
# Writes pipe-delimited rows `rank|overhead|samples|symbol` to `$out_tsv`.
# Returns non-zero and logs diagnostics if `perf record` or `perf report` fails (never swallowed).
profile_top_hotspots() {
    local tag="$1"
    local bin="$2"
    local arg_str="$3"
    local insns_est="$4"
    local out_tsv="$5"
    : > "$out_tsv"

    [[ "$DO_PROFILE" -eq 1 && "$HAVE_PERF_RECORD" -eq 1 ]] || return 0

    local perf_data="$WORK_DIR/perf/${tag}.perf.data"
    local report_txt="$WORK_DIR/perf/${tag}.report.txt"
    local rec_err="$WORK_DIR/perf/${tag}.record.err"
    local rep_err="$WORK_DIR/perf/${tag}.report.err"

    # Compute adaptive instruction period targeting ~1000 samples (clamped to [50000, 10000000]
    # to stay below kernel NMI throttling limits while resolving short and long workloads cleanly).
    local period=100000
    if [[ "$insns_est" =~ ^[0-9]+$ && "$insns_est" -gt 0 ]]; then
        period=$(( insns_est / 1000 ))
        (( period < 50000 )) && period=50000
        (( period > 10000000 )) && period=10000000
    fi

    # Put `taskset` OUTSIDE `perf record` so `taskset` is excluded from recorded samples.
    local rec_rc=0
    # shellcheck disable=SC2086
    taskset -c "$PIN_CORE" perf record -e instructions:u -c "$period" -o "$perf_data" -- \
        "$bin" $arg_str >/dev/null 2>"$rec_err" || rec_rc=$?
    if [[ "$rec_rc" -ne 0 || ! -s "$perf_data" ]]; then
        warn "[${tag}] perf record failed (rc=${rec_rc}): $(head -n 1 "$rec_err" 2>/dev/null || echo 'no output')"
        return 1
    fi

    local rep_rc=0
    perf report -i "$perf_data" --stdio --no-children --sort=dso,symbol --percent-limit=0.1 -n \
        > "$report_txt" 2>"$rep_err" || rep_rc=$?
    if [[ "$rep_rc" -ne 0 ]]; then
        warn "[${tag}] perf report failed (rc=${rep_rc}): $(head -n 1 "$rep_err" 2>/dev/null || echo 'no output')"
        return 1
    fi

    awk -v topn="$TOP_HOTSPOTS" '
        /^[[:space:]]*[0-9]+\.[0-9]+%/ {
            pct = $1
            samples = $2
            dso = $3
            domain = $4
            # Columns: <overhead%> <samples> <dso> <[.]|[k]|...> <symbol...>
            sym = ""
            for (i = 5; i <= NF; i++) {
                if ($i == "-" || $i ~ /^\[/) break
                sym = (sym == "" ? $i : sym " " $i)
            }
            if (sym == "") sym = domain
            if (domain == "[k]" && sym ~ /^0+$/) {
                label = "<kernel-skid>"
            } else {
                label = sym " (" dso ")"
            }
            rank++
            printf "%d|%s|%s|%s\n", rank, pct, samples, label
            if (rank >= topn) exit
        }
    ' "$report_txt" > "$out_tsv"
    return 0
}

# Canonicalize and validate COMPLEXITY strings strictly (case-insensitive normalized;
# fail closed on unknown classes instead of silently defaulting to O(n)).
canonicalize_complexity_class() {
    local raw="$1"
    local norm
    norm="$(printf '%s' "$raw" \
        | tr '[:upper:]' '[:lower:]' \
        | sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//; s/[[:space:]]+/ /g; s/\([[:space:]]+/(/g; s/[[:space:]]+\)/)/g')"
    case "$norm" in
        "o(1)")       echo "O(1)" ;;
        "o(log n)")   echo "O(log n)" ;;
        "o(n)")       echo "O(n)" ;;
        "o(n log n)") echo "O(n log n)" ;;
        "o(n^2)")     echo "O(n^2)" ;;
        "o(n^3)")     echo "O(n^3)" ;;
        *)            return 1 ;;
    esac
}

# Evaluate `1x -> 8x` scaling gate with canonical thresholds:
#   O(1) <= 1.5x, O(log n) <= 2.0x, O(n) <= 10.5x, O(n log n) <= 16.0x,
#   O(n^2) <= 75.0x, O(n^3) <= 600.0x.
# When optional C99 reference counts (ref_v1, ref_v8) are supplied, also applies the fair
# relative Zed-vs-C growth bound `zed_growth <= max(cap, c_growth * 1.15)` so benchmarks whose
# C baseline legitimately grows faster than the nominal label pass if Zed tracks C, while still
# failing closed whenever Zed grows super-linearly faster than C.
# Rejects unknown complexity classes fail-closed.
# Output format: "<ratio>|<rel_vs_c>|<verdict>"
eval_scale_gate() {
    local raw_complexity="$1"
    local v1="$2"
    local v8="$3"
    local ref_v1="${4:-}"
    local ref_v8="${5:-}"
    local complexity
    if ! complexity="$(canonicalize_complexity_class "$raw_complexity")"; then
        echo "error: unknown complexity class '$raw_complexity'" >&2
        echo "n/a|n/a|FAIL (UNKNOWN COMPLEXITY: $raw_complexity)"
        return 1
    fi
    if [[ ! "$v1" =~ ^[0-9]+$ || ! "$v8" =~ ^[0-9]+$ || "$v1" -le 0 ]]; then
        echo "n/a|n/a|n/a"
        return 0
    fi
    awk -v c="$complexity" -v a="$v1" -v b="$v8" -v ref_a="$ref_v1" -v ref_b="$ref_v8" 'BEGIN {
        if (c == "O(1)")           { pref = 1.5;   cap = 1.5;   pref_s = "1.5x";   cap_s = "1.5x" }
        else if (c == "O(log n)")  { pref = 2.0;   cap = 2.0;   pref_s = "2.0x";   cap_s = "2.0x" }
        else if (c == "O(n)")      { pref = 9.0;   cap = 10.5;  pref_s = "9.0x";   cap_s = "10.5x" }
        else if (c == "O(n log n)"){ pref = 14.0;  cap = 16.0;  pref_s = "14.0x";  cap_s = "16.0x" }
        else if (c == "O(n^2)")    { pref = 70.0;  cap = 75.0;  pref_s = "70.0x";  cap_s = "75.0x" }
        else if (c == "O(n^3)")    { pref = 576.0; cap = 600.0; pref_s = "576.0x"; cap_s = "600.0x" }
        else {
            print "error: unknown complexity class: " c > "/dev/stderr"
            exit 2
        }

        r = b / a
        rstr = sprintf("%.2fx", r)
        has_ref = (ref_a ~ /^[0-9]+$/ && ref_b ~ /^[0-9]+$/ && ref_a > 0 && ref_b > 0)
        rel_str = "n/a"
        eff_cap = cap
        c_relaxed = 0

        if (has_ref) {
            c_r = ref_b / ref_a
            rel = r / c_r
            rel_str = sprintf("%.2fx", rel)
            c_bound = c_r * 1.15
            if (c_bound > eff_cap) {
                eff_cap = c_bound
                c_relaxed = 1
            }
        }

        if (r <= pref) {
            verdict = sprintf("PASS (<=%s)", pref_s)
        } else if (r <= cap) {
            verdict = sprintf("WARN (%s-%s)", pref_s, cap_s)
        } else if (c_relaxed && r <= eff_cap) {
            verdict = sprintf("PASS (<=1.15x C growth: %s, C=%.2fx)", rel_str, c_r)
        } else if (c_relaxed) {
            verdict = sprintf("FAIL (>%.2fx; >1.15x C growth: %s, C=%.2fx)", eff_cap, rel_str, c_r)
        } else if (has_ref) {
            verdict = sprintf("FAIL (>%s; Zed/C growth=%s)", cap_s, rel_str)
        } else {
            verdict = sprintf("FAIL (>%s)", cap_s)
        }
        print rstr "|" rel_str "|" verdict
    }'
}

# ---------------------------------------------------------------------------
# Main benchmark execution loop
# ---------------------------------------------------------------------------
SCORECARD_ROWS="$WORK_DIR/out/scorecard_rows.md"
FLAGGED_ROWS="$WORK_DIR/out/flagged_rows.md"
SCALING_ROWS="$WORK_DIR/out/scaling_rows.md"
HOTSPOTS_MD="$WORK_DIR/out/hotspots.md"
JSON_ROWS="$WORK_DIR/out/results.jsonl"
JSON_SCALING_ROWS="$WORK_DIR/out/scaling.jsonl"
: > "$SCORECARD_ROWS"; : > "$FLAGGED_ROWS"; : > "$SCALING_ROWS"; : > "$HOTSPOTS_MD"
: > "$JSON_ROWS"; : > "$JSON_SCALING_ROWS"

TOTAL_BENCHES="${#BENCH_NAMES[@]}"
EXPECTED_PAIRS=0
TOTAL_HARD_FAILS=0
TOTAL_MEASURED_PAIRS=0
TOTAL_MEASURED_INSNS=0
TOTAL_MEASURED_CYCLES=0
TOTAL_FLAGGED_ZED_SLOWER=0
TOTAL_FLAGGED_ZED_SLOWER_INSNS=0
TOTAL_FLAGGED_ZED_SLOWER_CYCLES=0
TOTAL_SCALE_FAILS=0
TOTAL_PROBE_FAILS=0
TOTAL_PROFILE_FAILS=0

echo "[bench_c_vs_zed_pmu] Running $TOTAL_BENCHES benchmark(s) pinned on Core $PIN_CORE (CC=$CC_NAME, C_PGO=$C_PGO, ZED_PGO=$ZED_PGO, samples=$SAMPLES, stat=$STAT_MODE)" >&2

idx=0
while [[ "$idx" -lt "$TOTAL_BENCHES" ]]; do
    bname="${BENCH_NAMES[$idx]}"
    bslug="${BENCH_SLUGS[$idx]}"
    c_src="${BENCH_C_SRCS[$idx]}"
    z_src="${BENCH_ZED_SRCS[$idx]}"
    bconf="${BENCH_CONFS[$idx]}"
    load_bench_conf "$bconf"
    if (( DECLARED_1X && DECLARED_8X )) && [[ "$BENCH_SCALE_1X" != "$BENCH_SCALE_8X" ]]; then
        scale_labels=(1x 8x)
        scale_description="1x='$BENCH_SCALE_1X', 8x='$BENCH_SCALE_8X', class=$BENCH_COMPLEXITY"
    else
        scale_labels=(baseline)
        scale_description="baseline='$BENCH_SCALE_1X'"
        BENCH_SCALE_8X="$BENCH_SCALE_1X"
    fi
    EXPECTED_PAIRS=$((EXPECTED_PAIRS + ${#scale_labels[@]}))

    echo "[bench_c_vs_zed_pmu] ($((idx + 1))/$TOTAL_BENCHES) $bname [$scale_description]" >&2

    if ! BENCH_COMPLEXITY_CANON="$(canonicalize_complexity_class "$BENCH_COMPLEXITY")"; then
        TOTAL_HARD_FAILS=$((TOTAL_HARD_FAILS + 1))
        warn "[$bname] unsupported COMPLEXITY '$BENCH_COMPLEXITY' (supported: O(1), O(log n), O(n), O(n log n), O(n^2), O(n^3))"
        printf '| `%s` | `1x`/`8x` | config | **FAIL** | - | - | - | - | - | - | - | - | - | - | - | - | FAIL (BAD-COMPLEXITY) |\n' \
            "$bname" >> "$SCORECARD_ROWS"
        printf '| `%s` | `%s` -> `%s` | `%s` | n/a | n/a | n/a | **FAIL (UNKNOWN COMPLEXITY)** | n/a | n/a |\n' \
            "$bname" "$BENCH_SCALE_1X" "$BENCH_SCALE_8X" "$BENCH_COMPLEXITY" >> "$SCALING_ROWS"
        if [[ "$FAIL_FAST" -eq 1 ]]; then exit 1; fi
        idx=$((idx + 1))
        continue
    fi

    c_bin="$WORK_DIR/bin/${bslug}_c"
    z_bin="$WORK_DIR/bin/${bslug}_zed"

    c_ok=1
    z_ok=1
    if ! compile_c_bench "$bslug" "$c_src" "$c_bin" "$BENCH_SCALE_1X" "$BENCH_SCALE_8X"; then
        c_ok=0
        TOTAL_HARD_FAILS=$((TOTAL_HARD_FAILS + 1))
        warn "[$bname] C99 build failed (see $WORK_DIR/out/${bslug}_c_build.log)"
    fi
    if ! compile_zed_bench "$bslug" "$z_src" "$z_bin" "$BENCH_SCALE_1X" "$BENCH_SCALE_8X"; then
        z_ok=0
        TOTAL_HARD_FAILS=$((TOTAL_HARD_FAILS + 1))
        warn "[$bname] Pure-Zed build failed (see $WORK_DIR/out/${bslug}_zed_build.log)"
    fi

    if [[ "$c_ok" -eq 0 || "$z_ok" -eq 0 ]]; then
        printf '| `%s` | `1x`/`8x` | build | **FAIL** | - | - | - | - | - | - | - | - | - | - | - | - | FAIL (BUILD) |\n' \
            "$bname" >> "$SCORECARD_ROWS"
        if [[ "$FAIL_FAST" -eq 1 ]]; then exit 1; fi
        idx=$((idx + 1))
        continue
    fi

    # Track 1x and 8x metrics for scaling table
    C_INS_1X="n/a"; C_INS_8X="n/a"; Z_INS_1X="n/a"; Z_INS_8X="n/a"
    C_HEAP_1X="n/a"; C_HEAP_8X="n/a"; Z_HEAP_1X="n/a"; Z_HEAP_8X="n/a"

    for sc_label in "${scale_labels[@]}"; do
        sc_arg="$BENCH_SCALE_1X"
        [[ "$sc_label" == "8x" ]] && sc_arg="$BENCH_SCALE_8X"

        # 1. Stdout checksum parity + ZED_S1_VERIFY_LIVE_ZERO=1 zero-leak verification
        c_out="$WORK_DIR/out/${bslug}_${sc_label}_c.stdout"
        z_out="$WORK_DIR/out/${bslug}_${sc_label}_zed.stdout"
        z_err="$WORK_DIR/out/${bslug}_${sc_label}_zed.stderr"

        c_rc=0
        # shellcheck disable=SC2086
        taskset -c "$PIN_CORE" "$c_bin" $sc_arg >"$c_out" 2>/dev/null || c_rc=$?
        z_rc=0
        # shellcheck disable=SC2086
        ZED_S1_VERIFY_LIVE_ZERO=1 taskset -c "$PIN_CORE" "$z_bin" $sc_arg >"$z_out" 2>"$z_err" || z_rc=$?

        c_sha="$(sha256sum "$c_out" | awk '{print $1}')"
        z_sha="$(sha256sum "$z_out" | awk '{print $1}')"

        parity_str="PASS"
        leak_str="0-leak"
        hard_err=""
        if [[ "$c_rc" -ne 0 ]]; then
            parity_str="C-EXIT($c_rc)"
            hard_err="FAIL (C-EXIT $c_rc)"
        elif [[ "$z_rc" -eq 86 ]]; then
            leak_str="LEAK(86)"
            parity_str="LEAK(86)"
            hard_err="FAIL (LEAK-86)"
        elif [[ "$z_rc" -ne 0 ]]; then
            parity_str="ZED-EXIT($z_rc)"
            hard_err="FAIL (ZED-EXIT $z_rc)"
        elif [[ "$c_sha" != "$z_sha" ]]; then
            parity_str="MISMATCH"
            hard_err="FAIL (PARITY)"
        fi

        if [[ -n "$hard_err" ]]; then
            TOTAL_HARD_FAILS=$((TOTAL_HARD_FAILS + 1))
            warn "[$bname $sc_label] $hard_err (c_sha=${c_sha:0:12}, z_sha=${z_sha:0:12}, z_rc=$z_rc)"
            printf '| `%s` | `%s` (`%s`) | C99 / Zed | %s | - | - | - | - | - | - | - | - | - | - | - | - | **%s** |\n' \
                "$bname" "$sc_label" "$sc_arg" "$parity_str" "$hard_err" >> "$SCORECARD_ROWS"
            if [[ "$FAIL_FAST" -eq 1 ]]; then exit 1; fi
            continue
        fi

        # 2. Measure C99 and Pure-Zed pinned on Core 0
        c_m_ok=1; z_m_ok=1
        measure_binary_scale "${bslug}_${sc_label}_c" "$c_bin" "$sc_arg" || c_m_ok=0
        C_INS="$M_INSNS"; C_CYC="$M_CYCLES"; C_IPC="$M_IPC"
        C_BR="$M_BRANCHES"; C_BM="$M_BMISS"; C_BMP="$M_BMISS_PCT"
        C_L1="$M_L1MISS"; C_LLC="$M_LLCMISS"
        C_HB="$M_HEAP_BYTES"; C_RSS="$M_RSS_KIB"; C_MS="$M_WALL_MS"
        C_PROBE_ERR="$M_PROBE_ERR"

        measure_binary_scale "${bslug}_${sc_label}_zed" "$z_bin" "$sc_arg" || z_m_ok=0
        Z_INS="$M_INSNS"; Z_CYC="$M_CYCLES"; Z_IPC="$M_IPC"
        Z_BR="$M_BRANCHES"; Z_BM="$M_BMISS"; Z_BMP="$M_BMISS_PCT"
        Z_L1="$M_L1MISS"; Z_LLC="$M_LLCMISS"
        Z_HB="$M_HEAP_BYTES"; Z_RSS="$M_RSS_KIB"; Z_MS="$M_WALL_MS"
        Z_PROBE_ERR="$M_PROBE_ERR"

        if [[ "$c_m_ok" -eq 0 || "$z_m_ok" -eq 0 ]]; then
            TOTAL_HARD_FAILS=$((TOTAL_HARD_FAILS + 1))
            warn "[$bname $sc_label] Hardware PMU measurement failed or multiplexed"
            printf '| `%s` | `%s` (`%s`) | C99 / Zed | PASS / 0-leak | - | - | - | - | - | - | - | - | - | - | - | - | **FAIL (PMU)** |\n' \
                "$bname" "$sc_label" "$sc_arg" >> "$SCORECARD_ROWS"
            if [[ "$FAIL_FAST" -eq 1 ]]; then exit 1; fi
            continue
        fi

        probe_failed=0
        if [[ "$C_PROBE_ERR" -ne 0 || "$Z_PROBE_ERR" -ne 0 ]]; then
            probe_failed=1
            TOTAL_PROBE_FAILS=$((TOTAL_PROBE_FAILS + 1))
        fi

        if [[ "$sc_label" != "8x" ]]; then
            C_INS_1X="$C_INS"; Z_INS_1X="$Z_INS"
            C_HEAP_1X="$C_HB"; Z_HEAP_1X="$Z_HB"
        else
            C_INS_8X="$C_INS"; Z_INS_8X="$Z_INS"
            C_HEAP_8X="$C_HB"; Z_HEAP_8X="$Z_HB"
        fi

        # 3. Compare Zed vs C retired instructions AND cycles; flag whenever Zed > C on either
        zed_c_ratio="n/a"
        zed_c_cyc_ratio="n/a"
        zed_slower_insns=0
        zed_slower_cycles=0
        zed_slower=0
        pair_has_insns=0
        pair_has_cycles=0
        delta_ins="0"
        delta_cyc="0"
        if [[ "$Z_INS" =~ ^[0-9]+$ && "$C_INS" =~ ^[0-9]+$ && "$C_INS" -gt 0 && "$Z_INS" -gt 0 ]]; then
            pair_has_insns=1
            TOTAL_MEASURED_INSNS=$((TOTAL_MEASURED_INSNS + 1))
            zed_c_ratio="$(awk -v z="$Z_INS" -v c="$C_INS" 'BEGIN { printf "%.3fx", z / c }')"
            delta_ins="$((Z_INS - C_INS))"
            if [[ "$Z_INS" -gt "$C_INS" ]]; then
                zed_slower_insns=1
                TOTAL_FLAGGED_ZED_SLOWER_INSNS=$((TOTAL_FLAGGED_ZED_SLOWER_INSNS + 1))
            fi
        fi
        if [[ "$Z_CYC" =~ ^[0-9]+$ && "$C_CYC" =~ ^[0-9]+$ && "$C_CYC" -gt 0 && "$Z_CYC" -gt 0 ]]; then
            pair_has_cycles=1
            TOTAL_MEASURED_CYCLES=$((TOTAL_MEASURED_CYCLES + 1))
            zed_c_cyc_ratio="$(awk -v z="$Z_CYC" -v c="$C_CYC" 'BEGIN { printf "%.3fx", z / c }')"
            delta_cyc="$((Z_CYC - C_CYC))"
            if [[ "$Z_CYC" -gt "$C_CYC" ]]; then
                zed_slower_cycles=1
                TOTAL_FLAGGED_ZED_SLOWER_CYCLES=$((TOTAL_FLAGGED_ZED_SLOWER_CYCLES + 1))
            fi
        fi
        if [[ "$pair_has_insns" -eq 1 && "$pair_has_cycles" -eq 1 ]]; then
            TOTAL_MEASURED_PAIRS=$((TOTAL_MEASURED_PAIRS + 1))
        fi
        if [[ "$zed_slower_insns" -eq 1 || "$zed_slower_cycles" -eq 1 ]]; then
            zed_slower=1
            TOTAL_FLAGGED_ZED_SLOWER=$((TOTAL_FLAGGED_ZED_SLOWER + 1))
        fi

        if [[ "$zed_slower_insns" -eq 1 && "$zed_slower_cycles" -eq 1 ]]; then
            status_cell="**FLAG (Zed>C insns+cycles)**"
        elif [[ "$zed_slower_insns" -eq 1 ]]; then
            status_cell="**FLAG (Zed>C insns)**"
        elif [[ "$zed_slower_cycles" -eq 1 ]]; then
            status_cell="**FLAG (Zed>C cycles)**"
        elif [[ "$pair_has_insns" -eq 1 && "$pair_has_cycles" -eq 1 ]]; then
            status_cell="PASS (<=C insns+cycles)"
        elif [[ "$PMU_OK" -eq 1 ]]; then
            status_cell="**FAIL (INCOMPLETE-PMU)**"
        else
            status_cell="NO_PMU (wall-only)"
        fi
        if [[ "$probe_failed" -eq 1 ]]; then
            status_cell="${status_cell} + **FAIL (HEAP-PROBE)**"
        fi

        # 4. perf record / perf report top-N hotspots (8x always, 1x if flagged or --profile-both-scales)
        c_hot_tsv="$WORK_DIR/perf/${bslug}_${sc_label}_c.hot.tsv"
        z_hot_tsv="$WORK_DIR/perf/${bslug}_${sc_label}_zed.hot.tsv"
        c_top1="n/a"; z_top1="n/a"
        profile_failed=0
        if [[ "$DO_PROFILE" -eq 1 ]] && [[ "$sc_label" != "1x" || "$PROFILE_BOTH" -eq 1 || "$zed_slower" -eq 1 ]]; then
            c_prof_ok=1; z_prof_ok=1
            profile_top_hotspots "${bslug}_${sc_label}_c" "$c_bin" "$sc_arg" "$C_INS" "$c_hot_tsv" || c_prof_ok=0
            profile_top_hotspots "${bslug}_${sc_label}_zed" "$z_bin" "$sc_arg" "$Z_INS" "$z_hot_tsv" || z_prof_ok=0
            if [[ "$c_prof_ok" -eq 0 || "$z_prof_ok" -eq 0 ]]; then
                profile_failed=1
                TOTAL_PROFILE_FAILS=$((TOTAL_PROFILE_FAILS + 1))
                status_cell="${status_cell} + **FAIL (PROFILE)**"
                [[ "$c_prof_ok" -eq 0 ]] && c_top1="PROFILE-FAIL"
                [[ "$z_prof_ok" -eq 0 ]] && z_top1="PROFILE-FAIL"
            fi
            if [[ -s "$c_hot_tsv" ]]; then
                c_top1="$(head -n 1 "$c_hot_tsv" | awk -F'|' '{printf "`%s` (%s)", $4, $2}')"
            fi
            if [[ -s "$z_hot_tsv" ]]; then
                z_top1="$(head -n 1 "$z_hot_tsv" | awk -F'|' '{printf "`%s` (%s)", $4, $2}')"
            fi

            {
                printf '#### `%s` (`%s`, arg=`%s`)\n\n' "$bname" "$sc_label" "$sc_arg"
                if [[ "$c_prof_ok" -eq 0 || "$z_prof_ok" -eq 0 ]]; then
                    printf '> **WARNING:** `perf record`/`perf report` failed (c_ok=%d, zed_ok=%d).\n\n' "$c_prof_ok" "$z_prof_ok"
                fi
                printf '| Rank | C99 Hotspot Function | C99 Overhead (Samples) | Pure-Zed Hotspot Function | Zed Overhead (Samples) |\n'
                printf '|---:|---|---:|---|---:|\n'
                r=1
                while [[ "$r" -le "$TOP_HOTSPOTS" ]]; do
                    c_line="$(sed -n "${r}p" "$c_hot_tsv" 2>/dev/null || true)"
                    z_line="$(sed -n "${r}p" "$z_hot_tsv" 2>/dev/null || true)"
                    if [[ -z "$c_line" && -z "$z_line" ]]; then
                        break
                    fi
                    c_sym="-"; c_ov="-"
                    if [[ -n "$c_line" ]]; then
                        c_ov="$(awk -F'|' '{printf "%s (%s)", $2, $3}' <<< "$c_line")"
                        c_sym="\`$(awk -F'|' '{print $4}' <<< "$c_line")\`"
                    fi
                    z_sym="-"; z_ov="-"
                    if [[ -n "$z_line" ]]; then
                        z_ov="$(awk -F'|' '{printf "%s (%s)", $2, $3}' <<< "$z_line")"
                        z_sym="\`$(awk -F'|' '{print $4}' <<< "$z_line")\`"
                    fi
                    printf '| %d | %s | %s | %s | %s |\n' "$r" "$c_sym" "$c_ov" "$z_sym" "$z_ov"
                    r=$((r + 1))
                done
                printf '\n'
            } >> "$HOTSPOTS_MD"
            if [[ "$FAIL_FAST" -eq 1 && ( "$c_prof_ok" -eq 0 || "$z_prof_ok" -eq 0 ) ]]; then exit 1; fi
        fi
        if [[ "$FAIL_FAST" -eq 1 && "$probe_failed" -eq 1 ]]; then exit 1; fi

        # 5. Append scorecard rows (C99 baseline row + Pure-Zed comparison row)
        c_tag="C99 (${CC_NAME}$([[ "$C_PGO" -eq 1 ]] && echo "+PGO" || true))"
        z_tag="Zed (\`zedc\`$([[ "$ZED_PGO" -eq 1 ]] && echo "+PGO" || true))"

        printf '| `%s` | `%s` (`%s`) | %s | `sha256:%s` | %s | 1.000x | %s | 1.000x | %s | %s | %s (%s) | %s | %s | %s | %s | %s | baseline |\n' \
            "$bname" "$sc_label" "$sc_arg" "$c_tag" "${c_sha:0:10}" \
            "$(fmt_int "$C_INS")" "$(fmt_int "$C_CYC")" "$C_IPC" \
            "$(fmt_int "$C_BR")" "$(fmt_int "$C_BM")" "$C_BMP" \
            "$(fmt_int "$C_L1")" "$(fmt_int "$C_LLC")" \
            "$(fmt_int "$C_HB")" "$(fmt_int "$C_RSS")" "$C_MS" \
            >> "$SCORECARD_ROWS"

        printf '| `%s` | `%s` (`%s`) | %s | PASS + %s | %s | **%s** | %s | **%s** | %s | %s | %s (%s) | %s | %s | %s | %s | %s | %s |\n' \
            "$bname" "$sc_label" "$sc_arg" "$z_tag" "$leak_str" \
            "$(fmt_int "$Z_INS")" "$zed_c_ratio" "$(fmt_int "$Z_CYC")" "$zed_c_cyc_ratio" "$Z_IPC" \
            "$(fmt_int "$Z_BR")" "$(fmt_int "$Z_BM")" "$Z_BMP" \
            "$(fmt_int "$Z_L1")" "$(fmt_int "$Z_LLC")" \
            "$(fmt_int "$Z_HB")" "$(fmt_int "$Z_RSS")" "$Z_MS" "$status_cell" \
            >> "$SCORECARD_ROWS"

        if [[ "$zed_slower" -eq 1 ]]; then
            printf '| `%s` | `%s` (`%s`) | %s | %s | **%s** | %+d | %s | %s | **%s** | %+d | %s | %s |\n' \
                "$bname" "$sc_label" "$sc_arg" \
                "$(fmt_int "$C_INS")" "$(fmt_int "$Z_INS")" "$zed_c_ratio" "$delta_ins" \
                "$(fmt_int "$C_CYC")" "$(fmt_int "$Z_CYC")" "$zed_c_cyc_ratio" "$delta_cyc" \
                "$c_top1" "$z_top1" >> "$FLAGGED_ROWS"
        fi

        # Machine-readable JSONL row
        printf '{"benchmark":"%s","scale":"%s","arg":"%s","sha256":"%s","zed_slower_insns":%s,"zed_slower_cycles":%s,"zed_over_c_insns":"%s","zed_over_c_cycles":"%s","probe_failed":%s,"profile_failed":%s,"c":{"instructions":%s,"cycles":%s,"ipc":"%s","branches":%s,"branch_misses":%s,"l1d_misses":%s,"llc_misses":%s,"heap_bytes":%s,"peak_rss_kib":%s,"wall_ms":%s},"zed":{"instructions":%s,"cycles":%s,"ipc":"%s","branches":%s,"branch_misses":%s,"l1d_misses":%s,"llc_misses":%s,"heap_bytes":%s,"peak_rss_kib":%s,"wall_ms":%s}}\n' \
            "$(json_escape "$bname")" "$sc_label" "$(json_escape "$sc_arg")" "$c_sha" \
            "$([[ "$zed_slower_insns" -eq 1 ]] && echo true || echo false)" \
            "$([[ "$zed_slower_cycles" -eq 1 ]] && echo true || echo false)" \
            "$zed_c_ratio" "$zed_c_cyc_ratio" \
            "$([[ "$probe_failed" -eq 1 ]] && echo true || echo false)" \
            "$([[ "$profile_failed" -eq 1 ]] && echo true || echo false)" \
            "$([[ "$C_INS" =~ ^[0-9]+$ ]] && echo "$C_INS" || echo null)" \
            "$([[ "$C_CYC" =~ ^[0-9]+$ ]] && echo "$C_CYC" || echo null)" "$C_IPC" \
            "$([[ "$C_BR" =~ ^[0-9]+$ ]] && echo "$C_BR" || echo null)" \
            "$([[ "$C_BM" =~ ^[0-9]+$ ]] && echo "$C_BM" || echo null)" \
            "$([[ "$C_L1" =~ ^[0-9]+$ ]] && echo "$C_L1" || echo null)" \
            "$([[ "$C_LLC" =~ ^[0-9]+$ ]] && echo "$C_LLC" || echo null)" \
            "$([[ "$C_HB" =~ ^[0-9]+$ ]] && echo "$C_HB" || echo null)" \
            "$([[ "$C_RSS" =~ ^[0-9]+$ ]] && echo "$C_RSS" || echo null)" \
            "$([[ "$C_MS" =~ ^[0-9.]+$ ]] && echo "$C_MS" || echo null)" \
            "$([[ "$Z_INS" =~ ^[0-9]+$ ]] && echo "$Z_INS" || echo null)" \
            "$([[ "$Z_CYC" =~ ^[0-9]+$ ]] && echo "$Z_CYC" || echo null)" "$Z_IPC" \
            "$([[ "$Z_BR" =~ ^[0-9]+$ ]] && echo "$Z_BR" || echo null)" \
            "$([[ "$Z_BM" =~ ^[0-9]+$ ]] && echo "$Z_BM" || echo null)" \
            "$([[ "$Z_L1" =~ ^[0-9]+$ ]] && echo "$Z_L1" || echo null)" \
            "$([[ "$Z_LLC" =~ ^[0-9]+$ ]] && echo "$Z_LLC" || echo null)" \
            "$([[ "$Z_HB" =~ ^[0-9]+$ ]] && echo "$Z_HB" || echo null)" \
            "$([[ "$Z_RSS" =~ ^[0-9]+$ ]] && echo "$Z_RSS" || echo null)" \
            "$([[ "$Z_MS" =~ ^[0-9.]+$ ]] && echo "$Z_MS" || echo null)" \
            >> "$JSON_ROWS"
    done

    if [[ "${scale_labels[0]}" == baseline ]]; then
        printf '| `%s` | - | - | n/a | n/a | n/a | **NO DISTINCT DECLARED SCALE PAIR** | n/a | n/a |\n' "$bname" >> "$SCALING_ROWS"
        printf '{"benchmark":"%s","complexity":null,"c_insns_growth":"n/a","zed_insns_growth":"n/a","zed_over_c_growth":"n/a","verdict":"NO DISTINCT DECLARED SCALE PAIR","c_heap_growth":"n/a","zed_heap_growth":"n/a"}\n' \
            "$(json_escape "$bname")" >> "$JSON_SCALING_ROWS"
        idx=$((idx + 1))
        continue
    fi

    # 6. `1x -> 8x` scaling gate verification (nominal complexity cap + fair Zed-vs-C relative growth check)
    c_sc="$(eval_scale_gate "$BENCH_COMPLEXITY_CANON" "$C_INS_1X" "$C_INS_8X")"
    z_sc="$(eval_scale_gate "$BENCH_COMPLEXITY_CANON" "$Z_INS_1X" "$Z_INS_8X" "$C_INS_1X" "$C_INS_8X")"
    c_h_sc="$(eval_scale_gate "$BENCH_COMPLEXITY_CANON" "$C_HEAP_1X" "$C_HEAP_8X")"
    z_h_sc="$(eval_scale_gate "$BENCH_COMPLEXITY_CANON" "$Z_HEAP_1X" "$Z_HEAP_8X" "$C_HEAP_1X" "$C_HEAP_8X")"

    IFS='|' read -r c_sc_ratio _c_sc_rel _c_sc_verdict <<< "$c_sc"
    IFS='|' read -r z_sc_ratio z_sc_rel z_sc_verdict <<< "$z_sc"
    IFS='|' read -r c_h_ratio _c_h_rel _c_h_verdict <<< "$c_h_sc"
    IFS='|' read -r z_h_ratio _z_h_rel _z_h_verdict <<< "$z_h_sc"

    if [[ "$z_sc_verdict" == FAIL* ]]; then
        TOTAL_SCALE_FAILS=$((TOTAL_SCALE_FAILS + 1))
    fi

    printf '| `%s` | `%s` -> `%s` | `%s` | %s | %s | %s | **%s** | %s | %s |\n' \
        "$bname" "$BENCH_SCALE_1X" "$BENCH_SCALE_8X" "$BENCH_COMPLEXITY_CANON" \
        "$c_sc_ratio" "$z_sc_ratio" "$z_sc_rel" "$z_sc_verdict" "$c_h_ratio" "$z_h_ratio" \
        >> "$SCALING_ROWS"

    printf '{"benchmark":"%s","complexity":"%s","c_insns_growth":"%s","zed_insns_growth":"%s","zed_over_c_growth":"%s","verdict":"%s","c_heap_growth":"%s","zed_heap_growth":"%s"}\n' \
        "$(json_escape "$bname")" "$(json_escape "$BENCH_COMPLEXITY_CANON")" \
        "$(json_escape "$c_sc_ratio")" "$(json_escape "$z_sc_ratio")" \
        "$(json_escape "$z_sc_rel")" "$(json_escape "$z_sc_verdict")" \
        "$(json_escape "$c_h_ratio")" "$(json_escape "$z_h_ratio")" \
        >> "$JSON_SCALING_ROWS"

    idx=$((idx + 1))
done

# ---------------------------------------------------------------------------
# Render Markdown Scorecard
# ---------------------------------------------------------------------------
REPORT_FILE="$WORK_DIR/out/scorecard.md"
{
    cat <<EOF
# C99 (\`-O3 -march=native\`) vs. Pure-Zed Core-0 Hardware-PMU Scorecard

## Host & Harness Configuration

- **CPU / Kernel:** ${CPU_MODEL} (\`${KERNEL_REL}\`)
- **Pinning & Load:** \`taskset -c ${PIN_CORE}\`, CPU${PIN_CORE} governor=\`${CPU_GOV}\`, 1-min loadavg=\`${LOAD1}\`
- **Kernel PMU:** \`perf_event_paranoid=${PARANOID}\`, \`nmi_watchdog=${NMI_WATCHDOG}\`, status=\`${PMU_REASON}\`
- **PMU Groups (100.00% non-multiplexed):**
  - Group A: \`instructions:u,cycles:u,branches:u,branch-misses:u\`
  - Group B: \`${L1_EVENT}\` + \`${LLC_EVENT:-n/a}\` (${LLC_EVENT_DESC:-unavailable})
- **C99 Compiler:** \`${CC_VERSION}\` (\`-std=c99 -O3 -march=native -ffp-contract=off$([[ "$C_LTO" -eq 1 ]] && echo " -flto")$([[ "$C_PGO" -eq 1 ]] && echo " +PGO(train=${PGO_TRAIN})")\`)
- **Pure-Zed Compiler:** \`${ZEDC}\` (\`${ZEDC_VERSION}\`, mode=\`${ZED_MODE}\`, PGO=$([[ "$ZED_PGO" -eq 1 ]] && echo "on(train=${PGO_TRAIN})" || echo "off"))
- **Verification:** Bit-identical stdout SHA-256 parity + \`ZED_S1_VERIFY_LIVE_ZERO=1\` (0 leaks; exit 86 fails)
- **Sampling:** warmup=${WARMUP}, samples=${SAMPLES}, estimator=\`${STAT_MODE}\`, heap probe=\`LD_PRELOAD\` counting allocator (isolated pass)

## Flagged Benchmarks (\`Zed Retired Instructions or Cycles > C99\`)

EOF
    if [[ "$TOTAL_MEASURED_PAIRS" -eq 0 ]]; then
        printf '> **no instruction counts measured** (0/%d benchmark/scale pairs produced verified C + Zed hardware PMU instruction & cycle counters).\n\n' "$EXPECTED_PAIRS"
    elif [[ -s "$FLAGGED_ROWS" ]]; then
        cat <<EOF
> **${TOTAL_FLAGGED_ZED_SLOWER} benchmark/scale case(s) flagged** (insns_gt_c=${TOTAL_FLAGGED_ZED_SLOWER_INSNS}, cycles_gt_c=${TOTAL_FLAGGED_ZED_SLOWER_CYCLES} across ${TOTAL_MEASURED_PAIRS}/${EXPECTED_PAIRS} measured pair(s)):

| Benchmark | Scale | C99 Insns | Zed Insns | Zed/C Insns | Δ Insns | C99 Cycles | Zed Cycles | Zed/C Cycles | Δ Cycles | C99 Top-1 Hotspot | Zed Top-1 Hotspot |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
EOF
        cat "$FLAGGED_ROWS"
        printf '\n'
    elif [[ "$TOTAL_MEASURED_PAIRS" -lt "$EXPECTED_PAIRS" ]]; then
        printf '> **0 benchmarks flagged across %d/%d measured pair(s)** (%d pair(s) did not produce verified C + Zed instruction & cycle counters).\n\n' \
            "$TOTAL_MEASURED_PAIRS" "$EXPECTED_PAIRS" "$((EXPECTED_PAIRS - TOTAL_MEASURED_PAIRS))"
    else
        printf '> **0 benchmarks flagged across %d/%d measured pair(s):** Pure-Zed matched or beat C99 retired instructions and cycles across every verified run.\n\n' \
            "$TOTAL_MEASURED_PAIRS" "$EXPECTED_PAIRS"
    fi

    cat <<EOF
## Hardware-PMU Results

| Benchmark | Scale | Impl | Parity / Leak | Retired Insns | Zed/C Insns | Cycles | Zed/C Cyc | IPC | Branches | Branch Misses (%) | L1d Misses | LLC Misses | Heap Bytes | Peak RSS (KiB) | Wall (ms) | Verdict |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
EOF
    cat "$SCORECARD_ROWS"

    cat <<EOF

## \`1x -> 8x\` Scaling Verification (Nominal Class Cap + Fair Zed-vs-C Growth Check)

| Benchmark | Scale \`1x -> 8x\` | Complexity | C99 Insns \`8x/1x\` | Zed Insns \`8x/1x\` | Zed/C Growth | Zed Scale Gate | C99 Heap \`8x/1x\` | Zed Heap \`8x/1x\` |
|---|---|---|---:|---:|---:|---|---:|---:|
EOF
    cat "$SCALING_ROWS"

    if [[ -s "$HOTSPOTS_MD" ]]; then
        cat <<EOF

## \`perf record\` / \`perf report\` Top-${TOP_HOTSPOTS} Hotspot Functions

EOF
        cat "$HOTSPOTS_MD"
    fi

    cat <<EOF
---
*Summary: benchmarks=${TOTAL_BENCHES}, measured_pairs=${TOTAL_MEASURED_PAIRS}/${EXPECTED_PAIRS}, measured_insns_pairs=${TOTAL_MEASURED_INSNS}, measured_cycles_pairs=${TOTAL_MEASURED_CYCLES}, hard_failures=${TOTAL_HARD_FAILS}, probe_failures=${TOTAL_PROBE_FAILS}, profile_failures=${TOTAL_PROFILE_FAILS}, flagged_zed_gt_c=${TOTAL_FLAGGED_ZED_SLOWER} (insns=${TOTAL_FLAGGED_ZED_SLOWER_INSNS}, cycles=${TOTAL_FLAGGED_ZED_SLOWER_CYCLES}), scale_gate_failures=${TOTAL_SCALE_FAILS}.*
EOF
} > "$REPORT_FILE"

cat "$REPORT_FILE"

if [[ -n "$OUT_MD" ]]; then
    mkdir -p "$(dirname "$OUT_MD")"
    cp "$REPORT_FILE" "$OUT_MD"
fi

if [[ -n "$OUT_JSON" ]]; then
    mkdir -p "$(dirname "$OUT_JSON")"
    {
        printf '{\n'
        printf '  "host": {"cpu":"%s","kernel":"%s","core":%d,"governor":"%s","load1":"%s","perf_event_paranoid":"%s","llc_event":"%s"},\n' \
            "$(json_escape "$CPU_MODEL")" "$(json_escape "$KERNEL_REL")" "$PIN_CORE" \
            "$(json_escape "$CPU_GOV")" "$LOAD1" "$PARANOID" "$(json_escape "${LLC_EVENT:-}")"
        printf '  "summary": {"benchmarks":%d,"expected_pairs":%d,"measured_pairs":%d,"measured_insns_pairs":%d,"measured_cycles_pairs":%d,"hard_failures":%d,"probe_failures":%d,"profile_failures":%d,"flagged_zed_gt_c":%d,"flagged_zed_gt_c_insns":%d,"flagged_zed_gt_c_cycles":%d,"scale_gate_failures":%d},\n' \
            "$TOTAL_BENCHES" "$EXPECTED_PAIRS" "$TOTAL_MEASURED_PAIRS" "$TOTAL_MEASURED_INSNS" "$TOTAL_MEASURED_CYCLES" "$TOTAL_HARD_FAILS" "$TOTAL_PROBE_FAILS" "$TOTAL_PROFILE_FAILS" "$TOTAL_FLAGGED_ZED_SLOWER" "$TOTAL_FLAGGED_ZED_SLOWER_INSNS" "$TOTAL_FLAGGED_ZED_SLOWER_CYCLES" "$TOTAL_SCALE_FAILS"
        printf '  "results": [\n'
        awk 'NR > 1 { printf ",\n" } { printf "    %s", $0 } END { printf "\n" }' "$JSON_ROWS"
        printf '  ],\n'
        printf '  "scaling": [\n'
        awk 'NR > 1 { printf ",\n" } { printf "    %s", $0 } END { printf "\n" }' "$JSON_SCALING_ROWS"
        printf '  ]\n}\n'
    } > "$OUT_JSON"
fi

if [[ "$TOTAL_MEASURED_PAIRS" -eq 0 ]]; then
    echo "error: no instruction counts measured (measured_pairs=0/${EXPECTED_PAIRS}, insns_pairs=${TOTAL_MEASURED_INSNS}, cycles_pairs=${TOTAL_MEASURED_CYCLES})" >&2
    exit 1
fi
if [[ "$TOTAL_HARD_FAILS" -gt 0 || "$TOTAL_SCALE_FAILS" -gt 0 || "$TOTAL_PROBE_FAILS" -gt 0 || "$TOTAL_PROFILE_FAILS" -gt 0 ]]; then
    exit 1
fi
if [[ "$FAIL_ON_ZED_SLOWER" -eq 1 ]]; then
    if [[ "$TOTAL_MEASURED_PAIRS" -lt "$EXPECTED_PAIRS" ]]; then
        echo "error: --fail-on-zed-slower failed: incomplete hardware PMU coverage (measured_pairs=${TOTAL_MEASURED_PAIRS}/${EXPECTED_PAIRS}, insns_pairs=${TOTAL_MEASURED_INSNS}, cycles_pairs=${TOTAL_MEASURED_CYCLES})" >&2
        exit 1
    fi
    if [[ "$TOTAL_FLAGGED_ZED_SLOWER" -gt 0 ]]; then
        exit 1
    fi
fi
exit 0
