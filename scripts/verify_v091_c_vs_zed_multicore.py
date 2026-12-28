#!/usr/bin/env python3
"""Pre-v0.9.1 C vs Zed Bit-Identical & True 1/2/4/8-Core Runtime Parity Harness.

Discovers C-vs-Zed benchmark pairs under `benchmarks/` (plus any repeatable
`--extra-bench-dir` roots), classifies each pair as `serial` or `parallel` from
its `.conf` (or source concurrency primitives), compiles C with
`cc -O3 -ffp-contract=off -pthread` (adding `-fopenmp` automatically when OpenMP
directives/headers are present, plus `-lm -lpthread`) and Zed with the target
compiler, and verifies:

- T265 (True Multicore Verification):
  - Serial pairs run ONLY on 1 core (never repeating a 1-core binary 4 times
    and labeling it a 1/2/4/8-core parallel comparison).
  - Parallel pairs (declared `MODE=parallel` / `PARALLEL=1` in `.conf`, auto-
    detected parallel sources, or all pairs under `--require-multicore`) run
    across the requested core matrix (`1,2,4,8`) with real thread-count env vars
    (`OMP_NUM_THREADS`, `C_THREADS`, `ZED_THREADS`, `ZED_WORKERS`,
    `ZED_RT_WORKERS`) and CPU pinning (`taskset -c ...`), AND verify at runtime
    via `/proc/<pid>/status` (`Threads:`), `/proc/<pid>/task/*/children`, and
    `wait4` user-vs-wall CPU time that BOTH C and Zed actually execute
    multi-threaded / concurrent work at every `k >= 2`.
  - Reports explicitly how many pairs were truly parallel vs serial 1-core only,
    and titles single-core-only reports honestly.
- T266 (Non-Empty Output & Runtime Ratio Parity Gate):
  - Rejects empty or whitespace-only stdout unless explicitly marked
    `EXIT_CODE_ONLY=1` in `.conf` (and even then requires positive wall time and
    measurable user-space CPU work).
  - Never ignores any non-zero exit code, Perceus RC leak (`rc=86`), or strict
    runtime violation (`rc=87`), enforcing `ZED_S1_VERIFY_LIVE_ZERO=1` and
    `ZED_RT_STRICT=1` on every Zed benchmark execution.
  - Compares bit-identical SHA-256 (`Zed@k == C@k` for every executed `k`, plus
    `Zed@k1 == Zed@k2 == ...` and `C@k1 == C@k2 == ...`) AND enforces a `Zed/C`
    wall-clock runtime ratio limit (`MAX_RATIO` in `.conf` or `--max-ratio`),
    reporting status `SLOW` and returning a non-zero exit code when exceeded.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import hashlib
import json
import math
import os
import platform
import queue
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

HELPER_C_NAMES = frozenset({"zed_entry.c", "main_shim.c", "rt_shim.c", "pmu_run.c", "neg_controls.c"})
HELPER_ZED_NAMES = frozenset(
    {
        "chart_svg.zed",
        "plot_svg.zed",
        "neg_controls.zed",
        "parity_4way.zed",
        "pmu_scaling.zed",
        "kernel_parity.zed",
    }
)
HELPER_ZED_PREFIXES = ("plot_", "neg_")
DEFAULT_MAX_RATIO = 5.0
DEFAULT_COMPILE_TIMEOUT = 120.0
USER_OVER_WALL_MIN_RATIO = 1.15
USER_OVER_WALL_MIN_EXCESS_MS = 10.0
EXIT_CODE_ONLY_MIN_USER_MS = 5.0

COMMENT_STRIP_PATTERN = re.compile(r"//[^\n]*|/\*[\s\S]*?\*/")
OMP_PATTERN = re.compile(r"(?m)^\s*#\s*(?:include\s*<omp\.h>|pragma\s+omp\b)")
C_PARALLEL_PATTERN = re.compile(
    r"(?m)(?:^\s*#\s*(?:include\s*<omp\.h>|pragma\s+omp\b)|\bpthread_create\s*\(|\bthrd_create\s*\(|\bfork\s*\(|\bclone\s*\(|\bstd::thread\b)"
)
ZED_PARALLEL_PATTERN = re.compile(
    r'(?:@foreign\s*\(\s*"c"\s*,\s*"(?:pthread_create|thrd_create|fork|clone)"\s*\)|\bpthread_create\s*\(|\bthrd_create\s*\(|\b[A-Za-z_][A-Za-z0-9_]*\s*><\s*(?:\(|max\b|min\b))'
)

MAIN_SHIM_SOURCE = """#include <stdint.h>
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
"""

PURE_RT_FFI_MAIN_SOURCE = """#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_int_return_main(int64_t v);
extern int64_t s1_verify_live_zero(void);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = s1_int_return_main(zed_main(0));
    if (!s1_verify_live_zero()) {
        return 86;
    }
    if (rc == 0) {
        return 0;
    }
    return (rc >= 1 && rc <= 123) ? (int)rc : 123;
}
"""

ZED_C_FFI_PATTERN = re.compile(r'@foreign\s*\(\s*"c"\s*,')
PURE_RT_INTERNAL_PREFIXES = ("s1_", "g_s1_", "zed_", "zed$", "__rt_", "rt_", "slab_")

# Built-in positive/negative control sources for `--self-test`.
SELF_TEST_PARALLEL_C = r"""
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void *par_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 100000000LL;
    int64_t iters = v % 100000000LL;
    int64_t acc = 0;
    int64_t x = (sid + 1) * 1234567LL + 17LL;
    for (int64_t i = 0; i < iters; i++) {
        x = (x * 1103515245LL + 12345LL) % 2147483647LL;
        acc = (acc + (x % 65521LL)) % 1000000007LL;
    }
    return (void *)(intptr_t)acc;
}

static int get_threads(void) {
    const char *e = getenv("ZED_THREADS");
    if (!e || !*e) e = getenv("OMP_NUM_THREADS");
    if (!e || !*e) e = getenv("C_THREADS");
    int nt = (e && *e) ? atoi(e) : 1;
    if (nt < 1) nt = 1;
    if (nt > 16) nt = 16;
    return nt;
}

int main(void) {
    int nt = get_threads();
    const int shards = 8;
    const int64_t iters = 2500000LL;
    int64_t total = 0;
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)par_worker((void *)(intptr_t)(sid * 100000000LL + iters));
            total = (total + rv) % 1000000007LL;
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(&tids[j], NULL, par_worker, (void *)(intptr_t)(sid * 100000000LL + iters)) != 0) {
                    return 91;
                }
            }
            for (int j = 0; j < batch; j++) {
                void *ret = NULL;
                if (pthread_join(tids[j], &ret) != 0) {
                    return 92;
                }
                total = (total + (int64_t)(intptr_t)ret) % 1000000007LL;
            }
        }
    }
    printf("PAR_CHECKSUM=%lld\n", (long long)total);
    return 0;
}
"""

SELF_TEST_PARALLEL_ZED = r"""
@foreign("c", "pthread_create")
c_pthread_create: (tid: i64, attr: i64, start: i64, arg: i64) -> i32 | #lost;

@foreign("c", "pthread_join")
c_pthread_join: (tid: i64, retval: i64) -> i32 | #lost;

@foreign("c", "dlsym")
c_dlsym: (handle: i64, sym: i64) -> i64 | #lost;

@foreign("c", "malloc")
c_malloc: (n: i64) -> i64 | #lost;

@foreign("c", "free")
c_free: (p: i64) -> () | #lost;

@foreign("c", "getenv")
c_getenv: (name: i64) -> i64 | #lost;

@foreign("c", "atoi")
c_atoi: (s: i64) -> i32 | #lost;

@foreign("c", "memset")
c_memset: (p: i64, v: i32, n: i64) -> i64 | #lost;

@foreign("c", "memcmp")
c_memcmp: (a: i64, b: i64, n: i64) -> i32 | #lost;

@export_c("par_worker")
par_worker(arg: i64) -> i64 {
    sid = arg / 100000000;
    iters = arg mod 100000000;
    st = loop i {
        initial .acc = 0;
        initial .x = (sid + 1) * 1234567 + 17;
        while i < iters;
        x1 = (x * 1103515245 + 12345) mod 2147483647;
        acc' = (acc + (x1 mod 65521)) mod 1000000007;
        x' = x1;
    };
    st.acc
}

local to_i64(v: int) -> i64 = v;

local to_i32(v: int) -> i32 = v;

local cstr(s: Utf8String) -> i64 {
    bs = s.bytes();
    n = bs.len;
    p = c_malloc(to_i64(n + 1)) else #lost -> @sentinel 0;
    if p != 0 {
        _ = loop i {
            initial .d = 0;
            while i < n;
            b = bs[i] else #outOfBounds -> @sentinel 0;
            _ = c_memset(to_i64(p + i), to_i32(b), 1) else #lost -> @sentinel 0;
            d' = d + 1;
        };
        _ = c_memset(to_i64(p + n), 0, 1) else #lost -> @sentinel 0;
    };
    p
}

local read_u8(addr: i64, tmp: i64) -> int = loop {
    initial .lo = 0;
    initial .hi = 255;
    while lo < hi;
    mid = (lo + hi) / 2;
    _ = c_memset(tmp, to_i32(mid), 1) else #lost -> @sentinel 0;
    cmp = c_memcmp(addr, tmp, 1) else #lost -> @sentinel 0;
    if cmp > 0 {
        lo' = mid + 1;
    } else {
        hi' = mid;
    };
}.lo;

local read_i64_le(addr: i64, tmp: i64) -> i64 {
    st = loop i {
        initial .val = 0;
        initial .shift = 1;
        while i < 7;
        b = read_u8(to_i64(addr + i), tmp);
        val' = val + b * shift;
        shift' = shift * 256;
    };
    b7 = read_u8(to_i64(addr + 7), tmp);
    b7_s = if b7 >= 128 { b7 - 256 } else { b7 };
    to_i64(st.val + b7_s * 72057594037927936)
}

local get_threads() -> int {
    k1 = cstr("ZED_THREADS");
    v1 = c_getenv(k1) else #lost -> @sentinel 0;
    _ = c_free(k1) else #lost -> @sentinel ();
    v = if v1 != 0 {
        v1
    } else {
        k2 = cstr("ZED_WORKERS");
        v2 = c_getenv(k2) else #lost -> @sentinel 0;
        _ = c_free(k2) else #lost -> @sentinel ();
        v2
    };
    if v == 0 {
        1
    } else {
        n = c_atoi(v) else #lost -> @sentinel 1;
        if n < 1 { 1 } else if n > 16 { 16 } else { n }
    }
}

main(m: MainArgs) -> int {
    nt = get_threads();
    shards = 8;
    iters = 2500000;
    if nt == 1 {
        st1 = loop sid {
            initial .total = 0;
            while sid < shards;
            rv = par_worker(to_i64(sid * 100000000 + iters));
            total' = (total + rv) mod 1000000007;
        };
        m.stdout <- "PAR_CHECKSUM=${st1.total}\n";
        0
    } else {
        sym_s = cstr("par_worker");
        fn_ptr0 = c_dlsym(0, sym_s) else #lost -> @sentinel 0;
        _ = c_free(sym_s) else #lost -> @sentinel ();
        fn_ptr = if fn_ptr0 != 0 {
            fn_ptr0
        } else {
            sym_e = cstr("zed$entry$par_worker");
            p_e = c_dlsym(0, sym_e) else #lost -> @sentinel 0;
            _ = c_free(sym_e) else #lost -> @sentinel ();
            p_e
        };
        if fn_ptr == 0 {
            m.stdout <- "ERR_NO_SYM\n";
            1
        } else {
            tids = c_malloc(to_i64(nt * 8)) else #lost -> @sentinel 0;
            rets = c_malloc(to_i64(nt * 8)) else #lost -> @sentinel 0;
            tmp = c_malloc(8) else #lost -> @sentinel 0;
            st = loop {
                initial .base = 0;
                initial .total = 0;
                initial .err = 0;
                while base < shards && err == 0;
                batch = if base + nt <= shards { nt } else { shards - base };
                sp = loop j {
                    initial .rc = 0;
                    while j < batch && rc == 0;
                    sid = base + j;
                    c = c_pthread_create(
                        to_i64(tids + j * 8),
                        0,
                        fn_ptr,
                        to_i64(sid * 100000000 + iters),
                    ) else #lost -> @sentinel -1;
                    rc' = c;
                };
                if sp.rc != 0 {
                    err' = 91;
                } else {
                    wave = loop j {
                        initial .sum = 0;
                        initial .jrc = 0;
                        while j < batch && jrc == 0;
                        tid = read_i64_le(to_i64(tids + j * 8), tmp);
                        jr = c_pthread_join(tid, to_i64(rets + j * 8)) else #lost -> @sentinel -1;
                        if jr != 0 {
                            jrc' = 92;
                        } else {
                            rv = read_i64_le(to_i64(rets + j * 8), tmp);
                            sum' = (sum + rv) mod 1000000007;
                        };
                    };
                    if wave.jrc != 0 {
                        err' = wave.jrc;
                    } else {
                        base' = base + batch;
                        total' = (total + wave.sum) mod 1000000007;
                    };
                };
            };
            _ = c_free(tids) else #lost -> @sentinel ();
            _ = c_free(rets) else #lost -> @sentinel ();
            _ = c_free(tmp) else #lost -> @sentinel ();
            if st.err != 0 {
                st.err
            } else {
                m.stdout <- "PAR_CHECKSUM=${st.total}\n";
                0
            }
        }
    }
}
"""


@dataclasses.dataclass(frozen=True)
class BenchmarkPair:
    """A discovered C-vs-Zed benchmark pair."""

    name: str
    c_src: Path
    zed_src: Path
    bench_dir: Path
    root_dir: Path
    conf_path: Optional[Path] = None
    run_args: Tuple[str, ...] = ()
    extra_cflags: Tuple[str, ...] = ()
    extra_zed_flags: Tuple[str, ...] = ()
    declared_mode: str = "serial"  # "serial" or "parallel"
    mode_source: str = "default_serial"  # "conf", "auto_source", "default_serial"
    max_ratio: Optional[float] = None
    exit_code_only: bool = False
    conf_errors: Tuple[str, ...] = ()


@dataclasses.dataclass
class CoreRunMetrics:
    """Timing, thread/concurrency, and digest results for one language at one core count."""

    cores: int
    median_ms: Optional[float]
    min_ms: Optional[float]
    runs_ms: List[float]
    user_ms_median: Optional[float]
    sys_ms_median: Optional[float]
    cpu_wall_ratio: Optional[float]
    max_threads: int
    max_concurrency: int
    observed_parallel: bool
    stdout_bytes: int
    sha256: Optional[str]
    returncode: int
    error: Optional[str] = None


@dataclasses.dataclass
class BenchmarkResult:
    """Full verification result for a single C-vs-Zed benchmark pair."""

    name: str
    c_src: str
    zed_src: str
    status: str  # PASS, SLOW, or FAIL
    bit_identical: bool
    failure_reasons: List[str]
    slow_reasons: List[str]
    c_compile_ms: Optional[float]
    zed_compile_ms: Optional[float]
    c_uses_omp: bool
    c_static_parallel: bool
    zed_static_parallel: bool
    runtime_mode: str
    declared_mode: str
    mode_source: str
    cores_executed: List[int]
    c_is_parallel: bool
    zed_is_parallel: bool
    truly_parallel: bool
    parallel_classification: str
    max_ratio_limit: float
    exit_code_only: bool
    c_runs: Dict[int, CoreRunMetrics]
    zed_runs: Dict[int, CoreRunMetrics]
    ratios: Dict[int, Optional[float]]
    ratios_min: Dict[int, Optional[float]]
    speedups_vs_c: Dict[int, Optional[float]] = dataclasses.field(default_factory=dict)


def default_repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def resolve_default_compiler() -> str:
    found = shutil.which("zedc")
    if found:
        return found
    for cand in ("/tmp/stage2_latest", "/working_dir/stage2_latest"):
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return "/tmp/stage2_latest"


def find_conf(entry_dir: Path, stem: str) -> Optional[Path]:
    for cand in (
        entry_dir / f"{stem}.conf",
        entry_dir / "scale.conf",
        entry_dir / "bench.conf",
    ):
        if cand.is_file():
            return cand
    return None


def _parse_bool_str(raw: str) -> Optional[bool]:
    v = raw.strip().lower()
    if v in ("1", "true", "yes", "on"):
        return True
    if v in ("0", "false", "no", "off"):
        return False
    return None


def load_conf(conf_path: Optional[Path]) -> Dict[str, str]:
    cfg: Dict[str, str] = {
        "SCALE_1X": "",
        "SCALE_8X": "",
        "EXTRA_CFLAGS": "",
        "EXTRA_ZED_FLAGS": "",
        "MODE": "",
        "EXEC_MODE": "",
        "CONCURRENCY": "",
        "PARALLEL": "",
        "MAX_RATIO": "",
        "RATIO_LIMIT": "",
        "MAX_ZED_OVER_C_RATIO": "",
        "EXIT_CODE_ONLY": "",
        "ALLOW_EMPTY_STDOUT": "",
    }
    if conf_path is None or not conf_path.is_file():
        return cfg
    with conf_path.open("r", encoding="utf-8", errors="replace") as fh:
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


def load_manifest_scales(root: Path) -> Dict[str, Tuple[Optional[str], Optional[str]]]:
    """Load optional `manifest.json` (`smoke_n`, `bench_n`) from `root` or `root.parent`."""
    for cand in (root / "manifest.json", root.parent / "manifest.json"):
        if not cand.is_file():
            continue
        try:
            data = json.loads(cand.read_text(encoding="utf-8", errors="replace"))
        except (OSError, json.JSONDecodeError):
            continue
        benches = data.get("benchmarks")
        if not isinstance(benches, dict):
            continue
        out: Dict[str, Tuple[Optional[str], Optional[str]]] = {}
        for k, entry in benches.items():
            if not isinstance(entry, dict):
                continue
            smoke = entry.get("smoke_n")
            bench = entry.get("bench_n")
            out[str(k)] = (
                str(smoke) if smoke is not None else None,
                str(bench) if bench is not None else None,
            )
        return out
    return {}


def _strip_comments(text: str) -> str:
    return COMMENT_STRIP_PATTERN.sub(" ", text)


def detect_openmp(c_src: Path) -> bool:
    try:
        text = c_src.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    return bool(OMP_PATTERN.search(_strip_comments(text)))


def detect_c_parallel_source(c_src: Path) -> bool:
    try:
        text = c_src.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    return bool(C_PARALLEL_PATTERN.search(_strip_comments(text)))


def detect_zed_parallel_source(zed_src: Path) -> bool:
    try:
        text = zed_src.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    return bool(ZED_PARALLEL_PATTERN.search(_strip_comments(text)))


def _is_hidden_rel(rel_path: Path) -> bool:
    return any(part.startswith(".") for part in rel_path.parts if part not in ("", "."))


def _is_helper_zed(path: Path) -> bool:
    name = path.name
    return name in HELPER_ZED_NAMES or name.startswith(HELPER_ZED_PREFIXES)


def _pair_subdir_files(c_dir: Path, z_dir: Path) -> List[Tuple[str, Path, Path]]:
    """Pair `.c` files in `c_dir` with `.zed` files in `z_dir`."""
    if not c_dir.is_dir() or not z_dir.is_dir():
        return []
    c_files = sorted(
        p
        for p in c_dir.iterdir()
        if p.is_file() and p.suffix == ".c" and not p.name.startswith(".") and p.name not in HELPER_C_NAMES
    )
    z_files = sorted(
        p
        for p in z_dir.iterdir()
        if p.is_file() and p.suffix == ".zed" and not p.name.startswith(".") and not _is_helper_zed(p)
    )
    if not c_files or not z_files:
        return []

    z_by_stem = {p.stem: p for p in z_files}
    paired: List[Tuple[str, Path, Path]] = []
    for cf in c_files:
        if cf.stem in z_by_stem:
            paired.append((cf.stem, cf, z_by_stem[cf.stem]))
    if paired:
        return paired

    if len(c_files) == 1:
        if "main" in z_by_stem:
            return [(c_files[0].stem, c_files[0], z_by_stem["main"])]
        if len(z_files) == 1:
            return [(c_files[0].stem, c_files[0], z_files[0])]
        if "bench_zed" in z_by_stem:
            return [(c_files[0].stem, c_files[0], z_by_stem["bench_zed"])]
    return []


def _parse_conf_policy(
    cfg: Dict[str, str], c_src: Path, zed_src: Path
) -> Tuple[str, str, Optional[float], bool, Tuple[str, ...]]:
    """Resolve `(declared_mode, mode_source, max_ratio, exit_code_only, conf_errors)`."""
    errors: List[str] = []

    mode_raw = cfg["MODE"] or cfg["EXEC_MODE"] or cfg["CONCURRENCY"]
    par_raw = cfg["PARALLEL"]
    mode_from_mode: Optional[str] = None
    mode_from_par: Optional[str] = None

    if mode_raw:
        low = mode_raw.strip().lower()
        if low in ("serial", "single", "single-core", "1c"):
            mode_from_mode = "serial"
        elif low in ("parallel", "multicore", "multi-core", "mt"):
            mode_from_mode = "parallel"
        else:
            errors.append(f"invalid MODE/CONCURRENCY value in .conf: {mode_raw!r} (expected 'serial' or 'parallel')")

    if par_raw:
        pb = _parse_bool_str(par_raw)
        if pb is None:
            errors.append(f"invalid PARALLEL value in .conf: {par_raw!r} (expected 0/1/true/false)")
        else:
            mode_from_par = "parallel" if pb else "serial"

    if mode_from_mode and mode_from_par and mode_from_mode != mode_from_par:
        errors.append(
            f"conflicting MODE={mode_raw!r} and PARALLEL={par_raw!r} in .conf"
        )

    if mode_from_mode is not None:
        declared_mode = mode_from_mode
        mode_source = "conf"
    elif mode_from_par is not None:
        declared_mode = mode_from_par
        mode_source = "conf"
    elif detect_c_parallel_source(c_src) or detect_zed_parallel_source(zed_src):
        declared_mode = "parallel"
        mode_source = "auto_source"
    else:
        declared_mode = "serial"
        mode_source = "default_serial"

    ratio_raw = cfg["MAX_RATIO"] or cfg["RATIO_LIMIT"] or cfg["MAX_ZED_OVER_C_RATIO"]
    max_ratio: Optional[float] = None
    if ratio_raw:
        try:
            val = float(ratio_raw)
            if val <= 0.0:
                errors.append(f"MAX_RATIO must be > 0, got {ratio_raw!r}")
            else:
                max_ratio = val
        except ValueError:
            errors.append(f"invalid MAX_RATIO value in .conf: {ratio_raw!r}")

    exit_only_raw = cfg["EXIT_CODE_ONLY"] or cfg["ALLOW_EMPTY_STDOUT"]
    exit_code_only = False
    if exit_only_raw:
        eb = _parse_bool_str(exit_only_raw)
        if eb is None:
            errors.append(f"invalid EXIT_CODE_ONLY value in .conf: {exit_only_raw!r}")
        else:
            exit_code_only = eb

    return declared_mode, mode_source, max_ratio, exit_code_only, tuple(errors)


def _make_pair(
    name: str,
    c_src: Path,
    zed_src: Path,
    bench_dir: Path,
    root_dir: Path,
    stem: str,
    *,
    scale: str = "1x",
    manifest_scales: Optional[Dict[str, Tuple[Optional[str], Optional[str]]]] = None,
) -> BenchmarkPair:
    conf_path = find_conf(bench_dir, stem)
    cfg = load_conf(conf_path)
    want_large = scale in ("8x", "bench")
    scale_raw = (cfg["SCALE_8X"] or cfg["SCALE_1X"]) if want_large else cfg["SCALE_1X"]
    if scale_raw:
        run_args = tuple(shlex.split(scale_raw))
    elif manifest_scales:
        ms = manifest_scales.get(name) or manifest_scales.get(bench_dir.name)
        if ms is not None:
            chosen = (ms[1] or ms[0]) if want_large else (ms[0] or ms[1])
            run_args = (chosen,) if chosen else ()
        else:
            run_args = ()
    else:
        run_args = ()
    extra_cflags = tuple(shlex.split(cfg["EXTRA_CFLAGS"])) if cfg["EXTRA_CFLAGS"] else ()
    extra_zed_flags = tuple(shlex.split(cfg["EXTRA_ZED_FLAGS"])) if cfg["EXTRA_ZED_FLAGS"] else ()
    declared_mode, mode_source, max_ratio, exit_code_only, conf_errors = _parse_conf_policy(
        cfg, c_src, zed_src
    )
    return BenchmarkPair(
        name=name,
        c_src=c_src.resolve(),
        zed_src=zed_src.resolve(),
        bench_dir=bench_dir.resolve(),
        root_dir=root_dir.resolve(),
        conf_path=conf_path.resolve() if conf_path else None,
        run_args=run_args,
        extra_cflags=extra_cflags,
        extra_zed_flags=extra_zed_flags,
        declared_mode=declared_mode,
        mode_source=mode_source,
        max_ratio=max_ratio,
        exit_code_only=exit_code_only,
        conf_errors=conf_errors,
    )


def discover_benchmarks(
    search_roots: Sequence[Path],
    name_filter: Optional[str] = None,
    limit: Optional[int] = None,
    scale: str = "1x",
) -> List[BenchmarkPair]:
    """Discover all C-vs-Zed benchmark pairs across `search_roots`.

    Supports:
    - Same-directory stem pairs: `<dir>/<stem>.c` + `<dir>/<stem>.zed`
    - Subdir layouts: `<dir>/c/*.c` + `<dir>/zed/*.zed`, `<dir>/ref/*.c` + `<dir>/zed/*.zed`,
      and `<dir>/ref/<stem>.c` + `<dir>/<stem>.zed`
    - Multi-file benchmark directories (ignoring `zed_entry.c`, `pmu_run.c`, `neg_controls.*`, and helper modules)
    - Optional `manifest.json` (`smoke_n` / `bench_n`) CLI arg wiring when `.conf` is absent
    """
    regex = re.compile(name_filter) if name_filter else None
    discovered: List[BenchmarkPair] = []
    seen_real_pairs: set[Tuple[Path, Path]] = set()
    seen_names: set[str] = set()

    def register(pair: BenchmarkPair) -> None:
        real_key = (pair.c_src, pair.zed_src)
        if real_key in seen_real_pairs:
            return
        name = pair.name
        if name in seen_names:
            prefix = pair.root_dir.name
            candidate = f"{prefix}/{name}"
            idx = 2
            while candidate in seen_names:
                candidate = f"{prefix}_{idx}/{name}"
                idx += 1
            pair = dataclasses.replace(pair, name=candidate)
        if regex and not (regex.search(pair.name) or regex.search(pair.c_src.stem)):
            return
        seen_real_pairs.add(real_key)
        seen_names.add(pair.name)
        discovered.append(pair)

    for raw_root in search_roots:
        root = raw_root.resolve()
        if not root.is_dir():
            continue
        manifest_scales = load_manifest_scales(root)
        for dp_str, dirnames, filenames in os.walk(root):
            dp = Path(dp_str)
            rel_dp = dp.relative_to(root)
            dirnames[:] = sorted(
                d
                for d in dirnames
                if not d.startswith(".") and not (rel_dp == Path(".") and d == "tests")
            )
            if _is_hidden_rel(rel_dp) or (rel_dp.parts and rel_dp.parts[0] == "tests"):
                continue

            rel_prefix = "" if rel_dp == Path(".") else rel_dp.as_posix()

            # 1. Subdir layouts: c/ + zed/ and ref/ + zed/
            for c_sub_name in ("c", "ref"):
                sub_pairs = _pair_subdir_files(dp / c_sub_name, dp / "zed")
                for stem, c_f, z_f in sub_pairs:
                    if len(sub_pairs) == 1 and rel_prefix:
                        bname = rel_prefix
                    elif rel_prefix:
                        bname = f"{rel_prefix}/{stem}"
                    else:
                        bname = stem
                    register(
                        _make_pair(
                            bname,
                            c_f,
                            z_f,
                            dp,
                            root,
                            stem,
                            scale=scale,
                            manifest_scales=manifest_scales,
                        )
                    )

            # 2. Subdir layout: ref/<stem>.c + <dir>/<stem>.zed
            ref_dir = dp / "ref"
            if ref_dir.is_dir():
                ref_c_files = sorted(
                    p
                    for p in ref_dir.iterdir()
                    if p.is_file()
                    and p.suffix == ".c"
                    and not p.name.startswith(".")
                    and p.name not in HELPER_C_NAMES
                )
                local_z_files = sorted(
                    dp / fn
                    for fn in filenames
                    if fn.endswith(".zed") and not fn.startswith(".") and not _is_helper_zed(dp / fn)
                )
                local_z_by_stem = {p.stem: p for p in local_z_files}
                matched_ref = False
                for cf in ref_c_files:
                    if cf.stem in local_z_by_stem:
                        matched_ref = True
                        bname = f"{rel_prefix}/{cf.stem}" if rel_prefix else cf.stem
                        register(
                            _make_pair(
                                bname,
                                cf,
                                local_z_by_stem[cf.stem],
                                dp,
                                root,
                                cf.stem,
                                scale=scale,
                                manifest_scales=manifest_scales,
                            )
                        )
                if not matched_ref and len(ref_c_files) == 1 and len(local_z_files) == 1:
                    cf, zf = ref_c_files[0], local_z_files[0]
                    bname = rel_prefix if rel_prefix else cf.stem
                    register(
                        _make_pair(
                            bname,
                            cf,
                            zf,
                            dp,
                            root,
                            cf.stem,
                            scale=scale,
                            manifest_scales=manifest_scales,
                        )
                    )

            # 3. Same-directory stem pairs: <dir>/<stem>.c + <dir>/<stem>.zed
            fn_set = set(filenames)
            for fn in sorted(filenames):
                if not fn.endswith(".c") or fn.startswith(".") or fn in HELPER_C_NAMES:
                    continue
                stem = fn[:-2]
                z_name = f"{stem}.zed"
                if z_name in fn_set:
                    c_f = dp / fn
                    z_f = dp / z_name
                    bname = f"{rel_prefix}/{stem}" if rel_prefix else stem
                    register(
                        _make_pair(
                            bname,
                            c_f,
                            z_f,
                            dp,
                            root,
                            stem,
                            scale=scale,
                            manifest_scales=manifest_scales,
                        )
                    )

    discovered.sort(key=lambda b: b.name)
    if limit is not None:
        discovered = discovered[:limit]
    return discovered


def parse_cores(spec: str) -> List[int]:
    cores: List[int] = []
    for part in spec.split(","):
        tok = part.strip()
        if not tok:
            continue
        val = int(tok)
        if val < 1:
            raise ValueError(f"Core count must be >= 1, got {val}")
        if val not in cores:
            cores.append(val)
    if not cores:
        raise ValueError("At least one core count is required")
    return cores


def get_available_cpus() -> List[int]:
    """Return available logical CPUs ordered with unique physical cores first (avoiding SMT contention)."""
    cpus: List[int] = []
    if hasattr(os, "sched_getaffinity"):
        try:
            cpus = sorted(os.sched_getaffinity(0))
        except OSError:
            cpus = []
    if not cpus:
        count = os.cpu_count() or 1
        cpus = list(range(count))
    if platform.system() != "Linux":
        return cpus
    primary: List[int] = []
    siblings: List[int] = []
    seen_cores: set[Tuple[str, str]] = set()
    for cpu in cpus:
        topo = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology")
        try:
            pkg = (topo / "physical_package_id").read_text(encoding="utf-8").strip()
            cid = (topo / "core_id").read_text(encoding="utf-8").strip()
            key = (pkg, cid)
            if key not in seen_cores:
                seen_cores.add(key)
                primary.append(cpu)
            else:
                siblings.append(cpu)
        except OSError:
            primary.append(cpu)
    return primary + siblings


def resolve_compile_timeout(timeout: float, compile_timeout: Optional[float] = None) -> float:
    """Resolve compilation timeout so short per-binary execution `--timeout` never truncates rt_shim/emit-obj."""
    if compile_timeout is not None:
        return compile_timeout
    return max(timeout, DEFAULT_COMPILE_TIMEOUT)


def build_pinned_cmd(
    cmd: Sequence[str],
    cores: int,
    taskset_bin: Optional[str],
    avail_cpus: Sequence[int],
    *,
    cpu_offset: int = 0,
) -> List[str]:
    if not taskset_bin or not avail_cpus:
        return list(cmd)
    n_avail = len(avail_cpus)
    count = min(cores, n_avail)
    start = (cpu_offset % n_avail) if (cpu_offset and n_avail > 0) else 0
    chosen = [avail_cpus[(start + i) % n_avail] for i in range(count)]
    if len(chosen) >= 2 and chosen == list(range(chosen[0], chosen[-1] + 1)):
        mask = f"{chosen[0]}-{chosen[-1]}"
    else:
        mask = ",".join(str(c) for c in chosen)
    return [taskset_bin, "-c", mask, *cmd]


def run_subprocess(
    cmd: Sequence[str],
    env: Optional[Dict[str, str]] = None,
    cwd: Optional[Path] = None,
    timeout: float = 120.0,
) -> Tuple[int, bytes, bytes, float]:
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            list(cmd),
            capture_output=True,
            env=env,
            cwd=str(cwd) if cwd else None,
            timeout=timeout,
        )
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return proc.returncode, proc.stdout, proc.stderr, elapsed_ms
    except subprocess.TimeoutExpired as exc:
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        out = exc.stdout if isinstance(exc.stdout, bytes) else (exc.stdout or "").encode("utf-8", "replace")
        err = exc.stderr if isinstance(exc.stderr, bytes) else (exc.stderr or "").encode("utf-8", "replace")
        return 124, out, err + b"\nTIMEOUT", elapsed_ms
    except OSError as exc:
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return 127, b"", str(exc).encode("utf-8", "replace"), elapsed_ms


def _read_proc_threads(pid: int) -> int:
    """Read `Threads:` count from `/proc/<pid>/status` on Linux, returning 0 if unavailable."""
    try:
        with open(f"/proc/{pid}/status", "r", encoding="utf-8", errors="replace") as fh:
            for line in fh:
                if line.startswith("Threads:"):
                    parts = line.split()
                    if len(parts) >= 2:
                        return int(parts[1])
                    return 0
    except (OSError, ValueError):
        return 0
    return 0


def _sample_proc_concurrency(root_pid: int) -> Tuple[int, int]:
    """Sample `(root_threads, total_tree_threads)` for `root_pid` and its descendants."""
    root_threads = _read_proc_threads(root_pid)
    if root_threads <= 0:
        return 0, 0
    total = root_threads
    visited = {root_pid}
    stack = [root_pid]
    depth = 0
    while stack and depth < 32:
        cur = stack.pop()
        depth += 1
        task_dir = f"/proc/{cur}/task"
        try:
            tids = os.listdir(task_dir)
        except OSError:
            continue
        for tid in tids:
            try:
                with open(f"{task_dir}/{tid}/children", "r", encoding="utf-8", errors="replace") as cf:
                    child_text = cf.read().strip()
            except OSError:
                continue
            if not child_text:
                continue
            for tok in child_text.split():
                try:
                    cpid = int(tok)
                except ValueError:
                    continue
                if cpid in visited:
                    continue
                visited.add(cpid)
                cth = _read_proc_threads(cpid)
                if cth > 0:
                    total += cth
                    stack.append(cpid)
    return root_threads, total


def _waitstatus_to_rc(status: int) -> int:
    if hasattr(os, "waitstatus_to_exitcode"):
        return os.waitstatus_to_exitcode(status)
    if os.WIFEXITED(status):
        return os.WEXITSTATUS(status)
    if os.WIFSIGNALED(status):
        return -os.WTERMSIG(status)
    return 1


def run_subprocess_instrumented(
    cmd: Sequence[str],
    env: Optional[Dict[str, str]] = None,
    cwd: Optional[Path] = None,
    timeout: float = 120.0,
) -> Tuple[int, bytes, bytes, float, float, float, int, int]:
    """Execute `cmd` while measuring wall time, user/sys CPU time, and peak thread/process concurrency.

    Returns:
        `(returncode, stdout, stderr, wall_ms, user_ms, sys_ms, max_threads, max_concurrency)`
    """
    is_linux = platform.system() == "Linux"
    can_wait4 = hasattr(os, "wait4")

    if not can_wait4:
        rc, out, err, wall_ms = run_subprocess(cmd, env=env, cwd=cwd, timeout=timeout)
        return rc, out, err, wall_ms, 0.0, 0.0, 1, 1

    with tempfile.TemporaryFile() as out_f, tempfile.TemporaryFile() as err_f:
        t0 = time.perf_counter()
        try:
            proc = subprocess.Popen(
                list(cmd),
                stdout=out_f,
                stderr=err_f,
                env=env,
                cwd=str(cwd) if cwd else None,
            )
        except OSError as exc:
            wall_ms = (time.perf_counter() - t0) * 1000.0
            return 127, b"", str(exc).encode("utf-8", "replace"), wall_ms, 0.0, 0.0, 0, 0

        max_threads = 1
        max_concurrency = 1
        timed_out = False
        user_ms = 0.0
        sys_ms = 0.0
        rc = 0
        deadline = t0 + timeout

        while True:
            if is_linux:
                th, conc = _sample_proc_concurrency(proc.pid)
                if th > max_threads:
                    max_threads = th
                if conc > max_concurrency:
                    max_concurrency = conc

            try:
                wpid, wstatus, rusage = os.wait4(proc.pid, os.WNOHANG)
            except ChildProcessError:
                rc = proc.returncode if proc.returncode is not None else 1
                break

            if wpid == proc.pid:
                rc = _waitstatus_to_rc(wstatus)
                proc.returncode = rc
                user_ms = rusage.ru_utime * 1000.0
                sys_ms = rusage.ru_stime * 1000.0
                break

            now = time.perf_counter()
            if now >= deadline:
                timed_out = True
                try:
                    proc.kill()
                except OSError:
                    pass
                try:
                    _, _, rusage = os.wait4(proc.pid, 0)
                    user_ms = rusage.ru_utime * 1000.0
                    sys_ms = rusage.ru_stime * 1000.0
                except ChildProcessError:
                    pass
                rc = 124
                proc.returncode = rc
                break

            elapsed_s = now - t0
            time.sleep(0.0002 if elapsed_s < 0.025 else 0.001)

        wall_ms = (time.perf_counter() - t0) * 1000.0
        out_f.seek(0)
        err_f.seek(0)
        out = out_f.read()
        err = err_f.read()
        if timed_out:
            err += b"\nTIMEOUT"
        return rc, out, err, wall_ms, user_ms, sys_ms, max_threads, max_concurrency


def is_parallel_observation(
    cores: int, max_threads: int, max_concurrency: int, user_ms: float, wall_ms: float
) -> bool:
    """Return True iff runtime observation proves real multi-thread / multi-process concurrency."""
    if cores < 2:
        return False
    if max_threads >= 2 or max_concurrency >= 2:
        return True
    if wall_ms > 0.0 and user_ms > wall_ms * USER_OVER_WALL_MIN_RATIO and (user_ms - wall_ms) >= USER_OVER_WALL_MIN_EXCESS_MS:
        return True
    return False


def _is_valid_ar_archive(path: Path) -> bool:
    try:
        if not path.is_file() or path.stat().st_size < 8:
            return False
        with path.open("rb") as fh:
            return fh.read(8) == b"!<arch>\n"
    except OSError:
        return False


def _is_valid_elf_obj(path: Path) -> bool:
    try:
        if not path.is_file() or path.stat().st_size < 16:
            return False
        with path.open("rb") as fh:
            return fh.read(4) == b"\x7fELF"
    except OSError:
        return False


def _detect_obj_c_ffi_undefs(z_obj: Path, zed_src: Path) -> bool:
    """Return True iff `z_obj` references external C/libc/pthread FFI symbols outside pure-Zed RT."""
    nm_bin = shutil.which("nm")
    if nm_bin and z_obj.is_file():
        rc, out, _, _ = run_subprocess([nm_bin, "-u", str(z_obj)], timeout=15.0)
        if rc == 0:
            for line in out.decode("utf-8", "replace").splitlines():
                parts = line.split()
                if len(parts) == 2 and parts[0] == "U":
                    sym = parts[1]
                    if not sym.startswith(PURE_RT_INTERNAL_PREFIXES):
                        return True
            return False
    try:
        text = zed_src.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    return bool(ZED_C_FFI_PATTERN.search(_strip_comments(text)))


class ZedToolchain:
    """Manages Zed compilation mode, pure-Zed zero-C-shim runtime / legacy C shim setup, and linking."""

    def __init__(
        self,
        compiler: Path,
        cc_bin: str,
        repo_root: Path,
        work_dir: Path,
        zero_c_shim: bool = False,
        rt_archive: Optional[Path] = None,
        start_obj: Optional[Path] = None,
        ld_bin: Optional[str] = None,
        rt_shim: Optional[Path] = None,
        legacy_c_shim: bool = False,
        timeout: float = 120.0,
    ) -> None:
        self.compiler = compiler
        self.cc_bin = cc_bin
        self.repo_root = repo_root
        self.work_dir = work_dir
        self.zero_c_shim = zero_c_shim
        self.rt_archive_arg = rt_archive
        self.start_obj_arg = start_obj
        self.ld_bin_arg = ld_bin
        self.rt_shim_arg = rt_shim
        self.legacy_c_shim = legacy_c_shim
        self.timeout = timeout
        self.is_linux = platform.system() == "Linux"
        self._ffi_lock = threading.Lock()

        self.emit_mode: str = "emit-obj"
        self.runtime_mode: str = "rt_shim_auto"
        self.rt_archive_path: Optional[Path] = None
        self.start_obj_path: Optional[Path] = None
        self.ld_bin_resolved: Optional[str] = None
        self.rt_shim_obj: Optional[Path] = None
        self.main_shim_obj: Optional[Path] = None
        self.pure_ffi_main_obj: Optional[Path] = None

    def prepare(self) -> None:
        if not self.compiler.is_file() or not os.access(self.compiler, os.X_OK):
            raise RuntimeError(f"Zed compiler not found or not executable: {self.compiler}")

        if self.zero_c_shim and self.legacy_c_shim:
            raise RuntimeError("Conflicting flags: --zero-c-shim and --legacy-c-shim cannot both be set")
        if self.zero_c_shim and self.rt_shim_arg is not None:
            raise RuntimeError("Conflicting flags: --zero-c-shim and --rt-shim cannot both be set")
        if self.legacy_c_shim and (self.rt_archive_arg is not None or self.start_obj_arg is not None):
            raise RuntimeError("Conflicting flags: --legacy-c-shim cannot be combined with --rt-archive/--start-obj")

        self.emit_mode = self._detect_emit_mode()
        if self.emit_mode == "direct-build":
            self.runtime_mode = "compiler_direct_build"
            return

        explicit_legacy = self.legacy_c_shim or self.rt_shim_arg is not None
        use_pure_rt = not explicit_legacy

        if use_pure_rt:
            archive, start_obj = self._find_pure_zed_runtime()
            if archive is None or (self.start_obj_arg is None and start_obj is None):
                staged_arc, staged_start = self._stage_pure_zed_runtime()
                if archive is None and staged_arc is not None:
                    archive = staged_arc
                if start_obj is None and staged_start is not None:
                    start_obj = staged_start
            if archive is None:
                raise RuntimeError(
                    "Pure-Zed --zero-c-shim mode requires libzed_rt_pure.a (and zed_start.o), "
                    "but none could be found or staged (pass --rt-archive/--start-obj or set "
                    "ZED_RT_PURE_ARCHIVE / ZED_START_OBJ)"
                )
            self.rt_archive_path = archive
            self.start_obj_path = start_obj
            if self.start_obj_path is not None:
                self.ld_bin_resolved = self._resolve_ld_bin()
                self.runtime_mode = "zero_c_shim_pure_rt"
            else:
                self.runtime_mode = "zero_c_shim_archive"
                self.pure_ffi_main_obj = self._ensure_pure_ffi_main()
            return

        self.runtime_mode = "rt_shim_legacy" if self.legacy_c_shim else "rt_shim_auto"
        self.rt_shim_obj = self._ensure_rt_shim()
        self.main_shim_obj = self._ensure_main_shim()

    def _detect_emit_mode(self) -> str:
        probe_src = self.work_dir / "_emit_probe.zed"
        probe_obj = self.work_dir / "_emit_probe.o"
        probe_bin = self.work_dir / "_emit_probe_bin"
        probe_src.write_text("main(m: MainArgs) -> int { 0 }\n", encoding="utf-8")
        try:
            rc, _, _, _ = run_subprocess(
                [str(self.compiler), "emit-obj", str(probe_src), str(probe_obj)],
                timeout=self.timeout,
            )
            if rc == 0 and probe_obj.is_file() and probe_obj.stat().st_size > 0:
                return "emit-obj"

            rc, _, _, _ = run_subprocess(
                [str(self.compiler), "build", "--emit-obj", str(probe_src), "-o", str(probe_obj)],
                timeout=self.timeout,
            )
            if rc == 0 and probe_obj.is_file() and probe_obj.stat().st_size > 0:
                return "build-emit-obj"

            rc, _, _, _ = run_subprocess(
                [str(self.compiler), "build", "-o", str(probe_bin), str(probe_src)],
                timeout=self.timeout,
            )
            if rc == 0 and probe_bin.is_file() and os.access(probe_bin, os.X_OK):
                return "direct-build"
            return "emit-obj"
        finally:
            for p in (probe_src, probe_obj, probe_bin):
                if p.exists():
                    p.unlink()

    def _resolve_ld_bin(self) -> str:
        requested = self.ld_bin_arg or os.environ.get("ZED_LD")
        if requested:
            resolved = shutil.which(requested) or (requested if os.path.isfile(requested) and os.access(requested, os.X_OK) else None)
            if not resolved:
                raise RuntimeError(f"Requested static linker not found or not executable: {requested}")
            return resolved
        for cand in ("ld.lld", "ld"):
            found = shutil.which(cand)
            if found:
                return found
        raise RuntimeError("No pure static ELF linker (ld.lld or ld) found on PATH for --zero-c-shim")

    def _find_pure_zed_runtime(self) -> Tuple[Optional[Path], Optional[Path]]:
        if self.rt_archive_arg is not None:
            if not _is_valid_ar_archive(self.rt_archive_arg):
                raise RuntimeError(f"Specified --rt-archive is missing or not a valid ar archive: {self.rt_archive_arg}")
        if self.start_obj_arg is not None:
            if not _is_valid_elf_obj(self.start_obj_arg):
                raise RuntimeError(f"Specified --start-obj is missing or not a valid ELF object: {self.start_obj_arg}")

        candidates: List[Path] = []
        if self.rt_archive_arg is not None:
            candidates.append(self.rt_archive_arg)
        else:
            for env_key in ("ZED_RT_PURE_ARCHIVE", "ZED_PURE_RT_ARCHIVE"):
                env_arc = os.environ.get(env_key)
                if env_arc:
                    candidates.append(Path(env_arc))
            if self.start_obj_arg is not None:
                candidates.extend(
                    [
                        self.start_obj_arg.parent / "libzed_rt_pure_full.a",
                        self.start_obj_arg.parent / "libzed_rt_pure.a",
                    ]
                )
            candidates.extend(
                [
                    self.compiler.parent.parent / "lib" / "zed" / "rt" / "libzed_rt_pure_full.a",
                    self.compiler.parent.parent / "lib" / "zed" / "rt" / "libzed_rt_pure.a",
                    self.compiler.parent / "libzed_rt_pure_full.a",
                    self.compiler.parent / "libzed_rt_pure.a",
                    self.repo_root / "lib" / "zed" / "rt" / "libzed_rt_pure_full.a",
                    self.repo_root / "lib" / "zed" / "rt" / "libzed_rt_pure.a",
                    self.repo_root / "libzed_rt_pure_full.a",
                    self.repo_root / "libzed_rt_pure.a",
                    self.repo_root / "build" / "libzed_rt_pure_full.a",
                    self.repo_root / "build" / "libzed_rt_pure.a",
                    self.repo_root / "target" / "libzed_rt_pure_full.a",
                    self.repo_root / "target" / "libzed_rt_pure.a",
                    Path("/tmp/libzed_rt_pure_full.a"),
                    Path("/tmp/libzed_rt_pure.a"),
                    Path("/tmp/z16_libzed_rt_pure.a"),
                ]
            )
        archive = next((p.resolve() for p in candidates if _is_valid_ar_archive(p)), None)
        if archive is None:
            return None, self.start_obj_arg.resolve() if self.start_obj_arg is not None else None

        start_candidates: List[Path] = []
        if self.start_obj_arg is not None:
            start_candidates.append(self.start_obj_arg)
        else:
            env_start = os.environ.get("ZED_START_OBJ")
            if env_start:
                start_candidates.append(Path(env_start))
            start_candidates.extend(
                [
                    archive.parent / "zed_start.o",
                    archive.parent / "z20a_start.o",
                    archive.parent / "z16_start.o",
                    archive.parent / "start_rt.o",
                    self.compiler.parent.parent / "lib" / "zed" / "rt" / "zed_start.o",
                    Path("/tmp/zed_start.o"),
                    Path("/tmp/z16_start.o"),
                ]
            )
        start_obj = next((p.resolve() for p in start_candidates if _is_valid_elf_obj(p)), None)
        return archive, start_obj

    def _stage_pure_zed_runtime(self) -> Tuple[Optional[Path], Optional[Path]]:
        """Auto-stage `libzed_rt_pure_full.a` + `z20a_start.o` (or `stage-pure-rt` fallback)."""
        scripts_dir = self.repo_root / "scripts"
        if (scripts_dir / "stage_z20d_zero_c_shim_cutover_gate.py").is_file():
            try:
                if str(scripts_dir) not in sys.path:
                    sys.path.insert(0, str(scripts_dir))
                import stage_z20d_zero_c_shim_cutover_gate as z20d  # noqa: E402
                rt_dir = self.work_dir / "pure_rt_z20d"
                rt_dir.mkdir(parents=True, exist_ok=True)
                arc, start_o, _, _ = z20d.build_full_unified_archive(
                    self.repo_root, self.compiler, rt_dir, jobs=4, json_mode=True
                )
                if _is_valid_ar_archive(arc) and _is_valid_elf_obj(start_o):
                    return arc.resolve(), start_o.resolve()
            except Exception:
                pass
        stage_script = self.repo_root / "scripts" / "build_pure_zed_release.sh"
        if not stage_script.is_file():
            return None, None
        stage_dir = self.work_dir / "pure_rt_stage"
        rc, out, err, _ = run_subprocess(
            [
                "bash",
                str(stage_script),
                "stage-pure-rt",
                "--stage-dir",
                str(stage_dir),
                "--compiler",
                str(self.compiler),
            ],
            cwd=self.repo_root,
            timeout=max(self.timeout, 180.0),
        )
        if rc != 0:
            msg = (out + err).decode("utf-8", "replace").strip()[:400]
            raise RuntimeError(f"Failed to auto-stage pure-Zed runtime via stage-pure-rt (rc={rc}): {msg}")
        arc = stage_dir / "lib" / "zed" / "rt" / "libzed_rt_pure.a"
        start_o = stage_dir / "lib" / "zed" / "rt" / "zed_start.o"
        if not (_is_valid_ar_archive(arc) and _is_valid_elf_obj(start_o)):
            raise RuntimeError(f"stage-pure-rt did not produce valid libzed_rt_pure.a + zed_start.o in {stage_dir}")
        return arc.resolve(), start_o.resolve()

    def _ensure_rt_shim(self) -> Path:
        if self.rt_shim_arg is not None:
            if not self.rt_shim_arg.is_file():
                raise RuntimeError(f"Specified --rt-shim not found: {self.rt_shim_arg}")
            if self.rt_shim_arg.suffix == ".o":
                return self.rt_shim_arg
            out_o = self.work_dir / "rt_shim.o"
            rc, out, err, _ = run_subprocess(
                [self.cc_bin, "-O2", "-g0", "-ffp-contract=off", "-fno-strict-aliasing", "-c", str(self.rt_shim_arg), "-o", str(out_o)],
                timeout=self.timeout,
            )
            if rc != 0:
                raise RuntimeError(f"Failed to compile rt_shim.c: {(out + err).decode('utf-8', 'replace')[:400]}")
            return out_o

        env_obj = os.environ.get("RT_SHIM_O")
        if env_obj:
            cand = Path(env_obj)
            if cand.is_file() and cand.stat().st_size > 0:
                return cand

        rt_shim_c = self.repo_root / "zed" / "selfhost" / "stage1_driver" / "rt_shim.c"
        rt_shim_c_mtime = rt_shim_c.stat().st_mtime if rt_shim_c.is_file() else 0.0
        for cand in (self.compiler.parent / "rt_shim.o", Path("/tmp/s2/rt_shim.o")):
            if cand.is_file() and cand.stat().st_size > 0:
                if rt_shim_c_mtime == 0.0 or cand.stat().st_mtime >= rt_shim_c_mtime:
                    return cand

        if not rt_shim_c.is_file():
            raise RuntimeError(
                f"Cannot locate rt_shim.o or rt_shim.c (checked {rt_shim_c}); "
                "use --zero-c-shim (libzed_rt_pure.a + zed_start.o) instead"
            )
        out_o = self.work_dir / "rt_shim.o"
        rc, out, err, _ = run_subprocess(
            [self.cc_bin, "-O2", "-g0", "-ffp-contract=off", "-fno-strict-aliasing", "-c", str(rt_shim_c), "-o", str(out_o)],
            timeout=self.timeout,
        )
        if rc != 0:
            raise RuntimeError(f"Failed to compile {rt_shim_c}: {(out + err).decode('utf-8', 'replace')[:400]}")
        return out_o

    def _ensure_main_shim(self) -> Path:
        main_c = self.work_dir / "main_shim.c"
        main_o = self.work_dir / "main_shim.o"
        if main_o.is_file() and main_o.stat().st_size > 0:
            return main_o
        main_c.write_text(MAIN_SHIM_SOURCE, encoding="utf-8")
        rc, out, err, _ = run_subprocess(
            [self.cc_bin, "-O2", "-g0", "-ffp-contract=off", "-fno-strict-aliasing", "-c", str(main_c), "-o", str(main_o)],
            timeout=self.timeout,
        )
        if rc != 0:
            raise RuntimeError(f"Failed to compile main_shim.c: {(out + err).decode('utf-8', 'replace')[:400]}")
        return main_o

    def _ensure_pure_ffi_main(self) -> Path:
        with self._ffi_lock:
            if self.pure_ffi_main_obj is not None and self.pure_ffi_main_obj.is_file():
                return self.pure_ffi_main_obj
            main_c = self.work_dir / "pure_rt_ffi_main.c"
            main_o = self.work_dir / "pure_rt_ffi_main.o"
            if not (main_o.is_file() and main_o.stat().st_size > 0):
                main_c.write_text(PURE_RT_FFI_MAIN_SOURCE, encoding="utf-8")
                rc, out, err, _ = run_subprocess(
                    [self.cc_bin, "-O2", "-g0", "-ffp-contract=off", "-fno-strict-aliasing", "-c", str(main_c), "-o", str(main_o)],
                    timeout=self.timeout,
                )
                if rc != 0:
                    raise RuntimeError(
                        f"Failed to compile pure_rt_ffi_main.c: {(out + err).decode('utf-8', 'replace')[:400]}"
                    )
            self.pure_ffi_main_obj = main_o
            return main_o

    def compile_zed(self, pair: BenchmarkPair, z_obj: Path, z_bin: Path) -> Tuple[bool, float, str]:
        compile_cwd = pair.zed_src.parent
        if self.emit_mode == "direct-build":
            cmd = [str(self.compiler), "build", *pair.extra_zed_flags, "-o", str(z_bin), str(pair.zed_src)]
            rc, out, err, elapsed_ms = run_subprocess(cmd, cwd=compile_cwd, timeout=self.timeout)
            if rc != 0 or not z_bin.is_file():
                msg = (out + err).decode("utf-8", "replace").strip()[:300]
                return False, elapsed_ms, f"zed build failed (rc={rc}): {msg}"
            return True, elapsed_ms, ""

        if self.emit_mode == "build-emit-obj":
            emit_cmd = [
                str(self.compiler),
                "build",
                "--emit-obj",
                *pair.extra_zed_flags,
                str(pair.zed_src),
                "-o",
                str(z_obj),
            ]
        else:
            emit_cmd = [str(self.compiler), "emit-obj", *pair.extra_zed_flags, str(pair.zed_src), str(z_obj)]

        rc, out, err, emit_ms = run_subprocess(emit_cmd, cwd=compile_cwd, timeout=self.timeout)
        if rc != 0 or not z_obj.is_file() or z_obj.stat().st_size == 0:
            msg = (out + err).decode("utf-8", "replace").strip()[:300]
            return False, emit_ms, f"zed emit-obj failed (rc={rc}): {msg}"

        used_static_ld = False
        if self.rt_archive_path is not None:
            needs_c_ffi = _detect_obj_c_ffi_undefs(z_obj, pair.zed_src)
            if self.start_obj_path is not None and not needs_c_ffi:
                ld_bin = self.ld_bin_resolved or self._resolve_ld_bin()
                link_cmd = [
                    ld_bin,
                    "-static",
                    "-nostdlib",
                    "--build-id=none",
                    "-e",
                    "_start",
                    str(self.start_obj_path),
                    str(z_obj),
                    "--start-group",
                    str(self.rt_archive_path),
                    "--end-group",
                    "-o",
                    str(z_bin),
                ]
                used_static_ld = True
            else:
                ffi_main_o = self._ensure_pure_ffi_main()
                link_cmd = [self.cc_bin, "-O2", "-fno-strict-aliasing", "-pthread"]
                if self.is_linux:
                    link_cmd.extend(["-no-pie", "-rdynamic"])
                link_cmd.extend(
                    [
                        str(ffi_main_o),
                        str(z_obj),
                        "-Wl,--start-group",
                        str(self.rt_archive_path),
                        "-Wl,--end-group",
                        "-o",
                        str(z_bin),
                    ]
                )
                if self.is_linux:
                    link_cmd.extend(["-lpthread", "-ldl", "-lm"])
        else:
            link_cmd = [self.cc_bin, "-O2", "-fno-strict-aliasing", "-pthread"]
            if self.is_linux:
                link_cmd.extend(["-no-pie", "-rdynamic"])
            link_cmd.extend([str(self.main_shim_obj), str(self.rt_shim_obj), str(z_obj), "-o", str(z_bin)])
            if self.is_linux:
                link_cmd.extend(["-lpthread", "-ldl", "-lm"])

        rc, out, err, link_ms = run_subprocess(link_cmd, timeout=self.timeout)
        total_ms = emit_ms + link_ms
        if rc != 0 or not z_bin.is_file():
            msg = (out + err).decode("utf-8", "replace").strip()[:300]
            return False, total_ms, f"zed link failed (rc={rc}): {msg}"
        if used_static_ld:
            try:
                os.chmod(z_bin, 0o755)
            except OSError:
                pass
        return True, total_ms, ""


def compile_c_reference(
    cc_bin: str,
    pair: BenchmarkPair,
    c_bin: Path,
    timeout: float = 120.0,
) -> Tuple[bool, float, bool, str]:
    uses_omp = detect_openmp(pair.c_src)
    cmd = [cc_bin, "-O3", "-ffp-contract=off", "-pthread"]
    if uses_omp:
        cmd.append("-fopenmp")
    cmd.extend(pair.extra_cflags)
    cmd.extend([str(pair.c_src), "-o", str(c_bin), "-lm", "-lpthread"])
    rc, out, err, elapsed_ms = run_subprocess(cmd, timeout=timeout)
    if rc != 0 or not c_bin.is_file():
        msg = (out + err).decode("utf-8", "replace").strip()[:300]
        return False, elapsed_ms, uses_omp, f"c compile failed (rc={rc}): {msg}"
    return True, elapsed_ms, uses_omp, ""


def _build_run_env(cores: int, is_zed: bool, *, rt_strict: bool = True) -> Dict[str, str]:
    env = dict(os.environ)
    c_str = str(cores)
    env["OMP_NUM_THREADS"] = c_str
    env["C_THREADS"] = c_str
    env["ZED_THREADS"] = c_str
    env["ZED_WORKERS"] = c_str
    env["ZED_RT_WORKERS"] = c_str
    env["ZED_NUM_THREADS"] = c_str
    env["RAYON_NUM_THREADS"] = c_str
    # Enforce strict zero-leak Perceus RC verification on every Zed run (and expose consistently).
    env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
    env["ZED_RT_STRICT"] = "1" if rt_strict else "0"
    if is_zed:
        env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
        env["ZED_RT_STRICT"] = "1" if rt_strict else "0"
    return env


def _format_rc_note(rc: int) -> str:
    if rc == 86:
        return " (Perceus RC leak rc=86)"
    if rc == 87:
        return " (ZED_RT_STRICT runtime corruption rc=87)"
    if rc == 124:
        return " (TIMEOUT)"
    if rc < 0:
        return f" (killed by signal {-rc})"
    return ""


def run_binary_for_cores(
    binary: Path,
    run_args: Sequence[str],
    cores: int,
    runs: int,
    taskset_bin: Optional[str],
    avail_cpus: Sequence[int],
    timeout: float,
    *,
    is_zed: bool = False,
    exit_code_only: bool = False,
    clean_timing: bool = False,
    cpu_offset: int = 0,
) -> CoreRunMetrics:
    cmd = build_pinned_cmd([str(binary), *run_args], cores, taskset_bin, avail_cpus, cpu_offset=cpu_offset)

    times_ms: List[float] = []
    users_ms: List[float] = []
    syss_ms: List[float] = []
    peak_threads = 1
    peak_concurrency = 1
    any_parallel = False
    first_digest: Optional[str] = None
    first_stdout_bytes = 0

    # Under --clean-timing, execute a mandatory dedicated ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 audit pass
    # first, then measure wall-clock runs with ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=0 and verify exact SHA match.
    if is_zed and clean_timing:
        strict_env = _build_run_env(cores, is_zed=True, rt_strict=True)
        rc, out, err, wall_ms, user_ms, sys_ms, max_th, max_conc = run_subprocess_instrumented(
            cmd, env=strict_env, timeout=timeout
        )
        if max_th > peak_threads:
            peak_threads = max_th
        if max_conc > peak_concurrency:
            peak_concurrency = max_conc
        if is_parallel_observation(cores, max_th, max_conc, user_ms, wall_ms):
            any_parallel = True
        if rc != 0:
            err_msg = err.decode("utf-8", "replace").strip()[:240]
            return CoreRunMetrics(
                cores=cores,
                median_ms=None,
                min_ms=None,
                runs_ms=times_ms,
                user_ms_median=None,
                sys_ms_median=None,
                cpu_wall_ratio=None,
                max_threads=peak_threads,
                max_concurrency=peak_concurrency,
                observed_parallel=any_parallel,
                stdout_bytes=len(out),
                sha256=None,
                returncode=rc,
                error=f"strict audit pass exited with rc={rc}{_format_rc_note(rc)}: {err_msg}",
            )
        if not exit_code_only and len(out.strip()) == 0:
            kind = "empty" if len(out) == 0 else "whitespace-only"
            return CoreRunMetrics(
                cores=cores,
                median_ms=None,
                min_ms=None,
                runs_ms=times_ms,
                user_ms_median=round(user_ms, 3),
                sys_ms_median=round(sys_ms, 3),
                cpu_wall_ratio=round(user_ms / wall_ms, 3) if wall_ms > 0 else None,
                max_threads=peak_threads,
                max_concurrency=peak_concurrency,
                observed_parallel=any_parallel,
                stdout_bytes=len(out),
                sha256=None,
                returncode=0,
                error=(
                    f"{kind} stdout ({len(out)} bytes) at {cores}c; refusing trivial comparison "
                    "(set EXIT_CODE_ONLY=1 in .conf if intentional)"
                ),
            )
        first_digest = hashlib.sha256(out).hexdigest()
        first_stdout_bytes = len(out)

    env = _build_run_env(cores, is_zed=is_zed, rt_strict=(not clean_timing))

    for run_idx in range(runs):
        rc, out, err, wall_ms, user_ms, sys_ms, max_th, max_conc = run_subprocess_instrumented(
            cmd, env=env, timeout=timeout
        )
        if max_th > peak_threads:
            peak_threads = max_th
        if max_conc > peak_concurrency:
            peak_concurrency = max_conc
        if is_parallel_observation(cores, max_th, max_conc, user_ms, wall_ms):
            any_parallel = True

        if rc != 0:
            err_msg = err.decode("utf-8", "replace").strip()[:240]
            note = _format_rc_note(rc)
            return CoreRunMetrics(
                cores=cores,
                median_ms=None,
                min_ms=None,
                runs_ms=times_ms,
                user_ms_median=None,
                sys_ms_median=None,
                cpu_wall_ratio=None,
                max_threads=peak_threads,
                max_concurrency=peak_concurrency,
                observed_parallel=any_parallel,
                stdout_bytes=len(out),
                sha256=None,
                returncode=rc,
                error=f"exited with rc={rc}{note} on run {run_idx + 1}/{runs}: {err_msg}",
            )

        # T266: reject empty or whitespace-only stdout unless explicitly marked EXIT_CODE_ONLY=1.
        if not exit_code_only:
            if len(out) == 0:
                return CoreRunMetrics(
                    cores=cores,
                    median_ms=None,
                    min_ms=None,
                    runs_ms=times_ms,
                    user_ms_median=round(user_ms, 3),
                    sys_ms_median=round(sys_ms, 3),
                    cpu_wall_ratio=round(user_ms / wall_ms, 3) if wall_ms > 0 else None,
                    max_threads=peak_threads,
                    max_concurrency=peak_concurrency,
                    observed_parallel=any_parallel,
                    stdout_bytes=0,
                    sha256=None,
                    returncode=0,
                    error=(
                        f"empty stdout (0 bytes) at {cores}c; refusing trivial comparison "
                        "(set EXIT_CODE_ONLY=1 in .conf if intentional)"
                    ),
                )
            if len(out.strip()) == 0:
                return CoreRunMetrics(
                    cores=cores,
                    median_ms=None,
                    min_ms=None,
                    runs_ms=times_ms,
                    user_ms_median=round(user_ms, 3),
                    sys_ms_median=round(sys_ms, 3),
                    cpu_wall_ratio=round(user_ms / wall_ms, 3) if wall_ms > 0 else None,
                    max_threads=peak_threads,
                    max_concurrency=peak_concurrency,
                    observed_parallel=any_parallel,
                    stdout_bytes=len(out),
                    sha256=None,
                    returncode=0,
                    error=(
                        f"whitespace-only stdout ({len(out)} bytes) at {cores}c; refusing trivial comparison "
                        "(set EXIT_CODE_ONLY=1 in .conf if intentional)"
                    ),
                )
        else:
            # Even when explicitly marked EXIT_CODE_ONLY=1, verify positive wall time & real user CPU work.
            if wall_ms <= 0.0 or user_ms < EXIT_CODE_ONLY_MIN_USER_MS:
                return CoreRunMetrics(
                    cores=cores,
                    median_ms=None,
                    min_ms=None,
                    runs_ms=times_ms,
                    user_ms_median=round(user_ms, 3),
                    sys_ms_median=round(sys_ms, 3),
                    cpu_wall_ratio=round(user_ms / wall_ms, 3) if wall_ms > 0 else None,
                    max_threads=peak_threads,
                    max_concurrency=peak_concurrency,
                    observed_parallel=any_parallel,
                    stdout_bytes=len(out),
                    sha256=None,
                    returncode=0,
                    error=(
                        f"exit-code-only run at {cores}c performed no measurable user-space work "
                        f"(wall_ms={wall_ms:.3f}, user_ms={user_ms:.3f})"
                    ),
                )

        digest = hashlib.sha256(out).hexdigest()
        if first_digest is None:
            first_digest = digest
            first_stdout_bytes = len(out)
        elif digest != first_digest:
            return CoreRunMetrics(
                cores=cores,
                median_ms=None,
                min_ms=None,
                runs_ms=times_ms,
                user_ms_median=round(user_ms, 3),
                sys_ms_median=round(sys_ms, 3),
                cpu_wall_ratio=round(user_ms / wall_ms, 3) if wall_ms > 0 else None,
                max_threads=peak_threads,
                max_concurrency=peak_concurrency,
                observed_parallel=any_parallel,
                stdout_bytes=len(out),
                sha256=digest,
                returncode=0,
                error=(
                    f"run-to-run nondeterminism at {cores}c "
                    f"(run 1 sha256={first_digest[:16]} vs run {run_idx + 1} sha256={digest[:16]})"
                ),
            )
        times_ms.append(round(wall_ms, 3))
        users_ms.append(round(user_ms, 3))
        syss_ms.append(round(sys_ms, 3))

    med_wall = round(statistics.median(times_ms), 3)
    min_wall = round(min(times_ms), 3)
    med_user = round(statistics.median(users_ms), 3)
    med_sys = round(statistics.median(syss_ms), 3)
    cpu_wall = round(med_user / med_wall, 3) if med_wall > 0 else None

    if is_parallel_observation(cores, peak_threads, peak_concurrency, med_user, med_wall):
        any_parallel = True

    return CoreRunMetrics(
        cores=cores,
        median_ms=med_wall,
        min_ms=min_wall,
        runs_ms=times_ms,
        user_ms_median=med_user,
        sys_ms_median=med_sys,
        cpu_wall_ratio=cpu_wall,
        max_threads=peak_threads,
        max_concurrency=peak_concurrency,
        observed_parallel=any_parallel,
        stdout_bytes=first_stdout_bytes,
        sha256=first_digest,
        returncode=0,
        error=None,
    )


def evaluate_benchmark(
    idx: int,
    pair: BenchmarkPair,
    toolchain: ZedToolchain,
    cc_bin: str,
    cores_list: Sequence[int],
    runs: int,
    work_dir: Path,
    taskset_bin: Optional[str],
    avail_cpus: Sequence[int],
    timeout: float,
    *,
    compile_timeout: Optional[float] = None,
    worker_slot: int = 0,
    max_ratio_default: float = DEFAULT_MAX_RATIO,
    require_multicore: bool = False,
    sweep_all_cores: bool = False,
    compile_only: bool = False,
    clean_timing: bool = False,
) -> BenchmarkResult:
    c_bin = work_dir / f"bench_{idx}_c"
    z_obj = work_dir / f"bench_{idx}_z.o"
    z_bin = work_dir / f"bench_{idx}_z"

    failures: List[str] = list(pair.conf_errors)
    slow_reasons: List[str] = []
    c_runs: Dict[int, CoreRunMetrics] = {}
    zed_runs: Dict[int, CoreRunMetrics] = {}

    effective_max_ratio = pair.max_ratio if pair.max_ratio is not None else max_ratio_default
    c_static_parallel = detect_c_parallel_source(pair.c_src)
    zed_static_parallel = detect_zed_parallel_source(pair.zed_src)

    # T265: serial pairs run ONLY on 1 core unless --require-multicore or --sweep-all-cores is passed.
    if require_multicore:
        effective_mode = "parallel"
        effective_mode_source = (
            pair.mode_source if pair.declared_mode == "parallel" else "forced_require_multicore"
        )
        cores_to_run = list(cores_list)
        if pair.mode_source == "conf" and pair.declared_mode == "serial":
            failures.append("declared MODE=serial in .conf, rejected under --require-multicore")
    elif pair.declared_mode == "serial":
        effective_mode = "serial"
        effective_mode_source = pair.mode_source
        if sweep_all_cores:
            cores_to_run = list(cores_list)
        else:
            cores_to_run = [1] if 1 in cores_list else [cores_list[0]]
    else:
        effective_mode = "parallel"
        effective_mode_source = pair.mode_source
        cores_to_run = list(cores_list)
        if not compile_only and not any(k >= 2 for k in cores_to_run):
            failures.append(
                f"pair is marked parallel ({pair.mode_source}) but --cores={','.join(str(c) for c in cores_list)} has no k >= 2 to verify parallelism"
            )

    ratios: Dict[int, Optional[float]] = {k: None for k in cores_list}
    ratios_min: Dict[int, Optional[float]] = {k: None for k in cores_list}
    speedups_vs_c: Dict[int, Optional[float]] = {k: None for k in cores_list}

    effective_compile_timeout = resolve_compile_timeout(timeout, compile_timeout)
    if not pair.conf_errors:
        c_ok, c_comp_ms, c_uses_omp, c_err = compile_c_reference(
            cc_bin, pair, c_bin, timeout=effective_compile_timeout
        )
        if not c_ok:
            failures.append(c_err)

        z_ok, z_comp_ms, z_err = toolchain.compile_zed(pair, z_obj, z_bin)
        if not z_ok:
            failures.append(z_err)
    else:
        c_ok = False
        z_ok = False
        c_comp_ms = None
        z_comp_ms = None
        c_uses_omp = detect_openmp(pair.c_src)

    if compile_only:
        for artifact in (c_bin, z_obj, z_bin):
            if artifact.exists():
                try:
                    artifact.unlink()
                except OSError:
                    pass
        return BenchmarkResult(
            name=pair.name,
            c_src=str(pair.c_src),
            zed_src=str(pair.zed_src),
            status="PASS" if not failures else "FAIL",
            bit_identical=False,
            failure_reasons=failures,
            slow_reasons=[],
            c_compile_ms=round(c_comp_ms, 2) if c_comp_ms is not None else None,
            zed_compile_ms=round(z_comp_ms, 2) if z_comp_ms is not None else None,
            c_uses_omp=c_uses_omp,
            c_static_parallel=c_static_parallel,
            zed_static_parallel=zed_static_parallel,
            runtime_mode=toolchain.runtime_mode,
            declared_mode=effective_mode,
            mode_source=effective_mode_source,
            cores_executed=[],
            c_is_parallel=False,
            zed_is_parallel=False,
            truly_parallel=False,
            parallel_classification="compile-only",
            max_ratio_limit=effective_max_ratio,
            exit_code_only=pair.exit_code_only,
            c_runs={},
            zed_runs={},
            ratios=ratios,
            ratios_min=ratios_min,
            speedups_vs_c=speedups_vs_c,
        )

    if c_ok and z_ok and not pair.conf_errors:
        for k in cores_to_run:
            slot_cpu_offset = worker_slot * k if worker_slot > 0 else 0
            c_m = run_binary_for_cores(
                c_bin,
                pair.run_args,
                k,
                runs,
                taskset_bin,
                avail_cpus,
                timeout,
                is_zed=False,
                exit_code_only=pair.exit_code_only,
                clean_timing=False,
                cpu_offset=slot_cpu_offset,
            )
            z_m = run_binary_for_cores(
                z_bin,
                pair.run_args,
                k,
                runs,
                taskset_bin,
                avail_cpus,
                timeout,
                is_zed=True,
                exit_code_only=pair.exit_code_only,
                clean_timing=clean_timing,
                cpu_offset=slot_cpu_offset,
            )
            c_runs[k] = c_m
            zed_runs[k] = z_m

            if c_m.error:
                failures.append(f"C@{k}c {c_m.error}")
            if z_m.error:
                failures.append(f"Zed@{k}c {z_m.error}")

            if c_m.median_ms is not None and z_m.median_ms is not None and c_m.median_ms > 0:
                ratios[k] = round(z_m.median_ms / c_m.median_ms, 3)
            if c_m.median_ms is not None and z_m.median_ms is not None and z_m.median_ms > 0:
                speedups_vs_c[k] = round(c_m.median_ms / z_m.median_ms, 3)
            if c_m.min_ms is not None and z_m.min_ms is not None and c_m.min_ms > 0:
                ratios_min[k] = round(z_m.min_ms / c_m.min_ms, 3)

            if c_m.sha256 is not None and z_m.sha256 is not None and c_m.sha256 != z_m.sha256:
                failures.append(
                    f"output mismatch at {k}c: sha256(Zed@{k}c)={z_m.sha256[:16]} != sha256(C@{k}c)={c_m.sha256[:16]}"
                )

            # T265: enforce genuine runtime multi-threading / concurrency for parallel pairs at every k >= 2.
            if effective_mode == "parallel" and k >= 2:
                if not c_m.error and not c_m.observed_parallel:
                    cw = f"{c_m.cpu_wall_ratio:.2f}x" if c_m.cpu_wall_ratio is not None else "n/a"
                    failures.append(
                        f"C@{k}c ran single-threaded under parallel verification "
                        f"(Threads={c_m.max_threads}, concurrency={c_m.max_concurrency}, user/wall={cw})"
                    )
                if not z_m.error and not z_m.observed_parallel:
                    zw = f"{z_m.cpu_wall_ratio:.2f}x" if z_m.cpu_wall_ratio is not None else "n/a"
                    failures.append(
                        f"Zed@{k}c ran single-threaded under parallel verification "
                        f"(Threads={z_m.max_threads}, concurrency={z_m.max_concurrency}, user/wall={zw})"
                    )

        # Multicore determinism check across all executed core counts for Zed and C
        zed_digests = [(k, zed_runs[k].sha256) for k in cores_to_run if k in zed_runs and zed_runs[k].sha256 is not None]
        if len(zed_digests) > 1:
            ref_k, ref_d = zed_digests[0]
            for k, d in zed_digests[1:]:
                if d != ref_d:
                    failures.append(
                        f"Zed multicore nondeterminism: sha256(Zed@{ref_k}c)={ref_d[:16]} != sha256(Zed@{k}c)={d[:16]}"
                    )

        c_digests = [(k, c_runs[k].sha256) for k in cores_to_run if k in c_runs and c_runs[k].sha256 is not None]
        if len(c_digests) > 1:
            ref_k, ref_d = c_digests[0]
            for k, d in c_digests[1:]:
                if d != ref_d:
                    failures.append(
                        f"C multicore nondeterminism: sha256(C@{ref_k}c)={ref_d[:16]} != sha256(C@{k}c)={d[:16]}"
                    )

        # T266: check runtime ratio limit across all executed core counts.
        for k in cores_to_run:
            r_med = ratios.get(k)
            if r_med is not None and r_med > effective_max_ratio:
                cm = c_runs[k]
                zm = zed_runs[k]
                slow_reasons.append(
                    f"Zed@{k}c ratio {r_med:.2f}x exceeds limit {effective_max_ratio:.2f}x "
                    f"(Zed med={zm.median_ms:.2f}ms/min={zm.min_ms:.2f}ms vs "
                    f"C med={cm.median_ms:.2f}ms/min={cm.min_ms:.2f}ms)"
                )

    multi_cores = [k for k in cores_to_run if k >= 2]
    c_is_parallel = bool(multi_cores) and all(
        k in c_runs and not c_runs[k].error and c_runs[k].observed_parallel for k in multi_cores
    )
    zed_is_parallel = bool(multi_cores) and all(
        k in zed_runs and not zed_runs[k].error and zed_runs[k].observed_parallel for k in multi_cores
    )
    truly_parallel = c_is_parallel and zed_is_parallel

    if effective_mode == "serial":
        if sweep_all_cores and len(cores_to_run) > 1:
            parallel_classification = "parallel-verified" if truly_parallel else "serial-swept"
        else:
            parallel_classification = "serial-1c"
    elif truly_parallel:
        parallel_classification = "parallel-verified"
    elif c_is_parallel and not zed_is_parallel:
        parallel_classification = "c-only-parallel"
    elif zed_is_parallel and not c_is_parallel:
        parallel_classification = "zed-only-parallel"
    else:
        parallel_classification = "single-threaded-fake"

    bit_identical = (
        len(failures) == 0
        and len(c_runs) == len(cores_to_run)
        and len(zed_runs) == len(cores_to_run)
        and all(
            c_runs[k].sha256 is not None and c_runs[k].sha256 == zed_runs[k].sha256
            for k in cores_to_run
        )
        and len({zed_runs[k].sha256 for k in cores_to_run}) == 1
    )

    if failures or not bit_identical:
        status = "FAIL"
    elif slow_reasons:
        status = "SLOW"
    else:
        status = "PASS"

    for artifact in (c_bin, z_obj, z_bin):
        if artifact.exists():
            try:
                artifact.unlink()
            except OSError:
                pass

    return BenchmarkResult(
        name=pair.name,
        c_src=str(pair.c_src),
        zed_src=str(pair.zed_src),
        status=status,
        bit_identical=bit_identical,
        failure_reasons=failures,
        slow_reasons=slow_reasons,
        c_compile_ms=round(c_comp_ms, 2) if c_comp_ms is not None else None,
        zed_compile_ms=round(z_comp_ms, 2) if z_comp_ms is not None else None,
        c_uses_omp=c_uses_omp,
        c_static_parallel=c_static_parallel,
        zed_static_parallel=zed_static_parallel,
        runtime_mode=toolchain.runtime_mode,
        declared_mode=effective_mode,
        mode_source=effective_mode_source,
        cores_executed=cores_to_run,
        c_is_parallel=c_is_parallel,
        zed_is_parallel=zed_is_parallel,
        truly_parallel=truly_parallel,
        parallel_classification=parallel_classification,
        max_ratio_limit=effective_max_ratio,
        exit_code_only=pair.exit_code_only,
        c_runs=c_runs,
        zed_runs=zed_runs,
        ratios=ratios,
        ratios_min=ratios_min,
        speedups_vs_c=speedups_vs_c,
    )


def _geomean(vals: Sequence[float]) -> Optional[float]:
    pos = [v for v in vals if v > 0.0]
    if not pos:
        return None
    return round(math.exp(sum(math.log(v) for v in pos) / len(pos)), 3)


def _fmt_ms_series(runs_map: Dict[int, CoreRunMetrics], cores_list: Sequence[int]) -> str:
    vals = []
    for k in cores_list:
        m = runs_map.get(k)
        vals.append(f"{m.median_ms:.2f}" if (m and m.median_ms is not None) else "-")
    return "/".join(vals)


def _fmt_threads_series(runs_map: Dict[int, CoreRunMetrics], cores_list: Sequence[int]) -> str:
    vals = []
    for k in cores_list:
        m = runs_map.get(k)
        vals.append(str(m.max_concurrency) if m is not None else "-")
    return "/".join(vals)


def _fmt_ratio_series(ratios: Dict[int, Optional[float]], cores_list: Sequence[int]) -> str:
    vals = []
    for k in cores_list:
        r = ratios.get(k)
        vals.append(f"{r:.2f}x" if r is not None else "-")
    return "/".join(vals)


def _effective_report_cores(results: Sequence[BenchmarkResult], cores_list: Sequence[int]) -> List[int]:
    """Use `[1]` when every benchmark executed only on 1 core so reports never fake multicore columns."""
    executed_union: List[int] = []
    for k in cores_list:
        if any(k in r.cores_executed for r in results):
            executed_union.append(k)
    return executed_union if executed_union else list(cores_list)


def format_summary_table(results: Sequence[BenchmarkResult], cores_list: Sequence[int]) -> str:
    if results and all(r.parallel_classification == "compile-only" for r in results):
        headers = ("benchmark", "declared", "omp", "C compile (ms)", "Zed compile (ms)", "status")
        rows: List[Tuple[str, ...]] = [
            (
                r.name,
                f"{r.declared_mode} ({r.mode_source})",
                "yes" if r.c_uses_omp else "no",
                f"{r.c_compile_ms:.1f}" if r.c_compile_ms is not None else "-",
                f"{r.zed_compile_ms:.1f}" if r.zed_compile_ms is not None else "-",
                r.status,
            )
            for r in results
        ]
    else:
        display_cores = _effective_report_cores(results, cores_list)
        cores_hdr = "/".join(f"{k}c" for k in display_cores)
        headers = (
            "benchmark",
            "mode",
            f"C/Zed thr {cores_hdr}",
            f"C {cores_hdr} (ms)",
            f"Zed {cores_hdr} (ms)",
            f"ratio med ({cores_hdr})",
            f"speedup vs C ({cores_hdr})",
            "limit",
            "status",
        )
        rows = []
        for r in results:
            c_thr = _fmt_threads_series(r.c_runs, display_cores)
            z_thr = _fmt_threads_series(r.zed_runs, display_cores)
            rows.append(
                (
                    r.name,
                    r.parallel_classification,
                    f"{c_thr} | {z_thr}",
                    _fmt_ms_series(r.c_runs, display_cores),
                    _fmt_ms_series(r.zed_runs, display_cores),
                    _fmt_ratio_series(r.ratios, display_cores),
                    _fmt_ratio_series(r.speedups_vs_c, display_cores),
                    f"<={r.max_ratio_limit:.2f}x",
                    r.status,
                )
            )

    widths = [len(h) for h in headers]
    for row in rows:
        for i, cell in enumerate(row):
            widths[i] = max(widths[i], len(cell))

    def fmt_row(cols: Sequence[str]) -> str:
        return " | ".join(cols[i].ljust(widths[i]) for i in range(len(cols)))

    lines = [fmt_row(headers), "-+-".join("-" * w for w in widths)]
    for row in rows:
        lines.append(fmt_row(row))
    return "\n".join(lines)


def build_json_payload(
    results: Sequence[BenchmarkResult],
    cores_list: Sequence[int],
    runs: int,
    compiler: Path,
    cc_bin: str,
    runtime_mode: str,
    *,
    max_ratio_default: float = DEFAULT_MAX_RATIO,
    require_multicore: bool = False,
    sweep_all_cores: bool = False,
    compile_only: bool = False,
    clean_timing: bool = False,
) -> Dict[str, Any]:
    passed = sum(1 for r in results if r.status == "PASS")
    slow = sum(1 for r in results if r.status == "SLOW")
    failed = sum(1 for r in results if r.status == "FAIL")
    truly_parallel_count = sum(1 for r in results if r.truly_parallel)
    c_parallel_count = sum(1 for r in results if r.c_is_parallel)
    zed_parallel_count = sum(1 for r in results if r.zed_is_parallel)
    serial_only_count = sum(
        1 for r in results if r.parallel_classification in ("serial-1c", "serial-swept")
    )
    display_cores = _effective_report_cores(results, cores_list)

    items = []
    for r in results:
        c_speedup = None
        z_speedup = None
        c_scaling: Dict[str, Optional[float]] = {}
        z_scaling: Dict[str, Optional[float]] = {}
        if len(r.cores_executed) >= 2:
            k_min, k_max = r.cores_executed[0], r.cores_executed[-1]
            cm1 = r.c_runs.get(k_min)
            cmn = r.c_runs.get(k_max)
            zm1 = r.zed_runs.get(k_min)
            zmn = r.zed_runs.get(k_max)
            if cm1 and cmn and cm1.median_ms and cmn.median_ms and cmn.median_ms > 0:
                c_speedup = round(cm1.median_ms / cmn.median_ms, 3)
            if zm1 and zmn and zm1.median_ms and zmn.median_ms and zmn.median_ms > 0:
                z_speedup = round(zm1.median_ms / zmn.median_ms, 3)
            for k in r.cores_executed:
                cmk = r.c_runs.get(k)
                zmk = r.zed_runs.get(k)
                c_scaling[str(k)] = (
                    round(cm1.median_ms / cmk.median_ms, 3)
                    if (cm1 and cmk and cm1.median_ms and cmk.median_ms and cmk.median_ms > 0)
                    else None
                )
                z_scaling[str(k)] = (
                    round(zm1.median_ms / zmk.median_ms, 3)
                    if (zm1 and zmk and zm1.median_ms and zmk.median_ms and zmk.median_ms > 0)
                    else None
                )

        items.append(
            {
                "benchmark": r.name,
                "status": r.status,
                "bit_identical": r.bit_identical,
                "failure_reasons": r.failure_reasons,
                "slow_reasons": r.slow_reasons,
                "c_src": r.c_src,
                "zed_src": r.zed_src,
                "c_uses_omp": r.c_uses_omp,
                "c_static_parallel": r.c_static_parallel,
                "zed_static_parallel": r.zed_static_parallel,
                "declared_mode": r.declared_mode,
                "mode_source": r.mode_source,
                "cores_executed": r.cores_executed,
                "c_is_parallel": r.c_is_parallel,
                "zed_is_parallel": r.zed_is_parallel,
                "truly_parallel": r.truly_parallel,
                "parallel_classification": r.parallel_classification,
                "max_ratio_limit": r.max_ratio_limit,
                "exit_code_only": r.exit_code_only,
                "c_compile_ms": r.c_compile_ms,
                "zed_compile_ms": r.zed_compile_ms,
                "runtime_mode": r.runtime_mode,
                "zed_strict_rc_enforced": True,
                "clean_timing": clean_timing,
                "c_speedup_max_core": c_speedup,
                "zed_speedup_max_core": z_speedup,
                "c_scaling_vs_base": c_scaling,
                "zed_scaling_vs_base": z_scaling,
                "c_peak_threads": {str(k): r.c_runs[k].max_threads for k in r.cores_executed if k in r.c_runs},
                "zed_peak_threads": {str(k): r.zed_runs[k].max_threads for k in r.cores_executed if k in r.zed_runs},
                "c_runs": {str(k): dataclasses.asdict(r.c_runs[k]) for k in r.cores_executed if k in r.c_runs},
                "zed_runs": {str(k): dataclasses.asdict(r.zed_runs[k]) for k in r.cores_executed if k in r.zed_runs},
                "ratios_zed_over_c": {str(k): r.ratios.get(k) for k in r.cores_executed},
                "ratios_min_zed_over_c": {str(k): r.ratios_min.get(k) for k in r.cores_executed},
                "speedups_vs_c": {str(k): r.speedups_vs_c.get(k) for k in r.cores_executed},
                "sha256": {
                    "c": {str(k): r.c_runs[k].sha256 for k in r.cores_executed if k in r.c_runs},
                    "zed": {str(k): r.zed_runs[k].sha256 for k in r.cores_executed if k in r.zed_runs},
                },
            }
        )

    geomean_ratios: Dict[str, Optional[float]] = {}
    geomean_speedups: Dict[str, Optional[float]] = {}
    for k in display_cores:
        r_vals = [r.ratios[k] for r in results if k in r.ratios and r.ratios[k] is not None]
        s_vals = [r.speedups_vs_c[k] for r in results if k in r.speedups_vs_c and r.speedups_vs_c[k] is not None]
        geomean_ratios[str(k)] = _geomean(r_vals)
        geomean_speedups[str(k)] = _geomean(s_vals)

    return {
        "schema_version": 2,
        "compiler": str(compiler),
        "cc": cc_bin,
        "runtime_mode": runtime_mode,
        "zed_strict_rc_enforced": True,
        "clean_timing": clean_timing,
        "compile_only": compile_only,
        "sweep_all_cores": sweep_all_cores,
        "cores_requested": list(cores_list),
        "cores": display_cores if not compile_only else [],
        "runs_per_core": runs,
        "max_ratio_default": max_ratio_default,
        "require_multicore": require_multicore,
        "host_cpus": len(get_available_cpus()),
        "total": len(results),
        "passed": passed,
        "slow": slow,
        "failed": failed,
        "truly_parallel": truly_parallel_count,
        "c_parallel": c_parallel_count,
        "zed_parallel": zed_parallel_count,
        "serial_only": serial_only_count,
        "geomean_ratio_zed_over_c": geomean_ratios,
        "geomean_speedup_vs_c": geomean_speedups,
        "benchmarks": items,
    }


def format_markdown_report(
    results: Sequence[BenchmarkResult],
    cores_list: Sequence[int],
    runs: int,
    compiler: Path,
    cc_bin: str,
    runtime_mode: str,
    *,
    max_ratio_default: float = DEFAULT_MAX_RATIO,
    require_multicore: bool = False,
    sweep_all_cores: bool = False,
    compile_only: bool = False,
    clean_timing: bool = False,
) -> str:
    passed = sum(1 for r in results if r.status == "PASS")
    slow = sum(1 for r in results if r.status == "SLOW")
    failed = sum(1 for r in results if r.status == "FAIL")
    truly_parallel_count = sum(1 for r in results if r.truly_parallel)
    serial_only_count = sum(
        1 for r in results if r.parallel_classification in ("serial-1c", "serial-swept")
    )
    display_cores = _effective_report_cores(results, cores_list)
    cores_hdr = "/".join(f"{k}c" for k in display_cores)

    if compile_only:
        title = f"# Pre-v0.9.1 C vs Zed Compile-Only Verification Report ({passed}/{len(results)} PASS)"
    elif truly_parallel_count == 0 and serial_only_count == len(results) and not sweep_all_cores:
        title = "# Pre-v0.9.1 C vs Zed Single-Core (1c) Runtime & Bit-Identical Parity Report (0 Truly Parallel Pairs)"
    elif truly_parallel_count == 0 and serial_only_count == len(results) and sweep_all_cores:
        title = (
            f"# Pre-v0.9.1 C vs Zed All-Core ({cores_hdr}) Determinism & Parity Sweep "
            f"(0/{len(results)} Truly Parallel, {serial_only_count}/{len(results)} Serial Swept)"
        )
    elif truly_parallel_count == 0:
        title = f"# Pre-v0.9.1 C vs Zed Multicore Verification Report (0/{len(results)} Truly Parallel — FAILED)"
    elif truly_parallel_count < len(results):
        title = (
            f"# Pre-v0.9.1 C vs Zed Runtime & Bit-Identical Parity Report "
            f"({truly_parallel_count}/{len(results)} Truly Parallel, {serial_only_count}/{len(results)} Serial 1c)"
        )
    else:
        title = (
            f"# Pre-v0.9.1 C vs Zed Multicore ({cores_hdr}) Runtime & Bit-Identical Parity Report "
            f"({truly_parallel_count}/{len(results)} Truly Parallel)"
        )

    strict_note = (
        "`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` strict audit pass + clean timed runs"
        if clean_timing
        else "`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` enforced"
    )
    lines = [
        title,
        "",
        f"- **Compiler:** `{compiler}`",
        f"- **C Reference Compiler:** `{cc_bin} -O3 -ffp-contract=off -pthread`",
        f"- **Runtime Mode:** `{runtime_mode}` ({strict_note})",
        f"- **Requested Cores:** `{','.join(str(k) for k in cores_list)}` | **Executed Cores:** `{','.join(str(k) for k in display_cores) if not compile_only else 'none (compile-only)'}` ({runs} runs/core, median ms)",
        f"- **Ratio Limit:** default `<={max_ratio_default:.2f}x` (per-benchmark `.conf` `MAX_RATIO` overrides) | `--require-multicore={require_multicore}`",
        f"- **Truly Parallel Pairs:** **{truly_parallel_count}/{len(results)}** (serial only: `{serial_only_count}/{len(results)}`)",
        f"- **Summary:** **{passed}/{len(results)} PASS**, `{slow}` SLOW, `{failed}` FAIL",
        "",
    ]
    if compile_only:
        lines.extend(
            [
                "| Benchmark | Declared Mode | OpenMP | C Compile (ms) | Zed Compile (ms) | Status |",
                "|---|---|:---:|---:|---:|:---:|",
            ]
        )
        for r in results:
            cm = f"{r.c_compile_ms:.1f}" if r.c_compile_ms is not None else "-"
            zm = f"{r.zed_compile_ms:.1f}" if r.zed_compile_ms is not None else "-"
            lines.append(
                f"| `{r.name}` | `{r.declared_mode}` (`{r.mode_source}`) | "
                f"{'yes' if r.c_uses_omp else 'no'} | {cm} | {zm} | **{r.status}** |"
            )
    else:
        lines.extend(
            [
                f"| Benchmark | Parallelism | C/Zed Threads ({cores_hdr}) | C {cores_hdr} (ms) | Zed {cores_hdr} (ms) | Ratio Med ({cores_hdr}) | Speedup vs C ({cores_hdr}) | Ratio Min ({cores_hdr}) | Limit | Status | SHA-256 Digest |",
                "|---|---|---|---:|---:|---:|---:|---:|---:|:---:|---|",
            ]
        )
        for r in results:
            first_k = r.cores_executed[0] if r.cores_executed else display_cores[0]
            z_sha = r.zed_runs[first_k].sha256 if first_k in r.zed_runs and r.zed_runs[first_k].sha256 else "-"
            c_sha = r.c_runs[first_k].sha256 if first_k in r.c_runs and r.c_runs[first_k].sha256 else "-"
            if r.bit_identical and z_sha != "-":
                sha_cell = f"`{z_sha}`"
            elif z_sha != "-" or c_sha != "-":
                sha_cell = f"C:`{c_sha[:16]}` Zed:`{z_sha[:16]}`"
            else:
                sha_cell = "-"
            c_thr = _fmt_threads_series(r.c_runs, display_cores)
            z_thr = _fmt_threads_series(r.zed_runs, display_cores)
            lines.append(
                f"| `{r.name}` | `{r.parallel_classification}` | `{c_thr}` / `{z_thr}` | "
                f"{_fmt_ms_series(r.c_runs, display_cores)} | "
                f"{_fmt_ms_series(r.zed_runs, display_cores)} | "
                f"{_fmt_ratio_series(r.ratios, display_cores)} | "
                f"{_fmt_ratio_series(r.speedups_vs_c, display_cores)} | "
                f"{_fmt_ratio_series(r.ratios_min, display_cores)} | "
                f"<={r.max_ratio_limit:.2f}x | **{r.status}** | {sha_cell} |"
            )

    slow_results = [r for r in results if r.status == "SLOW"]
    if slow_results:
        lines.extend(["", "## Slow (Ratio Limit Exceeded)", ""])
        for r in slow_results:
            lines.append(f"- `{r.name}`: {'; '.join(r.slow_reasons)}")

    failed_results = [r for r in results if r.status == "FAIL"]
    if failed_results:
        lines.extend(["", "## Failures", ""])
        for r in failed_results:
            lines.append(f"- `{r.name}`: {'; '.join(r.failure_reasons)}")

    lines.append("")
    return "\n".join(lines)


def _prepare_shared_rt_shim(
    compiler_path: Path,
    cc_bin: str,
    repo_root: Path,
    work_dir: Path,
    zero_c_shim: bool,
    rt_archive: Optional[Path],
    start_obj: Optional[Path],
    ld_bin: Optional[str],
    rt_shim: Optional[Path],
    legacy_c_shim: bool,
    timeout: float,
) -> Tuple[Optional[Path], Optional[Path], Optional[Path]]:
    """Prepare shared runtime artifacts once for multi-case self-tests."""
    tc = ZedToolchain(
        compiler=compiler_path,
        cc_bin=cc_bin,
        repo_root=repo_root,
        work_dir=work_dir,
        zero_c_shim=zero_c_shim,
        rt_archive=rt_archive,
        start_obj=start_obj,
        ld_bin=ld_bin,
        rt_shim=rt_shim,
        legacy_c_shim=legacy_c_shim,
        timeout=resolve_compile_timeout(timeout),
    )
    tc.prepare()
    return tc.rt_shim_obj, tc.rt_archive_path, tc.start_obj_path


def run_self_test(
    compiler_path: Path,
    cc_bin: str,
    runs: int = 2,
    timeout: float = 120.0,
    zero_c_shim: bool = False,
    rt_archive: Optional[Path] = None,
    start_obj: Optional[Path] = None,
    ld_bin: Optional[str] = None,
    rt_shim: Optional[Path] = None,
    legacy_c_shim: bool = False,
) -> int:
    """Built-in end-to-end self-test verifying real multicore positive & all negative controls."""
    repo_root = default_repo_root()
    checks: List[Tuple[str, bool, str]] = []

    with tempfile.TemporaryDirectory(prefix="zed_v091_selftest_") as tmp_str:
        root = Path(tmp_str)
        shared_dir = root / "_shared_rt"
        shared_dir.mkdir()
        try:
            shared_rt_o, resolved_arc, resolved_start = _prepare_shared_rt_shim(
                compiler_path,
                cc_bin,
                repo_root,
                shared_dir,
                zero_c_shim,
                rt_archive,
                start_obj,
                ld_bin,
                rt_shim,
                legacy_c_shim,
                timeout,
            )
        except RuntimeError as exc:
            print(f"SELF-TEST FAIL (toolchain prepare): {exc}", file=sys.stderr)
            return 1

        common_flags = ["--compiler", str(compiler_path), "--cc", cc_bin, "--timeout", str(timeout)]
        if zero_c_shim:
            common_flags.append("--zero-c-shim")
        if legacy_c_shim:
            common_flags.append("--legacy-c-shim")
        if resolved_arc is not None:
            common_flags.extend(["--rt-archive", str(resolved_arc)])
        if resolved_start is not None:
            common_flags.extend(["--start-obj", str(resolved_start)])
        if ld_bin is not None:
            common_flags.extend(["--ld", ld_bin])
        if shared_rt_o is not None and not zero_c_shim and resolved_arc is None:
            common_flags.extend(["--rt-shim", str(shared_rt_o)])

        # 1. Positive control: real multi-threaded C (-pthread) vs real multi-threaded Zed across 1,2,4,8 cores.
        pos_dir = root / "pos_parallel"
        (pos_dir / "par_lcg").mkdir(parents=True)
        (pos_dir / "par_lcg" / "par_lcg.c").write_text(SELF_TEST_PARALLEL_C, encoding="utf-8")
        (pos_dir / "par_lcg" / "par_lcg.zed").write_text(SELF_TEST_PARALLEL_ZED, encoding="utf-8")
        (pos_dir / "par_lcg" / "par_lcg.conf").write_text("MODE=parallel\nMAX_RATIO=5.0\n", encoding="utf-8")
        pos_json = root / "pos.json"
        rc = main(
            [
                *common_flags,
                "--bench-dir",
                str(pos_dir),
                "--cores",
                "1,2,4,8",
                "--runs",
                str(max(1, runs)),
                "--require-multicore",
                "--json-out",
                str(pos_json),
            ]
        )
        pos_ok = False
        pos_detail = f"rc={rc}"
        if pos_json.is_file():
            data = json.loads(pos_json.read_text(encoding="utf-8"))
            b = data["benchmarks"][0]
            pos_ok = (
                rc == 0
                and b["status"] == "PASS"
                and b["bit_identical"]
                and b["truly_parallel"]
                and b["c_is_parallel"]
                and b["zed_is_parallel"]
                and data["truly_parallel"] == 1
                and all(b["c_runs"][str(k)]["max_threads"] >= 2 for k in (2, 4, 8))
                and all(b["zed_runs"][str(k)]["max_threads"] >= 2 for k in (2, 4, 8))
                and b["c_runs"]["1"]["max_threads"] == 1
                and b["zed_runs"]["1"]["max_threads"] == 1
                and len(set(b["sha256"]["zed"].values())) == 1
                and b["sha256"]["c"] == b["sha256"]["zed"]
            )
            pos_detail = (
                f"rc={rc} status={b['status']} parallel={b['truly_parallel']} "
                f"c_thr={b['c_peak_threads']} zed_thr={b['zed_peak_threads']} ratios={b['ratios_zed_over_c']}"
            )
        checks.append(("positive_real_multicore_1_2_4_8c", pos_ok, pos_detail))

        # 2. Negative control (a): 1-byte output mismatch FAILS.
        neg_a_dir = root / "neg_mismatch"
        (neg_a_dir / "m1b").mkdir(parents=True)
        (neg_a_dir / "m1b" / "m1b.c").write_text(
            '#include <stdio.h>\nint main(void){ puts("HASH=0x12345678"); return 0; }\n',
            encoding="utf-8",
        )
        (neg_a_dir / "m1b" / "m1b.zed").write_text(
            'main(m: MainArgs) -> int { m.stdout <- "HASH=0x12345679\\n"; 0 }\n',
            encoding="utf-8",
        )
        neg_a_json = root / "neg_a.json"
        rc_a = main(
            [*common_flags, "--bench-dir", str(neg_a_dir), "--cores", "1", "--runs", "1", "--json-out", str(neg_a_json)]
        )
        da = json.loads(neg_a_json.read_text(encoding="utf-8")) if neg_a_json.is_file() else {}
        ok_a = (
            rc_a != 0
            and da.get("failed") == 1
            and any("output mismatch" in r for r in da.get("benchmarks", [{}])[0].get("failure_reasons", []))
        )
        checks.append(("negative_1byte_mismatch", ok_a, f"rc={rc_a}"))

        # 3. Negative control (b): empty stdout FAILS.
        neg_b_dir = root / "neg_empty"
        (neg_b_dir / "empty_out").mkdir(parents=True)
        (neg_b_dir / "empty_out" / "empty_out.c").write_text("int main(void){ return 0; }\n", encoding="utf-8")
        (neg_b_dir / "empty_out" / "empty_out.zed").write_text("main(m: MainArgs) -> int { 0 }\n", encoding="utf-8")
        neg_b_json = root / "neg_b.json"
        rc_b = main(
            [*common_flags, "--bench-dir", str(neg_b_dir), "--cores", "1", "--runs", "1", "--json-out", str(neg_b_json)]
        )
        db = json.loads(neg_b_json.read_text(encoding="utf-8")) if neg_b_json.is_file() else {}
        ok_b = (
            rc_b != 0
            and db.get("failed") == 1
            and any("empty stdout" in r for r in db.get("benchmarks", [{}])[0].get("failure_reasons", []))
        )
        checks.append(("negative_empty_stdout", ok_b, f"rc={rc_b}"))

        # 4. Negative control (c): non-zero exit FAILS.
        neg_c_dir = root / "neg_rc"
        (neg_c_dir / "bad_exit").mkdir(parents=True)
        (neg_c_dir / "bad_exit" / "bad_exit.c").write_text(
            '#include <stdio.h>\nint main(void){ puts("OK"); return 0; }\n',
            encoding="utf-8",
        )
        (neg_c_dir / "bad_exit" / "bad_exit.zed").write_text(
            'main(m: MainArgs) -> int { m.stdout <- "OK\\n"; 7 }\n',
            encoding="utf-8",
        )
        neg_c_json = root / "neg_c.json"
        rc_c = main(
            [*common_flags, "--bench-dir", str(neg_c_dir), "--cores", "1", "--runs", "1", "--json-out", str(neg_c_json)]
        )
        dc = json.loads(neg_c_json.read_text(encoding="utf-8")) if neg_c_json.is_file() else {}
        ok_c = (
            rc_c != 0
            and dc.get("failed") == 1
            and any("exited with rc=7" in r for r in dc.get("benchmarks", [{}])[0].get("failure_reasons", []))
        )
        checks.append(("negative_nonzero_exit", ok_c, f"rc={rc_c}"))

        # 5. Negative control (d): single-threaded fake under --require-multicore FAILS.
        neg_d_dir = root / "neg_fake_mt"
        (neg_d_dir / "fake_mt").mkdir(parents=True)
        (neg_d_dir / "fake_mt" / "fake_mt.c").write_text(
            '#include <stdio.h>\nint main(void){ long long s=0; for(int i=1;i<=10000;i++) s+=i; printf("S=%lld\\n",s); return 0; }\n',
            encoding="utf-8",
        )
        (neg_d_dir / "fake_mt" / "fake_mt.zed").write_text(
            'main(m: MainArgs) -> int { st = loop i { initial .s = 0; while i <= 10000; s\' = s + i; }; m.stdout <- "S=${st.s}\\n"; 0 }\n',
            encoding="utf-8",
        )
        neg_d_json = root / "neg_d.json"
        rc_d = main(
            [
                *common_flags,
                "--bench-dir",
                str(neg_d_dir),
                "--cores",
                "1,2,4,8",
                "--runs",
                "1",
                "--require-multicore",
                "--json-out",
                str(neg_d_json),
            ]
        )
        dd = json.loads(neg_d_json.read_text(encoding="utf-8")) if neg_d_json.is_file() else {}
        ok_d = (
            rc_d != 0
            and dd.get("failed") == 1
            and dd.get("truly_parallel") == 0
            and any("single-threaded" in r for r in dd.get("benchmarks", [{}])[0].get("failure_reasons", []))
        )
        checks.append(("negative_single_threaded_fake_require_multicore", ok_d, f"rc={rc_d}"))

        # 6. Negative control (e): slow Zed exceeds MAX_RATIO -> SLOW + non-zero exit (T266).
        neg_e_dir = root / "neg_slow"
        (neg_e_dir / "slow_zed").mkdir(parents=True)
        (neg_e_dir / "slow_zed" / "slow_zed.c").write_text(
            '#include <stdio.h>\nint main(void){ puts("VAL=42"); return 0; }\n',
            encoding="utf-8",
        )
        (neg_e_dir / "slow_zed" / "slow_zed.zed").write_text(
            """main(m: MainArgs) -> int {
    st = loop i {
        initial .x = 17;
        while i < 8000000;
        x' = (x * 1103515245 + 12345) mod 2147483647;
    };
    ans = if st.x >= 0 { 42 } else { 42 };
    m.stdout <- "VAL=${ans}\\n";
    0
}
""",
            encoding="utf-8",
        )
        (neg_e_dir / "slow_zed" / "slow_zed.conf").write_text("MODE=serial\nMAX_RATIO=2.0\n", encoding="utf-8")
        neg_e_json = root / "neg_e.json"
        rc_e = main(
            [*common_flags, "--bench-dir", str(neg_e_dir), "--cores", "1", "--runs", "1", "--json-out", str(neg_e_json)]
        )
        de = json.loads(neg_e_json.read_text(encoding="utf-8")) if neg_e_json.is_file() else {}
        ok_e = (
            rc_e != 0
            and de.get("slow") == 1
            and de.get("failed") == 0
            and de.get("benchmarks", [{}])[0].get("status") == "SLOW"
        )
        checks.append(("negative_slow_ratio_limit", ok_e, f"rc={rc_e} status={de.get('benchmarks', [{}])[0].get('status')}"))

    print("\n=== SELF-TEST SUMMARY ===")
    all_ok = True
    for name, ok, detail in checks:
        tag = "PASS" if ok else "FAIL"
        print(f"  [{tag}] {name}: {detail}")
        if not ok:
            all_ok = False
    passed_n = sum(1 for _, ok, _ in checks if ok)
    print(f"SELF-TEST RESULT: {passed_n}/{len(checks)} PASS")
    return 0 if all_ok else 1


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Pre-v0.9.1 C vs Zed Bit-Identical & True 1/2/4/8-Core Runtime Parity Harness"
    )
    parser.add_argument(
        "--compiler",
        default=resolve_default_compiler(),
        help="Path to Zed compiler (default: zedc on PATH or /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--cores",
        default="1,2,4,8",
        help="Comma-separated core counts to test for parallel benchmarks (default: 1,2,4,8)",
    )
    parser.add_argument(
        "--runs",
        type=int,
        default=3,
        help="Number of timed runs per core count for median/min calculation (default: 3)",
    )
    parser.add_argument(
        "--max-ratio",
        type=float,
        default=DEFAULT_MAX_RATIO,
        help=f"Default maximum allowed Zed/C median runtime ratio before SLOW status (default: {DEFAULT_MAX_RATIO})",
    )
    parser.add_argument(
        "--require-multicore",
        action="store_true",
        help="Require EVERY benchmark pair to execute across all --cores and prove genuine runtime multi-threading (Threads>1 or user>wall) on both C and Zed",
    )
    parser.add_argument(
        "--sweep-all-cores",
        action="store_true",
        help="Execute ALL benchmarks (including serial pairs) across all --cores to verify bit-identical cross-core determinism and zero leaks while still reporting parallelism honestly",
    )
    parser.add_argument(
        "--list",
        action="store_true",
        help="List all discovered C-vs-Zed benchmark pairs and classification without compiling or executing",
    )
    parser.add_argument(
        "--compile-only",
        action="store_true",
        help="Compile all discovered C and Zed benchmarks without running them (fast dry-run compile check)",
    )
    parser.add_argument(
        "--clean-timing",
        action="store_true",
        help="Run a mandatory ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 strict audit pass per core count before measuring wall-clock runs with ZED_RT_STRICT=0 (zero-leak check stays ON)",
    )
    parser.add_argument(
        "--scale",
        choices=("1x", "8x", "smoke", "bench"),
        default="1x",
        help="Benchmark input scale selector for .conf (SCALE_1X/SCALE_8X) and manifest.json (smoke_n/bench_n) (default: 1x)",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=1,
        help="Parallel worker count for compilation/evaluation (default: 1 for interference-free timing; use >1 for fast --compile-only)",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in end-to-end self-test (real multi-threaded positive control + all negative controls)",
    )
    parser.add_argument(
        "--filter",
        dest="filter_regex",
        default=None,
        help="Regex filter matched against benchmark name or file stem",
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=None,
        help="Maximum number of benchmarks to execute after filtering",
    )
    parser.add_argument(
        "--bench-dir",
        default=None,
        help="Primary benchmarks directory (default: <repo>/benchmarks)",
    )
    parser.add_argument(
        "--extra-bench-dir",
        action="append",
        default=[],
        help="Additional benchmark root directory to scan (repeatable)",
    )
    parser.add_argument(
        "--zero-c-shim",
        action="store_true",
        help="Link Zed benchmarks strictly against pure-Zed libzed_rt_pure.a + zed_start.o (auto-stages via stage-pure-rt if not pre-staged; fails closed without C shims)",
    )
    parser.add_argument(
        "--legacy-c-shim",
        action="store_true",
        help="Explicitly opt in to legacy rt_shim.c linking while present on disk (conflicts with --zero-c-shim)",
    )
    parser.add_argument(
        "--rt-archive",
        "--pure-rt-archive",
        dest="rt_archive",
        default=None,
        help="Explicit path to pure-Zed runtime archive (libzed_rt_pure.a)",
    )
    parser.add_argument(
        "--start-obj",
        "--pure-start-obj",
        dest="start_obj",
        default=None,
        help="Explicit path to pure-Zed CRT-free startup object (zed_start.o)",
    )
    parser.add_argument(
        "--ld",
        default=None,
        help="Pure static ELF linker for --zero-c-shim static binaries (default: ZED_LD, ld.lld, or ld)",
    )
    parser.add_argument(
        "--rt-shim",
        default=None,
        help="Explicit path to legacy rt_shim.o or rt_shim.c",
    )
    parser.add_argument(
        "--cc",
        default="cc",
        help="C compiler executable (default: cc)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=120.0,
        help="Per-binary execution timeout in seconds (default: 120)",
    )
    parser.add_argument(
        "--compile-timeout",
        type=float,
        default=None,
        help="Per-compilation timeout in seconds for rt_shim/C/Zed emit-obj (default: max(--timeout, 120))",
    )
    parser.add_argument(
        "--json-out",
        default=None,
        help="Write full JSON parity & timing report to this path",
    )
    parser.add_argument(
        "--md-out",
        default=None,
        help="Write full Markdown parity & timing report to this path",
    )
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)

    if args.runs < 1:
        print("error: --runs must be >= 1", file=sys.stderr)
        return 2
    if args.jobs < 1:
        print("error: --jobs must be >= 1", file=sys.stderr)
        return 2
    if args.limit is not None and args.limit < 1:
        print("error: --limit must be >= 1", file=sys.stderr)
        return 2
    if args.max_ratio <= 0.0:
        print("error: --max-ratio must be > 0", file=sys.stderr)
        return 2
    if args.timeout <= 0.0:
        print("error: --timeout must be > 0", file=sys.stderr)
        return 2
    if args.compile_timeout is not None and args.compile_timeout <= 0.0:
        print("error: --compile-timeout must be > 0", file=sys.stderr)
        return 2
    if args.zero_c_shim and args.legacy_c_shim:
        print("error: conflicting flags --zero-c-shim and --legacy-c-shim", file=sys.stderr)
        return 2
    if args.zero_c_shim and args.rt_shim is not None:
        print("error: conflicting flags --zero-c-shim and --rt-shim", file=sys.stderr)
        return 2
    if args.legacy_c_shim and (args.rt_archive is not None or args.start_obj is not None):
        print("error: conflicting flags --legacy-c-shim and --rt-archive/--start-obj", file=sys.stderr)
        return 2

    effective_compile_timeout = resolve_compile_timeout(args.timeout, args.compile_timeout)
    compiler_path = Path(args.compiler)

    if args.self_test:
        return run_self_test(
            compiler_path=compiler_path,
            cc_bin=args.cc,
            runs=args.runs,
            timeout=args.timeout,
            zero_c_shim=args.zero_c_shim,
            rt_archive=Path(args.rt_archive) if args.rt_archive else None,
            start_obj=Path(args.start_obj) if args.start_obj else None,
            ld_bin=args.ld,
            rt_shim=Path(args.rt_shim) if args.rt_shim else None,
            legacy_c_shim=args.legacy_c_shim,
        )

    try:
        cores_list = parse_cores(args.cores)
    except ValueError as exc:
        print(f"error: invalid --cores: {exc}", file=sys.stderr)
        return 2

    if args.require_multicore and not any(k >= 2 for k in cores_list):
        print(
            f"error: --require-multicore requires at least one core count >= 2 in --cores (got {args.cores})",
            file=sys.stderr,
        )
        return 2

    repo_root = default_repo_root()
    primary_bench_dir = Path(args.bench_dir) if args.bench_dir else (repo_root / "benchmarks")
    search_roots = [primary_bench_dir] + [Path(d) for d in args.extra_bench_dir]

    try:
        pairs = discover_benchmarks(
            search_roots,
            name_filter=args.filter_regex,
            limit=args.limit,
            scale=args.scale,
        )
    except re.error as exc:
        print(f"error: invalid --filter regex: {exc}", file=sys.stderr)
        return 2

    if not pairs:
        print(
            f"error: fail-closed: discovered 0 C-vs-Zed benchmark pairs under {[str(p) for p in search_roots]}",
            file=sys.stderr,
        )
        return 1

    if args.list:
        par_n = sum(1 for p in pairs if p.declared_mode == "parallel")
        ser_n = len(pairs) - par_n
        err_n = sum(1 for p in pairs if p.conf_errors)
        omp_n = sum(1 for p in pairs if detect_openmp(p.c_src))
        list_items = []
        for p in pairs:
            uses_omp = detect_openmp(p.c_src)
            args_s = " ".join(p.run_args) if p.run_args else "-"
            err_s = f" CONF_ERR={'; '.join(p.conf_errors)}" if p.conf_errors else ""
            print(
                f"{p.name}\tmode={p.declared_mode}({p.mode_source})\tomp={int(uses_omp)}\targs={args_s}{err_s}"
            )
            list_items.append(
                {
                    "benchmark": p.name,
                    "declared_mode": p.declared_mode,
                    "mode_source": p.mode_source,
                    "c_uses_omp": uses_omp,
                    "run_args": list(p.run_args),
                    "max_ratio": p.max_ratio,
                    "exit_code_only": p.exit_code_only,
                    "conf_path": str(p.conf_path) if p.conf_path else None,
                    "conf_errors": list(p.conf_errors),
                    "c_src": str(p.c_src),
                    "zed_src": str(p.zed_src),
                }
            )
        print(
            f"DISCOVERED: {len(pairs)} pairs | parallel={par_n} | serial={ser_n} | "
            f"omp={omp_n} | conf_errors={err_n} | scale={args.scale} | roots={[str(r) for r in search_roots]}"
        )
        if args.json_out:
            json_path = Path(args.json_out)
            json_path.parent.mkdir(parents=True, exist_ok=True)
            json_path.write_text(
                json.dumps(
                    {
                        "schema_version": 2,
                        "mode": "list",
                        "scale": args.scale,
                        "roots": [str(r.resolve()) for r in search_roots],
                        "total": len(pairs),
                        "parallel": par_n,
                        "serial": ser_n,
                        "omp": omp_n,
                        "conf_errors": err_n,
                        "benchmarks": list_items,
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
        return 1 if err_n > 0 else 0

    taskset_bin = shutil.which("taskset")
    avail_cpus = get_available_cpus()

    with tempfile.TemporaryDirectory(prefix="zed_v091_multicore_") as tmp_str:
        work_dir = Path(tmp_str)
        toolchain = ZedToolchain(
            compiler=compiler_path,
            cc_bin=args.cc,
            repo_root=repo_root,
            work_dir=work_dir,
            zero_c_shim=args.zero_c_shim,
            rt_archive=Path(args.rt_archive) if args.rt_archive else None,
            start_obj=Path(args.start_obj) if args.start_obj else None,
            ld_bin=args.ld,
            rt_shim=Path(args.rt_shim) if args.rt_shim else None,
            legacy_c_shim=args.legacy_c_shim,
            timeout=effective_compile_timeout,
        )
        try:
            toolchain.prepare()
        except RuntimeError as exc:
            print(f"error: fail-closed: {exc}", file=sys.stderr)
            return 1

        def _eval_idx(item: Tuple[int, BenchmarkPair], worker_slot: int = 0) -> BenchmarkResult:
            idx, pair = item
            return evaluate_benchmark(
                idx=idx,
                pair=pair,
                toolchain=toolchain,
                cc_bin=args.cc,
                cores_list=cores_list,
                runs=args.runs,
                work_dir=work_dir,
                taskset_bin=taskset_bin,
                avail_cpus=avail_cpus,
                timeout=args.timeout,
                compile_timeout=effective_compile_timeout,
                worker_slot=worker_slot,
                max_ratio_default=args.max_ratio,
                require_multicore=args.require_multicore,
                sweep_all_cores=args.sweep_all_cores,
                compile_only=args.compile_only,
                clean_timing=args.clean_timing,
            )

        if args.jobs == 1 or len(pairs) <= 1:
            results = [_eval_idx((idx, pair), worker_slot=0) for idx, pair in enumerate(pairs)]
        else:
            slot_queue: queue.Queue[int] = queue.Queue()
            for slot in range(args.jobs):
                slot_queue.put(slot)

            def _eval_pooled(item: Tuple[int, BenchmarkPair]) -> BenchmarkResult:
                slot = slot_queue.get()
                try:
                    return _eval_idx(item, worker_slot=slot)
                finally:
                    slot_queue.put(slot)

            ordered: List[Optional[BenchmarkResult]] = [None] * len(pairs)
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
                fut_map = {pool.submit(_eval_pooled, (idx, pair)): idx for idx, pair in enumerate(pairs)}
                for fut in concurrent.futures.as_completed(fut_map):
                    ordered[fut_map[fut]] = fut.result()
            results = [r for r in ordered if r is not None]

    passed = [r for r in results if r.status == "PASS"]
    slow = [r for r in results if r.status == "SLOW"]
    failures = [r for r in results if r.status == "FAIL"]
    truly_parallel = sum(1 for r in results if r.truly_parallel)
    c_parallel = sum(1 for r in results if r.c_is_parallel)
    zed_parallel = sum(1 for r in results if r.zed_is_parallel)
    serial_only = sum(1 for r in results if r.parallel_classification in ("serial-1c", "serial-swept"))
    display_cores = _effective_report_cores(results, cores_list)

    if args.compile_only:
        print(f"SCOPE: Compile-only dry-run across {len(results)} pairs (jobs={args.jobs}).")
    elif truly_parallel == 0 and serial_only == len(results) and not args.sweep_all_cores:
        print("SCOPE: Single-core (1c) parity run — 0 truly parallel pairs verified.")
    elif truly_parallel == 0 and serial_only == len(results) and args.sweep_all_cores:
        print(
            f"SCOPE: All-core ({','.join(str(c) for c in display_cores)}) determinism & parity sweep — "
            f"0/{len(results)} truly parallel ({serial_only}/{len(results)} serial-swept)."
        )
    elif truly_parallel == 0:
        print(f"SCOPE: Multicore verification FAILED — 0/{len(results)} truly parallel pairs verified.")
    print(format_summary_table(results, cores_list))
    geo_parts = []
    if not args.compile_only:
        for k in display_cores:
            gm_r = _geomean([r.ratios[k] for r in results if k in r.ratios and r.ratios[k] is not None])
            gm_s = _geomean(
                [r.speedups_vs_c[k] for r in results if k in r.speedups_vs_c and r.speedups_vs_c[k] is not None]
            )
            if gm_r is not None and gm_s is not None:
                geo_parts.append(f"{k}c:ratio={gm_r:.2f}x/spd={gm_s:.2f}x")
    geo_str = f" | geomean({', '.join(geo_parts)})" if geo_parts else ""
    print(
        f"\nSUMMARY: {len(passed)}/{len(results)} PASS, {len(slow)} SLOW, {len(failures)} FAIL | "
        f"truly_parallel={truly_parallel}/{len(results)} "
        f"(c_parallel={c_parallel}/{len(results)}, zed_parallel={zed_parallel}/{len(results)}, "
        f"serial_1c={serial_only}/{len(results)}) | "
        f"max_ratio={args.max_ratio:.2f}x | "
        f"cores_executed={','.join(str(c) for c in display_cores) if not args.compile_only else 'none'} | "
        f"runs={args.runs} | runtime_mode={toolchain.runtime_mode}{geo_str}"
    )
    for r in slow:
        print(f"  SLOW [{r.name}]: {'; '.join(r.slow_reasons)}", file=sys.stderr)
    for r in failures:
        print(f"  FAIL [{r.name}]: {'; '.join(r.failure_reasons)}", file=sys.stderr)

    if args.json_out:
        json_path = Path(args.json_out)
        json_path.parent.mkdir(parents=True, exist_ok=True)
        payload = build_json_payload(
            results,
            cores_list,
            args.runs,
            compiler_path,
            args.cc,
            toolchain.runtime_mode,
            max_ratio_default=args.max_ratio,
            require_multicore=args.require_multicore,
            sweep_all_cores=args.sweep_all_cores,
            compile_only=args.compile_only,
            clean_timing=args.clean_timing,
        )
        json_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    if args.md_out:
        md_path = Path(args.md_out)
        md_path.parent.mkdir(parents=True, exist_ok=True)
        md_text = format_markdown_report(
            results,
            cores_list,
            args.runs,
            compiler_path,
            args.cc,
            toolchain.runtime_mode,
            max_ratio_default=args.max_ratio,
            require_multicore=args.require_multicore,
            sweep_all_cores=args.sweep_all_cores,
            compile_only=args.compile_only,
            clean_timing=args.clean_timing,
        )
        md_path.write_text(md_text, encoding="utf-8")

    if failures or slow:
        return 1
    if not args.compile_only and args.require_multicore and truly_parallel != len(results):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
