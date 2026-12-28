#!/usr/bin/env python3
"""Pre-v0.9.1 Mandatory All-Benchmarks-vs-C (798 + 135 = 933) 1/2/4/8-Core
Bit-Identical & Pure-Zed Runtime Parity Gate Harness (`agy62i`).

Runs EVERY C-vs-Zed benchmark across BOTH:
  1. `zed-impl/benchmarks/` (798 pairs)
  2. `zed-benchmarks/benchmarks/` (135 benchmarks: 134 core + `zedqlite_vs_sqlite`)

Enforces Luke's mandatory fail-closed pre-v0.9.1 release gate invariants:
  - 100% pure-Zed runtime linking via `<zedc> emit-obj` + `ld.lld -static -nostdlib`
    `--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap` against `libzed_rt_pure_full.a` + `z20a_start.o`
    (auto-built via `stage_z20d` when `--rt-archive` is omitted). ZERO C shim, ZERO libc, ZERO `gcc` fallback.
  - Mandatory ELF64 static audit on every linked Zed binary:
    `0 NEEDED`, `0 PT_INTERP`, `0 PT_DYNAMIC`, `0 nm -u`, `_start`/`zed_main`/
    `s1_verify_live_zero`/`g_s1_live_objects`/`__wrap___rt_sys_mmap`/`__wrap___rt_sys_munmap`
    present, `0` forbidden C-shim/libc symbols.
  - C reference compiled with `gcc -O3 -ffp-contract=off -std=c11` (adding `-fopenmp`,
    `-pthread`, `-lsqlite3`, `-lm`, and `.conf` `EXTRA_CFLAGS` as needed).
  - Strictly sequential execution (one benchmark at a time, pinned via `taskset -c` to
    unique physical cores first) across `1, 2, 4, 8` cores with ZERO cross-benchmark CPU noise.
  - Bit-identical SHA-256 verification:
      `sha256(Zed@k) == sha256(C@k)` for every `k in cores`
      AND `sha256(Zed@1) == sha256(Zed@2) == sha256(Zed@4) == sha256(Zed@8)`
      AND `sha256(C@1) == sha256(C@2) == sha256(C@4) == sha256(C@8)`.
  - Strict zero-leak Perceus verification on every Zed run:
    `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (failing closed on `rc=86` leak trap,
    `rc=87` strict runtime violation, or any non-zero exit code).
  - Computes exact median + geometric-mean `Zed/C` runtime ratios at `1, 2, 4, 8` cores
    and emits machine-readable JSON (`--out-json`) and Markdown (`--out-md`) reports.
  - Fails closed (`rc != 0`) if ANY benchmark fails to compile, link, pass ELF audit,
    match C bit-identically, match across `1/2/4/8` cores, or leaks even 1 object.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import datetime
import hashlib
import json
import math
import os
import platform
import re
import shlex
import shutil
import stat
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

DEFAULT_ZED_BENCHMARKS_DIR = Path("/home/luke/Work/zed-benchmarks")
DEFAULT_CORES = "1,2,4,8"
DEFAULT_RUNS = 3
DEFAULT_RUN_TIMEOUT_SECS = 60.0
DEFAULT_COMPILE_TIMEOUT_SECS = 300.0
DEFAULT_ARCHIVE_TIMEOUT_SECS = 240

HELPER_C_NAMES = frozenset(
    {"zed_entry.c", "main_shim.c", "rt_shim.c", "pmu_run.c", "neg_controls.c"}
)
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

# Directories in `zed-benchmarks/benchmarks/` that are non-C-pair harnesses or C++/Rust shootouts.
ZED_BENCHMARKS_EXCLUDED_DIRS = frozenset({"c_parity_dashboard", "physika", "protobuf_3way"})

# Canonical 15 HttpArena workloads and their corresponding Zed entry files.
HTTP_ARENA_WORKLOADS: Tuple[Tuple[str, str], ...] = (
    ("h1_plaintext", "zed/main.zed"),
    ("h1_json", "zed/main.zed"),
    ("h1_pipeline", "zed/main.zed"),
    ("h1_chunked_upload", "zed/main.zed"),
    ("h1_multipart", "zed/main.zed"),
    ("h1_gzip", "zed/main.zed"),
    ("h1_static_etag", "zed/main.zed"),
    ("h1_db_queries", "zed/main.zed"),
    ("h1_db_updates", "zed/main.zed"),
    ("h1_routing", "zed/main.zed"),
    ("h1_headers", "zed/main.zed"),
    ("h2_multiplex", "zed/h2_main.zed"),
    ("h3_quic", "zed/h3_main.zed"),
    ("grpc_h2", "zed/grpc_main.zed"),
    ("ws_room", "zed/ws_main.zed"),
)

# Canonical 5 DSA Shootout workloads: (workload_id, zed_rel, c_args, zed_args).
DSA_SHOOTOUT_WORKLOADS: Tuple[Tuple[str, str, Tuple[str, ...], Tuple[str, ...]], ...] = (
    ("hashmap", "zed/hashmap_flatmap.zed", ("hashmap", "256"), ("--test",)),
    ("dynvec", "zed/dynvec_flatmap.zed", ("dynvec", "256"), ("--test",)),
    ("bimap", "zed/bimap_bidir.zed", ("bimap", "256"), ("--test",)),
    ("mergesort", "zed/mergesort_dijkstra.zed", ("mergesort", "256"), ("mergesort", "256")),
    ("dijkstra", "zed/mergesort_dijkstra.zed", ("dijkstra", "256"), ("dijkstra", "256")),
)

# Canonical smoke arguments for `zed-benchmarks` entries not in `manifest.json`.
ZED_BENCHMARKS_SMOKE_ARGS: Dict[str, Tuple[str, ...]] = {
    "ad_grad_rosenbrock": ("1024",),
    "adt_pattern_match_eval": ("2048",),
    "b_tree_ordered_set": ("4096",),
    "bigint_exact_math": ("500",),
    "bimap_and_queries": ("--test",),
    "bvh_raytrace": ("2048",),
    "closure_hof_pipeline": ("4096",),
    "codec_fused_pipeline": ("--test",),
    "codec_packet_roundtrip": ("2048",),
    "crypto_sha256_blake3": ("65536",),
    "cryptosafe_chacha20": ("20000",),
    "dbsp_reactive_shootout": ("8",),
    "dbsp_reactive_window": ("100000",),
    "event_loop_pipeline": ("8192",),
    "fft_dsp_shootout": ("1024",),
    "fft_radix2": ("4096",),
    "fixed_point_units_physics": ("1024",),
    "float16_quant_gemv": ("1024",),
    "grammar_binary_protocol_codec": ("--test",),
    "graph_and_dp_suite": ("--test",),
    "graph_tarjan_scc": ("2048",),
    "hash_graph_shootout": ("2048",),
    "hashmap_word_counts": ("4096",),
    "hurwitz_quat_rotate": ("20000",),
    "incremental_agg_updates": ("20000",),
    "json_parse_stream": ("4096",),
    "levenshtein_wavefront": ("--test",),
    "linalg_dense_matmul": ("64",),
    "lz4_block_codec": ("8192",),
    "parallel_shortcircuit_predicates": ("--test",),
    "parallel_worksteal_reduce": ("50000",),
    "regex_nfa_dfa": ("4096",),
    "s0_json_router": ("8192",),
    "s0_pe_lut_dispatch": ("100000",),
    "smt_cdcl_sat": ("1024",),
    "sparse_cg_solver": ("32",),
    "subbyte_int_pack": ("8192",),
    "text_rope_utf8_pipeline": ("--test",),
    "tiny_cli_wordcount": ("8192",),
    "tiny_static_hello": (),
    "ump7_codec_pipeline": ("2048",),
    "ump7_json_parse": ("1024",),
    "ump7_map_fusion": ("4096",),
    "ump7_perceus_unique": ("4096",),
    "ump7_sm_product": ("4096",),
    "utf8_word_transform": ("2048",),
    "wavefront_dp_lcs": ("256",),
    "multicore_scaling_16c/mandelbrot_tile": ("256", "256"),
    "multicore_scaling_16c/par_dijkstra": ("--test",),
    "multicore_scaling_16c/par_mapreduce_hash": ("--test",),
    "multicore_scaling_16c/par_mergesort": ("--test",),
    "scaling_1to16/dbsp_inc_join": ("--test",),
    "scaling_1to16/par_fold": ("--test",),
    "scaling_1to16/par_fork": ("--test",),
    "scaling_1to16/sharded_event_loop": ("--test",),
    "scaling_1to16/wavefront_2d": ("256", "256"),
    "codec_grammar_shootout": ("--test",),
    "codec_shootout": ("--test",),
    "crypto_tls_shootout": ("--test",),
    "hurwitz_ad_shootout": ("--test",),
    "json_simd_shootout": ("256", "5"),
    "lz4_zstd_codec_shootout": ("256",),
    "ml_pushdown_shootout": ("--test",),
    "regex_dfa_shootout": ("all", "1", "1"),
    "solver_shootout": ("--test",),
    "zedqlite_vs_sqlite": ("--correctness",),
}

# Custom single-benchmark shootout mappings in `zed-benchmarks/benchmarks/`.
# Maps dirname -> (c_rel_paths, zed_rel_paths, c_extra_flags, needs_libzed, suite_label).
ZED_BENCHMARKS_CUSTOM_SINGLE: Dict[
    str, Tuple[Tuple[str, ...], Tuple[str, ...], Tuple[str, ...], bool, str]
] = {
    "codec_grammar_shootout": (
        ("c/codec_grammar_shootout.c",),
        ("zed/text_codecs.zed", "zed/bin_codecs.zed"),
        (),
        False,
        "zed_benchmarks_core_134",
    ),
    "codec_shootout": (
        ("c/codec_shootout.c",),
        ("zed/main.zed",),
        (),
        False,
        "zed_benchmarks_core_134",
    ),
    "crypto_tls_shootout": (
        ("c/crypto_tls_shootout.c",),
        ("zed/main.zed",),
        (),
        False,
        "zed_benchmarks_core_134",
    ),
    "hurwitz_ad_shootout": (
        ("c/hurwitz_ad_shootout.c",),
        ("zed/main.zed",),
        (),
        False,
        "zed_benchmarks_core_134",
    ),
    "json_simd_shootout": (
        ("c/json_simd.c",),
        ("zed/json_simd.zed",),
        (),
        False,
        "zed_benchmarks_core_134",
    ),
    "lz4_zstd_codec_shootout": (
        ("c/lz4_proto_c11.c",),
        ("zed/lz4_proto_pipeline.zed",),
        (),
        False,
        "zed_benchmarks_core_134",
    ),
    "ml_pushdown_shootout": (
        ("c/ml_pushdown_shootout.c",),
        ("zed/main.zed",),
        (),
        False,
        "zed_benchmarks_core_134",
    ),
    "regex_dfa_shootout": (
        ("c/bench_c11.c",),
        ("zed/bench_zed.zed",),
        (),
        False,
        "zed_benchmarks_core_134",
    ),
    "solver_shootout": (
        ("c/main.c", "c/w1_w2.c", "c/w3_w4.c"),
        ("zed/main.zed",),
        (),
        False,
        "zed_benchmarks_core_134",
    ),
    "zedqlite_vs_sqlite": (
        ("c/main.c",),
        ("zed/main.zed",),
        ("-lsqlite3",),
        True,
        "zed_benchmarks_zedqlite",
    ),
}

COMMENT_STRIP_RE = re.compile(r"//[^\n]*|/\*[\s\S]*?\*/")
OMP_RE = re.compile(r"(?m)^\s*#\s*(?:include\s*<omp\.h>|pragma\s+omp\b)")
PTHREAD_RE = re.compile(r"(?m)(?:^\s*#\s*include\s*<pthread\.h>|\bpthread_create\s*\()")

# Forbidden C-shim / libc symbols in 100% pure-Zed static binaries (aligned with stage_z20d/z20g).
FORBIDDEN_EXACT_SYMS = frozenset(
    {
        "__libc_start_main",
        "__cxa_finalize",
        "__gmon_start__",
        "malloc",
        "calloc",
        "realloc",
        "free",
        "printf",
        "fprintf",
        "snprintf",
        "puts",
        "fopen",
        "fclose",
        "fread",
        "fwrite",
        "pthread_create",
        "pthread_join",
        "dlopen",
        "dlsym",
        "main",
    }
)
FORBIDDEN_SYMBOL_SUBSTRS = (
    "libc",
    "glibc",
    "rt_shim",
    "main_shim",
    "mcp_tty_bridge",
)
PURE_ZED_AUDIT_PREDICATES = frozenset(
    {
        "s1_is_libc_forbidden",
        "is_forbidden_libc_sym",
    }
)


@dataclasses.dataclass(frozen=True)
class BenchmarkSpec:
    """Single C-vs-Zed benchmark specification."""

    bench_id: str
    display_name: str
    repo: str  # "zed_impl" | "zed_benchmarks"
    suite: str  # "zed_impl_798" | "zed_benchmarks_core_134" | "zed_benchmarks_zedqlite"
    c_srcs: Tuple[Path, ...]
    zed_srcs: Tuple[Path, ...]
    c_args: Tuple[str, ...]
    zed_args: Tuple[str, ...]
    c_extra_flags: Tuple[str, ...] = ()
    zed_extra_flags: Tuple[str, ...] = ()
    needs_libzed: bool = False
    conf_path: Optional[Path] = None
    manifest_smoke_sha256: Optional[str] = None
    exit_code_only: bool = False


@dataclasses.dataclass
class ElfAuditResult:
    """Result of auditing a pure-RT static ELF64 binary."""

    path: str
    ok: bool
    bytes: int
    needed_count: int
    pt_interp_count: int
    pt_dynamic_count: int
    undef_count: int
    forbidden_sym_count: int
    missing_required_syms: List[str] = dataclasses.field(default_factory=list)
    error: Optional[str] = None


@dataclasses.dataclass
class CoreRunResult:
    """Sequential measurement and verification result at one core count `k`."""

    cores: int
    runs: int
    c_rc: int
    z_rc: int
    c_sha256: Optional[str]
    z_sha256: Optional[str]
    c_stdout_bytes: int
    z_stdout_bytes: int
    c_deterministic: bool
    z_deterministic: bool
    sha_match_vs_c: bool
    perceus_leak: bool
    rt_strict_violation: bool
    c_samples_ms: List[float]
    z_samples_ms: List[float]
    c_median_ms: Optional[float]
    z_median_ms: Optional[float]
    c_min_ms: Optional[float]
    z_min_ms: Optional[float]
    ratio_z_over_c: Optional[float]
    speedup_c_over_z: Optional[float]
    c_stderr: str = ""
    z_stderr: str = ""
    stdout_preview: str = ""
    error: Optional[str] = None


@dataclasses.dataclass
class BenchmarkResult:
    """Full compile, link, ELF audit, and 1/2/4/8-core runtime result for one benchmark."""

    bench_id: str
    display_name: str
    repo: str
    suite: str
    c_srcs: List[str]
    zed_srcs: List[str]
    c_args: List[str]
    zed_args: List[str]
    c_build_ok: bool
    c_omp: bool
    c_pthread: bool
    c_compile_ms: float
    z_emit_ok: bool
    z_pure_link_ok: bool
    z_elf_audit_ok: bool
    z_compile_ms: float
    elf_audits: List[ElfAuditResult]
    status: str
    passed: bool
    bit_identical_vs_c: bool
    bit_identical_across_cores: bool
    c_identical_across_cores: bool
    perceus_leaks: int
    rt_strict_violations: int
    manifest_smoke_sha256: Optional[str] = None
    manifest_smoke_sha256_match: Optional[bool] = None
    cores: Dict[int, CoreRunResult] = dataclasses.field(default_factory=dict)
    stdout_preview: str = ""
    error: Optional[str] = None


def parse_cores(spec: str) -> List[int]:
    cores: List[int] = []
    for raw in spec.split(","):
        tok = raw.strip()
        if not tok:
            continue
        val = int(tok)
        if val < 1:
            raise ValueError(f"Core count must be >= 1, got {val}")
        if val not in cores:
            cores.append(val)
    if not cores:
        raise ValueError("At least one core count is required for --cores")
    return cores


def get_available_cpus() -> List[int]:
    """Return available CPUs ordered with unique physical cores first to avoid SMT contention."""
    cpus: List[int] = []
    if hasattr(os, "sched_getaffinity"):
        try:
            cpus = sorted(os.sched_getaffinity(0))
        except OSError:
            cpus = []
    if not cpus:
        cpus = list(range(os.cpu_count() or 1))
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


def build_pinned_cmd(
    cmd: Sequence[str],
    cores: int,
    taskset_bin: Optional[str],
    avail_cpus: Sequence[int],
) -> List[str]:
    if not taskset_bin or not avail_cpus:
        return list(cmd)
    chosen = list(avail_cpus[: min(cores, len(avail_cpus))])
    if len(chosen) >= 2 and chosen == list(range(chosen[0], chosen[-1] + 1)):
        mask = f"{chosen[0]}-{chosen[-1]}"
    else:
        mask = ",".join(str(c) for c in chosen)
    return [taskset_bin, "-c", mask, *cmd]


def run_subprocess(
    cmd: Sequence[str],
    *,
    env: Optional[Dict[str, str]] = None,
    cwd: Optional[Path] = None,
    timeout: float = 60.0,
) -> Tuple[int, bytes, bytes, float]:
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            list(cmd),
            capture_output=True,
            env=env,
            cwd=str(cwd) if cwd else None,
            timeout=timeout,
            check=False,
        )
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return proc.returncode, proc.stdout, proc.stderr, elapsed_ms
    except subprocess.TimeoutExpired as exc:
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        out = (
            exc.stdout
            if isinstance(exc.stdout, bytes)
            else (exc.stdout or "").encode("utf-8", "replace")
        )
        err = (
            exc.stderr
            if isinstance(exc.stderr, bytes)
            else (exc.stderr or "").encode("utf-8", "replace")
        )
        return 124, out, err + b"\nTIMEOUT", elapsed_ms
    except OSError as exc:
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return 127, b"", str(exc).encode("utf-8", "replace"), elapsed_ms


def _strip_comments(text: str) -> str:
    return COMMENT_STRIP_RE.sub(" ", text)


def detect_c_concurrency_flags(c_srcs: Sequence[Path]) -> Tuple[bool, bool]:
    uses_omp = False
    uses_pthread = False
    for path in c_srcs:
        try:
            cleaned = _strip_comments(path.read_text(encoding="utf-8", errors="replace"))
        except OSError:
            continue
        if OMP_RE.search(cleaned):
            uses_omp = True
        if PTHREAD_RE.search(cleaned):
            uses_pthread = True
    return uses_omp, uses_pthread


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


def resolve_default_compiler() -> Path:
    for cand in (
        os.environ.get("ZEDC", ""),
        "/tmp/s1_v25",
        "/tmp/stage2_latest",
        shutil.which("zedc") or "",
    ):
        if cand:
            p = Path(cand)
            if p.is_file() and os.access(p, os.X_OK):
                return p.resolve()
    return Path("/tmp/s1_v25")


def resolve_archive_compiler(explicit: Optional[Path], bench_compiler: Path) -> Path:
    if explicit is not None:
        return explicit.resolve()
    return bench_compiler.resolve()


def resolve_libzed_root(zed_benchmarks_dir: Path, override: Optional[Path] = None) -> Optional[Path]:
    candidates: List[Path] = []
    if override is not None:
        candidates.append(override)
    env_dir = os.environ.get("ZED_LIBZED_DIR", "").strip()
    if env_dir:
        candidates.append(Path(env_dir))
    candidates.append(zed_benchmarks_dir.resolve().parent / "libzed")
    candidates.append(REPO_ROOT.parent / "libzed")
    rc, out, _, _ = run_subprocess(
        ["git", "-C", str(zed_benchmarks_dir), "rev-parse", "--git-common-dir"],
        timeout=10.0,
    )
    if rc == 0 and out.strip():
        common = Path(out.decode("utf-8", "replace").strip())
        if not common.is_absolute():
            common = (zed_benchmarks_dir / common).resolve()
        else:
            common = common.resolve()
        if len(common.parents) >= 2:
            candidates.append(common.parents[1] / "libzed")
    candidates.append(Path.home() / "Work" / "libzed")
    candidates.append(Path("/tmp/wt_zedqlite_libzed"))
    for cand in candidates:
        if (cand / "src" / "zedqlite").is_dir():
            return cand.resolve()
    return None


def ensure_pure_rt_archive(
    repo_root: Path,
    archive_compiler: Path,
    work_dir: Path,
    *,
    rt_archive_arg: Optional[Path],
    rt_start_arg: Optional[Path],
    compile_jobs: int,
    archive_timeout: int = DEFAULT_ARCHIVE_TIMEOUT_SECS,
    quiet: bool = False,
) -> Tuple[Path, Path, Dict[str, Any]]:
    """Return `(libzed_rt_pure_full.a, z20a_start.o, metadata)`.

    If `--rt-archive` is omitted, automatically builds `libzed_rt_pure_full.a` + `z20a_start.o`
    from `repo_root` via `stage_z20d_zero_c_shim_cutover_gate.build_full_unified_archive`.
    """
    if rt_archive_arg is not None:
        arc = rt_archive_arg.resolve()
        if not _is_valid_ar_archive(arc):
            raise RuntimeError(f"--rt-archive is missing or not a valid ar archive: {arc}")
        start_o: Optional[Path] = None
        if rt_start_arg is not None:
            start_o = rt_start_arg.resolve()
        else:
            for cand_name in ("z20a_start.o", "zed_start.o", "start_rt.o"):
                cand = arc.parent / cand_name
                if _is_valid_elf_obj(cand):
                    start_o = cand.resolve()
                    break
        if start_o is None or not _is_valid_elf_obj(start_o):
            raise RuntimeError(
                f"--rt-start is missing or not a valid ELF64 object (checked {rt_start_arg} and "
                f"siblings of {arc})"
            )
        import pure_zed_rt_link_helper as rt_helper  # noqa: E402

        if not rt_helper.archive_has_mmap_wrappers(arc):
            raise RuntimeError(
                f"--rt-archive {arc} is missing required slab pool wrappers "
                f"{rt_helper.REQUIRED_MMAP_WRAP_SYMS} needed for --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap"
            )
        return arc, start_o, {
            "auto_built_via_stage_z20d": False,
            "archive_path": str(arc),
            "start_obj_path": str(start_o),
            "archive_bytes": arc.stat().st_size,
            "start_obj_bytes": start_o.stat().st_size,
            "mmap_wrap_enabled": True,
        }

    # Auto-build via stage_z20d!
    if not archive_compiler.is_file() or not os.access(archive_compiler, os.X_OK):
        raise RuntimeError(
            f"Archive compiler for stage_z20d auto-build not found or not executable: {archive_compiler}"
        )
    import stage_z20d_zero_c_shim_cutover_gate as z20d  # noqa: E402

    rt_dir = work_dir / "pure_rt_z20d"
    rt_dir.mkdir(parents=True, exist_ok=True)
    if not quiet:
        print(
            f"[pure-rt] --rt-archive omitted; auto-building libzed_rt_pure_full.a + z20a_start.o "
            f"via stage_z20d using {archive_compiler} (jobs={compile_jobs})...",
            flush=True,
        )

    orig_timeout = getattr(z20d, "_CMD_TIMEOUT_SECS", 120)
    orig_z14_gap_redefs = getattr(z20d, "Z14_GAP_REDEFS", ())
    z14_existing = next(
        (set(spec[3]) for spec in z20d.Z20A_ARCHIVE_ZED_UNITS if spec[0] == "z14_coll_clo_io.o"),
        set(),
    )
    filtered_z14_gap_redefs = tuple(
        pair for pair in orig_z14_gap_redefs if pair not in z14_existing
    )
    z20d._CMD_TIMEOUT_SECS = archive_timeout
    z20d.Z14_GAP_REDEFS = filtered_z14_gap_redefs
    saved_live_zero = os.environ.pop("ZED_S1_VERIFY_LIVE_ZERO", None)
    try:
        archive_a, start_o, arch_defs, arch_info = z20d.build_full_unified_archive(
            repo_root,
            archive_compiler,
            rt_dir,
            jobs=max(1, compile_jobs),
            json_mode=quiet,
        )
    finally:
        if saved_live_zero is not None:
            os.environ["ZED_S1_VERIFY_LIVE_ZERO"] = saved_live_zero
        z20d.Z14_GAP_REDEFS = orig_z14_gap_redefs
        z20d._CMD_TIMEOUT_SECS = orig_timeout

    if rt_start_arg is not None:
        start_o = rt_start_arg.resolve()
    if not _is_valid_ar_archive(archive_a):
        raise RuntimeError(f"stage_z20d produced invalid archive: {archive_a}")
    if not _is_valid_elf_obj(start_o):
        raise RuntimeError(f"stage_z20d produced invalid start object: {start_o}")
    if arch_info.get("duplicate_globals", 0) != 0:
        raise RuntimeError(
            f"stage_z20d archive has duplicate globals: {arch_info.get('duplicate_globals')}"
        )
    if arch_info.get("unresolved_internal_undefs", 0) != 0:
        raise RuntimeError(
            f"stage_z20d archive has unresolved internal undefs: {arch_info.get('unresolved_internal_undefs')}"
        )
    if arch_info.get("forbidden_c_shim_libc_undefs", 0) != 0:
        raise RuntimeError(
            f"stage_z20d archive has forbidden C-shim/libc undefs: {arch_info.get('forbidden_c_shim_libc_undefs')}"
        )
    missing_wraps = [
        sym for sym in ("__wrap___rt_sys_mmap", "__wrap___rt_sys_munmap") if sym not in arch_defs
    ]
    if missing_wraps:
        raise RuntimeError(
            f"stage_z20d archive {archive_a} missing required slab pool wrappers: {missing_wraps}"
        )

    meta = {
        "auto_built_via_stage_z20d": True,
        "archive_compiler": str(archive_compiler),
        "archive_path": str(archive_a),
        "start_obj_path": str(start_o),
        "archive_bytes": archive_a.stat().st_size,
        "start_obj_bytes": start_o.stat().st_size,
        "member_count": arch_info.get("member_count"),
        "unique_global_count": len(arch_defs),
        "s1_export_count": sum(1 for s in arch_defs if s.startswith(("s1_", "g_s1_"))),
        "duplicate_globals": arch_info.get("duplicate_globals", 0),
        "unresolved_internal_undefs": arch_info.get("unresolved_internal_undefs", 0),
        "forbidden_c_shim_libc_undefs": arch_info.get("forbidden_c_shim_libc_undefs", 0),
        "mmap_wrap_enabled": True,
    }
    return archive_a.resolve(), start_o.resolve(), meta


# ---------------------------------------------------------------------------
# Benchmark Discovery (798 in `zed-impl/benchmarks` + 135 in `zed-benchmarks` = 933)
# ---------------------------------------------------------------------------


def _is_hidden_rel(rel_path: Path) -> bool:
    return any(part.startswith(".") for part in rel_path.parts if part not in ("", "."))


def _is_helper_zed(path: Path) -> bool:
    name = path.name
    return name in HELPER_ZED_NAMES or name.startswith(HELPER_ZED_PREFIXES)


def _find_conf(entry_dir: Path, stem: str) -> Optional[Path]:
    for cand in (
        entry_dir / f"{stem}.conf",
        entry_dir / f"{entry_dir.name}.conf",
        entry_dir / "scale.conf",
        entry_dir / "bench.conf",
    ):
        if cand.is_file():
            return cand
    return None


def _load_conf(conf_path: Optional[Path]) -> Dict[str, str]:
    cfg: Dict[str, str] = {
        "SCALE_1X": "",
        "SCALE_8X": "",
        "EXTRA_CFLAGS": "",
        "EXTRA_ZED_FLAGS": "",
        "EXIT_CODE_ONLY": "",
        "ALLOW_EMPTY_STDOUT": "",
    }
    if conf_path is None or not conf_path.is_file():
        return cfg
    try:
        text = conf_path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return cfg
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        k = k.strip()
        v = v.strip()
        if len(v) >= 2 and v[0] == v[-1] and v[0] in ("'", '"'):
            v = v[1:-1]
        if k in cfg:
            cfg[k] = v
    return cfg


def _parse_bool_flag(raw: str) -> bool:
    return raw.strip().lower() in ("1", "true", "yes", "on")


def _pair_subdir_files(c_dir: Path, z_dir: Path) -> List[Tuple[str, Path, Path]]:
    if not c_dir.is_dir() or not z_dir.is_dir():
        return []
    c_files = sorted(
        p
        for p in c_dir.iterdir()
        if p.is_file()
        and p.suffix == ".c"
        and not p.name.startswith(".")
        and p.name not in HELPER_C_NAMES
    )
    z_files = sorted(
        p
        for p in z_dir.iterdir()
        if p.is_file()
        and p.suffix == ".zed"
        and not p.name.startswith(".")
        and not _is_helper_zed(p)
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


def discover_zed_impl_benchmarks(benchmarks_dir: Path) -> List[BenchmarkSpec]:
    """Discover all C-vs-Zed benchmark pairs under `zed-impl/benchmarks` (798 pairs)."""
    root = benchmarks_dir.resolve()
    if not root.is_dir():
        return []

    discovered: List[BenchmarkSpec] = []
    seen_real_pairs: set[Tuple[Path, Path]] = set()
    seen_names: set[str] = set()

    def register(
        display_name: str,
        c_src: Path,
        zed_src: Path,
        bench_dir: Path,
        stem: str,
    ) -> None:
        c_res = c_src.resolve()
        z_res = zed_src.resolve()
        real_key = (c_res, z_res)
        if real_key in seen_real_pairs:
            return
        name = display_name
        if name in seen_names:
            idx = 2
            while f"{name}_{idx}" in seen_names:
                idx += 1
            name = f"{name}_{idx}"
        conf_path = _find_conf(bench_dir, stem)
        cfg = _load_conf(conf_path)
        run_args = tuple(shlex.split(cfg["SCALE_1X"])) if cfg["SCALE_1X"] else ()
        c_extra = tuple(shlex.split(cfg["EXTRA_CFLAGS"])) if cfg["EXTRA_CFLAGS"] else ()
        z_extra = tuple(shlex.split(cfg["EXTRA_ZED_FLAGS"])) if cfg["EXTRA_ZED_FLAGS"] else ()
        exit_only = _parse_bool_flag(cfg["EXIT_CODE_ONLY"] or cfg["ALLOW_EMPTY_STDOUT"])
        seen_real_pairs.add(real_key)
        seen_names.add(name)
        discovered.append(
            BenchmarkSpec(
                bench_id=f"zed_impl/{name}",
                display_name=name,
                repo="zed_impl",
                suite="zed_impl_798",
                c_srcs=(c_res,),
                zed_srcs=(z_res,),
                c_args=run_args,
                zed_args=run_args,
                c_extra_flags=c_extra,
                zed_extra_flags=z_extra,
                needs_libzed=False,
                conf_path=conf_path.resolve() if conf_path else None,
                exit_code_only=exit_only,
            )
        )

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

        for c_sub_name in ("c", "ref"):
            sub_pairs = _pair_subdir_files(dp / c_sub_name, dp / "zed")
            for stem, c_f, z_f in sub_pairs:
                if len(sub_pairs) == 1 and rel_prefix:
                    bname = rel_prefix
                elif rel_prefix:
                    bname = f"{rel_prefix}/{stem}"
                else:
                    bname = stem
                register(bname, c_f, z_f, dp, stem)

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
                    register(bname, cf, local_z_by_stem[cf.stem], dp, cf.stem)
            if not matched_ref and len(ref_c_files) == 1 and len(local_z_files) == 1:
                cf, zf = ref_c_files[0], local_z_files[0]
                bname = rel_prefix if rel_prefix else cf.stem
                register(bname, cf, zf, dp, cf.stem)

        fn_set = set(filenames)
        for fn in sorted(filenames):
            if not fn.endswith(".c") or fn.startswith(".") or fn in HELPER_C_NAMES:
                continue
            stem = fn[:-2]
            z_name = f"{stem}.zed"
            if z_name in fn_set:
                bname = f"{rel_prefix}/{stem}" if rel_prefix else stem
                register(bname, dp / fn, dp / z_name, dp, stem)

    discovered.sort(key=lambda b: b.bench_id)
    return discovered


def _load_zed_benchmarks_manifest(repo_dir: Path) -> Dict[str, Dict[str, Any]]:
    manifest_path = repo_dir / "manifest.json"
    if not manifest_path.is_file():
        return {}
    try:
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}
    benches = data.get("benchmarks")
    return benches if isinstance(benches, dict) else {}


def _resolve_zed_bench_args(
    display_name: str,
    bench_dir: Path,
    stem: str,
    manifest: Dict[str, Dict[str, Any]],
) -> Tuple[Tuple[str, ...], Optional[str]]:
    mentry = manifest.get(display_name)
    if isinstance(mentry, dict) and "smoke_n" in mentry:
        return (str(mentry["smoke_n"]),), mentry.get("smoke_sha256")
    if display_name in ZED_BENCHMARKS_SMOKE_ARGS:
        return ZED_BENCHMARKS_SMOKE_ARGS[display_name], None
    conf_path = _find_conf(bench_dir, stem)
    cfg = _load_conf(conf_path)
    if cfg["SCALE_1X"]:
        return tuple(shlex.split(cfg["SCALE_1X"])), None
    return (), None


def discover_zed_benchmarks(zed_benchmarks_dir: Path) -> List[BenchmarkSpec]:
    """Discover all 135 C-vs-Zed benchmarks in `ZedPL/zed-benchmarks`
    (134 core benchmarks + `zedqlite_vs_sqlite`).
    """
    repo_root = zed_benchmarks_dir.resolve()
    if not repo_root.is_dir():
        return []
    manifest = _load_zed_benchmarks_manifest(repo_root)
    benches_root = (repo_root / "benchmarks") if (repo_root / "benchmarks").is_dir() else repo_root

    specs: List[BenchmarkSpec] = []
    seen_ids: set[str] = set()

    def add_spec(spec: BenchmarkSpec) -> None:
        if spec.bench_id in seen_ids:
            return
        seen_ids.add(spec.bench_id)
        specs.append(spec)

    for entry in sorted(benches_root.iterdir(), key=lambda p: p.name):
        if not entry.is_dir() or entry.name.startswith("."):
            continue
        name = entry.name
        if name in ZED_BENCHMARKS_EXCLUDED_DIRS:
            continue

        # 1. HttpArena (15 workloads)
        if name == "http_arena":
            c_main = (entry / "c" / "main.c").resolve()
            if c_main.is_file():
                for wl, z_rel in HTTP_ARENA_WORKLOADS:
                    z_path = (entry / z_rel).resolve()
                    if not z_path.is_file():
                        continue
                    disp = f"http_arena/{wl}"
                    wargs = ("--workload", wl, "--iters", "10")
                    add_spec(
                        BenchmarkSpec(
                            bench_id=f"zed_benchmarks/{disp}",
                            display_name=disp,
                            repo="zed_benchmarks",
                            suite="zed_benchmarks_core_134",
                            c_srcs=(c_main,),
                            zed_srcs=(z_path,),
                            c_args=wargs,
                            zed_args=wargs,
                        )
                    )
            continue

        # 2. DSA Shootout (5 workloads)
        if name == "dsa_shootout":
            c_main = (entry / "c" / "dsa_shootout.c").resolve()
            if c_main.is_file():
                for wl, z_rel, c_args, z_args in DSA_SHOOTOUT_WORKLOADS:
                    z_path = (entry / z_rel).resolve()
                    if not z_path.is_file():
                        continue
                    disp = f"dsa_shootout/{wl}"
                    add_spec(
                        BenchmarkSpec(
                            bench_id=f"zed_benchmarks/{disp}",
                            display_name=disp,
                            repo="zed_benchmarks",
                            suite="zed_benchmarks_core_134",
                            c_srcs=(c_main,),
                            zed_srcs=(z_path,),
                            c_args=c_args,
                            zed_args=z_args,
                        )
                    )
            continue

        # 3. Custom single-benchmark shootouts + `zedqlite_vs_sqlite`
        if name in ZED_BENCHMARKS_CUSTOM_SINGLE:
            c_rels, z_rels, c_flags, needs_libzed, suite_label = ZED_BENCHMARKS_CUSTOM_SINGLE[name]
            c_paths = tuple((entry / r).resolve() for r in c_rels)
            z_paths = tuple((entry / r).resolve() for r in z_rels)
            if all(p.is_file() for p in c_paths) and all(p.is_file() for p in z_paths):
                args, msha = _resolve_zed_bench_args(name, entry, name, manifest)
                add_spec(
                    BenchmarkSpec(
                        bench_id=f"zed_benchmarks/{name}",
                        display_name=name,
                        repo="zed_benchmarks",
                        suite=suite_label,
                        c_srcs=c_paths,
                        zed_srcs=z_paths,
                        c_args=args,
                        zed_args=args,
                        c_extra_flags=c_flags,
                        needs_libzed=needs_libzed,
                        manifest_smoke_sha256=msha,
                    )
                )
            continue

        # 4. Nested suites: `lang_suite/*`, `ump_codecs/*`, `ump_codecs_ext/*`
        if name in ("lang_suite", "ump_codecs", "ump_codecs_ext"):
            default_n = "1024" if name == "lang_suite" else "2048"
            for sub in sorted(entry.iterdir(), key=lambda p: p.name):
                if not sub.is_dir() or sub.name.startswith("."):
                    continue
                disp = f"{name}/{sub.name}"
                sub_pairs = _pair_subdir_files(sub / "c", sub / "zed")
                if sub_pairs:
                    _, c_f, z_f = sub_pairs[0]
                else:
                    c_f = sub / f"{sub.name}.c"
                    z_f = sub / f"{sub.name}.zed"
                    if not (c_f.is_file() and z_f.is_file()):
                        continue
                args = ZED_BENCHMARKS_SMOKE_ARGS.get(disp, (default_n,))
                add_spec(
                    BenchmarkSpec(
                        bench_id=f"zed_benchmarks/{disp}",
                        display_name=disp,
                        repo="zed_benchmarks",
                        suite="zed_benchmarks_core_134",
                        c_srcs=(c_f.resolve(),),
                        zed_srcs=(z_f.resolve(),),
                        c_args=args,
                        zed_args=args,
                    )
                )
            continue

        # 5. Multi-pair `c/` + `zed/` suites (`multicore_scaling_16c`, `scaling_1to16`)
        sub_pairs = _pair_subdir_files(entry / "c", entry / "zed")
        if len(sub_pairs) > 1:
            for stem, c_f, z_f in sub_pairs:
                disp = f"{name}/{stem}"
                args, msha = _resolve_zed_bench_args(disp, entry, stem, manifest)
                add_spec(
                    BenchmarkSpec(
                        bench_id=f"zed_benchmarks/{disp}",
                        display_name=disp,
                        repo="zed_benchmarks",
                        suite="zed_benchmarks_core_134",
                        c_srcs=(c_f.resolve(),),
                        zed_srcs=(z_f.resolve(),),
                        c_args=args,
                        zed_args=args,
                        manifest_smoke_sha256=msha,
                    )
                )
            continue

        if len(sub_pairs) == 1:
            stem, c_f, z_f = sub_pairs[0]
            args, msha = _resolve_zed_bench_args(name, entry, stem, manifest)
            add_spec(
                BenchmarkSpec(
                    bench_id=f"zed_benchmarks/{name}",
                    display_name=name,
                    repo="zed_benchmarks",
                    suite="zed_benchmarks_core_134",
                    c_srcs=(c_f.resolve(),),
                    zed_srcs=(z_f.resolve(),),
                    c_args=args,
                    zed_args=args,
                    manifest_smoke_sha256=msha,
                )
            )
            continue

        # 6. Flat same-directory pair `<dir>/<stem>.c` + `<dir>/<stem>.zed`
        c_flat = sorted(
            p
            for p in entry.iterdir()
            if p.is_file()
            and p.suffix == ".c"
            and not p.name.startswith(".")
            and p.name not in HELPER_C_NAMES
        )
        for cf in c_flat:
            zf = entry / f"{cf.stem}.zed"
            if zf.is_file():
                disp = name if len(c_flat) == 1 else f"{name}/{cf.stem}"
                args, msha = _resolve_zed_bench_args(disp, entry, cf.stem, manifest)
                add_spec(
                    BenchmarkSpec(
                        bench_id=f"zed_benchmarks/{disp}",
                        display_name=disp,
                        repo="zed_benchmarks",
                        suite="zed_benchmarks_core_134",
                        c_srcs=(cf.resolve(),),
                        zed_srcs=(zf.resolve(),),
                        c_args=args,
                        zed_args=args,
                        manifest_smoke_sha256=msha,
                    )
                )

    specs.sort(key=lambda b: (0 if b.suite == "zed_benchmarks_core_134" else 1, b.bench_id))
    return specs


def discover_all_benchmarks(
    *,
    zed_impl_benchmarks_dir: Path,
    zed_benchmarks_dir: Optional[Path],
    suite: str = "all",
    name_filter: Optional[str] = None,
    limit: Optional[int] = None,
) -> Tuple[List[BenchmarkSpec], Dict[str, int]]:
    """Discover benchmarks across BOTH repos and return `(selected_specs, discovered_counts)`."""
    impl_specs: List[BenchmarkSpec] = []
    zb_specs: List[BenchmarkSpec] = []

    if suite in ("all", "zed-impl"):
        impl_specs = discover_zed_impl_benchmarks(zed_impl_benchmarks_dir)
    if suite in ("all", "zed-benchmarks") and zed_benchmarks_dir is not None:
        if not zed_benchmarks_dir.is_dir():
            raise RuntimeError(f"--zed-benchmarks-dir does not exist: {zed_benchmarks_dir}")
        zb_specs = discover_zed_benchmarks(zed_benchmarks_dir)

    zb_core = sum(1 for b in zb_specs if b.suite == "zed_benchmarks_core_134")
    zb_zq = sum(1 for b in zb_specs if b.suite == "zed_benchmarks_zedqlite")
    combined = [*impl_specs, *zb_specs]

    if name_filter:
        pat = re.compile(name_filter)
        filtered = [b for b in combined if pat.search(b.bench_id) or pat.search(b.display_name)]
    else:
        filtered = combined

    selected = filtered[:limit] if limit is not None else filtered
    counts = {
        "zed_impl": len(impl_specs),
        "zed_benchmarks_core_134": zb_core,
        "zed_benchmarks_zedqlite": zb_zq,
        "zed_benchmarks_total": len(zb_specs),
        "combined_total": len(combined),
        "filtered_count": len(filtered),
        "selected_count": len(selected),
    }
    return selected, counts


# ---------------------------------------------------------------------------
# Pure-RT ELF64 Audit (`0 NEEDED`, `0 PT_INTERP`, ZERO C Shim)
# ---------------------------------------------------------------------------


def audit_pure_rt_elf(exe_path: Path, *, timeout: float = 30.0) -> ElfAuditResult:
    """Strictly verify that `exe_path` is a 100% pure-RT static ELF64 binary:
    - ELF64 EXEC X86-64
    - 0 NEEDED (`readelf -d`)
    - 0 PT_INTERP & 0 PT_DYNAMIC (`readelf -l`)
    - 0 undefined symbols (`nm -u`)
    - `_start`, `zed_main`, `s1_verify_live_zero`, `g_s1_live_objects` defined
    - 0 forbidden C-shim / libc symbols
    """
    if not exe_path.is_file():
        return ElfAuditResult(
            path=str(exe_path),
            ok=False,
            bytes=0,
            needed_count=-1,
            pt_interp_count=-1,
            pt_dynamic_count=-1,
            undef_count=-1,
            forbidden_sym_count=-1,
            error=f"binary not found: {exe_path}",
        )

    size_bytes = exe_path.stat().st_size

    rc_h, out_h, err_h, _ = run_subprocess(["readelf", "-h", str(exe_path)], timeout=timeout)
    hdr = out_h.decode("utf-8", "replace")
    if rc_h != 0:
        return ElfAuditResult(
            path=str(exe_path),
            ok=False,
            bytes=size_bytes,
            needed_count=-1,
            pt_interp_count=-1,
            pt_dynamic_count=-1,
            undef_count=-1,
            forbidden_sym_count=-1,
            error=f"readelf -h failed: {err_h.decode('utf-8', 'replace')[:200]}",
        )
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            return ElfAuditResult(
                path=str(exe_path),
                ok=False,
                bytes=size_bytes,
                needed_count=-1,
                pt_interp_count=-1,
                pt_dynamic_count=-1,
                undef_count=-1,
                forbidden_sym_count=-1,
                error=f"readelf -h missing required token {tok!r}",
            )

    rc_d, out_d, err_d, _ = run_subprocess(["readelf", "-d", str(exe_path)], timeout=timeout)
    dyn = out_d.decode("utf-8", "replace")
    if rc_d != 0:
        return ElfAuditResult(
            path=str(exe_path),
            ok=False,
            bytes=size_bytes,
            needed_count=-1,
            pt_interp_count=-1,
            pt_dynamic_count=-1,
            undef_count=-1,
            forbidden_sym_count=-1,
            error=f"readelf -d failed: {err_d.decode('utf-8', 'replace')[:200]}",
        )
    needed_count = sum(1 for line in dyn.splitlines() if "(NEEDED)" in line or "NEEDED" in line)

    rc_l, out_l, err_l, _ = run_subprocess(["readelf", "-l", str(exe_path)], timeout=timeout)
    phdrs = out_l.decode("utf-8", "replace")
    if rc_l != 0:
        return ElfAuditResult(
            path=str(exe_path),
            ok=False,
            bytes=size_bytes,
            needed_count=needed_count,
            pt_interp_count=-1,
            pt_dynamic_count=-1,
            undef_count=-1,
            forbidden_sym_count=-1,
            error=f"readelf -l failed: {err_l.decode('utf-8', 'replace')[:200]}",
        )
    pt_interp_count = sum(
        1 for line in phdrs.splitlines() if re.match(r"^\s*INTERP\b", line)
    )
    pt_dynamic_count = sum(
        1 for line in phdrs.splitlines() if re.match(r"^\s*DYNAMIC\b", line)
    )

    rc_u, out_u, _, _ = run_subprocess(["nm", "-u", str(exe_path)], timeout=timeout)
    undefs: List[str] = []
    if rc_u == 0:
        for line in out_u.decode("utf-8", "replace").splitlines():
            parts = line.split()
            if len(parts) >= 2 and parts[0] == "U":
                undefs.append(parts[1])

    rc_nm, out_nm, _, _ = run_subprocess(["nm", str(exe_path)], timeout=timeout)
    defined_syms: set[str] = set()
    all_syms: set[str] = set()
    if rc_nm == 0:
        for line in out_nm.decode("utf-8", "replace").splitlines():
            parts = line.split()
            if len(parts) >= 3:
                all_syms.add(parts[2])
                if parts[1] != "U":
                    defined_syms.add(parts[2])
            elif len(parts) == 2:
                all_syms.add(parts[1])

    required_syms = (
        "_start",
        "zed_main",
        "s1_verify_live_zero",
        "g_s1_live_objects",
        "__wrap___rt_sys_mmap",
        "__wrap___rt_sys_munmap",
    )
    missing_req = [s for s in required_syms if s not in defined_syms]
    forbidden = sorted(
        sym
        for sym in all_syms
        if sym not in PURE_ZED_AUDIT_PREDICATES
        and (
            sym in FORBIDDEN_EXACT_SYMS
            or any(tok in sym.lower() for tok in FORBIDDEN_SYMBOL_SUBSTRS)
        )
    )

    errs: List[str] = []
    if needed_count != 0:
        errs.append(f"NEEDED={needed_count} (expected 0)")
    if pt_interp_count != 0:
        errs.append(f"PT_INTERP={pt_interp_count} (expected 0)")
    if pt_dynamic_count != 0:
        errs.append(f"PT_DYNAMIC={pt_dynamic_count} (expected 0)")
    if undefs:
        errs.append(f"nm -u undefs={len(undefs)} ({undefs[:5]})")
    if missing_req:
        errs.append(f"missing required pure-RT syms={missing_req}")
    if forbidden:
        errs.append(f"forbidden C-shim/libc syms={forbidden[:8]}")

    return ElfAuditResult(
        path=str(exe_path),
        ok=(len(errs) == 0),
        bytes=size_bytes,
        needed_count=needed_count,
        pt_interp_count=pt_interp_count,
        pt_dynamic_count=pt_dynamic_count,
        undef_count=len(undefs),
        forbidden_sym_count=len(forbidden),
        missing_required_syms=missing_req,
        error="; ".join(errs) if errs else None,
    )


# ---------------------------------------------------------------------------
# Compilation (C `-O3 -ffp-contract=off` & Zed Pure-RT `emit-obj` + `ld.lld -static -nostdlib`)
# ---------------------------------------------------------------------------


@dataclasses.dataclass
class CompiledCArtifact:
    ok: bool
    binary: Optional[Path]
    uses_omp: bool
    uses_pthread: bool
    compile_ms: float
    error: Optional[str] = None


@dataclasses.dataclass
class CompiledZedArtifact:
    emit_ok: bool
    link_ok: bool
    elf_audit_ok: bool
    binary: Optional[Path]
    elf_audit: Optional[ElfAuditResult]
    compile_ms: float
    error: Optional[str] = None


def compile_c_artifact(
    cc_bin: str,
    c_srcs: Tuple[Path, ...],
    c_extra_flags: Tuple[str, ...],
    out_bin: Path,
    *,
    timeout: float,
) -> CompiledCArtifact:
    uses_omp, uses_pthread = detect_c_concurrency_flags(c_srcs)
    cmd: List[str] = [cc_bin, "-O3", "-ffp-contract=off", "-std=c11"]
    if uses_omp:
        cmd.append("-fopenmp")
    if uses_pthread:
        cmd.append("-pthread")
    cmd.extend(str(p) for p in c_srcs)
    cmd.extend(c_extra_flags)
    cmd.extend(["-lm"])
    if uses_pthread:
        cmd.append("-lpthread")
    cmd.extend(["-o", str(out_bin)])

    rc, out, err, elapsed_ms = run_subprocess(cmd, cwd=c_srcs[0].parent, timeout=timeout)
    if rc != 0 or not out_bin.is_file():
        msg = (out + err).decode("utf-8", "replace").strip()[:400]
        return CompiledCArtifact(
            ok=False,
            binary=None,
            uses_omp=uses_omp,
            uses_pthread=uses_pthread,
            compile_ms=round(elapsed_ms, 3),
            error=f"C compile failed (rc={rc}): {msg}",
        )
    return CompiledCArtifact(
        ok=True,
        binary=out_bin,
        uses_omp=uses_omp,
        uses_pthread=uses_pthread,
        compile_ms=round(elapsed_ms, 3),
    )


def compile_zed_pure_rt_artifact(
    compiler: Path,
    ld_bin: str,
    rt_archive: Path,
    rt_start: Path,
    zed_src: Path,
    zed_extra_flags: Tuple[str, ...],
    needs_libzed: bool,
    libzed_root: Optional[Path],
    out_dir: Path,
    tag: str,
    *,
    timeout: float,
) -> CompiledZedArtifact:
    out_dir.mkdir(parents=True, exist_ok=True)
    obj_path = out_dir / f"{tag}.o"
    bin_path = out_dir / f"{tag}.bin"

    compile_src = zed_src
    compile_cwd = zed_src.parent

    if needs_libzed:
        if libzed_root is None or not (libzed_root / "src" / "zedqlite").is_dir():
            return CompiledZedArtifact(
                emit_ok=False,
                link_ok=False,
                elf_audit_ok=False,
                binary=None,
                elf_audit=None,
                compile_ms=0.0,
                error=(
                    "zedqlite_vs_sqlite requires `libzed` repository (pass --libzed-dir or set "
                    "ZED_LIBZED_DIR)"
                ),
            )
        stage_dir = out_dir / f"{tag}_libzed_stage"
        if stage_dir.exists():
            shutil.rmtree(stage_dir)
        stage_dir.mkdir(parents=True, exist_ok=True)
        staged_src = stage_dir / zed_src.name
        shutil.copy2(zed_src, staged_src)
        (stage_dir / "zed.manifest").write_text(
            'version = "0.1.0";\n'
            'compiler = "0.1.0";\n'
            f'dependencies = "libzed={libzed_root.resolve()};";\n'
            'grants = "main: stdio, fs, clock, foreign(c);";\n',
            encoding="utf-8",
        )
        compile_src = staged_src
        compile_cwd = stage_dir

    emit_env = {k: v for k, v in os.environ.items() if k != "ZED_S1_VERIFY_LIVE_ZERO"}
    emit_cmd = [str(compiler), "emit-obj", *zed_extra_flags, str(compile_src), str(obj_path)]
    rc_e, out_e, err_e, emit_ms = run_subprocess(
        emit_cmd, env=emit_env, cwd=compile_cwd, timeout=timeout
    )
    if rc_e != 0 or not obj_path.is_file() or obj_path.stat().st_size == 0:
        msg = (out_e + err_e).decode("utf-8", "replace").strip()[:400]
        return CompiledZedArtifact(
            emit_ok=False,
            link_ok=False,
            elf_audit_ok=False,
            binary=None,
            elf_audit=None,
            compile_ms=round(emit_ms, 3),
            error=f"zed emit-obj failed (rc={rc_e}): {msg}",
        )

    import pure_zed_rt_link_helper as rt_helper  # noqa: E402

    rt_helper.normalize_entry_symbols(obj_path, ("zed_main",))

    # 100% PURE-RT STATIC LINK: ZERO C SHIM, ZERO LIBC, ZERO GCC FALLBACK!
    link_cmd = [
        ld_bin,
        "-static",
        "-nostdlib",
        "--build-id=none",
        "-e",
        "_start",
        "--wrap=__rt_sys_mmap",
        "--wrap=__rt_sys_munmap",
        str(rt_start),
        str(obj_path),
        "--start-group",
        str(rt_archive),
        "--end-group",
        "-o",
        str(bin_path),
    ]
    rc_l, out_l, err_l, link_ms = run_subprocess(link_cmd, timeout=timeout)
    total_ms = round(emit_ms + link_ms, 3)
    if rc_l != 0 or not bin_path.is_file():
        msg = (out_l + err_l).decode("utf-8", "replace").strip()[:400]
        return CompiledZedArtifact(
            emit_ok=True,
            link_ok=False,
            elf_audit_ok=False,
            binary=None,
            elf_audit=None,
            compile_ms=total_ms,
            error=f"pure-RT ld.lld -static -nostdlib failed (rc={rc_l}): {msg}",
        )

    bin_path.chmod(bin_path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    elf_audit = audit_pure_rt_elf(bin_path, timeout=min(timeout, 30.0))
    if not elf_audit.ok:
        return CompiledZedArtifact(
            emit_ok=True,
            link_ok=True,
            elf_audit_ok=False,
            binary=bin_path,
            elf_audit=elf_audit,
            compile_ms=total_ms,
            error=f"pure-RT ELF audit failed: {elf_audit.error}",
        )

    return CompiledZedArtifact(
        emit_ok=True,
        link_ok=True,
        elf_audit_ok=True,
        binary=bin_path,
        elf_audit=elf_audit,
        compile_ms=total_ms,
    )


# ---------------------------------------------------------------------------
# Strictly Sequential 1/2/4/8-Core Execution, Bit-Identical & Leak Checking
# ---------------------------------------------------------------------------


def build_run_env(cores: int, *, is_zed: bool) -> Dict[str, str]:
    env = dict(os.environ)
    k = str(cores)
    if is_zed:
        env["ZED_THREADS"] = k
        env["ZED_RT_WORKERS"] = k
        env["ZED_WORKERS"] = k
        env["ZED_NUM_THREADS"] = k
        env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
        env["ZED_RT_STRICT"] = "1"
    else:
        env["OMP_NUM_THREADS"] = k
        env["C_THREADS"] = k
    return env


def _run_sequence_once(
    bins: Sequence[Path],
    args: Sequence[str],
    cores: int,
    *,
    is_zed: bool,
    taskset_bin: Optional[str],
    avail_cpus: Sequence[int],
    timeout: float,
) -> Tuple[int, bytes, bytes, float]:
    """Execute one or more binaries sequentially (concatenating stdout & summing wall ms)."""
    env = build_run_env(cores, is_zed=is_zed)
    total_ms = 0.0
    out_chunks: List[bytes] = []
    err_chunks: List[bytes] = []
    for binary in bins:
        cmd = build_pinned_cmd([str(binary), *args], cores, taskset_bin, avail_cpus)
        rc, out, err, elapsed_ms = run_subprocess(cmd, env=env, timeout=timeout)
        total_ms += elapsed_ms
        out_chunks.append(out)
        if err:
            err_chunks.append(err)
        if rc != 0:
            return rc, b"".join(out_chunks), b"\n".join(err_chunks), total_ms
    return 0, b"".join(out_chunks), b"\n".join(err_chunks), total_ms


def measure_core_k(
    c_bin: Path,
    z_bins: Sequence[Path],
    c_args: Sequence[str],
    z_args: Sequence[str],
    cores: int,
    runs: int,
    *,
    taskset_bin: Optional[str],
    avail_cpus: Sequence[int],
    timeout: float,
    exit_code_only: bool = False,
) -> CoreRunResult:
    """Measure C and Zed strictly sequentially at `cores` for `runs` samples."""
    c_samples: List[float] = []
    z_samples: List[float] = []
    c_sha: Optional[str] = None
    z_sha: Optional[str] = None
    c_out_len = 0
    z_out_len = 0
    c_det = True
    z_det = True
    c_rc = 0
    z_rc = 0
    c_err_txt = ""
    z_err_txt = ""
    preview = ""
    perceus_leak = False
    rt_strict_violation = False
    errors: List[str] = []

    # 1. C runs (sequential)
    for r_idx in range(runs):
        rc, out, err, ms = _run_sequence_once(
            [c_bin],
            c_args,
            cores,
            is_zed=False,
            taskset_bin=taskset_bin,
            avail_cpus=avail_cpus,
            timeout=timeout,
        )
        c_rc = rc
        c_out_len = len(out)
        c_err_txt = err.decode("utf-8", "replace").strip()[:240]
        if rc != 0:
            errors.append(f"C exited rc={rc} at k={cores} run {r_idx + 1}/{runs}: {c_err_txt}")
            break
        if not exit_code_only and len(out.strip()) == 0:
            errors.append(f"C produced empty/whitespace stdout at k={cores}")
            break
        digest = hashlib.sha256(out).hexdigest()
        if c_sha is None:
            c_sha = digest
            preview = out.decode("utf-8", "replace")[:200]
        elif digest != c_sha:
            c_det = False
            errors.append(
                f"C nondeterministic at k={cores}: run1={c_sha[:16]} vs run{r_idx + 1}={digest[:16]}"
            )
            break
        c_samples.append(round(ms, 3))

    # 2. Zed pure-RT runs (sequential, ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1)
    for r_idx in range(runs):
        rc, out, err, ms = _run_sequence_once(
            z_bins,
            z_args,
            cores,
            is_zed=True,
            taskset_bin=taskset_bin,
            avail_cpus=avail_cpus,
            timeout=timeout,
        )
        z_rc = rc
        z_out_len = len(out)
        z_err_txt = err.decode("utf-8", "replace").strip()[:240]
        err_low = z_err_txt.lower()
        if rc == 86 or "live_objects" in err_low or "perceus leak" in err_low:
            perceus_leak = True
        if rc == 87:
            rt_strict_violation = True
        if rc != 0:
            note = (
                " (Perceus RC leak rc=86)"
                if rc == 86
                else (" (ZED_RT_STRICT violation rc=87)" if rc == 87 else (" (TIMEOUT)" if rc == 124 else ""))
            )
            errors.append(
                f"Zed exited rc={rc}{note} at k={cores} run {r_idx + 1}/{runs}: {z_err_txt}"
            )
            break
        if not exit_code_only and len(out.strip()) == 0:
            errors.append(f"Zed produced empty/whitespace stdout at k={cores}")
            break
        digest = hashlib.sha256(out).hexdigest()
        if z_sha is None:
            z_sha = digest
            if not preview:
                preview = out.decode("utf-8", "replace")[:200]
        elif digest != z_sha:
            z_det = False
            errors.append(
                f"Zed nondeterministic at k={cores}: run1={z_sha[:16]} vs run{r_idx + 1}={digest[:16]}"
            )
            break
        z_samples.append(round(ms, 3))

    sha_match = bool(
        c_rc == 0
        and z_rc == 0
        and c_det
        and z_det
        and c_sha is not None
        and z_sha is not None
        and c_sha == z_sha
    )
    if c_rc == 0 and z_rc == 0 and c_det and z_det and c_sha and z_sha and not sha_match:
        errors.append(f"SHA-256 mismatch vs C at k={cores}: C={c_sha[:16]} vs Zed={z_sha[:16]}")

    c_med = round(statistics.median(c_samples), 3) if c_samples else None
    z_med = round(statistics.median(z_samples), 3) if z_samples else None
    c_min = round(min(c_samples), 3) if c_samples else None
    z_min = round(min(z_samples), 3) if z_samples else None
    ratio = round(z_med / c_med, 4) if (c_med and z_med and c_med > 0.0) else None
    speedup = round(c_med / z_med, 4) if (c_med and z_med and z_med > 0.0) else None

    return CoreRunResult(
        cores=cores,
        runs=runs,
        c_rc=c_rc,
        z_rc=z_rc,
        c_sha256=c_sha,
        z_sha256=z_sha,
        c_stdout_bytes=c_out_len,
        z_stdout_bytes=z_out_len,
        c_deterministic=c_det,
        z_deterministic=z_det,
        sha_match_vs_c=sha_match,
        perceus_leak=perceus_leak,
        rt_strict_violation=rt_strict_violation,
        c_samples_ms=c_samples,
        z_samples_ms=z_samples,
        c_median_ms=c_med,
        z_median_ms=z_med,
        c_min_ms=c_min,
        z_min_ms=z_min,
        ratio_z_over_c=ratio,
        speedup_c_over_z=speedup,
        c_stderr=c_err_txt,
        z_stderr=z_err_txt,
        stdout_preview=preview,
        error="; ".join(errors) if errors else None,
    )


def classify_benchmark_runs(
    core_results: Dict[int, CoreRunResult],
    cores_list: Sequence[int],
    manifest_smoke_sha256: Optional[str] = None,
) -> Tuple[str, bool, bool, bool, bool, int, int, Optional[bool], Optional[str]]:
    """Classify per-core execution outcomes into fail-closed status & flags.

    Returns:
        `(status, passed, bit_identical_vs_c, bit_identical_across_cores,
          c_identical_across_cores, perceus_leaks, rt_strict_violations,
          manifest_match, error_msg)`
    """
    perceus_leaks = sum(1 for k in cores_list if core_results[k].perceus_leak)
    rt_strict_viols = sum(1 for k in cores_list if core_results[k].rt_strict_violation)

    c_shas = [core_results[k].c_sha256 for k in cores_list if core_results[k].c_sha256 is not None]
    z_shas = [core_results[k].z_sha256 for k in cores_list if core_results[k].z_sha256 is not None]

    all_c_ok = all(
        core_results[k].c_rc == 0 and core_results[k].c_deterministic and core_results[k].c_sha256 is not None
        for k in cores_list
    )
    all_z_ok = all(
        core_results[k].z_rc == 0
        and core_results[k].z_deterministic
        and core_results[k].z_sha256 is not None
        and not core_results[k].perceus_leak
        and not core_results[k].rt_strict_violation
        for k in cores_list
    )

    bit_vs_c = all_c_ok and all_z_ok and all(core_results[k].sha_match_vs_c for k in cores_list)
    z_across_cores = len(z_shas) == len(cores_list) and len(set(z_shas)) == 1
    c_across_cores = len(c_shas) == len(cores_list) and len(set(c_shas)) == 1

    manifest_match: Optional[bool] = None
    if manifest_smoke_sha256 is not None and z_shas:
        manifest_match = all(s == manifest_smoke_sha256 for s in z_shas)

    errors: List[str] = []
    for k in cores_list:
        if core_results[k].error:
            errors.append(core_results[k].error or "")

    if perceus_leaks > 0:
        return (
            "Z_LEAK_RC86",
            False,
            bit_vs_c,
            z_across_cores,
            c_across_cores,
            perceus_leaks,
            rt_strict_viols,
            manifest_match,
            "; ".join(e for e in errors if e) or "Perceus RC leak (rc=86)",
        )
    if rt_strict_viols > 0:
        return (
            "Z_RT_STRICT_RC87",
            False,
            bit_vs_c,
            z_across_cores,
            c_across_cores,
            perceus_leaks,
            rt_strict_viols,
            manifest_match,
            "; ".join(e for e in errors if e) or "ZED_RT_STRICT violation (rc=87)",
        )
    if not all_c_ok:
        return (
            "C_RUN_FAIL",
            False,
            False,
            z_across_cores,
            False,
            perceus_leaks,
            rt_strict_viols,
            manifest_match,
            "; ".join(e for e in errors if e) or "C execution failed",
        )
    if not all_z_ok:
        is_timeout = any(core_results[k].z_rc == 124 for k in cores_list)
        return (
            "Z_TIMEOUT" if is_timeout else "Z_RUN_FAIL",
            False,
            False,
            z_across_cores,
            c_across_cores,
            perceus_leaks,
            rt_strict_viols,
            manifest_match,
            "; ".join(e for e in errors if e) or "Zed execution failed",
        )
    if not bit_vs_c:
        return (
            "SHA_MISMATCH_VS_C",
            False,
            False,
            z_across_cores,
            c_across_cores,
            perceus_leaks,
            rt_strict_viols,
            manifest_match,
            "; ".join(e for e in errors if e) or "SHA-256 mismatch vs C",
        )
    if not z_across_cores:
        drift_desc = ", ".join(
            f"k={k}:{(core_results[k].z_sha256 or '-')[:16]}" for k in cores_list
        )
        return (
            "CORE_DRIFT_ZED",
            False,
            bit_vs_c,
            False,
            c_across_cores,
            perceus_leaks,
            rt_strict_viols,
            manifest_match,
            f"Zed output drifted across core counts ({drift_desc})",
        )
    if not c_across_cores:
        drift_desc = ", ".join(
            f"k={k}:{(core_results[k].c_sha256 or '-')[:16]}" for k in cores_list
        )
        return (
            "CORE_DRIFT_C",
            False,
            bit_vs_c,
            z_across_cores,
            False,
            perceus_leaks,
            rt_strict_viols,
            manifest_match,
            f"C output drifted across core counts ({drift_desc})",
        )

    return (
        "PASS",
        True,
        True,
        True,
        True,
        0,
        0,
        manifest_match,
        None,
    )


# ---------------------------------------------------------------------------
# Aggregation, Verdict, JSON & Markdown Reporting
# ---------------------------------------------------------------------------


def _geomean(values: Sequence[float]) -> Optional[float]:
    pos = [v for v in values if v > 0.0]
    if not pos:
        return None
    return math.exp(sum(math.log(v) for v in pos) / len(pos))


def compute_runtime_ratio_summary(
    results: Sequence[BenchmarkResult],
    cores_list: Sequence[int],
) -> Dict[str, Dict[str, Any]]:
    """Compute median & geomean `Zed/C` runtime stats at each `k in cores_list`."""
    out: Dict[str, Dict[str, Any]] = {}
    for k in cores_list:
        ratios: List[float] = []
        c_meds: List[float] = []
        z_meds: List[float] = []
        for r in results:
            if not r.passed:
                continue
            cr = r.cores.get(k)
            if cr is None or cr.ratio_z_over_c is None or cr.c_median_ms is None or cr.z_median_ms is None:
                continue
            if cr.ratio_z_over_c > 0.0:
                ratios.append(cr.ratio_z_over_c)
                c_meds.append(cr.c_median_ms)
                z_meds.append(cr.z_median_ms)
        gm = _geomean(ratios)
        med = statistics.median(ratios) if ratios else None
        out[str(k)] = {
            "count": len(ratios),
            "geomean_z_over_c": round(gm, 4) if gm is not None else None,
            "median_z_over_c": round(med, 4) if med is not None else None,
            "min_z_over_c": round(min(ratios), 4) if ratios else None,
            "max_z_over_c": round(max(ratios), 4) if ratios else None,
            "zed_faster_than_c_count": sum(1 for v in ratios if v < 1.0),
            "within_1_5x_count": sum(1 for v in ratios if v <= 1.5),
            "within_2x_count": sum(1 for v in ratios if v <= 2.0),
            "within_5x_count": sum(1 for v in ratios if v <= 5.0),
            "over_10x_count": sum(1 for v in ratios if v > 10.0),
            "total_c_median_ms": round(sum(c_meds), 3),
            "total_z_median_ms": round(sum(z_meds), 3),
        }
    return out


def compute_gate_summary(
    results: Sequence[BenchmarkResult],
    cores_list: Sequence[int],
) -> Tuple[bool, Dict[str, Any]]:
    """Compute strict fail-closed summary and overall `gate_pass` verdict."""
    total = len(results)
    passed = sum(1 for r in results if r.passed)
    failed = total - passed
    c_compile_fails = sum(1 for r in results if not r.c_build_ok)
    z_emit_fails = sum(1 for r in results if not r.z_emit_ok)
    z_link_fails = sum(1 for r in results if r.z_emit_ok and not r.z_pure_link_ok)
    z_elf_audit_fails = sum(
        1 for r in results if r.z_emit_ok and r.z_pure_link_ok and not r.z_elf_audit_ok
    )
    sha_mismatch_vs_c = sum(1 for r in results if r.status == "SHA_MISMATCH_VS_C")
    core_drift_zed = sum(1 for r in results if r.status == "CORE_DRIFT_ZED")
    core_drift_c = sum(1 for r in results if r.status == "CORE_DRIFT_C")
    perceus_leak_benches = sum(1 for r in results if r.perceus_leaks > 0)
    total_perceus_leaks = sum(r.perceus_leaks for r in results)
    rt_strict_viols = sum(r.rt_strict_violations for r in results)
    run_fails = sum(1 for r in results if r.status in ("C_RUN_FAIL", "Z_RUN_FAIL", "Z_TIMEOUT"))

    all_elf_clean = all(
        a.ok and a.needed_count == 0 and a.pt_interp_count == 0 and a.undef_count == 0
        for r in results
        for a in r.elf_audits
    )
    manifest_checked = [r for r in results if r.manifest_smoke_sha256 is not None]
    manifest_matched = sum(1 for r in manifest_checked if r.manifest_smoke_sha256_match is True)

    gate_pass = (
        total > 0
        and failed == 0
        and passed == total
        and c_compile_fails == 0
        and z_emit_fails == 0
        and z_link_fails == 0
        and z_elf_audit_fails == 0
        and sha_mismatch_vs_c == 0
        and core_drift_zed == 0
        and core_drift_c == 0
        and total_perceus_leaks == 0
        and rt_strict_viols == 0
        and all_elf_clean
    )

    impl_res = [r for r in results if r.repo == "zed_impl"]
    zb_res = [r for r in results if r.repo == "zed_benchmarks"]
    zb_core_res = [r for r in results if r.suite == "zed_benchmarks_core_134"]
    zb_zq_res = [r for r in results if r.suite == "zed_benchmarks_zedqlite"]

    summary = {
        "gate_pass": gate_pass,
        "selected_total": total,
        "passed_total": passed,
        "failed_total": failed,
        "zed_impl_selected": len(impl_res),
        "zed_impl_passed": sum(1 for r in impl_res if r.passed),
        "zed_benchmarks_selected": len(zb_res),
        "zed_benchmarks_passed": sum(1 for r in zb_res if r.passed),
        "zed_benchmarks_core_134_selected": len(zb_core_res),
        "zed_benchmarks_core_134_passed": sum(1 for r in zb_core_res if r.passed),
        "zed_benchmarks_zedqlite_selected": len(zb_zq_res),
        "zed_benchmarks_zedqlite_passed": sum(1 for r in zb_zq_res if r.passed),
        "c_compile_failures": c_compile_fails,
        "z_emit_failures": z_emit_fails,
        "z_pure_rt_link_failures": z_link_fails,
        "z_elf_audit_failures": z_elf_audit_fails,
        "run_failures": run_fails,
        "sha_mismatch_vs_c_count": sha_mismatch_vs_c,
        "core_drift_zed_count": core_drift_zed,
        "core_drift_c_count": core_drift_c,
        "perceus_leak_benchmark_count": perceus_leak_benches,
        "total_perceus_leaks": total_perceus_leaks,
        "rt_strict_violations": rt_strict_viols,
        "all_linked_elfs_clean_0_needed_0_interp_0_undef": all_elf_clean,
        "manifest_smoke_sha256_checked": len(manifest_checked),
        "manifest_smoke_sha256_matched": manifest_matched,
        "cores_tested": list(cores_list),
    }
    return gate_pass, summary


def build_json_report(
    *,
    results: Sequence[BenchmarkResult],
    discovered_counts: Dict[str, int],
    cores_list: Sequence[int],
    runs: int,
    compiler: Path,
    archive_compiler: Path,
    cc_bin: str,
    ld_bin: str,
    zed_impl_dir: Path,
    zed_benchmarks_dir: Optional[Path],
    rt_meta: Dict[str, Any],
    suite: str,
    limit: Optional[int],
) -> Dict[str, Any]:
    gate_pass, summary = compute_gate_summary(results, cores_list)
    impl_res = [r for r in results if r.repo == "zed_impl"]
    zb_res = [r for r in results if r.repo == "zed_benchmarks"]
    zb_core_res = [r for r in results if r.suite == "zed_benchmarks_core_134"]

    runtime_ratios = {
        "overall": compute_runtime_ratio_summary(results, cores_list),
        "zed_impl": compute_runtime_ratio_summary(impl_res, cores_list),
        "zed_benchmarks": compute_runtime_ratio_summary(zb_res, cores_list),
        "zed_benchmarks_core_134": compute_runtime_ratio_summary(zb_core_res, cores_list),
    }

    failures = [
        {
            "bench_id": r.bench_id,
            "repo": r.repo,
            "suite": r.suite,
            "status": r.status,
            "perceus_leaks": r.perceus_leaks,
            "error": r.error,
        }
        for r in results
        if not r.passed
    ]

    def serialize_result(r: BenchmarkResult) -> Dict[str, Any]:
        d = dataclasses.asdict(r)
        d["cores"] = {str(k): v for k, v in d["cores"].items()}
        return d

    return {
        "gate": "v0.9.1_full_933_benchmarks_1248_pure_rt_parity_gate",
        "task_id": "agy62i",
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "gate_pass": gate_pass,
        "exit_code": 0 if gate_pass else 1,
        "config": {
            "compiler": str(compiler),
            "archive_compiler": str(archive_compiler),
            "cc": f"{cc_bin} -O3 -ffp-contract=off -std=c11",
            "ld": (
                f"{ld_bin} -static -nostdlib --build-id=none -e _start "
                "--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap"
            ),
            "cores": list(cores_list),
            "runs_per_core": runs,
            "suite": suite,
            "limit": limit,
            "zed_impl_benchmarks_dir": str(zed_impl_dir),
            "zed_benchmarks_dir": str(zed_benchmarks_dir) if zed_benchmarks_dir else None,
            "zed_env": "ZED_THREADS=k ZED_RT_WORKERS=k ZED_WORKERS=k ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1",
            "c_env": "OMP_NUM_THREADS=k C_THREADS=k",
            "sequential_measurement": True,
        },
        "pure_rt_archive": rt_meta,
        "discovered_counts": discovered_counts,
        "summary": summary,
        "runtime_ratio_summary": runtime_ratios,
        "failures": failures,
        "benchmarks": [serialize_result(r) for r in results],
    }


def _fmt_ratio(val: Optional[float]) -> str:
    return f"{val:.3f}x" if val is not None else "-"


def _fmt_ms(val: Optional[float]) -> str:
    return f"{val:.3f}" if val is not None else "-"


def render_markdown_report(report: Dict[str, Any]) -> str:
    summary = report["summary"]
    disc = report["discovered_counts"]
    cfg = report["config"]
    rt = report["pure_rt_archive"]
    cores: List[int] = cfg["cores"]
    verdict = "PASS" if report["gate_pass"] else "FAIL"

    lines: List[str] = [
        "# Pre-`v0.9.1` Full 933-Benchmark (`798` + `135`) Pure-RT 1/2/4/8-Core Parity Gate Report (`agy62i`)",
        "",
        "## Executive Summary",
        "",
        f"- **Gate Verdict**: **`{verdict}`** (`exit_code={report['exit_code']}`)",
        f"- **Discovered Benchmarks**: `{disc['zed_impl']}` (`zed-impl/benchmarks`) + "
        f"`{disc['zed_benchmarks_total']}` (`zed-benchmarks`: `{disc['zed_benchmarks_core_134']}` core + "
        f"`{disc['zed_benchmarks_zedqlite']}` `zedqlite_vs_sqlite`) = **`{disc['combined_total']}`** "
        f"(selected: **`{disc['selected_count']}`**)",
        f"- **Pass Rate**: **`{summary['passed_total']} / {summary['selected_total']}`** "
        f"(`failed={summary['failed_total']}`)",
        f"- **Pure-RT ELF Hygiene (`ld.lld -static -nostdlib`)**: "
        f"`0 NEEDED`, `0 PT_INTERP`, `0` undefs = **`{summary['all_linked_elfs_clean_0_needed_0_interp_0_undef']}`** "
        f"(link failures=`{summary['z_pure_rt_link_failures']}`, ELF audit failures=`{summary['z_elf_audit_failures']}`)",
        f"- **Bit-Identical Parity (`Zed@k == C@k` & `Zed@1 == Zed@2 == Zed@4 == Zed@8`)**: "
        f"vs-C mismatches=`{summary['sha_mismatch_vs_c_count']}`, "
        f"Zed core drift=`{summary['core_drift_zed_count']}`, "
        f"C core drift=`{summary['core_drift_c_count']}`",
        f"- **Perceus Memory Hygiene (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`)**: "
        f"**`{summary['total_perceus_leaks']}`** leaks (`rt_strict_violations={summary['rt_strict_violations']}`)",
        f"- **Pure-RT Archive**: `{rt.get('archive_path')}` (`{rt.get('archive_bytes')} B`, "
        f"auto_built_via_stage_z20d=`{rt.get('auto_built_via_stage_z20d')}`) + "
        f"`{rt.get('start_obj_path')}` (`{rt.get('start_obj_bytes')} B`)",
        f"- **Toolchain**: Zed `{cfg['compiler']} emit-obj` + `{cfg['ld']}` vs C `{cfg['cc']}` "
        f"(`cores={cores}`, `runs={cfg['runs_per_core']}`, sequential pinned measurement)",
        "",
    ]

    for section_label, key in (
        ("Overall Runtime Ratios (`Zed_pure / C`)", "overall"),
        ("`zed-impl/benchmarks` Runtime Ratios (`Zed_pure / C`)", "zed_impl"),
        ("`zed-benchmarks` Runtime Ratios (`Zed_pure / C`)", "zed_benchmarks"),
    ):
        table = report["runtime_ratio_summary"].get(key, {})
        if not any(table.get(str(k), {}).get("count", 0) > 0 for k in cores):
            continue
        lines.extend(
            [
                f"## {section_label}",
                "",
                "| Cores (`k`) | Pass | Geomean (`Z/C`) | Median (`Z/C`) | Min (`Z/C`) | Max (`Z/C`) | `Zed < C` | `<= 2.0x` | `<= 5.0x` | `> 10.0x` |",
                "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
            ]
        )
        for k in cores:
            row = table.get(str(k), {})
            lines.append(
                f"| `{k}` | {row.get('count', 0)} | **{_fmt_ratio(row.get('geomean_z_over_c'))}** | "
                f"{_fmt_ratio(row.get('median_z_over_c'))} | {_fmt_ratio(row.get('min_z_over_c'))} | "
                f"{_fmt_ratio(row.get('max_z_over_c'))} | {row.get('zed_faster_than_c_count', 0)} | "
                f"{row.get('within_2x_count', 0)} | {row.get('within_5x_count', 0)} | "
                f"{row.get('over_10x_count', 0)} |"
            )
        lines.append("")

    failures = report["failures"]
    if failures:
        lines.extend(
            [
                f"## Failures ({len(failures)})",
                "",
                "| # | Benchmark | Suite | Status | Leaks | Detail |",
                "|---:|---|---|---|---:|---|",
            ]
        )
        for idx, f in enumerate(failures, 1):
            err_s = (f.get("error") or "").replace("|", "\\|").replace("\n", " ")[:180]
            lines.append(
                f"| {idx} | `{f['bench_id']}` | `{f['suite']}` | `{f['status']}` | "
                f"{f['perceus_leaks']} | {err_s} |"
            )
        lines.append("")

    k_first = str(cores[0])
    k_last = str(cores[-1])
    lines.extend(
        [
            f"## Benchmark Results ({len(report['benchmarks'])})",
            "",
            f"| # | Benchmark | Status | SHA-256 (16 hex) | Leaks | ELF (B) | C `k={k_first}` (ms) | Z `k={k_first}` (ms) | `Z/C` `k={k_first}` | `Z/C` `k={k_last}` |",
            "|---:|---|:---:|---|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for idx, b in enumerate(report["benchmarks"], 1):
        c1 = b["cores"].get(k_first, {})
        c_last = b["cores"].get(k_last, {})
        sha_hex = (c1.get("z_sha256") or "-")[:16]
        elf_bytes = sum(a.get("bytes", 0) for a in b.get("elf_audits", []))
        lines.append(
            f"| {idx} | `{b['bench_id']}` | **{b['status']}** | `{sha_hex}` | "
            f"{b['perceus_leaks']} | {elf_bytes:,} | {_fmt_ms(c1.get('c_median_ms'))} | "
            f"{_fmt_ms(c1.get('z_median_ms'))} | {_fmt_ratio(c1.get('ratio_z_over_c'))} | "
            f"{_fmt_ratio(c_last.get('ratio_z_over_c'))} |"
        )
    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# End-to-End Orchestration
# ---------------------------------------------------------------------------


def execute_gate(
    specs: Sequence[BenchmarkSpec],
    *,
    discovered_counts: Dict[str, int],
    compiler: Path,
    archive_compiler: Path,
    rt_archive: Path,
    rt_start: Path,
    rt_meta: Dict[str, Any],
    cc_bin: str,
    ld_bin: str,
    cores_list: Sequence[int],
    runs: int,
    work_dir: Path,
    zed_impl_dir: Path,
    zed_benchmarks_dir: Optional[Path],
    libzed_root: Optional[Path],
    suite: str,
    limit: Optional[int],
    compile_jobs: int,
    run_timeout: float,
    compile_timeout: float,
    quiet: bool = False,
) -> Dict[str, Any]:
    """Compile (parallelized) and execute (strictly sequential!) every benchmark in `specs`."""
    build_dir = work_dir / "bins"
    build_dir.mkdir(parents=True, exist_ok=True)

    # Phase 1: Deduplicated parallel compilation & pure-RT linking + ELF audit.
    c_keys: Dict[Tuple[Tuple[Path, ...], Tuple[str, ...]], str] = {}
    z_keys: Dict[Tuple[Path, Tuple[str, ...], bool], str] = {}
    for spec in specs:
        ck = (spec.c_srcs, spec.c_extra_flags)
        if ck not in c_keys:
            c_keys[ck] = f"c_{len(c_keys):04d}"
        for z_src in spec.zed_srcs:
            zk = (z_src, spec.zed_extra_flags, spec.needs_libzed)
            if zk not in z_keys:
                z_keys[zk] = f"z_{len(z_keys):04d}"

    if not quiet:
        print(
            f"[compile] Building {len(c_keys)} unique C binaries + {len(z_keys)} unique pure-RT Zed "
            f"binaries for {len(specs)} benchmarks (compile_jobs={compile_jobs})...",
            flush=True,
        )

    c_artifacts: Dict[Tuple[Tuple[Path, ...], Tuple[str, ...]], CompiledCArtifact] = {}
    z_artifacts: Dict[Tuple[Path, Tuple[str, ...], bool], CompiledZedArtifact] = {}

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, compile_jobs)) as pool:
        c_futs = {
            pool.submit(
                compile_c_artifact,
                cc_bin,
                ck[0],
                ck[1],
                build_dir / f"{tag}.cbin",
                timeout=compile_timeout,
            ): ck
            for ck, tag in c_keys.items()
        }
        z_futs = {
            pool.submit(
                compile_zed_pure_rt_artifact,
                compiler,
                ld_bin,
                rt_archive,
                rt_start,
                zk[0],
                zk[1],
                zk[2],
                libzed_root,
                build_dir,
                tag,
                timeout=compile_timeout,
            ): zk
            for zk, tag in z_keys.items()
        }
        for fut, ck in c_futs.items():
            c_artifacts[ck] = fut.result()
        for fut, zk in z_futs.items():
            z_artifacts[zk] = fut.result()

    # Phase 2: Strictly sequential 1/2/4/8-core measurement (ZERO cross-benchmark CPU noise!).
    taskset_bin = shutil.which("taskset")
    avail_cpus = get_available_cpus()
    results: List[BenchmarkResult] = []

    if not quiet:
        print(
            f"[run] Executing {len(specs)} benchmarks strictly sequentially across cores={list(cores_list)} "
            f"(runs={runs}, pinned_cpus={avail_cpus[:max(cores_list)]})...",
            flush=True,
        )

    for idx, spec in enumerate(specs, 1):
        c_art = c_artifacts[(spec.c_srcs, spec.c_extra_flags)]
        z_arts = [z_artifacts[(zs, spec.zed_extra_flags, spec.needs_libzed)] for zs in spec.zed_srcs]

        z_emit_ok = all(a.emit_ok for a in z_arts)
        z_link_ok = all(a.link_ok for a in z_arts)
        z_elf_ok = all(a.elf_audit_ok for a in z_arts)
        z_comp_ms = round(sum(a.compile_ms for a in z_arts), 3)
        elf_audits = [a.elf_audit for a in z_arts if a.elf_audit is not None]

        c_src_strs = [str(p) for p in spec.c_srcs]
        z_src_strs = [str(p) for p in spec.zed_srcs]

        if not c_art.ok:
            res = BenchmarkResult(
                bench_id=spec.bench_id,
                display_name=spec.display_name,
                repo=spec.repo,
                suite=spec.suite,
                c_srcs=c_src_strs,
                zed_srcs=z_src_strs,
                c_args=list(spec.c_args),
                zed_args=list(spec.zed_args),
                c_build_ok=False,
                c_omp=c_art.uses_omp,
                c_pthread=c_art.uses_pthread,
                c_compile_ms=c_art.compile_ms,
                z_emit_ok=z_emit_ok,
                z_pure_link_ok=z_link_ok,
                z_elf_audit_ok=z_elf_ok,
                z_compile_ms=z_comp_ms,
                elf_audits=elf_audits,
                status="C_COMPILE_FAIL",
                passed=False,
                bit_identical_vs_c=False,
                bit_identical_across_cores=False,
                c_identical_across_cores=False,
                perceus_leaks=0,
                rt_strict_violations=0,
                manifest_smoke_sha256=spec.manifest_smoke_sha256,
                error=c_art.error,
            )
        elif not z_emit_ok:
            err_msg = "; ".join(a.error for a in z_arts if a.error)
            res = BenchmarkResult(
                bench_id=spec.bench_id,
                display_name=spec.display_name,
                repo=spec.repo,
                suite=spec.suite,
                c_srcs=c_src_strs,
                zed_srcs=z_src_strs,
                c_args=list(spec.c_args),
                zed_args=list(spec.zed_args),
                c_build_ok=True,
                c_omp=c_art.uses_omp,
                c_pthread=c_art.uses_pthread,
                c_compile_ms=c_art.compile_ms,
                z_emit_ok=False,
                z_pure_link_ok=False,
                z_elf_audit_ok=False,
                z_compile_ms=z_comp_ms,
                elf_audits=elf_audits,
                status="Z_EMIT_FAIL",
                passed=False,
                bit_identical_vs_c=False,
                bit_identical_across_cores=False,
                c_identical_across_cores=False,
                perceus_leaks=0,
                rt_strict_violations=0,
                manifest_smoke_sha256=spec.manifest_smoke_sha256,
                error=err_msg,
            )
        elif not z_link_ok:
            err_msg = "; ".join(a.error for a in z_arts if a.error)
            res = BenchmarkResult(
                bench_id=spec.bench_id,
                display_name=spec.display_name,
                repo=spec.repo,
                suite=spec.suite,
                c_srcs=c_src_strs,
                zed_srcs=z_src_strs,
                c_args=list(spec.c_args),
                zed_args=list(spec.zed_args),
                c_build_ok=True,
                c_omp=c_art.uses_omp,
                c_pthread=c_art.uses_pthread,
                c_compile_ms=c_art.compile_ms,
                z_emit_ok=True,
                z_pure_link_ok=False,
                z_elf_audit_ok=False,
                z_compile_ms=z_comp_ms,
                elf_audits=elf_audits,
                status="Z_LINK_FAIL",
                passed=False,
                bit_identical_vs_c=False,
                bit_identical_across_cores=False,
                c_identical_across_cores=False,
                perceus_leaks=0,
                rt_strict_violations=0,
                manifest_smoke_sha256=spec.manifest_smoke_sha256,
                error=err_msg,
            )
        elif not z_elf_ok:
            err_msg = "; ".join(a.error for a in z_arts if a.error)
            res = BenchmarkResult(
                bench_id=spec.bench_id,
                display_name=spec.display_name,
                repo=spec.repo,
                suite=spec.suite,
                c_srcs=c_src_strs,
                zed_srcs=z_src_strs,
                c_args=list(spec.c_args),
                zed_args=list(spec.zed_args),
                c_build_ok=True,
                c_omp=c_art.uses_omp,
                c_pthread=c_art.uses_pthread,
                c_compile_ms=c_art.compile_ms,
                z_emit_ok=True,
                z_pure_link_ok=True,
                z_elf_audit_ok=False,
                z_compile_ms=z_comp_ms,
                elf_audits=elf_audits,
                status="Z_ELF_AUDIT_FAIL",
                passed=False,
                bit_identical_vs_c=False,
                bit_identical_across_cores=False,
                c_identical_across_cores=False,
                perceus_leaks=0,
                rt_strict_violations=0,
                manifest_smoke_sha256=spec.manifest_smoke_sha256,
                error=err_msg,
            )
        else:
            assert c_art.binary is not None
            z_bins = [a.binary for a in z_arts if a.binary is not None]
            core_map: Dict[int, CoreRunResult] = {}
            for k in cores_list:
                core_map[k] = measure_core_k(
                    c_art.binary,
                    z_bins,
                    spec.c_args,
                    spec.zed_args,
                    k,
                    runs,
                    taskset_bin=taskset_bin,
                    avail_cpus=avail_cpus,
                    timeout=run_timeout,
                    exit_code_only=spec.exit_code_only,
                )
            (
                status,
                passed,
                bit_vs_c,
                bit_across_cores,
                c_across_cores,
                leaks,
                rt_viols,
                m_match,
                err_msg,
            ) = classify_benchmark_runs(core_map, cores_list, spec.manifest_smoke_sha256)
            first_prev = core_map[cores_list[0]].stdout_preview if cores_list else ""
            res = BenchmarkResult(
                bench_id=spec.bench_id,
                display_name=spec.display_name,
                repo=spec.repo,
                suite=spec.suite,
                c_srcs=c_src_strs,
                zed_srcs=z_src_strs,
                c_args=list(spec.c_args),
                zed_args=list(spec.zed_args),
                c_build_ok=True,
                c_omp=c_art.uses_omp,
                c_pthread=c_art.uses_pthread,
                c_compile_ms=c_art.compile_ms,
                z_emit_ok=True,
                z_pure_link_ok=True,
                z_elf_audit_ok=True,
                z_compile_ms=z_comp_ms,
                elf_audits=elf_audits,
                status=status,
                passed=passed,
                bit_identical_vs_c=bit_vs_c,
                bit_identical_across_cores=bit_across_cores,
                c_identical_across_cores=c_across_cores,
                perceus_leaks=leaks,
                rt_strict_violations=rt_viols,
                manifest_smoke_sha256=spec.manifest_smoke_sha256,
                manifest_smoke_sha256_match=m_match,
                cores=core_map,
                stdout_preview=first_prev,
                error=err_msg,
            )

        results.append(res)
        if not quiet:
            k0 = cores_list[0]
            ratio_s = (
                _fmt_ratio(res.cores[k0].ratio_z_over_c) if k0 in res.cores else "-"
            )
            print(
                f"  [{idx:3d}/{len(specs)}] {res.status:18s} {res.bench_id} "
                f"(k={k0} Z/C={ratio_s}, leaks={res.perceus_leaks})"
                + (f" :: {res.error[:100]}" if res.error else ""),
                flush=True,
            )

    return build_json_report(
        results=results,
        discovered_counts=discovered_counts,
        cores_list=cores_list,
        runs=runs,
        compiler=compiler,
        archive_compiler=archive_compiler,
        cc_bin=cc_bin,
        ld_bin=ld_bin,
        zed_impl_dir=zed_impl_dir,
        zed_benchmarks_dir=zed_benchmarks_dir,
        rt_meta=rt_meta,
        suite=suite,
        limit=limit,
    )


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description=(
            "Pre-v0.9.1 mandatory all-benchmarks-vs-C (798 + 135 = 933) 1/2/4/8-core "
            "bit-identical & pure-RT parity gate harness."
        )
    )
    p.add_argument(
        "--compiler",
        type=Path,
        default=None,
        help="Path to Zed compiler binary (default: auto-resolve /tmp/s1_v25 or /tmp/stage2_latest)",
    )
    p.add_argument(
        "--archive-compiler",
        type=Path,
        default=None,
        help="Optional compiler used by stage_z20d when auto-building libzed_rt_pure_full.a",
    )
    p.add_argument(
        "--rt-archive",
        type=Path,
        default=None,
        help="Path to libzed_rt_pure_full.a (auto-built via stage_z20d if omitted)",
    )
    p.add_argument(
        "--rt-start",
        type=Path,
        default=None,
        help="Path to z20a_start.o (auto-resolved alongside --rt-archive or built via stage_z20d)",
    )
    p.add_argument(
        "--zed-impl-benchmarks-dir",
        type=Path,
        default=REPO_ROOT / "benchmarks",
        help="Path to zed-impl benchmarks/ directory (default: <repo>/benchmarks)",
    )
    p.add_argument(
        "--zed-benchmarks-dir",
        type=Path,
        default=DEFAULT_ZED_BENCHMARKS_DIR,
        help="Path to ZedPL/zed-benchmarks repository (default: /home/luke/Work/zed-benchmarks)",
    )
    p.add_argument(
        "--libzed-dir",
        type=Path,
        default=None,
        help="Optional override path to libzed repository (for zedqlite_vs_sqlite)",
    )
    p.add_argument(
        "--suite",
        choices=("all", "zed-impl", "zed-benchmarks"),
        default="all",
        help="Which repository suite(s) to run (default: all)",
    )
    p.add_argument(
        "--cores",
        type=str,
        default=DEFAULT_CORES,
        help=f"Comma-separated core counts to test (default: {DEFAULT_CORES})",
    )
    p.add_argument(
        "--runs",
        type=int,
        default=DEFAULT_RUNS,
        help=f"Sequential timing runs per core count (default: {DEFAULT_RUNS})",
    )
    p.add_argument(
        "--limit",
        type=int,
        default=None,
        help="Limit number of benchmarks executed (for fast smoke tests)",
    )
    p.add_argument(
        "--filter",
        type=str,
        default=None,
        help="Optional regex filter on benchmark id/name",
    )
    p.add_argument(
        "--compile-jobs",
        type=int,
        default=min(8, os.cpu_count() or 1),
        help="Parallel compilation worker count (execution is ALWAYS strictly sequential)",
    )
    p.add_argument(
        "--timeout",
        type=float,
        default=DEFAULT_RUN_TIMEOUT_SECS,
        help=f"Per-execution timeout in seconds (default: {DEFAULT_RUN_TIMEOUT_SECS})",
    )
    p.add_argument(
        "--compile-timeout",
        type=float,
        default=DEFAULT_COMPILE_TIMEOUT_SECS,
        help=f"Per-compilation timeout in seconds (default: {DEFAULT_COMPILE_TIMEOUT_SECS})",
    )
    p.add_argument("--cc", type=str, default="gcc", help="Host C compiler (default: gcc)")
    p.add_argument("--ld", type=str, default="ld.lld", help="Static ELF linker (default: ld.lld)")
    p.add_argument("--out-json", type=Path, default=None, help="Output JSON report path")
    p.add_argument("--out-md", type=Path, default=None, help="Output Markdown report path")
    p.add_argument("--work-dir", type=Path, default=None, help="Optional scratch work directory")
    p.add_argument(
        "--keep-work-dir",
        action="store_true",
        help="Do not delete temporary scratch work directory on exit",
    )
    p.add_argument("--quiet", action="store_true", help="Suppress per-benchmark progress output")
    return p


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)

    if args.runs < 1:
        print("ERROR: --runs must be >= 1", file=sys.stderr)
        return 2
    if args.limit is not None and args.limit < 1:
        print("ERROR: --limit must be >= 1", file=sys.stderr)
        return 2

    try:
        cores_list = parse_cores(args.cores)
    except ValueError as exc:
        print(f"ERROR: invalid --cores: {exc}", file=sys.stderr)
        return 2

    compiler = args.compiler.resolve() if args.compiler is not None else resolve_default_compiler()
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        print(f"ERROR: Zed compiler not found or not executable: {compiler}", file=sys.stderr)
        return 2

    cc_bin = shutil.which(args.cc) or (args.cc if os.path.isfile(args.cc) else None)
    if not cc_bin:
        print(f"ERROR: C compiler not found: {args.cc}", file=sys.stderr)
        return 2

    import pure_zed_rt_link_helper as rt_helper  # noqa: E402

    try:
        ld_bin = rt_helper.resolve_ld_lld(args.ld)
    except RuntimeError as exc:
        print(f"ERROR: invalid pure-RT static linker --ld {args.ld!r}: {exc}", file=sys.stderr)
        return 2

    for tool in ("readelf", "nm"):
        if shutil.which(tool) is None:
            print(f"ERROR: required binary audit tool not found in PATH: {tool}", file=sys.stderr)
            return 2

    zb_dir: Optional[Path] = args.zed_benchmarks_dir
    if args.suite == "zed-impl":
        zb_dir = None

    try:
        specs, discovered_counts = discover_all_benchmarks(
            zed_impl_benchmarks_dir=args.zed_impl_benchmarks_dir,
            zed_benchmarks_dir=zb_dir,
            suite=args.suite,
            name_filter=args.filter,
            limit=args.limit,
        )
    except Exception as exc:
        print(f"ERROR: benchmark discovery failed: {exc}", file=sys.stderr)
        return 2

    if not specs:
        print(
            f"ERROR: zero benchmarks selected (discovered={discovered_counts}); refusing empty gate pass",
            file=sys.stderr,
        )
        return 1

    created_temp = args.work_dir is None
    work_dir = (
        Path(tempfile.mkdtemp(prefix="v091_933_gate_"))
        if created_temp
        else args.work_dir.resolve()
    )
    work_dir.mkdir(parents=True, exist_ok=True)

    archive_compiler = resolve_archive_compiler(args.archive_compiler, compiler)
    libzed_root = (
        resolve_libzed_root(zb_dir, args.libzed_dir)
        if zb_dir is not None
        else (args.libzed_dir.resolve() if args.libzed_dir else None)
    )

    try:
        rt_archive, rt_start, rt_meta = ensure_pure_rt_archive(
            REPO_ROOT,
            archive_compiler,
            work_dir,
            rt_archive_arg=args.rt_archive,
            rt_start_arg=args.rt_start,
            compile_jobs=max(1, args.compile_jobs),
            quiet=args.quiet,
        )

        report = execute_gate(
            specs,
            discovered_counts=discovered_counts,
            compiler=compiler,
            archive_compiler=archive_compiler,
            rt_archive=rt_archive,
            rt_start=rt_start,
            rt_meta=rt_meta,
            cc_bin=cc_bin,
            ld_bin=ld_bin,
            cores_list=cores_list,
            runs=args.runs,
            work_dir=work_dir,
            zed_impl_dir=args.zed_impl_benchmarks_dir.resolve(),
            zed_benchmarks_dir=zb_dir.resolve() if zb_dir else None,
            libzed_root=libzed_root,
            suite=args.suite,
            limit=args.limit,
            compile_jobs=max(1, args.compile_jobs),
            run_timeout=args.timeout,
            compile_timeout=args.compile_timeout,
            quiet=args.quiet,
        )

        if args.out_json is not None:
            args.out_json.parent.mkdir(parents=True, exist_ok=True)
            args.out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

        md_text = render_markdown_report(report)
        if args.out_md is not None:
            args.out_md.parent.mkdir(parents=True, exist_ok=True)
            args.out_md.write_text(md_text, encoding="utf-8")

        if not args.quiet:
            s = report["summary"]
            ov = report["runtime_ratio_summary"]["overall"]
            ratio_parts = ", ".join(
                f"k={k}:gm={_fmt_ratio(ov[str(k)]['geomean_z_over_c'])}/med={_fmt_ratio(ov[str(k)]['median_z_over_c'])}"
                for k in cores_list
            )
            print(
                f"\n[GATE {'PASS' if report['gate_pass'] else 'FAIL'}] "
                f"passed={s['passed_total']}/{s['selected_total']} "
                f"(discovered={discovered_counts['zed_impl']}+{discovered_counts['zed_benchmarks_total']}="
                f"{discovered_counts['combined_total']}) "
                f"leaks={s['total_perceus_leaks']} "
                f"elf_clean={s['all_linked_elfs_clean_0_needed_0_interp_0_undef']} "
                f"[{ratio_parts}]",
                flush=True,
            )

        return int(report["exit_code"])
    except Exception as exc:
        print(f"ERROR: gate execution failed: {exc}", file=sys.stderr)
        return 1
    finally:
        if created_temp and not args.keep_work_dir:
            shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
