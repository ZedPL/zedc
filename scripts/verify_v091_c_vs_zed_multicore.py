#!/usr/bin/env python3
"""Pre-v0.9.1 All-Benchmarks-vs-C Bit-Identical & 1/2/4/8-Core Runtime Parity Harness.

Discovers all C-vs-Zed benchmark pairs under `benchmarks/` (plus any repeatable
`--extra-bench-dir` roots), compiles C with `cc -O3 -ffp-contract=off` (adding
`-fopenmp` automatically when OpenMP directives/headers are present, plus
`-lm -lpthread`) and Zed with the target compiler, runs both across configured
core counts (default `1,2,4,8`) with CPU pinning and strict zero-leak env vars,
and FAILS CLOSED on any compile/runtime error, Perceus RC leak (`rc=86`),
Zed-vs-C byte mismatch, or cross-core nondeterminism.
"""

from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
import os
import platform
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

HELPER_C_NAMES = frozenset({"zed_entry.c", "main_shim.c", "rt_shim.c"})
OMP_PATTERN = re.compile(r"(?m)^\s*#\s*(?:include\s*<omp\.h>|pragma\s+omp\b)")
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


@dataclasses.dataclass
class CoreRunMetrics:
    """Timing and digest results for one language at one core count."""

    cores: int
    median_ms: Optional[float]
    runs_ms: List[float]
    sha256: Optional[str]
    returncode: int
    error: Optional[str] = None


@dataclasses.dataclass
class BenchmarkResult:
    """Full verification result for a single C-vs-Zed benchmark pair."""

    name: str
    c_src: str
    zed_src: str
    status: str  # PASS or FAIL
    bit_identical: bool
    failure_reasons: List[str]
    c_compile_ms: Optional[float]
    zed_compile_ms: Optional[float]
    c_uses_omp: bool
    runtime_mode: str
    c_runs: Dict[int, CoreRunMetrics]
    zed_runs: Dict[int, CoreRunMetrics]
    ratios: Dict[int, Optional[float]]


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


def load_conf(conf_path: Optional[Path]) -> Dict[str, str]:
    cfg = {"SCALE_1X": "", "EXTRA_CFLAGS": "", "EXTRA_ZED_FLAGS": ""}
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


def _is_hidden_rel(rel_path: Path) -> bool:
    return any(part.startswith(".") for part in rel_path.parts if part not in ("", "."))


def _pair_subdir_files(
    c_dir: Path, z_dir: Path
) -> List[Tuple[str, Path, Path]]:
    """Pair `.c` files in `c_dir` with `.zed` files in `z_dir`."""
    if not c_dir.is_dir() or not z_dir.is_dir():
        return []
    c_files = sorted(
        p for p in c_dir.iterdir()
        if p.is_file() and p.suffix == ".c" and not p.name.startswith(".") and p.name not in HELPER_C_NAMES
    )
    z_files = sorted(
        p for p in z_dir.iterdir()
        if p.is_file() and p.suffix == ".zed" and not p.name.startswith(".")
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

    if len(c_files) == 1 and len(z_files) == 1:
        return [(c_files[0].stem, c_files[0], z_files[0])]
    return []


def _make_pair(
    name: str,
    c_src: Path,
    zed_src: Path,
    bench_dir: Path,
    root_dir: Path,
    stem: str,
) -> BenchmarkPair:
    conf_path = find_conf(bench_dir, stem)
    cfg = load_conf(conf_path)
    run_args = tuple(shlex.split(cfg["SCALE_1X"])) if cfg["SCALE_1X"] else ()
    extra_cflags = tuple(shlex.split(cfg["EXTRA_CFLAGS"])) if cfg["EXTRA_CFLAGS"] else ()
    extra_zed_flags = tuple(shlex.split(cfg["EXTRA_ZED_FLAGS"])) if cfg["EXTRA_ZED_FLAGS"] else ()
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
    )


def discover_benchmarks(
    search_roots: Sequence[Path],
    name_filter: Optional[str] = None,
    limit: Optional[int] = None,
) -> List[BenchmarkPair]:
    """Discover all C-vs-Zed benchmark pairs across `search_roots`.

    Supports:
    - Same-directory stem pairs: `<dir>/<stem>.c` + `<dir>/<stem>.zed`
    - Subdir layouts: `<dir>/c/*.c` + `<dir>/zed/*.zed`, `<dir>/ref/*.c` + `<dir>/zed/*.zed`,
      and `<dir>/ref/<stem>.c` + `<dir>/<stem>.zed`
    - Multi-file benchmark directories (ignoring `zed_entry.c` and helper modules)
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
        for dp_str, dirnames, filenames in os.walk(root):
            dirnames[:] = sorted(d for d in dirnames if not d.startswith("."))
            dp = Path(dp_str)
            rel_dp = dp.relative_to(root)
            if _is_hidden_rel(rel_dp):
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
                    register(_make_pair(bname, c_f, z_f, dp, root, stem))

            # 2. Subdir layout: ref/<stem>.c + <dir>/<stem>.zed
            ref_dir = dp / "ref"
            if ref_dir.is_dir():
                ref_c_files = sorted(
                    p for p in ref_dir.iterdir()
                    if p.is_file() and p.suffix == ".c" and not p.name.startswith(".") and p.name not in HELPER_C_NAMES
                )
                local_z_files = sorted(
                    dp / fn for fn in filenames
                    if fn.endswith(".zed") and not fn.startswith(".")
                )
                local_z_by_stem = {p.stem: p for p in local_z_files}
                matched_ref = False
                for cf in ref_c_files:
                    if cf.stem in local_z_by_stem:
                        matched_ref = True
                        bname = f"{rel_prefix}/{cf.stem}" if rel_prefix else cf.stem
                        register(_make_pair(bname, cf, local_z_by_stem[cf.stem], dp, root, cf.stem))
                if not matched_ref and len(ref_c_files) == 1 and len(local_z_files) == 1:
                    cf, zf = ref_c_files[0], local_z_files[0]
                    bname = rel_prefix if rel_prefix else cf.stem
                    register(_make_pair(bname, cf, zf, dp, root, cf.stem))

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
                    register(_make_pair(bname, c_f, z_f, dp, root, stem))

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


def detect_openmp(c_src: Path) -> bool:
    try:
        text = c_src.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    return bool(OMP_PATTERN.search(text))


def get_available_cpus() -> List[int]:
    if hasattr(os, "sched_getaffinity"):
        try:
            cpus = sorted(os.sched_getaffinity(0))
            if cpus:
                return cpus
        except OSError:
            pass
    count = os.cpu_count() or 1
    return list(range(count))


def build_pinned_cmd(cmd: Sequence[str], cores: int, taskset_bin: Optional[str], avail_cpus: Sequence[int]) -> List[str]:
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


class ZedToolchain:
    """Manages Zed compilation mode, runtime archive / C shim setup, and linking."""

    def __init__(
        self,
        compiler: Path,
        cc_bin: str,
        repo_root: Path,
        work_dir: Path,
        zero_c_shim: bool = False,
        rt_archive: Optional[Path] = None,
        rt_shim: Optional[Path] = None,
        timeout: float = 120.0,
    ) -> None:
        self.compiler = compiler
        self.cc_bin = cc_bin
        self.repo_root = repo_root
        self.work_dir = work_dir
        self.zero_c_shim = zero_c_shim
        self.rt_archive_arg = rt_archive
        self.rt_shim_arg = rt_shim
        self.timeout = timeout
        self.is_linux = platform.system() == "Linux"

        self.emit_mode: str = "emit-obj"
        self.runtime_mode: str = "rt_shim_auto"
        self.rt_archive_path: Optional[Path] = None
        self.start_obj_path: Optional[Path] = None
        self.rt_shim_obj: Optional[Path] = None
        self.main_shim_obj: Optional[Path] = None

    def prepare(self) -> None:
        if not self.compiler.is_file() or not os.access(self.compiler, os.X_OK):
            raise RuntimeError(f"Zed compiler not found or not executable: {self.compiler}")

        self.emit_mode = self._detect_emit_mode()
        if self.emit_mode == "direct-build":
            self.runtime_mode = "compiler_direct_build"
            return

        if self.zero_c_shim:
            archive, start_obj = self._find_pure_zed_runtime()
            if archive is not None:
                self.rt_archive_path = archive
                self.start_obj_path = start_obj
                self.runtime_mode = "zero_c_shim_archive"
                if self.start_obj_path is None:
                    self.main_shim_obj = self._ensure_main_shim()
                return
            self.runtime_mode = "rt_shim_bootstrap_fallback"
        else:
            self.runtime_mode = "rt_shim_auto"

        self.rt_shim_obj = self._ensure_rt_shim()
        self.main_shim_obj = self._ensure_main_shim()

    def _detect_emit_mode(self) -> str:
        probe_src = self.work_dir / "_emit_probe.zed"
        probe_obj = self.work_dir / "_emit_probe.o"
        probe_bin = self.work_dir / "_emit_probe_bin"
        probe_src.write_text("fn main() -> i32 { 0 }\n", encoding="utf-8")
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

    def _find_pure_zed_runtime(self) -> Tuple[Optional[Path], Optional[Path]]:
        candidates: List[Path] = []
        if self.rt_archive_arg is not None:
            candidates.append(self.rt_archive_arg)
        env_arc = os.environ.get("ZED_PURE_RT_ARCHIVE")
        if env_arc:
            candidates.append(Path(env_arc))
        candidates.extend(
            [
                Path("/tmp/z16_libzed_rt_pure.a"),
                self.compiler.parent / "libzed_rt_pure.a",
                self.repo_root / "libzed_rt_pure.a",
                self.repo_root / "build" / "libzed_rt_pure.a",
                self.repo_root / "target" / "libzed_rt_pure.a",
            ]
        )
        archive = next((p for p in candidates if p.is_file() and p.stat().st_size > 0), None)
        if archive is None:
            return None, None

        start_candidates = [
            archive.parent / "z16_start.o",
            archive.parent / "start_rt.o",
            Path("/tmp/z16_start.o"),
        ]
        start_obj = next((p for p in start_candidates if p.is_file() and p.stat().st_size > 0), None)
        return archive, start_obj

    def _ensure_rt_shim(self) -> Path:
        if self.rt_shim_arg is not None:
            if not self.rt_shim_arg.is_file():
                raise RuntimeError(f"Specified --rt-shim not found: {self.rt_shim_arg}")
            if self.rt_shim_arg.suffix == ".o":
                return self.rt_shim_arg
            out_o = self.work_dir / "rt_shim.o"
            rc, out, err, _ = run_subprocess(
                [self.cc_bin, "-O2", "-g0", "-fno-strict-aliasing", "-c", str(self.rt_shim_arg), "-o", str(out_o)],
                timeout=self.timeout,
            )
            if rc != 0:
                raise RuntimeError(f"Failed to compile rt_shim.c: {(out + err).decode('utf-8', 'replace')[:400]}")
            return out_o

        env_obj = os.environ.get("RT_SHIM_O")
        prebuilt_candidates: List[Path] = []
        if env_obj:
            prebuilt_candidates.append(Path(env_obj))
        prebuilt_candidates.extend(
            [
                self.compiler.parent / "rt_shim.o",
                Path("/tmp/s2/rt_shim.o"),
            ]
        )
        for cand in prebuilt_candidates:
            if cand.is_file() and cand.stat().st_size > 0:
                return cand

        rt_shim_c = self.repo_root / "zed" / "selfhost" / "stage1_driver" / "rt_shim.c"
        if not rt_shim_c.is_file():
            raise RuntimeError(f"Cannot locate rt_shim.o or rt_shim.c (checked {rt_shim_c})")
        out_o = self.work_dir / "rt_shim.o"
        rc, out, err, _ = run_subprocess(
            [self.cc_bin, "-O2", "-g0", "-fno-strict-aliasing", "-c", str(rt_shim_c), "-o", str(out_o)],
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
            [self.cc_bin, "-O2", "-g0", "-fno-strict-aliasing", "-c", str(main_c), "-o", str(main_o)],
            timeout=self.timeout,
        )
        if rc != 0:
            raise RuntimeError(f"Failed to compile main_shim.c: {(out + err).decode('utf-8', 'replace')[:400]}")
        return main_o

    def compile_zed(self, pair: BenchmarkPair, z_obj: Path, z_bin: Path) -> Tuple[bool, float, str]:
        if self.emit_mode == "direct-build":
            cmd = [str(self.compiler), "build", *pair.extra_zed_flags, "-o", str(z_bin), str(pair.zed_src)]
            rc, out, err, elapsed_ms = run_subprocess(cmd, timeout=self.timeout)
            if rc != 0 or not z_bin.is_file():
                msg = (out + err).decode("utf-8", "replace").strip()[:300]
                return False, elapsed_ms, f"zed build failed (rc={rc}): {msg}"
            return True, elapsed_ms, ""

        if self.emit_mode == "build-emit-obj":
            emit_cmd = [str(self.compiler), "build", "--emit-obj", *pair.extra_zed_flags, str(pair.zed_src), "-o", str(z_obj)]
        else:
            emit_cmd = [str(self.compiler), "emit-obj", str(pair.zed_src), str(z_obj)]

        rc, out, err, emit_ms = run_subprocess(emit_cmd, timeout=self.timeout)
        if rc != 0 or not z_obj.is_file() or z_obj.stat().st_size == 0:
            msg = (out + err).decode("utf-8", "replace").strip()[:300]
            return False, emit_ms, f"zed emit-obj failed (rc={rc}): {msg}"

        if self.rt_archive_path is not None and self.start_obj_path is not None:
            ld_bin = shutil.which("ld") or "ld"
            link_cmd = [
                ld_bin,
                "-static",
                "-nostdlib",
                str(self.start_obj_path),
                str(z_obj),
                str(self.rt_archive_path),
                "-o",
                str(z_bin),
            ]
        elif self.rt_archive_path is not None:
            link_cmd = [self.cc_bin, "-O2", "-fno-strict-aliasing"]
            if self.is_linux:
                link_cmd.append("-no-pie")
            link_cmd.extend([str(self.main_shim_obj), str(z_obj), str(self.rt_archive_path), "-o", str(z_bin)])
            if self.is_linux:
                link_cmd.extend(["-lpthread", "-ldl", "-lm"])
        else:
            link_cmd = [self.cc_bin, "-O2", "-fno-strict-aliasing"]
            if self.is_linux:
                link_cmd.append("-no-pie")
            link_cmd.extend([str(self.main_shim_obj), str(self.rt_shim_obj), str(z_obj), "-o", str(z_bin)])
            if self.is_linux:
                link_cmd.extend(["-lpthread", "-ldl", "-lm"])

        rc, out, err, link_ms = run_subprocess(link_cmd, timeout=self.timeout)
        total_ms = emit_ms + link_ms
        if rc != 0 or not z_bin.is_file():
            msg = (out + err).decode("utf-8", "replace").strip()[:300]
            return False, total_ms, f"zed link failed (rc={rc}): {msg}"
        return True, total_ms, ""


def compile_c_reference(
    cc_bin: str,
    pair: BenchmarkPair,
    c_bin: Path,
    timeout: float = 120.0,
) -> Tuple[bool, float, bool, str]:
    uses_omp = detect_openmp(pair.c_src)
    cmd = [cc_bin, "-O3", "-ffp-contract=off"]
    if uses_omp:
        cmd.append("-fopenmp")
    cmd.extend(pair.extra_cflags)
    cmd.extend([str(pair.c_src), "-o", str(c_bin), "-lm", "-lpthread"])
    rc, out, err, elapsed_ms = run_subprocess(cmd, timeout=timeout)
    if rc != 0 or not c_bin.is_file():
        msg = (out + err).decode("utf-8", "replace").strip()[:300]
        return False, elapsed_ms, uses_omp, f"c compile failed (rc={rc}): {msg}"
    return True, elapsed_ms, uses_omp, ""


def run_binary_for_cores(
    binary: Path,
    run_args: Sequence[str],
    cores: int,
    runs: int,
    taskset_bin: Optional[str],
    avail_cpus: Sequence[int],
    timeout: float,
) -> CoreRunMetrics:
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = str(cores)
    env["ZED_THREADS"] = str(cores)
    env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
    env["ZED_RT_STRICT"] = "1"

    cmd = build_pinned_cmd([str(binary), *run_args], cores, taskset_bin, avail_cpus)
    times_ms: List[float] = []
    first_digest: Optional[str] = None

    for run_idx in range(runs):
        rc, out, err, elapsed_ms = run_subprocess(cmd, env=env, timeout=timeout)
        if rc != 0:
            err_msg = err.decode("utf-8", "replace").strip()[:240]
            leak_note = " (Perceus RC leak rc=86)" if rc == 86 else ""
            return CoreRunMetrics(
                cores=cores,
                median_ms=None,
                runs_ms=times_ms,
                sha256=None,
                returncode=rc,
                error=f"exited with rc={rc}{leak_note} on run {run_idx + 1}/{runs}: {err_msg}",
            )
        digest = hashlib.sha256(out).hexdigest()
        if first_digest is None:
            first_digest = digest
        elif digest != first_digest:
            return CoreRunMetrics(
                cores=cores,
                median_ms=None,
                runs_ms=times_ms,
                sha256=digest,
                returncode=0,
                error=(
                    f"run-to-run nondeterminism at {cores}c "
                    f"(run 1 sha256={first_digest[:16]} vs run {run_idx + 1} sha256={digest[:16]})"
                ),
            )
        times_ms.append(round(elapsed_ms, 3))

    return CoreRunMetrics(
        cores=cores,
        median_ms=round(statistics.median(times_ms), 3),
        runs_ms=times_ms,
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
) -> BenchmarkResult:
    c_bin = work_dir / f"bench_{idx}_c"
    z_obj = work_dir / f"bench_{idx}_z.o"
    z_bin = work_dir / f"bench_{idx}_z"

    failures: List[str] = []
    c_runs: Dict[int, CoreRunMetrics] = {}
    zed_runs: Dict[int, CoreRunMetrics] = {}
    ratios: Dict[int, Optional[float]] = {k: None for k in cores_list}

    c_ok, c_comp_ms, c_uses_omp, c_err = compile_c_reference(cc_bin, pair, c_bin, timeout=timeout)
    if not c_ok:
        failures.append(c_err)

    z_ok, z_comp_ms, z_err = toolchain.compile_zed(pair, z_obj, z_bin)
    if not z_ok:
        failures.append(z_err)

    if c_ok and z_ok:
        for k in cores_list:
            c_m = run_binary_for_cores(c_bin, pair.run_args, k, runs, taskset_bin, avail_cpus, timeout)
            z_m = run_binary_for_cores(z_bin, pair.run_args, k, runs, taskset_bin, avail_cpus, timeout)
            c_runs[k] = c_m
            zed_runs[k] = z_m

            if c_m.error:
                failures.append(f"C@{k}c {c_m.error}")
            if z_m.error:
                failures.append(f"Zed@{k}c {z_m.error}")

            if c_m.median_ms is not None and z_m.median_ms is not None and c_m.median_ms > 0:
                ratios[k] = round(z_m.median_ms / c_m.median_ms, 3)

            if c_m.sha256 is not None and z_m.sha256 is not None and c_m.sha256 != z_m.sha256:
                failures.append(
                    f"output mismatch at {k}c: sha256(Zed@{k}c)={z_m.sha256[:16]} != sha256(C@{k}c)={c_m.sha256[:16]}"
                )

        # Multicore determinism check across all core counts for Zed (and C)
        zed_digests = [(k, zed_runs[k].sha256) for k in cores_list if zed_runs[k].sha256 is not None]
        if len(zed_digests) > 1:
            ref_k, ref_d = zed_digests[0]
            for k, d in zed_digests[1:]:
                if d != ref_d:
                    failures.append(
                        f"Zed multicore nondeterminism: sha256(Zed@{ref_k}c)={ref_d[:16]} != sha256(Zed@{k}c)={d[:16]}"
                    )

        c_digests = [(k, c_runs[k].sha256) for k in cores_list if c_runs[k].sha256 is not None]
        if len(c_digests) > 1:
            ref_k, ref_d = c_digests[0]
            for k, d in c_digests[1:]:
                if d != ref_d:
                    failures.append(
                        f"C multicore nondeterminism: sha256(C@{ref_k}c)={ref_d[:16]} != sha256(C@{k}c)={d[:16]}"
                    )

    bit_identical = (
        len(failures) == 0
        and len(c_runs) == len(cores_list)
        and len(zed_runs) == len(cores_list)
        and all(
            c_runs[k].sha256 is not None and c_runs[k].sha256 == zed_runs[k].sha256
            for k in cores_list
        )
        and len({zed_runs[k].sha256 for k in cores_list}) == 1
    )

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
        status="PASS" if (not failures and bit_identical) else "FAIL",
        bit_identical=bit_identical,
        failure_reasons=failures,
        c_compile_ms=round(c_comp_ms, 2),
        zed_compile_ms=round(z_comp_ms, 2),
        c_uses_omp=c_uses_omp,
        runtime_mode=toolchain.runtime_mode,
        c_runs=c_runs,
        zed_runs=zed_runs,
        ratios=ratios,
    )


def _fmt_ms_series(runs_map: Dict[int, CoreRunMetrics], cores_list: Sequence[int]) -> str:
    vals = []
    for k in cores_list:
        m = runs_map.get(k)
        vals.append(f"{m.median_ms:.2f}" if (m and m.median_ms is not None) else "-")
    return "/".join(vals)


def _fmt_ratio_series(ratios: Dict[int, Optional[float]], cores_list: Sequence[int]) -> str:
    vals = []
    for k in cores_list:
        r = ratios.get(k)
        vals.append(f"{r:.2f}x" if r is not None else "-")
    return "/".join(vals)


def format_summary_table(results: Sequence[BenchmarkResult], cores_list: Sequence[int]) -> str:
    cores_hdr = "/".join(f"{k}c" for k in cores_list)
    headers = (
        "benchmark",
        f"C {cores_hdr} (ms)",
        f"Zed {cores_hdr} (ms)",
        f"ratio {cores_hdr}",
        "bit-identical",
    )
    rows: List[Tuple[str, str, str, str, str]] = []
    for r in results:
        rows.append(
            (
                r.name,
                _fmt_ms_series(r.c_runs, cores_list),
                _fmt_ms_series(r.zed_runs, cores_list),
                _fmt_ratio_series(r.ratios, cores_list),
                "PASS" if r.bit_identical and r.status == "PASS" else "FAIL",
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
) -> Dict[str, object]:
    passed = sum(1 for r in results if r.status == "PASS")
    failed = len(results) - passed
    items = []
    for r in results:
        items.append(
            {
                "benchmark": r.name,
                "status": r.status,
                "bit_identical": r.bit_identical,
                "failure_reasons": r.failure_reasons,
                "c_src": r.c_src,
                "zed_src": r.zed_src,
                "c_uses_omp": r.c_uses_omp,
                "c_compile_ms": r.c_compile_ms,
                "zed_compile_ms": r.zed_compile_ms,
                "runtime_mode": r.runtime_mode,
                "c_runs": {
                    str(k): dataclasses.asdict(r.c_runs[k]) for k in cores_list if k in r.c_runs
                },
                "zed_runs": {
                    str(k): dataclasses.asdict(r.zed_runs[k]) for k in cores_list if k in r.zed_runs
                },
                "ratios_zed_over_c": {str(k): r.ratios.get(k) for k in cores_list},
                "sha256": {
                    "c": {str(k): r.c_runs[k].sha256 for k in cores_list if k in r.c_runs},
                    "zed": {str(k): r.zed_runs[k].sha256 for k in cores_list if k in r.zed_runs},
                },
            }
        )
    return {
        "schema_version": 1,
        "compiler": str(compiler),
        "cc": cc_bin,
        "runtime_mode": runtime_mode,
        "cores": list(cores_list),
        "runs_per_core": runs,
        "total": len(results),
        "passed": passed,
        "failed": failed,
        "benchmarks": items,
    }


def format_markdown_report(
    results: Sequence[BenchmarkResult],
    cores_list: Sequence[int],
    runs: int,
    compiler: Path,
    cc_bin: str,
    runtime_mode: str,
) -> str:
    passed = sum(1 for r in results if r.status == "PASS")
    failed = len(results) - passed
    cores_hdr = "/".join(f"{k}c" for k in cores_list)
    lines = [
        "# Pre-v0.9.1 C vs Zed Multicore Bit-Identical Parity Report",
        "",
        f"- **Compiler:** `{compiler}`",
        f"- **C Reference Compiler:** `{cc_bin} -O3 -ffp-contract=off`",
        f"- **Runtime Mode:** `{runtime_mode}`",
        f"- **Core Matrix:** `{','.join(str(k) for k in cores_list)}` ({runs} runs/core, median ms)",
        f"- **Summary:** **{passed}/{len(results)} PASS** (`{failed}` failed)",
        "",
        f"| Benchmark | C {cores_hdr} (ms) | Zed {cores_hdr} (ms) | Ratio Zed/C ({cores_hdr}) | Bit-Identical | SHA-256 Digest |",
        "|---|---:|---:|---:|:---:|---|",
    ]
    for r in results:
        first_k = cores_list[0]
        z_sha = r.zed_runs[first_k].sha256 if first_k in r.zed_runs and r.zed_runs[first_k].sha256 else "-"
        c_sha = r.c_runs[first_k].sha256 if first_k in r.c_runs and r.c_runs[first_k].sha256 else "-"
        if r.bit_identical and z_sha != "-":
            sha_cell = f"`{z_sha}`"
        elif z_sha != "-" or c_sha != "-":
            sha_cell = f"C:`{c_sha[:16]}` Zed:`{z_sha[:16]}`"
        else:
            sha_cell = "-"
        status_cell = "PASS" if r.status == "PASS" and r.bit_identical else "FAIL"
        lines.append(
            f"| `{r.name}` | {_fmt_ms_series(r.c_runs, cores_list)} | "
            f"{_fmt_ms_series(r.zed_runs, cores_list)} | "
            f"{_fmt_ratio_series(r.ratios, cores_list)} | {status_cell} | {sha_cell} |"
        )

    failed_results = [r for r in results if r.status != "PASS"]
    if failed_results:
        lines.extend(["", "## Failures", ""])
        for r in failed_results:
            lines.append(f"- `{r.name}`: {'; '.join(r.failure_reasons)}")

    lines.append("")
    return "\n".join(lines)


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Pre-v0.9.1 All-Benchmarks-vs-C Bit-Identical & 1/2/4/8-Core Runtime Parity Harness"
    )
    parser.add_argument(
        "--compiler",
        default=resolve_default_compiler(),
        help="Path to Zed compiler (default: zedc on PATH or /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--cores",
        default="1,2,4,8",
        help="Comma-separated core counts to test (default: 1,2,4,8)",
    )
    parser.add_argument(
        "--runs",
        type=int,
        default=3,
        help="Number of timed runs per core count for median calculation (default: 3)",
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
        help="Use pure-Zed runtime archive when available, or auto-detect rt_shim.o during bootstrap",
    )
    parser.add_argument(
        "--rt-archive",
        default=None,
        help="Explicit path to pure-Zed runtime archive (e.g. libzed_rt_pure.a)",
    )
    parser.add_argument(
        "--rt-shim",
        default=None,
        help="Explicit path to rt_shim.o or rt_shim.c",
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
        help="Per-command timeout in seconds (default: 120)",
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
    if args.limit is not None and args.limit < 1:
        print("error: --limit must be >= 1", file=sys.stderr)
        return 2

    try:
        cores_list = parse_cores(args.cores)
    except ValueError as exc:
        print(f"error: invalid --cores: {exc}", file=sys.stderr)
        return 2

    repo_root = default_repo_root()
    primary_bench_dir = Path(args.bench_dir) if args.bench_dir else (repo_root / "benchmarks")
    search_roots = [primary_bench_dir] + [Path(d) for d in args.extra_bench_dir]

    try:
        pairs = discover_benchmarks(search_roots, name_filter=args.filter_regex, limit=args.limit)
    except re.error as exc:
        print(f"error: invalid --filter regex: {exc}", file=sys.stderr)
        return 2

    if not pairs:
        print(
            f"error: fail-closed: discovered 0 C-vs-Zed benchmark pairs under {[str(p) for p in search_roots]}",
            file=sys.stderr,
        )
        return 1

    compiler_path = Path(args.compiler)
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
            rt_shim=Path(args.rt_shim) if args.rt_shim else None,
            timeout=args.timeout,
        )
        try:
            toolchain.prepare()
        except RuntimeError as exc:
            print(f"error: fail-closed: {exc}", file=sys.stderr)
            return 1

        results: List[BenchmarkResult] = []
        for idx, pair in enumerate(pairs):
            res = evaluate_benchmark(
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
            )
            results.append(res)

    print(format_summary_table(results, cores_list))
    failures = [r for r in results if r.status != "PASS"]
    print(
        f"\nSUMMARY: {len(results) - len(failures)}/{len(results)} PASS, "
        f"{len(failures)} FAIL (cores={','.join(str(c) for c in cores_list)}, "
        f"runs={args.runs}, runtime_mode={toolchain.runtime_mode})"
    )
    for r in failures:
        print(f"  FAIL [{r.name}]: {'; '.join(r.failure_reasons)}", file=sys.stderr)

    if args.json_out:
        json_path = Path(args.json_out)
        json_path.parent.mkdir(parents=True, exist_ok=True)
        payload = build_json_payload(results, cores_list, args.runs, compiler_path, args.cc, toolchain.runtime_mode)
        json_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    if args.md_out:
        md_path = Path(args.md_out)
        md_path.parent.mkdir(parents=True, exist_ok=True)
        md_text = format_markdown_report(results, cores_list, args.runs, compiler_path, args.cc, toolchain.runtime_mode)
        md_path.write_text(md_text, encoding="utf-8")

    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
