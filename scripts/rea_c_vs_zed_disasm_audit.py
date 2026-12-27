#!/usr/bin/env python3
"""Track 2: Bottom-Up C99-vs-Zed Disassembly + Core-0 PMU Instruction-Class Diff Auditor.

Compiles paired C99 and pure-Zed benchmarks from `benchmarks/c_vs_zed/`, executes both
under `taskset -c 0 perf stat -e instructions:u,cycles:u,branches:u,branch-misses:u`
while verifying stdout/exit bit-exact parity, disassembles hot Zed & C functions, and
computes an automated Waste Taxonomy Histogram:
  - rc_calls      (`s1_rc_dup*`, `s1_rc_drop*`)
  - bigint_calls  (`s1_int_*_slow`, `s1_bi_*`)
  - bounds_checks (`s1_arr_get*`, `s1_arr_set*`, `s1_bounds*`)
  - alloc_calls   (`s1_arr_new*`, `s1_box_*`, `malloc`, ...)
  - stack_spills  (`[rbp-...]`, `[rsp+...]` load/store density)
  - simd_ops      (`ymm` AVX2 / `xmm` SSE / scalar `sd` ratio)
  - div_insns     (`idiv`/`div` vs branchless `imul`)
  - code_bytes    (`Zed .text` vs `C .text` ratio)

Ranks all audited benchmarks worst-to-best by `Zed/C` retired instructions and writes
`$OUT_DIR/rea_waste_report.md` + `$OUT_DIR/rea_waste_report.json` (NEVER inside git repo).
"""

from __future__ import annotations

import argparse
import collections
import datetime as dt
import hashlib
import json
import os
import re
import shlex
import shutil
import statistics
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Helpers: repo detection, safety guards, shell execution
# ---------------------------------------------------------------------------

def detect_repo_root() -> Path:
    script_dir = Path(__file__).resolve().parent
    try:
        out = subprocess.check_output(
            ["git", "-C", str(script_dir.parent), "rev-parse", "--show-toplevel"],
            stderr=subprocess.DEVNULL,
            text=True,
        ).strip()
        if out:
            return Path(out).resolve()
    except Exception:
        pass
    return script_dir.parent.resolve()


def ensure_outside_repo(out_dir: Path, repo_root: Path) -> Path:
    out_real = Path(os.path.realpath(str(out_dir)))
    repo_real = Path(os.path.realpath(str(repo_root)))
    if out_real == repo_real or str(out_real).startswith(str(repo_real) + os.sep):
        raise SystemExit(
            f"error: --out-dir ('{out_real}') must NOT be inside the git repository ('{repo_real}')"
        )
    return out_real


def run_cmd(
    cmd: Sequence[str],
    *,
    timeout: int = 120,
    env: Optional[Dict[str, str]] = None,
    cwd: Optional[Path] = None,
) -> subprocess.CompletedProcess:
    return subprocess.run(
        list(cmd),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
        env=env,
        cwd=str(cwd) if cwd else None,
        check=False,
    )


def slugify(key: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "__", key).strip("_") or "bench"


def safe_ratio(num: Optional[float], den: Optional[float], digits: int = 3) -> Optional[float]:
    if num is None or den is None or den == 0:
        return None
    return round(num / den, digits)


def fmt_int(v: Optional[int]) -> str:
    return f"{v:,}" if isinstance(v, int) else "n/a"


def fmt_float(v: Optional[float], digits: int = 2, suffix: str = "") -> str:
    if isinstance(v, (int, float)):
        return f"{v:.{digits}f}{suffix}"
    return "n/a"


# ---------------------------------------------------------------------------
# Benchmark discovery (`benchmarks/c_vs_zed/`)
# ---------------------------------------------------------------------------

class BenchSpec:
    def __init__(
        self,
        key: str,
        c_src: Path,
        zed_src: Path,
        conf_path: Optional[Path],
    ) -> None:
        self.key = key
        self.slug = slugify(key)
        self.c_src = c_src
        self.zed_src = zed_src
        self.conf_path = conf_path
        self.scale_1x = "1"
        self.scale_8x = "8"
        self.extra_cflags: List[str] = []
        self.complexity = "O(n)"
        self._load_conf()

    def _load_conf(self) -> None:
        if not self.conf_path or not self.conf_path.is_file():
            return
        for raw in self.conf_path.read_text(errors="replace").splitlines():
            line = raw.split("#", 1)[0].strip()
            if not line or "=" not in line:
                continue
            k, v = line.split("=", 1)
            k = k.strip()
            v = v.strip().strip('"').strip("'")
            if k == "SCALE_1X" and v:
                self.scale_1x = v
            elif k == "SCALE_8X" and v:
                self.scale_8x = v
            elif k == "EXTRA_CFLAGS" and v:
                self.extra_cflags = shlex.split(v)
            elif k == "COMPLEXITY" and v:
                self.complexity = v


def discover_benchmarks(bench_dir: Path) -> List[BenchSpec]:
    """Discover all paired (*.c + *.zed) benchmarks under benchmarks/c_vs_zed/."""
    found: List[BenchSpec] = []
    seen_keys: set[str] = set()

    def add_pair(key: str, c_src: Path, z_src: Path, conf: Optional[Path]) -> None:
        if key in seen_keys:
            return
        seen_keys.add(key)
        found.append(BenchSpec(key=key, c_src=c_src, zed_src=z_src, conf_path=conf))

    if not bench_dir.is_dir():
        return found

    # Layout A: subdirectories (single-bench subdir or multi-bench category subdir)
    for entry in sorted(bench_dir.iterdir()):
        if entry.name.startswith(".") or not entry.is_dir():
            continue
        bdir = entry.name

        c_src: Optional[Path] = None
        for cand in (entry / f"{bdir}.c", entry / "c" / "main.c", entry / "main.c"):
            if cand.is_file():
                c_src = cand
                break
        z_src: Optional[Path] = None
        for cand in (entry / f"{bdir}.zed", entry / "zed" / "main.zed", entry / "main.zed"):
            if cand.is_file():
                z_src = cand
                break

        if c_src and z_src:
            conf = next(
                (p for p in (entry / "scale.conf", entry / "bench.conf", entry / f"{bdir}.conf") if p.is_file()),
                None,
            )
            add_pair(bdir, c_src, z_src, conf)
            continue

        # Category dir containing multiple <stem>.c + <stem>.zed pairs, OR single mismatched *.c + *.zed
        c_files = sorted(p for p in entry.iterdir() if p.is_file() and p.suffix == ".c" and not p.name.startswith(".") and p.stem != "zed_entry")
        z_files = sorted(p for p in entry.iterdir() if p.is_file() and p.suffix == ".zed" and not p.name.startswith("."))

        paired_any = False
        for cf in c_files:
            zf = entry / f"{cf.stem}.zed"
            if zf.is_file():
                conf = next(
                    (p for p in (entry / f"{cf.stem}.conf", entry / "scale.conf", entry / "bench.conf") if p.is_file()),
                    None,
                )
                add_pair(f"{bdir}/{cf.stem}", cf, zf, conf)
                paired_any = True

        if not paired_any and len(c_files) == 1 and len(z_files) == 1:
            conf = next(
                (p for p in (entry / "scale.conf", entry / "bench.conf", entry / f"{bdir}.conf") if p.is_file()),
                None,
            )
            add_pair(bdir, c_files[0], z_files[0], conf)

    # Layout B: flat paired <stem>.c + <stem>.zed directly in bench_dir
    for cf in sorted(bench_dir.iterdir()):
        if not cf.is_file() or cf.suffix != ".c" or cf.name.startswith("."):
            continue
        zf = bench_dir / f"{cf.stem}.zed"
        if zf.is_file():
            conf = bench_dir / f"{cf.stem}.conf"
            add_pair(cf.stem, cf, zf, conf if conf.is_file() else None)

    return found


def select_benchmarks(
    all_benches: List[BenchSpec],
    bench_dir: Path,
    benchmarks_arg: Optional[str],
    top_n: Optional[int],
) -> List[BenchSpec]:
    if not benchmarks_arg:
        limit = top_n if top_n is not None else 10
        return all_benches[:limit] if limit > 0 else all_benches

    tokens = [t.strip() for t in benchmarks_arg.split(",") if t.strip()]
    selected: List[BenchSpec] = []
    selected_keys: set[str] = set()

    by_key = {b.key: b for b in all_benches}
    by_stem: Dict[str, List[BenchSpec]] = collections.defaultdict(list)
    for b in all_benches:
        by_stem[b.c_src.stem].append(b)
        by_stem[b.c_src.parent.name].append(b)

    for tok in tokens:
        norm = tok.rstrip("/")
        if norm in by_key:
            b = by_key[norm]
            if b.key not in selected_keys:
                selected.append(b)
                selected_keys.add(b.key)
            continue

        # Support direct directory path containing *.c + *.zed
        p = Path(norm)
        if not p.is_absolute():
            cand_rel = bench_dir / norm
            if cand_rel.exists():
                p = cand_rel
        if p.is_dir():
            sub = discover_benchmarks(p.parent)
            matches = [b for b in sub if b.c_src.parent.resolve() == p.resolve()]
            if matches:
                for m in matches:
                    if m.key not in selected_keys:
                        selected.append(m)
                        selected_keys.add(m.key)
                continue

        # Match by stem / parent dir name
        cands = by_stem.get(Path(norm).name, [])
        if cands:
            for c in cands:
                if c.key not in selected_keys:
                    selected.append(c)
                    selected_keys.add(c.key)
            continue

        # Substring fallback
        substr_matches = [b for b in all_benches if norm in b.key]
        if substr_matches:
            for m in substr_matches:
                if m.key not in selected_keys:
                    selected.append(m)
                    selected_keys.add(m.key)
            continue

        raise SystemExit(f"error: benchmark '{tok}' not found in {bench_dir}")

    return selected


# ---------------------------------------------------------------------------
# Tooling detection & runtime shim compilation
# ---------------------------------------------------------------------------

def detect_disassembler(isa: str) -> Tuple[str, str]:
    """Return (tool_kind, tool_path) for the requested ISA."""
    if isa == "wasm32":
        p = shutil.which("wasm-objdump")
        if p:
            return ("wasm-objdump", p)
        raise SystemExit("error: --isa wasm32 requires 'wasm-objdump' (wabt) in PATH")

    p = shutil.which("llvm-objdump")
    if p:
        return ("llvm-objdump", p)
    p = shutil.which("objdump")
    if p:
        return ("objdump", p)
    raise SystemExit("error: neither 'llvm-objdump' nor 'objdump' found in PATH")


def detect_cross_cc(isa: str) -> Optional[List[str]]:
    if isa == "x86_64":
        cc = shutil.which("gcc") or shutil.which("clang")
        return [cc] if cc else None
    if isa == "aarch64":
        if shutil.which("aarch64-linux-gnu-gcc"):
            return ["aarch64-linux-gnu-gcc"]
        if shutil.which("zig"):
            return ["zig", "cc", "-target", "aarch64-linux-gnu"]
        if shutil.which("clang"):
            return ["clang", "--target=aarch64-linux-gnu"]
        return None
    if isa == "riscv64":
        if shutil.which("riscv64-linux-gnu-gcc"):
            return ["riscv64-linux-gnu-gcc"]
        if shutil.which("zig"):
            return ["zig", "cc", "-target", "riscv64-linux-gnu"]
        if shutil.which("clang"):
            return ["clang", "--target=riscv64-linux-gnu"]
        return None
    if isa == "wasm32":
        if shutil.which("emcc"):
            return ["emcc"]
        if shutil.which("clang"):
            return ["clang", "--target=wasm32-wasi"]
        return None
    return None


def prepare_support_objs(
    work_dir: Path,
    repo_root: Path,
    rt_obj_arg: Optional[str],
    main_obj_arg: Optional[str],
    rt_shim_c: Optional[Path],
    isa: str,
    *,
    zedc: Optional[Path] = None,
    pure_rt_archive_arg: Optional[str] = None,
    pure_start_obj_arg: Optional[str] = None,
    ld_arg: Optional[str] = None,
    legacy_c_shim: bool = False,
) -> Tuple[Optional[Path], Optional[Path], bool, Optional[str]]:
    """Return (rt_or_archive, main_or_start, use_pure_rt, ld_bin) for linking Zed ELF objects."""
    if isa == "wasm32":
        return (None, None, False, None)

    rt_obj: Optional[Path] = Path(rt_obj_arg).resolve() if rt_obj_arg else None
    main_obj: Optional[Path] = Path(main_obj_arg).resolve() if main_obj_arg else None

    if rt_obj and not rt_obj.is_file():
        raise SystemExit(f"error: --rt-obj not found: {rt_obj}")
    if main_obj and not main_obj.is_file():
        raise SystemExit(f"error: --main-obj not found: {main_obj}")

    if isa != "x86_64":
        # For cross-ISA targets, only link if user provided cross rt/main objs
        return (rt_obj, main_obj, False, None)

    use_legacy = legacy_c_shim or (rt_obj is not None) or (main_obj is not None)
    if not use_legacy:
        ld_bin = ld_arg or os.environ.get("ZED_LD") or shutil.which("ld.lld") or shutil.which("ld")
        if not ld_bin:
            raise SystemExit("error: no pure static ELF linker (ld.lld or ld) found on PATH")
        ar_p: Optional[Path] = (
            Path(pure_rt_archive_arg).expanduser().resolve()
            if pure_rt_archive_arg
            else (Path(os.environ["ZED_RT_PURE_ARCHIVE"]).expanduser().resolve() if os.environ.get("ZED_RT_PURE_ARCHIVE") else None)
        )
        st_p: Optional[Path] = (
            Path(pure_start_obj_arg).expanduser().resolve()
            if pure_start_obj_arg
            else (Path(os.environ["ZED_START_OBJ"]).expanduser().resolve() if os.environ.get("ZED_START_OBJ") else None)
        )
        if ar_p is None and st_p is None and zedc is not None:
            sib = zedc.parent.parent / "lib" / "zed" / "rt"
            if (sib / "libzed_rt_pure.a").is_file() and (sib / "zed_start.o").is_file():
                ar_p = sib / "libzed_rt_pure.a"
                st_p = sib / "zed_start.o"
        elif ar_p is not None and st_p is None:
            st_p = ar_p.parent / "zed_start.o"
        elif ar_p is None and st_p is not None:
            ar_p = st_p.parent / "libzed_rt_pure.a"
        if ar_p is None or st_p is None:
            if zedc is None:
                raise SystemExit("error: zedc compiler path required to stage pure-Zed runtime")
            stage_dir = work_dir / "pure_rt_stage"
            release_sh = repo_root / "scripts" / "build_pure_zed_release.sh"
            res = run_cmd(
                ["bash", str(release_sh), "stage-pure-rt", "--stage-dir", str(stage_dir), "--compiler", str(zedc)],
                timeout=300,
            )
            if res.returncode != 0:
                raise SystemExit(
                    f"error: failed to stage pure-Zed runtime:\n{res.stderr.decode(errors='replace')}"
                )
            ar_p = stage_dir / "lib" / "zed" / "rt" / "libzed_rt_pure.a"
            st_p = stage_dir / "lib" / "zed" / "rt" / "zed_start.o"
        if not ar_p.is_file() or not st_p.is_file():
            raise SystemExit(f"error: pure-Zed runtime files missing: archive={ar_p} start={st_p}")
        return (ar_p, st_p, True, ld_bin)

    cc = shutil.which("gcc") or shutil.which("clang")
    if not cc:
        raise SystemExit("error: 'gcc' or 'clang' required to compile x86_64 binaries")

    if rt_obj is None:
        if rt_shim_c is None or not rt_shim_c.is_file():
            raise SystemExit(
                f"error: legacy rt_shim.c not found at {rt_shim_c}; omit --legacy-c-shim to use default pure-Zed libzed_rt_pure.a + zed_start.o"
            )
        rt_obj = work_dir / "rt_shim.o"
        res = run_cmd([
            cc, "-O3", "-march=native", "-g0", "-fno-strict-aliasing", "-fno-omit-frame-pointer",
            "-c", str(rt_shim_c), "-o", str(rt_obj),
        ], timeout=120)
        if res.returncode != 0:
            raise SystemExit(
                f"error: failed to compile rt_shim.c:\n{res.stderr.decode(errors='replace')}"
            )

    if main_obj is None:
        main_c = work_dir / "main_shim.c"
        main_c.write_text(
            "#include <stdint.h>\n"
            "extern void s1_init_argv(int argc, char **argv);\n"
            "extern int64_t zed_main(int64_t m);\n"
            "int main(int argc, char **argv) {\n"
            "    s1_init_argv(argc, argv);\n"
            "    return (int)zed_main(0);\n"
            "}\n"
        )
        main_obj = work_dir / "main_shim.o"
        res = run_cmd([
            cc, "-O2", "-g0", "-fno-strict-aliasing", "-c", str(main_c), "-o", str(main_obj),
        ], timeout=60)
        if res.returncode != 0:
            raise SystemExit(
                f"error: failed to compile main_shim.c:\n{res.stderr.decode(errors='replace')}"
            )

    return (rt_obj, main_obj, False, None)


# ---------------------------------------------------------------------------
# Compilation per ISA (C99 & Zed)
# ---------------------------------------------------------------------------

def compile_zed_for_isa(
    zedc: Path,
    zed_src: Path,
    out_artifact: Path,
    isa: str,
    timeout: int,
) -> Tuple[bool, str, str]:
    """Emit Zed object (or .wasm) for the target ISA. Returns (ok, cmd_used, stderr_text)."""
    if isa == "x86_64":
        candidates = [[str(zedc), "emit-obj", str(zed_src), str(out_artifact)]]
    elif isa == "aarch64":
        candidates = [
            [str(zedc), "emit-arm64", str(zed_src), str(out_artifact)],
            [str(zedc), "emit-obj", "--target=aarch64-linux", str(zed_src), str(out_artifact)],
            [str(zedc), "build", "--target", "aarch64-linux", str(zed_src), "-o", str(out_artifact)],
        ]
    elif isa == "riscv64":
        candidates = [
            [str(zedc), "emit-riscv64", str(zed_src), str(out_artifact)],
            [str(zedc), "emit-obj", "--target=riscv64-linux", str(zed_src), str(out_artifact)],
            [str(zedc), "build", "--target", "riscv64-linux", str(zed_src), "-o", str(out_artifact)],
        ]
    elif isa == "wasm32":
        candidates = [
            [str(zedc), "emit-wasm", str(zed_src), str(out_artifact)],
            [str(zedc), "emit-obj", "--target=wasm32-wasi", str(zed_src), str(out_artifact)],
            [str(zedc), "build", "--target", "wasm32-wasi", str(zed_src), "-o", str(out_artifact)],
        ]
    else:
        return (False, "", f"unsupported ISA: {isa}")

    errs: List[str] = []
    for cmd in candidates:
        if out_artifact.exists():
            out_artifact.unlink()
        res = run_cmd(cmd, timeout=timeout)
        if res.returncode == 0 and out_artifact.is_file() and out_artifact.stat().st_size > 0:
            return (True, " ".join(cmd), res.stderr.decode(errors="replace"))
        msg = (res.stderr.decode(errors="replace") + "\n" + res.stdout.decode(errors="replace")).strip()
        errs.append(f"$ {' '.join(cmd)} (rc={res.returncode}): {msg[:300]}")
    return (False, " ".join(candidates[0]), "\n".join(errs))


def compile_c_for_isa(
    bench: BenchSpec,
    c_obj: Path,
    c_bin: Path,
    isa: str,
    timeout: int,
) -> Tuple[bool, bool, str]:
    """Compile C99 object (and executable on x86_64). Returns (obj_ok, bin_ok, err_msg)."""
    if isa == "x86_64":
        cc = shutil.which("gcc") or shutil.which("clang")
        if not cc:
            return (False, False, "gcc/clang not found")
        base_flags = ["-std=c99", "-O3", "-ffp-contract=off", "-march=native", "-fno-omit-frame-pointer"]
        base_flags.extend(bench.extra_cflags)
        r_obj = run_cmd([cc, *base_flags, "-c", str(bench.c_src), "-o", str(c_obj)], timeout=timeout)
        if r_obj.returncode != 0 or not c_obj.is_file():
            return (False, False, r_obj.stderr.decode(errors="replace"))
        r_bin = run_cmd([cc, *base_flags, str(c_obj), "-o", str(c_bin), "-lm"], timeout=timeout)
        if r_bin.returncode != 0 or not c_bin.is_file():
            return (True, False, r_bin.stderr.decode(errors="replace"))
        return (True, True, "")

    # Cross-ISA object compilation (best-effort)
    cross_cc = detect_cross_cc(isa)
    if not cross_cc:
        return (False, False, f"no C99 cross-compiler found for {isa}")
    flags = ["-std=c99", "-O3", "-ffp-contract=off", *bench.extra_cflags]
    if isa == "wasm32":
        r = run_cmd([*cross_cc, *flags, str(bench.c_src), "-o", str(c_obj), "-lm"], timeout=timeout)
    else:
        r = run_cmd([*cross_cc, *flags, "-c", str(bench.c_src), "-o", str(c_obj)], timeout=timeout)
    if r.returncode != 0 or not c_obj.is_file():
        return (False, False, r.stderr.decode(errors="replace"))
    return (True, False, "")


# ---------------------------------------------------------------------------
# Core-0 PMU execution, parity verification & perf record hotspot discovery
# ---------------------------------------------------------------------------

def probe_perf_pmu(pin_core: int) -> Tuple[bool, bool]:
    """Return (have_perf_stat, have_perf_record)."""
    if not shutil.which("perf"):
        return (False, False)
    pin_cmd = ["taskset", "-c", str(pin_core)] if shutil.which("taskset") else []
    r = run_cmd([*pin_cmd, "perf", "stat", "-x,", "-e", "instructions:u,cycles:u,branches:u,branch-misses:u", "--", "/bin/true"], timeout=15)
    stat_ok = False
    if r.returncode == 0:
        out = r.stderr.decode(errors="replace")
        good = 0
        for line in out.splitlines():
            parts = line.split(",")
            if len(parts) >= 3 and re.match(r"^\d+$", parts[0].strip()):
                good += 1
        stat_ok = good >= 4
    rec_ok = False
    probe_data = Path(f"/tmp/.rea_perf_probe_{os.getpid()}.data")
    try:
        r2 = run_cmd([*pin_cmd, "perf", "record", "-e", "instructions:u", "-F", "999", "-o", str(probe_data), "--", "/bin/true"], timeout=15)
        rec_ok = r2.returncode == 0 and probe_data.is_file()
    finally:
        if probe_data.exists():
            probe_data.unlink()
    return (stat_ok, rec_ok)


def parse_perf_stat_csv(text: str) -> Dict[str, Optional[int]]:
    vals: Dict[str, Optional[int]] = {
        "instructions": None,
        "cycles": None,
        "branches": None,
        "branch_misses": None,
    }
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(",")
        if len(parts) < 3:
            continue
        val_s = parts[0].strip()
        ev = parts[2].strip()
        m_hyb = re.match(r"^[^/]+/([^/]+)/", ev)
        if m_hyb:
            ev = m_hyb.group(1)
        ev = ev.split(":")[0]
        if not re.match(r"^\d+$", val_s):
            continue
        cnt = int(val_s)
        if ev == "instructions":
            vals["instructions"] = cnt
        elif ev == "cycles":
            vals["cycles"] = cnt
        elif ev == "branches":
            vals["branches"] = cnt
        elif ev == "branch-misses":
            vals["branch_misses"] = cnt
    return vals


def measure_perf_stat(
    cmd: Sequence[str],
    *,
    pin_core: int,
    samples: int,
    timeout: int,
) -> Optional[Dict[str, Any]]:
    pin_cmd = ["taskset", "-c", str(pin_core)] if shutil.which("taskset") else []
    # 1 warmup run
    w = run_cmd([*pin_cmd, *cmd], timeout=timeout)
    if w.returncode != 0:
        return None

    series: Dict[str, List[int]] = {
        "instructions": [],
        "cycles": [],
        "branches": [],
        "branch_misses": [],
    }
    events = "instructions:u,cycles:u,branches:u,branch-misses:u"
    for _ in range(max(1, samples)):
        r = run_cmd([*pin_cmd, "perf", "stat", "-x,", "-e", events, "--", *cmd], timeout=timeout)
        if r.returncode != 0:
            return None
        parsed = parse_perf_stat_csv(r.stderr.decode(errors="replace"))
        for k in series:
            if parsed[k] is not None:
                series[k].append(int(parsed[k]))

    if not series["instructions"]:
        return None

    med = {k: (int(statistics.median(v)) if v else None) for k, v in series.items()}
    insns = med["instructions"]
    cycles = med["cycles"]
    branches = med["branches"]
    bmiss = med["branch_misses"]
    med["ipc"] = safe_ratio(insns, cycles, 3)
    med["branch_miss_pct"] = (
        round((bmiss * 100.0) / branches, 3)
        if (bmiss is not None and branches and branches > 0)
        else None
    )
    med["samples"] = len(series["instructions"])
    return med


def record_hot_functions(
    cmd: Sequence[str],
    perf_data: Path,
    *,
    pin_core: int,
    timeout: int,
    user_syms: Optional[set[str]] = None,
) -> List[Dict[str, Any]]:
    """Run perf record -e instructions:u -F 999 and return ranked hotspot functions."""
    if perf_data.exists():
        perf_data.unlink()
    pin_cmd = ["taskset", "-c", str(pin_core)] if shutil.which("taskset") else []
    r = run_cmd(
        [*pin_cmd, "perf", "record", "-e", "instructions:u", "-F", "999", "-o", str(perf_data), "--", *cmd],
        timeout=timeout,
    )
    if r.returncode != 0 or not perf_data.is_file():
        return []
    rep = run_cmd(
        ["perf", "report", "-i", str(perf_data), "--stdio", "--no-children", "--percent-limit", "0.5"],
        timeout=60,
    )
    if rep.returncode != 0:
        return []
    row_re = re.compile(r"^\s*([0-9]+\.[0-9]+)%\s+(\S+)\s+(\S+)\s+\[([^\]]+)\]\s+(.+?)\s*$")
    hot: List[Dict[str, Any]] = []
    for line in rep.stdout.decode(errors="replace").splitlines():
        m = row_re.match(line)
        if not m:
            continue
        pct = float(m.group(1))
        dso = m.group(3)
        dom = m.group(4)
        sym = m.group(5).strip()
        if dom == "k":
            continue
        hot.append({
            "symbol": sym,
            "pct_instructions": pct,
            "dso": dso,
            "in_user_obj": (sym in user_syms) if user_syms is not None else True,
        })
    return hot


# ---------------------------------------------------------------------------
# ELF / WASM section size, user symbols, disassembly & Waste Taxonomy Histogram
# ---------------------------------------------------------------------------

def get_text_code_bytes(artifact: Path, isa: str, disasm_kind: str, disasm_bin: str) -> Optional[int]:
    """Measure exact user .text / WASM Code section bytes."""
    if not artifact.is_file():
        return None
    if isa == "wasm32":
        r = run_cmd([disasm_bin, "-h", str(artifact)], timeout=30)
        if r.returncode != 0:
            return None
        # Example: Code start=0x... end=0x... (size=0x00001234) count: 12
        for line in r.stdout.decode(errors="replace").splitlines():
            if line.strip().startswith("Code"):
                m = re.search(r"size=0x([0-9a-fA-F]+)", line)
                if m:
                    return int(m.group(1), 16)
        return None

    r = run_cmd([disasm_bin, "-h", str(artifact)], timeout=30)
    if r.returncode != 0:
        return None
    total = 0
    found = False
    lines = r.stdout.decode(errors="replace").splitlines()
    if disasm_kind == "llvm-objdump":
        # Format: "  1 .text  00006d23 0000000000000000 TEXT"
        # Also sums .text.startup, .text.unlikely, etc. (GCC -O3 puts main in .text.startup!)
        sec_re = re.compile(r"^\s*\d+\s+(\S+)\s+([0-9a-fA-F]+)\s+[0-9a-fA-F]+\s+(.*)$")
        for line in lines:
            m = sec_re.match(line)
            if m:
                name, sz_hex, flags = m.group(1), m.group(2), m.group(3)
                if "TEXT" in flags.split() or name == ".text" or name.startswith(".text."):
                    if not name.startswith(".rela."):
                        total += int(sz_hex, 16)
                        found = True
    else:
        # GNU objdump -h: two lines per section; line 1 has idx name size ..., line 2 has flags (CODE)
        sec_re = re.compile(r"^\s*\d+\s+(\S+)\s+([0-9a-fA-F]+)\s+")
        i = 0
        while i < len(lines):
            m = sec_re.match(lines[i])
            if m:
                name, sz_hex = m.group(1), m.group(2)
                flags_line = lines[i + 1] if i + 1 < len(lines) else ""
                if "CODE" in flags_line or name == ".text" or name.startswith(".text."):
                    if not name.startswith(".rela."):
                        total += int(sz_hex, 16)
                        found = True
                i += 2
            else:
                i += 1
    return total if found else None


def get_defined_text_symbols(obj_path: Path, disasm_kind: str, disasm_bin: str) -> set[str]:
    """Return all defined function/text symbol names in a relocatable .o file."""
    syms: set[str] = set()
    if not obj_path.is_file():
        return syms

    nm = shutil.which("nm")
    if nm:
        r = run_cmd([nm, "--defined-only", str(obj_path)], timeout=30)
        if r.returncode == 0:
            for line in r.stdout.decode(errors="replace").splitlines():
                parts = line.split()
                if len(parts) >= 3 and parts[1] in ("T", "t", "W", "w"):
                    sym = parts[2]
                    if not sym.startswith("."):
                        syms.add(sym)
            if syms:
                return syms

    # Fallback: objdump --syms
    r = run_cmd([disasm_bin, "--syms" if disasm_kind == "llvm-objdump" else "-t", str(obj_path)], timeout=30)
    if r.returncode == 0:
        for line in r.stdout.decode(errors="replace").splitlines():
            if ".text" in line:
                parts = line.split()
                if parts:
                    cand = parts[-1]
                    if cand and not cand.startswith("."):
                        syms.add(cand)
    return syms


# Waste Taxonomy regexes
RE_RC_CALL = re.compile(r"^(s1_rc_dup\w*|s1_rc_drop\w*)$")
RE_RC_INT_CALL = re.compile(r"^(s1_int_dup\w*|s1_int_drop\w*)$")
RE_BIGINT_CALL = re.compile(r"^(s1_int_\w*_slow|s1_bi_\w*)$")
RE_BIGINT_AUX_CALL = re.compile(r"^s1_int_(bitand|bitor|bitxor|shl|shr|pow|from_lit_str)$")
RE_BOUNDS_CALL = re.compile(r"^(s1_arr_get\w*|s1_arr_set\w*|s1_bounds\w*)$")
RE_ALLOC_CALL = re.compile(
    r"^(s1_arr_new\w*|s1_arr_from_words\w*|s1_box_\w*|s1_heap_alloc\w*|zed_s1_alloc|malloc|calloc|realloc|aligned_alloc)$"
)

# x86_64 Intel & AT&T patterns
RE_X64_STACK_INTEL = re.compile(r"\[\s*(rbp\s*-\s*(?:0x[0-9a-fA-F]+|\d+)|rsp(?:\s*\+\s*(?:0x[0-9a-fA-F]+|\d+))?)\s*\]")
RE_X64_STACK_ATT = re.compile(r"(?:-0x[0-9a-fA-F]+|-\d+)\(%rbp\)|(?:0x[0-9a-fA-F]+|\d+)?\(%rsp\)")
RE_X64_YMM = re.compile(r"\b[yz]mm\d+\b")
RE_X64_XMM = re.compile(r"\bxmm\d+\b")
RE_X64_SCALAR_FP = re.compile(r"^v?[a-z0-9_]*(?:sd|ss)$")
RE_X64_INT_DIV = re.compile(r"^i?div[lqwb]?$")
RE_X64_FP_DIV = re.compile(r"^v?div(?:sd|ss|pd|ps)$")
RE_X64_IMUL = re.compile(r"^i?mul[lqwb]?$")

# AArch64 patterns
RE_ARM64_STACK = re.compile(r"\[\s*(?:sp|x29)\s*(?:,\s*#-?(?:0x[0-9a-fA-F]+|\d+))?\s*\]")
RE_ARM64_VEC = re.compile(r"\bv\d+\.(?:2d|4s|2s|4h|8h|16b|8b)\b")
RE_ARM64_SCALAR_FP = re.compile(r"\b[ds]\d+\b")
RE_ARM64_DIV = re.compile(r"^[su]div$")
RE_ARM64_MUL = re.compile(r"^(?:mul|madd|msub|[su]mull|[su]mulh)$")

# RISC-V patterns
RE_RV64_STACK = re.compile(r"-?(?:0x[0-9a-fA-F]+|\d+)\((?:sp|s0|fp)\)")
RE_RV64_DIV = re.compile(r"^(?:div|divu|divw|divuw|rem|remu|remw|remuw)$")
RE_RV64_MUL = re.compile(r"^(?:mul|mulh|mulhu|mulhsu|mulw)$")


def empty_waste_bucket() -> Dict[str, Any]:
    return {
        "total_insns": 0,
        "rc_calls": 0,
        "bigint_calls": 0,
        "bounds_checks": 0,
        "alloc_calls": 0,
        "stack_spills": 0,
        "stack_spill_density_pct": 0.0,
        "simd_ops": {
            "avx2_ymm": 0,
            "sse_xmm_packed": 0,
            "scalar_sd_ss": 0,
            "vector_total": 0,
            "simd_share_pct": 0.0,
            "simd_to_scalar_ratio": 0.0,
        },
        "div_insns": {
            "div_count": 0,
            "imul_count": 0,
            "fp_div_count": 0,
        },
        "aux": {
            "rc_int_dup_drop": 0,
            "bigint_aux_calls": 0,
            "bigint_guard_loads": 0,
        },
        "symbol_breakdown": collections.Counter(),
    }


def finalize_waste_bucket(b: Dict[str, Any]) -> Dict[str, Any]:
    tot = max(1, b["total_insns"])
    b["stack_spill_density_pct"] = round((b["stack_spills"] * 100.0) / tot, 2)
    so = b["simd_ops"]
    so["vector_total"] = so["avx2_ymm"] + so["sse_xmm_packed"]
    fp_tot = so["vector_total"] + so["scalar_sd_ss"]
    so["simd_share_pct"] = round((so["vector_total"] * 100.0) / fp_tot, 2) if fp_tot > 0 else 0.0
    if so["scalar_sd_ss"] > 0:
        so["simd_to_scalar_ratio"] = round(so["vector_total"] / so["scalar_sd_ss"], 3)
    else:
        so["simd_to_scalar_ratio"] = float(so["vector_total"]) if so["vector_total"] > 0 else 0.0
    b["symbol_breakdown"] = dict(b["symbol_breakdown"].most_common(30))
    return b


def classify_call_target(target_sym: str, bucket: Dict[str, Any]) -> List[str]:
    tags: List[str] = []
    # Strip @plt or +0x... / -0x... suffixes
    sym = re.sub(r"(@plt|[+-]0x[0-9a-fA-F]+)$", "", target_sym).strip()
    if not sym:
        return tags
    if RE_RC_CALL.match(sym):
        bucket["rc_calls"] += 1
        bucket["symbol_breakdown"][sym] += 1
        tags.append(f"rc_call:{sym}")
    elif RE_RC_INT_CALL.match(sym):
        bucket["aux"]["rc_int_dup_drop"] += 1
        bucket["symbol_breakdown"][sym] += 1
        tags.append(f"rc_int:{sym}")
    if RE_BIGINT_CALL.match(sym):
        bucket["bigint_calls"] += 1
        bucket["symbol_breakdown"][sym] += 1
        tags.append(f"bigint_call:{sym}")
    elif RE_BIGINT_AUX_CALL.match(sym):
        bucket["aux"]["bigint_aux_calls"] += 1
        bucket["symbol_breakdown"][sym] += 1
        tags.append(f"bigint_aux:{sym}")
    if RE_BOUNDS_CALL.match(sym):
        bucket["bounds_checks"] += 1
        bucket["symbol_breakdown"][sym] += 1
        tags.append(f"bounds_check:{sym}")
    if RE_ALLOC_CALL.match(sym):
        bucket["alloc_calls"] += 1
        bucket["symbol_breakdown"][sym] += 1
        tags.append(f"alloc_call:{sym}")
    return tags


def parse_and_analyze_elf_disasm(
    disasm_text: str,
    isa: str,
    allowed_funcs: Optional[set[str]] = None,
) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]], Dict[str, List[str]]]:
    """Parse llvm-objdump/objdump disassembly into whole-artifact + per-function Waste Taxonomy."""
    fn_hdr_re = re.compile(r"^[0-9a-fA-F]+\s+<([^>]+)>:\s*$")
    # Instruction line: "  472960: 55   push rbp" or "  40: 48 89 e5  mov rbp, rsp"
    insn_re = re.compile(r"^\s*([0-9a-fA-F]+):\s+(?:[0-9a-fA-F]{2}(?:\s+[0-9a-fA-F]{2})*|[0-9a-fA-F]{4,8})\s+(\S+)(?:\s+(.*))?$")
    reloc_re = re.compile(r"^\s*[0-9a-fA-F]+:\s+R_\S+\s+(\S+)")
    call_target_re = re.compile(r"<([^>+]+)(?:\+0x[0-9a-fA-F]+)?>")

    total_bucket = empty_waste_bucket()
    per_func: Dict[str, Dict[str, Any]] = {}
    func_lines: Dict[str, List[str]] = {}

    cur_fn: Optional[str] = None
    cur_active = False
    last_was_call = False
    last_line_idx = -1

    for raw in disasm_text.splitlines():
        hm = fn_hdr_re.match(raw)
        if hm:
            fn_name = hm.group(1)
            cur_fn = fn_name
            if allowed_funcs is not None:
                cur_active = fn_name in allowed_funcs
            else:
                cur_active = not fn_name.startswith(".")
            if cur_active and fn_name not in per_func:
                per_func[fn_name] = empty_waste_bucket()
                func_lines[fn_name] = []
            last_was_call = False
            last_line_idx = -1
            continue

        if not cur_active or cur_fn is None:
            continue

        # Handle relocation line emitted under -r for unlinked .o files
        rm = reloc_re.match(raw)
        if rm:
            rel_sym = re.sub(r"[+-]0x[0-9a-fA-F]+$", "", rm.group(1))
            if rel_sym == "g_s1_bigint_active":
                per_func[cur_fn]["aux"]["bigint_guard_loads"] += 1
                total_bucket["aux"]["bigint_guard_loads"] += 1
            if last_was_call:
                tags_f = classify_call_target(rel_sym, per_func[cur_fn])
                classify_call_target(rel_sym, total_bucket)
                if tags_f and last_line_idx >= 0 and last_line_idx < len(func_lines[cur_fn]):
                    func_lines[cur_fn][last_line_idx] += f"  ; [WASTE: {', '.join(tags_f)}]"
            continue

        im = insn_re.match(raw)
        if not im:
            continue

        addr, mnem, ops = im.group(1), im.group(2).lower(), (im.group(3) or "").strip()
        # Strip inline comment for operand analysis, preserve full text for symbol target lookup
        ops_code = ops.split("#", 1)[0].strip()

        fb = per_func[cur_fn]
        fb["total_insns"] += 1
        total_bucket["total_insns"] += 1

        tags: List[str] = []

        if "g_s1_bigint_active" in ops:
            fb["aux"]["bigint_guard_loads"] += 1
            total_bucket["aux"]["bigint_guard_loads"] += 1

        # Call/branch target classification
        is_call = (
            (isa == "x86_64" and mnem in ("call", "callq", "jmp", "jmpq"))
            or (isa == "aarch64" and mnem in ("bl", "b"))
            or (isa == "riscv64" and mnem in ("call", "jal", "tail", "j"))
        )
        last_was_call = is_call
        if is_call:
            tm = call_target_re.search(ops)
            if tm:
                target_sym = tm.group(1)
                if target_sym != cur_fn:
                    tags.extend(classify_call_target(target_sym, fb))
                    classify_call_target(target_sym, total_bucket)

        # ISA-specific instruction classes
        if isa == "x86_64":
            # Stack spills: [rbp - ...] or [rsp + ...] load/store (exclude lea)
            if mnem != "lea" and (RE_X64_STACK_INTEL.search(ops_code) or RE_X64_STACK_ATT.search(ops_code)):
                fb["stack_spills"] += 1
                total_bucket["stack_spills"] += 1
                tags.append("stack_spill")

            # SIMD / FP classification
            if RE_X64_YMM.search(ops_code):
                fb["simd_ops"]["avx2_ymm"] += 1
                total_bucket["simd_ops"]["avx2_ymm"] += 1
            elif RE_X64_XMM.search(ops_code):
                if RE_X64_SCALAR_FP.match(mnem):
                    fb["simd_ops"]["scalar_sd_ss"] += 1
                    total_bucket["simd_ops"]["scalar_sd_ss"] += 1
                else:
                    fb["simd_ops"]["sse_xmm_packed"] += 1
                    total_bucket["simd_ops"]["sse_xmm_packed"] += 1

            # Division vs branchless multiply
            if RE_X64_INT_DIV.match(mnem):
                fb["div_insns"]["div_count"] += 1
                total_bucket["div_insns"]["div_count"] += 1
                tags.append("div")
            elif RE_X64_FP_DIV.match(mnem):
                fb["div_insns"]["fp_div_count"] += 1
                total_bucket["div_insns"]["fp_div_count"] += 1
            elif RE_X64_IMUL.match(mnem):
                fb["div_insns"]["imul_count"] += 1
                total_bucket["div_insns"]["imul_count"] += 1

        elif isa == "aarch64":
            if mnem in ("ldr", "str", "ldp", "stp", "ldur", "stur") and RE_ARM64_STACK.search(ops_code):
                fb["stack_spills"] += 1
                total_bucket["stack_spills"] += 1
                tags.append("stack_spill")
            if RE_ARM64_VEC.search(ops_code):
                fb["simd_ops"]["sse_xmm_packed"] += 1
                total_bucket["simd_ops"]["sse_xmm_packed"] += 1
            elif mnem.startswith("f") and RE_ARM64_SCALAR_FP.search(ops_code):
                fb["simd_ops"]["scalar_sd_ss"] += 1
                total_bucket["simd_ops"]["scalar_sd_ss"] += 1
            if RE_ARM64_DIV.match(mnem):
                fb["div_insns"]["div_count"] += 1
                total_bucket["div_insns"]["div_count"] += 1
                tags.append("div")
            elif mnem == "fdiv":
                fb["div_insns"]["fp_div_count"] += 1
                total_bucket["div_insns"]["fp_div_count"] += 1
            elif RE_ARM64_MUL.match(mnem):
                fb["div_insns"]["imul_count"] += 1
                total_bucket["div_insns"]["imul_count"] += 1

        elif isa == "riscv64":
            if mnem in ("ld", "sd", "lw", "sw", "fld", "fsd", "flw", "fsw") and RE_RV64_STACK.search(ops_code):
                fb["stack_spills"] += 1
                total_bucket["stack_spills"] += 1
                tags.append("stack_spill")
            if mnem.startswith("v"):
                fb["simd_ops"]["avx2_ymm"] += 1
                total_bucket["simd_ops"]["avx2_ymm"] += 1
            elif mnem.startswith(("fadd.", "fsub.", "fmul.", "fdiv.", "fmadd.", "fmsub.", "feq.", "flt.", "fle.")):
                fb["simd_ops"]["scalar_sd_ss"] += 1
                total_bucket["simd_ops"]["scalar_sd_ss"] += 1
            if RE_RV64_DIV.match(mnem):
                fb["div_insns"]["div_count"] += 1
                total_bucket["div_insns"]["div_count"] += 1
                tags.append("div")
            elif mnem.startswith("fdiv."):
                fb["div_insns"]["fp_div_count"] += 1
                total_bucket["div_insns"]["fp_div_count"] += 1
            elif RE_RV64_MUL.match(mnem):
                fb["div_insns"]["imul_count"] += 1
                total_bucket["div_insns"]["imul_count"] += 1

        clean_line = f"  {addr}: {mnem:<10s} {ops}".rstrip()
        if tags:
            clean_line += f"  ; [WASTE: {', '.join(tags)}]"
        func_lines[cur_fn].append(clean_line)
        last_line_idx = len(func_lines[cur_fn]) - 1

    finalize_waste_bucket(total_bucket)
    for fn in per_func:
        finalize_waste_bucket(per_func[fn])
    return (total_bucket, per_func, func_lines)


def parse_and_analyze_wasm_disasm(
    disasm_text: str,
) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]], Dict[str, List[str]]]:
    """Parse `wasm-objdump -d` output into whole-module + per-function Waste Taxonomy."""
    fn_hdr_re = re.compile(r"^[0-9a-fA-F]+\s+func\[(\d+)\](?:\s+<([^>]+)>)?:\s*$")
    # Example: " 000123: 10 04                      | call 4 <s1_rc_drop>"
    insn_re = re.compile(r"^\s*([0-9a-fA-F]+):\s+[^|]+\|\s+(\S+)(?:\s+(.*))?$")
    call_sym_re = re.compile(r"<([^>]+)>")

    total_bucket = empty_waste_bucket()
    per_func: Dict[str, Dict[str, Any]] = {}
    func_lines: Dict[str, List[str]] = {}
    cur_fn: Optional[str] = None

    for raw in disasm_text.splitlines():
        hm = fn_hdr_re.match(raw)
        if hm:
            idx, name = hm.group(1), hm.group(2)
            cur_fn = name if name else f"func[{idx}]"
            if cur_fn not in per_func:
                per_func[cur_fn] = empty_waste_bucket()
                func_lines[cur_fn] = []
            continue

        if cur_fn is None:
            continue

        im = insn_re.match(raw)
        if not im:
            continue
        addr, mnem, ops = im.group(1), im.group(2).lower(), (im.group(3) or "").strip()
        fb = per_func[cur_fn]
        fb["total_insns"] += 1
        total_bucket["total_insns"] += 1
        tags: List[str] = []

        if mnem == "call":
            sm = call_sym_re.search(ops)
            if sm:
                tags.extend(classify_call_target(sm.group(1), fb))
                classify_call_target(sm.group(1), total_bucket)

        if mnem in ("local.get", "local.set", "local.tee"):
            fb["stack_spills"] += 1
            total_bucket["stack_spills"] += 1
        elif mnem.startswith(("v128.", "i8x16.", "i16x8.", "i32x4.", "i64x2.", "f32x4.", "f64x2.")):
            fb["simd_ops"]["sse_xmm_packed"] += 1
            total_bucket["simd_ops"]["sse_xmm_packed"] += 1
        elif mnem.startswith(("f64.", "f32.")):
            fb["simd_ops"]["scalar_sd_ss"] += 1
            total_bucket["simd_ops"]["scalar_sd_ss"] += 1
            if mnem in ("f64.div", "f32.div"):
                fb["div_insns"]["fp_div_count"] += 1
                total_bucket["div_insns"]["fp_div_count"] += 1

        if mnem in ("i32.div_s", "i32.div_u", "i64.div_s", "i64.div_u", "i32.rem_s", "i32.rem_u", "i64.rem_s", "i64.rem_u"):
            fb["div_insns"]["div_count"] += 1
            total_bucket["div_insns"]["div_count"] += 1
            tags.append("div")
        elif mnem in ("i32.mul", "i64.mul"):
            fb["div_insns"]["imul_count"] += 1
            total_bucket["div_insns"]["imul_count"] += 1

        clean_line = f"  {addr}: {mnem:<14s} {ops}".rstrip()
        if tags:
            clean_line += f"  ; [WASTE: {', '.join(tags)}]"
        func_lines[cur_fn].append(clean_line)

    finalize_waste_bucket(total_bucket)
    for fn in per_func:
        finalize_waste_bucket(per_func[fn])
    return (total_bucket, per_func, func_lines)


def disassemble_and_analyze(
    artifact: Path,
    *,
    isa: str,
    disasm_kind: str,
    disasm_bin: str,
    allowed_funcs: Optional[set[str]] = None,
    use_relocs: bool = False,
) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]], Dict[str, List[str]]]:
    if not artifact.is_file():
        return (finalize_waste_bucket(empty_waste_bucket()), {}, {})
    if isa == "wasm32":
        r = run_cmd([disasm_bin, "-d", str(artifact)], timeout=90)
        return parse_and_analyze_wasm_disasm(r.stdout.decode(errors="replace"))

    cmd = [disasm_bin, "-d"]
    if use_relocs:
        cmd.append("-r")
    if isa == "x86_64":
        cmd.extend(["-M", "intel"])
    cmd.append(str(artifact))
    r = run_cmd(cmd, timeout=90)
    return parse_and_analyze_elf_disasm(r.stdout.decode(errors="replace"), isa, allowed_funcs=allowed_funcs)


def waste_score(b: Dict[str, Any]) -> float:
    return (
        b["rc_calls"] * 5.0
        + b["bounds_checks"] * 5.0
        + b["bigint_calls"] * 4.0
        + b["alloc_calls"] * 6.0
        + b["div_insns"]["div_count"] * 4.0
        + b["stack_spills"] * 0.5
        + b["aux"]["rc_int_dup_drop"] * 3.0
        + b["aux"]["bigint_aux_calls"] * 2.0
    )


def select_offending_functions(
    per_func: Dict[str, Dict[str, Any]],
    hot_funcs: List[Dict[str, Any]],
    limit: int = 3,
) -> List[Dict[str, Any]]:
    hot_pct_map = {h["symbol"]: h["pct_instructions"] for h in hot_funcs}
    ranked: List[Tuple[float, float, int, str]] = []
    for fn, b in per_func.items():
        if b["total_insns"] < 4:
            continue
        hpct = hot_pct_map.get(fn, 0.0)
        ws = waste_score(b)
        ranked.append((hpct, ws, b["total_insns"], fn))
    # Prefer functions with dynamic perf samples; break ties by static waste score & size
    ranked.sort(key=lambda t: (-t[0], -t[1], -t[2]))
    out: List[Dict[str, Any]] = []
    for hpct, ws, insns, fn in ranked[:limit]:
        out.append({
            "function": fn,
            "perf_pct_instructions": hpct if hpct > 0 else None,
            "waste_score": round(ws, 1),
            "static_insns": insns,
            "histogram": per_func[fn],
        })
    return out


def extract_focused_excerpt(lines: List[str], max_lines: int) -> List[str]:
    if len(lines) <= max_lines:
        return lines
    # Center around the densest [WASTE: ...] region if present, else take head
    waste_indices = [i for i, l in enumerate(lines) if "[WASTE:" in l]
    if not waste_indices:
        return lines[:max_lines] + [f"  ... ({len(lines) - max_lines} more instructions omitted)"]
    best_start = 0
    best_hits = -1
    for idx in waste_indices:
        start = max(0, idx - 4)
        end = min(len(lines), start + max_lines)
        hits = sum(1 for j in range(start, end) if "[WASTE:" in lines[j])
        if hits > best_hits:
            best_hits = hits
            best_start = start
    end = min(len(lines), best_start + max_lines)
    excerpt: List[str] = []
    if best_start > 0:
        excerpt.append(f"  ... ({best_start} leading instructions omitted)")
    excerpt.extend(lines[best_start:end])
    if end < len(lines):
        excerpt.append(f"  ... ({len(lines) - end} trailing instructions omitted)")
    return excerpt


def diagnose_waste(
    z_hist: Dict[str, Any],
    c_hist: Dict[str, Any],
    code_ratio: Optional[float],
) -> List[str]:
    findings: List[str] = []
    if z_hist["rc_calls"] > 0 or z_hist["aux"]["rc_int_dup_drop"] > 0:
        findings.append(
            f"RC churn: {z_hist['rc_calls']} `s1_rc_dup/drop` + {z_hist['aux']['rc_int_dup_drop']} `s1_int_dup/drop` calls -> candidate for RC elision / borrowing"
        )
    if z_hist["bounds_checks"] > 0:
        findings.append(
            f"Array runtime calls/bounds checks: {z_hist['bounds_checks']} `s1_arr_get/set/bounds` calls -> candidate for loop-invariant BCE + raw pointer strength reduction"
        )
    if z_hist["bigint_calls"] > 0 or z_hist["aux"]["bigint_guard_loads"] > 0:
        findings.append(
            f"BigInt slow-path bloat: {z_hist['bigint_calls']} slow calls, {z_hist['aux']['bigint_aux_calls']} aux int calls, {z_hist['aux']['bigint_guard_loads']} `g_s1_bigint_active` guards -> candidate for range-proven i64 specialization"
        )
    if z_hist["alloc_calls"] > c_hist["alloc_calls"] + 2:
        findings.append(
            f"Heap allocations: Zed={z_hist['alloc_calls']} vs C={c_hist['alloc_calls']} -> candidate for escape analysis / stack SROA"
        )
    if z_hist["stack_spill_density_pct"] > max(12.0, c_hist["stack_spill_density_pct"] * 1.5):
        findings.append(
            f"High stack-spill density: Zed={z_hist['stack_spill_density_pct']:.1f}% vs C={c_hist['stack_spill_density_pct']:.1f}% -> candidate for register allocator / coalescing improvements"
        )
    if c_hist["simd_ops"]["vector_total"] > 0 and z_hist["simd_ops"]["vector_total"] == 0:
        findings.append(
            f"Missing SIMD vectorization: C emits {c_hist['simd_ops']['avx2_ymm']} AVX2 `ymm` + {c_hist['simd_ops']['sse_xmm_packed']} SSE packed `xmm` ops vs Zed 0 vector ops (scalar `sd`={z_hist['simd_ops']['scalar_sd_ss']})"
        )
    if z_hist["div_insns"]["div_count"] > c_hist["div_insns"]["div_count"]:
        findings.append(
            f"Integer division: Zed emits {z_hist['div_insns']['div_count']} `idiv/div` (vs C={c_hist['div_insns']['div_count']}, C `imul`={c_hist['div_insns']['imul_count']}) -> candidate for branchless magic-multiplier strength reduction"
        )
    if code_ratio is not None and code_ratio >= 3.0:
        findings.append(
            f"Code-size bloat: Zed `.text` is {code_ratio:.2f}x C `.text` -> candidate for cold slow-path outlining / I-cache tightening"
        )
    if not findings:
        findings.append("No major static waste anomalies detected; inspect hot loop instruction scheduling / IPC.")
    return findings


# ---------------------------------------------------------------------------
# Per-benchmark audit pipeline
# ---------------------------------------------------------------------------

def audit_single_benchmark(
    bench: BenchSpec,
    *,
    zedc: Path,
    rt_obj: Optional[Path],
    main_obj: Optional[Path],
    use_pure_rt: bool = True,
    ld_bin: Optional[str] = None,
    work_dir: Path,
    isa: str,
    disasm_kind: str,
    disasm_bin: str,
    scale_mode: str,
    scale_override: Optional[str],
    samples: int,
    pin_core: int,
    timeout: int,
    max_excerpt_lines: int,
    have_perf_stat: bool,
    have_perf_record: bool,
) -> Dict[str, Any]:
    bdir = work_dir / bench.slug
    bdir.mkdir(parents=True, exist_ok=True)

    scale_arg = scale_override if scale_override is not None else (bench.scale_8x if scale_mode == "8x" else bench.scale_1x)
    scale_argv = shlex.split(scale_arg) if scale_arg else []

    c_obj = bdir / (f"c_{bench.slug}.wasm" if isa == "wasm32" else f"c_{bench.slug}.o")
    c_bin = bdir / f"c_{bench.slug}"
    z_obj = bdir / (f"z_{bench.slug}.wasm" if isa == "wasm32" else f"z_{bench.slug}.o")
    z_bin = bdir / f"z_{bench.slug}"

    result: Dict[str, Any] = {
        "benchmark": bench.key,
        "c_src": str(bench.c_src),
        "zed_src": str(bench.zed_src),
        "isa": isa,
        "scale_arg": scale_arg,
        "complexity": bench.complexity,
        "status": "ok",
        "errors": [],
        "parity": None,
        "pmu": None,
        "code_bytes": {
            "zed_text_bytes": None,
            "c_text_bytes": None,
            "ratio": None,
        },
        "waste_taxonomy": {
            "zed": None,
            "c": None,
        },
        "hot_functions": {
            "zed_perf": [],
            "c_perf": [],
        },
        "offending_zed_functions": [],
        "hot_c_functions": [],
        "diagnosis": [],
        "excerpts": {
            "zed": [],
            "c": [],
        },
    }

    # 1. Compile C99
    c_obj_ok, c_bin_ok, c_err = compile_c_for_isa(bench, c_obj, c_bin, isa, timeout)
    if not c_obj_ok and isa == "x86_64":
        result["status"] = "c_compile_failed"
        result["errors"].append(f"C99 compile failed: {c_err[:400]}")
        return result
    elif not c_obj_ok:
        result["errors"].append(f"C99 cross-compile skipped/failed ({isa}): {c_err[:200]}")

    # 2. Compile Zed
    z_ok, z_cmd, z_err = compile_zed_for_isa(zedc, bench.zed_src, z_obj, isa, timeout)
    if not z_ok:
        result["status"] = "zed_compile_failed"
        result["errors"].append(f"Zed compile failed: {z_err[:400]}")
        return result

    # 3. Link Zed executable on x86_64
    z_bin_ok = False
    if isa == "x86_64":
        assert rt_obj and main_obj
        if use_pure_rt:
            assert ld_bin
            link_res = run_cmd(
                [
                    ld_bin,
                    "-static",
                    "-nostdlib",
                    "--build-id=none",
                    "-e",
                    "_start",
                    str(main_obj),
                    str(z_obj),
                    "--start-group",
                    str(rt_obj),
                    "--end-group",
                    "-o",
                    str(z_bin),
                ],
                timeout=timeout,
            )
            if link_res.returncode == 0 and z_bin.is_file():
                os.chmod(z_bin, 0o755)
        else:
            cc = shutil.which("gcc") or shutil.which("clang")
            assert cc
            link_res = run_cmd(
                [cc, "-O3", "-no-pie", str(main_obj), str(rt_obj), str(z_obj), "-o", str(z_bin), "-lm"],
                timeout=timeout,
            )
        if link_res.returncode != 0 or not z_bin.is_file():
            result["status"] = "zed_link_failed"
            result["errors"].append(f"Zed link failed: {link_res.stderr.decode(errors='replace')[:400]}")
            return result
        z_bin_ok = True

    # 4. Measure .text / Code section bytes
    z_text = get_text_code_bytes(z_obj, isa, disasm_kind, disasm_bin)
    c_text = get_text_code_bytes(c_obj, isa, disasm_kind, disasm_bin) if c_obj_ok else None
    code_ratio = safe_ratio(z_text, c_text, 3)
    result["code_bytes"] = {
        "zed_text_bytes": z_text,
        "c_text_bytes": c_text,
        "ratio": code_ratio,
    }

    # 5. Parity & PMU execution
    z_user_syms = get_defined_text_symbols(z_obj, disasm_kind, disasm_bin) if isa != "wasm32" else None
    c_user_syms = get_defined_text_symbols(c_obj, disasm_kind, disasm_bin) if (isa != "wasm32" and c_obj_ok) else None

    if isa == "x86_64" and c_bin_ok and z_bin_ok:
        # Bit-exact parity run
        c_run = run_cmd([str(c_bin), *scale_argv], timeout=timeout)
        z_run = run_cmd([str(z_bin), *scale_argv], timeout=timeout)
        c_sha = hashlib.sha256(c_run.stdout).hexdigest()
        z_sha = hashlib.sha256(z_run.stdout).hexdigest()
        parity_ok = (c_run.returncode == z_run.returncode) and (c_run.stdout == z_run.stdout)
        result["parity"] = {
            "bit_exact": parity_ok,
            "c_exit": c_run.returncode,
            "zed_exit": z_run.returncode,
            "c_stdout_bytes": len(c_run.stdout),
            "zed_stdout_bytes": len(z_run.stdout),
            "c_stdout_sha256": c_sha,
            "zed_stdout_sha256": z_sha,
        }
        if not parity_ok:
            result["errors"].append(
                f"Parity mismatch: C exit={c_run.returncode} ({c_sha[:12]}) vs Zed exit={z_run.returncode} ({z_sha[:12]})"
            )
            result["parity"]["c_stdout_preview"] = c_run.stdout[:200].decode(errors="replace")
            result["parity"]["zed_stdout_preview"] = z_run.stdout[:200].decode(errors="replace")

        # Core-0 PMU perf stat
        if have_perf_stat and c_run.returncode == 0 and z_run.returncode == 0:
            c_pmu = measure_perf_stat([str(c_bin), *scale_argv], pin_core=pin_core, samples=samples, timeout=timeout)
            z_pmu = measure_perf_stat([str(z_bin), *scale_argv], pin_core=pin_core, samples=samples, timeout=timeout)
            if c_pmu and z_pmu:
                result["pmu"] = {
                    "c": c_pmu,
                    "zed": z_pmu,
                    "zed_over_c_insns": safe_ratio(z_pmu["instructions"], c_pmu["instructions"], 3),
                    "zed_over_c_cycles": safe_ratio(z_pmu["cycles"], c_pmu["cycles"], 3),
                    "zed_over_c_branches": safe_ratio(z_pmu["branches"], c_pmu["branches"], 3),
                }

        # Dynamic hotspot recording
        if have_perf_record and c_run.returncode == 0 and z_run.returncode == 0:
            result["hot_functions"]["zed_perf"] = record_hot_functions(
                [str(z_bin), *scale_argv], bdir / "z.perf.data", pin_core=pin_core, timeout=timeout, user_syms=z_user_syms
            )
            result["hot_functions"]["c_perf"] = record_hot_functions(
                [str(c_bin), *scale_argv], bdir / "c.perf.data", pin_core=pin_core, timeout=timeout, user_syms=c_user_syms
            )
    elif isa == "wasm32":
        # Optional wasmtime parity check against host C99 binary
        wt = shutil.which("wasmtime")
        host_cc = shutil.which("gcc") or shutil.which("clang")
        if wt and host_cc:
            host_c_bin = bdir / f"host_c_{bench.slug}"
            r_hc = run_cmd([host_cc, "-std=c99", "-O3", "-ffp-contract=off", *bench.extra_cflags, str(bench.c_src), "-o", str(host_c_bin), "-lm"], timeout=timeout)
            if r_hc.returncode == 0 and host_c_bin.is_file():
                c_run = run_cmd([str(host_c_bin), *scale_argv], timeout=timeout)
                z_run = run_cmd([wt, str(z_obj), "--", *scale_argv], timeout=timeout)
                parity_ok = (c_run.returncode == z_run.returncode) and (c_run.stdout == z_run.stdout)
                result["parity"] = {
                    "bit_exact": parity_ok,
                    "c_exit": c_run.returncode,
                    "zed_exit": z_run.returncode,
                    "c_stdout_sha256": hashlib.sha256(c_run.stdout).hexdigest(),
                    "zed_stdout_sha256": hashlib.sha256(z_run.stdout).hexdigest(),
                    "runner": "wasmtime_vs_host_c99",
                }
        result["status"] = "ok_static_wasm"
    else:
        result["status"] = f"ok_static_{isa}"

    # 6. Disassemble & compute Waste Taxonomy Histogram
    if isa == "x86_64" and z_bin_ok:
        z_tot, z_per_fn, z_lines = disassemble_and_analyze(
            z_bin, isa=isa, disasm_kind=disasm_kind, disasm_bin=disasm_bin,
            allowed_funcs=z_user_syms if z_user_syms else None, use_relocs=False,
        )
    else:
        z_tot, z_per_fn, z_lines = disassemble_and_analyze(
            z_obj, isa=isa, disasm_kind=disasm_kind, disasm_bin=disasm_bin,
            allowed_funcs=None, use_relocs=(isa != "wasm32"),
        )

    if isa == "x86_64" and c_bin_ok:
        c_tot, c_per_fn, c_lines = disassemble_and_analyze(
            c_bin, isa=isa, disasm_kind=disasm_kind, disasm_bin=disasm_bin,
            allowed_funcs=c_user_syms if c_user_syms else None, use_relocs=False,
        )
    elif c_obj_ok:
        c_tot, c_per_fn, c_lines = disassemble_and_analyze(
            c_obj, isa=isa, disasm_kind=disasm_kind, disasm_bin=disasm_bin,
            allowed_funcs=None, use_relocs=(isa != "wasm32"),
        )
    else:
        c_tot, c_per_fn, c_lines = (finalize_waste_bucket(empty_waste_bucket()), {}, {})

    result["waste_taxonomy"]["zed"] = z_tot
    result["waste_taxonomy"]["c"] = c_tot

    # 7. Select top offending Zed functions & hot C functions + assembly excerpts
    offending_z = select_offending_functions(z_per_fn, result["hot_functions"]["zed_perf"], limit=3)
    hot_c = select_offending_functions(c_per_fn, result["hot_functions"]["c_perf"], limit=2)
    result["offending_zed_functions"] = offending_z
    result["hot_c_functions"] = hot_c
    result["diagnosis"] = diagnose_waste(z_tot, c_tot, code_ratio)

    for item in offending_z[:2]:
        fn = item["function"]
        if fn in z_lines:
            result["excerpts"]["zed"].append({
                "function": fn,
                "perf_pct_instructions": item["perf_pct_instructions"],
                "lines": extract_focused_excerpt(z_lines[fn], max_excerpt_lines),
            })

    for item in hot_c[:1]:
        fn = item["function"]
        if fn in c_lines:
            result["excerpts"]["c"].append({
                "function": fn,
                "perf_pct_instructions": item["perf_pct_instructions"],
                "lines": extract_focused_excerpt(c_lines[fn], max_excerpt_lines),
            })

    return result


# ---------------------------------------------------------------------------
# Ranking & Report Rendering (`rea_waste_report.json` + `rea_waste_report.md`)
# ---------------------------------------------------------------------------

def sort_key_worst_first(r: Dict[str, Any]) -> Tuple[int, float, float]:
    pmu = r.get("pmu")
    if pmu and isinstance(pmu.get("zed_over_c_insns"), (int, float)):
        return (0, -float(pmu["zed_over_c_insns"]), -(r["code_bytes"]["ratio"] or 0.0))
    if r["status"].startswith("ok"):
        return (1, -(r["code_bytes"]["ratio"] or 0.0), 0.0)
    return (2, 0.0, 0.0)


def render_markdown_report(report: Dict[str, Any]) -> str:
    md: List[str] = []
    meta = report["metadata"]
    rows = report["benchmarks"]

    md.append("# Bottom-Up C99-vs-Zed Disassembly & Waste Taxonomy Audit Report")
    md.append("")
    md.append(f"- **Timestamp (UTC):** `{meta['timestamp_utc']}`")
    md.append(f"- **Compiler (`--zedc`):** `{meta['zedc']}`")
    md.append(f"- **Target ISA:** `{meta['isa']}` (disassembler: `{meta['disassembler']}`)")
    md.append(f"- **Host CPU:** `{meta['cpu_model']}` (Core-{meta['pin_core']} pinned, samples=`{meta['samples']}`, scale=`{meta['scale_mode']}`)")
    md.append(f"- **Audited Benchmarks:** `{len(rows)}` (ranked **worst-to-best** by `Zed/C` retired instructions)")
    md.append("")

    # Leaderboard table
    md.append("## 1. Worst-to-Best Leaderboard (`Zed/C` Retired Instructions & Parity)")
    md.append("")
    md.append(
        "| Rank | Benchmark | Parity | Zed Insns | C Insns | `Zed/C` Insns | `Zed/C` Cycles | "
        "Zed IPC / C IPC | `.text` Ratio (`Zed/C`) | Top Offending Zed Function |"
    )
    md.append("|---:|---|---|---:|---:|---:|---:|---|---:|---|")
    for idx, r in enumerate(rows, 1):
        par = r.get("parity")
        par_str = "PASS" if (par and par.get("bit_exact")) else ("FAIL" if par else r["status"])
        pmu = r.get("pmu") or {}
        z_p = pmu.get("zed") or {}
        c_p = pmu.get("c") or {}
        ipc_str = f"{fmt_float(z_p.get('ipc'))} / {fmt_float(c_p.get('ipc'))}" if pmu else "n/a"
        top_fn = r["offending_zed_functions"][0]["function"] if r["offending_zed_functions"] else "n/a"
        md.append(
            f"| {idx} | `{r['benchmark']}` | `{par_str}` | {fmt_int(z_p.get('instructions'))} | "
            f"{fmt_int(c_p.get('instructions'))} | **{fmt_float(pmu.get('zed_over_c_insns'), 2, 'x')}** | "
            f"{fmt_float(pmu.get('zed_over_c_cycles'), 2, 'x')} | {ipc_str} | "
            f"{fmt_float(r['code_bytes'].get('ratio'), 2, 'x')} | `{top_fn}` |"
        )
    md.append("")

    # Waste Taxonomy Histogram summary table
    md.append("## 2. Automated Waste Taxonomy Histogram (Zed vs C99 User Functions)")
    md.append("")
    md.append(
        "| Benchmark | `rc_calls` | `bigint_calls` | `bounds_checks` | `alloc_calls` | "
        "`stack_spills` (Zed / C) | `simd_ops` Zed (`ymm`/`xmm`/`sd`) | `simd_ops` C (`ymm`/`xmm`/`sd`) | "
        "`div` vs `imul` (Zed / C) | Code Bytes (Zed / C) |"
    )
    md.append("|---|---:|---:|---:|---:|---|---|---|---|---|")
    for r in rows:
        zw = r["waste_taxonomy"]["zed"]
        cw = r["waste_taxonomy"]["c"]
        if not zw:
            md.append(f"| `{r['benchmark']}` | _err_ | _err_ | _err_ | _err_ | _err_ | _err_ | _err_ | _err_ | _err_ |")
            continue
        zso = zw["simd_ops"]
        cso = cw["simd_ops"] if cw else {"avx2_ymm": 0, "sse_xmm_packed": 0, "scalar_sd_ss": 0}
        zd = zw["div_insns"]
        cd = cw["div_insns"] if cw else {"div_count": 0, "imul_count": 0}
        cb = r["code_bytes"]
        spill_str = (
            f"{zw['stack_spills']} ({zw['stack_spill_density_pct']:.1f}%) / "
            f"{cw['stack_spills']} ({cw['stack_spill_density_pct']:.1f}%)"
            if cw else f"{zw['stack_spills']} ({zw['stack_spill_density_pct']:.1f}%)"
        )
        z_simd = f"{zso['avx2_ymm']}/{zso['sse_xmm_packed']}/{zso['scalar_sd_ss']} ({zso['simd_share_pct']:.0f}%)"
        c_simd = f"{cso['avx2_ymm']}/{cso['sse_xmm_packed']}/{cso['scalar_sd_ss']} ({cso.get('simd_share_pct', 0.0):.0f}%)"
        div_str = f"{zd['div_count']}:{zd['imul_count']} / {cd['div_count']}:{cd['imul_count']}"
        cb_str = f"{fmt_int(cb['zed_text_bytes'])}B / {fmt_int(cb['c_text_bytes'])}B ({fmt_float(cb['ratio'], 2, 'x')})"
        md.append(
            f"| `{r['benchmark']}` | {zw['rc_calls']} (+{zw['aux']['rc_int_dup_drop']} int) | "
            f"{zw['bigint_calls']} (+{zw['aux']['bigint_aux_calls']} aux) | {zw['bounds_checks']} | "
            f"{zw['alloc_calls']} | {spill_str} | {z_simd} | {c_simd} | {div_str} | {cb_str} |"
        )
    md.append("")

    # Per-benchmark deep dives
    md.append("## 3. Per-Benchmark Offending Functions & Tagged Disassembly Excerpts")
    md.append("")
    for idx, r in enumerate(rows, 1):
        pmu = r.get("pmu") or {}
        ratio_s = fmt_float(pmu.get("zed_over_c_insns"), 2, "x")
        md.append(f"### #{idx} `{r['benchmark']}` (`Zed/C` Insns: {ratio_s}, `.text`: {fmt_float(r['code_bytes'].get('ratio'), 2, 'x')})")
        md.append("")
        if r["errors"]:
            for e in r["errors"]:
                md.append(f"- **Error/Warning:** `{e}`")
        if r["diagnosis"]:
            md.append("**Automated Diagnosis:**")
            for d in r["diagnosis"]:
                md.append(f"- {d}")
            md.append("")

        if r["offending_zed_functions"]:
            md.append("**Top Offending Zed Functions:**")
            md.append("")
            md.append("| Function | Perf `% insns` | Static Insns | `rc` | `bigint` | `bounds` | `alloc` | Spills (`%`) | `ymm/xmm/sd` | `div/imul` |")
            md.append("|---|---:|---:|---:|---:|---:|---:|---:|---|---|")
            for of in r["offending_zed_functions"]:
                h = of["histogram"]
                so = h["simd_ops"]
                dv = h["div_insns"]
                pct_s = f"{of['perf_pct_instructions']:.2f}%" if of["perf_pct_instructions"] is not None else "n/a"
                md.append(
                    f"| `{of['function']}` | {pct_s} | {of['static_insns']} | {h['rc_calls']} | "
                    f"{h['bigint_calls']} | {h['bounds_checks']} | {h['alloc_calls']} | "
                    f"{h['stack_spills']} ({h['stack_spill_density_pct']:.1f}%) | "
                    f"{so['avx2_ymm']}/{so['sse_xmm_packed']}/{so['scalar_sd_ss']} | {dv['div_count']}/{dv['imul_count']} |"
                )
            md.append("")

        zw = r["waste_taxonomy"]["zed"]
        if zw and zw.get("symbol_breakdown"):
            top_syms = ", ".join(f"`{k}`={v}" for k, v in list(zw["symbol_breakdown"].items())[:10])
            md.append(f"- **Top Runtime Call Symbols in Zed Code:** {top_syms}")
            md.append("")

        for ex in r["excerpts"]["zed"]:
            hp = f" ({ex['perf_pct_instructions']:.2f}% insns)" if ex["perf_pct_instructions"] is not None else ""
            md.append(f"**Zed Disassembly Excerpt — `{ex['function']}`{hp}:**")
            md.append("```asm")
            md.extend(ex["lines"])
            md.append("```")
            md.append("")

        for ex in r["excerpts"]["c"]:
            hp = f" ({ex['perf_pct_instructions']:.2f}% insns)" if ex["perf_pct_instructions"] is not None else ""
            md.append(f"**C99 Reference Disassembly Excerpt — `{ex['function']}`{hp}:**")
            md.append("```asm")
            md.extend(ex["lines"])
            md.append("```")
            md.append("")

    return "\n".join(md) + "\n"


# ---------------------------------------------------------------------------
# Main entrypoint
# ---------------------------------------------------------------------------

def build_arg_parser(repo_root: Path) -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description=(
            "Track 2: Bottom-Up C99-vs-Zed Disassembly + Core-0 PMU Instruction-Class Diff Auditor. "
            "Computes Zed/C retired-instruction ratios, verifies stdout/exit bit-exact parity, and "
            "emits an automated Waste Taxonomy Histogram + offending function assembly excerpts."
        ),
        formatter_class=argparse.ArgumentDefaultsHelpFormatter,
    )
    p.add_argument(
        "--zedc",
        default=os.environ.get("ZEDC", "/tmp/stage2_latest"),
        help="Path to pure-Zed compiler binary (zedc / stage2)",
    )
    p.add_argument(
        "--pure-rt-archive",
        default=None,
        help="Path to prebuilt pure-Zed libzed_rt_pure.a (default: auto-probed or staged via stage-pure-rt)",
    )
    p.add_argument(
        "--pure-start-obj",
        default=None,
        help="Path to prebuilt pure-Zed CRT-free zed_start.o (default: auto-probed or staged)",
    )
    p.add_argument(
        "--ld",
        default=None,
        help="Pure static ELF linker for x86_64 Zed builds (default: ld.lld or ld)",
    )
    p.add_argument(
        "--legacy-c-shim",
        action="store_true",
        help="Explicitly opt in to legacy rt_shim.c + cc linking while present on disk",
    )
    p.add_argument(
        "--rt-obj",
        default=None,
        help="Optional explicit legacy rt_shim.o path (opts out of default pure-Zed runtime)",
    )
    p.add_argument(
        "--main-obj",
        default=None,
        help="Optional explicit legacy main_shim.o path (opts out of default pure-Zed runtime)",
    )
    p.add_argument(
        "--rt-shim",
        default=str(repo_root / "zed/selfhost/stage1_driver/rt_shim.c"),
        help="Path to legacy rt_shim.c used only when --legacy-c-shim is explicitly passed",
    )
    p.add_argument(
        "--bench-dir",
        default=str(repo_root / "benchmarks/c_vs_zed"),
        help="Root directory containing paired C99 & Zed benchmarks",
    )
    p.add_argument(
        "--benchmarks",
        default=None,
        help="Comma-separated list of benchmark names/keys/paths to audit (e.g. mandelbrot_avx,astar_grid)",
    )
    p.add_argument(
        "--top",
        type=int,
        default=None,
        help="Discover paired benchmarks in benchmarks/c_vs_zed/ and audit N benchmarks (default 10 when --benchmarks omitted)",
    )
    p.add_argument(
        "--out-dir",
        default="/tmp/zed_rea_disasm_audit",
        help="Output directory for rea_waste_report.{md,json} (MUST be outside git repo)",
    )
    p.add_argument(
        "--isa",
        choices=["x86_64", "aarch64", "riscv64", "wasm32"],
        default="x86_64",
        help="Target ISA to emit, disassemble, and audit",
    )
    p.add_argument(
        "--scale",
        choices=["1x", "8x"],
        default="1x",
        help="Benchmark scale from scale.conf (1x or 8x)",
    )
    p.add_argument(
        "--scale-arg",
        default=None,
        help="Explicit CLI argument override passed to every benchmark (overrides --scale/scale.conf)",
    )
    p.add_argument(
        "--samples",
        type=int,
        default=3,
        help="Number of perf stat samples per binary (median reported)",
    )
    p.add_argument(
        "--core",
        type=int,
        default=0,
        help="CPU core ID for taskset pinning",
    )
    p.add_argument(
        "--timeout",
        type=int,
        default=120,
        help="Per-command timeout in seconds",
    )
    p.add_argument(
        "--max-excerpt-lines",
        type=int,
        default=40,
        help="Maximum disassembly lines per function excerpt in rea_waste_report.md",
    )
    return p


def main(argv: Optional[Sequence[str]] = None) -> int:
    repo_root = detect_repo_root()
    parser = build_arg_parser(repo_root)
    args = parser.parse_args(argv)

    zedc = Path(args.zedc).resolve()
    if not zedc.is_file() or not os.access(str(zedc), os.X_OK):
        raise SystemExit(f"error: --zedc not found or not executable: {zedc}")

    out_dir = ensure_outside_repo(Path(args.out_dir), repo_root)
    work_dir = out_dir / "work"
    work_dir.mkdir(parents=True, exist_ok=True)

    disasm_kind, disasm_bin = detect_disassembler(args.isa)

    bench_dir = Path(args.bench_dir).resolve()
    all_benches = discover_benchmarks(bench_dir)
    if not all_benches:
        raise SystemExit(f"error: no paired (*.c + *.zed) benchmarks discovered in {bench_dir}")

    selected = select_benchmarks(all_benches, bench_dir, args.benchmarks, args.top)
    if not selected:
        raise SystemExit("error: no benchmarks selected to audit")

    rt_obj, main_obj, use_pure_rt, ld_bin = prepare_support_objs(
        work_dir,
        repo_root,
        args.rt_obj,
        args.main_obj,
        Path(args.rt_shim) if args.rt_shim else None,
        args.isa,
        zedc=zedc,
        pure_rt_archive_arg=args.pure_rt_archive,
        pure_start_obj_arg=args.pure_start_obj,
        ld_arg=args.ld,
        legacy_c_shim=bool(args.legacy_c_shim),
    )

    have_perf_stat, have_perf_record = (False, False)
    if args.isa == "x86_64":
        have_perf_stat, have_perf_record = probe_perf_pmu(args.core)
        if not have_perf_stat:
            print("warning: perf stat PMU unavailable on this host; proceeding with parity + static disassembly", file=sys.stderr)

    cpu_model = "unknown"
    try:
        for line in Path("/proc/cpuinfo").read_text(errors="replace").splitlines():
            if line.lower().startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass

    print(
        f"[rea_c_vs_zed_disasm_audit] Auditing {len(selected)} benchmark(s) "
        f"(isa={args.isa}, disasm={disasm_kind}, core={args.core}, pmu={have_perf_stat})",
        file=sys.stderr,
    )

    results: List[Dict[str, Any]] = []
    for idx, bench in enumerate(selected, 1):
        print(f"  [{idx}/{len(selected)}] {bench.key} ...", file=sys.stderr)
        res = audit_single_benchmark(
            bench,
            zedc=zedc,
            rt_obj=rt_obj,
            main_obj=main_obj,
            use_pure_rt=use_pure_rt,
            ld_bin=ld_bin,
            work_dir=work_dir,
            isa=args.isa,
            disasm_kind=disasm_kind,
            disasm_bin=disasm_bin,
            scale_mode=args.scale,
            scale_override=args.scale_arg,
            samples=args.samples,
            pin_core=args.core,
            timeout=args.timeout,
            max_excerpt_lines=args.max_excerpt_lines,
            have_perf_stat=have_perf_stat,
            have_perf_record=have_perf_record,
        )
        results.append(res)

    # Rank worst-to-best by Zed/C retired instructions
    results.sort(key=sort_key_worst_first)

    report = {
        "schema_version": 1,
        "tool": "rea_c_vs_zed_disasm_audit.py",
        "metadata": {
            "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "zedc": str(zedc),
            "isa": args.isa,
            "disassembler": f"{disasm_kind} ({disasm_bin})",
            "cpu_model": cpu_model,
            "pin_core": args.core,
            "samples": args.samples,
            "scale_mode": args.scale_arg if args.scale_arg is not None else args.scale,
            "have_perf_stat": have_perf_stat,
            "have_perf_record": have_perf_record,
            "bench_dir": str(bench_dir),
            "total_discovered": len(all_benches),
            "total_audited": len(results),
            "out_dir": str(out_dir),
        },
        "benchmarks": results,
    }

    json_path = out_dir / "rea_waste_report.json"
    md_path = out_dir / "rea_waste_report.md"

    json_path.write_text(json.dumps(report, indent=2) + "\n")
    md_path.write_text(render_markdown_report(report))

    print(f"[rea_c_vs_zed_disasm_audit] Wrote {md_path} and {json_path}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
