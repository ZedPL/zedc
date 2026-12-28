#!/usr/bin/env python3
"""Pre-v0.9.1 Zero-C-Shim `zedc` Valgrind & E2E Gate (`agy63l`).

Verifies a pure static `-static -nostdlib` zero-C-shim Zed compiler binary (default:
`/tmp/z20g_gate5_gdb_out/zedc_pure_fixed`) under Valgrind Memcheck +
`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` with ZERO `rt_shim.c`, ZERO `gcc`, and ZERO `libc`:
  1. Static ELF audit on `--compiler` (`PT_INTERP`/`PT_DYNAMIC` absent, 0 `NEEDED`, 0 libc/C-shim syms).
  2. Valgrind Memcheck (`--track-origins=yes --error-exitcode=99`) on `--version`, `check <multi_mod>`,
     `fmt --check`, `emit-obj <maps+arrays+bigints+hurwitz+structs>`, and `emit-obj <hof_closure_sroa>`.
  3. `ld.lld -static -nostdlib` link with `--rt-archive` + CRT-free start object, Gen-2 ELF audit,
     and live Gen-2 execution under Valgrind (exact stdout, rc=0, 0 Valgrind errors, 0 leaks).
  4. Zero-`rt_shim.c` sandbox test of `--compiler run` & `build` under Valgrind + exact `file:line`
     audit of remaining `rt_shim.c` references in `zed/selfhost/` `build`/`run` code paths.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import os
import re
import resource
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_COMPILER = Path("/tmp/z20g_gate5_gdb_out/zedc_pure_fixed")
STRICT_ENV: dict[str, str] = {"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"}

FORBIDDEN_EXACT_SYMS: frozenset[str] = frozenset({
    "malloc", "calloc", "realloc", "free", "printf", "fprintf",
    "puts", "fopen", "fclose", "exit", "_exit", "main",
})
FORBIDDEN_SYM_SUBSTRS: tuple[str, ...] = (
    "rt_shim", "main_shim", "mcp_tty_bridge", "libc",
    "__libc_start_main", "crt1", "scrt1", "glibc", "dlopen",
)
PURE_ZED_ALLOW: frozenset[str] = frozenset({"rt_kernel_ext_rtke_os_portable_raw__is_libc_crt"})
REQUIRED_PURE_SYMS: tuple[str, ...] = (
    "_start", "zed_main", "s1_init_argv", "s1_verify_live_zero", "g_s1_live_objects",
)

MATH_AUX_ZED = (
    "PortCaps = [];\n\nstruct PairBox { a: int, b: int }\n\n"
    "add_pair(x: int, y: int) -> int = x + y;\n\n"
    "sum_box(p: PairBox) -> int = p.a + p.b;\n"
)
MULTI_MOD_MAIN_ZED = (
    "PortCaps = [];\n\nimport math_aux.{PairBox, add_pair, sum_box};\n\n"
    "main() -> int = add_pair(20, 22) + sum_box(PairBox(a: 0, b: 0));\n"
)
RUN_BUILD_MAIN_ZED = (
    "PortCaps = [];\n\nimport math_aux.{add_pair};\n\nmain() -> int = add_pair(20, 22);\n"
)
COMPLEX_SAMPLE_ZED = """PortCaps = [];

struct Ledger { tag: Utf8String, big: int, vals: [int] }

main() -> int {
    b = shl(1, 70);
    xs = [1, b].push(99);
    m0: Map(Utf8String, [int]) = Map();
    m1 = m0.set("k", xs);
    got = m1.get("k") else #notFound -> [];
    l0 = Ledger(tag: "z63l", big: b + 7, vals: got);
    l1 = l0 with { tag = l0.tag ++ "-ok", vals = l0.vals.push(42) };
    zp = alg_mul(complex(3.0, 4.0), complex(1.0, -2.0));
    qp = alg_mul(quat(1.0, 2.0, -3.0, 4.0), quat(-2.0, 5.0, 1.0, -1.0));
    ok = got.len == 3 && l1.vals.len == 4 && l1.big == b + 7 && re(zp) == 11.0 && normSq(qp) == 930.0;
    _w = writeStdout(if ok { "Z63L_COMPLEX_OK\\n" } else { "Z63L_FAIL\\n" });
    if ok { 0 } else { 1 }
}
"""
COMPLEX_EXPECTED_OUT = "Z63L_COMPLEX_OK\n"
HOF_SROA_SAMPLE_ZED = """PortCaps = [];

main() -> int {
    xs = [3, 1, 2].map((x: int) -> x * 2).filter((x: int) -> x > 2);
    x0 = xs[0] else #outOfBounds -> -1;
    x1 = xs[1] else #outOfBounds -> -1;
    _w = writeStdout("Z63L_HOF_OK: ${x0},${x1}\\n");
    if xs.len == 2 && x0 == 6 && x1 == 4 { 0 } else { 1 }
}
"""
HOF_EXPECTED_OUT = "Z63L_HOF_OK: 6,4\n"
RT_SHIM_REF_RX = re.compile(
    r"rt_shim\.c|rt_shim\.o|resolve_rt_shim|stage1_entry_c_source|ZED_RT_SHIM_(?:OBJ|C)"
)


@dataclasses.dataclass
class CheckResult:
    name: str
    passed: bool
    elapsed_s: float
    detail: str
    trace: str = ""


def disable_core_dumps() -> None:
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def log_msg(msg: str, *, json_mode: bool) -> None:
    print(msg, file=(sys.stderr if json_mode else sys.stdout), flush=True)


def run_proc(
    cmd: list[str], *, cwd: Path, env: dict[str, str] | None = None, timeout: int = 240
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd, cwd=str(cwd), env=env, preexec_fn=disable_core_dumps,
        capture_output=True, text=True, check=False, timeout=timeout,
    )


def resolve_rt_artifacts(
    compiler: Path, rt_archive_arg: Path | None, start_obj_arg: Path | None
) -> tuple[Path, Path]:
    cdir = compiler.resolve().parent
    ar_cands: list[Path] = ([rt_archive_arg] if rt_archive_arg else []) + [
        Path(os.environ[k].strip())
        for k in ("ZED_RT_PURE_ARCHIVE", "ZED_PURE_RT_ARCHIVE")
        if os.environ.get(k, "").strip()
    ] + [
        cdir / "rt_work_fix" / "libzed_rt_pure_full.a",
        cdir / "libzed_rt_pure_full.a",
        cdir / "libzed_rt_pure.a",
        cdir.parent / "lib" / "zed" / "rt" / "libzed_rt_pure.a",
        Path("/tmp/z20g_gate5_gdb_out/rt_work_fix/libzed_rt_pure_full.a"),
        Path("/tmp/z20g_gate5_gdb_out/libzed_rt_pure_full.a"),
    ]
    rt_ar = next((p for p in ar_cands if p.is_file()), None)
    if rt_ar is None:
        raise RuntimeError(f"pure-Zed RT archive not found (searched: {[str(p) for p in ar_cands]})")

    st_cands: list[Path] = ([start_obj_arg] if start_obj_arg else []) + (
        [Path(os.environ["ZED_START_OBJ"].strip())] if os.environ.get("ZED_START_OBJ", "").strip() else []
    )
    for d in (rt_ar.parent, cdir / "rt_work_fix", cdir, cdir.parent / "lib" / "zed" / "rt"):
        st_cands.extend([d / "z20a_start.o", d / "zed_start.o"])
    start_o = next((p for p in st_cands if p.is_file()), None)
    if start_o is None:
        raise RuntimeError(f"pure-Zed start object not found (searched: {[str(p) for p in st_cands]})")
    return rt_ar, start_o


def audit_static_zero_shim_elf(label: str, exe_path: Path, cwd: Path) -> CheckResult:
    t0 = time.monotonic()
    if not exe_path.is_file() or not os.access(exe_path, os.X_OK):
        return CheckResult(label, False, time.monotonic() - t0, f"not executable: {exe_path}")
    errs: list[str] = []
    hdr = run_proc(["readelf", "-h", str(exe_path)], cwd=cwd).stdout
    for t in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if t not in hdr:
            errs.append(f"readelf -h missing {t!r}")
    phdrs = run_proc(["readelf", "-l", str(exe_path)], cwd=cwd).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        errs.append("unexpected PT_INTERP/PT_DYNAMIC")
    dyn = run_proc(["readelf", "-d", str(exe_path)], cwd=cwd).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        errs.append("dynamic section or NEEDED entries present")
    ldd_p = run_proc(["ldd", str(exe_path)], cwd=cwd)
    ldd_out = (ldd_p.stdout + "\n" + ldd_p.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        errs.append(f"ldd did not confirm static binary: {ldd_out.strip()!r}")
    undefs = [
        p[1] for ln in run_proc(["nm", "-u", str(exe_path)], cwd=cwd).stdout.splitlines()
        if len(p := ln.split()) == 2 and p[0] == "U"
    ]
    if undefs:
        errs.append(f"{len(undefs)} undefined symbols: {undefs[:10]}")
    nm_lines = run_proc(["nm", str(exe_path)], cwd=cwd).stdout.splitlines()
    nm_rows = [p for ln in nm_lines if len(p := ln.split()) >= 3]
    all_syms, def_syms = {p[2] for p in nm_rows}, {p[2] for p in nm_rows if p[1] != "U"}
    miss_req = [s for s in REQUIRED_PURE_SYMS if s not in def_syms]
    if miss_req:
        errs.append(f"missing pure-Zed symbols: {miss_req}")
    forb = sorted(
        s for s in all_syms if s not in PURE_ZED_ALLOW
        and (s in FORBIDDEN_EXACT_SYMS or any(sub in s.lower() for sub in FORBIDDEN_SYM_SUBSTRS))
    )
    if forb:
        errs.append(f"forbidden libc/C-shim symbols: {forb[:15]}")
    dt = time.monotonic() - t0
    if errs:
        return CheckResult(label, False, dt, "; ".join(errs))
    return CheckResult(
        label, True, dt,
        f"{exe_path.name} ({exe_path.stat().st_size}B): ELF64 EXEC, 0 PT_INTERP, 0 NEEDED, 0 libc/C-shim",
    )


def parse_valgrind_stderr(stderr_txt: str) -> dict[str, Any]:
    err_m = re.search(r"ERROR SUMMARY:\s+(\d+)\s+errors\s+from\s+(\d+)\s+contexts", stderr_txt)
    err_cnt = int(err_m.group(1)) if err_m else -1
    all_freed = "All heap blocks were freed -- no leaks are possible" in stderr_txt
    leaks: dict[str, int] = {}
    for k in ("definitely lost", "indirectly lost", "possibly lost"):
        m = re.search(rf"{k}:\s+([\d,]+)\s+bytes", stderr_txt)
        leaks[k] = int(m.group(1).replace(",", "")) if m else (0 if all_freed else -1)
    prog_stderr = [ln for ln in stderr_txt.splitlines() if ln.strip() and not ln.startswith("==")]
    clean_leaks = all_freed or all(v == 0 for v in leaks.values())
    return {
        "error_count": err_cnt,
        "leaked_bytes": sum(v for v in leaks.values() if v > 0),
        "prog_stderr": prog_stderr,
        "clean": err_m is not None and err_cnt == 0 and clean_leaks,
    }


def extract_vg_trace(stderr_txt: str) -> str:
    skip = ("Memcheck, a memory error", "Copyright (C)", "Using Valgrind-", "For lists of detected")
    return "\n".join(ln for ln in stderr_txt.splitlines() if not any(t in ln for t in skip)).strip()


def run_valgrind_check(
    name: str, vg_bin: str, cmd: list[str], *, cwd: Path, env: dict[str, str], timeout: int,
    expect_stdout_eq: str | None = None, expect_stdout_contains: str | None = None,
) -> tuple[CheckResult, subprocess.CompletedProcess[str] | None]:
    t0 = time.monotonic()
    vg_cmd = [
        vg_bin, "--tool=memcheck", "--leak-check=full", "--show-leak-kinds=all",
        "--track-origins=yes", "--error-exitcode=99",
        "--errors-for-leak-kinds=definite,indirect,possible", *cmd,
    ]
    try:
        proc = run_proc(vg_cmd, cwd=cwd, env=env, timeout=timeout)
    except subprocess.TimeoutExpired:
        return CheckResult(name, False, time.monotonic() - t0, f"timed out after {timeout}s"), None
    dt = time.monotonic() - t0
    vg = parse_valgrind_stderr(proc.stderr)
    probs: list[str] = []
    if proc.returncode != 0:
        hint = " [LEAK TRAP rc=86]" if proc.returncode == 86 else (
            " [VALGRIND ERROR rc=99]" if proc.returncode == 99 else (
                f" [SIGNAL {-proc.returncode}]" if proc.returncode < 0 else ""
            )
        )
        probs.append(f"rc={proc.returncode}{hint}")
    if not vg["clean"]:
        probs.append(f"vg_errors={vg['error_count']} leaked_bytes={vg['leaked_bytes']}")
    if vg["prog_stderr"]:
        probs.append(f"unexpected stderr={vg['prog_stderr'][:3]!r}")
    if expect_stdout_eq is not None and proc.stdout != expect_stdout_eq:
        probs.append(f"stdout mismatch: got={proc.stdout!r} expected={expect_stdout_eq!r}")
    if expect_stdout_contains is not None and expect_stdout_contains not in proc.stdout:
        probs.append(f"stdout missing {expect_stdout_contains!r}: got={proc.stdout!r}")
    if probs:
        return CheckResult(name, False, dt, "; ".join(probs), extract_vg_trace(proc.stderr)), proc
    preview = proc.stdout.strip().splitlines()[0][:68] if proc.stdout.strip() else ""
    return CheckResult(name, True, dt, f"rc=0, 0 vg errors, 0 leaks ({preview!r})"), proc


def link_and_audit_gen2(
    label: str, vg_bin: str, obj_path: Path, rt_ar: Path, start_o: Path,
    out_exe: Path, expected_stdout: str, cwd: Path, timeout: int,
) -> list[CheckResult]:
    out: list[CheckResult] = []
    hdr = run_proc(["readelf", "-h", str(obj_path)], cwd=cwd).stdout
    if not all(t in hdr for t in ("ELF64", "REL (Relocatable file)", "X86-64")):
        return [CheckResult(f"{label}_link", False, 0.0, f"invalid ELF64 .o: {obj_path.name}")]
    t0 = time.monotonic()
    ld_cmd = [
        "ld.lld", "-static", "-nostdlib", "--build-id=none", "-e", "_start",
        str(start_o), str(obj_path), "--start-group", str(rt_ar), "--end-group", "-o", str(out_exe),
    ]
    lp = run_proc(ld_cmd, cwd=cwd, timeout=timeout)
    dt = time.monotonic() - t0
    if lp.returncode != 0:
        return [CheckResult(f"{label}_link", False, dt, f"ld.lld rc={lp.returncode}: {lp.stderr.strip()}")]
    out_exe.chmod(out_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    out.append(CheckResult(f"{label}_link", True, dt, f"ld.lld -static -nostdlib -> {out_exe.name}"))
    out.append(audit_static_zero_shim_elf(f"{label}_elf", out_exe, cwd))
    vg_res, _ = run_valgrind_check(
        f"{label}_vg_exec", vg_bin, [str(out_exe)],
        cwd=cwd, env=STRICT_ENV, timeout=timeout, expect_stdout_eq=expected_stdout,
    )
    out.append(vg_res)
    return out


def test_sandbox_run_and_build(
    compiler: Path, rt_ar: Path, start_o: Path, vg_bin: str, td: Path, timeout: int
) -> tuple[list[CheckResult], dict[str, Any]]:
    sb = td / "no_shim_sandbox"
    sb_bin, sb_rt, sb_tmp, sb_src, sb_tools = (
        sb / "bin", sb / "lib" / "zed" / "rt", sb / "tmp", sb / "proj", sb / "tools",
    )
    for d in (sb_bin, sb_rt, sb_tmp, sb_src, sb_tools):
        d.mkdir(parents=True, exist_ok=True)
    for tool in ("ld.lld", "ld"):
        if (tp := shutil.which(tool)) is not None:
            (sb_tools / tool).symlink_to(tp)
    sb_comp = sb_bin / compiler.name
    shutil.copy2(compiler, sb_comp)
    sb_comp.chmod(sb_comp.stat().st_mode | stat.S_IXUSR)
    st_ar, st_o = sb_rt / "libzed_rt_pure.a", sb_rt / "zed_start.o"
    shutil.copy2(rt_ar, st_ar)
    shutil.copy2(start_o, st_o)
    (sb_src / "math_aux.zed").write_text(MATH_AUX_ZED, encoding="utf-8")
    run_zed = sb_src / "run_main.zed"
    run_zed.write_text(RUN_BUILD_MAIN_ZED, encoding="utf-8")
    sb_env = {
        **STRICT_ENV, "PATH": str(sb_tools), "TMPDIR": str(sb_tmp),
        "ZED_RT_PURE_ARCHIVE": str(st_ar), "ZED_PURE_RT_ARCHIVE": str(st_ar),
        "ZED_START_OBJ": str(st_o), "ZED_LD": "ld.lld",
    }
    results: list[CheckResult] = []
    info: dict[str, Any] = {
        "sandbox_has_rt_shim": False, "run_refs_rt_shim": False, "build_refs_rt_shim": False,
    }
    run_res, run_p = run_valgrind_check(
        "sandbox_vg_run", vg_bin, [str(sb_comp), "run", str(run_zed)],
        cwd=sb, env=sb_env, timeout=timeout,
    )
    if run_p is not None and "rt_shim" in (run_p.stdout + run_p.stderr).lower():
        info["run_refs_rt_shim"] = True
        run_res.passed = False
        run_res.detail += "; referenced rt_shim"
    results.append(run_res)

    probe_exe = sb / "built_exe"
    probe_p = run_proc([str(sb_comp), "build", str(run_zed), "-o", str(probe_exe)], cwd=sb, env=sb_env)
    probe_txt = probe_p.stdout + "\n" + probe_p.stderr
    if "rt_shim" in probe_txt.lower():
        info["build_refs_rt_shim"] = True
    if "output path must end in .o" in probe_txt:
        info["build_mode"] = "stage1_relocatable_obj"
        b_res, _ = run_valgrind_check(
            "sandbox_vg_build_obj", vg_bin,
            [str(sb_comp), "build", str(run_zed), "-o", str(sb / "built_app.o")],
            cwd=sb, env=sb_env, timeout=timeout, expect_stdout_contains="ok:",
        )
        results.append(b_res)
    elif probe_p.returncode == 0 and probe_exe.is_file():
        info["build_mode"] = "native_executable"
        probe_exe.unlink(missing_ok=True)
        b_res, _ = run_valgrind_check(
            "sandbox_vg_build_exe", vg_bin, [str(sb_comp), "build", str(run_zed), "-o", str(probe_exe)],
            cwd=sb, env=sb_env, timeout=timeout,
        )
        results.append(b_res)
        if b_res.passed and probe_exe.is_file():
            results.append(audit_static_zero_shim_elf("sandbox_built_exe_elf", probe_exe, sb))
    else:
        info["build_mode"] = "failed_probe"
        results.append(CheckResult(
            "sandbox_vg_build", False, 0.0,
            f"build probe rc={probe_p.returncode} refs_rt_shim={info['build_refs_rt_shim']}: "
            f"{probe_txt.strip()[:200]}",
        ))
    return results, info


def audit_repo_build_run_rt_shim_refs(repo_root: Path) -> dict[str, Any]:
    groups = ("stage1_driver", "bins", "zedc_full")
    hits: dict[str, list[str]] = {g: [] for g in groups}
    for grp in groups:
        root_d = repo_root / "zed" / "selfhost" / grp
        if not root_d.is_dir():
            continue
        for p in sorted(root_d.rglob("*.zed")):
            if "tests" in p.parts or p.name.endswith("_tests.zed"):
                continue
            rel = str(p.relative_to(repo_root))
            for idx, ln in enumerate(p.read_text(encoding="utf-8", errors="ignore").splitlines(), 1):
                s = ln.strip()
                if not s.startswith(("//", "*")) and RT_SHIM_REF_RX.search(s):
                    hits[grp].append(f"{rel}:{idx}: {s[:86]}")
    return {
        "stage1_driver_hits": hits["stage1_driver"],
        "bins_hits": hits["bins"],
        "zedc_full_hits": hits["zedc_full"],
        "total_live_build_run_refs": sum(len(v) for v in hits.values()),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--compiler", type=Path, default=DEFAULT_COMPILER, help="Pure static compiler path")
    ap.add_argument("--rt-archive", type=Path, default=None, help="Pure-Zed runtime archive (.a)")
    ap.add_argument("--start-obj", type=Path, default=None, help="Pure-Zed CRT-free start object (.o)")
    ap.add_argument("--timeout", type=int, default=240, help="Per-command timeout seconds (default: 240)")
    ap.add_argument("--json", action="store_true", help="Emit structured JSON report on stdout")
    args = ap.parse_args(argv)
    json_mode = bool(args.json)

    vg_bin = shutil.which("valgrind") or "/usr/bin/valgrind"
    for tool in (vg_bin, "ld.lld", "readelf", "nm", "ldd"):
        if shutil.which(tool) is None and not Path(tool).is_file():
            raise RuntimeError(f"required host tool missing: {tool}")
    compiler = args.compiler
    rt_ar, start_o = resolve_rt_artifacts(compiler, args.rt_archive, args.start_obj)
    log_msg(f"[63l] compiler={compiler} rt_archive={rt_ar} start_obj={start_o}", json_mode=json_mode)

    td = Path(tempfile.mkdtemp(prefix="zed_63l_vg_e2e_"))
    results: list[CheckResult] = []
    sb_info: dict[str, Any] = {}
    try:
        results.append(audit_static_zero_shim_elf("compiler_elf_audit", compiler, td))
        mm_dir = td / "multi_mod"
        mm_dir.mkdir()
        (mm_dir / "math_aux.zed").write_text(MATH_AUX_ZED, encoding="utf-8")
        mm_main = mm_dir / "main.zed"
        mm_main.write_text(MULTI_MOD_MAIN_ZED, encoding="utf-8")
        cx_zed, cx_o = td / "complex_sample.zed", td / "complex_sample.o"
        cx_zed.write_text(COMPLEX_SAMPLE_ZED, encoding="utf-8")
        hof_zed, hof_o = td / "hof_sroa_sample.zed", td / "hof_sroa_sample.o"
        hof_zed.write_text(HOF_SROA_SAMPLE_ZED, encoding="utf-8")

        for name, cmd, want in (
            ("vg_version", [str(compiler), "--version"], "zed"),
            ("vg_check_multimod", [str(compiler), "check", str(mm_main)], "ok:"),
            ("vg_fmt_check", [str(compiler), "fmt", "--check", str(mm_main), str(cx_zed)], "ok:"),
        ):
            r, _ = run_valgrind_check(
                name, vg_bin, cmd, cwd=td, env=STRICT_ENV,
                timeout=args.timeout, expect_stdout_contains=want,
            )
            results.append(r)

        r_em, _ = run_valgrind_check(
            "vg_emit_obj_complex", vg_bin, [str(compiler), "emit-obj", str(cx_zed), str(cx_o)],
            cwd=td, env=STRICT_ENV, timeout=args.timeout, expect_stdout_contains="ok:",
        )
        results.append(r_em)
        if r_em.passed and cx_o.is_file():
            results.extend(link_and_audit_gen2(
                "gen2_complex", vg_bin, cx_o, rt_ar, start_o,
                td / "complex_gen2", COMPLEX_EXPECTED_OUT, td, args.timeout,
            ))

        r_hof, _ = run_valgrind_check(
            "vg_emit_obj_hof_sroa", vg_bin, [str(compiler), "emit-obj", str(hof_zed), str(hof_o)],
            cwd=td, env=STRICT_ENV, timeout=args.timeout, expect_stdout_contains="ok:",
        )
        results.append(r_hof)
        if r_hof.passed and hof_o.is_file():
            results.extend(link_and_audit_gen2(
                "gen2_hof_sroa", vg_bin, hof_o, rt_ar, start_o,
                td / "hof_gen2", HOF_EXPECTED_OUT, td, args.timeout,
            ))

        sb_res, sb_info = test_sandbox_run_and_build(compiler, rt_ar, start_o, vg_bin, td, args.timeout)
        results.extend(sb_res)
        vgcores = [*REPO_ROOT.glob("vgcore.*"), *td.rglob("vgcore.*")]
        results.append(CheckResult(
            "no_vgcore_files", not vgcores, 0.0,
            f"vgcore files found: {vgcores}" if vgcores else "0 vgcore.* files (RLIMIT_CORE=0)",
        ))
    finally:
        shutil.rmtree(td, ignore_errors=True)

    repo_audit = audit_repo_build_run_rt_shim_refs(REPO_ROOT)
    for r in results:
        tag = "PASS" if r.passed else "FAIL"
        log_msg(f"  [{tag}] {r.name:24s} ({r.elapsed_s:5.2f}s) {r.detail}", json_mode=json_mode)
        if r.trace:
            log_msg(f"--- VALGRIND TRACE [{r.name}] ---\n{r.trace}\n--- END TRACE ---", json_mode=json_mode)
    log_msg(
        f"[63l] Sandbox run/build: mode={sb_info.get('build_mode')} "
        f"run_refs_rt_shim={sb_info.get('run_refs_rt_shim')} "
        f"build_refs_rt_shim={sb_info.get('build_refs_rt_shim')}",
        json_mode=json_mode,
    )
    log_msg(
        f"[63l] Repo build/run rt_shim.c live refs: stage1_driver={len(repo_audit['stage1_driver_hits'])}, "
        f"bins={len(repo_audit['bins_hits'])}, zedc_full={len(repo_audit['zedc_full_hits'])}",
        json_mode=json_mode,
    )
    for grp in ("bins_hits", "zedc_full_hits"):
        for hit in repo_audit[grp]:
            log_msg(f"      - {hit}", json_mode=json_mode)

    passed_n = sum(1 for r in results if r.passed)
    all_ok = passed_n == len(results)
    if json_mode:
        print(json.dumps({
            "gate": "test_63l_zero_c_shim_zedc_valgrind_e2e", "passed": all_ok,
            "compiler": str(compiler), "rt_archive": str(rt_ar), "start_obj": str(start_o),
            "checks": [dataclasses.asdict(r) for r in results],
            "sandbox_info": sb_info, "repo_rt_shim_audit": repo_audit,
        }, indent=2))
    else:
        status = "PASS" if all_ok else "FAIL"
        print(f"AGY63L_ZERO_C_SHIM_ZEDC_VALGRIND_E2E: {status} ({passed_n}/{len(results)} checks passed)")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
