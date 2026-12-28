#!/usr/bin/env python3
"""Stage Z20e (`agy56k`) Live Verification Suite: Zero-C-Shim Release, 4-Bin & Test Harness Wiring.

Verifies end-to-end on live Linux x86-64 hardware that pure-Zed `libzed_rt_pure.a` + `zed_start.o`
are cleanly wired into `scripts/build_pure_zed_release.sh`, `scripts/build_all_4_standalone_bins.py`,
and `scripts/check_all_test_suites.sh` while keeping all legacy non-`--zero-c-shim` paths intact:

1. Syntax checks: `bash -n scripts/build_pure_zed_release.sh scripts/check_all_test_suites.sh` and
   `python3 -m py_compile scripts/build_all_4_standalone_bins.py`.
2. Runs `scripts/build_pure_zed_release.sh stage-pure-rt` into a unique `mktemp -d` staging dir,
   verifies `<stage>/lib/zed/rt/{libzed_rt_pure.a,zed_start.o}` exist, ZERO `bin/lib/` exists,
   0 duplicate globals, 0 `rt_shim`/`libc` symbols, and coverage of base Z20a + `rt_exports_s1_gap/`
   + `rt_exports_s1_ecs/` exports.
3. Compiles and links an unmodified multi-feature Zed program (plus exit-73 and slab leak-trap
   negative controls) against the staged `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}` via BOTH
   `ld -static -nostdlib -e _start` AND `ld.lld -static -nostdlib -e _start` (ZERO `cc`, ZERO
   `rt_shim.c`, ZERO `-lc`), audits ELF64 static headers/symbols, and executes LIVE under `env -i`
   (`rc=0`, `g_s1_live_objects == 0`; exit-73 `rc=73`; leak-trap `rc=86`).
4. Tests fail-closed negative controls on `build_pure_zed_release.sh` (missing archive, forbidden
   C-shim archive/start, forbidden `bin/` stage prefix, forbidden `--cc`/`--ld gcc`, `package-archive
   --zero-c-shim` refusing legacy `rt_shim.{o,c}` and verifying pure-RT `.tar.xz` contents).
5. Runs `scripts/build_all_4_standalone_bins.py --help` and `--dry-run --zero-c-shim` (both default
   and `--build-bins --bin-mode full`), asserting ZERO C-shim/libc/`cc` commands appear in the plan,
   plus fail-closed negative controls on missing archive / forbidden C shim / forbidden linker / `bin/`.
6. Runs `scripts/check_all_test_suites.sh --run-rtg --zero-c-shim` LIVE on real Zed RTG programs
   (both passing and failing negative controls) via `ld`/`ld.lld -static -nostdlib -e _start` with
   ZERO `rt_shim.c`/`cc`/`-lc`, plus fail-closed checks rejecting `--rt-shim`/`--cc`/`--ld gcc`/
   missing archive/forbidden C shim.
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

POSITIVE_BANNER = "Z20E_STAGE_PURE_RT_OK: arg1=stage-z20e pow70=1180591620717411303424\n"
EXIT73_BANNER = "Z20E_EXIT73_OK\n"

FORBIDDEN_ARCHIVE_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "main_shim",
    "mcp_tty_bridge",
    "libc",
    "__libc_start_main",
    "crt1",
    "scrt1",
    "glibc",
    "dlopen",
)

FORBIDDEN_ARCHIVE_EXACT: frozenset[str] = frozenset(
    {
        "malloc",
        "calloc",
        "realloc",
        "free",
        "printf",
        "fprintf",
        "puts",
        "fopen",
        "fclose",
        "exit",
        "_exit",
        # Pure-Zed `s1_gap_os_cli.zed` exports `@export_c("abort")` via Linux `SYS_exit_group(134)` (0 libc).
        "main",
    }
)

PURE_ZED_PREDICATES: frozenset[str] = frozenset(
    {"rt_kernel_ext_rtke_os_portable_raw__is_libc_crt"}
)

FORBIDDEN_PLAN_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "mcp_tty_bridge",
    "main_shim",
    "-lc",
    "-lm",
    "-lpthread",
    "-ldl",
)

POSITIVE_ZED_SRC = """PortCaps = [];

local add_k(f: (int) -> int, x: int) -> int = f(x);

main(m: MainArgs) -> int {
    mp0: int ->? int = Map();
    mp1 = mp0.set(1, 20).set(2, 22);
    st0: Set(int) = Set();
    st1 = st0.insert(7).insert(9).remove(7);
    xs = [1, 2, 3].push(4);
    p70 = 2 ^ 70;
    s70 = "${p70}";
    a1 = m.args[1] else #outOfBounds -> "none";
    delta = 5;
    v = add_k(x -> x + delta, 37);
    msum = (mp1.get(1) else #notFound -> 0) + (mp1[2] else #notFound -> 0);
    ok = v == 42
        && msum == 42
        && st1.len == 1
        && st1.contains(9)
        && xs.len == 4
        && s70 == "1180591620717411303424"
        && a1 == "stage-z20e";
    _w = writeStdout("Z20E_STAGE_PURE_RT_OK: arg1=" ++ a1 ++ " pow70=" ++ s70 ++ "\\n");
    if ok { 0 } else { 11 }
}
"""

EXIT73_ZED_SRC = """PortCaps = [];

main() -> int {
    xs = [10, 20, 30].push(13);
    total = loop i {
        initial .acc = 0;
        while i < xs.len;
        acc' = acc + (xs[i] else #outOfBounds -> 0);
    }.acc;
    _w = writeStdout("Z20E_EXIT73_OK\\n");
    if total == 73 { 73 } else { 1 }
}
"""

LEAK_TRAP_ZED_SRC = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local raw_slab_alloc: (nbytes: int, meta: int) -> int;

main() -> int {
    p = raw_slab_alloc(48, 0);
    if p != 0 { 0 } else { 2 }
}
"""

RTG_PASS_ZED_SRC = """PortCaps = [];

main() -> int {
    m0: int ->? int = Map();
    m1 = m0.set(10, 32).set(20, 10);
    a = m1.get(10) else #notFound -> 0;
    b = m1.get(20) else #notFound -> 0;
    big = 2 ^ 65;
    if a + b == 42 && big > 9223372036854775807 { 0 } else { 5 }
}
"""

RTG_FAIL_ZED_SRC = """PortCaps = [];

main() -> int = 7;
"""

BYTES_LIVE_ZED_SRC = """PortCaps = [];

@foreign("c", "s1_bytes_empty")
local raw_bytes_empty: () -> int;

@foreign("c", "s1_bytes_single")
local raw_bytes_single: (b: int) -> int;

@foreign("c", "s1_rc_drop")
local raw_rc_drop: (p: int) -> int;

@foreign("c", "__rt_load_u64")
local raw_ld64: (addr: int) -> int;

@foreign("c", "__rt_load_u8")
local raw_ld8: (addr: int) -> int;

local inspect_and_drop(p: int, want_byte: int, want_ascii: int) -> bool {
    ok = p != 0
        && raw_ld64(p) == 1
        && raw_ld8(p + 8) == want_byte
        && raw_ld8(p + 9) == 0
        && bitAnd(raw_ld64(p - 8), 32768) == want_ascii;
    _d = raw_rc_drop(p);
    ok
}

main() -> int {
    b0 = Bytes();
    b_asc = Bytes(65);
    b_hi = Bytes(255);
    ok_hi = b0.len == 0 && b_asc.len == 1 && b_hi.len == 1;
    em = raw_bytes_empty();
    s_asc = raw_bytes_single(65);
    s_hi = raw_bytes_single(-1);
    ok = ok_hi
        && em != 0
        && raw_ld64(em) == 0
        && inspect_and_drop(s_asc, 65, 32768)
        && inspect_and_drop(s_hi, 255, 0);
    _w = writeStdout("Z20E_BYTES_EMPTY_SINGLE_OK\\n");
    if ok { 0 } else { 19 }
}
"""

CROSS_SMOKE_DRV_ZED_SRC = """PortCaps = [];

@foreign("c", "s1_argv_get")
local raw_argv_get: () -> int;

@foreign("c", "s1_stdout_write")
local raw_stdout_write: (s: int) -> int;

@foreign("c", "s1_stderr_write")
local raw_stderr_write: (s: int) -> int;

@foreign("c", "s1_rc_drop")
local raw_rc_drop: (p: int) -> int;

@foreign("c", "__rt_load_u64")
local raw_load_u64: (addr: int) -> int;

@foreign("c", "dispatch_zedc_cross_smoke")
local raw_dispatch: (av: int) -> int;

main() -> int {
    av = raw_argv_get();
    out = raw_dispatch(av);
    rc = raw_load_u64(out);
    so = raw_load_u64(out + 8);
    se = raw_load_u64(out + 16);
    _w1 = if so != 0 && raw_load_u64(so) > 0 { raw_stdout_write(so) } else { 0 };
    _w2 = if se != 0 && raw_load_u64(se) > 0 { raw_stderr_write(se) } else { 0 };
    _d1 = raw_rc_drop(out);
    rc
}
"""


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    check: bool = True,
) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def assert_fails_closed(
    label: str,
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    expect_substr: str | None = None,
) -> None:
    proc = run_cmd(cmd, cwd=cwd, env=env, check=False)
    if proc.returncode == 0:
        raise RuntimeError(
            f"negative control [{label}] unexpectedly succeeded!\ncmd: {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    combined = (proc.stdout + "\n" + proc.stderr).lower()
    if expect_substr and expect_substr.lower() not in combined:
        raise RuntimeError(
            f"negative control [{label}] failed with unexpected message (expected {expect_substr!r}):\n{combined}"
        )


def gate_1_syntax_checks(repo_root: Path, work_dir: Path) -> None:
    run_cmd(
        [
            "bash",
            "-n",
            str(repo_root / "scripts/build_pure_zed_release.sh"),
            str(repo_root / "scripts/check_all_test_suites.sh"),
        ],
        cwd=repo_root,
    )
    pyc_env = dict(os.environ, PYTHONPYCACHEPREFIX=str(work_dir / "pycache"))
    run_cmd(
        [
            sys.executable,
            "-m",
            "py_compile",
            str(repo_root / "scripts/build_all_4_standalone_bins.py"),
            str(repo_root / "scripts/stage_z20d_zero_c_shim_cutover_gate.py"),
            str(repo_root / "scripts/test_stage_z20e_release_zero_c_shim.py"),
        ],
        cwd=repo_root,
        env=pyc_env,
    )
    print("[1/6] Syntax checks PASS (bash -n on release + test harness; py_compile on 4-bin + z20d + z20e)")


def gate_2_stage_pure_rt(repo_root: Path, compiler: Path, stage_dir: Path) -> tuple[Path, Path]:
    release_sh = repo_root / "scripts/build_pure_zed_release.sh"
    stage_proc = run_cmd(
        [
            "bash",
            str(release_sh),
            "stage-pure-rt",
            "--stage-dir",
            str(stage_dir),
            "--compiler",
            str(compiler),
        ],
        cwd=repo_root,
    )
    if "sha256=" not in stage_proc.stderr or str(compiler) not in stage_proc.stderr:
        raise RuntimeError(
            f"P81 regression: stage-pure-rt did not log chosen compiler + sha256 checksum:\n{stage_proc.stderr}"
        )

    rt_dir = stage_dir / "lib/zed/rt"
    archive_a = rt_dir / "libzed_rt_pure.a"
    start_o = rt_dir / "zed_start.o"
    if not archive_a.is_file() or archive_a.stat().st_size == 0:
        raise RuntimeError(f"staged archive missing or empty: {archive_a}")
    if not start_o.is_file() or start_o.stat().st_size == 0:
        raise RuntimeError(f"staged start object missing or empty: {start_o}")
    if (stage_dir / "bin/lib").exists():
        raise RuntimeError(f"forbidden bin/lib/ directory created under {stage_dir}")
    for p in stage_dir.rglob("*"):
        rel = p.relative_to(stage_dir).as_posix().lower()
        if rel == "bin/lib" or rel.startswith("bin/lib/"):
            raise RuntimeError(f"forbidden bin/lib path found in staging dir: {p}")

    # Direct archive & symbol audit
    if archive_a.read_bytes()[:8] != b"!<arch>\n":
        raise RuntimeError(f"{archive_a}: bad archive magic")
    members = [l.strip() for l in run_cmd(["ar", "t", str(archive_a)]).stdout.splitlines() if l.strip()]
    if len(members) < 15:
        raise RuntimeError(f"expected >= 15 archive members, got {len(members)}")

    owners: dict[str, list[str]] = {}
    cur = ""
    for line in run_cmd(["nm", "-g", "--defined-only", str(archive_a)]).stdout.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.endswith(":"):
            cur = s[:-1]
            continue
        parts = s.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            owners.setdefault(parts[2], []).append(cur)

    dups = {k: v for k, v in owners.items() if len(v) > 1}
    if dups:
        raise RuntimeError(f"duplicate globals in staged libzed_rt_pure.a: {dups}")

    start_defs = {
        parts[2]
        for line in run_cmd(["nm", "-g", "--defined-only", str(start_o)]).stdout.splitlines()
        if len(parts := line.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
    }
    if "_start" not in start_defs:
        raise RuntimeError(f"staged {start_o} missing _start")

    undefs: set[str] = set()
    for path in (archive_a, start_o):
        for line in run_cmd(["nm", "-u", str(path)]).stdout.splitlines():
            parts = line.split()
            if len(parts) == 2 and parts[0] == "U":
                undefs.add(parts[1])

    all_syms = set(owners) | start_defs | undefs
    forbidden = sorted(
        s
        for s in all_syms
        if s not in PURE_ZED_PREDICATES
        and (s in FORBIDDEN_ARCHIVE_EXACT or any(tok in s.lower() for tok in FORBIDDEN_ARCHIVE_SUBSTRS))
    )
    if forbidden:
        raise RuntimeError(f"forbidden rt_shim/libc symbols in staged pure RT: {forbidden[:20]}")

    req_syms = [
        "s1_init_argv",
        "s1_verify_live_zero",
        "g_s1_live_objects",
        "s1_int_return_main",
        "s1_tty_is_tty",
    ]
    if (repo_root / "zed/prelude/rt_exports_s1_gap/s1_gap_fs.zed").is_file():
        req_syms.extend(["s1_read_file", "s1_f64_sin", "mcp_tty_is_tty", "s1_str_split"])
    if (repo_root / "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_abi.zed").is_file():
        req_syms.extend(["s1_arr_f32_new", "s1_arr_unboxed_new", "s1_ecs_gen_pool_new"])
    if (repo_root / "zed/prelude/rt_exports_s1_tail/s1_tail_bytes_abi.zed").is_file():
        req_syms.extend(
            [
                "s1_bytes_empty",
                "s1_bytes_single",
                "s1_dl_open",
                "s1_dl_sym",
                "s1_dl_close",
                "s1_dl_last_error",
                "s1_zabi_call_init",
                "s1_zabi_call_backend_v1",
                "s1_arr_all",
                "s1_arr_any",
                "s1_arr_find",
                "s1_arr_map_rc",
                "s1_int_in_ranges",
            ]
        )
    missing = [s for s in req_syms if s not in owners]
    if missing:
        raise RuntimeError(f"staged libzed_rt_pure.a missing required exports: {missing}")

    print(
        f"[2/6] stage-pure-rt PASS: staged {archive_a.relative_to(stage_dir)} "
        f"({archive_a.stat().st_size}B, {len(members)} members, {len(owners)} unique globals, "
        f"0 dups, 0 rt_shim/libc syms) + {start_o.relative_to(stage_dir)} ({start_o.stat().st_size}B), "
        f"ZERO bin/lib/"
    )
    return archive_a, start_o


def verify_static_elf_binary(exe_path: Path) -> None:
    hdr = run_cmd(["readelf", "-h", str(exe_path)]).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"{exe_path}: readelf -h missing {tok!r}")
    dyn = run_cmd(["readelf", "-d", str(exe_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"{exe_path}: unexpected dynamic section:\n{dyn}")
    phdrs = run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(f"{exe_path}: forbidden PT_INTERP or PT_DYNAMIC:\n{phdrs}")
    ldd_p = run_cmd(["ldd", str(exe_path)], check=False)
    ldd_txt = (ldd_p.stdout + "\n" + ldd_p.stderr).lower()
    if "not a dynamic executable" not in ldd_txt and "statically linked" not in ldd_txt:
        raise RuntimeError(f"{exe_path}: ldd did not confirm static:\n{ldd_txt}")
    undefs = [
        parts[1]
        for line in run_cmd(["nm", "-u", str(exe_path)]).stdout.splitlines()
        for parts in [line.split()]
        if len(parts) == 2 and parts[0] == "U"
    ]
    if undefs:
        raise RuntimeError(f"{exe_path}: unresolved symbols: {undefs[:10]}")
    all_syms = set()
    for line in run_cmd(["nm", str(exe_path)]).stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            all_syms.add(parts[2])
        elif len(parts) == 2:
            all_syms.add(parts[1])
    bad = sorted(
        s
        for s in all_syms
        if s not in PURE_ZED_PREDICATES
        and (s in FORBIDDEN_ARCHIVE_EXACT or any(tok in s.lower() for tok in FORBIDDEN_ARCHIVE_SUBSTRS))
    )
    if bad:
        raise RuntimeError(f"{exe_path}: forbidden C-shim/libc symbols: {bad[:15]}")


def gate_3_live_link_and_exec(
    repo_root: Path, compiler: Path, archive_a: Path, start_o: Path, work_dir: Path
) -> None:
    pos_zed = work_dir / "z20e_pos.zed"
    pos_o = work_dir / "z20e_pos.o"
    pos_zed.write_text(POSITIVE_ZED_SRC, encoding="utf-8")
    run_cmd([str(compiler), "emit-obj", str(pos_zed), str(pos_o)], cwd=repo_root)

    linkers = [lkr for lkr in ("ld.lld", "ld") if shutil.which(lkr)]
    if not linkers:
        raise RuntimeError("neither ld.lld nor ld found on PATH")

    for lkr in linkers:
        exe = work_dir / f"z20e_pos_{lkr.replace('.', '_')}"
        run_cmd(
            [
                lkr,
                "-static",
                "-nostdlib",
                "--build-id=none",
                "-e",
                "_start",
                str(start_o),
                str(pos_o),
                "--start-group",
                str(archive_a),
                "--end-group",
                "-o",
                str(exe),
            ],
            cwd=repo_root,
        )
        exe.chmod(exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        verify_static_elf_binary(exe)
        proc = run_cmd([str(exe), "stage-z20e"], env={}, check=False)
        if proc.returncode != 0 or proc.stdout != POSITIVE_BANNER or proc.stderr != "":
            raise RuntimeError(
                f"[{lkr}] live env -i execution failed: rc={proc.returncode} "
                f"stdout={proc.stdout!r} stderr={proc.stderr!r}"
            )

    # Exit-73 and slab leak-trap (rc=86) live controls under env -i
    e73_zed = work_dir / "z20e_e73.zed"
    e73_o = work_dir / "z20e_e73.o"
    e73_exe = work_dir / "z20e_e73"
    e73_zed.write_text(EXIT73_ZED_SRC, encoding="utf-8")
    run_cmd([str(compiler), "emit-obj", str(e73_zed), str(e73_o)], cwd=repo_root)
    run_cmd(
        [linkers[0], "-static", "-nostdlib", "--build-id=none", "-e", "_start", str(start_o), str(e73_o), str(archive_a), "-o", str(e73_exe)],
        cwd=repo_root,
    )
    e73_exe.chmod(0o755)
    p73 = run_cmd([str(e73_exe)], env={}, check=False)
    if p73.returncode != 73 or p73.stdout != EXIT73_BANNER or p73.stderr != "":
        raise RuntimeError(f"exit-73 negative control failed: rc={p73.returncode} out={p73.stdout!r}")

    leak_zed = work_dir / "z20e_leak.zed"
    leak_o = work_dir / "z20e_leak.o"
    leak_exe = work_dir / "z20e_leak"
    leak_zed.write_text(LEAK_TRAP_ZED_SRC, encoding="utf-8")
    run_cmd([str(compiler), "emit-obj", str(leak_zed), str(leak_o)], cwd=repo_root)
    run_cmd(
        [linkers[0], "-static", "-nostdlib", "--build-id=none", "-e", "_start", str(start_o), str(leak_o), str(archive_a), "-o", str(leak_exe)],
        cwd=repo_root,
    )
    leak_exe.chmod(0o755)
    plk = run_cmd([str(leak_exe)], env={}, check=False)
    if plk.returncode != 86:
        raise RuntimeError(f"slab leak-trap negative control expected rc=86, got rc={plk.returncode}")

    # Live s1_bytes_empty / s1_bytes_single static zero-C-shim proof under env -i (0 leaks)
    by_zed = work_dir / "z20e_bytes_live.zed"
    by_o = work_dir / "z20e_bytes_live.o"
    by_exe = work_dir / "z20e_bytes_live"
    by_zed.write_text(BYTES_LIVE_ZED_SRC, encoding="utf-8")
    run_cmd([str(compiler), "emit-obj", str(by_zed), str(by_o)], cwd=repo_root)
    run_cmd(
        [
            linkers[0],
            "-static",
            "-nostdlib",
            "--build-id=none",
            "-e",
            "_start",
            str(start_o),
            str(by_o),
            "--start-group",
            str(archive_a),
            "--end-group",
            "-o",
            str(by_exe),
        ],
        cwd=repo_root,
    )
    by_exe.chmod(0o755)
    verify_static_elf_binary(by_exe)
    pby = run_cmd([str(by_exe)], env={}, check=False)
    if pby.returncode != 0 or pby.stdout != "Z20E_BYTES_EMPTY_SINGLE_OK\n" or pby.stderr != "":
        raise RuntimeError(
            f"live s1_bytes_empty/single execution failed: rc={pby.returncode} out={pby.stdout!r} err={pby.stderr!r}"
        )

    # P80: Real static zero-C-shim link & live env -i execution of zedc-cross smoke CLI
    cross_o = work_dir / "z20e_cross_smoke.o"
    cross_drv_zed = work_dir / "z20e_cross_drv.zed"
    cross_drv_o = work_dir / "z20e_cross_drv.o"
    cross_exe = work_dir / "zedc-cross"
    cross_drv_zed.write_text(CROSS_SMOKE_DRV_ZED_SRC, encoding="utf-8")
    run_cmd(
        [str(compiler), "emit-obj", "zed/selfhost/bins/standalone_verify/smoke_cross_cli.zed", str(cross_o)],
        cwd=repo_root,
    )
    run_cmd([str(compiler), "emit-obj", str(cross_drv_zed), str(cross_drv_o)], cwd=repo_root)
    run_cmd(
        [
            linkers[0],
            "-static",
            "-nostdlib",
            "--build-id=none",
            "-e",
            "_start",
            str(start_o),
            str(cross_o),
            str(cross_drv_o),
            "--start-group",
            str(archive_a),
            "--end-group",
            "-o",
            str(cross_exe),
        ],
        cwd=repo_root,
    )
    cross_exe.chmod(0o755)
    verify_static_elf_binary(cross_exe)
    pc_ver = run_cmd([str(cross_exe), "--version"], env={}, check=False)
    pc_tgts = run_cmd([str(cross_exe), "targets", "--json"], env={}, check=False)
    if pc_ver.returncode != 0 or "zedc-cross" not in pc_ver.stdout:
        raise RuntimeError(f"live zero-C-shim zedc-cross --version failed: rc={pc_ver.returncode} out={pc_ver.stdout!r}")
    tgts_obj = json.loads(pc_tgts.stdout)
    if pc_tgts.returncode != 0 or tgts_obj.get("count", 0) < 17:
        raise RuntimeError(f"live zero-C-shim zedc-cross targets --json failed: rc={pc_tgts.returncode} out={pc_tgts.stdout!r}")

    print(
        f"[3/6] Live zero-C-shim link & env -i execution PASS via {' + '.join(linkers)} "
        "(rc=0, g_s1_live_objects == 0, s1_bytes_empty+single live PASS, zedc-cross live static link PASS, "
        "exit-73 rc=73, leak-trap rc=86, 0 NEEDED/PT_INTERP/C-shim syms)"
    )


def gate_4_release_script_controls(
    repo_root: Path, compiler: Path, archive_a: Path, start_o: Path, work_dir: Path
) -> None:
    release_sh = repo_root / "scripts/build_pure_zed_release.sh"
    neg_stage = work_dir / "neg_stage"
    fake_rt_shim = work_dir / "rt_shim.o"
    fake_main_c = work_dir / "main_shim.c"
    fake_rt_shim.write_bytes(b"fake")
    fake_main_c.write_text("int main(void) { return 0; }\n", encoding="utf-8")

    # Negative controls on stage-pure-rt & build-native
    assert_fails_closed(
        "stage-pure-rt forbidden bin/ prefix",
        ["bash", str(release_sh), "stage-pure-rt", "--stage-dir", str(work_dir / "prefix/bin")],
        cwd=repo_root,
        expect_substr="bin/lib",
    )
    assert_fails_closed(
        "stage-pure-rt missing archive",
        [
            "bash",
            str(release_sh),
            "stage-pure-rt",
            "--stage-dir",
            str(neg_stage),
            "--pure-rt-archive",
            str(work_dir / "does_not_exist/libzed_rt_pure.a"),
        ],
        cwd=repo_root,
        expect_substr="missing",
    )
    assert_fails_closed(
        "stage-pure-rt forbidden rt_shim.o archive",
        [
            "bash",
            str(release_sh),
            "stage-pure-rt",
            "--stage-dir",
            str(neg_stage),
            "--pure-rt-archive",
            str(fake_rt_shim),
        ],
        cwd=repo_root,
        expect_substr="forbids",
    )
    assert_fails_closed(
        "stage-pure-rt forbidden main_shim.c start obj",
        [
            "bash",
            str(release_sh),
            "stage-pure-rt",
            "--stage-dir",
            str(neg_stage),
            "--pure-rt-archive",
            str(archive_a),
            "--pure-start-obj",
            str(fake_main_c),
        ],
        cwd=repo_root,
        expect_substr="forbids",
    )
    assert_fails_closed(
        "build-native --zero-c-shim forbids --cc",
        [
            "bash",
            str(release_sh),
            "build-native",
            "--target",
            "x86_64-linux",
            "--tag",
            "v0.9.1",
            "--zero-c-shim",
            "--cc",
            "gcc",
            "--stage-dir",
            str(neg_stage),
        ],
        cwd=repo_root,
        expect_substr="forbids --cc",
    )
    assert_fails_closed(
        "build-native --zero-c-shim forbids --ld gcc",
        [
            "bash",
            str(release_sh),
            "build-native",
            "--target",
            "x86_64-linux",
            "--tag",
            "v0.9.1",
            "--zero-c-shim",
            "--ld",
            "gcc",
            "--stage-dir",
            str(neg_stage),
        ],
        cwd=repo_root,
        expect_substr="forbids",
    )

    # P81: Wrong --compiler path must fail closed naming the missing file (never fall back to /tmp/stage2_latest)
    assert_fails_closed(
        "P81 stage-pure-rt wrong --compiler fails closed",
        [
            "bash",
            str(release_sh),
            "stage-pure-rt",
            "--stage-dir",
            str(neg_stage),
            "--compiler",
            "/no/such/zedc_p81_missing",
        ],
        cwd=repo_root,
        expect_substr="/no/such/zedc_p81_missing",
    )
    # P84(3): stage-pure-rt --dry-run must also reject nonexistent --compiler
    assert_fails_closed(
        "P84(3) stage-pure-rt --dry-run wrong --compiler fails closed",
        [
            "bash",
            str(release_sh),
            "stage-pure-rt",
            "--dry-run",
            "--stage-dir",
            str(neg_stage),
            "--compiler",
            "/no/such/zedc_dry_missing",
        ],
        cwd=repo_root,
        expect_substr="/no/such/zedc_dry_missing",
    )
    # P82: --zero-c-shim explicitly refuses silent C-template plugin compilation
    assert_fails_closed(
        "P82 stage-backends --zero-c-shim refuses C-template plugins",
        [
            "bash",
            str(release_sh),
            "stage-backends",
            "--target",
            "x86_64-linux",
            "--stage-dir",
            str(neg_stage),
            "--zero-c-shim",
        ],
        cwd=repo_root,
        expect_substr="refuses c-template backend plugin",
    )
    assert_fails_closed(
        "P82 build-native --zero-c-shim refuses silent C-template plugins without --skip-plugins/--allow-c-plugins",
        [
            "bash",
            str(release_sh),
            "build-native",
            "--target",
            "x86_64-linux",
            "--tag",
            "v0.9.1",
            "--zero-c-shim",
            "--stage-dir",
            str(neg_stage),
        ],
        cwd=repo_root,
        expect_substr="refuses silent c-template",
    )
    # P80: build-native --zero-c-shim --skip-plugins stops BEFORE compilation with exact missing @foreign("c") list
    assert_fails_closed(
        "P80 build-native --zero-c-shim pre-compile undef check stops before compiling",
        [
            "bash",
            str(release_sh),
            "build-native",
            "--target",
            "x86_64-linux",
            "--tag",
            "v0.9.1",
            "--zero-c-shim",
            "--skip-plugins",
            "--bootstrap-bin",
            str(compiler),
            "--pure-rt-archive",
            str(archive_a),
            "--pure-start-obj",
            str(start_o),
            "--stage-dir",
            str(work_dir / "p80_precompile_stage"),
            "--out-dir",
            str(work_dir / "p80_precompile_out"),
        ],
        cwd=repo_root,
        expect_substr="malloc",
    )
    # P84(1): Directory names containing `x-libc` or `rt_shim` must NOT reject valid pure archive/start basenames
    tricky_dir = work_dir / "x-libc" / "rt_shim_build_dir"
    tricky_dir.mkdir(parents=True, exist_ok=True)
    tricky_ar = tricky_dir / "libzed_rt_pure.a"
    tricky_st = tricky_dir / "zed_start.o"
    shutil.copy2(archive_a, tricky_ar)
    shutil.copy2(start_o, tricky_st)
    tricky_stage = work_dir / "tricky_stage_ok"
    run_cmd(
        [
            "bash",
            str(release_sh),
            "stage-pure-rt",
            "--stage-dir",
            str(tricky_stage),
            "--pure-rt-archive",
            str(tricky_ar),
            "--pure-start-obj",
            str(tricky_st),
        ],
        cwd=repo_root,
    )
    if not (tricky_stage / "lib/zed/rt/libzed_rt_pure.a").is_file():
        raise RuntimeError("P84(1) regression: x-libc directory path failed stage-pure-rt")

    # P84(2): Failing audit leaves ZERO orphaned zed_stage_pure_rt.* temp directories
    bad_ar = work_dir / "corrupt_libzed_rt_pure.a"
    bad_ar.write_bytes(b"NOT_AN_ARCHIVE")
    audit_tmp = work_dir / "p84_audit_tmp"
    audit_tmp.mkdir(parents=True, exist_ok=True)
    assert_fails_closed(
        "P84(2) stage-pure-rt corrupt archive fails closed with clean TMPDIR",
        [
            "bash",
            str(release_sh),
            "stage-pure-rt",
            "--stage-dir",
            str(neg_stage),
            "--pure-rt-archive",
            str(bad_ar),
            "--pure-start-obj",
            str(start_o),
        ],
        cwd=repo_root,
        env=dict(os.environ, TMPDIR=str(audit_tmp)),
        expect_substr="invalid archive magic",
    )
    leaked_tmps = list(audit_tmp.glob("zed_stage_pure_rt.*"))
    if leaked_tmps:
        raise RuntimeError(f"P84(2) regression: leaked temp dirs after audit failure: {leaked_tmps}")

    # P84(4): stage-pure-rt refuses non-native WASI/unknown targets under --zero-c-shim
    assert_fails_closed(
        "P84(4) stage-pure-rt refuses wasm32-wasi",
        [
            "bash",
            str(release_sh),
            "stage-pure-rt",
            "--target",
            "wasm32-wasi",
            "--stage-dir",
            str(neg_stage),
            "--compiler",
            str(compiler),
        ],
        cwd=repo_root,
        expect_substr="native ELF/Mach-O/PE targets only",
    )

    # package-archive --zero-c-shim positive & negative controls
    pkg_stage = work_dir / "zedpl-v0.9.1-x86_64-linux"
    (pkg_stage / "bin").mkdir(parents=True, exist_ok=True)
    (pkg_stage / "lib/zed/backends").mkdir(parents=True, exist_ok=True)
    (pkg_stage / "lib/zed/rt").mkdir(parents=True, exist_ok=True)
    for b in ("zedc", "zedc-cross", "zedi", "zedsh"):
        bp = pkg_stage / "bin" / b
        bp.write_bytes(b"\x7fELFmock")
        bp.chmod(0o755)
    for stem in (
        "libzed_be_x64",
        "libzed_be_arm64",
        "libzed_be_riscv64",
        "libzed_be_wasm",
        "libzed_be_kintex7",
        "libzed_be_ptx",
        "libzed_be_spirv",
        "libzed_be_mcu",
        "libzed_os_linux",
        "libzed_os_macos",
        "libzed_os_windows",
        "libzed_os_wasi",
    ):
        (pkg_stage / "lib/zed/backends" / f"{stem}.so").write_bytes(b"\x7fELFso")

    # Missing pure archive -> must fail closed
    assert_fails_closed(
        "package-archive --zero-c-shim missing libzed_rt_pure.a",
        [
            "bash",
            str(release_sh),
            "package-archive",
            "--target",
            "x86_64-linux",
            "--tag",
            "v0.9.1",
            "--stage-dir",
            str(pkg_stage),
            "--out-dir",
            str(work_dir / "pkg_out"),
            "--zero-c-shim",
        ],
        cwd=repo_root,
        expect_substr="libzed_rt_pure.a",
    )

    # Populate lib/zed/rt/{libzed_rt_pure.a,zed_start.o} + forbidden rt_shim.o -> must fail closed
    shutil.copy2(archive_a, pkg_stage / "lib/zed/rt/libzed_rt_pure.a")
    shutil.copy2(start_o, pkg_stage / "lib/zed/rt/zed_start.o")
    (pkg_stage / "lib/zed/rt_shim.o").write_bytes(b"legacy")
    assert_fails_closed(
        "package-archive --zero-c-shim rejects legacy rt_shim.o",
        [
            "bash",
            str(release_sh),
            "package-archive",
            "--target",
            "x86_64-linux",
            "--tag",
            "v0.9.1",
            "--stage-dir",
            str(pkg_stage),
            "--out-dir",
            str(work_dir / "pkg_out"),
            "--zero-c-shim",
        ],
        cwd=repo_root,
        expect_substr="rt_shim.o",
    )
    (pkg_stage / "lib/zed/rt_shim.o").unlink()

    # Clean zero-C-shim package-archive succeeds and archive contains pure RT and ZERO rt_shim/bin/lib
    pkg_out = work_dir / "pkg_out"
    res = run_cmd(
        [
            "bash",
            str(release_sh),
            "package-archive",
            "--target",
            "x86_64-linux",
            "--tag",
            "v0.9.1",
            "--stage-dir",
            str(pkg_stage),
            "--out-dir",
            str(pkg_out),
            "--zero-c-shim",
        ],
        cwd=repo_root,
    )
    tarball = Path(res.stdout.strip().splitlines()[-1])
    tar_list = run_cmd(["tar", "-tJf", str(tarball)]).stdout.splitlines()
    for req_entry in (
        "zedpl-v0.9.1-x86_64-linux/lib/zed/rt/libzed_rt_pure.a",
        "zedpl-v0.9.1-x86_64-linux/lib/zed/rt/zed_start.o",
    ):
        if req_entry not in tar_list:
            raise RuntimeError(f"packaged zero-C-shim tarball missing {req_entry}")
    for line in tar_list:
        if "rt_shim" in line or "bin/lib" in line:
            raise RuntimeError(f"packaged zero-C-shim tarball contains forbidden entry: {line}")

    print("[4/6] Release script negative + positive controls PASS (P80 pre-compile audit, P81 compiler check, P82 plugin refusal, P84 basename/cleanup/target, package-archive --zero-c-shim)")


def gate_5_four_bin_dry_run_and_controls(
    repo_root: Path, compiler: Path, archive_a: Path, start_o: Path, work_dir: Path
) -> None:
    bins_py = repo_root / "scripts/build_all_4_standalone_bins.py"

    help_out = run_cmd([sys.executable, str(bins_py), "--help"], cwd=repo_root).stdout
    for flag in ("--zero-c-shim", "--pure-rt-archive", "--pure-start-obj", "--ld", "--dry-run", "--allow-c-plugins"):
        if flag not in help_out:
            raise RuntimeError(f"build_all_4_standalone_bins.py --help missing {flag}")

    stage_out = work_dir / "four_bin_stage"
    tricky_dir = work_dir / "x-libc" / "rt_shim_build_dir"
    tricky_ar = tricky_dir / "libzed_rt_pure.a"
    tricky_st = tricky_dir / "zed_start.o"
    for label, extra in (
        ("verify-only dry-run", ["--dry-run", "--zero-c-shim", "--stage2-latest", str(compiler)]),
        (
            "build-bins full dry-run (with x-libc parent dir P84(1))",
            [
                "--build-bins",
                "--bin-mode",
                "full",
                "--out-dir",
                str(stage_out),
                "--dry-run",
                "--zero-c-shim",
                "--stage2-latest",
                str(compiler),
                "--pure-rt-archive",
                str(tricky_ar),
                "--pure-start-obj",
                str(tricky_st),
            ],
        ),
    ):
        proc = run_cmd([sys.executable, str(bins_py), *extra], cwd=repo_root)
        raw_out = proc.stdout
        plan = json.loads(raw_out)
        if not plan.get("zero_c_shim") or plan.get("c_shim_count") != 0 or plan.get("libc_flag_count") != 0:
            raise RuntimeError(f"[{label}] unexpected zero_c_shim counters in plan: {plan}")
        if plan.get("plugins_mode") != "omitted_zero_c_shim" or plan.get("c_compiler_invocations") != 0:
            raise RuntimeError(f"[{label}] P82 regression: expected omitted_zero_c_shim plugins mode: {plan}")
        if "/bin/lib" in plan.get("pure_rt_dir", "").lower():
            raise RuntimeError(f"[{label}] forbidden bin/lib in pure_rt_dir: {plan['pure_rt_dir']}")
        if not plan.get("pure_rt_dir", "").endswith("/lib/zed/rt"):
            raise RuntimeError(f"[{label}] expected pure_rt_dir ending in /lib/zed/rt: {plan['pure_rt_dir']}")
        bplans = plan.get("binary_plans", [])
        if [b["binary"] for b in bplans] != ["zedc", "zedc-cross", "zedi", "zedsh"]:
            raise RuntimeError(f"[{label}] unexpected binary_plans: {bplans}")
        for bp in bplans:
            lcmd = bp["link_cmd"]
            if not lcmd or Path(lcmd[0]).name not in ("ld.lld", "ld", "ld.bfd"):
                raise RuntimeError(f"[{label}] binary {bp['binary']} did not plan ld/ld.lld: {lcmd}")
            for req_flag in ("-static", "-nostdlib", "-e", "_start"):
                if req_flag not in lcmd:
                    raise RuntimeError(f"[{label}] binary {bp['binary']} link_cmd missing {req_flag}: {lcmd}")
            for tok in lcmd:
                tbase = Path(tok).name.lower()
                if any(bad in tbase for bad in FORBIDDEN_PLAN_SUBSTRS) or tok.startswith("-l"):
                    raise RuntimeError(f"[{label}] forbidden C-shim/libc token {tok!r} in link_cmd: {lcmd}")

    # Negative controls on build_all_4_standalone_bins.py (P84(5): exact expected error messages!)
    assert_fails_closed(
        "4-bin --dry-run --zero-c-shim missing archive",
        [
            sys.executable,
            str(bins_py),
            "--dry-run",
            "--zero-c-shim",
            "--stage2-latest",
            str(compiler),
            "--pure-rt-archive",
            str(work_dir / "missing_libzed_rt_pure.a"),
        ],
        cwd=repo_root,
        expect_substr="missing --pure-rt-archive",
    )
    assert_fails_closed(
        "P84(3) 4-bin --dry-run --zero-c-shim nonexistent compiler",
        [
            sys.executable,
            str(bins_py),
            "--dry-run",
            "--zero-c-shim",
            "--stage2-latest",
            "/no/such/zedc_4bin_missing",
        ],
        cwd=repo_root,
        expect_substr="executable stage2 compiler not found",
    )
    assert_fails_closed(
        "4-bin --dry-run --zero-c-shim forbidden rt_shim.o",
        [
            sys.executable,
            str(bins_py),
            "--dry-run",
            "--zero-c-shim",
            "--stage2-latest",
            str(compiler),
            "--pure-rt-archive",
            str(work_dir / "rt_shim.o"),
        ],
        cwd=repo_root,
        expect_substr="forbids",
    )
    assert_fails_closed(
        "4-bin --dry-run --zero-c-shim forbidden --ld cc",
        [
            sys.executable,
            str(bins_py),
            "--dry-run",
            "--zero-c-shim",
            "--stage2-latest",
            str(compiler),
            "--ld",
            "cc",
        ],
        cwd=repo_root,
        expect_substr="forbids",
    )
    assert_fails_closed(
        "4-bin --dry-run --zero-c-shim forbidden bin/ out-dir",
        [
            sys.executable,
            str(bins_py),
            "--build-bins",
            "--out-dir",
            str(work_dir / "prefix/bin"),
            "--dry-run",
            "--zero-c-shim",
            "--stage2-latest",
            str(compiler),
        ],
        cwd=repo_root,
        expect_substr="bin/lib",
    )

    print("[5/6] build_all_4_standalone_bins.py --help + --dry-run --zero-c-shim + P82/P84 negative controls PASS (0 C-shim cmds)")


def gate_6_check_all_test_suites_zero_c_shim(
    repo_root: Path, compiler: Path, archive_a: Path, start_o: Path, work_dir: Path
) -> None:
    harness = repo_root / "scripts/check_all_test_suites.sh"
    help_out = run_cmd(["bash", str(harness), "--help"], cwd=repo_root).stdout
    for flag in ("--zero-c-shim", "--ld", "--pure-rt-archive", "--pure-start-obj"):
        if flag not in help_out:
            raise RuntimeError(f"check_all_test_suites.sh --help missing {flag}")

    rtg_pass = work_dir / "z20e_rtg_pass.zed"
    rtg_fail = work_dir / "z20e_rtg_fail.zed"
    rtg_pass.write_text(RTG_PASS_ZED_SRC, encoding="utf-8")
    rtg_fail.write_text(RTG_FAIL_ZED_SRC, encoding="utf-8")

    # Live --run-rtg --zero-c-shim on passing RTG file using staged libzed_rt_pure.a + zed_start.o
    ok_proc = run_cmd(
        [
            "bash",
            str(harness),
            "--run-rtg",
            "--zero-c-shim",
            "--compiler",
            str(compiler),
            "--pure-rt-archive",
            str(archive_a),
            "--pure-start-obj",
            str(start_o),
            "--file",
            str(rtg_pass),
        ],
        cwd=repo_root,
    )
    if "RUN_RTG_SUMMARY:" not in ok_proc.stdout or "executed=1 passed=1" not in ok_proc.stdout or "zero_c_shim=1" not in ok_proc.stdout:
        raise RuntimeError(f"unexpected --run-rtg --zero-c-shim output:\n{ok_proc.stdout}\n{ok_proc.stderr}")

    # Failing RTG test MUST fail closed under --run-rtg --zero-c-shim
    assert_fails_closed(
        "check_all_test_suites.sh --run-rtg --zero-c-shim failing test",
        [
            "bash",
            str(harness),
            "--run-rtg",
            "--zero-c-shim",
            "--compiler",
            str(compiler),
            "--pure-rt-archive",
            str(archive_a),
            "--pure-start-obj",
            str(start_o),
            "--file",
            str(rtg_fail),
        ],
        cwd=repo_root,
        expect_substr="RUN_FAIL",
    )

    # Negative controls: reject --rt-shim, --cc, --ld gcc, missing archive, forbidden C shim
    fake_o = work_dir / "dummy.o"
    fake_o.write_bytes(b"x")
    assert_fails_closed(
        "check_all_test_suites --zero-c-shim forbids --rt-shim",
        [
            "bash",
            str(harness),
            "--run-rtg",
            "--zero-c-shim",
            "--compiler",
            str(compiler),
            "--rt-shim",
            str(fake_o),
            "--file",
            str(rtg_pass),
        ],
        cwd=repo_root,
        expect_substr="forbids --rt-shim",
    )
    assert_fails_closed(
        "check_all_test_suites --zero-c-shim forbids --cc",
        [
            "bash",
            str(harness),
            "--run-rtg",
            "--zero-c-shim",
            "--compiler",
            str(compiler),
            "--cc",
            "gcc",
            "--file",
            str(rtg_pass),
        ],
        cwd=repo_root,
        expect_substr="forbids --cc",
    )
    assert_fails_closed(
        "check_all_test_suites --zero-c-shim forbids --ld gcc",
        [
            "bash",
            str(harness),
            "--run-rtg",
            "--zero-c-shim",
            "--compiler",
            str(compiler),
            "--ld",
            "gcc",
            "--file",
            str(rtg_pass),
        ],
        cwd=repo_root,
        expect_substr="forbids",
    )
    assert_fails_closed(
        "check_all_test_suites --zero-c-shim missing archive",
        [
            "bash",
            str(harness),
            "--run-rtg",
            "--zero-c-shim",
            "--compiler",
            str(compiler),
            "--pure-rt-archive",
            str(work_dir / "missing_libzed_rt_pure.a"),
            "--file",
            str(rtg_pass),
        ],
        cwd=repo_root,
        expect_substr="missing",
    )
    assert_fails_closed(
        "check_all_test_suites --zero-c-shim forbidden rt_shim archive",
        [
            "bash",
            str(harness),
            "--run-rtg",
            "--zero-c-shim",
            "--compiler",
            str(compiler),
            "--pure-rt-archive",
            str(work_dir / "rt_shim.o"),
            "--file",
            str(rtg_pass),
        ],
        cwd=repo_root,
        expect_substr="forbids",
    )
    # P84(4): Refuse --zero-c-shim with --check-only or non-x86_64 targets
    assert_fails_closed(
        "P84(4) check_all_test_suites --zero-c-shim refuses --check-only",
        [
            "bash",
            str(harness),
            "--check-only",
            "--zero-c-shim",
            "--compiler",
            str(compiler),
            "--file",
            str(rtg_pass),
        ],
        cwd=repo_root,
        expect_substr="cannot be combined with --check-only",
    )
    for bad_tgt in ("wasm32-wasi", "mips64-linux"):
        assert_fails_closed(
            f"P84(4) check_all_test_suites --zero-c-shim refuses {bad_tgt}",
            [
                "bash",
                str(harness),
                "--run-rtg",
                "--zero-c-shim",
                "--target",
                bad_tgt,
                "--compiler",
                str(compiler),
                "--file",
                str(rtg_pass),
            ],
            cwd=repo_root,
            expect_substr="native ELF/Mach-O/PE targets only",
        )
    # P84(1): Pure archive inside x-libc/rt_shim_build_dir works in check_all_test_suites.sh
    tricky_ar = work_dir / "x-libc" / "rt_shim_build_dir" / "libzed_rt_pure.a"
    tricky_st = work_dir / "x-libc" / "rt_shim_build_dir" / "zed_start.o"
    ok_tricky = run_cmd(
        [
            "bash",
            str(harness),
            "--run-rtg",
            "--zero-c-shim",
            "--compiler",
            str(compiler),
            "--pure-rt-archive",
            str(tricky_ar),
            "--pure-start-obj",
            str(tricky_st),
            "--file",
            str(rtg_pass),
        ],
        cwd=repo_root,
    )
    if "executed=1 passed=1" not in ok_tricky.stdout:
        raise RuntimeError(f"P84(1) regression in check_all_test_suites.sh:\n{ok_tricky.stdout}")

    print("[6/6] check_all_test_suites.sh --run-rtg --zero-c-shim live exec + P84 negative controls PASS")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Stage Z20e live verification for zero-C-shim release, 4-bin, and test harness scripts."
    )
    env_comp = os.environ.get("ZED_STAGE2_COMPILER", "").strip()
    ap.add_argument(
        "--compiler",
        type=Path,
        default=Path(env_comp) if env_comp else None,
        help="Path to executable stage2 Zed compiler (required unless ZED_STAGE2_COMPILER is set; no fixed /tmp default).",
    )
    args = ap.parse_args(argv)
    if args.compiler is None:
        ap.error("--compiler <path> is required (or set ZED_STAGE2_COMPILER; refusing fixed /tmp/stage2_latest default)")
    repo_root = Path(__file__).resolve().parent.parent

    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(f"Linux x86_64 host required, got {platform.system()} {platform.machine()}")
    if not args.compiler.is_file() or not os.access(args.compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {args.compiler}")

    work_dir = Path(tempfile.mkdtemp(prefix="z20e_release_zero_c_shim_"))
    try:
        gate_1_syntax_checks(repo_root, work_dir)
        stage_dir = work_dir / "pure_rt_stage"
        archive_a, start_o = gate_2_stage_pure_rt(repo_root, args.compiler, stage_dir)
        gate_3_live_link_and_exec(repo_root, args.compiler, archive_a, start_o, work_dir)
        gate_4_release_script_controls(repo_root, args.compiler, archive_a, start_o, work_dir)
        gate_5_four_bin_dry_run_and_controls(repo_root, args.compiler, archive_a, start_o, work_dir)
        gate_6_check_all_test_suites_zero_c_shim(repo_root, args.compiler, archive_a, start_o, work_dir)
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)

    print(
        "STAGE_Z20E_RELEASE_ZERO_C_SHIM_VERIFICATION_OK "
        "(6/6 gates PASS: syntax, stage-pure-rt lib/zed/rt, live ld+ld.lld -static -nostdlib env -i exec, "
        "0 leaks, negative controls, 4-bin --dry-run --zero-c-shim, check_all_test_suites --run-rtg --zero-c-shim)"
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        raise SystemExit(1)
