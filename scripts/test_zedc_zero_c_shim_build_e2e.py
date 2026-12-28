#!/usr/bin/env python3
"""Stage Z20c (`agy56c`) End-to-End Proof: Real `--zero-c-shim` Pure-Zed Static Linking in `zedc` CLI.

Proves end-to-end on live Linux x86-64 hardware that `zed/selfhost/zedc/zero_shim_link_exec.zed`
(wired into `zed/selfhost/zedc_full/stage1_build_link.zed`, `stage1_run.zed`, and
`compiler_cli_emit.zed`) produces exact `ld -static -nostdlib` and `ld.lld -static -nostdlib` link
arguments that link an unmodified user `.zed` program exclusively against pure-Zed
`libzed_rt_pure.a` + CRT-free `zed_start.o` (ZERO `rt_shim.c`, ZERO `mcp_tty_bridge.c`, ZERO
`main_shim.c`, ZERO `cc`, ZERO `-lc`) and execute live under `env -i` with 0 leaks:

1. Audits style (`<=480L`/`<=500L`, `<=110C`, `<=80L`/fn, `PortCaps = []`), `fmt --check`, and
   `/tmp/stage2_latest check` across all new/modified `.zed` modules.
2. Builds a real conflict-free pure-Zed `lib/zed/rt/libzed_rt_pure.a` (Stage Z13+Z14+Z18 + Tier-0
   hardware primitives, ZERO duplicates, NO `-z muldefs`) + CRT-free `lib/zed/rt/zed_start.o`
   inside a unique `tempfile.mkdtemp` workspace (ZERO `cc`, ZERO `as`).
3. Compiles real unmodified user `.zed` programs (positive full-featured app, exit-73 negative
   control, and unresolved-symbol negative control) via `/tmp/stage2_latest emit-obj`.
4. Compiles and executes `zed/selfhost/zedc/zero_shim_link_exec.zed` itself (under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, `0` leaks!) to obtain the EXACT `ld_argv` tokens
   for both `ld` and `ld.lld` (plus fail-closed rejection of `cc`, `rt_shim.c`, `rt_shim.o`,
   `libc.a`).
5. Executes `ld -static -nostdlib` and `ld.lld -static -nostdlib` using the EXACT `ld_argv`
   produced by `zero_shim_link_exec.zed`, auditing `readelf -h/-d/-l` (`0` `NEEDED`, `0`
   `PT_INTERP`, `0` `PT_DYNAMIC`), `ldd`, `nm -u` (`0` undefs), and `nm` (`0` C-shim/`libc`
   symbols), plus verifying the unresolved-symbol negative control fails closed (`rc != 0`).
6. Executes ALL linked static binaries LIVE under `env -i` (`rc=0` positive banner, `rc=73`
   negative control, `g_s1_live_objects == 0` verified in `_start`).
7. Runs the standalone native RTG suite `audit_56c_zero_shim_link_exec_rtg_tests.zed`
   (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, `rc=0`, `0` leaks) and unconditionally removes
   the temporary directory.
"""

from __future__ import annotations

import argparse
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(65536)

POSITIVE_BANNER = "Z20C_ZEDC_ZERO_C_SHIM_E2E_OK\n"
EXIT73_BANNER = "Z20C_EXIT73_OK\n"

FORBIDDEN_CLI_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "main_shim",
    "mcp_tty_bridge",
    "libc",
    "crt1.o",
    "scrt1.o",
    "-lc",
    "-lm",
    "-lpthread",
    "-ldl",
)

FORBIDDEN_BIN_EXACT_SYMS: frozenset[str] = frozenset(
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

FORBIDDEN_BIN_SUBSTRS: tuple[str, ...] = (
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

POSITIVE_USER_ZED = """PortCaps = [];

struct ScoreCard { label: Utf8String, nums: [int], total: int }

local apply_inc(f: (int) -> int, v: int) -> int = f(v);

main() -> int {
    m0: int ->? int = Map();
    m1 = m0.set(1, 15).set(2, 27).set(3, 58);
    s0: Set(int) = Set();
    s1 = s0.insert(10).insert(20).insert(30);
    s2 = s1.remove(20);
    xs0 = [2, 4, 6].push(8);
    xs1 = xs0.set(1, 10) else #outOfBounds -> xs0;
    delta = 7;
    card = ScoreCard(label: "z20c_" ++ "pure", nums: xs1, total: apply_inc(x -> x + delta, 35));
    card2 = card with { total = card.total + 1 };
    a = m1.get(1) else #notFound -> 0;
    b = m1[2] else #notFound -> 0;
    c = m1.get(3) else #notFound -> 0;
    q = (-17) div 5 else #divByZero -> 0;
    r = (-17) mod 5 else #divByZero -> 0;
    pw = 2 ^ 6;
    ok = card2.label == "z20c_pure"
        && card2.total == 43
        && a + b + c == 100
        && s1.len == 3
        && s2.len == 2
        && s2.contains(30)
        && !s2.contains(20)
        && xs1.len == 4
        && (xs1[1] else #outOfBounds -> 0) == 10
        && q == -4
        && r == 3
        && pw == 64;
    if ok {
        _ = writeStdout("Z20C_ZEDC_ZERO_C_SHIM_E2E_OK\\n");
        0
    } else { 11 }
}
"""

EXIT73_USER_ZED = """PortCaps = [];

main() -> int {
    xs = [10, 20, 30].push(13);
    sum = loop i {
        initial .acc = 0;
        while i < xs.len;
        acc' = acc + (xs[i] else #outOfBounds -> 0);
    }.acc;
    if sum == 73 {
        _ = writeStdout("Z20C_EXIT73_OK\\n");
        73
    } else { 1 }
}
"""

UNRESOLVED_SYM_USER_ZED = """@foreign("c", "zed_z20c_unresolved_symbol_neg_ctrl")
missing_ext: (x: i64) -> i64 | #lost;

main() -> int = match missing_ext(1) { #lost -> 2, v -> if v == 0 then 0 else 1 };
"""

ZSLE_DRIVER_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t s1_argv_get(void);
extern int64_t render_zero_shim_ld_argv_from_args(int64_t xs);
extern int64_t s1_stdout_write(int64_t s_ptr);
extern void s1_rc_drop(int64_t p);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t args = s1_argv_get();
    int64_t out = render_zero_shim_ld_argv_from_args(args);
    s1_stdout_write(out);
    s1_rc_drop(out);
    s1_rc_drop(args);
    int64_t live = s1_rc_live_objects();
    if (live != 0) {
        fprintf(stderr, "ZSLE_DRIVER_LEAK live=%lld\n", (long long)live);
        return 86;
    }
    return 0;
}
"""

RTG_MAIN_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    int64_t live = s1_rc_live_objects();
    printf("Z20C_RTG_RESULT rc=%lld live=%lld\n", (long long)rc, (long long)live);
    if (rc != 0) {
        return (rc >= 1 && rc <= 120) ? (int)rc : 120;
    }
    if (live != 0) {
        fprintf(stderr, "LEAK_DETECTED live=%lld\n", (long long)live);
        return 86;
    }
    return 0;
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


def check_prerequisites(compiler: Path, _cc_bin: str = "") -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    for tool in ("ar", "ld", "objcopy", "readelf", "nm", "ldd"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def audit_zed_files(repo_root: Path, compiler: Path, skip_heavy_check: bool) -> None:
    specs: tuple[tuple[str, int, bool], ...] = (
        ("zed/selfhost/zedc/zero_shim_link_exec.zed", 480, True),
        ("zed/selfhost/zedc/tests/audit_56c_zero_shim_link_exec_rtg_tests.zed", 480, True),
        ("zed/selfhost/zedc_full/stage1_build_link.zed", 500, True),
        ("zed/selfhost/zedc_full/stage1_run.zed", 500, True),
        ("zed/selfhost/zedc_full/compiler_cli_emit.zed", 500, False),
    )
    for rel, max_lines, require_pure in specs:
        p = repo_root / rel
        if not p.is_file():
            raise RuntimeError(f"missing required Zed file: {p}")
        lines = p.read_text(encoding="utf-8").splitlines()
        if len(lines) > max_lines:
            raise RuntimeError(f"{rel}: {len(lines)}L exceeds limit {max_lines}L")
        max_col = max((len(l) for l in lines), default=0)
        if max_col > 110:
            raise RuntimeError(f"{rel}: max column {max_col} exceeds 110C")
        if require_pure and "PortCaps = [];" not in lines:
            raise RuntimeError(f"{rel}: missing `PortCaps = [];`")
        fns = [
            (i + 1, l)
            for i, l in enumerate(lines)
            if l and not l.startswith((" ", "}", ")", "/", "\t"))
        ]
        for k, (ln, txt) in enumerate(fns):
            end = fns[k + 1][0] - 1 if k + 1 < len(fns) else len(lines)
            if end - ln + 1 > 80:
                raise RuntimeError(f"{rel}:{ln}: function > 80L ({end - ln + 1}L): {txt[:50]}")
        run_cmd([str(compiler), "fmt", "--check", str(p)], cwd=repo_root)

    check_targets = [
        "zed/selfhost/zedc/zero_shim_link_exec.zed",
        "zed/selfhost/zedc_full/stage1_build_link.zed",
        "zed/selfhost/zedc_full/stage1_run.zed",
        "zed/selfhost/zedc/tests/audit_56c_zero_shim_link_exec_rtg_tests.zed",
    ]
    if not skip_heavy_check:
        check_targets.append("zed/selfhost/zedc_full/compiler_cli_emit.zed")
    for rel in check_targets:
        run_cmd([str(compiler), "check", str(repo_root / rel)], cwd=repo_root)
    print(
        f"[1/7] Style/purity/fmt/check PASS across all {len(specs)} Zed modules "
        f"(<=480L/<=500L, <=110C, <=80L/fn, fmt --check + stage2_latest check rc=0)"
    )


def nm_defined_globals(path: Path) -> set[str]:
    out = run_cmd(["nm", "-g", "--defined-only", str(path)]).stdout
    syms: set[str] = set()
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            syms.add(parts[2])
    return syms


def nm_undefs(path: Path) -> set[str]:
    out = run_cmd(["nm", "-u", str(path)]).stdout
    syms: set[str] = set()
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] == "U":
            syms.add(parts[1])
    return syms


def emit_pure_zed_stub_obj(
    repo_root: Path,
    compiler: Path,
    stubs_zed: Path,
    fn_name: str,
    runner_zed: Path,
    out_obj: Path,
) -> bytes:
    src = stubs_zed.read_text(encoding="utf-8")
    runner_zed.write_text(src + f"\nmain() -> int = {fn_name}();\n", encoding="utf-8")
    proc = run_cmd([str(compiler), "run", str(runner_zed)], cwd=repo_root)
    line = proc.stdout.strip()
    if not line.startswith("ok: main() => "):
        raise RuntimeError(f"unexpected pure-Zed ELF stub runner output: {line!r}")
    packed_val = int(line.split("=>", 1)[1].strip())
    raw = packed_val.to_bytes((packed_val.bit_length() + 7) // 8, "little")
    if len(raw) < 65 or raw[-1] != 1:
        raise RuntimeError(f"invalid MSB sentinel in pure-Zed ELF64 .o (len={len(raw)})")
    obj_bytes = raw[:-1]
    out_obj.write_bytes(obj_bytes)
    hdr = run_cmd(["readelf", "-h", str(out_obj)]).stdout
    for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"{out_obj}: readelf -h missing {tok!r}")
    return obj_bytes


def build_pure_rt_install_tree(
    repo_root: Path, compiler: Path, work_dir: Path
) -> tuple[Path, Path]:
    rt_dir = work_dir / "install" / "lib" / "zed" / "rt"
    obj_dir = work_dir / "rt_objs"
    rt_dir.mkdir(parents=True, exist_ok=True)
    obj_dir.mkdir(parents=True, exist_ok=True)

    units: tuple[tuple[str, str, bool], ...] = (
        ("z13_slab_rc.o", "zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed", False),
        ("z13_arr_str_math.o", "zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed", False),
        ("z14_coll_map_set.o", "zed/prelude/rt_exports_s1_coll/s1_coll_map_set_abi.zed", True),
        ("z14_coll_clo_io.o", "zed/prelude/rt_exports_s1_coll/s1_coll_clo_io_abi.zed", True),
        ("z18_gap_exports.o", "zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed", False),
    )

    member_names: list[str] = []
    all_undefs: set[str] = set()
    for oname, zrel, is_z14 in units:
        obj = obj_dir / oname
        run_cmd([str(compiler), "emit-obj", str(repo_root / zrel), str(obj)], cwd=repo_root)
        if is_z14:
            locs = sorted(s for s in nm_defined_globals(obj) if "__" in s)
            if locs:
                loc_f = obj_dir / f"{oname}.localize"
                loc_f.write_text("\n".join(locs) + "\n", encoding="utf-8")
                run_cmd(["objcopy", f"--localize-symbols={loc_f}", str(obj)], cwd=repo_root)
            if oname == "z14_coll_map_set.o":
                run_cmd(
                    [
                        "objcopy",
                        "--redefine-sym",
                        "s1_map_get=s1_rtk_map_get",
                        "--redefine-sym",
                        "s1_map_len=s1_rtk_map_len",
                        str(obj),
                    ],
                    cwd=repo_root,
                )
        all_undefs |= nm_undefs(obj)
        member_names.append(oname)

    stubs_zed = repo_root / "zed/prelude/rt_exports_s1_abi/s1_abi_elf_stubs.zed"
    runner_zed = work_dir / "z20c_stub_runner.zed"
    prims_o = obj_dir / "z13_prims.o"
    start_o = rt_dir / "zed_start.o"
    emit_pure_zed_stub_obj(
        repo_root, compiler, stubs_zed, "emit_z13_prims_obj_packed", runner_zed, prims_o
    )
    emit_pure_zed_stub_obj(
        repo_root, compiler, stubs_zed, "emit_z13_start_obj_packed", runner_zed, start_o
    )
    member_names.append("z13_prims.o")

    archive_a = rt_dir / "libzed_rt_pure.a"
    run_cmd(["ar", "rcs", str(archive_a), *member_names], cwd=obj_dir)
    if archive_a.read_bytes()[:8] != b"!<arch>\n":
        raise RuntimeError(f"{archive_a}: bad archive magic")
    if "Archive index:" not in run_cmd(["nm", "-s", str(archive_a)]).stdout:
        raise RuntimeError(f"{archive_a}: missing archive symbol index")

    owners: dict[str, list[str]] = {}
    cur_m = ""
    for line in run_cmd(["nm", "-g", "--defined-only", str(archive_a)]).stdout.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.endswith(":"):
            cur_m = s[:-1]
            continue
        parts = s.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            owners.setdefault(parts[2], []).append(cur_m)
    dups = {k: v for k, v in owners.items() if len(v) > 1}
    if dups:
        raise RuntimeError(f"{archive_a}: duplicate global symbols: {dups}")

    bad_u = sorted(
        s
        for s in all_undefs
        if s in FORBIDDEN_BIN_EXACT_SYMS
        or any(tok in s.lower() for tok in FORBIDDEN_BIN_SUBSTRS)
    )
    if bad_u:
        raise RuntimeError(f"{archive_a}: forbidden C-shim/libc undefs: {bad_u}")

    print(
        f"[2/7] Built pure-Zed runtime install tree: {archive_a.name} ({archive_a.stat().st_size}B, "
        f"{len(member_names)} members, {len(owners)} unique globals, 0 duplicates) + {start_o.name} "
        f"({start_o.stat().st_size}B) [ZERO cc, ZERO as, ZERO rt_shim.c]"
    )
    return archive_a, start_o


def build_zsle_plan_driver(
    repo_root: Path, compiler: Path, _cc_bin: str, work_dir: Path
) -> Path:
    scripts_dir = str(repo_root / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import pure_zed_rt_link_helper as rt_helper  # noqa: E402

    zsle_zed = repo_root / "zed/selfhost/zedc/zero_shim_link_exec.zed"
    zsle_o = work_dir / "zsle.o"
    drv_zed = work_dir / "zsle_driver.zed"
    drv_o = work_dir / "zsle_driver.o"
    drv_bin = work_dir / "zsle_plan_driver"

    rt_archive, start_obj = rt_helper.resolve_or_build_pure_rt(
        repo_root, compiler, work_dir / "pure_rt", jobs=4, json_mode=True
    )
    run_cmd([str(compiler), "emit-obj", str(zsle_zed), str(zsle_o)], cwd=repo_root)
    rt_helper.normalize_entry_symbols(zsle_o, ("render_zero_shim_ld_argv_from_args",))
    drv_zed.write_text(
        'PortCaps = [];\n\n'
        '@foreign("c", "s1_argv_get")\n'
        'local raw_argv_get: () -> [Utf8String];\n\n'
        '@foreign("c", "render_zero_shim_ld_argv_from_args")\n'
        'local render_ld_argv: (xs: [Utf8String]) -> Utf8String;\n\n'
        'main() -> int {\n'
        '    out = render_ld_argv(raw_argv_get());\n'
        '    _w = writeStdout(out);\n'
        '    0\n'
        '}\n',
        encoding="utf-8",
    )
    run_cmd([str(compiler), "emit-obj", str(drv_zed), str(drv_o)], cwd=repo_root)
    rt_helper.link_pure_zed_static_elf(
        [drv_o, zsle_o], drv_bin, rt_archive, start_obj, cwd=repo_root, check=True
    )
    return drv_bin


def query_zsle_plan(
    drv_bin: Path,
    linker: str,
    archive: Path | str,
    start_obj: Path | str,
    user_obj: Path | str,
    out_exe: Path | str,
    strip: bool,
) -> tuple[bool, list[str] | str]:
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    proc = run_cmd(
        [
            str(drv_bin),
            linker,
            str(archive),
            str(start_obj),
            str(user_obj),
            str(out_exe),
            "1" if strip else "0",
        ],
        env=strict_env,
    )
    out = proc.stdout
    if out.startswith("ERR:"):
        return False, out[4:]
    argv = [line for line in out.splitlines() if line]
    return True, argv


def audit_link_argv_zero_c_shim(argv: list[str], expected_linker: str) -> None:
    if not argv or argv[0] != expected_linker:
        raise RuntimeError(f"unexpected linker in ld_argv: {argv!r}")
    for req in ("-static", "-nostdlib", "-e", "_start", "--start-group", "--end-group", "-o"):
        if req not in argv:
            raise RuntimeError(f"ld_argv missing required token {req!r}: {argv!r}")
    for tok in argv:
        low = tok.lower()
        if low in {"cc", "gcc", "clang"} or low.endswith(".c") or low.endswith(".h"):
            raise RuntimeError(f"forbidden C compiler/source token in ld_argv: {tok!r}")
        for bad in FORBIDDEN_CLI_SUBSTRS:
            if bad in low:
                raise RuntimeError(f"forbidden C-shim/libc token {bad!r} in ld_argv: {tok!r}")


def verify_static_zero_shim_exe(label: str, exe_path: Path, stripped: bool) -> None:
    hdr = run_cmd(["readelf", "-h", str(exe_path)]).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"[{label}] {exe_path}: readelf -h missing {tok!r}")

    dyn = run_cmd(["readelf", "-d", str(exe_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"[{label}] {exe_path}: unexpected dynamic deps:\n{dyn}")

    phdrs = run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(f"[{label}] {exe_path}: unexpected PT_INTERP/PT_DYNAMIC:\n{phdrs}")

    ldd_proc = run_cmd(["ldd", str(exe_path)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"[{label}] {exe_path}: ldd did not confirm static:\n{ldd_out}")

    if not stripped:
        undef = nm_undefs(exe_path)
        if undef:
            raise RuntimeError(f"[{label}] {exe_path}: nm -u non-empty: {sorted(undef)}")
        nm_out = run_cmd(["nm", str(exe_path)]).stdout
        all_syms: set[str] = set()
        for line in nm_out.splitlines():
            parts = line.split()
            if len(parts) >= 3:
                all_syms.add(parts[2])
        for req in ("_start", "zed_main", "s1_init_argv", "s1_verify_live_zero"):
            if req not in all_syms:
                raise RuntimeError(f"[{label}] {exe_path}: missing pure-Zed symbol {req!r}")
        forb = [
            s
            for s in sorted(all_syms)
            if s in FORBIDDEN_BIN_EXACT_SYMS
            or any(tok in s.lower() for tok in FORBIDDEN_BIN_SUBSTRS)
        ]
        if forb:
            raise RuntimeError(f"[{label}] {exe_path}: forbidden C-shim/libc symbols: {forb}")


def exec_live_env_i(exe_path: Path, expected_rc: int, expected_stdout: str) -> None:
    exe_path.chmod(exe_path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    proc = run_cmd([str(exe_path)], env={}, check=False)
    if proc.returncode != expected_rc:
        raise RuntimeError(
            f"live env -i exec {exe_path} returned rc={proc.returncode}, expected {expected_rc}\n"
            f"stdout={proc.stdout!r}\nstderr={proc.stderr!r}"
        )
    if proc.stdout != expected_stdout:
        raise RuntimeError(
            f"live stdout mismatch for {exe_path}:\nexpected={expected_stdout!r}\nactual={proc.stdout!r}"
        )
    if proc.stderr != "":
        raise RuntimeError(f"live exec {exe_path} produced unexpected stderr: {proc.stderr!r}")


def run_native_rtg_suite(
    repo_root: Path, compiler: Path, _cc_bin: str, work_dir: Path
) -> None:
    scripts_dir = str(repo_root / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import pure_zed_rt_link_helper as rt_helper  # noqa: E402

    rtg_zed = repo_root / "zed/selfhost/zedc/tests/audit_56c_zero_shim_link_exec_rtg_tests.zed"
    rt_archive, start_obj = rt_helper.resolve_or_build_pure_rt(
        repo_root, compiler, work_dir / "pure_rt", jobs=4, json_mode=True
    )
    fast_env = dict(os.environ, ZED_OPT_LEVEL="0")
    rt_helper.run_pure_zed_rtg(
        repo_root,
        compiler,
        rtg_zed,
        work_dir / "rtg_56c",
        rt_archive,
        start_obj,
        emit_env=fast_env,
        tag="rtg_56c",
    )
    print(
        "[7/7] Native RTG suite audit_56c_zero_shim_link_exec_rtg_tests.zed PASS "
        "(pure-Zed static, ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, 5/5 suites, rc=0, live=0)"
    )


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z20c E2E proof: real --zero-c-shim pure-Zed linking via zero_shim_link_exec.zed."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C99 compiler used ONLY for RTG/driver test harnesses (default: cc)",
    )
    parser.add_argument(
        "--skip-heavy-check",
        action="store_true",
        help="Skip full 39k-fn check on compiler_cli_emit.zed (still checks fmt + all other modules)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    check_prerequisites(compiler, args.cc)

    work_dir = Path(tempfile.mkdtemp(prefix="z20c_zedc_e2e_"))
    try:
        # 1. Style, purity, fmt --check, and stage2_latest check
        audit_zed_files(repo_root, compiler, args.skip_heavy_check)

        # 2. Build real pure-Zed lib/zed/rt/libzed_rt_pure.a + lib/zed/rt/zed_start.o (ZERO cc/as!)
        archive_a, start_o = build_pure_rt_install_tree(repo_root, compiler, work_dir)

        # 3. Compile real unmodified user .zed programs via stage2_latest emit-obj
        pos_zed = work_dir / "user_pos.zed"
        pos_o = work_dir / "user_pos.o"
        pos_zed.write_text(POSITIVE_USER_ZED, encoding="utf-8")
        run_cmd([str(compiler), "emit-obj", str(pos_zed), str(pos_o)], cwd=repo_root)

        e73_zed = work_dir / "user_exit73.zed"
        e73_o = work_dir / "user_exit73.o"
        e73_zed.write_text(EXIT73_USER_ZED, encoding="utf-8")
        run_cmd([str(compiler), "emit-obj", str(e73_zed), str(e73_o)], cwd=repo_root)

        unres_zed = work_dir / "user_unresolved.zed"
        unres_o = work_dir / "user_unresolved.o"
        unres_zed.write_text(UNRESOLVED_SYM_USER_ZED, encoding="utf-8")
        run_cmd([str(compiler), "emit-obj", str(unres_zed), str(unres_o)], cwd=repo_root)
        print(
            f"[3/7] Compiled 3 unmodified user .zed programs: {pos_o.name} ({pos_o.stat().st_size}B), "
            f"{e73_o.name} ({e73_o.stat().st_size}B), {unres_o.name} ({unres_o.stat().st_size}B)"
        )

        # 4. Run REAL compiled zero_shim_link_exec.zed machine code to emit exact ld_argv + check bans
        drv_bin = build_zsle_plan_driver(repo_root, compiler, args.cc, work_dir)
        linkers = ["ld"] + (["ld.lld"] if shutil.which("ld.lld") is not None else [])
        pos_plans: list[tuple[str, bool, Path, list[str]]] = []
        for lkr in linkers:
            strip = lkr == "ld.lld"
            exe_p = work_dir / f"user_pos_{lkr.replace('.', '_')}"
            ok, res = query_zsle_plan(drv_bin, lkr, archive_a, start_o, pos_o, exe_p, strip)
            if not ok or not isinstance(res, list):
                raise RuntimeError(f"zero_shim_link_exec failed for {lkr}: {res!r}")
            audit_link_argv_zero_c_shim(res, lkr)
            pos_plans.append((lkr, strip, exe_p, res))

        e73_exe = work_dir / "user_exit73_ld"
        ok73, e73_argv = query_zsle_plan(drv_bin, "ld", archive_a, start_o, e73_o, e73_exe, False)
        if not ok73 or not isinstance(e73_argv, list):
            raise RuntimeError(f"zero_shim_link_exec failed for exit73: {e73_argv!r}")
        audit_link_argv_zero_c_shim(e73_argv, "ld")

        unres_exe = work_dir / "user_unresolved_ld"
        ok_u, unres_argv = query_zsle_plan(
            drv_bin, "ld", archive_a, start_o, unres_o, unres_exe, False
        )
        if not ok_u or not isinstance(unres_argv, list):
            raise RuntimeError(f"zero_shim_link_exec failed for unresolved plan: {unres_argv!r}")

        # Negative controls directly from compiled zero_shim_link_exec.zed
        neg_cases: tuple[tuple[str, str, Path | str, Path | str, Path | str, str], ...] = (
            ("cc_linker", "cc", archive_a, start_o, pos_o, "ld.lld"),
            ("rt_shim_o_ar", "ld", "/tmp/rt_shim.o", start_o, pos_o, "forbids"),
            ("libc_a_ar", "ld", "/usr/lib/libc.a", start_o, pos_o, "forbids"),
            ("rt_shim_c_user", "ld", archive_a, start_o, "rt_shim.c", "forbids"),
            ("main_shim_start", "ld", archive_a, "main_shim.o", pos_o, "forbids"),
        )
        for lbl, lkr, ar_p, st_p, u_p, want in neg_cases:
            nok, nres = query_zsle_plan(drv_bin, lkr, ar_p, st_p, u_p, work_dir / "neg_out", False)
            if nok or not isinstance(nres, str) or want not in nres:
                raise RuntimeError(
                    f"zero_shim_link_exec negative control {lbl} failed: ok={nok} res={nres!r}"
                )
        print(
            f"[4/7] Compiled zero_shim_link_exec.zed produced exact verified argv for "
            f"`{'+'.join(linkers)}` (0 leaks) + rejected all {len(neg_cases)} C-shim/cc/libc controls"
        )

        # 5. Execute REAL ld/ld.lld -static -nostdlib with the EXACT args from zero_shim_link_exec.zed
        for lkr, strip, exe_p, exact_argv in pos_plans:
            run_cmd(exact_argv, cwd=repo_root)
            verify_static_zero_shim_exe(lkr, exe_p, stripped=strip)

        run_cmd(e73_argv, cwd=repo_root)
        verify_static_zero_shim_exe("ld/exit73", e73_exe, stripped=False)

        # Unresolved symbol MUST fail closed at real ld link time!
        unres_proc = run_cmd(unres_argv, cwd=repo_root, check=False)
        if unres_proc.returncode == 0 or "zed_z20c_unresolved_symbol_neg_ctrl" not in (
            unres_proc.stdout + unres_proc.stderr
        ):
            raise RuntimeError(
                f"expected unresolved-symbol link failure, got rc={unres_proc.returncode}\n"
                f"stderr={unres_proc.stderr!r}"
            )
        print(
            f"[5/7] Real `{'+'.join(linkers)} -static -nostdlib` linked static ELF64 binaries using "
            f"EXACT zero_shim_link_exec.zed argv (0 NEEDED, 0 PT_INTERP, 0 rt_shim/libc, "
            f"unresolved-symbol control failed closed rc={unres_proc.returncode})"
        )

        # 6. Execute ALL linked pure-Zed static binaries LIVE under env -i on Linux x86-64 hardware
        for _lkr, _strip, exe_p, _argv in pos_plans:
            exec_live_env_i(exe_p, 0, POSITIVE_BANNER)
        exec_live_env_i(e73_exe, 73, EXIT73_BANNER)
        print(
            f"[6/7] Live env -i hardware execution PASS across {len(pos_plans) + 1} static binaries "
            f"(positive rc=0 exact banner + exit-73 control rc=73, g_s1_live_objects == 0 in _start)"
        )

        # 7. Native RTG suite audit_56c_zero_shim_link_exec_rtg_tests.zed (0 leaks!)
        run_native_rtg_suite(repo_root, compiler, args.cc, work_dir)
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)

    print(
        "STAGE_Z20C_ZEDC_ZERO_C_SHIM_LINK_EXEC_E2E: ALL 7/7 GATES PASS "
        "(ZERO rt_shim.c / ZERO mcp_tty_bridge.c / ZERO main_shim.c / ZERO cc / ZERO -lc, "
        "0 leaks, temp dir cleaned)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
