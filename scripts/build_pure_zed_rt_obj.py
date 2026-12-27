#!/usr/bin/env python3
"""Stage Z6 Real Compiled Pure-Zed Runtime Object (`libzed_rt_pure.o`) Hardware Proof.

Proves end-to-end physical replacement of `rt_shim.o` + `main_shim.o` on Linux x86-64 hardware
with ZERO `cc`, ZERO `rt_shim.c`, ZERO `rt_shim.o`, ZERO `main_shim.c`, ZERO `main_shim.o`,
ZERO `mcp_tty_bridge.c`, and ZERO `libc`:

1. Compiles `zed/prelude/rt_exports/rt_export_core_abi.zed` with `/tmp/stage2_latest emit-obj`
   into `/tmp/z6_libzed_rt_pure.o` and verifies all 10 required `s1_*` ABI exports.
2. Compiles `zed/prelude/rt_exports/sample_zero_shim_prog.zed` with `/tmp/stage2_latest emit-obj`
   into `/tmp/z6_user.o`.
3. Executes pure-Zed `zed/prelude/rt_exports/rt_export_elf_glue.zed` via `/tmp/stage2_latest run`
   (ZERO C compiler, ZERO assembler) to generate the CRT-free `_start` + Linux x86-64 syscall +
   core scalar trampoline ELF64 relocatable object `/tmp/z6_start_rt.o`.
4. Links `/tmp/z6_start_rt.o` + `/tmp/z6_user.o` with `ld -static -nostdlib` -> `/tmp/z6_pure_zed_exe`,
   verifies ZERO dynamic dependencies (`0` `NEEDED`) and ZERO `rt_shim`/`libc` symbols, and
   executes `/tmp/z6_pure_zed_exe` live under `env -i` asserting `rc == 0`.
5. Compiles a standalone exit-42 Zed program exercising `^` (`UND s1_int_pow`), links
   `/tmp/z6_start_rt.o` + `/tmp/z6_libzed_rt_pure.o` + `/tmp/z6_exit42.o` with
   `ld -static -nostdlib` -> `/tmp/z6_pure_zed_exit42` (verifying strong `libzed_rt_pure.o`
   `s1_init_argv` & `s1_int_pow` override the weak trampolines), and executes live under `env -i`
   asserting `rc == 42`.
6. Cleans all `/tmp/z6_*` temporaries in `finally`.
"""

from __future__ import annotations

import argparse
import os
import platform
import shutil
import stat
import subprocess
import sys
from pathlib import Path

REQUIRED_CORE_ABI_SYMS: tuple[str, ...] = (
    "s1_init_argv",
    "s1_int_div",
    "s1_int_mod",
    "s1_int_pow",
    "s1_rc_live_count",
    "s1_rt_slab_alloc_sim",
    "s1_rt_rc_dup_sim",
    "s1_rt_rc_drop_sim",
    "s1_dense_get_u",
    "s1_dense_set_u",
)

REQUIRED_START_RT_SYMS: tuple[str, ...] = (
    "_start",
    "__rt_syscall6",
    "__rt_sys_write",
    "__rt_sys_mmap",
    "__rt_sys_munmap",
    "__rt_sys_exit_group",
    "s1_init_argv",
    "s1_int_return_main",
    "g_s1_bigint_active",
)

FORBIDDEN_SYMBOL_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "main_shim",
    "mcp_tty_bridge",
    "libc",
    "__libc_start_main",
    "crt1",
    "glibc",
    "dlopen",
)

FORBIDDEN_EXACT_SYMS: frozenset[str] = frozenset(
    {"malloc", "calloc", "realloc", "free", "printf", "fprintf", "puts", "exit", "abort", "main"}
)

EXIT42_ZED_SRC = """PortCaps = [];

compute_term(x: int) -> int = x ^ 5 + 10;

main() -> int {
    total = loop i {
        initial .acc = 0;
        while i < 3;
        acc' = acc + compute_term(i);
    }.acc;
    if total == 63 { 42 } else { 1 }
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


def check_prerequisites(compiler: Path) -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    for tool in ("ld", "readelf", "nm", "ldd", "objdump"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def parse_readelf_sym_sizes(path: Path) -> dict[str, tuple[int, str, str]]:
    """Returns `{sym_name: (size, bind, ndx)}` from `readelf -sW`."""
    out = run_cmd(["readelf", "-sW", str(path)]).stdout
    syms: dict[str, tuple[int, str, str]] = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 8 and parts[0].endswith(":"):
            try:
                size = int(parts[2], 0)
            except ValueError:
                continue
            bind = parts[4]
            ndx = parts[6]
            name = parts[7]
            if name:
                syms[name] = (size, bind, ndx)
    return syms


def generate_start_rt_obj_pure_zed(
    repo_root: Path, compiler: Path, runner_zed: Path, out_obj: Path
) -> bytes:
    """Runs pure-Zed `rt_export_elf_glue.zed` via `stage2_latest run` (ZERO cc/as/rt_shim)."""
    glue_zed = repo_root / "zed/prelude/rt_exports/rt_export_elf_glue.zed"
    src = glue_zed.read_text(encoding="utf-8")
    runner_zed.write_text(
        src + "\nmain() -> int = emit_start_rt_obj_packed();\n",
        encoding="utf-8",
    )
    proc = run_cmd([str(compiler), "run", str(runner_zed)], cwd=repo_root)
    line = proc.stdout.strip()
    if not line.startswith("ok: main() => "):
        raise RuntimeError(f"unexpected pure-Zed ELF glue runner output: {line!r}")

    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(65536)
    packed_val = int(line.split("=>", 1)[1].strip())
    raw = packed_val.to_bytes((packed_val.bit_length() + 7) // 8, "little")
    if len(raw) < 65 or raw[-1] != 1:
        raise RuntimeError(f"invalid MSB sentinel in pure-Zed ELF64 .o image (len={len(raw)})")
    obj_bytes = raw[:-1]
    out_obj.write_bytes(obj_bytes)

    hdr = run_cmd(["readelf", "-h", str(out_obj)]).stdout
    for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"{out_obj}: readelf -h missing {tok!r}:\n{hdr}")
    syms = parse_readelf_sym_sizes(out_obj)
    missing = [s for s in REQUIRED_START_RT_SYMS if s not in syms or syms[s][2] == "UND"]
    if missing:
        raise RuntimeError(f"{out_obj}: missing required CRT/syscall symbols: {missing}")
    return obj_bytes


def verify_static_zero_shim_exe(exe_path: Path, required_syms: tuple[str, ...]) -> None:
    dyn = run_cmd(["readelf", "-d", str(exe_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"{exe_path}: unexpected dynamic dependencies:\n{dyn}")

    phdrs = run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(f"{exe_path}: unexpected INTERP/DYNAMIC program header:\n{phdrs}")

    ldd_proc = run_cmd(["ldd", str(exe_path)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"{exe_path}: ldd did not confirm static binary:\n{ldd_out}")

    nm_out = run_cmd(["nm", str(exe_path)]).stdout
    defined_syms: set[str] = set()
    all_syms: set[str] = set()
    for line in nm_out.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            all_syms.add(parts[2])
            if parts[1] != "U":
                defined_syms.add(parts[2])
        elif len(parts) == 2:
            all_syms.add(parts[1])

    missing = [s for s in required_syms if s not in defined_syms]
    if missing:
        raise RuntimeError(f"{exe_path}: missing required pure-Zed symbols: {missing}")

    forbidden = [
        sym
        for sym in sorted(all_syms)
        if sym in FORBIDDEN_EXACT_SYMS
        or any(tok in sym.lower() for tok in FORBIDDEN_SYMBOL_SUBSTRS)
    ]
    if forbidden:
        raise RuntimeError(f"{exe_path}: forbidden C-shim/libc symbols found: {forbidden}")

    disasm = run_cmd(["objdump", "-d", str(exe_path)]).stdout
    for tok in ("<_start>:", "<zed_main>:", "syscall", "$0xe7"):
        if tok not in disasm:
            raise RuntimeError(f"{exe_path}: objdump -d missing expected token {tok!r}")


def exec_live_env_i(exe_path: Path, argv_tail: list[str], expected_rc: int) -> None:
    exe_path.chmod(exe_path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    cmd = [str(exe_path), *argv_tail]
    proc = run_cmd(cmd, env={}, check=False)
    if proc.returncode != expected_rc:
        raise RuntimeError(
            f"live env -i execution of {cmd} returned rc={proc.returncode}, "
            f"expected rc={expected_rc}\nstdout={proc.stdout!r}\nstderr={proc.stderr!r}"
        )
    if proc.stderr != "":
        raise RuntimeError(f"live execution produced unexpected stderr: {proc.stderr!r}")


def cleanup_z6_temps(paths: list[Path]) -> None:
    for p in paths:
        try:
            if p.exists():
                p.unlink()
        except OSError:
            pass
    for extra in Path("/tmp").glob("z6_*"):
        try:
            if extra.is_file() or extra.is_symlink():
                extra.unlink()
        except OSError:
            pass


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z6 real compiled pure-Zed runtime object + zero-C-shim hardware proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    check_prerequisites(compiler)

    core_abi_zed = repo_root / "zed/prelude/rt_exports/rt_export_core_abi.zed"
    sample_prog_zed = repo_root / "zed/prelude/rt_exports/sample_zero_shim_prog.zed"

    libzed_rt_o = Path("/tmp/z6_libzed_rt_pure.o")
    user_o = Path("/tmp/z6_user.o")
    glue_runner_zed = Path("/tmp/z6_glue_runner.zed")
    start_rt_o = Path("/tmp/z6_start_rt.o")
    pure_exe = Path("/tmp/z6_pure_zed_exe")
    exit42_zed = Path("/tmp/z6_exit42.zed")
    exit42_o = Path("/tmp/z6_exit42.o")
    exit42_exe = Path("/tmp/z6_pure_zed_exit42")

    temps = [
        libzed_rt_o,
        user_o,
        glue_runner_zed,
        start_rt_o,
        pure_exe,
        exit42_zed,
        exit42_o,
        exit42_exe,
    ]

    try:
        # 1. Compile pure-Zed runtime core ABI -> /tmp/z6_libzed_rt_pure.o
        run_cmd([str(compiler), "emit-obj", str(core_abi_zed), str(libzed_rt_o)], cwd=repo_root)
        rt_syms = parse_readelf_sym_sizes(libzed_rt_o)
        missing_rt = [
            s for s in REQUIRED_CORE_ABI_SYMS if s not in rt_syms or rt_syms[s][2] == "UND"
        ]
        if missing_rt:
            raise RuntimeError(f"libzed_rt_pure.o missing required ABI exports: {missing_rt}")
        print(
            f"[1/6] Compiled pure-Zed runtime object: {libzed_rt_o} "
            f"({libzed_rt_o.stat().st_size} bytes, "
            f"{len(REQUIRED_CORE_ABI_SYMS)}/{len(REQUIRED_CORE_ABI_SYMS)} s1_* ABI exports)"
        )

        # 2. Compile real Zed user program -> /tmp/z6_user.o
        run_cmd([str(compiler), "emit-obj", str(sample_prog_zed), str(user_o)], cwd=repo_root)
        print(f"[2/6] Compiled real Zed user program: {user_o} ({user_o.stat().st_size} bytes)")

        # 3. Generate CRT-free _start + Linux x86-64 syscall .o directly from pure Zed (ZERO cc!)
        obj_bytes = generate_start_rt_obj_pure_zed(repo_root, compiler, glue_runner_zed, start_rt_o)
        print(
            f"[3/6] Generated pure-Zed CRT-free _start + syscall .o: {start_rt_o} "
            f"({len(obj_bytes)} bytes, ZERO cc / ZERO rt_shim.c / ZERO main_shim.c)"
        )

        # 4. Link /tmp/z6_start_rt.o + /tmp/z6_user.o with ld -static -nostdlib -> /tmp/z6_pure_zed_exe
        run_cmd(
            ["ld", "-static", "-nostdlib", str(start_rt_o), str(user_o), "-o", str(pure_exe)],
            cwd=repo_root,
        )
        verify_static_zero_shim_exe(
            pure_exe,
            (
                "_start",
                "zed_main",
                "__rt_syscall6",
                "__rt_sys_write",
                "__rt_sys_mmap",
                "__rt_sys_munmap",
                "__rt_sys_exit_group",
                "rt_export_core_abi__s1_int_div",
                "rt_export_core_abi__s1_dense_get_u",
            ),
        )
        print(
            f"[4/6] Linked static zero-C-shim executable: {pure_exe} "
            f"({pure_exe.stat().st_size} bytes, 0 dynamic deps, 0 rt_shim/libc symbols)"
        )

        # 5. Live Linux x86-64 hardware execution under env -i (rc == 0)
        exec_live_env_i(pure_exe, [], 0)
        exec_live_env_i(pure_exe, ["--zero-c-shim", "stage-z6-proof"], 0)
        print("[5/6] Live Linux x86-64 hardware execution PASS (env -i, rc=0)")

        # 6. Negative exit-42 test + DIRECT link of libzed_rt_pure.o overriding weak trampolines
        exit42_zed.write_text(EXIT42_ZED_SRC, encoding="utf-8")
        run_cmd([str(compiler), "emit-obj", str(exit42_zed), str(exit42_o)], cwd=repo_root)
        run_cmd(
            [
                "ld",
                "-static",
                "-nostdlib",
                str(start_rt_o),
                str(libzed_rt_o),
                str(exit42_o),
                "-o",
                str(exit42_exe),
            ],
            cwd=repo_root,
        )
        verify_static_zero_shim_exe(
            exit42_exe,
            ("_start", "zed_main", "s1_init_argv", "s1_int_pow", "s1_int_div", "s1_dense_get_u"),
        )
        # Prove strong compiled pure-Zed s1_init_argv & s1_int_pow from libzed_rt_pure.o won link!
        exe42_syms = parse_readelf_sym_sizes(exit42_exe)
        for sym in ("s1_init_argv", "s1_int_pow"):
            if exe42_syms[sym][0] != rt_syms[sym][0]:
                raise RuntimeError(
                    f"{exit42_exe}: expected strong {sym} size {rt_syms[sym][0]} from "
                    f"libzed_rt_pure.o, got {exe42_syms[sym][0]}"
                )
        exec_live_env_i(exit42_exe, [], 42)
        print(
            "[6/6] Live negative exit-42 + direct libzed_rt_pure.o link proof PASS "
            "(env -i, rc=42, strong pure-Zed s1_init_argv & s1_int_pow executed live)"
        )
    finally:
        cleanup_z6_temps(temps)

    print("STAGE_Z6_PURE_ZED_RT_OBJ_HW_PROOF: ALL GATES PASS (ZERO rt_shim.c / ZERO main_shim.c)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
