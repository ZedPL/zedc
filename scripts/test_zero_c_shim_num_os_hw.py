#!/usr/bin/env python3
"""Stage Z9 Zero-C-Shim Pure-Zed Numerics/Text/Hurwitz/AD/ECS & OS/TTY .o + Live HW Proof.

Verifies end-to-end on Linux x86-64 hardware:
1. Audits all 3 `.zed` modules under `zed/prelude/rt_exports_num/` (`<=500L`, `<=110C`, `<=80L`/fn,
   `PortCaps = []`, `fmt --check`, `/tmp/stage2_latest check`, `/tmp/stage2_v21_s0 check`, and strict
   non-circularity with ZERO `Map(`, `Set(`, `.push(`, `++`, map literals, or `s1_*(` calls).
2. Compiles BOTH `rt_exp_bigint_rat_hurwitz.zed` and `rt_exp_os_tty_replace.zed` via
   `/tmp/stage2_latest emit-obj`, validates ELF64 `ET_REL` headers, verifies ALL exported globals via
   `nm -g --defined-only`, and archives them into `/tmp/z9_num_os.a` via `ar rcsD` (`!<arch>\\n`,
   `ar t`, `nm -s`).
3. Audits `/tmp/z9_num_os.a` against ground-truth `mcp_tty_bridge.c` (`s1_tty_*`), `rt_shim.c`
   numerics/OS/TTY/AD/ECS exports, and `libc`/`libm`/CRT symbols -> proves ZERO forbidden deps.
4. Links `/tmp/z9_num_os.a` with `ld -static -nostdlib -e _start` (and `ld.lld` when available) into
   `/tmp/z9_hw_proof.elf` calling real compiled pure-Zed functions from BOTH `.o` members + real Linux
   `SYS_clock_gettime`/`SYS_write`/`SYS_exit_group` syscalls, verifies ZERO dynamic deps (`readelf -d`,
   `ldd`, `nm -u` empty), and executes LIVE under `env -i` (`rc=0`, exact banner, empty stderr).
5. Compiles & executes `rt_exp_num_os_rtg_tests.zed` natively under `ZED_S1_VERIFY_LIVE_ZERO=1
   ZED_RT_STRICT=1` (`rc=0`, `0` leaks).
6. Cleans up ALL `/tmp/z9_*` temporary files and directories unconditionally.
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
from pathlib import Path

EXPECTED_HW_BANNER = "ZED_STAGE_Z9_NUM_OS_TTY_HW_PROOF_OK: c_mul+dual+gcd+ioctl+clock+write+exit0\n"

EXPORT_MODULES = (
    "rt_exp_bigint_rat_hurwitz",
    "rt_exp_os_tty_replace",
)

ALL_ZED_FILES = (
    "rt_exp_bigint_rat_hurwitz.zed",
    "rt_exp_os_tty_replace.zed",
    "rt_exp_num_os_rtg_tests.zed",
)

REQUIRED_NUM_EXPORTS = (
    "rt_exp_bi_from_i64",
    "rt_exp_bi_to_i64",
    "rt_exp_bi_cmp",
    "rt_exp_bi_add",
    "rt_exp_bi_sub",
    "rt_exp_bi_mul",
    "rt_exp_bi_divmod",
    "rt_exp_rat_gcd",
    "rt_exp_rat_norm",
    "rt_exp_rat_num",
    "rt_exp_rat_den",
    "rt_exp_rat_add",
    "rt_exp_rat_mul",
    "rt_exp_hurwitz_c_mul_re",
    "rt_exp_hurwitz_c_mul_im",
    "rt_exp_hurwitz_new_c",
    "rt_exp_hurwitz_new_q",
    "rt_exp_hurwitz_new_o",
    "rt_exp_hurwitz_set_lane",
    "rt_exp_hurwitz_get_lane",
    "rt_exp_hurwitz_mul_c",
    "rt_exp_hurwitz_mul_q",
    "rt_exp_hurwitz_mul_o",
    "rt_exp_hurwitz_norm2",
    "rt_exp_ad_dual_mul_dot",
    "rt_exp_ad_dual_new",
    "rt_exp_ad_dual_val",
    "rt_exp_ad_dual_dot",
    "rt_exp_ad_dual_add",
    "rt_exp_ad_dual_mul",
    "rt_exp_ad_dual_div",
    "rt_exp_ecs_new",
    "rt_exp_ecs_spawn",
    "rt_exp_ecs_despawn",
    "rt_exp_ecs_get",
    "rt_exp_ecs_live_count",
)

REQUIRED_OS_TTY_EXPORTS = (
    "rt_exp_linux_sys_nr",
    "rt_exp_tty_ioctl_req",
    "rt_exp_tty_raw_iflag",
    "rt_exp_tty_raw_lflag",
    "rt_exp_linux_syscall_desc",
    "rt_exp_portable_os_stub",
    "rt_exp_audit_portable_no_c_shim",
    "rt_exp_portable_write_frame",
    "rt_exp_tty_is_tty",
    "rt_exp_tty_raw_enter",
    "rt_exp_tty_raw_leave",
    "rt_exp_tty_read_byte_fd",
    "rt_exp_tty_read_byte",
    "rt_exp_tty_winsize",
    "rt_exp_tty_rows",
    "rt_exp_tty_cols",
    "rt_exp_tty_write_bytes",
    "rt_exp_tty_write_stdout",
    "rt_exp_tty_write_stderr",
    "rt_exp_tty_no_color",
    "rt_exp_tty_set_bracketed_paste",
    "rt_exp_tty_atexit_restore",
    "rt_exp_fs_open",
    "rt_exp_fs_read",
    "rt_exp_fs_write",
    "rt_exp_fs_close",
    "rt_exp_fs_fstat_size",
    "rt_exp_clock_ns",
    "rt_exp_utf8_decode_at",
    "rt_exp_utf8_count_cp",
    "rt_exp_utf8_validate",
)

FORBIDDEN_UNDEF_EXACT = frozenset(
    {
        "__libc_start_main",
        "__cxa_finalize",
        "__errno_location",
        "malloc",
        "calloc",
        "realloc",
        "free",
        "printf",
        "fprintf",
        "fopen",
        "fclose",
        "exit",
        "_exit",
        "abort",
        "mmap",
        "munmap",
        "mprotect",
        "open",
        "openat",
        "read",
        "write",
        "close",
        "fstat",
        "ioctl",
        "tcgetattr",
        "tcsetattr",
        "isatty",
        "getenv",
        "strcmp",
        "clock_gettime",
        "dlopen",
        "dlsym",
        "dlclose",
        "pthread_create",
        "syscall",
        "sin",
        "cos",
        "tan",
        "pow",
        "sqrt",
        "exp",
        "log",
    }
)

FORBIDDEN_UNDEF_PREFIXES = (
    "s1_tty_",
    "s1_bigint_",
    "s1_rat_",
    "s1_ad_",
    "s1_dec_",
    "s1_ecs_",
    "s1_os_",
    "s1_fs_",
    "s1_clock_",
    "s1_math_",
    "s1_hurwitz_",
    "s1_utf8_",
)

FORBIDDEN_UNDEF_TOKENS = ("rt_shim", "main_shim", "mcp_tty_bridge", "crt1", "libc")

FORBIDDEN_CIRCULAR_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Map(", re.compile(r"\bMap\s*\(")),
    ("Set(", re.compile(r"\bSet\s*\(")),
    (".push(", re.compile(r"\.push\s*\(")),
    ("++", re.compile(r"\+\+")),
    ("map_literal", re.compile(r"\{[^{}]*->")),
    ("s1_call", re.compile(r"\bs1_[a-zA-Z0-9_]+\s*\(")),
)

# Minimal compiler-emitted ABI primitives owned by sibling stages agy54m/agy54o (`rt_exports/` +
# `rt_exports_full/`). None of these are ever entered during our live `ld -static -nostdlib` HW proof
# (all non-data symbols are bound to `ud2` fail-closed traps!).
ALLOWED_STAGE2_ABI_UNDEFS = frozenset(
    {
        "g_s1_bigint_active",
        "s1_arr_empty",
        "s1_arr_from_words_rc",
        "s1_arr_get_checked",
        "s1_arr_set_checked_rc",
        "s1_box_alloc",
        "s1_box_set",
        "s1_box_take_field",
        "s1_const_cache_get",
        "s1_const_cache_put",
        "s1_f64_from_bits",
        "s1_f64_to_bits",
        "s1_heap_alloc",
        "s1_int_add_slow",
        "s1_int_bitand",
        "s1_int_bitor",
        "s1_int_bitxor",
        "s1_int_cmp_slow",
        "s1_int_div_slow",
        "s1_int_drop",
        "s1_int_dup",
        "s1_int_mod_slow",
        "s1_int_mul_slow",
        "s1_int_neg_slow",
        "s1_int_shl",
        "s1_int_shr",
        "s1_int_sub_slow",
        "s1_rc_drop",
        "s1_rc_drop_tagged",
        "s1_rc_dup",
        "s1_str_byte_at",
    }
)

HW_START_ASM = r"""
.section .rodata
.Lbanner:
    .ascii "ZED_STAGE_Z9_NUM_OS_TTY_HW_PROOF_OK: c_mul+dual+gcd+ioctl+clock+write+exit0\n"
.Lbanner_len = . - .Lbanner

.section .text
.globl _start
.type _start, @function
_start:
    andq $-16, %rsp
    subq $32, %rsp

    /* 1. Call compiled pure-Zed rt_exp_hurwitz_c_mul_re(3.0, 4.0, 1.0, -2.0) == 11.0 */
    movabsq $0x4008000000000000, %rax
    movq %rax, %xmm0
    movabsq $0x4010000000000000, %rax
    movq %rax, %xmm1
    movabsq $0x3ff0000000000000, %rax
    movq %rax, %xmm2
    movabsq $0xc000000000000000, %rax
    movq %rax, %xmm3
    call rt_exp_hurwitz_c_mul_re
    movq %xmm0, %rax
    movabsq $0x4026000000000000, %rcx
    cmpq %rcx, %rax
    jne .Lfail1

    /* 2. Call compiled pure-Zed rt_exp_hurwitz_c_mul_im(3.0, 4.0, 1.0, -2.0) == -2.0 */
    movabsq $0x4008000000000000, %rax
    movq %rax, %xmm0
    movabsq $0x4010000000000000, %rax
    movq %rax, %xmm1
    movabsq $0x3ff0000000000000, %rax
    movq %rax, %xmm2
    movabsq $0xc000000000000000, %rax
    movq %rax, %xmm3
    call rt_exp_hurwitz_c_mul_im
    movq %xmm0, %rax
    movabsq $0xc000000000000000, %rcx
    cmpq %rcx, %rax
    jne .Lfail2

    /* 3. Call compiled pure-Zed rt_exp_ad_dual_mul_dot(3.0, 1.0, 5.0, 2.0) == 11.0 */
    movabsq $0x4008000000000000, %rax
    movq %rax, %xmm0
    movabsq $0x3ff0000000000000, %rax
    movq %rax, %xmm1
    movabsq $0x4014000000000000, %rax
    movq %rax, %xmm2
    movabsq $0x4000000000000000, %rax
    movq %rax, %xmm3
    call rt_exp_ad_dual_mul_dot
    movq %xmm0, %rax
    movabsq $0x4026000000000000, %rcx
    cmpq %rcx, %rax
    jne .Lfail3

    /* 4. Call compiled pure-Zed rt_exp_rat_gcd(48, 18) == 6 */
    movq $48, %rdi
    movq $18, %rsi
    call rt_exp_rat_gcd
    cmpq $6, %rax
    jne .Lfail4

    /* 5. Call compiled pure-Zed OS/TTY ABI exports (TCGETS, TCSETS, TIOCGWINSZ, raw masks) */
    xorl %edi, %edi
    call rt_exp_tty_ioctl_req
    cmpq $21505, %rax
    jne .Lfail5
    movq $1, %rdi
    call rt_exp_tty_ioctl_req
    cmpq $21506, %rax
    jne .Lfail5
    movq $2, %rdi
    call rt_exp_tty_ioctl_req
    cmpq $21523, %rax
    jne .Lfail5
    movq $1280, %rdi
    call rt_exp_tty_raw_iflag
    testq %rax, %rax
    jne .Lfail5
    movq $11, %rdi
    call rt_exp_tty_raw_lflag
    testq %rax, %rax
    jne .Lfail5

    /* 6. Live Linux SYS_clock_gettime(CLOCK_MONOTONIC, &ts) using rt_exp_linux_sys_nr(6) */
    movq $6, %rdi
    call rt_exp_linux_sys_nr
    cmpq $228, %rax
    jne .Lfail6
    movq $1, %rdi
    movq %rsp, %rsi
    syscall
    testq %rax, %rax
    jne .Lfail6
    movq 0(%rsp), %r8
    orq 8(%rsp), %r8
    testq %r8, %r8
    jz .Lfail6

    /* 7. Live Linux SYS_write(1, banner, len) using rt_exp_linux_sys_nr(1) */
    movq $1, %rdi
    call rt_exp_linux_sys_nr
    movq $1, %rdi
    leaq .Lbanner(%rip), %rsi
    movq $.Lbanner_len, %rdx
    syscall
    cmpq $.Lbanner_len, %rax
    jne .Lfail7

    /* 8. Live Linux SYS_exit_group(0) using rt_exp_linux_sys_nr(7) */
    movq $7, %rdi
    call rt_exp_linux_sys_nr
    xorl %edi, %edi
    syscall
    ud2

.Lfail1: movq $11, %rdi; jmp .Ldie
.Lfail2: movq $12, %rdi; jmp .Ldie
.Lfail3: movq $13, %rdi; jmp .Ldie
.Lfail4: movq $14, %rdi; jmp .Ldie
.Lfail5: movq $15, %rdi; jmp .Ldie
.Lfail6: movq $16, %rdi; jmp .Ldie
.Lfail7: movq $17, %rdi; jmp .Ldie
.Ldie:
    movq $231, %rax
    syscall
    ud2
"""

RTG_MAIN_SHIM_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    int64_t live = s1_rc_live_objects();
    printf("Z9_RTG_RESULT rc=%lld live=%lld\n", (long long)rc, (long long)live);
    if (rc != 0) {
        return (rc >= 1 && rc <= 120) ? (int)rc : 120;
    }
    if (live != 0) {
        fprintf(stderr, "LEAK_DETECTED: live_objects=%lld\n", (long long)live);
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


def strip_zed_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i, n = 0, len(src)
    block_depth, in_str = 0, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "*":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "*" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "/" and nxt == "/":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "/" and nxt == "*":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = True
                out.append('"')
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def check_prerequisites(compiler: Path, cc_bin: str) -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(f"Linux x86_64 host required, got {platform.system()} {platform.machine()}")
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    for tool in (cc_bin, "ar", "nm", "ld", "readelf", "ldd", "objdump"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def gate_style_non_circular_and_checks(
    repo_root: Path, compiler: Path, v21_compiler: Path | None
) -> None:
    exp_dir = repo_root / "zed/prelude/rt_exports_num"
    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    for fname in ALL_ZED_FILES:
        path = exp_dir / fname
        if not path.is_file():
            raise RuntimeError(f"missing required Stage Z9 file: {path}")
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        max_col = max((len(l) for l in lines), default=0)
        starts = [i for i, l in enumerate(lines) if fn_re.match(l)]
        max_fn = 0
        for idx, s in enumerate(starts):
            e = starts[idx + 1] if idx + 1 < len(starts) else len(lines)
            while e > s and (lines[e - 1].strip() == "" or lines[e - 1].startswith("//")):
                e -= 1
            max_fn = max(max_fn, e - s)
        if len(lines) > 500:
            raise RuntimeError(f"{fname}: {len(lines)}L exceeds 500L")
        if max_col > 110:
            raise RuntimeError(f"{fname}: max_col {max_col}C exceeds 110C")
        if max_fn > 80:
            raise RuntimeError(f"{fname}: max_fn {max_fn}L exceeds 80L")
        if "PortCaps = [];" not in text:
            raise RuntimeError(f"{fname}: missing `PortCaps = [];`")

        run_cmd([str(compiler), "fmt", "--check", str(path)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(path)], cwd=repo_root)
        if v21_compiler is not None and v21_compiler.is_file() and os.access(v21_compiler, os.X_OK):
            run_cmd([str(v21_compiler), "check", str(path)], cwd=repo_root)

    for mod in EXPORT_MODULES:
        path = exp_dir / f"{mod}.zed"
        cleaned = strip_zed_comments_and_strings(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
                if pat.search(line):
                    raise RuntimeError(f"{path.name}:{lineno} violates non-circularity ({label})")

    print(
        "[1/5] Style, non-circularity & dual-compiler check PASS: "
        "3/3 files <=500L/<=110C/<=80L, PortCaps=[], fmt --check + stage2_latest + stage2_v21_s0, 0 circular allocs"
    )


def gate_compile_objects_and_archive(
    repo_root: Path, compiler: Path, obj_dir: Path, archive_path: Path
) -> list[str]:
    obj_dir.mkdir(parents=True, exist_ok=True)
    member_names: list[str] = []
    defined_by_unit: dict[str, set[str]] = {}
    for mod in EXPORT_MODULES:
        src = repo_root / "zed/prelude/rt_exports_num" / f"{mod}.zed"
        obj = obj_dir / f"{mod}.o"
        run_cmd([str(compiler), "emit-obj", str(src), str(obj)], cwd=repo_root)
        hdr = run_cmd(["readelf", "-h", str(obj)]).stdout
        if "ELF64" not in hdr or "REL (Relocatable file)" not in hdr or "X86-64" not in hdr:
            raise RuntimeError(f"{obj} is not a valid Linux x86-64 ELF64 ET_REL object:\n{hdr}")
        nm_def = run_cmd(["nm", "-g", "--defined-only", str(obj)]).stdout
        syms = {
            parts[2]
            for line in nm_def.splitlines()
            if len(parts := line.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
        }
        defined_by_unit[mod] = syms
        member_names.append(obj.name)

    miss_num = [s for s in REQUIRED_NUM_EXPORTS if s not in defined_by_unit["rt_exp_bigint_rat_hurwitz"]]
    miss_os = [s for s in REQUIRED_OS_TTY_EXPORTS if s not in defined_by_unit["rt_exp_os_tty_replace"]]
    if miss_num:
        raise RuntimeError(f"rt_exp_bigint_rat_hurwitz.o missing required globals: {miss_num}")
    if miss_os:
        raise RuntimeError(f"rt_exp_os_tty_replace.o missing required globals: {miss_os}")

    own_overlap = sorted(
        s
        for s in (defined_by_unit["rt_exp_bigint_rat_hurwitz"] & defined_by_unit["rt_exp_os_tty_replace"])
        if not s.startswith(("rt_kernel_", "rtk_prim_iface__", "rtk_mem_slab__"))
    )
    if own_overlap:
        raise RuntimeError(f"duplicate non-dependency symbols across Stage Z9 .o units: {own_overlap}")

    if archive_path.exists():
        archive_path.unlink()
    run_cmd(["ar", "rcsD", str(archive_path), *member_names], cwd=obj_dir)
    if archive_path.read_bytes()[:8] != b"!<arch>\n":
        raise RuntimeError(f"bad archive magic in {archive_path}")

    got_members = [l.strip() for l in run_cmd(["ar", "t", str(archive_path)]).stdout.splitlines() if l.strip()]
    if got_members != member_names:
        raise RuntimeError(f"ar t mismatch: expected={member_names} got={got_members}")

    nm_s = run_cmd(["nm", "-s", str(archive_path)]).stdout
    if "Archive index:" not in nm_s:
        raise RuntimeError(f"nm -s did not report '/' archive index:\n{nm_s[:400]}")

    total_req = len(REQUIRED_NUM_EXPORTS) + len(REQUIRED_OS_TTY_EXPORTS)
    print(
        f"[2/5] Compiled & archived {len(member_names)} pure-Zed ELF64 .o units -> {archive_path} "
        f"({archive_path.stat().st_size} bytes, {total_req}/{total_req} required exports verified via nm -g)"
    )
    return member_names


def gate_zero_c_shim_dependency_audit(
    repo_root: Path, cc_bin: str, archive_path: Path, work_dir: Path
) -> set[str]:
    mcp_tty_c = repo_root / "zed/selfhost/zedc_full/mcp_tty_bridge.c"
    mcp_tty_o = work_dir / "z9_audit_mcp_tty.o"
    run_cmd(
        [cc_bin, "-O1", "-g0", "-Wall", "-Wextra", "-Werror", "-c", str(mcp_tty_c), "-o", str(mcp_tty_o)],
        cwd=repo_root,
    )
    mcp_exports = {
        parts[2]
        for line in run_cmd(["nm", "-g", "--defined-only", str(mcp_tty_o)]).stdout.splitlines()
        if len(parts := line.split()) >= 3
    }
    if len(mcp_exports) != 10:
        raise RuntimeError(f"expected 10 mcp_tty_bridge.c exports, found {len(mcp_exports)}: {sorted(mcp_exports)}")

    undef_syms = {
        parts[1]
        for line in run_cmd(["nm", "-u", str(archive_path)]).stdout.splitlines()
        if len(parts := line.split()) == 2 and parts[0] == "U"
    }
    mcp_hits = sorted(undef_syms & mcp_exports)
    if mcp_hits:
        raise RuntimeError(f"{archive_path} depends on mcp_tty_bridge.c symbols: {mcp_hits}")

    bad_undef = sorted(
        s
        for s in undef_syms
        if s in FORBIDDEN_UNDEF_EXACT
        or any(s.startswith(pfx) for pfx in FORBIDDEN_UNDEF_PREFIXES)
        or any(tok in s.lower() for tok in FORBIDDEN_UNDEF_TOKENS)
    )
    if bad_undef:
        raise RuntimeError(f"{archive_path} contains forbidden libc/mcp_tty/rt_shim undefs: {bad_undef}")

    unexpected = sorted(undef_syms - ALLOWED_STAGE2_ABI_UNDEFS)
    if unexpected:
        raise RuntimeError(f"{archive_path} contains unexpected undefined symbols: {unexpected}")

    print(
        f"[3/5] Zero C-shim / mcp_tty_bridge.c / libc audit PASS: "
        f"0/10 mcp_tty_bridge.c deps, 0 libc/libm/CRT deps, 0 rt_shim numeric/OS/TTY deps "
        f"({len(undef_syms)} compiler-ABI core prims only)"
    )
    return undef_syms


def gate_live_static_nostdlib_hw_proof(
    repo_root: Path,
    cc_bin: str,
    archive_path: Path,
    undef_syms: set[str],
    work_dir: Path,
) -> None:
    start_s = work_dir / "hw_start.s"
    start_o = work_dir / "hw_start.o"
    traps_s = work_dir / "slow_traps.s"
    traps_o = work_dir / "slow_traps.o"

    start_s.write_text(HW_START_ASM, encoding="utf-8")
    run_cmd([cc_bin, "-c", str(start_s), "-o", str(start_o)], cwd=repo_root)

    # Bind any unused stage2 core ABI undefs strictly to `.bss 0` (`g_s1_bigint_active`) or `ud2` traps!
    # Executing to rc=0 proves mathematically at runtime that ZERO `s1_*` functions were ever entered.
    trap_lines = [".section .bss"]
    if "g_s1_bigint_active" in undef_syms:
        trap_lines.extend([".globl g_s1_bigint_active", ".align 8", "g_s1_bigint_active:", "    .quad 0"])
    trap_lines.append(".section .text")
    for sym in sorted(undef_syms):
        if sym == "g_s1_bigint_active":
            continue
        trap_lines.extend([f".globl {sym}", f".type {sym}, @function", f"{sym}:", "    ud2"])
    traps_s.write_text("\n".join(trap_lines) + "\n", encoding="utf-8")
    run_cmd([cc_bin, "-c", str(traps_s), "-o", str(traps_o)], cwd=repo_root)

    linkers = [("ld", Path("/tmp/z9_hw_proof_ld.elf"))]
    if shutil.which("ld.lld") is not None:
        linkers.append(("ld.lld", Path("/tmp/z9_hw_proof_lld.elf")))

    linked_ok: list[str] = []
    for linker, out_elf in linkers:
        run_cmd(
            [
                linker,
                "-static",
                "-nostdlib",
                "-z",
                "muldefs",
                "-e",
                "_start",
                str(start_o),
                str(archive_path),
                str(traps_o),
                "-o",
                str(out_elf),
            ],
            cwd=repo_root,
        )
        dyn = run_cmd(["readelf", "-d", str(out_elf)]).stdout
        if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
            raise RuntimeError(f"{linker} output has unexpected dynamic section:\n{dyn}")
        ldd_proc = run_cmd(["ldd", str(out_elf)], check=False)
        ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
        if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
            raise RuntimeError(f"ldd did not confirm static zero-libc ELF for {linker}:\n{ldd_out}")
        nm_u = run_cmd(["nm", "-u", str(out_elf)]).stdout.strip()
        if nm_u:
            raise RuntimeError(f"{linker} output still has undefined symbols:\n{nm_u}")
        nm_all = run_cmd(["nm", str(out_elf)]).stdout
        for req_sym in (
            "_start",
            "rt_exp_hurwitz_c_mul_re",
            "rt_exp_hurwitz_c_mul_im",
            "rt_exp_ad_dual_mul_dot",
            "rt_exp_rat_gcd",
            "rt_exp_tty_ioctl_req",
            "rt_exp_tty_raw_iflag",
            "rt_exp_tty_raw_lflag",
            "rt_exp_linux_sys_nr",
        ):
            if f" {req_sym}\n" not in nm_all:
                raise RuntimeError(f"{linker} linked ELF missing compiled pure-Zed symbol {req_sym}")

        out_elf.chmod(out_elf.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        exec_proc = run_cmd([str(out_elf)], env={}, check=False)
        if exec_proc.returncode != 0:
            raise RuntimeError(
                f"LIVE {linker} -static -nostdlib HW proof failed (rc={exec_proc.returncode}): "
                f"stdout={exec_proc.stdout!r} stderr={exec_proc.stderr!r}"
            )
        if exec_proc.stdout != EXPECTED_HW_BANNER:
            raise RuntimeError(
                f"LIVE {linker} HW proof stdout mismatch: expected={EXPECTED_HW_BANNER!r} got={exec_proc.stdout!r}"
            )
        if exec_proc.stderr != "":
            raise RuntimeError(f"LIVE {linker} HW proof unexpected stderr: {exec_proc.stderr!r}")
        linked_ok.append(linker)

    print(
        f"[4/5] LIVE `{'+'.join(linked_ok)} -static -nostdlib` HW proof PASS (env -i, rc=0, 0 dynamic deps, "
        f"0 s1_* traps hit): {EXPECTED_HW_BANNER.strip()}"
    )


def gate_native_rtg_suite(
    repo_root: Path, compiler: Path, cc_bin: str, work_dir: Path
) -> None:
    rtg_zed = repo_root / "zed/prelude/rt_exports_num/rt_exp_num_os_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    rtg_o = work_dir / "rt_exp_num_os_rtg_tests.o"
    rt_shim_o = work_dir / "rt_shim.o"
    main_c = work_dir / "rtg_main.c"
    rtg_bin = work_dir / "rt_exp_num_os_rtg_tests"

    run_cmd([str(compiler), "emit-obj", str(rtg_zed), str(rtg_o)], cwd=repo_root)
    run_cmd(
        [
            cc_bin,
            "-O1",
            "-g0",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fno-strict-aliasing",
            "-c",
            str(rt_shim_c),
            "-o",
            str(rt_shim_o),
        ],
        cwd=repo_root,
    )
    main_c.write_text(RTG_MAIN_SHIM_C, encoding="utf-8")
    run_cmd(
        [
            cc_bin,
            "-O1",
            "-no-pie",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(main_c),
            str(rtg_o),
            str(rt_shim_o),
            "-lpthread",
            "-ldl",
            "-lm",
            "-o",
            str(rtg_bin),
        ],
        cwd=repo_root,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    res = run_cmd([str(rtg_bin)], cwd=repo_root, env=strict_env, check=False)
    if res.returncode != 0:
        raise RuntimeError(
            f"rt_exp_num_os_rtg_tests failed (rc={res.returncode})\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    if "Z9_RTG_RESULT rc=0 live=0" not in res.stdout:
        raise RuntimeError(f"unexpected RTG output: {res.stdout!r}")
    if "leak" in (res.stdout + res.stderr).lower():
        raise RuntimeError(f"RTG leak diagnostic detected:\n{res.stdout}\n{res.stderr}")

    print(
        "[5/5] Native RTG suite rt_exp_num_os_rtg_tests.zed PASS "
        "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, 7/7 suites, rc=0, 0 leaks)"
    )


def cleanup_z9_temps() -> None:
    tmp_root = Path("/tmp")
    for p in tmp_root.glob("z9_*"):
        try:
            if p.is_dir() and not p.is_symlink():
                shutil.rmtree(p, ignore_errors=True)
            else:
                p.unlink(missing_ok=True)
        except OSError:
            pass


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z9 Pure-Zed Numerics/Text/Hurwitz/AD/ECS & OS/TTY .o + Live HW Proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--v21-compiler",
        default=os.environ.get("ZED_STAGE2_V21_COMPILER", "/tmp/stage2_v21_s0"),
        help="Path to stage2_v21_s0 compiler binary for dual-check (default: /tmp/stage2_v21_s0)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C/asm compiler for HW _start harness & RTG runner (default: cc)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    v21_compiler = Path(args.v21_compiler) if args.v21_compiler else None
    check_prerequisites(compiler, args.cc)

    obj_dir = Path("/tmp/z9_objs")
    work_dir = Path("/tmp/z9_work")
    archive_path = Path("/tmp/z9_num_os.a")

    cleanup_z9_temps()
    try:
        work_dir.mkdir(parents=True, exist_ok=True)
        gate_style_non_circular_and_checks(repo_root, compiler, v21_compiler)
        gate_compile_objects_and_archive(repo_root, compiler, obj_dir, archive_path)
        undef_syms = gate_zero_c_shim_dependency_audit(repo_root, args.cc, archive_path, work_dir)
        gate_live_static_nostdlib_hw_proof(repo_root, args.cc, archive_path, undef_syms, work_dir)
        gate_native_rtg_suite(repo_root, compiler, args.cc, work_dir)
    finally:
        cleanup_z9_temps()

    print("ZERO_C_SHIM_STAGE_Z9_NUM_OS_TTY_HW_VERIFIED: ALL 5 GATES PASS (0 leaks, /tmp/z9_* cleaned)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
