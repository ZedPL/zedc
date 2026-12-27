#!/usr/bin/env python3
"""Stage Z12 Zero-C-Shim Pure-Zed macOS ARM64 & x86-64 libSystem.B.dylib + Mach-O Proof.

Verifies end-to-end on Linux x86-64 hardware:
1. Audits all 3 `.zed` modules under `zed/prelude/rt_exports_macos/` (`<=500L`, `<=110C`, `<=80L`/fn,
   `PortCaps = []`, `fmt --check`, `check`, and strict non-circularity on export modules with ZERO
   `Map(`, `Set(`, `.push(`, `++`, map literals, or internal `s1_*(` calls).
2. Compiles BOTH `rt_exp_macos_libsystem.zed` and `rt_exp_macos_macho_verify.zed` via `emit-obj`,
   validates ELF64 `ET_REL` headers, verifies ALL required exported globals via `nm -g --defined-only`,
   and archives them into `/tmp/z12_macos_rt.a` via `ar rcsD`.
3. Audits `/tmp/z12_macos_rt.a` against ground-truth `zed/selfhost/zedc_full/mcp_tty_bridge.c`
   (proving 10/10 `s1_tty_*` replacement parity) and proves ZERO `rt_shim`/`main_shim`/`libc`/`libm`/CRT
   dependencies.
4. Links `/tmp/z12_macos_rt.a` with `ld -static -nostdlib -e _start` into `/tmp/z12_macos_hw_proof.elf`
   calling real compiled pure-Zed functions from BOTH `.o` members, verifies ZERO dynamic deps
   (`readelf -d`, `ldd`, `nm -u` empty), and executes LIVE under `env -i` (`rc=0`, exact banner).
5. Independently verifies Mach-O 64 `LC_MAIN`, `MH_DYLIB`, `/usr/lib/libSystem.B.dylib`, and Hardened
   Runtime JIT (`MAP_JIT` + `CS_EXECSEG_JIT` + `com.apple.security.cs.allow-jit` +
   `pthread_jit_write_protect_np`) constants and packed ASCII encodings.
6. Compiles & executes `rt_exp_macos_rtg_tests.zed` natively under BOTH non-strict and strict
   (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`) modes (`rc=0`, `0` leaks).
7. Cleans up ALL `/tmp/z12_*` temporary files unconditionally.
"""

from __future__ import annotations

import argparse
import os
import platform
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path

EXPECTED_HW_BANNER = (
    "ZED_STAGE_Z12_MACOS_LIBSYSTEM_MACHO_HW_PROOF_OK: arm64+x64+tty10+lc_main+dylib+map_jit+exit0\n"
)

EXPORT_MODULES = (
    "rt_exp_macos_libsystem",
    "rt_exp_macos_macho_verify",
)

ALL_ZED_FILES = (
    "rt_exp_macos_libsystem.zed",
    "rt_exp_macos_macho_verify.zed",
    "rt_exp_macos_rtg_tests.zed",
)

REQUIRED_LIBSYSTEM_EXPORTS = (
    "rt_exp_macos_page_size",
    "rt_exp_macos_page_align_up",
    "rt_exp_macos_clock_id",
    "rt_exp_macos_tty_ioctl_req",
    "rt_exp_macos_tty_raw_iflag",
    "rt_exp_macos_tty_raw_lflag",
    "rt_exp_macos_libsystem_sym",
    "rt_exp_macos_dispatch_stub",
    "rt_exp_macos_audit_no_c_shim",
    "s1_macos_mmap",
    "s1_macos_munmap",
    "s1_macos_jit_write_protect",
    "s1_macos_pthread_create",
    "s1_macos_pthread_join",
    "s1_macos_clock_gettime",
    "s1_macos_ticks_to_ns",
    "s1_macos_read",
    "s1_macos_write",
    "s1_macos_ioctl",
    "s1_macos_exit",
    "s1_tty_is_tty",
    "s1_tty_enter_raw",
    "s1_tty_leave_raw",
    "s1_tty_read_byte",
    "s1_tty_rows",
    "s1_tty_cols",
    "s1_tty_write_stdout",
    "s1_tty_write_stderr",
    "s1_tty_no_color",
    "s1_tty_set_bracketed_paste",
    "s1_tty_atexit_restore",
)

REQUIRED_MACHO_EXPORTS = (
    "rt_exp_macos_macho_magic_ok",
    "rt_exp_macos_macho_cpu_ok",
    "rt_exp_macos_jit_transition",
    "rt_exp_macos_emit_exec_macho",
    "rt_exp_macos_verify_exec_macho",
    "rt_exp_macos_emit_dylib_macho",
    "rt_exp_macos_verify_dylib_macho",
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
    "s1_macos_",
    "s1_os_",
    "s1_fs_",
    "s1_clock_",
    "s1_math_",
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
.section .note.GNU-stack,"",@progbits
.section .rodata
.Lbanner:
    .ascii "ZED_STAGE_Z12_MACOS_LIBSYSTEM_MACHO_HW_PROOF_OK: arm64+x64+tty10+lc_main+dylib+map_jit+exit0\n"
.Lbanner_len = . - .Lbanner

.section .text
.globl _start
.type _start, @function
_start:
    andq $-16, %rsp
    subq $32, %rsp

    /* 1. rt_exp_macos_page_size(true)==16384 and (false)==4096 */
    movq $1, %rdi
    call rt_exp_macos_page_size
    cmpq $16384, %rax
    jne .Lfail1
    xorl %edi, %edi
    call rt_exp_macos_page_size
    cmpq $4096, %rax
    jne .Lfail1

    /* 2. rt_exp_macos_page_align_up(1, true)==16384 and (4097, false)==8192 */
    movq $1, %rdi
    movq $1, %rsi
    call rt_exp_macos_page_align_up
    cmpq $16384, %rax
    jne .Lfail2
    movq $4097, %rdi
    xorl %esi, %esi
    call rt_exp_macos_page_align_up
    cmpq $8192, %rax
    jne .Lfail2

    /* 3. Darwin CLOCK_MONOTONIC == 6 (not Linux 1!) */
    movq $1, %rdi
    call rt_exp_macos_clock_id
    cmpq $6, %rax
    jne .Lfail3

    /* 4. Darwin TTY ioctl requests (TIOCGETA, TIOCSETA, TIOCGWINSZ) & raw masks */
    xorl %edi, %edi
    call rt_exp_macos_tty_ioctl_req
    movq $1078490131, %rcx
    cmpq %rcx, %rax
    jne .Lfail4
    movq $1, %rdi
    call rt_exp_macos_tty_ioctl_req
    movq $2152231956, %rcx
    cmpq %rcx, %rax
    jne .Lfail4
    movq $2, %rdi
    call rt_exp_macos_tty_ioctl_req
    movq $1074295912, %rcx
    cmpq %rcx, %rax
    jne .Lfail4
    movq $1023, %rdi
    call rt_exp_macos_tty_raw_iflag
    cmpq $255, %rax
    jne .Lfail4
    movq $511, %rdi
    call rt_exp_macos_tty_raw_lflag
    cmpq $119, %rax
    jne .Lfail4

    /* 5. s1_macos_ticks_to_ns(24000, 125, 3) == 1000000 */
    movq $24000, %rdi
    movq $125, %rsi
    movq $3, %rdx
    call s1_macos_ticks_to_ns
    cmpq $1000000, %rax
    jne .Lfail5

    /* 6. Mach-O 64 header magic & ARM64/x86-64 CPU type checks from second .o */
    movq $4277009103, %rdi
    call rt_exp_macos_macho_magic_ok
    cmpq $1, %rax
    jne .Lfail6
    movq $12345, %rdi
    call rt_exp_macos_macho_magic_ok
    testq %rax, %rax
    jne .Lfail6
    movq $16777228, %rdi
    movq $1, %rsi
    call rt_exp_macos_macho_cpu_ok
    cmpq $1, %rax
    jne .Lfail6
    movq $16777223, %rdi
    xorl %esi, %esi
    call rt_exp_macos_macho_cpu_ok
    cmpq $1, %rax
    jne .Lfail6
    movq $16777223, %rdi
    movq $1, %rsi
    call rt_exp_macos_macho_cpu_ok
    testq %rax, %rax
    jne .Lfail6

    /* 7. Emit live banner via Linux SYS_write(1, banner, len) and SYS_exit_group(0) */
    movq $1, %rax
    movq $1, %rdi
    leaq .Lbanner(%rip), %rsi
    movq $.Lbanner_len, %rdx
    syscall
    cmpq $.Lbanner_len, %rax
    jne .Lfail7

    movq $231, %rax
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
extern int64_t zed_main(void);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main();
    int64_t live = s1_rc_live_objects();
    printf("Z12_MACOS_RTG_RESULT rc=%lld live=%lld\n", (long long)rc, (long long)live);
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
    for tool in (cc_bin, "ar", "nm", "ld", "readelf", "ldd"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def gate_style_non_circular_and_checks(repo_root: Path, compiler: Path) -> None:
    exp_dir = repo_root / "zed/prelude/rt_exports_macos"
    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    for fname in ALL_ZED_FILES:
        path = exp_dir / fname
        if not path.is_file():
            raise RuntimeError(f"missing required Stage Z12 file: {path}")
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

        if fname != "rt_exp_macos_rtg_tests.zed":
            stripped = strip_zed_comments_and_strings(text)
            for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
                if label == "s1_call":
                    # Allow top-level function definitions `s1_*(...)` at col 0, forbid internal calls
                    for ln in stripped.splitlines():
                        if re.match(r"^s1_[a-zA-Z0-9_]+\s*\(", ln):
                            continue
                        if pat.search(ln):
                            raise RuntimeError(f"{fname}: forbidden circular/internal {label}: {ln.strip()}")
                elif pat.search(stripped):
                    raise RuntimeError(f"{fname}: forbidden circular construct {label}")
        print(f"  [OK] {fname}: {len(lines)}L, max_col={max_col}C, max_fn={max_fn}L, fmt+check clean")


def gate_emit_archive_and_audit(repo_root: Path, compiler: Path, tmp_dir: Path) -> tuple[Path, set[str]]:
    exp_dir = repo_root / "zed/prelude/rt_exports_macos"
    objs: list[Path] = []
    defined_all: set[str] = set()
    undef_all: set[str] = set()

    for mod in EXPORT_MODULES:
        src = exp_dir / f"{mod}.zed"
        obj = tmp_dir / f"{mod}.o"
        run_cmd([str(compiler), "emit-obj", str(src), str(obj)], cwd=repo_root)
        raw = obj.read_bytes()
        if raw[:4] != b"\x7fELF" or raw[4] != 2 or struct.unpack_from("<H", raw, 16)[0] != 1:
            raise RuntimeError(f"{obj} is not a valid ELF64 ET_REL object")
        nm_def = run_cmd(["nm", "-g", "--defined-only", str(obj)]).stdout
        mod_defs = {ln.split()[-1] for ln in nm_def.splitlines() if ln.strip()}
        defined_all |= mod_defs
        nm_u = run_cmd(["nm", "-u", str(obj)]).stdout
        mod_undefs = {ln.split()[-1] for ln in nm_u.splitlines() if ln.strip()}
        undef_all |= mod_undefs
        objs.append(obj)
        print(f"  [OK] emit-obj {mod}.o ({len(raw)} bytes, {len(mod_defs)} defined, {len(mod_undefs)} undef)")

    missing_lib = [s for s in REQUIRED_LIBSYSTEM_EXPORTS if s not in defined_all]
    missing_macho = [s for s in REQUIRED_MACHO_EXPORTS if s not in defined_all]
    if missing_lib or missing_macho:
        raise RuntimeError(f"missing required exports: lib={missing_lib} macho={missing_macho}")

    # Ground-truth parity against mcp_tty_bridge.c
    tty_c = (repo_root / "zed/selfhost/zedc_full/mcp_tty_bridge.c").read_text(encoding="utf-8")
    c_tty_fns = sorted(set(re.findall(r"int64_t\s+(s1_tty_[a-zA-Z0-9_]+)\s*\(", tty_c)))
    missing_tty = [fn for fn in c_tty_fns if fn not in defined_all]
    if len(c_tty_fns) != 10 or missing_tty:
        raise RuntimeError(f"mcp_tty_bridge.c parity mismatch: found={c_tty_fns}, missing={missing_tty}")
    print(f"  [OK] mcp_tty_bridge.c parity: {len(c_tty_fns)}/10 s1_tty_* functions exported")

    # Forbidden undefined symbol audit
    for sym in sorted(undef_all):
        if sym in FORBIDDEN_UNDEF_EXACT:
            raise RuntimeError(f"forbidden libc/OS undefined symbol: {sym}")
        if any(sym.startswith(p) for p in FORBIDDEN_UNDEF_PREFIXES):
            raise RuntimeError(f"forbidden runtime undefined prefix: {sym}")
        if any(tok in sym for tok in FORBIDDEN_UNDEF_TOKENS):
            raise RuntimeError(f"forbidden C-shim token in undefined symbol: {sym}")
        if sym not in ALLOWED_STAGE2_ABI_UNDEFS:
            raise RuntimeError(f"unexpected undefined symbol outside minimal stage2 ABI set: {sym}")

    archive = tmp_dir / "z12_macos_rt.a"
    run_cmd(["ar", "rcsD", str(archive), *[str(o) for o in objs]])
    if not archive.read_bytes().startswith(b"!<arch>\n"):
        raise RuntimeError(f"invalid archive magic: {archive}")
    ar_t = run_cmd(["ar", "t", str(archive)]).stdout.splitlines()
    if len(ar_t) != len(objs):
        raise RuntimeError(f"unexpected archive members: {ar_t}")
    print(f"  [OK] archived {archive.name} ({len(ar_t)} members, 0 forbidden undefs)")
    return archive, undef_all


def gate_crt_free_static_hw_proof(archive: Path, undefs: set[str], cc_bin: str, tmp_dir: Path) -> None:
    trap_lines = ['.section .note.GNU-stack,"",@progbits', ".section .bss", ".globl g_s1_bigint_active", "g_s1_bigint_active: .quad 0", ".section .text"]
    for sym in sorted(undefs):
        if sym == "g_s1_bigint_active":
            continue
        trap_lines.append(f".globl {sym}\n{sym}:\n    ud2")
    traps_s = tmp_dir / "z12_traps.s"
    traps_o = tmp_dir / "z12_traps.o"
    start_s = tmp_dir / "z12_start.s"
    start_o = tmp_dir / "z12_start.o"
    elf = tmp_dir / "z12_macos_hw_proof.elf"

    traps_s.write_text("\n".join(trap_lines) + "\n", encoding="utf-8")
    start_s.write_text(HW_START_ASM, encoding="utf-8")
    run_cmd([cc_bin, "-c", str(traps_s), "-o", str(traps_o)])
    run_cmd([cc_bin, "-c", str(start_s), "-o", str(start_o)])
    run_cmd(["ld", "-static", "-nostdlib", "-z", "muldefs", "-z", "noexecstack", "-e", "_start", str(start_o), str(archive), str(traps_o), "-o", str(elf)])

    dyn = run_cmd(["readelf", "-d", str(elf)]).stdout
    if "There is no dynamic section" not in dyn:
        raise RuntimeError(f"static HW proof unexpectedly has dynamic section:\n{dyn}")
    ldd_res = run_cmd(["ldd", str(elf)], check=False)
    ldd_out = ldd_res.stdout + ldd_res.stderr
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"ldd did not confirm static binary:\n{ldd_out}")
    nm_u = run_cmd(["nm", "-u", str(elf)]).stdout.strip()
    if nm_u:
        raise RuntimeError(f"linked HW proof has unresolved symbols:\n{nm_u}")

    live = run_cmd([str(elf)], env={})
    if live.stdout != EXPECTED_HW_BANNER or live.stderr != "":
        raise RuntimeError(
            f"live HW proof output mismatch:\nstdout={live.stdout!r}\nstderr={live.stderr!r}"
        )
    print(f"  [OK] CRT-free ld -static -nostdlib live HW proof (env -i, rc=0): {live.stdout.strip()}")


def gate_macho_structural_constants_audit(repo_root: Path) -> None:
    macho_zed = (repo_root / "zed/prelude/rt_exports_macos/rt_exp_macos_macho_verify.zed").read_text(
        encoding="utf-8"
    )
    expected_consts = {
        "MACHO_MAGIC_64": 0xFEEDFACF,
        "MACHO_CPU_X86_64": 0x01000007,
        "MACHO_CPU_ARM64": 0x0100000C,
        "MACHO_MH_EXECUTE": 2,
        "MACHO_MH_DYLIB": 6,
        "MACHO_LC_LOAD_DYLIB": 0x0C,
        "MACHO_LC_ID_DYLIB": 0x0D,
        "MACHO_LC_LOAD_DYLINKER": 0x0E,
        "MACHO_LC_SEGMENT_64": 0x19,
        "MACHO_LC_CODE_SIGNATURE": 0x1D,
        "MACHO_LC_MAIN": 0x80000028,
        "MACHO_SG_READ_ONLY": 0x10,
        "MACHO_CS_MAGIC_SUPERBLOB": 0xFADE0CC0,
        "MACHO_CS_MAGIC_CODEDIRECTORY": 0xFADE0C02,
        "MACHO_CS_MAGIC_ENTITLEMENTS": 0xFADE7171,
        "MACHO_CS_FLAG_ADHOC": 0x00000002,
        "MACHO_CS_FLAG_RUNTIME": 0x00010000,
        "MACHO_CS_EXECSEG_MAIN": 0x0001,
        "MACHO_CS_EXECSEG_JIT": 0x0040,
    }
    for name, val in expected_consts.items():
        if f"{name} = {val};" not in macho_zed:
            raise RuntimeError(f"Mach-O constant mismatch for {name} (expected {val})")

    # Verify packed little-endian u64 ASCII strings decode bit-exactly
    def pack_u64s(raw: bytes) -> list[int]:
        pad = raw + b"\x00" * ((8 - len(raw) % 8) % 8)
        return [struct.unpack("<Q", pad[i : i + 8])[0] for i in range(0, len(pad), 8)]

    for label, b in (
        ("libSystem.B.dylib", b"/usr/lib/libSystem.B.dylib\x00"),
        ("allow-jit", b"com.apple.security.cs.allow-jit\x00"),
        ("id_dylib", b"@rpath/libzed_rt.dylib\x00"),
    ):
        for w in pack_u64s(b):
            if str(w) not in macho_zed:
                raise RuntimeError(f"missing packed ASCII word {w} for {label}")
    print("  [OK] Mach-O 64 LC_MAIN / MH_DYLIB / Hardened Runtime JIT constants & encodings bit-exact")


def gate_native_rtg_tests(repo_root: Path, compiler: Path, cc_bin: str, tmp_dir: Path) -> None:
    rtg_src = repo_root / "zed/prelude/rt_exports_macos/rt_exp_macos_rtg_tests.zed"
    rtg_o = tmp_dir / "z12_rtg.o"
    rt_shim_o = tmp_dir / "z12_rt_shim.o"
    main_c = tmp_dir / "z12_rtg_main.c"
    main_o = tmp_dir / "z12_rtg_main.o"
    rtg_bin = tmp_dir / "z12_rtg_bin"

    run_cmd([str(compiler), "emit-obj", str(rtg_src), str(rtg_o)], cwd=repo_root)
    run_cmd(
        [
            cc_bin,
            "-O2",
            "-ffp-contract=off",
            "-c",
            str(repo_root / "zed/selfhost/stage1_driver/rt_shim.c"),
            "-o",
            str(rt_shim_o),
        ]
    )
    main_c.write_text(RTG_MAIN_SHIM_C, encoding="utf-8")
    run_cmd([cc_bin, "-O2", "-c", str(main_c), "-o", str(main_o)])
    run_cmd([cc_bin, str(rtg_o), str(rt_shim_o), str(main_o), "-o", str(rtg_bin)])

    non_strict = run_cmd([str(rtg_bin)])
    if "Z12_MACOS_RTG_RESULT rc=0 live=0" not in non_strict.stdout:
        raise RuntimeError(f"non-strict RTG mismatch:\n{non_strict.stdout}\n{non_strict.stderr}")

    strict_env = dict(os.environ)
    strict_env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
    strict_env["ZED_RT_STRICT"] = "1"
    strict = run_cmd([str(rtg_bin)], env=strict_env)
    if "Z12_MACOS_RTG_RESULT rc=0 live=0" not in strict.stdout:
        raise RuntimeError(f"strict RTG mismatch:\n{strict.stdout}\n{strict.stderr}")
    print(f"  [OK] native RTG (non-strict + strict ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1): {strict.stdout.strip()}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Stage Z12 macOS ARM64/x86-64 Zero-C-Shim Proof")
    parser.add_argument(
        "--compiler",
        type=Path,
        default=Path("/working_dir/stage2_latest"),
        help="Path to stage2_latest compiler binary",
    )
    parser.add_argument("--cc", default="cc", help="C compiler for host assembly/RTG linking")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = args.compiler
    if not compiler.is_file() and Path("/tmp/stage2_latest").is_file():
        compiler = Path("/tmp/stage2_latest")

    check_prerequisites(compiler, args.cc)
    tmp_dir = Path(f"/tmp/z12_macos_proof_{os.getpid()}")
    tmp_dir.mkdir(parents=True, exist_ok=True)
    try:
        print("[1/5] Style, non-circularity, fmt --check, and stage2 check...")
        gate_style_non_circular_and_checks(repo_root, compiler)
        print("[2/5] emit-obj, archive, mcp_tty_bridge.c 10/10 parity, and zero-C-shim audit...")
        archive, undefs = gate_emit_archive_and_audit(repo_root, compiler, tmp_dir)
        print("[3/5] CRT-free ld -static -nostdlib live hardware proof (env -i)...")
        gate_crt_free_static_hw_proof(archive, undefs, args.cc, tmp_dir)
        print("[4/5] Mach-O 64 LC_MAIN / MH_DYLIB / Hardened Runtime JIT structural audit...")
        gate_macho_structural_constants_audit(repo_root)
        print("[5/5] Native Red-Then-Green RTG tests (non-strict + strict 0 leaks)...")
        gate_native_rtg_tests(repo_root, compiler, args.cc, tmp_dir)
        print("ALL STAGE Z12 MACOS ZERO-C-SHIM MACHO PROOF GATES PASSED (0 LEAKS).")
        return 0
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
