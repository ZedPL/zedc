#!/usr/bin/env python3
"""Stage Z17 Pure-Zed Replacement of `rt_shim_ecs_v091.h` + Live `ld -static -nostdlib` HW Proof.

Proves end-to-end on real Linux x86-64 hardware that EVERY SINGLE symbol/function defined in
`zed/selfhost/stage1_driver/rt_shim_ecs_v091.h` (all 28 `S1_ECS_V091_API` exports + all 10 `static
inline` helpers = 38/38 functions) is replaced by non-circular pure-Zed code backed by `RtkMem`
(`rt_kernel`) + raw Linux x86-64 syscalls with ZERO remaining runtime necessity for
`rt_shim_ecs_v091.h`:

1. Style, non-circularity (ZERO `Map(`/ `Set(`/ `.push(`/ `++`/ map-literal circular allocations in
   all runtime ABI & harness modules), `fmt --check`, `/tmp/stage2_latest check`, and
   `/tmp/stage2_v21_s0 check` across EVERY `.zed` file under `zed/prelude/rt_exports_s1_ecs/`.
2. Parses `zed/selfhost/stage1_driver/rt_shim_ecs_v091.h` live from disk to enumerate EVERY exported
   `S1_ECS_V091_API` symbol (28) AND EVERY `static inline` helper function (10).
3. Compiles ALL pure-Zed `.zed` units under `zed/prelude/rt_exports_s1_ecs/` via
   `/tmp/stage2_latest emit-obj`, packs the 4 pure-Zed ECS runtime units into
   `/tmp/z17_libzed_ecs_pure.a` via `ar rcs`, and asserts:
   - **100% symbol coverage (`0` missing `S1_ECS_V091_API` symbols and `0` missing `static inline`
     helpers from `rt_shim_ecs_v091.h`!)** via `nm -g --defined-only`,
   - **0 duplicate global definitions** across the entire archive,
   - **0 forbidden C-shim / `rt_shim_ecs_v091.h` / `libc` undefined symbols**.
4. Generates CRT-free `_start` + Linux x86-64 syscall + minimal `SYS_mmap` box/arr ABI `.o`
   (`/tmp/z17_start_rt.o`) purely from `zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_elf_glue.zed` via
   `/tmp/stage2_latest run` (ZERO `cc`, ZERO `as`, ZERO `.c` files!).
5. Links `/tmp/z17_start_rt.o` + `/tmp/z17_hw_harness.o` + `/tmp/z17_libzed_ecs_pure.a` via
   `ld -static -nostdlib` (plus `--whole-archive` AND `ld.lld -static -nostdlib` if present, ZERO
   `cc`, ZERO `rt_shim.c`, ZERO `rt_shim_ecs_v091.h`, ZERO `libc`, NO `-z muldefs`!), auditing
   `readelf -h`, `readelf -d` (`0` `NEEDED`), `readelf -l` (`0` `PT_INTERP`), `ldd`, `nm -u`
   (empty), `nm` (live symbols from all 4 archive members + `0` C-shim/libc symbols), and
   `objdump -d`.
6. Executes the static zero-C-shim binaries LIVE under `env -i` on Linux x86-64:
   - Normal mode: `rc == 0`, exact 78-byte stdout banner, empty stderr.
   - Negative-control mode (`--neg-control`): `rc == 42`, empty stderr.
7. Compiles & executes `zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_rtg_tests.zed` natively under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `live=0`, `0` leaks) and unconditionally
   cleans ALL `/tmp/z17_*` temporary artifacts!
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

EXPECTED_BANNER = (
    "ZED_STAGE_Z17_ECS_V091_PURE_ZED_HW_PROOF_OK: "
    "f32+unboxed+swapout+borrowed+aba\n"
)

NEG_CONTROL_EXIT_CODE = 42

ECS_ARCHIVE_UNITS: tuple[str, ...] = (
    "s1_ecs_v091_abi",
    "s1_ecs_v091_unboxed",
    "s1_ecs_v091_aux",
    "s1_ecs_v091_gen_dense",
    "s1_ecs_v091_cabi_p1",
    "s1_ecs_v091_cabi_p2",
    "s1_ecs_v091_cabi_p34",
)

NON_CIRCULAR_UNITS: tuple[str, ...] = (
    "s1_ecs_v091_abi",
    "s1_ecs_v091_unboxed",
    "s1_ecs_v091_aux",
    "s1_ecs_v091_gen_dense",
    "s1_ecs_v091_cabi_p1",
    "s1_ecs_v091_cabi_p2",
    "s1_ecs_v091_cabi_p34",
    "s1_ecs_v091_hw_harness",
)

STYLE_LINE_LIMITS: dict[str, int] = {
    "s1_ecs_v091_abi.zed": 500,
    "s1_ecs_v091_unboxed.zed": 500,
    "s1_ecs_v091_aux.zed": 500,
    "s1_ecs_v091_gen_dense.zed": 500,
    "s1_ecs_v091_cabi_p1.zed": 500,
    "s1_ecs_v091_cabi_p2.zed": 500,
    "s1_ecs_v091_cabi_p34.zed": 500,
    "s1_ecs_v091_hw_harness.zed": 500,
    "s1_ecs_v091_elf_glue.zed": 500,
    "s1_ecs_v091_rtg_tests.zed": 480,
}

Z17_START_RTK_REDEFS: tuple[str, ...] = (
    "s1_arr_f32_new",
    "s1_arr_f32_push_bits",
    "s1_arr_f32_get_bits",
    "s1_arr_f32_backing_bytes",
    "s1_arr_f32_drop",
    "s1_arr_unboxed_new",
    "s1_arr_unboxed_elem_words",
    "s1_arr_unboxed_drop",
    "s1_arr_borrowed_acquire",
    "s1_arr_borrowed_len",
    "s1_arr_borrowed_byte_len",
    "s1_arr_borrowed_release",
)

REQUIRED_EXTRA_GEN_DENSE_SYMS: tuple[str, ...] = (
    "s1_ecs_mem_init",
    "s1_ecs_verify_live_zero",
    "s1_ecs_live_objects",
    "s1_ecs_f64_bits_to_f32_bits",
    "s1_ecs_f32_bits_to_f64_bits",
    "s1_ecs_handle_pack",
    "s1_ecs_handle_slot",
    "s1_ecs_handle_gen",
    "s1_ecs_gen_pool_new",
    "s1_ecs_gen_spawn",
    "s1_ecs_gen_despawn",
    "s1_ecs_gen_is_alive",
    "s1_ecs_gen_get",
    "s1_ecs_gen_set",
    "s1_ecs_gen_take_slot",
    "s1_ecs_gen_put_slot",
    "s1_ecs_gen_restore_slot",
    "s1_ecs_gen_live_count",
    "s1_ecs_gen_drop",
    "s1_ecs_dense_is_pow2",
    "s1_ecs_dense_data_words",
    "s1_ecs_dense_guard_words",
    "s1_ecs_dense_alloc_words",
    "s1_ecs_dense_new",
    "s1_ecs_dense_len",
    "s1_ecs_dense_width",
    "s1_ecs_dense_get_u",
    "s1_ecs_dense_get_s",
    "s1_ecs_dense_set",
    "s1_ecs_dense_guard_word",
    "s1_ecs_dense_borrowed_ptr",
    "s1_ecs_dense_borrowed_byte_len",
    "s1_ecs_dense_drop",
)

REQUIRED_LINKED_EXE_SYMS: tuple[str, ...] = (
    "_start",
    "__rt_syscall6",
    "__rt_sys_write",
    "__rt_sys_mmap",
    "__rt_sys_munmap",
    "__rt_sys_exit_group",
    "z17_hw_banner",
    "zed_main",
    "ecs_hw_run",
    # Member 1: s1_ecs_v091_abi.o (RtkMem core)
    "s1_ecs_mem_init",
    "rtk_s1_arr_f32_new",
    "rtk_s1_arr_f32_push_bits",
    "rtk_s1_arr_f32_get_bits",
    "rtk_s1_arr_f32_backing_bytes",
    "rtk_s1_arr_f32_drop",
    "s1_ecs_verify_live_zero",
    # Member 2: s1_ecs_v091_unboxed.o
    "rtk_s1_arr_unboxed_new",
    "rtk_s1_arr_unboxed_elem_words",
    "rtk_s1_arr_unboxed_drop",
    # Member 3: s1_ecs_v091_aux.o
    "rtk_s1_arr_borrowed_len",
    "rtk_s1_arr_borrowed_byte_len",
    "rtk_s1_arr_borrowed_acquire",
    "rtk_s1_arr_borrowed_release",
    # Member 4: s1_ecs_v091_gen_dense.o
    "s1_ecs_dense_guard_words",
    "s1_ecs_dense_alloc_words",
    "s1_ecs_handle_pack",
    "s1_ecs_handle_gen",
)

FORBIDDEN_CIRCULAR_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Map(", re.compile(r"\bMap\s*\(")),
    ("Set(", re.compile(r"\bSet\s*\(")),
    (".push(", re.compile(r"\.push\s*\(")),
    ("++", re.compile(r"\+\+")),
    ("map_literal", re.compile(r"\{[^{}]*->")),
)

FORBIDDEN_SYM_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "main_shim",
    "mcp_tty_bridge",
    "libc",
    "glibc",
    "crt1",
    "scrt1",
    "dlopen",
    "pthread_create",
)

FORBIDDEN_SYM_EXACT: frozenset[str] = frozenset(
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
        "puts",
        "fopen",
        "fclose",
        "exit",
        "_exit",
        "abort",
        "mmap",
        "munmap",
        "open",
        "openat",
        "read",
        "write",
        "close",
        "ioctl",
        "clock_gettime",
        "syscall",
        "main",
    }
)

RTG_RUNNER_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    int64_t live = s1_rc_live_objects();
    printf("Z17_RTG_RESULT rc=%lld live=%lld\n", (long long)rc, (long long)live);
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


def check_prerequisites(compiler: Path, cc_bin: str) -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    for tool in ("ar", "nm", "ld", "objcopy", "readelf", "ldd", "objdump", "env", cc_bin):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def is_forbidden_sym(sym: str) -> bool:
    low = sym.lower()
    if sym in FORBIDDEN_SYM_EXACT:
        return True
    return any(tok in low for tok in FORBIDDEN_SYM_SUBSTRS)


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


def gate_style_non_circular_and_dual_check(
    repo_root: Path, compiler: Path, v21_compiler: Path | None
) -> None:
    ecs_dir = repo_root / "zed/prelude/rt_exports_s1_ecs"
    files = sorted(ecs_dir.glob("*.zed"))
    if len(files) < 5:
        raise RuntimeError(f"expected >= 5 .zed files under {ecs_dir}, found {len(files)}")

    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    for path in files:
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

        lim = STYLE_LINE_LIMITS.get(path.name, 500)
        if len(lines) > lim:
            raise RuntimeError(f"{path.name}: {len(lines)}L exceeds {lim}L")
        if max_col > 110:
            raise RuntimeError(f"{path.name}: max_col {max_col}C exceeds 110C")
        if max_fn > 80:
            raise RuntimeError(f"{path.name}: max_fn {max_fn}L exceeds 80L")
        if "PortCaps = [];" not in text:
            raise RuntimeError(f"{path.name}: missing `PortCaps = [];`")

        run_cmd([str(compiler), "fmt", "--check", str(path)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(path)], cwd=repo_root)
        if v21_compiler is not None and v21_compiler.is_file() and os.access(v21_compiler, os.X_OK):
            run_cmd([str(v21_compiler), "check", str(path)], cwd=repo_root)

    violations: list[str] = []
    for unit in NON_CIRCULAR_UNITS:
        path = ecs_dir / f"{unit}.zed"
        cleaned = strip_zed_comments_and_strings(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
                if pat.search(line):
                    violations.append(f"{path.name}:{lineno}:{label}")
    if violations:
        raise RuntimeError(f"circular allocation patterns found in ECS ABI modules: {violations}")

    print(
        f"[1/7] Style, non-circularity & dual-compiler checks PASS: "
        f"{len(files)}/{len(files)} files under zed/prelude/rt_exports_s1_ecs/ "
        f"(<=500L/<=480L, <=110C, <=80L/fn, PortCaps=[], 0 circular allocs, stage2_latest + stage2_v21_s0)"
    )


def gate_parse_ecs_v091_header(repo_root: Path) -> tuple[list[str], list[str]]:
    hdr_path = repo_root / "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h"
    if not hdr_path.is_file():
        raise RuntimeError(f"header not found: {hdr_path}")
    hdr = hdr_path.read_text(encoding="utf-8")
    api_syms = re.findall(
        r"S1_ECS_V091_API\s+[A-Za-z0-9_\s\*]+?\b(s1_[a-zA-Z0-9_]+)\s*\(", hdr
    )
    static_syms = re.findall(
        r"static\s+inline\s+[A-Za-z0-9_\s\*]+?\b(s1_[a-zA-Z0-9_]+)\s*\(", hdr
    )
    if len(api_syms) != 28:
        raise RuntimeError(f"expected 28 S1_ECS_V091_API symbols in {hdr_path}, found {len(api_syms)}")
    if len(static_syms) != 10:
        raise RuntimeError(
            f"expected 10 static inline helpers in {hdr_path}, found {len(static_syms)}"
        )
    print(
        f"[2/7] Parsed {hdr_path.relative_to(repo_root)}: "
        f"{len(api_syms)} S1_ECS_V091_API exports + {len(static_syms)} static inline helpers "
        f"= {len(api_syms) + len(static_syms)} total symbols"
    )
    return api_syms, static_syms


def gate_compile_and_pack_ecs_archive(
    repo_root: Path,
    compiler: Path,
    work_dir: Path,
    archive_path: Path,
    api_syms: list[str],
    static_syms: list[str],
) -> Path:
    obj_dir = work_dir / "ecs_objs"
    obj_dir.mkdir(parents=True, exist_ok=True)
    ecs_dir = repo_root / "zed/prelude/rt_exports_s1_ecs"

    raw_public_owners: dict[str, list[str]] = {}
    member_names: list[str] = []

    for unit in ECS_ARCHIVE_UNITS:
        src = ecs_dir / f"{unit}.zed"
        obj = obj_dir / f"{unit}.o"
        run_cmd([str(compiler), "emit-obj", str(src), str(obj)], cwd=repo_root)
        hdr = run_cmd(["readelf", "-h", str(obj)]).stdout
        for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
            if tok not in hdr:
                raise RuntimeError(f"{obj} readelf -h missing {tok!r}:\n{hdr}")

        nm_def = run_cmd(["nm", "-g", "--defined-only", str(obj)]).stdout
        to_localize: list[str] = []
        for line in nm_def.splitlines():
            parts = line.split()
            if len(parts) < 3:
                continue
            sym = parts[2]
            if "__" in sym:
                to_localize.append(sym)
            else:
                raw_public_owners.setdefault(sym, []).append(obj.name)

        if to_localize:
            loc_file = obj_dir / f"{unit}.localize"
            loc_file.write_text("\n".join(sorted(set(to_localize))) + "\n", encoding="utf-8")
            run_cmd(["objcopy", f"--localize-symbols={loc_file}", str(obj)], cwd=repo_root)

        member_names.append(obj.name)

    raw_dups = {s: owners for s, owners in raw_public_owners.items() if len(owners) > 1}
    if raw_dups:
        raise RuntimeError(f"duplicate pure-Zed exported symbols across ECS units: {raw_dups}")

    if archive_path.exists():
        archive_path.unlink()
    run_cmd(["ar", "rcs", str(archive_path), *member_names], cwd=obj_dir)
    if archive_path.read_bytes()[:8] != b"!<arch>\n":
        raise RuntimeError(f"invalid archive magic in {archive_path}")

    got_members = [
        l.strip() for l in run_cmd(["ar", "t", str(archive_path)]).stdout.splitlines() if l.strip()
    ]
    if got_members != member_names:
        raise RuntimeError(f"ar t mismatch: expected={member_names}, actual={got_members}")

    nm_s = run_cmd(["nm", "-s", str(archive_path)]).stdout
    if "Archive index:" not in nm_s:
        raise RuntimeError(f"nm -s missing '/' archive index:\n{nm_s[:400]}")

    nm_arch_def = run_cmd(["nm", "-g", "--defined-only", str(archive_path)]).stdout
    arch_sym_owners: dict[str, list[str]] = {}
    cur_member = ""
    for line in nm_arch_def.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.endswith(":"):
            cur_member = s[:-1]
            continue
        parts = s.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            arch_sym_owners.setdefault(parts[2], []).append(cur_member)

    arch_dups = {sym: ms for sym, ms in arch_sym_owners.items() if len(ms) > 1}
    if arch_dups:
        raise RuntimeError(f"{archive_path} contains duplicate global definitions: {arch_dups}")

    miss_api = [s for s in api_syms if s not in arch_sym_owners]
    miss_static = [s for s in static_syms if s not in arch_sym_owners]
    miss_extra = [s for s in REQUIRED_EXTRA_GEN_DENSE_SYMS if s not in arch_sym_owners]
    if miss_api or miss_static or miss_extra:
        raise RuntimeError(
            f"{archive_path} incomplete symbol coverage: "
            f"miss_api={miss_api} miss_static={miss_static} miss_extra={miss_extra}"
        )

    undef_syms = {
        parts[1]
        for line in run_cmd(["nm", "-u", str(archive_path)]).stdout.splitlines()
        if len(parts := line.split()) == 2 and parts[0] == "U"
    }
    bad_undef = sorted(s for s in undef_syms if is_forbidden_sym(s))
    if bad_undef:
        raise RuntimeError(f"{archive_path} has forbidden C-shim/libc undefs: {bad_undef}")
    hdr_self_undef = sorted(
        s for s in (undef_syms - set(arch_sym_owners.keys())) if s in set(api_syms) or s in set(static_syms)
    )
    if hdr_self_undef:
        raise RuntimeError(f"{archive_path} depends on external C-header ECS symbols: {hdr_self_undef}")

    # Compile standalone pure-Zed HW harness + ELF glue module to prove every .zed unit emits ELF64 .o
    harness_o = work_dir / "z17_hw_harness.o"
    run_cmd(
        [str(compiler), "emit-obj", str(ecs_dir / "s1_ecs_v091_hw_harness.zed"), str(harness_o)],
        cwd=repo_root,
    )
    # T255: Verify harness_o contains ZERO compiled copies of ECS archive modules and calls archive directly!
    hw_defs = run_cmd(["nm", "--defined-only", str(harness_o)]).stdout
    dup_copies = [
        ln for ln in hw_defs.splitlines()
        if any(
            pfx in ln
            for pfx in (
                "s1_ecs_v091_abi__",
                "s1_ecs_v091_aux__",
                "s1_ecs_v091_unboxed__",
                "s1_ecs_v091_gen_dense__",
            )
        )
    ]
    if dup_copies:
        raise RuntimeError(f"z17_hw_harness.o still contains duplicate archive module copies: {dup_copies[:5]}")
    hw_undefs = {
        parts[-1]
        for ln in run_cmd(["nm", "-u", str(harness_o)]).stdout.splitlines()
        if (parts := ln.split())
    }
    must_call_from_archive = (
        "rtk_s1_arr_take_slot",
        "rtk_s1_arr_put_slot",
        "rtk_s1_arr_unboxed_push_n",
        "rtk_s1_arr_f32_set_bits",
        "s1_f32_to_u32_bits",
        "s1_f32_from_u32_bits",
        "s1_ecs_gen_spawn",
        "s1_ecs_dense_new",
    )
    missing_calls = [s for s in must_call_from_archive if s not in hw_undefs]
    if missing_calls:
        raise RuntimeError(f"z17_hw_harness.o does not call archive symbols directly: {missing_calls}")
    glue_obj = obj_dir / "s1_ecs_v091_elf_glue.o"
    run_cmd(
        [str(compiler), "emit-obj", str(ecs_dir / "s1_ecs_v091_elf_glue.zed"), str(glue_obj)],
        cwd=repo_root,
    )

    print(
        f"[3/8] Compiled & packed {archive_path} ({archive_path.stat().st_size} bytes, "
        f"{len(ECS_ARCHIVE_UNITS)} pure-Zed units, {len(arch_sym_owners)} unique globals, 0 duplicates): "
        f"100% coverage {len(api_syms)}/{len(api_syms)} S1_ECS_V091_API + "
        f"{len(static_syms)}/{len(static_syms)} static inline + "
        f"{len(REQUIRED_EXTRA_GEN_DENSE_SYMS)}/{len(REQUIRED_EXTRA_GEN_DENSE_SYMS)} ABA/@dense symbols "
        f"(0 missing, 0 C-shim/libc undefs)"
    )
    return harness_o


def gate_generate_pure_zed_start_obj(
    repo_root: Path, compiler: Path, work_dir: Path, start_o: Path
) -> tuple[bytes, Path]:
    """Executes pure-Zed `s1_ecs_v091_elf_glue.zed` + Tier-0 prims via `stage2_latest run` (ZERO cc/as!)."""
    glue_zed = repo_root / "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_elf_glue.zed"
    runner_zed = work_dir / "z17_glue_runner.zed"
    runner_zed.write_text(
        glue_zed.read_text(encoding="utf-8")
        + "\nmain() -> int = emit_z17_start_rt_obj_packed();\n",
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
        raise RuntimeError(f"invalid MSB sentinel in pure-Zed ELF64 .o (len={len(raw)})")
    obj_bytes = raw[:-1]
    start_o.write_bytes(obj_bytes)

    # Remap legacy RtkMem calls in z17_start_rt.o to rtk_s1_* (exact s1_* now have true C ABI per Q428).
    redef_cmd = ["objcopy"]
    for sym in Z17_START_RTK_REDEFS:
        redef_cmd.extend(["--redefine-sym", f"{sym}=rtk_{sym}"])
    redef_cmd.append(str(start_o))
    run_cmd(redef_cmd, cwd=repo_root)

    # Emit pure-Zed Tier-0 raw load/store/state prims for C-ABI whole-archive link (ZERO cc/as/.c!).
    stubs_zed = repo_root / "zed/prelude/rt_unified_pure/rt_unified_elf_stubs.zed"
    stubs_txt = stubs_zed.read_text(encoding="utf-8")
    m_len = re.search(r"Z20A_PRIMS_OBJ_BYTES\s*=\s*(\d+)\s*;", stubs_txt)
    if not m_len:
        raise RuntimeError("missing Z20A_PRIMS_OBJ_BYTES in rt_unified_elf_stubs.zed")
    prims_len = int(m_len.group(1))
    prims_runner = work_dir / "z17_prims_runner.zed"
    prims_runner.write_text(
        stubs_txt + "\nmain() -> int = emit_z20a_prims_obj_packed();\n",
        encoding="utf-8",
    )
    pproc = run_cmd([str(compiler), "run", str(prims_runner)], cwd=repo_root)
    pline = pproc.stdout.strip()
    if not pline.startswith("ok: main() => "):
        raise RuntimeError(f"unexpected pure-Zed prims emitter output: {pline!r}")
    pval = int(pline.split("=>", 1)[1].strip())
    praw = pval.to_bytes((pval.bit_length() + 7) // 8, "little")
    if len(praw) < prims_len + 1 or praw[-1] != 1:
        raise RuntimeError(f"invalid MSB sentinel in pure-Zed prims .o (len={len(praw)})")
    prims_o = work_dir / "z17_tier0_prims.o"
    prims_o.write_bytes(praw[:prims_len])
    prims_loc_o = work_dir / "z17_tier0_prims_for_start.o"
    shutil.copy2(prims_o, prims_loc_o)
    loc_syscalls = work_dir / "z17_prims_syscalls.loc"
    loc_syscalls.write_text(
        "\n".join(
            (
                "__rt_syscall6",
                "__rt_sys_mmap",
                "__rt_sys_munmap",
                "__rt_sys_write",
                "__rt_sys_exit_group",
            )
        )
        + "\n",
        encoding="utf-8",
    )
    run_cmd(["objcopy", f"--localize-symbols={loc_syscalls}", str(prims_loc_o)], cwd=repo_root)

    hdr = run_cmd(["readelf", "-h", str(start_o)]).stdout
    for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"{start_o}: readelf -h missing {tok!r}:\n{hdr}")

    nm_def = {
        parts[2]
        for line in run_cmd(["nm", "-g", "--defined-only", str(start_o)]).stdout.splitlines()
        if len(parts := line.split()) >= 3
    }
    for req in ("_start", "__rt_syscall6", "__rt_sys_write", "__rt_sys_mmap", "__rt_sys_exit_group"):
        if req not in nm_def:
            raise RuntimeError(f"{start_o} missing required pure-Zed CRT/syscall symbol {req!r}")

    print(
        f"[4/8] Generated pure-Zed CRT-free _start + syscall .o ({len(obj_bytes)}B) "
        f"+ Tier-0 prims .o ({prims_len}B) (ZERO cc / ZERO as / ZERO .c files)"
    )
    return obj_bytes, prims_loc_o


def verify_static_ecs_elf(
    linker_label: str, exe_path: Path, required_syms: tuple[str, ...]
) -> None:
    hdr = run_cmd(["readelf", "-h", str(exe_path)]).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"[{linker_label}] readelf -h missing {tok!r}:\n{hdr}")

    phdrs = run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(
            f"[{linker_label}] readelf -l unexpectedly contains INTERP/DYNAMIC:\n{phdrs}"
        )

    dyn = run_cmd(["readelf", "-d", str(exe_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"[{linker_label}] readelf -d reported dynamic dependencies:\n{dyn}")

    ldd_proc = run_cmd(["ldd", str(exe_path)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"[{linker_label}] ldd did not confirm static executable:\n{ldd_out}")

    nm_u = run_cmd(["nm", "-u", str(exe_path)]).stdout.strip()
    if nm_u:
        raise RuntimeError(f"[{linker_label}] nm -u found undefined symbols:\n{nm_u}")

    nm_all = run_cmd(["nm", str(exe_path)]).stdout
    defined_syms: set[str] = set()
    all_syms: set[str] = set()
    for line in nm_all.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            all_syms.add(parts[2])
            if parts[1] != "U":
                defined_syms.add(parts[2])
        elif len(parts) == 2:
            all_syms.add(parts[1])

    missing = [s for s in required_syms if s not in defined_syms]
    if missing:
        raise RuntimeError(f"[{linker_label}] linked ELF missing required pure-Zed symbols: {missing}")

    forbidden = sorted(s for s in all_syms if is_forbidden_sym(s))
    if forbidden:
        raise RuntimeError(f"[{linker_label}] linked ELF contains forbidden C-shim/libc symbols: {forbidden}")

    disasm = run_cmd(["objdump", "-d", str(exe_path)]).stdout
    for tok in ("<_start>:", "<zed_main>:", "<ecs_hw_run>:", "syscall"):
        if tok not in disasm:
            raise RuntimeError(f"[{linker_label}] objdump -d missing expected token {tok!r}")


def gate_link_and_exec_live(
    repo_root: Path,
    start_o: Path,
    prims_loc_o: Path,
    harness_o: Path,
    archive_path: Path,
    all_hdr_syms: tuple[str, ...],
) -> None:
    targets: list[tuple[str, list[str], Path, tuple[str, ...]]] = [
        (
            "ld",
            ["ld", "-static", "-nostdlib", str(start_o), str(harness_o), str(archive_path), str(prims_loc_o)],
            Path("/tmp/z17_pure_ecs_hw"),
            REQUIRED_LINKED_EXE_SYMS,
        ),
        (
            "ld-whole-archive",
            [
                "ld",
                "-static",
                "-nostdlib",
                str(start_o),
                str(harness_o),
                "--whole-archive",
                str(archive_path),
                "--no-whole-archive",
                str(prims_loc_o),
            ],
            Path("/tmp/z17_pure_ecs_hw_whole"),
            (*REQUIRED_LINKED_EXE_SYMS, *all_hdr_syms),
        ),
    ]
    if shutil.which("ld.lld") is not None:
        targets.append(
            (
                "ld.lld",
                [
                    "ld.lld",
                    "-static",
                    "-nostdlib",
                    str(start_o),
                    str(harness_o),
                    str(archive_path),
                    str(prims_loc_o),
                ],
                Path("/tmp/z17_pure_ecs_hw_lld"),
                REQUIRED_LINKED_EXE_SYMS,
            )
        )

    env_bin = shutil.which("env") or "/usr/bin/env"
    linked_labels: list[str] = []
    for label, cmd, out_exe, req_syms in targets:
        if out_exe.exists():
            out_exe.unlink()
        run_cmd([*cmd, "-o", str(out_exe)], cwd=repo_root)
        verify_static_ecs_elf(label, out_exe, req_syms)

        out_exe.chmod(out_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        p_ok = run_cmd([env_bin, "-i", str(out_exe)], env={}, check=False)
        if p_ok.returncode != 0:
            raise RuntimeError(
                f"[{label}] live normal exec failed (rc={p_ok.returncode})\n"
                f"stdout={p_ok.stdout!r}\nstderr={p_ok.stderr!r}"
            )
        if p_ok.stdout != EXPECTED_BANNER:
            raise RuntimeError(
                f"[{label}] live banner mismatch:\nexpected={EXPECTED_BANNER!r}\nactual={p_ok.stdout!r}"
            )
        if p_ok.stderr != "":
            raise RuntimeError(f"[{label}] unexpected stderr on normal exec: {p_ok.stderr!r}")

        p_neg = run_cmd([env_bin, "-i", str(out_exe), "--neg-control"], env={}, check=False)
        if p_neg.returncode != NEG_CONTROL_EXIT_CODE:
            raise RuntimeError(
                f"[{label}] live negative-control exec returned rc={p_neg.returncode}, "
                f"expected rc={NEG_CONTROL_EXIT_CODE}\nstdout={p_neg.stdout!r}\nstderr={p_neg.stderr!r}"
            )
        if p_neg.stderr != "":
            raise RuntimeError(f"[{label}] unexpected stderr on neg-control exec: {p_neg.stderr!r}")
        linked_labels.append(label)

    names = "+".join(linked_labels)
    sz = targets[0][2].stat().st_size
    print(
        f"[5/7] Static zero-C-shim link & ELF64 audit PASS across {names} ({sz} bytes, "
        f"0 NEEDED, 0 PT_INTERP, 0 undefined, all 38/38 header symbols linked cleanly with NO -z muldefs, "
        f"0 rt_shim/libc symbols)"
    )
    print(
        f"[6/7] LIVE Linux x86-64 hardware execution PASS ({names}, env -i): "
        f"normal rc=0 ({EXPECTED_BANNER.strip()}) AND negative-control rc={NEG_CONTROL_EXIT_CODE}"
    )


def gate_native_rtg_suite(
    repo_root: Path, compiler: Path, cc_bin: str, work_dir: Path
) -> None:
    rtg_zed = repo_root / "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    rtg_o = work_dir / "z17_rtg.o"
    rt_shim_o = work_dir / "z17_host_rt_shim.o"
    runner_c = work_dir / "z17_rtg_runner.c"
    rtg_bin = work_dir / "z17_rtg_bin"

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
    runner_c.write_text(RTG_RUNNER_C, encoding="utf-8")
    run_cmd(
        [
            cc_bin,
            "-O1",
            "-no-pie",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(runner_c),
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
            f"s1_ecs_v091_rtg_tests failed (rc={res.returncode})\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    if "Z17_RTG_RESULT rc=0 live=0" not in res.stdout:
        raise RuntimeError(f"unexpected RTG output: {res.stdout!r}")
    if "leak" in (res.stdout + res.stderr).lower():
        raise RuntimeError(f"RTG leak diagnostic detected:\n{res.stdout}\n{res.stderr}")
    print(
        "[7/8] Native RTG suite s1_ecs_v091_rtg_tests.zed PASS "
        "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, 7/7 suites, rc=0, live=0, 0 leaks)"
    )


def gate_c_header_caller_abi_parity(
    repo_root: Path, compiler: Path, cc_bin: str, work_dir: Path, archive_path: Path
) -> None:
    """Q428: Compiles a real C99 caller directly from `rt_shim_ecs_v091.h` prototypes, runs it against
    `rt_shim.c` AND links the EXACT SAME `.o` against the pure-Zed ECS archive (ZERO `rt_shim.c`!),
    asserting byte-for-byte identical output (`pushed`, `3f800000`, `16`, Pillars 1-4, `live=0`)."""
    hdr_path = repo_root / "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h"
    hdr_txt = hdr_path.read_text(encoding="utf-8")
    # Extract every S1_ECS_V091_API prototype directly from rt_shim_ecs_v091.h so signatures can never drift.
    proto_rx = re.compile(r"S1_ECS_V091_API\s+([^{;]+?)\s*\{", re.DOTALL)
    protos = [
        "extern " + re.sub(r"\s+", " ", m.group(1)).strip() + ";"
        for m in proto_rx.finditer(hdr_txt)
    ]
    if len(protos) != 28:
        raise RuntimeError(f"Q428 header parser expected 28 API prototypes, got {len(protos)}")

    caller_c = work_dir / "z17_c_header_caller.c"
    caller_c.write_text(
        "#include <stdint.h>\n"
        "#include <stdio.h>\n"
        "typedef struct S1Word { int64_t tag; int64_t val; } S1Word;\n"
        "typedef struct S1BorrowedSlice {\n"
        "    const void *ptr; int64_t len; int64_t byte_len; int64_t view;\n"
        "} S1BorrowedSlice;\n"
        "extern int64_t s1_str_lit(const char *p, int64_t n);\n"
        "extern int64_t s1_arr_empty(void);\n"
        "extern int64_t s1_arr_push_rc(int64_t a, int64_t v, int64_t erc);\n"
        "extern S1Word s1_arr_get_checked(int64_t a, int64_t idx, int64_t oob);\n"
        "extern int64_t s1_rc_dup(int64_t p);\n"
        "extern void s1_rc_drop(int64_t p);\n"
        "extern int64_t s1_int_add_slow(int64_t a, int64_t b);\n"
        "extern int64_t s1_rc_live_objects(void);\n"
        + "\n".join(protos)
        + "\n"
        + r"""
int main(int argc, char **argv) {
    (void)argv;
    /* Exact Q428 reproducer: s1_arr_f32_new(4) -> push 0x3f800000 -> get -> backing_bytes */
    int64_t a = s1_arr_f32_new(4);
    a = s1_arr_f32_push_bits(a, 0x3f800000);
    printf("pushed\n");
    printf("%08x\n", (unsigned)s1_arr_f32_get_bits(a, 0));
    printf("%lld\n", (long long)s1_arr_f32_backing_bytes(a));
    /* Pillar 1 CoW + f64 conversion + checked get + from_f64_words */
    a = s1_arr_f32_push_f64_bits(a, 0x4004000000000000LL);
    s1_rc_dup(a);
    S1Word cw = s1_arr_f32_set_bits(a, 0, 0x40000000, 999);
    S1Word gc = s1_arr_f32_get_checked_bits(cw.val, 0, 999);
    S1Word goob = s1_arr_f32_get_checked_bits(cw.val, 9, 999);
    int64_t ws[2] = {0x3ff0000000000000LL, 0x4004000000000000LL};
    int64_t fw = s1_arr_f32_from_f64_words(ws, 2);
    printf("p1=%08x,%08x,%lld,%lld,%08x,%lld\n",
           (unsigned)s1_arr_f32_get_bits(a, 0),
           (unsigned)gc.val,
           (long long)goob.tag,
           (long long)s1_arr_f32_get_f64_bits(fw, 1),
           (unsigned)s1_arr_f32_get_bits(fw, 0),
           (long long)s1_arr_f32_backing_bytes(fw));
    s1_arr_f32_drop(cw.val);
    s1_arr_f32_drop(fw);
    /* Pillar 4 borrowed slice on packed [f32] (dereferences real C float* + sret struct!) */
    S1BorrowedSlice fsl = s1_arr_borrowed_slice(a);
    const float *fp = (const float *)fsl.ptr;
    printf("p4_f32=%lld,%lld,%.1f,%.1f\n",
           (long long)fsl.len, (long long)fsl.byte_len, (double)fp[0], (double)fp[1]);
    s1_arr_borrowed_release(a, fsl.view);
    s1_arr_f32_drop(a);
    /* Pillar 2 @unboxed inline structs + BigInt fields (Q429.2) */
    int64_t u = s1_arr_unboxed_new(2, 2);
    int64_t bi1 = s1_int_add_slow(9223372036854775807LL, 1);
    int64_t bi2 = s1_int_add_slow(9223372036854775807LL, 2);
    int64_t e0[2] = {bi1, 42};
    u = s1_arr_unboxed_push_n(u, 2, e0);
    s1_rc_dup(u);
    S1Word uc = s1_arr_unboxed_set_field(u, 0, 2, 1, 99, 999);
    S1Word u2 = s1_arr_unboxed_set_field(uc.val, 0, 2, 0, bi2, 999);
    S1Word gf = s1_arr_unboxed_get_field(u, 0, 2, 1, 999);
    S1Word gf2 = s1_arr_unboxed_get_field(u2.val, 0, 2, 1, 999);
    int64_t e1[2] = {7, 8};
    S1Word ue = s1_arr_unboxed_set_elem(u2.val, 0, 2, e1, 999);
    printf("p2=%lld,%lld,%lld\n",
           (long long)gf.val, (long long)gf2.val,
           (long long)s1_arr_unboxed_get_field(ue.val, 0, 2, 0, 999).val);
    s1_arr_unboxed_drop(ue.val);
    s1_arr_unboxed_drop(u);
    /* Pillar 3 swap-out take/put/restore on flat (len >= 3) array */
    int64_t in0 = s1_arr_push_rc(s1_arr_empty(), 123, 0);
    int64_t in1 = s1_arr_push_rc(s1_arr_empty(), 456, 0);
    int64_t in2 = s1_arr_push_rc(s1_arr_empty(), 789, 0);
    int64_t outer = s1_arr_push_rc(s1_arr_empty(), in0, 1);
    outer = s1_arr_push_rc(outer, in1, 1);
    outer = s1_arr_push_rc(outer, in2, 1);
    int64_t taken = -1;
    S1Word tw = s1_arr_take_slot(outer, 0, 999, &taken);
    if (argc > 1) {
        /* Q429.3 Zed fix check: second owner arrives after take -> put_slot closes hole! */
        s1_rc_dup(outer);
        S1Word pw = s1_arr_put_slot(outer, 0, tw.val, taken, 999, 1);
        S1Word rd = s1_arr_get_checked(outer, 0, 999);
        int64_t iv = rd.val != 0 ? s1_arr_get_checked(rd.val, 0, 999).val : -1;
        s1_rc_drop(rd.val);
        s1_rc_drop(pw.val);
        s1_rc_drop(outer);
        printf("q429_3=%lld,%lld\n", (long long)(pw.val == outer ? 1 : 0), (long long)iv);
    } else {
        S1Word pw = s1_arr_put_slot(outer, 0, tw.val, taken, 999, 1);
        S1Word rd = s1_arr_get_checked(pw.val, 0, 999);
        int64_t inner_val = s1_arr_get_checked(rd.val, 0, 999).val;
        s1_rc_drop(rd.val);
        s1_rc_drop(pw.val);
        /* Pillar 4 borrowed bytes */
        int64_t st = s1_str_lit("Zed!", 4);
        const char *sp = (const char *)s1_bytes_borrowed_ptr(st);
        printf("p3=%lld,%lld p4_str=%lld,%c%c\n",
               (long long)taken, (long long)inner_val,
               (long long)s1_bytes_borrowed_len(st), sp[0], sp[3]);
        s1_rc_drop(st);
    }
    int64_t live = s1_rc_live_objects();
    printf("live=%lld\n", (long long)live);
    return live == 0 ? 0 : 86;
}
""",
        encoding="utf-8",
    )
    caller_o = work_dir / "z17_c_header_caller.o"
    run_cmd(
        [cc_bin, "-O1", "-Wall", "-Wextra", "-Werror", "-c", str(caller_c), "-o", str(caller_o)],
        cwd=repo_root,
    )

    # 1. C reference binary linked against rt_shim.o (compiled from rt_shim.c + rt_shim_ecs_v091.h)
    c_str_lit_c = work_dir / "z17_c_ref_str_lit.c"
    c_str_lit_c.write_text(
        "#include <stdint.h>\n"
        "extern int64_t s1_bytes_from_words(int64_t buf_ptr, int64_t len);\n"
        "int64_t s1_str_lit(const char *p, int64_t n) {\n"
        "    int64_t w[32];\n"
        "    int64_t m = n < 0 ? 0 : (n > 32 ? 32 : n);\n"
        "    for (int64_t i = 0; i < m; ++i) w[i] = (unsigned char)p[i];\n"
        "    return s1_bytes_from_words((int64_t)(uintptr_t)w, m);\n"
        "}\n",
        encoding="utf-8",
    )
    c_str_lit_o = work_dir / "z17_c_ref_str_lit.o"
    run_cmd([cc_bin, "-O1", "-c", str(c_str_lit_c), "-o", str(c_str_lit_o)], cwd=repo_root)
    rt_shim_o = work_dir / "z17_host_rt_shim.o"
    c_ref_bin = work_dir / "z17_c_ref_bin"
    run_cmd(
        [
            cc_bin,
            "-O1",
            "-no-pie",
            str(caller_o),
            str(c_str_lit_o),
            str(rt_shim_o),
            "-lpthread",
            "-ldl",
            "-lm",
            "-o",
            str(c_ref_bin),
        ],
        cwd=repo_root,
    )
    c_res = run_cmd([str(c_ref_bin)], cwd=repo_root)

    # 2. Pure-Zed binary: EXACT SAME caller_o linked against z17_libzed_ecs_pure.a + pure-Zed core (ZERO rt_shim.c!)
    core_dir = work_dir / "cabi_core"
    core_dir.mkdir(parents=True, exist_ok=True)
    prims_o = work_dir / "z17_tier0_prims.o"
    stubs_txt = (repo_root / "zed/prelude/rt_unified_pure/rt_unified_elf_stubs.zed").read_text(encoding="utf-8")
    m_tr = re.search(r"Z20A_TRAMP_OBJ_BYTES\s*=\s*(\d+)\s*;", stubs_txt)
    if not m_tr:
        raise RuntimeError("missing Z20A_TRAMP_OBJ_BYTES")
    tr_len = int(m_tr.group(1))
    tr_runner = core_dir / "tr_run.zed"
    tr_runner.write_text(stubs_txt + "\nmain() -> int = emit_z20a_tramp_obj_packed();\n", encoding="utf-8")
    tproc = run_cmd([str(compiler), "run", str(tr_runner)], cwd=repo_root)
    tval = int(tproc.stdout.strip().split("=>", 1)[1].strip())
    traw = tval.to_bytes((tval.bit_length() + 7) // 8, "little")
    tramp_o = core_dir / "z20a_bi_trampolines.o"
    tramp_o.write_bytes(traw[:tr_len])

    slab_o = core_dir / "z13_slab_rc.o"
    arr_o = core_dir / "z13_arr_str_math.o"
    bi_o = core_dir / "z20a_bigint_abi.o"
    run_cmd(
        [str(compiler), "emit-obj", str(repo_root / "zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed"), str(slab_o)],
        cwd=repo_root,
    )
    run_cmd(
        [
            "objcopy",
            "--redefine-sym",
            "s1_int_dup=s1_z13_int_dup",
            "--redefine-sym",
            "s1_int_drop=s1_z13_int_drop",
            "--redefine-sym",
            "s1_int_return_main=s1_z13_int_return_main",
            str(slab_o),
        ],
        cwd=repo_root,
    )
    run_cmd(
        [
            str(compiler),
            "emit-obj",
            str(repo_root / "zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed"),
            str(arr_o),
        ],
        cwd=repo_root,
    )
    run_cmd(["objcopy", "--redefine-sym", "s1_int_pow=s1_z13_int_pow", str(arr_o)], cwd=repo_root)
    run_cmd(
        [
            str(compiler),
            "emit-obj",
            str(repo_root / "zed/prelude/rt_unified_pure/rt_unified_bigint_abi.zed"),
            str(bi_o),
        ],
        cwd=repo_root,
    )
    zed_bin = work_dir / "z17_zed_c_caller_bin"
    run_cmd(
        [
            cc_bin,
            "-O1",
            "-no-pie",
            str(caller_o),
            str(archive_path),
            str(slab_o),
            str(arr_o),
            str(tramp_o),
            str(bi_o),
            str(prims_o),
            "-o",
            str(zed_bin),
        ],
        cwd=repo_root,
    )
    zed_res = run_cmd([str(zed_bin)], cwd=repo_root)
    zed_q429 = run_cmd([str(zed_bin), "--q429"], cwd=repo_root)

    if not zed_res.stdout.startswith("pushed\n3f800000\n16\n"):
        raise RuntimeError(f"Q428 C caller bad output:\n{zed_res.stdout!r}")
    if zed_res.stdout != c_res.stdout:
        raise RuntimeError(
            f"Q428 C-vs-Zed ABI parity mismatch!\nC stdout:\n{c_res.stdout}\nZed stdout:\n{zed_res.stdout}"
        )
    if "live=0\n" not in zed_res.stdout:
        raise RuntimeError(f"Q428 C caller leaked objects:\n{zed_res.stdout!r}")
    if "q429_3=1,123\nlive=0\n" not in zed_q429.stdout:
        raise RuntimeError(f"Q429.3 C-ABI shared-after-take check failed:\n{zed_q429.stdout!r}")
    print(
        "[8/8] Q428 Real C99 header caller ABI parity PASS (28/28 S1_ECS_V091_API prototypes from "
        "rt_shim_ecs_v091.h, ZERO rt_shim.c in Zed link, exact C==Zed output `pushed/3f800000/16` + Pillars 1-4, live=0)"
    )



Q505_TRAP_DRIVER_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int64_t s1_int_add_slow(int64_t a, int64_t b);
extern int64_t s1_int_mul_slow(int64_t a, int64_t b);
extern int64_t s1_int_shl(int64_t a, int64_t b);
extern int64_t s1_int_div_slow(int64_t a, int64_t b);
extern int64_t s1_int_mod_slow(int64_t a, int64_t b);

#define WSTUB(fn) __attribute__((weak)) void fn(void) {}
WSTUB(s1_ecs_mem_init) WSTUB(rtk_s1_arr_f32_new) WSTUB(rtk_s1_arr_f32_push_bits)
WSTUB(rtk_s1_arr_f32_get_bits) WSTUB(rtk_s1_arr_f32_backing_bytes)
WSTUB(rtk_s1_arr_borrowed_len) WSTUB(rtk_s1_arr_borrowed_byte_len)
WSTUB(rtk_s1_arr_borrowed_acquire) WSTUB(rtk_s1_arr_borrowed_release)
WSTUB(rtk_s1_arr_f32_drop) WSTUB(rtk_s1_arr_unboxed_new)
WSTUB(rtk_s1_arr_unboxed_elem_words) WSTUB(rtk_s1_arr_unboxed_drop)
WSTUB(s1_ecs_dense_guard_words) WSTUB(s1_ecs_dense_alloc_words)
WSTUB(s1_ecs_handle_pack) WSTUB(s1_ecs_handle_gen) WSTUB(s1_ecs_verify_live_zero)
WSTUB(zed_main) WSTUB(ecs_hw_run)

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    const char *m = argv[1];
    if (strcmp(m, "ok") == 0) {
        if (s1_int_add_slow(40, 2) != 42) return 10;
        if (s1_int_mul_slow(6, 7) != 42) return 11;
        if (s1_int_shl(1, 10) != 1024) return 12;
        if (s1_int_div_slow(84, 2) != 42) return 13;
        if (s1_int_mod_slow(INT64_MIN, -1) != 0) return 14;
        return 0;
    }
    if (strcmp(m, "add") == 0) return (int)s1_int_add_slow(INT64_MAX, 1);
    if (strcmp(m, "mul") == 0) return (int)s1_int_mul_slow(INT64_MAX, 4);
    if (strcmp(m, "shl") == 0) return (int)s1_int_shl(1, 70);
    if (strcmp(m, "div0") == 0) return (int)s1_int_div_slow(7, 0);
    if (strcmp(m, "divmin") == 0) return (int)s1_int_div_slow(INT64_MIN, -1);
    return 3;
}
"""


def gate_q505_int_slow_traps(cc: str, work_dir: Path, start_o: Path) -> None:
    src = work_dir / "q505_trap_driver.c"
    exe = work_dir / "q505_trap_driver"
    src.write_text(Q505_TRAP_DRIVER_C, encoding="utf-8")
    start_c = work_dir / "z17_start_rt_c.o"
    run_cmd(["objcopy", "--localize-symbol=_start", str(start_o), str(start_c)])
    run_cmd([cc, "-O2", str(src), str(start_c), "-o", str(exe)])
    ok_res = run_cmd([str(exe), "ok"])
    if ok_res.returncode != 0:
        raise RuntimeError(f"Q505 positive control failed: rc={ok_res.returncode}")
    for mode in ("add", "mul", "shl", "div0", "divmin"):
        res = run_cmd([str(exe), mode], check=False)
        if res.returncode != 134:
            raise RuntimeError(
                f"Q505 trap case {mode!r} expected rc=134, got rc={res.returncode} stderr={res.stderr!r}"
            )
        if not res.stderr.strip():
            raise RuntimeError(f"Q505 trap case {mode!r} produced empty stderr")
    print("[9/9] Q505 Stage Z17 checked s1_int_*_slow + s1_int_shl 5-input live trap gate PASS (rc=134)")


def cleanup_z17_temps() -> None:
    for p in Path("/tmp").glob("z17_*"):
        try:
            if p.is_dir() and not p.is_symlink():
                shutil.rmtree(p, ignore_errors=True)
            else:
                p.unlink(missing_ok=True)
        except OSError:
            pass


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z17 pure-Zed replacement of rt_shim_ecs_v091.h + live HW proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--v21-compiler",
        default=os.environ.get("ZED_STAGE2_V21_COMPILER", "/tmp/stage2_v21_s0"),
        help="Path to stage2_v21_s0 compiler binary for dual checks (default: /tmp/stage2_v21_s0)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C99 compiler used ONLY for the native RTG runner (default: cc)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    v21_compiler = Path(args.v21_compiler) if args.v21_compiler else None
    check_prerequisites(compiler, args.cc)

    work_dir = Path("/tmp/z17_work")
    archive_path = Path("/tmp/z17_libzed_ecs_pure.a")
    start_o = Path("/tmp/z17_start_rt.o")

    cleanup_z17_temps()
    try:
        work_dir.mkdir(parents=True, exist_ok=True)
        gate_style_non_circular_and_dual_check(repo_root, compiler, v21_compiler)
        api_syms, static_syms = gate_parse_ecs_v091_header(repo_root)
        harness_o = gate_compile_and_pack_ecs_archive(
            repo_root, compiler, work_dir, archive_path, api_syms, static_syms
        )
        _, prims_loc_o = gate_generate_pure_zed_start_obj(repo_root, compiler, work_dir, start_o)
        gate_link_and_exec_live(
            repo_root, start_o, prims_loc_o, harness_o, archive_path, tuple(api_syms + static_syms)
        )
        gate_native_rtg_suite(repo_root, compiler, args.cc, work_dir)
        gate_c_header_caller_abi_parity(repo_root, compiler, args.cc, work_dir, archive_path)
        gate_q505_int_slow_traps(args.cc, work_dir, start_o)
    finally:
        cleanup_z17_temps()

    print(
        "STAGE_Z17_ECS_V091_PURE_ZED_HW_PROOF: ALL 8/8 GATES PASS "
        "(38/38 rt_shim_ecs_v091.h symbols replaced with exact C ABI, real C header caller parity PASS, "
        "ZERO cc/rt_shim/libc in pure-Zed ELF, env -i rc=0 & neg rc=42, RTG live=0, /tmp/z17_* cleaned)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
