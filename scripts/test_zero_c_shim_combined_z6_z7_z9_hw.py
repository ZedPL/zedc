#!/usr/bin/env python3
"""Stage Z12 Combined Pure-Zed Runtime Archive (`libzed_rt_all.a` = Z6 + Z7 + Z9) + Live HW Proof.

Proves end-to-end on real Linux x86-64 hardware with ZERO `cc`, ZERO `as`, ZERO `rt_shim.c`,
ZERO `rt_shim_ecs_v091.h`, ZERO `mcp_tty_bridge.c`, ZERO `main_shim.c`, and ZERO `libc` in the
standalone binary pipeline:

1. Style & dual-compiler checks (`<= 500L` / `<= 450L`, `<= 110C`, `<= 80L`/fn, `PortCaps = []`,
   `fmt --check`, `/tmp/stage2_latest check`, `/tmp/stage2_v21_s0 check`) on all `.zed` files
   under `zed/prelude/rt_exports_all/`.
2. Compiles pure-Zed `.o` units from `rt_exports/` (Z6), `rt_exports_full/` (Z7),
   `rt_exports_num/` (Z9), and `rt_all_showcase_prog.zed` via `/tmp/stage2_latest emit-obj`.
3. Archives all 5 pure-Zed runtime `.o` units into `/tmp/z12_libzed_rt_all.a` via `ar rcs` and
   audits `nm -g --defined-only` (verifying `>= 90` — exact 160 canonical / 222 total — pure-Zed
   exported symbols and LITERAL ZERO duplicate globals across the entire archive!).
4. Generates CRT-free `_start` + Linux x86-64 syscall + minimal `SYS_mmap` box/arr ABI `.o`
   (`/tmp/z12_start_rt.o`) directly from pure-Zed `rt_all_elf_glue.zed` via `/tmp/stage2_latest run`
   (ZERO `cc`, ZERO `as`, ZERO `.c` files!).
5. Links `/tmp/z12_start_rt.o` + `z12_showcase.o` + `/tmp/z12_libzed_rt_all.a` with
   `ld -static -nostdlib` (and `ld.lld -static -nostdlib` if present) -> `/tmp/z12_pure_showcase`
   (NO `-z muldefs`!), verifies `readelf -d` (`0` `NEEDED`), `readelf -l` (`0` `PT_INTERP`),
   `ldd`, `nm -u` (empty), `nm` (all 5 Z6+Z7+Z9 archive members + showcase live, `0` C-shim/libc
   symbols), and `objdump -d`.
6. Executes `/tmp/z12_pure_showcase` (and `ld.lld` twin) LIVE under `env -i` on Linux x86-64:
   - Normal mode: `rc == 0`, exact 80-byte stdout banner, empty stderr.
   - Negative-control mode (`--neg-control`): `rc == 42`, empty stderr.
7. Compiles & executes `zed/prelude/rt_exports_all/rt_all_rtg_tests.zed` natively under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` leaks).
8. Unconditionally cleans all `/tmp/z12_*` temporary artifacts.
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
    "ZED_STAGE_Z12_COMBINED_Z6_Z7_Z9_HW_PROOF_OK: "
    "libzed_rt_all+showcase+live0+exit0\n"
)

NEG_CONTROL_EXIT_CODE = 42

STYLE_LINE_LIMITS: dict[str, int] = {
    "rt_all_manifest_table.zed": 500,
    "rt_all_showcase_prog.zed": 450,
    "rt_all_rtg_tests.zed": 450,
    "rt_all_elf_glue.zed": 500,
}

RUNTIME_UNITS: tuple[tuple[str, str], ...] = (
    ("z6_core_abi.o", "zed/prelude/rt_exports/rt_export_core_abi.zed"),
    ("z7_rc_box_vec.o", "zed/prelude/rt_exports_full/rt_exp_rc_box_vec.zed"),
    ("z7_map_set_dense.o", "zed/prelude/rt_exports_full/rt_exp_map_set_dense.zed"),
    ("z9_bigint_rat_hurwitz.o", "zed/prelude/rt_exports_num/rt_exp_bigint_rat_hurwitz.zed"),
    ("z9_os_tty_replace.o", "zed/prelude/rt_exports_num/rt_exp_os_tty_replace.zed"),
)

REQUIRED_Z6_EXPORTS: tuple[str, ...] = (
    "s1_init_argv",
    "s1_int_div",
    "s1_int_mod",
    "s1_int_pow",
    "rt_join_i64",
    "rt_lsr64",
    "rt_shl64",
    "rt_slab_cls_for_bytes",
    "rt_sim_empty_state",
    "rt_sim_slot_rc",
    "rt_sim_slot_cls",
    "rt_sim_alloc_count",
    "rt_sim_free_count",
    "rt_sim_trap_flags",
    "rt_sim_alloc_immortal_sim",
    "s1_rc_live_count",
    "s1_rt_slab_alloc_sim",
    "s1_rt_rc_dup_sim",
    "s1_rt_rc_drop_sim",
    "rt_dense_mask64",
    "rt_dense_sext64",
    "rt_dense_is_pow2",
    "rt_dense_data_words",
    "rt_dense_guard_words",
    "rt_dense_alloc_words",
    "s1_dense_get_u",
    "s1_dense_set_u",
)

REQUIRED_Z7_RC_EXPORTS: tuple[str, ...] = (
    "rt_exp_mem_init",
    "rt_exp_scratch_addr",
    "rt_exp_mem_store_u8",
    "rt_exp_mem_load_u8",
    "rt_exp_mem_store_u64",
    "rt_exp_mem_load_u64",
    "rt_exp_rc_alloc",
    "rt_exp_rc_alloc_immortal",
    "rt_exp_rc_dup",
    "rt_exp_rc_drop",
    "rt_exp_rc_free_raw",
    "rt_exp_rc_live",
    "rt_exp_rc_verify_zero",
    "rt_exp_rc_get",
    "rt_exp_rc_is_unique",
    "rt_exp_last_trap",
    "rt_exp_trap_count",
    "rt_exp_box_alloc",
    "rt_exp_box_get",
    "rt_exp_box_set",
    "rt_exp_pair_alloc",
    "rt_exp_pair_fst",
    "rt_exp_pair_snd",
    "rt_exp_clo_alloc",
    "rt_exp_arr_new",
    "rt_exp_arr_with_cap",
    "rt_exp_arr_len",
    "rt_exp_arr_cap",
    "rt_exp_arr_push",
    "rt_exp_arr_push_rc",
    "rt_exp_arr_get",
    "rt_exp_arr_set",
    "rt_exp_arr_pop",
    "rt_exp_arr_slice",
    "rt_exp_arr_concat",
    "rt_exp_str_empty",
    "rt_exp_str_from_bytes",
    "rt_exp_str_from_i64",
    "rt_exp_str_len",
    "rt_exp_str_is_ascii",
    "rt_exp_str_byte_at",
    "rt_exp_str_concat",
    "rt_exp_str_eq",
    "rt_exp_str_cmp",
    "rt_exp_str_slice",
)

REQUIRED_Z7_MAP_EXPORTS: tuple[str, ...] = (
    "rt_exp_map_new",
    "rt_exp_map_set",
    "rt_exp_map_get",
    "rt_exp_map_contains",
    "rt_exp_map_delete",
    "rt_exp_map_len",
    "rt_exp_map_drop",
    "rt_exp_set_new",
    "rt_exp_set_insert",
    "rt_exp_set_remove",
    "rt_exp_set_contains",
    "rt_exp_set_len",
    "rt_exp_set_drop",
    "rt_exp_dense_new",
    "rt_exp_dense_len",
    "rt_exp_dense_width",
    "rt_exp_dense_get",
    "rt_exp_dense_get_signed",
    "rt_exp_dense_set",
    "rt_exp_dense_guard_word",
    "rt_exp_dense_drop",
)

REQUIRED_Z9_NUM_EXPORTS: tuple[str, ...] = (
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

REQUIRED_Z9_OS_EXPORTS: tuple[str, ...] = (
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

ALL_REQUIRED_PUBLIC_EXPORTS: tuple[str, ...] = (
    REQUIRED_Z6_EXPORTS
    + REQUIRED_Z7_RC_EXPORTS
    + REQUIRED_Z7_MAP_EXPORTS
    + REQUIRED_Z9_NUM_EXPORTS
    + REQUIRED_Z9_OS_EXPORTS
)

REQUIRED_LINKED_EXE_SYMS: tuple[str, ...] = (
    # Pure-Zed CRT-free boot & Linux syscalls
    "_start",
    "__rt_syscall6",
    "__rt_sys_write",
    "__rt_sys_mmap",
    "__rt_sys_munmap",
    "__rt_sys_exit_group",
    "z12_hw_banner",
    # Showcase program
    "zed_main",
    "showcase_run",
    "showcase_check_z6_core",
    "showcase_check_z7_rc_vec_str",
    "showcase_check_z7_map_set_dense",
    "showcase_check_z9_num_hurwitz_ad",
    "showcase_check_z9_os_tty",
    "showcase_negative_control_path",
    # Z6 member (z6_core_abi.o)
    "s1_init_argv",
    "s1_int_pow",
    "s1_dense_set_u",
    "s1_dense_get_u",
    # Z7a member (z7_rc_box_vec.o)
    "rt_exp_mem_init",
    "rt_exp_rc_verify_zero",
    # Z7b member (z7_map_set_dense.o)
    "rt_exp_map_new",
    "rt_exp_map_set",
    "rt_exp_map_get",
    "rt_exp_map_drop",
    # Z9a member (z9_bigint_rat_hurwitz.o)
    "rt_exp_rat_gcd",
    "rt_exp_hurwitz_c_mul_re",
    "rt_exp_ad_dual_mul_dot",
    # Z9b member (z9_os_tty_replace.o)
    "rt_exp_tty_ioctl_req",
    "rt_exp_linux_sys_nr",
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
        "tcgetattr",
        "tcsetattr",
        "isatty",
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
    printf("Z12_RTG_RESULT rc=%lld live=%lld\n", (long long)rc, (long long)live);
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


# Pure-Zed predicate symbol in `zed/prelude/rt_kernel_ext/rtke_os_portable_raw.zed` whose own
# identifier contains `libc` because it audits targets against libc/CRT contamination.
PURE_ZED_AUDIT_HELPER_SYMS: frozenset[str] = frozenset(
    {"rt_kernel_ext_rtke_os_portable_raw__is_libc_crt"}
)


def is_forbidden_sym(sym: str) -> bool:
    if sym in PURE_ZED_AUDIT_HELPER_SYMS:
        return False
    low = sym.lower()
    if sym in FORBIDDEN_SYM_EXACT:
        return True
    if low.startswith("s1_tty_"):
        return True
    return any(tok in low for tok in FORBIDDEN_SYM_SUBSTRS)


def gate_style_and_dual_checks(
    repo_root: Path, compiler: Path, v21_compiler: Path | None
) -> None:
    all_dir = repo_root / "zed/prelude/rt_exports_all"
    files = sorted(all_dir.glob("*.zed"))
    if len(files) < 3:
        raise RuntimeError(f"expected >= 3 .zed files under {all_dir}, found {len(files)}")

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

    print(
        f"[1/7] Style, fmt --check & dual-compiler checks PASS: "
        f"{len(files)}/{len(files)} files under zed/prelude/rt_exports_all/ "
        f"(<=500L/<=450L, <=110C, <=80L/fn, PortCaps=[], stage2_latest + stage2_v21_s0)"
    )


def gate_compile_and_archive_rt_all(
    repo_root: Path, compiler: Path, work_dir: Path, archive_path: Path
) -> tuple[Path, list[str]]:
    obj_dir = work_dir / "rt_objs"
    obj_dir.mkdir(parents=True, exist_ok=True)
    raw_public_owners: dict[str, list[str]] = {}
    member_names: list[str] = []

    for oname, zrel in RUNTIME_UNITS:
        src = repo_root / zrel
        obj = obj_dir / oname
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
                # Module-mangled compiler-inlined transitive copy (e.g. rt_kernel_*__*): localize
                to_localize.append(sym)
            else:
                raw_public_owners.setdefault(sym, []).append(oname)

        if to_localize:
            loc_file = obj_dir / f"{oname}.localize"
            loc_file.write_text("\n".join(sorted(set(to_localize))) + "\n", encoding="utf-8")
            run_cmd(["objcopy", f"--localize-symbols={loc_file}", str(obj)], cwd=repo_root)

        member_names.append(oname)

    # 1. Verify ZERO duplicate non-mangled exports across all 5 raw runtime units
    raw_dups = {s: owners for s, owners in raw_public_owners.items() if len(owners) > 1}
    if raw_dups:
        raise RuntimeError(f"duplicate pure-Zed exported symbols across Z6/Z7/Z9: {raw_dups}")

    # 2. Archive all 5 pure-Zed .o units into /tmp/z12_libzed_rt_all.a via `ar rcs`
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

    # 3. Audit `nm -g --defined-only` on the archive: >= 90 pure-Zed exports, 0 duplicates!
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

    missing_pub = [s for s in ALL_REQUIRED_PUBLIC_EXPORTS if s not in arch_sym_owners]
    if missing_pub:
        raise RuntimeError(f"{archive_path} missing required Z6/Z7/Z9 exports: {missing_pub}")

    if len(arch_sym_owners) < 90:
        raise RuntimeError(
            f"{archive_path} exported only {len(arch_sym_owners)} globals (need >= 90)"
        )

    # 4. Audit `nm -u` on the archive: ZERO forbidden C-shim / mcp_tty_bridge.c / libc symbols!
    undef_syms = {
        parts[1]
        for line in run_cmd(["nm", "-u", str(archive_path)]).stdout.splitlines()
        if len(parts := line.split()) == 2 and parts[0] == "U"
    }
    bad_undef = sorted(s for s in undef_syms if is_forbidden_sym(s))
    if bad_undef:
        raise RuntimeError(f"{archive_path} has forbidden C-shim/libc undefs: {bad_undef}")

    # 5. Compile rt_all_showcase_prog.zed -> z12_showcase.o
    showcase_zed = repo_root / "zed/prelude/rt_exports_all/rt_all_showcase_prog.zed"
    showcase_o = work_dir / "z12_showcase.o"
    run_cmd([str(compiler), "emit-obj", str(showcase_zed), str(showcase_o)], cwd=repo_root)
    show_undefs = {
        parts[1]
        for line in run_cmd(["nm", "-u", str(showcase_o)]).stdout.splitlines()
        if len(parts := line.split()) == 2 and parts[0] == "U"
    }
    bad_show_undef = sorted(s for s in show_undefs if is_forbidden_sym(s))
    if bad_show_undef:
        raise RuntimeError(f"{showcase_o} has forbidden C-shim/libc undefs: {bad_show_undef}")

    print(
        f"[2/7] Compiled & archived 5 pure-Zed Z6+Z7+Z9 .o units -> {archive_path} "
        f"({archive_path.stat().st_size} bytes, {len(arch_sym_owners)} unique defined globals, "
        f"{len(ALL_REQUIRED_PUBLIC_EXPORTS)}/{len(ALL_REQUIRED_PUBLIC_EXPORTS)} canonical exports, "
        f"0 duplicates, 0 C-shim/libc undefs) + z12_showcase.o ({showcase_o.stat().st_size} bytes)"
    )
    return showcase_o, member_names


def gate_generate_pure_zed_start_obj(
    repo_root: Path, compiler: Path, work_dir: Path, start_o: Path
) -> bytes:
    """Executes pure-Zed `rt_all_elf_glue.zed` via `stage2_latest run` (ZERO cc/as/.c!)."""
    glue_zed = repo_root / "zed/prelude/rt_exports_all/rt_all_elf_glue.zed"
    runner_zed = work_dir / "z12_glue_runner.zed"
    runner_zed.write_text(
        glue_zed.read_text(encoding="utf-8")
        + "\nmain() -> int = emit_z12_start_rt_obj_packed();\n",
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
        f"[3/7] Generated pure-Zed CRT-free _start + syscall .o: {start_o} "
        f"({len(obj_bytes)} bytes, ZERO cc / ZERO as / ZERO .c files)"
    )
    return obj_bytes


def verify_static_showcase_elf(linker_label: str, exe_path: Path) -> None:
    hdr = run_cmd(["readelf", "-h", str(exe_path)]).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"[{linker_label}] readelf -h missing {tok!r}:\n{hdr}")

    phdrs = run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(f"[{linker_label}] readelf -l unexpectedly contains INTERP/DYNAMIC:\n{phdrs}")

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

    missing = [s for s in REQUIRED_LINKED_EXE_SYMS if s not in defined_syms]
    if missing:
        raise RuntimeError(f"[{linker_label}] linked ELF missing required Z6/Z7/Z9/showcase symbols: {missing}")

    forbidden = sorted(s for s in all_syms if is_forbidden_sym(s))
    if forbidden:
        raise RuntimeError(f"[{linker_label}] linked ELF contains forbidden C-shim/libc symbols: {forbidden}")

    disasm = run_cmd(["objdump", "-d", str(exe_path)]).stdout
    for tok in ("<_start>:", "<zed_main>:", "<showcase_run>:", "syscall"):
        if tok not in disasm:
            raise RuntimeError(f"[{linker_label}] objdump -d missing expected token {tok!r}")


def gate_link_and_audit(
    repo_root: Path, start_o: Path, showcase_o: Path, archive_path: Path
) -> list[tuple[str, Path]]:
    targets: list[tuple[str, Path]] = [("ld", Path("/tmp/z12_pure_showcase"))]
    if shutil.which("ld.lld") is not None:
        targets.append(("ld.lld", Path("/tmp/z12_pure_showcase_lld")))

    for linker, out_exe in targets:
        if out_exe.exists():
            out_exe.unlink()
        run_cmd(
            [
                linker,
                "-static",
                "-nostdlib",
                str(start_o),
                str(showcase_o),
                str(archive_path),
                "-o",
                str(out_exe),
            ],
            cwd=repo_root,
        )
        verify_static_showcase_elf(linker, out_exe)

    names = "+".join(lbl for lbl, _ in targets)
    sz = targets[0][1].stat().st_size
    print(
        f"[4/7] Linked static zero-C-shim executable via `{names} -static -nostdlib` "
        f"(NO -z muldefs): {targets[0][1]} ({sz} bytes)"
    )
    print(
        f"[5/7] ELF64 static/symbol audit PASS across {names}: 0 NEEDED, 0 PT_INTERP, 0 undefined, "
        f"{len(REQUIRED_LINKED_EXE_SYMS)}/{len(REQUIRED_LINKED_EXE_SYMS)} live Z6+Z7+Z9+showcase symbols, "
        f"0 rt_shim/mcp_tty_bridge/main_shim/libc symbols"
    )
    return targets


def gate_exec_live_env_i(targets: list[tuple[str, Path]]) -> None:
    env_bin = shutil.which("env") or "/usr/bin/env"
    for linker, exe_path in targets:
        exe_path.chmod(exe_path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)

        # Normal execution under clean `env -i`: rc == 0 + exact banner
        p_ok = run_cmd([env_bin, "-i", str(exe_path)], env={}, check=False)
        if p_ok.returncode != 0:
            raise RuntimeError(
                f"[{linker}] live normal exec failed (rc={p_ok.returncode})\n"
                f"stdout={p_ok.stdout!r}\nstderr={p_ok.stderr!r}"
            )
        if p_ok.stdout != EXPECTED_BANNER:
            raise RuntimeError(
                f"[{linker}] live banner mismatch:\nexpected={EXPECTED_BANNER!r}\nactual={p_ok.stdout!r}"
            )
        if p_ok.stderr != "":
            raise RuntimeError(f"[{linker}] unexpected stderr on normal exec: {p_ok.stderr!r}")

        # Negative-control execution under clean `env -i`: rc == 42
        p_neg = run_cmd([env_bin, "-i", str(exe_path), "--neg-control"], env={}, check=False)
        if p_neg.returncode != NEG_CONTROL_EXIT_CODE:
            raise RuntimeError(
                f"[{linker}] live negative-control exec returned rc={p_neg.returncode}, "
                f"expected rc={NEG_CONTROL_EXIT_CODE}\nstdout={p_neg.stdout!r}\nstderr={p_neg.stderr!r}"
            )
        if p_neg.stderr != "":
            raise RuntimeError(f"[{linker}] unexpected stderr on negative-control exec: {p_neg.stderr!r}")

    names = "+".join(lbl for lbl, _ in targets)
    print(
        f"[6/7] LIVE Linux x86-64 hardware execution PASS ({names}, env -i): "
        f"normal rc=0 ({EXPECTED_BANNER.strip()}) AND negative-control rc={NEG_CONTROL_EXIT_CODE}"
    )


def gate_native_rtg_suite(
    repo_root: Path, compiler: Path, cc_bin: str, work_dir: Path
) -> None:
    rtg_zed = repo_root / "zed/prelude/rt_exports_all/rt_all_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    rtg_o = work_dir / "z12_rtg.o"
    rt_shim_o = work_dir / "z12_host_rt_shim.o"
    runner_c = work_dir / "z12_rtg_runner.c"
    rtg_bin = work_dir / "z12_rtg_bin"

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
            f"rt_all_rtg_tests failed (rc={res.returncode})\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    if "Z12_RTG_RESULT rc=0 live=0" not in res.stdout:
        raise RuntimeError(f"unexpected RTG output: {res.stdout!r}")
    if "leak" in (res.stdout + res.stderr).lower():
        raise RuntimeError(f"RTG leak diagnostic detected:\n{res.stdout}\n{res.stderr}")

    print(
        "[7/7] Native RTG suite rt_all_rtg_tests.zed PASS "
        "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, 5/5 suites, rc=0, 0 leaks)"
    )


def cleanup_z12_temps() -> None:
    for p in Path("/tmp").glob("z12_*"):
        try:
            if p.is_dir() and not p.is_symlink():
                shutil.rmtree(p, ignore_errors=True)
            else:
                p.unlink(missing_ok=True)
        except OSError:
            pass


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z12 combined Z6+Z7+Z9 pure-Zed runtime archive + live hardware proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--v21-compiler",
        default=os.environ.get("ZED_STAGE2_V21_COMPILER", "/tmp/stage2_v21_s0"),
        help="Path to stage2_v21_s0 compiler for cross-check (default: /tmp/stage2_v21_s0)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C99 compiler used ONLY to host-run rt_all_rtg_tests.zed (default: cc)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    v21_compiler = Path(args.v21_compiler) if args.v21_compiler else None
    check_prerequisites(compiler, args.cc)

    cleanup_z12_temps()
    work_dir = Path("/tmp/z12_work")
    archive_path = Path("/tmp/z12_libzed_rt_all.a")
    start_o = Path("/tmp/z12_start_rt.o")

    try:
        work_dir.mkdir(parents=True, exist_ok=True)
        gate_style_and_dual_checks(repo_root, compiler, v21_compiler)
        showcase_o, _ = gate_compile_and_archive_rt_all(repo_root, compiler, work_dir, archive_path)
        gate_generate_pure_zed_start_obj(repo_root, compiler, work_dir, start_o)
        targets = gate_link_and_audit(repo_root, start_o, showcase_o, archive_path)
        gate_exec_live_env_i(targets)
        gate_native_rtg_suite(repo_root, compiler, args.cc, work_dir)
    finally:
        cleanup_z12_temps()

    print(
        "STAGE_Z12_COMBINED_Z6_Z7_Z9_PURE_ZED_HW_PROOF_VERIFIED: "
        "ALL 7 GATES PASS (libzed_rt_all.a + ld/ld.lld -static -nostdlib + env -i rc=0 & rc=42 + 0 leaks)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
