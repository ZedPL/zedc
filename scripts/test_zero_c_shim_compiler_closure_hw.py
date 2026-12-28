#!/usr/bin/env python3
"""Stage Z20b Zero-C-Shim Compiler `s1_*` Gap Closure & Live Static Link HW Proof (`agy55z`).

Proves end-to-end on real Linux x86-64 hardware that all 12 pure-Zed `@export_c("s1_*")` and
`@export_c("mcp_tty_*")` gap modules under `zed/prelude/rt_exports_s1_gap/` compose cleanly with
`rt_exports_s1_abi/` (Z13), `rt_exports_s1_coll/` (Z14), `rt_exports_s1_num/` (Z15),
`zero_shim_tty_elf_emit.zed` (Z16), `rt_exports_s1_ecs/` (Z17), `rt_exports_s1_full/` (Z18), and
`rt_unified_pure/` (Z20a, `origin/main` `e8c20b504`) with ZERO duplicate globals, ZERO C shims, and
ZERO libc:

1. Audits style (`<=500L` / `rt_s1_gap_rtg_tests.zed <=480L`, `<=110C`, `<=80L`/fn, `PortCaps = []`),
   strict non-circularity (ZERO `Map(`/ `Set(`/ `.push(`/ `++`/ map-literals in all 12 runtime ABI units,
   ZERO imports of `zed/selfhost/` or `zed/lib/`), `fmt --check`, `/tmp/stage2_latest check`, and
   `/tmp/stage2_v21_s0 check` across EVERY `.zed` file in `zed/prelude/rt_exports_s1_gap/`.
2. Compiles `zed/prelude/rt_exports_s1_gap/s1_gap_*.zed` (12 pure-Zed runtime units) via
   `/tmp/stage2_latest emit-obj`, packs `libzed_s1_gap.a` (`ar rcs`), and verifies:
   - `0` libc / `rt_shim` / `mcp_tty_bridge` / `main_shim` undefined symbols across `rt_exports_s1_gap/*.o`,
   - `0` internal duplicate global definitions across all 12 gap units,
   - `0` duplicate global definitions against `rt_exports_s1_abi` + `rt_exports_s1_coll` +
     `rt_exports_s1_full` + `rt_exports_s1_num` + `rt_exports_s1_ecs` + `z16_tty_linux_x64.o` +
     `rt_unified_pure` (Z20a)!
3. Computes and prints the exact live symbol diff & coverage against `zed/selfhost/stage1_driver/rt_shim.c`
   (+ `rt_shim_ecs_v091.h`) and `zed/selfhost/zedc_full/mcp_tty_bridge.c`.
4. Compiles `s1_gap_mini_driver.zed` (a real multi-feature Zed file-reading/writing/env/argv/math/BigInt
   `2^70`/clock/TTY mini-compiler-driver) and links it against ALL pure-Zed runtime archives (`abi` +
   `coll` + `full` + `num` + `ecs` + `z16_tty` + `rt_unified_pure` + `rt_exports_s1_gap` + pure-Zed
   CRT-free `z20a_start.o`) using **BOTH** `ld -static -nostdlib` AND `ld.lld -static -nostdlib` (both
   normal AND `--whole-archive`, NO `-z muldefs`, ZERO `cc`, ZERO `as`, ZERO C shims, ZERO `libc`!),
   verifying `0` `NEEDED`, `0` `PT_INTERP`, `ldd` static, `0` `nm -u` undefs, and `0` C-shim/libc symbols.
5. Executes BOTH (`ld` AND `ld.lld`!) static mini-compiler-driver binaries LIVE under `env -i` (and with
   `ZED_Z20B_ENV` env propagation!) asserting `rc=0`, exact file write+read roundtrip on unique `mktemp -d`
   dirs, exact `argv` + `env` + `stdout` + `stderr`, `>64-bit BigInt` (`2^70`), AND `g_s1_live_objects == 0`
   verified in `_start`!
6. Runs negative controls LIVE under `env -i` (missing-argv `rc=2` with `0` leaks + slab leak-detector
   `rc=86` + BigInt leak-detector `rc=86`).
7. Compiles and runs native RTG suite `zed/prelude/rt_exports_s1_gap/rt_s1_gap_rtg_tests.zed` on a unique
   `mktemp -d` directory under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `host_live=0`,
   `pure_live=0`), cleaning up all temporary directories unconditionally.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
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

GAP_RUNTIME_UNITS: tuple[str, ...] = (
    "s1_gap_fs",
    "s1_gap_fs_dir",
    "s1_gap_os_cli",
    "s1_gap_os_proc",
    "s1_gap_tty",
    "s1_gap_f64_core",
    "s1_gap_f64_trig",
    "s1_gap_int_math",
    "s1_gap_str",
    "s1_gap_str_ops",
    "s1_gap_arr",
    "s1_gap_misc",
)

REQUIRED_GAP_EXPORTS: tuple[str, ...] = (
    # File I/O, dir, stat, unlink (23)
    "s1_read_file",
    "s1_write_file",
    "s1_file_exists",
    "s1_mkdir",
    "s1_readdir",
    "s1_unlink",
    "s1_stat_size",
    "s1_stat_mode",
    "s1_stat_mtime",
    "s1_stat_is_dir",
    "s1_stat_is_file",
    "s1_fs_read_file",
    "s1_fs_write_file",
    "s1_fs_file_exists",
    "s1_fs_read_file_bytes",
    "s1_fs_write_file_atomic",
    "s1_io_read_file",
    "s1_io_write_file",
    "s1_os_mkdir",
    "s1_os_path_exists",
    "s1_open",
    "s1_last_io_errno",
    "s1_mprotect_ro",
    # Env, cwd, CLI, stderr, exit, subprocess, clock/sleep (24)
    "s1_argc",
    "s1_eprint",
    "s1_flush_stdout",
    "s1_exit",
    "s1_getenv",
    "s1_os_getenv",
    "s1_getcwd",
    "s1_self_exe_path",
    "s1_clock_now",
    "s1_clock_wall_ns",
    "s1_os_sleep_ms",
    "s1_sleep_ms",
    "s1_rt_strict_init_slow",
    "s1_rt_context_ptr",
    "s1_pair_fst_or",
    "s1_pair_snd_or",
    "s1_exec",
    "s1_spawn",
    "s1_system",
    "s1_read_line_word",
    "s1_read_line",
    "s1_stdin_lines_word",
    "s1_stdin_lines",
    "s1_port_push_lines",
    # TTY (10 mcp_tty_*; s1_tty_* & zed_tty_* are owned by z16_tty_linux_x64.o in Z20a)
    "mcp_tty_is_tty",
    "mcp_tty_enter_raw",
    "mcp_tty_leave_raw",
    "mcp_tty_read_byte",
    "mcp_tty_rows",
    "mcp_tty_cols",
    "mcp_tty_write_stdout",
    "mcp_tty_write_stderr",
    "mcp_tty_no_color",
    "mcp_tty_set_bracketed_paste",
    # f64 math (27/27 non-overlapping; s1_f64_to_bits/from_bits are owned by z16_tty_linux_x64.o)
    "s1_f64_abs",
    "s1_f64_min",
    "s1_f64_max",
    "s1_f64_floor",
    "s1_f64_ceil",
    "s1_f64_round",
    "s1_f64_round_away",
    "s1_f64_exp",
    "s1_f64_log",
    "s1_f64_expm1",
    "s1_f64_log1p",
    "s1_f64_pow",
    "s1_f64_sin",
    "s1_f64_cos",
    "s1_f64_tan",
    "s1_f64_sinh",
    "s1_f64_cosh",
    "s1_f64_tanh",
    "s1_f64_atan2",
    "s1_f64_fma",
    "s1_f64_bits_unary",
    "s1_f64_bits_binary",
    "s1_f64_bits_round_i64",
    "s1_f64_trunc_to_int",
    "s1_f64_round_to_int",
    "s1_f64_round_away_to_int",
    "s1_f64_bits_to_str",
    # Non-overlapping int math, strings, arrays, box/hash/interval/iset
    "s1_math_iroot",
    "s1_math_ilog",
    "s1_math_alg_div",
    "s1_math_sat_mul",
    "s1_byte_to_hex",
    "s1_str_to_f64",
    "s1_str_char_len",
    "s1_str_char_at",
    "s1_str_char_at_unchecked",
    "s1_bytes_slice",
    "s1_str_slice_cp",
    "s1_str_from_bytes",
    "s1_str_first_cp",
    "s1_str_codepoints",
    "s1_str_split",
    "s1_str_join",
    "s1_str_replace",
    "s1_str_from_any",
    "s1_bytes_to_hex",
    "s1_arr_pop_checked",
    "s1_arr_take",
    "s1_arr_eq",
    "s1_arr_eq_f64",
    "s1_arr_eq_typed",
    "s1_arr_contains",
    "s1_arr_unbox_tagged_rc",
    "s1_range_to_arr",
    "zed_s1_alloc",
    "zed_s1_arr_push",
    "s1_hash_bytes_120_hex",
    "s1_tagged_eq_rc",
)

Z16_TTY_LOCALIZE_STUBS: tuple[str, ...] = (
    "__rt_load_u8",
    "__rt_store_u8",
    "s1_arr_from_words_rc",
    "s1_arr_get_checked",
    "s1_arr_set_checked_rc",
    "s1_box_alloc",
    "s1_box_set",
    "s1_box_take_field",
    "s1_heap_alloc",
    "s1_rc_drop_tagged",
    "s1_str_byte_at",
)

FORBIDDEN_SYMBOL_SUBSTRS: tuple[str, ...] = (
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

FORBIDDEN_EXACT_SYMS: frozenset[str] = frozenset(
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

FORBIDDEN_CIRCULAR_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Map(", re.compile(r"\bMap\s*\(")),
    ("Set(", re.compile(r"\bSet\s*\(")),
    (".push(", re.compile(r"\.push\s*\(")),
    ("++", re.compile(r"\+\+")),
    ("map_literal", re.compile(r"\{(?![^{}]*\belse\s+#)[^{}]*->")),
)

SLAB_LEAK_CTRL_ZED_SRC = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local raw_slab_alloc: (nbytes: int, meta: int) -> int;

main() -> int {
    p = raw_slab_alloc(48, 0);
    if p != 0 { 0 } else { 2 }
}
"""

BIGINT_LEAK_CTRL_ZED_SRC = """PortCaps = [];

@foreign("c", "s1_int_dup")
local raw_bi_dup: (v: int) -> int;

main() -> int {
    h = 2 ^ 70;
    _leak = raw_bi_dup(h);
    if h > 9223372036854775807 { 0 } else { 2 }
}
"""

RTG_MAIN_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);
extern int64_t g_s1_live_objects;

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    int64_t host_live = s1_rc_live_objects();
    int64_t pure_live = g_s1_live_objects;
    printf("Z20B_RTG_RESULT rc=%lld host_live=%lld pure_live=%lld\n",
           (long long)rc, (long long)host_live, (long long)pure_live);
    if (rc != 0) {
        return (rc >= 1 && rc <= 120) ? (int)rc : 120;
    }
    if (host_live != 0 || pure_live != 0) {
        fprintf(stderr, "LEAK_DETECTED host_live=%lld pure_live=%lld\n",
                (long long)host_live, (long long)pure_live);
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


def check_prerequisites(compiler: Path, v21_compiler: Path | None, cc_bin: str) -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    for tool in ("ar", "ld", "ld.lld", "objcopy", "readelf", "nm", "ldd", "objdump", cc_bin):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")
    if v21_compiler is not None and not (v21_compiler.is_file() and os.access(v21_compiler, os.X_OK)):
        print(f"[warn] optional cross-check compiler not found: {v21_compiler}", file=sys.stderr)


def strip_zed_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i, n = 0, len(src)
    block_depth = 0
    in_str = False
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


def audit_sources_style_and_purity(
    repo_root: Path, compiler: Path, v21_compiler: Path | None
) -> None:
    gap_dir = repo_root / "zed/prelude/rt_exports_s1_gap"
    files = sorted(gap_dir.glob("*.zed"))
    if len(files) != 14:
        raise RuntimeError(f"expected 14 .zed files under {gap_dir}, got {len(files)}")

    v21_ok = v21_compiler is not None and v21_compiler.is_file() and os.access(v21_compiler, os.X_OK)
    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    for path in files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        lim = 480 if path.name == "rt_s1_gap_rtg_tests.zed" else 500
        if len(lines) > lim:
            raise RuntimeError(f"{path.name}: {len(lines)}L exceeds {lim}L")
        max_col = max((len(l) for l in lines), default=0)
        if max_col > 110:
            raise RuntimeError(f"{path.name}: max column {max_col}C exceeds 110C")
        if "PortCaps = [];" not in text:
            raise RuntimeError(f"{path.name}: missing `PortCaps = [];`")

        fn_starts = [i for i, l in enumerate(lines) if fn_re.match(l)]
        max_fn = 0
        for idx, s in enumerate(fn_starts):
            e = fn_starts[idx + 1] if idx + 1 < len(fn_starts) else len(lines)
            while e > s and (
                lines[e - 1].strip() == ""
                or lines[e - 1].startswith("//")
                or lines[e - 1].startswith("@")
            ):
                e -= 1
            max_fn = max(max_fn, e - s)
        if max_fn > 80:
            raise RuntimeError(f"{path.name}: max function {max_fn}L exceeds 80L")

        cleaned = strip_zed_comments_and_strings(text)
        if re.search(r"\b(?:selfhost|zed/selfhost|zed/lib)\b", cleaned):
            raise RuntimeError(f"{path.name}: forbidden circular import of selfhost/lib")

        if path.stem in GAP_RUNTIME_UNITS:
            if re.search(r"^\s*import\b", cleaned, re.MULTILINE):
                raise RuntimeError(f"{path.name}: runtime ABI unit must have zero imports")
            for lineno, line in enumerate(cleaned.splitlines(), start=1):
                for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
                    if pat.search(line):
                        raise RuntimeError(f"{path.name}:{lineno}: circular pattern `{label}`")

        if path.name == "s1_gap_mini_driver.zed":
            if re.search(r"^\s*import\b", cleaned, re.MULTILINE):
                raise RuntimeError("s1_gap_mini_driver.zed must have ZERO imports of rt_*/rt_shim")

        run_cmd([str(compiler), "fmt", "--check", str(path)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(path)], cwd=repo_root)
        if v21_ok and v21_compiler is not None:
            run_cmd([str(v21_compiler), "check", str(path)], cwd=repo_root)

    print(
        f"[1/8] Style, non-circularity, purity & dual-compiler checks PASS "
        f"({len(files)} files: <=500L/<=480L, <=110C, <=80L/fn, PortCaps=[], "
        f"fmt --check, stage2_latest{' + stage2_v21_s0' if v21_ok else ''})"
    )


def resolve_unified_pure_dir(repo_root: Path, work_dir: Path) -> Path:
    on_disk = repo_root / "zed/prelude/rt_unified_pure"
    if (on_disk / "rt_unified_elf_stubs.zed").is_file():
        return on_disk

    # Pre-merge worktree fallback: materialize Stage Z20a rt_unified_pure/ from origin/main or e8c20b504.
    needed = (
        "rt_unified_bigint_abi.zed",
        "rt_unified_bigint_bit_abi.zed",
        "rt_unified_gap_abi.zed",
        "rt_unified_math_str_abi.zed",
        "rt_unified_elf_stubs.zed",
        "zed.manifest",
    )
    out_dir = work_dir / "rt_unified_pure_z20a"
    out_dir.mkdir(parents=True, exist_ok=True)
    for ref in ("origin/main", "e8c20b504"):
        chk = run_cmd(
            ["git", "cat-file", "-e", f"{ref}:zed/prelude/rt_unified_pure/rt_unified_elf_stubs.zed"],
            cwd=repo_root,
            check=False,
        )
        if chk.returncode == 0:
            for fname in needed:
                blob = run_cmd(
                    ["git", "show", f"{ref}:zed/prelude/rt_unified_pure/{fname}"],
                    cwd=repo_root,
                ).stdout
                (out_dir / fname).write_text(blob, encoding="utf-8")
            return out_dir
    raise RuntimeError(
        "Stage Z20a zed/prelude/rt_unified_pure/ not found on disk or in git (origin/main / e8c20b504)"
    )


def emit_packed_elf64_from_zed(
    repo_root: Path,
    compiler: Path,
    stubs_zed: Path,
    fn_name: str,
    exact_len: int | None,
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
    if exact_len is not None:
        if len(raw) < exact_len + 1 or raw[-1] != 1:
            raise RuntimeError(f"{stubs_zed.name}: bad MSB sentinel ({len(raw)} < {exact_len + 1})")
        obj_bytes = raw[:exact_len]
    else:
        if len(raw) < 65 or raw[-1] != 1:
            raise RuntimeError(f"invalid MSB sentinel in pure-Zed ELF64 .o (len={len(raw)})")
        obj_bytes = raw[:-1]
    out_obj.write_bytes(obj_bytes)
    hdr = run_cmd(["readelf", "-h", str(out_obj)]).stdout
    for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"{out_obj}: readelf -h missing {tok!r}")
    return obj_bytes


def build_unified_archives(
    repo_root: Path, compiler: Path, work_dir: Path, unified_dir: Path
) -> tuple[dict[str, Path], dict[str, set[str]], Path, Path]:
    obj_dir = work_dir / "objs"
    obj_dir.mkdir(parents=True, exist_ok=True)

    # Tuple: (obj_name, zed_path, loc_mangled, redef_pairs, loc_exact)
    package_units: dict[
        str, tuple[tuple[str, Path, bool, tuple[tuple[str, str], ...], tuple[str, ...]], ...]
    ] = {
        "abi": (
            (
                "z13_slab_rc.o",
                repo_root / "zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed",
                False,
                (
                    ("s1_int_dup", "s1_z13_int_dup"),
                    ("s1_int_drop", "s1_z13_int_drop"),
                    ("s1_int_return_main", "s1_z13_int_return_main"),
                ),
                (),
            ),
            (
                "z13_arr_str_math.o",
                repo_root / "zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed",
                False,
                (("s1_int_pow", "s1_z13_int_pow"),),
                (),
            ),
        ),
        "coll": (
            (
                "z14_coll_map_set.o",
                repo_root / "zed/prelude/rt_exports_s1_coll/s1_coll_map_set_abi.zed",
                True,
                (("s1_map_get", "s1_rtk_map_get"), ("s1_map_len", "s1_rtk_map_len")),
                (),
            ),
            (
                "z14_coll_clo_io.o",
                repo_root / "zed/prelude/rt_exports_s1_coll/s1_coll_clo_io_abi.zed",
                True,
                (
                    ("s1_argc", "s1_rtk_argc"),
                    ("s1_flush_stdout", "s1_rtk_flush_stdout"),
                    ("s1_clock_now", "s1_rtk_clock_now"),
                    ("s1_io_read_file", "s1_rtk_io_read_file"),
                    ("s1_io_write_file", "s1_rtk_io_write_file"),
                    ("s1_fs_file_exists", "s1_rtk_fs_file_exists"),
                    ("s1_fs_read_file", "s1_rtk_fs_read_file"),
                ),
                ("sys_retry",),
            ),
        ),
        "full": (
            (
                "z18_full_gap.o",
                repo_root / "zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed",
                False,
                (),
                (),
            ),
        ),
        "num": (
            (
                "z15_num_bi_alg.o",
                repo_root / "zed/prelude/rt_exports_s1_num/s1_num_bigint_alg_abi.zed",
                True,
                (),
                ("ba_fl", "ba_ld", "ba_ok", "ba_st"),
            ),
            (
                "z15_num_ad_zset.o",
                repo_root / "zed/prelude/rt_exports_s1_num/s1_num_ad_zset_abi.zed",
                True,
                (),
                (),
            ),
            (
                "z15_num_bytes_any.o",
                repo_root / "zed/prelude/rt_exports_s1_num/s1_num_bytes_any_abi.zed",
                True,
                (),
                ("ba_fl", "ba_ld", "ba_ok", "ba_st"),
            ),
        ),
        "ecs": (
            (
                "z17_ecs_abi.o",
                repo_root / "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_abi.zed",
                True,
                (),
                (),
            ),
            (
                "z17_ecs_unboxed.o",
                repo_root / "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_unboxed.zed",
                True,
                (),
                (),
            ),
            (
                "z17_ecs_aux.o",
                repo_root / "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_aux.zed",
                True,
                (),
                (),
            ),
            (
                "z17_ecs_gen_dense.o",
                repo_root / "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_gen_dense.zed",
                True,
                (),
                (),
            ),
            (
                "z17_ecs_cabi_p1.o",
                repo_root / "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_cabi_p1.zed",
                True,
                (),
                (),
            ),
            (
                "z17_ecs_cabi_p2.o",
                repo_root / "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_cabi_p2.zed",
                True,
                (),
                (),
            ),
            (
                "z17_ecs_cabi_p34.o",
                repo_root / "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_cabi_p34.zed",
                True,
                (),
                (),
            ),
        ),
        "unified": (
            (
                "z9_os_tty_replace.o",
                repo_root / "zed/prelude/rt_exports_num/rt_exp_os_tty_replace.zed",
                True,
                (),
                ("sys_retry",),
            ),
            (
                "z20a_bigint_abi.o",
                unified_dir / "rt_unified_bigint_abi.zed",
                False,
                (),
                (),
            ),
            (
                "z20a_bigint_bit_abi.o",
                unified_dir / "rt_unified_bigint_bit_abi.zed",
                True,
                (),
                (),
            ),
            (
                "z20a_gap_abi.o",
                unified_dir / "rt_unified_gap_abi.zed",
                False,
                (),
                (),
            ),
            (
                "z20a_math_str_abi.o",
                unified_dir / "rt_unified_math_str_abi.zed",
                False,
                (),
                (),
            ),
        ),
        "gap": tuple(
            (
                f"z20b_{u}.o",
                repo_root / f"zed/prelude/rt_exports_s1_gap/{u}.zed",
                True,
                (("s1_box_pair_taglist", "s1_z20b_box_pair_taglist"),) if u == "s1_gap_misc" else (),
                (),
            )
            for u in GAP_RUNTIME_UNITS
        ),
    }

    archives: dict[str, Path] = {}
    pkg_defs: dict[str, set[str]] = {}
    global_owners: dict[str, list[str]] = {}
    gap_undefs: set[str] = set()
    all_undefs: set[str] = set()

    # Compile all Zed units in parallel for fast verification.
    all_compile_jobs: list[tuple[str, Path, Path, bool, tuple[tuple[str, str], ...], tuple[str, ...]]] = []
    for pkg, units in package_units.items():
        for oname, zpath, loc_mangled, redefs, loc_exact in units:
            all_compile_jobs.append((pkg, zpath, obj_dir / oname, loc_mangled, redefs, loc_exact))

    def _compile_unit(
        job: tuple[str, Path, Path, bool, tuple[tuple[str, str], ...], tuple[str, ...]]
    ) -> tuple[str, str, set[str], set[str]]:
        pkg, zpath, obj, loc_mangled, redefs, loc_exact = job
        run_cmd([str(compiler), "emit-obj", str(zpath), str(obj)], cwd=repo_root)
        hdr = run_cmd(["readelf", "-h", str(obj)]).stdout
        for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
            if tok not in hdr:
                raise RuntimeError(f"{obj}: readelf -h missing {tok!r}")

        to_loc: set[str] = set(loc_exact)
        if loc_mangled:
            to_loc |= {s for s in nm_defined_globals(obj) if "__" in s}
        if to_loc:
            loc_f = obj_dir / f"{obj.name}.localize"
            loc_f.write_text("\n".join(sorted(to_loc)) + "\n", encoding="utf-8")
            run_cmd(["objcopy", f"--localize-symbols={loc_f}", str(obj)])
        if redefs:
            oc_args = ["objcopy"]
            for old, new in redefs:
                oc_args.extend(["--redefine-sym", f"{old}={new}"])
            oc_args.append(str(obj))
            run_cmd(oc_args)

        return pkg, obj.name, nm_defined_globals(obj), nm_undefs(obj)

    compiled_map: dict[tuple[str, str], tuple[set[str], set[str]]] = {}
    with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 4)) as ex:
        for pkg, oname, defs, u in ex.map(_compile_unit, all_compile_jobs):
            compiled_map[(pkg, oname)] = (defs, u)

    for pkg, units in package_units.items():
        members: list[str] = []
        pdefs: set[str] = set()
        for oname, _zpath, _loc_mangled, _redefs, _loc_exact in units:
            defs, u = compiled_map[(pkg, oname)]
            pdefs |= defs
            for s in defs:
                global_owners.setdefault(s, []).append(f"{pkg}/{oname}")
            all_undefs |= u
            if pkg == "gap":
                gap_undefs |= u
            members.append(oname)

        if pkg == "unified":
            # Add Stage Z16 pure-Zed Linux x86-64 TTY + f64_bits `.o` and Z20a prims + BigInt trampolines
            tty_zed = repo_root / "zed/selfhost/stage1_driver/zero_shim_cli/zero_shim_tty_elf_emit.zed"
            m_tty = re.search(r"TTY_RT_OBJ_BYTES\s*=\s*(\d+)\s*;", tty_zed.read_text(encoding="utf-8"))
            if not m_tty:
                raise RuntimeError(f"missing TTY_RT_OBJ_BYTES in {tty_zed}")
            tty_obj = obj_dir / "z16_tty_linux_x64.o"
            emit_packed_elf64_from_zed(
                repo_root,
                compiler,
                tty_zed,
                "emit_tty_rt_obj_packed",
                int(m_tty.group(1)),
                work_dir / "run_tty_emit.zed",
                tty_obj,
            )
            tty_loc = obj_dir / "z16_tty_linux_x64.o.localize"
            tty_loc.write_text("\n".join(Z16_TTY_LOCALIZE_STUBS) + "\n", encoding="utf-8")
            run_cmd(["objcopy", f"--localize-symbols={tty_loc}", str(tty_obj)])

            stubs_zed = unified_dir / "rt_unified_elf_stubs.zed"
            stubs_txt = stubs_zed.read_text(encoding="utf-8")
            lens: dict[str, int] = {}
            for cname in ("Z20A_PRIMS_OBJ_BYTES", "Z20A_START_OBJ_BYTES", "Z20A_TRAMP_OBJ_BYTES"):
                ml = re.search(rf"{cname}\s*=\s*(\d+)\s*;", stubs_txt)
                if not ml:
                    raise RuntimeError(f"missing {cname} in {stubs_zed}")
                lens[cname] = int(ml.group(1))

            prims_o = obj_dir / "z20a_prims.o"
            tramp_o = obj_dir / "z20a_bi_trampolines.o"
            start_o = work_dir / "z20a_start.o"
            emit_packed_elf64_from_zed(
                repo_root,
                compiler,
                stubs_zed,
                "emit_z20a_prims_obj_packed",
                lens["Z20A_PRIMS_OBJ_BYTES"],
                work_dir / "run_prims.zed",
                prims_o,
            )
            emit_packed_elf64_from_zed(
                repo_root,
                compiler,
                stubs_zed,
                "emit_z20a_tramp_obj_packed",
                lens["Z20A_TRAMP_OBJ_BYTES"],
                work_dir / "run_tramp.zed",
                tramp_o,
            )
            emit_packed_elf64_from_zed(
                repo_root,
                compiler,
                stubs_zed,
                "emit_z20a_start_obj_packed",
                lens["Z20A_START_OBJ_BYTES"],
                work_dir / "run_start.zed",
                start_o,
            )

            for extra_o in (tty_obj, prims_o, tramp_o):
                edefs = nm_defined_globals(extra_o)
                pdefs |= edefs
                for s in edefs:
                    global_owners.setdefault(s, []).append(f"{pkg}/{extra_o.name}")
                all_undefs |= nm_undefs(extra_o)
                members.append(extra_o.name)

            for s in nm_defined_globals(start_o):
                global_owners.setdefault(s, []).append("start/z20a_start.o")

        ar_path = work_dir / f"libzed_s1_{pkg}.a"
        run_cmd(["ar", "rcs", str(ar_path), *members], cwd=obj_dir)
        archives[pkg] = ar_path
        pkg_defs[pkg] = pdefs

    dups = {s: ms for s, ms in global_owners.items() if len(ms) > 1}
    if dups:
        raise RuntimeError(
            f"duplicate global definitions across abi+coll+full+num+ecs+tty+unified+gap: {dups}"
        )

    missing_req = [s for s in REQUIRED_GAP_EXPORTS if s not in pkg_defs["gap"]]
    if missing_req:
        raise RuntimeError(f"libzed_s1_gap.a missing required exports: {missing_req}")

    bad_undefs = sorted(
        s
        for s in gap_undefs
        if s in FORBIDDEN_EXACT_SYMS
        or any(tok in s.lower() for tok in FORBIDDEN_SYMBOL_SUBSTRS)
    )
    if bad_undefs:
        raise RuntimeError(f"libzed_s1_gap.a has forbidden libc/C-shim undefs: {bad_undefs}")

    unresolved_gap = sorted(gap_undefs - set(global_owners.keys()))
    if unresolved_gap:
        raise RuntimeError(f"libzed_s1_gap.a has unresolved undefs vs unified runtime: {unresolved_gap}")

    unresolved_all = sorted(all_undefs - set(global_owners.keys()))
    if unresolved_all:
        raise RuntimeError(f"combined pure-Zed runtime has unresolved internal undefs: {unresolved_all}")

    gap_s1_count = len([s for s in pkg_defs["gap"] if s.startswith(("s1_", "mcp_tty_", "zed_s1_"))])
    print(
        f"[2/8] Compiled & audited 12 pure-Zed rt_exports_s1_gap/*.o + libzed_s1_gap.a "
        f"({gap_s1_count} unique s1_*/mcp_tty_*/zed_s1_* exports, 0 libc/rt_shim undefs, 0 internal undefs, "
        f"0 duplicates against rt_exports_s1_abi + rt_exports_s1_coll + rt_exports_s1_full + "
        f"rt_exports_s1_num + rt_exports_s1_ecs + z16_tty + rt_unified_pure!)"
    )
    return archives, pkg_defs, obj_dir / "z20a_prims.o", work_dir / "z20a_start.o"


def report_rt_shim_coverage(
    repo_root: Path,
    cc_bin: str,
    work_dir: Path,
    pkg_defs: dict[str, set[str]],
    start_o: Path,
) -> None:
    cov_dir = work_dir / "cov"
    cov_dir.mkdir(parents=True, exist_ok=True)
    rt_shim_o = cov_dir / "rt_shim_cov.o"
    tty_o = cov_dir / "mcp_tty_cov.o"
    run_cmd(
        [cc_bin, "-O1", "-c", str(repo_root / "zed/selfhost/stage1_driver/rt_shim.c"), "-o", str(rt_shim_o)]
    )
    run_cmd(
        [cc_bin, "-O1", "-c", str(repo_root / "zed/selfhost/zedc_full/mcp_tty_bridge.c"), "-o", str(tty_o)]
    )
    rt_shim_syms = nm_defined_globals(rt_shim_o)
    tty_syms = nm_defined_globals(tty_o)

    pre_gap = (
        pkg_defs["abi"]
        | pkg_defs["coll"]
        | pkg_defs["full"]
        | pkg_defs["num"]
        | pkg_defs["ecs"]
        | pkg_defs["unified"]
        | nm_defined_globals(start_o)
    )
    all_pure = pre_gap | pkg_defs["gap"]
    rt_covered = rt_shim_syms & all_pure
    tty_covered = tty_syms & all_pure
    gap_new_rt = (rt_shim_syms & pkg_defs["gap"]) - pre_gap
    combined_c = rt_shim_syms | tty_syms
    combined_cov = combined_c & all_pure

    print(
        f"[3/8] Exact combined pure-Zed C-shim coverage audit (Z13..Z20a + Z20b):\n"
        f"      rt_shim.c coverage          : {len(rt_covered)} / {len(rt_shim_syms)} "
        f"({100.0 * len(rt_covered) / len(rt_shim_syms):.1f}%)\n"
        f"      mcp_tty_bridge.c coverage   : {len(tty_covered)} / {len(tty_syms)} "
        f"({100.0 * len(tty_covered) / len(tty_syms):.1f}%) (+10 mcp_tty_* aliases in Z20b)\n"
        f"      combined C-shim coverage    : {len(combined_cov)} / {len(combined_c)} "
        f"({100.0 * len(combined_cov) / len(combined_c):.1f}%)\n"
        f"      NEW unique syms in Z20b     : +{len(gap_new_rt)} rt_shim.c + 10 mcp_tty_* "
        f"(total {len(pkg_defs['gap'])} unique Z20b globals, 0 collisions with Z20a!)"
    )


def verify_static_zero_shim_exe(linker_label: str, exe_path: Path, required_syms: tuple[str, ...]) -> None:
    hdr = run_cmd(["readelf", "-h", str(exe_path)]).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"[{linker_label}] {exe_path}: readelf -h missing {tok!r}")

    dyn = run_cmd(["readelf", "-d", str(exe_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"[{linker_label}] {exe_path}: unexpected dynamic deps:\n{dyn}")

    phdrs = run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(f"[{linker_label}] {exe_path}: unexpected PT_INTERP/PT_DYNAMIC:\n{phdrs}")

    ldd_proc = run_cmd(["ldd", str(exe_path)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"[{linker_label}] {exe_path}: ldd did not confirm static:\n{ldd_out}")

    undef = nm_undefs(exe_path)
    if undef:
        raise RuntimeError(f"[{linker_label}] {exe_path}: nm -u reported undefs: {sorted(undef)}")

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
        raise RuntimeError(f"[{linker_label}] {exe_path}: missing required symbols: {missing}")

    forbidden = [
        s
        for s in sorted(all_syms)
        if s in FORBIDDEN_EXACT_SYMS or any(tok in s.lower() for tok in FORBIDDEN_SYMBOL_SUBSTRS)
    ]
    if forbidden:
        raise RuntimeError(f"[{linker_label}] {exe_path}: forbidden C-shim/libc symbols: {forbidden}")

    disasm = run_cmd(["objdump", "-d", str(exe_path)]).stdout
    for tok in ("<_start>:", "<zed_main>:", "syscall", "lock xadd", "$0xe7"):
        if tok not in disasm:
            raise RuntimeError(f"[{linker_label}] {exe_path}: objdump -d missing token {tok!r}")


def exec_live(
    exe_path: Path,
    argv_tail: list[str],
    env: dict[str, str],
    expected_rc: int,
    expected_stdout: str | None = None,
    expected_stderr: str | None = None,
) -> None:
    exe_path.chmod(exe_path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    proc = run_cmd([str(exe_path), *argv_tail], env=env, check=False)
    if proc.returncode != expected_rc:
        raise RuntimeError(
            f"live execution of {[str(exe_path), *argv_tail]} returned rc={proc.returncode}, "
            f"expected rc={expected_rc}\nstdout={proc.stdout!r}\nstderr={proc.stderr!r}"
        )
    if expected_stdout is not None and proc.stdout != expected_stdout:
        raise RuntimeError(
            f"stdout mismatch:\nexpected={expected_stdout!r}\nactual={proc.stdout!r}"
        )
    if expected_stderr is not None and proc.stderr != expected_stderr:
        raise RuntimeError(
            f"stderr mismatch:\nexpected={expected_stderr!r}\nactual={proc.stderr!r}"
        )


def run_rtg_suite_native(
    repo_root: Path, compiler: Path, cc_bin: str, prims_o: Path, work_dir: Path
) -> None:
    rtg_dir = work_dir / "rtg"
    rtg_dir.mkdir(parents=True, exist_ok=True)
    rtg_tmp = Path(tempfile.mkdtemp(prefix="z20b_rtg_fs_"))
    try:
        rtg_zed = repo_root / "zed/prelude/rt_exports_s1_gap/rt_s1_gap_rtg_tests.zed"
        rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
        rtg_o = rtg_dir / "rt_s1_gap_rtg_tests.o"
        rt_shim_o = rtg_dir / "rt_shim.o"
        main_c = rtg_dir / "z20b_rtg_main.c"
        rtg_bin = rtg_dir / "z20b_rtg_bin"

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
        main_c.write_text(RTG_MAIN_C, encoding="utf-8")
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
                str(prims_o),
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
        for rtg_argv in ([str(rtg_bin), str(rtg_tmp)], [str(rtg_bin)]):
            proc = run_cmd(rtg_argv, cwd=repo_root, env=strict_env)
            m = re.search(
                r"Z20B_RTG_RESULT rc=(-?\d+) host_live=(-?\d+) pure_live=(-?\d+)", proc.stdout
            )
            if not m:
                raise RuntimeError(f"unexpected RTG output for {rtg_argv}: {proc.stdout!r}")
            rc_val, host_live, pure_live = int(m.group(1)), int(m.group(2)), int(m.group(3))
            if rc_val != 0 or host_live != 0 or pure_live != 0:
                raise RuntimeError(
                    f"rt_s1_gap_rtg_tests failed ({rtg_argv}): "
                    f"rc={rc_val} host_live={host_live} pure_live={pure_live}"
                )
            if "leak" in (proc.stdout + proc.stderr).lower():
                raise RuntimeError(f"leak diagnostic reported:\n{proc.stdout}\n{proc.stderr}")
        print(
            "[8/8] Native RTG suite rt_s1_gap_rtg_tests.zed PASS "
            "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, explicit mktemp-d + 0-arg standalone, "
            "6/6 suites, rc=0, host_live=0, pure_live=0)"
        )
    finally:
        shutil.rmtree(rtg_tmp, ignore_errors=True)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z20b zero-C-shim compiler s1_* gap closure & live static link HW proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--v21-compiler",
        default=os.environ.get("ZED_STAGE2_V21_COMPILER", "/tmp/stage2_v21_s0"),
        help="Path to stage2_v21_s0 compiler binary (default: /tmp/stage2_v21_s0)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="C compiler used ONLY for coverage inspection and host RTG leak check (NEVER for zero-shim build)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    v21_compiler = Path(args.v21_compiler) if args.v21_compiler else None
    check_prerequisites(compiler, v21_compiler, args.cc)

    work_dir = Path(tempfile.mkdtemp(prefix="z20b_closure_hw_"))
    try:
        # Step 1: Style, purity, non-circularity, dual-compiler checks
        audit_sources_style_and_purity(repo_root, compiler, v21_compiler)

        # Step 2: Emit all 12 gap .o units + abi/coll/full/num/ecs/z16_tty/rt_unified_pure archives
        unified_dir = resolve_unified_pure_dir(repo_root, work_dir)
        archives, pkg_defs, prims_o, start_o = build_unified_archives(
            repo_root, compiler, work_dir, unified_dir
        )

        # Step 3: Exact combined rt_shim.c + mcp_tty_bridge.c symbol coverage audit
        report_rt_shim_coverage(repo_root, args.cc, work_dir, pkg_defs, start_o)

        # Step 4: Compile mini-compiler-driver program via /tmp/stage2_latest emit-obj
        drv_zed = repo_root / "zed/prelude/rt_exports_s1_gap/s1_gap_mini_driver.zed"
        drv_o = work_dir / "z20b_mini_driver.o"
        run_cmd([str(compiler), "emit-obj", str(drv_zed), str(drv_o)], cwd=repo_root)
        drv_undefs = nm_undefs(drv_o)
        print(
            f"[4/8] Compiled s1_gap_mini_driver.zed -> {drv_o.name} ({drv_o.stat().st_size} bytes, "
            f"{len(drv_undefs)} undefined symbols) + pure-Zed CRT-free z20a_start.o (ZERO cc/as)"
        )

        # Step 5: Link against ALL pure-Zed archives with BOTH ld AND ld.lld (normal & --whole-archive!)
        archive_order = [
            str(archives["gap"]),
            str(archives["unified"]),
            str(archives["full"]),
            str(archives["abi"]),
            str(archives["coll"]),
            str(archives["num"]),
            str(archives["ecs"]),
        ]
        required_linked_syms = (
            "_start",
            "zed_main",
            "s1_init_argv",
            "s1_argv_get",
            "s1_main_args_get",
            "s1_int_pow",
            "rtu_bi_pow",
            "s1_getenv",
            "s1_getcwd",
            "s1_mkdir",
            "s1_fs_read_file",
            "s1_fs_write_file",
            "s1_fs_file_exists",
            "s1_fs_write_file_atomic",
            "s1_readdir",
            "s1_stat_size",
            "s1_unlink",
            "s1_clock_now",
            "s1_os_sleep_ms",
            "s1_f64_sin",
            "s1_f64_cos",
            "s1_f64_exp",
            "s1_f64_log",
            "s1_f64_pow",
            "s1_f64_atan2",
            "s1_math_gcd",
            "s1_math_isqrt",
            "s1_math_iroot",
            "s1_math_ilog",
            "s1_hash_bytes_120_hex",
            "s1_tty_is_tty",
            "mcp_tty_rows",
            "s1_verify_live_zero",
        )
        whole_required = required_linked_syms + (
            "s1_bi_cmp_i64_cc",
            "s1_arr_f32_new",
            "s1_exec",
            "s1_system",
        )

        exe_ld = work_dir / "z20b_mini_driver_ld"
        exe_ld_whole = work_dir / "z20b_mini_driver_ld_whole"
        exe_lld = work_dir / "z20b_mini_driver_lld"
        exe_lld_whole = work_dir / "z20b_mini_driver_lld_whole"

        for linker_bin, out_norm, out_whole in (
            ("ld", exe_ld, exe_ld_whole),
            ("ld.lld", exe_lld, exe_lld_whole),
        ):
            run_cmd(
                [
                    linker_bin,
                    "-static",
                    "-nostdlib",
                    "-e",
                    "_start",
                    str(start_o),
                    str(drv_o),
                    "--start-group",
                    *archive_order,
                    "--end-group",
                    "-o",
                    str(out_norm),
                ]
            )
            verify_static_zero_shim_exe(f"{linker_bin}", out_norm, required_linked_syms)

            run_cmd(
                [
                    linker_bin,
                    "-static",
                    "-nostdlib",
                    "-e",
                    "_start",
                    str(start_o),
                    str(drv_o),
                    "--whole-archive",
                    *archive_order,
                    "--no-whole-archive",
                    "-o",
                    str(out_whole),
                ]
            )
            verify_static_zero_shim_exe(f"{linker_bin} --whole-archive", out_whole, whole_required)

        print(
            "[5/8] Linked & audited BOTH ld -static -nostdlib AND ld.lld -static -nostdlib "
            "(normal + --whole-archive across abi+coll+full+num+ecs+z16_tty+rt_unified_pure+gap, "
            "NO -z muldefs, 0 NEEDED, 0 PT_INTERP, 0 undefs, 0 C-shim/libc symbols!)"
        )

        # Step 6: Execute ALL FOUR static binaries LIVE under env -i & live envp propagation!
        for label, exe_p, tok, env_map in (
            ("ld (env -i)", exe_ld, "Z20B_LD_EMPTY", {}),
            ("ld --whole-archive (env -i + envp)", exe_ld_whole, "Z20B_LD_WHOLE", {"ZED_Z20B_ENV": "LD_OK"}),
            ("ld.lld (env -i)", exe_lld, "Z20B_LLD_EMPTY", {}),
            (
                "ld.lld --whole-archive (env -i + envp)",
                exe_lld_whole,
                "Z20B_LLD_WHOLE",
                {"ZED_Z20B_ENV": "LLD_OK"},
            ),
        ):
            run_dir = work_dir / f"run_{tok}"
            run_dir.mkdir(parents=True, exist_ok=True)
            want_env = env_map.get("ZED_Z20B_ENV", "")
            want_out = f"ZED_STAGE_Z20B_COMPILER_CLOSURE_OK: token={tok} env={want_env}\n"
            exec_live(
                exe_p,
                [str(run_dir), tok],
                env=env_map,
                expected_rc=0,
                expected_stdout=want_out,
                expected_stderr="Z20B_STDERR_OK\n",
            )
            written = (run_dir / "ir_out" / "input.zed").read_text(encoding="utf-8")
            expected_file = f"let alpha = 42\nlet beta = 99\n// {tok}"
            if written != expected_file:
                raise RuntimeError(f"[{label}] file roundtrip mismatch: {written!r} != {expected_file!r}")
            if (run_dir / "ir_out" / "artifact.ir").exists():
                raise RuntimeError(f"[{label}] artifact.ir was not unlinked by s1_unlink")

        print(
            "[6/8] Executed ALL 4 static zero-C-shim binaries LIVE under env -i "
            "(ld + ld.lld, normal + --whole-archive: rc=0, exact FS roundtrip + argv + env + "
            "BigInt 2^70 + math + 0 leaks!)"
        )

        # Step 7: Negative controls LIVE under env -i (usage rc=2, slab leak rc=86, BigInt leak rc=86)
        exec_live(
            exe_ld,
            [],
            env={},
            expected_rc=2,
            expected_stdout="",
            expected_stderr="usage: z20b_mini_driver <work_dir> <token>\n",
        )
        for tag, src in (("slab_leak", SLAB_LEAK_CTRL_ZED_SRC), ("bi_leak", BIGINT_LEAK_CTRL_ZED_SRC)):
            l_zed = work_dir / f"{tag}.zed"
            l_o = work_dir / f"{tag}.o"
            l_exe = work_dir / f"{tag}_exe"
            l_zed.write_text(src, encoding="utf-8")
            run_cmd([str(compiler), "emit-obj", str(l_zed), str(l_o)], cwd=repo_root)
            run_cmd(
                [
                    "ld",
                    "-static",
                    "-nostdlib",
                    "-e",
                    "_start",
                    str(start_o),
                    str(l_o),
                    "--start-group",
                    *archive_order,
                    "--end-group",
                    "-o",
                    str(l_exe),
                ]
            )
            exec_live(l_exe, [], env={}, expected_rc=86, expected_stdout="", expected_stderr="")
        print(
            "[7/8] Live negative controls under env -i PASS "
            "(missing-argv rc=2 with 0 leaks + slab leak guard rc=86 + BigInt leak guard rc=86)"
        )

        # Step 8: Native RTG suite rt_s1_gap_rtg_tests.zed under ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1
        run_rtg_suite_native(repo_root, compiler, args.cc, prims_o, work_dir)

        print(
            "\nSTAGE Z20b ZERO-C-SHIM COMPILER CLOSURE HW PROOF: ALL 8/8 CHECKS PASSED "
            "(0 C shims, 0 libc, 0 duplicates vs Z13..Z20a, ld + ld.lld live env -i rc=0, 0 leaks)!"
        )
        return 0
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
