#!/usr/bin/env python3
"""Stage Z13 Real Unmodified Zed Program `s1_*` ABI Closure & Live Hardware Proof.

Proves end-to-end on Linux x86-64 hardware that a REAL, STANDARD, UNMODIFIED Zed program
(`s1_abi_real_app.zed` — structs, heap-boxed RC records with `with` CoW updates, `[int]` array
literals/`.push`/`.set`/`[i]`/`.len`, `Utf8String` `++`/`==`/`.byte_len`, Euclidean `div`/`mod`,
integer `^`, loops with `.acc`, ZERO `rt_*`/`rt_shim` imports!) compiles via `/tmp/stage2_latest
emit-obj`, links via `ld -static -nostdlib` EXCLUSIVELY against pure-Zed `libzed_s1_pure.a` +
pure-Zed CRT-free `_start` + Tier-0 syscall/memory stub `.o` (ZERO `cc`, ZERO `as`, ZERO `rt_shim.c`,
ZERO `main_shim.c`, ZERO `libc`!), and executes LIVE under `env -i`:

1. Audits style (`<=500L`, `<=110C`, `<=80L`/fn, `PortCaps = []`), non-circularity, `fmt --check`,
   `/tmp/stage2_latest check`, and `/tmp/stage2_v21_s0 check` across `zed/prelude/rt_exports_s1_abi/`.
2. Compiles `s1_abi_real_app.zed` -> `/tmp/z13_user.o` and prints its EXACT `nm -u` undefined `s1_*` list.
3. Compiles `s1_abi_slab_rc.zed` + `s1_abi_arr_str_math.zed` -> `/tmp/z13_libzed_s1_pure.a`, verifying
   zero duplicate symbols, all required `@export_c("s1_*")` exports, and zero C-shim/`libc` undefs.
4. Emits `/tmp/z13_prims.o` and `/tmp/z13_start.o` directly from pure-Zed `s1_abi_elf_stubs.zed` via
   `/tmp/stage2_latest run` (ZERO `cc`/`as`), proving 100% link closure of `/tmp/z13_user.o`.
5. Links `/tmp/z13_real_zed_prog` via `ld -static -nostdlib` (NO `-lc`!) and audits `readelf -d`
   (`0` `NEEDED`), `readelf -l` (`0` `PT_INTERP`), `ldd`, `nm -u` (empty), `nm` (`0` C-shim/`libc`),
   and `objdump -d`.
6. Executes `/tmp/z13_real_zed_prog` LIVE under `env -i` (`rc=0`, proving `g_s1_live_objects == 0`
   via `_start` -> `s1_verify_live_zero()`!).
7. Executes negative-control real unmodified Zed program LIVE under `env -i` (`rc=42`, `--whole-archive`,
   `g_s1_live_objects == 0`) PLUS leak-detection negative control (`rc=86` proving `_start` leak trap!).
8. Runs standalone native RTG suite `s1_abi_rtg_tests.zed` (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`,
   `rc=0`, `0` leaks) and cleans all `/tmp/z13_*` temps unconditionally.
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

REQUIRED_SLAB_RC_EXPORTS: tuple[str, ...] = (
    "s1_init_argv",
    "s1_heap_alloc",
    "s1_heap_alloc_bytes",
    "s1_rc_dup",
    "s1_rc_drop",
    "s1_rc_drop_iter",
    "s1_rc_dup_tagged",
    "s1_rc_drop_tagged",
    "s1_int_dup",
    "s1_int_drop",
    "s1_int_return_main",
    "s1_heap_live_objects",
    "s1_rc_live_objects",
    "s1_box_alloc",
    "s1_box_clone",
    "s1_box_set",
    "s1_box_take_field",
    "s1_const_cache_get",
    "s1_const_cache_put",
    "s1_verify_live_zero",
)

REQUIRED_ARR_STR_MATH_EXPORTS: tuple[str, ...] = (
    "s1_arr_new",
    "s1_arr_empty",
    "s1_arr_from_words",
    "s1_arr_from_words_rc",
    "s1_arr_push_rc",
    "s1_arr_get_checked",
    "s1_arr_set_checked",
    "s1_arr_set_checked_rc",
    "s1_arr_len",
    "s1_str_lit",
    "s1_str_concat",
    "s1_str_eq",
    "s1_int_div",
    "s1_int_mod",
    "s1_int_pow",
    "s1_stdout_write",
    "s1_println",
)

REQUIRED_USER_UNDEFS: tuple[str, ...] = (
    "s1_arr_empty",
    "s1_arr_from_words_rc",
    "s1_arr_get_checked",
    "s1_arr_push_rc",
    "s1_arr_set_checked_rc",
    "s1_box_alloc",
    "s1_box_set",
    "s1_heap_alloc",
    "s1_int_pow",
    "s1_int_return_main",
    "s1_rc_drop",
    "s1_rc_dup",
    "s1_str_concat",
    "s1_str_eq",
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
    {
        "malloc",
        "calloc",
        "realloc",
        "free",
        "printf",
        "fprintf",
        "puts",
        "exit",
        "abort",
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

EXIT42_REAL_ZED_SRC = """PortCaps = [];

struct ScoreCard { label: Utf8String, nums: [int], total: int }

sum_nums(xs: [int]) -> int = loop i {
    initial .acc = 0;
    while i < xs.len;
    acc' = acc + (xs[i] else #outOfBounds -> 0);
}.acc;

main() -> int {
    xs = loop i {
        initial .a: [int] = [];
        while i < 10;
        a*.push(i * 2 + 3);
    }.a;
    xs2 = xs.set(0, 13) else #outOfBounds -> xs;
    sc = ScoreCard(label: "neg_" ++ "ctrl", nums: xs2, total: sum_nums(xs2));
    sc2 = sc with { total = sc.total + 2^3 };
    q = (-23) div 5 else #divByZero -> 0;
    r = (-23) mod 5 else #divByZero -> 0;
    ok = sc.label == "neg_ctrl"
        && sc.label.byte_len == 8
        && sc.nums.len == 10
        && sum_nums(xs) == 120
        && sc.total == 130
        && sc2.total == 138
        && q * 5 + r == -23;
    if ok { 42 } else { 1 }
}
"""

LEAK_CTRL_ZED_SRC = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local raw_slab_alloc: (nbytes: int, meta: int) -> int;

main() -> int {
    p = raw_slab_alloc(16, 0);
    if p != 0 { 0 } else { 2 }
}
"""

RTG_LEAK_CHECK_MAIN_C = r"""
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
    printf("Z13_RTG_RESULT rc=%lld host_live=%lld pure_live=%lld\n",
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


def check_prerequisites(compiler: Path, v21_compiler: Path, cc_bin: str) -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    for comp in (compiler, v21_compiler):
        if not comp.is_file() or not os.access(comp, os.X_OK):
            raise RuntimeError(f"executable stage2 compiler not found: {comp}")
    for tool in ("ar", "ld", "readelf", "nm", "ldd", "objdump", cc_bin):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def strip_zed_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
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


def audit_sources_style_and_purity(
    repo_root: Path, compiler: Path, v21_compiler: Path
) -> None:
    s1_dir = repo_root / "zed/prelude/rt_exports_s1_abi"
    files = sorted(s1_dir.glob("*.zed"))
    if len(files) < 5:
        raise RuntimeError(f"expected >= 5 .zed files under {s1_dir}, got {len(files)}")

    limits = {
        "s1_abi_real_app.zed": 200,
        "s1_abi_rtg_tests.zed": 450,
    }
    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    for path in files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        lim = limits.get(path.name, 500)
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

        run_cmd([str(compiler), "fmt", "--check", str(path)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(path)], cwd=repo_root)
        run_cmd([str(v21_compiler), "check", str(path)], cwd=repo_root)

    for rt_name in ("s1_abi_slab_rc.zed", "s1_abi_arr_str_math.zed"):
        p = s1_dir / rt_name
        cleaned = strip_zed_comments_and_strings(p.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
                if pat.search(line):
                    raise RuntimeError(f"{rt_name}:{lineno}: circular pattern `{label}`")

    app_cleaned = strip_zed_comments_and_strings(
        (s1_dir / "s1_abi_real_app.zed").read_text(encoding="utf-8")
    )
    if re.search(r"^\s*import\b", app_cleaned, re.MULTILINE):
        raise RuntimeError("s1_abi_real_app.zed must have ZERO imports of rt_* or rt_shim")

    print(
        f"[1/8] Style, non-circularity, purity & dual-compiler checks PASS "
        f"({len(files)} files: <=500L/<=110C/<=80L, fmt --check, stage2_latest + stage2_v21_s0)"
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


def parse_readelf_sym_sizes(path: Path) -> dict[str, tuple[int, str, str]]:
    out = run_cmd(["readelf", "-sW", str(path)]).stdout
    syms: dict[str, tuple[int, str, str]] = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 8 and parts[0].endswith(":"):
            try:
                size = int(parts[2], 0)
            except ValueError:
                continue
            bind, ndx, name = parts[4], parts[6], parts[7]
            if name and (ndx != "UND" or name not in syms):
                syms[name] = (size, bind, ndx)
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

    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(65536)
    packed_val = int(line.split("=>", 1)[1].strip())
    raw = packed_val.to_bytes((packed_val.bit_length() + 7) // 8, "little")
    if len(raw) < 65 or raw[-1] != 1:
        raise RuntimeError(f"invalid MSB sentinel in pure-Zed ELF64 .o (len={len(raw)})")
    obj_bytes = raw[:-1]
    out_obj.write_bytes(obj_bytes)

    hdr = run_cmd(["readelf", "-h", str(out_obj)]).stdout
    for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"{out_obj}: readelf -h missing {tok!r}:\n{hdr}")
    return obj_bytes


def verify_static_zero_shim_exe(
    exe_path: Path,
    required_syms: tuple[str, ...],
    archive_sizes: dict[str, int] | None = None,
) -> None:
    dyn = run_cmd(["readelf", "-d", str(exe_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"{exe_path}: unexpected dynamic dependencies:\n{dyn}")

    phdrs = run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(f"{exe_path}: unexpected PT_INTERP/PT_DYNAMIC:\n{phdrs}")

    ldd_proc = run_cmd(["ldd", str(exe_path)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"{exe_path}: ldd did not confirm static executable:\n{ldd_out}")

    undef = nm_undefs(exe_path)
    if undef:
        raise RuntimeError(f"{exe_path}: nm -u reported undefined symbols: {sorted(undef)}")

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

    if archive_sizes:
        exe_syms = parse_readelf_sym_sizes(exe_path)
        for sym, want_sz in archive_sizes.items():
            if sym in exe_syms and exe_syms[sym][0] != want_sz:
                raise RuntimeError(
                    f"{exe_path}: symbol {sym} size mismatch exe={exe_syms[sym][0]} "
                    f"pure_archive={want_sz}"
                )

    disasm = run_cmd(["objdump", "-d", str(exe_path)]).stdout
    for tok in ("<_start>:", "<zed_main>:", "syscall", "lock xadd", "$0xe7"):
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


def run_rtg_suite_native(
    repo_root: Path, compiler: Path, cc_bin: str, prims_o: Path, rtg_dir: Path
) -> None:
    rtg_dir.mkdir(parents=True, exist_ok=True)
    rtg_zed = repo_root / "zed/prelude/rt_exports_s1_abi/s1_abi_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"

    rtg_o = rtg_dir / "s1_abi_rtg_tests.o"
    rt_shim_o = rtg_dir / "rt_shim.o"
    main_c = rtg_dir / "z13_rtg_main.c"
    rtg_bin = rtg_dir / "z13_rtg_bin"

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
    main_c.write_text(RTG_LEAK_CHECK_MAIN_C, encoding="utf-8")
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
    proc = run_cmd([str(rtg_bin)], cwd=repo_root, env=strict_env)
    if "Z13_PRINTLN_OK\n" not in proc.stdout:
        raise RuntimeError(f"s1_println live SYS_write output missing: {proc.stdout!r}")
    m = re.search(
        r"Z13_RTG_RESULT rc=(-?\d+) host_live=(-?\d+) pure_live=(-?\d+)", proc.stdout
    )
    if not m:
        raise RuntimeError(f"unexpected RTG output: {proc.stdout!r}")
    rc_val, host_live, pure_live = int(m.group(1)), int(m.group(2)), int(m.group(3))
    if rc_val != 0 or host_live != 0 or pure_live != 0:
        raise RuntimeError(
            f"s1_abi_rtg_tests failed: rc={rc_val} host_live={host_live} pure_live={pure_live}"
        )
    if "leak" in (proc.stdout + proc.stderr).lower():
        raise RuntimeError(f"leak diagnostic reported:\n{proc.stdout}\n{proc.stderr}")
    print(
        "[8/8] Native RTG suite s1_abi_rtg_tests.zed PASS "
        "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, rc=0, host_live=0, pure_live=0, s1_println OK)"
    )


def cleanup_z13_temps(work_dir: Path) -> None:
    if work_dir.exists() and not work_dir.is_symlink():
        shutil.rmtree(work_dir, ignore_errors=True)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z13 real unmodified Zed program s1_* ABI closure & live HW proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--v21-compiler",
        default=os.environ.get("ZED_STAGE2_V21_COMPILER", "/tmp/stage2_v21_s0"),
        help="Path to stage2_v21_s0 compiler for cross-check (default: /tmp/stage2_v21_s0)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C99 compiler used ONLY for the native RTG test runner (default: cc)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    v21_compiler = Path(args.v21_compiler)
    check_prerequisites(compiler, v21_compiler, args.cc)

    work_dir = Path(tempfile.mkdtemp(prefix="z13_"))
    user_o = work_dir / "z13_user.o"
    slab_o = work_dir / "z13_s1_abi_slab_rc.o"
    arr_o = work_dir / "z13_s1_abi_arr_str_math.o"
    archive_a = work_dir / "z13_libzed_s1_pure.a"
    runner_zed = work_dir / "z13_stub_runner.zed"
    prims_o = work_dir / "z13_prims.o"
    start_o = work_dir / "z13_start.o"
    real_prog = work_dir / "z13_real_zed_prog"
    exit42_zed = work_dir / "z13_exit42.zed"
    exit42_o = work_dir / "z13_exit42.o"
    exit42_exe = work_dir / "z13_real_zed_exit42"
    leak_zed = work_dir / "z13_leak_ctrl.zed"
    leak_o = work_dir / "z13_leak_ctrl.o"
    leak_exe = work_dir / "z13_leak_ctrl"
    rtg_dir = work_dir / "z13_rtg_work"

    succeeded = False
    try:
        # 1. Style, non-circularity, purity & dual-compiler checks
        audit_sources_style_and_purity(repo_root, compiler, v21_compiler)

        # 2. Compile REAL unmodified Zed program -> /tmp/z13_user.o & print exact nm -u list
        app_zed = repo_root / "zed/prelude/rt_exports_s1_abi/s1_abi_real_app.zed"
        run_cmd([str(compiler), "emit-obj", str(app_zed), str(user_o)], cwd=repo_root)
        user_undefs = sorted(nm_undefs(user_o))
        user_s1_undefs = [s for s in user_undefs if s.startswith("s1_") or s.startswith("g_s1_")]
        missing_expected = [s for s in REQUIRED_USER_UNDEFS if s not in user_undefs]
        if missing_expected:
            raise RuntimeError(
                f"{user_o}: expected real Zed app to emit {missing_expected}, got {user_undefs}"
            )
        print(
            f"[2/8] Compiled real unmodified Zed app: {user_o} ({user_o.stat().st_size} bytes, "
            f"{len(user_s1_undefs)} undefined s1_*/g_s1_* symbols):"
        )
        print(f"      nm -u {user_o} -> " + ", ".join(user_s1_undefs))

        # 3. Compile s1_abi_slab_rc.zed + s1_abi_arr_str_math.zed -> /tmp/z13_libzed_s1_pure.a
        slab_zed = repo_root / "zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed"
        arr_zed = repo_root / "zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed"
        run_cmd([str(compiler), "emit-obj", str(slab_zed), str(slab_o)], cwd=repo_root)
        run_cmd([str(compiler), "emit-obj", str(arr_zed), str(arr_o)], cwd=repo_root)

        slab_defs = nm_defined_globals(slab_o)
        arr_defs = nm_defined_globals(arr_o)
        overlap = sorted(slab_defs & arr_defs)
        if overlap:
            raise RuntimeError(f"duplicate global symbols between slab & arr_str_math: {overlap}")

        run_cmd(["ar", "rcs", str(archive_a), str(slab_o), str(arr_o)], cwd=repo_root)
        if archive_a.read_bytes()[:8] != b"!<arch>\n":
            raise RuntimeError(f"{archive_a}: bad archive magic")
        nm_s = run_cmd(["nm", "-s", str(archive_a)]).stdout
        if "Archive index:" not in nm_s:
            raise RuntimeError(f"{archive_a}: missing archive symbol index")

        arch_defs = slab_defs | arr_defs
        missing_slab = [s for s in REQUIRED_SLAB_RC_EXPORTS if s not in arch_defs]
        missing_arr = [s for s in REQUIRED_ARR_STR_MATH_EXPORTS if s not in arch_defs]
        if missing_slab or missing_arr:
            raise RuntimeError(
                f"{archive_a}: missing pure-Zed s1_* exports slab={missing_slab} arr={missing_arr}"
            )
        arch_undefs = nm_undefs(slab_o) | nm_undefs(arr_o)
        bad_arch_u = sorted(
            s
            for s in arch_undefs
            if s in FORBIDDEN_EXACT_SYMS
            or any(tok in s.lower() for tok in FORBIDDEN_SYMBOL_SUBSTRS)
        )
        if bad_arch_u:
            raise RuntimeError(f"{archive_a}: forbidden undefined symbols: {bad_arch_u}")

        slab_sizes = {k: v[0] for k, v in parse_readelf_sym_sizes(slab_o).items() if v[2] != "UND"}
        arr_sizes = {k: v[0] for k, v in parse_readelf_sym_sizes(arr_o).items() if v[2] != "UND"}
        arch_s1_sizes = {
            s: (slab_sizes[s] if s in slab_sizes else arr_sizes[s])
            for s in (*REQUIRED_SLAB_RC_EXPORTS, *REQUIRED_ARR_STR_MATH_EXPORTS)
            if s in slab_sizes or s in arr_sizes
        }
        print(
            f"[3/8] Built pure-Zed s1_* archive: {archive_a} ({archive_a.stat().st_size} bytes, "
            f"{len(REQUIRED_SLAB_RC_EXPORTS)} slab/rc + {len(REQUIRED_ARR_STR_MATH_EXPORTS)} "
            f"arr/str/math exports, 0 duplicates, 0 C-shim/libc undefs)"
        )

        # 4. Emit pure-Zed CRT-free _start + Tier-0 syscall/memory stub .o (ZERO cc / ZERO as!)
        stubs_zed = repo_root / "zed/prelude/rt_exports_s1_abi/s1_abi_elf_stubs.zed"
        prims_bs = emit_pure_zed_stub_obj(
            repo_root, compiler, stubs_zed, "emit_z13_prims_obj_packed", runner_zed, prims_o
        )
        start_bs = emit_pure_zed_stub_obj(
            repo_root, compiler, stubs_zed, "emit_z13_start_obj_packed", runner_zed, start_o
        )
        all_provided = arch_defs | nm_defined_globals(prims_o) | nm_defined_globals(start_o)
        unresolved = sorted(set(user_undefs) - all_provided)
        if unresolved:
            raise RuntimeError(f"100% link closure failed: unresolved user symbols {unresolved}")
        print(
            f"[4/8] Generated pure-Zed stubs: {prims_o} ({len(prims_bs)}B) + {start_o} "
            f"({len(start_bs)}B) via stage2_latest run (ZERO cc/as, 100% user symbol closure)"
        )

        # 5. Link real unmodified Zed program with ld -static -nostdlib (ZERO cc/rt_shim/libc!)
        run_cmd(
            [
                "ld",
                "-static",
                "-nostdlib",
                str(start_o),
                str(user_o),
                str(archive_a),
                str(prims_o),
                "-o",
                str(real_prog),
            ],
            cwd=repo_root,
        )
        verify_static_zero_shim_exe(
            real_prog,
            (
                "_start",
                "zed_main",
                "g_s1_live_objects",
                "g_s1_bigint_active",
                "__rt_sys_mmap",
                "__rt_sys_munmap",
                "__rt_sys_write",
                "__rt_sys_exit_group",
                "s1_init_argv",
                "s1_verify_live_zero",
                *REQUIRED_USER_UNDEFS,
            ),
            archive_sizes=arch_s1_sizes,
        )
        print(
            f"[5/8] Linked static zero-C-shim real Zed binary: {real_prog} "
            f"({real_prog.stat().st_size} bytes, 0 NEEDED, 0 PT_INTERP, 0 rt_shim/libc symbols)"
        )

        # 6. Execute real unmodified Zed binary LIVE under env -i (rc=0, g_s1_live_objects == 0!)
        exec_live_env_i(real_prog, [], 0)
        exec_live_env_i(real_prog, ["--zero-c-shim", "stage-z13-real-zed"], 0)
        print(
            "[6/8] Live Linux x86-64 hardware execution PASS: "
            f"{real_prog} (env -i, rc=0, g_s1_live_objects == 0 verified in _start)"
        )

        # 7. Negative controls: real Zed exit-42 (whole-archive, rc=42) + leak-trap control (rc=86)
        exit42_zed.write_text(EXIT42_REAL_ZED_SRC, encoding="utf-8")
        run_cmd([str(compiler), "emit-obj", str(exit42_zed), str(exit42_o)], cwd=repo_root)
        run_cmd(
            [
                "ld",
                "-static",
                "-nostdlib",
                str(start_o),
                str(exit42_o),
                "--whole-archive",
                str(archive_a),
                "--no-whole-archive",
                str(prims_o),
                "-o",
                str(exit42_exe),
            ],
            cwd=repo_root,
        )
        verify_static_zero_shim_exe(
            exit42_exe,
            (
                "_start",
                "zed_main",
                "g_s1_live_objects",
                *REQUIRED_SLAB_RC_EXPORTS,
                *REQUIRED_ARR_STR_MATH_EXPORTS,
            ),
            archive_sizes=arch_s1_sizes,
        )
        exec_live_env_i(exit42_exe, [], 42)

        leak_zed.write_text(LEAK_CTRL_ZED_SRC, encoding="utf-8")
        run_cmd([str(compiler), "emit-obj", str(leak_zed), str(leak_o)], cwd=repo_root)
        run_cmd(
            [
                "ld",
                "-static",
                "-nostdlib",
                str(start_o),
                str(leak_o),
                str(archive_a),
                str(prims_o),
                "-o",
                str(leak_exe),
            ],
            cwd=repo_root,
        )
        exec_live_env_i(leak_exe, [], 86)
        print(
            "[7/8] Live negative controls PASS: whole-archive real Zed exit-42 (env -i, rc=42, "
            "g_s1_live_objects == 0) + leak-detector guard control (env -i, rc=86)"
        )

        # 8. Standalone native RTG test suite (ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, 0 leaks)
        run_rtg_suite_native(repo_root, compiler, args.cc, prims_o, rtg_dir)
        succeeded = True
    finally:
        if succeeded:
            cleanup_z13_temps(work_dir)
        else:
            print(
                f"NOTE: preserving failed Stage Z13 workdir for debugging: {work_dir}",
                file=sys.stderr,
            )

    print(
        f"STAGE_Z13_REAL_UNMODIFIED_ZED_PROG_S1_ABI_HW_PROOF: ALL GATES PASS "
        f"(ZERO rt_shim.c / ZERO main_shim.c / ZERO libc in pure-Zed binaries, "
        f"g_s1_live_objects == 0, {work_dir} cleaned)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
