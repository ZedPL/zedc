#!/usr/bin/env python3
"""Stage Z11 Unified Pure-Zed `libzed_rt_pure.a` Builder + Multi-Unit Live Hardware Execution Proof.

End-to-end Linux x86-64 hardware verification proving a real multi-module Zed program linked ONLY
against pure-Zed `libzed_rt_pure.a` + CRT-free `_start` (ZERO `cc`, ZERO `rt_shim.c`, ZERO
`main_shim.c`, ZERO `mcp_tty_bridge.c`, ZERO `libc` in the pure-Zed binary pipeline!):

1. Audits non-circularity of `rt_bridge_abi_shim.zed` and `rt_bridge_app_prog.zed` (ZERO `Map(`,
   `Set(`, `.push(`, `++`, or map literals).
2. Compiles `zed/prelude/rt_exports/rt_export_core_abi.zed` +
   `zed/prelude/rt_exports_bridge/rt_bridge_abi_shim.zed` via `/tmp/stage2_latest emit-obj` and
   archives them into `/tmp/z11_libzed_rt_pure.a` (`ar rcs`), verifying `!<arch>\n`, `ar t`,
   `nm -s` symbol-index exports (`s1_*` + `rt_br_*`), and ZERO forbidden/heap-struct undefs.
3. Compiles `zed/prelude/rt_exports_bridge/rt_bridge_app_prog.zed` via `/tmp/stage2_latest emit-obj`
   into `/tmp/z11_app.o`.
4. Generates CRT-free `_start` + Linux x86-64 syscall object `/tmp/z11_start.o` directly from
   pure-Zed `zed/prelude/rt_exports/rt_export_elf_glue.zed` via `/tmp/stage2_latest run`
   (ZERO `cc`, ZERO `as`, ZERO `rt_shim.c`, ZERO `main_shim.c`).
5. Links `/tmp/z11_start.o` + `/tmp/z11_app.o` + `/tmp/z11_libzed_rt_pure.a` with
   `ld -static -nostdlib` (NO `-lc`!) -> `/tmp/z11_pure_app` (plus plain & whole-archive exit-42
   negative control proofs), verifying `readelf -d` (`0` `NEEDED`), `readelf -l` (`0` `PT_INTERP`),
   `ldd` (static), `nm -u` (`0` undefs), `nm` (`0` `rt_shim`/`libc` symbols), and strong
   `libzed_rt_pure.a` symbol overrides.
6. EXECUTES `/tmp/z11_pure_app` live under `env -i` on Linux x86-64 hardware (`rc=0`), plus
   whole-archive exit-42 negative control (`rc=42`).
7. Compiles and runs `zed/prelude/rt_exports_bridge/rt_bridge_rtg_tests.zed` natively under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` leaks) and cleans all `/tmp/z11_*`
   temporaries unconditionally.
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

REQUIRED_BRIDGE_SYMS: tuple[str, ...] = (
    "rt_br_slab_init",
    "rt_br_rc_alloc",
    "rt_br_rc_dup",
    "rt_br_rc_drop",
    "rt_br_rc_live",
    "rt_br_vec_push",
    "rt_br_vec_get",
    "rt_br_vec_len",
    "rt_br_str_eq",
    "rt_br_str_len",
    "rt_br_str_concat",
    "rt_br_i64_divmod_pow",
    "rt_br_dense_rw",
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

FORBIDDEN_ARCHIVE_UNDEFS: frozenset[str] = frozenset(
    {
        "s1_box_alloc",
        "s1_box_set",
        "s1_box_take_field",
        "s1_heap_alloc",
        "s1_arr_from_words_rc",
        "s1_arr_get_checked",
        "s1_arr_set_checked_rc",
        "s1_rc_drop_tagged",
        "malloc",
        "free",
        "printf",
        "__libc_start_main",
    }
)

FORBIDDEN_CIRCULAR_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Map(", re.compile(r"\bMap\s*\(")),
    ("Set(", re.compile(r"\bSet\s*\(")),
    (".push(", re.compile(r"\.push\s*\(")),
    ("++", re.compile(r"\+\+")),
    ("map_literal", re.compile(r"\{[^{}]*->")),
)

EXIT42_ZED_SRC = """PortCaps = [];

z11_compute_term(x: int) -> int = x ^ 5 + 10;

main() -> int {
    total = loop i {
        initial .acc = 0;
        while i < 3;
        acc' = acc + z11_compute_term(i);
    }.acc;
    if total == 63 { 42 } else { 1 }
}
"""

POW_OVERFLOW_ZED_SRC = """PortCaps = [];

p(b: int, e: int[0..]) -> int = b ^ e;

main() -> int = p(3, 50) mod 1000;
"""

RTG_LEAK_CHECK_MAIN_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    int64_t live = s1_rc_live_objects();
    printf("Z11_RTG_RESULT rc=%lld live=%lld\n", (long long)rc, (long long)live);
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
    for tool in ("ar", "ld", "readelf", "nm", "ldd", "objdump", cc_bin):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def strip_zed_comments_and_strings(src: str) -> str:
    """Replaces comments and string literal bodies with spaces while preserving line numbers."""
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


def audit_non_circular_bridge(repo_root: Path) -> None:
    targets = (
        repo_root / "zed/prelude/rt_exports_bridge/rt_bridge_abi_shim.zed",
        repo_root / "zed/prelude/rt_exports_bridge/rt_bridge_app_prog.zed",
    )
    violations: list[str] = []
    for path in targets:
        cleaned = strip_zed_comments_and_strings(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
                if pat.search(line):
                    violations.append(f"{path.name}:{lineno}:{label}")
    if violations:
        raise RuntimeError(f"circular allocation patterns found in bridge modules: {violations}")
    print(
        "[1/7] Non-circularity audit PASS: 0 Map/Set/.push/++ allocations in "
        "rt_bridge_abi_shim.zed & rt_bridge_app_prog.zed"
    )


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


def generate_pow_trap_obj_pure_zed(
    repo_root: Path, compiler: Path, runner_zed: Path, out_obj: Path
) -> bytes:
    """Runs pure-Zed `rt_bridge_pow_trap.zed` via `stage2_latest run` (ZERO cc/as/rt_shim)."""
    trap_zed = repo_root / "zed/prelude/rt_exports_bridge/rt_bridge_pow_trap.zed"
    src = trap_zed.read_text(encoding="utf-8")
    runner_zed.write_text(
        src + "\nmain() -> int = emit_z11_pow_trap_obj_packed();\n",
        encoding="utf-8",
    )
    proc = run_cmd([str(compiler), "run", str(runner_zed)], cwd=repo_root)
    line = proc.stdout.strip()
    if not line.startswith("ok: main() => "):
        raise RuntimeError(f"unexpected pure-Zed pow trap runner output: {line!r}")

    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(65536)
    packed_val = int(line.split("=>", 1)[1].strip())
    raw = packed_val.to_bytes((packed_val.bit_length() + 7) // 8, "little")
    if len(raw) < 65 or raw[-1] != 1:
        raise RuntimeError(f"invalid MSB sentinel in pure-Zed pow trap ELF64 .o (len={len(raw)})")
    obj_bytes = raw[:-1]
    out_obj.write_bytes(obj_bytes)
    syms = parse_readelf_sym_sizes(out_obj)
    if "s1_int_pow" not in syms or syms["s1_int_pow"][2] == "UND":
        raise RuntimeError(f"{out_obj}: missing strong s1_int_pow symbol")
    return obj_bytes


def build_and_verify_pure_archive(
    repo_root: Path,
    compiler: Path,
    pow_trap_o: Path,
    core_o: Path,
    shim_o: Path,
    archive_a: Path,
) -> dict[str, tuple[int, str, str]]:
    core_zed = repo_root / "zed/prelude/rt_exports/rt_export_core_abi.zed"
    shim_zed = repo_root / "zed/prelude/rt_exports_bridge/rt_bridge_abi_shim.zed"

    run_cmd([str(compiler), "emit-obj", str(core_zed), str(core_o)], cwd=repo_root)
    run_cmd([str(compiler), "emit-obj", str(shim_zed), str(shim_o)], cwd=repo_root)

    if archive_a.exists():
        archive_a.unlink()
    run_cmd(["ar", "rcs", str(archive_a), str(pow_trap_o), str(core_o), str(shim_o)], cwd=repo_root)

    magic = archive_a.read_bytes()[:8]
    if magic != b"!<arch>\n":
        raise RuntimeError(f"{archive_a}: bad archive magic {magic!r}")

    members = [
        line.strip()
        for line in run_cmd(["ar", "t", str(archive_a)]).stdout.splitlines()
        if line.strip()
    ]
    expected_members = [pow_trap_o.name, core_o.name, shim_o.name]
    if members != expected_members:
        raise RuntimeError(f"{archive_a}: ar t mismatch expected={expected_members} actual={members}")

    nm_s = run_cmd(["nm", "-s", str(archive_a)]).stdout
    if "Archive index:" not in nm_s:
        raise RuntimeError(f"{archive_a}: nm -s missing archive symbol index")

    defined_syms: set[str] = set()
    for line in run_cmd(["nm", "-g", "--defined-only", str(archive_a)]).stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            defined_syms.add(parts[2])

    missing_core = [s for s in REQUIRED_CORE_ABI_SYMS if s not in defined_syms]
    missing_br = [s for s in REQUIRED_BRIDGE_SYMS if s not in defined_syms]
    if missing_core or missing_br:
        raise RuntimeError(
            f"{archive_a}: missing exports core={missing_core} bridge={missing_br}"
        )

    undef_syms: set[str] = set()
    for line in run_cmd(["nm", "-u", str(archive_a)]).stdout.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] == "U":
            undef_syms.add(parts[1])
    bad_undef = sorted(
        s
        for s in undef_syms
        if s in FORBIDDEN_ARCHIVE_UNDEFS
        or any(tok in s.lower() for tok in FORBIDDEN_SYMBOL_SUBSTRS)
    )
    if bad_undef:
        raise RuntimeError(f"{archive_a}: forbidden undefined symbols: {bad_undef}")

    core_syms = parse_readelf_sym_sizes(core_o)
    trap_syms = parse_readelf_sym_sizes(pow_trap_o)
    core_syms["s1_int_pow"] = trap_syms["s1_int_pow"]
    print(
        f"[2/7] Built pure-Zed archive: {archive_a} ({archive_a.stat().st_size} bytes, "
        f"3 members incl. overflow-trapping s1_int_pow, {len(REQUIRED_CORE_ABI_SYMS)}/10 s1_* + "
        f"{len(REQUIRED_BRIDGE_SYMS)}/{len(REQUIRED_BRIDGE_SYMS)} rt_br_* exports, 0 C-shim/heap undefs)"
    )
    return core_syms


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
        raise RuntimeError(f"{exe_path}: unexpected PT_INTERP/PT_DYNAMIC header:\n{phdrs}")

    ldd_proc = run_cmd(["ldd", str(exe_path)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"{exe_path}: ldd did not confirm static binary:\n{ldd_out}")

    nm_undef = run_cmd(["nm", "-u", str(exe_path)]).stdout.strip()
    if nm_undef:
        raise RuntimeError(f"{exe_path}: nm -u reported undefined symbols:\n{nm_undef}")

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


def run_bridge_rtg_suite_native(
    repo_root: Path, compiler: Path, cc_bin: str, rtg_dir: Path
) -> None:
    rtg_dir.mkdir(parents=True, exist_ok=True)
    rtg_zed = repo_root / "zed/prelude/rt_exports_bridge/rt_bridge_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"

    rtg_o = rtg_dir / "rt_bridge_rtg_tests.o"
    rt_shim_o = rtg_dir / "rt_shim.o"
    main_c = rtg_dir / "z11_rtg_main.c"
    rtg_bin = rtg_dir / "z11_rtg_bin"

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
    m = re.search(r"Z11_RTG_RESULT rc=(-?\d+) live=(-?\d+)", proc.stdout)
    if not m:
        raise RuntimeError(f"unexpected RTG output: {proc.stdout!r}")
    rc_val, live_val = int(m.group(1)), int(m.group(2))
    if rc_val != 0 or live_val != 0:
        raise RuntimeError(f"rt_bridge_rtg_tests failed: rc={rc_val} live={live_val}")
    if "leak" in (proc.stdout + proc.stderr).lower():
        raise RuntimeError(f"leak diagnostic reported:\n{proc.stdout}\n{proc.stderr}")
    print(
        "[7/7] Native RTG suite rt_bridge_rtg_tests.zed PASS "
        "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, rc=0, live=0, 0 leaks)"
    )


def cleanup_z11_temps() -> None:
    for p in Path("/tmp").glob("z11_*"):
        try:
            if p.is_dir() and not p.is_symlink():
                shutil.rmtree(p, ignore_errors=True)
            else:
                p.unlink(missing_ok=True)
        except OSError:
            pass


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z11 unified pure-Zed libzed_rt_pure.a + multi-unit live HW proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C99 compiler used ONLY for the native RTG test runner (default: cc)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    check_prerequisites(compiler, args.cc)

    pow_trap_runner_zed = Path("/tmp/z11_pow_trap_runner.zed")
    pow_trap_o = Path("/tmp/z11_pow_trap.o")
    core_o = Path("/tmp/z11_rt_export_core_abi.o")
    shim_o = Path("/tmp/z11_rt_bridge_abi_shim.o")
    archive_a = Path("/tmp/z11_libzed_rt_pure.a")
    app_o = Path("/tmp/z11_app.o")
    glue_runner_zed = Path("/tmp/z11_glue_runner.zed")
    start_o = Path("/tmp/z11_start.o")
    pure_app = Path("/tmp/z11_pure_app")
    pure_app_plain = Path("/tmp/z11_pure_app_plain")
    exit42_zed = Path("/tmp/z11_exit42.zed")
    exit42_o = Path("/tmp/z11_exit42.o")
    pure_exit42 = Path("/tmp/z11_pure_exit42")
    ovf_zed = Path("/tmp/z11_pow_ovf.zed")
    ovf_o = Path("/tmp/z11_pow_ovf.o")
    pure_ovf = Path("/tmp/z11_pure_pow_ovf")
    rtg_dir = Path("/tmp/z11_rtg_work")

    cleanup_z11_temps()
    try:
        # 1. Audit non-circularity of Stage Z11 bridge & app modules
        audit_non_circular_bridge(repo_root)

        # 2. Generate pure-Zed overflow-trapping s1_int_pow .o + build /tmp/z11_libzed_rt_pure.a
        generate_pow_trap_obj_pure_zed(repo_root, compiler, pow_trap_runner_zed, pow_trap_o)
        core_syms = build_and_verify_pure_archive(
            repo_root, compiler, pow_trap_o, core_o, shim_o, archive_a
        )

        # 3. Compile multi-function Zed application module -> /tmp/z11_app.o
        app_zed = repo_root / "zed/prelude/rt_exports_bridge/rt_bridge_app_prog.zed"
        run_cmd([str(compiler), "emit-obj", str(app_zed), str(app_o)], cwd=repo_root)
        app_undefs = {
            line.split()[1]
            for line in run_cmd(["nm", "-u", str(app_o)]).stdout.splitlines()
            if len(line.split()) == 2 and line.split()[0] == "U"
        }
        bad_app_u = sorted(s for s in app_undefs if s in FORBIDDEN_ARCHIVE_UNDEFS)
        if bad_app_u or "s1_int_pow" not in app_undefs:
            raise RuntimeError(
                f"{app_o}: invalid undef set bad={bad_app_u}, has_s1_int_pow={'s1_int_pow' in app_undefs}"
            )
        print(f"[3/7] Compiled multi-function Zed app: {app_o} ({app_o.stat().st_size} bytes)")

        # 4. Generate CRT-free _start + Linux x86-64 syscall .o directly from pure Zed (ZERO cc!)
        obj_bytes = generate_start_rt_obj_pure_zed(repo_root, compiler, glue_runner_zed, start_o)
        print(
            f"[4/7] Generated pure-Zed CRT-free _start + syscall .o: {start_o} "
            f"({len(obj_bytes)} bytes, ZERO cc / ZERO rt_shim.c / ZERO main_shim.c)"
        )

        # 5. Link /tmp/z11_app.o + /tmp/z11_libzed_rt_pure.a + /tmp/z11_start.o (NO -lc!)
        # Placing libzed_rt_pure.a before start.o lets strong archive members (incl. overflow-trapping
        # s1_int_pow) satisfy app undefs before start.o weak fallbacks are consulted.
        run_cmd(
            [
                "ld",
                "-static",
                "-nostdlib",
                "-z",
                "muldefs",
                "-e",
                "_start",
                str(app_o),
                str(archive_a),
                str(start_o),
                "-o",
                str(pure_app_plain),
            ],
            cwd=repo_root,
        )
        run_cmd(
            [
                "ld",
                "-static",
                "-nostdlib",
                "-z",
                "muldefs",
                "-e",
                "_start",
                str(app_o),
                "-u",
                "s1_int_div",
                str(archive_a),
                str(start_o),
                "-o",
                str(pure_app),
            ],
            cwd=repo_root,
        )
        app_req_syms = (
            "_start",
            "zed_main",
            "__rt_syscall6",
            "__rt_sys_write",
            "__rt_sys_mmap",
            "__rt_sys_munmap",
            "__rt_sys_exit_group",
            "s1_init_argv",
            "s1_int_pow",
            "rt_bridge_abi_shim__rt_br_slab_init",
            "rt_bridge_abi_shim__rt_br_rc_alloc",
            "rt_bridge_abi_shim__rt_br_vec_push",
            "rt_bridge_abi_shim__rt_br_str_concat",
            "rt_bridge_abi_shim__rt_br_i64_divmod_pow",
            "rt_bridge_abi_shim__rt_br_dense_rw",
        )
        verify_static_zero_shim_exe(pure_app_plain, app_req_syms)
        verify_static_zero_shim_exe(pure_app, app_req_syms)

        pure_syms = parse_readelf_sym_sizes(pure_app)
        for sym in ("s1_init_argv", "s1_int_pow"):
            if pure_syms[sym][0] != core_syms[sym][0]:
                raise RuntimeError(
                    f"{pure_app}: expected strong {sym} size {core_syms[sym][0]} from "
                    f"{archive_a}, got {pure_syms[sym][0]}"
                )
        print(
            f"[5/7] Linked static zero-C-shim app: {pure_app} ({pure_app.stat().st_size} bytes, "
            "0 NEEDED, 0 PT_INTERP, 0 rt_shim/libc symbols, strong archive s1_init_argv & s1_int_pow verified)"
        )

        # 6. Execute /tmp/z11_pure_app live under env -i (rc=0) + whole-archive exit-42 control (rc=42)
        exec_live_env_i(pure_app, [], 0)
        exec_live_env_i(pure_app, ["--zero-c-shim", "stage-z11-unified"], 0)
        exec_live_env_i(pure_app_plain, [], 0)

        exit42_zed.write_text(EXIT42_ZED_SRC, encoding="utf-8")
        run_cmd([str(compiler), "emit-obj", str(exit42_zed), str(exit42_o)], cwd=repo_root)
        run_cmd(
            [
                "ld",
                "-static",
                "-nostdlib",
                "-z",
                "muldefs",
                "-e",
                "_start",
                str(exit42_o),
                "--whole-archive",
                str(archive_a),
                "--no-whole-archive",
                str(start_o),
                "-o",
                str(pure_exit42),
            ],
            cwd=repo_root,
        )
        verify_static_zero_shim_exe(
            pure_exit42,
            ("_start", "zed_main", *REQUIRED_CORE_ABI_SYMS, *REQUIRED_BRIDGE_SYMS),
        )
        exec_live_env_i(pure_exit42, [], 42)
        ovf_zed.write_text(POW_OVERFLOW_ZED_SRC, encoding="utf-8")
        run_cmd([str(compiler), "emit-obj", str(ovf_zed), str(ovf_o)], cwd=repo_root)
        run_cmd(
            [
                "ld",
                "-static",
                "-nostdlib",
                "-e",
                "_start",
                str(ovf_o),
                str(archive_a),
                str(start_o),
                "-o",
                str(pure_ovf),
            ],
            cwd=repo_root,
        )
        pure_ovf.chmod(pure_ovf.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        ovf_proc = run_cmd([str(pure_ovf)], env={}, check=False)
        if ovf_proc.returncode != 125 or "s1_int_pow: 64-bit integer overflow" not in ovf_proc.stderr:
            raise RuntimeError(
                f"Q357 pow overflow trap failed: rc={ovf_proc.returncode} stderr={ovf_proc.stderr!r}"
            )
        print(
            "[6/7] Live Linux x86-64 hardware execution PASS: "
            "/tmp/z11_pure_app (env -i, rc=0) + exit-42 (rc=42) + 3^50 overflow trap (rc=125 + stderr msg)"
        )

        # 7. Run rt_bridge_rtg_tests.zed natively under strict 0-leak verification
        run_bridge_rtg_suite_native(repo_root, compiler, args.cc, rtg_dir)
    finally:
        cleanup_z11_temps()

    print(
        "STAGE_Z11_UNIFIED_PURE_ZED_ARCHIVE_HW_PROOF: ALL GATES PASS "
        "(ZERO rt_shim.c / ZERO main_shim.c / ZERO libc in pure-Zed binaries, 0 leaks, /tmp/z11_* cleaned)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
