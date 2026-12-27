#!/usr/bin/env python3
"""Stage Z3 End-to-End Zero-C-Shim Cutover & Live Linux x86-64 Hardware Proof Harness.

Verifies:
1. Compiles `zed/selfhost/codegen/rt_cutover/cutover_e2e_rtg_tests.zed` with the stage2 Zed compiler,
   executes the full native RTG suite (`zed_main`) under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`
   asserting `rc=0` and `0` leaks, and extracts the linked multi-unit static ELF64 binary to
   `/tmp/zed_cutover_hw_proof` (`0` leaks).
2. Audits `/tmp/zed_cutover_hw_proof` via `readelf -h/-l/-d/-sW`, `ldd`, `nm`, and `objdump -d`:
   - ZERO dynamic section (`0` `NEEDED` entries), ZERO `PT_INTERP`, `ldd: not a dynamic executable`,
   - ZERO undefined symbols (`nm -u` empty),
   - ZERO `rt_shim`, `main_shim`, `mcp_tty_bridge`, `libc`, `crt1`, or C-shim `s1_*` references,
   - ALL 16 pure-Zed symbols and real x86-64 opcodes (`syscall`, `lock xadd`, `SYS_mmap`, `SYS_munmap`,
     `SYS_write`, `SYS_exit_group`) resolved across all 5 linked units.
3. EXECUTES `/tmp/zed_cutover_hw_proof` LIVE on Linux x86-64 hardware under `env -i`, asserting `rc=0`,
   exact stdout banner, and empty stderr.
4. Cleans up `/tmp/zed_cutover_hw_proof` and all temporary build artifacts.
"""

from __future__ import annotations

import argparse
import os
import platform
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

EXPECTED_STDOUT = (
    "ZED_STAGE_Z3_CUTOVER_HW_PROOF_OK: "
    "multi_unit_elf64+slab_mmap+rc_live_zero+dense_w5+write+exit0\n"
)

REQUIRED_ELF_SYMBOLS = (
    "_start",
    "__rt_syscall6",
    "__rt_slab_mmap",
    "__rt_slab_munmap",
    "__rt_slab_alloc_obj",
    "__rt_rc_dup",
    "__rt_rc_drop",
    "__rt_rc_live_objects",
    "__rt_dense_get_w",
    "__rt_dense_set_w",
    "__rt_write_stdout",
    "zed_user_compute",
    "zed_user_main",
    "zed_cutover_banner",
    "rtk_live_objects",
    "rtk_total_allocs",
)

FORBIDDEN_ELF_TOKENS = (
    "rt_shim",
    "main_shim",
    "mcp_tty_bridge",
    "libc",
    "crt1",
    "__libc_start_main",
    "malloc",
    "free",
    "printf",
    "s1_",
)

HOST_HARNESS_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t cutover_hw_proof_elf_bytes(void);
extern int64_t s1_arr_get_unchecked(int64_t a_ptr, int64_t idx);
extern void s1_rc_drop(int64_t p);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    if (argc < 2) {
        fprintf(stderr, "usage: cutover_host_harness <out_elf_path>\n");
        return 2;
    }
    int64_t rtg_rc = zed_main(0);
    if (rtg_rc != 0) {
        fprintf(stderr, "error: cutover_e2e_rtg_tests zed_main failed with rc=%lld\n", (long long)rtg_rc);
        return (int)(rtg_rc > 0 && rtg_rc < 120 ? rtg_rc : 3);
    }
    int64_t live_before_extract = s1_rc_live_objects();
    int64_t arr = cutover_hw_proof_elf_bytes();
    if (arr == 0) {
        fprintf(stderr, "error: cutover_hw_proof_elf_bytes returned null\n");
        return 5;
    }
    int64_t len = *(const int64_t *)(uintptr_t)arr;
    if (len <= 0) {
        s1_rc_drop(arr);
        fprintf(stderr, "error: emitted static ELF length <= 0 (%lld)\n", (long long)len);
        return 6;
    }
    FILE *fp = fopen(argv[1], "wb");
    if (!fp) {
        s1_rc_drop(arr);
        perror("fopen");
        return 7;
    }
    for (int64_t i = 0; i < len; ++i) {
        int64_t v = s1_arr_get_unchecked(arr, i);
        if (v < 0 || v > 255) {
            fclose(fp);
            s1_rc_drop(arr);
            fprintf(stderr, "error: byte[%lld]=%lld out of 0..255\n", (long long)i, (long long)v);
            return 8;
        }
        if (fputc((unsigned char)v, fp) == EOF) {
            fclose(fp);
            s1_rc_drop(arr);
            fprintf(stderr, "error: fputc failed at %lld\n", (long long)i);
            return 9;
        }
    }
    if (fclose(fp) != 0) {
        s1_rc_drop(arr);
        perror("fclose");
        return 10;
    }
    s1_rc_drop(arr);
    int64_t live_after_extract = s1_rc_live_objects();
    if (live_after_extract != live_before_extract) {
        fprintf(stderr, "error: ELF extractor leaked %lld live objects\n",
                (long long)(live_after_extract - live_before_extract));
        return 11;
    }
    /* Return 0 so s1_rc_atexit drains g_const_cache/slabs and enforces ZED_S1_VERIFY_LIVE_ZERO=1 (exit 86 on leak). */
    printf("RTG_AND_ELF_EXTRACT_OK rtg_rc=0 elf_bytes=%lld live=0\n", (long long)len);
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


def check_host_tools(compiler: Path, cc_bin: str) -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    for tool in (cc_bin, "readelf", "nm", "ldd", "objdump", "env"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def compile_run_rtg_and_extract_elf(
    repo_root: Path,
    compiler: Path,
    cc_bin: str,
    tmp_dir: Path,
    proof_elf: Path,
) -> None:
    rtg_zed = repo_root / "zed/selfhost/codegen/rt_cutover/cutover_e2e_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"

    rtg_o = tmp_dir / "cutover_e2e_rtg_tests.o"
    rt_shim_o = tmp_dir / "rt_shim.o"
    harness_c = tmp_dir / "cutover_host_harness.c"
    harness_bin = tmp_dir / "cutover_host_harness"

    run_cmd([str(compiler), "emit-obj", str(rtg_zed), str(rtg_o)], cwd=repo_root)
    run_cmd(
        [
            cc_bin,
            "-O2",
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
    harness_c.write_text(HOST_HARNESS_C, encoding="utf-8")
    run_cmd(
        [
            cc_bin,
            "-O2",
            "-no-pie",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(harness_c),
            str(rtg_o),
            str(rt_shim_o),
            "-lpthread",
            "-ldl",
            "-lm",
            "-o",
            str(harness_bin),
        ],
        cwd=repo_root,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    res = run_cmd([str(harness_bin), str(proof_elf)], cwd=repo_root, env=strict_env)
    if "RTG_AND_ELF_EXTRACT_OK" not in res.stdout or "live=0" not in res.stdout:
        raise RuntimeError(f"unexpected host harness output: {res.stdout!r}")
    print(
        f"[1/4] Native RTG PASS (rc=0, live=0) & emitted static ELF64: "
        f"{proof_elf} ({proof_elf.stat().st_size} bytes)"
    )


def verify_static_elf_zero_deps_and_symbols(proof_elf: Path) -> None:
    hdr = run_cmd(["readelf", "-h", str(proof_elf)]).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64", "0x400100"):
        if tok not in hdr:
            raise RuntimeError(f"readelf -h missing {tok!r}:\n{hdr}")

    phdrs = run_cmd(["readelf", "-l", str(proof_elf)]).stdout
    for req in ("LOAD", "R E", "RW ", "GNU_STACK"):
        if req not in phdrs:
            raise RuntimeError(f"readelf -l missing {req!r}:\n{phdrs}")
    for forbid in ("INTERP", "DYNAMIC"):
        if forbid in phdrs:
            raise RuntimeError(f"readelf -l unexpectedly contains {forbid!r}:\n{phdrs}")

    dyn = run_cmd(["readelf", "-d", str(proof_elf)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"readelf -d reported dynamic dependencies:\n{dyn}")

    ldd_proc = run_cmd(["ldd", str(proof_elf)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"ldd did not confirm static executable:\n{ldd_out}")

    nm_undef = run_cmd(["nm", "-u", str(proof_elf)]).stdout.strip()
    if nm_undef:
        raise RuntimeError(f"nm -u found undefined symbols in static ELF:\n{nm_undef}")

    nm_all = run_cmd(["nm", str(proof_elf)]).stdout
    nm_syms: set[str] = set()
    for line in nm_all.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            nm_syms.add(parts[2])

    readelf_syms: set[str] = set()
    for line in run_cmd(["readelf", "-sW", str(proof_elf)]).stdout.splitlines():
        parts = line.split()
        if len(parts) >= 8 and parts[0].endswith(":"):
            readelf_syms.add(parts[-1])

    all_syms = nm_syms | readelf_syms
    missing = [s for s in REQUIRED_ELF_SYMBOLS if s not in nm_syms or s not in readelf_syms]
    if missing:
        raise RuntimeError(f"static ELF missing required pure-Zed symbols: {missing}")

    forbidden_hits = [
        sym
        for sym in sorted(all_syms)
        if any(tok in sym.lower() for tok in FORBIDDEN_ELF_TOKENS)
    ]
    if forbidden_hits:
        raise RuntimeError(f"static ELF contains forbidden C-shim/libc symbols: {forbidden_hits}")

    disasm = run_cmd(["objdump", "-d", str(proof_elf)]).stdout
    for tok in (
        "syscall",
        "lock xadd",
        "$0xe7",
        "$0x9",
        "$0xb",
        "$0x1",
        "<_start>",
        "<__rt_syscall6>",
        "<__rt_slab_mmap>",
        "<__rt_slab_munmap>",
        "<__rt_slab_alloc_obj>",
        "<__rt_rc_dup>",
        "<__rt_rc_drop>",
        "<__rt_rc_live_objects>",
        "<__rt_dense_get_w>",
        "<__rt_dense_set_w>",
        "<__rt_write_stdout>",
        "<zed_user_compute>",
        "<zed_user_main>",
    ):
        if tok not in disasm:
            raise RuntimeError(f"objdump -d missing expected disassembly token {tok!r}")

    print(
        f"[2/4] ELF64 static/symbol audit PASS: 0 NEEDED, 0 PT_INTERP, 0 undefined, "
        f"{len(REQUIRED_ELF_SYMBOLS)}/{len(REQUIRED_ELF_SYMBOLS)} pure-Zed symbols, 0 C-shim/libc refs"
    )


def execute_hw_proof_live(proof_elf: Path) -> None:
    proof_elf.chmod(proof_elf.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    env_bin = shutil.which("env") or "/usr/bin/env"
    for argv in (
        [env_bin, "-i", str(proof_elf)],
        [env_bin, "-i", str(proof_elf), "--zero-c-shim", "stage-z3-cutover"],
    ):
        proc = run_cmd(argv, env={}, check=False)
        if proc.returncode != 0:
            raise RuntimeError(
                f"live hardware execution failed for {argv} (rc={proc.returncode})\n"
                f"stdout={proc.stdout!r}\nstderr={proc.stderr!r}"
            )
        if proc.stdout != EXPECTED_STDOUT:
            raise RuntimeError(
                f"live hardware stdout mismatch for {argv}:\n"
                f"expected={EXPECTED_STDOUT!r}\nactual={proc.stdout!r}"
            )
        if proc.stderr != "":
            raise RuntimeError(f"live hardware unexpected stderr for {argv}: {proc.stderr!r}")

    print(f"[3/4] Live Linux x86-64 hardware execution PASS (env -i, rc=0): {EXPECTED_STDOUT.strip()}")


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z3 Zero-C-Shim E2E cutover & live Linux x86-64 hardware proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C99 compiler used only to host-run the Zed RTG test suite (default: cc)",
    )
    parser.add_argument(
        "--proof-elf",
        default=None,
        help="Optional output path for emitted standalone static ELF64 binary (default: inside script temp dir)",
    )
    parser.add_argument(
        "--keep-proof",
        action="store_true",
        help="Keep the default temp-dir proof ELF binary on disk after verification finishes (user-supplied --proof-elf is never deleted)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    user_supplied_proof = args.proof_elf is not None
    if user_supplied_proof and Path(args.proof_elf).is_symlink():
        raise RuntimeError(f"refusing to follow symlink for --proof-elf: {args.proof_elf}")
    check_host_tools(compiler, args.cc)

    tmp_dir = Path(tempfile.mkdtemp(prefix="54g_cutover_e2e_"))
    proof_elf = Path(args.proof_elf) if user_supplied_proof else (tmp_dir / "zed_cutover_hw_proof")
    try:
        compile_run_rtg_and_extract_elf(repo_root, compiler, args.cc, tmp_dir, proof_elf)
        verify_static_elf_zero_deps_and_symbols(proof_elf)
        execute_hw_proof_live(proof_elf)
    finally:
        if user_supplied_proof:
            shutil.rmtree(tmp_dir, ignore_errors=True)
            print(f"[4/4] Cleaned up temp dir (preserved user-supplied {proof_elf})")
        elif args.keep_proof:
            print(f"[4/4] Kept default proof ELF at {proof_elf}")
        else:
            shutil.rmtree(tmp_dir, ignore_errors=True)
            print("[4/4] Cleaned up temp dir and default proof ELF")

    print("STAGE_Z3_ZERO_C_SHIM_CUTOVER_E2E_VERIFIED: ALL GATES PASS")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
