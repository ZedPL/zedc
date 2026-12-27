#!/usr/bin/env python3
"""Stage Z8 Live Linux x86-64 Hardware Proof for `stage1_driver` Zero-C-Shim Driver (`agy54p`).

Verifies end-to-end on real Linux x86-64 hardware:
1. Compiles `zed/selfhost/stage1_driver/zero_shim_driver/s1_zero_shim_driver_rtg_tests.zed` with the
   stage2 Zed compiler, executes the full native RTG suite (`zed_main`) under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` leaks), and emits two real multi-unit
   static ELF64 executables via `s1_zero_shim_link_driver.zed`:
   - positive proof binary (`exit_code = 0`)
   - negative-control proof binary (`exit_code = 73`)
2. Audits both emitted static ELF64 binaries via `readelf -h/-l/-d/-sW`, `ldd`, `nm`, and `objdump -d`:
   - `0` `NEEDED` dynamic dependencies (`readelf -d`), `0` `PT_INTERP` (`readelf -l`), static `ldd`,
   - `0` undefined symbols (`nm -u`), `0` legacy C-shim (`rt_shim`, `main_shim`, `mcp_tty_bridge`,
     `crt1`) or `libc` (`malloc`, `free`, `printf`, `__libc_start_main`) symbols,
   - selective archive dead-stripping (`s1_unused_archive_probe` absent),
   - all expected pure-Zed symbols and real x86-64 instructions (`syscall`, `lock xadd`, `SYS_mmap`,
     `SYS_munmap`, `SYS_write`, `SYS_exit_group`) resolved across all 5 linked units.
3. Executes BOTH emitted static ELF64 binaries LIVE under `env -i` on Linux x86-64 hardware:
   - positive proof binary exits `rc=0` with exact stdout banner and empty stderr,
   - negative-control binary exits `rc=73` with exact stdout banner and empty stderr.
4. Cleans up all `/tmp/z8_*` temporary files and build directories.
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
    "ZED_STAGE_Z8_ZERO_SHIM_DRIVER_HW_OK: irfunc+x64_rt+archive+elf64_exec\n"
)

REQUIRED_ELF_SYMBOLS = (
    "_start",
    "zed_main",
    "z8_user_compute",
    "z8_hw_banner",
    "s1_heap_alloc",
    "s1_rc_dup",
    "s1_rc_drop",
    "s1_rc_live_objects",
    "rtk_live_objects",
    "s1_stdout_write",
    "s1_int_return_main",
    "s1_int_add_slow",
)

FORBIDDEN_DEAD_SYMBOLS = (
    "s1_unused_archive_probe",
    "s1_arr_empty",
    "s1_const_cache_get",
    "s1_const_cache_put",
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
)

HOST_HARNESS_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t z8_hw_ok_elf_bytes(void);
extern int64_t z8_hw_neg73_elf_bytes(void);
extern int64_t z8_link_ext_obj_bytes(int64_t obj_arr);
extern int64_t s1_arr_empty(void);
extern int64_t s1_arr_push_rc(int64_t arr, int64_t v, int64_t elem_rc);
extern int64_t s1_arr_get_unchecked(int64_t a_ptr, int64_t idx);
extern void s1_rc_drop(int64_t p);
extern int64_t s1_rc_live_objects(void);

static int write_zed_byte_array(const char *path, int64_t arr, int64_t *out_len) {
    if (arr == 0) {
        fprintf(stderr, "error: ELF byte array is null for %s\n", path);
        return 5;
    }
    int64_t len = *(const int64_t *)(uintptr_t)arr;
    if (len <= 0) {
        s1_rc_drop(arr);
        fprintf(stderr, "error: emitted static ELF length <= 0 (%lld) for %s\n",
                (long long)len, path);
        return 6;
    }
    FILE *fp = fopen(path, "wb");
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
            fprintf(stderr, "error: byte[%lld]=%lld out of 0..255 for %s\n",
                    (long long)i, (long long)v, path);
            return 8;
        }
        if (fputc((unsigned char)v, fp) == EOF) {
            fclose(fp);
            s1_rc_drop(arr);
            fprintf(stderr, "error: fputc failed at %lld for %s\n", (long long)i, path);
            return 9;
        }
    }
    if (fclose(fp) != 0) {
        s1_rc_drop(arr);
        perror("fclose");
        return 10;
    }
    s1_rc_drop(arr);
    *out_len = len;
    return 0;
}

static int link_ext_obj_file(const char *in_obj, const char *out_elf) {
    FILE *fp = fopen(in_obj, "rb");
    if (!fp) {
        perror("fopen in_obj");
        return 20;
    }
    int64_t arr = s1_arr_empty();
    int ch;
    while ((ch = fgetc(fp)) != EOF) {
        arr = s1_arr_push_rc(arr, (int64_t)(unsigned char)ch, 0);
    }
    fclose(fp);
    int64_t elf = z8_link_ext_obj_bytes(arr);
    int64_t len = (elf != 0) ? *(const int64_t *)(uintptr_t)elf : 0;
    if (len <= 0) {
        s1_rc_drop(elf);
        return 42;
    }
    int64_t out_len = 0;
    int rc = write_zed_byte_array(out_elf, elf, &out_len);
    return rc;
}

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    if (argc == 4 && strcmp(argv[1], "--link-ext") == 0) {
        return link_ext_obj_file(argv[2], argv[3]);
    }
    if (argc < 3) {
        fprintf(stderr, "usage: z8_host_harness <out_ok_elf> <out_neg73_elf>\n");
        return 2;
    }
    int64_t rtg_rc = zed_main(0);
    if (rtg_rc != 0) {
        fprintf(stderr, "error: s1_zero_shim_driver_rtg_tests zed_main failed with rc=%lld\n",
                (long long)rtg_rc);
        return (int)(rtg_rc > 0 && rtg_rc < 120 ? rtg_rc : 3);
    }

    int64_t live_before = s1_rc_live_objects();
    int64_t ok_len = 0;
    int w0 = write_zed_byte_array(argv[1], z8_hw_ok_elf_bytes(), &ok_len);
    if (w0 != 0) {
        return w0;
    }
    int64_t neg_len = 0;
    int w1 = write_zed_byte_array(argv[2], z8_hw_neg73_elf_bytes(), &neg_len);
    if (w1 != 0) {
        return w1;
    }
    int64_t live_after = s1_rc_live_objects();
    if (live_after != live_before) {
        fprintf(stderr, "error: ELF extractor leaked %lld live objects\n",
                (long long)(live_after - live_before));
        return 11;
    }
    /* Return 0 so s1_rc_atexit drains g_const_cache/slabs and enforces ZED_S1_VERIFY_LIVE_ZERO=1. */
    printf("Z8_RTG_AND_ELF_EXTRACT_OK rtg_rc=0 ok_bytes=%lld neg73_bytes=%lld live_delta=0\n",
           (long long)ok_len, (long long)neg_len);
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


def compile_run_rtg_and_extract_elves(
    repo_root: Path,
    compiler: Path,
    cc_bin: str,
    tmp_dir: Path,
    ok_elf: Path,
    neg73_elf: Path,
) -> Path:
    rtg_zed = (
        repo_root
        / "zed/selfhost/stage1_driver/zero_shim_driver/s1_zero_shim_driver_rtg_tests.zed"
    )
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"

    rtg_o = tmp_dir / "s1_zero_shim_driver_rtg_tests.o"
    rt_shim_o = tmp_dir / "rt_shim.o"
    harness_c = tmp_dir / "z8_host_harness.c"
    harness_bin = tmp_dir / "z8_host_harness"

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
    res = run_cmd(
        [str(harness_bin), str(ok_elf), str(neg73_elf)],
        cwd=repo_root,
        env=strict_env,
    )
    if "Z8_RTG_AND_ELF_EXTRACT_OK" not in res.stdout or "live_delta=0" not in res.stdout:
        raise RuntimeError(f"unexpected host harness output: {res.stdout!r}")
    print(
        f"[1/4] Native RTG PASS (rc=0, ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, 0 leaks) "
        f"& emitted static ELF64 binaries: ok={ok_elf.stat().st_size}B, "
        f"neg73={neg73_elf.stat().st_size}B"
    )
    return harness_bin


def audit_static_elf(proof_elf: Path, label: str) -> None:
    hdr = run_cmd(["readelf", "-h", str(proof_elf)]).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64", "0x400100"):
        if tok not in hdr:
            raise RuntimeError(f"[{label}] readelf -h missing {tok!r}:\n{hdr}")

    phdrs = run_cmd(["readelf", "-l", str(proof_elf)]).stdout
    for req in ("LOAD", "R E", "RW ", "GNU_STACK"):
        if req not in phdrs:
            raise RuntimeError(f"[{label}] readelf -l missing {req!r}:\n{phdrs}")
    for forbid in ("INTERP", "DYNAMIC"):
        if forbid in phdrs:
            raise RuntimeError(
                f"[{label}] readelf -l unexpectedly contains {forbid!r}:\n{phdrs}"
            )

    dyn = run_cmd(["readelf", "-d", str(proof_elf)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"[{label}] readelf -d reported dynamic dependencies:\n{dyn}")

    ldd_proc = run_cmd(["ldd", str(proof_elf)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"[{label}] ldd did not confirm static executable:\n{ldd_out}")

    nm_undef = run_cmd(["nm", "-u", str(proof_elf)]).stdout.strip()
    if nm_undef:
        raise RuntimeError(f"[{label}] nm -u found undefined symbols:\n{nm_undef}")

    nm_syms: set[str] = set()
    for line in run_cmd(["nm", str(proof_elf)]).stdout.splitlines():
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
        raise RuntimeError(f"[{label}] static ELF missing required symbols: {missing}")

    dead_leaked = [s for s in FORBIDDEN_DEAD_SYMBOLS if s in all_syms]
    if dead_leaked:
        raise RuntimeError(
            f"[{label}] selective archive pull failed; unused symbols present: {dead_leaked}"
        )

    forbidden_hits = [
        sym
        for sym in sorted(all_syms)
        if any(tok in sym.lower() for tok in FORBIDDEN_ELF_TOKENS)
    ]
    if forbidden_hits:
        raise RuntimeError(
            f"[{label}] static ELF contains forbidden C-shim/libc symbols: {forbidden_hits}"
        )

    disasm = run_cmd(["objdump", "-d", str(proof_elf)]).stdout
    for tok in (
        "syscall",
        "lock xadd",
        "$0xe7",
        "$0x9",
        "$0xb",
        "$0x1",
        "<_start>",
        "<zed_main>",
        "<z8_user_compute>",
        "<s1_heap_alloc>",
        "<s1_rc_dup>",
        "<s1_rc_drop>",
        "<s1_rc_live_objects>",
        "<s1_stdout_write>",
        "<s1_int_return_main>",
        "<s1_int_add_slow>",
    ):
        if tok not in disasm:
            raise RuntimeError(f"[{label}] objdump -d missing expected token {tok!r}")


def execute_live_hw(proof_elf: Path, expected_rc: int, label: str) -> None:
    proof_elf.chmod(proof_elf.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    env_bin = shutil.which("env") or "/usr/bin/env"
    runs = (
        [env_bin, "-i", str(proof_elf)],
        [env_bin, "-i", str(proof_elf), "--stage-z8", label],
    )
    for argv in runs:
        proc = run_cmd(argv, env={}, check=False)
        if proc.returncode != expected_rc:
            raise RuntimeError(
                f"[{label}] live hardware execution returned rc={proc.returncode}, "
                f"expected rc={expected_rc} for {argv}\n"
                f"stdout={proc.stdout!r}\nstderr={proc.stderr!r}"
            )
        if proc.stdout != EXPECTED_STDOUT:
            raise RuntimeError(
                f"[{label}] live hardware stdout mismatch for {argv}:\n"
                f"expected={EXPECTED_STDOUT!r}\nactual={proc.stdout!r}"
            )
        if proc.stderr != "":
            raise RuntimeError(
                f"[{label}] live hardware unexpected stderr for {argv}: {proc.stderr!r}"
            )



def verify_e408_external_c_objects(harness_bin: Path, cc_bin: str, tmp_dir: Path) -> None:
    """E408 live hardware verification: .text.hot, .rela.rodata, 1-arg s1_stdout_write, .data+.bss, TLS reject."""
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    cases = [
        (
            "text_hot",
            '__attribute__((section(".text.hot"), noinline)) int hot_fn(void) { return 5; }\n'
            'long zed_main(void) { return hot_fn(); }\n',
            5,
            b"",
        ),
        (
            "rodata_tbl",
            'static int f99(void) { return 99; }\n'
            'static int (*const tbl[1])(void) = { f99 };\n'
            'long zed_main(void) { return tbl[0](); }\n',
            99,
            b"",
        ),
        (
            "stdout_write_s1str",
            'extern long s1_stdout_write(const void *s);\n'
            'static const struct { long len; char bytes[3]; } msg = { 3, {104, 105, 10} };\n'
            'long zed_main(void) { return s1_stdout_write(&msg); }\n',
            0,
            b"hi\n",
        ),
        (
            "data_and_bss",
            'int g_data = 40;\nint g_bss;\n'
            'long zed_main(void) { g_bss = 2; return g_data + g_bss; }\n',
            42,
            b"",
        ),
    ]
    for label, src, exp_rc, exp_out in cases:
        c_p = tmp_dir / f"e408_{label}.c"
        o_p = tmp_dir / f"e408_{label}.o"
        elf_p = tmp_dir / f"e408_{label}.elf"
        c_p.write_text(src, encoding="utf-8")
        run_cmd([cc_bin, "-O1", "-fcf-protection=none", "-fno-asynchronous-unwind-tables", "-fno-pie", "-fno-stack-protector", "-c", str(c_p), "-o", str(o_p)])
        run_cmd(["objcopy", f"--strip-symbol={c_p.name}", str(o_p)])
        run_cmd([str(harness_bin), "--link-ext", str(o_p), str(elf_p)], env=strict_env)
        os.chmod(elf_p, 0o755)
        proc = subprocess.run([str(elf_p)], env={}, capture_output=True, timeout=10, check=False)
        if proc.returncode != exp_rc or proc.stdout != exp_out:
            raise RuntimeError(
                f"E408 {label} mismatch: rc={proc.returncode} (want {exp_rc}) stdout={proc.stdout!r} (want {exp_out!r})"
            )

    tls_c = tmp_dir / "e408_tls.c"
    tls_o = tmp_dir / "e408_tls.o"
    tls_elf = tmp_dir / "e408_tls.elf"
    tls_c.write_text("__thread int tls_v = 7;\nlong zed_main(void) { return tls_v; }\n", encoding="utf-8")
    run_cmd([cc_bin, "-O1", "-fcf-protection=none", "-fno-asynchronous-unwind-tables", "-fno-pie", "-fno-stack-protector", "-c", str(tls_c), "-o", str(tls_o)])
    run_cmd(["objcopy", f"--strip-symbol={tls_c.name}", str(tls_o)])
    rej = subprocess.run([str(harness_bin), "--link-ext", str(tls_o), str(tls_elf)], env=strict_env, capture_output=True, text=True, check=False)
    if rej.returncode != 42 or tls_elf.exists():
        raise RuntimeError(f"E408 TLS fail-closed violation: rc={rej.returncode} exists={tls_elf.exists()}")
    print("[3b/4] E408 external C-object hardware proof PASS (.text.hot=5, .rela.rodata=99, s1_stdout_write='hi\\n', .data+.bss=42, SHF_TLS rejected)")

def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z8 Zero-C-Shim Driver live Linux x86-64 hardware proof."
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
        "--ok-elf",
        default="/tmp/z8_zero_shim_ok",
        help="Output path for the rc=0 static ELF64 proof binary (default: /tmp/z8_zero_shim_ok)",
    )
    parser.add_argument(
        "--neg73-elf",
        default="/tmp/z8_zero_shim_neg73",
        help="Output path for the rc=73 negative-control ELF64 binary (default: /tmp/z8_zero_shim_neg73)",
    )
    parser.add_argument(
        "--keep-proof",
        action="store_true",
        help="Keep emitted /tmp/z8_* ELF binaries on disk after verification finishes",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    ok_elf = Path(args.ok_elf)
    neg73_elf = Path(args.neg73_elf)
    check_host_tools(compiler, args.cc)

    tmp_dir = Path(tempfile.mkdtemp(prefix="z8_driver_hw_", dir="/tmp"))
    try:
        harness_bin = compile_run_rtg_and_extract_elves(
            repo_root, compiler, args.cc, tmp_dir, ok_elf, neg73_elf
        )
        audit_static_elf(ok_elf, "ok_rc0")
        audit_static_elf(neg73_elf, "neg_rc73")
        print(
            f"[2/4] ELF64 static/symbol audit PASS (ok & neg73): 0 NEEDED, 0 PT_INTERP, "
            f"0 undefined, {len(REQUIRED_ELF_SYMBOLS)}/{len(REQUIRED_ELF_SYMBOLS)} pure-Zed "
            f"symbols, selective archive closure verified, 0 C-shim/libc refs"
        )
        execute_live_hw(ok_elf, 0, "ok_rc0")
        execute_live_hw(neg73_elf, 73, "neg_rc73")
        print(
            "[3/4] Live Linux x86-64 hardware execution PASS (env -i): "
            f"ok_elf rc=0, neg73_elf rc=73 | banner={EXPECTED_STDOUT.strip()}"
        )
        verify_e408_external_c_objects(harness_bin, args.cc, tmp_dir)
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        if not args.keep_proof:
            for p in (ok_elf, neg73_elf):
                if p.exists():
                    p.unlink()
            print(f"[4/4] Cleaned up {ok_elf}, {neg73_elf}, and {tmp_dir}")

    print("STAGE_Z8_ZERO_SHIM_DRIVER_HW_VERIFIED: ALL GATES PASS")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
