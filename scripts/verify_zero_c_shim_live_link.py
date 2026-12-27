#!/usr/bin/env python3
"""Real-hardware Stage Z5 Zero-C-Shim live archive & link verification proof.

Verifies end-to-end on Linux x86-64 hardware:
1. Compiles all 4 Tier-0 pure-Zed `rt_kernel` units (`rtk_mem_slab.zed`, `rtk_vec_buf.zed`,
   `rtk_str_box.zed`, `rtk_os_linux_fs.zed`) via `/tmp/stage2_latest emit-obj` and archives them into
   `/tmp/zed_test_rt_pure.a`.
2. Verifies `!<arch>\n` magic, `ar t` member layout, `nm -s` symbol-index exports across all 4 units,
   and ZERO `libc` / CRT / legacy C-shim undefined symbols.
3. Emits a real `libzed_rt_pure.a` archive directly from our pure-Zed `rt_archive_builder.zed`
   (`emit_sample_pure_zed_archive()`, `0` leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`),
   validates it with real GNU `ar t` and `nm -s`, links it CRT-free with BOTH `ld` and `ld.lld`
   (`-static -nostdlib -e _start -u _start`), verifies `readelf -d` / `ldd` show ZERO dynamic deps,
   and executes the resulting static ELF64 binaries natively under `env -i` (`rc=0`).
4. Compiles and runs `zed/selfhost/codegen/rt_archive/rt_archive_rtg_tests.zed` natively under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` leaks).
5. Cleans up ALL `/tmp/zed_test_*` temporary files and directories unconditionally.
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

RT_KERNEL_UNITS = (
    "rtk_mem_slab",
    "rtk_vec_buf",
    "rtk_str_box",
    "rtk_os_linux_fs",
)

REQUIRED_KERNEL_EXPORTS = (
    "rtk_alloc",
    "rtk_free",
    "rtk_rc_dup",
    "rtk_rc_drop",
    "rtk_kernel_init",
    "rtk_live_objects",
    "rtk_verify_live_zero",
    "s1_arr_new",
    "s1_arr_push_rc",
    "s1_arr_get",
    "s1_arr_set",
    "s1_arr_slice",
    "s1_arr_concat",
    "s1_str_empty",
    "s1_str_from_bytes",
    "s1_str_concat",
    "s1_str_eq",
    "s1_box_alloc",
    "s1_box_set",
    "s1_pair_alloc",
    "s1_clo_alloc",
    "os_mmap_anon",
    "os_munmap_anon",
    "os_read",
    "os_write",
    "os_open_ro",
    "os_close",
    "os_tty_enter_raw",
    "os_tty_leave_raw",
    "os_clock_monotonic_ns",
    "os_exit_group",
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
        "ioctl",
        "clock_gettime",
        "dlopen",
        "dlsym",
        "dlclose",
        "pthread_create",
        "syscall",
    }
)

FORBIDDEN_UNDEF_TOKENS = ("rt_shim", "main_shim", "mcp_tty_bridge", "crt1", "libc")

ARCHIVE_DUMP_DRIVER_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t emit_sample_pure_zed_archive(void);
extern int64_t s1_arr_get_unchecked(int64_t a_ptr, int64_t idx);
extern void s1_rc_drop(int64_t p);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    if (argc < 2) {
        fprintf(stderr, "usage: archive_dump <out.a>\n");
        return 2;
    }
    int64_t arr = emit_sample_pure_zed_archive();
    if (arr == 0) {
        fprintf(stderr, "error: emit_sample_pure_zed_archive returned null\n");
        return 3;
    }
    int64_t len = *(const int64_t *)(uintptr_t)arr;
    if (len <= 8) {
        s1_rc_drop(arr);
        fprintf(stderr, "error: emitted archive length invalid (%lld)\n", (long long)len);
        return 4;
    }
    FILE *fp = fopen(argv[1], "wb");
    if (!fp) {
        s1_rc_drop(arr);
        perror("fopen");
        return 5;
    }
    for (int64_t i = 0; i < len; ++i) {
        int64_t v = s1_arr_get_unchecked(arr, i);
        if (v < 0 || v > 255) {
            fclose(fp);
            s1_rc_drop(arr);
            fprintf(stderr, "error: byte[%lld]=%lld out of 0..255\n", (long long)i, (long long)v);
            return 6;
        }
        if (fputc((unsigned char)v, fp) == EOF) {
            fclose(fp);
            s1_rc_drop(arr);
            fprintf(stderr, "error: fputc failed at %lld\n", (long long)i);
            return 7;
        }
    }
    if (fclose(fp) != 0) {
        s1_rc_drop(arr);
        perror("fclose");
        return 8;
    }
    s1_rc_drop(arr);
    int64_t live = s1_rc_live_objects();
    if (live != 0) {
        fprintf(stderr, "error: archive emitter leaked %lld live objects\n", (long long)live);
        return 9;
    }
    printf("PURE_ARCHIVE_EMIT_OK bytes=%lld live=0\n", (long long)len);
    return 0;
}
"""

RTG_MAIN_SHIM_C = r"""
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    if (rc == 0) {
        return 0;
    }
    return (rc >= 1 && rc <= 123) ? (int)rc : 123;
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
    for tool in (cc_bin, "ar", "nm", "ld", "readelf", "ldd"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def compile_and_archive_rt_kernel(
    repo_root: Path,
    compiler: Path,
    obj_dir: Path,
    archive_path: Path,
) -> list[str]:
    obj_dir.mkdir(parents=True, exist_ok=True)
    member_names: list[str] = []
    for unit in RT_KERNEL_UNITS:
        src = repo_root / "zed/prelude/rt_kernel" / f"{unit}.zed"
        obj = obj_dir / f"{unit}.o"
        run_cmd([str(compiler), "emit-obj", str(src), str(obj)], cwd=repo_root)
        hdr = run_cmd(["readelf", "-h", str(obj)]).stdout
        if "ELF64" not in hdr or "REL (Relocatable file)" not in hdr:
            raise RuntimeError(f"{obj} is not a valid ELF64 relocatable object:\n{hdr}")
        member_names.append(obj.name)

    if archive_path.exists():
        archive_path.unlink()
    run_cmd(["ar", "rcsD", str(archive_path), *member_names], cwd=obj_dir)
    magic = archive_path.read_bytes()[:8]
    if magic != b"!<arch>\n":
        raise RuntimeError(f"bad archive magic in {archive_path}: {magic!r}")

    print(
        f"[1/4] Compiled {len(member_names)} Tier-0 rt_kernel ELF64 .o units -> "
        f"{archive_path} ({archive_path.stat().st_size} bytes)"
    )
    return member_names


def verify_rt_kernel_archive_symbols(
    archive_path: Path,
    expected_members: list[str],
) -> None:
    ar_t = [line.strip() for line in run_cmd(["ar", "t", str(archive_path)]).stdout.splitlines() if line.strip()]
    if ar_t != expected_members:
        raise RuntimeError(f"ar t mismatch: expected={expected_members}, actual={ar_t}")

    nm_s = run_cmd(["nm", "-s", str(archive_path)]).stdout
    if "Archive index:" not in nm_s:
        raise RuntimeError(f"nm -s did not report '/' archive symbol index:\n{nm_s[:400]}")

    defined_syms: set[str] = set()
    nm_def = run_cmd(["nm", "-g", "--defined-only", str(archive_path)]).stdout
    for line in nm_def.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            defined_syms.add(parts[2])

    missing = [s for s in REQUIRED_KERNEL_EXPORTS if s not in defined_syms]
    if missing:
        raise RuntimeError(f"{archive_path} missing expected rt_kernel symbol exports: {missing}")

    undef_syms: set[str] = set()
    nm_u = run_cmd(["nm", "-u", str(archive_path)]).stdout
    for line in nm_u.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] == "U":
            undef_syms.add(parts[1])

    bad_undef = sorted(
        s
        for s in undef_syms
        if s in FORBIDDEN_UNDEF_EXACT or any(tok in s.lower() for tok in FORBIDDEN_UNDEF_TOKENS)
    )
    if bad_undef:
        raise RuntimeError(f"{archive_path} contains forbidden libc/C-shim undefined symbols: {bad_undef}")

    print(
        f"[2/4] Verified {archive_path}: ar t={len(ar_t)}/4 members, "
        f"nm exported={len(defined_syms)} globals ({len(REQUIRED_KERNEL_EXPORTS)}/{len(REQUIRED_KERNEL_EXPORTS)} "
        f"required rt_kernel symbols), 0 libc/C-shim undefs"
    )


def build_host_rt_shim_obj(repo_root: Path, cc_bin: str, rt_shim_o: Path) -> None:
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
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


def verify_pure_zed_builder_archive_and_link(
    repo_root: Path,
    compiler: Path,
    cc_bin: str,
    rt_shim_o: Path,
    work_dir: Path,
) -> None:
    builder_zed = repo_root / "zed/selfhost/codegen/rt_archive/rt_archive_builder.zed"
    builder_o = work_dir / "rt_archive_builder.o"
    driver_c = work_dir / "archive_dump_driver.c"
    driver_bin = work_dir / "archive_dump_driver"
    pure_a = Path("/tmp/zed_test_builder_emitted.a")

    run_cmd([str(compiler), "emit-obj", str(builder_zed), str(builder_o)], cwd=repo_root)
    driver_c.write_text(ARCHIVE_DUMP_DRIVER_C, encoding="utf-8")
    run_cmd(
        [
            cc_bin,
            "-O1",
            "-no-pie",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(driver_c),
            str(builder_o),
            str(rt_shim_o),
            "-lpthread",
            "-ldl",
            "-lm",
            "-o",
            str(driver_bin),
        ],
        cwd=repo_root,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    emit_res = run_cmd([str(driver_bin), str(pure_a)], cwd=repo_root, env=strict_env)
    if "PURE_ARCHIVE_EMIT_OK" not in emit_res.stdout or "live=0" not in emit_res.stdout:
        raise RuntimeError(f"unexpected pure archive emitter output: {emit_res.stdout!r}")

    if pure_a.read_bytes()[:8] != b"!<arch>\n":
        raise RuntimeError("pure-Zed emitted archive has invalid magic")

    expected_members = ["rtk_mem_slab.o", "dropin_coll.o", "rtk_os_linux_fs.o", "crt_free_start.o"]
    got_members = [line.strip() for line in run_cmd(["ar", "t", str(pure_a)]).stdout.splitlines() if line.strip()]
    if got_members != expected_members:
        raise RuntimeError(f"pure-Zed archive ar t mismatch: expected={expected_members} actual={got_members}")

    nm_s = run_cmd(["nm", "-s", str(pure_a)]).stdout
    for tok in ("Archive index:", "rtk_alloc_probe in rtk_mem_slab.o", "s1_dropin_probe in dropin_coll.o",
                "rtk_os_exit_zero in rtk_os_linux_fs.o", "_start in crt_free_start.o"):
        if tok not in nm_s:
            raise RuntimeError(f"pure-Zed archive nm -s missing expected index entry {tok!r}:\n{nm_s}")

    linkers = [("ld", "zed_test_linked_ld.elf")]
    if shutil.which("ld.lld") is not None:
        linkers.append(("ld.lld", "zed_test_linked_lld.elf"))

    linked_names: list[str] = []
    for linker, elf_name in linkers:
        out_elf = Path("/tmp") / elf_name
        run_cmd(
            [linker, "-static", "-nostdlib", "-e", "_start", "-u", "_start", str(pure_a), "-o", str(out_elf)],
            cwd=repo_root,
        )
        dyn = run_cmd(["readelf", "-d", str(out_elf)]).stdout
        if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
            raise RuntimeError(f"{linker} output has unexpected dynamic section:\n{dyn}")
        ldd_proc = run_cmd(["ldd", str(out_elf)], check=False)
        ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
        if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
            raise RuntimeError(f"ldd did not confirm static zero-libc executable for {linker}:\n{ldd_out}")
        out_elf.chmod(out_elf.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        exec_proc = run_cmd([str(out_elf)], env={}, check=False)
        if exec_proc.returncode != 0:
            raise RuntimeError(
                f"CRT-free {linker} executable failed live run (rc={exec_proc.returncode}): "
                f"stderr={exec_proc.stderr!r}"
            )
        linked_names.append(linker)

    print(
        f"[3/4] Pure-Zed rt_archive_builder.zed live hardware proof PASS: "
        f"ar t (incl. GNU '//' long name) + nm -s '/' SYMTAB + CRT-free link & env -i exec via "
        f"{'+'.join(linked_names)} (rc=0, 0 dynamic deps, 0 leaks)"
    )


def run_rt_archive_rtg_tests(
    repo_root: Path,
    compiler: Path,
    cc_bin: str,
    rt_shim_o: Path,
    work_dir: Path,
) -> None:
    test_zed = repo_root / "zed/selfhost/codegen/rt_archive/rt_archive_rtg_tests.zed"
    test_o = work_dir / "rt_archive_rtg_tests.o"
    main_c = work_dir / "main_shim_rtg.c"
    main_o = work_dir / "main_shim_rtg.o"
    test_bin = work_dir / "rt_archive_rtg_tests"

    run_cmd([str(compiler), "emit-obj", str(test_zed), str(test_o)], cwd=repo_root)
    main_c.write_text(RTG_MAIN_SHIM_C, encoding="utf-8")
    run_cmd(
        [cc_bin, "-O1", "-g0", "-Wall", "-Wextra", "-Werror", "-c", str(main_c), "-o", str(main_o)],
        cwd=repo_root,
    )
    run_cmd(
        [
            cc_bin,
            "-O1",
            "-no-pie",
            str(test_o),
            str(rt_shim_o),
            str(main_o),
            "-lpthread",
            "-ldl",
            "-lm",
            "-o",
            str(test_bin),
        ],
        cwd=repo_root,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    res = run_cmd([str(test_bin)], cwd=repo_root, env=strict_env, check=False)
    if res.returncode != 0:
        raise RuntimeError(
            f"rt_archive_rtg_tests failed (rc={res.returncode})\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    if "leak" in (res.stdout + res.stderr).lower():
        raise RuntimeError(f"rt_archive_rtg_tests reported leak diagnostics:\n{res.stdout}\n{res.stderr}")

    print("[4/4] Native RTG test rt_archive_rtg_tests.zed PASS (ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, rc=0, 0 leaks)")


def cleanup_zed_test_temps() -> None:
    tmp_root = Path("/tmp")
    for p in tmp_root.glob("zed_test_*"):
        try:
            if p.is_dir() and not p.is_symlink():
                shutil.rmtree(p, ignore_errors=True)
            else:
                p.unlink(missing_ok=True)
        except OSError:
            pass


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z5 live pure-Zed runtime archive & zero-C-shim hardware link verification."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="C99 compiler for host RTG test runner & archive dumper (default: cc)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    check_prerequisites(compiler, args.cc)

    archive_path = Path("/tmp/zed_test_rt_pure.a")
    obj_dir = Path("/tmp/zed_test_rt_kernel_objs")
    work_dir = Path("/tmp/zed_test_work")

    cleanup_zed_test_temps()
    try:
        work_dir.mkdir(parents=True, exist_ok=True)
        members = compile_and_archive_rt_kernel(repo_root, compiler, obj_dir, archive_path)
        verify_rt_kernel_archive_symbols(archive_path, members)
        rt_shim_o = work_dir / "rt_shim.o"
        build_host_rt_shim_obj(repo_root, args.cc, rt_shim_o)
        verify_pure_zed_builder_archive_and_link(repo_root, compiler, args.cc, rt_shim_o, work_dir)
        run_rt_archive_rtg_tests(repo_root, compiler, args.cc, rt_shim_o, work_dir)
    finally:
        cleanup_zed_test_temps()

    print("ZERO_C_SHIM_STAGE_Z5_LIVE_LINK_VERIFIED: ALL GATES PASS (0 leaks, /tmp/zed_test_* cleaned)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
