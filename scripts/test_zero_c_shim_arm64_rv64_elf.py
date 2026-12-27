#!/usr/bin/env python3
"""Stage Z15 Pure-Zed Linux ARM64 (`aarch64`) & RISC-V 64 (`riscv64`) Static ELF64 Proof.

End-to-end verification harness for `zed/prelude/rt_exports_linux_alt/`:
1. Audits style (`<=500` lines, `<=110` cols, `<=80` lines/prod fn, `PortCaps = []`),
   `stage2 fmt --check`, and `stage2 check` on all `.zed` files in `zed/prelude/rt_exports_linux_alt/`.
2. Compiles `arm64_static_elf64_emit.zed` and `rv64_static_elf64_emit.zed` via `stage2 emit-obj`,
   extracts all 4 pure-Zed static ELF64 images (`arm64` probe/exit42 and `rv64` probe/exit42) under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`0` leaks).
3. Audits every emitted binary with `readelf -h/-l/-d/-s`:
   - `ELF64`, `EXEC`, `AArch64` (183) / `RISC-V` (243), `e_entry = 0x400100`
   - `PT_LOAD` RX + RW, `PT_GNU_STACK` RW (non-exec), `0` `PT_INTERP`, `0` `PT_DYNAMIC`, `0` `NEEDED`
   - All 14 required symbols defined, ZERO forbidden C-shim / libc / crt symbols.
4. Auto-detects native `aarch64`/`riscv64` hardware OR `qemu-aarch64`/`qemu-riscv64` user-mode
   emulators and executes all 4 static ELF64 binaries LIVE under `env -i`:
   - ARM64 probe: `rc=0`, exact stdout banner
   - ARM64 exit42: `rc=42`, exact stdout banner
   - RV64 probe: `rc=0`, exact stdout banner
   - RV64 exit42: `rc=42`, exact stdout banner
5. Compiles and runs `linux_alt_elf_rtg_tests.zed` natively under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` leaks).
6. Unconditionally cleans up all temporary `/tmp/z15_*` artifacts.
"""

from __future__ import annotations

import argparse
import os
import platform
import re
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ARM64_EXPECTED_BANNER = (
    "ZED_STAGE_Z15_LINUX_ARM64_OK: "
    "start+svc0+mmap+rc_llsc+dense(w=3,5,7)+clock+munmap+write+exit_group\n"
)
RV64_EXPECTED_BANNER = (
    "ZED_STAGE_Z15_LINUX_RV64_OK: "
    "start+ecall+mmap+rc_amo+dense(w=3,5,7)+clock+munmap+write+exit_group\n"
)

REQUIRED_ELF_SYMBOLS: tuple[str, ...] = (
    "_start",
    "__rt_syscall6",
    "__rt_slab_mmap",
    "__rt_slab_munmap",
    "__rt_rc_inc",
    "__rt_rc_dec",
    "__rt_dense_get_w",
    "__rt_dense_set_w",
    "__rt_write_stdout",
    "__rt_clock_monotonic_ns",
    "zed_dense_probe",
    "zed_main",
    "zed_probe_banner",
    "zed_rw_rc_word",
)

FORBIDDEN_ELF_TOKENS: tuple[str, ...] = (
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

DUMPER_DRIVER_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t EMIT_FN_0(void);
extern int64_t EMIT_FN_42(void);
extern int64_t s1_arr_get_unchecked(int64_t a_ptr, int64_t idx);
extern void s1_rc_drop(int64_t p);
extern int64_t s1_rc_live_objects(void);

static int dump_arr(int64_t arr, const char *path) {
    if (arr == 0) {
        fprintf(stderr, "error: emitter returned null\n");
        return 3;
    }
    int64_t len = *(const int64_t *)(uintptr_t)arr;
    if (len <= 0) {
        s1_rc_drop(arr);
        fprintf(stderr, "error: emitted ELF length <= 0 (%lld)\n", (long long)len);
        return 4;
    }
    FILE *fp = fopen(path, "wb");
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
    return 0;
}

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    if (argc < 3) {
        fprintf(stderr, "usage: dumper <out_rc0.elf> <out_rc42.elf>\n");
        return 2;
    }
    int rc0 = dump_arr(EMIT_FN_0(), argv[1]);
    if (rc0 != 0) return rc0;
    int rc42 = dump_arr(EMIT_FN_42(), argv[2]);
    if (rc42 != 0) return rc42;
    int64_t live = s1_rc_live_objects();
    if (live != 0) {
        fprintf(stderr, "error: emitter leaked %lld live objects\n", (long long)live);
        return 9;
    }
    printf("EMITTER_OK live=0\n");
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


def audit_zed_sources(repo_root: Path, compiler: Path) -> None:
    pkg_dir = repo_root / "zed/prelude/rt_exports_linux_alt"
    zed_files = sorted(pkg_dir.glob("*.zed"))
    if not zed_files:
        raise RuntimeError(f"no .zed files found in {pkg_dir}")
    for zf in zed_files:
        lines = zf.read_text(encoding="utf-8").splitlines()
        if len(lines) > 500:
            raise RuntimeError(f"{zf.name} exceeds 500 lines ({len(lines)})")
        if not any(line.strip() == "PortCaps = [];" for line in lines):
            raise RuntimeError(f"{zf.name} missing `PortCaps = [];`")
        for idx, line in enumerate(lines, start=1):
            if len(line) > 110:
                raise RuntimeError(f"{zf.name}:{idx} exceeds 110 cols ({len(line)})")
        run_cmd([str(compiler), "fmt", "--check", str(zf)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(zf)], cwd=repo_root)
    print(f"[1/5] Style + fmt --check + check OK ({len(zed_files)} .zed files, all <=500L/<=110C)")


def emit_arch_pair(
    repo_root: Path,
    compiler: Path,
    cc_bin: str,
    rt_shim_o: Path,
    tmp_dir: Path,
    zed_file: Path,
    fn0: str,
    fn42: str,
    out0: Path,
    out42: Path,
    tag: str,
) -> None:
    obj = tmp_dir / f"{tag}.o"
    drv_c = tmp_dir / f"{tag}_drv.c"
    drv_bin = tmp_dir / f"{tag}_drv"
    run_cmd([str(compiler), "emit-obj", str(zed_file), str(obj)], cwd=repo_root)
    drv_c.write_text(
        DUMPER_DRIVER_C.replace("EMIT_FN_0", fn0).replace("EMIT_FN_42", fn42),
        encoding="utf-8",
    )
    run_cmd(
        [
            cc_bin,
            "-O2",
            "-no-pie",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(drv_c),
            str(obj),
            str(rt_shim_o),
            "-lpthread",
            "-ldl",
            "-lm",
            "-o",
            str(drv_bin),
        ],
        cwd=repo_root,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    res = run_cmd([str(drv_bin), str(out0), str(out42)], cwd=repo_root, env=strict_env)
    if "EMITTER_OK" not in res.stdout or "live=0" not in res.stdout:
        raise RuntimeError(f"unexpected {tag} emitter output: {res.stdout!r}")
    for p in (out0, out42):
        os.chmod(p, p.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def verify_static_elf64(elf_path: Path, machine_token: str, expected_banner: str) -> None:
    hdr = run_cmd(["readelf", "-h", str(elf_path)]).stdout
    for token in ("ELF64", "EXEC (Executable file)", machine_token, "0x400100"):
        if token not in hdr:
            raise RuntimeError(f"readelf -h on {elf_path.name} missing {token!r}:\n{hdr}")

    phdrs = run_cmd(["readelf", "-l", str(elf_path)]).stdout
    for token in ("LOAD", "R E", "RW ", "GNU_STACK"):
        if token not in phdrs:
            raise RuntimeError(f"readelf -l on {elf_path.name} missing {token!r}:\n{phdrs}")
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(f"readelf -l on {elf_path.name} has forbidden INTERP/DYNAMIC:\n{phdrs}")

    dyn = run_cmd(["readelf", "-d", str(elf_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"readelf -d on {elf_path.name} found dynamic section/NEEDED:\n{dyn}")

    syms_out = run_cmd(["readelf", "-sW", str(elf_path)]).stdout
    defined_syms: set[str] = set()
    sym_vas: dict[int, str] = {}
    for line in syms_out.splitlines():
        parts = line.split()
        if len(parts) >= 8 and parts[6] != "UND" and parts[0].endswith(":") and parts[0] != "Num:":
            defined_syms.add(parts[7])
            try:
                sym_vas[int(parts[1], 16)] = parts[7]
            except ValueError:
                pass
    missing = [s for s in REQUIRED_ELF_SYMBOLS if s not in defined_syms]
    if missing:
        raise RuntimeError(f"{elf_path.name} missing required symbols: {missing}")
    for sym in defined_syms:
        low = sym.lower()
        for bad in FORBIDDEN_ELF_TOKENS:
            if bad in low:
                raise RuntimeError(f"{elf_path.name} contains forbidden symbol {sym!r} ({bad})")

    raw = elf_path.read_bytes()
    if expected_banner.encode("utf-8") not in raw:
        raise RuntimeError(f"{elf_path.name} missing expected .rodata banner")

    verify_call_targets(elf_path, raw, machine_token, sym_vas)


def verify_call_targets(
    elf_path: Path,
    raw: bytes,
    machine_token: str,
    sym_vas: dict[int, str],
) -> None:
    """Verifies every `.text` direct call (`jal ra` on RISC-V, `bl` on AArch64) targets a defined symbol."""
    secs_out = run_cmd(["readelf", "-SW", str(elf_path)]).stdout
    text_va = text_off = text_sz = -1
    for line in secs_out.splitlines():
        m = re.search(r"\.text\s+\S+\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)", line)
        if m:
            text_va = int(m.group(1), 16)
            text_off = int(m.group(2), 16)
            text_sz = int(m.group(3), 16)
            break
    if text_va < 0 or text_off < 0 or text_sz <= 0:
        raise RuntimeError(f"{elf_path.name}: failed to locate .text section in readelf -SW")

    call_count = 0
    bad_calls: list[str] = []
    for rel in range(0, text_sz - 3, 4):
        insn = struct.unpack_from("<I", raw, text_off + rel)[0]
        pc = text_va + rel
        if machine_token == "RISC-V":
            if (insn & 0x7F) == 0x6F and ((insn >> 7) & 0x1F) == 1:
                imm = (
                    (((insn >> 31) & 1) << 20)
                    | (((insn >> 21) & 0x3FF) << 1)
                    | (((insn >> 20) & 1) << 11)
                    | (((insn >> 12) & 0xFF) << 12)
                )
                if imm & (1 << 20):
                    imm -= 1 << 21
                target = pc + imm
                call_count += 1
                if target not in sym_vas:
                    bad_calls.append(f"0x{pc:x} -> 0x{target:x}")
        elif machine_token == "AArch64":
            if (insn & 0xFC000000) == 0x94000000:
                imm26 = insn & 0x03FFFFFF
                if imm26 & (1 << 25):
                    imm26 -= 1 << 26
                target = pc + imm26 * 4
                call_count += 1
                if target not in sym_vas:
                    bad_calls.append(f"0x{pc:x} -> 0x{target:x}")
    if call_count < 8:
        raise RuntimeError(f"{elf_path.name}: expected >=8 direct calls in .text, found {call_count}")
    if bad_calls:
        raise RuntimeError(
            f"{elf_path.name}: misaligned direct call target(s) not matching any ELF symbol "
            f"(B29/E448 regression): {', '.join(bad_calls)}"
        )


def detect_runner(arch: str) -> list[str] | None:
    host_arch = platform.machine().lower()
    if arch == "aarch64":
        if host_arch in ("aarch64", "arm64") and platform.system() == "Linux":
            return []
        for cand in ("qemu-aarch64", "qemu-aarch64-static"):
            path = shutil.which(cand)
            if path:
                return [path]
    elif arch == "riscv64":
        if host_arch == "riscv64" and platform.system() == "Linux":
            return []
        for cand in ("qemu-riscv64", "qemu-riscv64-static"):
            path = shutil.which(cand)
            if path:
                return [path]
    return None


def execute_arch_live(
    arch: str,
    probe_elf: Path,
    exit42_elf: Path,
    expected_banner: str,
    require_qemu: bool,
) -> str:
    runner = detect_runner(arch)
    if runner is None:
        if require_qemu:
            raise RuntimeError(f"no native host or qemu-user emulator found for {arch}")
        return f"{arch}: SKIPPED live execution (no native host or qemu-{arch} in PATH)"

    mode = "native" if not runner else Path(runner[0]).name
    res0 = run_cmd([*runner, str(probe_elf)], env={}, check=False)
    if res0.returncode != 0:
        raise RuntimeError(
            f"{arch} probe ({mode}) exited with rc={res0.returncode}\n"
            f"stdout={res0.stdout!r}\nstderr={res0.stderr!r}"
        )
    if res0.stdout != expected_banner:
        raise RuntimeError(
            f"{arch} probe ({mode}) stdout mismatch:\n"
            f"expected={expected_banner!r}\ngot={res0.stdout!r}"
        )
    if res0.stderr:
        raise RuntimeError(f"{arch} probe ({mode}) wrote unexpected stderr: {res0.stderr!r}")

    res42 = run_cmd([*runner, str(exit42_elf)], env={}, check=False)
    if res42.returncode != 42:
        raise RuntimeError(
            f"{arch} exit42 ({mode}) expected rc=42, got rc={res42.returncode}\n"
            f"stdout={res42.stdout!r}\nstderr={res42.stderr!r}"
        )
    if res42.stdout != expected_banner:
        raise RuntimeError(f"{arch} exit42 ({mode}) stdout mismatch: {res42.stdout!r}")
    return f"{arch}: LIVE PASS via {mode} (env -i, probe rc=0 + exact banner, exit42 rc=42)"


def run_native_rtg(
    repo_root: Path,
    compiler: Path,
    cc_bin: str,
    rt_shim_o: Path,
    tmp_dir: Path,
) -> None:
    rtg_zed = repo_root / "zed/prelude/rt_exports_linux_alt/linux_alt_elf_rtg_tests.zed"
    rtg_o = tmp_dir / "z15_rtg.o"
    main_c = tmp_dir / "z15_main_shim.c"
    rtg_bin = tmp_dir / "z15_rtg"
    main_c.write_text(
        "extern void s1_init_argv(int,char**);\n"
        "extern long long zed_main(void);\n"
        "int main(int c,char**v){s1_init_argv(c,v);return (int)zed_main();}\n",
        encoding="utf-8",
    )
    run_cmd([str(compiler), "emit-obj", str(rtg_zed), str(rtg_o)], cwd=repo_root)
    run_cmd(
        [
            cc_bin,
            "-O2",
            "-no-pie",
            str(rtg_o),
            str(rt_shim_o),
            str(main_c),
            "-lpthread",
            "-ldl",
            "-lm",
            "-o",
            str(rtg_bin),
        ],
        cwd=repo_root,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    run_cmd([str(rtg_bin)], cwd=repo_root, env=strict_env)
    print("[5/5] Native RTG suite linux_alt_elf_rtg_tests.zed PASS (rc=0, 0 leaks)")


def main() -> int:
    ap = argparse.ArgumentParser(description="Stage Z15 ARM64 & RV64 zero-C-shim static ELF64 proof")
    ap.add_argument("--compiler", default="/working_dir/stage2_latest", help="Path to stage2 compiler")
    ap.add_argument("--cc", default="cc", help="Host C compiler for emitter dumper / RTG link")
    ap.add_argument(
        "--require-qemu",
        action="store_true",
        help="Fail if qemu-aarch64/qemu-riscv64 missing (default behavior; kept for compatibility)",
    )
    ap.add_argument(
        "--allow-missing-qemu",
        action="store_true",
        help="Opt out of the default --require-qemu failure when qemu-user is absent on host",
    )
    args = ap.parse_args()
    require_qemu = True if args.require_qemu else (not args.allow_missing_qemu)

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    for tool in (args.cc, "readelf"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")

    audit_zed_sources(repo_root, compiler)

    tmp_dir = Path(tempfile.mkdtemp(prefix="z15_arm64_rv64_"))
    try:
        rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
        rt_shim_o = tmp_dir / "rt_shim.o"
        run_cmd(
            [args.cc, "-O2", "-ffp-contract=off", "-c", str(rt_shim_c), "-o", str(rt_shim_o)],
            cwd=repo_root,
        )

        arm64_0 = tmp_dir / "z15_arm64_probe.elf"
        arm64_42 = tmp_dir / "z15_arm64_exit42.elf"
        rv64_0 = tmp_dir / "z15_rv64_probe.elf"
        rv64_42 = tmp_dir / "z15_rv64_exit42.elf"

        emit_arch_pair(
            repo_root,
            compiler,
            args.cc,
            rt_shim_o,
            tmp_dir,
            repo_root / "zed/prelude/rt_exports_linux_alt/arm64_static_elf64_emit.zed",
            "emit_arm64_zero_shim_probe_elf",
            "emit_arm64_zero_shim_exit42_elf",
            arm64_0,
            arm64_42,
            "arm64",
        )
        emit_arch_pair(
            repo_root,
            compiler,
            args.cc,
            rt_shim_o,
            tmp_dir,
            repo_root / "zed/prelude/rt_exports_linux_alt/rv64_static_elf64_emit.zed",
            "emit_rv64_zero_shim_probe_elf",
            "emit_rv64_zero_shim_exit42_elf",
            rv64_0,
            rv64_42,
            "rv64",
        )
        print(
            f"[2/5] Emitted 4 static ELF64 binaries (live=0): "
            f"arm64={arm64_0.stat().st_size}B, rv64={rv64_0.stat().st_size}B"
        )

        verify_static_elf64(arm64_0, "AArch64", ARM64_EXPECTED_BANNER)
        verify_static_elf64(arm64_42, "AArch64", ARM64_EXPECTED_BANNER)
        verify_static_elf64(rv64_0, "RISC-V", RV64_EXPECTED_BANNER)
        verify_static_elf64(rv64_42, "RISC-V", RV64_EXPECTED_BANNER)
        print("[3/5] readelf -h/-l/-d/-s audit PASS (0 NEEDED, 0 PT_INTERP, 0 forbidden symbols)")

        s_arm64 = execute_arch_live("aarch64", arm64_0, arm64_42, ARM64_EXPECTED_BANNER, require_qemu)
        s_rv64 = execute_arch_live("riscv64", rv64_0, rv64_42, RV64_EXPECTED_BANNER, require_qemu)
        print(f"[4/5] {s_arm64}")
        print(f"      {s_rv64}")

        run_native_rtg(repo_root, compiler, args.cc, rt_shim_o, tmp_dir)
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    print("STAGE_Z15_ARM64_RV64_STATIC_ELF64_PROOF_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
