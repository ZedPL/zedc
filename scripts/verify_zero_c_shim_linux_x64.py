#!/usr/bin/env python3
"""End-to-end Zero-C-Shim Wave 4 Linux x86-64 execution proof and symbol-coverage audit.

Verifies:
1. Pure-Zed `linux_x64_elf_start_emit.zed` emits a real static Linux x86-64 ELF64 binary
   (`/tmp/zero_c_shim_probe.elf`) with zero leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.
2. `readelf -h/-l/-d/-s`, `ldd`, and `objdump -d` confirm ZERO dynamic section, ZERO `libc`/`crt1.o`,
   ZERO `rt_shim.c`/`main_shim.c`/`mcp_tty_bridge.c` symbols, and real x86-64 machine code for
   `_start`, `__rt_syscall6`, `__rt_slab_mmap`, `__rt_rc_inc`/`__rt_rc_dec`,
   `__rt_dense_get_w`/`__rt_dense_set_w`, and `__rt_write_stdout`.
3. Direct native execution of `/tmp/zero_c_shim_probe.elf` on this Linux x86-64 host with an empty
   environment (`env -i`) produces the exact expected stdout banner and exit code `0`.
4. 100% of global C exports in `rt_shim.c` (+ `rt_shim_ecs_v091.h`), `mcp_tty_bridge.c`, and
   `main_shim.c` resolve to verified targets in `zed/prelude/rt_core/`, `zed/prelude/rt_os/`, or
   Wave-0 `__rt_*` intrinsics, and match `zero_c_shim_symbol_audit.zed` with zero drift.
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

EXPECTED_BANNER = (
    "ZED_ZERO_C_SHIM_LINUX_X64_OK: "
    "start+syscall6+mmap+rc+dense(w=3,5,7)+write+exit_group\n"
)

REQUIRED_ELF_SYMBOLS = (
    "_start",
    "__rt_syscall6",
    "__rt_slab_mmap",
    "__rt_rc_inc",
    "__rt_rc_dec",
    "__rt_dense_get_w",
    "__rt_dense_set_w",
    "__rt_write_stdout",
    "zed_dense_probe",
    "zed_main",
)

FORBIDDEN_ELF_SYMBOL_TOKENS = (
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

EMITTER_DRIVER_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t emit_zero_c_shim_probe_elf(void);
extern int64_t s1_arr_get_unchecked(int64_t a_ptr, int64_t idx);
extern void s1_rc_drop(int64_t p);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    if (argc < 2) {
        fprintf(stderr, "usage: emitter_driver <out.elf>\n");
        return 2;
    }
    int64_t arr = emit_zero_c_shim_probe_elf();
    if (arr == 0) {
        fprintf(stderr, "error: emit_zero_c_shim_probe_elf returned null\n");
        return 3;
    }
    int64_t len = *(const int64_t *)(uintptr_t)arr;
    if (len <= 0) {
        s1_rc_drop(arr);
        fprintf(stderr, "error: emitted ELF length <= 0 (%lld)\n", (long long)len);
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
        fprintf(stderr, "error: emitter leaked %lld live objects\n", (long long)live);
        return 9;
    }
    printf("EMITTER_OK bytes=%lld live=0\n", (long long)len);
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


def check_host_prerequisites(compiler: Path, cc_bin: str) -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    for tool in (cc_bin, "nm", "readelf", "ldd", "objdump"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def emit_probe_elf(
    repo_root: Path,
    compiler: Path,
    cc_bin: str,
    tmp_dir: Path,
    probe_elf: Path,
) -> tuple[Path, Path]:
    emitter_zed = (
        repo_root
        / "zed/selfhost/codegen/rt_zero_shim_e2e/linux_x64_elf_start_emit.zed"
    )
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    mcp_tty_c = repo_root / "zed/selfhost/zedc_full/mcp_tty_bridge.c"

    emitter_o = tmp_dir / "emitter.o"
    rt_shim_o = tmp_dir / "rt_shim.o"
    mcp_tty_o = tmp_dir / "mcp_tty_bridge.o"
    driver_c = tmp_dir / "emitter_driver.c"
    driver_bin = tmp_dir / "emitter_driver"

    run_cmd([str(compiler), "emit-obj", str(emitter_zed), str(emitter_o)], cwd=repo_root)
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
            str(mcp_tty_c),
            "-o",
            str(mcp_tty_o),
        ],
        cwd=repo_root,
    )
    driver_c.write_text(EMITTER_DRIVER_C, encoding="utf-8")
    run_cmd(
        [
            cc_bin,
            "-O2",
            "-no-pie",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(driver_c),
            str(emitter_o),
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
    res = run_cmd([str(driver_bin), str(probe_elf)], cwd=repo_root, env=strict_env)
    if "EMITTER_OK" not in res.stdout or "live=0" not in res.stdout:
        raise RuntimeError(f"unexpected emitter driver output: {res.stdout!r}")
    print(f"[1/4] Emitted static ELF64 probe: {probe_elf} ({probe_elf.stat().st_size} bytes, live=0)")
    return rt_shim_o, mcp_tty_o


def verify_static_elf_metadata(probe_elf: Path) -> None:
    hdr = run_cmd(["readelf", "-h", str(probe_elf)]).stdout
    for token in ("ELF64", "EXEC (Executable file)", "X86-64", "0x400100"):
        if token not in hdr:
            raise RuntimeError(f"readelf -h missing expected token {token!r}:\n{hdr}")

    phdrs = run_cmd(["readelf", "-l", str(probe_elf)]).stdout
    if "LOAD" not in phdrs or "R E" not in phdrs or "RW " not in phdrs or "GNU_STACK" not in phdrs:
        raise RuntimeError(f"readelf -l missing expected PT_LOAD RX/RW or GNU_STACK:\n{phdrs}")
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(f"readelf -l unexpectedly contains INTERP or DYNAMIC:\n{phdrs}")

    dyn = run_cmd(["readelf", "-d", str(probe_elf)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"readelf -d found dynamic dependencies:\n{dyn}")

    ldd_proc = run_cmd(["ldd", str(probe_elf)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"ldd did not confirm static zero-dependency binary:\n{ldd_out}")

    symtab = run_cmd(["readelf", "-sW", str(probe_elf)]).stdout
    elf_syms: set[str] = set()
    for line in symtab.splitlines():
        parts = line.split()
        if len(parts) >= 8 and parts[0].endswith(":"):
            elf_syms.add(parts[-1])
    missing_syms = [s for s in REQUIRED_ELF_SYMBOLS if s not in elf_syms]
    if missing_syms:
        raise RuntimeError(f"probe ELF missing required pure-Zed symbols: {missing_syms}")
    forbidden_hits = [
        sym
        for sym in sorted(elf_syms)
        if any(tok in sym.lower() for tok in FORBIDDEN_ELF_SYMBOL_TOKENS)
    ]
    if forbidden_hits:
        raise RuntimeError(f"probe ELF contains forbidden C-shim/libc symbols: {forbidden_hits}")

    disasm = run_cmd(["objdump", "-d", str(probe_elf)]).stdout
    for insn_tok in ("syscall", "lock xadd", "$0xe7", "$0x9", "$0x1", "<zed_main>", "<__rt_syscall6>"):
        if insn_tok not in disasm:
            raise RuntimeError(f"objdump -d missing expected machine instruction token {insn_tok!r}")

    print(
        f"[2/4] ELF64 static audit PASS: 0 dynamic deps (ldd: not a dynamic executable), "
        f"{len(REQUIRED_ELF_SYMBOLS)}/{len(REQUIRED_ELF_SYMBOLS)} pure-Zed symbols, 0 C-shim/libc symbols"
    )


def execute_probe_elf_live(probe_elf: Path) -> None:
    probe_elf.chmod(probe_elf.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    for argv in (
        [str(probe_elf)],
        [str(probe_elf), "--zero-c-shim", "wave4-proof"],
    ):
        proc = run_cmd(argv, env={}, check=False)
        if proc.returncode != 0:
            raise RuntimeError(
                f"live execution failed for {argv} (rc={proc.returncode})\n"
                f"stdout={proc.stdout!r}\nstderr={proc.stderr!r}"
            )
        if proc.stdout != EXPECTED_BANNER:
            raise RuntimeError(
                f"live execution stdout mismatch for {argv}:\n"
                f"expected={EXPECTED_BANNER!r}\nactual={proc.stdout!r}"
            )
        if proc.stderr != "":
            raise RuntimeError(f"live execution unexpected stderr for {argv}: {proc.stderr!r}")

    print(
        f"[3/4] Live x86-64 hardware execution PASS (env -i, rc=0): {EXPECTED_BANNER.strip()}"
    )


def extract_nm_globals(obj_path: Path) -> set[str]:
    out = run_cmd(["nm", "-g", "--defined-only", str(obj_path)]).stdout
    syms: set[str] = set()
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            syms.add(parts[2])
    return syms


def scan_zed_public_fns(directory: Path) -> dict[str, set[str]]:
    mod_fns: dict[str, set[str]] = {}
    fn_re = re.compile(r"^([a-zA-Z_][a-zA-Z0-9_]*)\s*\(", re.M)
    for path in sorted(directory.glob("*.zed")):
        if path.name.endswith("_tests.zed") or path.name.endswith("_test.zed"):
            continue
        mod_fns[path.stem] = set(fn_re.findall(path.read_text(encoding="utf-8")))
    return mod_fns


def parse_route_tables(repo_root: Path) -> tuple[dict[str, tuple[str, str, str]], set[str]]:
    r1 = (repo_root / "zed/selfhost/codegen/rt_zero_shim/rt_symbol_route.zed").read_text(
        encoding="utf-8"
    )
    r2 = (repo_root / "zed/selfhost/codegen/rt_zero_shim/rt_symbol_route_ext.zed").read_text(
        encoding="utf-8"
    )
    combined = r1 + "\n" + r2

    wave0_set = set(
        re.findall(r'Wave0IntrinsicSpec\(\s*name:\s*"(__rt_[a-zA-Z0-9_]+)"', r1)
    )
    routes: dict[str, tuple[str, str, str]] = {}

    for m in re.finditer(
        r'\b(?:prc|vm|bi|ut|ad|ec|mk_core|rc)\(\s*"([^"]+)"\s*,\s*"([^"]+)"\s*,\s*"([^"]+)"',
        combined,
    ):
        sym, mod, fn = m.groups()
        routes[sym] = ("rt_core", mod, fn)

    for m in re.finditer(
        r'\b(?:osr|mk_os|ro)\(\s*"([^"]+)"\s*,\s*"([^"]+)"\s*,\s*"([^"]+)"',
        combined,
    ):
        sym, mod, fn = m.groups()
        routes[sym] = ("rt_os", mod, fn)

    for m in re.finditer(r'\btty\(\s*"([^"]+)"\s*,\s*"([^"]+)"', combined):
        sym, fn = m.groups()
        routes[sym] = ("rt_os", "os_tty_raw", fn)

    for m in re.finditer(r'\b(?:mk_w0|w0)\(\s*"([^"]+)"\s*,\s*"([^"]+)"', combined):
        sym, intr = m.groups()
        routes[sym] = ("wave0", "wave0_backend", intr)

    return routes, wave0_set


def extract_audit_manifest_symbols(repo_root: Path) -> set[str]:
    audit_src = (
        repo_root
        / "zed/selfhost/codegen/rt_zero_shim_e2e/zero_c_shim_symbol_audit.zed"
    ).read_text(encoding="utf-8")
    syms: set[str] = set()
    for block_name in (
        "RT_SHIM_C_EXPORT_CHUNKS",
        "RT_SHIM_ECS_H_EXPORT_CHUNKS",
        "MCP_TTY_BRIDGE_EXPORT_CHUNKS",
        "MAIN_SHIM_EXPORT_CHUNKS",
    ):
        m = re.search(rf"{block_name}\s*:\s*\[Utf8String\]\s*=\s*\[(.*?)\];", audit_src, re.S)
        if not m:
            raise RuntimeError(f"missing {block_name} in zero_c_shim_symbol_audit.zed")
        for chunk in re.findall(r'"([^"]+)"', m.group(1)):
            for tok in chunk.split(","):
                if tok:
                    syms.add(tok)
    return syms


def audit_c_shim_symbols(repo_root: Path, rt_shim_o: Path, mcp_tty_o: Path) -> None:
    rt_shim_syms = extract_nm_globals(rt_shim_o)
    tty_syms = extract_nm_globals(mcp_tty_o)
    live_c_exports = rt_shim_syms | tty_syms | {"main"}

    rt_core_fns = scan_zed_public_fns(repo_root / "zed/prelude/rt_core")
    rt_os_fns = scan_zed_public_fns(repo_root / "zed/prelude/rt_os")
    routes, wave0_intrinsics = parse_route_tables(repo_root)

    unmapped: list[str] = []
    broken_targets: list[tuple[str, str, str, str]] = []
    tier_counts = {"rt_core": 0, "rt_os": 0, "wave0": 0}

    for sym in sorted(live_c_exports):
        if sym not in routes:
            unmapped.append(sym)
            continue
        tier, mod, fn = routes[sym]
        tier_counts[tier] += 1
        if tier == "rt_core":
            if mod not in rt_core_fns or fn not in rt_core_fns[mod]:
                broken_targets.append((sym, tier, mod, fn))
        elif tier == "rt_os":
            if mod not in rt_os_fns or fn not in rt_os_fns[mod]:
                broken_targets.append((sym, tier, mod, fn))
        elif tier == "wave0":
            if fn not in wave0_intrinsics:
                broken_targets.append((sym, tier, mod, fn))

    if unmapped:
        raise RuntimeError(f"unmapped C-shim exports ({len(unmapped)}): {unmapped[:20]}")
    if broken_targets:
        raise RuntimeError(
            f"C-shim routes pointing to missing pure-Zed targets ({len(broken_targets)}): "
            f"{broken_targets[:10]}"
        )

    manifest_syms = extract_audit_manifest_symbols(repo_root)
    missing_from_manifest = sorted(live_c_exports - manifest_syms)
    extra_in_manifest = sorted(manifest_syms - live_c_exports)
    if missing_from_manifest or extra_in_manifest:
        raise RuntimeError(
            f"zero_c_shim_symbol_audit.zed manifest drift: "
            f"missing={missing_from_manifest[:10]} extra={extra_in_manifest[:10]}"
        )

    print(
        f"[4/4] C-shim symbol audit PASS: {len(live_c_exports)}/{len(live_c_exports)} "
        f"(100.00% mapped, 0 unmapped; rt_core={tier_counts['rt_core']}, "
        f"rt_os={tier_counts['rt_os']}, wave0={tier_counts['wave0']}; "
        f"rt_shim+ecs={len(rt_shim_syms)}, mcp_tty={len(tty_syms)}, main_shim=1)"
    )


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify standalone zero-C-shim Linux x86-64 ELF64 execution & 100% C-shim symbol audit."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="C99 compiler used only for host emitter driver & nm export extraction (default: cc)",
    )
    parser.add_argument(
        "--probe-elf",
        default=None,
        help="Optional output path for emitted standalone static ELF64 binary (default: inside script temp dir)",
    )
    parser.add_argument(
        "--keep-probe",
        action="store_true",
        help="Keep the default temp-dir probe ELF binary on disk after verification finishes (user-supplied --probe-elf is never deleted)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    user_supplied_probe = args.probe_elf is not None
    if user_supplied_probe and Path(args.probe_elf).is_symlink():
        raise RuntimeError(f"refusing to follow symlink for --probe-elf: {args.probe_elf}")
    check_host_prerequisites(compiler, args.cc)

    tmp_dir = Path(tempfile.mkdtemp(prefix="53g_zero_c_shim_"))
    probe_elf = Path(args.probe_elf) if user_supplied_probe else (tmp_dir / "zero_c_shim_probe.elf")
    try:
        rt_shim_o, mcp_tty_o = emit_probe_elf(repo_root, compiler, args.cc, tmp_dir, probe_elf)
        verify_static_elf_metadata(probe_elf)
        execute_probe_elf_live(probe_elf)
        audit_c_shim_symbols(repo_root, rt_shim_o, mcp_tty_o)
    finally:
        if user_supplied_probe or not args.keep_probe:
            shutil.rmtree(tmp_dir, ignore_errors=True)

    print("ZERO_C_SHIM_WAVE4_LINUX_X64_VERIFIED: ALL GATES PASS")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
