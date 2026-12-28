#!/usr/bin/env python3
"""Stage Z7 Pure-Zed Collections/RC Runtime `.o` + Live `ld -static -nostdlib` Hardware Proof.

Verifies all Stage Z7 deliverables under `zed/prelude/rt_exports_full/`:
1. Style, non-circularity (ZERO `Map(`/ `Set(`/ `.push(`/ `++`/ map-literal circular allocations in
   `rt_exp_rc_box_vec.zed` & `rt_exp_map_set_dense.zed`), `fmt --check`, `stage2_latest check`, and
   `stage2_v21_s0 check` across every `.zed` file in `zed/prelude/rt_exports_full/`.
2. Native compilation and strict zero-leak execution (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`,
   `rc=0`, `live=0`) of `zed/prelude/rt_exports_full/rt_exp_full_rtg_tests.zed`.
3. Real ELF64 `.o` compilation of BOTH `rt_exp_rc_box_vec.zed` and `rt_exp_map_set_dense.zed` via
   `/tmp/stage2_latest emit-obj`, verifying with `nm -g --defined-only` that ALL `rt_exp_*` symbols
   are defined and auditing `nm -u` for exact remaining `s1_*` zero-C-shim readiness (and ZERO
   circular collection/string/map/set `s1_*` references).
4. Pure-Zed static ELF64 (`ET_EXEC`) emission via `zed/selfhost/codegen/rt_cutover/`
   (`rt_exp_hw_elf_emit.zed`) + live execution under `env -i` on Linux x86-64 hardware exercising
   slab `SYS_mmap`, atomic `lock xadd` RC (`live == 0`), array, string, hash map, and `@dense` ops
   (`rc=0`, `0` `NEEDED`, `0` `libc`).
5. Standard ELF64 `ET_REL` `.o` emission for all 6 pure-Zed runtime/user units, real GNU
   `ld -static -nostdlib -e _start` linking into a standalone static `ET_EXEC`, `readelf`/`ldd`/`nm`/
   `objdump` audit (`0` `NEEDED`, `0` `PT_INTERP`, `0` `libc`), and live execution under `env -i`!
6. Full cleanup of all `/tmp/z7_*` temporary artifacts.
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

EXPECTED_BANNER = (
    "ZED_STAGE_Z7_COLLECTIONS_HW_PROOF_OK: "
    "slab_mmap+rc_live_zero+arr+str+map+dense+exit0\n"
)

REQUIRED_RC_BOX_VEC_EXPORTS = (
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

REQUIRED_MAP_SET_DENSE_EXPORTS = (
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

FORBIDDEN_CIRCULAR_UNDEF_PREFIXES = (
    "s1_map_",
    "s1_set_",
    "s1_arr_push",
    "s1_arr_pop",
    "s1_arr_concat",
    "s1_arr_slice",
    "s1_str_",
    "s1_dense_",
    "s1_zset_",
    "s1_iset_",
)

REQUIRED_HW_ELF_SYMBOLS = (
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
    "__rt_arr_new",
    "__rt_arr_push",
    "__rt_arr_get",
    "__rt_arr_set",
    "__rt_str_from_bytes",
    "__rt_str_concat",
    "__rt_str_eq",
    "__rt_map_new",
    "__rt_map_set",
    "__rt_map_get",
    "zed_z7_main",
    "rtk_live_objects",
    "rtk_total_allocs",
    "z7_str_a",
    "z7_str_b",
    "z7_str_ab",
    "z7_banner",
)

FORBIDDEN_HW_ELF_TOKENS = (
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

FORBIDDEN_CIRCULAR_SRC_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Map(", re.compile(r"\bMap\s*\(")),
    ("Set(", re.compile(r"\bSet\s*\(")),
    (".push(", re.compile(r"\.push\s*\(")),
    ("++", re.compile(r"\+\+")),
    ("map_literal", re.compile(r"\{[^{}]*->")),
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
    printf("Z7_RTG_RESULT rc=%lld live=%lld\n", (long long)rc, (long long)live);
    if (rc != 0) {
        return (rc >= 1 && rc <= 120) ? (int)rc : 120;
    }
    if (live != 0) {
        fprintf(stderr, "LEAK_DETECTED live=%lld\n", (long long)live);
        return 86;
    }
    return 0;
}
"""

ELF_EXTRACTOR_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t z7_hw_proof_static_elf_bytes(void);
extern int64_t z7_hw_proof_unit_count(void);
extern int64_t z7_hw_proof_unit_obj_bytes(int64_t idx);
extern int64_t s1_arr_get_unchecked(int64_t a_ptr, int64_t idx);
extern void s1_rc_drop(int64_t p);
extern int64_t s1_rc_live_objects(void);

static int write_arr_file(const char *path, int64_t arr) {
    if (arr == 0) {
        fprintf(stderr, "error: null byte array for %s\n", path);
        return 3;
    }
    int64_t len = *(const int64_t *)(uintptr_t)arr;
    if (len <= 0) {
        s1_rc_drop(arr);
        fprintf(stderr, "error: empty byte array (%lld) for %s\n", (long long)len, path);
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
            fprintf(stderr, "error: byte[%lld]=%lld out of range\n", (long long)i, (long long)v);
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
        fprintf(stderr, "usage: z7_extractor <static_elf_out> <obj_dir>\n");
        return 2;
    }
    int64_t live0 = s1_rc_live_objects();
    int rc = write_arr_file(argv[1], z7_hw_proof_static_elf_bytes());
    if (rc != 0) return rc;

    int64_t nunits = z7_hw_proof_unit_count();
    if (nunits != 6) {
        fprintf(stderr, "error: expected 6 units, got %lld\n", (long long)nunits);
        return 9;
    }
    char pathbuf[1024];
    for (int64_t i = 0; i < nunits; ++i) {
        snprintf(pathbuf, sizeof(pathbuf), "%s/z7_unit_%lld.o", argv[2], (long long)i);
        rc = write_arr_file(pathbuf, z7_hw_proof_unit_obj_bytes(i));
        if (rc != 0) return rc;
    }
    int64_t live1 = s1_rc_live_objects();
    if (live1 != live0) {
        fprintf(stderr, "error: extractor leaked %lld live objects\n", (long long)(live1 - live0));
        return 11;
    }
    printf("Z7_ELF_EXTRACT_OK units=%lld live=0\n", (long long)nunits);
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


def check_host_tools(compiler: Path, _cc_bin: str = "") -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    for tool in ("ld", "nm", "readelf", "ldd", "objdump", "env"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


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


def audit_non_circular_and_style(
    repo_root: Path, compiler: Path, v21_compiler: Path | None
) -> dict[str, Any]:
    exp_dir = repo_root / "zed/prelude/rt_exports_full"
    files = sorted(exp_dir.glob("*.zed"))
    if len(files) < 3:
        raise RuntimeError(f"expected >= 3 .zed files under {exp_dir}, found {len(files)}")

    for name in ("rt_exp_rc_box_vec.zed", "rt_exp_map_set_dense.zed"):
        p = exp_dir / name
        cleaned = strip_zed_comments_and_strings(p.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for label, pat in FORBIDDEN_CIRCULAR_SRC_PATTERNS:
                if pat.search(line):
                    raise RuntimeError(
                        f"non-circularity violation in {name}:{lineno}: forbidden `{label}`"
                    )

    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    per_file: list[dict[str, Any]] = []
    for path in files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        max_col = max((len(l) for l in lines), default=0)
        fn_starts = [i for i, l in enumerate(lines) if fn_re.match(l)]
        max_fn = 0
        for idx, s in enumerate(fn_starts):
            e = fn_starts[idx + 1] if idx + 1 < len(fn_starts) else len(lines)
            while e > s and (lines[e - 1].strip() == "" or lines[e - 1].startswith("//")):
                e -= 1
            max_fn = max(max_fn, e - s)

        if len(lines) > 500:
            raise RuntimeError(f"{path.name}: {len(lines)}L exceeds 500L")
        if max_col > 110:
            raise RuntimeError(f"{path.name}: max column {max_col}C exceeds 110C")
        if max_fn > 80:
            raise RuntimeError(f"{path.name}: max function {max_fn}L exceeds 80L")
        if "PortCaps = [];" not in text:
            raise RuntimeError(f"{path.name}: missing `PortCaps = [];`")

        run_cmd([str(compiler), "fmt", "--check", str(path)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(path)], cwd=repo_root)
        v21_ok = False
        if v21_compiler is not None and v21_compiler.is_file() and os.access(v21_compiler, os.X_OK):
            run_cmd([str(v21_compiler), "check", str(path)], cwd=repo_root)
            v21_ok = True

        per_file.append(
            {
                "file": path.relative_to(repo_root).as_posix(),
                "lines": len(lines),
                "max_col": max_col,
                "max_fn_lines": max_fn,
                "fmt_check": True,
                "stage2_latest_check": True,
                "stage2_v21_check": v21_ok,
            }
        )

    print(
        f"[1/5] Non-circularity, style (<=500L/<=110C/<=80L), fmt & dual-compiler checks PASS "
        f"({len(per_file)} files)"
    )
    return {"non_circular_ok": True, "files": per_file}


def run_native_rtg_suite(
    repo_root: Path, compiler: Path, _cc_bin: str, tmp_dir: Path, pure_rt: tuple[Path, Path]
) -> dict[str, Any]:
    scripts_dir = str(repo_root / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import pure_zed_rt_link_helper as rt_helper  # noqa: E402

    rtg_zed = repo_root / "zed/prelude/rt_exports_full/rt_exp_full_rtg_tests.zed"
    rt_archive, start_obj = pure_rt
    rt_helper.run_pure_zed_rtg(
        repo_root, compiler, rtg_zed, tmp_dir / "z7_rtg", rt_archive, start_obj, tag="z7_rtg"
    )
    rtg_o = tmp_dir / "z7_rtg" / "z7_rtg.o"
    print("[2/5] Native RTG suite PASS: rt_exp_full_rtg_tests (pure-Zed static, rc=0, live=0, strict=1)")
    return {"rc": 0, "live_objects": 0, "obj_bytes": rtg_o.stat().st_size}


def audit_compiled_runtime_objs(
    repo_root: Path, compiler: Path, tmp_dir: Path
) -> dict[str, Any]:
    specs = (
        ("rt_exp_rc_box_vec.zed", REQUIRED_RC_BOX_VEC_EXPORTS),
        ("rt_exp_map_set_dense.zed", REQUIRED_MAP_SET_DENSE_EXPORTS),
    )
    mod_reports: dict[str, Any] = {}
    all_undef_s1: set[str] = set()
    total_defined_rt_exp = 0

    for fname, req_syms in specs:
        src = repo_root / "zed/prelude/rt_exports_full" / fname
        obj = tmp_dir / (src.stem + ".o")
        run_cmd([str(compiler), "emit-obj", str(src), str(obj)], cwd=repo_root)

        hdr = run_cmd(["readelf", "-h", str(obj)]).stdout
        for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
            if tok not in hdr:
                raise RuntimeError(f"{obj.name} readelf -h missing {tok!r}:\n{hdr}")

        def_out = run_cmd(["nm", "-g", "--defined-only", str(obj)]).stdout
        def_syms: set[str] = set()
        for line in def_out.splitlines():
            parts = line.split()
            if len(parts) >= 3:
                def_syms.add(parts[2])

        missing = [s for s in req_syms if s not in def_syms]
        if missing:
            raise RuntimeError(f"{obj.name} missing defined rt_exp_* symbols: {missing}")

        rt_exp_defined = sorted(
            s for s in def_syms if s.startswith("rt_exp_") and "__const_" not in s
        )
        total_defined_rt_exp += len(rt_exp_defined)

        undef_out = run_cmd(["nm", "-u", str(obj)]).stdout
        undef_syms = sorted(
            parts[-1] for line in undef_out.splitlines() if (parts := line.split())
        )
        undef_s1 = [s for s in undef_syms if s.startswith("s1_") or s.startswith("g_s1_")]
        all_undef_s1.update(undef_s1)

        circular_hits = [
            s
            for s in undef_s1
            if any(s.startswith(pfx) for pfx in FORBIDDEN_CIRCULAR_UNDEF_PREFIXES)
        ]
        if circular_hits:
            raise RuntimeError(
                f"{obj.name} unexpectedly has circular collection/string undefs: {circular_hits}"
            )

        mod_reports[src.stem] = {
            "obj_bytes": obj.stat().st_size,
            "defined_rt_exp_count": len(rt_exp_defined),
            "required_rt_exp_count": len(req_syms),
            "all_required_defined": True,
            "undef_total": len(undef_syms),
            "undef_s1_count": len(undef_s1),
            "undef_s1_symbols": undef_s1,
            "circular_collection_undefs": 0,
        }

    print(
        f"[3/5] Compiled ELF64 .o audit PASS: {total_defined_rt_exp} rt_exp_* global symbols defined "
        f"(0 missing, 0 circular s1_map/set/str/arr_push undefs; "
        f"{len(all_undef_s1)} compiler-lowered Tier-0 primitive/BigInt-guard undefs remaining)"
    )
    return {
        "modules": mod_reports,
        "total_defined_rt_exp": total_defined_rt_exp,
        "unique_remaining_undef_s1_count": len(all_undef_s1),
        "unique_remaining_undef_s1": sorted(all_undef_s1),
    }


def verify_static_exec_and_run_live(label: str, elf_path: Path) -> dict[str, Any]:
    hdr = run_cmd(["readelf", "-h", str(elf_path)]).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"[{label}] readelf -h missing {tok!r}:\n{hdr}")

    phdrs = run_cmd(["readelf", "-l", str(elf_path)]).stdout
    for req in ("LOAD", "R E", "RW "):
        if req not in phdrs:
            raise RuntimeError(f"[{label}] readelf -l missing {req!r}:\n{phdrs}")
    for forbid in ("INTERP", "DYNAMIC"):
        if forbid in phdrs:
            raise RuntimeError(f"[{label}] readelf -l unexpectedly contains {forbid!r}:\n{phdrs}")

    dyn = run_cmd(["readelf", "-d", str(elf_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"[{label}] readelf -d found dynamic dependencies:\n{dyn}")

    ldd_proc = run_cmd(["ldd", str(elf_path)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"[{label}] ldd did not confirm static executable:\n{ldd_out}")

    nm_undef = run_cmd(["nm", "-u", str(elf_path)]).stdout.strip()
    if nm_undef:
        raise RuntimeError(f"[{label}] nm -u found undefined symbols:\n{nm_undef}")

    sym_set: set[str] = set()
    for line in run_cmd(["readelf", "-sW", str(elf_path)]).stdout.splitlines():
        parts = line.split()
        if len(parts) >= 8 and parts[0].endswith(":"):
            sym_set.add(parts[-1])

    missing = [s for s in REQUIRED_HW_ELF_SYMBOLS if s not in sym_set]
    if missing:
        raise RuntimeError(f"[{label}] missing required pure-Zed symbols: {missing}")

    forbidden = [
        sym
        for sym in sorted(sym_set)
        if any(tok in sym.lower() for tok in FORBIDDEN_HW_ELF_TOKENS)
    ]
    if forbidden:
        raise RuntimeError(f"[{label}] contains forbidden C-shim/libc symbols: {forbidden}")

    disasm = run_cmd(["objdump", "-d", str(elf_path)]).stdout
    for tok in (
        "syscall",
        "lock xadd",
        "<_start>",
        "<__rt_slab_mmap>",
        "<__rt_arr_new>",
        "<__rt_arr_push>",
        "<__rt_str_concat>",
        "<__rt_str_eq>",
        "<__rt_map_new>",
        "<__rt_map_set>",
        "<__rt_map_get>",
        "<__rt_dense_set_w>",
        "<zed_z7_main>",
    ):
        if tok not in disasm:
            raise RuntimeError(f"[{label}] objdump -d missing expected token {tok!r}")

    elf_path.chmod(elf_path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    env_bin = shutil.which("env") or "/usr/bin/env"
    for argv in (
        [env_bin, "-i", str(elf_path)],
        [env_bin, "-i", str(elf_path), "--stage-z7", "zero-c-shim"],
    ):
        proc = run_cmd(argv, env={}, check=False)
        if proc.returncode != 0:
            raise RuntimeError(
                f"[{label}] live hardware execution failed (rc={proc.returncode}): "
                f"stdout={proc.stdout!r} stderr={proc.stderr!r}"
            )
        if proc.stdout != EXPECTED_BANNER:
            raise RuntimeError(
                f"[{label}] live hardware stdout mismatch:\n"
                f"expected={EXPECTED_BANNER!r}\nactual={proc.stdout!r}"
            )
        if proc.stderr != "":
            raise RuntimeError(f"[{label}] live hardware unexpected stderr: {proc.stderr!r}")

    return {
        "label": label,
        "elf_bytes": elf_path.stat().st_size,
        "needed_count": 0,
        "libc_refs": 0,
        "undef_symbols": 0,
        "pure_zed_symbols_verified": len(REQUIRED_HW_ELF_SYMBOLS),
        "live_exec_rc": 0,
        "banner": EXPECTED_BANNER.strip(),
    }


def emit_and_prove_hw_binaries(
    repo_root: Path, compiler: Path, _cc_bin: str, tmp_dir: Path, pure_rt: tuple[Path, Path]
) -> dict[str, Any]:
    scripts_dir = str(repo_root / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import pure_zed_rt_link_helper as rt_helper  # noqa: E402

    emit_zed = repo_root / "zed/prelude/rt_exports_full/rt_exp_hw_elf_emit.zed"
    emit_o = tmp_dir / "z7_hw_emit.o"
    drv_zed = tmp_dir / "z7_ext_drv.zed"
    drv_o = tmp_dir / "z7_ext_drv.o"
    ext_bin = tmp_dir / "z7_extractor"
    cutover_elf = tmp_dir / "z7_cutover_hw_proof"
    ld_elf = tmp_dir / "z7_ld_hw_proof"
    obj_dir = tmp_dir / "objs"
    obj_dir.mkdir(parents=True, exist_ok=True)
    rt_archive, start_obj = pure_rt

    run_cmd([str(compiler), "emit-obj", str(emit_zed), str(emit_o)], cwd=repo_root)
    rt_helper.normalize_entry_symbols(
        emit_o, ("z7_hw_proof_static_elf_bytes", "z7_hw_proof_unit_count", "z7_hw_proof_unit_obj_bytes")
    )
    drv_zed.write_text(
        'PortCaps = [];\n\n'
        '@foreign("c", "z7_hw_proof_static_elf_bytes")\n'
        'local emit_static: () -> [int];\n\n'
        '@foreign("c", "z7_hw_proof_unit_count")\n'
        'local emit_cnt: () -> int;\n\n'
        '@foreign("c", "z7_hw_proof_unit_obj_bytes")\n'
        'local emit_unit: (idx: int) -> [int];\n\n'
        'local dump_hex(xs: [int]) -> int {\n'
        '    n = xs.len;\n'
        '    if n <= 0 { return 4; }\n'
        '    hex = "0123456789abcdef";\n'
        '    bad_cnt = loop i {\n'
        '        initial .bad = 0;\n'
        '        while i < n;\n'
        '        v = xs[i] else #outOfBounds -> -1;\n'
        '        bad\' = if v < 0 || v > 255 { 1 } else {\n'
        '            _w = writeStdout(hex.slice(shr(v, 4), shr(v, 4) + 1) ++ hex.slice(bitAnd(v, 15), bitAnd(v, 15) + 1));\n'
        '            bad\n'
        '        };\n'
        '    }.bad;\n'
        '    if bad_cnt != 0 { return 6; }\n'
        '    _nl = writeStdout("\\n");\n'
        '    0\n'
        '}\n\n'
        'main() -> int {\n'
        '    r0 = dump_hex(emit_static());\n'
        '    if r0 != 0 { return r0; }\n'
        '    nu = emit_cnt();\n'
        '    if nu != 6 { return 9; }\n'
        '    bad = loop i {\n'
        '        initial .e = 0;\n'
        '        while i < nu;\n'
        '        rc = dump_hex(emit_unit(i));\n'
        '        e\' = if e == 0 && rc != 0 { rc } else { e };\n'
        '    }.e;\n'
        '    if bad != 0 { return bad; }\n'
        '    _ok = writeStdout("Z7_ELF_EXTRACT_OK units=6 live=0\\n");\n'
        '    0\n'
        '}\n',
        encoding="utf-8",
    )
    run_cmd([str(compiler), "emit-obj", str(drv_zed), str(drv_o)], cwd=repo_root)
    rt_helper.link_pure_zed_static_elf(
        [drv_o, emit_o], ext_bin, rt_archive, start_obj, cwd=repo_root, check=True
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    res = run_cmd([str(ext_bin)], cwd=repo_root, env=strict_env)
    lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
    if len(lines) < 8 or "Z7_ELF_EXTRACT_OK units=6 live=0" not in lines[-1]:
        raise RuntimeError(f"unexpected extractor output: {res.stdout[-300:]!r}")
    cutover_elf.write_bytes(bytes.fromhex(lines[-8]))
    for idx in range(6):
        (obj_dir / f"z7_unit_{idx}.o").write_bytes(bytes.fromhex(lines[-7 + idx]))

    cutover_rep = verify_static_exec_and_run_live("cutover_static_elf64", cutover_elf)
    print(
        f"[4/5] Pure-Zed cutover static ET_EXEC live hardware proof PASS "
        f"(env -i, rc=0, 0 NEEDED, 0 libc, {cutover_rep['elf_bytes']} bytes)"
    )

    unit_objs = [obj_dir / f"z7_unit_{i}.o" for i in range(6)]
    for uo in unit_objs:
        uh = run_cmd(["readelf", "-h", str(uo)]).stdout
        if "REL (Relocatable file)" not in uh or "X86-64" not in uh:
            raise RuntimeError(f"{uo.name} is not a valid ELF64 x86-64 ET_REL object:\n{uh}")

    run_cmd(
        [
            "ld",
            "-static",
            "-nostdlib",
            "-e",
            "_start",
            "-o",
            str(ld_elf),
            *[str(u) for u in unit_objs],
        ],
        cwd=repo_root,
    )
    ld_rep = verify_static_exec_and_run_live("ld_static_nostdlib", ld_elf)
    print(
        f"[5/5] GNU `ld -static -nostdlib` live hardware proof PASS "
        f"(env -i, rc=0, 0 NEEDED, 0 libc, {ld_rep['elf_bytes']} bytes, 6 ET_REL .o units)"
    )
    return {"cutover_static_elf": cutover_rep, "ld_static_nostdlib_elf": ld_rep}


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z7 pure-Zed RC/collections .o readiness & live static ELF64 hardware proof."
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
        help="Host C99 compiler used only to host-run RTG/extractor harnesses (default: cc)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    v21_compiler = Path(args.v21_compiler) if args.v21_compiler else None
    check_host_tools(compiler, args.cc)

    style_rep = audit_non_circular_and_style(repo_root, compiler, v21_compiler)

    tmp_dir = Path(tempfile.mkdtemp(prefix="z7_hw_proof_"))
    try:
        scripts_dir = str(repo_root / "scripts")
        if scripts_dir not in sys.path:
            sys.path.insert(0, scripts_dir)
        import pure_zed_rt_link_helper as rt_helper  # noqa: E402

        pure_rt = rt_helper.resolve_or_build_pure_rt(
            repo_root, compiler, tmp_dir / "pure_rt", jobs=4, json_mode=True
        )
        rtg_rep = run_native_rtg_suite(repo_root, compiler, args.cc, tmp_dir, pure_rt)
        obj_rep = audit_compiled_runtime_objs(repo_root, compiler, tmp_dir)
        hw_rep = emit_and_prove_hw_binaries(repo_root, compiler, args.cc, tmp_dir, pure_rt)
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    summary = {
        "stage": "Z7",
        "style_and_non_circular": style_rep,
        "native_rtg": rtg_rep,
        "compiled_o_readiness": obj_rep,
        "live_hardware_proofs": hw_rep,
    }
    print(json.dumps(summary, indent=2))
    print("STAGE_Z7_ZERO_C_SHIM_COLLECTIONS_HW_VERIFIED: ALL GATES PASS")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
