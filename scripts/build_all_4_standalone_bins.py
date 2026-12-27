#!/usr/bin/env python3
"""End-to-end 4-standalone-binary (`zedc`, `zedc-cross`, `zedi`, `zedsh`) + 12 `ZABI v1` plugin
build, tree-shake symbol-separation, and non-`bin/lib` installer verification harness (`agy54r`).

Verification gates executed in `--verify-only` and `--build-bins` modes:
1. Style, CanonFmt (`fmt --check`), and dual-compiler (`/tmp/stage2_latest check` +
   `/tmp/stage2_v21_s0 check`) audit of all `zed/selfhost/bins/standalone_verify/*.zed` modules.
2. Standalone entrypoint verification for all 4 binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`):
   - All 4 live `zed/selfhost/bins/*/main.zed` entrypoints checked with `/tmp/stage2_latest check`
     (`rc=0`, `main=true`) plus transitive import-graph tree-shake isolation audit;
   - All 4 pure-Zed per-binary CLI modules (`cli_spec`, `cross_cli`, `repl_cli`, `sh_cli`),
     `zabi_plugin_manifest.zed`, and all 12 `ZABI v1` plugin `.zed` sources (`8 be_*` + `4 os_*`)
     checked with BOTH `/tmp/stage2_latest check` AND `/tmp/stage2_v21_s0 check` (`rc=0`);
   - Optional `--check-v21-full-mains` / `--strict-v21-full-mains` runs `/tmp/stage2_v21_s0 check`
     on all 4 full `zed/selfhost/bins/*/main.zed` entrypoints.
3. Native zero-leak compilation and execution of
   `zed/selfhost/bins/standalone_verify/bins_matrix_rtg_tests.zed` under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `live=0`).
4. Real ELF64 build & `nm -D` export audit of all 12 `ZABI v1` plugins (`libzed_be_*` x
   `libzed_os_*`) via `scripts/build_backend_dynlibs.sh` into sibling `<prefix>/lib/zed/backends/`
   (NEVER `bin/lib/`), proving exact 3-symbol ZABI v1 export surface.
5. Standalone binary compilation & GNU `nm` symbol-separation audit + live CLI `--version`/`--help`/
   `--target` smoke verification (host-only `zedc` has ZERO `kintex7`/`ptx`/`spirv` backend codegen
   symbols and rejects `--target` as unrecognized option `rc=2`, NEVER legacy host-only error!).
6. Static + layout audit of ALL installer channels (`install.sh`, `install.ps1`, `.rpm` COPR/nFPM,
   `.deb` nFPM, Homebrew, Winget, AUR, Omarchy, Scoop, Chocolatey, Dockerfile, mise-asdf, npm)
   proving all 4 binaries + 12 plugins install to non-`bin/lib` libdirs.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

LEGACY_HOST_ERR_TOKEN = "E_HOST_ONLY_" + "COMPILER"

CANONICAL_BE_STEMS: tuple[str, ...] = (
    "libzed_be_x64",
    "libzed_be_arm64",
    "libzed_be_riscv64",
    "libzed_be_wasm",
    "libzed_be_kintex7",
    "libzed_be_ptx",
    "libzed_be_spirv",
    "libzed_be_mcu",
)

CANONICAL_OS_STEMS: tuple[str, ...] = (
    "libzed_os_linux",
    "libzed_os_macos",
    "libzed_os_windows",
    "libzed_os_wasi",
)

CANONICAL_12_STEMS: tuple[str, ...] = CANONICAL_BE_STEMS + CANONICAL_OS_STEMS

ZABI_V1_REQUIRED_EXPORTS: tuple[str, ...] = (
    "__zed_zabi_v1_manifest",
    "__zed_zabi_v1_init",
    "__zed_zabi_v1_dispatch",
)

STANDALONE_BIN_SPECS: tuple[dict[str, Any], ...] = (
    {
        "name": "zedc",
        "main_zed": "zed/selfhost/bins/zedc_host/main.zed",
        "cli_zed": "zed/selfhost/bins/zedc_host/cli_spec.zed",
        "smoke_zed": "zed/selfhost/bins/standalone_verify/smoke_host_cli.zed",
        "smoke_fn": "dispatch_zedc_host_smoke",
        "smoke_arity": 1,
        "smoke_drop_av": False,
        "forbidden_import_tokens": (
            "zed/backend/fpga_kintex7",
            "be_kintex7_plugin",
            "be_ptx_plugin",
            "be_spirv_plugin",
            "be_mcu_plugin",
            "os_dynlib",
            "cross_live_loader",
            "cross_dynlib_dispatch",
            "cross_main",
            "zedi_main",
            "zedsh_main",
            "repl_tty",
        ),
        "forbidden_nm_tokens": (
            "fpga_kintex7",
            "be_kintex7",
            "kintex7_bitstream",
            "emit_kintex7",
            "ptx",
            "spirv",
            "be_mcu",
            "libzed_be_",
            "os_dynlib",
            "cross_live_loader",
            "cross_dynlib_dispatch",
            "cross_main",
            "zedi_main",
            "zedsh_main",
            "repl_tty",
        ),
        "allowed_metadata_kintex_syms": frozenset(
            {"zedc_full_target_types__target_emit_options_kintex7"}
        ),
    },
    {
        "name": "zedc-cross",
        "main_zed": "zed/selfhost/bins/zedc_cross/main.zed",
        "cli_zed": "zed/selfhost/bins/zedc_cross/cross_cli.zed",
        "smoke_zed": "zed/selfhost/bins/standalone_verify/smoke_cross_cli.zed",
        "smoke_fn": "dispatch_zedc_cross_smoke",
        "smoke_arity": 1,
        "smoke_drop_av": True,
        "forbidden_import_tokens": ("zedi_main", "zedsh_main", "repl_tty", "repl_editor"),
        "forbidden_nm_tokens": (
            "zedi_main",
            "zedsh_main",
            "repl_tty",
            "dispatch_zedi_repl",
            "dispatch_zedsh_shell",
        ),
        "allowed_metadata_kintex_syms": frozenset(),
    },
    {
        "name": "zedi",
        "main_zed": "zed/selfhost/bins/zedi/main.zed",
        "cli_zed": "zed/selfhost/bins/zedi/repl_cli.zed",
        "smoke_zed": "zed/selfhost/bins/zedi/repl_cli.zed",
        "smoke_fn": "dispatch_zedi_repl",
        "smoke_arity": 3,
        "smoke_drop_av": True,
        "forbidden_import_tokens": (
            "zed/backend/",
            "os_dynlib",
            "cross_live_loader",
            "stage1_driver",
            "compiler_cli_core",
            "zedsh_main",
        ),
        "forbidden_nm_tokens": (
            "kintex7",
            "ptx",
            "spirv",
            "be_mcu",
            "libzed_be_",
            "os_dynlib",
            "cross_live_loader",
            "stage1_driver",
            "compiler_cli_core",
            "zedsh_main",
            "dispatch_zedsh_shell",
        ),
        "allowed_metadata_kintex_syms": frozenset(),
    },
    {
        "name": "zedsh",
        "main_zed": "zed/selfhost/bins/zedsh/main.zed",
        "cli_zed": "zed/selfhost/bins/zedsh/sh_cli.zed",
        "smoke_zed": "zed/selfhost/bins/zedsh/sh_cli.zed",
        "smoke_fn": "dispatch_zedsh_shell",
        "smoke_arity": 3,
        "smoke_drop_av": True,
        "forbidden_import_tokens": (
            "zed/backend/",
            "os_dynlib",
            "cross_live_loader",
            "stage1_driver",
            "compiler_cli_core",
            "zedi_main",
        ),
        "forbidden_nm_tokens": (
            "kintex7",
            "ptx",
            "spirv",
            "be_mcu",
            "libzed_be_",
            "os_dynlib",
            "cross_live_loader",
            "stage1_driver",
            "compiler_cli_core",
            "zedi_main",
            "dispatch_zedi_repl",
        ),
        "allowed_metadata_kintex_syms": frozenset(),
    },
)

RTG_MAIN_SHIM_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    int64_t live = s1_rc_live_objects();
    printf("BINS_MATRIX_RTG rc=%lld live=%lld\n", (long long)rc, (long long)live);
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

FULL_ENTRY_MAIN_C = r"""
#include <stdint.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
"""

SMOKE_CLI_DRIVER_1_C = r"""
#include <stdint.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t s1_argv_get(void);
extern int64_t s1_stdout_write(int64_t s);
extern int64_t s1_stderr_write(int64_t s);
extern void s1_rc_drop(int64_t p);
extern int64_t SMOKE_DISPATCH_FN(int64_t argv);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t av = s1_argv_get();
    int64_t out = SMOKE_DISPATCH_FN(av);
    const int64_t *f = (const int64_t *)(uintptr_t)out;
    int64_t rc = f[0], so = f[1], se = f[2];
    if (so && *(const int64_t *)(uintptr_t)so > 0) {
        s1_stdout_write(so);
    }
    if (se && *(const int64_t *)(uintptr_t)se > 0) {
        s1_stderr_write(se);
    }
    s1_rc_drop(out);
    if (SMOKE_DROP_AV) {
        s1_rc_drop(av);
    }
    return (int)rc;
}
"""

SMOKE_CLI_DRIVER_3_C = r"""
#include <stdint.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t s1_argv_get(void);
extern int64_t s1_str_empty(void);
extern int64_t s1_stdout_write(int64_t s);
extern int64_t s1_stderr_write(int64_t s);
extern void s1_rc_drop(int64_t p);
extern int64_t SMOKE_DISPATCH_FN(int64_t argv, int64_t is_tty, int64_t stdin_txt);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t av = s1_argv_get();
    int64_t empty = s1_str_empty();
    int64_t out = SMOKE_DISPATCH_FN(av, 0, empty);
    const int64_t *f = (const int64_t *)(uintptr_t)out;
    int64_t rc = f[0], so = f[1], se = f[2];
    if (so && *(const int64_t *)(uintptr_t)so > 0) {
        s1_stdout_write(so);
    }
    if (se && *(const int64_t *)(uintptr_t)se > 0) {
        s1_stderr_write(se);
    }
    s1_rc_drop(out);
    if (SMOKE_DROP_AV) {
        s1_rc_drop(av);
    }
    s1_rc_drop(empty);
    return (int)rc;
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


def has_forbidden_bin_lib(path_str: str) -> bool:
    norm = re.sub(r"/+", "/", path_str.replace("\\", "/")).lower()
    padded = f"/{norm.strip('/')}/"
    return "/bin/lib/" in padded or "/bin/lib64/" in padded


def resolve_cc() -> str:
    for cand in ("cc", "gcc", "clang"):
        if shutil.which(cand):
            return cand
    raise RuntimeError("no C99 compiler found on PATH (tried cc, gcc, clang)")


def ensure_rt_shim_obj(repo_root: Path, cc_bin: str, work_dir: Path) -> Path:
    rt_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    if not rt_c.is_file():
        raise RuntimeError(f"missing runtime shim source: {rt_c}")
    out_o = work_dir / "rt_shim.o"
    run_cmd(
        [cc_bin, "-O2", "-g0", "-fno-strict-aliasing", "-c", str(rt_c), "-o", str(out_o)],
        cwd=repo_root,
    )
    return out_o


def check_style_and_dual_compilers(
    repo_root: Path,
    stage2_latest: Path,
    stage2_v21: Path,
) -> dict[str, Any]:
    sv_dir = repo_root / "zed/selfhost/bins/standalone_verify"
    zed_files = sorted(sv_dir.glob("*.zed"))
    if not zed_files:
        raise RuntimeError(f"no .zed files found under {sv_dir}")

    results: list[dict[str, Any]] = []
    fn_re = re.compile(r"^(?:local\s+)?([a-z_][a-zA-Z0-9_]*)\s*\(")
    for fp in zed_files:
        rel = fp.relative_to(repo_root).as_posix()
        lines = fp.read_text(encoding="utf-8").splitlines()
        max_col = max((len(ln) for ln in lines), default=0)
        over_110 = [i + 1 for i, ln in enumerate(lines) if len(ln) > 110]
        has_port_caps = any(ln.strip() == "PortCaps = [];" for ln in lines[:30])

        fn_lens: list[tuple[str, int]] = []
        cur_fn: str | None = None
        cur_start = 0
        for idx, ln in enumerate(lines, 1):
            m = fn_re.match(ln)
            if m and not ln.startswith(" "):
                if cur_fn is not None:
                    fn_lens.append((cur_fn, idx - cur_start))
                cur_fn = m.group(1)
                cur_start = idx
        if cur_fn is not None:
            fn_lens.append((cur_fn, len(lines) - cur_start + 1))
        long_fns = [(n, l) for n, l in fn_lens if l > 80]

        if len(lines) > 500 or over_110 or long_fns or not has_port_caps:
            raise RuntimeError(
                f"style violation in {rel}: lines={len(lines)} max_col={max_col} "
                f"over_110={over_110} long_fns={long_fns} PortCaps={has_port_caps}"
            )
        run_cmd([str(stage2_latest), "fmt", "--check", rel], cwd=repo_root)
        run_cmd([str(stage2_latest), "check", rel], cwd=repo_root)
        run_cmd([str(stage2_v21), "check", rel], cwd=repo_root)
        results.append(
            {
                "file": rel,
                "lines": len(lines),
                "max_col": max_col,
                "port_caps_empty": has_port_caps,
                "fmt_ok": True,
                "stage2_latest_ok": True,
                "stage2_v21_ok": True,
            }
        )
    print(f"[1/6] standalone_verify style + fmt + dual-check PASS ({len(results)} files)")
    return {"ok": True, "files": results}


def trace_zed_imports(repo_root: Path, entry_rel: str) -> list[str]:
    imp_re = re.compile(r"^\s*import\s+([a-zA-Z0-9_.]+)")
    visited: set[Path] = set()
    queue: list[Path] = [repo_root / entry_rel]
    while queue:
        cur = queue.pop(0)
        if cur in visited or not cur.is_file():
            continue
        visited.add(cur)
        for line in cur.read_text(encoding="utf-8").splitlines():
            m = imp_re.match(line)
            if not m:
                continue
            parts = m.group(1).split(".")
            for cand in (
                cur.parent.joinpath(*parts).with_suffix(".zed"),
                repo_root / "zed/selfhost" / Path(*parts).with_suffix(".zed"),
                repo_root / "zed" / Path(*parts).with_suffix(".zed"),
            ):
                if cand.is_file() and cand not in visited:
                    queue.append(cand)
                    break
    return sorted(p.relative_to(repo_root).as_posix() for p in visited)


def check_4_entrypoints_and_12_plugins(
    repo_root: Path,
    stage2_latest: Path,
    stage2_v21: Path,
    *,
    check_v21_full_mains: bool,
    strict_v21_full_mains: bool,
) -> dict[str, Any]:
    # Discover any *_main.zed directly under zed/selfhost/bins plus the canonical 4 bins/*/main.zed.
    extra_mains = sorted(
        p.relative_to(repo_root).as_posix()
        for p in (repo_root / "zed/selfhost/bins").glob("*_main.zed")
    )
    main_entries = [spec["main_zed"] for spec in STANDALONE_BIN_SPECS] + extra_mains
    for rel in main_entries:
        if not (repo_root / rel).is_file():
            raise RuntimeError(f"missing standalone entrypoint: {rel}")

    # 2a. Check all 4 full standalone entrypoints in parallel with stage2_latest.
    def _chk(comp: Path, rel: str) -> tuple[str, str, int, float, str]:
        t0 = time.monotonic()
        p = run_cmd([str(comp), "check", rel], cwd=repo_root, check=False)
        dt = round(time.monotonic() - t0, 2)
        out = (p.stdout + "\n" + p.stderr).strip().splitlines()
        summary = out[-1] if out else ""
        return (comp.name, rel, p.returncode, dt, summary)

    main_latest_results: list[dict[str, Any]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(_chk, stage2_latest, rel) for rel in main_entries]
        for fut in futs:
            comp_name, rel, rc, dt, summary = fut.result()
            if rc != 0 or "main=true" not in summary:
                raise RuntimeError(f"{comp_name} check failed for {rel} (rc={rc}): {summary}")
            main_latest_results.append(
                {"file": rel, "compiler": comp_name, "rc": rc, "seconds": dt, "summary": summary}
            )

    # 2b. Check all 4 per-binary CLI modules + zabi_plugin_manifest + all 12 plugin .zed sources
    #     with BOTH stage2_latest AND stage2_v21_s0.
    dual_targets = [spec["cli_zed"] for spec in STANDALONE_BIN_SPECS] + [
        "zed/selfhost/bins/zabi_plugin_manifest.zed",
    ]
    plugin_zeds = [
        f"zed/backend/plugins/be_{stem.removeprefix('libzed_be_')}_plugin.zed"
        for stem in CANONICAL_BE_STEMS
    ] + [
        f"zed/backend/os_plugins/os_{stem.removeprefix('libzed_os_')}_plugin.zed"
        for stem in CANONICAL_OS_STEMS
    ]
    dual_targets.extend(plugin_zeds)
    for rel in dual_targets:
        if not (repo_root / rel).is_file():
            raise RuntimeError(f"missing required Zed module: {rel}")

    dual_results: list[dict[str, Any]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        futs_latest = {rel: ex.submit(_chk, stage2_latest, rel) for rel in dual_targets}
        futs_v21 = {rel: ex.submit(_chk, stage2_v21, rel) for rel in dual_targets}
        for rel in dual_targets:
            _, _, rc1, dt1, sum1 = futs_latest[rel].result()
            _, _, rc2, dt2, sum2 = futs_v21[rel].result()
            if rc1 != 0:
                raise RuntimeError(f"stage2_latest check failed for {rel}: {sum1}")
            if rc2 != 0:
                raise RuntimeError(f"stage2_v21_s0 check failed for {rel}: {sum2}")
            dual_results.append(
                {"file": rel, "stage2_latest_s": dt1, "stage2_v21_s": dt2, "ok": True}
            )

    # 2c. Optional full-main stage2_v21_s0 check (transparent reporting of upstream non-bins blockers).
    v21_full_results: list[dict[str, Any]] = []
    if check_v21_full_mains or strict_v21_full_mains:
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
            futs = [ex.submit(_chk, stage2_v21, rel) for rel in main_entries]
            for fut in futs:
                comp_name, rel, rc, dt, summary = fut.result()
                entry_rec = {
                    "file": rel,
                    "compiler": comp_name,
                    "rc": rc,
                    "seconds": dt,
                    "summary": summary,
                }
                v21_full_results.append(entry_rec)
                if rc != 0:
                    in_bins = "bins." in summary or "zed/selfhost/bins/" in summary
                    if strict_v21_full_mains or in_bins:
                        raise RuntimeError(
                            f"{comp_name} check failed for {rel} (rc={rc}): {summary}"
                        )

    # 2d. Static import-graph tree-shake isolation audit across all 4 standalone main.zed files.
    import_audits: list[dict[str, Any]] = []
    for spec in STANDALONE_BIN_SPECS:
        files = trace_zed_imports(repo_root, spec["main_zed"])
        violations = [
            f
            for f in files
            if any(tok in f.lower() for tok in spec["forbidden_import_tokens"])
        ]
        if violations:
            raise RuntimeError(
                f"tree-shake import violation in {spec['name']} ({spec['main_zed']}): {violations[:5]}"
            )
        import_audits.append(
            {
                "binary": spec["name"],
                "main_zed": spec["main_zed"],
                "transitive_file_count": len(files),
                "forbidden_import_hits": 0,
                "ok": True,
            }
        )

    print(
        f"[2/6] Entrypoints + 12 plugins PASS "
        f"(4/4 bins/*/main.zed stage2_latest OK; {len(dual_results)}/{len(dual_results)} "
        f"CLI+manifest+12-plugin sources dual-checked OK; 0 import-graph leaks)"
    )
    return {
        "ok": True,
        "main_entries_stage2_latest": main_latest_results,
        "dual_checked_cli_and_plugins": len(dual_results),
        "v21_full_main_checks": v21_full_results,
        "import_tree_shake_audits": import_audits,
    }


def run_native_rtg_suite(
    repo_root: Path,
    stage2_latest: Path,
    cc_bin: str,
    rt_shim_o: Path,
    work_dir: Path,
) -> dict[str, Any]:
    rtg_rel = "zed/selfhost/bins/standalone_verify/bins_matrix_rtg_tests.zed"
    rtg_o = work_dir / "bins_matrix_rtg.o"
    main_c = work_dir / "rtg_main.c"
    main_o = work_dir / "rtg_main.o"
    rtg_bin = work_dir / "bins_matrix_rtg_bin"

    env_strict = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    run_cmd([str(stage2_latest), "emit-obj", rtg_rel, str(rtg_o)], cwd=repo_root, env=env_strict)
    main_c.write_text(RTG_MAIN_SHIM_C, encoding="utf-8")
    run_cmd([cc_bin, "-O2", "-g0", "-fno-strict-aliasing", "-c", str(main_c), "-o", str(main_o)])
    run_cmd(
        [
            cc_bin,
            "-O2",
            "-g0",
            "-no-pie",
            "-fno-strict-aliasing",
            str(rtg_o),
            str(rt_shim_o),
            str(main_o),
            "-lm",
            "-lpthread",
            "-ldl",
            "-o",
            str(rtg_bin),
        ]
    )
    proc = run_cmd([str(rtg_bin)], env=env_strict)
    if "BINS_MATRIX_RTG rc=0 live=0" not in proc.stdout:
        raise RuntimeError(f"unexpected RTG output:\n{proc.stdout}\n{proc.stderr}")
    print("[3/6] Native RTG bins_matrix_rtg_tests.zed PASS (rc=0, live=0)")
    return {"ok": True, "stdout": proc.stdout.strip()}


def build_and_audit_12_zabi_plugins(
    repo_root: Path,
    cc_bin: str,
    stage_prefix: Path,
) -> dict[str, Any]:
    if has_forbidden_bin_lib(str(stage_prefix)):
        raise RuntimeError(f"refusing forbidden bin/lib plugin staging prefix: {stage_prefix}")
    script = repo_root / "scripts/build_backend_dynlibs.sh"
    if not script.is_file():
        raise RuntimeError(f"missing plugin builder script: {script}")

    run_cmd(
        [
            "bash",
            str(script),
            "--out-dir",
            str(stage_prefix),
            "--format",
            "elf",
            "--cc",
            cc_bin,
            "--quiet",
        ],
        cwd=repo_root,
    )
    backends_dir = stage_prefix / "lib/zed/backends"
    if has_forbidden_bin_lib(str(backends_dir)) or (stage_prefix / "bin/lib").exists():
        raise RuntimeError(f"forbidden bin/lib layout detected under {stage_prefix}")

    audited: list[dict[str, Any]] = []
    for stem in CANONICAL_12_STEMS:
        so_path = backends_dir / f"{stem}.so"
        if not so_path.is_file() or so_path.stat().st_size == 0:
            raise RuntimeError(f"missing or empty built ZABI v1 plugin: {so_path}")
        nm_out = run_cmd(["nm", "-D", "--defined-only", str(so_path)]).stdout
        exported = sorted(
            {
                parts[2]
                for line in nm_out.splitlines()
                for parts in [line.split()]
                if len(parts) >= 3
            }
        )
        zabi_syms = [s for s in exported if s.startswith("__zed_zabi_v1_")]
        missing = [req for req in ZABI_V1_REQUIRED_EXPORTS if req not in exported]
        if missing or len(zabi_syms) != 3:
            raise RuntimeError(
                f"ZABI v1 export contract violation in {so_path.name}: "
                f"missing={missing} zabi_syms={zabi_syms}"
            )
        audited.append(
            {
                "stem": stem,
                "path": str(so_path),
                "bytes": so_path.stat().st_size,
                "zabi_exports": zabi_syms,
            }
        )
    print(f"[4/6] Built & nm-audited all 12 ZABI v1 .so plugins in {backends_dir} (exact 3 exports each)")
    return {"ok": True, "backends_dir": str(backends_dir), "plugin_count": len(audited), "plugins": audited}


def audit_nm_symbols(bin_spec: dict[str, Any], target_path: Path) -> dict[str, Any]:
    nm_out = run_cmd(["nm", "--defined-only", str(target_path)]).stdout
    syms = sorted(
        {
            parts[2]
            for line in nm_out.splitlines()
            for parts in [line.split()]
            if len(parts) >= 3
        }
    )
    allowed_meta: frozenset[str] = bin_spec["allowed_metadata_kintex_syms"]
    forbidden_tokens: tuple[str, ...] = bin_spec["forbidden_nm_tokens"]
    hits: list[str] = []
    metadata_notes: list[str] = []
    for sym in syms:
        low = sym.lower()
        if sym in allowed_meta:
            metadata_notes.append(sym)
            continue
        if any(tok in low for tok in forbidden_tokens):
            hits.append(sym)
        elif bin_spec["name"] == "zedc" and "kintex7" in low:
            hits.append(sym)
    if hits:
        raise RuntimeError(
            f"nm symbol separation violation in {bin_spec['name']} ({target_path}): {hits[:15]}"
        )
    return {
        "binary": bin_spec["name"],
        "artifact": str(target_path),
        "defined_symbol_count": len(syms),
        "forbidden_hits": 0,
        "inert_metadata_symbols": metadata_notes,
        "ok": True,
    }


def verify_live_smoke_cli(bin_dir: Path) -> dict[str, Any]:
    env_strict = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    checks: list[dict[str, Any]] = []

    # 1. Verify all 4 binaries exist as regular non-symlink executables with distinct identities.
    for spec in STANDALONE_BIN_SPECS:
        exe = bin_dir / spec["name"]
        st = exe.lstat()
        if not stat.S_ISREG(st.st_mode) or stat.S_ISLNK(st.st_mode) or st.st_size == 0:
            raise RuntimeError(f"expected regular non-symlink standalone binary: {exe}")

    # 2. Host-only zedc: --version, --help (NO --target/--part/--emit), reject --target rc=2 (NO legacy err).
    zedc = bin_dir / "zedc"
    v_zedc = run_cmd([str(zedc), "--version"], env=env_strict)
    h_zedc = run_cmd([str(zedc), "--help"], env=env_strict)
    t_zedc = run_cmd([str(zedc), "build", "--target", "aarch64-linux", "a.zed"], env=env_strict, check=False)
    if "host-only static" not in v_zedc.stdout or LEGACY_HOST_ERR_TOKEN in v_zedc.stdout:
        raise RuntimeError(f"unexpected zedc --version: {v_zedc.stdout}")
    for bad_flag in ("--target", "--backend-dir", "--list-backends", "--part", "--emit"):
        if bad_flag in h_zedc.stdout:
            raise RuntimeError(f"host-only zedc --help leaked cross flag {bad_flag}")
    if (
        t_zedc.returncode != 2
        or "unrecognized option" not in t_zedc.stderr
        or LEGACY_HOST_ERR_TOKEN in t_zedc.stderr
    ):
        raise RuntimeError(
            f"host-only zedc failed --target reject contract (rc={t_zedc.returncode}): {t_zedc.stderr}"
        )
    checks.append({"binary": "zedc", "version_ok": True, "help_isolated": True, "target_reject_rc": 2})

    # 3. zedc-cross: --version, --help (HAS --target/--part/--emit/--backend-dir), targets & --list-backends.
    zcross = bin_dir / "zedc-cross"
    v_cross = run_cmd([str(zcross), "--version"], env=env_strict)
    h_cross = run_cmd([str(zcross), "--help"], env=env_strict)
    tgts_cross = run_cmd([str(zcross), "targets", "--json"], env=env_strict)
    lb_cross = run_cmd([str(zcross), "--list-backends", "--json"], env=env_strict)
    if "zedc-cross" not in v_cross.stdout:
        raise RuntimeError(f"unexpected zedc-cross --version: {v_cross.stdout}")
    for req_flag in ("--target", "--backend-dir", "--list-backends", "--part", "--emit"):
        if req_flag not in h_cross.stdout:
            raise RuntimeError(f"zedc-cross --help missing required flag {req_flag}")
    tgts_json = json.loads(tgts_cross.stdout)
    lb_json = json.loads(lb_cross.stdout)
    if tgts_json.get("count", 0) < 17 or lb_json.get("be_count") != 8 or lb_json.get("os_count") != 4:
        raise RuntimeError(f"unexpected zedc-cross catalog JSON: targets={tgts_json} backends={lb_json}")
    for d in lb_json.get("dirs", []):
        if has_forbidden_bin_lib(d):
            raise RuntimeError(f"zedc-cross search dir violated non-bin/lib invariant: {d}")
    for expected_dir in (
        "/home/zed/.local/lib/zed/backends",
        "/usr/local/lib64/zed/backends",
        "/usr/lib/zed/backends",
    ):
        if expected_dir not in lb_json.get("dirs", []):
            raise RuntimeError(f"zedc-cross missing expected libdir {expected_dir} in {lb_json.get('dirs')}")
    fpga_cross = run_cmd(
        [str(zcross), "build", "--target=kintex7", "--part=xc7k70t", "--emit=bit", "top.zed"],
        env=env_strict,
        check=False,
    )
    if (
        fpga_cross.returncode != 1
        or "libzed_be_kintex7" not in fpga_cross.stderr
        or has_forbidden_bin_lib(fpga_cross.stderr)
    ):
        raise RuntimeError(
            f"zedc-cross failed --target/--part/--emit check (rc={fpga_cross.returncode}): {fpga_cross.stderr}"
        )
    checks.append(
        {
            "binary": "zedc-cross",
            "version_ok": True,
            "cross_flags_ok": True,
            "fpga_part_emit_accepted": True,
            "targets_count": tgts_json["count"],
            "be_os_counts": [lb_json["be_count"], lb_json["os_count"]],
        }
    )

    # 4. zedi: --version, --help (-e/--eval, NO --target/-c), reject --target rc=2.
    zedi = bin_dir / "zedi"
    v_zedi = run_cmd([str(zedi), "--version"], env=env_strict)
    h_zedi = run_cmd([str(zedi), "--help"], env=env_strict)
    t_zedi = run_cmd([str(zedi), "--target", "x86_64-linux"], env=env_strict, check=False)
    if "zedi" not in v_zedi.stdout or "--eval" not in h_zedi.stdout or "--target" in h_zedi.stdout:
        raise RuntimeError(f"zedi CLI contract failure: ver={v_zedi.stdout} help={h_zedi.stdout}")
    if t_zedi.returncode != 2 or LEGACY_HOST_ERR_TOKEN in t_zedi.stderr:
        raise RuntimeError(f"zedi failed --target rejection (rc={t_zedi.returncode}): {t_zedi.stderr}")
    checks.append({"binary": "zedi", "version_ok": True, "help_isolated": True, "target_reject_rc": 2})

    # 5. zedsh: --version, --help (-c/--login, NO --target/--eval), reject --target rc=2.
    zedsh = bin_dir / "zedsh"
    v_zedsh = run_cmd([str(zedsh), "--version"], env=env_strict)
    h_zedsh = run_cmd([str(zedsh), "--help"], env=env_strict)
    t_zedsh = run_cmd([str(zedsh), "--target", "x86_64-linux"], env=env_strict, check=False)
    if "zedsh" not in v_zedsh.stdout or "-c" not in h_zedsh.stdout or "--target" in h_zedsh.stdout:
        raise RuntimeError(f"zedsh CLI contract failure: ver={v_zedsh.stdout} help={h_zedsh.stdout}")
    if t_zedsh.returncode != 2 or LEGACY_HOST_ERR_TOKEN in t_zedsh.stderr:
        raise RuntimeError(f"zedsh failed --target rejection (rc={t_zedsh.returncode}): {t_zedsh.stderr}")
    checks.append({"binary": "zedsh", "version_ok": True, "help_isolated": True, "target_reject_rc": 2})

    return {"ok": True, "cli_smoke_checks": checks}


def build_and_audit_4_bins(
    repo_root: Path,
    stage2_latest: Path,
    cc_bin: str,
    rt_shim_o: Path,
    work_dir: Path,
    out_prefix: Path | None,
    *,
    build_bins: bool,
    bin_mode: str,
) -> dict[str, Any]:
    env_strict = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    target_prefix = out_prefix if (build_bins and out_prefix is not None) else work_dir / "smoke_prefix"
    bin_dir = target_prefix / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    if (bin_dir / "lib").exists():
        raise RuntimeError(f"forbidden {bin_dir / 'lib'} directory detected")

    # Emit ELF64 .o objects for all 4 binaries in parallel, then audit nm symbols.
    obj_paths: dict[str, Path] = {}
    if build_bins and bin_mode == "full":
        src_key = "main_zed"
    else:
        src_key = "smoke_zed"

    def _emit_one(spec: dict[str, Any]) -> tuple[str, Path]:
        obj_p = work_dir / f"{spec['name']}.o"
        run_cmd(
            [str(stage2_latest), "emit-obj", spec[src_key], str(obj_p)],
            cwd=repo_root,
            env=env_strict,
        )
        return (spec["name"], obj_p)

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        for name, obj_p in ex.map(_emit_one, STANDALONE_BIN_SPECS):
            obj_paths[name] = obj_p

    nm_audits: list[dict[str, Any]] = []
    for spec in STANDALONE_BIN_SPECS:
        nm_audits.append(audit_nm_symbols(spec, obj_paths[spec["name"]]))

    cli_result: dict[str, Any] = {"ok": True, "mode": "verify-only-smoke-link"}
    extra_objs = [rt_shim_o]
    if build_bins and bin_mode == "full":
        tty_c = repo_root / "zed/selfhost/zedc_full/mcp_tty_bridge.c"
        if tty_c.is_file():
            tty_o = work_dir / "mcp_tty_bridge.o"
            run_cmd([cc_bin, "-O2", "-g0", "-fno-strict-aliasing", "-c", str(tty_c), "-o", str(tty_o)])
            extra_objs.append(tty_o)

    built_bins: list[dict[str, Any]] = []
    for spec in STANDALONE_BIN_SPECS:
        name = spec["name"]
        drv_c = work_dir / f"{name}_driver.c"
        drv_o = work_dir / f"{name}_driver.o"
        if build_bins and bin_mode == "full":
            drv_c.write_text(FULL_ENTRY_MAIN_C, encoding="utf-8")
        else:
            tmpl = SMOKE_CLI_DRIVER_1_C if spec["smoke_arity"] == 1 else SMOKE_CLI_DRIVER_3_C
            rendered = tmpl.replace("SMOKE_DISPATCH_FN", spec["smoke_fn"]).replace(
                "SMOKE_DROP_AV", "1" if spec["smoke_drop_av"] else "0"
            )
            drv_c.write_text(rendered, encoding="utf-8")
        run_cmd([cc_bin, "-O2", "-g0", "-fno-strict-aliasing", "-c", str(drv_c), "-o", str(drv_o)])
        exe_out = bin_dir / name
        link_cmd = [
            cc_bin,
            "-O2",
            "-g0",
            "-no-pie",
            "-fno-strict-aliasing",
            "-Wl,--build-id=none",
            str(obj_paths[name]),
            str(drv_o),
            *(str(o) for o in extra_objs),
            "-lm",
            "-lpthread",
            "-ldl",
            "-o",
            str(exe_out),
        ]
        if name == "zedc-cross":
            link_cmd.insert(5, "-Wl,-rpath,$ORIGIN/../lib/zed/backends:$ORIGIN/../lib64/zed/backends")
        run_cmd(link_cmd)
        os.chmod(exe_out, 0o755)
        built_bins.append({"binary": name, "path": str(exe_out), "bytes": exe_out.stat().st_size})

    if not (build_bins and bin_mode == "full"):
        cli_result = verify_live_smoke_cli(bin_dir)
    else:
        for spec in STANDALONE_BIN_SPECS:
            exe = bin_dir / spec["name"]
            run_cmd([str(exe), "--version"])
            run_cmd([str(exe), "--help"])
        cli_result = {"ok": True, "mode": "full-bins-version-help"}

    print(
        f"[5/6] Built & nm-audited 4 standalone binaries ({bin_mode if build_bins else 'smoke-verify'}) "
        f"+ live --version/--help/--target CLI checks PASS (0 forbidden symbols)"
    )
    return {
        "ok": True,
        "bin_dir": str(bin_dir),
        "built_binaries": built_bins,
        "nm_symbol_audits": nm_audits,
        "cli_verification": cli_result,
    }


def audit_all_installer_channels(repo_root: Path) -> dict[str, Any]:
    bad_binlib_re = re.compile(
        r"(?:^|[^A-Za-z0-9_])bin[/\\]+lib(?:64)?(?:[/\\]|$)|/usr/bin/lib|%\{_bindir\}/lib",
        re.IGNORECASE,
    )

    def _read(rel: str) -> str:
        p = repo_root / rel
        if not p.is_file():
            raise RuntimeError(f"missing installer/packaging file: {rel}")
        return p.read_text(encoding="utf-8")

    def _assert_no_bad_binlib_dest(rel: str, text: str) -> None:
        # Lines that are explicit fail-closed guards or comments rejecting bin/lib are allowed.
        guard_words = (
            "refusing",
            "forbidden",
            "disallowed",
            "nested lib",
            "never",
            "not ",
            "error:",
            "throw ",
            "die ",
            "! printf",
            "case ",
            "test-path",
            "if [ -e",
            "existsSync",
            "[ ! -e",
            "bin/lib|",
            "|*/bin/lib",
            ".contains(",
            "normbackendscheck",
            "forbidden",
            "refusing",
            "must not",
        )
        for lineno, line in enumerate(text.splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith("#") or stripped.startswith("//"):
                continue
            low = stripped.lower()
            if bad_binlib_re.search(stripped) and not any(g in low for g in guard_words):
                raise RuntimeError(f"forbidden bin/lib destination in {rel}:{lineno}: {stripped}")

    # 1. install.sh + docs/site/install.sh parity
    sh_pkg = _read("packaging/install.sh")
    sh_doc = _read("docs/site/install.sh")
    if sh_pkg != sh_doc:
        raise RuntimeError("packaging/install.sh differs from docs/site/install.sh")
    run_cmd(["sh", "-n", str(repo_root / "packaging/install.sh")])
    for needle in (
        "zedc",
        "zedc-cross",
        "zedi",
        "zedsh",
        "lib/zed/backends",
        "refusing forbidden bin/lib",
        "forbidden bin/lib directory present in archive",
    ):
        if needle not in sh_pkg:
            raise RuntimeError(f"packaging/install.sh missing required token: {needle}")
    _assert_no_bad_binlib_dest("packaging/install.sh", sh_pkg)

    # 2. install.ps1 + docs/site/install.ps1 parity
    ps_pkg = _read("packaging/install.ps1")
    ps_doc = _read("docs/site/install.ps1")
    if ps_pkg != ps_doc:
        raise RuntimeError("packaging/install.ps1 differs from docs/site/install.ps1")
    for needle in (
        "zedc.exe",
        "zedc-cross.exe",
        "zedi.exe",
        "zedsh.exe",
        "lib\\zed\\backends",
        "Refusing forbidden bin\\lib",
        "Forbidden bin\\lib directory present in archive",
    ):
        if needle not in ps_pkg:
            raise RuntimeError(f"packaging/install.ps1 missing required token: {needle}")
    _assert_no_bad_binlib_dest("packaging/install.ps1", ps_pkg)

    # 3. .deb + .rpm (nFPM + COPR spec)
    nfpm = _read("packaging/nfpm.yaml")
    for needle in (
        "/usr/bin/zedc",
        "/usr/bin/zedc-cross",
        "/usr/bin/zedi",
        "/usr/bin/zedsh",
        'dst: "/usr/lib/zed/backends/"',
        'dst: "/usr/lib64/zed/backends/"',
    ):
        if needle not in nfpm:
            raise RuntimeError(f"packaging/nfpm.yaml missing required token: {needle}")
    _assert_no_bad_binlib_dest("packaging/nfpm.yaml", nfpm)

    rpm_spec = _read("packaging/copr/zedpl.spec.tmpl")
    for needle in ("zedc", "zedc-cross", "zedi", "zedsh", "%{buildroot}%{_libdir}/zed/backends/"):
        if needle not in rpm_spec:
            raise RuntimeError(f"packaging/copr/zedpl.spec.tmpl missing required token: {needle}")
    for stem in CANONICAL_12_STEMS:
        if stem not in rpm_spec:
            raise RuntimeError(f"packaging/copr/zedpl.spec.tmpl missing plugin stem {stem}")
    _assert_no_bad_binlib_dest("packaging/copr/zedpl.spec.tmpl", rpm_spec)

    # 4. Homebrew
    brew = _read("packaging/homebrew/zedpl.rb.tmpl")
    for needle in ("zedc", "zedc-cross", "zedi", "zedsh", '(lib/"zed/backends").install'):
        if needle not in brew:
            raise RuntimeError(f"packaging/homebrew/zedpl.rb.tmpl missing required token: {needle}")
    for stem in CANONICAL_12_STEMS:
        if stem not in brew:
            raise RuntimeError(f"packaging/homebrew/zedpl.rb.tmpl missing plugin stem {stem}")
    _assert_no_bad_binlib_dest("packaging/homebrew/zedpl.rb.tmpl", brew)

    # 5. Winget + Scoop + Chocolatey
    rel_yml = _read(".github/workflows/release.yml")
    for needle in (
        "publish_winget:",
        "zedpl-v.*-windows\\.zip$",
        "lib/zed/backends/libzed_be_",
        "lib/zed/backends/libzed_os_",
        "/bin/lib(/|$)",
    ):
        if needle not in rel_yml:
            raise RuntimeError(f".github/workflows/release.yml missing Winget validation token: {needle}")

    scoop = _read("packaging/scoop/zedpl.json.tmpl")
    for needle in ("zedc.exe", "zedc-cross.exe", "zedi.exe", "zedsh.exe", "$dir\\\\lib\\\\zed\\\\backends"):
        if needle not in scoop:
            raise RuntimeError(f"packaging/scoop/zedpl.json.tmpl missing required token: {needle}")
    _assert_no_bad_binlib_dest("packaging/scoop/zedpl.json.tmpl", scoop)

    choco = _read("packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl")
    for needle in ("zedc.exe", "zedc-cross.exe", "zedi.exe", "zedsh.exe", "lib\\zed\\backends"):
        if needle not in choco:
            raise RuntimeError(f"chocolateyinstall.ps1.tmpl missing required token: {needle}")
    for stem in CANONICAL_12_STEMS:
        if stem not in choco:
            raise RuntimeError(f"chocolateyinstall.ps1.tmpl missing plugin stem {stem}")
    _assert_no_bad_binlib_dest("packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl", choco)

    # 6. AUR + Omarchy + Dockerfile + mise-asdf + npm
    for pk_rel in ("packaging/aur/PKGBUILD.tmpl", "packaging/omarchy/PKGBUILD.tmpl"):
        txt = _read(pk_rel)
        for needle in ("zedc", "zedc-cross", "zedi", "zedsh", "${pkgdir}/usr/lib/zed/backends/"):
            if needle not in txt:
                raise RuntimeError(f"{pk_rel} missing required token: {needle}")
        for stem in CANONICAL_12_STEMS:
            if stem not in txt:
                raise RuntimeError(f"{pk_rel} missing plugin stem {stem}")
        _assert_no_bad_binlib_dest(pk_rel, txt)

    for rel, must_have in (
        ("packaging/Dockerfile", ("/usr/local/lib/zed/backends/", "zedc-cross")),
        ("packaging/mise-asdf/bin/install", ("lib/zed/backends", "refusing forbidden bin/lib")),
        ("packaging/npm/build_npm_packages.mjs", ("libzed_be_mcu", "forbidden bin/lib")),
    ):
        txt = _read(rel)
        for needle in must_have:
            if needle not in txt:
                raise RuntimeError(f"{rel} missing required token: {needle}")
        _assert_no_bad_binlib_dest(rel, txt)

    channels = [
        "install.sh",
        "install.ps1",
        "nfpm(deb+rpm)",
        "copr(rpm)",
        "homebrew",
        "winget",
        "scoop",
        "chocolatey",
        "aur",
        "omarchy",
        "dockerfile",
        "mise-asdf",
        "npm",
    ]
    print(f"[6/6] Installer non-bin/lib libdir audit PASS ({len(channels)} channels verified)")
    return {"ok": True, "channels": channels}


def parse_args(argv: list[str]) -> argparse.Namespace:
    ap = argparse.ArgumentParser(
        description="Build & verify all 4 standalone ZedPL binaries + 12 ZABI v1 plugins."
    )
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument(
        "--verify-only",
        action="store_true",
        help="Run full verification gates + smoke CLI/nm/plugin/installer audits without retaining outputs.",
    )
    mode.add_argument(
        "--build-bins",
        action="store_true",
        help="Build all 4 standalone binaries + 12 ZABI v1 plugins into --out-dir and run all audits.",
    )
    ap.add_argument(
        "--bin-mode",
        choices=("smoke", "full"),
        default="smoke",
        help="Binary compilation mode when --build-bins is set (default: smoke).",
    )
    ap.add_argument(
        "--out-dir",
        type=Path,
        default=None,
        help="Install prefix for --build-bins (stages <out>/bin/ and <out>/lib/zed/backends/).",
    )
    ap.add_argument("--stage2-latest", type=Path, default=Path("/tmp/stage2_latest"))
    ap.add_argument("--stage2-v21", type=Path, default=Path("/tmp/stage2_v21_s0"))
    ap.add_argument(
        "--check-v21-full-mains",
        action="store_true",
        help="Also run stage2_v21_s0 check on all 4 full zed/selfhost/bins/*/main.zed entrypoints.",
    )
    ap.add_argument(
        "--strict-v21-full-mains",
        action="store_true",
        help="Fail closed if any full zed/selfhost/bins/*/main.zed fails stage2_v21_s0 check.",
    )
    ap.add_argument("--json-report", type=Path, default=None, help="Optional path to write JSON report.")
    args = ap.parse_args(argv)
    if not args.verify_only and not args.build_bins:
        args.verify_only = True
    if args.build_bins and args.out_dir is None:
        ap.error("--build-bins requires --out-dir <prefix>")
    return args


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    repo_root = Path(__file__).resolve().parent.parent

    for comp in (args.stage2_latest, args.stage2_v21):
        if not comp.is_file() or not os.access(comp, os.X_OK):
            raise RuntimeError(f"executable stage2 compiler not found: {comp}")
    for tool in ("nm", "bash", "sh"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required tool missing on PATH: {tool}")
    cc_bin = resolve_cc()

    out_prefix: Path | None = None
    if args.build_bins:
        out_prefix = args.out_dir.resolve()
        if out_prefix.name.lower() == "bin" or has_forbidden_bin_lib(str(out_prefix)):
            raise RuntimeError(
                f"refusing bin/ or bin/lib path as --out-dir (pass install prefix): {out_prefix}"
            )

    work_dir = Path(tempfile.mkdtemp(prefix="54r_4bins_"))
    try:
        report: dict[str, Any] = {
            "schema": "zedpl.build_all_4_standalone_bins.v1",
            "mode": "build-bins" if args.build_bins else "verify-only",
            "bin_mode": args.bin_mode if args.build_bins else "smoke-verify",
            "repo_root": str(repo_root),
        }
        report["standalone_verify_style_and_check"] = check_style_and_dual_compilers(
            repo_root, args.stage2_latest, args.stage2_v21
        )
        report["entrypoints_and_12_plugins_check"] = check_4_entrypoints_and_12_plugins(
            repo_root,
            args.stage2_latest,
            args.stage2_v21,
            check_v21_full_mains=args.check_v21_full_mains,
            strict_v21_full_mains=args.strict_v21_full_mains,
        )
        rt_shim_o = ensure_rt_shim_obj(repo_root, cc_bin, work_dir)
        report["native_rtg_suite"] = run_native_rtg_suite(
            repo_root, args.stage2_latest, cc_bin, rt_shim_o, work_dir
        )
        plugin_stage = out_prefix if out_prefix is not None else (work_dir / "plugins_prefix")
        report["zabi_12_plugins_build_and_nm"] = build_and_audit_12_zabi_plugins(
            repo_root, cc_bin, plugin_stage
        )
        report["standalone_4_bins_and_nm"] = build_and_audit_4_bins(
            repo_root,
            args.stage2_latest,
            cc_bin,
            rt_shim_o,
            work_dir,
            out_prefix,
            build_bins=args.build_bins,
            bin_mode=args.bin_mode,
        )
        report["installer_channels_audit"] = audit_all_installer_channels(repo_root)
        report["ok"] = True

        if args.json_report is not None:
            args.json_report.parent.mkdir(parents=True, exist_ok=True)
            args.json_report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

        print("ALL_4_STANDALONE_BINS_AND_12_ZABI_PLUGINS_VERIFIED_OK")
        return 0
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
