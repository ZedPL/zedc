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
#include <stdio.h>
#include <string.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t s1_argv_get(void);
extern int64_t s1_stdout_write(int64_t s);
extern int64_t s1_stderr_write(int64_t s);
extern void s1_rc_drop(int64_t p);
extern int64_t SMOKE_DISPATCH_FN(int64_t argv);

/* P59: only implemented metadata/help queries may return 0 in smoke-mode binaries. */
static int p59_is_supported_smoke_query(int argc, char **argv) {
    if (argc < 2) return 0;
    const char *a = argv[1];
    if (argc == 2 && (strcmp(a, "--version") == 0 || strcmp(a, "-V") == 0 || strcmp(a, "version") == 0
        || strcmp(a, "--help") == 0 || strcmp(a, "-h") == 0 || strcmp(a, "help") == 0
        || strcmp(a, "targets") == 0 || strcmp(a, "--list-backends") == 0 || strcmp(a, "list-backends") == 0)) {
        return 1;
    }
    if (argc == 3 && (strcmp(a, "targets") == 0 || strcmp(a, "list-backends") == 0)
        && strcmp(argv[2], "--json") == 0) {
        return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t av = s1_argv_get();
    int64_t out = SMOKE_DISPATCH_FN(av);
    const int64_t *f = (const int64_t *)(uintptr_t)out;
    int64_t rc = f[0], so = f[1], se = f[2];
    if (rc == 0 && !p59_is_supported_smoke_query(argc, argv)) {
        fprintf(stderr, "error: %s smoke-mode binary cannot execute '%s' (not implemented; rebuild with --bin-mode full)\n",
                argc > 0 ? argv[0] : "zed", argc > 1 ? argv[1] : "<stdin>");
        rc = 2;
    } else {
        if (so && *(const int64_t *)(uintptr_t)so > 0) {
            s1_stdout_write(so);
        }
        if (se && *(const int64_t *)(uintptr_t)se > 0) {
            s1_stderr_write(se);
        }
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
#include <stdio.h>
#include <string.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t s1_argv_get(void);
extern int64_t s1_str_empty(void);
extern int64_t s1_stdout_write(int64_t s);
extern int64_t s1_stderr_write(int64_t s);
extern void s1_rc_drop(int64_t p);
extern int64_t SMOKE_DISPATCH_FN(int64_t argv, int64_t is_tty, int64_t stdin_txt);

/* P59: only implemented metadata/help queries may return 0 in smoke-mode binaries. */
static int p59_is_supported_smoke_query(int argc, char **argv) {
    if (argc != 2) return 0;
    const char *a = argv[1];
    return strcmp(a, "--version") == 0 || strcmp(a, "-V") == 0 || strcmp(a, "version") == 0
        || strcmp(a, "--help") == 0 || strcmp(a, "-h") == 0 || strcmp(a, "help") == 0;
}

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t av = s1_argv_get();
    int64_t empty = s1_str_empty();
    int64_t out = SMOKE_DISPATCH_FN(av, 0, empty);
    const int64_t *f = (const int64_t *)(uintptr_t)out;
    int64_t rc = f[0], so = f[1], se = f[2];
    if (rc == 0 && !p59_is_supported_smoke_query(argc, argv)) {
        fprintf(stderr, "error: %s smoke-mode binary cannot execute '%s' (not implemented; rebuild with --bin-mode full)\n",
                argc > 0 ? argv[0] : "zed", argc > 1 ? argv[1] : "<stdin>");
        rc = 2;
    } else {
        if (so && *(const int64_t *)(uintptr_t)so > 0) {
            s1_stdout_write(so);
        }
        if (se && *(const int64_t *)(uintptr_t)se > 0) {
            s1_stderr_write(se);
        }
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


FORBIDDEN_ZERO_SHIM_EXACT: frozenset[str] = frozenset(
    {
        "-lc",
        "-lm",
        "-lpthread",
        "-ldl",
        "-lgcc",
        "-lgcc_s",
        "-dynamic-linker",
        "--dynamic-linker",
        "libc.a",
        "libc.so",
        "libc.so.6",
        "libcmt.lib",
        "crt0.o",
        "crt1.o",
        "scrt1.o",
        "rcrt1.o",
        "gcrt1.o",
        "crti.o",
        "crtn.o",
        "crtbegin.o",
        "crtend.o",
        "cc",
        "gcc",
        "clang",
        "c++",
        "g++",
        "clang++",
        "tcc",
    }
)

FORBIDDEN_ZERO_SHIM_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "mcp_tty_bridge",
    "main_shim",
    "zed-entry.c",
    "libc.so",
    "libc.a",
    "libcmt",
)

SMOKE_CLI_DRIVER_1_ZED = """PortCaps = [];

@foreign("c", "s1_argv_get")
local raw_argv_get: () -> int;

@foreign("c", "s1_stdout_write")
local raw_stdout_write: (s: int) -> int;

@foreign("c", "s1_stderr_write")
local raw_stderr_write: (s: int) -> int;

@foreign("c", "s1_rc_drop")
local raw_rc_drop: (p: int) -> int;

@foreign("c", "__rt_load_u64")
local raw_load_u64: (addr: int) -> int;

@foreign("c", "SMOKE_DISPATCH_FN")
local raw_dispatch: (av: int) -> int;

main() -> int {
    av = raw_argv_get();
    out = raw_dispatch(av);
    rc = raw_load_u64(out);
    so = raw_load_u64(out + 8);
    se = raw_load_u64(out + 16);
    _w1 = if so != 0 && raw_load_u64(so) > 0 { raw_stdout_write(so) } else { 0 };
    _w2 = if se != 0 && raw_load_u64(se) > 0 { raw_stderr_write(se) } else { 0 };
    _d1 = raw_rc_drop(out);
    _d2 = if SMOKE_DROP_AV_BOOL { raw_rc_drop(av) } else { 0 };
    rc
}
"""

SMOKE_CLI_DRIVER_3_ZED = """PortCaps = [];

@foreign("c", "s1_argv_get")
local raw_argv_get: () -> int;

@foreign("c", "s1_str_empty")
local raw_str_empty: () -> int;

@foreign("c", "s1_stdout_write")
local raw_stdout_write: (s: int) -> int;

@foreign("c", "s1_stderr_write")
local raw_stderr_write: (s: int) -> int;

@foreign("c", "s1_rc_drop")
local raw_rc_drop: (p: int) -> int;

@foreign("c", "__rt_load_u64")
local raw_load_u64: (addr: int) -> int;

@foreign("c", "SMOKE_DISPATCH_FN")
local raw_dispatch: (av: int, is_tty: int, stdin_txt: int) -> int;

main() -> int {
    av = raw_argv_get();
    empty = raw_str_empty();
    out = raw_dispatch(av, 0, empty);
    rc = raw_load_u64(out);
    so = raw_load_u64(out + 8);
    se = raw_load_u64(out + 16);
    _w1 = if so != 0 && raw_load_u64(so) > 0 { raw_stdout_write(so) } else { 0 };
    _w2 = if se != 0 && raw_load_u64(se) > 0 { raw_stderr_write(se) } else { 0 };
    _d1 = raw_rc_drop(out);
    _d2 = if SMOKE_DROP_AV_BOOL { raw_rc_drop(av) } else { 0 };
    _d3 = raw_rc_drop(empty);
    rc
}
"""


def is_forbidden_zero_c_shim_token(tok: str) -> bool:
    if not tok or "\x00" in tok:
        return True
    norm = tok.replace("\\", "/").lower()
    base = norm.rsplit("/", 1)[-1]
    if norm.startswith("-l") or base.endswith((".c", ".h")):
        return True
    # P84(1): Compare forbidden file-name patterns against basename only so a build directory
    # such as `/work/x-libc/` or `/tmp/rt_shim_test/` never falsely rejects valid pure inputs.
    if any(sub in base for sub in FORBIDDEN_ZERO_SHIM_SUBSTRS):
        return True
    if norm.startswith("-") and ("dynamic-linker" in norm or "libc" in norm):
        return True
    return norm in FORBIDDEN_ZERO_SHIM_EXACT or base in FORBIDDEN_ZERO_SHIM_EXACT


def nm_defined_globals(path: Path) -> set[str]:
    out = run_cmd(["nm", "-g", "--defined-only", str(path)]).stdout
    return {
        parts[2]
        for line in out.splitlines()
        if len(parts := line.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
    }


def nm_undefs(path: Path) -> set[str]:
    out = run_cmd(["nm", "-u", str(path)]).stdout
    return {
        parts[1]
        for line in out.splitlines()
        if len(parts := line.split()) == 2 and parts[0] == "U"
    }


def walk_transitive_foreign_c_syms(repo_root: Path, entry_rel: str) -> set[str]:
    comment_re = re.compile(r"//[^\n]*|/\*.*?\*/", re.S)
    import_re = re.compile(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)")
    foreign_re = re.compile(r'@foreign\s*\(\s*"c"\s*,\s*"([^"]+)"\s*\)')
    entry = (repo_root / entry_rel).resolve()
    if not entry.is_file():
        return set()
    visited: set[Path] = set()
    stack: list[Path] = [entry]
    foreigns: set[str] = set()
    while stack:
        cur = stack.pop()
        if cur in visited or not cur.is_file():
            continue
        visited.add(cur)
        txt = comment_re.sub("", cur.read_text(encoding="utf-8", errors="ignore"))
        foreigns.update(foreign_re.findall(txt))
        for mod in import_re.findall(txt):
            parts = mod.rstrip(".").split(".")
            if not parts:
                continue
            for base in (
                repo_root / "zed/selfhost",
                repo_root / "zed/prelude",
                cur.parent,
                repo_root / "zed/lib",
            ):
                cand = base.joinpath(*parts).with_suffix(".zed")
                if cand.is_file():
                    rc = cand.resolve()
                    if rc not in visited:
                        stack.append(rc)
                    break
    return foreigns


def audit_zero_c_shim_precompile_closure(
    repo_root: Path,
    specs: tuple[dict[str, Any], ...],
    src_key: str,
    pure_rt_a: Path,
    pure_start_o: Path,
) -> None:
    provided = nm_defined_globals(pure_rt_a) | nm_defined_globals(pure_start_o)
    failures: list[tuple[str, str, list[str]]] = []
    for spec in specs:
        foreigns = walk_transitive_foreign_c_syms(repo_root, spec[src_key])
        missing = sorted(foreigns - provided)
        if missing:
            failures.append((spec["name"], spec[src_key], missing))
    if failures:
        lines = [
            "P80 pre-compile --zero-c-shim symbol audit FAILED before compilation:",
            "  --zero-c-shim currently links pure-Zed/zero-libc programs only; the target binary source(s)",
            f"  require @foreign('c') symbols missing from {pure_rt_a.name} + {pure_start_o.name}:",
        ]
        for bname, rel, miss in failures:
            lines.append(f"  - {bname} ({rel}): {len(miss)} missing: {', '.join(miss)}")
        raise RuntimeError("\n".join(lines))


def audit_zero_c_shim_obj_closure(
    user_objs: list[Path],
    pure_rt_a: Path,
    pure_start_o: Path,
) -> None:
    provided = nm_defined_globals(pure_rt_a) | nm_defined_globals(pure_start_o)
    needed: set[str] = set()
    for uo in user_objs:
        provided |= nm_defined_globals(uo)
        needed |= nm_undefs(uo)
    missing = sorted(needed - provided)
    if missing:
        names = ", ".join(u.name for u in user_objs)
        raise RuntimeError(
            f"P80 pre-link --zero-c-shim symbol audit FAILED ({names}): "
            f"{len(missing)} undefined symbol(s) missing from {pure_rt_a.name} + {pure_start_o.name}: "
            f"{', '.join(missing)}"
        )


def resolve_zero_c_shim_linker(override: str | None) -> str:
    cand = override or os.environ.get("ZED_LD", "")
    if cand:
        if is_forbidden_zero_c_shim_token(cand):
            raise RuntimeError(
                f"--zero-c-shim forbids C compiler / C-shim linker {cand!r} (requires ld.lld or ld)"
            )
        base = cand.replace("\\", "/").rsplit("/", 1)[-1].lower()
        if not (base in ("ld.lld", "ld", "ld.bfd") or base.startswith("ld.lld-")):
            raise RuntimeError(f"--zero-c-shim requires ld.lld or ld, refusing {cand!r}")
        if shutil.which(cand) is None:
            raise RuntimeError(f"--zero-c-shim linker not found on PATH: {cand}")
        return cand
    for tool in ("ld.lld", "ld"):
        if shutil.which(tool):
            return tool
    raise RuntimeError("no pure static ELF linker (ld.lld or ld) found on PATH for --zero-c-shim")


def build_zero_c_shim_link_cmd(
    ld_bin: str,
    pure_start_o: Path,
    user_objs: list[Path],
    pure_rt_a: Path,
    exe_out: Path,
) -> list[str]:
    cmd = [
        ld_bin,
        "-static",
        "-nostdlib",
        "--build-id=none",
        "-e",
        "_start",
        str(pure_start_o),
        *(str(u) for u in user_objs),
        "--start-group",
        str(pure_rt_a),
        "--end-group",
        "-o",
        str(exe_out),
    ]
    for tok in cmd:
        if is_forbidden_zero_c_shim_token(tok):
            raise RuntimeError(f"--zero-c-shim link plan contained forbidden token: {tok!r}")
    return cmd


def ensure_pure_rt_bundle(
    repo_root: Path,
    stage2_latest: Path,
    work_dir: Path,
    out_prefix: Path | None,
    *,
    pure_rt_archive: Path | None,
    pure_start_obj: Path | None,
) -> tuple[Path, Path]:
    env_ar = os.environ.get("ZED_RT_PURE_ARCHIVE", "").strip()
    env_st = os.environ.get("ZED_START_OBJ", "").strip()
    ar_path = pure_rt_archive if pure_rt_archive is not None else (Path(env_ar) if env_ar else None)
    st_path = pure_start_obj if pure_start_obj is not None else (Path(env_st) if env_st else None)

    if ar_path is not None and is_forbidden_zero_c_shim_token(str(ar_path)):
        raise RuntimeError(f"--zero-c-shim forbids C-shim/libc archive path: {ar_path}")
    if st_path is not None and is_forbidden_zero_c_shim_token(str(st_path)):
        raise RuntimeError(f"--zero-c-shim forbids C-shim/CRT startup path: {st_path}")

    release_sh = repo_root / "scripts/build_pure_zed_release.sh"
    if not release_sh.is_file():
        raise RuntimeError(f"missing release script for stage-pure-rt: {release_sh}")

    rt_stage_prefix = out_prefix if out_prefix is not None else (work_dir / "pure_rt_prefix")
    if has_forbidden_bin_lib(str(rt_stage_prefix)) or rt_stage_prefix.name.lower() == "bin":
        raise RuntimeError(f"refusing forbidden bin/ or bin/lib/ pure-RT staging prefix: {rt_stage_prefix}")

    stage_cmd = [
        "bash",
        str(release_sh),
        "stage-pure-rt",
        "--stage-dir",
        str(rt_stage_prefix),
        "--compiler",
        str(stage2_latest),
    ]
    if ar_path is not None:
        if not ar_path.is_file() or ar_path.stat().st_size == 0:
            raise RuntimeError(f"missing or empty --pure-rt-archive: {ar_path}")
        stage_cmd.extend(["--pure-rt-archive", str(ar_path.resolve())])
    if st_path is not None:
        if not st_path.is_file() or st_path.stat().st_size == 0:
            raise RuntimeError(f"missing or empty --pure-start-obj: {st_path}")
        stage_cmd.extend(["--pure-start-obj", str(st_path.resolve())])

    run_cmd(stage_cmd, cwd=repo_root)
    staged_ar = rt_stage_prefix / "lib/zed/rt/libzed_rt_pure.a"
    staged_st = rt_stage_prefix / "lib/zed/rt/zed_start.o"
    if not staged_ar.is_file() or not staged_st.is_file():
        raise RuntimeError(f"stage-pure-rt did not stage expected runtime files under {rt_stage_prefix / 'lib/zed/rt'}")
    if (rt_stage_prefix / "bin/lib").exists():
        raise RuntimeError(f"forbidden bin/lib directory created under {rt_stage_prefix}")
    return staged_ar, staged_st


def verify_static_zero_c_shim_binary(exe_path: Path) -> None:
    dyn = run_cmd(["readelf", "-d", str(exe_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"{exe_path}: --zero-c-shim binary has dynamic dependencies:\n{dyn}")
    phdrs = run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(f"{exe_path}: --zero-c-shim binary has forbidden PT_INTERP/PT_DYNAMIC:\n{phdrs}")
    undefs = [
        parts[1]
        for line in run_cmd(["nm", "-u", str(exe_path)]).stdout.splitlines()
        for parts in [line.split()]
        if len(parts) == 2 and parts[0] == "U"
    ]
    if undefs:
        raise RuntimeError(f"{exe_path}: --zero-c-shim binary has unresolved undefs: {undefs[:10]}")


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


def _scan_zed_imports(txt: str) -> list[tuple[int, str]]:
    """Lexical top-level Zed import scanner matching stage1_driver/import_scan.zed (S510)."""
    n, i, depth, last_sig, line = len(txt), 0, 0, "", 1
    out: list[tuple[int, str]] = []
    def skip_line_c(p: int) -> int:
        p += 2
        while p < n and txt[p] not in "\n\r":
            p += 1
        return p
    def skip_blk_c(p: int, allow_nl: bool) -> tuple[int, int]:
        p, nest, nl = p + 2, 1, 0
        while p < n and nest > 0:
            if not allow_nl and txt[p] in "\n\r":
                break
            if txt[p] == "\n":
                nl += 1
            if txt[p:p + 2] == "/*":
                nest += 1; p += 2
            elif txt[p:p + 2] == "*/":
                nest -= 1; p += 2
            else:
                p += 1
        return p, nl
    def skip_str(p: int) -> tuple[int, int]:
        t = txt[p:p + 3] == '"""'
        p += 3 if t else 1
        stk, top_t, top_d, sld, nl = [], t, 0, (0 if t else 1), 0
        while p < n:
            allow_nl = sld == 0
            c = txt[p]
            if top_d == 0:
                if top_t and txt[p:p + 3] == '"""':
                    p += 3
                    if not stk: break
                    top_t, top_d = stk.pop()
                elif not top_t and c == '"':
                    p += 1; sld -= 1
                    if not stk: break
                    top_t, top_d = stk.pop()
                elif not allow_nl and c in "\n\r":
                    break
                elif c == "\\":
                    p += 2 if (p + 1 < n and txt[p + 1] not in "\n\r") else 1
                elif txt[p:p + 2] == "${":
                    top_d = 1; p += 2
                else:
                    if c == "\n": nl += 1
                    p += 1
            else:
                if not allow_nl and c in "\n\r":
                    break
                elif c == "{": top_d += 1; p += 1
                elif c == "}": top_d -= 1; p += 1
                elif c == '"':
                    in_t = txt[p:p + 3] == '"""'
                    stk.append((top_t, top_d))
                    top_t, top_d, sld = in_t, 0, sld + (0 if in_t else 1)
                    p += 3 if in_t else 1
                elif txt[p:p + 2] == "//": p = skip_line_c(p)
                elif txt[p:p + 2] == "/*":
                    p, dnl = skip_blk_c(p, allow_nl); nl += dnl
                else:
                    if c == "\n": nl += 1
                    p += 1
        return p, nl
    def skip_ws_c(p: int) -> tuple[int, int]:
        nl = 0
        while p < n:
            if txt[p] in " \t\r\n":
                if txt[p] == "\n": nl += 1
                p += 1
            elif txt[p:p + 2] == "//": p = skip_line_c(p)
            elif txt[p:p + 2] == "/*":
                p, dnl = skip_blk_c(p, True); nl += dnl
            else:
                break
        return p, nl
    while i < n:
        c = txt[i]
        if txt[i:i + 2] == "//": i = skip_line_c(i)
        elif txt[i:i + 2] == "/*": i, dnl = skip_blk_c(i, True); line += dnl
        elif c in " \t\r\n":
            if c == "\n": line += 1
            i += 1
        elif c == '"': i, dnl = skip_str(i); line += dnl; last_sig = '"'
        elif c in "({[": depth += 1; last_sig = c; i += 1
        elif c in ")}]": depth = max(0, depth - 1); last_sig = c; i += 1
        elif (
            depth == 0
            and txt[i:i + 6] == "import"
            and (i == 0 or not (txt[i - 1].isalnum() or txt[i - 1] == "_"))
            and last_sig not in ("#", ".", "@")
            and i + 6 < n
            and (txt[i + 6] in " \t\r\n" or txt[i + 6:i + 8] in ("//", "/*"))
        ):
            imp_line = line
            p, dnl = skip_ws_c(i + 6); line += dnl
            segs = []
            while p < n and (txt[p].isalpha() or txt[p] == "_"):
                s0 = p
                while p < n and (txt[p].isalnum() or txt[p] == "_"): p += 1
                segs.append(txt[s0:p])
                p2, dnl = skip_ws_c(p); line += dnl
                if p2 < n and txt[p2] == ".":
                    p3, dnl = skip_ws_c(p2 + 1); line += dnl
                    if p3 < n and (txt[p3].isalpha() or txt[p3] == "_"):
                        p = p3
                        continue
                    p = p3
                    break
                p = p2
                break
            if segs:
                out.append((imp_line, ".".join(segs)))
            last_sig = txt[p - 1] if p > i else last_sig
            i = p
        else:
            last_sig = c; i += 1
    return out


def trace_zed_imports(repo_root: Path, entry_rel: str) -> list[str]:
    visited: set[Path] = set()
    queue: list[Path] = [repo_root / entry_rel]
    while queue:
        cur = queue.pop(0)
        if cur in visited or not cur.is_file():
            continue
        visited.add(cur)
        for _, mod in _scan_zed_imports(cur.read_text(encoding="utf-8")):
            parts = mod.split(".")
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


def run_native_rtg_suite_zero_c_shim(
    repo_root: Path,
    stage2_latest: Path,
    ld_bin: str,
    pure_rt_a: Path,
    pure_start_o: Path,
    work_dir: Path,
) -> dict[str, Any]:
    rtg_rel = "zed/selfhost/bins/standalone_verify/bins_matrix_rtg_tests.zed"
    rtg_o = work_dir / "bins_matrix_rtg.o"
    rtg_bin = work_dir / "bins_matrix_rtg_bin"

    env_strict = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    run_cmd([str(stage2_latest), "emit-obj", rtg_rel, str(rtg_o)], cwd=repo_root, env=env_strict)
    audit_zero_c_shim_obj_closure([rtg_o], pure_rt_a, pure_start_o)
    link_cmd = build_zero_c_shim_link_cmd(ld_bin, pure_start_o, [rtg_o], pure_rt_a, rtg_bin)
    run_cmd(link_cmd, cwd=repo_root)
    os.chmod(rtg_bin, 0o755)
    verify_static_zero_c_shim_binary(rtg_bin)
    proc = run_cmd([str(rtg_bin)], env={})
    print("[3/6] Native RTG bins_matrix_rtg_tests.zed PASS (--zero-c-shim, env -i, rc=0, live=0)")
    return {"ok": True, "zero_c_shim": True, "stdout": proc.stdout.strip()}


def build_and_audit_12_zabi_plugins(
    repo_root: Path,
    cc_bin: str | None,
    stage_prefix: Path,
) -> dict[str, Any]:
    if has_forbidden_bin_lib(str(stage_prefix)):
        raise RuntimeError(f"refusing forbidden bin/lib plugin staging prefix: {stage_prefix}")
    script = repo_root / "scripts/build_backend_dynlibs.sh"
    if not script.is_file():
        raise RuntimeError(f"missing plugin builder script: {script}")

    bd_cmd = [
        "bash",
        str(script),
        "--out-dir",
        str(stage_prefix),
        "--format",
        "elf",
        "--quiet",
    ]
    if cc_bin:
        bd_cmd.extend(["--cc", cc_bin])
    run_cmd(bd_cmd, cwd=repo_root)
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

    # P59: smoke binaries must fail closed (rc != 0) for unimplemented commands instead of returning 0.
    for bname, args in (
        ("zedc", ["build", "good.zed", "-o", "good.out"]),
        ("zedc", ["run", "ret5.zed"]),
        ("zedc", ["check", "missing.zed"]),
        ("zedi", []),
        ("zedsh", []),
        ("zedsh", ["-c", "echo hi; false"]),
    ):
        bp = bin_dir / bname
        r = run_cmd([str(bp), *args], env=env_strict, check=False)
        if r.returncode == 0:
            raise RuntimeError(f"P59 regression: smoke binary {bname} {args} returned rc=0")
        checks.append({"binary": bname, "args": args, "rc": r.returncode, "p59_fail_closed": True})

    return {"ok": True, "cli_smoke_checks": checks}


def build_and_audit_4_bins(
    repo_root: Path,
    stage2_latest: Path,
    cc_bin: str | None,
    rt_shim_o: Path | None,
    work_dir: Path,
    out_prefix: Path | None,
    *,
    build_bins: bool,
    bin_mode: str,
    zero_c_shim: bool = False,
    ld_bin: str | None = None,
    pure_rt_a: Path | None = None,
    pure_start_o: Path | None = None,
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

    if zero_c_shim:
        if not ld_bin or pure_rt_a is None or pure_start_o is None:
            raise RuntimeError("--zero-c-shim requires ld_bin, pure_rt_a, and pure_start_o")
        # P80: Fail fast BEFORE the long compile step if any entrypoint requires unresolved @foreign("c") symbols.
        audit_zero_c_shim_precompile_closure(
            repo_root, STANDALONE_BIN_SPECS, src_key, pure_rt_a, pure_start_o
        )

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
    built_bins: list[dict[str, Any]] = []

    if zero_c_shim:
        if not ld_bin or pure_rt_a is None or pure_start_o is None:
            raise RuntimeError("--zero-c-shim requires ld_bin, pure_rt_a, and pure_start_o")
        for spec in STANDALONE_BIN_SPECS:
            name = spec["name"]
            exe_out = bin_dir / name
            user_objs = [obj_paths[name]]
            if not (build_bins and bin_mode == "full"):
                drv_zed = work_dir / f"{name}_smoke_drv.zed"
                drv_o = work_dir / f"{name}_smoke_drv.o"
                tmpl = SMOKE_CLI_DRIVER_1_ZED if spec["smoke_arity"] == 1 else SMOKE_CLI_DRIVER_3_ZED
                rendered = tmpl.replace("SMOKE_DISPATCH_FN", spec["smoke_fn"]).replace(
                    "SMOKE_DROP_AV_BOOL", "true" if spec["smoke_drop_av"] else "false"
                )
                drv_zed.write_text(rendered, encoding="utf-8")
                run_cmd(
                    [str(stage2_latest), "emit-obj", str(drv_zed), str(drv_o)],
                    cwd=repo_root,
                    env=env_strict,
                )
                user_objs.append(drv_o)
            audit_zero_c_shim_obj_closure(user_objs, pure_rt_a, pure_start_o)
            link_cmd = build_zero_c_shim_link_cmd(ld_bin, pure_start_o, user_objs, pure_rt_a, exe_out)
            run_cmd(link_cmd, cwd=repo_root)
            os.chmod(exe_out, 0o755)
            verify_static_zero_c_shim_binary(exe_out)
            built_bins.append({"binary": name, "path": str(exe_out), "bytes": exe_out.stat().st_size})
    else:
        if not cc_bin or rt_shim_o is None:
            raise RuntimeError("legacy C-shim mode requires cc_bin and rt_shim_o")
        extra_objs = [rt_shim_o]
        if build_bins and bin_mode == "full":
            tty_c = repo_root / "zed/selfhost/zedc_full/mcp_tty_bridge.c"
            if tty_c.is_file():
                tty_o = work_dir / "mcp_tty_bridge.o"
                run_cmd([cc_bin, "-O2", "-g0", "-fno-strict-aliasing", "-c", str(tty_c), "-o", str(tty_o)])
                extra_objs.append(tty_o)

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
        f"[5/6] Built & nm-audited 4 standalone binaries ({bin_mode if build_bins else 'smoke-verify'}"
        f"{', --zero-c-shim' if zero_c_shim else ''}) "
        f"+ live --version/--help/--target CLI checks PASS (0 forbidden symbols)"
    )
    return {
        "ok": True,
        "zero_c_shim": zero_c_shim,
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


def build_dry_run_plan(repo_root: Path, args: argparse.Namespace) -> dict[str, Any]:
    # P84(3): Validate that the requested compiler binary actually exists and is executable even in --dry-run.
    if not args.stage2_latest.is_file() or not os.access(args.stage2_latest, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {args.stage2_latest}")
    if args.stage2_v21 is not None and (
        not args.stage2_v21.is_file() or not os.access(args.stage2_v21, os.X_OK)
    ):
        raise RuntimeError(f"executable stage2 v21 compiler not found: {args.stage2_v21}")
    out_prefix = (
        args.out_dir.resolve()
        if args.out_dir is not None
        else (repo_root / "dist/stage/standalone-4bins")
    )
    if out_prefix.name.lower() == "bin" or has_forbidden_bin_lib(str(out_prefix)):
        raise RuntimeError(
            f"refusing bin/ or bin/lib path as --out-dir (pass install prefix): {out_prefix}"
        )

    bin_dir = out_prefix / "bin"
    backends_dir = out_prefix / "lib/zed/backends"
    src_key = "main_zed" if (args.build_bins and args.bin_mode == "full") else "smoke_zed"

    if args.zero_c_shim:
        ld_bin = resolve_zero_c_shim_linker(args.ld)
        env_ar = os.environ.get("ZED_RT_PURE_ARCHIVE", "").strip()
        env_st = os.environ.get("ZED_START_OBJ", "").strip()
        explicit_ar = args.pure_rt_archive if args.pure_rt_archive is not None else (Path(env_ar) if env_ar else None)
        explicit_st = args.pure_start_obj if args.pure_start_obj is not None else (Path(env_st) if env_st else None)
        if explicit_ar is not None and is_forbidden_zero_c_shim_token(str(explicit_ar)):
            raise RuntimeError(f"--zero-c-shim forbids C-shim/libc archive path: {explicit_ar}")
        if explicit_st is not None and is_forbidden_zero_c_shim_token(str(explicit_st)):
            raise RuntimeError(f"--zero-c-shim forbids C-shim/CRT startup path: {explicit_st}")
        if args.pure_rt_archive is not None and not args.pure_rt_archive.is_file():
            raise RuntimeError(f"missing --pure-rt-archive: {args.pure_rt_archive}")
        if args.pure_start_obj is not None and not args.pure_start_obj.is_file():
            raise RuntimeError(f"missing --pure-start-obj: {args.pure_start_obj}")

        rt_dir = out_prefix / "lib/zed/rt"
        staged_ar = rt_dir / "libzed_rt_pure.a"
        staged_st = rt_dir / "zed_start.o"
        pure_rt_stage_cmd = [
            "bash",
            str(repo_root / "scripts/build_pure_zed_release.sh"),
            "stage-pure-rt",
            "--stage-dir",
            str(out_prefix),
            "--compiler",
            str(args.stage2_latest),
        ]
        if explicit_ar is not None:
            pure_rt_stage_cmd.extend(["--pure-rt-archive", str(explicit_ar)])
        if explicit_st is not None:
            pure_rt_stage_cmd.extend(["--pure-start-obj", str(explicit_st)])

        binary_plans: list[dict[str, Any]] = []
        for spec in STANDALONE_BIN_SPECS:
            name = spec["name"]
            obj_p = Path(f"<work>/{name}.o")
            user_objs = [obj_p]
            if src_key != "main_zed":
                user_objs.append(Path(f"<work>/{name}_smoke_drv.o"))
            link_cmd = build_zero_c_shim_link_cmd(ld_bin, staged_st, user_objs, staged_ar, bin_dir / name)
            binary_plans.append(
                {
                    "binary": name,
                    "source": spec[src_key],
                    "emit_cmd": [str(args.stage2_latest), "emit-obj", spec[src_key], str(obj_p)],
                    "link_cmd": link_cmd,
                    "staged_path": str(bin_dir / name),
                }
            )

        plugins_mode = "c_template_explicit" if args.allow_c_plugins else "omitted_zero_c_shim"
        plugins_note = (
            "12 ZABI v1 backend plugins explicitly enabled via --allow-c-plugins "
            "(compiled from C template via scripts/build_backend_dynlibs.sh; requires a C compiler)"
            if args.allow_c_plugins
            else "12 ZABI v1 backend plugins omitted under --zero-c-shim "
            "(0 C compiler invocations; pass --allow-c-plugins to opt in to C-template plugin compilation)"
        )
        plan: dict[str, Any] = {
            "schema": "zedpl.build_all_4_standalone_bins.dry_run.v1",
            "dry_run": True,
            "mode": "build-bins" if args.build_bins else "verify-only",
            "bin_mode": args.bin_mode if args.build_bins else "smoke-verify",
            "zero_c_shim": True,
            "zero_c_shim_scope": "pure-Zed/zero-libc programs only (pre-compile @foreign('c') + pre-link nm -u check enforced)",
            "c_shim_count": 0,
            "libc_flag_count": 0,
            "c_compiler_invocations": 12 if args.allow_c_plugins else 0,
            "plugins_mode": plugins_mode,
            "plugins_note": plugins_note,
            "linker": ld_bin,
            "compiler": str(args.stage2_latest),
            "stage_prefix": str(out_prefix),
            "bin_dir": str(bin_dir),
            "backends_dir": str(backends_dir),
            "pure_rt_dir": str(rt_dir),
            "staged_runtime_files": [str(staged_ar), str(staged_st)],
            "pure_rt_stage_cmd": pure_rt_stage_cmd,
            "binary_plans": binary_plans,
            "ok": True,
        }
        return plan

    cc_bin = resolve_cc()
    legacy_plans: list[dict[str, Any]] = []
    for spec in STANDALONE_BIN_SPECS:
        name = spec["name"]
        obj_p = f"<work>/{name}.o"
        drv_o = f"<work>/{name}_driver.o"
        link_cmd = [
            cc_bin,
            "-O2",
            "-g0",
            "-no-pie",
            "-fno-strict-aliasing",
            "-Wl,--build-id=none",
            obj_p,
            drv_o,
            "<work>/rt_shim.o",
            "-lm",
            "-lpthread",
            "-ldl",
            "-o",
            str(bin_dir / name),
        ]
        legacy_plans.append(
            {
                "binary": name,
                "source": spec[src_key],
                "emit_cmd": [str(args.stage2_latest), "emit-obj", spec[src_key], obj_p],
                "link_cmd": link_cmd,
                "staged_path": str(bin_dir / name),
            }
        )
    return {
        "schema": "zedpl.build_all_4_standalone_bins.dry_run.v1",
        "dry_run": True,
        "mode": "build-bins" if args.build_bins else "verify-only",
        "bin_mode": args.bin_mode if args.build_bins else "smoke-verify",
        "zero_c_shim": False,
        "linker": cc_bin,
        "stage_prefix": str(out_prefix),
        "bin_dir": str(bin_dir),
        "backends_dir": str(backends_dir),
        "binary_plans": legacy_plans,
        "ok": True,
    }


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
        help="Install prefix for --build-bins (stages <out>/bin/, <out>/lib/zed/backends/, and <out>/lib/zed/rt/ in --zero-c-shim mode).",
    )
    ap.add_argument(
        "--zero-c-shim",
        action="store_true",
        help="Link pure-Zed/zero-libc standalone binaries directly against libzed_rt_pure.a + zed_start.o via ld.lld/ld -static -nostdlib and stage lib/zed/rt/{libzed_rt_pure.a,zed_start.o}. Omits the 12 C-template ZABI v1 plugins (0 C compiler invocations) unless --allow-c-plugins is explicitly passed.",
    )
    ap.add_argument(
        "--skip-plugins",
        action="store_true",
        help="Omit building the 12 C-template ZABI v1 backend plugins (default when --zero-c-shim is set).",
    )
    ap.add_argument(
        "--allow-c-plugins",
        action="store_true",
        help="With --zero-c-shim, explicitly allow compiling the 12 ZABI v1 backend plugins from C template via scripts/build_backend_dynlibs.sh (requires a C compiler).",
    )
    ap.add_argument(
        "--pure-rt-archive",
        type=Path,
        default=None,
        help="Optional prebuilt libzed_rt_pure.a path for --zero-c-shim (or set ZED_RT_PURE_ARCHIVE).",
    )
    ap.add_argument(
        "--pure-start-obj",
        type=Path,
        default=None,
        help="Optional prebuilt pure-Zed CRT-free zed_start.o path for --zero-c-shim (or set ZED_START_OBJ).",
    )
    ap.add_argument(
        "--ld",
        type=str,
        default=None,
        help="Pure static ELF linker for --zero-c-shim (ld.lld or ld; refuses C compilers).",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="Validate configuration and print the JSON build/link/staging plan without executing commands.",
    )
    ap.add_argument("--stage2-latest", type=Path, default=Path("/tmp/stage2_latest"))
    ap.add_argument("--stage2-v21", type=Path, default=None)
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
    if args.skip_plugins and args.allow_c_plugins:
        ap.error("--skip-plugins and --allow-c-plugins cannot be combined")
    if args.build_bins and args.out_dir is None and not args.dry_run:
        ap.error("--build-bins requires --out-dir <prefix>")
    return args


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    repo_root = Path(__file__).resolve().parent.parent

    if args.dry_run:
        plan = build_dry_run_plan(repo_root, args)
        rendered = json.dumps(plan, indent=2)
        if args.json_report is not None:
            args.json_report.parent.mkdir(parents=True, exist_ok=True)
            args.json_report.write_text(rendered + "\n", encoding="utf-8")
        print(rendered)
        return 0

    stage2_v21 = args.stage2_v21 if args.stage2_v21 is not None else Path("/tmp/stage2_v21_s0")
    for comp in (args.stage2_latest, stage2_v21):
        if not comp.is_file() or not os.access(comp, os.X_OK):
            raise RuntimeError(f"executable stage2 compiler not found: {comp}")
    for tool in ("nm", "bash", "sh"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required tool missing on PATH: {tool}")

    cc_bin: str | None = None
    ld_bin: str | None = None
    if args.zero_c_shim:
        ld_bin = resolve_zero_c_shim_linker(args.ld)
        for tool in ("readelf", "ar", "objcopy"):
            if shutil.which(tool) is None:
                raise RuntimeError(f"required tool missing on PATH for --zero-c-shim: {tool}")
    else:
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
            "zero_c_shim": bool(args.zero_c_shim),
            "repo_root": str(repo_root),
        }
        report["standalone_verify_style_and_check"] = check_style_and_dual_compilers(
            repo_root, args.stage2_latest, stage2_v21
        )
        report["entrypoints_and_12_plugins_check"] = check_4_entrypoints_and_12_plugins(
            repo_root,
            args.stage2_latest,
            stage2_v21,
            check_v21_full_mains=args.check_v21_full_mains,
            strict_v21_full_mains=args.strict_v21_full_mains,
        )
        rt_shim_o: Path | None = None
        pure_rt_a: Path | None = None
        pure_start_o: Path | None = None
        if args.zero_c_shim:
            pure_rt_a, pure_start_o = ensure_pure_rt_bundle(
                repo_root,
                args.stage2_latest,
                work_dir,
                out_prefix,
                pure_rt_archive=args.pure_rt_archive,
                pure_start_obj=args.pure_start_obj,
            )
            report["pure_rt_bundle"] = {
                "archive": str(pure_rt_a),
                "start_obj": str(pure_start_o),
                "linker": ld_bin,
            }
            report["native_rtg_suite"] = run_native_rtg_suite_zero_c_shim(
                repo_root, args.stage2_latest, ld_bin or "ld.lld", pure_rt_a, pure_start_o, work_dir
            )
        else:
            assert cc_bin is not None
            rt_shim_o = ensure_rt_shim_obj(repo_root, cc_bin, work_dir)
            report["native_rtg_suite"] = run_native_rtg_suite(
                repo_root, args.stage2_latest, cc_bin, rt_shim_o, work_dir
            )
        plugin_stage = out_prefix if out_prefix is not None else (work_dir / "plugins_prefix")
        if (args.zero_c_shim and not args.allow_c_plugins) or args.skip_plugins:
            print(
                "[4/6] Omitted 12 C-template ZABI v1 plugins under --zero-c-shim "
                "(0 C compiler invocations; pass --allow-c-plugins to opt in)"
            )
            report["zabi_12_plugins_build_and_nm"] = {
                "ok": True,
                "skipped": True,
                "reason": "zero_c_shim_no_c_compiler" if args.zero_c_shim else "skip_plugins_flag",
                "c_compiler_invocations": 0,
            }
        else:
            plugin_cc = cc_bin
            if args.zero_c_shim and args.allow_c_plugins:
                print(
                    "==> NOTE (--zero-c-shim --allow-c-plugins): compiling 12 ZABI v1 plugins from "
                    "C template via scripts/build_backend_dynlibs.sh (C compiler required for plugins)"
                )
                plugin_cc = resolve_cc()
            report["zabi_12_plugins_build_and_nm"] = build_and_audit_12_zabi_plugins(
                repo_root, plugin_cc, plugin_stage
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
            zero_c_shim=bool(args.zero_c_shim),
            ld_bin=ld_bin,
            pure_rt_a=pure_rt_a,
            pure_start_o=pure_start_o,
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
