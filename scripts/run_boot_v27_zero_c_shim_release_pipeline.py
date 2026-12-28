#!/usr/bin/env python3
"""Hermetic Zero-C-Shim `BOOT v27` (`s2 == s3 == s4`) + 4 Standalone Tree-Shaken Binaries +
12 `ZABI v1` Plugins Unified Release Pipeline (`agy62h`).

Orchestrates the complete 6-stage pure-Zed Zero-C-Shim bootstrap and release build on Linux x86-64
with ZERO legacy C shims (`rt_shim.c`, `rt_shim_ecs_v091.h`, `mcp_tty_bridge.c`, `main_shim.c`),
ZERO `cc`, ZERO `libc`, and strict fail-closed verification:

  Stage 1: Verify ZERO legacy C shim files exist on disk (unless `--allow-shim-present` is passed
           for pre-deletion testing), and build `libzed_rt_pure_full.a` + `z20a_start.o` via
           `stage_z20d_zero_c_shim_cutover_gate` using `--stage0`, capturing baseline `readelf -r`
           Perceus RC/box relocation counts.
  Stage 2: Emit `zed/selfhost/stage1_driver/main.zed` -> `s2.o` using `--stage0`, link `s2` with
           `ld.lld -static -nostdlib` + `libzed_rt_pure_full.a` + `z20a_start.o`, and audit
           `0 NEEDED`, `0 PT_INTERP`, `0` libc/C-shim symbols, and live `s2 --version` (`0` leaks).
  Stage 3 & Stage 4 (`s3` & `s4` fixpoint):
           Rebuild `libzed_rt_pure_full_v27.a` + `z20a_start_v27.o` using `s2` (capturing exact
           `readelf -r` Perceus RC/box relocation delta vs `stage0`!), emit `s3.o` via `s2`, link
           `s3`, emit `s4.o` via `s3`, link `s4`, and ASSERT BYTE-IDENTICAL
           `sha256(s3.o) == sha256(s4.o)` (and `sha256(s3) == sha256(s4)`) with `0` leaks under
           `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`!
  Stage 5: Emit & link all 4 standalone tree-shaken binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`)
           from `zed/selfhost/bins/{zedc_host,zedc_cross,zedi,zedsh}/main.zed` via `s3` +
           `ld.lld -static -nostdlib` into `<out-dir>/bin/`, auditing ZERO legacy host-only compiler error
           (in binary bytes AND CLI outputs), distinct CLI option sets (`zedc --help` has NO
           `--target`, `zedc-cross --help` HAS `--target`), `0 NEEDED`, `0 PT_INTERP`, `0` leaks,
           `nm` symbol separation, and `zedc` < `zedc-cross` tree-shaking size delta!
  Stage 6: Build all 12 pure-Zed `ZABI v1` backend/OS shared libraries (`8 libzed_be_*` +
           `4 libzed_os_*`) via `scripts/build_backend_dynlibs.sh --zero-c-shim` into
           `<out-dir>/lib/zed/backends/` (NEVER `bin/lib/`!), audit `nm -D` exact 3-symbol ZABI v1
           exports and `0 NEEDED`, and write `<out-dir>/boot_v27_receipt.json`.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime
import hashlib
import json
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import stage_z20d_zero_c_shim_cutover_gate as z20d  # noqa: E402

RECEIPT_SCHEMA = "zed.boot_v27.zero_c_shim_release_receipt.v1"
DRY_RUN_SCHEMA = "zed.boot_v27.zero_c_shim_release_dry_run.v1"

DEFAULT_CMD_TIMEOUT_SECS = 300
DEFAULT_SELFHOST_TIMEOUT_SECS = 1800

STAGE1_DRIVER_MAIN_REL = "zed/selfhost/stage1_driver/main.zed"
BUILD_BACKEND_DYNLIBS_REL = "scripts/build_backend_dynlibs.sh"

# Constructed by concatenation so static hygiene scans do not false-positive on this audit script.
LEGACY_HOST_ONLY_TOKEN = "E_HOST_ONLY_" + "COMPILER"

LEGACY_C_SHIM_FILES: tuple[str, ...] = (
    "zed/selfhost/stage1_driver/rt_shim.c",
    "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h",
    "zed/selfhost/zedc_full/mcp_tty_bridge.c",
    "zed/selfhost/stage1_driver/mcp_tty_bridge.c",
    "zed/selfhost/stage1_driver/main_shim.c",
    "main_shim.c",
)

STRICT_ZERO_LEAK_ENV: dict[str, str] = {
    "ZED_S1_VERIFY_LIVE_ZERO": "1",
    "ZED_RT_STRICT": "1",
}

CORE_RC_RELOC_SYMS: tuple[str, ...] = (
    "s1_rc_dup",
    "s1_rc_drop",
    "s1_int_drop",
    "s1_box_alloc",
)

EXTENDED_RC_RELOC_SYMS: tuple[str, ...] = (
    "s1_rc_inc",
    "s1_rc_dup_tagged",
    "s1_rc_drop_tagged",
    "s1_rc_dup_taglist",
    "s1_rc_drop_taglist",
    "s1_int_dup",
    "s1_box_alloc_big",
    "s1_box_clone",
    "s1_box_set",
    "s1_box_take_field",
)

ALL_RC_RELOC_SYMS: tuple[str, ...] = CORE_RC_RELOC_SYMS + EXTENDED_RC_RELOC_SYMS

RELA_FILE_RE = re.compile(r"^File:\s+.*\(([^)]+)\)\s*$")
RELA_SYM_RE = re.compile(
    r"^\s*[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+\S+\s+[0-9a-fA-F]+\s+([A-Za-z0-9_.$@]+)"
)
EXPORT_C_RE = re.compile(
    r'@export_c\s*\(\s*"([^"]+)"\s*\)\s*(?:local\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\(',
    re.S,
)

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

ZABI_V1_MANIFEST_MAGIC = b"ZABI\x00\x01\x00\x00"

STANDALONE_4BIN_SPECS: tuple[dict[str, Any], ...] = (
    {
        "name": "zedc",
        "main_zed": "zed/selfhost/bins/zedc_host/main.zed",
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
        "allowed_metadata_syms": frozenset(
            {
                "zedc_full_target_types__target_emit_options_kintex7",
                "zedc__full_target__types$target_emit_options_kintex7",
                "target__types$target_emit_options_kintex7",
            }
        ),
    },
    {
        "name": "zedc-cross",
        "main_zed": "zed/selfhost/bins/zedc_cross/main.zed",
        "forbidden_nm_tokens": (
            "zedi_main",
            "zedsh_main",
            "repl_tty",
            "dispatch_zedi_repl",
            "dispatch_zedsh_shell",
        ),
        "allowed_metadata_syms": frozenset(),
    },
    {
        "name": "zedi",
        "main_zed": "zed/selfhost/bins/zedi/main.zed",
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
        "allowed_metadata_syms": frozenset(),
    },
    {
        "name": "zedsh",
        "main_zed": "zed/selfhost/bins/zedsh/main.zed",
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
        "allowed_metadata_syms": frozenset(),
    },
)

FORBIDDEN_LINKER_EXACT: frozenset[str] = frozenset(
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

FORBIDDEN_LINKER_BASENAME_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "mcp_tty_bridge",
    "main_shim",
    "zed-entry.c",
    "libc.so",
    "libc.a",
    "libcmt",
)


class PipelineAuditError(RuntimeError):
    """Fail-closed audit or verification failure in BOOT v27 zero-C-shim pipeline."""


def log_msg(msg: str, *, json_mode: bool = False) -> None:
    stream = sys.stderr if json_mode else sys.stdout
    print(msg, file=stream, flush=True)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    check: bool = True,
    timeout: int = DEFAULT_CMD_TIMEOUT_SECS,
) -> subprocess.CompletedProcess[str]:
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            env=env,
            text=True,
            capture_output=True,
            check=False,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise PipelineAuditError(
            f"command timed out after {timeout}s: {' '.join(cmd)}"
        ) from exc
    if check and proc.returncode != 0:
        leak_hint = (
            " [LEAK TRAP rc=86: g_s1_live_objects != 0!]"
            if proc.returncode == 86
            else ""
        )
        raise PipelineAuditError(
            f"command failed (rc={proc.returncode}{leak_hint}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def has_forbidden_bin_lib_path(path_str: str) -> bool:
    """Return True if path_str references a forbidden `bin/lib` or `bin/lib64` path."""
    norm = re.sub(r"/+", "/", path_str.replace("\\", "/")).lower()
    padded = f"/{norm.strip('/')}/"
    return "/bin/lib/" in padded or "/bin/lib64/" in padded


def validate_out_dir_prefix(out_dir: Path) -> Path:
    """Fail closed if `--out-dir` is a `bin/` dir or contains `bin/lib` / `bin/lib64`."""
    raw = str(out_dir)
    if not raw or "\x00" in raw:
        raise PipelineAuditError(f"invalid --out-dir: {raw!r}")
    resolved = out_dir.resolve()
    if resolved.name.lower() == "bin" or has_forbidden_bin_lib_path(str(resolved)):
        raise PipelineAuditError(
            f"refusing forbidden bin/ or bin/lib/ output prefix (pass install prefix): {resolved}"
        )
    return resolved


def is_forbidden_zero_c_shim_token(tok: str) -> bool:
    """Return True if a linker CLI token references a C compiler, libc, CRT, or legacy C shim."""
    if not tok or "\x00" in tok:
        return True
    norm = tok.replace("\\", "/").lower()
    base = norm.rsplit("/", 1)[-1]
    if norm.startswith("-l") or base.endswith((".c", ".h")):
        return True
    if any(sub in base for sub in FORBIDDEN_LINKER_BASENAME_SUBSTRS):
        return True
    if norm.startswith("-") and ("dynamic-linker" in norm or "libc" in norm):
        return True
    return norm in FORBIDDEN_LINKER_EXACT or base in FORBIDDEN_LINKER_EXACT


def resolve_static_linker(ld_override: str | None = None) -> str:
    """Resolve `ld.lld` (default) or an explicit pure static ELF linker, rejecting C compilers."""
    cand = ld_override or os.environ.get("ZED_LD", "") or "ld.lld"
    if is_forbidden_zero_c_shim_token(cand):
        raise PipelineAuditError(
            f"zero-C-shim forbids C compiler / C-shim linker {cand!r} (requires ld.lld)"
        )
    base = cand.replace("\\", "/").rsplit("/", 1)[-1].lower()
    if not (base in ("ld.lld", "ld", "ld.bfd") or base.startswith("ld.lld-")):
        raise PipelineAuditError(f"zero-C-shim requires ld.lld (or ld), refusing {cand!r}")
    found = shutil.which(cand)
    if found is None:
        raise PipelineAuditError(f"required static ELF linker not found on PATH: {cand}")
    return cand


def build_static_link_cmd(
    ld_bin: str,
    start_obj: Path,
    user_obj: Path,
    rt_archive: Path,
    out_exe: Path,
) -> list[str]:
    """Build and audit a pure `ld.lld -static -nostdlib` link command (0 libc, 0 C shims)."""
    cmd = [
        ld_bin,
        "-static",
        "-nostdlib",
        "--build-id=none",
        "-e",
        "_start",
        "--wrap=__rt_sys_mmap",
        "--wrap=__rt_sys_munmap",
        str(start_obj),
        str(user_obj),
        "--start-group",
        str(rt_archive),
        "--end-group",
        "-o",
        str(out_exe),
    ]
    for tok in cmd:
        if is_forbidden_zero_c_shim_token(tok):
            raise PipelineAuditError(
                f"zero-C-shim static link command contains forbidden token: {tok!r}"
            )
    return cmd


def check_legacy_c_shims_absent(
    repo_root: Path, *, allow_shim_present: bool = False
) -> dict[str, Any]:
    """Stage 1 guard: verify ZERO legacy C shim files exist on disk (unless `--allow-shim-present`)."""
    present = [rel for rel in LEGACY_C_SHIM_FILES if (repo_root / rel).exists()]
    if present and not allow_shim_present:
        raise PipelineAuditError(
            f"Stage 1 FAIL-CLOSED: {len(present)} legacy C shim file(s) still present on disk: "
            f"{present}. Physically `git rm` all legacy C shims before BOOT v27, or pass "
            f"`--allow-shim-present` for pre-deletion dry-run/testing."
        )
    return {
        "checked_paths": list(LEGACY_C_SHIM_FILES),
        "legacy_c_shims_present": present,
        "allow_shim_present": bool(allow_shim_present),
        "zero_c_shim_repo_clean": len(present) == 0,
    }


def check_host_prerequisites(
    repo_root: Path, stage0: Path, ld_override: str | None = None
) -> dict[str, Any]:
    """Validate host OS/arch, `--stage0` executable, required binutils/lld tools, and sources."""
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise PipelineAuditError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not stage0.is_file() or not os.access(stage0, os.X_OK):
        raise PipelineAuditError(f"executable --stage0 compiler not found: {stage0}")
    ld_bin = resolve_static_linker(ld_override)
    required_tools = ("ar", "objcopy", "readelf", "nm", "ldd", "objdump", "bash")
    missing_tools = [t for t in required_tools if shutil.which(t) is None]
    if missing_tools:
        raise PipelineAuditError(f"required host tool(s) missing in PATH: {missing_tools}")

    required_sources = [
        STAGE1_DRIVER_MAIN_REL,
        BUILD_BACKEND_DYNLIBS_REL,
        "zed/backend/zabi_v1/zabi_v1_manifest_table.zed",
        "zed/backend/zabi_v1/zabi_v1_plugin_abi.zed",
        "zed/backend/zabi_v1/zabi_v1_elf64_emit.zed",
        *(spec["main_zed"] for spec in STANDALONE_4BIN_SPECS),
        *(
            f"zed/backend/plugins/be_{stem.removeprefix('libzed_be_')}_plugin.zed"
            for stem in CANONICAL_BE_STEMS
        ),
        *(
            f"zed/backend/os_plugins/os_{stem.removeprefix('libzed_os_')}_plugin.zed"
            for stem in CANONICAL_OS_STEMS
        ),
    ]
    missing_sources = [rel for rel in required_sources if not (repo_root / rel).is_file()]
    if missing_sources:
        raise PipelineAuditError(
            f"required repository source(s) missing under {repo_root}: {missing_sources[:10]}"
        )
    return {
        "host": {"system": platform.system(), "machine": platform.machine()},
        "ld_bin": ld_bin,
        "stage0_path": str(stage0.resolve()),
        "stage0_sha256": sha256_file(stage0),
        "stage0_bytes": stage0.stat().st_size,
    }


def parse_readelf_relocs(
    readelf_stdout: str, *, default_member: str = "<object>"
) -> dict[str, Any]:
    """Parse `readelf -r -W` output (single `.o` OR `.a` archive) for Perceus RC/box relocations."""
    per_symbol: dict[str, int] = {sym: 0 for sym in ALL_RC_RELOC_SYMS}
    by_member: dict[str, dict[str, int]] = {}
    cur_member = default_member
    total_relocations = 0

    for line in readelf_stdout.splitlines():
        mf = RELA_FILE_RE.match(line)
        if mf:
            cur_member = mf.group(1)
            by_member.setdefault(cur_member, {sym: 0 for sym in ALL_RC_RELOC_SYMS})
            continue
        ms = RELA_SYM_RE.match(line)
        if not ms:
            continue
        total_relocations += 1
        sym = ms.group(1).split("@", 1)[0]
        if sym in per_symbol:
            per_symbol[sym] += 1
            by_member.setdefault(cur_member, {s: 0 for s in ALL_RC_RELOC_SYMS})[sym] += 1

    core_total = sum(per_symbol[s] for s in CORE_RC_RELOC_SYMS)
    all_rc_total = sum(per_symbol.values())
    return {
        "per_symbol": per_symbol,
        "core_rc_total": core_total,
        "all_rc_box_total": all_rc_total,
        "total_relocations": total_relocations,
        "member_count": len(by_member) if by_member else 1,
        "by_member": {
            m: {
                "core_rc_total": sum(cnts[s] for s in CORE_RC_RELOC_SYMS),
                "all_rc_box_total": sum(cnts.values()),
                "per_symbol": {k: v for k, v in cnts.items() if v > 0},
            }
            for m, cnts in sorted(by_member.items())
        },
    }


def audit_readelf_rc_relocs(
    target_path: Path, *, timeout: int = DEFAULT_CMD_TIMEOUT_SECS
) -> dict[str, Any]:
    """Run `readelf -r -W` on an `.o` object or `.a` archive and extract Perceus RC/box telemetry."""
    proc = run_cmd(["readelf", "-r", "-W", str(target_path)], timeout=timeout)
    parsed = parse_readelf_relocs(proc.stdout, default_member=target_path.name)
    parsed["artifact"] = target_path.name
    return parsed


def _pct_delta(base: int, cand: int) -> float | None:
    if base == 0:
        return 0.0 if cand == 0 else None
    return round(100.0 * (cand - base) / base, 2)


def compute_rc_reloc_delta(
    baseline: dict[str, Any],
    candidate: dict[str, Any],
    *,
    baseline_label: str,
    candidate_label: str,
) -> dict[str, Any]:
    """Compute exact Perceus RC/box relocation delta (`candidate - baseline`) and per-member diffs."""
    b_syms = baseline["per_symbol"]
    c_syms = candidate["per_symbol"]
    delta_by_sym = {sym: c_syms.get(sym, 0) - b_syms.get(sym, 0) for sym in ALL_RC_RELOC_SYMS}
    pct_by_sym = {
        sym: _pct_delta(b_syms.get(sym, 0), c_syms.get(sym, 0)) for sym in ALL_RC_RELOC_SYMS
    }

    b_core = baseline["core_rc_total"]
    c_core = candidate["core_rc_total"]
    b_all = baseline["all_rc_box_total"]
    c_all = candidate["all_rc_box_total"]
    b_tot = baseline["total_relocations"]
    c_tot = candidate["total_relocations"]

    b_members = baseline.get("by_member", {})
    c_members = candidate.get("by_member", {})
    changed_members: list[dict[str, Any]] = []
    for member in sorted(set(b_members) | set(c_members)):
        bm = b_members.get(member, {"core_rc_total": 0, "all_rc_box_total": 0, "per_symbol": {}})
        cm = c_members.get(member, {"core_rc_total": 0, "all_rc_box_total": 0, "per_symbol": {}})
        cd = cm["core_rc_total"] - bm["core_rc_total"]
        ad = cm["all_rc_box_total"] - bm["all_rc_box_total"]
        if cd != 0 or ad != 0:
            changed_members.append(
                {
                    "member": member,
                    "baseline_core_rc": bm["core_rc_total"],
                    "candidate_core_rc": cm["core_rc_total"],
                    "core_rc_delta": cd,
                    "baseline_all_rc_box": bm["all_rc_box_total"],
                    "candidate_all_rc_box": cm["all_rc_box_total"],
                    "all_rc_box_delta": ad,
                }
            )
    changed_members.sort(key=lambda r: (r["core_rc_delta"], r["all_rc_box_delta"], r["member"]))

    return {
        "baseline_label": baseline_label,
        "candidate_label": candidate_label,
        "baseline_per_symbol": dict(b_syms),
        "candidate_per_symbol": dict(c_syms),
        "delta_by_symbol": delta_by_sym,
        "pct_delta_by_symbol": pct_by_sym,
        "baseline_core_rc_total": b_core,
        "candidate_core_rc_total": c_core,
        "core_rc_delta": c_core - b_core,
        "core_rc_pct_delta": _pct_delta(b_core, c_core),
        "baseline_all_rc_box_total": b_all,
        "candidate_all_rc_box_total": c_all,
        "all_rc_box_delta": c_all - b_all,
        "all_rc_box_pct_delta": _pct_delta(b_all, c_all),
        "baseline_total_relocations": b_tot,
        "candidate_total_relocations": c_tot,
        "total_relocations_delta": c_tot - b_tot,
        "changed_member_count": len(changed_members),
        "top_member_deltas": changed_members[:20],
    }


def build_pure_rt_via_stage_z20d(
    repo_root: Path,
    compiler: Path,
    work_dir: Path,
    *,
    jobs: int,
    timeout: int,
    compiler_env: dict[str, str] | None = None,
    json_mode: bool = False,
) -> tuple[Path, Path, set[str], set[str], dict[str, Any]]:
    """Build `libzed_rt_pure_full.a` + `z20a_start.o` via `stage_z20d.build_full_unified_archive`.

    Normalizes `zed$entry$` and `$`-mangled symbols when invoked with `s1_v25` or `s2` (HEAD)
    compilers while leaving `scripts/stage_z20d_zero_c_shim_cutover_gate.py` completely unmodified.
    """
    orig_timeout = z20d._CMD_TIMEOUT_SECS
    orig_z14_redefs = z20d.Z14_GAP_REDEFS
    orig_compile = z20d.compile_archive_zed_unit
    orig_emit_packed = z20d.emit_packed_elf64_from_zed

    z14_existing = next(
        (set(s[3]) for s in z20d.Z20A_ARCHIVE_ZED_UNITS if s[0] == "z14_coll_clo_io.o"),
        set(),
    )
    deduped_z14_redefs = tuple(p for p in orig_z14_redefs if p not in z14_existing)

    def _compat_compile_archive_zed_unit(
        rr: Path,
        comp: Path,
        obj_dir: Path,
        spec: tuple[str, str, bool, tuple[tuple[str, str], ...], tuple[str, ...]],
    ) -> tuple[str, set[str]]:
        oname, zrel, loc_mangled, redefs, loc_exact = spec
        obj = obj_dir / oname
        run_cmd(
            [str(comp), "emit-obj", str(rr / zrel), str(obj)],
            cwd=rr,
            env=compiler_env,
            timeout=timeout,
        )
        hdr = run_cmd(["readelf", "-h", str(obj)], timeout=timeout).stdout
        for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
            if tok not in hdr:
                raise PipelineAuditError(f"{obj}: readelf -h missing {tok!r}")

        defs = z20d.nm_defined_globals(obj)
        entry_syms = [s for s in defs if s.startswith("zed$entry$")]
        if entry_syms:
            src_txt = (rr / zrel).read_text(encoding="utf-8", errors="ignore")
            ec_map = {fn: cn for cn, fn in EXPORT_C_RE.findall(src_txt)}
            oc_ent = ["objcopy"]
            for s in sorted(entry_syms):
                fn = s[len("zed$entry$") :]
                if "$ov$" in fn:
                    continue
                target_sym = ec_map.get(fn, fn)
                if target_sym not in defs:
                    oc_ent.extend(["--redefine-sym", f"{s}={target_sym}"])
            if len(oc_ent) > 1:
                oc_ent.append(str(obj))
                run_cmd(oc_ent, cwd=rr, timeout=timeout)
                defs = z20d.nm_defined_globals(obj)

        to_loc = set(loc_exact) & defs
        to_loc |= {s for s in defs if "$" in s}
        if loc_mangled:
            to_loc |= {s for s in defs if "__" in s and not s.startswith("__rt_")}
        if to_loc:
            loc_file = obj_dir / f"{oname}.localize"
            loc_file.write_text("\n".join(sorted(to_loc)) + "\n", encoding="utf-8")
            run_cmd(["objcopy", f"--localize-symbols={loc_file}", str(obj)], cwd=rr, timeout=timeout)
            defs = z20d.nm_defined_globals(obj)

        if redefs:
            oc_re = ["objcopy"]
            seen_old: set[str] = set()
            for old, new in redefs:
                if old in defs and old not in seen_old:
                    oc_re.extend(["--redefine-sym", f"{old}={new}"])
                    seen_old.add(old)
            if len(oc_re) > 1:
                oc_re.append(str(obj))
                run_cmd(oc_re, cwd=rr, timeout=timeout)

        return oname, z20d.nm_undefs(obj)

    def _compat_emit_packed_elf64(
        rr: Path,
        comp: Path,
        zed_rel: str,
        fn_name: str,
        exact_len: int,
        runner_zed: Path,
        out_obj: Path,
    ) -> bytes:
        src = (rr / zed_rel).read_text(encoding="utf-8")
        runner_zed.write_text(src + f"\nmain() -> int = {fn_name}();\n", encoding="utf-8")
        proc = run_cmd([str(comp), "run", str(runner_zed)], cwd=rr, env=compiler_env, timeout=timeout)
        line = proc.stdout.strip()
        if not line.startswith("ok: main() => "):
            raise PipelineAuditError(
                f"unexpected pure-Zed emitter output for {zed_rel}: {line!r}"
            )
        packed_val = int(line.split("=>", 1)[1].strip())
        raw = packed_val.to_bytes((packed_val.bit_length() + 7) // 8, "little")
        if len(raw) < exact_len + 1 or raw[-1] != 1:
            raise PipelineAuditError(
                f"{zed_rel}: bad MSB sentinel or short output ({len(raw)} < {exact_len + 1})"
            )
        obj_bytes = raw[:exact_len]
        out_obj.write_bytes(obj_bytes)
        hdr = run_cmd(["readelf", "-h", str(out_obj)], timeout=timeout).stdout
        for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
            if tok not in hdr:
                raise PipelineAuditError(f"{out_obj}: readelf -h missing {tok!r}")
        return obj_bytes

    z20d._CMD_TIMEOUT_SECS = timeout
    z20d.Z14_GAP_REDEFS = deduped_z14_redefs
    z20d.compile_archive_zed_unit = _compat_compile_archive_zed_unit
    z20d.emit_packed_elf64_from_zed = _compat_emit_packed_elf64
    try:
        archive_a, start_o, arch_defs, arch_info = z20d.build_full_unified_archive(
            repo_root, compiler, work_dir, jobs=jobs, json_mode=json_mode
        )
    finally:
        z20d._CMD_TIMEOUT_SECS = orig_timeout
        z20d.Z14_GAP_REDEFS = orig_z14_redefs
        z20d.compile_archive_zed_unit = orig_compile
        z20d.emit_packed_elf64_from_zed = orig_emit_packed

    if arch_info["duplicate_globals"] != 0:
        raise PipelineAuditError(f"archive has duplicate globals: {arch_info['duplicate_globals']}")
    if arch_info["unresolved_internal_undefs"] != 0:
        raise PipelineAuditError(
            f"archive has unresolved internal undefs: {arch_info['unresolved_internal_undefs']}"
        )
    if arch_info["forbidden_c_shim_libc_undefs"] != 0:
        raise PipelineAuditError(
            f"archive has forbidden C-shim/libc undefs: {arch_info['forbidden_c_shim_libc_undefs']}"
        )

    start_defs = z20d.nm_defined_globals(start_o)
    if "_start" not in start_defs:
        raise PipelineAuditError(f"{start_o}: missing _start symbol")
    forbidden_defs = sorted(
        s
        for s in (arch_defs | start_defs)
        if s not in z20d.PURE_ZED_AUDIT_PREDICATES
        and (
            s in z20d.FORBIDDEN_EXACT_SYMS
            or any(tok in s.lower() for tok in z20d.FORBIDDEN_SYMBOL_SUBSTRS)
        )
    )
    if forbidden_defs:
        raise PipelineAuditError(
            f"forbidden C-shim/libc defined symbol(s) in pure-Zed runtime: {forbidden_defs[:15]}"
        )
    return archive_a, start_o, arch_defs, start_defs, arch_info


def audit_object_elf64_x64(
    label: str, obj_path: Path, *, timeout: int = DEFAULT_CMD_TIMEOUT_SECS
) -> dict[str, Any]:
    """Verify an emitted `.o` is a valid ELF64 relocatable X86-64 object."""
    if not obj_path.is_file() or obj_path.stat().st_size == 0:
        raise PipelineAuditError(f"[{label}] missing or empty object file: {obj_path}")
    hdr = run_cmd(["readelf", "-h", str(obj_path)], timeout=timeout).stdout
    for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
        if tok not in hdr:
            raise PipelineAuditError(f"[{label}] {obj_path}: readelf -h missing {tok!r}")
    return {
        "path": str(obj_path),
        "bytes": obj_path.stat().st_size,
        "sha256": sha256_file(obj_path),
    }


def verify_obj_symbol_closure(
    label: str, obj_path: Path, defined_all: set[str]
) -> dict[str, Any]:
    """Fail closed if an `.o` object requires any undefined symbol absent from the pure runtime."""
    undefs = z20d.nm_undefs(obj_path)
    missing = sorted(undefs - defined_all)
    if missing:
        raise PipelineAuditError(
            f"[{label}] pre-link symbol closure FAILED for {obj_path.name}: "
            f"{len(missing)} unresolved symbol(s): {missing[:20]}"
        )
    return {"undef_count": len(undefs), "missing_count": 0}


def audit_no_legacy_host_token_in_bytes(label: str, artifact_path: Path) -> dict[str, Any]:
    """Fail closed if legacy host-only compiler error token appears anywhere in binary bytes."""
    needle = LEGACY_HOST_ONLY_TOKEN.encode("utf-8")
    raw = artifact_path.read_bytes()
    hits = raw.count(needle)
    if hits > 0:
        raise PipelineAuditError(
            f"[{label}] forbidden legacy token {LEGACY_HOST_ONLY_TOKEN!r} leaked into "
            f"{artifact_path} ({hits} occurrence(s))"
        )
    return {"artifact": str(artifact_path), "legacy_token_hits": 0}


def audit_no_legacy_host_token_in_text(label: str, text: str) -> None:
    """Fail closed if legacy host-only compiler error token appears in CLI stdout/stderr."""
    if LEGACY_HOST_ONLY_TOKEN in text:
        raise PipelineAuditError(
            f"[{label}] forbidden legacy token {LEGACY_HOST_ONLY_TOKEN!r} leaked in output"
        )


def read_elf_text_section_bytes(
    elf_path: Path, *, timeout: int = DEFAULT_CMD_TIMEOUT_SECS
) -> int:
    """Extract `.text` section byte size from `readelf -S -W` (0 if absent)."""
    out = run_cmd(["readelf", "-S", "-W", str(elf_path)], timeout=timeout).stdout
    for line in out.splitlines():
        if ".text" not in line:
            continue
        m = re.search(
            r"\.text\s+PROGBITS\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+([0-9a-fA-F]+)",
            line,
        )
        if m:
            return int(m.group(1), 16)
    return 0


def audit_static_zero_shim_elf(
    label: str,
    exe_path: Path,
    *,
    require_verify_live_zero: bool = True,
    require_disasm_markers: bool = True,
    forbid_legacy_host_token: bool = False,
    timeout: int = DEFAULT_CMD_TIMEOUT_SECS,
) -> dict[str, Any]:
    """Strict ELF64 static Zero-C-Shim binary audit: 0 NEEDED, 0 PT_INTERP, 0 undefs, 0 libc."""
    if not exe_path.is_file() or exe_path.stat().st_size == 0:
        raise PipelineAuditError(f"[{label}] missing or empty binary: {exe_path}")
    st = exe_path.lstat()
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
        raise PipelineAuditError(f"[{label}] expected regular non-symlink binary: {exe_path}")

    hdr = run_cmd(["readelf", "-h", str(exe_path)], timeout=timeout).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            raise PipelineAuditError(f"[{label}] readelf -h missing {tok!r}")

    dyn = run_cmd(["readelf", "-d", str(exe_path)], timeout=timeout).stdout
    needed_lines = [l for l in dyn.splitlines() if "NEEDED" in l]
    if "no dynamic section" not in dyn.lower() or needed_lines:
        raise PipelineAuditError(
            f"[{label}] dynamic section / NEEDED entries forbidden (found {len(needed_lines)}):\n{dyn}"
        )

    phdrs = run_cmd(["readelf", "-l", str(exe_path)], timeout=timeout).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise PipelineAuditError(
            f"[{label}] forbidden PT_INTERP or PT_DYNAMIC program header:\n{phdrs}"
        )

    ldd_proc = run_cmd(["ldd", str(exe_path)], check=False, timeout=timeout)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise PipelineAuditError(
            f"[{label}] ldd did not confirm static executable:\n{ldd_out}"
        )

    undefs = z20d.nm_undefs(exe_path)
    if undefs:
        raise PipelineAuditError(
            f"[{label}] nm -u reported {len(undefs)} undefined symbol(s): {sorted(undefs)[:15]}"
        )

    defined_syms: set[str] = set()
    all_syms: set[str] = set()
    nm_proc = run_cmd(["nm", str(exe_path)], check=False, timeout=timeout)
    if nm_proc.returncode != 0:
        raise PipelineAuditError(
            f"[{label}] nm failed (stripped binaries not permitted before symbol audit): {nm_proc.stderr}"
        )
    for line in nm_proc.stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            all_syms.add(parts[2])
            if parts[1] != "U":
                defined_syms.add(parts[2])
        elif len(parts) == 2:
            all_syms.add(parts[1])

    req_syms = ["_start", "zed_main", "s1_init_argv", "s1_int_return_main"]
    if require_verify_live_zero:
        req_syms.extend(["g_s1_live_objects", "s1_verify_live_zero"])
    missing_req = [s for s in req_syms if s not in defined_syms]
    if missing_req:
        raise PipelineAuditError(f"[{label}] missing required runtime symbols: {missing_req}")

    def _is_pure_zed_module_mangled(sym: str) -> bool:
        return "$" in sym and not sym.startswith("zed$entry$")

    forbidden = [
        sym
        for sym in sorted(all_syms)
        if sym not in z20d.PURE_ZED_AUDIT_PREDICATES
        and not _is_pure_zed_module_mangled(sym)
        and (
            sym in z20d.FORBIDDEN_EXACT_SYMS
            or any(tok in sym.lower() for tok in z20d.FORBIDDEN_SYMBOL_SUBSTRS)
        )
    ]
    if forbidden:
        raise PipelineAuditError(
            f"[{label}] forbidden C-shim/libc symbol(s) found: {forbidden[:20]}"
        )

    if require_disasm_markers:
        start_disasm = run_cmd(
            ["objdump", "-d", "--disassemble=_start", str(exe_path)], timeout=timeout
        ).stdout
        for tok in ("<_start>:", "syscall", "$0xe7"):
            if tok not in start_disasm:
                raise PipelineAuditError(f"[{label}] objdump _start disassembly missing {tok!r}")
        zed_main_disasm = run_cmd(
            ["objdump", "-d", "--disassemble=zed_main", str(exe_path)], timeout=timeout
        ).stdout
        if "<zed_main>:" not in zed_main_disasm:
            raise PipelineAuditError(f"[{label}] objdump disassembly missing '<zed_main>:'")
        if require_verify_live_zero:
            verify_disasm = run_cmd(
                ["objdump", "-d", "--disassemble=s1_verify_live_zero", str(exe_path)],
                timeout=timeout,
            ).stdout
            if "<s1_verify_live_zero>:" not in verify_disasm:
                raise PipelineAuditError(
                    f"[{label}] objdump disassembly missing '<s1_verify_live_zero>:'"
                )

    legacy_hits = 0
    if forbid_legacy_host_token:
        audit_no_legacy_host_token_in_bytes(label, exe_path)

    return {
        "bytes": exe_path.stat().st_size,
        "text_bytes": read_elf_text_section_bytes(exe_path, timeout=timeout),
        "sha256": sha256_file(exe_path),
        "needed_count": 0,
        "pt_interp_count": 0,
        "pt_dynamic_count": 0,
        "undef_count": 0,
        "defined_symbol_count": len(defined_syms),
        "forbidden_sym_count": 0,
        "legacy_host_token_hits": legacy_hits,
    }


def _first_differing_byte_offset(path_a: Path, path_b: Path) -> int:
    offset = 0
    with path_a.open("rb") as fa, path_b.open("rb") as fb:
        while True:
            ca = fa.read(65536)
            cb = fb.read(65536)
            if ca != cb:
                limit = min(len(ca), len(cb))
                for idx in range(limit):
                    if ca[idx] != cb[idx]:
                        return offset + idx
                return offset + limit
            if not ca:
                return -1
            offset += len(ca)


def verify_fixpoint_equal(
    s3_obj: Path,
    s4_obj: Path,
    *,
    s3_exe: Path | None = None,
    s4_exe: Path | None = None,
    s2_obj: Path | None = None,
) -> dict[str, Any]:
    """Fail closed unless `sha256(s3.o) == sha256(s4.o)` (and `s3 == s4` if linked)."""
    for lbl, p in (("s3.o", s3_obj), ("s4.o", s4_obj)):
        if not p.is_file() or p.stat().st_size == 0:
            raise PipelineAuditError(f"fixpoint check failed: missing or empty {lbl}: {p}")

    s3_o_sha = sha256_file(s3_obj)
    s4_o_sha = sha256_file(s4_obj)
    s3_o_sz = s3_obj.stat().st_size
    s4_o_sz = s4_obj.stat().st_size
    if s3_o_sha != s4_o_sha or s3_o_sz != s4_o_sz:
        diff_off = _first_differing_byte_offset(s3_obj, s4_obj)
        raise PipelineAuditError(
            f"BOOT v27 FIXPOINT FAILURE: s3.o != s4.o! "
            f"s3.o=({s3_o_sz}B sha256={s3_o_sha}) vs s4.o=({s4_o_sz}B sha256={s4_o_sha}), "
            f"first_diff_offset={diff_off}"
        )

    res: dict[str, Any] = {
        "s3_o_sha256": s3_o_sha,
        "s4_o_sha256": s4_o_sha,
        "s3_o_bytes": s3_o_sz,
        "s4_o_bytes": s4_o_sz,
        "s3_o_eq_s4_o": True,
        "zero_leak_strict_env": True,
    }

    if s2_obj is not None and s2_obj.is_file():
        s2_o_sha = sha256_file(s2_obj)
        res["s2_o_sha256"] = s2_o_sha
        res["s2_o_bytes"] = s2_obj.stat().st_size
        res["s2_o_eq_s3_o"] = s2_o_sha == s3_o_sha

    if s3_exe is not None and s4_exe is not None:
        s3_sha = sha256_file(s3_exe)
        s4_sha = sha256_file(s4_exe)
        if s3_sha != s4_sha or s3_exe.stat().st_size != s4_exe.stat().st_size:
            diff_off = _first_differing_byte_offset(s3_exe, s4_exe)
            raise PipelineAuditError(
                f"BOOT v27 FIXPOINT FAILURE: linked s3 != s4! "
                f"s3=({s3_exe.stat().st_size}B sha256={s3_sha}) vs "
                f"s4=({s4_exe.stat().st_size}B sha256={s4_sha}), first_diff_offset={diff_off}"
            )
        res["s3_sha256"] = s3_sha
        res["s4_sha256"] = s4_sha
        res["s3_bytes"] = s3_exe.stat().st_size
        res["s4_bytes"] = s4_exe.stat().st_size
        res["s3_eq_s4"] = True

    return res


def audit_4bin_nm_symbol_separation(
    bin_spec: dict[str, Any],
    artifact_path: Path,
    *,
    timeout: int = DEFAULT_CMD_TIMEOUT_SECS,
) -> dict[str, Any]:
    """Audit `nm --defined-only` proving static tree-shaking isolated each standalone binary."""
    nm_out = run_cmd(["nm", "--defined-only", str(artifact_path)], timeout=timeout).stdout
    syms = sorted(
        {
            parts[2]
            for line in nm_out.splitlines()
            for parts in [line.split()]
            if len(parts) >= 3
        }
    )
    allowed_meta: frozenset[str] = bin_spec["allowed_metadata_syms"]
    forbidden_tokens: tuple[str, ...] = bin_spec["forbidden_nm_tokens"]
    hits: list[str] = []
    meta_notes: list[str] = []
    for sym in syms:
        low = sym.lower()
        if sym in allowed_meta or "target_emit_options_kintex7" in low:
            meta_notes.append(sym)
            continue
        if any(tok in low for tok in forbidden_tokens):
            hits.append(sym)
        elif bin_spec["name"] == "zedc" and "kintex7" in low:
            hits.append(sym)
    if hits:
        raise PipelineAuditError(
            f"tree-shake nm symbol separation FAILED for {bin_spec['name']} "
            f"({artifact_path.name}): forbidden symbol(s) present: {hits[:15]}"
        )
    return {
        "binary": bin_spec["name"],
        "artifact": artifact_path.name,
        "defined_symbol_count": len(syms),
        "forbidden_hits": 0,
        "inert_metadata_symbols": meta_notes,
        "ok": True,
    }


def verify_4bin_tree_shake_size_delta(
    bin_sizes: dict[str, int],
    *,
    obj_sizes: dict[str, int] | None = None,
    text_sizes: dict[str, int] | None = None,
) -> dict[str, Any]:
    """Verify `zedc` is strictly smaller than `zedc-cross` (proving cross-target tree-shaking)."""
    required = ("zedc", "zedc-cross", "zedi", "zedsh")
    for name in required:
        if name not in bin_sizes or bin_sizes[name] <= 0:
            raise PipelineAuditError(
                f"invalid binary size telemetry for {name!r}: {bin_sizes.get(name)!r}"
            )

    zedc_b = bin_sizes["zedc"]
    cross_b = bin_sizes["zedc-cross"]
    if zedc_b >= cross_b:
        raise PipelineAuditError(
            f"tree-shaking size regression: host-only `zedc` ({zedc_b}B) is NOT strictly smaller "
            f"than `zedc-cross` ({cross_b}B)! Cross-target code leaked into `zedc`."
        )
    saved_b = cross_b - zedc_b
    saved_pct = round(100.0 * saved_b / cross_b, 2)

    report: dict[str, Any] = {
        "bin_bytes": dict(bin_sizes),
        "zedc_smaller_than_zedc_cross": True,
        "zedc_vs_zedc_cross_saved_bytes": saved_b,
        "zedc_vs_zedc_cross_saved_pct": saved_pct,
        "zedi_vs_zedc_cross_saved_bytes": cross_b - bin_sizes["zedi"],
        "zedsh_vs_zedc_cross_saved_bytes": cross_b - bin_sizes["zedsh"],
    }

    if obj_sizes is not None:
        for name in required:
            if name not in obj_sizes or obj_sizes[name] <= 0:
                raise PipelineAuditError(
                    f"invalid object size telemetry for {name!r}: {obj_sizes.get(name)!r}"
                )
        if obj_sizes["zedc"] >= obj_sizes["zedc-cross"]:
            raise PipelineAuditError(
                f"tree-shaking .o size regression: `zedc.o` ({obj_sizes['zedc']}B) >= "
                f"`zedc-cross.o` ({obj_sizes['zedc-cross']}B)"
            )
        report["obj_bytes"] = dict(obj_sizes)
        report["zedc_o_vs_zedc_cross_o_saved_bytes"] = (
            obj_sizes["zedc-cross"] - obj_sizes["zedc"]
        )
        report["zedc_o_vs_zedc_cross_o_saved_pct"] = round(
            100.0 * (obj_sizes["zedc-cross"] - obj_sizes["zedc"]) / obj_sizes["zedc-cross"],
            2,
        )

    if text_sizes is not None:
        report["text_bytes"] = dict(text_sizes)
        if text_sizes.get("zedc", 0) > 0 and text_sizes.get("zedc-cross", 0) > 0:
            report["zedc_text_vs_zedc_cross_text_saved_bytes"] = (
                text_sizes["zedc-cross"] - text_sizes["zedc"]
            )

    return report


def verify_4bin_cli_disjointness(
    bin_dir: Path, *, timeout: int = DEFAULT_CMD_TIMEOUT_SECS
) -> dict[str, Any]:
    """Run live CLI option disjointness & zero-leak checks on all 4 standalone binaries."""
    env_strict = dict(STRICT_ZERO_LEAK_ENV)

    def _exec(bname: str, argv: list[str], *, expect_rc: int | None = 0) -> subprocess.CompletedProcess[str]:
        exe = bin_dir / bname
        if not exe.is_file() or not os.access(exe, os.X_OK):
            raise PipelineAuditError(f"missing executable binary for CLI audit: {exe}")
        proc = run_cmd([str(exe), *argv], env=env_strict, check=False, timeout=timeout)
        if proc.returncode == 86:
            raise PipelineAuditError(
                f"LEAK TRAP (rc=86, g_s1_live_objects != 0) running `{bname} {' '.join(argv)}`"
            )
        audit_no_legacy_host_token_in_text(f"{bname} {' '.join(argv)} stdout", proc.stdout)
        audit_no_legacy_host_token_in_text(f"{bname} {' '.join(argv)} stderr", proc.stderr)
        if expect_rc is not None and proc.returncode != expect_rc:
            raise PipelineAuditError(
                f"`{bname} {' '.join(argv)}` returned rc={proc.returncode}, expected {expect_rc}\n"
                f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
            )
        return proc

    # 1. zedc (host-only static): NO --target/--backend-dir/--list-backends/--part/--emit
    v_zedc = _exec("zedc", ["--version"], expect_rc=0)
    h_zedc = _exec("zedc", ["--help"], expect_rc=0)
    t_zedc = _exec("zedc", ["build", "--target", "aarch64-linux", "a.zed"], expect_rc=2)
    if v_zedc.stderr or "host-only static" not in v_zedc.stdout:
        raise PipelineAuditError(
            f"unexpected `zedc --version` output: stdout={v_zedc.stdout!r} stderr={v_zedc.stderr!r}"
        )
    if h_zedc.stderr:
        raise PipelineAuditError(f"`zedc --help` wrote unexpected stderr: {h_zedc.stderr!r}")
    for forbidden_flag in ("--target", "--backend-dir", "--list-backends", "--part", "--emit"):
        if forbidden_flag in h_zedc.stdout:
            raise PipelineAuditError(
                f"host-only `zedc --help` leaked cross-compiler flag {forbidden_flag!r}"
            )
    if "unrecognized option" not in t_zedc.stderr.lower():
        raise PipelineAuditError(
            f"host-only `zedc build --target ...` did not reject as unrecognized option: {t_zedc.stderr!r}"
        )

    # 2. zedc-cross: HAS --target/--backend-dir/--list-backends/--part/--emit; non-bin/lib search dirs
    v_cross = _exec("zedc-cross", ["--version"], expect_rc=0)
    h_cross = _exec("zedc-cross", ["--help"], expect_rc=0)
    lb_cross = _exec("zedc-cross", ["--list-backends", "--json"], expect_rc=0)
    if v_cross.stderr or "zedc-cross" not in v_cross.stdout:
        raise PipelineAuditError(
            f"unexpected `zedc-cross --version`: stdout={v_cross.stdout!r} stderr={v_cross.stderr!r}"
        )
    if h_cross.stderr:
        raise PipelineAuditError(f"`zedc-cross --help` wrote unexpected stderr: {h_cross.stderr!r}")
    for req_flag in ("--target", "--backend-dir", "--list-backends", "--part", "--emit"):
        if req_flag not in h_cross.stdout:
            raise PipelineAuditError(
                f"`zedc-cross --help` missing required cross flag {req_flag!r}"
            )
    if lb_cross.stderr:
        raise PipelineAuditError(
            f"`zedc-cross --list-backends --json` wrote unexpected stderr: {lb_cross.stderr!r}"
        )
    try:
        lb_data = json.loads(lb_cross.stdout)
    except json.JSONDecodeError as exc:
        raise PipelineAuditError(
            f"`zedc-cross --list-backends --json` emitted invalid JSON: {exc}\n{lb_cross.stdout}"
        ) from exc
    search_dirs = lb_data.get("search_dirs", lb_data.get("dirs", []))
    for d in search_dirs:
        if has_forbidden_bin_lib_path(str(d)):
            raise PipelineAuditError(
                f"`zedc-cross --list-backends` search_dir violates non-bin/lib invariant: {d!r}"
            )
    be_libs = lb_data.get("be_libs", [])
    os_libs = lb_data.get("os_libs", [])
    be_count = len(be_libs) if isinstance(be_libs, list) else int(lb_data.get("be_count", 0))
    os_count = len(os_libs) if isinstance(os_libs, list) else int(lb_data.get("os_count", 0))
    if be_count != 8 or os_count != 4:
        raise PipelineAuditError(
            f"`zedc-cross --list-backends --json` expected 8 be + 4 os libs, got be={be_count} os={os_count}"
        )

    # 3. zedi: HAS -e/--eval, NO --target/--list-backends/-c <CODE>, rejects --target rc=2
    v_zedi = _exec("zedi", ["--version"], expect_rc=0)
    h_zedi = _exec("zedi", ["--help"], expect_rc=0)
    t_zedi = _exec("zedi", ["--target", "x86_64-linux"], expect_rc=2)
    e_zedi = _exec("zedi", ["-e", "21 * 2"], expect_rc=0)
    if v_zedi.stderr or "zedi" not in v_zedi.stdout:
        raise PipelineAuditError(
            f"unexpected `zedi --version`: stdout={v_zedi.stdout!r} stderr={v_zedi.stderr!r}"
        )
    if h_zedi.stderr or "--eval" not in h_zedi.stdout or "--target" in h_zedi.stdout:
        raise PipelineAuditError(
            f"`zedi --help` failed CLI isolation check: stdout={h_zedi.stdout!r} stderr={h_zedi.stderr!r}"
        )
    if "-c <CODE>" in h_zedi.stdout or "--list-backends" in h_zedi.stdout:
        raise PipelineAuditError("`zedi --help` leaked foreign zedsh/cross option")
    if e_zedi.stderr or e_zedi.stdout != "42\n":
        raise PipelineAuditError(
            f"`zedi -e '21 * 2'` expected '42\\n', got stdout={e_zedi.stdout!r} stderr={e_zedi.stderr!r}"
        )

    # 4. zedsh: HAS -c <CODE>, NO --target/--list-backends/--eval, rejects --target rc=2
    v_zedsh = _exec("zedsh", ["--version"], expect_rc=0)
    h_zedsh = _exec("zedsh", ["--help"], expect_rc=0)
    t_zedsh = _exec("zedsh", ["--target", "x86_64-linux"], expect_rc=2)
    c_zedsh = _exec("zedsh", ["-c", "21 * 2"], expect_rc=0)
    if v_zedsh.stderr or "zedsh" not in v_zedsh.stdout:
        raise PipelineAuditError(
            f"unexpected `zedsh --version`: stdout={v_zedsh.stdout!r} stderr={v_zedsh.stderr!r}"
        )
    if h_zedsh.stderr or "-c" not in h_zedsh.stdout or "--target" in h_zedsh.stdout:
        raise PipelineAuditError(
            f"`zedsh --help` failed CLI isolation check: stdout={h_zedsh.stdout!r} stderr={h_zedsh.stderr!r}"
        )
    if "--eval" in h_zedsh.stdout or "--list-backends" in h_zedsh.stdout:
        raise PipelineAuditError("`zedsh --help` leaked foreign zedi/cross option")
    if c_zedsh.stderr or c_zedsh.stdout != "42\n":
        raise PipelineAuditError(
            f"`zedsh -c '21 * 2'` expected '42\\n', got stdout={c_zedsh.stdout!r} stderr={c_zedsh.stderr!r}"
        )

    # 5. All 4 --help banners must be pairwise distinct.
    helps = {
        "zedc": h_zedc.stdout,
        "zedc-cross": h_cross.stdout,
        "zedi": h_zedi.stdout,
        "zedsh": h_zedsh.stdout,
    }
    if len(set(helps.values())) != 4:
        raise PipelineAuditError("4 standalone binaries did not emit 4 distinct --help banners")

    return {
        "ok": True,
        "zero_leaks_verified": True,
        "zero_legacy_host_only_token": True,
        "distinct_help_banners": 4,
        "zedc": {
            "version": v_zedc.stdout.strip(),
            "has_target_in_help": False,
            "target_reject_rc": t_zedc.returncode,
        },
        "zedc-cross": {
            "version": v_cross.stdout.strip(),
            "has_target_in_help": True,
            "be_count": be_count,
            "os_count": os_count,
            "search_dirs": search_dirs,
        },
        "zedi": {
            "version": v_zedi.stdout.strip(),
            "has_target_in_help": False,
            "target_reject_rc": t_zedi.returncode,
            "eval_smoke_ok": True,
        },
        "zedsh": {
            "version": v_zedsh.stdout.strip(),
            "has_target_in_help": False,
            "target_reject_rc": t_zedsh.returncode,
            "cmd_smoke_ok": True,
        },
    }


def audit_zabi_v1_plugin_so(
    so_path: Path,
    expected_stem: str,
    *,
    timeout: int = DEFAULT_CMD_TIMEOUT_SECS,
) -> dict[str, Any]:
    """Audit one pure-Zed `ZABI v1` `.so` plugin: ELF64 DYN X86-64, 0 NEEDED, exact 3 exports."""
    if not so_path.is_file() or so_path.stat().st_size == 0:
        raise PipelineAuditError(f"missing or empty ZABI v1 plugin: {so_path}")
    if has_forbidden_bin_lib_path(str(so_path)):
        raise PipelineAuditError(f"ZABI v1 plugin placed in forbidden bin/lib path: {so_path}")

    hdr = run_cmd(["readelf", "-h", str(so_path)], timeout=timeout).stdout
    for tok in ("ELF64", "DYN (Shared object file)", "X86-64"):
        if tok not in hdr:
            raise PipelineAuditError(f"[{expected_stem}] readelf -h missing {tok!r}")

    dyn = run_cmd(["readelf", "-d", str(so_path)], timeout=timeout).stdout
    needed = [l for l in dyn.splitlines() if "NEEDED" in l]
    if needed:
        raise PipelineAuditError(
            f"[{expected_stem}] pure-Zed ZABI v1 plugin has forbidden NEEDED deps: {needed}"
        )
    expected_soname = f"[{expected_stem}.so]"
    if expected_soname not in dyn:
        raise PipelineAuditError(
            f"[{expected_stem}] readelf -d missing SONAME {expected_soname}:\n{dyn}"
        )

    phdrs = run_cmd(["readelf", "-l", str(so_path)], timeout=timeout).stdout
    if "INTERP" in phdrs:
        raise PipelineAuditError(f"[{expected_stem}] plugin has forbidden PT_INTERP")

    nm_def = run_cmd(["nm", "-D", "--defined-only", str(so_path)], timeout=timeout).stdout
    exported = sorted(
        {
            parts[2]
            for line in nm_def.splitlines()
            for parts in [line.split()]
            if len(parts) >= 3
        }
    )
    missing_exp = [sym for sym in ZABI_V1_REQUIRED_EXPORTS if sym not in exported]
    zabi_syms = [s for s in exported if s.startswith("__zed_zabi_v1_")]
    if missing_exp or len(zabi_syms) != 3 or exported != sorted(ZABI_V1_REQUIRED_EXPORTS):
        raise PipelineAuditError(
            f"[{expected_stem}] ZABI v1 export contract violation: "
            f"missing={missing_exp} exported={exported}"
        )

    nm_u = run_cmd(["nm", "-D", "-u", str(so_path)], timeout=timeout).stdout
    undefs = [
        parts[1]
        for line in nm_u.splitlines()
        for parts in [line.split()]
        if len(parts) == 2 and parts[0] == "U"
    ]
    if undefs:
        raise PipelineAuditError(
            f"[{expected_stem}] ZABI v1 plugin has unresolved dynamic symbols: {undefs}"
        )

    raw = so_path.read_bytes()
    if ZABI_V1_MANIFEST_MAGIC not in raw:
        raise PipelineAuditError(
            f"[{expected_stem}] plugin missing 128-byte ZABI v1 manifest magic bytes"
        )

    return {
        "stem": expected_stem,
        "kind": "be" if expected_stem.startswith("libzed_be_") else "os",
        "path": str(so_path),
        "bytes": so_path.stat().st_size,
        "sha256": sha256_file(so_path),
        "soname": f"{expected_stem}.so",
        "needed_count": 0,
        "pt_interp_count": 0,
        "undef_count": 0,
        "zabi_exports": exported,
        "manifest_magic_ok": True,
    }


def assert_zero_bin_lib_under_out_dir(out_dir: Path) -> None:
    """Recursively verify ZERO `bin/lib` or `bin/lib64` paths exist under `out_dir`."""
    for child in out_dir.rglob("*"):
        rel = child.relative_to(out_dir).as_posix()
        if has_forbidden_bin_lib_path(rel):
            raise PipelineAuditError(
                f"forbidden bin/lib layout artifact discovered under out-dir: {child}"
            )
    for bad in (out_dir / "bin" / "lib", out_dir / "bin" / "lib64"):
        if bad.exists() or bad.is_symlink():
            raise PipelineAuditError(f"forbidden bin/lib directory exists: {bad}")


def audit_12_zabi_plugins_dir(
    out_dir: Path, *, timeout: int = DEFAULT_CMD_TIMEOUT_SECS
) -> dict[str, Any]:
    """Audit all 12 pure-Zed `ZABI v1` `.so` plugins under `<out-dir>/lib/zed/backends/`."""
    assert_zero_bin_lib_under_out_dir(out_dir)
    backends_dir = out_dir / "lib" / "zed" / "backends"
    if has_forbidden_bin_lib_path(str(backends_dir)):
        raise PipelineAuditError(f"forbidden backends_dir path: {backends_dir}")
    if not backends_dir.is_dir():
        raise PipelineAuditError(f"missing backends plugin directory: {backends_dir}")

    audited: list[dict[str, Any]] = []
    for stem in CANONICAL_12_STEMS:
        audited.append(audit_zabi_v1_plugin_so(backends_dir / f"{stem}.so", stem, timeout=timeout))

    return {
        "backends_dir": str(backends_dir),
        "zero_bin_lib_layout": True,
        "c_compiler_invocations": 0,
        "plugin_count": len(audited),
        "be_count": sum(1 for p in audited if p["kind"] == "be"),
        "os_count": sum(1 for p in audited if p["kind"] == "os"),
        "plugins": audited,
    }


def build_dry_run_plan(
    repo_root: Path,
    stage0: Path,
    out_dir: Path,
    *,
    jobs: int,
    allow_shim_present: bool,
    ld_override: str | None = None,
) -> dict[str, Any]:
    """Validate prerequisites & return a complete structured 6-stage dry-run plan without building."""
    resolved_out = validate_out_dir_prefix(out_dir)
    shim_check = check_legacy_c_shims_absent(repo_root, allow_shim_present=allow_shim_present)
    prereqs = check_host_prerequisites(repo_root, stage0, ld_override=ld_override)
    ld_bin = prereqs["ld_bin"]

    boot_dir = resolved_out / "boot"
    bin_dir = resolved_out / "bin"
    rt_dir = resolved_out / "lib" / "zed" / "rt"
    backends_dir = resolved_out / "lib" / "zed" / "backends"
    receipt_path = resolved_out / "boot_v27_receipt.json"

    s1_ar = boot_dir / "libzed_rt_pure_full.a"
    s1_st = boot_dir / "z20a_start.o"
    s2_o = boot_dir / "s2.o"
    s2_exe = boot_dir / "s2"
    v27_ar = boot_dir / "libzed_rt_pure_full_v27.a"
    v27_st = boot_dir / "z20a_start_v27.o"
    s3_o = boot_dir / "s3.o"
    s3_exe = boot_dir / "s3"
    s4_o = boot_dir / "s4.o"
    s4_exe = boot_dir / "s4"

    four_bin_plans = []
    for spec in STANDALONE_4BIN_SPECS:
        name = spec["name"]
        obj_p = boot_dir / f"{name}.o"
        exe_p = bin_dir / name
        four_bin_plans.append(
            {
                "name": name,
                "entrypoint": spec["main_zed"],
                "emit_cmd": [str(s3_exe), "emit-obj", spec["main_zed"], str(obj_p)],
                "link_cmd": build_static_link_cmd(ld_bin, v27_st, obj_p, v27_ar, exe_p),
                "output": str(exe_p),
            }
        )

    plugin_cmd = [
        "bash",
        str(repo_root / BUILD_BACKEND_DYNLIBS_REL),
        "--out-dir",
        str(resolved_out),
        "--format",
        "elf",
        "--arch",
        "x86_64",
        "--zero-c-shim",
        "--compiler",
        str(s3_exe),
        "--ld",
        ld_bin,
    ]

    return {
        "schema": DRY_RUN_SCHEMA,
        "dry_run": True,
        "ok": True,
        "repo_root": str(repo_root),
        "out_dir": str(resolved_out),
        "jobs": jobs,
        "linker": ld_bin,
        "c_compiler_invocations": 0,
        "zero_c_shim": True,
        "strict_zero_leak_env": dict(STRICT_ZERO_LEAK_ENV),
        "stage0": {
            "path": prereqs["stage0_path"],
            "sha256": prereqs["stage0_sha256"],
            "bytes": prereqs["stage0_bytes"],
        },
        "stages": {
            "stage1_legacy_shim_and_rt": {
                "shim_check": shim_check,
                "builder": "scripts/stage_z20d_zero_c_shim_cutover_gate.py:build_full_unified_archive",
                "outputs": [str(s1_ar), str(s1_st)],
                "captures_readelf_r_rc_baseline": True,
            },
            "stage2_s2": {
                "entrypoint": STAGE1_DRIVER_MAIN_REL,
                "emit_cmd": [prereqs["stage0_path"], "emit-obj", STAGE1_DRIVER_MAIN_REL, str(s2_o)],
                "link_cmd": build_static_link_cmd(ld_bin, s1_st, s2_o, s1_ar, s2_exe),
                "audits": ["0 NEEDED", "0 PT_INTERP", "0 libc/C-shim", "s2 --version rc=0 (0 leaks)"],
            },
            "stage3_4_fixpoint": {
                "rebuild_rt_with": str(s2_exe),
                "rt_outputs": [str(v27_ar), str(v27_st), str(rt_dir / "libzed_rt_pure.a"), str(rt_dir / "zed_start.o")],
                "captures_readelf_r_rc_delta_vs_stage0": True,
                "s3_emit_cmd": [str(s2_exe), "emit-obj", STAGE1_DRIVER_MAIN_REL, str(s3_o)],
                "s3_link_cmd": build_static_link_cmd(ld_bin, v27_st, s3_o, v27_ar, s3_exe),
                "s4_emit_cmd": [str(s3_exe), "emit-obj", STAGE1_DRIVER_MAIN_REL, str(s4_o)],
                "s4_link_cmd": build_static_link_cmd(ld_bin, v27_st, s4_o, v27_ar, s4_exe),
                "fixpoint_assertions": ["sha256(s3.o) == sha256(s4.o)", "sha256(s3) == sha256(s4)"],
            },
            "stage5_standalone_4bins": {
                "bin_dir": str(bin_dir),
                "forbids_legacy_token": LEGACY_HOST_ONLY_TOKEN,
                "binaries": four_bin_plans,
                "audits": [
                    "distinct CLI option sets (zedc --help NO --target, zedc-cross --help HAS --target)",
                    "0 NEEDED, 0 PT_INTERP, 0 leaks",
                    "nm tree-shake symbol separation",
                    "size(zedc) < size(zedc-cross) tree-shaking delta",
                ],
            },
            "stage6_zabi_v1_plugins": {
                "backends_dir": str(backends_dir),
                "forbids_bin_lib": True,
                "command": plugin_cmd,
                "expected_plugins": [str(backends_dir / f"{s}.so") for s in CANONICAL_12_STEMS],
                "receipt_path": str(receipt_path),
            },
        },
    }


def _git_head_short(repo_root: Path) -> str:
    proc = run_cmd(["git", "-C", str(repo_root), "rev-parse", "--short=12", "HEAD"], check=False, timeout=15)
    return proc.stdout.strip() if proc.returncode == 0 and proc.stdout.strip() else "unknown"


def _write_json_atomic(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2, sort_keys=False)
            fh.write("\n")
        os.chmod(tmp_name, 0o644)
        os.replace(tmp_name, path)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise


def run_pipeline(
    repo_root: Path,
    stage0: Path,
    out_dir: Path,
    *,
    jobs: int,
    allow_shim_present: bool,
    ld_override: str | None = None,
    timeout: int = DEFAULT_CMD_TIMEOUT_SECS,
    selfhost_timeout: int = DEFAULT_SELFHOST_TIMEOUT_SECS,
    json_mode: bool = False,
    keep_workdir: bool = False,
) -> dict[str, Any]:
    """Execute all 6 stages of the hermetic Zero-C-Shim BOOT v27 + 4-bins + 12 ZABI pipeline."""
    t_start = time.monotonic()
    timings: dict[str, float] = {}

    resolved_out = validate_out_dir_prefix(out_dir)
    prereqs = check_host_prerequisites(repo_root, stage0, ld_override=ld_override)
    ld_bin = prereqs["ld_bin"]

    # Stage 1: Legacy C-shim guard + build libzed_rt_pure_full.a & z20a_start.o via stage_z20d
    t1 = time.monotonic()
    shim_check = check_legacy_c_shims_absent(repo_root, allow_shim_present=allow_shim_present)
    stage0_ver = run_cmd([str(stage0), "--version"], check=False, timeout=timeout).stdout.strip()
    log_msg(
        f"[Stage 1/6] Legacy C-shim guard OK (clean={shim_check['zero_c_shim_repo_clean']}, "
        f"present={len(shim_check['legacy_c_shims_present'])}); building libzed_rt_pure_full.a "
        f"+ z20a_start.o via stage_z20d with stage0={stage0} (jobs={jobs})...",
        json_mode=json_mode,
    )

    boot_dir = resolved_out / "boot"
    bin_dir = resolved_out / "bin"
    rt_dir = resolved_out / "lib" / "zed" / "rt"
    backends_dir = resolved_out / "lib" / "zed" / "backends"
    boot_dir.mkdir(parents=True, exist_ok=True)
    bin_dir.mkdir(parents=True, exist_ok=True)
    rt_dir.mkdir(parents=True, exist_ok=True)

    work_dir = Path(tempfile.mkdtemp(prefix="boot_v27_zero_c_shim_"))
    try:
        s1_work = work_dir / "stage1_rt"
        s1_work.mkdir(parents=True, exist_ok=True)
        s1_ar_tmp, s1_st_tmp, s1_arch_defs, s1_start_defs, s1_arch_info = (
            build_pure_rt_via_stage_z20d(
                repo_root,
                stage0,
                s1_work,
                jobs=jobs,
                timeout=timeout,
                compiler_env=None,
                json_mode=json_mode,
            )
        )
        s1_ar = boot_dir / "libzed_rt_pure_full.a"
        s1_st = boot_dir / "z20a_start.o"
        shutil.copy2(s1_ar_tmp, s1_ar)
        shutil.copy2(s1_st_tmp, s1_st)
        s1_defined_all = s1_arch_defs | s1_start_defs
        s1_rt_relocs = audit_readelf_rc_relocs(s1_ar, timeout=timeout)
        timings["stage1_sec"] = round(time.monotonic() - t1, 2)
        log_msg(
            f"[Stage 1/6] PASS: libzed_rt_pure_full.a ({s1_ar.stat().st_size}B, "
            f"{s1_arch_info['member_count']} members, {s1_arch_info['unique_global_count']} globals, "
            f"core_rc_relocs={s1_rt_relocs['core_rc_total']}) + z20a_start.o ({s1_st.stat().st_size}B) "
            f"[{timings['stage1_sec']}s]",
            json_mode=json_mode,
        )

        # Stage 2 (s2): Emit stage1_driver/main.zed -> s2.o via --stage0, link s2 via ld.lld -static -nostdlib
        t2 = time.monotonic()
        s2_o = boot_dir / "s2.o"
        s2_exe = boot_dir / "s2"
        log_msg(
            f"[Stage 2/6] Emitting {STAGE1_DRIVER_MAIN_REL} -> {s2_o.name} via stage0...",
            json_mode=json_mode,
        )
        run_cmd(
            [str(stage0), "emit-obj", STAGE1_DRIVER_MAIN_REL, str(s2_o)],
            cwd=repo_root,
            timeout=selfhost_timeout,
        )
        s2_o_audit = audit_object_elf64_x64("stage2/s2.o", s2_o, timeout=timeout)
        verify_obj_symbol_closure("stage2/s2.o", s2_o, s1_defined_all)
        s2_o_relocs = audit_readelf_rc_relocs(s2_o, timeout=timeout)

        run_cmd(build_static_link_cmd(ld_bin, s1_st, s2_o, s1_ar, s2_exe), cwd=repo_root, timeout=timeout)
        s2_exe.chmod(0o755)
        s2_elf_audit = audit_static_zero_shim_elf("stage2/s2", s2_exe, timeout=timeout)
        s2_ver_proc = run_cmd([str(s2_exe), "--version"], env=dict(STRICT_ZERO_LEAK_ENV), timeout=timeout)
        if s2_ver_proc.stderr:
            raise PipelineAuditError(f"stage2 s2 --version unexpected stderr: {s2_ver_proc.stderr!r}")
        timings["stage2_sec"] = round(time.monotonic() - t2, 2)
        log_msg(
            f"[Stage 2/6] PASS: s2 ({s2_elf_audit['bytes']}B, sha256={s2_elf_audit['sha256'][:16]}..., "
            f"0 NEEDED, 0 PT_INTERP, 0 libc, version={s2_ver_proc.stdout.strip()!r}) [{timings['stage2_sec']}s]",
            json_mode=json_mode,
        )

        # Stage 3 & Stage 4: Rebuild libzed_rt_pure_full_v27.a with s2, emit s3.o via s2, link s3,
        # emit s4.o via s3, link s4, assert byte-identical sha256(s3.o) == sha256(s4.o) + 0 leaks!
        t3 = time.monotonic()
        log_msg(
            "[Stage 3/6] Rebuilding libzed_rt_pure_full_v27.a + z20a_start_v27.o with s2 "
            "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1)...",
            json_mode=json_mode,
        )
        s3_rt_work = work_dir / "stage3_rt_v27"
        s3_rt_work.mkdir(parents=True, exist_ok=True)
        v27_ar_tmp, v27_st_tmp, v27_arch_defs, v27_start_defs, v27_arch_info = (
            build_pure_rt_via_stage_z20d(
                repo_root,
                s2_exe,
                s3_rt_work,
                jobs=jobs,
                timeout=timeout,
                compiler_env=dict(STRICT_ZERO_LEAK_ENV),
                json_mode=json_mode,
            )
        )
        v27_ar = boot_dir / "libzed_rt_pure_full_v27.a"
        v27_st = boot_dir / "z20a_start_v27.o"
        shutil.copy2(v27_ar_tmp, v27_ar)
        shutil.copy2(v27_st_tmp, v27_st)
        # Stage canonical release runtime files under <out-dir>/lib/zed/rt/
        shutil.copy2(v27_ar, rt_dir / "libzed_rt_pure.a")
        shutil.copy2(v27_st, rt_dir / "zed_start.o")
        (rt_dir / "libzed_rt_pure.a").chmod(0o644)
        (rt_dir / "zed_start.o").chmod(0o644)

        v27_defined_all = v27_arch_defs | v27_start_defs
        v27_rt_relocs = audit_readelf_rc_relocs(v27_ar, timeout=timeout)
        rt_rc_delta = compute_rc_reloc_delta(
            s1_rt_relocs,
            v27_rt_relocs,
            baseline_label="stage0:libzed_rt_pure_full.a",
            candidate_label="s2:libzed_rt_pure_full_v27.a",
        )
        log_msg(
            f"[Stage 3/6] Rebuilt libzed_rt_pure_full_v27.a ({v27_ar.stat().st_size}B) | "
            f"Perceus RC/box reloc delta vs stage0: core_rc={rt_rc_delta['baseline_core_rc_total']}->"
            f"{rt_rc_delta['candidate_core_rc_total']} ({rt_rc_delta['core_rc_delta']:+d}, "
            f"{rt_rc_delta['core_rc_pct_delta']}%), delta_by_symbol={rt_rc_delta['delta_by_symbol']}",
            json_mode=json_mode,
        )

        s3_o = boot_dir / "s3.o"
        s3_exe = boot_dir / "s3"
        log_msg(
            f"[Stage 3/6] Emitting {STAGE1_DRIVER_MAIN_REL} -> {s3_o.name} via s2 (strict 0-leak env)...",
            json_mode=json_mode,
        )
        run_cmd(
            [str(s2_exe), "emit-obj", STAGE1_DRIVER_MAIN_REL, str(s3_o)],
            cwd=repo_root,
            env=dict(STRICT_ZERO_LEAK_ENV),
            timeout=selfhost_timeout,
        )
        s3_o_audit = audit_object_elf64_x64("stage3/s3.o", s3_o, timeout=timeout)
        verify_obj_symbol_closure("stage3/s3.o", s3_o, v27_defined_all)
        s3_o_relocs = audit_readelf_rc_relocs(s3_o, timeout=timeout)
        selfhost_rc_delta = compute_rc_reloc_delta(
            s2_o_relocs,
            s3_o_relocs,
            baseline_label="stage0:s2.o",
            candidate_label="s2:s3.o",
        )

        run_cmd(build_static_link_cmd(ld_bin, v27_st, s3_o, v27_ar, s3_exe), cwd=repo_root, timeout=timeout)
        s3_exe.chmod(0o755)
        s3_elf_audit = audit_static_zero_shim_elf("stage3/s3", s3_exe, timeout=timeout)
        s3_ver_proc = run_cmd([str(s3_exe), "--version"], env=dict(STRICT_ZERO_LEAK_ENV), timeout=timeout)
        if s3_ver_proc.stderr:
            raise PipelineAuditError(f"stage3 s3 --version unexpected stderr: {s3_ver_proc.stderr!r}")
        timings["stage3_sec"] = round(time.monotonic() - t3, 2)

        t4 = time.monotonic()
        s4_o = boot_dir / "s4.o"
        s4_exe = boot_dir / "s4"
        log_msg(
            f"[Stage 4/6] Emitting {STAGE1_DRIVER_MAIN_REL} -> {s4_o.name} via s3 (strict 0-leak env)...",
            json_mode=json_mode,
        )
        run_cmd(
            [str(s3_exe), "emit-obj", STAGE1_DRIVER_MAIN_REL, str(s4_o)],
            cwd=repo_root,
            env=dict(STRICT_ZERO_LEAK_ENV),
            timeout=selfhost_timeout,
        )
        s4_o_audit = audit_object_elf64_x64("stage4/s4.o", s4_o, timeout=timeout)
        verify_obj_symbol_closure("stage4/s4.o", s4_o, v27_defined_all)
        s4_o_relocs = audit_readelf_rc_relocs(s4_o, timeout=timeout)

        run_cmd(build_static_link_cmd(ld_bin, v27_st, s4_o, v27_ar, s4_exe), cwd=repo_root, timeout=timeout)
        s4_exe.chmod(0o755)
        s4_elf_audit = audit_static_zero_shim_elf("stage4/s4", s4_exe, timeout=timeout)
        s4_ver_proc = run_cmd([str(s4_exe), "--version"], env=dict(STRICT_ZERO_LEAK_ENV), timeout=timeout)
        if s4_ver_proc.stderr:
            raise PipelineAuditError(f"stage4 s4 --version unexpected stderr: {s4_ver_proc.stderr!r}")

        fixpoint = verify_fixpoint_equal(s3_o, s4_o, s3_exe=s3_exe, s4_exe=s4_exe, s2_obj=s2_o)
        timings["stage4_sec"] = round(time.monotonic() - t4, 2)
        log_msg(
            f"[Stage 3-4/6] FIXPOINT PASS: sha256(s3.o) == sha256(s4.o) == {fixpoint['s3_o_sha256']} "
            f"({fixpoint['s3_o_bytes']}B), sha256(s3) == sha256(s4) == {fixpoint['s3_sha256'][:16]}..., "
            f"0 leaks [{timings['stage3_sec']}s + {timings['stage4_sec']}s]",
            json_mode=json_mode,
        )

        # Stage 5: 4 Standalone Tree-Shaken Binaries (zedc, zedc-cross, zedi, zedsh)
        t5 = time.monotonic()
        log_msg(
            f"[Stage 5/6] Emitting & linking 4 standalone tree-shaken binaries via s3 + {ld_bin} -static -nostdlib...",
            json_mode=json_mode,
        )

        def _build_one_standalone(spec: dict[str, Any]) -> tuple[str, dict[str, Any]]:
            bname = spec["name"]
            entry_rel = spec["main_zed"]
            obj_p = boot_dir / f"{bname}.o"
            exe_p = bin_dir / bname
            run_cmd(
                [str(s3_exe), "emit-obj", entry_rel, str(obj_p)],
                cwd=repo_root,
                env=dict(STRICT_ZERO_LEAK_ENV),
                timeout=selfhost_timeout,
            )
            o_audit = audit_object_elf64_x64(f"stage5/{bname}.o", obj_p, timeout=timeout)
            verify_obj_symbol_closure(f"stage5/{bname}.o", obj_p, v27_defined_all)
            o_relocs = audit_readelf_rc_relocs(obj_p, timeout=timeout)
            nm_sep = audit_4bin_nm_symbol_separation(spec, obj_p, timeout=timeout)
            run_cmd(
                build_static_link_cmd(ld_bin, v27_st, obj_p, v27_ar, exe_p),
                cwd=repo_root,
                timeout=timeout,
            )
            exe_p.chmod(0o755)
            elf_aud = audit_static_zero_shim_elf(
                f"stage5/{bname}",
                exe_p,
                forbid_legacy_host_token=True,
                timeout=timeout,
            )
            leg_aud = audit_no_legacy_host_token_in_bytes(f"stage5/{bname}", exe_p)
            return (
                bname,
                {
                    "entrypoint": entry_rel,
                    "obj": o_audit,
                    "exe": {
                        "path": str(exe_p),
                        "bytes": elf_aud["bytes"],
                        "text_bytes": elf_aud["text_bytes"],
                        "sha256": elf_aud["sha256"],
                    },
                    "elf_audit": elf_aud,
                    "nm_separation": nm_sep,
                    "legacy_token_audit": leg_aud,
                    "rc_relocs": o_relocs,
                },
            )

        four_bins_data: dict[str, dict[str, Any]] = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, min(4, jobs))) as ex:
            futs = [ex.submit(_build_one_standalone, spec) for spec in STANDALONE_4BIN_SPECS]
            for fut in futs:
                bname, info = fut.result()
                four_bins_data[bname] = info

        # Ensure all 4 standalone binaries are genuinely distinct (not aliased copies).
        exe_shas = {b["exe"]["sha256"] for b in four_bins_data.values()}
        if len(exe_shas) != 4:
            raise PipelineAuditError("4 standalone binaries did not produce 4 distinct SHA-256 digests")

        cli_audit = verify_4bin_cli_disjointness(bin_dir, timeout=timeout)
        size_delta = verify_4bin_tree_shake_size_delta(
            {k: v["exe"]["bytes"] for k, v in four_bins_data.items()},
            obj_sizes={k: v["obj"]["bytes"] for k, v in four_bins_data.items()},
            text_sizes={k: v["exe"]["text_bytes"] for k, v in four_bins_data.items()},
        )
        timings["stage5_sec"] = round(time.monotonic() - t5, 2)
        log_msg(
            f"[Stage 5/6] PASS: 4 standalone binaries verified (0 {LEGACY_HOST_ONLY_TOKEN}, "
            f"0 NEEDED, 0 PT_INTERP, 0 leaks, zedc={size_delta['bin_bytes']['zedc']}B < "
            f"zedc-cross={size_delta['bin_bytes']['zedc-cross']}B, saved "
            f"{size_delta['zedc_vs_zedc_cross_saved_bytes']}B / "
            f"{size_delta['zedc_vs_zedc_cross_saved_pct']}%) [{timings['stage5_sec']}s]",
            json_mode=json_mode,
        )

        # Stage 6: Build 12 pure-Zed ZABI v1 backend/OS shared libraries into <out-dir>/lib/zed/backends/
        t6 = time.monotonic()
        log_msg(
            f"[Stage 6/6] Building 12 pure-Zed ZABI v1 plugins into {backends_dir} (0 C compiler)...",
            json_mode=json_mode,
        )
        plugin_env = dict(os.environ, **STRICT_ZERO_LEAK_ENV)
        run_cmd(
            [
                "bash",
                str(repo_root / BUILD_BACKEND_DYNLIBS_REL),
                "--out-dir",
                str(resolved_out),
                "--format",
                "elf",
                "--arch",
                "x86_64",
                "--zero-c-shim",
                "--compiler",
                str(s3_exe),
                "--ld",
                ld_bin,
                "--quiet",
            ],
            cwd=repo_root,
            env=plugin_env,
            timeout=timeout,
        )
        plugins_audit = audit_12_zabi_plugins_dir(resolved_out, timeout=timeout)
        timings["stage6_sec"] = round(time.monotonic() - t6, 2)
        timings["total_sec"] = round(time.monotonic() - t_start, 2)

        receipt: dict[str, Any] = {
            "schema": RECEIPT_SCHEMA,
            "status": "PASS",
            "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime(
                "%Y-%m-%dT%H:%M:%SZ"
            ),
            "host": prereqs["host"],
            "git_commit": _git_head_short(repo_root),
            "repo_root": str(repo_root),
            "out_dir": str(resolved_out),
            "jobs": jobs,
            "linker": ld_bin,
            "c_compiler_invocations": 0,
            "stage0": {
                "path": prereqs["stage0_path"],
                "sha256": prereqs["stage0_sha256"],
                "bytes": prereqs["stage0_bytes"],
                "version": stage0_ver,
            },
            "stage1_legacy_shim_and_rt": {
                **shim_check,
                "libzed_rt_pure_full_a": {
                    "path": str(s1_ar),
                    "sha256": sha256_file(s1_ar),
                    "bytes": s1_ar.stat().st_size,
                    "member_count": s1_arch_info["member_count"],
                    "unique_global_count": s1_arch_info["unique_global_count"],
                    "duplicate_globals": s1_arch_info["duplicate_globals"],
                    "unresolved_internal_undefs": s1_arch_info["unresolved_internal_undefs"],
                    "forbidden_c_shim_libc_undefs": s1_arch_info["forbidden_c_shim_libc_undefs"],
                },
                "z20a_start_o": {
                    "path": str(s1_st),
                    "sha256": sha256_file(s1_st),
                    "bytes": s1_st.stat().st_size,
                },
                "rc_relocs": s1_rt_relocs,
            },
            "stage2_s2": {
                "entrypoint": STAGE1_DRIVER_MAIN_REL,
                "s2_o": {**s2_o_audit, "rc_relocs": s2_o_relocs},
                "s2": {
                    "path": str(s2_exe),
                    "sha256": s2_elf_audit["sha256"],
                    "bytes": s2_elf_audit["bytes"],
                    "version": s2_ver_proc.stdout.strip(),
                    "elf_audit": s2_elf_audit,
                },
            },
            "stage3_4_fixpoint": {
                "libzed_rt_pure_full_v27_a": {
                    "path": str(v27_ar),
                    "sha256": sha256_file(v27_ar),
                    "bytes": v27_ar.stat().st_size,
                    "member_count": v27_arch_info["member_count"],
                    "unique_global_count": v27_arch_info["unique_global_count"],
                    "duplicate_globals": v27_arch_info["duplicate_globals"],
                    "unresolved_internal_undefs": v27_arch_info["unresolved_internal_undefs"],
                    "forbidden_c_shim_libc_undefs": v27_arch_info["forbidden_c_shim_libc_undefs"],
                    "rc_relocs": v27_rt_relocs,
                },
                "z20a_start_v27_o": {
                    "path": str(v27_st),
                    "sha256": sha256_file(v27_st),
                    "bytes": v27_st.stat().st_size,
                },
                "staged_rt_dir": str(rt_dir),
                "rt_archive_rc_reloc_delta": rt_rc_delta,
                "selfhost_obj_rc_reloc_delta": selfhost_rc_delta,
                "s3_o": {**s3_o_audit, "rc_relocs": s3_o_relocs},
                "s3": {
                    "path": str(s3_exe),
                    "sha256": s3_elf_audit["sha256"],
                    "bytes": s3_elf_audit["bytes"],
                    "version": s3_ver_proc.stdout.strip(),
                    "elf_audit": s3_elf_audit,
                },
                "s4_o": {**s4_o_audit, "rc_relocs": s4_o_relocs},
                "s4": {
                    "path": str(s4_exe),
                    "sha256": s4_elf_audit["sha256"],
                    "bytes": s4_elf_audit["bytes"],
                    "version": s4_ver_proc.stdout.strip(),
                    "elf_audit": s4_elf_audit,
                },
                "fixpoint": fixpoint,
            },
            "stage5_standalone_4bins": {
                "bin_dir": str(bin_dir),
                "zero_legacy_host_only_token": True,
                "distinct_sha256": True,
                "binaries": four_bins_data,
                "cli_disjointness": cli_audit,
                "tree_shake_size_delta": size_delta,
            },
            "stage6_zabi_v1_plugins": plugins_audit,
            "timings_sec": timings,
        }

        receipt_path = resolved_out / "boot_v27_receipt.json"
        _write_json_atomic(receipt_path, receipt)
        log_msg(
            f"[Stage 6/6] PASS: Built & audited 12 pure-Zed ZABI v1 plugins in {backends_dir} "
            f"(0 NEEDED, exact 3 exports each, 0 bin/lib) -> receipt written to {receipt_path} "
            f"[total {timings['total_sec']}s]",
            json_mode=json_mode,
        )
        return receipt
    finally:
        if keep_workdir:
            log_msg(f"[BOOT v27] Preserved temporary workdir: {work_dir}", json_mode=json_mode)
        else:
            shutil.rmtree(work_dir, ignore_errors=True)


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Hermetic Zero-C-Shim BOOT v27 (s2 == s3 == s4) + 4 Standalone Tree-Shaken Binaries "
            "(zedc, zedc-cross, zedi, zedsh) + 12 Pure-Zed ZABI v1 Plugins Unified Pipeline."
        )
    )
    parser.add_argument(
        "--stage0",
        required=True,
        type=Path,
        help="Path to executable Stage 0 Zed compiler binary (e.g. /tmp/s1_v25).",
    )
    parser.add_argument(
        "--out-dir",
        required=True,
        type=Path,
        help="Output release prefix directory (stages bin/, lib/zed/{rt,backends}/, boot/, boot_v27_receipt.json).",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=min(8, os.cpu_count() or 4),
        help="Parallel worker count for runtime archive and 4-binary emit-obj builds (default: min(8, cpus)).",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Validate prerequisites, legacy C-shim guard, layout, and print full JSON 6-stage plan without building.",
    )
    parser.add_argument(
        "--allow-shim-present",
        action="store_true",
        help="Allow Stage 1 to proceed when legacy C shim files are still on disk (pre-deletion testing only).",
    )
    parser.add_argument(
        "--ld",
        default=None,
        help="Pure static ELF linker override (default: ld.lld; refuses C compilers / C shims).",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=DEFAULT_CMD_TIMEOUT_SECS,
        help=f"Per-command timeout in seconds for standard steps (default: {DEFAULT_CMD_TIMEOUT_SECS}).",
    )
    parser.add_argument(
        "--selfhost-timeout",
        type=int,
        default=DEFAULT_SELFHOST_TIMEOUT_SECS,
        help=f"Timeout in seconds for full selfhost emit-obj steps (default: {DEFAULT_SELFHOST_TIMEOUT_SECS}).",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=DEFAULT_REPO_ROOT,
        help="Optional repository root override (default: auto-detected from script location).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print final receipt JSON to stdout (progress logs sent to stderr).",
    )
    parser.add_argument(
        "--keep-workdir",
        action="store_true",
        help="Preserve temporary working directory after completion for debugging.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs must be a positive integer")
    if args.timeout <= 0 or args.selfhost_timeout <= 0:
        parser.error("--timeout and --selfhost-timeout must be positive integers")

    repo_root = args.repo_root.resolve()
    if args.dry_run:
        plan = build_dry_run_plan(
            repo_root,
            args.stage0,
            args.out_dir,
            jobs=args.jobs,
            allow_shim_present=args.allow_shim_present,
            ld_override=args.ld,
        )
        print(json.dumps(plan, indent=2))
        return 0

    receipt = run_pipeline(
        repo_root,
        args.stage0,
        args.out_dir,
        jobs=args.jobs,
        allow_shim_present=args.allow_shim_present,
        ld_override=args.ld,
        timeout=args.timeout,
        selfhost_timeout=args.selfhost_timeout,
        json_mode=args.json,
        keep_workdir=args.keep_workdir,
    )
    if args.json:
        print(json.dumps(receipt, indent=2))
    else:
        fx = receipt["stage3_4_fixpoint"]["fixpoint"]
        sz = receipt["stage5_standalone_4bins"]["tree_shake_size_delta"]
        print(
            f"BOOT_V27_ZERO_C_SHIM_RELEASE_PIPELINE: ALL 6/6 STAGES PASS "
            f"(s3.o==s4.o sha256={fx['s3_o_sha256'][:16]}..., 4 standalone bins "
            f"[zedc={sz['bin_bytes']['zedc']}B < zedc-cross={sz['bin_bytes']['zedc-cross']}B], "
            f"12 pure-Zed ZABI v1 plugins, 0 NEEDED, 0 PT_INTERP, 0 leaks, 0 C shims)"
        )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
