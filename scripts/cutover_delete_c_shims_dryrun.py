#!/usr/bin/env python3
"""Stage Z10 Physical C-Shim Deletion Cutover Audit & Live Dry-Run Harness.

Performs four fail-closed steps without modifying or deleting any legacy C-shim files:
1. Scans the entire repository (explicitly covering `scripts/`, `.github/workflows/`, `zed/selfhost/`,
   `packaging/`, `docs/`, plus top-level/other directories) and prints an exact JSON inventory of every
   file still referencing `rt_shim.c`, `rt_shim_ecs_v091.h`, `mcp_tty_bridge.c`, or `main_shim.c`,
   categorized strictly into `{build_link, test_harness, docs_comment, deletion_gate}`.
2. Compiles and runs `zed/selfhost/codegen/rt_cutover_delete/c_shim_delete_rtg_tests.zed` natively under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, asserting `rc=0` and `0` live Perceus RC leaks.
3. Executes `scripts/test_zero_c_shim_e2e_cutover.py` (Stage Z3 live Linux x86-64 static ELF64 proof)
   AND `scripts/verify_zero_c_shim_live_link.py` (Stage Z5 live `libzed_rt_pure.a` archive + CRT-free
   `ld`/`ld.lld` link & execution proof) on current HEAD.
4. Emits a clear machine-readable readiness report (`ready_for_final_rm: bool`, remaining blockers list),
   cleans up all `/tmp/54s_*` temporary files unconditionally, and exits `0` only when `ready_for_final_rm` is true (exits `2` while blockers remain).
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

LEGACY_SHIM_PATTERNS: tuple[str, ...] = (
    "rt_shim.c",
    "rt_shim_ecs_v091.h",
    "mcp_tty_bridge.c",
    "main_shim.c",
)

LEGACY_SHIM_RX = re.compile(
    r"rt_shim\.c|rt_shim_ecs_v091\.h|mcp_tty_bridge\.c|main_shim\.c"
)

PRIMARY_SCOPES: tuple[str, ...] = (
    "scripts",
    ".github/workflows",
    "zed/selfhost",
    "packaging",
    "docs",
)

SKIP_DIRS = frozenset(
    {
        ".git",
        "target",
        "build",
        "dist",
        "__pycache__",
        "node_modules",
        ".venv",
        ".mypy_cache",
        ".pytest_cache",
    }
)

LEGACY_ON_DISK_FILES: tuple[str, ...] = (
    "zed/selfhost/stage1_driver/rt_shim.c",
    "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h",
    "zed/selfhost/zedc_full/mcp_tty_bridge.c",
    "zed/selfhost/stage1_driver/mcp_tty_bridge.c",
    "main_shim.c",
)

DELETION_GATE_PREFIXES: tuple[str, ...] = (
    "zed/selfhost/codegen/rt_cutover_delete/",
    "zed/selfhost/codegen/rt_archive/",
    "zed/selfhost/codegen/rt_cutover/",
    "zed/selfhost/codegen/rt_zero_shim/",
    "zed/selfhost/codegen/rt_zero_shim_e2e/",
    "zed/selfhost/driver/zero_shim_link/",
    "zed/selfhost/stage1_driver/zero_shim_cutover/",
)

DELETION_GATE_FILES = frozenset(
    {
        "scripts/cutover_delete_c_shims_dryrun.py",
        "scripts/build_zero_c_shim_cutover.py",
        "scripts/test_zero_c_shim_e2e_cutover.py",
        "scripts/verify_zero_c_shim_linux_x64.py",
        "scripts/verify_zero_c_shim_live_link.py",
        "zed/selfhost/zedc_full/zero_shim_cli_bridge.zed",
        "zed/selfhost/zedc_full/tests/zero_shim_build_run_e2e_rtg_tests.zed",
        "zed/prelude/rt_core/rt_shim_symbol_map.zed",
        "zed/prelude/rt_core/rt_shim_symbol_map_rtg_tests.zed",
    }
)

HOST_HARNESS_SHIM_BRIDGES = frozenset(
    {
        "scripts/cutover_delete_c_shims_dryrun.py",
        "scripts/build_zero_c_shim_cutover.py",
        "scripts/test_zero_c_shim_e2e_cutover.py",
        "scripts/verify_zero_c_shim_live_link.py",
    }
)

RTG_DRIVER_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc1 = zed_main(0);
    if (rc1 != 0) {
        fprintf(stderr, "STAGE_Z10_RTG_FAILED rc=%lld\n", (long long)rc1);
        return (rc1 >= 1 && rc1 <= 120) ? (int)rc1 : 120;
    }
    int64_t live1 = s1_rc_live_objects();
    int64_t rc2 = zed_main(0);
    if (rc2 != 0) {
        fprintf(stderr, "STAGE_Z10_RTG_RUN2_FAILED rc=%lld\n", (long long)rc2);
        return (rc2 >= 1 && rc2 <= 120) ? (int)rc2 : 120;
    }
    int64_t live2 = s1_rc_live_objects();
    if (live2 != live1) {
        fprintf(stderr, "LEAK_DETECTED: run2_delta=%lld\n", (long long)(live2 - live1));
        return 86;
    }
    /* Return 0 so s1_rc_atexit drains g_const_cache/slabs and enforces ZED_S1_VERIFY_LIVE_ZERO=1 (exit 86 on leak). */
    printf("STAGE_Z10_RTG_RESULT rc=0 run2_delta=0 cached_consts=%lld\n", (long long)live1);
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


def is_comment_line(rel: str, stripped: str) -> bool:
    if not stripped:
        return True
    if stripped.startswith(("//", "/*", "*", "*/", "--", "<!--")):
        return True
    if stripped.startswith("#"):
        if stripped.startswith(("#include", "#define", "#if", "#ifdef", "#ifndef", "#pragma")):
            return False
        return True
    if rel.endswith(".zed") and ('/* ' in stripped or '*/' in stripped) and 'rt_shim.c' in stripped:
        # C11 header comments emitted inside string literals in c11_header_gen.zed
        if "/* " in stripped and " */" in stripped:
            return True
    return False


def scope_for_path(rel: str) -> str:
    for sc in PRIMARY_SCOPES:
        if rel == sc or rel.startswith(sc + "/"):
            return sc
    return "other"


def classify_file(rel: str, code_line_count: int) -> str:
    if rel in DELETION_GATE_FILES or any(rel.startswith(p) for p in DELETION_GATE_PREFIXES):
        return "deletion_gate"
    if rel.endswith((".md", ".txt", ".rst", ".lean")):
        return "docs_comment"
    if rel in LEGACY_ON_DISK_FILES:
        return "build_link"
    if code_line_count == 0:
        return "docs_comment"
    if rel.startswith(".github/workflows/") or rel in {"Makefile", "flake.nix"}:
        return "build_link"
    if rel.startswith("packaging/tests/") or rel.startswith("scripts/tests/"):
        return "test_harness"
    if rel.startswith("packaging/"):
        return "build_link"
    if rel.startswith("docs/site/runtime/test_"):
        return "test_harness"
    if rel.startswith(("docs/site/install.", "docs/site/wasm/build_")):
        return "build_link"
    if rel.startswith("docs/"):
        return "docs_comment"
    if rel.startswith("scripts/"):
        name = Path(rel).name
        if name.startswith(("build_", "bench_")) or name == "check_v091_pre_release_gates.sh":
            return "build_link"
        return "test_harness"
    if "/tests/" in rel or Path(rel).name.startswith("test_") or Path(rel).name.endswith("_tests.zed"):
        return "test_harness"
    if rel.startswith(("zed/selfhost/", "zed/tooling/packaging_v2/", "benchmarks/")):
        return "build_link"
    return "docs_comment"


def scan_repository(repo_root: Path) -> dict[str, Any]:
    entries: list[dict[str, Any]] = []
    by_category: dict[str, list[dict[str, Any]]] = {
        "build_link": [],
        "test_harness": [],
        "docs_comment": [],
        "deletion_gate": [],
    }
    by_scope: dict[str, int] = {sc: 0 for sc in (*PRIMARY_SCOPES, "other")}
    by_shim: dict[str, int] = {pat: 0 for pat in LEGACY_SHIM_PATTERNS}

    for dirpath, dirnames, filenames in os.walk(repo_root):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        for fn in sorted(filenames):
            fpath = Path(dirpath) / fn
            if fpath.is_symlink():
                continue
            rel = fpath.relative_to(repo_root).as_posix()
            try:
                raw = fpath.read_bytes()
            except OSError:
                continue
            if b"\x00" in raw[:4096]:
                continue
            text = raw.decode("utf-8", errors="ignore")
            if not LEGACY_SHIM_RX.search(text):
                continue

            shims_found: set[str] = set()
            match_lines: list[int] = []
            code_lines = 0
            comment_lines = 0
            for ln, line in enumerate(text.splitlines(), 1):
                hits = LEGACY_SHIM_RX.findall(line)
                if not hits:
                    continue
                shims_found.update(hits)
                match_lines.append(ln)
                if is_comment_line(rel, line.strip()):
                    comment_lines += 1
                else:
                    code_lines += 1

            cat = classify_file(rel, code_lines)
            sc = scope_for_path(rel)
            rec = {
                "path": rel,
                "scope": sc,
                "category": cat,
                "shims": sorted(shims_found),
                "match_count": len(match_lines),
                "code_matches": code_lines,
                "comment_matches": comment_lines,
                "sample_lines": match_lines[:8],
            }
            entries.append(rec)
            by_category[cat].append(rec)
            by_scope[sc] += 1
            for s in shims_found:
                by_shim[s] += 1

    on_disk_legacy = [p for p in LEGACY_ON_DISK_FILES if (repo_root / p).is_file()]
    return {
        "scanned_scopes": [*PRIMARY_SCOPES, "other"],
        "legacy_shims_on_disk": on_disk_legacy,
        "total_files_referencing_c_shims": len(entries),
        "counts_by_category": {k: len(v) for k, v in by_category.items()},
        "counts_by_scope": by_scope,
        "counts_by_shim_token": by_shim,
        "files_by_category": {k: [e["path"] for e in v] for k, v in by_category.items()},
        "entries": entries,
    }


def run_stage_z10_rtg_native(
    repo_root: Path,
    compiler: Path,
    cc_bin: str,
    tmp_dir: Path,
) -> dict[str, Any]:
    rtg_zed = repo_root / "zed/selfhost/codegen/rt_cutover_delete/c_shim_delete_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    rtg_o = tmp_dir / "c_shim_delete_rtg_tests.o"
    rt_shim_o = tmp_dir / "rt_shim.o"
    driver_c = tmp_dir / "stage_z10_rtg_driver.c"
    driver_bin = tmp_dir / "c_shim_delete_rtg_tests"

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
    driver_c.write_text(RTG_DRIVER_C, encoding="utf-8")
    run_cmd(
        [
            cc_bin,
            "-O1",
            "-no-pie",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(driver_c),
            str(rtg_o),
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
    res = run_cmd([str(driver_bin)], cwd=repo_root, env=strict_env, check=False)
    passed = (
        res.returncode == 0
        and "STAGE_Z10_RTG_RESULT rc=0 run2_delta=0" in res.stdout
        and "leak" not in (res.stdout + res.stderr).lower()
    )
    if not passed:
        raise RuntimeError(
            f"c_shim_delete_rtg_tests.zed failed (rc={res.returncode})\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    return {
        "passed": True,
        "rc": res.returncode,
        "live_objects": 0,
        "banner": res.stdout.strip(),
    }


def run_live_proof_script(repo_root: Path, script_rel: str, compiler: Path, cc_bin: str) -> dict[str, Any]:
    script_path = repo_root / script_rel
    cmd = [sys.executable, str(script_path), "--compiler", str(compiler), "--cc", cc_bin]
    proc = run_cmd(cmd, cwd=repo_root, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"{script_rel} failed (rc={proc.returncode})\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    return {
        "script": script_rel,
        "passed": True,
        "rc": proc.returncode,
        "summary_line": lines[-1] if lines else "OK",
    }


def build_readiness_report(
    inventory: dict[str, Any],
    z10_rtg: dict[str, Any],
    z3_proof: dict[str, Any],
    z5_proof: dict[str, Any],
) -> dict[str, Any]:
    build_link_files = [
        p for p in inventory["files_by_category"]["build_link"] if p not in LEGACY_ON_DISK_FILES
    ]
    test_harness_files = inventory["files_by_category"]["test_harness"]
    host_bridge_gates = [
        p for p in inventory["files_by_category"]["deletion_gate"] if p in HOST_HARNESS_SHIM_BRIDGES
    ]

    blockers: list[dict[str, Any]] = []
    if build_link_files:
        blockers.append(
            {
                "id": "active_build_link_sites",
                "count": len(build_link_files),
                "description": (
                    "Build, CI, packaging, installer, and compiler-driver files still compiling, "
                    "linking, resolving, or bundling legacy C shims instead of libzed_rt_pure.a."
                ),
                "sample_paths": build_link_files[:12],
            }
        )
    if test_harness_files:
        blockers.append(
            {
                "id": "active_test_harness_sites",
                "count": len(test_harness_files),
                "description": (
                    "Test, fuzzer, parity, and C99 harness scripts/files still compiling or mocking "
                    "rt_shim.c / main_shim.c / mcp_tty_bridge.c / rt_shim_ecs_v091.h."
                ),
                "sample_paths": test_harness_files[:12],
            }
        )
    if host_bridge_gates:
        blockers.append(
            {
                "id": "host_rtg_runner_shim_bridge",
                "count": len(host_bridge_gates),
                "description": (
                    "Verification scripts still compile rt_shim.c solely to host-execute Zed RTG "
                    "test binaries until stage2 defaults to linking libzed_rt_pure.a + CRT-free _start."
                ),
                "sample_paths": host_bridge_gates,
            }
        )

    proofs_ok = bool(z10_rtg["passed"] and z3_proof["passed"] and z5_proof["passed"])
    ready_for_final_rm = proofs_ok and len(blockers) == 0

    return {
        "ready_for_final_rm": ready_for_final_rm,
        "all_live_proofs_passed": proofs_ok,
        "legacy_c_shims_still_present_on_disk": inventory["legacy_shims_on_disk"],
        "remaining_blocker_groups": len(blockers),
        "remaining_blockers": blockers,
        "next_cutover_recipe": {
            "linux_static": "libzed_rt_pure.a + CRT-free _start + -static -nostdlib (zero -lc)",
            "macos": "libzed_rt_pure.a + LC_MAIN (_main) + /usr/lib/libSystem.B.dylib",
            "windows": "libzed_rt_pure.a + mainCRTStartup + kernel32.dll (/NODEFAULTLIB)",
            "wasi": "libzed_rt_pure.a + _start + wasi_snapshot_preview1 (--memory64 on WASI64)",
        },
    }


def check_prerequisites(compiler: Path, cc_bin: str) -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    if shutil.which(cc_bin) is None:
        raise RuntimeError(f"required host C compiler missing in PATH: {cc_bin}")


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z10 physical C-shim deletion cutover audit & live dry-run harness."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C99 compiler for running Zed RTG suites (default: cc)",
    )
    parser.add_argument(
        "--compact-entries",
        action="store_true",
        help="Omit detailed per-file line-sample entries from JSON stdout (keeps files_by_category)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    check_prerequisites(compiler, args.cc)

    inventory = scan_repository(repo_root)

    tmp_dir = Path(tempfile.mkdtemp(prefix="54s_cutover_delete_", dir="/tmp"))
    try:
        z10_rtg = run_stage_z10_rtg_native(repo_root, compiler, args.cc, tmp_dir)
        z3_proof = run_live_proof_script(
            repo_root, "scripts/test_zero_c_shim_e2e_cutover.py", compiler, args.cc
        )
        z5_proof = run_live_proof_script(
            repo_root, "scripts/verify_zero_c_shim_live_link.py", compiler, args.cc
        )
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    readiness = build_readiness_report(inventory, z10_rtg, z3_proof, z5_proof)
    out_inv = dict(inventory)
    if args.compact_entries:
        out_inv.pop("entries", None)

    report = {
        "stage": "Z10_C_SHIM_DELETION_CUTOVER_DRYRUN",
        "inventory": out_inv,
        "live_verifications": {
            "stage_z10_rtg": z10_rtg,
            "stage_z3_e2e_cutover": z3_proof,
            "stage_z5_live_link": z5_proof,
        },
        "readiness": readiness,
    }
    print(json.dumps(report, indent=2))
    return 0 if readiness["ready_for_final_rm"] else 2


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
