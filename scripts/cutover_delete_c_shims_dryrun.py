#!/usr/bin/env python3
"""Zero-C-Shim Default Cutover & Physical C-Shim Deletion Dry-Run Audit Harness.

Performs a clean, deterministic, fail-closed dry-run audit without deleting any legacy C-shim
files yet (`rt_shim.c`, `rt_shim_ecs_v091.h`, `mcp_tty_bridge.c` remain on disk until final
physical `git rm` so differential parity and legacy unit tests keep working):

1. Deterministically scans EVERY file across `zed/selfhost/**` and `scripts/**` for references to
   `rt_shim.c`, `rt_shim_ecs_v091.h`, and `mcp_tty_bridge.c`, classifying every file strictly into:
     - `production_caller`        (MUST BE 0! Non-test production file compiling/linking/staging/using a C shim)
     - `fail_closed_guard`        (Production script whose ONLY shim refs reject/forbid legacy C shims)
     - `legacy_shim_source`       (The 3 legacy C-shim files themselves pending final `git rm`)
     - `legacy_compat_pure_module`(Pure `PortCaps = []` path/cache helper kept only for legacy unit tests)
     - `deletion_gate`            (Stage Z1-Z20 cutover/deletion verification scripts & modules)
     - `test_harness`             (Test, fuzz, parity, and benchmark harnesses)
     - `docs_comment`             (Comment/docstring-only references)
2. Actively audits all 6 production release/4-bin/docs/smoke/gate scripts to prove:
   - Pure-Zed Zero-C-Shim (`libzed_rt_pure.a` + `zed_start.o`) is DEFAULT (no `--zero-c-shim` needed);
   - Zero `cc rt_shim.c` or `mcp_tty_bridge.c` compilation/linking remains;
   - Fail-closed guards reject legacy `--cc`/`--rt-shim` and legacy shim files in release bundles.
3. Emits a deterministic JSON readiness report and exits `0` ONLY when `production_callers_count == 0`
   and all production-script cutover checks pass (exits `2` if any production caller or check fails).
"""

from __future__ import annotations

import argparse
import json
import os
import py_compile
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

TARGET_SHIM_NAMES: tuple[str, ...] = (
    "rt_shim.c",
    "rt_shim_ecs_v091.h",
    "mcp_tty_bridge.c",
)

TARGET_SHIM_RX = re.compile(
    r"rt_shim\.c|rt_shim_ecs_v091\.h|mcp_tty_bridge\.c"
)

AUDIT_SCOPES: tuple[str, ...] = (
    "scripts",
    "zed/selfhost",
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

LEGACY_ON_DISK_FILES = frozenset(
    {
        "zed/selfhost/stage1_driver/rt_shim.c",
        "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h",
        "zed/selfhost/zedc_full/mcp_tty_bridge.c",
    }
)

PRODUCTION_SCRIPTS: tuple[str, ...] = (
    "scripts/build_pure_zed_release.sh",
    "scripts/build_all_4_standalone_bins.py",
    "scripts/build_v091_4bins_and_zabi_plugins.sh",
    "scripts/build_api_docs.sh",
    "scripts/test_clean_tarball_smoke.sh",
    "scripts/check_v091_pre_release_gates.sh",
)

PRODUCTION_SCRIPTS_SET = frozenset(PRODUCTION_SCRIPTS)

LEGACY_COMPAT_PURE_MODULES = frozenset(
    {
        # Pure PortCaps=[] modules with zero C-compiler/linker invocation, kept until final git rm
        # solely for Issue #18 / legacy-cache unit tests (`issue18_*_rtg_tests.zed`, `cache_link_private_dir_tests.zed`).
        "zed/selfhost/zedc_full/rt_shim_path_resolve.zed",
        "zed/selfhost/driver/pure_zed_be/cache.zed",
    }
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
        "scripts/build_and_test_unified_libzed_rt_pure.py",
        "scripts/build_pure_zed_rt_obj.py",
        "scripts/build_zero_c_shim_standalone_zed.py",
        "scripts/stage_z20d_zero_c_shim_cutover_gate.py",
        "scripts/stage_z20g_zero_c_shim_final_gate.py",
        "scripts/test_zero_c_shim_e2e_cutover.py",
        "scripts/verify_zero_c_shim_linux_x64.py",
        "scripts/verify_zero_c_shim_live_link.py",
        "zed/selfhost/stage1_driver/zero_shim_cli/zero_shim_build_plan.zed",
        "zed/selfhost/zedc_full/zero_shim_cli_bridge.zed",
    }
)

# Fail-closed guard line signatures: lines that ONLY reject/forbid/negative-test legacy C shims.
GUARD_LINE_INDICATORS: tuple[str, ...] = (
    "forbidden",
    "forbid",
    "refusing",
    "must not contain",
    "self-test failed",
    "legacy_shim_bundle",
    "is_forbidden_",
    "assert_no_legacy_c_shims",
)

# Active caller indicators: lines that compile, copy, define paths to, or include legacy C shims.
ACTIVE_CALLER_RX = re.compile(
    r"(?:^\s*(?:RT_SHIM|RT_SHIM_C|MCP_TTY_BRIDGE|MCP_TTY_BRIDGE_C)\s*=)"
    r"|(?:cc|gcc|clang|\$CC_BIN|\$cc_bin)\b.*(?:rt_shim\.c|mcp_tty_bridge\.c)"
    r"|(?:cp|install)\b.*(?:rt_shim\.c|mcp_tty_bridge\.c)"
    r"|(?:^\s*#include\s*[\"<]rt_shim_ecs_v091\.h)"
    r"|(?:\brt_c\s*=.*rt_shim\.c|\btty_c\s*=.*mcp_tty_bridge\.c)"
)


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
    if rel.endswith(".zed") and "/* " in stripped and " */" in stripped and "rt_shim.c" in stripped:
        return True
    return False


def is_fail_closed_guard_line(stripped: str) -> bool:
    if ACTIVE_CALLER_RX.search(stripped):
        return False
    low = stripped.lower()
    return any(ind in low for ind in GUARD_LINE_INDICATORS)


def is_test_or_bench_path(rel: str) -> bool:
    name = Path(rel).name
    if rel in PRODUCTION_SCRIPTS_SET:
        return False
    if rel.startswith("scripts/tests/"):
        return True
    if rel.startswith("scripts/"):
        return (
            name.startswith(("test_", "verify_", "run_", "bench_"))
            or name in {"check_all_test_suites.sh", "rea_c_vs_zed_disasm_audit.py"}
        )
    if "/tests/" in rel:
        return True
    return name.startswith("test_") or name.endswith(
        ("_tests.zed", "_test.zed", "_test.c", "_tests.c")
    )


def classify_audit_file(
    rel: str,
    code_lines: list[tuple[int, str]],
) -> tuple[str, list[int]]:
    if rel in LEGACY_ON_DISK_FILES:
        return ("legacy_shim_source", [])
    if rel in DELETION_GATE_FILES or any(rel.startswith(p) for p in DELETION_GATE_PREFIXES):
        return ("deletion_gate", [])
    if rel.endswith((".md", ".txt", ".rst", ".lean")) or not code_lines:
        return ("docs_comment", [])
    if is_test_or_bench_path(rel):
        return ("test_harness", [])
    if rel in LEGACY_COMPAT_PURE_MODULES:
        return ("legacy_compat_pure_module", [])

    # Non-test production file in zed/selfhost/** or scripts/**:
    # Inspect EVERY matching code line mechanically; ONLY pure fail-closed guards pass.
    active_lines = [ln for ln, text in code_lines if not is_fail_closed_guard_line(text)]
    if not active_lines:
        return ("fail_closed_guard", [])
    return ("production_caller", active_lines)


def scan_production_scopes(repo_root: Path) -> dict[str, Any]:
    entries: list[dict[str, Any]] = []
    categories: dict[str, list[dict[str, Any]]] = {
        "production_caller": [],
        "fail_closed_guard": [],
        "legacy_shim_source": [],
        "legacy_compat_pure_module": [],
        "deletion_gate": [],
        "test_harness": [],
        "docs_comment": [],
    }
    by_scope: dict[str, int] = {sc: 0 for sc in AUDIT_SCOPES}
    by_shim: dict[str, int] = {pat: 0 for pat in TARGET_SHIM_NAMES}

    for scope in AUDIT_SCOPES:
        scope_root = repo_root / scope
        if not scope_root.is_dir():
            continue
        for dirpath, dirnames, filenames in os.walk(scope_root):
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
                if not TARGET_SHIM_RX.search(text):
                    continue

                shims_found: set[str] = set()
                code_lines: list[tuple[int, str]] = []
                comment_count = 0
                sample_lines: list[int] = []
                for ln, line in enumerate(text.splitlines(), 1):
                    hits = TARGET_SHIM_RX.findall(line)
                    if not hits:
                        continue
                    shims_found.update(hits)
                    sample_lines.append(ln)
                    stripped = line.strip()
                    if is_comment_line(rel, stripped):
                        comment_count += 1
                    else:
                        code_lines.append((ln, stripped))

                cat, active_lines = classify_audit_file(rel, code_lines)
                rec = {
                    "path": rel,
                    "scope": scope,
                    "category": cat,
                    "shims": sorted(shims_found),
                    "code_matches": len(code_lines),
                    "comment_matches": comment_count,
                    "active_caller_lines": active_lines[:12],
                    "sample_lines": sample_lines[:8],
                }
                entries.append(rec)
                categories[cat].append(rec)
                by_scope[scope] += 1
                for s in shims_found:
                    by_shim[s] += 1

    on_disk_legacy = sorted(p for p in LEGACY_ON_DISK_FILES if (repo_root / p).is_file())
    return {
        "scanned_scopes": list(AUDIT_SCOPES),
        "target_shims": list(TARGET_SHIM_NAMES),
        "legacy_shims_on_disk": on_disk_legacy,
        "total_files_referencing_c_shims": len(entries),
        "counts_by_category": {k: len(v) for k, v in categories.items()},
        "counts_by_scope": by_scope,
        "counts_by_shim_token": by_shim,
        "production_callers_remaining": [e["path"] for e in categories["production_caller"]],
        "files_by_category": {k: [e["path"] for e in v] for k, v in categories.items()},
        "entries": entries,
    }


def scan_repository(repo_root: Path) -> dict[str, Any]:
    """Compatibility alias returning the deterministic `zed/selfhost/**` + `scripts/**` inventory."""
    return scan_production_scopes(repo_root)


def audit_production_scripts(
    repo_root: Path,
    compiler: Path,
    *,
    audit_only: bool,
) -> dict[str, Any]:
    checks: list[dict[str, Any]] = []
    failures: list[str] = []

    tmp_dir = Path(tempfile.mkdtemp(prefix="58r_cutover_dryrun_", dir="/tmp"))
    try:
        # 1. Syntax checks across all 6 production scripts.
        for rel in PRODUCTION_SCRIPTS:
            fpath = repo_root / rel
            if not fpath.is_file():
                failures.append(f"missing production script: {rel}")
                continue
            if rel.endswith(".sh"):
                proc = run_cmd(["bash", "-n", str(fpath)], cwd=repo_root, check=False)
                if proc.returncode != 0:
                    failures.append(f"bash -n failed on {rel}: {proc.stderr.strip()}")
                else:
                    checks.append({"check": f"syntax:{rel}", "ok": True})
            elif rel.endswith(".py"):
                try:
                    py_compile.compile(str(fpath), cfile=str(tmp_dir / f"{fpath.stem}.pyc"), doraise=True)
                    checks.append({"check": f"syntax:{rel}", "ok": True})
                except py_compile.PyCompileError as exc:
                    failures.append(f"py_compile failed on {rel}: {exc}")

        # 2. Verify Zero-C-Shim DEFAULT markers + zero active C-shim compilation lines in production scripts.
        rel_sh = (repo_root / "scripts/build_pure_zed_release.sh").read_text(encoding="utf-8")
        for needle, desc in (
            ("local zero_c_shim=1", "build_pure_zed_release.sh defaults zero_c_shim=1"),
            ("forbid_legacy_c_shim_in_release", "build_pure_zed_release.sh has fail-closed C-shim guard"),
            ("verify_zero_c_shim_release_elf", "build_pure_zed_release.sh audits linked release ELFs"),
        ):
            if needle not in rel_sh:
                failures.append(f"missing invariant ({desc}) in scripts/build_pure_zed_release.sh")
            else:
                checks.append({"check": desc, "ok": True})
        for forbidden_def in ("compile_rt_shim_zero_libm()", "compile_mcp_tty_bridge()", "stage_runtime_shim_bundle()"):
            if forbidden_def in rel_sh:
                failures.append(f"legacy C-shim helper still present in scripts/build_pure_zed_release.sh: {forbidden_def}")

        gates_sh = (repo_root / "scripts/check_v091_pre_release_gates.sh").read_text(encoding="utf-8")
        if "rt_exports_s1_gap" not in gates_sh or "rt_exports_s1_tail" not in gates_sh:
            failures.append("check_v091_pre_release_gates.sh does not verify pure-Zed rt_exports_s1_{gap,tail}")
        else:
            checks.append({"check": "check_v091_pre_release_gates.sh pure-Zed ZABI bridge", "ok": True})

        api_sh = (repo_root / "scripts/build_api_docs.sh").read_text(encoding="utf-8")
        if "libzed_rt_pure.a" not in api_sh or "zed_start.o" not in api_sh:
            failures.append("build_api_docs.sh does not link pure-Zed libzed_rt_pure.a + zed_start.o")
        else:
            checks.append({"check": "build_api_docs.sh pure-Zed Zero-C-Shim link", "ok": True})

        # 3. Live behavioral probes on default (NO --zero-c-shim flag!) production invocations.
        if not audit_only:
            # 3a. build_pure_zed_release.sh build-native MUST reject --cc gcc & --rt-shim EVEN WITHOUT --zero-c-shim!
            for label, extra in (
                ("build-native default forbids --cc gcc", ["--cc", "gcc"]),
                ("build-native default forbids --rt-shim", ["--rt-shim", "/tmp/fake_rt_shim.o"]),
            ):
                p = run_cmd(
                    [
                        "bash",
                        str(repo_root / "scripts/build_pure_zed_release.sh"),
                        "build-native",
                        "--target",
                        "x86_64-linux",
                        "--tag",
                        "v0.9.1",
                        "--stage-dir",
                        str(tmp_dir / "neg_stage"),
                        *extra,
                    ],
                    cwd=repo_root,
                    check=False,
                )
                if p.returncode == 0:
                    failures.append(f"{label}: unexpectedly succeeded!")
                else:
                    checks.append({"check": label, "ok": True, "rc": p.returncode})

            # 3b. build_all_4_standalone_bins.py --dry-run (WITHOUT --zero-c-shim!) MUST default to Zero-C-Shim!
            if compiler.is_file() and os.access(compiler, os.X_OK):
                p4 = run_cmd(
                    [
                        sys.executable,
                        str(repo_root / "scripts/build_all_4_standalone_bins.py"),
                        "--dry-run",
                        "--stage2-latest",
                        str(compiler),
                    ],
                    cwd=repo_root,
                    check=False,
                )
                if p4.returncode != 0:
                    failures.append(f"build_all_4_standalone_bins.py --dry-run failed: {p4.stderr.strip()}")
                else:
                    plan = json.loads(p4.stdout)
                    if (
                        plan.get("zero_c_shim") is True
                        and plan.get("zero_c_shim_default") is True
                        and plan.get("c_shim_count") == 0
                        and plan.get("libc_flag_count") == 0
                        and plan.get("c_compiler_invocations") == 0
                    ):
                        checks.append({"check": "build_all_4_standalone_bins.py default Zero-C-Shim dry-run", "ok": True})
                    else:
                        failures.append(f"build_all_4_standalone_bins.py default dry-run not pure Zero-C-Shim: {plan}")
            else:
                checks.append({"check": "build_all_4_standalone_bins.py default dry-run", "ok": True, "skipped": "compiler absent"})

            # 3c. build_v091_4bins_and_zabi_plugins.sh --dry-run (WITHOUT --zero-c-shim!) & --rt-shim negative control!
            pv = run_cmd(
                [
                    "bash",
                    str(repo_root / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
                    "--dry-run",
                    "--out-dir",
                    str(tmp_dir / "v091_dry"),
                ],
                cwd=repo_root,
                check=False,
            )
            if pv.returncode != 0 or "zero_c_shim=1 (DEFAULT)" not in pv.stdout or "libzed_rt_pure.a" not in pv.stdout:
                failures.append(
                    f"build_v091_4bins_and_zabi_plugins.sh --dry-run did not default to Zero-C-Shim: {pv.stdout} {pv.stderr}"
                )
            else:
                checks.append({"check": "build_v091_4bins_and_zabi_plugins.sh default Zero-C-Shim dry-run", "ok": True})

            pv_neg = run_cmd(
                [
                    "bash",
                    str(repo_root / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
                    "--out-dir",
                    str(tmp_dir / "v091_neg"),
                    "--rt-shim",
                    "/tmp/fake_rt_shim.o",
                ],
                cwd=repo_root,
                check=False,
            )
            if pv_neg.returncode == 0:
                failures.append("build_v091_4bins_and_zabi_plugins.sh unexpectedly accepted --rt-shim!")
            else:
                checks.append({"check": "build_v091_4bins_and_zabi_plugins.sh rejects --rt-shim", "ok": True, "rc": pv_neg.returncode})

            # 3d. test_clean_tarball_smoke.sh --self-test (verifies pure-Zed archive & legacy shim rejection)
            ps = run_cmd(
                ["bash", str(repo_root / "scripts/test_clean_tarball_smoke.sh"), "--self-test"],
                cwd=repo_root,
                check=False,
            )
            if ps.returncode != 0:
                failures.append(f"test_clean_tarball_smoke.sh --self-test failed: {ps.stderr.strip()}")
            else:
                checks.append({"check": "test_clean_tarball_smoke.sh --self-test", "ok": True})
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    return {
        "passed": len(failures) == 0,
        "checks_passed": len(checks),
        "failures": failures,
        "checks": checks,
    }


def run_optional_live_proofs(repo_root: Path, compiler: Path, cc_bin: str) -> dict[str, Any]:
    results: dict[str, Any] = {}
    for key, rel in (
        ("stage_z3_e2e_cutover", "scripts/test_zero_c_shim_e2e_cutover.py"),
        ("stage_z5_live_link", "scripts/verify_zero_c_shim_live_link.py"),
    ):
        proc = run_cmd(
            [sys.executable, str(repo_root / rel), "--compiler", str(compiler), "--cc", cc_bin],
            cwd=repo_root,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"{rel} failed (rc={proc.returncode})\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
            )
        lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        results[key] = {
            "script": rel,
            "passed": True,
            "rc": proc.returncode,
            "summary_line": lines[-1] if lines else "OK",
        }
    return results


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic Zero-C-Shim production cutover & C-shim deletion dry-run audit."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C compiler (used only when --with-live-proofs is passed)",
    )
    parser.add_argument(
        "--audit-only",
        action="store_true",
        help="Run static scope scan + syntax/invariant checks without spawning behavioral sub-scripts",
    )
    parser.add_argument(
        "--with-live-proofs",
        action="store_true",
        help="Also run Stage Z3 & Z5 live link verification scripts",
    )
    parser.add_argument(
        "--compact-entries",
        action="store_true",
        help="Omit detailed per-file line-sample entries from JSON stdout (keeps files_by_category)",
    )
    args = parser.parse_args(argv)

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)

    inventory = scan_production_scopes(repo_root)
    prod_audit = audit_production_scripts(repo_root, compiler, audit_only=args.audit_only)
    live_proofs: dict[str, Any] = {}
    if args.with_live_proofs:
        live_proofs = run_optional_live_proofs(repo_root, compiler, args.cc)

    prod_callers = inventory["production_callers_remaining"]
    ready_for_cutover = len(prod_callers) == 0 and prod_audit["passed"]

    out_inv = dict(inventory)
    if args.compact_entries:
        out_inv.pop("entries", None)

    report: dict[str, Any] = {
        "stage": "ZERO_C_SHIM_DEFAULT_CUTOVER_DRYRUN_AUDIT",
        "inventory": out_inv,
        "production_scripts_audit": prod_audit,
        "readiness": {
            "production_callers_count": len(prod_callers),
            "production_callers_remaining": prod_callers,
            "all_production_script_checks_passed": prod_audit["passed"],
            "ready_for_zero_shim_default_cutover": ready_for_cutover,
            "legacy_c_shims_pending_final_git_rm": inventory["legacy_shims_on_disk"],
            "legacy_compat_pure_modules": inventory["files_by_category"]["legacy_compat_pure_module"],
            "test_harness_files_count": inventory["counts_by_category"]["test_harness"],
            "deletion_gate_files_count": inventory["counts_by_category"]["deletion_gate"],
            "next_step": (
                "Physical `git rm zed/selfhost/stage1_driver/rt_shim.c "
                "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h "
                "zed/selfhost/zedc_full/mcp_tty_bridge.c` once test harnesses finish migrating."
            ),
        },
    }
    if live_proofs:
        report["live_verifications"] = live_proofs

    print(json.dumps(report, indent=2))
    return 0 if ready_for_cutover else 2


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
