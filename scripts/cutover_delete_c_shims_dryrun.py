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

WORKFLOW_SHIM_RX = re.compile(
    r"rt_shim\.(?:c|o)|rt_shim_ecs_v091\.h|mcp_tty_bridge\.(?:c|o)"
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

# Build / CI / test / fuzz / bench / parity runner scripts cut over in agy59e to default
# cleanly to pure-Zed `libzed_rt_pure.a` + `zed_start.o` and work 100% cleanly post-delete.
CI_AND_TEST_RUNNER_SCRIPTS: tuple[str, ...] = (
    "scripts/check_all_test_suites.sh",
    "scripts/test_corpus_e2e.sh",
    "scripts/test_bootstrap_gate.sh",
    "scripts/run_bootstrapped_self_fuzz.sh",
    "scripts/run_colab_self_fuzz.py",
    "scripts/bench_c_vs_zed_pmu.sh",
    "scripts/verify_audit_and_bench_parity.sh",
    "scripts/run_wasm_wasi_parity.sh",
    "scripts/run_riscv64_qemu_parity.sh",
    "scripts/test_wasm_c61_wasmtime_parity.sh",
    "scripts/verify_spirv_val.sh",
    "scripts/rea_c_vs_zed_disasm_audit.py",
    "scripts/test_audit_57r_w10_w11_w21_l128.py",
)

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
        "scripts/check_v091_distribution_channels.py",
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


def scan_github_workflows(repo_root: Path) -> dict[str, Any]:
    """Deterministically scans `.github/workflows/**` for legacy C-shim references."""
    wf_root = repo_root / ".github" / "workflows"
    entries: list[dict[str, Any]] = []
    total_hits = 0
    if wf_root.is_dir():
        for p in sorted(wf_root.rglob("*")):
            if not p.is_file() or p.is_symlink():
                continue
            rel = p.relative_to(repo_root).as_posix()
            text = p.read_text(encoding="utf-8", errors="ignore")
            hit_lines: list[int] = []
            tokens: set[str] = set()
            for ln, line in enumerate(text.splitlines(), 1):
                stripped = line.strip()
                if stripped.startswith("#"):
                    continue
                found = WORKFLOW_SHIM_RX.findall(line)
                if found:
                    hit_lines.append(ln)
                    tokens.update(found)
            if hit_lines:
                total_hits += len(hit_lines)
                entries.append(
                    {
                        "path": rel,
                        "tokens": sorted(tokens),
                        "match_count": len(hit_lines),
                        "lines": hit_lines[:20],
                    }
                )
    return {
        "scanned_dir": ".github/workflows",
        "files_with_legacy_refs_count": len(entries),
        "total_legacy_ref_lines": total_hits,
        "files": entries,
    }


def _make_post_delete_shadow_repo(repo_root: Path, shadow_root: Path) -> None:
    """Create a fast shadow repo where `scripts/` is materialized as regular files and ALL 3 legacy
    C shims are PHYSICALLY ABSENT under `zed/selfhost/`, so `REPO_ROOT="$(dirname "$0")/.."` and
    `Path(__file__).resolve()` stay strictly inside `shadow_root`."""
    shadow_root.mkdir(parents=True, exist_ok=True)
    for child in sorted(repo_root.iterdir()):
        if child.name in (".git", "dist", "target", "build", "scripts", "zed"):
            continue
        os.symlink(str(child), str(shadow_root / child.name))

    # Materialize `scripts/` as real files so bash `$0` and Python `Path(__file__).resolve()`
    # resolve `REPO_ROOT` strictly to `shadow_root`.
    src_scripts = repo_root / "scripts"
    for dirpath, dirnames, filenames in os.walk(src_scripts):
        dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS]
        rel_dir = Path(dirpath).relative_to(repo_root)
        dst_dir = shadow_root / rel_dir
        dst_dir.mkdir(parents=True, exist_ok=True)
        for fn in filenames:
            src_f = Path(dirpath) / fn
            if src_f.is_symlink():
                continue
            shutil.copy2(str(src_f), str(dst_dir / fn))

    # Recreate `zed/` overlay with ONLY the 3 legacy C-shim files physically absent.
    (shadow_root / "zed").mkdir()
    for child in sorted((repo_root / "zed").iterdir()):
        if child.name == "selfhost":
            continue
        os.symlink(str(child), str(shadow_root / "zed" / child.name))

    (shadow_root / "zed" / "selfhost").mkdir()
    for child in sorted((repo_root / "zed" / "selfhost").iterdir()):
        if child.name in ("stage1_driver", "zedc_full"):
            continue
        os.symlink(str(child), str(shadow_root / "zed" / "selfhost" / child.name))

    for sub, omit in (
        ("stage1_driver", {"rt_shim.c", "rt_shim_ecs_v091.h"}),
        ("zedc_full", {"mcp_tty_bridge.c"}),
    ):
        src_sub = repo_root / "zed" / "selfhost" / sub
        dst_sub = shadow_root / "zed" / "selfhost" / sub
        dst_sub.mkdir()
        for child in sorted(src_sub.iterdir()):
            if child.name in omit:
                continue
            os.symlink(str(child), str(dst_sub / child.name))


def audit_post_delete_readiness(
    repo_root: Path,
    compiler: Path,
    *,
    audit_only: bool,
) -> dict[str, Any]:
    """Verify ZERO production scripts, runner scripts, or release paths break when all 3 C shims are absent."""
    checks: list[dict[str, Any]] = []
    failures: list[str] = []
    tmp_dir = Path(tempfile.mkdtemp(prefix="59e_post_delete_audit_", dir="/tmp"))
    try:
        # 1. Syntax & pure-Zed default invariant checks across all CI/test/fuzz/bench/parity runners.
        for rel in CI_AND_TEST_RUNNER_SCRIPTS:
            fpath = repo_root / rel
            if not fpath.is_file():
                failures.append(f"missing runner script: {rel}")
                continue
            if rel.endswith(".sh"):
                proc = run_cmd(["bash", "-n", str(fpath)], cwd=repo_root, check=False)
                if proc.returncode != 0:
                    failures.append(f"bash -n failed on {rel}: {proc.stderr.strip()}")
                else:
                    checks.append({"check": f"runner_syntax:{rel}", "ok": True})
            elif rel.endswith(".py"):
                try:
                    py_compile.compile(str(fpath), cfile=str(tmp_dir / f"{fpath.stem}.pyc"), doraise=True)
                    checks.append({"check": f"runner_syntax:{rel}", "ok": True})
                except py_compile.PyCompileError as exc:
                    failures.append(f"py_compile failed on {rel}: {exc}")

            src_txt = fpath.read_text(encoding="utf-8")
            if "libzed_rt_pure.a" not in src_txt:
                failures.append(f"{rel} does not wire pure-Zed libzed_rt_pure.a as default runtime")
            else:
                checks.append({"check": f"runner_pure_rt_default:{rel}", "ok": True})

            # Ensure no unconditional hard-coded C-shim default assignment remains.
            for bad_default in (
                'RT_SHIM="$ROOT_DIR/zed/selfhost/stage1_driver/rt_shim.c"',
                'RT_SHIM_O="${RT_SHIM_O:-/tmp/rt_shim_v21.o}"',
                'RT_OBJ="${RT_OBJ:-/tmp/rt_shim_v21.o}"',
            ):
                if bad_default in src_txt:
                    failures.append(f"{rel} still contains unconditional legacy default: {bad_default}")

        # 1b. Syntax & post-delete readiness checks for stage_z20g_zero_c_shim_final_gate.py and codemod_v091_grammar.py.
        for extra_py in (
            "scripts/stage_z20g_zero_c_shim_final_gate.py",
            "scripts/codemod_v091_grammar.py",
        ):
            epath = repo_root / extra_py
            if not epath.is_file():
                failures.append(f"missing script: {extra_py}")
                continue
            try:
                py_compile.compile(str(epath), cfile=str(tmp_dir / f"{epath.stem}.pyc"), doraise=True)
                checks.append({"check": f"script_syntax:{extra_py}", "ok": True})
            except py_compile.PyCompileError as exc:
                failures.append(f"py_compile failed on {extra_py}: {exc}")
            etext = epath.read_text(encoding="utf-8")
            if extra_py == "scripts/codemod_v091_grammar.py":
                if TARGET_SHIM_RX.search(etext):
                    failures.append("scripts/codemod_v091_grammar.py unexpectedly references legacy C shims")
                else:
                    checks.append({"check": "codemod_v091_grammar:zero_c_shim_refs", "ok": True})
            elif extra_py == "scripts/stage_z20g_zero_c_shim_final_gate.py":
                if "has_legacy_rt_shim" not in etext or "differential_same_stage1_o_vs_rt_shim" not in etext or "post_delete_pure_zed_only" not in etext:
                    failures.append(
                        "scripts/stage_z20g_zero_c_shim_final_gate.py missing pre-delete same-stage1_o differential + post-delete pure-Zed gate5 support"
                    )
                else:
                    checks.append({"check": "stage_z20g:gate5_same_stage1_and_post_delete", "ok": True})

        # 2. Live shadow-repo verification with ALL 3 C shim files physically absent!
        shadow_verified = False
        if not audit_only:
            shadow_repo = tmp_dir / "shadow_repo"
            _make_post_delete_shadow_repo(repo_root, shadow_repo)

            # Assert all 3 legacy C shims are genuinely absent in the shadow repo.
            for rel_shim in sorted(LEGACY_ON_DISK_FILES):
                if (shadow_repo / rel_shim).exists():
                    failures.append(f"shadow repo unexpectedly still contains {rel_shim}")
            checks.append({"check": "shadow_repo:all_3_c_shims_absent", "ok": True})

            # 2a. build_pure_zed_release.sh check-version-sync + resolve-tag + stage-pure-rt --dry-run (0 C shims)
            p_vs = run_cmd(
                ["bash", str(shadow_repo / "scripts/build_pure_zed_release.sh"), "check-version-sync"],
                cwd=shadow_repo,
                check=False,
            )
            if p_vs.returncode != 0:
                failures.append(f"post-delete build_pure_zed_release.sh check-version-sync failed: {p_vs.stderr.strip()}")
            else:
                checks.append({"check": "post_delete:build_pure_zed_release.sh check-version-sync", "ok": True})

            p_rt = run_cmd(
                ["bash", str(shadow_repo / "scripts/build_pure_zed_release.sh"), "resolve-tag"],
                cwd=shadow_repo,
                check=False,
            )
            if p_rt.returncode != 0 or not p_rt.stdout.strip().startswith("v"):
                failures.append(f"post-delete build_pure_zed_release.sh resolve-tag failed: {p_rt.stdout} {p_rt.stderr}")
            else:
                checks.append({"check": "post_delete:build_pure_zed_release.sh resolve-tag", "ok": True})

            if compiler.is_file() and os.access(compiler, os.X_OK):
                p_spr = run_cmd(
                    [
                        "bash",
                        str(shadow_repo / "scripts/build_pure_zed_release.sh"),
                        "stage-pure-rt",
                        "--dry-run",
                        "--stage-dir",
                        str(tmp_dir / "spr_stage"),
                        "--compiler",
                        str(compiler),
                    ],
                    cwd=shadow_repo,
                    check=False,
                )
                if p_spr.returncode != 0 or "STAGE_PURE_RT_DRY_RUN_OK" not in p_spr.stdout:
                    failures.append(
                        f"post-delete stage-pure-rt --dry-run failed: {p_spr.stdout} {p_spr.stderr}"
                    )
                else:
                    checks.append({"check": "post_delete:build_pure_zed_release.sh stage-pure-rt --dry-run", "ok": True})

                p_4b = run_cmd(
                    [
                        sys.executable,
                        str(shadow_repo / "scripts/build_all_4_standalone_bins.py"),
                        "--dry-run",
                        "--stage2-latest",
                        str(compiler),
                    ],
                    cwd=shadow_repo,
                    check=False,
                )
                if p_4b.returncode != 0 or json.loads(p_4b.stdout).get("c_shim_count") != 0:
                    failures.append(f"post-delete build_all_4_standalone_bins.py --dry-run failed: {p_4b.stderr}")
                else:
                    checks.append({"check": "post_delete:build_all_4_standalone_bins.py --dry-run", "ok": True})

            # 2b. build_v091_4bins_and_zabi_plugins.sh --dry-run (0 C shims)
            p_v091 = run_cmd(
                [
                    "bash",
                    str(shadow_repo / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
                    "--dry-run",
                    "--out-dir",
                    str(tmp_dir / "v091_shadow"),
                ],
                cwd=shadow_repo,
                check=False,
            )
            if p_v091.returncode != 0 or "zero_c_shim=1 (DEFAULT)" not in p_v091.stdout:
                failures.append(f"post-delete build_v091_4bins_and_zabi_plugins.sh --dry-run failed: {p_v091.stderr}")
            else:
                checks.append({"check": "post_delete:build_v091_4bins_and_zabi_plugins.sh --dry-run", "ok": True})

            # 2c. test_clean_tarball_smoke.sh --self-test (0 C shims)
            p_sm = run_cmd(
                ["bash", str(shadow_repo / "scripts/test_clean_tarball_smoke.sh"), "--self-test"],
                cwd=shadow_repo,
                check=False,
            )
            if p_sm.returncode != 0:
                failures.append(f"post-delete test_clean_tarball_smoke.sh --self-test failed: {p_sm.stderr.strip()}")
            else:
                checks.append({"check": "post_delete:test_clean_tarball_smoke.sh --self-test", "ok": True})

            # 2d. test_corpus_e2e.sh --self-test (0 C shims!)
            p_ce = run_cmd(
                ["bash", str(shadow_repo / "scripts/test_corpus_e2e.sh"), "--self-test"],
                cwd=shadow_repo,
                check=False,
            )
            if p_ce.returncode != 0 or "CORPUS_E2E_SELF_TEST_OK" not in p_ce.stdout:
                failures.append(f"post-delete test_corpus_e2e.sh --self-test failed: {p_ce.stdout} {p_ce.stderr}")
            else:
                checks.append({"check": "post_delete:test_corpus_e2e.sh --self-test", "ok": True})

            # 2e. test_bootstrap_gate.sh --list-gates (0 C shims)
            p_bg = run_cmd(
                ["bash", str(shadow_repo / "scripts/test_bootstrap_gate.sh"), "--list-gates"],
                cwd=shadow_repo,
                check=False,
            )
            if p_bg.returncode != 0:
                failures.append(f"post-delete test_bootstrap_gate.sh --list-gates failed: {p_bg.stderr.strip()}")
            else:
                checks.append({"check": "post_delete:test_bootstrap_gate.sh --list-gates", "ok": True})

            # 2f. run_bootstrapped_self_fuzz.sh --dry-run + run_colab_self_fuzz.py payload (0 C shims!)
            dummy_zedc = tmp_dir / "dummy_zedc"
            dummy_zedc.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            dummy_zedc.chmod(0o755)
            fake_libzed = tmp_dir / "fake_libzed"
            (fake_libzed / "src" / "fuzz_smt").mkdir(parents=True, exist_ok=True)
            (fake_libzed / "src" / "fuzz_smt" / "zed_fuzz_cli.zed").write_text("PortCaps = [];\nmain() -> int = 0;\n")
            (fake_libzed / "src" / "fuzz_smt" / "unified_corpus_runner.zed").write_text("PortCaps = [];\n")

            p_sf = run_cmd(
                [
                    "bash",
                    str(shadow_repo / "scripts/run_bootstrapped_self_fuzz.sh"),
                    "--zedc",
                    str(dummy_zedc),
                    "--libzed-dir",
                    str(fake_libzed),
                    "--smoke",
                    "--out-dir",
                    str(tmp_dir / "sf_dry"),
                    "--dry-run",
                ],
                cwd=shadow_repo,
                check=False,
            )
            if p_sf.returncode != 0 or "active_shards: 2" not in p_sf.stdout:
                failures.append(f"post-delete run_bootstrapped_self_fuzz.sh --dry-run failed: {p_sf.stderr}")
            else:
                checks.append({"check": "post_delete:run_bootstrapped_self_fuzz.sh --dry-run", "ok": True})

            p_col = run_cmd(
                [
                    sys.executable,
                    "-c",
                    (
                        "import importlib.util, io, pathlib, tarfile, sys; "
                        "spec = importlib.util.spec_from_file_location('rcf', sys.argv[1]); "
                        "m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); "
                        "raw = m.build_payload_tar_xz(repo_root=pathlib.Path(sys.argv[2]), "
                        "zedc_path=pathlib.Path(sys.argv[3]), libzed_dir=pathlib.Path(sys.argv[4])); "
                        "tf = tarfile.open(fileobj=io.BytesIO(raw), mode='r:xz'); "
                        "names = set(tf.getnames()); "
                        "assert not any('rt_shim' in n or 'mcp_tty_bridge' in n for n in names), 'legacy shim in payload'; "
                        "assert 'payload/repo/scripts/build_pure_zed_release.sh' in names; "
                        "assert any(n.startswith('payload/repo/zed/prelude/rt_kernel/') for n in names), 'missing rt_kernel'; "
                        "assert any(n.startswith('payload/repo/zed/prelude/rt_kernel_ext/') for n in names), 'missing rt_kernel_ext'"
                    ),
                    str(shadow_repo / "scripts/run_colab_self_fuzz.py"),
                    str(shadow_repo),
                    str(dummy_zedc),
                    str(fake_libzed),
                ],
                cwd=shadow_repo,
                check=False,
            )
            if p_col.returncode != 0:
                failures.append(f"post-delete run_colab_self_fuzz.py build_payload_tar_xz failed: {p_col.stderr}")
            else:
                checks.append({"check": "post_delete:run_colab_self_fuzz.py payload (0 C shims + full pure RT closure)", "ok": True})

            # 2f-bis. stage_z20g_zero_c_shim_final_gate.py + check_v091_pre_release_gates.sh in post-delete shadow repo
            p_z20g = run_cmd(
                [
                    sys.executable,
                    "-c",
                    (
                        "import importlib.util, pathlib, sys; "
                        "shadow = pathlib.Path(sys.argv[2]); "
                        "sys.path.insert(0, str(shadow / 'scripts')); "
                        "spec = importlib.util.spec_from_file_location('z20g_shadow', sys.argv[1]); "
                        "m = importlib.util.module_from_spec(spec); sys.modules['z20g_shadow'] = m; spec.loader.exec_module(m); "
                        "assert m.has_legacy_rt_shim(shadow) is False, 'shadow must not have rt_shim.c'; "
                        "sha, cc = m.check_prerequisites(pathlib.Path(sys.argv[3]), 'nonexistent_cc_post_delete', repo_root=shadow); "
                        "assert len(sha) == 64 and cc == '', f'unexpected prereqs: {sha!r} {cc!r}'"
                    ),
                    str(shadow_repo / "scripts/stage_z20g_zero_c_shim_final_gate.py"),
                    str(shadow_repo),
                    str(dummy_zedc),
                ],
                cwd=shadow_repo,
                check=False,
            )
            if p_z20g.returncode != 0:
                failures.append(f"post-delete stage_z20g_zero_c_shim_final_gate.py shadow check failed: {p_z20g.stderr}")
            else:
                checks.append({"check": "post_delete:stage_z20g_zero_c_shim_final_gate.py (0 C shims, 0 cc required)", "ok": True})

            p_gates_help = run_cmd(
                ["bash", str(shadow_repo / "scripts/check_v091_pre_release_gates.sh"), "--help"],
                cwd=shadow_repo,
                check=False,
            )
            if p_gates_help.returncode != 0 or "check_v091_pre_release_gates.sh" not in p_gates_help.stdout:
                failures.append(f"post-delete check_v091_pre_release_gates.sh --help failed: {p_gates_help.stderr}")
            else:
                checks.append({"check": "post_delete:check_v091_pre_release_gates.sh --help", "ok": True})

            # 2g. verify_audit_and_bench_parity.sh --self-test (0 C shims!)
            p_ab = run_cmd(
                ["bash", str(shadow_repo / "scripts/verify_audit_and_bench_parity.sh"), "--self-test"],
                cwd=shadow_repo,
                check=False,
            )
            if p_ab.returncode != 0 or "VERIFY_AUDIT_AND_BENCH_PARITY_SELF_TEST_OK" not in p_ab.stdout:
                failures.append(f"post-delete verify_audit_and_bench_parity.sh --self-test failed: {p_ab.stderr}")
            else:
                checks.append({"check": "post_delete:verify_audit_and_bench_parity.sh --self-test", "ok": True})

            # 2h. check_all_test_suites.sh default --run-rtg (NO --zero-c-shim flag!) works with 0 C shims!
            cc_bin = shutil.which("gcc") or shutil.which("clang") or shutil.which("cc")
            ld_bin = shutil.which("ld.lld") or shutil.which("ld")
            if cc_bin and ld_bin:
                prt_dir = tmp_dir / "shadow_pure_rt"
                prt_dir.mkdir(parents=True, exist_ok=True)
                (prt_dir / "zed_start.c").write_text(
                    "#include <stdint.h>\n"
                    "extern int64_t zed_main(int64_t m);\n"
                    "void _start(void) {\n"
                    "  int64_t rc = zed_main(0);\n"
                    "  long code = (rc == 0) ? 0 : ((rc >= 1 && rc <= 123) ? (long)rc : 123);\n"
                    '  __asm__ volatile("syscall" :: "a"(231L), "D"(code) : "rcx", "r11", "memory");\n'
                    "  __builtin_unreachable();\n"
                    "}\n",
                    encoding="utf-8",
                )
                (prt_dir / "rt_stub.c").write_text(
                    "long g_s1_live_objects = 0;\n"
                    "void s1_init_argv(int argc, char **argv) { (void)argc; (void)argv; }\n"
                    "long s1_verify_live_zero(void) { return 0; }\n"
                    "long s1_int_return_main(long v) { return v; }\n",
                    encoding="utf-8",
                )
                run_cmd([cc_bin, "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pic", "-fno-asynchronous-unwind-tables", "-c", str(prt_dir / "zed_start.c"), "-o", str(prt_dir / "zed_start.o")])
                run_cmd([cc_bin, "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pic", "-fno-asynchronous-unwind-tables", "-c", str(prt_dir / "rt_stub.c"), "-o", str(prt_dir / "rt_stub.o")])
                run_cmd(["ar", "rcs", str(prt_dir / "libzed_rt_pure.a"), str(prt_dir / "rt_stub.o")])

                mock_cc = tmp_dir / "shadow_mock_zedc.sh"
                mock_cc.write_text(
                    "#!/usr/bin/env bash\nset -euo pipefail\ncmd=\"$1\"; shift\n"
                    'if [ "$cmd" = "check" ]; then exit 0; fi\n'
                    'if [ "$cmd" = "emit-obj" ]; then\n'
                    '  if [ "${1:-}" = "--target" ]; then shift 2; fi\n'
                    '  src="$1"; out="$2"; tmpc="${out}.c"\n'
                    '  printf \'#include <stdint.h>\\nint64_t zed_main(int64_t m) { (void)m; return 0; }\\n\' > "$tmpc"\n'
                    f'  "{cc_bin}" -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "$tmpc" -o "$out"\n'
                    '  rm -f "$tmpc"; exit 0\n'
                    "fi\nexit 2\n",
                    encoding="utf-8",
                )
                mock_cc.chmod(0o755)
                ok_zed = tmp_dir / "shadow_ok_rtg_tests.zed"
                ok_zed.write_text("PortCaps = [];\nmain() -> int = 0;\n", encoding="utf-8")
                p_ca = run_cmd(
                    [
                        "bash",
                        str(shadow_repo / "scripts/check_all_test_suites.sh"),
                        "--run-rtg",
                        "--compiler",
                        str(mock_cc),
                        "--pure-rt-archive",
                        str(prt_dir / "libzed_rt_pure.a"),
                        "--pure-start-obj",
                        str(prt_dir / "zed_start.o"),
                        "--file",
                        str(ok_zed),
                    ],
                    cwd=shadow_repo,
                    check=False,
                )
                if p_ca.returncode != 0 or "zero_c_shim=1" not in p_ca.stdout or "executed=1 passed=1" not in p_ca.stdout:
                    failures.append(f"post-delete check_all_test_suites.sh default --run-rtg failed: {p_ca.stdout} {p_ca.stderr}")
                else:
                    checks.append({"check": "post_delete:check_all_test_suites.sh default --run-rtg (zero_c_shim=1)", "ok": True})

                # Negative control: explicit --legacy-c-shim MUST fail closed cleanly when rt_shim.c is absent!
                p_leg = run_cmd(
                    [
                        "bash",
                        str(shadow_repo / "scripts/check_all_test_suites.sh"),
                        "--run-rtg",
                        "--legacy-c-shim",
                        "--compiler",
                        str(mock_cc),
                        "--file",
                        str(ok_zed),
                    ],
                    cwd=shadow_repo,
                    check=False,
                )
                if p_leg.returncode == 0:
                    failures.append("post-delete check_all_test_suites.sh --legacy-c-shim unexpectedly passed with rt_shim.c absent!")
                else:
                    checks.append({"check": "post_delete:check_all_test_suites.sh --legacy-c-shim fails closed cleanly", "ok": True, "rc": p_leg.returncode})

            shadow_verified = True
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    return {
        "passed": len(failures) == 0,
        "shadow_repo_verified": shadow_verified,
        "runner_scripts_audited": list(CI_AND_TEST_RUNNER_SCRIPTS),
        "checks_passed": len(checks),
        "failures": failures,
        "checks": checks,
    }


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
    parser.add_argument(
        "--strict-workflows",
        action="store_true",
        help="Also fail closed if `.github/workflows/**` still contains legacy rt_shim/mcp_tty_bridge refs",
    )
    args = parser.parse_args(argv)

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)

    inventory = scan_production_scopes(repo_root)
    wf_audit = scan_github_workflows(repo_root)
    prod_audit = audit_production_scripts(repo_root, compiler, audit_only=args.audit_only)
    post_delete_audit = audit_post_delete_readiness(repo_root, compiler, audit_only=args.audit_only)
    live_proofs: dict[str, Any] = {}
    if args.with_live_proofs:
        live_proofs = run_optional_live_proofs(repo_root, compiler, args.cc)

    prod_callers = inventory["production_callers_remaining"]
    workflows_clean = wf_audit["files_with_legacy_refs_count"] == 0
    ready_for_cutover = (
        len(prod_callers) == 0
        and prod_audit["passed"]
        and post_delete_audit["passed"]
        and (workflows_clean or not args.strict_workflows)
    )

    out_inv = dict(inventory)
    if args.compact_entries:
        out_inv.pop("entries", None)

    report: dict[str, Any] = {
        "stage": "ZERO_C_SHIM_DEFAULT_CUTOVER_DRYRUN_AUDIT",
        "inventory": out_inv,
        "github_workflows_audit": wf_audit,
        "production_scripts_audit": prod_audit,
        "post_delete_runners_audit": post_delete_audit,
        "readiness": {
            "production_callers_count": len(prod_callers),
            "production_callers_remaining": prod_callers,
            "all_production_script_checks_passed": prod_audit["passed"],
            "all_post_delete_runner_checks_passed": post_delete_audit["passed"],
            "post_delete_shadow_repo_verified": post_delete_audit["shadow_repo_verified"],
            "workflows_with_legacy_c_shim_refs_count": wf_audit["files_with_legacy_refs_count"],
            "workflow_files_pending_cutover": [e["path"] for e in wf_audit["files"]],
            "ready_for_zero_shim_default_cutover": ready_for_cutover,
            "legacy_c_shims_pending_final_git_rm": inventory["legacy_shims_on_disk"],
            "legacy_compat_pure_modules": inventory["files_by_category"]["legacy_compat_pure_module"],
            "test_harness_files_count": inventory["counts_by_category"]["test_harness"],
            "deletion_gate_files_count": inventory["counts_by_category"]["deletion_gate"],
            "next_step": (
                "Zero-C-Shim cutover COMPLETE: all 3 legacy C shims physically removed and verified."
                if not inventory["legacy_shims_on_disk"]
                else (
                    "Physical `git rm zed/selfhost/stage1_driver/rt_shim.c "
                    "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h "
                    "zed/selfhost/zedc_full/mcp_tty_bridge.c` once Stage Z20g 5/5 passes."
                    if workflows_clean
                    else (
                        "Physical `git rm zed/selfhost/stage1_driver/rt_shim.c "
                        "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h "
                        "zed/selfhost/zedc_full/mcp_tty_bridge.c` once Stage Z20g 5/5 passes "
                        "(and follow-up `.github/workflows/*.yml` cutover PR)."
                    )
                )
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
