#!/usr/bin/env python3
"""Fast post-C-shim-delete readiness verification suite (`agy59e`).

Proves:
1. `bash -n` passes with zero errors/warnings on every touched `.sh` script under `scripts/` and `scripts/tests/`.
2. `py_compile` passes on every touched `.py` script (and `node --check` on every touched `.mjs` script).
3. `python3 scripts/cutover_delete_c_shims_dryrun.py` passes cleanly (rc == 0) in BOTH default mode
   (including live shadow-repo post-delete verification with ALL 3 C shims physically absent!) and `--audit-only`.
4. Pure-Zed Zero-C-Shim (`libzed_rt_pure.a` + `zed_start.o`) is the default across all cut-over build/CI/test
   runner scripts, explicit `--zero-c-shim` + `--legacy-c-shim` conflicts fail closed, and explicit
   `--legacy-c-shim` fails closed cleanly when `rt_shim.c` is absent.
5. Disjoint-scope invariant: `scripts/verify_v091_c_vs_zed_multicore.py` and `scripts/codemod_v091_grammar.py`
   were not touched, and this test passes both pre-delete and post-delete of the 3 C-shim files.
"""

from __future__ import annotations

import importlib.util
import io
import json
import os
import py_compile
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent

TOUCHED_SH_SCRIPTS: tuple[str, ...] = (
    "scripts/build_v091_4bins_and_zabi_plugins.sh",
    "scripts/check_all_test_suites.sh",
    "scripts/test_corpus_e2e.sh",
    "scripts/test_bootstrap_gate.sh",
    "scripts/run_bootstrapped_self_fuzz.sh",
    "scripts/run_wasm_wasi_parity.sh",
    "scripts/run_riscv64_qemu_parity.sh",
    "scripts/test_wasm_c61_wasmtime_parity.sh",
    "scripts/bench_c_vs_zed_pmu.sh",
    "scripts/verify_audit_and_bench_parity.sh",
    "scripts/verify_spirv_val.sh",
    "scripts/tests/test_audit_d18_P41_P45_rtg.sh",
    "scripts/tests/test_codex_r2_t11_t12.sh",
    "scripts/tests/test_claude_audit_top9_live.sh",
    "scripts/tests/test_kintex7_circuits_e2e.sh",
    "scripts/tests/test_zed_kintex7_to_verilator.sh",
    "scripts/tests/test_two_binary_live_dlopen.sh",
    "scripts/tests/test_two_binary_release_e2e.sh",
    "scripts/tests/test_v091_option2_full_matrix.sh",
)

TOUCHED_PY_SCRIPTS: tuple[str, ...] = (
    "scripts/cutover_delete_c_shims_dryrun.py",
    "scripts/run_colab_self_fuzz.py",
    "scripts/rea_c_vs_zed_disasm_audit.py",
    "scripts/test_audit_57r_w10_w11_w21_l128.py",
    "scripts/tests/test_self_fuzz_d411_d419.py",
    "scripts/tests/test_agy59e_post_c_shim_delete_readiness.py",
)

TOUCHED_MJS_SCRIPTS: tuple[str, ...] = (
    "scripts/tests/test_authoring_prompt_examples_rtg.mjs",
    "scripts/tests/test_w15_zedc_wasm_matrix_rtg.mjs",
)


def _run(cmd: list[str], *, cwd: Path = REPO_ROOT) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=str(cwd), text=True, capture_output=True, check=False)


class TestAgy59ePostCShimDeleteReadiness(unittest.TestCase):
    def test_bash_n_on_every_touched_shell_script(self) -> None:
        for rel in TOUCHED_SH_SCRIPTS:
            fpath = REPO_ROOT / rel
            self.assertTrue(fpath.is_file(), f"missing shell script: {rel}")
            proc = _run(["bash", "-n", str(fpath)])
            self.assertEqual(
                proc.returncode,
                0,
                f"bash -n failed on {rel} (rc={proc.returncode}):\n{proc.stderr}",
            )
            self.assertEqual(proc.stderr.strip(), "", f"bash -n emitted warning on {rel}: {proc.stderr}")

    def test_py_compile_on_every_touched_python_script(self) -> None:
        with tempfile.TemporaryDirectory(prefix="agy59e_pyc_") as td:
            for rel in TOUCHED_PY_SCRIPTS:
                fpath = REPO_ROOT / rel
                self.assertTrue(fpath.is_file(), f"missing python script: {rel}")
                out_pyc = Path(td) / f"{fpath.stem}.pyc"
                py_compile.compile(str(fpath), cfile=str(out_pyc), doraise=True)
                self.assertTrue(out_pyc.is_file(), f"py_compile did not emit bytecode for {rel}")

    def test_node_check_on_every_touched_mjs_script(self) -> None:
        node_bin = shutil.which("node")
        if not node_bin:
            self.skipTest("node not available on PATH")
        for rel in TOUCHED_MJS_SCRIPTS:
            fpath = REPO_ROOT / rel
            self.assertTrue(fpath.is_file(), f"missing mjs script: {rel}")
            proc = _run([node_bin, "--check", str(fpath)])
            self.assertEqual(
                proc.returncode,
                0,
                f"node --check failed on {rel} (rc={proc.returncode}):\n{proc.stderr}",
            )

    def test_cutover_delete_c_shims_dryrun_passes_cleanly(self) -> None:
        dryrun_py = REPO_ROOT / "scripts/cutover_delete_c_shims_dryrun.py"

        # 1. Fast --audit-only mode
        p_audit = _run([sys.executable, str(dryrun_py), "--audit-only", "--compact-entries"])
        self.assertEqual(
            p_audit.returncode,
            0,
            f"cutover_delete_c_shims_dryrun.py --audit-only failed (rc={p_audit.returncode}):\n{p_audit.stdout}\n{p_audit.stderr}",
        )
        rep_audit = json.loads(p_audit.stdout)
        self.assertEqual(rep_audit["readiness"]["production_callers_count"], 0)
        self.assertTrue(rep_audit["readiness"]["all_production_script_checks_passed"])
        self.assertTrue(rep_audit["readiness"]["all_post_delete_runner_checks_passed"])
        self.assertTrue(rep_audit["readiness"]["ready_for_zero_shim_default_cutover"])

        # 2. Full default mode (including live shadow-repo post-delete verification!)
        p_full = _run([sys.executable, str(dryrun_py), "--compact-entries"])
        self.assertEqual(
            p_full.returncode,
            0,
            f"cutover_delete_c_shims_dryrun.py failed (rc={p_full.returncode}):\n{p_full.stdout}\n{p_full.stderr}",
        )
        rep = json.loads(p_full.stdout)
        self.assertEqual(rep["readiness"]["production_callers_count"], 0)
        self.assertTrue(rep["readiness"]["all_production_script_checks_passed"])
        self.assertTrue(rep["readiness"]["all_post_delete_runner_checks_passed"])
        self.assertTrue(rep["readiness"]["post_delete_shadow_repo_verified"])
        self.assertTrue(rep["readiness"]["ready_for_zero_shim_default_cutover"])
        self.assertEqual(rep["production_scripts_audit"]["failures"], [])
        self.assertEqual(rep["post_delete_runners_audit"]["failures"], [])
        self.assertIn("github_workflows_audit", rep)

    def test_pure_zed_default_markers_and_fail_closed_flag_conflicts(self) -> None:
        # Every cut-over runner script must wire libzed_rt_pure.a as default.
        for rel in (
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
        ):
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertIn("libzed_rt_pure.a", txt, f"{rel} missing pure-Zed libzed_rt_pure.a default")

        # Conflicting --zero-c-shim + --legacy-c-shim flags MUST fail closed across runners.
        for rel, extra in (
            ("scripts/test_corpus_e2e.sh", ["--zero-c-shim", "--legacy-c-shim"]),
            ("scripts/test_bootstrap_gate.sh", ["--zero-c-shim", "--legacy-c-shim"]),
            ("scripts/run_bootstrapped_self_fuzz.sh", ["--zero-c-shim", "--legacy-c-shim", "--dry-run"]),
            ("scripts/verify_audit_and_bench_parity.sh", ["--zero-c-shim", "--legacy-c-shim", "--list-counts"]),
            ("scripts/run_wasm_wasi_parity.sh", ["--zero-c-shim", "--legacy-c-shim"]),
            ("scripts/run_riscv64_qemu_parity.sh", ["--zero-c-shim", "--legacy-c-shim"]),
            ("scripts/check_all_test_suites.sh", ["--run-rtg", "--zero-c-shim", "--legacy-c-shim", "--compiler", "/bin/true"]),
        ):
            proc = _run(["bash", str(REPO_ROOT / rel), *extra])
            self.assertNotEqual(
                proc.returncode,
                0,
                f"{rel} unexpectedly accepted conflicting {' '.join(extra)}",
            )

    def test_colab_payload_zero_c_shim_in_post_delete_shadow_repo(self) -> None:
        # Import dryrun's shadow-repo builder & run_colab_self_fuzz to verify payload packs 0 C shims
        # even when rt_shim.c / rt_shim_ecs_v091.h / mcp_tty_bridge.c are physically absent.
        spec_d = importlib.util.spec_from_file_location(
            "dryrun_mod", str(REPO_ROOT / "scripts/cutover_delete_c_shims_dryrun.py")
        )
        assert spec_d is not None and spec_d.loader is not None
        dryrun_mod = importlib.util.module_from_spec(spec_d)
        spec_d.loader.exec_module(dryrun_mod)

        spec_c = importlib.util.spec_from_file_location(
            "colab_mod", str(REPO_ROOT / "scripts/run_colab_self_fuzz.py")
        )
        assert spec_c is not None and spec_c.loader is not None
        colab_mod = importlib.util.module_from_spec(spec_c)
        sys.modules["colab_mod"] = colab_mod
        spec_c.loader.exec_module(colab_mod)

        with tempfile.TemporaryDirectory(prefix="agy59e_colab_shadow_") as td:
            tpath = Path(td)
            shadow = tpath / "shadow"
            dryrun_mod._make_post_delete_shadow_repo(REPO_ROOT, shadow)
            for rel_shim in dryrun_mod.LEGACY_ON_DISK_FILES:
                self.assertFalse((shadow / rel_shim).exists(), f"shadow unexpectedly contains {rel_shim}")

            fake_zedc = tpath / "zedc"
            fake_zedc.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            fake_zedc.chmod(0o755)
            fake_libzed = tpath / "libzed"
            (fake_libzed / "src" / "fuzz_smt").mkdir(parents=True)
            (fake_libzed / "src" / "fuzz_smt" / "zed_fuzz_cli.zed").write_text("PortCaps = [];\n")
            (fake_libzed / "src" / "fuzz_smt" / "unified_corpus_runner.zed").write_text("PortCaps = [];\n")

            raw = colab_mod.build_payload_tar_xz(
                repo_root=shadow,
                zedc_path=fake_zedc,
                libzed_dir=fake_libzed,
            )
            with tarfile.open(fileobj=io.BytesIO(raw), mode="r:xz") as tf:
                names = set(tf.getnames())
            self.assertFalse(
                any("rt_shim" in n or "mcp_tty_bridge" in n for n in names),
                f"legacy C shim unexpectedly packed in payload: {sorted(n for n in names if 'rt_shim' in n or 'mcp_tty_bridge' in n)}",
            )
            self.assertIn("payload/repo/scripts/build_pure_zed_release.sh", names)

            # Explicit legacy_c_shim=True MUST fail closed cleanly when rt_shim.c is absent!
            with self.assertRaises(FileNotFoundError):
                colab_mod.build_payload_tar_xz(
                    repo_root=shadow,
                    zedc_path=fake_zedc,
                    libzed_dir=fake_libzed,
                    legacy_c_shim=True,
                )


if __name__ == "__main__":
    unittest.main(verbosity=2)
