#!/usr/bin/env python3
"""Wave 170 RTG unit tests for B11/T11 CI test discovery & pre-v0.9.1 gate wiring.

Verifies `scripts/check_v091_pre_release_gates.sh` and `.github/workflows/ci.yml`:
  1. D44/B11: `run_gate()` preserves `set -e` inside bash gate functions (never reports PASS
     when an inner command fails) and supports `--self-test`.
  2. B11/T11: Dynamic glob discovery for `scripts/tests/test_*.py` (never hardcoded to a single
     script), `--self-test` wiring for live-compiler scripts in offline mode, and explicit skip
     accounting (`skip=...`) in the summary.
  3. B11/T11: Fail-closed `.github/workflows/ci.yml` audit (all required jobs, zero
     `continue-on-error: true`, dynamic test globs, `--fail-on-zero-tests`) + JSON manifest
     `unaccounted == 0` enforcement.
  4. Zero-C-Shim 4-bin / 12-plugin gate wiring (`--strict-workflows`, `build_v091_4bins_and_zabi_plugins.sh`
     dry-run + negative `bin/` out-dir control, 4 binaries + 8 `libzed_be_*` + 4 `libzed_os_*`).
  5. Lean 4 proof gate wiring (offline static/wiring gate + `--with-lean` executing
     `check_lean_proofs.sh`, `test_check_lean_proofs_negative.sh`, and `test_lean_audit_l2_l3.mjs`).
  6. 1/2/4/8-core C-vs-Zed parity gate wiring (`verify_v091_c_vs_zed_multicore.py` + `ci.yml`
     `c-vs-zed-bench-parity`).
  7. Empirical execution of `scripts/check_v091_pre_release_gates.sh --self-test` (including
     fixed `check_install_sh_prefix_normalization` and `check_branding`).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import yaml


REPO_ROOT = Path(__file__).resolve().parents[2]
GATES_SCRIPT = REPO_ROOT / "scripts" / "check_v091_pre_release_gates.sh"
CI_YML = REPO_ROOT / ".github" / "workflows" / "ci.yml"
BUILD_4BINS_SCRIPT = REPO_ROOT / "scripts" / "build_v091_4bins_and_zabi_plugins.sh"
MULTICORE_SCRIPT = REPO_ROOT / "scripts" / "verify_v091_c_vs_zed_multicore.py"


def _clean_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    env = dict(os.environ)
    env.pop("BASH_ENV", None)
    if extra:
        env.update(extra)
    return env


def _run(cmd: list[str], cwd: Path = REPO_ROOT, timeout: int = 60) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=_clean_env(),
        text=True,
        capture_output=True,
        timeout=timeout,
    )


class TestW170CiTestDiscoveryAndPreReleaseGates(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.gates_src = GATES_SCRIPT.read_text(encoding="utf-8")
        cls.ci_raw = CI_YML.read_text(encoding="utf-8")
        cls.ci_doc = yaml.safe_load(cls.ci_raw)

    def test_01_gates_script_bash_syntax_valid(self) -> None:
        res = _run(["bash", "-n", str(GATES_SCRIPT)])
        self.assertEqual(res.returncode, 0, f"bash -n failed:\n{res.stderr}")

    def test_02_d44_run_gate_preserves_errexit_in_functions(self) -> None:
        """D44/B11: run_gate() must NOT use `if "$@"` which disables set -e inside functions."""
        m = re.search(r"(?ms)^run_gate\(\)\s*\{.*?^\}", self.gates_src)
        self.assertIsNotNone(m, "run_gate() definition not found")
        body = m.group(0)
        self.assertNotRegex(
            body,
            r'if\s+"\$@"\s*>',
            'D44 regression: run_gate() uses `if "$@"` which disables set -e inside bash functions',
        )

        # Empirical negative + positive control: extract run_gate() and run a failing & passing fn.
        with tempfile.TemporaryDirectory(prefix="w170_d44_") as td:
            harness = Path(td) / "test_run_gate.sh"
            harness.write_text(
                "\n".join(
                    [
                        "#!/usr/bin/env bash",
                        "set -euo pipefail",
                        f'TMP_LOG_DIR="{td}"',
                        "FAIL_FAST=0",
                        "PASS_COUNT=0",
                        "FAIL_COUNT=0",
                        "FAILED_GATES=()",
                        body,
                        "failing_gate() {",
                        "  false",
                        '  echo "REACHED_AFTER_FALSE"',
                        "}",
                        "passing_gate() {",
                        '  echo "ALL_GOOD"',
                        "}",
                        'run_gate "neg_fail" failing_gate',
                        'run_gate "pos_pass" passing_gate',
                        'echo "SUMMARY pass=${PASS_COUNT} fail=${FAIL_COUNT}"',
                    ]
                )
                + "\n",
                encoding="utf-8",
            )
            res = _run(["bash", str(harness)])
            self.assertEqual(res.returncode, 0, f"harness failed:\n{res.stdout}\n{res.stderr}")
            self.assertIn("SUMMARY pass=1 fail=1", res.stdout, f"unexpected summary:\n{res.stdout}\n{res.stderr}")
            self.assertIn("FAIL: neg_fail", res.stderr)
            self.assertIn("PASS: pos_pass", res.stdout)
            self.assertNotIn("REACHED_AFTER_FALSE", res.stdout + res.stderr)

    def test_03_b11_t11_dynamic_py_test_discovery_no_silent_skips(self) -> None:
        """B11/T11: scripts/tests/test_*.py must be dynamically globbed, never hardcoded to 1 file."""
        self.assertRegex(
            self.gates_src,
            r'py_tests=\("\$\{REPO_ROOT\}"/scripts/tests/test_\*\.py\)',
            "check_v091_pre_release_gates.sh must dynamically glob scripts/tests/test_*.py",
        )
        self.assertNotIn(
            'run_gate "scripts:scripts/tests/test_codemod_v091_grammar.py"',
            self.gates_src,
            "check_v091_pre_release_gates.sh must not hardcode only test_codemod_v091_grammar.py",
        )
        # Fail closed if 0 python test files are discovered
        self.assertIn('if [ "${#py_tests[@]}" -eq 0 ]; then', self.gates_src)

        # Verify all on-disk scripts/tests/test_*.py exist and include this test + multicore test
        on_disk_py = sorted(p.name for p in (REPO_ROOT / "scripts" / "tests").glob("test_*.py"))
        self.assertIn("test_w170_ci_test_discovery_b11_t11.py", on_disk_py)
        self.assertIn("test_verify_v091_c_vs_zed_multicore.py", on_disk_py)
        self.assertIn("test_codemod_v091_grammar.py", on_disk_py)
        self.assertGreaterEqual(len(on_disk_py), 7)

        # Live-compiler scripts must run --self-test in offline mode (matching ci.yml)
        self.assertIn('test_claude_audit_top9_live.sh', self.gates_src)
        self.assertIn('test_fuzz_taint_cryptosafe_oracle.mjs', self.gates_src)
        self.assertRegex(
            self.gates_src,
            r'test_claude_audit_top9_live\.sh[\s\S]{0,300}--self-test',
            "test_claude_audit_top9_live.sh must run with --self-test when WITH_LIVE_E2E=0",
        )
        self.assertRegex(
            self.gates_src,
            r'test_fuzz_taint_cryptosafe_oracle\.mjs[\s\S]{0,300}--self-test',
            "test_fuzz_taint_cryptosafe_oracle.mjs must run with --self-test when WITH_LIVE_E2E=0",
        )

        # Explicit skip accounting in summary (zero hidden skips)
        self.assertIn("SKIP_COUNT", self.gates_src)
        self.assertIn("skip=${SKIP_COUNT}", self.gates_src)

    def test_04_b11_t11_ci_workflow_and_fail_closed_manifest_wiring(self) -> None:
        """B11/T11: check_v091_pre_release_gates.sh audits ci.yml & enforces --fail-on-zero-tests."""
        self.assertIn("check_ci_workflow_b11_t11_gates", self.gates_src)
        self.assertIn("--fail-on-zero-tests", self.gates_src)
        self.assertIn("check_release_test_manifest_fail_closed", self.gates_src)
        self.assertIn("unaccounted", self.gates_src)

        # Verify ci.yml itself has zero continue-on-error: true and all 6 required jobs
        jobs = self.ci_doc.get("jobs") or {}
        for req_job in (
            "pure-zed-bootstrap",
            "pure-zed-test-shards",
            "wasm-c61-parity",
            "c-vs-zed-bench-parity",
            "lean",
            "packaging-and-scripts",
        ):
            self.assertIn(req_job, jobs, f"ci.yml missing required job: {req_job}")
            job = jobs[req_job]
            self.assertNotEqual(job.get("continue-on-error"), True, f"ci.yml job {req_job} ignores errors")
            for idx, step in enumerate(job.get("steps") or []):
                self.assertNotEqual(
                    step.get("continue-on-error"),
                    True,
                    f"ci.yml {req_job}[{idx}] ({step.get('name')}) has continue-on-error: true",
                )

        # Verify ci.yml dynamically globs all 4 test directories
        for glob_pat in (
            "packaging/tests/test_*.mjs",
            "scripts/tests/test_*.sh",
            "scripts/tests/test_*.mjs",
            "scripts/tests/test_*.py",
        ):
            self.assertIn(glob_pat, self.ci_raw, f"ci.yml missing dynamic test glob: {glob_pat}")

    def test_05_zero_c_shim_4bin_12plugin_gate_wiring(self) -> None:
        """Zero-C-Shim: --strict-workflows + 4-bin / 12-plugin harness wiring & negative bin/ control."""
        self.assertIn("cutover_delete_c_shims_dryrun.py\" --strict-workflows", self.gates_src)
        self.assertIn("check_zero_c_shim_4bin_12plugin_wiring", self.gates_src)
        self.assertIn("build_v091_4bins_and_zabi_plugins.sh", self.gates_src)

        # Positive control: dry-run of 4-bin / 12-plugin harness succeeds with zero_c_shim=1
        with tempfile.TemporaryDirectory(prefix="w170_4bin_") as td:
            pos = _run(
                [
                    "bash",
                    str(BUILD_4BINS_SCRIPT),
                    "--dry-run",
                    "--allow-c-plugins",
                    "--out-dir",
                    os.path.join(td, "prefix"),
                    "--compiler",
                    "/bin/true",
                ]
            )
            self.assertEqual(pos.returncode, 0, f"4-bin dry-run failed:\n{pos.stdout}\n{pos.stderr}")
            self.assertIn("mode=bins", pos.stdout)
            self.assertIn("zero_c_shim=1 (DEFAULT)", pos.stdout)
            self.assertIn("binaries=4 (zedc, zedc-cross, zedi, zedsh)", pos.stdout)
            self.assertIn("zed/selfhost/bins/zedc_host/main.zed", pos.stdout)
            self.assertIn("zed/selfhost/bins/zedc_cross/main.zed", pos.stdout)
            self.assertIn("zed/selfhost/bins/zedi/main.zed", pos.stdout)
            self.assertIn("zed/selfhost/bins/zedsh/main.zed", pos.stdout)
            self.assertIn("plugins=12 (8 libzed_be_* + 4 libzed_os_*", pos.stdout)

            # Negative control: bin/ as --out-dir MUST be rejected (no bin/lib layout)
            neg = _run(
                [
                    "bash",
                    str(BUILD_4BINS_SCRIPT),
                    "--dry-run",
                    "--out-dir",
                    os.path.join(td, "bin"),
                    "--compiler",
                    "/bin/true",
                ]
            )
            self.assertNotEqual(neg.returncode, 0, "4-bin harness must refuse bin/ as --out-dir")
            self.assertIn("non-bin/lib", neg.stdout + neg.stderr)

    def test_06_lean_proof_gate_wiring(self) -> None:
        """Lean 4: offline wiring gate + --with-lean executes full Lean suite (not just L2/L3)."""
        self.assertIn("check_lean_proof_gates_wiring", self.gates_src)
        self.assertIn("scripts/check_lean_proofs.sh", self.gates_src)
        self.assertIn("scripts/test_check_lean_proofs_negative.sh", self.gates_src)
        self.assertIn("verify/lean/baseline.lock", self.gates_src)
        # When --with-lean is passed, check_lean_proofs.sh & negative test must also be invoked
        self.assertRegex(
            self.gates_src,
            r'if \[ "\$WITH_LEAN" -eq 1 \]; then[\s\S]{0,400}check_lean_proofs\.sh[\s\S]{0,400}test_check_lean_proofs_negative\.sh',
            "--with-lean must run check_lean_proofs.sh and test_check_lean_proofs_negative.sh",
        )

    def test_07_multicore_1_2_4_8_c_vs_zed_parity_gate_wiring(self) -> None:
        """1/2/4/8-core C-vs-Zed parity: harness wiring + live --list discovery with 0 conf errors."""
        self.assertIn("check_c_vs_zed_multicore_parity_wiring", self.gates_src)
        self.assertIn("verify_v091_c_vs_zed_multicore.py", self.gates_src)
        self.assertIn("c-vs-zed-bench-parity", self.gates_src)

        res = _run([sys.executable, str(MULTICORE_SCRIPT), "--list"])
        self.assertEqual(res.returncode, 0, f"multicore --list failed:\n{res.stderr}")
        m = re.search(r"DISCOVERED:\s*(\d+)\s*pairs\s*\|\s*parallel=(\d+)\s*\|\s*serial=(\d+).*conf_errors=(\d+)", res.stdout)
        self.assertIsNotNone(m, f"missing DISCOVERED summary in --list output:\n{res.stdout[-400:]}")
        self.assertGreater(int(m.group(1)), 0, "expected >0 C-vs-Zed benchmark pairs")
        self.assertGreater(int(m.group(2)), 0, "expected >0 parallel 1/2/4/8-core benchmark pairs")
        self.assertEqual(int(m.group(4)), 0, f"expected 0 conf_errors, got {m.group(4)}")

    def test_08_gates_script_self_test_passes_end_to_end(self) -> None:
        """Empirical E2E self-test of check_v091_pre_release_gates.sh (all new/fixed gates green)."""
        res = _run(["bash", str(GATES_SCRIPT), "--self-test"], timeout=120)
        self.assertEqual(
            res.returncode,
            0,
            f"check_v091_pre_release_gates.sh --self-test failed (rc={res.returncode}):\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}",
        )
        self.assertIn("V091_PRE_RELEASE_GATES_SELFTEST_OK", res.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
