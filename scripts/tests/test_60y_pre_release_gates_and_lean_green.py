#!/usr/bin/env python3
"""Pre-v0.9.1 full pre-release gate & Lean 4 zero-sorry verification test (`agy60y`).

Verifies:
1. Zero Lean 4 `sorry` / `admit` / `axiom` / forbidden zero-trust bypass tokens across all
   `verify/lean/**/*.lean` proof files via `scripts/lean_audit_common.mjs token-audit`.
2. `verify/lean/baseline.lock` and citation integrity pass via `scripts/check_lean_proofs.sh`.
3. `node scripts/tests/test_audit_packaging_and_site.mjs` exits `rc=0` with 0 failures (including
   Zero-C-Shim macOS Hardened Runtime JIT ad-hoc entitlement signing assertion).
4. Repaired pre-release test suites (`test_audit_p38_p39_flake_mise_rtg.sh`,
   `test_t277_taint_generics_units_oracle.mjs --self-test`, and syntax checks on repaired tests)
   all exit `rc=0`.
"""

from __future__ import annotations

import os
import subprocess
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent


def _run(cmd: list[str], *, env_extra: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env.pop("BASH_ENV", None)
    if env_extra:
        env.update(env_extra)
    return subprocess.run(cmd, cwd=str(REPO_ROOT), env=env, text=True, capture_output=True, check=False)


class Test60yPreReleaseGatesAndLeanGreen(unittest.TestCase):
    def test_01_lean_zero_sorry_and_forbidden_token_audit(self) -> None:
        lean_root = REPO_ROOT / "verify" / "lean"
        proof_files = sorted(
            str(p.relative_to(REPO_ROOT))
            for p in lean_root.rglob("*.lean")
            if ".lake" not in p.parts
        )
        self.assertGreater(len(proof_files), 1000, f"expected >1000 Lean proof files, found {len(proof_files)}")

        proc = _run(["node", str(REPO_ROOT / "scripts/lean_audit_common.mjs"), "token-audit", *proof_files])
        self.assertEqual(
            proc.returncode,
            0,
            f"Lean zero-trust token audit failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}",
        )
        self.assertIn(f"PASS across all {len(proof_files)} file(s)", proc.stdout)

    def test_02_lean_baseline_lock_and_citations_pass(self) -> None:
        p_lock = _run(["bash", str(REPO_ROOT / "scripts/check_lean_proofs.sh"), "--check-baseline-lock"])
        self.assertEqual(
            p_lock.returncode,
            0,
            f"check_lean_proofs.sh --check-baseline-lock failed:\n{p_lock.stdout}\n{p_lock.stderr}",
        )
        self.assertIn("Baseline lock PASS", p_lock.stdout)

        p_cit = _run(["bash", str(REPO_ROOT / "scripts/check_lean_proofs.sh"), "--check-citations"])
        self.assertEqual(
            p_cit.returncode,
            0,
            f"check_lean_proofs.sh --check-citations failed:\n{p_cit.stdout}\n{p_cit.stderr}",
        )
        self.assertIn("Citation audit PASS", p_cit.stdout)

    def test_03_test_audit_packaging_and_site_rc_zero(self) -> None:
        proc = _run(
            ["node", str(REPO_ROOT / "scripts/tests/test_audit_packaging_and_site.mjs")],
            env_extra={"ZED_OFFLINE": "1"},
        )
        self.assertEqual(
            proc.returncode,
            0,
            f"test_audit_packaging_and_site.mjs failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}",
        )
        self.assertRegex(proc.stdout, r"(?m)^(?:ℹ|#)\s+fail\s+0$")

    def test_04_repaired_pre_release_script_tests_pass(self) -> None:
        p_p38 = _run(["bash", str(REPO_ROOT / "scripts/tests/test_audit_p38_p39_flake_mise_rtg.sh")])
        self.assertEqual(
            p_p38.returncode,
            0,
            f"test_audit_p38_p39_flake_mise_rtg.sh failed:\n{p_p38.stdout}\n{p_p38.stderr}",
        )
        self.assertIn("0 failed", p_p38.stdout)

        p_t277 = _run(["node", str(REPO_ROOT / "scripts/tests/test_t277_taint_generics_units_oracle.mjs"), "--self-test"])
        self.assertEqual(
            p_t277.returncode,
            0,
            f"test_t277_taint_generics_units_oracle.mjs --self-test failed:\n{p_t277.stdout}\n{p_t277.stderr}",
        )
        self.assertIn("PASS T277_SELF_TEST", p_t277.stdout)

        for sh_rel in (
            "scripts/tests/test_audit_p38_p39_flake_mise_rtg.sh",
            "scripts/tests/test_audit_w26_w28_grammar_sync_rtg.sh",
            "scripts/tests/test_codex_d1_d2_q1_scripts.sh",
        ):
            p_syn = _run(["bash", "-n", str(REPO_ROOT / sh_rel)])
            self.assertEqual(p_syn.returncode, 0, f"bash -n failed for {sh_rel}:\n{p_syn.stderr}")

        for mjs_rel in (
            "scripts/tests/test_audit_packaging_and_site.mjs",
            "scripts/tests/test_b11_t11_ci_coverage.mjs",
            "scripts/tests/test_t277_taint_generics_units_oracle.mjs",
        ):
            p_chk = _run(["node", "--check", str(REPO_ROOT / mjs_rel)])
            self.assertEqual(p_chk.returncode, 0, f"node --check failed for {mjs_rel}:\n{p_chk.stderr}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
