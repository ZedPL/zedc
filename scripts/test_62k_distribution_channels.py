#!/usr/bin/env python3
"""Pre-v0.9.1 16-Channel Distribution & GitHub CI Workflow Readiness Tests (`test_62k`).

Verifies:
  1. All 16 canonical distribution channels + Nix flake (`flake.nix`) invariants:
     4 standalone binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`), bundled pure-Zed
     runtime (`lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`), and 12 canonical ZABI v1
     plugins in non-`bin/lib` libdirs (NEVER `bin/lib` or `bin/lib64`).
  2. Universal installers (`packaging/install.{sh,ps1}` == `docs/site/install.{sh,ps1}`),
     `scripts/test_61q_installers_4bins_lib_layout.py` coverage, and live mock-HTTP dry-runs.
  3. Zero stale `zedlang` branding (ONLY `@ZedLang` X handle in `README.md` allowed;
     `zedpl.zed-language-server` exempt), plus RED-then-GREEN branding detector tests.
  4. Zero deleted legacy C-shim references (`rt_shim.c`, `rt_shim_ecs_v091.h`,
     `mcp_tty_bridge.c`) in `.github/workflows/**`, `packaging/**`, `flake.nix`, and
     `docs/site/install.{sh,ps1}`.
  5. All 7 `.github/workflows/*.yml`: valid YAML, Node 24 forced, 40-char SHA action pins.
  6. macOS Hardened Runtime JIT entitlement ad-hoc signing WITHOUT Xcode tools
     (`com.apple.security.cs.allow-jit` + `allow-unsigned-executable-memory` +
     `disable-library-validation`), including live zero-Xcode signing & negative tamper check.
  7. WASM self-hosting (`zedc.wasm` + `zedc-cross.wasm`) & `stage-wasi-bundle` invariants.
  8. `DEFAULT_BOOTSTRAP_TAG` (`v0.9.0 -> v0.9.1` + 6 SHA-256s) 2-phase update plan.
  9. `deploy-docs-firebase.yml` `--zedc` persistence detection & proposed unified diff
     clean-apply + `bash -n` validation (strictly in temp copy; repo workflow untouched).
 10. CLI execution (`scripts/check_v091_distribution_channels.py`) & JSON report schema.
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

try:
    import yaml
except ImportError:
    yaml = None  # type: ignore[assignment]

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import check_v091_distribution_channels as audit_mod  # noqa: E402


class Test62kDistributionChannels(unittest.TestCase):
    """Comprehensive unittest suite for agy62k pre-v0.9.1 CI & 16-channel readiness."""

    _report: dict | None = None

    @classmethod
    def setUpClass(cls) -> None:
        cls._report = audit_mod.run_full_audit(REPO_ROOT, version="0.9.1", run_live=True)

    @property
    def report(self) -> dict:
        assert self._report is not None
        return self._report

    def test_01_all_16_channels_and_nix_flake_invariants_pass(self) -> None:
        channels = self.report["channels_16"]
        self.assertEqual(len(channels), 16, "expected exactly 16 canonical distribution channels")
        expected_nums = [str(i) for i in range(1, 17)]
        self.assertEqual([c["channel_number"] for c in channels], expected_nums)

        for ch in channels:
            with self.subTest(channel=ch["channel_id"]):
                self.assertTrue(
                    ch["invariants_ok"],
                    f"{ch['channel_id']} failed invariants: {ch['invariant_errors']}",
                )
                self.assertTrue(ch["four_standalone_bins_ok"])
                self.assertTrue(ch["twelve_plugins_non_bin_lib_ok"])
                self.assertTrue(ch["pure_rt_bundled_ok"])
                self.assertTrue(ch["zero_zedlang_ok"])
                self.assertTrue(ch["zero_legacy_c_shims_ok"])

        extras = self.report["extra_channels"]
        self.assertEqual(len(extras), 1)
        self.assertEqual(extras[0]["channel_id"], "extra_nix_flake")
        self.assertTrue(extras[0]["invariants_ok"], f"flake.nix invariants failed: {extras[0]['invariant_errors']}")

    def test_02_installer_mirrors_layout_and_test_61q_coverage(self) -> None:
        inst = self.report["installers_and_layout_audit"]
        self.assertTrue(inst["ok"])
        self.assertTrue(inst["live_dryrun"]["ran"])
        self.assertTrue(inst["live_dryrun"]["sh_mirror_identical"])
        self.assertTrue(inst["live_dryrun"]["ps1_mirror_identical"])
        self.assertTrue(inst["live_dryrun"]["positive_and_4_negative_controls_passed"])

        t61q = inst["test_61q_audit"]
        self.assertTrue(t61q["ok"])
        self.assertGreaterEqual(t61q["test_count"], 8)
        self.assertTrue(t61q["covers_4_bins"])
        self.assertTrue(t61q["covers_12_canonical_stems"])
        self.assertTrue(t61q["covers_mirror_byte_identity"])

    def test_03_zero_stale_zedlang_branding_and_red_green_controls(self) -> None:
        brand = self.report["branding_audit"]
        self.assertTrue(brand["ok"], f"stale zedlang branding violations: {brand['violations']}")
        self.assertGreaterEqual(brand["files_scanned"], 45)
        self.assertEqual(brand["violations"], [])
        self.assertGreaterEqual(len(brand["allowed_exceptions"]), 1)

        # RED-then-GREEN negative controls
        self.assertTrue(audit_mod.check_branding_in_text("packaging/install.sh", "https://zedlang.org/install.sh"))
        self.assertTrue(audit_mod.check_branding_in_text(".github/workflows/ci.yml", "zed-lang release"))
        self.assertTrue(audit_mod.check_branding_in_text("flake.nix", "zed_lang_bin"))
        self.assertTrue(
            audit_mod.check_branding_in_text("INSTALL.md", "Follow @ZedLang on X"),
            "@ZedLang exception is permitted ONLY in README.md",
        )
        self.assertTrue(
            audit_mod.check_branding_in_text("README.md", "Follow @ZedLang at https://zedlang.org"),
            "README.md @ZedLang line must NOT exempt zedlang.org on the same line",
        )
        self.assertEqual(
            audit_mod.check_branding_in_text("README.md", 'Follow [@ZedLang](https://twitter.com/ZedLang).'),
            [],
        )
        self.assertEqual(
            audit_mod.check_branding_in_text(".github/workflows/publish-vscode-extension.yml", "zedpl.zed-language-server"),
            [],
        )

    def test_04_zero_deleted_legacy_c_shims_in_workflows_and_packaging(self) -> None:
        shims = self.report["legacy_c_shims_audit"]
        self.assertTrue(shims["ok"], f"unexpected legacy C-shim hits: {shims}")
        self.assertEqual(shims["workflows_hits"], [])
        self.assertEqual(shims["packaging_hits"], [])
        self.assertEqual(shims["flake_and_site_installers_hits"], [])
        self.assertEqual(shims["release_scripts_active_hits"], [])
        self.assertGreaterEqual(
            len(shims["release_scripts_fail_closed_guard_hits"]),
            1,
            "expected fail-closed legacy C-shim guards in release scripts",
        )

    def test_05_all_7_github_workflows_yaml_node24_and_sha_pinning(self) -> None:
        wf = self.report["workflows_audit"]
        self.assertTrue(wf["ok"], f"workflow invariant failures: {wf}")
        self.assertEqual(wf["workflow_count"], 7)
        expected_wfs = {
            "ci.yml",
            "cross-os-isa-syscalls.yml",
            "deploy-docs-firebase.yml",
            "firebase-hosting-pull-request.yml",
            "publish-single-channel.yml",
            "publish-vscode-extension.yml",
            "release.yml",
        }
        self.assertEqual(set(wf["workflows"].keys()), expected_wfs)
        for name, entry in wf["workflows"].items():
            with self.subTest(workflow=name):
                self.assertTrue(entry["invariants_ok"], f"{name}: {entry['invariant_errors']}")
                self.assertTrue(entry["valid_yaml"])
                self.assertTrue(entry["node24_forced"])
                self.assertTrue(entry["all_actions_sha_pinned"], f"{name} unpinned: {entry['unpinned_actions']}")
                self.assertTrue(entry["zero_zedlang_ok"])
                self.assertTrue(entry["zero_legacy_c_shims_ok"])

    def test_06_macos_hardened_jit_signing_zero_xcode_and_tamper_detection(self) -> None:
        mac = self.report["macos_hardened_jit_signing_audit"]
        self.assertTrue(mac["ok"], f"macOS JIT signing audit failed: {mac['errors']}")
        self.assertFalse(mac["xcode_tools_required_for_adhoc_signing"])
        for key in audit_mod.REQUIRED_MACOS_ENTITLEMENTS:
            self.assertIs(mac["entitlements"].get(key), True)
        self.assertTrue(mac["live_zero_xcode_dryruns"]["build_v091_4bins_signer"]["ok"])
        self.assertTrue(mac["live_zero_xcode_dryruns"]["build_pure_zed_release_signer"]["ok"])

        # Negative tamper control: flipping 1 byte inside signed __TEXT must fail SHA-256 page verification
        with tempfile.TemporaryDirectory(prefix="test_62k_macho_tamper_") as td:
            mpath = Path(td) / "zedc_macho"
            audit_mod.build_minimal_macho64(mpath)
            r = audit_mod.run_cmd(
                ["bash", str(REPO_ROOT / "scripts/build_pure_zed_release.sh"), "sign-macos-jit", str(mpath)],
                cwd=REPO_ROOT,
            )
            self.assertEqual(r.returncode, 0, r.stderr)
            ok1, errs1, _ = audit_mod.verify_macho64_hardened_jit_signature(mpath)
            self.assertTrue(ok1, f"freshly signed Mach-O failed verify: {errs1}")

            raw = bytearray(mpath.read_bytes())
            raw[4096] ^= 0xFF  # flip byte inside __text page
            mpath.write_bytes(raw)
            ok2, errs2, _ = audit_mod.verify_macho64_hardened_jit_signature(mpath)
            self.assertFalse(ok2, "tampered Mach-O page MUST fail SHA-256 code-slot verification")
            self.assertTrue(any("code page" in e for e in errs2), f"unexpected tamper error: {errs2}")

    def test_07_wasm_selfhost_zedc_and_zedc_cross_invariants(self) -> None:
        wasm = self.report["wasm_selfhost_audit"]
        self.assertTrue(wasm["ok"], f"WASM self-host audit failed: {wasm['errors']}")
        self.assertTrue(wasm["wasi_entrypoints"]["distinct_sources"])
        self.assertTrue(wasm["playground_wasm_valid"])
        self.assertTrue(wasm["stage_wasi_bundle_12_plugins_ok"])
        self.assertTrue(wasm["stage_wasi_bundle_duplicate_rejected_ok"])

    def test_08_default_bootstrap_tag_v090_to_v091_plan_with_6_sha256s(self) -> None:
        plan = self.report["default_bootstrap_tag_update_plan"]
        self.assertTrue(plan["ok"])
        self.assertTrue(plan["pre_tag_bootstrap_seed_safe"])
        self.assertEqual(plan["current_state"]["build_pure_zed_release_default_bootstrap_tag"], "v0.9.0")
        self.assertEqual(len(plan["current_state"]["build_pure_zed_release_pinned_v090_sha256s"]), 6)
        self.assertEqual(len(plan["current_state"]["flake_nix_bootstrap_hashes"]), 4)
        self.assertEqual(len(plan["phase_2_post_publish_v091"]["six_required_sha256_entries"]), 6)
        keys = [e["target_key"] for e in plan["phase_2_post_publish_v091"]["six_required_sha256_entries"]]
        self.assertEqual(
            keys,
            [
                "v0.9.1:x86_64-linux",
                "v0.9.1:aarch64-linux",
                "v0.9.1:x86_64-macos",
                "v0.9.1:aarch64-macos",
                "v0.9.1:x86_64-windows",
                "v0.9.1:aarch64-windows",
            ],
        )

    def test_09_deploy_docs_firebase_zedc_persistence_diff_clean_and_valid(self) -> None:
        dd = self.report["deploy_docs_firebase_zedc_persistence_check"]
        self.assertFalse(dd["workflow_modified_by_audit"], "audit MUST NEVER modify .github/workflows/")
        self.assertEqual(dd["empirical_verify_evergreen_without_zedc_rc"], 1)

        if dd["needs_luke_approval_fix"]:
            diff_txt = dd["proposed_unified_diff"]
            self.assertIn("a/.github/workflows/deploy-docs-firebase.yml", diff_txt)
            self.assertIn("ZED_DOCS_ZEDC_BIN", diff_txt)
            self.assertIn("--zedc", diff_txt)

            # Verify proposed diff applies cleanly in an isolated temp git tree and stays valid YAML + bash -n
            with tempfile.TemporaryDirectory(prefix="test_62k_diff_apply_") as td:
                tmp = Path(td)
                dst_wf = tmp / ".github/workflows/deploy-docs-firebase.yml"
                dst_wf.parent.mkdir(parents=True)
                dst_wf.write_text(
                    (REPO_ROOT / ".github/workflows/deploy-docs-firebase.yml").read_text(encoding="utf-8"),
                    encoding="utf-8",
                )
                diff_file = tmp / "proposed.patch"
                diff_file.write_text(diff_txt, encoding="utf-8")
                ap = audit_mod.run_cmd(["git", "apply", "--unsafe-paths", str(diff_file)], cwd=tmp)
                self.assertEqual(ap.returncode, 0, f"proposed deploy-docs-firebase.yml diff failed git apply: {ap.stderr}")

                if yaml is not None:
                    doc = yaml.safe_load(dst_wf.read_text(encoding="utf-8"))
                    self.assertIsInstance(doc, dict)
                    for step in doc["jobs"]["deploy"]["steps"]:
                        run_src = step.get("run")
                        if isinstance(run_src, str):
                            chk = subprocess.run(
                                ["bash", "-n"],
                                input=run_src,
                                text=True,
                                capture_output=True,
                                check=False,
                            )
                            self.assertEqual(chk.returncode, 0, f"patched step failed bash -n: {chk.stderr}")
        else:
            # Already remediated in-repo: verify persistence + --zedc + bash -n directly on the workflow
            self.assertTrue(dd["ok"])
            self.assertTrue(dd["persists_zedc_across_steps"])
            self.assertTrue(dd["passes_zedc_or_allow_missing"])
            wf_txt = (REPO_ROOT / ".github/workflows/deploy-docs-firebase.yml").read_text(encoding="utf-8")
            self.assertIn("ZED_DOCS_ZEDC_BIN", wf_txt)
            self.assertIn("--zedc", wf_txt)
            if yaml is not None:
                doc = yaml.safe_load(wf_txt)
                self.assertIsInstance(doc, dict)
                for step in doc["jobs"]["deploy"]["steps"]:
                    run_src = step.get("run")
                    if isinstance(run_src, str):
                        chk = subprocess.run(
                            ["bash", "-n"],
                            input=run_src,
                            text=True,
                            capture_output=True,
                            check=False,
                        )
                        self.assertEqual(chk.returncode, 0, f"workflow step failed bash -n: {chk.stderr}")

        # Also verify companion proposed diffs (ci.yml and flake.nix) apply cleanly in temp dir
        for key, rel in (
            ("ci_evergreen_check", ".github/workflows/ci.yml"),
            ("flake_nix_plugins_check", "flake.nix"),
        ):
            chk_obj = self.report[key]
            if chk_obj["needs_fix"]:
                with tempfile.TemporaryDirectory(prefix="test_62k_companion_diff_") as td2:
                    tmp2 = Path(td2)
                    dst = tmp2 / rel
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.write_text((REPO_ROOT / rel).read_text(encoding="utf-8"), encoding="utf-8")
                    pf = tmp2 / "companion.patch"
                    pf.write_text(chk_obj["proposed_unified_diff"], encoding="utf-8")
                    ap2 = audit_mod.run_cmd(["git", "apply", "--unsafe-paths", str(pf)], cwd=tmp2)
                    self.assertEqual(ap2.returncode, 0, f"proposed diff for {rel} failed git apply: {ap2.stderr}")

    def test_10_forbidden_bin_lib_scanner_red_green_and_cli_json_output(self) -> None:
        # RED-then-GREEN bin/lib path scanner tests
        for bad_path in (
            "/usr/bin/lib/zed/backends",
            "/home/u/.local/bin///lib/zed/backends",
            "/opt/zed/bin/./lib64/zed/backends",
            r"C:\zed\BIN\LIB\zed\backends",
            "${BINDIR}/lib/zed/backends",
        ):
            self.assertTrue(audit_mod.is_forbidden_bin_lib_path(bad_path), f"must reject {bad_path}")
        for good_path in (
            "/usr/lib/zed/backends",
            "/usr/lib64/zed/backends",
            "/home/u/.local/lib/zed/backends",
            r"C:\zed\lib\zed\backends",
        ):
            self.assertFalse(audit_mod.is_forbidden_bin_lib_path(good_path), f"must allow {good_path}")

        self.assertTrue(audit_mod.scan_forbidden_bin_lib_lines("cp x /usr/bin/lib/zed/x.so # NEVER", "neg"))
        self.assertEqual(audit_mod.scan_forbidden_bin_lib_lines('test ! -e "$out/bin/lib"', "guard"), [])

        # CLI execution writes valid JSON and exits rc=0 (default invariants mode)
        with tempfile.TemporaryDirectory(prefix="test_62k_cli_") as td:
            out_json = Path(td) / "audit.json"
            proc = audit_mod.run_cmd(
                [
                    sys.executable,
                    str(SCRIPT_DIR / "check_v091_distribution_channels.py"),
                    "--skip-live-dryruns",
                    "--out-json",
                    str(out_json),
                ],
                cwd=REPO_ROOT,
            )
            self.assertEqual(proc.returncode, 0, f"CLI failed:\n{proc.stdout}\n{proc.stderr}")
            data = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(data["audit_id"], "agy62k")
            self.assertTrue(data["summary"]["channel_invariants_ok"])
            self.assertEqual(data["summary"]["canonical_channels_checked"], 16)
            self.assertEqual(data["summary"]["workflows_checked"], 7)


if __name__ == "__main__":
    unittest.main()
