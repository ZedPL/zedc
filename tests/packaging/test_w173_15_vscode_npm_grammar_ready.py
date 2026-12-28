#!/usr/bin/env python3
"""Wave 173-15 audit & readiness test suite for packaging/npm and VS Code / TextMate extension.

Verifies:
  1. TextMate & VS Code extension asset parity (grammar, language-configuration, snippets).
  2. Grammar highlighting for .acc/.acc', @dense, ><, and Hurwitz types (Complex/Quat/Oct).
  3. Clean version-bump readiness (no hardcoded 0.9.0/0.1.0 locks, ZED_TOOL_VERSION parity,
     dynamic MCP clientInfo.version, idempotent VS Code Marketplace & Open VSX publish guards).
  4. packaging/npm/ SemVer validation, v0.9.1 pack+smoke test, OIDC vs staged 2FA publish modes,
     and fail-closed tarball version-skew rejection.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SEMVER_RE = re.compile(r"^\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?(?:\+[0-9A-Za-z.-]+)?$")


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd or REPO_ROOT),
        env=env,
        text=True,
        capture_output=True,
    )


def parse_zed_tool_version() -> str:
    src = (REPO_ROOT / "zed/selfhost/zedc/version_info.zed").read_text(encoding="utf-8")
    m = re.search(r'ZED_TOOL_VERSION\s*:\s*Utf8String\s*=\s*"([^"]+)"', src)
    if not m:
        raise AssertionError("Could not parse ZED_TOOL_VERSION from zed/selfhost/zedc/version_info.zed")
    return m.group(1)


def stage_mock_extracted_binaries(extracted_root: Path, version: str) -> None:
    platforms = [
        ("x86_64-linux", ""),
        ("aarch64-linux", ""),
        ("x86_64-macos", ""),
        ("aarch64-macos", ""),
        ("x86_64-windows", ".exe"),
        ("aarch64-windows", ".exe"),
    ]
    for plat_dir, ext in platforms:
        bin_dir = extracted_root / plat_dir / "bin"
        bin_dir.mkdir(parents=True, exist_ok=True)
        for tool in ("zedc", "zedc-cross", "zedi", "zedsh"):
            dst = bin_dir / f"{tool}{ext}"
            if ext:
                dst.write_bytes(b"MZ_MOCK")
            else:
                dst.write_text(f'#!/usr/bin/env sh\necho "{tool} {version}"\n', encoding="utf-8")
                dst.chmod(stat.S_IRWXU | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)


class TestW17315VscodeNpmGrammarReady(unittest.TestCase):
    def test_01_textmate_vscode_asset_parity(self) -> None:
        pairs = [
            ("editors/textmate/zed.tmLanguage.json", "zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json"),
            ("editors/textmate/language-configuration.json", "zed/tooling/vscode_ext/language-configuration.json"),
            ("editors/textmate/snippets/zed.json", "zed/tooling/vscode_ext/snippets/zed.json"),
        ]
        for src_rel, dst_rel in pairs:
            src_bytes = (REPO_ROOT / src_rel).read_bytes()
            dst_bytes = (REPO_ROOT / dst_rel).read_bytes()
            self.assertEqual(src_bytes, dst_bytes, f"Asset drift: {src_rel} != {dst_rel}")

        res = run_cmd(["bash", str(REPO_ROOT / "scripts/sync_shipped_assets.sh"), "--check", "--ext-only"])
        self.assertEqual(res.returncode, 0, f"sync_shipped_assets.sh failed:\n{res.stdout}\n{res.stderr}")

    def test_02_grammar_highlighting_acc_dense_reduce_hurwitz(self) -> None:
        res = run_cmd(["node", str(REPO_ROOT / "editors/textmate/verify_grammar.mjs")])
        self.assertEqual(res.returncode, 0, f"verify_grammar.mjs failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("TEXTMATE_NODE_VERIFY_OK", res.stdout)

        grammar = json.loads((REPO_ROOT / "editors/textmate/zed.tmLanguage.json").read_text(encoding="utf-8"))
        repo = grammar["repository"]

        # Verify dedicated rules exist for @dense, ><, .acc/.acc', and Hurwitz types.
        annot_scopes = [p.get("name", "") for p in repo["annotations"]["patterns"]]
        self.assertIn("storage.modifier.annotation.dense.zed", annot_scopes)

        op_matches = {p.get("name", ""): p.get("match", "") for p in repo["operators"]["patterns"]}
        self.assertEqual(op_matches.get("keyword.operator.reduction.zed"), "><")

        hurwitz_rules = [
            p for p in repo["types"]["patterns"] if p.get("name") == "support.type.algebra.hurwitz.zed"
        ]
        self.assertEqual(len(hurwitz_rules), 1)
        hurwitz_re = re.compile(hurwitz_rules[0]["match"])
        for sample in (
            "Complex",
            "Quat",
            "Oct",
            "Complex(f64)",
            "Quat(f32)",
            "Oct(f64)",
            "complex(1, 2)",
            "quat(0,1,0,0)",
            "oct(1,0,0,0,0,0,0,0)",
        ):
            self.assertIsNotNone(hurwitz_re.search(sample), f"Hurwitz rule must match {sample!r}")
        for non_match in ("complex = 1", "quat = 2", "oct = 8", "Complex'"):
            self.assertIsNone(hurwitz_re.search(non_match), f"Hurwitz rule must NOT match {non_match!r}")

        dot_exposed_rules = repo["dot-exposed"]["patterns"]
        self.assertTrue(
            any(
                "variable.other.exposed.zed" in json.dumps(p)
                and "punctuation.accessor.prime.zed" in json.dumps(p)
                for p in dot_exposed_rules
            ),
            "dot-exposed must scope .acc and .acc' with exposed + prime scopes",
        )

    def test_03_version_bump_readiness_and_no_hardcoded_locks(self) -> None:
        tool_ver = parse_zed_tool_version()
        self.assertRegex(tool_ver, SEMVER_RE)
        self.assertNotEqual(tool_ver, "0.1.0")

        tm_pkg = json.loads((REPO_ROOT / "editors/textmate/package.json").read_text(encoding="utf-8"))
        vs_pkg = json.loads((REPO_ROOT / "zed/tooling/vscode_ext/package.json").read_text(encoding="utf-8"))

        self.assertEqual(tm_pkg["publisher"], "zedpl")
        self.assertEqual(vs_pkg["publisher"], "zedpl")
        self.assertEqual(tm_pkg["version"], tool_ver)
        self.assertEqual(vs_pkg["version"], tool_ver)

        # Ensure lspClient.js derives clientInfo.version dynamically from package.json.
        lsp_src = (REPO_ROOT / "zed/tooling/vscode_ext/src/lspClient.js").read_text(encoding="utf-8")
        self.assertIn('require("../package.json").version', lsp_src)
        self.assertNotIn('version: "0.9.0"', lsp_src)
        self.assertNotIn('version: "0.1.0"', lsp_src)

        # Ensure grammar & smoke tests do not hardcode "0.9.0" as a version lock.
        vg_src = (REPO_ROOT / "editors/textmate/verify_grammar.mjs").read_text(encoding="utf-8")
        smoke_src = (REPO_ROOT / "zed/tooling/vscode_ext/test/smoke.test.js").read_text(encoding="utf-8")
        self.assertNotIn('pkg.version !== "0.9.0"', vg_src)
        self.assertNotIn('assert.strictEqual(pkg.version, "0.9.0")', smoke_src)
        self.assertIn("ZED_TOOL_VERSION", vg_src)
        self.assertIn("ZED_TOOL_VERSION", smoke_src)

        # Verify VS Code extension publish workflow rejects 0.1.0 and guards against duplicate publishes.
        wf_src = (REPO_ROOT / ".github/workflows/publish-vscode-extension.yml").read_text(encoding="utf-8")
        self.assertIn('pkg.version === "0.1.0"', wf_src)
        self.assertIn("ZED_TOOL_VERSION", wf_src)
        self.assertIn('"$VSCE" show "$EXT_ID" --json', wf_src)
        self.assertIn("Skipping VS Code Marketplace publish", wf_src)
        self.assertIn('"$OVSX" get "${EXT_ID}@${EXT_VER}" --metadata', wf_src)
        self.assertIn("Skipping Open VSX publish", wf_src)

    def test_04_vscode_extension_test_suite(self) -> None:
        res = run_cmd(["npm", "--prefix", str(REPO_ROOT / "zed/tooling/vscode_ext"), "test"])
        self.assertEqual(res.returncode, 0, f"vscode_ext npm test failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("VSCODE_EXT_SMOKE_OK", res.stdout)

    def test_05_npm_semver_pack_smoke_and_publish_modes(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zed_w173_15_npm_") as tmp:
            tmp_path = Path(tmp)
            extracted = tmp_path / "extracted"
            stage_mock_extracted_binaries(extracted, "0.9.1")

            # Invalid SemVer must fail closed.
            for bad_ver in ("v", "not-a-semver", "0.9"):
                bad_res = run_cmd([
                    "node",
                    str(REPO_ROOT / "packaging/npm/build_npm_packages.mjs"),
                    bad_ver,
                    str(extracted),
                    str(tmp_path / f"bad_{bad_ver}"),
                ])
                self.assertNotEqual(bad_res.returncode, 0, f"Expected failure for invalid SemVer {bad_ver!r}")

            # Valid v0.9.1 pack + smoke test.
            out_npm = tmp_path / "dist-npm"
            out_tgz = tmp_path / "dist-npm-tarballs"
            pack_res = run_cmd([
                "bash",
                str(REPO_ROOT / "packaging/npm/pack_and_smoke_test_npm.sh"),
                "v0.9.1",
                str(extracted),
                str(out_npm),
                str(out_tgz),
                "--require-cross",
            ])
            self.assertEqual(
                pack_res.returncode,
                0,
                f"pack_and_smoke_test_npm.sh failed:\n{pack_res.stdout}\n{pack_res.stderr}",
            )
            self.assertIn("zedc 0.9.1", pack_res.stdout)
            self.assertIn("zedc-cross 0.9.1", pack_res.stdout)

            # OIDC Trusted Publishing mode (no NODE_AUTH_TOKEN): 6 platforms before @zedpl/cli, no 2FA staging notice.
            env_oidc = dict(os.environ)
            env_oidc.pop("NODE_AUTH_TOKEN", None)
            oidc_res = run_cmd(
                ["bash", str(REPO_ROOT / "packaging/npm/publish_npm_tarballs.sh"), str(out_tgz), "--dry-run"],
                env=env_oidc,
            )
            self.assertEqual(oidc_res.returncode, 0, f"OIDC dry-run failed:\n{oidc_res.stdout}\n{oidc_res.stderr}")
            oidc_lines = [ln for ln in oidc_res.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(oidc_lines), 7)
            self.assertTrue(all("mode=publish" in ln for ln in oidc_lines))
            self.assertIn("@zedpl/cli@0.9.1", oidc_lines[-1])
            self.assertNotIn("staged, not public", oidc_res.stdout)

            # Staged 2FA mode (NODE_AUTH_TOKEN set): uses mode=stage.
            env_stage = dict(os.environ)
            env_stage["NODE_AUTH_TOKEN"] = "dummy-token-for-dry-run"
            stage_res = run_cmd(
                ["bash", str(REPO_ROOT / "packaging/npm/publish_npm_tarballs.sh"), str(out_tgz), "--dry-run"],
                env=env_stage,
            )
            self.assertEqual(stage_res.returncode, 0, f"stage dry-run failed:\n{stage_res.stdout}\n{stage_res.stderr}")
            stage_lines = [ln for ln in stage_res.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(stage_lines), 7)
            self.assertTrue(all("mode=stage" in ln for ln in stage_lines))
            self.assertIn("@zedpl/cli@0.9.1", stage_lines[-1])

            # Version skew guard: mixing a 0.9.0 platform tarball into 0.9.1 tarballs must fail closed.
            extracted_old = tmp_path / "extracted_old"
            stage_mock_extracted_binaries(extracted_old, "0.9.0")
            out_npm_old = tmp_path / "dist-npm-old"
            out_tgz_old = tmp_path / "dist-npm-tarballs-old"
            old_pack = run_cmd([
                "bash",
                str(REPO_ROOT / "packaging/npm/pack_and_smoke_test_npm.sh"),
                "v0.9.0",
                str(extracted_old),
                str(out_npm_old),
                str(out_tgz_old),
                "--require-cross",
            ])
            self.assertEqual(old_pack.returncode, 0, old_pack.stderr)

            skew_tgz = tmp_path / "dist-npm-skew"
            shutil.copytree(out_tgz, skew_tgz)
            old_plat = next((out_tgz_old / "platforms").glob("zedpl-cli-linux-x64-*.tgz"))
            for cur_plat in (skew_tgz / "platforms").glob("zedpl-cli-linux-x64-*.tgz"):
                cur_plat.unlink()
            shutil.copy2(old_plat, skew_tgz / "platforms" / old_plat.name)

            skew_res = run_cmd(
                ["bash", str(REPO_ROOT / "packaging/npm/publish_npm_tarballs.sh"), str(skew_tgz), "--dry-run"],
                env=env_oidc,
            )
            self.assertNotEqual(
                skew_res.returncode,
                0,
                "Expected version-skew failure when mixing 0.9.0 and 0.9.1 tarballs",
            )
            self.assertIn("version skew", skew_res.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
