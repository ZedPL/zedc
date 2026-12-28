#!/usr/bin/env python3
"""Wave 173.14 — Packaging Manifests Consistency Audit (`w173_14_pkg_homebrew_scoop_winget_chocolatey_verify`).

Audits Homebrew, Scoop, WinGet, Chocolatey, Nix (`flake.nix`), and Flatpak hygiene for:
1. Consistent `zedpl` / `ZedPL` branding (`https://zedpl.org/`, `https://github.com/ZedPL/zedc`,
   zero `zedlang` regressions).
2. Full 4-binary support (`zedc`, `zedc-cross`, `zedi`, `zedsh`) with standalone non-symlink
   installation and version verification.
3. Pure-Zed runtime (`lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`) and all 12 canonical ZABI v1
   orthogonal backend dynlibs under `lib/zed/backends/` (and zero forbidden `bin/lib` paths).
4. Clean `v0.9.1` template generation via `packaging/render_channel_manifests.mjs`, including
   both `0.9.1` and `v0.9.1` inputs and fail-closed negative controls.
5. Channel architecture hygiene: Nix flake at repo root (`flake.nix`) synced with `version_info.zed`,
   WinGet (`ZedPL.Zed`) driven by SHA-pinned `winget-releaser` in CI workflows, and unregistered
   Flatpak manifests confirmed absent.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import tempfile
import unittest
import xml.etree.ElementTree as ET
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
RENDER_SCRIPT = REPO_ROOT / "packaging/render_channel_manifests.mjs"
HOMEBREW_TMPL = REPO_ROOT / "packaging/homebrew/zedpl.rb.tmpl"
SCOOP_TMPL = REPO_ROOT / "packaging/scoop/zedpl.json.tmpl"
CHOCO_NUSPEC_TMPL = REPO_ROOT / "packaging/chocolatey/zedpl.nuspec.tmpl"
CHOCO_PS1_TMPL = REPO_ROOT / "packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl"
FLAKE_NIX = REPO_ROOT / "flake.nix"
VERSION_INFO_ZED = REPO_ROOT / "zed/selfhost/zedc/version_info.zed"
RELEASE_YML = REPO_ROOT / ".github/workflows/release.yml"
SINGLE_CHANNEL_YML = REPO_ROOT / ".github/workflows/publish-single-channel.yml"

FOUR_BINS = ("zedc", "zedc-cross", "zedi", "zedsh")
FOUR_WIN_EXES = tuple(f"{b}.exe" for b in FOUR_BINS)
PURE_RT_FILES = ("libzed_rt_pure.a", "zed_start.o")
CANONICAL_12_BACKENDS = (
    "libzed_be_x64",
    "libzed_be_arm64",
    "libzed_be_riscv64",
    "libzed_be_wasm",
    "libzed_be_kintex7",
    "libzed_be_ptx",
    "libzed_be_spirv",
    "libzed_be_mcu",
    "libzed_os_linux",
    "libzed_os_macos",
    "libzed_os_windows",
    "libzed_os_wasi",
)

TEST_VERSION = "0.9.1"
TEST_HASHES = {
    "x86_64-linux": "1" * 64,
    "aarch64-linux": "2" * 64,
    "x86_64-macos": "3" * 64,
    "aarch64-macos": "4" * 64,
    "x86_64-windows": "5" * 64,
    "aarch64-windows": "6" * 64,
}
FORBIDDEN_BIN_LIB_RE = re.compile(
    r"(^|[^A-Za-z0-9_])bin[\\/]+lib(?:64)?([\\/]|$)|/usr/bin/+lib(?:64)?|%\{_bindir\}/+lib(?:64)?",
    re.IGNORECASE,
)
UNEXPANDED_PLACEHOLDER_RE = re.compile(r"__[A-Z][A-Z0-9_]+__")
ZEDLANG_RE = re.compile(r"\bzedlang\b", re.IGNORECASE)


def write_test_sums(path: Path, version: str = TEST_VERSION, *, omit_key: str | None = None) -> None:
    lines: list[str] = []
    for target, digest in TEST_HASHES.items():
        if target == omit_key:
            continue
        ext = "zip" if target.endswith("windows") else "tar.xz"
        lines.append(f"{digest}  zedpl-v{version}-{target}.{ext}")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def run_render(
    version_arg: str,
    sums_path: Path,
    out_dir: Path,
    icon_ref: str | None = None,
) -> subprocess.CompletedProcess[str]:
    cmd = ["node", str(RENDER_SCRIPT), version_arg, str(sums_path), str(out_dir)]
    if icon_ref is not None:
        cmd.append(icon_ref)
    return subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        text=True,
        capture_output=True,
        check=False,
    )


class TestW17314PkgManifestsConsistency(unittest.TestCase):
    """Consistent zedpl branding, 4-binary + lib/zed/backends support, and v0.9.1 rendering."""

    def test_01_branding_zero_zedlang_across_all_audited_channels(self) -> None:
        audited_files = [
            HOMEBREW_TMPL,
            SCOOP_TMPL,
            CHOCO_NUSPEC_TMPL,
            CHOCO_PS1_TMPL,
            FLAKE_NIX,
            RENDER_SCRIPT,
            RELEASE_YML,
            SINGLE_CHANNEL_YML,
        ]
        for path in audited_files:
            self.assertTrue(path.is_file(), f"missing expected packaging file: {path}")
            txt = path.read_text(encoding="utf-8")
            self.assertIsNone(
                ZEDLANG_RE.search(txt),
                f"forbidden legacy 'zedlang' branding found in {path.relative_to(REPO_ROOT)}",
            )

        for tmpl in (HOMEBREW_TMPL, SCOOP_TMPL, CHOCO_NUSPEC_TMPL, FLAKE_NIX):
            txt = tmpl.read_text(encoding="utf-8")
            self.assertIn("https://zedpl.org/", txt, f"{tmpl.name} missing canonical homepage")
            self.assertIn("ZedPL/zedc", txt, f"{tmpl.name} missing canonical GitHub repo")

    def test_02_v091_template_generation_homebrew_scoop_chocolatey(self) -> None:
        for ver_arg in (TEST_VERSION, f"v{TEST_VERSION}"):
            with tempfile.TemporaryDirectory(prefix="w173_14_render_") as td:
                tmp = Path(td)
                sums = tmp / "SHA256SUMS.txt"
                out_dir = tmp / "dist-channels"
                write_test_sums(sums, TEST_VERSION)

                proc = run_render(ver_arg, sums, out_dir)
                self.assertEqual(
                    proc.returncode,
                    0,
                    f"render_channel_manifests.mjs failed for {ver_arg}:\n{proc.stderr}\n{proc.stdout}",
                )

                # --- Homebrew ---
                brew_path = out_dir / "homebrew/Formula/zedpl.rb"
                self.assertTrue(brew_path.is_file(), "missing rendered Homebrew formula")
                brew = brew_path.read_text(encoding="utf-8")
                self.assertIsNone(UNEXPANDED_PLACEHOLDER_RE.search(brew))
                self.assertIsNone(FORBIDDEN_BIN_LIB_RE.search(brew))
                self.assertIn("class Zedpl < Formula", brew)
                self.assertIn(f'version "{TEST_VERSION}"', brew)
                for target in ("aarch64-macos", "x86_64-macos", "aarch64-linux", "x86_64-linux"):
                    self.assertIn(
                        f"https://github.com/ZedPL/zedc/releases/download/v{TEST_VERSION}/zedpl-v{TEST_VERSION}-{target}.tar.xz",
                        brew,
                    )
                    self.assertIn(f'sha256 "{TEST_HASHES[target]}"', brew)
                for tool in FOUR_BINS:
                    self.assertIn(f'bin.install "bin/{tool}"', brew)
                    self.assertIn(f'shell_output("#{{bin}}/{tool} --version")', brew)
                for rt_file in PURE_RT_FILES:
                    self.assertIn(f'(lib/"zed/rt").install "lib/zed/rt/{rt_file}"', brew)
                    self.assertIn(f'assert_predicate lib/"zed/rt/{rt_file}", :exist?', brew)
                self.assertIn('(lib/"zed/backends").install backend_libs', brew)
                for stem in CANONICAL_12_BACKENDS:
                    self.assertIn(stem, brew)
                if shutil.which("ruby"):
                    rc = subprocess.run(["ruby", "-c", str(brew_path)], text=True, capture_output=True)
                    self.assertEqual(rc.returncode, 0, f"ruby -c failed: {rc.stderr}")

                # --- Scoop ---
                scoop_path = out_dir / "scoop/bucket/zedpl.json"
                self.assertTrue(scoop_path.is_file(), "missing rendered Scoop manifest")
                scoop_raw = scoop_path.read_text(encoding="utf-8")
                self.assertIsNone(UNEXPANDED_PLACEHOLDER_RE.search(scoop_raw))
                self.assertIsNone(FORBIDDEN_BIN_LIB_RE.search(scoop_raw))
                scoop = json.loads(scoop_raw)
                self.assertEqual(scoop["version"], TEST_VERSION)
                self.assertEqual(scoop["homepage"], "https://zedpl.org/")
                self.assertEqual(scoop["license"], "MIT")
                self.assertEqual(scoop["bin"], [f"bin\\{exe}" for exe in FOUR_WIN_EXES])
                self.assertEqual(
                    scoop["architecture"]["64bit"],
                    {
                        "url": f"https://github.com/ZedPL/zedc/releases/download/v{TEST_VERSION}/zedpl-v{TEST_VERSION}-x86_64-windows.zip",
                        "hash": TEST_HASHES["x86_64-windows"],
                        "extract_dir": f"zedpl-v{TEST_VERSION}-x86_64-windows",
                    },
                )
                self.assertEqual(
                    scoop["architecture"]["arm64"],
                    {
                        "url": f"https://github.com/ZedPL/zedc/releases/download/v{TEST_VERSION}/zedpl-v{TEST_VERSION}-aarch64-windows.zip",
                        "hash": TEST_HASHES["aarch64-windows"],
                        "extract_dir": f"zedpl-v{TEST_VERSION}-aarch64-windows",
                    },
                )
                self.assertIn("lib\\zed\\rt", scoop["notes"])
                self.assertIn("lib\\zed\\backends", scoop["notes"])
                self.assertEqual(scoop["checkver"]["github"], "https://github.com/ZedPL/zedc")
                self.assertIn("SHA256SUMS.txt", scoop["autoupdate"]["hash"]["url"])

                # --- Chocolatey (.nuspec XML + chocolateyinstall.ps1) ---
                nuspec_path = out_dir / "chocolatey/zedpl.nuspec"
                ps1_path = out_dir / "chocolatey/tools/chocolateyinstall.ps1"
                self.assertTrue(nuspec_path.is_file(), "missing rendered Chocolatey nuspec")
                self.assertTrue(ps1_path.is_file(), "missing rendered Chocolatey install script")

                nuspec_raw = nuspec_path.read_text(encoding="utf-8")
                self.assertIsNone(UNEXPANDED_PLACEHOLDER_RE.search(nuspec_raw))
                root = ET.fromstring(nuspec_raw)
                ns = {"n": "http://schemas.microsoft.com/packaging/2015/06/nuspec.xsd"}
                meta = root.find("n:metadata", ns)
                self.assertIsNotNone(meta, "nuspec missing <metadata>")
                assert meta is not None
                self.assertEqual(meta.findtext("n:id", namespaces=ns), "zedpl")
                self.assertEqual(meta.findtext("n:version", namespaces=ns), TEST_VERSION)
                self.assertEqual(meta.findtext("n:owners", namespaces=ns), "ZedPL")
                self.assertEqual(meta.findtext("n:projectUrl", namespaces=ns), "https://zedpl.org/")
                self.assertEqual(
                    meta.findtext("n:iconUrl", namespaces=ns),
                    f"https://cdn.jsdelivr.net/gh/ZedPL/zedc@v{TEST_VERSION}/docs/assets/logo.png",
                )
                self.assertTrue((REPO_ROOT / "docs/assets/logo.png").is_file(), "nuspec icon asset missing")
                self.assertTrue((REPO_ROOT / "LICENSE").is_file(), "nuspec LICENSE asset missing")
                tags = set((meta.findtext("n:tags", namespaces=ns) or "").split())
                for req_tag in ("zed", "zedpl", *FOUR_BINS):
                    self.assertIn(req_tag, tags, f"Chocolatey nuspec <tags> missing '{req_tag}'")
                desc = meta.findtext("n:description", namespaces=ns) or ""
                for tool in FOUR_BINS:
                    self.assertIn(tool, desc)
                self.assertIn("lib/zed/backends/libzed_*", desc)

                ps1 = ps1_path.read_text(encoding="utf-8")
                self.assertIsNone(UNEXPANDED_PLACEHOLDER_RE.search(ps1))
                self.assertIsNone(FORBIDDEN_BIN_LIB_RE.search(ps1))
                self.assertIn("$packageName = 'zedpl'", ps1)
                self.assertIn(f"zedpl-v{TEST_VERSION}-x86_64-windows.zip", ps1)
                self.assertIn(f"zedpl-v{TEST_VERSION}-aarch64-windows.zip", ps1)
                self.assertIn(TEST_HASHES["x86_64-windows"], ps1)
                self.assertIn(TEST_HASHES["aarch64-windows"], ps1)
                self.assertIn("Join-Path $binDir 'lib'", ps1)
                for exe in FOUR_WIN_EXES:
                    self.assertIn(f"'{exe}'", ps1)
                for rt_file in PURE_RT_FILES:
                    self.assertIn(f"lib\\zed\\rt\\{rt_file}", ps1)
                self.assertIn("lib\\zed\\backends", ps1)
                for stem in CANONICAL_12_BACKENDS:
                    self.assertIn(f"'{stem}'", ps1)

    def test_03_render_channel_manifests_fails_closed_on_bad_inputs(self) -> None:
        with tempfile.TemporaryDirectory(prefix="w173_14_neg_") as td:
            tmp = Path(td)
            sums_ok = tmp / "SHA256SUMS.ok.txt"
            write_test_sums(sums_ok, TEST_VERSION)

            # Invalid SemVer version
            r_bad_ver = run_render("not-a-semver", sums_ok, tmp / "out_bad_ver")
            self.assertNotEqual(r_bad_ver.returncode, 0, "invalid SemVer must fail closed")

            # Missing platform checksum
            sums_missing = tmp / "SHA256SUMS.missing.txt"
            write_test_sums(sums_missing, TEST_VERSION, omit_key="aarch64-windows")
            r_missing = run_render(TEST_VERSION, sums_missing, tmp / "out_missing")
            self.assertNotEqual(r_missing.returncode, 0, "missing SHA-256 must fail closed")

            # Invalid iconRef containing unexpanded placeholder token
            r_bad_icon = run_render(TEST_VERSION, sums_ok, tmp / "out_bad_icon", icon_ref="__BAD_REF__")
            self.assertNotEqual(r_bad_icon.returncode, 0, "unexpanded iconRef must fail closed")

    def test_04_nix_flake_consistency_and_version_sync(self) -> None:
        self.assertTrue(FLAKE_NIX.is_file(), "root flake.nix must exist")
        self.assertFalse(
            (REPO_ROOT / "packaging/nix").exists(),
            "packaging/nix/ must not duplicate root flake.nix",
        )

        flake_txt = FLAKE_NIX.read_text(encoding="utf-8")
        ver_info_txt = VERSION_INFO_ZED.read_text(encoding="utf-8")
        m_flake = re.search(r'\bversion\s*=\s*"([0-9]+\.[0-9]+\.[0-9]+[^"]*)"\s*;', flake_txt)
        m_zed = re.search(r'\bZED_TOOL_VERSION\s*:\s*Utf8String\s*=\s*"([^"]+)"\s*;', ver_info_txt)
        self.assertIsNotNone(m_flake, "flake.nix missing version literal")
        self.assertIsNotNone(m_zed, "version_info.zed missing ZED_TOOL_VERSION literal")
        assert m_flake is not None and m_zed is not None
        self.assertEqual(
            m_flake.group(1),
            m_zed.group(1),
            "flake.nix version must remain synchronized with version_info.zed",
        )

        self.assertIn('pname = "zedpl";', flake_txt)
        self.assertIn("doInstallCheck = true;", flake_txt)
        self.assertIn("installCheckPhase = ''", flake_txt)
        self.assertNotIn("$out/bin/lib", flake_txt)
        for tool in FOUR_BINS:
            self.assertIn(f"$out/bin/{tool}" if tool in ("zedc", "zedc-cross") else tool, flake_txt)
            self.assertIn(f"{tool} = {{", flake_txt, f"flake.nix apps missing '{tool}'")
        for rt_file in PURE_RT_FILES:
            self.assertIn(f"$out/lib/zed/rt/{rt_file}", flake_txt)
        self.assertIn("$out/lib/zed/backends", flake_txt)
        for stem in CANONICAL_12_BACKENDS:
            self.assertIn(stem, flake_txt)

    def test_05_winget_ci_channel_and_flatpak_unregistered_hygiene(self) -> None:
        # WinGet is published via winget-releaser in CI (no static packaging/winget/ templates).
        self.assertFalse(
            (REPO_ROOT / "packaging/winget").exists(),
            "packaging/winget/ should not contain stale static manifests (winget-releaser is canonical)",
        )
        rel_txt = RELEASE_YML.read_text(encoding="utf-8")
        single_txt = SINGLE_CHANNEL_YML.read_text(encoding="utf-8")
        for label, txt in (("release.yml", rel_txt), ("publish-single-channel.yml", single_txt)):
            self.assertIn("publish_winget:", txt, f"{label} missing publish_winget job")
            self.assertRegex(
                txt,
                r"vedantmgoyal9/winget-releaser@[0-9a-f]{40}",
                f"{label} must pin winget-releaser by 40-char commit SHA",
            )
            self.assertIn("identifier: ZedPL.Zed", txt, f"{label} missing ZedPL.Zed identifier")
            self.assertIn(
                "installers-regex: 'zedpl-v.*-windows\\.zip$'",
                txt,
                f"{label} missing zedpl-v.*-windows.zip installers-regex",
            )
        # release.yml publish_winget must validate all 4 Windows .exe binaries + 12 backend DLLs.
        winget_section = rel_txt.split("publish_winget:", 1)[1].split("publish_omarchy:", 1)[0]
        for exe in FOUR_WIN_EXES:
            self.assertIn(f"/bin/{exe}", winget_section)
        for stem in CANONICAL_12_BACKENDS:
            self.assertIn(stem, winget_section)
        self.assertIn("/lib/zed/backends/", winget_section)

        # Flatpak is intentionally unregistered (16 canonical channels; no stray flatpak manifests).
        self.assertFalse(
            (REPO_ROOT / "packaging/flatpak").exists(),
            "packaging/flatpak/ must remain absent (unregistered channel)",
        )
        for pattern in ("*.flatpak*.json", "*.flatpak*.yml", "*.flatpak*.yaml"):
            matches = list(REPO_ROOT.glob(f"**/{pattern}"))
            self.assertEqual(matches, [], f"unexpected stray flatpak manifest(s): {matches}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
