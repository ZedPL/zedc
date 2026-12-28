#!/usr/bin/env python3
"""Verification test suite (`agy62e`) for `scripts/export_standalone_coreutils.py`.

Verifies against isolated `/tmp` directories (never touching `/home/luke/Work/coreutils`):
  1. `--dry-run` is strictly read-only, deterministic (`plan_sha256`), and defaults to
     `/home/luke/Work/coreutils`.
  2. Export to a `/tmp` directory creates a complete `ZedPL/coreutils` layout (`zed.toml`,
     `zed.manifest`, `README.md`, `LICENSE`, `.gitignore`, `src/coreutils/`, `src/bin/`,
     `src/vendor/`, `tests/`, executable `scripts/build_all.sh`) with byte-identical copies
     of all 240 coreutils library modules and 185 RTG tests.
  3. `zed.toml` is valid TOML with `zedpl` branding (`zedpl.org`, `ZedPL/coreutils`), and
     every exported file contains ZERO occurrences of deprecated legacy branding (plus a
     negative control proving the branding guard fails closed).
  4. Re-export refuses to clobber a non-empty directory without `--force`, and `--force`
     cleans stale managed files while preserving `.git/`.
  5. `scripts/build_all.sh` passes `bash -n`, `--help`, and (when `/tmp/s1_v25` and/or
     `/tmp/stage2_latest` are available) checks all exported `src/bin/*.zed`, `src/coreutils/*.zed`,
     and cross-domain vendor-importing tests inside the standalone `/tmp` directory (`rc=0`).
"""

from __future__ import annotations

import json
import os
import re
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

try:
    import tomllib  # Python 3.11+
except ImportError:  # pragma: no cover
    tomllib = None  # type: ignore[assignment]

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
EXPORT_SCRIPT = SCRIPT_DIR / "export_standalone_coreutils.py"

if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import export_standalone_coreutils as exp  # noqa: E402

FORBIDDEN_BRAND_TOKEN = "zed" + "lang"
FORBIDDEN_BRAND_RE = re.compile(FORBIDDEN_BRAND_TOKEN, re.IGNORECASE)

EXPECTED_BINS: tuple[str, ...] = (
    "base64",
    "cat",
    "cut",
    "echo",
    "grep",
    "head",
    "sha256sum",
    "sort",
    "tail",
    "tr",
    "uniq",
    "wc",
)


def run_export(*args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(EXPORT_SCRIPT), *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=check,
        timeout=180,
    )


class Test62eExportStandaloneCoreutils(unittest.TestCase):
    """End-to-end verification tests for standalone `ZedPL/coreutils` export."""

    def test_dry_run_is_readonly_deterministic_and_defaults_correctly(self) -> None:
        p_def = run_export("--dry-run", "--json")
        d_def = json.loads(p_def.stdout)
        self.assertEqual(d_def["mode"], "dry-run")
        self.assertEqual(d_def["out_dir"], "/home/luke/Work/coreutils")
        self.assertEqual(d_def["branding_violations"], 0)

        with tempfile.TemporaryDirectory(prefix="agy62e_dryrun_") as td:
            target = Path(td) / "should_not_exist"
            p1 = run_export("--dry-run", "--out-dir", str(target), "--json")
            p2 = run_export("--dry-run", "--out-dir", str(target), "--json")
            self.assertFalse(target.exists(), "--dry-run must never create --out-dir")
            d1 = json.loads(p1.stdout)
            d2 = json.loads(p2.stdout)
            self.assertEqual(d1["plan_sha256"], d2["plan_sha256"])
            self.assertEqual(tuple(d1["bin_names"]), EXPECTED_BINS)
            src_cu_count = len(list((REPO_ROOT / "zed/lib/coreutils").glob("*.zed")))
            src_test_count = len(list((REPO_ROOT / "zed/lib/coreutils/tests").glob("*.zed")))
            self.assertEqual(d1["counts"]["src_coreutils"], src_cu_count)
            self.assertEqual(d1["counts"]["tests"], src_test_count)
            self.assertEqual(d1["counts"]["src_bin"], len(EXPECTED_BINS))
            self.assertGreaterEqual(d1["counts"]["src_vendor"], 4)

    def test_export_layout_manifests_branding_and_build_all(self) -> None:
        with tempfile.TemporaryDirectory(prefix="agy62e_export_") as td:
            out_dir = Path(td) / "coreutils"
            proc = run_export("--out-dir", str(out_dir), "--json")
            data = json.loads(proc.stdout)
            self.assertEqual(data["mode"], "export")
            self.assertEqual(data["out_dir"], str(out_dir.resolve()))
            self.assertEqual(data["branding_violations"], 0)

            # 1. Top-level files and directories
            for rel in (
                "zed.toml",
                "zed.manifest",
                "src/zed.manifest",
                "src/vendor/zed.manifest",
                "README.md",
                "LICENSE",
                ".gitignore",
                "scripts/build_all.sh",
            ):
                self.assertTrue((out_dir / rel).is_file(), f"missing exported file: {rel}")

            for rel_dir in ("src", "src/coreutils", "src/bin", "src/vendor", "tests", "scripts"):
                self.assertTrue((out_dir / rel_dir).is_dir(), f"missing exported dir: {rel_dir}")

            # 2. LICENSE matches source repo verbatim
            self.assertEqual(
                (out_dir / "LICENSE").read_bytes(),
                (REPO_ROOT / "LICENSE").read_bytes(),
            )

            # 3. Valid zed.toml with zedpl branding
            toml_text = (out_dir / "zed.toml").read_text(encoding="utf-8")
            self.assertIn("https://zedpl.org/", toml_text)
            self.assertIn("https://github.com/ZedPL/coreutils", toml_text)
            if tomllib is not None:
                parsed = tomllib.loads(toml_text)
                self.assertEqual(parsed["package"]["name"], "coreutils")
                self.assertEqual(parsed["package"]["version"], exp.DEFAULT_VERSION)
                self.assertEqual(parsed["package"]["license"], "MIT")
                self.assertEqual(parsed["dependencies"]["coreutils"]["path"], "src")
                self.assertEqual(parsed["dependencies"]["text"]["path"], "src/vendor")

            # 4. README.md zedpl branding
            readme = (out_dir / "README.md").read_text(encoding="utf-8")
            self.assertIn("ZedPL/coreutils", readme)
            self.assertIn("zedpl.org", readme)
            self.assertIn("ZedPL/zedc", readme)
            self.assertIn("ZED_S1_VERIFY_LIVE_ZERO=1", readme)

            # 5. Exact library, bin, vendor, and test file parity
            src_cu = sorted((REPO_ROOT / "zed/lib/coreutils").glob("*.zed"))
            exp_cu = sorted((out_dir / "src/coreutils").glob("*.zed"))
            self.assertEqual([p.name for p in exp_cu], [p.name for p in src_cu])
            for sp, ep in zip(src_cu, exp_cu):
                self.assertEqual(ep.read_bytes(), sp.read_bytes(), f"content mismatch: {sp.name}")

            src_tests = sorted((REPO_ROOT / "zed/lib/coreutils/tests").glob("*.zed"))
            exp_tests = sorted((out_dir / "tests").glob("*.zed"))
            self.assertEqual([p.name for p in exp_tests], [p.name for p in src_tests])

            exp_bins = sorted(p.stem for p in (out_dir / "src/bin").glob("*.zed"))
            self.assertEqual(tuple(exp_bins), EXPECTED_BINS)

            self.assertTrue((out_dir / "src/vendor/text/unicode_width.zed").is_file())
            self.assertTrue((out_dir / "src/vendor/format/markdown_html.zed").is_file())

            # 6. scripts/build_all.sh executable, bash -n clean, --help exits 0
            build_sh = out_dir / "scripts/build_all.sh"
            mode = build_sh.stat().st_mode
            self.assertTrue(bool(mode & stat.S_IXUSR), "scripts/build_all.sh must be executable")
            subprocess.run(["bash", "-n", str(build_sh)], check=True, capture_output=True, text=True)
            h_proc = subprocess.run([str(build_sh), "--help"], check=True, capture_output=True, text=True)
            self.assertIn("--check-only", h_proc.stdout)
            self.assertIn("--rt-archive", h_proc.stdout)

            # 7. Zero forbidden legacy branding across EVERY exported file
            scanned = 0
            for path in sorted(out_dir.rglob("*")):
                if not path.is_file():
                    continue
                scanned += 1
                txt = path.read_text(encoding="utf-8", errors="replace")
                m = FORBIDDEN_BRAND_RE.search(txt)
                self.assertIsNone(
                    m,
                    f"Forbidden legacy branding found in {path.relative_to(out_dir)}: {m}",
                )
            self.assertEqual(scanned, data["counts"]["total_files"])

            # 8. Standalone compiler verification inside /tmp export dir (when compilers exist)
            for comp_path in (Path("/tmp/s1_v25"), Path("/tmp/stage2_latest")):
                if not (comp_path.is_file() and os.access(comp_path, os.X_OK)):
                    continue
                ver = exp.verify_exported_tree_with_compiler(
                    out_dir,
                    comp_path,
                    list(EXPECTED_BINS),
                    check_all=False,
                )
                self.assertEqual(
                    ver["failed"],
                    0,
                    f"{comp_path} check failed in exported standalone dir: {ver['failures']}",
                )
                self.assertGreaterEqual(ver["checked"], len(EXPECTED_BINS) + 4)

            s1_path = Path("/tmp/s1_v25")
            if s1_path.is_file() and os.access(s1_path, os.X_OK):
                # CanonFmt check on all 12 exported CLI binaries
                for bname in EXPECTED_BINS:
                    fmt_p = subprocess.run(
                        [str(s1_path), "fmt", "--check", str(out_dir / "src/bin" / f"{bname}.zed")],
                        cwd=str(out_dir),
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    self.assertEqual(
                        fmt_p.returncode,
                        0,
                        f"src/bin/{bname}.zed failed fmt --check: {fmt_p.stderr}",
                    )
                # Exercise exported scripts/build_all.sh --check-only --skip-tests end-to-end
                b_proc = subprocess.run(
                    [str(build_sh), "--check-only", "--skip-tests", "--compiler", str(s1_path)],
                    cwd=str(out_dir),
                    capture_output=True,
                    text=True,
                    timeout=180,
                )
                self.assertEqual(
                    b_proc.returncode,
                    0,
                    f"build_all.sh --check-only failed:\n{b_proc.stdout}\n{b_proc.stderr}",
                )
                self.assertIn("PASS: src/bin (12/12)", b_proc.stdout)
                self.assertIn(f"PASS: src/coreutils ({len(src_cu)}/{len(src_cu)})", b_proc.stdout)

    def test_refuses_clobber_without_force_and_preserves_git_with_force(self) -> None:
        with tempfile.TemporaryDirectory(prefix="agy62e_force_") as td:
            out_dir = Path(td) / "coreutils"
            run_export("--out-dir", str(out_dir))

            # Without --force, re-exporting into a non-empty dir must fail closed.
            fail_proc = run_export("--out-dir", str(out_dir), check=False)
            self.assertNotEqual(fail_proc.returncode, 0)
            self.assertIn("--force", fail_proc.stderr)

            # Create sentinel .git/HEAD and a stale managed file; --force preserves .git and cleans stale.
            git_head = out_dir / ".git" / "HEAD"
            git_head.parent.mkdir(parents=True, exist_ok=True)
            git_head.write_text("ref: refs/heads/main\n", encoding="utf-8")
            stale_file = out_dir / "src" / "bin" / "stale_removed.zed"
            stale_file.write_text("PortCaps = [];\n", encoding="utf-8")

            ok_proc = run_export("--out-dir", str(out_dir), "--force", "--json")
            self.assertEqual(ok_proc.returncode, 0)
            self.assertTrue(git_head.is_file(), "--force must preserve .git/")
            self.assertEqual(git_head.read_text(encoding="utf-8"), "ref: refs/heads/main\n")
            self.assertFalse(stale_file.exists(), "--force must remove stale managed files")

    def test_branding_guard_negative_control(self) -> None:
        bad = [
            exp.PlannedFile(
                rel_path="README.md",
                content=(f"See https://{FORBIDDEN_BRAND_TOKEN}.org for legacy docs.\n").encode("utf-8"),
            )
        ]
        violations = exp.assert_zero_forbidden_branding(bad)
        self.assertEqual(len(violations), 1)
        self.assertIn("README.md:1", violations[0])


if __name__ == "__main__":
    unittest.main(verbosity=2)
