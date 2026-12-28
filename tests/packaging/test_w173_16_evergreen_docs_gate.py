#!/usr/bin/env python3
"""Wave 173 Evergreen Docs Gate & Firebase CI `--zedc` Persistence Suite (`w173_16`).

Audits `scripts/verify_evergreen_docs_and_examples.py` and
`.github/workflows/deploy-docs-firebase.yml` completely offline (zero network
access, zero fixed `/tmp` paths):
  1. Verifies the root cause of Firebase CI failure (`$REL_DIR` deleted by
     `trap cleanup EXIT` before `verify_evergreen_docs_and_examples.py` ran
     without `--zedc`) and confirms the workflow persists `$REL_DIR/extracted/.`
     into `${RUNNER_TEMP}/zed-docs-zedc`, exports `ZED_DOCS_ZEDC_BIN` via
     `$GITHUB_ENV`, and forwards `--zedc "${ZED_DOCS_ZEDC_BIN}"` (or
     `--allow-missing-zedc` when the sync-branch fallback had no release
     archive).
  2. Empirically executes the persistence snippet and the actual
     `Verify evergreen docs and examples (P71)` workflow step script in isolated
     `tempfile.TemporaryDirectory` sandboxes (both with a mock `zedc` and with
     `ZED_DOCS_ZEDC_BIN` unset), plus a RED control reproducing the original
     missing-`zedc` failure (`rc=1`, `status == "not run"`).
  3. Unit-tests `--zedc` CLI forwarding, `$ZEDC` precedence, non-zero compiler
     failure, missing/non-executable binary errors, and conflicting flags.
  4. Unit-tests zero version strings in evergreen `.md` files (live repo audit +
     RED-then-GREEN positive/negative controls).
  5. Unit-tests `<b>`/`<i>` HTML `<pre><code>` syntax highlighting and fenced
     code-block hygiene (live repo audit + RED-then-GREEN positive/negative
     controls).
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

import yaml

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPTS_DIR = REPO_ROOT / "scripts"
VERIFY_SCRIPT = SCRIPTS_DIR / "verify_evergreen_docs_and_examples.py"
FIREBASE_WF = REPO_ROOT / ".github" / "workflows" / "deploy-docs-firebase.yml"

if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import verify_evergreen_docs_and_examples as evergreen  # noqa: E402


def _clean_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    """Return a deterministic offline env with no ambient ZEDC or PATH-installed zedc."""
    env = {
        "PATH": "/usr/bin:/bin",
        "LC_ALL": "C",
        "HOME": os.environ.get("HOME", "/tmp"),
        "ZED_OFFLINE": "1",
        "http_proxy": "http://127.0.0.1:1",
        "https_proxy": "http://127.0.0.1:1",
    }
    if extra:
        env.update(extra)
    return env


def _run_verify(
    args: list[str],
    *,
    cwd: Path = REPO_ROOT,
    env: dict[str, str] | None = None,
) -> tuple[subprocess.CompletedProcess[str], dict]:
    proc = subprocess.run(
        [sys.executable, str(VERIFY_SCRIPT), *args],
        cwd=str(cwd),
        env=env if env is not None else _clean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    payload = json.loads(proc.stdout) if proc.stdout.strip().startswith("{") else {}
    return proc, payload


def _write_mock_zedc(path: Path, *, rc: int = 0, log_file: Path | None = None) -> Path:
    lines = ["#!/bin/sh", "set -eu"]
    if log_file is not None:
        lines.append(f'printf "%s\\n" "$*" >> "{log_file}"')
    if rc != 0:
        lines.append('echo "E_SYN_MOCK: simulated check failure" >&2')
    lines.append(f"exit {rc}")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    os.chmod(path, 0o755)
    return path


def _write_clean_mini_repo(root: Path, extra_docs: dict[str, str] | None = None) -> None:
    (root / "README.md").write_text(
        "# ZedPL\n\n"
        "Welcome to ZedPL (`zedpl`) documentation.\n\n"
        "<pre><code><i>// Minimal standalone example</i>\n"
        "main() -&gt; <b>int</b> = 0;</code></pre>\n",
        encoding="utf-8",
    )
    if extra_docs:
        for rel, body in extra_docs.items():
            target = root / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(body, encoding="utf-8")


def _load_firebase_workflow() -> tuple[str, dict, list[dict]]:
    raw = FIREBASE_WF.read_text(encoding="utf-8")
    doc = yaml.safe_load(raw)
    assert isinstance(doc, dict), "deploy-docs-firebase.yml did not parse to a YAML dict"
    steps = doc["jobs"]["deploy"]["steps"]
    assert isinstance(steps, list), "deploy-docs-firebase.yml missing jobs.deploy.steps"
    return raw, doc, steps


def _find_step_index(steps: list[dict], needle: str) -> int:
    for idx, step in enumerate(steps):
        if isinstance(step, dict) and needle in str(step.get("name", "")):
            return idx
    return -1


class TestW17316EvergreenDocsGateAndFirebaseCI(unittest.TestCase):
    """Offline unit & integration tests for evergreen docs verification and Firebase CI."""

    def test_01_firebase_workflow_persists_zedc_before_rel_dir_cleanup(self) -> None:
        _, _, steps = _load_firebase_workflow()

        # Every bash `run` step must pass `bash -n`.
        for step in steps:
            run_src = step.get("run")
            if isinstance(run_src, str):
                chk = subprocess.run(
                    ["bash", "-n"],
                    input=run_src,
                    text=True,
                    capture_output=True,
                    check=False,
                )
                self.assertEqual(
                    chk.returncode,
                    0,
                    f"Step {step.get('name')!r} failed bash -n: {chk.stderr}",
                )

        refresh_idx = _find_step_index(steps, "Refresh API docs & playground WASM")
        verify_idx = _find_step_index(steps, "Verify evergreen docs and examples")
        self.assertGreaterEqual(refresh_idx, 0, "Missing refresh step in deploy-docs-firebase.yml")
        self.assertGreaterEqual(verify_idx, 0, "Missing verify step in deploy-docs-firebase.yml")
        self.assertLess(refresh_idx, verify_idx, "Refresh step must precede evergreen verify step")

        refresh_run = str(steps[refresh_idx]["run"])
        verify_run = str(steps[verify_idx]["run"])

        # Refresh step still cleans up $REL_DIR on EXIT, and persists extracted release root first.
        self.assertIn('rm -rf "$REL_DIR"', refresh_run)
        self.assertIn("trap cleanup EXIT", refresh_run)
        self.assertIn('RUNNER_TEMP:-', refresh_run)
        self.assertIn('GITHUB_ENV:-', refresh_run)
        self.assertIn('cp -R "$REL_DIR/extracted/." "$PERSIST_ZED_DIR/"', refresh_run)
        self.assertIn('ZED_DOCS_ZEDC_BIN=${PERSIST_ZED_DIR}/bin/zedc', refresh_run)
        self.assertIn('>> "$GITHUB_ENV"', refresh_run)

        # Verify step must never invoke bare `verify_evergreen_docs_and_examples.py` without flags.
        self.assertIsNone(
            re.search(
                r"python3\s+scripts/verify_evergreen_docs_and_examples\.py[ \t]*$",
                verify_run,
                re.M,
            ),
            "deploy-docs-firebase.yml still runs verify_evergreen_docs_and_examples.py without --zedc",
        )
        self.assertIn('--zedc "${ZED_DOCS_ZEDC_BIN}"', verify_run)
        self.assertIn("--allow-missing-zedc", verify_run)

    def test_02_empirical_rel_dir_persistence_and_verify_step_execution(self) -> None:
        _, _, steps = _load_firebase_workflow()
        verify_idx = _find_step_index(steps, "Verify evergreen docs and examples")
        verify_run = str(steps[verify_idx]["run"])

        # RED control: reproducing the original CI failure when zedc is missing & no flag passed.
        proc_red, payload_red = _run_verify(["--compact"])
        self.assertEqual(
            proc_red.returncode,
            1,
            "Expected fail-closed rc=1 when no zedc binary is present and --allow-missing-zedc is omitted",
        )
        c5_red = payload_red["audit"]["checks"]["5_complete_examples_zedc_check"]
        self.assertEqual(c5_red["status"], "not run")
        self.assertIs(c5_red["ok"], False)
        self.assertIs(c5_red["ran"], False)

        # Empirical persistence test: $REL_DIR is deleted by EXIT trap, but RUNNER_TEMP copy survives.
        with tempfile.TemporaryDirectory(prefix="w173_16_ci_sim_") as td:
            td_path = Path(td)
            runner_temp = td_path / "runner_temp"
            runner_temp.mkdir()
            github_env = td_path / "github_env"
            github_env.write_text("", encoding="utf-8")
            rel_dir_record = td_path / "rel_dir_path.txt"

            persist_script = f"""
set -euo pipefail
REL_DIR="$(mktemp -d)"
printf '%s' "$REL_DIR" > "{rel_dir_record}"
cleanup() {{
  rm -rf "$REL_DIR"
}}
trap cleanup EXIT
mkdir -p "$REL_DIR/extracted/bin" "$REL_DIR/extracted/lib/zed/rt"
cat > "$REL_DIR/extracted/bin/zedc" <<'SH'
#!/bin/sh
exit 0
SH
chmod +x "$REL_DIR/extracted/bin/zedc"
printf 'pure-rt-marker\\n' > "$REL_DIR/extracted/lib/zed/rt/marker.txt"
ZEDC_BIN="$REL_DIR/extracted/bin/zedc"

if [ -n "$ZEDC_BIN" ] && [ -x "$ZEDC_BIN" ] && [ -n "${{RUNNER_TEMP:-}}" ] && [ -n "${{GITHUB_ENV:-}}" ]; then
  PERSIST_ZED_DIR="${{RUNNER_TEMP}}/zed-docs-zedc"
  rm -rf "$PERSIST_ZED_DIR"
  mkdir -p "$PERSIST_ZED_DIR"
  cp -R "$REL_DIR/extracted/." "$PERSIST_ZED_DIR/"
  chmod +x "$PERSIST_ZED_DIR/bin/zedc"
  echo "ZED_DOCS_ZEDC_BIN=${{PERSIST_ZED_DIR}}/bin/zedc" >> "$GITHUB_ENV"
fi
"""
            sim = subprocess.run(
                ["bash", "-c", persist_script],
                env=_clean_env(
                    {
                        "RUNNER_TEMP": str(runner_temp),
                        "GITHUB_ENV": str(github_env),
                    }
                ),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(sim.returncode, 0, f"Persistence simulation failed: {sim.stderr}")

            old_rel_dir = Path(rel_dir_record.read_text(encoding="utf-8").strip())
            self.assertFalse(old_rel_dir.exists(), "$REL_DIR must be deleted by EXIT trap")

            env_lines = github_env.read_text(encoding="utf-8").splitlines()
            exported = [ln for ln in env_lines if ln.startswith("ZED_DOCS_ZEDC_BIN=")]
            self.assertEqual(len(exported), 1, f"Expected ZED_DOCS_ZEDC_BIN in GITHUB_ENV, got: {env_lines}")
            persisted_zedc = Path(exported[0].split("=", 1)[1])
            self.assertTrue(persisted_zedc.is_file() and os.access(persisted_zedc, os.X_OK))
            self.assertTrue(
                (persisted_zedc.parent.parent / "lib" / "zed" / "rt" / "marker.txt").is_file(),
                "Sibling lib/zed/ tree must survive persistence alongside bin/zedc",
            )

            # Execute the actual workflow verify step with ZED_DOCS_ZEDC_BIN set to a logging mock zedc.
            log_file = td_path / "zedc_calls.log"
            mock_zedc = _write_mock_zedc(td_path / "mock_zedc.sh", rc=0, log_file=log_file)
            step_with_bin = subprocess.run(
                ["bash", "-c", verify_run],
                cwd=str(REPO_ROOT),
                env=_clean_env({"ZED_DOCS_ZEDC_BIN": str(mock_zedc)}),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(
                step_with_bin.returncode,
                0,
                f"Verify step with ZED_DOCS_ZEDC_BIN failed:\n{step_with_bin.stdout}\n{step_with_bin.stderr}",
            )
            p_bin = json.loads(step_with_bin.stdout)
            c5_bin = p_bin["audit"]["checks"]["5_complete_examples_zedc_check"]
            self.assertTrue(c5_bin["ran"])
            self.assertEqual(c5_bin["status"], "PASS")
            self.assertEqual(c5_bin["zedc_bin"], str(mock_zedc.resolve()))
            self.assertGreaterEqual(c5_bin["complete_examples_checked"], 25)
            invocations = log_file.read_text(encoding="utf-8").splitlines()
            self.assertEqual(len(invocations), c5_bin["complete_examples_checked"])
            self.assertTrue(all(line.startswith("check ") for line in invocations))

            # Execute the actual workflow verify step with ZED_DOCS_ZEDC_BIN unset (sync-branch fallback).
            step_no_bin = subprocess.run(
                ["bash", "-c", verify_run],
                cwd=str(REPO_ROOT),
                env=_clean_env(),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(
                step_no_bin.returncode,
                0,
                f"Verify step without ZED_DOCS_ZEDC_BIN failed:\n{step_no_bin.stdout}\n{step_no_bin.stderr}",
            )
            p_nobin = json.loads(step_no_bin.stdout)
            c5_nobin = p_nobin["audit"]["checks"]["5_complete_examples_zedc_check"]
            self.assertFalse(c5_nobin["ran"])
            self.assertEqual(c5_nobin["status"], "not run")
            self.assertIsNone(c5_nobin["ok"])

    def test_03_zedc_cli_forwarding_and_precedence_rtg(self) -> None:
        with tempfile.TemporaryDirectory(prefix="w173_16_zedc_fwd_") as td:
            td_path = Path(td)
            repo_dir = td_path / "mini_repo"
            repo_dir.mkdir()
            _write_clean_mini_repo(
                repo_dir,
                extra_docs={
                    "docs/examples.md": (
                        "# Examples\n\n"
                        "<pre><code><i>// Complete example</i>\n"
                        "main() -&gt; <b>int</b> = 42;</code></pre>\n\n"
                        "<pre><code><i>// Ellipsis snippet (skipped)</i>\n"
                        "main() -&gt; <b>int</b> { ... }</code></pre>\n\n"
                        "<pre><code><i>// Import snippet (skipped)</i>\n"
                        "<b>import</b> std::io;\n"
                        "main() -&gt; <b>int</b> = 0;</code></pre>\n\n"
                        "<pre><code><i>// ✗ Negative example (skipped)</i>\n"
                        "main() -&gt; <b>int</b> = 0;</code></pre>\n"
                    )
                },
            )

            log_ok = td_path / "ok.log"
            mock_ok = _write_mock_zedc(td_path / "zedc_ok.sh", rc=0, log_file=log_ok)
            mock_fail = _write_mock_zedc(td_path / "zedc_fail.sh", rc=1)
            log_env = td_path / "env.log"
            mock_env = _write_mock_zedc(td_path / "zedc_env.sh", rc=0, log_file=log_env)

            # 1. Explicit --zedc forwards and overrides $ZEDC; checks only the 2 complete examples.
            proc, payload = _run_verify(
                ["--repo-root", str(repo_dir), "--zedc", str(mock_ok), "--compact"],
                env=_clean_env({"ZEDC": str(mock_env)}),
            )
            self.assertEqual(proc.returncode, 0, f"Expected PASS, got: {proc.stdout} {proc.stderr}")
            c5 = payload["audit"]["checks"]["5_complete_examples_zedc_check"]
            self.assertTrue(c5["ran"])
            self.assertEqual(c5["status"], "PASS")
            self.assertEqual(c5["zedc_bin"], str(mock_ok.resolve()))
            self.assertEqual(c5["complete_examples_checked"], 2)
            self.assertEqual(len(log_ok.read_text(encoding="utf-8").splitlines()), 2)
            self.assertFalse(log_env.exists(), "Explicit --zedc must take precedence over $ZEDC")

            # 2. $ZEDC env fallback works when --zedc is omitted.
            proc_env, payload_env = _run_verify(
                ["--repo-root", str(repo_dir), "--compact"],
                env=_clean_env({"ZEDC": str(mock_env)}),
            )
            self.assertEqual(proc_env.returncode, 0, f"$ZEDC fallback failed: {proc_env.stdout}")
            c5_env = payload_env["audit"]["checks"]["5_complete_examples_zedc_check"]
            self.assertEqual(c5_env["zedc_bin"], str(mock_env.resolve()))
            self.assertEqual(len(log_env.read_text(encoding="utf-8").splitlines()), 2)

            # 3. RED: Failing compiler exits 1 and flags compile violations.
            proc_fail, payload_fail = _run_verify(
                ["--repo-root", str(repo_dir), "--zedc", str(mock_fail), "--compact"]
            )
            self.assertEqual(proc_fail.returncode, 1)
            c5_fail = payload_fail["audit"]["checks"]["5_complete_examples_zedc_check"]
            self.assertEqual(c5_fail["status"], "FAIL")
            self.assertEqual(c5_fail["violations"], 2)

            # 4. RED: Nonexistent --zedc fails closed.
            proc_missing, payload_missing = _run_verify(
                ["--repo-root", str(repo_dir), "--zedc", str(td_path / "does_not_exist"), "--compact"]
            )
            self.assertEqual(proc_missing.returncode, 1)
            self.assertFalse(payload_missing["ok"])
            self.assertIn("not found or not executable", payload_missing.get("error", ""))

            # 5. RED: Non-executable --zedc fails closed.
            non_exec = td_path / "zedc_noexec"
            non_exec.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            os.chmod(non_exec, stat.S_IRUSR | stat.S_IWUSR)
            proc_ne, payload_ne = _run_verify(
                ["--repo-root", str(repo_dir), "--zedc", str(non_exec), "--compact"]
            )
            self.assertEqual(proc_ne.returncode, 1)
            self.assertIn("not found or not executable", payload_ne.get("error", ""))

            # 6. RED: Conflicting --require-zedc and --allow-missing-zedc fails closed.
            proc_conflict, payload_conflict = _run_verify(
                [
                    "--repo-root",
                    str(repo_dir),
                    "--require-zedc",
                    "--allow-missing-zedc",
                    "--compact",
                ]
            )
            self.assertEqual(proc_conflict.returncode, 1)
            self.assertIn("cannot be combined", payload_conflict.get("error", ""))

    def test_04_zero_version_strings_in_evergreen_markdown_rtg(self) -> None:
        # Live repo: built-in --self-test + full evergreen version audit must be 100% clean.
        proc, payload = _run_verify(["--self-test", "--allow-missing-zedc", "--compact"])
        self.assertEqual(proc.returncode, 0, f"Live evergreen audit failed: {proc.stdout}\n{proc.stderr}")
        self.assertTrue(payload["self_test"]["ok"])
        self.assertGreaterEqual(payload["self_test"]["total_cases"], 56)

        audit = payload["audit"]
        self.assertGreaterEqual(audit["files_scanned"]["evergreen_total"], 60)
        self.assertEqual(audit["checks"]["1_version_free_evergreen_docs"]["violations"], 0)
        self.assertTrue(audit["checks"]["1_version_free_evergreen_docs"]["ok"])

        # RED controls: every forbidden Zed version pattern must fail the CLI gate (rc=1).
        forbidden_samples = (
            "Added in v0.9.1 for all targets.",
            "Zed 1.0 introduces pure-Zed linking.",
            "Download zedc-1.2.3.tar.gz from releases.",
            "Complete the pre-v0.9.1 readiness checklist.",
            "Released as v1.0.",
            "Targeted for the 0.10 release.",
        )
        for idx, sample in enumerate(forbidden_samples):
            with tempfile.TemporaryDirectory(prefix=f"w173_16_ver_red_{idx}_") as td:
                repo_dir = Path(td)
                _write_clean_mini_repo(repo_dir, extra_docs={"docs/guide.md": f"# Guide\n\n{sample}\n"})
                p_red, pay_red = _run_verify(
                    ["--repo-root", str(repo_dir), "--allow-missing-zedc", "--compact"]
                )
                self.assertEqual(
                    p_red.returncode,
                    1,
                    f"Version RED control failed to reject {sample!r}: {pay_red}",
                )
                self.assertGreaterEqual(
                    pay_red["audit"]["checks"]["1_version_free_evergreen_docs"]["violations"],
                    1,
                )

        # GREEN controls: external protocols, ISA tiers, floats, globs, and release notes are allowed.
        with tempfile.TemporaryDirectory(prefix="w173_16_ver_green_") as td:
            repo_dir = Path(td)
            _write_clean_mini_repo(
                repo_dir,
                extra_docs={
                    "docs/protocols.md": (
                        "# Protocols\n\n"
                        "Supports ZABI v1, OCP MX v1.0, DLPack v1.0, Safe Pickle v0-5, "
                        "x86-64 v3+, v* tags, 0.9 MB binary, xxhash 0.8.3, and 10.0.0.12:5432.\n"
                    ),
                    "docs/RELEASE_NOTES_v0.9.1.md": (
                        "# ZedPL v0.9.1 Release Notes\n\n"
                        "ZedPL v0.9.1 ships pure-Zed linking.\n"
                    ),
                },
            )
            p_green, pay_green = _run_verify(
                ["--repo-root", str(repo_dir), "--allow-missing-zedc", "--compact"]
            )
            self.assertEqual(p_green.returncode, 0, f"Version GREEN control falsely failed: {pay_green}")
            self.assertEqual(pay_green["audit"]["checks"]["1_version_free_evergreen_docs"]["violations"], 0)
            self.assertIn(
                "docs/RELEASE_NOTES_v0.9.1.md",
                pay_green["audit"]["files_scanned"]["excluded_release_notes_or_changelogs"],
            )

    def test_05_html_b_i_code_highlighting_and_fences_rtg(self) -> None:
        # Live repo check: all <pre><code> blocks highlighted and zero raw Zed fences.
        proc, payload = _run_verify(["--allow-missing-zedc", "--compact"])
        self.assertEqual(proc.returncode, 0, f"Live highlight audit failed: {proc.stdout}")
        c2 = payload["audit"]["checks"]["2_syntax_highlighted_pre_code_and_zero_raw_zed_fences"]
        self.assertTrue(c2["ok"])
        self.assertEqual(c2["raw_zed_fences"], 0)
        self.assertEqual(c2["highlight_violations"], 0)
        self.assertGreaterEqual(c2["pre_code_blocks_checked"], 100)

        # RED controls: malformed fences and <pre><code> highlighting violations must fail closed.
        bad_docs = {
            "raw_backtick_zed": "```zed\nmain() -> int = 0;\n```\n",
            "raw_tilde_zed": "~~~zed\nmain() -> int = 0;\n~~~\n",
            "pandoc_brace_zed": "```{.zed}\nmain() -> int = 0;\n```\n",
            "bare_fence": "```\nmain() -> int = 0;\n```\n",
            "list_indented_zed": "- item:\n    ```zed\n    main() -> int = 0;\n    ```\n",
            "blockquote_zed": "> ```zed\n> main() -> int = 0;\n> ```\n",
            "pre_without_code": "<pre>main() -&gt; <b>int</b> = 0;</pre>\n",
            "unhighlighted_block": "<pre><code>x = 1 + 2;</code></pre>\n",
            "disallowed_span": "<pre><code><span><b>if</b></span> ok { }</code></pre>\n",
            "tag_with_attr": '<pre><code><b class="kw">if</b> ok { }</code></pre>\n',
            "unclosed_b": "<pre><code><b>if ok { }</code></pre>\n",
            "mismatched_tags": "<pre><code><b>if</i> ok { }</code></pre>\n",
            "reversed_attr": "<pre><code><i><b>@dense</b></i> xs: [<b>int</b>];</code></pre>\n",
            "unescaped_lt": "<pre><code><b>if</b> a < b { }</code></pre>\n",
            "unescaped_gt": "<pre><code>main() -> <b>int</b> = 0;</code></pre>\n",
            "unescaped_amp": "<pre><code><b>if</b> a & b { }</code></pre>\n",
            "standalone_i_non_comment": "<pre><code><i>foo</i> = <b>true</b>;</code></pre>\n",
            "unhighlighted_comment": "<pre><code><b>if</b> ok { } // raw comment</code></pre>\n",
            "unhighlighted_attr": "<pre><code>@dense xs: [<b>int</b>];</code></pre>\n",
            "unhighlighted_atom": "<pre><code>x = #ok; <b>if</b> ok { }</code></pre>\n",
            "unhighlighted_keyword": "<pre><code><b>if</b> ok { return 1; }</code></pre>\n",
        }
        for name, snippet in bad_docs.items():
            with tempfile.TemporaryDirectory(prefix=f"w173_16_hl_red_{name}_") as td:
                repo_dir = Path(td)
                _write_clean_mini_repo(repo_dir, extra_docs={"docs/hl.md": f"# HL\n\n{snippet}"})
                p_red, pay_red = _run_verify(
                    ["--repo-root", str(repo_dir), "--allow-missing-zedc", "--compact"]
                )
                self.assertEqual(
                    p_red.returncode,
                    1,
                    f"Highlight RED control {name!r} failed to reject snippet: {pay_red}",
                )
                c2_red = pay_red["audit"]["checks"][
                    "2_syntax_highlighted_pre_code_and_zero_raw_zed_fences"
                ]
                self.assertFalse(c2_red["ok"], f"Highlight check2 unexpectedly ok for {name!r}")

        # GREEN control: properly highlighted <pre><code> + non-Zed bash fence passes cleanly.
        good_doc = (
            "# Valid Highlighting\n\n"
            "```bash\n"
            "zedc check app.zed\n"
            "```\n\n"
            "<pre><code><i>// Valid highlighted Zed example</i>\n"
            "<b><i>@dense</i></b>\n"
            "classify(n: <b>int</b>) -&gt; <b>int</b> {\n"
            "    tag = <b>#ok</b>;\n"
            "    <b>if</b> n &lt; 10 &amp;&amp; n &gt; 0 { <b>return</b> 1; }\n"
            "    0\n"
            "}</code></pre>\n"
        )
        with tempfile.TemporaryDirectory(prefix="w173_16_hl_green_") as td:
            repo_dir = Path(td)
            _write_clean_mini_repo(repo_dir, extra_docs={"docs/hl_ok.md": good_doc})
            p_green, pay_green = _run_verify(
                ["--repo-root", str(repo_dir), "--allow-missing-zedc", "--compact"]
            )
            self.assertEqual(p_green.returncode, 0, f"Highlight GREEN control failed: {pay_green}")
            c2_green = pay_green["audit"]["checks"][
                "2_syntax_highlighted_pre_code_and_zero_raw_zed_fences"
            ]
            self.assertTrue(c2_green["ok"])
            self.assertEqual(c2_green["raw_zed_fences"], 0)
            self.assertEqual(c2_green["highlight_violations"], 0)


if __name__ == "__main__":
    unittest.main()
