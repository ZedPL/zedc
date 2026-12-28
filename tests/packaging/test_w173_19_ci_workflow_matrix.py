#!/usr/bin/env python3
"""Pre-v0.9.1 Cross-OS/ISA CI Workflow & Pre-Release Gate Hardening Suite (`w173_19`).

Verifies `.github/workflows/cross-os-isa-syscalls.yml` and
`scripts/check_v091_pre_release_gates.sh` completely offline (zero network access):
1. All 8 target matrix entries (6 native OS/ISA + riscv64-linux QEMU + wasm32-wasi)
   and runner parity with `.github/workflows/release.yml`.
2. Explicit `--zero-c-shim` flags on all `build-native`, `build-stage1`, and
   `test-suite` invocations, zero legacy C-shim flags, pure-Zed runtime staging
   assertions, and strict leak-check env (`ZED_S1_VERIFY_LIVE_ZERO=1`, `ZED_RT_STRICT=1`).
3. Bootstrap binary pinning hooks (`bootstrap_tag`, `bootstrap_sha256` inputs on
   `workflow_call`/`workflow_dispatch`, env forwarding, offline `ZED_BOOTSTRAP_BIN`
   override, 6-host `pinned_bootstrap_sha256` table in `build_pure_zed_release.sh`,
   SHA-256 pinned `wasmtime` via `install_pinned_tool.sh`, and 40-char action SHAs).
4. `bash -n` syntax validity on every bash step + offline sandbox execution of the
   workflow pinning snippet and `verify_local_bootstrap_binary` fail-closed SHA check.
5. Local dry-run testability of `scripts/check_v091_pre_release_gates.sh` (`--help`,
   `--list-gates`, `--dry-run`, `--gate <glob>`, and fail-closed unmatched `--gate`)
   plus live offline execution of core pre-release gates with poisoned proxy env.
"""

from __future__ import annotations

import hashlib
import os
import re
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path

import yaml

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
CROSS_WF = REPO_ROOT / ".github" / "workflows" / "cross-os-isa-syscalls.yml"
RELEASE_WF = REPO_ROOT / ".github" / "workflows" / "release.yml"
GATES_SH = REPO_ROOT / "scripts" / "check_v091_pre_release_gates.sh"
BUILD_SH = REPO_ROOT / "scripts" / "build_pure_zed_release.sh"

EXPECTED_NATIVE_MATRIX: dict[str, tuple[str, str]] = {
    "x86_64-linux": ("ubuntu-latest", ""),
    "aarch64-linux": ("ubuntu-24.04-arm", ""),
    "x86_64-macos": ("macos-15-intel", ""),
    "aarch64-macos": ("macos-26", ""),
    "x86_64-windows": ("windows-latest", ".exe"),
    "aarch64-windows": ("windows-11-arm", ".exe"),
}

ALL_8_TARGETS: tuple[str, ...] = (
    "x86_64-linux",
    "aarch64-linux",
    "x86_64-macos",
    "aarch64-macos",
    "x86_64-windows",
    "aarch64-windows",
    "riscv64-linux",
    "wasm32-wasi",
)

PINNED_ACTION_RX = re.compile(
    r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@[0-9a-f]{40}$"
)


def offline_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    env = os.environ.copy()
    env.pop("BASH_ENV", None)
    env["ZED_OFFLINE"] = "1"
    env["http_proxy"] = "http://127.0.0.1:1"
    env["https_proxy"] = "http://127.0.0.1:1"
    env["HTTP_PROXY"] = "http://127.0.0.1:1"
    env["HTTPS_PROXY"] = "http://127.0.0.1:1"
    if extra:
        env.update(extra)
    return env


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path = REPO_ROOT,
    env: dict[str, str] | None = None,
    stdin_text: str | None = None,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env if env is not None else offline_env(),
        input=stdin_text,
        text=True,
        capture_output=True,
        check=False,
    )


def load_yaml(path: Path) -> tuple[str, dict]:
    raw = path.read_text(encoding="utf-8")
    doc = yaml.safe_load(raw)
    assert isinstance(doc, dict), f"{path} did not parse to a YAML dict"
    return raw, doc


def job_run_blob(doc: dict, job_name: str) -> str:
    job = doc["jobs"][job_name]
    return "\n".join(
        str(step.get("run", ""))
        for step in (job.get("steps") or [])
        if isinstance(step, dict)
    )


class TestW17319CiCrossOsIsaWorkflowHardening(unittest.TestCase):
    def test_01_cross_os_isa_all_8_target_matrix_entries(self) -> None:
        _, cross_doc = load_yaml(CROSS_WF)
        _, rel_doc = load_yaml(RELEASE_WF)

        jobs = cross_doc["jobs"]
        self.assertEqual(
            set(jobs.keys()),
            {"native-os-isa", "qemu-emulated-isa", "wasm32-wasi"},
        )

        # 6 native targets in native-os-isa matrix
        matrix_inc = jobs["native-os-isa"]["strategy"]["matrix"]["include"]
        self.assertEqual(len(matrix_inc), 6)
        found_native = {
            entry["target_id"]: (entry["runs_on"], entry["ext"])
            for entry in matrix_inc
        }
        self.assertEqual(found_native, EXPECTED_NATIVE_MATRIX)

        # Target #7: riscv64-linux under QEMU
        qemu_job = jobs["qemu-emulated-isa"]
        self.assertEqual(qemu_job["runs-on"], "ubuntu-latest")
        qemu_runs = job_run_blob(cross_doc, "qemu-emulated-isa")
        self.assertIn("--target riscv64-linux", qemu_runs)
        self.assertIn("qemu-riscv64 -L /usr/riscv64-linux-gnu", qemu_runs)

        # Target #8: wasm32-wasi under wasmtime + wasm-validate
        wasi_job = jobs["wasm32-wasi"]
        self.assertEqual(wasi_job["runs-on"], "ubuntu-latest")
        wasi_runs = job_run_blob(cross_doc, "wasm32-wasi")
        self.assertIn("build-wasi", wasi_runs)
        self.assertIn("zedc-wasm32-wasi.wasm", wasi_runs)
        self.assertIn("zedc-cross-wasm32-wasi.wasm", wasi_runs)
        self.assertIn("wasm-validate", wasi_runs)
        self.assertIn("wasmtime run", wasi_runs)

        covered = set(found_native.keys()) | {"riscv64-linux", "wasm32-wasi"}
        self.assertEqual(covered, set(ALL_8_TARGETS))
        self.assertEqual(len(covered), 8)

        # Verify runner parity with release.yml
        rel_matrix = {
            entry["target_id"]: entry["runs_on"]
            for entry in rel_doc["jobs"]["build"]["strategy"]["matrix"]["include"]
        }
        for tid, (runs_on, _) in EXPECTED_NATIVE_MATRIX.items():
            self.assertEqual(
                rel_matrix.get(tid),
                runs_on,
                f"runner mismatch between cross-os-isa-syscalls.yml and release.yml for {tid}",
            )
        self.assertEqual(rel_matrix.get("wasm32-wasi"), wasi_job["runs-on"])
        self.assertIn("cross_os_isa_qemu", rel_doc["jobs"])

    def test_02_zero_c_shim_flags_and_strict_env_invariants(self) -> None:
        raw, doc = load_yaml(CROSS_WF)

        self.assertNotIn("v0.9.1", raw, "workflow must not hardcode release tag v0.9.1")
        self.assertEqual(
            raw.count("scripts/build_pure_zed_release.sh resolve-tag"),
            3,
            "workflow must keep exactly 3 resolve-tag invocations",
        )

        # Every build-native, build-stage1, and test-suite call must explicitly pass --zero-c-shim
        joined = re.sub(r"\\\n", " ", raw)
        calls = list(
            re.finditer(
                r"build_pure_zed_release\.sh\s+(build-native|build-stage1|test-suite)[^\n]*",
                joined,
            )
        )
        self.assertGreaterEqual(len(calls), 5, f"expected >=5 build/test calls, got {len(calls)}")
        for m in calls:
            subcmd = m.group(1)
            blob = m.group(0)
            self.assertIn("--zero-c-shim", blob, f"{subcmd} missing --zero-c-shim: {blob}")
            self.assertIn("--target", blob, f"{subcmd} missing --target: {blob}")
            for forbidden in ("--cc", "--rt-shim", "--legacy-c-shim"):
                self.assertNotIn(forbidden, blob, f"{subcmd} passes forbidden {forbidden}: {blob}")

        # Pure-Zed runtime staging & non-bin/lib assertions in native-os-isa and qemu-emulated-isa
        for jname in ("native-os-isa", "qemu-emulated-isa"):
            jruns = job_run_blob(doc, jname)
            for needle in (
                "lib/zed/rt/libzed_rt_pure.a",
                "lib/zed/rt/zed_start.o",
                'test ! -e "${STAGE}/bin/lib"',
            ):
                self.assertIn(needle, jruns, f"{jname} missing {needle}")

        # Strict zero-leak env flags across all 3 jobs
        native_env = doc["jobs"]["native-os-isa"].get("env") or {}
        self.assertEqual(str(native_env.get("ZED_S1_VERIFY_LIVE_ZERO")), "1")
        self.assertEqual(str(native_env.get("ZED_RT_STRICT")), "1")

        for jname in ("qemu-emulated-isa", "wasm32-wasi"):
            step_envs = [
                step.get("env") or {}
                for step in doc["jobs"][jname]["steps"]
                if isinstance(step, dict) and step.get("env")
            ]
            self.assertTrue(
                any(
                    str(e.get("ZED_S1_VERIFY_LIVE_ZERO")) == "1"
                    and str(e.get("ZED_RT_STRICT")) == "1"
                    for e in step_envs
                ),
                f"{jname} missing ZED_S1_VERIFY_LIVE_ZERO=1 + ZED_RT_STRICT=1 step env",
            )

    def test_03_bootstrap_binary_pinning_hooks_and_action_shas(self) -> None:
        _, doc = load_yaml(CROSS_WF)
        self.assertEqual(
            str((doc.get("env") or {}).get("FORCE_JAVASCRIPT_ACTIONS_TO_NODE24", "")),
            "true",
        )

        # workflow_call and workflow_dispatch pinning inputs
        on_cfg = doc.get("on") or doc.get(True) or {}
        for trig in ("workflow_call", "workflow_dispatch"):
            trig_cfg = on_cfg.get(trig)
            self.assertIsInstance(trig_cfg, dict, f"{trig} must define inputs")
            inputs = trig_cfg.get("inputs") or {}
            for inp_name in ("bootstrap_tag", "bootstrap_sha256"):
                self.assertIn(inp_name, inputs, f"{trig}.inputs missing {inp_name}")
                self.assertEqual(inputs[inp_name].get("type"), "string")
                self.assertFalse(inputs[inp_name].get("required", True))
                self.assertEqual(inputs[inp_name].get("default"), "")

        # Job-level env + CLI forwarding in all 3 jobs
        for jname, job in doc["jobs"].items():
            jenv = job.get("env") or {}
            self.assertIn("BOOTSTRAP_TAG", jenv, f"{jname} missing BOOTSTRAP_TAG env")
            self.assertIn("BOOTSTRAP_SHA256", jenv, f"{jname} missing BOOTSTRAP_SHA256 env")
            jruns = job_run_blob(doc, jname)
            for tok in ("--bootstrap-tag", "--bootstrap-sha256", "ZED_BOOTSTRAP_BIN"):
                self.assertIn(tok, jruns, f"{jname} missing pinning hook token {tok}")

            for idx, step in enumerate(job.get("steps") or []):
                uses = step.get("uses")
                if isinstance(uses, str) and not uses.startswith("./"):
                    self.assertRegex(
                        uses,
                        PINNED_ACTION_RX,
                        f"{jname}[{idx}] unpinned action: {uses}",
                    )

        # SHA-256 pinned wasmtime in wasm32-wasi
        wasi_runs = job_run_blob(doc, "wasm32-wasi")
        self.assertRegex(
            wasi_runs,
            r"install_pinned_tool\.sh\s+wasmtime[\s\S]*?--version\s+v\d+\.\d+\.\d+[\s\S]*?--sha256\s+[0-9a-f]{64}",
        )

        # Sealed v0.9.0 per-host SHA-256 table in build_pure_zed_release.sh covers all 6 hosts
        build_raw = BUILD_SH.read_text(encoding="utf-8")
        self.assertIn('DEFAULT_BOOTSTRAP_TAG="v0.9.0"', build_raw)
        for host_tgt in EXPECTED_NATIVE_MATRIX:
            self.assertRegex(
                build_raw,
                rf"v0\.9\.0:{re.escape(host_tgt)}\)\s+echo\s+\"[0-9a-f]{{64}}\"",
                f"build_pure_zed_release.sh missing pinned v0.9.0 SHA-256 for {host_tgt}",
            )

    def test_04_workflow_bash_steps_syntax_and_offline_bootstrap_dryrun(self) -> None:
        _, doc = load_yaml(CROSS_WF)

        # Syntax check every bash step
        bash_count = 0
        for jname, job in doc["jobs"].items():
            for idx, step in enumerate(job.get("steps") or []):
                if step.get("shell") == "bash" and isinstance(step.get("run"), str):
                    sanitized = re.sub(r"\$\{\{[^}]*\}\}", "GHA_EXPR", step["run"])
                    res = run_cmd(["bash", "-n"], stdin_text=sanitized)
                    self.assertEqual(
                        res.returncode,
                        0,
                        f"bash -n failed in {jname}[{idx}] ({step.get('name')}): {res.stderr}",
                    )
                    bash_count += 1
        self.assertGreaterEqual(bash_count, 7)

        # Offline sandbox verification of ZED_BOOTSTRAP_BIN + BOOTSTRAP_TAG/SHA256 hook
        with tempfile.TemporaryDirectory(prefix="w173_19_boot_hook_") as td:
            td_path = Path(td)
            fake_repo = td_path / "zed"
            (fake_repo / "scripts").mkdir(parents=True)
            log_file = td_path / "invocations.log"
            stub_bin = td_path / "local_zedc"
            stub_bin.write_text("#!/usr/bin/env sh\necho 'zedc 0.9.1'\n", encoding="utf-8")
            stub_bin.chmod(0o755)
            stub_sha = hashlib.sha256(stub_bin.read_bytes()).hexdigest()

            mock_build = fake_repo / "scripts" / "build_pure_zed_release.sh"
            mock_build.write_text(
                f"""#!/usr/bin/env bash
set -euo pipefail
printf '%s\\n' "$*" >> "{log_file}"
case "$1" in
  resolve-tag) echo "v0.9.1" ;;
  bootstrap)
    mkdir -p dist/bootstrap
    cp "{stub_bin}" dist/bootstrap/zedc
    echo "dist/bootstrap/zedc"
    ;;
  build-native)
    stage="dist/stage/zedpl-v0.9.1-x86_64-linux"
    mkdir -p "$stage/bin" "$stage/lib/zed/rt"
    printf 'AR' > "$stage/lib/zed/rt/libzed_rt_pure.a"
    printf 'OBJ' > "$stage/lib/zed/rt/zed_start.o"
    ;;
  test-suite) ;;
  *) exit 1 ;;
esac
""",
                encoding="utf-8",
            )
            mock_build.chmod(0o755)

            native_step = doc["jobs"]["native-os-isa"]["steps"][-1]["run"]
            rendered = (
                native_step.replace("${{ matrix.target_id }}", "x86_64-linux")
                .replace("${{ matrix.ext }}", "")
            )

            # Case A: ZED_BOOTSTRAP_BIN skips bootstrap download and forwards pin flags
            res_a = run_cmd(
                ["bash", "-e"],
                cwd=fake_repo,
                env=offline_env(
                    {
                        "ZED_BOOTSTRAP_BIN": str(stub_bin),
                        "BOOTSTRAP_TAG": "v0.9.0",
                        "BOOTSTRAP_SHA256": stub_sha,
                    }
                ),
                stdin_text=rendered,
            )
            self.assertEqual(res_a.returncode, 0, f"Case A failed:\n{res_a.stderr}")
            lines_a = log_file.read_text(encoding="utf-8").splitlines()
            self.assertFalse(
                any(ln.startswith("bootstrap ") for ln in lines_a),
                f"Case A should skip bootstrap when ZED_BOOTSTRAP_BIN is executable: {lines_a}",
            )
            build_line_a = next(ln for ln in lines_a if ln.startswith("build-native "))
            self.assertIn(f"--bootstrap-bin {stub_bin}", build_line_a)
            self.assertIn("--bootstrap-tag v0.9.0", build_line_a)
            self.assertIn(f"--bootstrap-sha256 {stub_sha}", build_line_a)
            self.assertIn("--zero-c-shim", build_line_a)
            suite_line_a = next(ln for ln in lines_a if ln.startswith("test-suite "))
            self.assertIn("--target x86_64-linux", suite_line_a)
            self.assertIn("--zero-c-shim", suite_line_a)

            # Case B: Without ZED_BOOTSTRAP_BIN, bootstrap receives --bootstrap-tag and --bootstrap-sha256
            log_file.unlink()
            res_b = run_cmd(
                ["bash", "-e"],
                cwd=fake_repo,
                env=offline_env(
                    {
                        "ZED_BOOTSTRAP_BIN": "",
                        "BOOTSTRAP_TAG": "v0.9.0",
                        "BOOTSTRAP_SHA256": stub_sha,
                    }
                ),
                stdin_text=rendered,
            )
            self.assertEqual(res_b.returncode, 0, f"Case B failed:\n{res_b.stderr}")
            lines_b = log_file.read_text(encoding="utf-8").splitlines()
            boot_line_b = next(ln for ln in lines_b if ln.startswith("bootstrap "))
            self.assertIn("--bootstrap-tag v0.9.0", boot_line_b)
            self.assertIn(f"--bootstrap-sha256 {stub_sha}", boot_line_b)

            # Case C: Real build_pure_zed_release.sh verify_local_bootstrap_binary positive & fail-closed
            verify_snippet = f"""
set -euo pipefail
source <(sed '/^SUBCMD="/,$d' "{BUILD_SH}")
verify_local_bootstrap_binary "{stub_bin}" "" "{stub_sha}" "x86_64-linux"
"""
            res_ok = run_cmd(["bash", "-c", verify_snippet], cwd=REPO_ROOT)
            self.assertEqual(res_ok.returncode, 0, f"verify_local_bootstrap_binary ok failed: {res_ok.stderr}")
            self.assertEqual(res_ok.stdout.strip(), f"verified:{stub_sha}")

            bad_sha = "0" * 64
            fail_snippet = f"""
set -euo pipefail
source <(sed '/^SUBCMD="/,$d' "{BUILD_SH}")
verify_local_bootstrap_binary "{stub_bin}" "" "{bad_sha}" "x86_64-linux"
"""
            res_bad = run_cmd(["bash", "-c", fail_snippet], cwd=REPO_ROOT)
            self.assertNotEqual(res_bad.returncode, 0, "mismatched bootstrap SHA-256 must fail closed")
            self.assertIn("SHA-256 mismatch", res_bad.stderr)

    def test_05_pre_release_gates_dry_run_list_and_negative_controls(self) -> None:
        # --help documents new offline dry-run flags
        res_help = run_cmd(["bash", str(GATES_SH), "--help"])
        self.assertEqual(res_help.returncode, 0, res_help.stderr)
        for flag in ("--dry-run", "--list-gates", "--gate <glob>"):
            self.assertIn(flag, res_help.stdout)

        # --list-gates runs instantaneously offline
        res_list = run_cmd(["bash", str(GATES_SH), "--list-gates"])
        self.assertEqual(res_list.returncode, 0, res_list.stderr)
        self.assertIn("V091_PRE_RELEASE_GATES_LIST_OK:", res_list.stdout)
        self.assertIn("ci:cross-os-isa-syscalls.yml-8target-matrix-and-pinning", res_list.stdout)
        self.assertIn("packaging:tests/packaging/test_w173_19_ci_workflow_matrix.py", res_list.stdout)

        # --dry-run verifies every referenced file exists offline without executing heavy suites
        res_dry = run_cmd(["bash", str(GATES_SH), "--dry-run"])
        self.assertEqual(res_dry.returncode, 0, f"--dry-run failed:\n{res_dry.stdout}\n{res_dry.stderr}")
        self.assertIn("V091_PRE_RELEASE_GATES_DRY_RUN_OK:", res_dry.stdout)
        self.assertIn("fail=0", res_dry.stdout)

        # Negative fail-closed: unmatched --gate exits 2
        res_unmatched = run_cmd(["bash", str(GATES_SH), "--dry-run", "--gate", "nonexistent_w173_19_*"])
        self.assertEqual(res_unmatched.returncode, 2)
        self.assertIn("no gates matched", res_unmatched.stderr)

        # Negative fail-closed: missing --gate argument exits 2
        res_missing = run_cmd(["bash", str(GATES_SH), "--gate"])
        self.assertEqual(res_missing.returncode, 2)

    def test_06_pre_release_gates_live_offline_core_gates(self) -> None:
        core_globs = (
            "bootstrap-safety:*",
            "branding:*",
            "packaging:install.sh-non-bin-lib-prefix",
            "ci:release.yml-yaml-and-two-binary-gates",
            "ci:cross-os-isa-syscalls.yml-8target-matrix-and-pinning",
            "shell-syntax:*",
        )
        for pat in core_globs:
            res = run_cmd(["bash", str(GATES_SH), "--gate", pat])
            self.assertEqual(
                res.returncode,
                0,
                f"offline core gate --gate '{pat}' failed (rc={res.returncode}):\n"
                f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}",
            )
            self.assertIn("V091_PRE_RELEASE_GATES_OK", res.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
