#!/usr/bin/env python3
"""Pre-v0.9.1 `.github/workflows/*.yml` Zero-C-Shim & 4-Bin/12-Plugin CI Cutover Verification (`agy59l`).

Verifies:
1. Every `.github/workflows/*.yml` parses cleanly via `yaml.safe_load`, enforces Node 24 + 40-char SHA
   pinning + zero `zedlang` branding, passes `bash -n` on every bash step, and compiles every inline
   Python heredoc cleanly.
2. Zero legacy C-shim references (`rt_shim.c`, `rt_shim.o`, `rt_shim_ecs_v091.h`, `mcp_tty_bridge.c`,
   `mcp_tty_bridge.o`, `main_shim.c`, `main_shim.o`, `--require-rt-shim`, `ZED_REQUIRE_RT_SHIM`) and
   zero `E_HOST_ONLY_COMPILER` references remain across ALL `.github/workflows/*.yml`.
3. `python3 scripts/cutover_delete_c_shims_dryrun.py --strict-workflows --compact-entries` exits 0
   with 0 legacy C-shim workflow blockers, 0 production callers, and verified shadow-repo post-delete
   readiness.
4. `release.yml` builds, validates, and packages all 4 standalone tree-shaken binaries
   (`zedc`, `zedc-cross`, `zedi`, `zedsh`) + pure-Zed runtime (`lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`)
   + all 12 canonical `ZABI v1` plugins (`8 libzed_be_*` + `4 libzed_os_*`) in non-`bin/lib` libdirs
   + WASI self-host `zedc.wasm` & `zedc-cross.wasm` (unconditional `wasm-validate` + `wasmtime`)
   + live execution of the `release.yml` nFPM YAML transform against `packaging/nfpm.yaml`.
5. `release.yml` preserves the macOS Hardened Runtime JIT entitlement signing & verification gate from
   `1398652c3` (`packaging/macos/entitlements.plist`, `com.apple.security.cs.allow-jit`,
   `com.apple.security.cs.allow-unsigned-executable-memory`,
   `com.apple.security.cs.disable-library-validation`, `codesign -d --entitlements :-`, and the
   zero-xcode-tools live smoke check) intact.
6. `ci.yml` executes REAL native test suites with fail-closed zero-test rejection (CODEX `Q1`/`Q2` &
   CLAUDE `B11`/`T11`): `--run-rtg --strict --manifest --fail-on-zero-tests` in `pure-zed-bootstrap`,
   `--run-tests --strict --shard K/4 --manifest --fail-on-zero-tests` in `pure-zed-test-shards`,
   dynamic discovery of all `packaging/tests/test_*.mjs` + `scripts/tests/test_*.{sh,mjs,py}`, and
   `cutover_delete_c_shims_dryrun.py --strict-workflows`.
7. `cross-os-isa-syscalls.yml` triggers on pure-Zed runtime paths (zero C-shim paths), builds stage1
   via `build-stage1 --zero-c-shim`, and unconditionally validates both `zedc.wasm` and `zedc-cross.wasm`.
"""

from __future__ import annotations

import json
import plistlib
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import yaml

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
WORKFLOWS_DIR = REPO_ROOT / ".github" / "workflows"

EXPECTED_WORKFLOWS: tuple[str, ...] = (
    "ci.yml",
    "cross-os-isa-syscalls.yml",
    "deploy-docs-firebase.yml",
    "firebase-hosting-pull-request.yml",
    "publish-single-channel.yml",
    "publish-vscode-extension.yml",
    "release.yml",
)

FOUR_BINS: tuple[str, ...] = ("zedc", "zedc-cross", "zedi", "zedsh")

CANONICAL_BE_STEMS: tuple[str, ...] = (
    "libzed_be_x64",
    "libzed_be_arm64",
    "libzed_be_riscv64",
    "libzed_be_wasm",
    "libzed_be_kintex7",
    "libzed_be_ptx",
    "libzed_be_spirv",
    "libzed_be_mcu",
)

CANONICAL_OS_STEMS: tuple[str, ...] = (
    "libzed_os_linux",
    "libzed_os_macos",
    "libzed_os_windows",
    "libzed_os_wasi",
)

CANONICAL_12_STEMS: tuple[str, ...] = CANONICAL_BE_STEMS + CANONICAL_OS_STEMS

REQUIRED_MACOS_ENTITLEMENTS: tuple[str, ...] = (
    "com.apple.security.cs.allow-jit",
    "com.apple.security.cs.allow-unsigned-executable-memory",
    "com.apple.security.cs.disable-library-validation",
)

FORBIDDEN_LEGACY_RX = re.compile(
    r"rt_shim\.(?:c|o)|rt_shim_ecs_v091\.h|mcp_tty_bridge\.(?:c|o)|main_shim\.(?:c|o)"
    r"|--require-rt-shim|ZED_REQUIRE_RT_SHIM|E_HOST_ONLY_" + r"COMPILER",
    re.IGNORECASE,
)

PINNED_ACTION_RX = re.compile(
    r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@[0-9a-f]{40}$"
)

ZEDLANG_RX = re.compile(r"(?<![@A-Za-z0-9_])zedlang\b", re.IGNORECASE)


def _run(cmd: list[str], *, cwd: Path = REPO_ROOT, stdin_text: str | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        input=stdin_text,
        text=True,
        capture_output=True,
        check=False,
    )


def _load_workflow(name: str) -> tuple[str, dict]:
    path = WORKFLOWS_DIR / name
    raw = path.read_text(encoding="utf-8")
    doc = yaml.safe_load(raw)
    assert isinstance(doc, dict), f"{name} did not parse to a YAML mapping"
    return raw, doc


def _job_runs(doc: dict, job_name: str) -> str:
    job = doc["jobs"][job_name]
    return "\n".join(str(st.get("run", "")) for st in (job.get("steps") or []) if isinstance(st, dict))


class TestAgy59lWorkflowsZeroCShimCI(unittest.TestCase):
    def test_01_all_workflows_valid_yaml_supply_chain_bash_and_python_syntax(self) -> None:
        wf_files = sorted(p.name for p in WORKFLOWS_DIR.glob("*.yml"))
        for expected in EXPECTED_WORKFLOWS:
            self.assertIn(expected, wf_files, f"missing expected workflow: {expected}")

        for wf_name in wf_files:
            raw, doc = _load_workflow(wf_name)
            self.assertIn("jobs", doc, f"{wf_name} missing jobs key")
            self.assertIsInstance(doc["jobs"], dict, f"{wf_name} jobs must be a mapping")
            self.assertGreater(len(doc["jobs"]), 0, f"{wf_name} has 0 jobs")

            # Node 24 enforcement + zero broken signal traps + zero zedlang branding
            self.assertEqual(
                str((doc.get("env") or {}).get("FORCE_JAVASCRIPT_ACTIONS_TO_NODE24", "")),
                "true",
                f"{wf_name} must enforce env.FORCE_JAVASCRIPT_ACTIONS_TO_NODE24='true'",
            )
            self.assertIsNone(
                re.search(r"trap\s+[^\n]*EXIT\s+INT\s+TERM", raw),
                f"{wf_name} contains broken 'trap ... EXIT INT TERM'",
            )
            self.assertIsNone(
                ZEDLANG_RX.search(raw),
                f"{wf_name} contains disallowed 'zedlang' branding",
            )

            for job_name, job in doc["jobs"].items():
                j_uses = job.get("uses")
                if isinstance(j_uses, str) and not j_uses.startswith("./"):
                    self.assertRegex(
                        j_uses,
                        PINNED_ACTION_RX,
                        f"{wf_name}:{job_name} unpinned job uses: {j_uses}",
                    )
                for idx, step in enumerate(job.get("steps") or []):
                    if not isinstance(step, dict):
                        continue
                    s_uses = step.get("uses")
                    if isinstance(s_uses, str) and not s_uses.startswith("./"):
                        self.assertRegex(
                            s_uses,
                            PINNED_ACTION_RX,
                            f"{wf_name}:{job_name}[{idx}] unpinned step uses: {s_uses}",
                        )
                        if s_uses.startswith("actions/setup-node@"):
                            self.assertEqual(
                                str((step.get("with") or {}).get("node-version", "")),
                                "24",
                                f"{wf_name}:{job_name}[{idx}] setup-node must pin node-version 24",
                            )
                    run_src = step.get("run")
                    if isinstance(run_src, str):
                        shell = step.get("shell", "bash")
                        if shell == "bash":
                            sanitized = re.sub(r"\$\{\{[^}]*\}\}", "GHA_EXPR", run_src)
                            res = _run(["bash", "-n"], stdin_text=sanitized)
                            self.assertEqual(
                                res.returncode,
                                0,
                                f"bash -n failed in {wf_name}:{job_name}[{idx}] ({step.get('name')}):\n{res.stderr}",
                            )
                        for m in re.finditer(r"<<'PY'\n(.*?)\nPY(?:\n|$)", run_src, re.S):
                            compile(m.group(1), f"{wf_name}:{job_name}[{idx}]", "exec")

    def test_02_zero_legacy_c_shim_references_across_all_workflows(self) -> None:
        for wf_path in sorted(WORKFLOWS_DIR.glob("*.yml")):
            raw = wf_path.read_text(encoding="utf-8")
            hits = [
                f"L{ln}: {line.strip()}"
                for ln, line in enumerate(raw.splitlines(), 1)
                if FORBIDDEN_LEGACY_RX.search(line)
            ]
            self.assertEqual(
                hits,
                [],
                f"{wf_path.name} still contains legacy C-shim / forbidden tokens:\n" + "\n".join(hits),
            )

            # Ensure no build-native / build-stage1 call passes --cc or --rt-shim or --legacy-c-shim
            joined = re.sub(r"\\\n", " ", raw)
            for m in re.finditer(
                r"(?:build_pure_zed_release\.sh\s+(?:build-native|build-stage1)|ARGS=\(build-native)[^\n]*",
                joined,
            ):
                cmd_blob = m.group(0)
                self.assertNotIn("--cc", cmd_blob, f"{wf_path.name} passes forbidden --cc to build-native/build-stage1: {cmd_blob}")
                self.assertNotIn("--rt-shim", cmd_blob, f"{wf_path.name} passes forbidden --rt-shim: {cmd_blob}")
                self.assertNotIn("--legacy-c-shim", cmd_blob, f"{wf_path.name} passes forbidden --legacy-c-shim: {cmd_blob}")
                self.assertIn("--zero-c-shim", cmd_blob, f"{wf_path.name} must explicitly pass --zero-c-shim: {cmd_blob}")

    def test_03_cutover_delete_c_shims_dryrun_strict_workflows_passes(self) -> None:
        dryrun_py = REPO_ROOT / "scripts/cutover_delete_c_shims_dryrun.py"
        proc = _run([sys.executable, str(dryrun_py), "--strict-workflows", "--compact-entries"])
        self.assertEqual(
            proc.returncode,
            0,
            f"cutover_delete_c_shims_dryrun.py --strict-workflows failed (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        rep = json.loads(proc.stdout)
        wf_audit = rep["github_workflows_audit"]
        readiness = rep["readiness"]
        self.assertEqual(wf_audit["files_with_legacy_refs_count"], 0, f"workflow legacy hits remain: {wf_audit}")
        self.assertEqual(wf_audit["total_legacy_ref_lines"], 0, f"workflow legacy lines remain: {wf_audit}")
        self.assertEqual(wf_audit["files"], [])
        self.assertEqual(readiness["workflows_with_legacy_c_shim_refs_count"], 0)
        self.assertEqual(readiness["workflow_files_pending_cutover"], [])
        self.assertEqual(readiness["production_callers_count"], 0)
        self.assertTrue(readiness["all_production_script_checks_passed"])
        self.assertTrue(readiness["all_post_delete_runner_checks_passed"])
        self.assertTrue(readiness["post_delete_shadow_repo_verified"])
        self.assertTrue(readiness["ready_for_zero_shim_default_cutover"])

    def test_04_release_yml_four_bins_twelve_plugins_non_bin_lib_and_wasi(self) -> None:
        rel_raw, rel_doc = _load_workflow("release.yml")
        expected_jobs = [
            "cross_os_isa_qemu",
            "build",
            "sign_windows",
            "verify_windows",
            "package_channels",
            "publish_github_release",
            "publish_oci",
            "publish_homebrew_scoop_site",
            "publish_winget",
            "publish_omarchy",
            "publish_aur",
            "publish_copr",
            "publish_npm",
            "publish_pypi",
            "publish_chocolatey",
            "publish_vscode_extension",
            "publish_docs_playground",
        ]
        self.assertEqual(list(rel_doc["jobs"].keys()), expected_jobs)

        # Pure-Zed runtime bundle enforced across QEMU, build, verify_windows, package_channels, publish_oci
        for jn in ("cross_os_isa_qemu", "build", "package_channels", "publish_oci"):
            jrun = _job_runs(rel_doc, jn)
            self.assertIn("lib/zed/rt/libzed_rt_pure.a", jrun, f"release.yml:{jn} missing libzed_rt_pure.a")
            self.assertIn("lib/zed/rt/zed_start.o", jrun, f"release.yml:{jn} missing zed_start.o")
            self.assertIn("bin/lib", jrun, f"release.yml:{jn} missing forbidden bin/lib guard")
        win_run = _job_runs(rel_doc, "verify_windows")
        self.assertIn(r"lib\zed\rt\libzed_rt_pure.a", win_run)
        self.assertIn(r"lib\zed\rt\zed_start.o", win_run)
        self.assertIn("$BeDlls.Count -ne 8 -or $OsDlls.Count -ne 4", win_run)

        # All 4 standalone binaries + all 12 canonical ZABI v1 plugin stems across build & package_channels
        build_run = _job_runs(rel_doc, "build")
        pkg_run = _job_runs(rel_doc, "package_channels")
        qemu_run = _job_runs(rel_doc, "cross_os_isa_qemu")
        for label, blob in (("cross_os_isa_qemu", qemu_run), ("build", build_run), ("package_channels", pkg_run)):
            for tool in FOUR_BINS:
                self.assertIn(tool, blob, f"release.yml:{label} missing standalone binary {tool}")
            for stem in CANONICAL_12_STEMS:
                self.assertIn(stem, blob, f"release.yml:{label} missing canonical ZABI v1 plugin {stem}")
        for label, blob in (("cross_os_isa_qemu", qemu_run), ("build", build_run)):
            self.assertIn("--mode bins", blob, f"release.yml:{label} must build standalone bins/* via --mode bins")

        # Non-bin/lib libdirs enforced across platforms & distros
        for token in (
            "lib/zed/backends",
            "/usr/lib/zed/backends",
            "/usr/lib64/zed/backends",
            ".local/lib/zed/backends",
            "--require-two-binary",
            "--require-cross",
            "--require-backends",
            'node packaging/pypi/verify_wheels.mjs "$TAG_NAME" dist-pypi --require-elf',
        ):
            self.assertIn(token, rel_raw, f"release.yml missing required 4-bin/12-plugin/libdir token: {token}")

        # WASI self-host zedc.wasm + zedc-cross.wasm unconditional validation & distinctness
        self.assertNotIn("HAS_WASI_CROSS_MAIN", build_run, "WASI zedc-cross.wasm must be unconditional (not optional)")
        for needle in (
            'test -s "dist/out/zedc-wasm32-wasi.wasm"',
            'test -s "dist/out/zedc-cross-wasm32-wasi.wasm"',
            '! cmp -s "${WASI_STAGE}/bin/zedc.wasm" "${WASI_STAGE}/bin/zedc-cross.wasm"',
            'wasm-validate "dist/out/zedc-wasm32-wasi.wasm"',
            'wasm-validate "dist/out/zedc-cross-wasm32-wasi.wasm"',
            'wasmtime run "dist/out/zedc-wasm32-wasi.wasm" version',
            'wasmtime run "dist/out/zedc-cross-wasm32-wasi.wasm" version',
        ):
            self.assertIn(needle, build_run, f"release.yml:build WASI missing {needle}")

        docs_run = _job_runs(rel_doc, "publish_docs_playground")
        self.assertIn('wasm-validate "$PWD/../bundle/release-assets/zedc-wasm32-wasi.wasm"', docs_run)
        self.assertIn('wasm-validate "$PWD/../bundle/release-assets/zedc-cross-wasm32-wasi.wasm"', docs_run)

        # Live test: extract and run the nfpm YAML transformation snippet from release.yml against packaging/nfpm.yaml!
        nfpm_step = next(
            st for st in rel_doc["jobs"]["package_channels"]["steps"]
            if "nfpm" in str(st.get("name", "")).lower()
        )
        m_py = re.search(r"<<'PY'\n(.*?)\nPY(?:\n|$)", nfpm_step["run"], re.S)
        self.assertIsNotNone(m_py, "could not find nfpm YAML transform Python snippet in release.yml")
        with tempfile.TemporaryDirectory(prefix="agy59l_nfpm_") as td:
            out_yaml = Path(td) / "nfpm-amd64.yaml"
            res = _run(
                [sys.executable, "-c", m_py.group(1), "amd64", "0.9.1", "extracted/x86_64-linux/bin", "extracted/x86_64-linux", str(out_yaml)]
            )
            self.assertEqual(res.returncode, 0, f"release.yml nfpm transform failed:\n{res.stderr}")
            cfg = yaml.safe_load(out_yaml.read_text(encoding="utf-8"))
            dsts = [c["dst"] for c in cfg["contents"]]
            for tool in FOUR_BINS:
                self.assertIn(f"/usr/bin/{tool}", dsts)
            self.assertIn("/usr/lib/zed/rt/libzed_rt_pure.a", dsts)
            self.assertIn("/usr/lib/zed/rt/zed_start.o", dsts)
            self.assertIn("/usr/lib/zed/backends/", dsts)
            self.assertIn("/usr/lib64/zed/backends/", dsts)
            self.assertFalse(any("rt_shim" in str(c) or "bin/lib" in str(c.get("dst", "")) for c in cfg["contents"]))

    def test_05_release_yml_preserves_macos_hardened_runtime_jit_entitlements_1398652c3(self) -> None:
        plist_path = REPO_ROOT / "packaging/macos/entitlements.plist"
        self.assertTrue(plist_path.is_file(), "packaging/macos/entitlements.plist must exist")
        with plist_path.open("rb") as fh:
            plist_data = plistlib.load(fh)
        for key in REQUIRED_MACOS_ENTITLEMENTS:
            self.assertIs(plist_data.get(key), True, f"entitlements.plist must set {key}=True")

        _, rel_doc = _load_workflow("release.yml")
        build_steps = rel_doc["jobs"]["build"]["steps"]
        sign_step = next(
            (st for st in build_steps if "macOS Developer ID Code Signing" in str(st.get("name", ""))),
            None,
        )
        self.assertIsNotNone(sign_step, "release.yml:build missing macOS Developer ID Code Signing step")
        sign_run = str(sign_step.get("run", ""))
        for needle in (
            "test -s packaging/macos/entitlements.plist",
            "plutil -lint packaging/macos/entitlements.plist",
            "com.apple.security.cs.allow-jit",
            "com.apple.security.cs.allow-unsigned-executable-memory",
            "com.apple.security.cs.disable-library-validation",
            'bash scripts/build_v091_4bins_and_zabi_plugins.sh --sign-macho "$STAGE/bin/${bin}"',
            "codesign --force --options runtime --timestamp",
            "--entitlements packaging/macos/entitlements.plist",
            "for bin in zedc zedc-cross zedi zedsh; do",
            'codesign --display --verbose=4 "$STAGE/bin/${bin}"',
            'ENT_OUT="$(codesign -d --entitlements :- "$STAGE/bin/${bin}" 2>/dev/null)"',
            "codesign --display --entitlements :- returned no XML plist",
            'codesign --verify --deep --strict --verbose=2 "dist/out/${{ matrix.artifact_name }}"',
            'codesign --verify --deep --strict --verbose=2 "dist/out/${{ matrix.cross_artifact_name }}"',
        ):
            self.assertIn(needle, sign_run, f"macOS signing gate (1398652c3) missing required invariant: {needle}")

        # Verify zero-xcode-tools post-signing live execution smoke check is preserved intact!
        smoke_step = next(
            (st for st in build_steps if "self-test & cross-OS/ISA syscall suite" in str(st.get("name", ""))),
            None,
        )
        self.assertIsNotNone(smoke_step, "release.yml:build missing post-signing live smoke test step")
        smoke_run = str(smoke_step.get("run", ""))
        for needle in (
            'PATH="$NO_XCODE_DIR" "$STAGE/bin/zedc" run --verified-only "$SMOKE_ZED"',
            'PATH="$NO_XCODE_DIR" "$STAGE/bin/zedi" -e \'20 + 22\' | grep -Fq \'42\'',
            'PATH="$NO_XCODE_DIR" "$STAGE/bin/zedsh" -c \'6 * 7\' | grep -Fq \'42\'',
            'PATH="$NO_XCODE_DIR" "$STAGE/bin/zedc-cross" --list-backends',
        ):
            self.assertIn(needle, smoke_run, f"macOS zero-xcode smoke check (1398652c3) missing: {needle}")

    def test_06_ci_yml_real_executable_tests_and_fail_closed_zero_test_guards(self) -> None:
        ci_raw, ci_doc = _load_workflow("ci.yml")
        self.assertNotIn("v0.9.1", ci_raw, "ci.yml must not hardcode v0.9.1 (P8)")

        # 1. pure-zed-bootstrap: Zero-C-Shim 4-bin + 12-plugin build + real executable RTG + fail-closed Q1/Q2/B11
        boot_run = _job_runs(ci_doc, "pure-zed-bootstrap")
        self.assertNotIn("gcc", boot_run, "ci.yml:pure-zed-bootstrap must not install or invoke gcc")
        for needle in (
            "--mode bins",
            "--zero-c-shim",
            "--pure-zed-plugins",
            "lib/zed/rt/libzed_rt_pure.a",
            "lib/zed/rt/zed_start.o",
            "zed/selfhost/bins/zedc_host/main.zed",
            "zed/selfhost/bins/zedc_cross/main.zed",
            "zed/selfhost/bins/zedi/main.zed",
            "zed/selfhost/bins/zedsh/main.zed",
            "zed/selfhost/zedc_full/boot_main.zed",
            "--require-bare-path --require-two-binary",
            "scripts/test_corpus_e2e.sh",
            "--pure-rt-archive",
            "--pure-start-obj",
            "--run-rtg",
            "--strict",
            "--manifest",
            "--manifest-json",
            "--fail-on-zero-tests",
            'assert t["executed"] > 0 and t["passed"] > 0',
            'node scripts/tests/test_mcp_lsp_live_stdio_m1.mjs --bin "${STAGE_BIN}/zedc"',
        ):
            self.assertIn(needle, boot_run, f"ci.yml:pure-zed-bootstrap missing {needle}")
        for stem in CANONICAL_12_STEMS:
            self.assertIn(stem, boot_run, f"ci.yml:pure-zed-bootstrap missing canonical plugin {stem}")

        # 2. pure-zed-test-shards: REAL executable --run-tests (NOT --check-only!) with --fail-on-zero-tests
        shard_run = _job_runs(ci_doc, "pure-zed-test-shards")
        self.assertNotIn("--check-only", shard_run, "ci.yml:pure-zed-test-shards must execute tests (--run-tests), not --check-only")
        for needle in (
            "--run-tests",
            "--strict",
            '--shard "${{ matrix.shard }}/4"',
            "--manifest",
            "--manifest-json",
            "--fail-on-zero-tests",
            "--zero-c-shim",
            "lib/zed/rt/libzed_rt_pure.a",
            "lib/zed/rt/zed_start.o",
            'assert t["executed"] > 0 and t["passed"] > 0',
        ):
            self.assertIn(needle, shard_run, f"ci.yml:pure-zed-test-shards missing {needle}")

        # 3. wasm-c61-parity & c-vs-zed-bench-parity: pure-Zed Zero-C-Shim
        wasm_run = _job_runs(ci_doc, "wasm-c61-parity")
        self.assertIn("ZED_RT_PURE_ARCHIVE=", wasm_run)
        self.assertIn("ZED_START_OBJ=", wasm_run)
        self.assertNotIn("gcc", wasm_run, "ci.yml:wasm-c61-parity must not need gcc after Zero-C-Shim cutover")

        bench_run = _job_runs(ci_doc, "c-vs-zed-bench-parity")
        self.assertIn("--zero-c-shim", bench_run)
        self.assertIn("--pure-rt-archive", bench_run)
        self.assertIn("--pure-start-obj", bench_run)

        # 4. packaging-and-scripts: T11 complete dynamic test globs (incl. test_*.py!) + strict-workflows gate + Q1/Q2 manifest check
        pkg_run = _job_runs(ci_doc, "packaging-and-scripts")
        for needle in (
            "packaging/tests/test_*.mjs",
            "scripts/tests/test_*.sh",
            "scripts/tests/test_*.mjs",
            "scripts/tests/test_*.py",
            'test "${#py_tests[@]}" -gt 0',
            "python3 scripts/cutover_delete_c_shims_dryrun.py --strict-workflows",
            "bash scripts/build_pure_zed_release.sh test-manifest --json",
            'assert t["unaccounted"] == 0',
            "bash scripts/check_all_test_suites.sh --manifest --fail-on-zero-tests",
        ):
            self.assertIn(needle, pkg_run, f"ci.yml:packaging-and-scripts missing {needle}")

    def test_07_cross_os_isa_syscalls_yml_zero_c_shim_and_wasi_dual_bins(self) -> None:
        cross_raw, cross_doc = _load_workflow("cross-os-isa-syscalls.yml")
        self.assertNotIn("v0.9.1", cross_raw, "cross-os-isa-syscalls.yml must not hardcode v0.9.1")
        self.assertEqual(
            cross_raw.count("scripts/build_pure_zed_release.sh resolve-tag"),
            3,
            "cross-os-isa-syscalls.yml must keep exact 3 resolve-tag calls across its 3 jobs",
        )
        on_cfg = cross_doc.get("on") or cross_doc.get(True)
        for trigger in ("push", "pull_request"):
            paths = (on_cfg.get(trigger) or {}).get("paths") or []
            for req in (
                "zed/backend/**",
                "zed/prelude/rt_core/**",
                "zed/selfhost/bins/**",
                "zed/selfhost/codegen/rt_zero_shim/**",
                "zed/selfhost/stage1_driver/**",
                "scripts/build_pure_zed_release.sh",
            ):
                self.assertIn(req, paths, f"cross-os-isa-syscalls.yml {trigger}.paths missing {req}")

        native_run = _job_runs(cross_doc, "native-os-isa")
        self.assertIn("--mode bins", native_run)
        qemu_run = _job_runs(cross_doc, "qemu-emulated-isa")
        self.assertIn("--mode bins", qemu_run)
        self.assertIn("build_pure_zed_release.sh build-stage1", qemu_run)
        self.assertIn("--zero-c-shim", qemu_run)
        self.assertNotIn("entry.c", qemu_run)

        wasi_run = _job_runs(cross_doc, "wasm32-wasi")
        for needle in (
            "test -s dist/out/zedc-wasm32-wasi.wasm",
            "test -s dist/out/zedc-cross-wasm32-wasi.wasm",
            "! cmp -s dist/out/zedc-wasm32-wasi.wasm dist/out/zedc-cross-wasm32-wasi.wasm",
            "wasm-validate dist/out/zedc-wasm32-wasi.wasm",
            "wasm-validate dist/out/zedc-cross-wasm32-wasi.wasm",
            "wasmtime run dist/out/zedc-cross-wasm32-wasi.wasm version",
        ):
            self.assertIn(needle, wasi_run, f"cross-os-isa-syscalls.yml:wasm32-wasi missing {needle}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
