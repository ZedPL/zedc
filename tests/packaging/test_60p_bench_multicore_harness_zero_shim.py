#!/usr/bin/env python3
"""Packaging & Verification Suite (`agy60p`): `verify_v091_c_vs_zed_multicore.py`
`--zero-c-shim` pure-Zed runtime support & benchmark discovery invariants.

Verifies:
1. CLI flag parsing & fail-closed conflict guards (`--zero-c-shim` vs `--legacy-c-shim` /
   `--rt-shim`, `--legacy-c-shim` vs `--rt-archive`/`--start-obj`, invalid archive/start-obj).
2. Full benchmark discovery via `--list --json-out` (`conf_errors == 0`, >= 700 pairs,
   >= 20 true parallel 1/2/4/8-core pairs, `benchmarks/tests/` excluded).
3. Pure-Zed archive/ELF object validators & C-FFI symbol detection helpers.
4. End-to-end `--zero-c-shim` static linking with ZERO C compiler invocations for pure-Zed
   benchmarks (`ld.lld`/`ld -static -nostdlib` + `zed_start.o` + `libzed_rt_pure.a`),
   bit-identical C-vs-Zed SHA-256, and `0` leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.
5. End-to-end `--zero-c-shim` true 1/2/4/8-core multi-threaded parity (`--require-multicore`,
   `truly_parallel == 1`, bit-identical stdout SHA-256 across all core counts, `0` leaks).
6. Dual-compiler `--zero-c-shim` parity with `/tmp/s1_v25` (when present) using prebuilt
   `libzed_rt_pure.a` + `zed_start.o`.

Run directly (`python3 tests/packaging/test_60p_bench_multicore_harness_zero_shim.py`)
or via `pytest` / `python3 -m unittest`.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPTS_DIR = REPO_ROOT / "scripts"
HARNESS_PY = SCRIPTS_DIR / "verify_v091_c_vs_zed_multicore.py"
STAGE_PURE_RT_SH = SCRIPTS_DIR / "build_pure_zed_release.sh"

if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import verify_v091_c_vs_zed_multicore as harness  # noqa: E402


def _find_compiler(preferred: tuple[str, ...]) -> Path | None:
    for raw in preferred:
        if not raw:
            continue
        p = Path(raw)
        if not (p.is_file() and os.access(p, os.X_OK)):
            continue
        try:
            r = subprocess.run([str(p), "--version"], capture_output=True, timeout=5)
            if r.returncode == 0:
                return p
        except (OSError, subprocess.TimeoutExpired):
            continue
    return None


def _find_stage2_compiler() -> Path | None:
    return _find_compiler(
        (
            os.environ.get("STAGE2", ""),
            os.environ.get("ZEDC_STAGE2", ""),
            "/tmp/stage2_latest",
            "/working_dir/stage2_latest",
            shutil.which("zedc") or "",
        )
    )


def _find_s1_v25_compiler() -> Path | None:
    return _find_compiler(
        (
            os.environ.get("S1_V25", ""),
            "/tmp/s1_v25",
        )
    )


class Test60pBenchMulticoreHarnessZeroShim(unittest.TestCase):
    _shared_tmp: tempfile.TemporaryDirectory[str] | None = None
    _stage2_compiler: Path | None = None
    _s1_v25_compiler: Path | None = None
    _rt_archive: Path | None = None
    _start_obj: Path | None = None

    @classmethod
    def setUpClass(cls) -> None:
        cls._stage2_compiler = _find_stage2_compiler()
        cls._s1_v25_compiler = _find_s1_v25_compiler()

        env_arc = os.environ.get("ZED_RT_PURE_ARCHIVE")
        env_start = os.environ.get("ZED_START_OBJ")
        if (
            env_arc
            and env_start
            and harness._is_valid_ar_archive(Path(env_arc))
            and harness._is_valid_elf_obj(Path(env_start))
        ):
            cls._rt_archive = Path(env_arc).resolve()
            cls._start_obj = Path(env_start).resolve()
            return

        if cls._stage2_compiler is not None and STAGE_PURE_RT_SH.is_file():
            cls._shared_tmp = tempfile.TemporaryDirectory(prefix="agy60p_pure_rt_")
            stage_dir = Path(cls._shared_tmp.name) / "stage"
            proc = subprocess.run(
                [
                    "bash",
                    str(STAGE_PURE_RT_SH),
                    "stage-pure-rt",
                    "--stage-dir",
                    str(stage_dir),
                    "--compiler",
                    str(cls._stage2_compiler),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=180,
            )
            if proc.returncode != 0:
                raise RuntimeError(
                    f"stage-pure-rt failed (rc={proc.returncode}):\n"
                    f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
                )
            arc = stage_dir / "lib" / "zed" / "rt" / "libzed_rt_pure.a"
            start_o = stage_dir / "lib" / "zed" / "rt" / "zed_start.o"
            assert harness._is_valid_ar_archive(arc), f"invalid staged archive: {arc}"
            assert harness._is_valid_elf_obj(start_o), f"invalid staged start obj: {start_o}"
            cls._rt_archive = arc.resolve()
            cls._start_obj = start_o.resolve()

    @classmethod
    def tearDownClass(cls) -> None:
        if cls._shared_tmp is not None:
            cls._shared_tmp.cleanup()
            cls._shared_tmp = None

    def test_1_cli_zero_c_shim_flags_and_conflict_guards(self) -> None:
        parser = harness.build_arg_parser()
        ns = parser.parse_args(
            [
                "--zero-c-shim",
                "--pure-rt-archive",
                "/tmp/a.a",
                "--pure-start-obj",
                "/tmp/s.o",
                "--ld",
                "ld.lld",
            ]
        )
        self.assertTrue(ns.zero_c_shim)
        self.assertFalse(ns.legacy_c_shim)
        self.assertEqual(ns.rt_archive, "/tmp/a.a")
        self.assertEqual(ns.start_obj, "/tmp/s.o")
        self.assertEqual(ns.ld, "ld.lld")

        # Conflicting flag pairs must fail closed with rc == 2.
        for bad_argv in (
            ["--zero-c-shim", "--legacy-c-shim"],
            ["--zero-c-shim", "--rt-shim", "/tmp/rt_shim.o"],
            ["--legacy-c-shim", "--rt-archive", "/tmp/libzed_rt_pure.a"],
            ["--legacy-c-shim", "--start-obj", "/tmp/zed_start.o"],
        ):
            proc = subprocess.run(
                [sys.executable, str(HARNESS_PY), *bad_argv],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=15,
            )
            self.assertEqual(
                proc.returncode,
                2,
                f"Expected rc=2 for conflicting flags {bad_argv}, got rc={proc.returncode}\n{proc.stderr}",
            )
            self.assertIn("conflicting", proc.stderr.lower())

        # Bogus archive/start-obj files must fail closed during toolchain prepare (rc == 1).
        if self._stage2_compiler is not None:
            with tempfile.TemporaryDirectory(prefix="agy60p_bad_rt_") as td:
                bad_arc = Path(td) / "not_an_archive.a"
                bad_arc.write_bytes(b"NOT_AN_ARCHIVE")
                proc = subprocess.run(
                    [
                        sys.executable,
                        str(HARNESS_PY),
                        "--compiler",
                        str(self._stage2_compiler),
                        "--zero-c-shim",
                        "--rt-archive",
                        str(bad_arc),
                        "--filter",
                        r"^c_vs_zed/w96_poly1305_mac/bench$",
                        "--compile-only",
                    ],
                    cwd=str(REPO_ROOT),
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                self.assertEqual(proc.returncode, 1)
                self.assertIn("not a valid ar archive", proc.stderr.lower())

    def test_2_benchmark_discovery_and_tests_exclusion(self) -> None:
        with tempfile.TemporaryDirectory(prefix="agy60p_list_") as td:
            json_out = Path(td) / "discovered.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    str(HARNESS_PY),
                    "--list",
                    "--json-out",
                    str(json_out),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(
                proc.returncode,
                0,
                f"--list failed (rc={proc.returncode}):\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
            )
            data = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(data["mode"], "list")
            self.assertEqual(data["conf_errors"], 0)
            self.assertGreaterEqual(data["total"], 700)
            self.assertGreaterEqual(data["parallel"], 20)
            self.assertGreaterEqual(data["serial"], 700)

            by_name = {b["benchmark"]: b for b in data["benchmarks"]}
            # Verify `benchmarks/tests/` is never discovered as a benchmark pair.
            for name in by_name:
                self.assertFalse(
                    name == "tests" or name.startswith("tests/"),
                    f"benchmarks/tests/ leaked into discovery: {name}",
                )

            # Representative parallel 1/2/4/8-core benchmarks.
            for par_name in (
                "c_vs_zed/parallel_reduce/parallel_reduce",
                "c_vs_zed/fork_join/fork_join",
                "c_vs_zed/worksteal/worksteal",
            ):
                self.assertIn(par_name, by_name)
                self.assertEqual(by_name[par_name]["declared_mode"], "parallel")

            # Representative pure-Zed serial benchmarks.
            for ser_name in (
                "c_vs_zed/w96_poly1305_mac/bench",
                "c_vs_zed/w97_crc32c_slice8/bench",
            ):
                self.assertIn(ser_name, by_name)
                self.assertEqual(by_name[ser_name]["declared_mode"], "serial")

            # Synthetic tree check: root-level `tests/` directory is skipped.
            syn_root = Path(td) / "syn_bench"
            (syn_root / "tests" / "dummy").mkdir(parents=True)
            (syn_root / "tests" / "dummy" / "dummy.c").write_text("int main(void){return 0;}\n", encoding="utf-8")
            (syn_root / "tests" / "dummy" / "dummy.zed").write_text("main(m: MainArgs) -> int { 0 }\n", encoding="utf-8")
            (syn_root / "real_b").mkdir(parents=True)
            (syn_root / "real_b" / "real_b.c").write_text("int main(void){return 0;}\n", encoding="utf-8")
            (syn_root / "real_b" / "real_b.zed").write_text("main(m: MainArgs) -> int { 0 }\n", encoding="utf-8")
            syn_pairs = harness.discover_benchmarks([syn_root])
            self.assertEqual([p.name for p in syn_pairs], ["real_b/real_b"])

    def test_3_binary_validators_and_c_ffi_detection(self) -> None:
        with tempfile.TemporaryDirectory(prefix="agy60p_helpers_") as td:
            p_ar = Path(td) / "ok.a"
            p_ar.write_bytes(b"!<arch>\nrest")
            p_elf = Path(td) / "ok.o"
            p_elf.write_bytes(b"\x7fELF" + b"\x00" * 32)
            p_bad = Path(td) / "bad.bin"
            p_bad.write_bytes(b"hello world")

            self.assertTrue(harness._is_valid_ar_archive(p_ar))
            self.assertFalse(harness._is_valid_ar_archive(p_bad))
            self.assertFalse(harness._is_valid_ar_archive(Path(td) / "missing.a"))

            self.assertTrue(harness._is_valid_elf_obj(p_elf))
            self.assertFalse(harness._is_valid_elf_obj(p_bad))
            self.assertFalse(harness._is_valid_elf_obj(Path(td) / "missing.o"))

            pure_zed = Path(td) / "pure.zed"
            pure_zed.write_text('main(m: MainArgs) -> int { m.stdout <- "hi\\n"; 0 }\n', encoding="utf-8")
            ffi_zed = Path(td) / "ffi.zed"
            ffi_zed.write_text(
                '@foreign("c", "pthread_create")\nc_pt: (a: i64) -> i32 | #lost;\n',
                encoding="utf-8",
            )
            missing_obj = Path(td) / "missing.o"
            self.assertFalse(harness._detect_obj_c_ffi_undefs(missing_obj, pure_zed))
            self.assertTrue(harness._detect_obj_c_ffi_undefs(missing_obj, ffi_zed))

    def test_4_zero_c_shim_pure_static_link_no_cc_e2e(self) -> None:
        if self._stage2_compiler is None or self._rt_archive is None or self._start_obj is None:
            self.skipTest("Stage2 compiler or pure-Zed runtime bundle unavailable")

        pairs = harness.discover_benchmarks(
            [REPO_ROOT / "benchmarks"], name_filter=r"^c_vs_zed/w96_poly1305_mac/bench$"
        )
        self.assertEqual(len(pairs), 1)
        pair = pairs[0]

        with tempfile.TemporaryDirectory(prefix="agy60p_static_nocc_") as td_s:
            td = Path(td_s)
            # Pass a non-existent C compiler to PROVE zero C compiler invocation when linking pure-Zed static ELF!
            tc = harness.ZedToolchain(
                compiler=self._stage2_compiler,
                cc_bin="/nonexistent/forbidden_cc",
                repo_root=REPO_ROOT,
                work_dir=td,
                zero_c_shim=True,
                rt_archive=self._rt_archive,
                start_obj=self._start_obj,
                timeout=120.0,
            )
            tc.prepare()
            self.assertEqual(tc.runtime_mode, "zero_c_shim_pure_rt")
            self.assertEqual(tc.rt_archive_path, self._rt_archive)
            self.assertEqual(tc.start_obj_path, self._start_obj)

            z_obj = td / "poly1305.o"
            z_bin = td / "poly1305_static"
            ok, _elapsed_ms, err = tc.compile_zed(pair, z_obj, z_bin)
            self.assertTrue(ok, f"Pure-Zed static compile_zed failed without cc: {err}")
            self.assertTrue(z_bin.is_file() and os.access(z_bin, os.X_OK))

            # Verify binary is a static ELF with zero dynamic library dependencies.
            readelf = shutil.which("readelf") or shutil.which("llvm-readelf")
            if readelf:
                re_proc = subprocess.run([readelf, "-l", str(z_bin)], capture_output=True, text=True, check=True)
                self.assertNotIn("INTERP", re_proc.stdout, "Pure-Zed --zero-c-shim binary must be static (no PT_INTERP)")

            # Run under strict zero-leak verification.
            run_env = dict(os.environ)
            run_env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
            run_env["ZED_RT_STRICT"] = "1"
            run_proc = subprocess.run([str(z_bin)], env=run_env, capture_output=True, text=True, timeout=30)
            self.assertEqual(run_proc.returncode, 0, f"Static pure-Zed binary failed: {run_proc.stderr}")
            self.assertIn("w96_poly1305_mac", run_proc.stdout)

    def test_5_zero_c_shim_multicore_1_2_4_8_parity_e2e(self) -> None:
        if self._stage2_compiler is None or self._rt_archive is None or self._start_obj is None:
            self.skipTest("Stage2 compiler or pure-Zed runtime bundle unavailable")

        with tempfile.TemporaryDirectory(prefix="agy60p_mc_e2e_") as td_s:
            json_out = Path(td_s) / "mc_parity.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    str(HARNESS_PY),
                    "--compiler",
                    str(self._stage2_compiler),
                    "--zero-c-shim",
                    "--rt-archive",
                    str(self._rt_archive),
                    "--start-obj",
                    str(self._start_obj),
                    "--filter",
                    r"^c_vs_zed/parallel_reduce/parallel_reduce$",
                    "--cores",
                    "1,2,4,8",
                    "--runs",
                    "1",
                    "--require-multicore",
                    "--clean-timing",
                    "--json-out",
                    str(json_out),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertEqual(
                proc.returncode,
                0,
                f"Multicore --zero-c-shim parity failed (rc={proc.returncode}):\n"
                f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
            )
            data = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(data["runtime_mode"], "zero_c_shim_pure_rt")
            self.assertTrue(data["zed_strict_rc_enforced"])
            self.assertEqual(data["total"], 1)
            self.assertEqual(data["passed"], 1)
            self.assertEqual(data["failed"], 0)
            self.assertEqual(data["slow"], 0)
            self.assertEqual(data["truly_parallel"], 1)
            b = data["benchmarks"][0]
            self.assertTrue(b["bit_identical"])
            self.assertTrue(b["truly_parallel"])
            self.assertEqual(b["sha256"]["c"], b["sha256"]["zed"])
            self.assertEqual(set(b["sha256"]["zed"].keys()), {"1", "2", "4", "8"})
            self.assertEqual(len(set(b["sha256"]["zed"].values())), 1)

    def test_6_zero_c_shim_s1_v25_parity_with_prebuilt_rt(self) -> None:
        if self._s1_v25_compiler is None or self._rt_archive is None or self._start_obj is None:
            self.skipTest("/tmp/s1_v25 or prebuilt pure-Zed runtime unavailable")

        with tempfile.TemporaryDirectory(prefix="agy60p_s1v25_e2e_") as td_s:
            json_out = Path(td_s) / "s1v25_parity.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    str(HARNESS_PY),
                    "--compiler",
                    str(self._s1_v25_compiler),
                    "--zero-c-shim",
                    "--rt-archive",
                    str(self._rt_archive),
                    "--start-obj",
                    str(self._start_obj),
                    "--filter",
                    r"^(c_vs_zed/(parallel_reduce/parallel_reduce|w96_poly1305_mac/bench))$",
                    "--cores",
                    "1,2,4,8",
                    "--runs",
                    "1",
                    "--clean-timing",
                    "--json-out",
                    str(json_out),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertEqual(
                proc.returncode,
                0,
                f"s1_v25 --zero-c-shim parity failed (rc={proc.returncode}):\n"
                f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
            )
            data = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(data["runtime_mode"], "zero_c_shim_pure_rt")
            self.assertEqual(data["total"], 2)
            self.assertEqual(data["passed"], 2)
            self.assertEqual(data["failed"], 0)
            self.assertEqual(data["slow"], 0)
            self.assertEqual(data["truly_parallel"], 1)
            for b in data["benchmarks"]:
                self.assertTrue(b["bit_identical"], f"{b['benchmark']} not bit-identical")
                self.assertEqual(b["sha256"]["c"], b["sha256"]["zed"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
