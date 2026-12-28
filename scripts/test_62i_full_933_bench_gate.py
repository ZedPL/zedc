#!/usr/bin/env python3
"""Unit and end-to-end verification suite (`agy62i`) for
`scripts/run_v091_full_933_benchmarks_1248_gate.py`.

Verifies:
  1. Exact 933-benchmark discovery across BOTH repos:
     798 (`zed-impl/benchmarks`) + 135 (`zed-benchmarks`, including `zedqlite_vs_sqlite`) = 933.
  2. Automatic `stage_z20d` build of `libzed_rt_pure_full.a` + `z20a_start.o` (0 duplicates,
     0 internal undefs, 0 forbidden C-shim/libc undefs).
  3. Live `--limit 3` smoke run across `1, 2, 4, 8` cores with 100% pure-RT static linking
     (`ld.lld -static -nostdlib`, `0 NEEDED`, `0 PT_INTERP`, `0` Perceus leaks, bit-identical
     vs C and across `1/2/4/8` cores, JSON + Markdown reports).
  4. Live `zed-benchmarks` suite smoke run across `1, 2, 4, 8` cores.
  5. Negative control: corrupted SHA-256 mismatch vs C fails closed (`rc != 0`, `SHA_MISMATCH_VS_C`).
  6. Negative control: core-1 != core-4 drift (both when `Zed@k == C@k` and Zed-only / C-only)
     fails closed (`rc != 0`, `CORE_DRIFT_ZED` / `CORE_DRIFT_C`).
  7. Negative control: real Perceus leak (`rc=86` trapped by `z20a_start.o` `s1_verify_live_zero`)
     fails closed (`rc != 0`, `Z_LEAK_RC86`).
  8. Negative control: forbidden libc `@foreign("c", "malloc")` fails pure-RT static link
     (`Z_LINK_FAIL`, no C shim fallback) AND `audit_pure_rt_elf` rejects dynamic ELF (`NEEDED > 0`,
     `PT_INTERP > 0`).
  9. Runtime ratio math (`geomean_z_over_c` and `median_z_over_c` at `1, 2, 4, 8` cores).

Run with:
    python3 -m unittest scripts/test_62i_full_933_bench_gate.py
"""

from __future__ import annotations

import json
import math
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Dict, List

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import run_v091_full_933_benchmarks_1248_gate as gate  # noqa: E402

GATE_SCRIPT = SCRIPTS_DIR / "run_v091_full_933_benchmarks_1248_gate.py"
ZED_BENCHMARKS_DIR = Path("/home/luke/Work/zed-benchmarks")


NEG_SHA_MISMATCH_C = r"""
#include <stdio.h>
int main(void) {
    printf("CHECKSUM=1001\n");
    return 0;
}
"""

NEG_SHA_MISMATCH_ZED = r"""
PortCaps = [];

main() -> int {
    _ = writeStdout("CHECKSUM=9999\n");
    0
}
"""

NEG_CORE_DRIFT_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void) {
    const char *t = getenv("OMP_NUM_THREADS");
    if (t && strcmp(t, "4") == 0) {
        printf("CORES=4\n");
    } else {
        printf("CORES=1\n");
    }
    return 0;
}
"""

NEG_CORE_DRIFT_ZED = r"""
PortCaps = [];

@foreign("c", "s1_getenv")
rt_getenv: (name: Utf8String) -> Utf8String | #lost;

main() -> int {
    t = rt_getenv("ZED_THREADS") else #lost -> "";
    out = if t == "4" { "CORES=4\n" } else { "CORES=1\n" };
    _ = writeStdout(out);
    0
}
"""

NEG_LEAK_RC86_C = r"""
#include <stdio.h>
int main(void) {
    printf("LEAK_TEST_OK=1\n");
    return 0;
}
"""

NEG_LEAK_RC86_ZED = r"""
PortCaps = [];

@foreign("c", "slab_alloc_raw")
local raw_slab_alloc: (nbytes: int, meta: int) -> int;

main() -> int {
    p = raw_slab_alloc(48, 0);
    _ = writeStdout("LEAK_TEST_OK=1\n");
    if p != 0 { 0 } else { 2 }
}
"""

NEG_LIBC_FFI_C = r"""
#include <stdio.h>
int main(void) {
    printf("LIBC_FFI=0\n");
    return 0;
}
"""

NEG_LIBC_FFI_ZED = r"""
PortCaps = [];

@foreign("c", "malloc")
c_malloc: (n: i64) -> i64 | #lost;

main() -> int {
    p = c_malloc(16) else #lost -> @sentinel 0;
    _ = writeStdout("LIBC_FFI=${p}\n");
    0
}
"""


def _make_core_run(
    cores: int,
    *,
    c_rc: int = 0,
    z_rc: int = 0,
    c_sha: str = "a" * 64,
    z_sha: str = "a" * 64,
    c_med: float = 10.0,
    z_med: float = 20.0,
    perceus_leak: bool = False,
) -> gate.CoreRunResult:
    ratio = round(z_med / c_med, 4) if c_med > 0 else None
    speedup = round(c_med / z_med, 4) if z_med > 0 else None
    return gate.CoreRunResult(
        cores=cores,
        runs=1,
        c_rc=c_rc,
        z_rc=z_rc,
        c_sha256=c_sha,
        z_sha256=z_sha,
        c_stdout_bytes=16,
        z_stdout_bytes=16,
        c_deterministic=True,
        z_deterministic=True,
        sha_match_vs_c=(c_rc == 0 and z_rc == 0 and c_sha == z_sha),
        perceus_leak=perceus_leak,
        rt_strict_violation=(z_rc == 87),
        c_samples_ms=[c_med],
        z_samples_ms=[z_med],
        c_median_ms=c_med,
        z_median_ms=z_med,
        c_min_ms=c_med,
        z_min_ms=z_med,
        ratio_z_over_c=ratio,
        speedup_c_over_z=speedup,
    )


class Test62iFull933BenchGate(unittest.TestCase):
    """End-to-end and negative-control test suite for the 933-benchmark pure-RT gate."""

    tmp_root: Path
    compiler: Path
    archive_compiler: Path
    rt_archive: Path
    rt_start: Path
    rt_meta: Dict[str, object]

    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp_root = Path(tempfile.mkdtemp(prefix="test_62i_full_933_gate_"))
        cls.compiler = gate.resolve_default_compiler()
        if not cls.compiler.is_file():
            raise unittest.SkipTest(f"Zed compiler not available: {cls.compiler}")
        cls.archive_compiler = gate.resolve_archive_compiler(None, cls.compiler)
        # Exercise the real stage_z20d auto-build path once and reuse the verified
        # libzed_rt_pure_full.a + z20a_start.o across the live test cases.
        cls.rt_archive, cls.rt_start, cls.rt_meta = gate.ensure_pure_rt_archive(
            REPO_ROOT,
            cls.archive_compiler,
            cls.tmp_root / "rt_build",
            rt_archive_arg=None,
            rt_start_arg=None,
            compile_jobs=min(8, shutil.os.cpu_count() or 1),
            quiet=True,
        )

    @classmethod
    def tearDownClass(cls) -> None:
        shutil.rmtree(cls.tmp_root, ignore_errors=True)

    def _run_gate_cli(self, extra_args: List[str]) -> subprocess.CompletedProcess[str]:
        cmd = [
            sys.executable,
            str(GATE_SCRIPT),
            "--compiler",
            str(self.compiler),
            "--rt-archive",
            str(self.rt_archive),
            "--rt-start",
            str(self.rt_start),
            "--quiet",
            *extra_args,
        ]
        return subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=360)

    def test_01_stage_z20d_auto_built_pure_rt_archive_integrity(self) -> None:
        self.assertTrue(self.rt_meta["auto_built_via_stage_z20d"])
        self.assertTrue(self.rt_archive.is_file())
        self.assertTrue(self.rt_start.is_file())
        self.assertEqual(self.rt_meta["duplicate_globals"], 0)
        self.assertEqual(self.rt_meta["unresolved_internal_undefs"], 0)
        self.assertEqual(self.rt_meta["forbidden_c_shim_libc_undefs"], 0)
        self.assertGreater(int(self.rt_meta["archive_bytes"]), 1_000_000)
        self.assertGreater(int(self.rt_meta["start_obj_bytes"]), 100)

    def test_02_discovery_exact_933_benchmarks_both_repos(self) -> None:
        if not ZED_BENCHMARKS_DIR.is_dir():
            self.skipTest(f"zed-benchmarks repo not found at {ZED_BENCHMARKS_DIR}")
        specs, counts = gate.discover_all_benchmarks(
            zed_impl_benchmarks_dir=REPO_ROOT / "benchmarks",
            zed_benchmarks_dir=ZED_BENCHMARKS_DIR,
        )
        self.assertEqual(counts["zed_impl"], 798)
        self.assertEqual(counts["zed_benchmarks_core_134"], 134)
        self.assertEqual(counts["zed_benchmarks_zedqlite"], 1)
        self.assertEqual(counts["zed_benchmarks_total"], 135)
        self.assertEqual(counts["combined_total"], 933)
        self.assertEqual(len(specs), 933)

        ids = [s.bench_id for s in specs]
        self.assertEqual(len(ids), len(set(ids)), "Duplicate bench_id found in 933 discovery")
        by_id = {s.bench_id: s for s in specs}

        zq = by_id["zed_benchmarks/zedqlite_vs_sqlite"]
        self.assertTrue(zq.needs_libzed)
        self.assertIn("-lsqlite3", zq.c_extra_flags)
        self.assertEqual(zq.c_args, ("--correctness",))
        self.assertEqual(zq.zed_args, ("--correctness",))

        http_ids = [i for i in ids if i.startswith("zed_benchmarks/http_arena/")]
        self.assertEqual(len(http_ids), 15)
        dsa_ids = [i for i in ids if i.startswith("zed_benchmarks/dsa_shootout/")]
        self.assertEqual(len(dsa_ids), 5)

        for spec in specs:
            for src in (*spec.c_srcs, *spec.zed_srcs):
                self.assertTrue(src.is_file(), f"Missing source for {spec.bench_id}: {src}")

    def test_03_live_limit_3_smoke_1248_cores_pure_rt_pass(self) -> None:
        out_json = self.tmp_root / "smoke3.json"
        out_md = self.tmp_root / "smoke3.md"
        extra = [
            "--cores",
            "1,2,4,8",
            "--runs",
            "1",
            "--limit",
            "3",
            "--out-json",
            str(out_json),
            "--out-md",
            str(out_md),
        ]
        if ZED_BENCHMARKS_DIR.is_dir():
            extra.extend(["--zed-benchmarks-dir", str(ZED_BENCHMARKS_DIR)])
        else:
            extra.extend(["--suite", "zed-impl"])

        proc = self._run_gate_cli(extra)
        self.assertEqual(
            proc.returncode,
            0,
            f"Expected rc=0 on --limit 3 smoke run, got {proc.returncode}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        self.assertTrue(out_json.is_file())
        self.assertTrue(out_md.is_file())

        report = json.loads(out_json.read_text(encoding="utf-8"))
        self.assertTrue(report["gate_pass"])
        self.assertEqual(report["exit_code"], 0)
        if ZED_BENCHMARKS_DIR.is_dir():
            self.assertEqual(report["discovered_counts"]["combined_total"], 933)
        self.assertEqual(report["summary"]["selected_total"], 3)
        self.assertEqual(report["summary"]["passed_total"], 3)
        self.assertEqual(report["summary"]["failed_total"], 0)
        self.assertEqual(report["summary"]["total_perceus_leaks"], 0)
        self.assertTrue(report["summary"]["all_linked_elfs_clean_0_needed_0_interp_0_undef"])

        for b in report["benchmarks"]:
            self.assertEqual(b["status"], "PASS", f"Smoke bench failed: {b}")
            self.assertTrue(b["bit_identical_vs_c"])
            self.assertTrue(b["bit_identical_across_cores"])
            self.assertEqual(b["perceus_leaks"], 0)
            self.assertGreaterEqual(len(b["elf_audits"]), 1)
            for audit in b["elf_audits"]:
                self.assertTrue(audit["ok"])
                self.assertEqual(audit["needed_count"], 0)
                self.assertEqual(audit["pt_interp_count"], 0)
                self.assertEqual(audit["pt_dynamic_count"], 0)
                self.assertEqual(audit["undef_count"], 0)
                self.assertEqual(audit["forbidden_sym_count"], 0)

            shas = []
            for k in ("1", "2", "4", "8"):
                cr = b["cores"][k]
                self.assertEqual(cr["c_rc"], 0)
                self.assertEqual(cr["z_rc"], 0)
                self.assertEqual(cr["c_sha256"], cr["z_sha256"])
                self.assertGreater(cr["ratio_z_over_c"], 0.0)
                shas.append(cr["z_sha256"])
            self.assertEqual(len(set(shas)), 1, f"Core SHA drift in {b['bench_id']}: {shas}")

        ov = report["runtime_ratio_summary"]["overall"]
        for k in ("1", "2", "4", "8"):
            self.assertEqual(ov[k]["count"], 3)
            self.assertGreater(ov[k]["geomean_z_over_c"], 0.0)
            self.assertGreater(ov[k]["median_z_over_c"], 0.0)

        md = out_md.read_text(encoding="utf-8")
        self.assertIn("`PASS`", md)
        self.assertIn("0 NEEDED", md)
        self.assertIn("Geomean", md)
        self.assertIn("Median", md)

    def test_04_live_zed_benchmarks_suite_smoke_1248_cores(self) -> None:
        if not ZED_BENCHMARKS_DIR.is_dir():
            self.skipTest(f"zed-benchmarks repo not found at {ZED_BENCHMARKS_DIR}")
        out_json = self.tmp_root / "zb_smoke2.json"
        proc = self._run_gate_cli(
            [
                "--suite",
                "zed-benchmarks",
                "--zed-benchmarks-dir",
                str(ZED_BENCHMARKS_DIR),
                "--cores",
                "1,2,4,8",
                "--runs",
                "1",
                "--limit",
                "2",
                "--out-json",
                str(out_json),
            ]
        )
        self.assertEqual(
            proc.returncode,
            0,
            f"zed-benchmarks smoke failed rc={proc.returncode}\n{proc.stdout}\n{proc.stderr}",
        )
        report = json.loads(out_json.read_text(encoding="utf-8"))
        self.assertTrue(report["gate_pass"])
        self.assertEqual(report["discovered_counts"]["zed_benchmarks_total"], 135)
        self.assertEqual(report["summary"]["passed_total"], 2)
        self.assertEqual(report["summary"]["total_perceus_leaks"], 0)
        self.assertTrue(report["summary"]["all_linked_elfs_clean_0_needed_0_interp_0_undef"])

    def test_05_negative_control_corrupted_sha256_mismatch_fails_closed(self) -> None:
        neg_dir = self.tmp_root / "neg_sha_suite"
        pair_dir = neg_dir / "c_vs_zed" / "neg_sha_mismatch"
        pair_dir.mkdir(parents=True, exist_ok=True)
        (pair_dir / "neg_sha_mismatch.c").write_text(NEG_SHA_MISMATCH_C, encoding="utf-8")
        (pair_dir / "neg_sha_mismatch.zed").write_text(NEG_SHA_MISMATCH_ZED, encoding="utf-8")

        out_json = self.tmp_root / "neg_sha.json"
        out_md = self.tmp_root / "neg_sha.md"
        proc = self._run_gate_cli(
            [
                "--suite",
                "zed-impl",
                "--zed-impl-benchmarks-dir",
                str(neg_dir),
                "--cores",
                "1,2,4,8",
                "--runs",
                "1",
                "--out-json",
                str(out_json),
                "--out-md",
                str(out_md),
            ]
        )
        self.assertEqual(
            proc.returncode,
            1,
            f"Corrupted SHA-256 mismatch MUST fail closed with rc=1, got {proc.returncode}",
        )
        report = json.loads(out_json.read_text(encoding="utf-8"))
        self.assertFalse(report["gate_pass"])
        self.assertEqual(report["exit_code"], 1)
        self.assertEqual(report["summary"]["sha_mismatch_vs_c_count"], 1)
        self.assertEqual(report["summary"]["passed_total"], 0)
        self.assertEqual(report["summary"]["failed_total"], 1)

        b = report["benchmarks"][0]
        self.assertEqual(b["status"], "SHA_MISMATCH_VS_C")
        self.assertFalse(b["bit_identical_vs_c"])
        self.assertEqual(b["perceus_leaks"], 0)
        for k in ("1", "2", "4", "8"):
            self.assertNotEqual(b["cores"][k]["c_sha256"], b["cores"][k]["z_sha256"])

        # Also verify direct classifier rejection on a corrupted single-core SHA digest.
        corrupted = {
            1: _make_core_run(1, c_sha="1" * 64, z_sha="1" * 64),
            2: _make_core_run(2, c_sha="1" * 64, z_sha="1" * 64),
            4: _make_core_run(4, c_sha="1" * 64, z_sha="f" * 64),
            8: _make_core_run(8, c_sha="1" * 64, z_sha="1" * 64),
        }
        status, passed, bit_vs_c, *_ = gate.classify_benchmark_runs(corrupted, [1, 2, 4, 8])
        self.assertEqual(status, "SHA_MISMATCH_VS_C")
        self.assertFalse(passed)
        self.assertFalse(bit_vs_c)

    def test_06_negative_control_core1_vs_core4_drift_fails_closed(self) -> None:
        neg_dir = self.tmp_root / "neg_drift_suite"
        pair_dir = neg_dir / "c_vs_zed" / "neg_core_drift"
        pair_dir.mkdir(parents=True, exist_ok=True)
        (pair_dir / "neg_core_drift.c").write_text(NEG_CORE_DRIFT_C, encoding="utf-8")
        (pair_dir / "neg_core_drift.zed").write_text(NEG_CORE_DRIFT_ZED, encoding="utf-8")

        out_json = self.tmp_root / "neg_drift.json"
        proc = self._run_gate_cli(
            [
                "--suite",
                "zed-impl",
                "--zed-impl-benchmarks-dir",
                str(neg_dir),
                "--cores",
                "1,2,4,8",
                "--runs",
                "1",
                "--out-json",
                str(out_json),
            ]
        )
        self.assertEqual(
            proc.returncode,
            1,
            f"Core-1 != Core-4 drift MUST fail closed with rc=1, got {proc.returncode}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        report = json.loads(out_json.read_text(encoding="utf-8"))
        self.assertFalse(report["gate_pass"])
        self.assertEqual(report["summary"]["core_drift_zed_count"], 1)
        self.assertEqual(report["summary"]["passed_total"], 0)

        b = report["benchmarks"][0]
        self.assertEqual(b["status"], "CORE_DRIFT_ZED")
        self.assertTrue(
            b["bit_identical_vs_c"],
            "Both C and Zed match at each k so this isolates cross-core drift detection",
        )
        self.assertFalse(b["bit_identical_across_cores"])
        self.assertEqual(b["perceus_leaks"], 0)
        self.assertNotEqual(b["cores"]["1"]["z_sha256"], b["cores"]["4"]["z_sha256"])

        # Also verify direct classifier rejection of C-only core-4 drift and Zed-only core-4 drift.
        drift_runs = {
            1: _make_core_run(1, c_sha="a" * 64, z_sha="a" * 64),
            2: _make_core_run(2, c_sha="a" * 64, z_sha="a" * 64),
            4: _make_core_run(4, c_sha="b" * 64, z_sha="b" * 64),
            8: _make_core_run(8, c_sha="a" * 64, z_sha="a" * 64),
        }
        status, passed, _, z_across, c_across, *_ = gate.classify_benchmark_runs(
            drift_runs, [1, 2, 4, 8]
        )
        self.assertEqual(status, "CORE_DRIFT_ZED")
        self.assertFalse(passed)
        self.assertFalse(z_across)
        self.assertFalse(c_across)

    def test_07_negative_control_perceus_leak_rc86_fails_closed(self) -> None:
        neg_dir = self.tmp_root / "neg_leak_suite"
        pair_dir = neg_dir / "c_vs_zed" / "neg_leak_rc86"
        pair_dir.mkdir(parents=True, exist_ok=True)
        (pair_dir / "neg_leak_rc86.c").write_text(NEG_LEAK_RC86_C, encoding="utf-8")
        (pair_dir / "neg_leak_rc86.zed").write_text(NEG_LEAK_RC86_ZED, encoding="utf-8")

        out_json = self.tmp_root / "neg_leak.json"
        proc = self._run_gate_cli(
            [
                "--suite",
                "zed-impl",
                "--zed-impl-benchmarks-dir",
                str(neg_dir),
                "--cores",
                "1,2,4,8",
                "--runs",
                "1",
                "--out-json",
                str(out_json),
            ]
        )
        self.assertEqual(
            proc.returncode,
            1,
            f"Perceus leak rc=86 MUST fail closed with rc=1, got {proc.returncode}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        report = json.loads(out_json.read_text(encoding="utf-8"))
        self.assertFalse(report["gate_pass"])
        self.assertEqual(report["summary"]["perceus_leak_benchmark_count"], 1)
        self.assertEqual(report["summary"]["total_perceus_leaks"], 4)
        self.assertEqual(report["summary"]["passed_total"], 0)

        b = report["benchmarks"][0]
        self.assertEqual(b["status"], "Z_LEAK_RC86")
        self.assertEqual(b["perceus_leaks"], 4)
        for k in ("1", "2", "4", "8"):
            self.assertEqual(b["cores"][k]["c_rc"], 0)
            self.assertEqual(b["cores"][k]["z_rc"], 86)
            self.assertTrue(b["cores"][k]["perceus_leak"])

    def test_08_negative_control_pure_rt_rejects_libc_ffi_and_dynamic_elf(self) -> None:
        # Sub-case A: `@foreign("c", "malloc")` MUST fail pure-RT link (ZERO C shim/gcc fallback).
        neg_dir = self.tmp_root / "neg_ffi_suite"
        pair_dir = neg_dir / "c_vs_zed" / "neg_libc_ffi"
        pair_dir.mkdir(parents=True, exist_ok=True)
        (pair_dir / "neg_libc_ffi.c").write_text(NEG_LIBC_FFI_C, encoding="utf-8")
        (pair_dir / "neg_libc_ffi.zed").write_text(NEG_LIBC_FFI_ZED, encoding="utf-8")

        out_json = self.tmp_root / "neg_ffi.json"
        proc = self._run_gate_cli(
            [
                "--suite",
                "zed-impl",
                "--zed-impl-benchmarks-dir",
                str(neg_dir),
                "--cores",
                "1,2,4,8",
                "--runs",
                "1",
                "--out-json",
                str(out_json),
            ]
        )
        self.assertEqual(proc.returncode, 1)
        report = json.loads(out_json.read_text(encoding="utf-8"))
        self.assertFalse(report["gate_pass"])
        self.assertEqual(report["summary"]["z_pure_rt_link_failures"], 1)
        self.assertEqual(report["benchmarks"][0]["status"], "Z_LINK_FAIL")

        # Sub-case B: `audit_pure_rt_elf` rejects any dynamically-linked ELF (NEEDED > 0, PT_INTERP > 0).
        dyn_bin = self.tmp_root / "dyn_c_bin"
        c_art = gate.compile_c_artifact(
            "gcc",
            (pair_dir / "neg_libc_ffi.c",),
            (),
            dyn_bin,
            timeout=30.0,
        )
        self.assertTrue(c_art.ok and c_art.binary is not None)
        audit = gate.audit_pure_rt_elf(dyn_bin)
        self.assertFalse(audit.ok)
        self.assertGreater(audit.needed_count, 0)
        self.assertGreater(audit.pt_interp_count, 0)
        self.assertIn("NEEDED=", audit.error or "")
        self.assertIn("PT_INTERP=", audit.error or "")

    def test_09_runtime_ratio_geomean_and_median_math(self) -> None:
        cores = [1, 2, 4, 8]
        # Two passing benchmarks with ratios (1.0, 4.0) at k=1 -> geomean=2.0, median=2.5
        # and ratios (0.5, 2.0) at k=8 -> geomean=1.0, median=1.25; plus 1 failing excluded.
        def make_res(bid: str, passed: bool, z_over_c: Dict[int, float]) -> gate.BenchmarkResult:
            cmap = {
                k: _make_core_run(k, c_med=10.0, z_med=10.0 * z_over_c[k])
                for k in cores
            }
            return gate.BenchmarkResult(
                bench_id=bid,
                display_name=bid,
                repo="zed_impl",
                suite="zed_impl_798",
                c_srcs=["a.c"],
                zed_srcs=["a.zed"],
                c_args=[],
                zed_args=[],
                c_build_ok=True,
                c_omp=False,
                c_pthread=False,
                c_compile_ms=1.0,
                z_emit_ok=True,
                z_pure_link_ok=True,
                z_elf_audit_ok=True,
                z_compile_ms=1.0,
                elf_audits=[],
                status="PASS" if passed else "SHA_MISMATCH_VS_C",
                passed=passed,
                bit_identical_vs_c=passed,
                bit_identical_across_cores=passed,
                c_identical_across_cores=True,
                perceus_leaks=0,
                rt_strict_violations=0,
                cores=cmap,
            )

        res_list = [
            make_res("b1", True, {1: 1.0, 2: 1.0, 4: 1.0, 8: 0.5}),
            make_res("b2", True, {1: 4.0, 2: 9.0, 4: 4.0, 8: 2.0}),
            make_res("b3_fail", False, {1: 999.0, 2: 999.0, 4: 999.0, 8: 999.0}),
        ]
        summary = gate.compute_runtime_ratio_summary(res_list, cores)
        self.assertEqual(summary["1"]["count"], 2)
        self.assertAlmostEqual(summary["1"]["geomean_z_over_c"], 2.0, places=4)
        self.assertAlmostEqual(summary["1"]["median_z_over_c"], 2.5, places=4)
        self.assertAlmostEqual(summary["2"]["geomean_z_over_c"], 3.0, places=4)
        self.assertAlmostEqual(summary["8"]["geomean_z_over_c"], 1.0, places=4)
        self.assertAlmostEqual(summary["8"]["median_z_over_c"], 1.25, places=4)
        self.assertEqual(summary["8"]["zed_faster_than_c_count"], 1)
        self.assertFalse(math.isnan(summary["4"]["geomean_z_over_c"]))


if __name__ == "__main__":
    unittest.main()
