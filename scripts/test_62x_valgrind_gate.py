#!/usr/bin/env python3
"""Test Suite for Pre-v0.9.1 Valgrind Complex Benchmarks Gate (`agy62x`).

Covers:
  1. Unit tests for CLI argument parsing, benchmark battery coverage, Valgrind Memcheck log
     parsing (clean, definite/indirect/possible leaks, invalid reads, fail-closed truncated logs),
     and Markdown/JSON report rendering.
  2. Live fail-closed negative control under real `/usr/bin/valgrind` (deliberate OOB read + leak
     MUST exit `rc=99` with `errors >= 2` and `definitely_lost >= 64`).
  3. Live end-to-end `--subset smoke --mode both` run on `/tmp/s1_v25` under real
     `/usr/bin/valgrind` (6 diverse benchmarks including the 5-level nested collection workload
     across both legacy glibc-malloc and pure-Zed static binaries -> `0` errors, `0` leaks, `rc=0`).
"""

from __future__ import annotations

import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import run_v091_valgrind_benchmarks_gate as vg_gate  # noqa: E402


CLEAN_VG_LOG = """\
==12345== Memcheck, a memory error detector
==12345== HEAP SUMMARY:
==12345==     in use at exit: 0 bytes in 0 blocks
==12345==   total heap usage: 42 allocs, 42 frees, 18,432 bytes allocated
==12345==
==12345== All heap blocks were freed -- no leaks are possible
==12345==
==12345== ERROR SUMMARY: 0 errors from 0 contexts (suppressed: 0 from 0)
"""

LEAK_VG_LOG = """\
==22222== Memcheck, a memory error detector
==22222== Invalid read of size 1
==22222==    at 0x401155: main (neg_ctrl.c:6)
==22222== HEAP SUMMARY:
==22222==     in use at exit: 64 bytes in 1 blocks
==22222==   total heap usage: 2 allocs, 1 frees, 1,088 bytes allocated
==22222== LEAK SUMMARY:
==22222==    definitely lost: 64 bytes in 1 blocks
==22222==    indirectly lost: 16 bytes in 1 blocks
==22222==      possibly lost: 0 bytes in 0 blocks
==22222==    still reachable: 0 bytes in 0 blocks
==22222== ERROR SUMMARY: 2 errors from 2 contexts (suppressed: 0 from 0)
"""

POSSIBLE_LEAK_VG_LOG = """\
==33333== LEAK SUMMARY:
==33333==    definitely lost: 0 bytes in 0 blocks
==33333==    indirectly lost: 0 bytes in 0 blocks
==33333==      possibly lost: 128 bytes in 2 blocks
==33333== ERROR SUMMARY: 1 errors from 1 contexts (suppressed: 0 from 0)
"""


class TestValgrindGateUnit(unittest.TestCase):
    """Unit tests for CLI args, curated battery, Valgrind log parsing, and report rendering."""

    def test_gate_script_line_and_column_budget(self) -> None:
        src = (SCRIPTS_DIR / "run_v091_valgrind_benchmarks_gate.py").read_text(encoding="utf-8")
        lines = src.splitlines()
        self.assertLessEqual(len(lines), 500, f"gate script exceeded 500 lines: {len(lines)}")
        over = [(i + 1, len(line)) for i, line in enumerate(lines) if len(line) > 110]
        self.assertEqual(over, [], f"gate script has lines > 110 cols: {over}")

    def test_cli_arg_parser_defaults_and_overrides(self) -> None:
        parser = vg_gate.build_arg_parser()
        d = parser.parse_args([])
        self.assertEqual(d.mode, "pure")
        self.assertEqual(d.subset, "full")
        self.assertEqual(d.timeout, 120.0)
        self.assertFalse(d.self_check)

        c = parser.parse_args([
            "--compiler", "/tmp/s1_v25",
            "--mode", "legacy",
            "--pure-archive", "/tmp/a.a",
            "--start-obj", "/tmp/s.o",
            "--benchmarks-root", "/tmp/b1",
            "--external-benchmarks-root", "/tmp/b2",
            "--subset", "smoke",
            "--report-json", "/tmp/r.json",
            "--report-md", "/tmp/r.md",
            "--timeout", "45.5",
            "--self-check",
        ])
        self.assertEqual(c.compiler, "/tmp/s1_v25")
        self.assertEqual(c.mode, "legacy")
        self.assertEqual(c.pure_archive, "/tmp/a.a")
        self.assertEqual(c.start_obj, "/tmp/s.o")
        self.assertEqual(c.benchmarks_root, "/tmp/b1")
        self.assertEqual(c.external_benchmarks_root, "/tmp/b2")
        self.assertEqual(c.subset, "smoke")
        self.assertEqual(c.report_json, "/tmp/r.json")
        self.assertEqual(c.report_md, "/tmp/r.md")
        self.assertEqual(c.timeout, 45.5)
        self.assertTrue(c.self_check)

        with self.assertRaises(SystemExit):
            parser.parse_args(["--mode", "invalid_mode"])
        with self.assertRaises(SystemExit):
            parser.parse_args(["--subset", "bogus"])

    def test_benchmark_battery_diversity_and_smoke_coverage(self) -> None:
        battery = vg_gate.build_benchmark_battery()
        self.assertGreaterEqual(len(battery), 16)
        ids = [b.bench_id for b in battery]
        self.assertEqual(len(ids), len(set(ids)), "duplicate benchmark IDs in battery")
        kinds = {b.source_kind for b in battery}
        self.assertEqual(kinds, {"inline", "impl", "external"})
        domains = {b.domain for b in battery}
        for req in (
            "nested_coll", "numeric_math", "json_csv_regex",
            "graph_sort_tree", "comp_crypto", "ecs_nbody_sql", "parallel_mt",
        ):
            self.assertIn(req, domains)
        smoke = [b for b in battery if b.smoke]
        self.assertGreaterEqual(len(smoke), 5)
        self.assertIn("inline_nested_5level_cow", {b.bench_id for b in smoke})

    def test_parse_valgrind_log_clean_and_error_cases(self) -> None:
        ok = vg_gate.parse_valgrind_log(CLEAN_VG_LOG)
        self.assertTrue(ok["summary_found"])
        self.assertTrue(ok["clean"])
        self.assertTrue(ok["all_freed_banner"])
        self.assertEqual(ok["error_count"], 0)
        self.assertEqual(ok["heap_allocs"], 42)
        self.assertEqual(ok["heap_frees"], 42)
        self.assertEqual(ok["heap_bytes"], 18432)

        bad = vg_gate.parse_valgrind_log(LEAK_VG_LOG)
        self.assertTrue(bad["summary_found"])
        self.assertFalse(bad["clean"])
        self.assertEqual(bad["error_count"], 2)
        self.assertEqual(bad["definitely_lost_bytes"], 64)
        self.assertEqual(bad["indirectly_lost_bytes"], 16)

        pos = vg_gate.parse_valgrind_log(POSSIBLE_LEAK_VG_LOG)
        self.assertFalse(pos["clean"])
        self.assertEqual(pos["possibly_lost_bytes"], 128)

        trunc = vg_gate.parse_valgrind_log("==999== Memcheck interrupted before summary\n")
        self.assertFalse(trunc["summary_found"])
        self.assertFalse(trunc["clean"])
        self.assertEqual(trunc["error_count"], -1)

    def test_render_markdown_includes_traces_on_failure(self) -> None:
        rep = {
            "timestamp_utc": "2026-12-28T00:00:00+00:00",
            "valgrind_version": "valgrind-3.28.1",
            "compiler": "/tmp/s1_v25",
            "mode": "both",
            "subset": "smoke",
            "gate_passed": False,
            "negative_control": {"passed": True, "rc": 99, "error_count": 2, "definitely_lost_bytes": 64},
            "summary": {
                "unique_benchmarks": 1, "runs_total": 1, "runs_passed": 0, "runs_failed": 1,
                "total_vg_errors": 1, "total_leaked_bytes": 64,
            },
            "results": [{
                "bench_id": "bad_case", "domain": "nested_coll", "mode": "legacy",
                "passed": False, "rc": 99, "elapsed_ms": 12.3, "stdout_preview": "oops",
                "valgrind": {"error_count": 1, "definitely_lost_bytes": 64,
                             "indirectly_lost_bytes": 0, "possibly_lost_bytes": 0},
                "error": "rc=99 vg_err=1 lost=64B",
                "valgrind_excerpt": "==1== Invalid read of size 8\n==1==    at 0x1234: boom",
            }],
        }
        md = vg_gate.render_markdown(rep)
        self.assertIn("**FAIL**", md)
        self.assertIn("bad_case", md)
        self.assertIn("Invalid read of size 8", md)


class TestValgrindGateLive(unittest.TestCase):
    """Live tests against real `/usr/bin/valgrind` and `/tmp/s1_v25`."""

    def test_live_negative_control_catches_invalid_read_and_leak(self) -> None:
        vg_bin = shutil.which("valgrind") or "/usr/bin/valgrind"
        cc_bin = shutil.which("gcc") or shutil.which("cc")
        self.assertTrue(Path(vg_bin).is_file(), f"valgrind missing at {vg_bin}")
        self.assertIsNotNone(cc_bin, "gcc/cc missing")
        work_dir = Path(tempfile.mkdtemp(prefix="zed_t62x_neg_"))
        try:
            nc = vg_gate.run_negative_control(vg_bin, str(cc_bin), work_dir, timeout=60.0)
            self.assertTrue(nc["passed"], f"negative control did not trigger rc=99: {nc}")
            self.assertEqual(nc["rc"], 99)
            self.assertGreaterEqual(nc["error_count"], 2)
            self.assertGreaterEqual(nc["definitely_lost_bytes"], 64)
        finally:
            shutil.rmtree(work_dir, ignore_errors=True)

    def test_live_smoke_subset_both_modes_zero_errors_zero_leaks(self) -> None:
        compiler = os.environ.get("ZEDC", "/tmp/s1_v25")
        self.assertTrue(Path(compiler).is_file(), f"compiler missing: {compiler}")
        work_dir = Path(tempfile.mkdtemp(prefix="zed_t62x_smoke_"))
        try:
            rep_json = work_dir / "smoke_report.json"
            rep_md = work_dir / "smoke_report.md"
            rc = vg_gate.main([
                "--compiler", compiler,
                "--mode", "both",
                "--subset", "smoke",
                "--report-json", str(rep_json),
                "--report-md", str(rep_md),
                "--timeout", "120",
            ])
            self.assertTrue(rep_json.is_file(), "JSON report was not written")
            self.assertTrue(rep_md.is_file(), "Markdown report was not written")
            report = json.loads(rep_json.read_text(encoding="utf-8"))
            md_text = rep_md.read_text(encoding="utf-8")
            self.assertIn("Valgrind Complex Benchmarks Gate", md_text)
            if rc != 0:
                fails = [r for r in report["results"] if not r["passed"]]
                detail = "\n".join(
                    f"FAIL {f['bench_id']} ({f['mode']}): {f.get('error')}\n{f.get('valgrind_excerpt', '')}"
                    for f in fails
                )
                self.fail(f"smoke Valgrind gate returned rc={rc}:\n{detail}")
            self.assertTrue(report["gate_passed"])
            self.assertTrue(report["negative_control"]["passed"])
            self.assertEqual(report["negative_control"]["rc"], 99)
            s = report["summary"]
            self.assertGreaterEqual(s["unique_benchmarks"], 5)
            self.assertEqual(s["runs_failed"], 0)
            self.assertEqual(s["total_vg_errors"], 0)
            self.assertEqual(s["total_leaked_bytes"], 0)
            nested_runs = [
                r for r in report["results"] if r["bench_id"] == "inline_nested_5level_cow"
            ]
            expected_modes = {"legacy", "pure"} if vg_gate.has_legacy_shims() else {"pure"}
            self.assertEqual({r["mode"] for r in nested_runs}, expected_modes)
            for r in report["results"]:
                self.assertTrue(r["passed"], f"benchmark failed: {r}")
                self.assertEqual(r["rc"], 0)
                self.assertGreater(r["stdout_bytes"], 0)
                self.assertTrue(r["valgrind"]["clean"])
                self.assertEqual(r["valgrind"]["error_count"], 0)
        finally:
            shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
