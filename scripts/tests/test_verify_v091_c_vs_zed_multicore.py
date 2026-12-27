#!/usr/bin/env python3
"""Unit and end-to-end tests for scripts/verify_v091_c_vs_zed_multicore.py."""

from __future__ import annotations

import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import verify_v091_c_vs_zed_multicore as harness  # noqa: E402


def _find_working_real_compiler() -> Path | None:
    """Locate a runnable real Zed compiler binary for live end-to-end testing."""
    candidates: list[Path] = []
    env_c = os.environ.get("ZEDC") or os.environ.get("STAGE2")
    if env_c:
        candidates.append(Path(env_c))
    which_zedc = shutil.which("zedc")
    if which_zedc:
        candidates.append(Path(which_zedc))
    # Check workspace-local and standard bootstrap locations
    for p in (
        Path("/working_dir/stage2_latest"),
        Path("/tmp/stage2_latest"),
    ):
        candidates.append(p)
    # Also check any private sandbox stage2_latest if running in a nested workspace
    wd = Path("/working_dir")
    if wd.is_dir():
        for child in sorted(wd.glob("c_*/stage2_latest")):
            candidates.append(child)

    for cand in candidates:
        if not (cand.is_file() and os.access(cand, os.X_OK)):
            continue
        try:
            proc = subprocess.run([str(cand), "--version"], capture_output=True, timeout=5)
            if proc.returncode == 0:
                return cand
        except (OSError, subprocess.TimeoutExpired):
            continue
    return None


def _make_fake_zed_compiler(tmp_dir: Path, fail_compile: bool = False) -> Path:
    """Create a hermetic synthetic Zed compiler that compiles C-syntax `.zed` files via `cc`."""
    script = tmp_dir / "fake_zedc.sh"
    if fail_compile:
        body = """#!/usr/bin/env bash
set -euo pipefail
if [ "${1:-}" = "build" ] && [ "${2:-}" = "-o" ]; then
    src="${4:-}"
    if [[ "$src" == *_emit_probe.zed ]]; then
        cc -x c -O2 -o "$3" - <<'EOF'
int main(void) { return 0; }
EOF
        exit 0
    fi
fi
echo "synthetic zed compiler error: forced failure" >&2
exit 1
"""
    else:
        body = """#!/usr/bin/env bash
set -euo pipefail
if [ "${1:-}" = "build" ] && [ "${2:-}" = "-o" ]; then
    out="$3"
    src="$4"
    if [[ "$src" == *_emit_probe.zed ]]; then
        cc -x c -O2 -o "$out" - <<'EOF'
int main(void) { return 0; }
EOF
        exit 0
    fi
    cc -x c -O3 -ffp-contract=off "$src" -o "$out" -lm -lpthread
    exit 0
fi
exit 2
"""
    script.write_text(body, encoding="utf-8")
    script.chmod(script.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return script


class TestVerifyV091CVsZedMulticore(unittest.TestCase):
    def test_discovery_on_real_benchmarks(self) -> None:
        bench_dir = REPO_ROOT / "benchmarks"
        pairs = harness.discover_benchmarks([bench_dir])
        self.assertGreater(len(pairs), 0, "Expected non-empty C-vs-Zed benchmark discovery")
        names = {p.name for p in pairs}
        self.assertIn("c_vs_zed/algorithms/astar_jps", names)
        self.assertIn("c_vs_zed/chess/chess", names)
        self.assertIn("c_vs_zed/nn_train/gemm", names)
        # Helper C entry files must never be discovered as standalone benchmarks
        for p in pairs:
            self.assertNotEqual(p.c_src.name, "zed_entry.c")
            self.assertTrue(p.c_src.is_file())
            self.assertTrue(p.zed_src.is_file())

    def test_discovery_subdir_layouts_and_extra_bench_dir(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zed_disc_") as tmp:
            root = Path(tmp)
            # Layout 1: c/ + zed/
            (root / "sub_cz" / "c").mkdir(parents=True)
            (root / "sub_cz" / "zed").mkdir(parents=True)
            (root / "sub_cz" / "c" / "main.c").write_text("int main(void){return 0;}\n", encoding="utf-8")
            (root / "sub_cz" / "zed" / "main.zed").write_text("fn main() -> i32 { 0 }\n", encoding="utf-8")

            # Layout 2: ref/ + zed/
            (root / "sub_refz" / "ref").mkdir(parents=True)
            (root / "sub_refz" / "zed").mkdir(parents=True)
            (root / "sub_refz" / "ref" / "kernel.c").write_text("int main(void){return 0;}\n", encoding="utf-8")
            (root / "sub_refz" / "zed" / "kernel.zed").write_text("fn main() -> i32 { 0 }\n", encoding="utf-8")

            # Layout 3: ref/ + root .zed
            (root / "sub_ref_root" / "ref").mkdir(parents=True)
            (root / "sub_ref_root" / "ref" / "fft.c").write_text("int main(void){return 0;}\n", encoding="utf-8")
            (root / "sub_ref_root" / "fft.zed").write_text("fn main() -> i32 { 0 }\n", encoding="utf-8")

            pairs = harness.discover_benchmarks([root])
            names = {p.name for p in pairs}
            self.assertEqual(len(pairs), 3)
            self.assertIn("sub_cz", names)
            self.assertIn("sub_refz", names)
            self.assertIn("sub_ref_root/fft", names)

            filtered = harness.discover_benchmarks([root], name_filter=r"fft|sub_cz", limit=1)
            self.assertEqual(len(filtered), 1)

    def test_openmp_detection(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zed_omp_") as tmp:
            p_omp = Path(tmp) / "with_omp.c"
            p_omp.write_text("#include <omp.h>\nint main(void){return 0;}\n", encoding="utf-8")
            p_prag = Path(tmp) / "with_pragma.c"
            p_prag.write_text("#pragma omp parallel\nint main(void){return 0;}\n", encoding="utf-8")
            p_plain = Path(tmp) / "plain.c"
            p_plain.write_text("#include <stdio.h>\nint main(void){return 0;}\n", encoding="utf-8")
            self.assertTrue(harness.detect_openmp(p_omp))
            self.assertTrue(harness.detect_openmp(p_prag))
            self.assertFalse(harness.detect_openmp(p_plain))

    def test_synthetic_bit_identical_pass_across_1_2_4_8_cores(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zed_pass_") as tmp:
            t = Path(tmp)
            bench_root = t / "benches"
            (bench_root / "det_sum").mkdir(parents=True)
            code = """#include <stdio.h>
#include <stdlib.h>
int main(void) {
    const char *z_live = getenv("ZED_S1_VERIFY_LIVE_ZERO");
    const char *z_strict = getenv("ZED_RT_STRICT");
    const char *omp_t = getenv("OMP_NUM_THREADS");
    const char *zed_t = getenv("ZED_THREADS");
    if (!z_live || !z_strict || !omp_t || !zed_t) return 99;
    long long acc = 0;
    for (int i = 1; i <= 10000; i++) acc += (long long)i * i;
    printf("CHECKSUM=%lld\\n", acc);
    return 0;
}
"""
            (bench_root / "det_sum" / "det_sum.c").write_text(code, encoding="utf-8")
            (bench_root / "det_sum" / "det_sum.zed").write_text(code, encoding="utf-8")

            fake_compiler = _make_fake_zed_compiler(t)
            json_out = t / "out.json"
            md_out = t / "out.md"

            rc = harness.main(
                [
                    "--compiler",
                    str(fake_compiler),
                    "--bench-dir",
                    str(bench_root),
                    "--cores",
                    "1,2,4,8",
                    "--sweep-all-cores",
                    "--runs",
                    "2",
                    "--json-out",
                    str(json_out),
                    "--md-out",
                    str(md_out),
                ]
            )
            self.assertEqual(rc, 0)
            payload = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(payload["total"], 1)
            self.assertEqual(payload["passed"], 1)
            self.assertEqual(payload["failed"], 0)
            b = payload["benchmarks"][0]
            self.assertTrue(b["bit_identical"])
            self.assertEqual(b["status"], "PASS")
            for k in ("1", "2", "4", "8"):
                self.assertEqual(b["sha256"]["c"][k], b["sha256"]["zed"][k])
                self.assertIsNotNone(b["ratios_zed_over_c"][k])
            self.assertEqual(len(set(b["sha256"]["zed"].values())), 1)
            md_text = md_out.read_text(encoding="utf-8")
            self.assertIn("det_sum", md_text)
            self.assertIn("PASS", md_text)

    def test_real_c_vs_zed_pair_end_to_end(self) -> None:
        real_compiler = _find_working_real_compiler()
        if real_compiler is None:
            self.skipTest("No runnable real stage2/zedc compiler found in environment")
        with tempfile.TemporaryDirectory(prefix="zed_real_") as tmp:
            t = Path(tmp)
            json_out = t / "real.json"
            md_out = t / "real.md"
            rc = harness.main(
                [
                    "--compiler",
                    str(real_compiler),
                    "--filter",
                    r"^c_vs_zed/algorithms/astar_jps$",
                    "--cores",
                    "1,2,4,8",
                    "--sweep-all-cores",
                    "--runs",
                    "2",
                    "--timeout",
                    "15",
                    "--json-out",
                    str(json_out),
                    "--md-out",
                    str(md_out),
                ]
            )
            self.assertEqual(rc, 0)
            payload = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(payload["total"], 1)
            self.assertEqual(payload["passed"], 1)
            self.assertEqual(payload["failed"], 0)
            b = payload["benchmarks"][0]
            self.assertTrue(b["bit_identical"])
            self.assertEqual(set(b["sha256"]["zed"].keys()), {"1", "2", "4", "8"})
            self.assertEqual(len(set(b["sha256"]["zed"].values())), 1)
            self.assertEqual(b["sha256"]["c"], b["sha256"]["zed"])

    def test_negative_1byte_output_mismatch_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zed_neg_mismatch_") as tmp:
            t = Path(tmp)
            bench_root = t / "benches"
            (bench_root / "mismatch_1b").mkdir(parents=True)
            (bench_root / "mismatch_1b" / "mismatch_1b.c").write_text(
                '#include <stdio.h>\nint main(void){ puts("HASH=0x12345678"); return 0; }\n',
                encoding="utf-8",
            )
            # Differs by exactly 1 byte ('8' -> '9')
            (bench_root / "mismatch_1b" / "mismatch_1b.zed").write_text(
                '#include <stdio.h>\nint main(void){ puts("HASH=0x12345679"); return 0; }\n',
                encoding="utf-8",
            )
            fake_compiler = _make_fake_zed_compiler(t)
            json_out = t / "mismatch.json"
            rc = harness.main(
                [
                    "--compiler",
                    str(fake_compiler),
                    "--bench-dir",
                    str(bench_root),
                    "--cores",
                    "1,2,4,8",
                    "--sweep-all-cores",
                    "--runs",
                    "1",
                    "--json-out",
                    str(json_out),
                ]
            )
            self.assertNotEqual(rc, 0, "Expected fail-closed nonzero exit on 1-byte mismatch")
            payload = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(payload["failed"], 1)
            b = payload["benchmarks"][0]
            self.assertFalse(b["bit_identical"])
            self.assertTrue(any("output mismatch" in r for r in b["failure_reasons"]))

    def test_negative_1byte_multicore_nondeterminism_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zed_neg_nondet_") as tmp:
            t = Path(tmp)
            bench_root = t / "benches"
            (bench_root / "nondet_4c").mkdir(parents=True)
            # Both C and Zed output identical bytes at each k, EXCEPT 4 cores differs by 1 byte from 1 core!
            # This specifically tests the cross-core determinism invariant (Zed@1 == Zed@2 == Zed@4 == Zed@8).
            code = """#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void) {
    const char *th = getenv("ZED_THREADS");
    if (th && strcmp(th, "4") == 0) {
        puts("HASH=0xABCDEF01");
    } else {
        puts("HASH=0xABCDEF00");
    }
    return 0;
}
"""
            (bench_root / "nondet_4c" / "nondet_4c.c").write_text(code, encoding="utf-8")
            (bench_root / "nondet_4c" / "nondet_4c.zed").write_text(code, encoding="utf-8")
            fake_compiler = _make_fake_zed_compiler(t)
            json_out = t / "nondet.json"
            rc = harness.main(
                [
                    "--compiler",
                    str(fake_compiler),
                    "--bench-dir",
                    str(bench_root),
                    "--cores",
                    "1,2,4,8",
                    "--sweep-all-cores",
                    "--runs",
                    "1",
                    "--json-out",
                    str(json_out),
                ]
            )
            self.assertNotEqual(rc, 0, "Expected fail-closed nonzero exit on 1c vs 4c nondeterminism")
            payload = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(payload["failed"], 1)
            b = payload["benchmarks"][0]
            self.assertFalse(b["bit_identical"])
            self.assertTrue(any("multicore nondeterminism" in r for r in b["failure_reasons"]))

    def test_negative_compiler_and_runtime_nonzero_exit_fails_closed(self) -> None:
        # (a) Compiler nonzero exit
        with tempfile.TemporaryDirectory(prefix="zed_neg_comp_") as tmp:
            t = Path(tmp)
            bench_root = t / "benches"
            (bench_root / "comp_fail").mkdir(parents=True)
            (bench_root / "comp_fail" / "comp_fail.c").write_text(
                "int main(void){return 0;}\n", encoding="utf-8"
            )
            (bench_root / "comp_fail" / "comp_fail.zed").write_text(
                "int main(void){return 0;}\n", encoding="utf-8"
            )
            failing_compiler = _make_fake_zed_compiler(t, fail_compile=True)
            json_out = t / "comp_fail.json"
            rc = harness.main(
                [
                    "--compiler",
                    str(failing_compiler),
                    "--bench-dir",
                    str(bench_root),
                    "--cores",
                    "1,4",
                    "--runs",
                    "1",
                    "--json-out",
                    str(json_out),
                ]
            )
            self.assertNotEqual(rc, 0, "Expected fail-closed nonzero exit on compiler failure")
            payload = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(payload["failed"], 1)
            self.assertTrue(
                any("zed build failed" in r or "zed emit-obj failed" in r for r in payload["benchmarks"][0]["failure_reasons"])
            )

        # (b) Runtime nonzero exit (Perceus RC leak rc=86)
        with tempfile.TemporaryDirectory(prefix="zed_neg_rc86_") as tmp:
            t = Path(tmp)
            bench_root = t / "benches"
            (bench_root / "leak_rc86").mkdir(parents=True)
            (bench_root / "leak_rc86" / "leak_rc86.c").write_text(
                '#include <stdio.h>\nint main(void){ puts("OK"); return 0; }\n',
                encoding="utf-8",
            )
            (bench_root / "leak_rc86" / "leak_rc86.zed").write_text(
                '#include <stdio.h>\nint main(void){ puts("OK"); return 86; }\n',
                encoding="utf-8",
            )
            fake_compiler = _make_fake_zed_compiler(t)
            json_out = t / "rc86.json"
            rc = harness.main(
                [
                    "--compiler",
                    str(fake_compiler),
                    "--bench-dir",
                    str(bench_root),
                    "--cores",
                    "1,2,4,8",
                    "--sweep-all-cores",
                    "--runs",
                    "1",
                    "--json-out",
                    str(json_out),
                ]
            )
            self.assertNotEqual(rc, 0, "Expected fail-closed nonzero exit on Perceus RC leak rc=86")
            payload = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(payload["failed"], 1)
            reasons = payload["benchmarks"][0]["failure_reasons"]
            self.assertTrue(any("rc=86" in r and "Perceus RC leak" in r for r in reasons))

    def test_discovery_real_parallel_benchmarks(self) -> None:
        bench_dir = REPO_ROOT / "benchmarks"
        pairs = harness.discover_benchmarks([bench_dir])
        par_names = {p.name for p in pairs if p.declared_mode == "parallel"}
        for expected in (
            "c_vs_zed/channel_ring/channel_ring",
            "c_vs_zed/fork_join/fork_join",
            "c_vs_zed/parallel_reduce/parallel_reduce",
            "c_vs_zed/pipeline/pipeline",
            "c_vs_zed/worksteal/worksteal",
        ):
            self.assertIn(expected, par_names)

    def test_compile_timeout_and_disjoint_cpu_pinning(self) -> None:
        self.assertEqual(harness.resolve_compile_timeout(15.0, None), 120.0)
        self.assertEqual(harness.resolve_compile_timeout(240.0, None), 240.0)
        self.assertEqual(harness.resolve_compile_timeout(15.0, 45.0), 45.0)
        self.assertEqual(harness.main(["--timeout", "0"]), 2)
        self.assertEqual(harness.main(["--compile-timeout", "0"]), 2)

        cpus = [0, 1, 2, 3, 4, 5, 6, 7]
        self.assertEqual(
            harness.build_pinned_cmd(["./a"], 1, "taskset", cpus, cpu_offset=0),
            ["taskset", "-c", "0", "./a"],
        )
        self.assertEqual(
            harness.build_pinned_cmd(["./a"], 1, "taskset", cpus, cpu_offset=3),
            ["taskset", "-c", "3", "./a"],
        )
        self.assertEqual(
            harness.build_pinned_cmd(["./a"], 2, "taskset", cpus, cpu_offset=4),
            ["taskset", "-c", "4-5", "./a"],
        )

    def test_real_parallel_pair_1_2_4_8_cores_end_to_end(self) -> None:
        real_compiler = _find_working_real_compiler()
        if real_compiler is None:
            self.skipTest("No runnable real stage2/zedc compiler found in environment")
        with tempfile.TemporaryDirectory(prefix="zed_real_par_") as tmp:
            t = Path(tmp)
            json_out = t / "real_par.json"
            rc = harness.main(
                [
                    "--compiler",
                    str(real_compiler),
                    "--filter",
                    r"^c_vs_zed/parallel_reduce/parallel_reduce$",
                    "--cores",
                    "1,2,4,8",
                    "--runs",
                    "1",
                    "--timeout",
                    "15",
                    "--require-multicore",
                    "--json-out",
                    str(json_out),
                ]
            )
            self.assertEqual(rc, 0)
            payload = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(payload["passed"], 1)
            self.assertEqual(payload["truly_parallel"], 1)
            b = payload["benchmarks"][0]
            self.assertTrue(b["bit_identical"])
            self.assertTrue(b["truly_parallel"])
            self.assertEqual(set(b["sha256"]["zed"].keys()), {"1", "2", "4", "8"})
            self.assertEqual(len(set(b["sha256"]["zed"].values())), 1)
            self.assertEqual(b["sha256"]["c"], b["sha256"]["zed"])


if __name__ == "__main__":
    unittest.main()
