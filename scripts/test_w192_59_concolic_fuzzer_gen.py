#!/usr/bin/env python3
"""Wave 192 (w192_59_concolic_fuzzer_gen) verification suite for unified fuzzer framework hardening:
- End-to-end compile & strict-RC native execution of generated BigInt/Map/Set/ADT cases from
  `zed/tooling/self_fuzz/gen_bigint_map_set_adt_dense.zed` (accept + reject negative controls).
- Structural & syntax verification of `scripts/run_bootstrapped_self_fuzz.sh` 5-pillar wiring
  (`gen_bigint_map_set_adt_dense`, hardened `generate_grammar_mutant`, `@dense` negative mutant).
- Live compile & strict-RC execution of a `generate_grammar_mutant` emitted program.
"""

from __future__ import annotations

import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
import pure_zed_rt_link_helper as rt_h

RUNNER_SH = REPO_ROOT / "scripts" / "run_bootstrapped_self_fuzz.sh"
UCR_ZED = REPO_ROOT / "zed" / "lib" / "fuzz_smt" / "unified_corpus_runner.zed"
GEN_5P_ZED = REPO_ROOT / "zed" / "tooling" / "self_fuzz" / "gen_bigint_map_set_adt_dense.zed"


def _disable_core() -> None:
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def find_fmt_zedc() -> str | None:
    for cand in (
        os.environ.get("ZEDC"),
        "/tmp/stage2_latest",
        "/tmp/zedc_stage2",
        "/working_dir/stage2_bin/zedc",
        shutil.which("zedc"),
    ):
        if cand and os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return None


def find_emit_zedc() -> str | None:
    for cand in (
        os.environ.get("ZEDC_S1"),
        "/tmp/s1_v25",
        os.environ.get("ZEDC"),
        "/tmp/stage2_latest",
        shutil.which("zedc"),
    ):
        if cand and os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return None


def find_pure_rt() -> tuple[Path, Path] | None:
    for d in (
        Path("/tmp/agy65j_pure_rt_t2"),
        Path("/tmp/boot_v27_out/boot"),
    ):
        arc, st = d / "libzed_rt_pure_full.a", d / "z20a_start.o"
        if arc.is_file() and st.is_file():
            return arc, st
    return None


class TestW19259ConcolicFuzzerGen(unittest.TestCase):
    def test_runner_script_syntax_and_5pillar_wiring(self) -> None:
        r = subprocess.run(["bash", "-n", str(RUNNER_SH)], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, f"bash -n failed: {r.stderr}")
        txt = RUNNER_SH.read_text(encoding="utf-8")
        self.assertIn("import self_fuzz.gen_bigint_map_set_adt_dense as g_5p;", txt)
        self.assertIn("slot = seed_k mod 17;", txt)
        self.assertIn("five_pillar_", txt)
        self.assertIn("neg_dense_ptr_borrow", txt)
        self.assertIn("Ptr(@dense [bool])", txt)
        self.assertIn("big_hi =", txt)
        self.assertIn("big_lo =", txt)
        self.assertIn("big_mod =", txt)
        self.assertIn("s0.union(s1)", txt)
        self.assertIn("s0.intersect(s1)", txt)
        self.assertIn("s0.diff(s1)", txt)
        self.assertIn("mp1.contains(3)", txt)

    def test_zed_module_limits_and_purity(self) -> None:
        zedc = find_fmt_zedc()
        for path in (UCR_ZED, GEN_5P_ZED):
            lines = path.read_text(encoding="utf-8").splitlines()
            self.assertLessEqual(len(lines), 500, f"{path} exceeds 500L ({len(lines)})")
            max_col = max((len(l) for l in lines), default=0)
            self.assertLessEqual(max_col, 110, f"{path} exceeds 110C ({max_col})")
            self.assertIn("PortCaps = [];", path.read_text(encoding="utf-8"))
            if zedc:
                r = subprocess.run([zedc, "fmt", "--check", str(path)], capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, f"fmt --check failed on {path}: {r.stdout}{r.stderr}")

    def test_live_generated_5pillar_and_grammar_mutant_e2e(self) -> None:
        zedc = find_emit_zedc()
        rt_pair = find_pure_rt()
        if not zedc or not rt_pair:
            self.skipTest("zedc or pure-RT archive unavailable for native E2E probe")
        rt_arc, rt_start = rt_pair
        emit_env = {k: v for k, v in os.environ.items() if k != "ZED_S1_VERIFY_LIVE_ZERO"}

        with tempfile.TemporaryDirectory(prefix="w192_59_e2e_") as td:
            tdp = Path(td)

            # 1. Emit cases from gen_bigint_map_set_adt_dense.zed and compile/run pillars 0..3 (accept + reject)
            dumper = REPO_ROOT / "zed" / "tooling" / "_tmp_w192_59_dump.zed"
            try:
                dumper.write_text(
                    "import self_fuzz.gen_bigint_map_set_adt_dense as g5;\n"
                    "main(m: MainArgs) -> int {\n"
                    "    out = loop p {\n"
                    "        initial .s = \"\";\n"
                    "        while p < 4;\n"
                    "        ca = g5.gen_5p_case(1337 + p, p, false);\n"
                    "        cr = g5.gen_5p_case(1337 + p, p, true);\n"
                    "        s' = s ++ \"===ACC \" ++ ca.tag ++ \"===\\n\" ++ ca.source ++ \"\\n===END===\\n\"\n"
                    "            ++ \"===REJ \" ++ cr.tag ++ \"===\\n\" ++ cr.source ++ \"\\n===END===\\n\";\n"
                    "    }.s;\n"
                    "    m.stdout <- out;\n"
                    "    0\n"
                    "}\n",
                    encoding="utf-8",
                )
                dump_o = tdp / "dump.o"
                dump_bin = tdp / "dump"
                subprocess.run(
                    [zedc, "emit-obj", str(dumper), str(dump_o)],
                    check=True,
                    cwd=str(REPO_ROOT),
                    env=emit_env,
                )
                rt_h.normalize_entry_symbols(dump_o, ("zed_main",))
                rt_h.link_pure_zed_static_elf(
                    [dump_o], dump_bin, rt_arc, rt_start, wrap_mmap=True, cwd=REPO_ROOT, timeout=60.0, check=True
                )
                emitted = subprocess.run(
                    [str(dump_bin)], cwd=str(tdp), preexec_fn=_disable_core, check=True, capture_output=True, text=True
                ).stdout
            finally:
                if dumper.exists():
                    dumper.unlink()

            acc_cases = re.findall(r"===ACC (\S+)===\n(.*?)\n===END===", emitted, re.S)
            rej_cases = re.findall(r"===REJ (\S+)===\n(.*?)\n===END===", emitted, re.S)
            self.assertEqual(len(acc_cases), 4)
            self.assertEqual(len(rej_cases), 4)

            strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
            for tag, src in acc_cases:
                sf = tdp / f"acc_{tag}.zed"
                of = tdp / f"acc_{tag}.o"
                bf = tdp / f"acc_{tag}"
                sf.write_text(src, encoding="utf-8")
                r_chk = subprocess.run([zedc, "check", str(sf)], capture_output=True, text=True)
                self.assertEqual(r_chk.returncode, 0, f"accept case {tag} check failed: {r_chk.stdout}{r_chk.stderr}")
                subprocess.run([zedc, "emit-obj", str(sf), str(of)], check=True, env=emit_env)
                rt_h.normalize_entry_symbols(of, ("zed_main",))
                rt_h.link_pure_zed_static_elf(
                    [of], bf, rt_arc, rt_start, wrap_mmap=True, cwd=REPO_ROOT, timeout=60.0, check=True
                )
                r_run = subprocess.run(
                    [str(bf)], cwd=str(tdp), env=strict_env, preexec_fn=_disable_core, capture_output=True, text=True
                )
                self.assertEqual(r_run.returncode, 0, f"accept case {tag} exited {r_run.returncode}: {r_run.stderr}")

            for tag, src in rej_cases:
                sf = tdp / f"rej_{tag}.zed"
                sf.write_text(src, encoding="utf-8")
                r_chk = subprocess.run([zedc, "check", str(sf)], capture_output=True, text=True)
                self.assertNotEqual(r_chk.returncode, 0, f"reject case {tag} unexpectedly passed check!")

            # 2. Extract and run generate_grammar_mutant from scripts/run_bootstrapped_self_fuzz.sh
            gm_src = tdp / "gm_1337.zed"
            sh_lines = RUNNER_SH.read_text(encoding="utf-8").splitlines()
            def extract_fn(name: str) -> str:
                out, in_fn, in_hd = [], False, False
                for ln in sh_lines:
                    if not in_fn and ln.startswith(f"{name}()"):
                        in_fn = True
                    if in_fn:
                        out.append(ln)
                        if "<<EOF" in ln or "<<'EOF'" in ln:
                            in_hd = True
                        elif in_hd and ln.strip() == "EOF":
                            in_hd = False
                        elif not in_hd and ln == "}":
                            break
                return "\n".join(out)
            gm_sh = (
                "DIALECT_DOT_ACC=0\n"
                + extract_fn("rng_next") + "\n"
                + extract_fn("generate_grammar_mutant") + "\n"
                + f"generate_grammar_mutant 1337 {gm_src}\n"
            )
            subprocess.run(["bash", "-euo", "pipefail", "-c", gm_sh], check=True)
            gm_o = tdp / "gm_1337.o"
            gm_bin = tdp / "gm_1337"
            r_gm = subprocess.run([zedc, "emit-obj", str(gm_src), str(gm_o)], env=emit_env, capture_output=True, text=True)
            self.assertEqual(r_gm.returncode, 0, f"grammar mutant emit-obj failed: {r_gm.stdout}{r_gm.stderr}")
            rt_h.normalize_entry_symbols(gm_o, ("zed_main",))
            rt_h.link_pure_zed_static_elf(
                [gm_o], gm_bin, rt_arc, rt_start, wrap_mmap=True, cwd=REPO_ROOT, timeout=60.0, check=True
            )
            r_gm_run = subprocess.run(
                [str(gm_bin)], cwd=str(tdp), env=strict_env, preexec_fn=_disable_core, capture_output=True, text=True
            )
            self.assertEqual(r_gm_run.returncode, 0, f"grammar mutant exited {r_gm_run.returncode}: {r_gm_run.stderr}")


if __name__ == "__main__":
    unittest.main()
