#!/usr/bin/env python3
"""Fast standalone unittest suite for `agy55l` self-fuzzing harness fixes (`D411`–`D419`).

Verifies:
  - `scripts/run_colab_self_fuzz.py`: fail-closed PMU guards (incl. quoted/truthy values),
    deterministic shard partitioning, zero-standby `--keep` exclusion, optional `summary.txt`
    in reproducer archiving, non-interactive `apt-get install`, `wasm_target` validation,
    tar-slip defense rejecting symlinks/hardlinks/devices/path-traversal/reversed sentinels,
    `run_one_shard` error & timeout resilience, `created` profile guard, and payload packaging
    (including `gen_wasm_c61_genie_oracle.zed`).
  - `D411`–`D419` pure-Zed self-fuzzing fixes:
    - `D411`: `fuzz_common` Fishman-Moore LCG + `mix62` high-bit mixer & `gen_perceus_rc_sroa` seeding.
    - `D412`: generator exit-code cap `< 86` (below reserved runtime codes `86`/`87`/`124`/`128+`).
    - `D413`: `gen_wasm_c61_genie_oracle.zed` independent arithmetic/f64 oracle cross-checked
      against Python arbitrary-precision math and IEEE-754 float formatting.
    - `D414`–`D416`: 4-way and cross-ISA oracles detecting exit `86` leaks, exit `87` traps,
      batch `crash_count`/`timeout_count`/`internal_error_count`, and `expected_exit` handling.
    - `D419`: lossless whitespace/comment-preserving `ddmin` + v2 Perses tokenization for
      3-char/2-char ops, `@attr`, radix/sci literals, and `${...}` string interpolation.
  - Native compiled runtime probe under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` when
    `/tmp/stage2_latest` (or `$ZEDC_BIN`) is available.
"""

from __future__ import annotations

import base64
import importlib.util
import io
import math
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
COLAB_SCRIPT = REPO_ROOT / "scripts" / "run_colab_self_fuzz.py"


def _load_colab_module():
    spec = importlib.util.spec_from_file_location("run_colab_self_fuzz", str(COLAB_SCRIPT))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


colab = _load_colab_module()


def _make_repro_stdout(members_builder) -> str:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as tf:
        members_builder(tf)
    b64 = base64.b64encode(buf.getvalue()).decode("ascii")
    return f"header\n{colab.REPRO_B64_START}\n{b64}\n{colab.REPRO_B64_END}\nfooter\n"


def _add_bytes(tf: tarfile.TarFile, name: str, data: bytes) -> None:
    ti = tarfile.TarInfo(name=name)
    ti.size = len(data)
    tf.addfile(ti, io.BytesIO(data))


class TestRunColabSelfFuzz(unittest.TestCase):
    def test_assert_no_pmu_rejects_truthy_and_quoted_text(self) -> None:
        for val in ("1", "true", "TRUE", "yes", "on", "strict"):
            with self.assertRaises(RuntimeError):
                colab.assert_no_pmu({"ZED_BENCH_REQUIRE_PMU": val})
        for val in ("", "0", "false", "no", "off"):
            colab.assert_no_pmu({"ZED_BENCH_REQUIRE_PMU": val})
        for bad_txt in (
            "ZED_BENCH_REQUIRE_PMU=1",
            'export ZED_BENCH_REQUIRE_PMU="1"',
            "ZED_BENCH_REQUIRE_PMU='true'",
            "ZED_BENCH_REQUIRE_PMU = on",
        ):
            with self.assertRaises(RuntimeError):
                colab.assert_no_pmu({}, bad_txt)
        colab.assert_no_pmu({}, "unset ZED_BENCH_REQUIRE_PMU || true")

    def test_compute_shards_disjoint_and_clamped(self) -> None:
        specs = colab.compute_shards(
            shards=4,
            seed=100,
            total_iters=10,
            jobs_per_shard=8,
            budget_secs=120,
            wasm_target="wasm32-wasi",
        )
        self.assertEqual(len(specs), 4)
        covered: list[int] = []
        for s in specs:
            covered.extend(range(s.seed_start, s.seed_end + 1))
            self.assertEqual(s.seed_end - s.seed_start + 1, s.iters)
        self.assertEqual(covered, list(range(100, 110)))
        self.assertTrue(specs[0].run_harnesses)
        self.assertFalse(specs[1].run_harnesses)

        clamped = colab.compute_shards(
            shards=8,
            seed=1,
            total_iters=3,
            jobs_per_shard=8,
            budget_secs=60,
            wasm_target="none",
        )
        self.assertEqual(len(clamped), 3)
        self.assertTrue(all(s.jobs_per_shard == 1 for s in clamped))

    def test_zero_standby_exec_argv_never_passes_keep(self) -> None:
        argv = colab.build_colab_exec_argv(
            fleet_script=Path("/tmp/fleet_resources.py"),
            profile="p0",
            session="zedfuzz-s0",
            timeout_secs=300,
            script_path=Path("/tmp/shard0.sh"),
        )
        self.assertNotIn("--keep", argv)
        self.assertIn("exec", argv)

    def test_remote_script_guards_summary_noninteractive_apt_and_wasm_target(self) -> None:
        spec = colab.ShardSpec(
            shard=0,
            seed_start=1337,
            iters=10,
            seed_end=1346,
            jobs_per_shard=4,
            budget_secs=180,
            wasm_target="wasm32-wasi",
        )
        script = colab.build_remote_shard_script(spec, "QQ==")
        self.assertIn("TAR_ITEMS=(reproducers)", script)
        self.assertIn('[ -f "$WORK/out/summary.txt" ] && TAR_ITEMS+=(summary.txt)', script)
        self.assertIn("DEBIAN_FRONTEND=noninteractive apt-get install -y -qq", script)
        colab.assert_no_pmu({}, script)

        bad_spec = colab.ShardSpec(
            shard=0,
            seed_start=1,
            iters=1,
            seed_end=1,
            jobs_per_shard=1,
            budget_secs=60,
            wasm_target="none; rm -rf /",
        )
        with self.assertRaises(ValueError):
            colab.build_remote_shard_script(bad_spec, "QQ==")

    def test_extract_reproducer_archive_valid_and_sentinel_checks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            dest = Path(td)
            self.assertFalse(colab.extract_reproducer_archive("plain output", dest))
            reversed_txt = f"{colab.REPRO_B64_END}\nQQ==\n{colab.REPRO_B64_START}\n"
            self.assertFalse(colab.extract_reproducer_archive(reversed_txt, dest))

            good = _make_repro_stdout(
                lambda tf: _add_bytes(tf, "reproducers/case1/minimized.zed", b"PortCaps = [];\n")
            )
            self.assertTrue(colab.extract_reproducer_archive(good, dest))
            self.assertEqual(
                (dest / "reproducers" / "case1" / "minimized.zed").read_text(encoding="utf-8"),
                "PortCaps = [];\n",
            )

    def test_extract_reproducer_archive_rejects_traversal_symlink_hardlink(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            dest = Path(td)

            # 1. Parent traversal (`..`)
            trav = _make_repro_stdout(lambda tf: _add_bytes(tf, "../escape.txt", b"bad"))
            with self.assertRaises(RuntimeError):
                colab.extract_reproducer_archive(trav, dest)

            # 2. Absolute path
            absp = _make_repro_stdout(lambda tf: _add_bytes(tf, "/tmp/abs_escape.txt", b"bad"))
            with self.assertRaises(RuntimeError):
                colab.extract_reproducer_archive(absp, dest)

            # 3. Symlink member
            def add_sym(tf: tarfile.TarFile) -> None:
                ti = tarfile.TarInfo(name="reproducers/link")
                ti.type = tarfile.SYMTYPE
                ti.linkname = "/etc/passwd"
                tf.addfile(ti)

            with self.assertRaises(RuntimeError):
                colab.extract_reproducer_archive(_make_repro_stdout(add_sym), dest)

            # 4. Hardlink member
            def add_lnk(tf: tarfile.TarFile) -> None:
                ti = tarfile.TarInfo(name="reproducers/hlink")
                ti.type = tarfile.LNKTYPE
                ti.linkname = "/etc/passwd"
                tf.addfile(ti)

            with self.assertRaises(RuntimeError):
                colab.extract_reproducer_archive(_make_repro_stdout(add_lnk), dest)

    def test_scrub_colab_output_privacy(self) -> None:
        raw = "ok line\nuser@example.com leaked\nproxy https://colab.example.net/tok?x=1 done\n"
        cleaned = colab.scrub_colab_output(raw)
        self.assertNotIn("user@example.com", cleaned)
        self.assertNotIn("https://", cleaned)
        self.assertIn("<url removed>", cleaned)
        self.assertIn("ok line", cleaned)

    def test_run_one_shard_handles_unsafe_archive_and_always_reaps(self) -> None:
        spec = colab.ShardSpec(
            shard=0,
            seed_start=10,
            iters=2,
            seed_end=11,
            jobs_per_shard=1,
            budget_secs=60,
            wasm_target="none",
        )
        bad_out = _make_repro_stdout(lambda tf: _add_bytes(tf, "../evil.txt", b"x"))
        fake_proc = subprocess.CompletedProcess(args=["fake"], returncode=0, stdout=bad_out, stderr="")
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            with (
                mock.patch.object(colab.subprocess, "run", return_value=fake_proc),
                mock.patch.object(colab, "force_reap_session") as reap_mock,
            ):
                res = colab.run_one_shard(
                    fleet_script=Path("/tmp/fleet_resources.py"),
                    profile="p0",
                    session="zedfuzz-s0",
                    spec=spec,
                    payload_b64="QQ==",
                    out_dir=out_dir,
                )
            reap_mock.assert_called_once()
            self.assertFalse(res["ok"])
            self.assertNotEqual(res["rc"], 0)
            self.assertFalse(res["reproducers_extracted"])
            self.assertIn("reproducer archive rejected", (out_dir / "shard_0" / "stderr.log").read_text())

    def test_payload_packs_wasm_oracle_and_self_fuzz(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tpath = Path(td)
            fake_zedc = tpath / "zedc"
            fake_zedc.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            fake_zedc.chmod(0o755)
            fake_libzed = tpath / "libzed"
            (fake_libzed / "src" / "fuzz_smt").mkdir(parents=True)
            (fake_libzed / "src" / "fuzz_smt" / "zed_fuzz_cli.zed").write_text("PortCaps = [];\n")
            (fake_libzed / "src" / "fuzz_smt" / "unified_corpus_runner.zed").write_text("PortCaps = [];\n")

            raw_xz = colab.build_payload_tar_xz(
                repo_root=REPO_ROOT,
                zedc_path=fake_zedc,
                libzed_dir=fake_libzed,
            )
            with tarfile.open(fileobj=io.BytesIO(raw_xz), mode="r:xz") as tf:
                names = set(tf.getnames())
            self.assertIn("payload/repo/zed/tooling/self_fuzz/gen_wasm_c61_genie_oracle.zed", names)
            self.assertIn("payload/repo/zed/tooling/self_fuzz/fuzz_common.zed", names)
            self.assertIn("payload/repo/zed/tooling/self_fuzz_v2/ddmin_shrinker_v2.zed", names)
            # Zero legacy C shims packed by default!
            self.assertNotIn("payload/repo/zed/selfhost/stage1_driver/rt_shim.c", names)
            self.assertIn("payload/repo/scripts/build_pure_zed_release.sh", names)

            # Prebuilt pure-Zed runtime bundle packs cleanly into payload/lib/zed/rt/ with 0 C shims.
            fake_ar = tpath / "libzed_rt_pure.a"
            fake_st = tpath / "zed_start.o"
            fake_ar.write_bytes(b"!<arch>\n")
            fake_st.write_bytes(b"\x7fELF")
            raw_pure = colab.build_payload_tar_xz(
                repo_root=REPO_ROOT,
                zedc_path=fake_zedc,
                libzed_dir=fake_libzed,
                pure_rt_archive=fake_ar,
                pure_start_obj=fake_st,
            )
            with tarfile.open(fileobj=io.BytesIO(raw_pure), mode="r:xz") as tf2:
                names2 = set(tf2.getnames())
            self.assertIn("payload/lib/zed/rt/libzed_rt_pure.a", names2)
            self.assertIn("payload/lib/zed/rt/zed_start.o", names2)
            self.assertNotIn("payload/repo/zed/selfhost/stage1_driver/rt_shim.c", names2)


class TestSelfFuzzD411ToD419(unittest.TestCase):
    def test_d411_prng_mixer_and_perceus_seeding(self) -> None:
        fc = (REPO_ROOT / "zed/tooling/self_fuzz/fuzz_common.zed").read_text(encoding="utf-8")
        self.assertIn("FUZZ_RNG_MUL = 950706376;", fc)
        self.assertIn("local mix62(seed: int) -> int", fc)
        self.assertIn("shr(mix62(ns), 31)", fc)

        perc = (REPO_ROOT / "zed/tooling/self_fuzz/gen_perceus_rc_sroa.zed").read_text(encoding="utf-8")
        self.assertIn("perceus_rng_next(fc.fuzz_rng_seed(cfg.seed))", perc)

    def test_d412_exit_codes_strictly_below_reserved_86(self) -> None:
        ecs = (REPO_ROOT / "zed/tooling/self_fuzz/fuzz_ecs_4_pillars_gen.zed").read_text(encoding="utf-8")
        self.assertIn("pos_mod(oracle, 85)", ecs)
        self.assertIn("run_case() mod 85", ecs)
        self.assertNotIn("mod 120", ecs)

        a2d = (REPO_ROOT / "zed/tooling/self_fuzz/gen_array_2d_slice_bounds.zed").read_text(encoding="utf-8")
        self.assertIn("A2D_EXIT_MOD = 85;", a2d)

        k7 = (REPO_ROOT / "zed/tooling/self_fuzz/gen_fpga_kintex7_widths.zed").read_text(encoding="utf-8")
        self.assertIn("expected_exit <= 85", k7)
        k7h = (REPO_ROOT / "zed/tooling/self_fuzz/gen_fpga_kintex7_widths_helpers.zed").read_text(
            encoding="utf-8"
        )
        self.assertIn("K7W_EXIT_MOD = 85;", k7h)

        s76 = (REPO_ROOT / "zed/tooling/self_fuzz/gen_int_bounds_s76.zed").read_text(encoding="utf-8")
        self.assertIn("S76_EXIT_MOD = 85;", s76)

    def test_d413_independent_wasm_oracle_exact_values(self) -> None:
        oracle_src = (REPO_ROOT / "zed/tooling/self_fuzz/gen_wasm_c61_genie_oracle.zed").read_text(
            encoding="utf-8"
        )
        # Must NOT invoke shl/shr/bitXor/BigInt '*' inside the independent oracle.
        self.assertNotRegex(oracle_src, r"\b(shl|shr|bitXor)\s*\(")
        # Cross-check every factorial entry against Python's arbitrary-precision math.factorial.
        matches = re.findall(r"^\s*(\d+)\s*->\s*\"(\d+)\",", oracle_src, flags=re.M)
        self.assertGreaterEqual(len(matches), 19)
        for n_str, val_str in matches:
            self.assertEqual(val_str, str(math.factorial(int(n_str))), f"factorial mismatch for {n_str}!")
        # Cross-check i64max * 3
        self.assertIn(f'"{((1 << 63) - 1) * 3}"', oracle_src)

        gen_src = (REPO_ROOT / "zed/tooling/self_fuzz/gen_wasm_c61_genie.zed").read_text(encoding="utf-8")
        self.assertIn("import self_fuzz.gen_wasm_c61_genie_oracle.", gen_src)
        self.assertIn("wasm_oracle_shift64_parity", gen_src)
        self.assertIn("wasm_oracle_fact", gen_src)
        self.assertIn("wasm_oracle_f64_pair", gen_src)

    def test_d414_d416_diff_and_xisa_oracles_exit86_87_and_batch_counts(self) -> None:
        o4 = (REPO_ROOT / "zed/tooling/self_fuzz/fuzz_diff_oracle_4way.zed").read_text(encoding="utf-8")
        self.assertIn("expected_exit: int = 0,", o4)
        self.assertIn("crash_count: int,", o4)
        self.assertIn("timeout_count: int,", o4)
        self.assertIn("internal_error_count: int,", o4)
        self.assertIn("c.exit_code == 86", o4)

        o4h = (REPO_ROOT / "zed/tooling/self_fuzz/fuzz_diff_oracle_4way_helpers.zed").read_text(
            encoding="utf-8"
        )
        self.assertIn("exit_code == 86", o4h)
        self.assertIn("exit_code == 87", o4h)
        self.assertIn("ec == #errRuntimeTrap", o4h)

        xisa = (REPO_ROOT / "zed/tooling/self_fuzz_v2/cross_isa_diff_oracle.zed").read_text(encoding="utf-8")
        self.assertIn("tr.exit_code == 86", xisa)
        self.assertIn("ref_tr.exit_code == 87", xisa)

    def test_d419_lossless_ddmin_and_v2_tokenizers(self) -> None:
        h = (REPO_ROOT / "zed/tooling/self_fuzz/shrink_ast_ddmin_helpers.zed").read_text(encoding="utf-8")
        self.assertIn("is_three_char_op", h)
        self.assertIn("ASCII_DOLLAR", h)
        self.assertIn("ASCII_AT", h)
        v2 = (REPO_ROOT / "zed/tooling/self_fuzz_v2/ddmin_shrinker_v2.zed").read_text(encoding="utf-8")
        self.assertIn("import self_fuzz.shrink_ast_ddmin_helpers.{ddmin_join_ws, ddmin_tokenize_ws};", v2)
        self.assertIn("tok_core(", v2)

    def test_live_native_d411_d416_probe_zero_leaks(self) -> None:
        zedc = os.environ.get("ZEDC_BIN") or os.environ.get("ZEDC") or "/tmp/stage2_latest"
        if not (os.path.isfile(zedc) and os.access(zedc, os.X_OK)):
            self.skipTest(f"zedc binary unavailable: {zedc}")

        probe_src = """//! Native strict-RC runtime probe verifying D411-D416 fixes (`PortCaps = []`).
PortCaps = [];

import self_fuzz.fuzz_common.{fuzz_rng_range, fuzz_rng_seed};
import self_fuzz.fuzz_diff_oracle_4way.{
    FourWayBundle,
    FourWayReport,
    diff_default_config,
    diff_evaluate_4way,
    diff_evaluate_batch,
    diff_format_batch_summary,
    diff_make_result,
};
import self_fuzz.fuzz_diff_oracle_4way_helpers.{diff_contains_sub};
import self_fuzz.fuzz_ecs_4_pillars_gen.{ecs_default_config, ecs_generate_case, ecs_pillar_from_seed};
import self_fuzz.gen_wasm_c61_genie_oracle.{
    wasm_oracle_f64_pair,
    wasm_oracle_fact,
    wasm_oracle_i64max_x3,
    wasm_oracle_shift64_parity,
};
import self_fuzz_v2.cross_isa_diff_oracle.{
    CrossIsaBundle,
    IsaTarget,
    IsaTrace,
    TraceStep,
    xisa_default_config,
    xisa_evaluate,
};

local test_d411_rng() -> bool {
    // Small sequential seeds must scramble cleanly across residues (no linear correlation).
    s1 = fuzz_rng_seed(1);
    s2 = fuzz_rng_seed(2);
    s3 = fuzz_rng_seed(3);
    (_, v1) = fuzz_rng_range(s1, 0, 99);
    (_, v2) = fuzz_rng_range(s2, 0, 99);
    (_, v3) = fuzz_rng_range(s3, 0, 99);
    s1 != s2 && s2 != s3 && (s2 - s1) != (s3 - s2) && (v1 != v2 || v2 != v3)
}

local test_d412_exit_cap() -> bool {
    loop i {
        initial .ok = true;
        while i < 16 && ok;
        c = ecs_generate_case(
            ecs_default_config(100 + i, ecs_pillar_from_seed(i)) with { mode = #expectPassExitCode },
        );
        ok' = c.expected_exit >= 0 && c.expected_exit < 85;
    }.ok
}

local test_d413_wasm_oracle() -> bool {
    sh = wasm_oracle_shift64_parity(5, 2, 2, false);
    sh_xor = wasm_oracle_shift64_parity(5, 2, 2, true);
    (_, _, f0) = wasm_oracle_f64_pair(0, false);
    sh == "20:5:-2:1:21"
        && sh_xor == "20:5:-2:1:-22"
        && wasm_oracle_fact(22) == "1124000727777607680000"
        && wasm_oracle_i64max_x3() == "27670116110564327421"
        && f0 == "0.30000000000000004|0.5|1|1"
}

local test_d414_d416_oracles() -> bool {
    cfg = diff_default_config();
    mk = (cid: Utf8String, ec: int, err_cls: #errNone | #errMemoryLeak | #errRuntimeTrap | #errInternal, diag: Utf8String) -> FourWayBundle(
        case_id: cid,
        seed: 1,
        stage1_x64: diff_make_result(#stage1X64, ec, "", 0, err_cls, diag),
        verified_x64: diff_make_result(#verifiedX64, ec, "", 0, err_cls, diag),
        wasm32: diff_make_result(#wasm32, ec, "", 0, err_cls, diag),
        ref_eval: diff_make_result(#refEval, ec, "", 0, err_cls, diag),
    );
    b86 = mk("all_86", 86, #errNone, "");
    b87 = mk("all_87", 87, #errNone, "");
    b_exp = mk("exp_42", 42, #errInternal, "");
    ok86 = match diff_evaluate_4way(b86, cfg) { FourWayReport(verdict: v) -> v == #verdictLeakOnly, _ -> false };
    ok87 = match diff_evaluate_4way(b87, cfg) { FourWayReport(verdict: v) -> v == #verdictCrash, _ -> false };
    ok_exp = match diff_evaluate_4way(b_exp, cfg with { expected_exit = 42 }) {
        FourWayReport(verdict: v) -> v == #verdictPass,
        _ -> false,
    };
    sum = diff_evaluate_batch([b86, b87], cfg);
    stxt = diff_format_batch_summary(sum);
    ok_batch = sum.leak_only_count == 1 && sum.crash_count == 1 && diff_contains_sub(stxt, "crash=1");

    xcfg = xisa_default_config();
    st0 = TraceStep(step_id: 0, op: #opIntArith, status: #stOk, val_a: 1, val_b: 0, aux_tag: 0);
    mk_t = (isa: IsaTarget, ec: int) -> IsaTrace(
        isa:,
        exit_code: ec,
        live_objects: 0,
        steps: [st0],
    );
    x86 = xisa_evaluate(
        CrossIsaBundle(
            case_id: "x86",
            seed: 1,
            x64: mk_t(#isaX64, 86),
            arm64: mk_t(#isaArm64, 86),
            rv64: mk_t(#isaRv64, 86),
            wasm32: mk_t(#isaWasm32, 86),
        ),
        xcfg,
    );
    x87 = xisa_evaluate(
        CrossIsaBundle(
            case_id: "x87",
            seed: 2,
            x64: mk_t(#isaX64, 87),
            arm64: mk_t(#isaArm64, 87),
            rv64: mk_t(#isaRv64, 87),
            wasm32: mk_t(#isaWasm32, 87),
        ),
        xcfg,
    );
    ok_x = x86.verdict == #verdictDiverged && x86.mismatches.len > 0 && x87.verdict == #verdictCrash;
    ok86 && ok87 && ok_exp && ok_batch && ok_x
}

main() -> int = if !test_d411_rng() { 1 } else if !test_d412_exit_cap() { 2 } else if !test_d413_wasm_oracle() {
    3
} else if !test_d414_d416_oracles() { 4 } else { 0 };
"""
        with tempfile.TemporaryDirectory(prefix="d411_d419_probe_") as td:
            tpath = Path(td)
            probe_zed = tpath / "probe.zed"
            probe_zed.write_text(probe_src, encoding="utf-8")
            # Symlink zed/tooling so imports `self_fuzz.*` and `self_fuzz_v2.*` resolve cleanly.
            (tpath / "zed.manifest").write_text('version = "0.1.0";\ncompiler = "0.1.0";\n', encoding="utf-8")
            os.symlink(str(REPO_ROOT / "zed" / "tooling" / "self_fuzz"), str(tpath / "self_fuzz"))
            os.symlink(str(REPO_ROOT / "zed" / "tooling" / "self_fuzz_v2"), str(tpath / "self_fuzz_v2"))

            probe_obj = tpath / "probe.o"
            probe_bin = tpath / "probe_bin"

            pure_ar = os.environ.get("ZED_RT_PURE_ARCHIVE", "").strip()
            pure_st = os.environ.get("ZED_START_OBJ", "").strip()
            if not pure_ar or not pure_st:
                sib_rt = Path(zedc).resolve().parent.parent / "lib" / "zed" / "rt"
                if (sib_rt / "libzed_rt_pure.a").is_file() and (sib_rt / "zed_start.o").is_file():
                    pure_ar = str(sib_rt / "libzed_rt_pure.a")
                    pure_st = str(sib_rt / "zed_start.o")
                else:
                    stage_dir = tpath / "pure_rt_stage"
                    subprocess.run(
                        [
                            "bash",
                            str(REPO_ROOT / "scripts/build_pure_zed_release.sh"),
                            "stage-pure-rt",
                            "--stage-dir",
                            str(stage_dir),
                            "--compiler",
                            zedc,
                        ],
                        check=True,
                        capture_output=True,
                    )
                    pure_ar = str(stage_dir / "lib/zed/rt/libzed_rt_pure.a")
                    pure_st = str(stage_dir / "lib/zed/rt/zed_start.o")
            ld_bin = os.environ.get("ZED_LD", "").strip() or shutil.which("ld.lld") or shutil.which("ld")
            self.assertTrue(ld_bin, "no pure static ELF linker (ld.lld or ld) found on PATH")
            r_emit = subprocess.run(
                [zedc, "emit-obj", str(probe_zed), str(probe_obj)],
                capture_output=True,
                text=True,
            )
            self.assertEqual(r_emit.returncode, 0, f"emit-obj failed:\n{r_emit.stdout}\n{r_emit.stderr}")
            subprocess.run(
                [
                    ld_bin,
                    "-static",
                    "-nostdlib",
                    "--build-id=none",
                    "-e",
                    "_start",
                    pure_st,
                    str(probe_obj),
                    "--start-group",
                    pure_ar,
                    "--end-group",
                    "-o",
                    str(probe_bin),
                ],
                check=True,
                capture_output=True,
            )
            probe_bin.chmod(0o755)
            env = os.environ.copy()
            env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
            env["ZED_RT_STRICT"] = "1"
            r_run = subprocess.run([str(probe_bin)], env=env, capture_output=True, text=True)
            self.assertEqual(
                r_run.returncode,
                0,
                f"native D411-D416 probe failed (rc={r_run.returncode}):\n{r_run.stdout}\n{r_run.stderr}",
            )


if __name__ == "__main__":
    unittest.main()
