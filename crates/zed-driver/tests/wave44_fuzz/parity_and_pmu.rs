//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//! < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs, `live_objects() == 0`,
//! `unique_poison_trips() == 0`) and Core-0 Hardware-PMU `1x -> 8x` linear scaling across all
//! 5 fuzzed `zed_xtask` subsystems + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, PREFERRED_RATIO, ScalingReport, WorkExpectation, WorkMetric,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, build_aot,
    compile_workspace_file, inspect_elf64, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use crate::zed_harness::{TestRes, ZED_FUZZ_BRIDGE_SRC, temp_path, xtask_dir};

const SUBSYSTEM_DRIVERS: [(&str, &str); 2] = [
    (
        "w44_cov_json_4way",
        "import cov.{meets_min_coverage};\n\
         import cov_json.{parse_llvm_cov_export};\n\
         main() -> int {\n\
           p = match parse_llvm_cov_export(\"{\\\"data\\\":[{\\\"files\\\":[]}]}\") { #ok(v) -> v.len == 0, #err(_) -> false };\n\
           if p && meets_min_coverage(9500, 10000) && !meets_min_coverage(9499, 10000) then 0 else 1\n\
         }\n",
    ),
    (
        "w44_lean_sha_4way",
        "import lean_gate_lex.{strip_lean_comments_and_strings};\n\
         import lean_gate_sha256.{sha256_str};\n\
         main() -> int {\n\
           l_ok = match strip_lean_comments_and_strings(\"def a := /- /- sorry -/ -/ -- axiom\\n\") { #ok(o) -> o.byte_len > 0, #err(_) -> false };\n\
           h_ok = sha256_str(\"abc\") == \"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\";\n\
           if l_ok && h_ok then 0 else 1\n\
         }\n",
    ),
];

pub fn verify_four_way_stripped_elf_parity() -> TestRes {
    for (tag, drv_src) in SUBSYSTEM_DRIVERS {
        let tmp_dir = temp_path(tag, "dir");
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir)?;
        for ent in fs::read_dir(xtask_dir())? {
            let p = ent?.path();
            if p.is_file() {
                fs::copy(&p, tmp_dir.join(p.file_name().ok_or("missing fname")?))?;
            }
        }
        let drv = tmp_dir.join("drv.zed");
        fs::write(&drv, drv_src)?;
        let sws = compile_workspace_file(&drv, PackageConfig::default())?;
        let mut su = sws.compiled.ok_or("missing compiled sub unit")?;
        let _ = fs::remove_dir_all(&tmp_dir);

        let report = verify_unit_differential(tag, &mut su, &OracleConfig::default())?;
        assert_eq!(report.max_check_executions, 1);
        assert_eq!(
            (
                report.kernel_canonical.as_str(),
                report.jit_pre_pe_canonical.as_str(),
                report.jit_post_pe_canonical.as_str(),
                report.aot_canonical.as_str(),
            ),
            ("int:0", "int:0", "int:0", "int:0")
        );

        let elf_path = temp_path(tag, "elf");
        let built = build_aot(&su, &BuildConfig::new(&elf_path))?;
        let bytes = fs::read(&built.binary.path)?;
        let audit = check_standalone_elf(
            &bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert_eq!(audit.debug_bytes, 0, "[{tag}] leaked debug bytes");
        assert_eq!(
            extract_elf_rpaths(&bytes),
            Ok(Vec::new()),
            "[{tag}] leaked RPATH"
        );
        assert!(inspect_elf64(&bytes)?.text_bytes > 0);

        let run = Command::new(&built.binary.path)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()?;
        let _ = fs::remove_file(&built.binary.path);
        assert!(
            run.status.success() && String::from_utf8(run.stdout)?.trim() == "int:0",
            "[{tag}] stripped ELF execution failed"
        );
        eprintln!(
            "[wave44_4way] {tag}: 4-way=int:0, stripped_elf={} B (< 1 MB), debug=0, rpath=0",
            bytes.len()
        );
    }
    Ok(())
}

struct RtIntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl RtIntFixture {
    fn new(n: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        ctx.heap.set_assert_unique_poison(true);
        Self {
            ctx: RefCell::new(ctx),
            arg: OwnedWord::int(n as i64),
        }
    }
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[wave44_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok_and(|v| v == "1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio < 10.5,
        "{}: work {:.2}x >= 10.5x hard cap",
        rep.name,
        rep.work_ratio
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[wave44_pmu] note: {} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.name, rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio {
        assert!(br < 10.5, "{}: bytes {br:.2}x >= 10.5x hard cap", rep.name);
    }
    Ok(())
}

pub fn run_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let tmp_dir = temp_path("pmu_bridge", "dir");
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir)?;
    for ent in fs::read_dir(xtask_dir())? {
        let p = ent?.path();
        if p.is_file() {
            fs::copy(&p, tmp_dir.join(p.file_name().ok_or("missing fname")?))?;
        }
    }
    let entry = tmp_dir.join("wave44_fuzz_bridge.zed");
    fs::write(&entry, ZED_FUZZ_BRIDGE_SRC)?;
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let _ = fs::remove_dir_all(&tmp_dir);
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(
        !unit.has_errors(),
        "compile errors in audit_parity_entry.zed"
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            enable_proof_opts: true,
        },
    )?;

    let benches: [(&str, usize, i64, i64); 5] = [
        ("w44_bench_cov_json", 64, 64, 512),
        ("w44_bench_lean_lex", 16, 16 * 39, 128 * 39),
        ("w44_bench_mathjax", 16, 32, 256),
        ("w44_bench_plan_dag", 32, 64, 512),
        ("w44_bench_sha256", 16, 64, 64),
    ];
    for (fn_name, small_n, want_small, want_large) in benches {
        let sym = unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        let rep = check_scaling(fn_name, small_n, 3, RtIntFixture::new, |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let res = jit.call_by_name_owned(sym, &mut ctx, &[&fx.arg]);
            assert!(res.is_ok(), "JIT call failed: {res:?}");
            let Ok(out) = res else {
                unreachable!();
            };
            let v = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert!(
                v == want_small || v == want_large,
                "unexpected result {v} for `{fn_name}` (expected {want_small} or {want_large})"
            );
            assert_eq!(ctx.heap.live_objects(), 0);
            assert_eq!(ctx.heap.unique_poison_trips(), 0);
            black_box(v)
        })?;
        assert_pmu_linear(&rep, BytesExpectation::MustAllocate)?;
    }

    let quad = check_scaling(
        "wave44_neg_ctrl_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |data| {
            let mut acc = 0_u64;
            for &a in data {
                for &b in data {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "O(n^2) negative control must fail with WorkLimitExceeded, got: {quad:?}"
    );

    let alloc_rep = check_scaling(
        "wave44_neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must fail with UnexpectedAllocation"
    );
    Ok(())
}
