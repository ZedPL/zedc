//! Idiomatic zero-magic audit for `zed/tooling/{agent_api,agent_review,doc_cover,live_debug,live_evolve,reactive_playground,zed_cert_verify}`:
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! zero-compiler-dep standalone ELF verification (`check_standalone_elf`, 0 DWARF debug bytes, 0 RPATH),
//! zero live heap objects under `ZED_RT_ASSERT_UNIQUE=1`, and Core-0 hardware-PMU `1x -> 8x` scaling
//! (`MustAllocate` via `check_scaling_fresh` + `ExpectZero` via `check_scaling`) with fail-closed
//! negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_idiom_tooling_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn load_pkg_source(rel: &str) -> Result<String, Box<dyn Error>> {
    let p = repo_root().join(rel);
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&p, &pkg)?;
    assert!(!ws.has_errors(), "{rel}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn concat_zed_files(rels: &[&str], suffix: &str) -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in rels {
        out.push_str(&fs::read_to_string(repo_root().join(rel))?);
        out.push('\n');
    }
    out.push_str(suffix);
    out.push('\n');
    Ok(out)
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_pkg(rel: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let src = load_pkg_source(rel)?;
        Self::compile_source(rel, &src, names)
    }

    fn compile_source(label: &str, src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let mut fids = Vec::with_capacity(names.len());
        for &nm in names {
            let sym = unit
                .interner
                .get(nm)
                .ok_or_else(|| format!("missing `{nm}`"))?;
            let fid = res
                .residual_module
                .funcs
                .iter_enumerated()
                .find_map(|(id, f)| (f.name == sym).then_some(id))
                .ok_or_else(|| format!("missing residual func `{nm}`"))?;
            fids.push((nm.to_string(), fid));
        }
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fids })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        self.fids
            .iter()
            .find_map(|(n, id)| (n == name).then_some(*id))
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn call_and_release(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn run_4way_and_standalone_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "[{tag}] pre-PE mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "[{tag}] post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] aot_size={} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );

    let cu = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.path().join(tag);
    let _ = build_aot(&cu, &BuildConfig::new(&bin))?;
    let elf = fs::read(&bin)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "[{tag}] DWARF debug bytes leaked");
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    let run = Command::new(&bin).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    eprintln!(
        "{tag}: 4-way PASS ({expected}), stripped AOT ELF={} B (< 1 MB), debug=0, rpath=0, syms=0",
        audit.total_bytes
    );
    Ok(())
}

fn assert_linear_must_allocate(
    label: &str,
    cm: &CompiledMod,
    fn_name: &str,
    n_small: usize,
) -> TestRes {
    let fid = cm.fid(fn_name)?;
    let rep = check_scaling_fresh(
        label,
        n_small,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let tag = call_and_release(&cm.jit, fid, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "{label} work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn audit_4way_standalone_cert_verify_agent_review_and_playground() -> TestRes {
    let cert_src = load_pkg_source("zed/tooling/zed_cert_verify/audit_parity_entry.zed")?;
    run_4way_and_standalone_elf("idiom_zed_cert_verify_4way", &cert_src, "int:32")?;

    let review_src = load_pkg_source("zed/tooling/agent_review/audit_parity_entry.zed")?;
    run_4way_and_standalone_elf("idiom_agent_review_4way", &review_src, "int:118")?;

    let pg_src = fs::read_to_string(repo_root().join("zed/tooling/reactive_playground.zed"))?;
    run_4way_and_standalone_elf("idiom_reactive_playground_4way", &pg_src, "int:20210")?;

    let prof_src =
        fs::read_to_string(repo_root().join("zed/tooling/reactive_playground/profiles.zed"))?;
    run_4way_and_standalone_elf("idiom_reactive_profiles_4way", &prof_src, "int:40299")
}

#[test]
fn audit_4way_doc_cover_agent_api_live_debug_and_live_evolve() -> TestRes {
    let dc_src = concat_zed_files(
        &[
            "zed/tooling/doc_cover/verdict_cache.zed",
            "zed/tooling/doc_cover/doc_gen.zed",
            "zed/tooling/doc_cover/cover_mutate.zed",
            "zed/tooling/doc_cover/test_shrink.zed",
            "zed/tooling/doc_cover.zed",
        ],
        "main() -> int = doc_cover_bench_doc_pipeline(8);",
    )?;
    run_4way_and_standalone_elf("idiom_doc_cover_4way", &dc_src, "int:392")?;

    let api_src = concat_zed_files(
        &[
            "zed/tooling/agent_api/repair_rpc.zed",
            "zed/tooling/agent_api/mcp_stdio.zed",
            "zed/tooling/agent_api/semantic_diff.zed",
            "zed/tooling/agent_api/evals_harness.zed",
            "zed/tooling/agent_api.zed",
        ],
        "main() -> int = if agent_api_self_check() > 0 then 1 else 0;",
    )?;
    run_4way_and_standalone_elf("idiom_agent_api_4way", &api_src, "int:1")?;

    let ld_src = concat_zed_files(
        &[
            "zed/tooling/live_debug/timeline.zed",
            "zed/tooling/live_debug/replay_edit.zed",
            "zed/tooling/live_debug/provenance.zed",
            "zed/tooling/live_debug/nan_origin.zed",
            "zed/tooling/live_debug.zed",
        ],
        "main() -> int = if live_debug_facade_self_check() > 80 then 1 else 0;",
    )?;
    run_4way_and_standalone_elf("idiom_live_debug_4way", &ld_src, "int:1")?;

    let le_src = concat_zed_files(
        &[
            "zed/tooling/repl/futamura_zir.zed",
            "zed/tooling/repl/futamura_zir_wx.zed",
            "zed/tooling/live_evolve.zed",
            "zed/tooling/live_evolve/ops.zed",
            "zed/tooling/live_evolve/wave.zed",
            "zed/tooling/live_evolve/recovery.zed",
        ],
        "main() -> int = if lev_cap_subset(lev_cap_eval(), lev_cap_eval() + lev_cap_live_patch()) && lev_rec_tier1_osr() == 1 && lev_cp_body_cutoff() == 2 then 1 else 0;",
    )?;
    run_4way_and_standalone_elf("idiom_live_evolve_4way", &le_src, "int:1")
}

#[test]
fn audit_pmu_linear_must_allocate_cert_review_and_playground() -> TestRes {
    let cert_mod = CompiledMod::compile_pkg(
        "zed/tooling/zed_cert_verify/audit_parity_entry.zed",
        &["bench_cert_cryptosafe_linear"],
    )?;
    assert_linear_must_allocate(
        "idiom_cert_verify_cryptosafe_128_to_1024",
        &cert_mod,
        "bench_cert_cryptosafe_linear",
        128,
    )?;

    let rev_mod = CompiledMod::compile_pkg(
        "zed/tooling/agent_review/audit_parity_entry.zed",
        &["bench_agent_codec_json_linear"],
    )?;
    assert_linear_must_allocate(
        "idiom_agent_review_codec_json_128_to_1024",
        &rev_mod,
        "bench_agent_codec_json_linear",
        128,
    )?;

    let pg_src = fs::read_to_string(repo_root().join("zed/tooling/reactive_playground.zed"))?;
    let pg_mod =
        CompiledMod::compile_source("reactive_playground.zed", &pg_src, &["pg_bench_plan"])?;
    assert_linear_must_allocate(
        "idiom_reactive_pg_bench_plan_128_to_1024",
        &pg_mod,
        "pg_bench_plan",
        128,
    )
}

#[test]
fn audit_pmu_expect_zero_cert_mop_and_profiles_o1() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. O(n) ExpectZero: zed_cert_verify bench_cert_mop_linear (256 -> 2048)
    let cert_mod = CompiledMod::compile_pkg(
        "zed/tooling/zed_cert_verify/audit_parity_entry.zed",
        &["bench_cert_mop_linear"],
    )?;
    let fid_mop = cert_mod.fid("bench_cert_mop_linear")?;
    let rep_mop = check_scaling(
        "idiom_cert_verify_mop_zero_alloc_256_to_2048",
        256,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let tag = call_and_release(&cert_mod.jit, fid_mop, &mut ctx, &[arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert!(matches!(rep_mop.metric, WorkMetric::RetiredInstructions));
    rep_mop.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_mop.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_mop.work_ratio <= LINEAR_CAP,
        "cert_mop work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_mop.work_ratio
    );

    // 2. O(1) ExpectZero: reactive_playground/profiles.zed prof_o1_lookup
    let prof_src =
        fs::read_to_string(repo_root().join("zed/tooling/reactive_playground/profiles.zed"))?;
    let prof_mod = CompiledMod::compile_source(
        "reactive_playground_profiles.zed",
        &prof_src,
        &["prof_o1_lookup"],
    )?;
    let fid_prof = prof_mod.fid("prof_o1_lookup")?;
    let rep_o1 = check_scaling(
        "idiom_profiles_o1_lookup_zero_alloc",
        64,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc ^= call_and_release(&prof_mod.jit, fid_prof, &mut ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep_o1.metric, WorkMetric::RetiredInstructions));
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}

#[test]
fn audit_pmu_fail_closed_negative_controls() -> TestRes {
    // 1. Fail-closed negative control 1: WorkLimitExceeded (deliberate O(n^2))
    let neg_quad = check_scaling(
        "idiom_tooling_neg_ctrl_quadratic_work_limit",
        100,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 2. Fail-closed negative control 2: UnexpectedAllocation under ExpectZero
    let neg_alloc = check_scaling(
        "idiom_tooling_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
