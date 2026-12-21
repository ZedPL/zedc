//! Permanent P0 regression, 4-way differential parity, fail-closed tamper negative-control,
//! and Core-0 hardware-PMU `1x -> 8x` scaling suite for UMP-2 RC specialization wiring
//! (`crates/zed-verify/src/rc_spec_iso.rs` & `crates/zed-driver/src/middle_end/ump_rc_spec_pass.rs`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    build_aot, compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    run_jit, verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rc_specialize::{RcSpecConfig, specialize_rc_ownership};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::Span;
use zed_verify::{
    Grade, RcSpecCertError, RcSpecCloneEntry, build_rc_spec_cert, compute_rc_spec_cert_digest,
    verify_rc_spec_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    StaticCard, ZirModule, ZirType, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_MAX_RATIO: f64 = 1.5;

/// Minimized standalone `.zed` regression fixture reproducing the UMP-2 RC specialization +
/// nested conditional/loop hoisted-node wiring pattern from `probe_reactive.zed`.
const MINIMIZED_UMP_RC_SPEC_ZED: &str = r#"
type WaveState = { values: [int], cutoff: int, step: int };

local push_slot(xs: [int], v: int) -> [int] = xs.push(v);

local eval_wave(st: WaveState, flag: bool, delta: int) -> WaveState {
  base = st.values;
  shared_next = push_slot(base, delta);
  fresh_next = push_slot([10, 20], delta + st.step);
  extra = if flag {
    if delta > 0 { shared_next.len + fresh_next.len + 7 } else { base.len + 3 }
  } else {
    fresh_next.len + 1
  };
  st with {
    values = shared_next,
    cutoff = st.cutoff + extra,
    step = st.step + 1,
  }
}

main() -> int {
  st0 = { values: [1, 2, 3], cutoff: 0, step: 0 };
  st1 = eval_wave(st0, true, 5);
  st2 = eval_wave(st1, false, -1);
  st3 = eval_wave(st2, true, 9);
  st3.cutoff + st3.values.len + st3.step
}
"#;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap_or_else(|_| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.."))
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_fix_ump_rc_spec_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

/// Builds a valid non-topological ZIR module with `n` mixed `Unique`+`Dynamic` helper callees
/// and outer-captured hoisted constants placed after their consuming `Gamma` nodes.
fn build_non_topo_scaling_module(n: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let mut helpers = Vec::with_capacity(n);
    for i in 0..n {
        let nm = it.intern(&format!("helper_{i}"));
        let (fid, rid, ps) = mb.begin_function(
            nm,
            &[ParamSpec::new(arr_fact()), ParamSpec::new(int_fact())],
            false,
            sp,
        )?;
        let (_, out) = mb.emit_prim(rid, PrimOp::ArrayPush, &[ps[0], ps[1]], arr_fact(), sp)?;
        mb.set_region_results(rid, &[out])?;
        helpers.push(fid);
    }
    let f_main = it.intern("main");
    let (m_fid, r_m, mps) = mb.begin_function(
        f_main,
        &[ParamSpec::new(arr_fact()), ParamSpec::new(bool_fact())],
        true,
        sp,
    )?;
    mb.set_entry(m_fid);
    let (_, c1) = mb.emit_const(r_m, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, c2) = mb.emit_const(r_m, ConstVal::Int(Int::from(2)), int_fact(), sp)?;
    let mut acc = c1;
    for fid in helpers {
        let (_, fresh) = mb.emit_prim(r_m, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
        let (_, ru) = mb.emit_apply(
            r_m,
            ApplyTarget::Direct(fid),
            &[fresh, c1],
            &[arr_fact()],
            sp,
        )?;
        let (_, rd) = mb.emit_apply(
            r_m,
            ApplyTarget::Direct(fid),
            &[mps[0], c2],
            &[arr_fact()],
            sp,
        )?;
        let (_, l1) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[ru[0]], int_fact(), sp)?;
        let (_, l2) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[rd[0]], int_fact(), sp)?;
        let (b0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, g0) = mb.emit_prim(b0, PrimOp::Add, &[l1, c2], int_fact(), sp)?;
        mb.set_region_results(b0, &[g0])?;
        let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        mb.set_region_results(b1, &[l2])?;
        let (_, g_outs) = mb.emit_gamma(r_m, mps[1], &[], &[b0, b1], &[int_fact()], sp)?;
        let (_, s0) = mb.emit_prim(r_m, PrimOp::Add, &[acc, g_outs[0]], int_fact(), sp)?;
        acc = s0;
    }
    mb.set_region_results(r_m, &[acc])?;
    let mut m = mb.finish();
    // Reverse outer region nodes so consumers & Gamma nodes precede hoisted constants c1/c2.
    if let Some(reg) = m.regions.get_mut(r_m) {
        reg.nodes.reverse();
    }
    validate_module(&m)?;
    Ok((m, it))
}

fn assert_scaling_report(rep: &ScalingReport, expect_bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[fix_ump_rc_spec_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(expect_bytes).is_ok(),
        "{}: bytes expectation {expect_bytes:?} failed: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    if matches!(expect_bytes, BytesExpectation::MustAllocate)
        && let Some(br) = rep.bytes_ratio
    {
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

#[test]
fn test_01_four_way_differential_parity_and_probe_reactive_compile() -> TestRes {
    // 1. 4-way differential parity on the minimized standalone .zed fixture.
    let rep = verify_differential_with_mode(
        "fix_ump_rc_spec_wiring_4way",
        MINIMIZED_UMP_RC_SPEC_ZED,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("fix_ump_rc_spec_fixture");
    let unit = compile_source_with_mode(
        "fix_ump_rc_spec_fixture",
        MINIMIZED_UMP_RC_SPEC_ZED,
        CompileConfig::default(),
        DotAssign,
    )?;
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.strip = true;
    let _ = build_aot(&unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    println!(
        "[fix_ump_rc_spec_4way] canonical={} aot_bytes={} debug_bytes={} live_objects=0 unique_poison_trips=0",
        rep.kernel_canonical, audit.total_bytes, audit.debug_bytes
    );
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "stripped ELF retained debug sections");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "stripped ELF contained RPATH/RUNPATH"
    );

    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, rep.kernel_canonical);
    assert_eq!(jit_out.live_objects, 0, "live_objects() != 0");
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "JIT heap leak");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "unique_poison_trips() != 0"
    );

    // 2. Real triggering selfhost fixture (`probe_reactive.zed`) compiles cleanly in Release mode.
    let probe_path = repo_root().join("zed/selfhost/rt/tests/probe_reactive.zed");
    let ws = load_workspace_from_file(&probe_path, &PackageConfig::default())?;
    let linked = link_workspace_to_source(&ws);
    let probe_unit = compile_source_with_mode(
        "probe_reactive_release",
        &linked,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(
        !probe_unit.has_errors(),
        "probe_reactive.zed failed Release compilation"
    );
    Ok(())
}

#[test]
fn test_02_fail_closed_negative_control_corrupted_node_input_wiring() -> TestRes {
    let (before, it) = build_non_topo_scaling_module(1)?;
    let res = specialize_rc_ownership(&before, &it, &RcSpecConfig::default())?;
    assert_eq!(res.stats.functions_specialized, 1);
    let ok_rep = verify_rc_spec_cert(&before, &res.module, &it, &res.cert)?;
    assert_eq!(ok_rep.grade, Grade::Proved);

    // Tamper with an input edge of an Add node inside `res.module`'s main function (`f1`),
    // rebuild a matching digest commitment, and prove `verify_rc_spec_cert` STILL rejects it
    // fail-closed with `node input edge wiring mismatch` even on a non-topological region!
    let mut tampered = res.module.clone();
    let mut mutated = false;
    let main_body = tampered.funcs.get(FuncId(1)).expect("main").body;
    let main_nodes = tampered.regions.get(main_body).expect("body").nodes.clone();
    for nid in main_nodes {
        if let Some(node) = tampered.nodes.get(nid)
            && node.kind == zed_zir::NodeKind::Prim(PrimOp::Add)
        {
            let start = node.inputs.start as usize;
            let a = tampered.value_pool[start];
            let b = tampered.value_pool[start + 1];
            if a != b {
                tampered.value_pool[start + 1] = a;
                mutated = true;
                break;
            }
        }
    }
    assert!(mutated, "failed to locate Add node to tamper");
    validate_module(&tampered)?;
    let tampered_cert = build_rc_spec_cert(&before, &tampered, &it, res.cert.clones.clone())?;
    let err = verify_rc_spec_cert(&before, &tampered, &it, &tampered_cert);
    assert!(
        matches!(
            err,
            Err(RcSpecCertError::CloneBodyMismatch {
                reason: "node input edge wiring mismatch",
                ..
            })
        ),
        "corrupted node input edge wiring was NOT rejected fail-closed: {err:?}"
    );
    Ok(())
}

#[test]
fn test_03_core0_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    let rep_linear = check_scaling_allocating(
        "fix_ump_rc_spec_non_topo_verify_linear",
        16,
        3,
        |n| build_non_topo_scaling_module(n).ok(),
        |opt| {
            let counts = if let Some((m, it)) = opt
                && let Ok(res) = specialize_rc_ownership(m, it, &RcSpecConfig::default())
                && let Ok(audit) = verify_rc_spec_cert(m, &res.module, it, &res.cert)
            {
                (res.stats.functions_specialized, audit.clones_verified)
            } else {
                (0, 0)
            };
            black_box(counts)
        },
    )?;
    assert_scaling_report(&rep_linear, BytesExpectation::MustAllocate, PREFERRED_RATIO);

    let rep_o1 = check_scaling(
        "fix_ump_rc_spec_cert_digest_o1",
        16,
        5,
        |_n| {
            (
                Digest::from_bytes([0x33_u8; 32]),
                Digest::from_bytes([0x44_u8; 32]),
                vec![RcSpecCloneEntry {
                    base_func: FuncId(0),
                    spec_func: FuncId(2),
                    param_sig: vec![StaticCard::Unique, StaticCard::Scalar],
                    self_recursive_remapped: false,
                }],
            )
        },
        |(bd, ad, clones)| {
            let mut acc = 0_u64;
            for _ in 0..256 {
                let d = compute_rc_spec_cert_digest(*bd, *ad, clones);
                acc = acc.wrapping_add(u64::from(d.as_bytes()[0]));
            }
            black_box(acc)
        },
    )?;
    assert_scaling_report(&rep_o1, BytesExpectation::ExpectZero, O1_MAX_RATIO);

    // Negative control 1: quadratic O(n^2) workload MUST fail check_scaling.
    let quad_res = check_scaling(
        "fix_ump_rc_spec_neg_ctrl_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        quad_res.is_err(),
        "quadratic negative control did not fail check_scaling: {quad_res:?}"
    );

    // Negative control 2: heap allocation inside ExpectZero MUST fail.
    let rep_alloc = check_scaling_allocating(
        "fix_ump_rc_spec_neg_ctrl_alloc_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        rep_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocation negative control failed to trigger ExpectZero error"
    );
    Ok(())
}
