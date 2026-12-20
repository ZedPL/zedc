//! Hardware-PMU `1x -> 8x` scaling benchmarks, bit-exact digest preservation,
//! and fail-closed negative controls for sparse `control_capture_deps` in
//! `crates/zed-zir/src/hash/captures.rs`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling,
};
use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::hash::alpha_hash_funcs;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, KeyPath, LineageTransform, ModuleBuilder, OriginDescriptor,
    ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ValueKeyPath, ZirError, ZirModule, ZirType,
    alpha_hash_module, alpha_hash_module_with_funcs, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SMALL_FUNCS: usize = 16;
const LARGE_FUNCS: usize = 128;
const PURE_STEPS_PER_FUNC: usize = 24;

fn report_and_assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[pmu-hash-captures] {}: n={}..{} metric={:?} work={:.2}x ({}->{}) bytes={:.2}x ({}->{})",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    assert!(
        !rep.above_preferred,
        "{} exceeded {PREFERRED_RATIO:.1}x preferred ratio: work={:.2}x, bytes={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
    Ok(())
}

fn emit_capturing_gamma(
    b: &mut ModuleBuilder,
    parent_reg: RegionId,
    outer_a: ValueId,
    outer_b: ValueId,
    salt: i64,
    span: Span,
) -> Result<ValueId, ZirError> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, pred) = b.emit_const(parent_reg, ConstVal::Bool(salt % 2 == 0), bool_f, span)?;

    let (r_then, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_then) = b.emit_const(
        r_then,
        ConstVal::Int(Int::from(salt + 3)),
        int_f.clone(),
        span,
    )?;
    let (_, s_then) = b.emit_prim(r_then, PrimOp::Add, &[outer_a, c_then], int_f.clone(), span)?;
    let (_, s_then2) = b.emit_prim(r_then, PrimOp::Add, &[s_then, outer_b], int_f.clone(), span)?;
    b.set_region_results(r_then, &[s_then2])?;

    let (r_else, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_else) = b.emit_const(
        r_else,
        ConstVal::Int(Int::from(salt + 7)),
        int_f.clone(),
        span,
    )?;
    let (_, s_else) = b.emit_prim(r_else, PrimOp::Mul, &[outer_b, c_else], int_f.clone(), span)?;
    b.set_region_results(r_else, &[s_else])?;

    let (_, outs) = b.emit_gamma(
        parent_reg,
        pred,
        &[],
        &[r_then, r_else],
        std::slice::from_ref(&int_f),
        span,
    )?;
    Ok(outs[0])
}

fn emit_function_body(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    idx: usize,
    with_capture_gamma: bool,
    extra_delta: i64,
    span: Span,
) -> Result<(FuncId, RegionId), ZirError> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let fname = interner.intern(&format!("f_{idx}"));
    let (fid, reg, ps) =
        b.begin_function(fname, &[ParamSpec::new(int_f.clone())], idx == 0, span)?;
    let mut cur = ps[0];
    let mut outer_a = cur;
    for step in 0..PURE_STEPS_PER_FUNC {
        let val = (idx as i64) * 31 + (step as i64) + extra_delta;
        let (_, c) = b.emit_const(reg, ConstVal::Int(Int::from(val)), int_f.clone(), span)?;
        let (_, nxt) = b.emit_prim(reg, PrimOp::Add, &[cur, c], int_f.clone(), span)?;
        if step == PURE_STEPS_PER_FUNC / 2 {
            outer_a = nxt;
        }
        cur = nxt;
    }
    let final_val = if with_capture_gamma {
        emit_capturing_gamma(b, reg, outer_a, cur, idx as i64, span)?
    } else {
        cur
    };
    b.set_region_results(reg, &[final_val])?;
    Ok((fid, reg))
}

fn build_sparse_control_module_res(
    func_count: usize,
    control_stride: Option<usize>,
    reverse_func_order: bool,
    extra_delta: i64,
) -> Result<(ZirModule, Interner, Vec<RegionId>), ZirError> {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let mut entry_fid = FuncId(0);
    let mut control_regions = Vec::new();

    let indices: Vec<usize> = if reverse_func_order {
        (0..func_count).rev().collect()
    } else {
        (0..func_count).collect()
    };

    for idx in indices {
        let with_gamma = match control_stride {
            None => false,
            Some(0) => idx + 1 == func_count,
            Some(stride) => idx + 1 == func_count || idx % stride == 0,
        };
        let (fid, reg) =
            emit_function_body(&mut b, &mut interner, idx, with_gamma, extra_delta, span)?;
        if idx == 0 {
            entry_fid = fid;
        }
        if with_gamma {
            control_regions.push(reg);
        }
    }
    b.set_entry(entry_fid);
    let m = b.finish();
    validate_module(&m)?;
    Ok((m, interner, control_regions))
}

fn build_single_high_id_control_module(func_count: usize) -> (ZirModule, Interner) {
    let res = build_sparse_control_module_res(func_count, Some(0), false, 0);
    assert!(res.is_ok(), "single high-ID module build failed: {res:?}");
    let (m, interner, _) = res.unwrap_or_else(|_| (ZirModule::new(), Interner::new(), Vec::new()));
    (m, interner)
}

fn build_strided_control_module(func_count: usize) -> (ZirModule, Interner) {
    let res = build_sparse_control_module_res(func_count, Some(16), false, 0);
    assert!(res.is_ok(), "strided control module build failed: {res:?}");
    let (m, interner, _) = res.unwrap_or_else(|_| (ZirModule::new(), Interner::new(), Vec::new()));
    (m, interner)
}

fn build_flat_no_control_module(func_count: usize) -> (ZirModule, Interner) {
    let res = build_sparse_control_module_res(func_count, None, false, 0);
    assert!(res.is_ok(), "flat module build failed: {res:?}");
    let (m, interner, _) = res.unwrap_or_else(|_| (ZirModule::new(), Interner::new(), Vec::new()));
    (m, interner)
}

fn check_alpha_hash_module_single_high_id_scaling() -> TestRes {
    let rep = check_scaling(
        "zir_alpha_hash_module_single_high_id_control_16_128",
        SMALL_FUNCS,
        LARGE_FUNCS,
        build_single_high_id_control_module,
        |(m, interner)| {
            let res = alpha_hash_module(m, interner);
            assert!(res.is_ok());
            if let Ok(d) = res {
                black_box(d);
            }
        },
    )?;
    report_and_assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn check_alpha_hash_funcs_strided_control_scaling() -> TestRes {
    let rep = check_scaling(
        "zir_alpha_hash_funcs_strided_control_16_128",
        SMALL_FUNCS,
        LARGE_FUNCS,
        build_strided_control_module,
        |(m, interner)| {
            let res = alpha_hash_funcs(m, interner);
            assert!(res.is_ok());
            if let Ok(map) = res {
                black_box(map.len());
            }
        },
    )?;
    report_and_assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn check_alpha_hash_flat_no_control_scaling() -> TestRes {
    let rep = check_scaling(
        "zir_alpha_hash_module_flat_no_control_16_128",
        SMALL_FUNCS,
        LARGE_FUNCS,
        build_flat_no_control_module,
        |(m, interner)| {
            let res = alpha_hash_module(m, interner);
            assert!(res.is_ok());
            if let Ok(d) = res {
                black_box(d);
            }
        },
    )?;
    report_and_assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn check_bit_exact_digest_preservation() -> TestRes {
    let (m_fwd, i_fwd, ctrl_regs) =
        build_sparse_control_module_res(SMALL_FUNCS, Some(4), false, 0)?;
    let (m_rev, i_rev, _) = build_sparse_control_module_res(SMALL_FUNCS, Some(4), true, 0)?;
    let (m_mut, i_mut, _) = build_sparse_control_module_res(SMALL_FUNCS, Some(4), false, 1)?;

    let (d_fwd, f_fwd) = alpha_hash_module_with_funcs(&m_fwd, &i_fwd)?;
    let d_rev = alpha_hash_module(&m_rev, &i_rev)?;
    let d_mut = alpha_hash_module(&m_mut, &i_mut)?;
    assert_eq!(
        d_fwd, d_rev,
        "function declaration reordering changed digest"
    );
    assert_ne!(
        d_fwd, d_mut,
        "captured outer value mutation must change digest"
    );

    let f_direct = alpha_hash_funcs(&m_fwd, &i_fwd)?;
    assert_eq!(f_fwd.len(), f_direct.len());
    for (fid, _) in m_fwd.funcs.iter_enumerated() {
        assert_eq!(f_fwd.get(fid), f_direct.get(fid));
    }

    // Reverse nodes in every control region so each Gamma appears BEFORE its
    // captured outer producers; sparse control_capture_deps must restore order.
    let mut m_reordered = m_fwd.clone();
    for rid in ctrl_regs {
        if let Some(reg) = m_reordered.regions.get_mut(rid) {
            reg.nodes.reverse();
        }
    }
    validate_module(&m_reordered)?;
    let d_reordered = alpha_hash_module(&m_reordered, &i_fwd)?;
    assert_eq!(
        d_fwd, d_reordered,
        "reversed control-capture region must preserve bit-exact digest"
    );
    Ok(())
}

fn check_nested_and_keypath_capture_preservation() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("nested_kp"),
        &[ParamSpec::new(int_f.clone())],
        true,
        span,
    )?;
    b.set_entry(fid);
    let (_, c1) = b.emit_const(r0, ConstVal::Int(Int::from(11)), int_f.clone(), span)?;
    let (_, outer_val) = b.emit_prim(r0, PrimOp::Add, &[ps[0], c1], int_f.clone(), span)?;
    let (_, p1) = b.emit_const(r0, ConstVal::Bool(true), bool_f.clone(), span)?;

    let (r_outer_then, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, p2) = b.emit_const(r_outer_then, ConstVal::Bool(false), bool_f, span)?;
    let (_, mid_val) = b.emit_prim(
        r_outer_then,
        PrimOp::Add,
        &[outer_val, outer_val],
        int_f.clone(),
        span,
    )?;

    let (r_inner_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, inner_sum) = b.emit_prim(
        r_inner_t,
        PrimOp::Add,
        &[mid_val, outer_val],
        int_f.clone(),
        span,
    )?;
    b.set_region_results(r_inner_t, &[inner_sum])?;

    let (r_inner_e, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, inner_c) = b.emit_const(r_inner_e, ConstVal::Int(Int::from(5)), int_f.clone(), span)?;
    b.set_region_results(r_inner_e, &[inner_c])?;

    let (_, inner_out) = b.emit_gamma(
        r_outer_then,
        p2,
        &[],
        &[r_inner_t, r_inner_e],
        std::slice::from_ref(&int_f),
        span,
    )?;
    b.set_region_results(r_outer_then, &[inner_out[0]])?;

    let (r_outer_else, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, else_c) = b.emit_const(
        r_outer_else,
        ConstVal::Int(Int::from(9)),
        int_f.clone(),
        span,
    )?;
    b.set_region_results(r_outer_else, &[else_c])?;

    let (_, outer_out) = b.emit_gamma(
        r0,
        p1,
        &[],
        &[r_outer_then, r_outer_else],
        std::slice::from_ref(&int_f),
        span,
    )?;
    b.set_region_results(r0, &[outer_out[0]])?;

    let mut m = b.finish();
    // Attach a ValueKeyPath on `inner_c` referencing `outer_val` to exercise
    // sparse `region_kp_deps` capture recording across nested regions.
    m.keypaths.push(ValueKeyPath::derived(
        inner_c,
        outer_val,
        LineageTransform::Preserve,
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ));
    validate_module(&m)?;
    let d1 = alpha_hash_module(&m, &interner)?;

    let mut m_rev = m.clone();
    if let Some(reg) = m_rev.regions.get_mut(r0) {
        reg.nodes.reverse();
    }
    validate_module(&m_rev)?;
    let d2 = alpha_hash_module(&m_rev, &interner)?;
    assert_eq!(
        d1, d2,
        "nested + keypath capture hash must be order-independent"
    );
    assert!(!m.nodes.is_empty() && r0.index() == 0);
    Ok(())
}

fn check_negative_controls() -> TestRes {
    let quad_work = check_scaling(
        "neg_control_quadratic_work",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_work, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic work negative control must fail closed, got {quad_work:?}"
    );

    let quad_bytes = check_scaling(
        "neg_control_quadratic_bytes",
        16,
        128,
        |n| n,
        |&n| {
            let v: Vec<u64> = vec![0u64; n * n * 4];
            black_box(v.len());
        },
    );
    assert!(
        matches!(
            quad_bytes,
            Err(BenchError::BytesLimitExceeded { .. } | BenchError::WorkLimitExceeded { .. })
        ),
        "quadratic allocation negative control must fail closed, got {quad_bytes:?}"
    );

    let alloc_rep = check_scaling(
        "neg_control_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "unexpected heap allocation must fail ExpectZero"
    );

    let zero_alloc_rep = check_scaling(
        "neg_control_zero_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(i as u64);
            }
            black_box(acc);
        },
    )?;
    assert!(
        zero_alloc_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "zero heap allocation must fail MustAllocate"
    );
    Ok(())
}

/// Runs all sparse capture-dependency PMU `1x -> 8x` scaling benchmarks,
/// bit-exact digest preservation checks, and fail-closed negative controls
/// sequentially so `CountingAllocator` is never contended.
#[test]
fn perf_hash_captures_scaling_pmu_suite() -> TestRes {
    check_bit_exact_digest_preservation()?;
    check_nested_and_keypath_capture_preservation()?;
    check_alpha_hash_module_single_high_id_scaling()?;
    check_alpha_hash_funcs_strided_control_scaling()?;
    check_alpha_hash_flat_no_control_scaling()?;
    check_negative_controls()?;
    Ok(())
}
