//! Rust oracle builders and fail-closed PMU negative controls for `port_zir_rc_perceus_pmu`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, ScalingReport, WorkExpectation, black_box, check_scaling,
    check_scaling_allocating, keep,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, OwnershipMode, ParamSpec,
    PrimOp, RegionKind, ZirModule, ZirType, encode_binary, plan_module_rc, verify_rc_balance,
};

/// Verified Rust `zed-zir` oracle expectation for a single binary-encoded ZIR module.
pub struct RcOracleCase {
    pub name: &'static str,
    pub zir_bin: Vec<u8>,
    pub dups: usize,
    pub drops: usize,
    pub reuses: usize,
    pub restitutes: usize,
    pub dismantle_takes: usize,
    pub drop_residuals: usize,
    pub func0_borrowed_count: usize,
}

fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn ft2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}
fn fa_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn finalize_case(
    name: &'static str,
    m: &ZirModule,
    it: &Interner,
) -> Result<RcOracleCase, Box<dyn Error>> {
    let plan = plan_module_rc(m)?;
    verify_rc_balance(m, &plan)?;
    let st = plan.rc_stats();
    let f0_borrowed = plan
        .func_params(FuncId(0))
        .iter()
        .filter(|&&mode| mode == OwnershipMode::Borrowed)
        .count();
    Ok(RcOracleCase {
        name,
        zir_bin: encode_binary(m, it)?,
        dups: st.dups,
        drops: st.drops,
        reuses: st.reuses,
        restitutes: st.restitutes,
        dismantle_takes: st.dismantle_takes,
        drop_residuals: st.drop_residuals,
        func0_borrowed_count: f0_borrowed,
    })
}

fn build_borrow_elision_oracle() -> Result<RcOracleCase, Box<dyn Error>> {
    let mut it = Interner::new();
    let (s_len, s_id, s_main, s_a) = (
        it.intern("read_len"),
        it.intern("id_arr"),
        it.intern("borrow_main"),
        it.intern("a"),
    );
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (f_len, r_len, ps_len) =
        b.begin_function(s_len, &[ParamSpec::named(s_a, fa_int())], false, sp)?;
    let (_, v_len) = b.emit_prim(r_len, PrimOp::ArrayLen, &[ps_len[0]], fi(), sp)?;
    b.set_region_results(r_len, &[v_len])?;

    let (f_id, r_id, ps_id) =
        b.begin_function(s_id, &[ParamSpec::named(s_a, fa_int())], false, sp)?;
    b.set_region_results(r_id, &[ps_id[0]])?;

    let (f_main, r_main, ps_m) =
        b.begin_function(s_main, &[ParamSpec::named(s_a, fa_int())], true, sp)?;
    let _ = b.emit_apply(r_main, ApplyTarget::Direct(f_len), &[ps_m[0]], &[fi()], sp)?;
    let _ = b.emit_apply(r_main, ApplyTarget::Direct(f_len), &[ps_m[0]], &[fi()], sp)?;
    let (_, out) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_id),
        &[ps_m[0]],
        &[fa_int()],
        sp,
    )?;
    b.set_region_results(r_main, &[out[0]])?;
    b.set_entry(f_main);
    let m = b.finish();
    finalize_case("borrow_elision", &m, &it)
}

fn build_gamma_drop_oracle() -> Result<RcOracleCase, Box<dyn Error>> {
    let mut it = Interner::new();
    let (s_main, s_c, s_t) = (it.intern("gamma_main"), it.intern("cond"), it.intern("t"));
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (f0, r0, ps) = b.begin_function(
        s_main,
        &[ParamSpec::named(s_c, fb()), ParamSpec::named(s_t, ft2())],
        true,
        sp,
    )?;
    let (r_then, pt_then) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(ft2())])?;
    b.set_region_results(r_then, &[pt_then[0]])?;
    let (r_else, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(ft2())])?;
    let (_, v7) = b.emit_const(r_else, ConstVal::Int(Int::from(7)), fi(), sp)?;
    let (_, v10) = b.emit_const(r_else, ConstVal::Int(Int::from(10)), fi(), sp)?;
    let (_, vf) = b.emit_prim(r_else, PrimOp::TupleMake, &[v7, v10], ft2(), sp)?;
    b.set_region_results(r_else, &[vf])?;
    let (_, outs) = b.emit_gamma(r0, ps[0], &[ps[1]], &[r_then, r_else], &[ft2()], sp)?;
    b.set_region_results(r0, &[outs[0]])?;
    b.set_entry(f0);
    let m = b.finish();
    finalize_case("gamma_drop", &m, &it)
}

fn build_theta_reuse_oracle() -> Result<RcOracleCase, Box<dyn Error>> {
    let mut it = Interner::new();
    let (s_main, s_n, s_t) = (it.intern("theta_main"), it.intern("n"), it.intern("t"));
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (f0, r0, ps) = b.begin_function(
        s_main,
        &[ParamSpec::named(s_n, fi()), ParamSpec::named(s_t, ft2())],
        true,
        sp,
    )?;
    let (rb, bps) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(ft2())],
    )?;
    let (_, v1) = b.emit_const(rb, ConstVal::Int(Int::from(1)), fi(), sp)?;
    let (_, vni) = b.emit_prim(rb, PrimOp::Sub, &[bps[0], v1], fi(), sp)?;
    let (_, v0) = b.emit_const(rb, ConstVal::Int(Int::from(0)), fi(), sp)?;
    let (_, vc) = b.emit_prim(rb, PrimOp::Gt, &[vni, v0], fb(), sp)?;
    let (_, vx) = b.emit_prim(rb, PrimOp::TupleGet(0), &[bps[1]], fi(), sp)?;
    let (_, vy) = b.emit_prim(rb, PrimOp::TupleGet(1), &[bps[1]], fi(), sp)?;
    let (_, vx2) = b.emit_prim(rb, PrimOp::Add, &[vx, v1], fi(), sp)?;
    let (_, vt2) = b.emit_prim(rb, PrimOp::TupleMake, &[vx2, vy], ft2(), sp)?;
    b.set_region_results(rb, &[vc, vni, vt2])?;
    let (_, outs) = b.emit_theta(r0, rb, &[ps[0], ps[1]], &[fi(), ft2()], sp)?;
    b.set_region_results(r0, &[outs[1]])?;
    b.set_entry(f0);
    let m = b.finish();
    finalize_case("theta_reuse", &m, &it)
}

fn build_else_handle_oracle() -> Result<RcOracleCase, Box<dyn Error>> {
    let mut it = Interner::new();
    let (s_main, s_t, s_fail) = (it.intern("else_main"), it.intern("t"), it.intern("fail"));
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (f0, r0, ps) = b.begin_function(s_main, &[ParamSpec::named(s_t, ft2())], true, sp)?;
    let (rb, bps) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(ft2())])?;
    b.set_region_results(rb, &[bps[0]])?;
    let (ra, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(fi()), ParamSpec::new(ft2())],
    )?;
    let (_, v42) = b.emit_const(ra, ConstVal::Int(Int::from(42)), fi(), sp)?;
    let (_, vr) = b.emit_prim(ra, PrimOp::TupleMake, &[v42, v42], ft2(), sp)?;
    b.set_region_results(ra, &[vr])?;
    let arm = ElseArm {
        atom: s_fail,
        handler: ra,
    };
    let (_, outs) = b.emit_else_handle(r0, rb, &[arm], None, &[ps[0]], &[ft2()], sp)?;
    b.set_region_results(r0, &[outs[0]])?;
    b.set_entry(f0);
    let m = b.finish();
    finalize_case("else_handle", &m, &it)
}

fn build_reuse_pair_oracle() -> Result<RcOracleCase, Box<dyn Error>> {
    let mut it = Interner::new();
    let (s_main, s_t) = (it.intern("reuse_main"), it.intern("t"));
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (f0, r0, ps) = b.begin_function(s_main, &[ParamSpec::named(s_t, ft2())], true, sp)?;
    let (_, vx) = b.emit_prim(r0, PrimOp::TupleGet(0), &[ps[0]], fi(), sp)?;
    let (_, vy) = b.emit_prim(r0, PrimOp::TupleGet(1), &[ps[0]], fi(), sp)?;
    let (_, vn) = b.emit_prim(r0, PrimOp::TupleMake, &[vy, vx], ft2(), sp)?;
    b.set_region_results(r0, &[vn])?;
    b.set_entry(f0);
    let m = b.finish();
    finalize_case("reuse_pair", &m, &it)
}

/// Builds all 5 Rust `zed-zir` oracle cases covering borrow elision, `Gamma`, `Theta`, `ElseHandle`,
/// and reuse-token pairing.
pub fn build_rc_oracle_cases() -> Result<Vec<RcOracleCase>, Box<dyn Error>> {
    Ok(vec![
        build_borrow_elision_oracle()?,
        build_gamma_drop_oracle()?,
        build_theta_reuse_oracle()?,
        build_else_handle_oracle()?,
        build_reuse_pair_oracle()?,
    ])
}

/// Fail-closed PMU negative controls proving quadratic work, unexpected allocation, unexpected zero
/// bytes, and sublinear violation are all rejected by `zed-benchkit`.
pub fn run_pmu_negative_controls(rep_zlin: &ScalingReport) -> Result<(), Box<dyn Error>> {
    let quad = check_scaling(
        "neg_quadratic_rc",
        64,
        5,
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let bad = check_scaling_allocating("neg_alloc_rc", 128, 5, |n| n, |&n| keep(&vec![1_u64; n]))?;
    let e0 = bad.assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(e0, Err(BenchError::UnexpectedAllocation { .. })));
    let e1 = rep_zlin.assert_bytes(BytesExpectation::MustAllocate);
    assert!(matches!(e1, Err(BenchError::UnexpectedZeroBytes { .. })));

    let sub = check_scaling(
        "neg_sublinear_rc",
        256,
        5,
        |n| n,
        |&n| {
            let mut s = 1_u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    let e2 = sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 });
    assert!(matches!(e2, Err(BenchError::SublinearLimitExceeded { .. })));
    Ok(())
}
