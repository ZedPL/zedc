//! Wave P3 tests: safe depth-1 `Theta` small-helper cloning, nested-`Theta` and
//! `max_theta_nodes` negative controls, and 2-pass bottom-up call-DAG flattening.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    DEFAULT_MAX_GAMMA_PER_CALLEE, DEFAULT_MAX_INLINE_NODES, DEFAULT_MAX_THETA_PER_CALLEE,
    InlineSmallConfig, inline_small_helpers, sroa_loop_records, unpack_theta_aggregate_state,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ZirModule, ZirType, plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn count_direct_applies(m: &ZirModule, root: RegionId) -> usize {
    let mut stack = vec![root];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = m.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(nd) = m.nodes.get(nid) else {
                continue;
            };
            match nd.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(_),
                } => count += 1,
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(m.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for a in m.else_arms(arms).unwrap_or(&[]) {
                        stack.push(a.handler);
                    }
                    stack.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    count
}

/// Builds a cold-`Theta` varint-like helper: `if x < 128 { x + 1 } else { loop acc until 0 }`
/// called from inside a hot `Theta` loop in `main`.
fn build_cold_theta_helper_module() -> Result<ZirModule, Box<dyn Error>> {
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let pi = ParamSpec::new(fi());

    // Helper: varint_like(x)
    let (f_h, r_h, hp) = mb.begin_function(
        it.intern("varint_like"),
        std::slice::from_ref(&pi),
        false,
        sp(),
    )?;
    let (_, c128) = mb.emit_const(r_h, ConstVal::Int(Int::from(128)), fi(), sp())?;
    let (_, is_fast) = mb.emit_prim(r_h, PrimOp::Lt, &[hp[0], c128], fb(), sp())?;

    let (b_fast, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = mb.emit_const(b_fast, ConstVal::Int(Int::from(1)), fi(), sp())?;
    let (_, fast_v) = mb.emit_prim(b_fast, PrimOp::Add, &[hp[0], c1], fi(), sp())?;
    mb.set_region_results(b_fast, &[fast_v])?;

    let (b_slow, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tps) = mb.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone()])?;
    let (_, c0) = mb.emit_const(tb, ConstVal::Int(Int::from(0)), fi(), sp())?;
    let (_, c7) = mb.emit_const(tb, ConstVal::Int(Int::from(7)), fi(), sp())?;
    let (_, c1b) = mb.emit_const(tb, ConstVal::Int(Int::from(1)), fi(), sp())?;
    let (_, next_v) = mb.emit_prim(tb, PrimOp::Sub, &[tps[0], c7], fi(), sp())?;
    let (_, next_n) = mb.emit_prim(tb, PrimOp::Add, &[tps[1], c1b], fi(), sp())?;
    let (_, cont) = mb.emit_prim(tb, PrimOp::Gt, &[next_v, c0], fb(), sp())?;
    mb.set_region_results(tb, &[cont, next_v, next_n])?;
    let (_, z0) = mb.emit_const(b_slow, ConstVal::Int(Int::from(0)), fi(), sp())?;
    let (_, tout) = mb.emit_theta(b_slow, tb, &[hp[0], z0], &[fi(), fi()], sp())?;
    mb.set_region_results(b_slow, &[tout[1]])?;

    let (_, gout) = mb.emit_gamma(r_h, is_fast, &[], &[b_fast, b_slow], &[fi()], sp())?;
    mb.set_region_results(r_h, &[gout[0]])?;

    // Main: loops calling varint_like(i) inside an outer Theta.
    let (f_m, r_m, mp) =
        mb.begin_function(it.intern("main"), std::slice::from_ref(&pi), true, sp())?;
    mb.set_entry(f_m);
    let (otb, otps) = mb.create_region(RegionKind::ThetaBody, &[pi.clone(), pi])?;
    let (_, c1m) = mb.emit_const(otb, ConstVal::Int(Int::from(1)), fi(), sp())?;
    let (_, hv) = mb.emit_apply(otb, ApplyTarget::Direct(f_h), &[otps[0]], &[fi()], sp())?;
    let (_, acc2) = mb.emit_prim(otb, PrimOp::Add, &[otps[1], hv[0]], fi(), sp())?;
    let (_, i2) = mb.emit_prim(otb, PrimOp::Add, &[otps[0], c1m], fi(), sp())?;
    let (_, ocont) = mb.emit_prim(otb, PrimOp::Lt, &[i2, mp[0]], fb(), sp())?;
    mb.set_region_results(otb, &[ocont, i2, acc2])?;
    let (_, m0) = mb.emit_const(r_m, ConstVal::Int(Int::from(0)), fi(), sp())?;
    let (_, mout) = mb.emit_theta(r_m, otb, &[m0, m0], &[fi(), fi()], sp())?;
    mb.set_region_results(r_m, &[mout[1]])?;
    Ok(mb.finish())
}

#[test]
fn cold_theta_helper_inlines_cleanly_and_respects_max_theta_nodes_gate() -> TestRes {
    assert_eq!(DEFAULT_MAX_INLINE_NODES, 48);
    assert_eq!(DEFAULT_MAX_GAMMA_PER_CALLEE, 4);
    assert_eq!(DEFAULT_MAX_THETA_PER_CALLEE, 1);

    let orig = build_cold_theta_helper_module()?;
    validate_module(&orig)?;

    // 1. Default config (max_theta_nodes = 1): inlines cold-Theta helper into outer Theta!
    let mut m_inlined = orig.clone();
    let st = inline_small_helpers(&mut m_inlined, &InlineSmallConfig::default());
    assert_eq!(st.inlined_calls, 1);
    assert_eq!(st.inlined_in_theta, 1);
    validate_module(&m_inlined)?;
    let rc = plan_module_rc(&m_inlined)?;
    verify_rc_balance(&m_inlined, &rc)?;
    let main_body = m_inlined.funcs.get(FuncId(1)).ok_or("main")?.body;
    assert_eq!(count_direct_applies(&m_inlined, main_body), 0);

    // 2. Negative control: max_theta_nodes = 0 rejects the Theta helper as impure/special.
    let mut m_disabled = orig;
    let cfg_no_theta = InlineSmallConfig {
        max_theta_nodes: 0,
        ..InlineSmallConfig::default()
    };
    let st0 = inline_small_helpers(&mut m_disabled, &cfg_no_theta);
    assert_eq!(st0.inlined_calls, 0);
    assert_eq!(st0.skipped_impure_or_ports, 1);
    Ok(())
}

#[test]
fn nested_theta_and_two_theta_callees_are_rejected_correctly() -> TestRes {
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let pi = ParamSpec::new(fi());

    // Callee A: nested Theta inside Theta (depth 2) -> MUST ALWAYS be ImpureOrSpecial.
    let (f_nested, r_n, np) =
        mb.begin_function(it.intern("nested"), std::slice::from_ref(&pi), false, sp())?;
    let (tb_out, to_p) = mb.create_region(RegionKind::ThetaBody, std::slice::from_ref(&pi))?;
    let (tb_in, ti_p) = mb.create_region(RegionKind::ThetaBody, std::slice::from_ref(&pi))?;
    let (_, cf) = mb.emit_const(tb_in, ConstVal::Bool(false), fb(), sp())?;
    mb.set_region_results(tb_in, &[cf, ti_p[0]])?;
    let (_, inner_o) = mb.emit_theta(tb_out, tb_in, &[to_p[0]], &[fi()], sp())?;
    let (_, cf2) = mb.emit_const(tb_out, ConstVal::Bool(false), fb(), sp())?;
    mb.set_region_results(tb_out, &[cf2, inner_o[0]])?;
    let (_, out_n) = mb.emit_theta(r_n, tb_out, &[np[0]], &[fi()], sp())?;
    mb.set_region_results(r_n, &[out_n[0]])?;

    // Callee B: two sequential depth-1 Thetas -> TooLarge under max_theta_nodes = 1.
    let (f_two, r_t, tp) = mb.begin_function(
        it.intern("two_thetas"),
        std::slice::from_ref(&pi),
        false,
        sp(),
    )?;
    let (t1, t1p) = mb.create_region(RegionKind::ThetaBody, std::slice::from_ref(&pi))?;
    let (_, b1) = mb.emit_const(t1, ConstVal::Bool(false), fb(), sp())?;
    mb.set_region_results(t1, &[b1, t1p[0]])?;
    let (_, o1) = mb.emit_theta(r_t, t1, &[tp[0]], &[fi()], sp())?;
    let (t2, t2p) = mb.create_region(RegionKind::ThetaBody, std::slice::from_ref(&pi))?;
    let (_, b2) = mb.emit_const(t2, ConstVal::Bool(false), fb(), sp())?;
    mb.set_region_results(t2, &[b2, t2p[0]])?;
    let (_, o2) = mb.emit_theta(r_t, t2, &[o1[0]], &[fi()], sp())?;
    mb.set_region_results(r_t, &[o2[0]])?;

    let (f_m, r_m, mp) = mb.begin_function(it.intern("main"), &[pi], true, sp())?;
    mb.set_entry(f_m);
    let (_, a) = mb.emit_apply(r_m, ApplyTarget::Direct(f_nested), &[mp[0]], &[fi()], sp())?;
    let (_, b) = mb.emit_apply(r_m, ApplyTarget::Direct(f_two), &[a[0]], &[fi()], sp())?;
    mb.set_region_results(r_m, &[b[0]])?;
    let mut m = mb.finish();

    let st = inline_small_helpers(&mut m, &InlineSmallConfig::default());
    assert_eq!(st.inlined_calls, 0);
    assert_eq!(st.skipped_impure_or_ports, 1);
    assert_eq!(st.skipped_too_large, 1);

    // Even with max_theta_nodes = 4, nested Theta stays ImpureOrSpecial while two_thetas inlines!
    let cfg4 = InlineSmallConfig {
        max_theta_nodes: 4,
        ..InlineSmallConfig::default()
    };
    let st4 = inline_small_helpers(&mut m, &cfg4);
    assert_eq!(st4.inlined_calls, 1);
    assert!(st4.skipped_impure_or_ports >= 1);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn bottom_up_order_flattens_three_level_reverse_func_id_chain() -> TestRes {
    // Construct main(f0) -> mid2(f1) -> mid1(f2) -> leaf_theta(f3) in REVERSE FuncId order!
    // Without bottom-up ordering, a single forward sweep could only inline 1 level.
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let pi = ParamSpec::new(fi());

    let (f0, r0, p0) =
        mb.begin_function(it.intern("main"), std::slice::from_ref(&pi), true, sp())?;
    mb.set_entry(f0);
    let (f1, r1, p1) =
        mb.begin_function(it.intern("mid2"), std::slice::from_ref(&pi), false, sp())?;
    let (f2, r2, p2) =
        mb.begin_function(it.intern("mid1"), std::slice::from_ref(&pi), false, sp())?;
    let (f3, r3, p3) = mb.begin_function(
        it.intern("leaf_theta"),
        std::slice::from_ref(&pi),
        false,
        sp(),
    )?;

    // f3: small depth-1 Theta loop
    let (tb, tps) = mb.create_region(RegionKind::ThetaBody, &[pi])?;
    let (_, c1) = mb.emit_const(tb, ConstVal::Int(Int::from(1)), fi(), sp())?;
    let (_, v1) = mb.emit_prim(tb, PrimOp::Add, &[tps[0], c1], fi(), sp())?;
    let (_, stop) = mb.emit_const(tb, ConstVal::Bool(false), fb(), sp())?;
    mb.set_region_results(tb, &[stop, v1])?;
    let (_, o3) = mb.emit_theta(r3, tb, &[p3[0]], &[fi()], sp())?;
    mb.set_region_results(r3, &[o3[0]])?;

    // f2 -> f3
    let (_, o2) = mb.emit_apply(r2, ApplyTarget::Direct(f3), &[p2[0]], &[fi()], sp())?;
    mb.set_region_results(r2, &[o2[0]])?;
    // f1 -> f2
    let (_, o1) = mb.emit_apply(r1, ApplyTarget::Direct(f2), &[p1[0]], &[fi()], sp())?;
    mb.set_region_results(r1, &[o1[0]])?;
    // f0 -> f1
    let (_, o0) = mb.emit_apply(r0, ApplyTarget::Direct(f1), &[p0[0]], &[fi()], sp())?;
    mb.set_region_results(r0, &[o0[0]])?;

    let mut m = mb.finish();
    let st = inline_small_helpers(&mut m, &InlineSmallConfig::default());
    assert!(
        st.inlined_calls >= 3,
        "expected 3-level flattening, got {st:?}"
    );
    validate_module(&m)?;
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    let main_body = m.funcs.get(f0).ok_or("f0")?.body;
    assert_eq!(count_direct_applies(&m, main_body), 0);
    Ok(())
}

/// Regression tests for BUG-W2-01: `sroa_loop_records` and
/// `unpack_theta_aggregate_state` must join `init_val` and backedge field facts
/// so `Atom(Some("none"))` vs `Unknown`/`Mixed` widens to `ZirType::Unknown`
/// (`needs_rc() == true`) while `HeapRc` vs `UnboxedScalar` bails out.
fn build_theta_rec_mod(use_with: bool) -> Result<(ZirModule, RegionId), Box<dyn Error>> {
    let (mut it, mut mb) = (Interner::new(), ModuleBuilder::new());
    let (k_tag, k_opt, none_sym) = (it.intern("tag"), it.intern("opt"), it.intern("none"));
    let (f_none, f_mix) = (
        EdgeFact::typed(ZirType::Atom(Some(none_sym))),
        EdgeFact::typed(ZirType::Unknown),
    );
    let f_rec = EdgeFact::typed(ZirType::Record(vec![
        (k_tag, ZirType::Int),
        (k_opt, ZirType::Atom(Some(none_sym))),
    ]));
    let (f_m, r_m, mp) = mb.begin_function(
        it.intern("main"),
        &[ParamSpec::new(fi()), ParamSpec::new(f_mix.clone())],
        true,
        sp(),
    )?;
    mb.set_entry(f_m);
    let kt_f = EdgeFact::typed(ZirType::Atom(Some(k_tag)));
    let ko_f = EdgeFact::typed(ZirType::Atom(Some(k_opt)));
    let (_, kt0) = mb.emit_const(r_m, ConstVal::Atom(k_tag), kt_f.clone(), sp())?;
    let (_, ko0) = mb.emit_const(r_m, ConstVal::Atom(k_opt), ko_f.clone(), sp())?;
    let (_, v_none) = mb.emit_const(r_m, ConstVal::Atom(none_sym), f_none, sp())?;
    let (_, init_r) = mb.emit_prim(
        r_m,
        PrimOp::RecordMake,
        &[kt0, mp[0], ko0, v_none],
        f_rec.clone(),
        sp(),
    )?;
    let (tb, tps) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_rec.clone()), ParamSpec::new(f_mix.clone())],
    )?;
    let (_, cur_tag) = mb.emit_prim(tb, PrimOp::RecordGet(k_tag), &[tps[0]], fi(), sp())?;
    let next_r = if use_with {
        mb.emit_prim(
            tb,
            PrimOp::RecordWith(k_opt),
            &[tps[0], tps[1]],
            f_rec.clone(),
            sp(),
        )?
        .1
    } else {
        let (_, c1) = mb.emit_const(tb, ConstVal::Int(Int::from(1)), fi(), sp())?;
        let (_, nt) = mb.emit_prim(tb, PrimOp::Add, &[cur_tag, c1], fi(), sp())?;
        let (_, kt1) = mb.emit_const(tb, ConstVal::Atom(k_tag), kt_f, sp())?;
        let (_, ko1) = mb.emit_const(tb, ConstVal::Atom(k_opt), ko_f, sp())?;
        mb.emit_prim(
            tb,
            PrimOp::RecordMake,
            &[kt1, nt, ko1, tps[1]],
            f_rec.clone(),
            sp(),
        )?
        .1
    };
    let (_, stop) = mb.emit_const(tb, ConstVal::Bool(false), fb(), sp())?;
    mb.set_region_results(tb, &[stop, next_r, tps[1]])?;
    let (_, to) = mb.emit_theta(r_m, tb, &[init_r, mp[1]], &[f_rec, f_mix], sp())?;
    let (_, out_tag) = mb.emit_prim(r_m, PrimOp::RecordGet(k_tag), &[to[0]], fi(), sp())?;
    mb.set_region_results(r_m, &[out_tag])?;
    Ok((mb.finish(), tb))
}

#[test]
fn theta_sroa_and_unpack_widen_init_atom_with_mixed_backedge_for_rc_soundness() -> TestRes {
    for use_with in [false, true] {
        let (mut m, tb) = build_theta_rec_mod(use_with)?;
        if use_with {
            let rep = unpack_theta_aggregate_state(&mut m)?;
            assert!(rep.slots_unpacked >= 1, "expected Theta unpack: {rep:?}");
        } else {
            let rep = sroa_loop_records(&mut m)?;
            assert!(
                rep.record_makes_eliminated >= 1,
                "expected Theta SROA: {rep:?}"
            );
        }
        let body_reg = m.regions.get(tb).ok_or("missing theta body")?;
        assert_eq!(
            m.edge_fact(body_reg.params[0]).ok_or("tag")?.ty,
            ZirType::Int
        );
        let opt_fact = m.edge_fact(body_reg.params[1]).ok_or("opt")?;
        assert_eq!(opt_fact.ty, ZirType::Unknown);
        assert!(opt_fact.value_repr().needs_rc());
        validate_module(&m)?;
        let rc = plan_module_rc(&m)?;
        verify_rc_balance(&m, &rc)?;
    }
    Ok(())
}

#[test]
fn theta_sroa_and_unpack_bail_out_on_heap_rc_vs_unboxed_scalar_conflict() -> TestRes {
    let (mut it, mut mb) = (Interner::new(), ModuleBuilder::new());
    let k_x = it.intern("x");
    let f_str = EdgeFact::typed(ZirType::Str);
    let f_rec = EdgeFact::typed(ZirType::Record(vec![(k_x, ZirType::Str)]));
    let (f_m, r_m, mp) = mb.begin_function(
        it.intern("main"),
        &[ParamSpec::new(f_str.clone()), ParamSpec::new(fb())],
        true,
        sp(),
    )?;
    mb.set_entry(f_m);
    let kx_f = EdgeFact::typed(ZirType::Atom(Some(k_x)));
    let (_, kx0) = mb.emit_const(r_m, ConstVal::Atom(k_x), kx_f.clone(), sp())?;
    let (_, init_r) = mb.emit_prim(r_m, PrimOp::RecordMake, &[kx0, mp[0]], f_rec.clone(), sp())?;
    let (tb, tps) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_rec.clone()), ParamSpec::new(fb())],
    )?;
    let _ = mb.emit_prim(tb, PrimOp::RecordGet(k_x), &[tps[0]], f_str, sp())?;
    let (_, kx1) = mb.emit_const(tb, ConstVal::Atom(k_x), kx_f, sp())?;
    let (_, next_r) = mb.emit_prim(tb, PrimOp::RecordMake, &[kx1, tps[1]], f_rec.clone(), sp())?;
    let (_, stop) = mb.emit_const(tb, ConstVal::Bool(false), fb(), sp())?;
    mb.set_region_results(tb, &[stop, next_r, tps[1]])?;
    let (_, to) = mb.emit_theta(r_m, tb, &[init_r, mp[1]], &[f_rec, fb()], sp())?;
    mb.set_region_results(r_m, &[to[1]])?;
    let m0 = mb.finish();
    let mut m1 = m0.clone();
    assert_eq!(sroa_loop_records(&mut m1)?.record_makes_eliminated, 0);
    let mut m2 = m0;
    assert_eq!(unpack_theta_aggregate_state(&mut m2)?.slots_unpacked, 0);
    validate_module(&m1)?;
    validate_module(&m2)?;
    Ok(())
}
