//! Regression test ensuring `fuse_string_builders_validated` runs in strict `O(N)` time
//! on deeply nested `if / else if` (`Gamma`) chains inside a multi-slot `Theta` loop
//! (reproducing the exponential `O(R^D)` blowup on `genie/tests/m1_net_test.zed`), and
//! also rejects illegal reads of the tracked accumulator inside pass-through branches.

#![forbid(unsafe_code)]

use std::error::Error;
use std::time::Instant;

use zed_intern::Interner;
use zed_opt::fuse_string_builders_validated;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType,
    validate_module,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;

/// Builds a `Theta` with 6 loop-carried slots (5 `int`s + 1 `Utf8String` accumulator at slot 5)
/// containing a `depth`-deep chain of nested `Gamma` nodes (each returning all 6 slots).
/// At the deepest leaf, appends `"x"` to the accumulator; if `leak_in_passthrough` is `true`,
/// one pass-through branch also reads `StrByteLen(acc)`, which MUST fail closed.
fn build_deep_gamma_theta(depth: usize, leak_in_passthrough: bool) -> Res<zed_zir::ZirModule> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);

    let main_n = it.intern("main");
    let (fid, rid, ps) = b.begin_function(main_n, &[ParamSpec::new(bool_f.clone())], true, sp)?;
    b.set_entry(fid);
    let flag = ps[0];

    let (_, z) = b.emit_const(rid, ConstVal::Int(0.into()), int_f.clone(), sp)?;
    let (_, emp) = b.emit_const(rid, ConstVal::Str(String::new()), str_f.clone(), sp)?;

    let slot_facts = vec![
        int_f.clone(),
        int_f.clone(),
        int_f.clone(),
        int_f.clone(),
        int_f.clone(),
        str_f.clone(),
    ];
    let slot_specs: Vec<ParamSpec> = slot_facts.iter().cloned().map(ParamSpec::new).collect();
    let (tbody, tps) = b.create_region(RegionKind::ThetaBody, &slot_specs)?;

    // Build nested Gamma chain bottom-up: each level has `f_br` (pass-through) and `t_br` (nested).
    let mut regions: Vec<(RegionId, RegionId)> = Vec::with_capacity(depth);
    for _ in 0..depth {
        let (f_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (t_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        regions.push((f_br, t_br));
    }

    // Innermost `t_br`: append `"x"` to `tps[5]`.
    let leaf_t = regions[depth - 1].1;
    let (_, ch) = b.emit_const(leaf_t, ConstVal::Str("x".into()), str_f.clone(), sp)?;
    let (_, app) = b.emit_prim(leaf_t, PrimOp::SeqConcat, &[tps[5], ch], str_f.clone(), sp)?;
    let mut leaf_res = tps.clone();
    leaf_res[5] = app;
    b.set_region_results(leaf_t, &leaf_res)?;

    // Populate `f_br` pass-through branches and link each outer `t_br` to its inner Gamma.
    let mut inner_outs: Vec<ValueId> = Vec::new();
    for lvl in (0..depth).rev() {
        let (f_br, t_br) = regions[lvl];
        if lvl == 0 && leak_in_passthrough {
            // Illegal read of `acc` inside pass-through branch (must prevent fusion).
            let (_, _len) = b.emit_prim(f_br, PrimOp::StrByteLen, &[tps[5]], int_f.clone(), sp)?;
        }
        b.set_region_results(f_br, &tps)?;
        if lvl + 1 < depth {
            b.set_region_results(t_br, &inner_outs)?;
        }
        let host = if lvl == 0 { tbody } else { regions[lvl - 1].1 };
        let (_, g_outs) = b.emit_gamma(host, flag, &[], &[f_br, t_br], &slot_facts, sp)?;
        inner_outs = g_outs;
    }

    let (_, cont) = b.emit_const(tbody, ConstVal::Bool(false), bool_f, sp)?;
    let mut tres = vec![cont];
    tres.extend_from_slice(&inner_outs);
    b.set_region_results(tbody, &tres)?;

    let (_, touts) = b.emit_theta(rid, tbody, &[z, z, z, z, z, emp], &slot_facts, sp)?;
    b.set_region_results(rid, &[touts[5]])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn deep_gamma_theta_builder_is_linear_and_rejects_passthrough_reads() -> Res {
    // Depth 14 with 6 loop-carried slots: `O(R^D)` blew up to >10^14 calls; `O(N)` finishes in <50ms.
    let mut m = build_deep_gamma_theta(14, false)?;
    let t0 = Instant::now();
    let rep = fuse_string_builders_validated(&mut m);
    assert!(
        t0.elapsed().as_secs() < 2,
        "deep Gamma theta builder must run in linear time, took {:?}",
        t0.elapsed()
    );
    assert_eq!(rep.theta_builders_fused, 1);
    validate_module(&m)?;

    // Soundness control: pass-through branch reading `StrByteLen(acc)` MUST NOT fuse.
    let mut m_leak = build_deep_gamma_theta(14, true)?;
    let rep_leak = fuse_string_builders_validated(&mut m_leak);
    assert_eq!(
        rep_leak.theta_builders_fused, 0,
        "pass-through branch reading tracked accumulator must block fusion"
    );
    Ok(())
}

#[test]
fn theta_builder_negative_controls_reject_gamma_input_else_leak_dup_result_and_mismatch() -> Res {
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);

    // Case 1: Gamma takes `acc` directly as a Gamma input (`uses_tracked == true` on Gamma).
    {
        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            it.intern("main"),
            &[ParamSpec::new(bool_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, emp) = b.emit_const(rid, ConstVal::Str(String::new()), str_f.clone(), sp)?;
        let (tb, tps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f.clone())])?;
        let (fb, fbp) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
        b.set_region_results(fb, &[fbp[0]])?;
        let (trb, trp) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
        let (_, x) = b.emit_const(trb, ConstVal::Str("a".into()), str_f.clone(), sp)?;
        let (_, app) = b.emit_prim(trb, PrimOp::SeqConcat, &[trp[0], x], str_f.clone(), sp)?;
        b.set_region_results(trb, &[app])?;
        let (_, go) = b.emit_gamma(
            tb,
            ps[0],
            &[tps[0]],
            &[fb, trb],
            std::slice::from_ref(&str_f),
            sp,
        )?;
        let (_, cont) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(tb, &[cont, go[0]])?;
        let (_, to) = b.emit_theta(rid, tb, &[emp], std::slice::from_ref(&str_f), sp)?;
        b.set_region_results(rid, &[to[0]])?;
        let mut m = b.finish();
        validate_module(&m)?;
        assert_eq!(
            fuse_string_builders_validated(&mut m).theta_builders_fused,
            0
        );
    }

    // Case 2: Child ElseHandle reads `acc` in its body (hits `region_uses_any` -> true).
    {
        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(it.intern("main"), &[], true, sp)?;
        b.set_entry(fid);
        let (_, emp) = b.emit_const(rid, ConstVal::Str(String::new()), str_f.clone(), sp)?;
        let (tb, tps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f.clone())])?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        b.set_region_results(eb, &[tps[0]])?;
        let (_, _eo) =
            b.emit_else_handle(tb, eb, &[], None, &[], std::slice::from_ref(&str_f), sp)?;
        let (_, x) = b.emit_const(tb, ConstVal::Str("a".into()), str_f.clone(), sp)?;
        let (_, app) = b.emit_prim(tb, PrimOp::SeqConcat, &[tps[0], x], str_f.clone(), sp)?;
        let (_, cont) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(tb, &[cont, app])?;
        let (_, to) = b.emit_theta(rid, tb, &[emp], std::slice::from_ref(&str_f), sp)?;
        b.set_region_results(rid, &[to[0]])?;
        let mut m = b.finish();
        validate_module(&m)?;
        assert_eq!(
            fuse_string_builders_validated(&mut m).theta_builders_fused,
            0
        );
    }

    // Case 3: Gamma branches disagree on which result slot returns `tracked` + duplicate tracked
    // return (`hit.is_some()`), plus Gamma-guarded Theta where `f_br` returns non-`init_str`.
    {
        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            it.intern("main"),
            &[ParamSpec::new(bool_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, emp) = b.emit_const(rid, ConstVal::Str(String::new()), str_f.clone(), sp)?;
        let (_, alt) = b.emit_const(rid, ConstVal::Str("z".into()), str_f.clone(), sp)?;

        let (tb, tps) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(str_f.clone()), ParamSpec::new(str_f.clone())],
        )?;
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, x0) = b.emit_const(g0, ConstVal::Str("a".into()), str_f.clone(), sp)?;
        let (_, a0) = b.emit_prim(g0, PrimOp::SeqConcat, &[tps[0], x0], str_f.clone(), sp)?;
        b.set_region_results(g0, &[a0, alt])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g1, &[alt, tps[0]])?;
        let (_, go) = b.emit_gamma(
            tb,
            ps[0],
            &[],
            &[g0, g1],
            &[str_f.clone(), str_f.clone()],
            sp,
        )?;
        let (_, cont) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(tb, &[cont, go[0], go[1]])?;

        // Wrap in outer Gamma where false branch returns `alt != emp`.
        let (ofb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ofb, &[alt])?;
        let (otb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, to) = b.emit_theta(otb, tb, &[emp, alt], &[str_f.clone(), str_f.clone()], sp)?;
        b.set_region_results(otb, &[to[0]])?;
        let (_, ogo) = b.emit_gamma(
            rid,
            ps[0],
            &[],
            &[ofb, otb],
            std::slice::from_ref(&str_f),
            sp,
        )?;
        b.set_region_results(rid, &[ogo[0]])?;
        let mut m = b.finish();
        validate_module(&m)?;
        assert_eq!(
            fuse_string_builders_validated(&mut m).theta_builders_fused,
            0
        );
    }

    // Case 4: Gamma-guarded Theta with valid single append where false branch returns `alt != init_str`.
    {
        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            it.intern("main"),
            &[ParamSpec::new(bool_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, emp) = b.emit_const(rid, ConstVal::Str(String::new()), str_f.clone(), sp)?;
        let (_, alt) = b.emit_const(rid, ConstVal::Str("z".into()), str_f.clone(), sp)?;
        let (tb, tps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f.clone())])?;
        let (_, x) = b.emit_const(tb, ConstVal::Str("a".into()), str_f.clone(), sp)?;
        let (_, app) = b.emit_prim(tb, PrimOp::SeqConcat, &[tps[0], x], str_f.clone(), sp)?;
        let (_, cont) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(tb, &[cont, app])?;
        let (ofb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ofb, &[alt])?;
        let (otb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, to) = b.emit_theta(otb, tb, &[emp], std::slice::from_ref(&str_f), sp)?;
        b.set_region_results(otb, &[to[0]])?;
        let (_, ogo) = b.emit_gamma(
            rid,
            ps[0],
            &[],
            &[ofb, otb],
            std::slice::from_ref(&str_f),
            sp,
        )?;
        b.set_region_results(rid, &[ogo[0]])?;
        let mut m = b.finish();
        validate_module(&m)?;
        // Outer Gamma-guarded plan skips because `ofb` returns `alt != emp`; inner Theta in `otb`
        // still fuses cleanly on its own without disturbing `ofb`.
        assert_eq!(
            fuse_string_builders_validated(&mut m).theta_builders_fused,
            1
        );
        validate_module(&m)?;
    }

    // Case 5: Valid Gamma-guarded Theta with non-empty `init_str` ("pre") and empty-string chunk `""`
    // append inside the loop body (covers guard-branch plan, non-empty init, and empty-chunk skip).
    {
        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            it.intern("main"),
            &[ParamSpec::new(bool_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, pre) = b.emit_const(rid, ConstVal::Str("pre".into()), str_f.clone(), sp)?;
        let (tb, tps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f.clone())])?;
        let (_, emp) = b.emit_const(tb, ConstVal::Str(String::new()), str_f.clone(), sp)?;
        let (_, ch) = b.emit_const(tb, ConstVal::Str("x".into()), str_f.clone(), sp)?;
        let (_, a1) = b.emit_prim(tb, PrimOp::SeqConcat, &[tps[0], emp], str_f.clone(), sp)?;
        let (_, a2) = b.emit_prim(tb, PrimOp::SeqConcat, &[a1, ch], str_f.clone(), sp)?;
        let (_, cont) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(tb, &[cont, a2])?;
        let (ofb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ofb, &[pre])?;
        let (otb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, to) = b.emit_theta(otb, tb, &[pre], std::slice::from_ref(&str_f), sp)?;
        b.set_region_results(otb, &[to[0]])?;
        let (_, ogo) = b.emit_gamma(
            rid,
            ps[0],
            &[],
            &[ofb, otb],
            std::slice::from_ref(&str_f),
            sp,
        )?;
        b.set_region_results(rid, &[ogo[0]])?;
        let mut m = b.finish();
        validate_module(&m)?;
        assert_eq!(
            fuse_string_builders_validated(&mut m).theta_builders_fused,
            1
        );
        validate_module(&m)?;
    }

    // Case 6: Theta body appends to `acc` but drops the result (`hit.is_none() && appends > 0`).
    {
        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(it.intern("main"), &[], true, sp)?;
        b.set_entry(fid);
        let (_, emp) = b.emit_const(rid, ConstVal::Str(String::new()), str_f.clone(), sp)?;
        let (_, fresh) = b.emit_const(rid, ConstVal::Str("fresh".into()), str_f.clone(), sp)?;
        let (tb, tps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f.clone())])?;
        let (_, ch) = b.emit_const(tb, ConstVal::Str("x".into()), str_f.clone(), sp)?;
        let (_, _dropped) = b.emit_prim(tb, PrimOp::SeqConcat, &[tps[0], ch], str_f.clone(), sp)?;
        let (_, cont) = b.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
        b.set_region_results(tb, &[cont, fresh])?;
        let (_, to) = b.emit_theta(rid, tb, &[emp], &[str_f], sp)?;
        b.set_region_results(rid, &[to[0]])?;
        let mut m = b.finish();
        validate_module(&m)?;
        assert_eq!(
            fuse_string_builders_validated(&mut m).theta_builders_fused,
            0
        );
    }

    // Case 7: ElseHandle body with a node reading `tps[0]` (hits `region_uses_any` node loop -> true),
    // plus an ElseHandle body with a nested Gamma NOT touching `tps[0]` (hits `push_child_regions` + false).
    {
        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f7 = EdgeFact::typed(ZirType::Bool);
        let str_f7 = EdgeFact::typed(ZirType::Str);
        let (fid, rid, ps) = b.begin_function(
            it.intern("main"),
            &[ParamSpec::new(bool_f7.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, emp) = b.emit_const(rid, ConstVal::Str(String::new()), str_f7.clone(), sp)?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(0.into()), int_f.clone(), sp)?;
        // Subcase 7a: ElseBody has node `StrByteLen(tps[0])` (result does not return `tps[0]`).
        let (tb1, tps1) =
            b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f7.clone())])?;
        let (eb1, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, blen) = b.emit_prim(eb1, PrimOp::StrByteLen, &[tps1[0]], int_f.clone(), sp)?;
        b.set_region_results(eb1, &[blen])?;
        let (_, _eo1) =
            b.emit_else_handle(tb1, eb1, &[], None, &[], std::slice::from_ref(&int_f), sp)?;
        let (_, ch1) = b.emit_const(tb1, ConstVal::Str("a".into()), str_f7.clone(), sp)?;
        let (_, ap1) = b.emit_prim(tb1, PrimOp::SeqConcat, &[tps1[0], ch1], str_f7.clone(), sp)?;
        let (_, c1) = b.emit_const(tb1, ConstVal::Bool(false), bool_f7.clone(), sp)?;
        b.set_region_results(tb1, &[c1, ap1])?;
        let (_, _t1) = b.emit_theta(rid, tb1, &[emp], std::slice::from_ref(&str_f7), sp)?;

        // Subcase 7b: ElseBody contains nested Gamma NOT referencing `tps[0]` -> fusion SUCCEEDS!
        let (tb2, tps2) =
            b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f7.clone())])?;
        let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g0, &[z0])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g1, &[z0])?;
        let (_, go2) =
            b.emit_gamma(eb2, ps[0], &[], &[g0, g1], std::slice::from_ref(&int_f), sp)?;
        b.set_region_results(eb2, &[go2[0]])?;
        let (_, _eo2) =
            b.emit_else_handle(tb2, eb2, &[], None, &[], std::slice::from_ref(&int_f), sp)?;
        let (_, ch2) = b.emit_const(tb2, ConstVal::Str("b".into()), str_f7.clone(), sp)?;
        let (_, ap2) = b.emit_prim(tb2, PrimOp::SeqConcat, &[tps2[0], ch2], str_f7.clone(), sp)?;
        let (_, c2) = b.emit_const(tb2, ConstVal::Bool(false), bool_f7.clone(), sp)?;
        b.set_region_results(tb2, &[c2, ap2])?;
        let (_, t2) = b.emit_theta(rid, tb2, &[emp], std::slice::from_ref(&str_f7), sp)?;

        // Subcase 7c: 3-branch Gamma (hits `brs.len() != 2`) + 2-branch Gamma whose `t_br` doesn't return `to[0]`.
        let (b30, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b30, &[t2[0]])?;
        let (b31, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b31, &[t2[0]])?;
        let (b32, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b32, &[t2[0]])?;
        let (_, g3) = b.emit_gamma(
            rid,
            z0,
            &[],
            &[b30, b31, b32],
            std::slice::from_ref(&str_f7),
            sp,
        )?;
        let (tb3, tps3) =
            b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f7.clone())])?;
        let (_, ch3) = b.emit_const(tb3, ConstVal::Str("c".into()), str_f7.clone(), sp)?;
        let (_, ap3) = b.emit_prim(tb3, PrimOp::SeqConcat, &[tps3[0], ch3], str_f7.clone(), sp)?;
        let (_, c3) = b.emit_const(tb3, ConstVal::Bool(false), bool_f7, sp)?;
        b.set_region_results(tb3, &[c3, ap3])?;
        let (nf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(nf, &[g3[0]])?;
        let (nt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, _unused_t3) = b.emit_theta(nt, tb3, &[emp], std::slice::from_ref(&str_f7), sp)?;
        b.set_region_results(nt, &[g3[0]])?;
        let (_, g_end) = b.emit_gamma(rid, ps[0], &[], &[nf, nt], &[str_f7], sp)?;
        b.set_region_results(rid, &[g_end[0]])?;
        let mut m = b.finish();
        validate_module(&m)?;
        // Subcase 7b + inner Theta of 7c fuse; 7a skips due to ElseBody StrByteLen leak.
        assert_eq!(
            fuse_string_builders_validated(&mut m).theta_builders_fused,
            2
        );
        validate_module(&m)?;
    }
    Ok(())
}
