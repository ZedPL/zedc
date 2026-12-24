//! Regression tests ensuring `propagate_interproc_arr_domains` clears stale
//! iteration-0/1 scalar, `ArrayGet`, `RecordGet`, and `TupleGet` facts when a
//! non-convergent `Theta` widens loop-carried arrays to Top (`None`).
//!
//! Covers the `libzed::text_diag_test` (`rolling_build_arrays` `a * b mod (2^61-1)`)
//! and `libzed::codec_archive_test` (`deflate_gzip`) soundness regressions.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::propagate_interproc_arr_domains_validated;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, validate_module,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;

/// Builds a valid isolated-region `Theta` loop mirroring `rolling_build_arrays`:
/// `pref` starts as `[0]`, each iteration reads `prev = pref[idx]`, wraps/unwraps it via
/// `RecordGet` and `TupleGet`, computes `prod = prev * 1e12 + 1`, and pushes either `prod`
/// (`converge = false`, exceeding `MAX_THETA_ITERS` -> widening to Top) or `0` (`converge = true`).
fn build_theta_widening_module(
    converge: bool,
) -> Res<(
    zed_zir::ZirModule,
    zed_zir::ValueId,
    zed_zir::ValueId,
    zed_zir::ValueId,
    zed_zir::ValueId,
)> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_val = it.intern("val");
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let rec_ty = ZirType::Record(vec![(f_val, ZirType::Int)]);
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);

    let main_n = it.intern("main");
    let p_n = ParamSpec {
        name: None,
        fact: EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::from(0i64), Int::from(100i64)),
        )),
    };
    let (fid, rid, ps) = b.begin_function(main_n, &[p_n], true, sp)?;
    b.set_entry(fid);
    let n_vid = ps[0];

    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0i64)), int_f.clone(), sp)?;
    let (_, init_arr) = b.emit_prim(
        rid,
        PrimOp::ArrayMake,
        &[c0],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;

    let (theta_body, tps) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(EdgeFact::typed(arr_ty.clone())),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
    )?;
    let (pref, idx, limit) = (tps[0], tps[1], tps[2]);
    let (_, tc0) = b.emit_const(
        theta_body,
        ConstVal::Int(Int::from(0i64)),
        int_f.clone(),
        sp,
    )?;
    let (_, tc1) = b.emit_const(
        theta_body,
        ConstVal::Int(Int::from(1i64)),
        int_f.clone(),
        sp,
    )?;
    let (_, tbase) = b.emit_const(
        theta_body,
        ConstVal::Int(Int::from(1_000_000_000_000i64)),
        int_f.clone(),
        sp,
    )?;

    let (_, prev) = b.emit_prim(
        theta_body,
        PrimOp::ArrayGet,
        &[pref, idx],
        int_f.clone(),
        sp,
    )?;
    let (_, fk_val) = b.emit_const(
        theta_body,
        ConstVal::Atom(f_val),
        EdgeFact::typed(ZirType::Atom(Some(f_val))),
        sp,
    )?;
    let (_, rec) = b.emit_prim(
        theta_body,
        PrimOp::RecordMake,
        &[fk_val, prev],
        EdgeFact::typed(rec_ty),
        sp,
    )?;
    let (_, rec_get) = b.emit_prim(
        theta_body,
        PrimOp::RecordGet(f_val),
        &[rec],
        int_f.clone(),
        sp,
    )?;
    let (_, tup) = b.emit_prim(
        theta_body,
        PrimOp::TupleMake,
        &[prev, tc0],
        EdgeFact::typed(tup_ty),
        sp,
    )?;
    let (_, tup_get) = b.emit_prim(theta_body, PrimOp::TupleGet(0), &[tup], int_f.clone(), sp)?;

    let (_, mul_v) = b.emit_prim(theta_body, PrimOp::Mul, &[prev, tbase], int_f.clone(), sp)?;
    let (_, prod_v) = b.emit_prim(theta_body, PrimOp::Add, &[mul_v, tc1], int_f.clone(), sp)?;
    let push_val = if converge { tc0 } else { prod_v };
    let (_, next_arr) = b.emit_prim(
        theta_body,
        PrimOp::ArrayPush,
        &[pref, push_val],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, next_idx) = b.emit_prim(theta_body, PrimOp::Add, &[idx, tc1], int_f.clone(), sp)?;
    let (_, cond) = b.emit_prim(theta_body, PrimOp::Lt, &[next_idx, limit], bool_f, sp)?;
    b.set_region_results(theta_body, &[cond, next_arr, next_idx, limit])?;

    let (_, theta_outs) = b.emit_theta(
        rid,
        theta_body,
        &[init_arr, c0, n_vid],
        &[EdgeFact::typed(arr_ty), int_f.clone(), int_f.clone()],
        sp,
    )?;
    let (_, last_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[theta_outs[0]], int_f, sp)?;
    b.set_region_results(rid, &[last_v])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok((m, prev, prod_v, rec_get, tup_get))
}

#[test]
fn non_convergent_theta_widening_clears_stale_scalar_and_agg_domains() -> Res {
    let (mut m, prev, prod_v, rec_get, tup_get) = build_theta_widening_module(false)?;
    let _rep = propagate_interproc_arr_domains_validated(&mut m);
    for (name, vid) in [
        ("ArrayGet prev", prev),
        ("Mul+Add prod_v", prod_v),
        ("RecordGet rec_get", rec_get),
        ("TupleGet tup_get", tup_get),
    ] {
        assert!(
            m.edge_fact(vid).and_then(|f| f.domain.as_ref()).is_none(),
            "{name} retained a stale pre-widening interval after non-convergent Theta widening: {:?}",
            m.edge_fact(vid).and_then(|f| f.domain.as_ref())
        );
    }

    // Negative control: when the loop array converges to `[0, 0]`, `prev`, `prod_v`,
    // `rec_get`, and `tup_get` ARE validly narrowed to `[0, 0]` / `[1, 1]`.
    let (mut conv_m, c_prev, c_prod, c_rec, c_tup) = build_theta_widening_module(true)?;
    let conv_rep = propagate_interproc_arr_domains_validated(&mut conv_m);
    assert!(
        conv_rep.domains_refined > 0,
        "negative control: convergent Theta should still refine bounded element domains"
    );
    for (name, vid, expected) in [
        ("prev", c_prev, 0i64),
        ("prod_v", c_prod, 1i64),
        ("rec_get", c_rec, 0i64),
        ("tup_get", c_tup, 0i64),
    ] {
        let iv = conv_m
            .edge_fact(vid)
            .and_then(|f| f.domain.as_ref()?.interval.as_ref())
            .ok_or_else(|| format!("missing refined interval on convergent {name}"))?;
        assert_eq!(iv.lo.as_ref().and_then(|n| n.to_i64()), Some(expected));
        assert_eq!(iv.hi.as_ref().and_then(|n| n.to_i64()), Some(expected));
    }
    Ok(())
}
