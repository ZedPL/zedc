//! Extra coverage tests for `int_interval_prop` peepholes, commutative masks,
//! shift folding, alias resolution, remap cleanup, and two-pass join tightening.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{
    ConstVal, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo, PrimOp, Purity,
    RegionId, RegionKind, ValueId, ZirRemapOp, ZirType,
};

use super::super::*;
use super::{Res, iv_fact, p, sp};

fn emit_p(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    args: &[ValueId],
    f: EdgeFact,
) -> Result<(NodeId, ValueId), Box<dyn std::error::Error>> {
    Ok(b.emit_prim(r, op, args, f, sp())?)
}

fn emit_ic(
    b: &mut ModuleBuilder,
    r: RegionId,
    n: i64,
) -> Result<ValueId, Box<dyn std::error::Error>> {
    Ok(
        b.emit_const(r, ConstVal::Int(Int::from(n)), iv_fact(n, n), sp())?
            .1,
    )
}

#[test]
fn int_interval_prop_executes_all_peeps_and_helpers() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let params = [
        p(iv_fact(0, 255)),
        p(iv_fact(0, 1000)),
        p(iv_fact(0, 3)),
        p(f_int.clone()),
        p(iv_fact(5, 7)),
        p(iv_fact(-10, -1)),
    ];
    let (fid, r, ps) = b.begin_function(it.intern("run_peeps"), &params, true, sp())?;
    let (px, py, psmall, punk, p57, pneg) = (ps[0], ps[1], ps[2], ps[3], ps[4], ps[5]);
    let c0 = emit_ic(&mut b, r, 0)?;
    let c1 = emit_ic(&mut b, r, 1)?;
    let c2 = emit_ic(&mut b, r, 2)?;
    let c3 = emit_ic(&mut b, r, 3)?;
    let c4 = emit_ic(&mut b, r, 4)?;
    let c5 = emit_ic(&mut b, r, 5)?;
    let c7 = emit_ic(&mut b, r, 7)?;
    let c8 = emit_ic(&mut b, r, 8)?;
    let cm1 = emit_ic(&mut b, r, -1)?;
    let cm2 = emit_ic(&mut b, r, -2)?;
    let c255 = emit_ic(&mut b, r, 255)?;
    let c62 = emit_ic(&mut b, r, 62)?;
    let cbig = emit_ic(&mut b, r, 1i64 << 62)?;
    let (_, cbool) = b.emit_const(r, ConstVal::Bool(true), f_bool.clone(), sp())?;

    let (_, and_disj) = emit_p(&mut b, r, PrimOp::BitAnd, &[c4, psmall], f_int.clone())?;
    let (_, and_nz) = emit_p(&mut b, r, PrimOp::BitAnd, &[p57, c4], f_int.clone())?;
    let (eq_rhs_n, eq_rhs) = emit_p(&mut b, r, PrimOp::Eq, &[and_disj, c0], f_bool.clone())?;
    let (_, ne_lhs) = emit_p(&mut b, r, PrimOp::Ne, &[c0, and_nz], f_bool.clone())?;
    let (_, eq_miss) = emit_p(&mut b, r, PrimOp::Eq, &[px, c1], f_bool.clone())?;
    let (_, mod_neg) = emit_p(&mut b, r, PrimOp::Mod, &[pneg, c8], f_int.clone())?;
    let (_, div_neg) = emit_p(&mut b, r, PrimOp::Div, &[pneg, c8], f_int.clone())?;
    let (_, and_vars) = emit_p(&mut b, r, PrimOp::BitAnd, &[px, py], f_int.clone())?;
    let (_, mul_vars) = emit_p(&mut b, r, PrimOp::Mul, &[px, py], f_int.clone())?;
    let (_, add_vars) = emit_p(&mut b, r, PrimOp::Add, &[px, py], f_int.clone())?;
    let (_, mod_one) = emit_p(&mut b, r, PrimOp::Mod, &[py, c1], f_int.clone())?;
    let (_, mod_noop) = emit_p(&mut b, r, PrimOp::Mod, &[psmall, c8], f_int.clone())?;
    let (_, mod_mask) = emit_p(&mut b, r, PrimOp::Mod, &[py, c8], f_int.clone())?;
    let (_, div_one) = emit_p(&mut b, r, PrimOp::Div, &[py, c1], f_int.clone())?;
    let (_, div_sh) = emit_p(&mut b, r, PrimOp::Div, &[py, c8], f_int.clone())?;
    let (_, mul_one) = emit_p(&mut b, r, PrimOp::Mul, &[c1, py], f_int.clone())?;
    let (_, mul_sh) = emit_p(&mut b, r, PrimOp::Mul, &[c8, py], f_int.clone())?;
    let (_, mul_ovf) = emit_p(&mut b, r, PrimOp::Mul, &[py, cbig], f_int.clone())?;
    let (_, shr0) = emit_p(&mut b, r, PrimOp::Shr, &[py, c0], f_int.clone())?;
    let (_, shr1) = emit_p(&mut b, r, PrimOp::Shr, &[py, c1], f_int.clone())?;
    let (_, shr_c) = emit_p(&mut b, r, PrimOp::Shr, &[shr1, c2], f_int.clone())?;
    let (_, shl0) = emit_p(&mut b, r, PrimOp::Shl, &[py, c0], f_int.clone())?;
    let (_, shl1) = emit_p(&mut b, r, PrimOp::Shl, &[py, c1], f_int.clone())?;
    let (_, shl_c) = emit_p(&mut b, r, PrimOp::Shl, &[shl1, c2], f_int.clone())?;
    let (_, shl_big) = emit_p(&mut b, r, PrimOp::Shl, &[shl1, c62], f_int.clone())?;
    let (_, xor_s) = emit_p(&mut b, r, PrimOp::BitXor, &[py, py], f_int.clone())?;
    let (_, and_s) = emit_p(&mut b, r, PrimOp::BitAnd, &[py, py], f_int.clone())?;
    let (_, or_s) = emit_p(&mut b, r, PrimOp::BitOr, &[py, py], f_int.clone())?;
    let (_, and_m1) = emit_p(&mut b, r, PrimOp::BitAnd, &[cm1, py], f_int.clone())?;
    let (_, or_0) = emit_p(&mut b, r, PrimOp::BitOr, &[c0, py], f_int.clone())?;
    let (_, xor_0) = emit_p(&mut b, r, PrimOp::BitXor, &[py, c0], f_int.clone())?;
    let (_, and_0) = emit_p(&mut b, r, PrimOp::BitAnd, &[py, c0], f_int.clone())?;
    let (_, or_m1) = emit_p(&mut b, r, PrimOp::BitOr, &[py, cm1], f_int.clone())?;
    let (_, and_el) = emit_p(&mut b, r, PrimOp::BitAnd, &[px, c255], f_int.clone())?;
    let (_, and_c3) = emit_p(&mut b, r, PrimOp::BitAnd, &[punk, c3], f_int.clone())?;
    let (_, and_z) = emit_p(&mut b, r, PrimOp::BitAnd, &[and_c3, c4], f_int.clone())?;
    let (_, and_c7) = emit_p(&mut b, r, PrimOp::BitAnd, &[punk, c7], f_int.clone())?;
    let (_, and_cb) = emit_p(&mut b, r, PrimOp::BitAnd, &[and_c7, c3], f_int.clone())?;
    let (_, or_c1) = emit_p(&mut b, r, PrimOp::BitOr, &[punk, c1], f_int.clone())?;
    let (_, or_all) = emit_p(&mut b, r, PrimOp::BitOr, &[or_c1, cm2], f_int.clone())?;
    let (_, or_cb) = emit_p(&mut b, r, PrimOp::BitOr, &[or_c1, c2], f_int.clone())?;
    let (_, xor_c5) = emit_p(&mut b, r, PrimOp::BitXor, &[punk, c5], f_int.clone())?;
    let (_, xor_cl) = emit_p(&mut b, r, PrimOp::BitXor, &[xor_c5, c5], f_int.clone())?;
    let (_, xor_cb) = emit_p(&mut b, r, PrimOp::BitXor, &[xor_c5, c3], f_int.clone())?;

    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let g0 = emit_ic(&mut b, gb0, 16)?;
    b.set_region_results(gb0, &[g0])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let g1 = emit_ic(&mut b, gb1, 64)?;
    b.set_region_results(gb1, &[g1])?;
    let (gnid, gouts) = b.emit_gamma(
        r,
        cbool,
        &[],
        &[gb0, gb1],
        std::slice::from_ref(&f_int),
        sp(),
    )?;
    let (_, post_div) = emit_p(&mut b, r, PrimOp::Div, &[gouts[0], c8], f_int.clone())?;

    // Half-bounded Gamma output where hull (16..64) conflicts with lo=100 -> `next == fact`.
    let half_lo_only =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(Int::from(100)),
            hi: None,
        }));
    let (_, gouts_noop) = b.emit_gamma(r, cbool, &[], &[gb0, gb1], &[half_lo_only], sp())?;

    // Non-Int Const with Int-typed edge fact covers non-Int const arm in `propagate_region_nodes`.
    let (_, weird_c) = b.emit_const(r, ConstVal::Bool(false), f_int.clone(), sp())?;
    b.set_region_results(
        r,
        &[
            eq_rhs,
            ne_lhs,
            eq_miss,
            mod_neg,
            div_neg,
            and_vars,
            mul_vars,
            add_vars,
            mod_one,
            mod_noop,
            mod_mask,
            div_one,
            div_sh,
            mul_one,
            mul_sh,
            mul_ovf,
            shr0,
            shr_c,
            shl0,
            shl_c,
            shl_big,
            xor_s,
            and_s,
            or_s,
            and_m1,
            or_0,
            xor_0,
            and_0,
            or_m1,
            and_el,
            and_z,
            and_cb,
            or_all,
            or_cb,
            xor_cl,
            xor_cb,
            post_div,
            gouts_noop[0],
            weird_c,
        ],
    )?;
    b.set_entry(fid);
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: eq_rhs_n,
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let changed = propagate_int_intervals_validated(&mut m);
    assert!(changed >= 25);
    assert!(m.remaps.is_empty());

    // Direct helper edge coverage: `resolve_alias` chain, `apply_peephole(Alias)`, invalid region,
    // `intersect_into_fact` empty/overflow, and `tighten_prim_int_fact` early-exit.
    let mut repl = FastHashMap::default();
    repl.insert(py, px);
    repl.insert(psmall, py);
    assert_eq!(resolve_alias(&repl, psmall), px);
    assert!(apply_peephole(&mut m, r, eq_rhs_n, Peep::Alias(px)).is_none());
    assert!(apply_peephole(&mut m, r, NodeId(9999), Peep::Const(ConstVal::Bool(false))).is_none());
    assert!(
        apply_peephole(
            &mut m,
            r,
            NodeId(9999),
            Peep::PrimConst(PrimOp::BitAnd, px, 7)
        )
        .is_some()
    );
    assert_eq!(propagate_region_nodes(&mut m, RegionId(9999), false), 0);
    let _ = propagate_region_nodes(&mut m, r, true);
    let half_lo =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(Int::from(5)),
            hi: None,
        }));
    let half_hi =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: None,
            hi: Some(Int::from(20)),
        }));
    assert_eq!(i64_iv(&intersect_into_fact(half_lo, 0, 50)), Some((5, 50)));
    assert_eq!(i64_iv(&intersect_into_fact(half_hi, 0, 50)), Some((0, 20)));
    assert_eq!(intersect_into_fact(f_int.clone(), 10, 5), f_int);
    assert_eq!(
        intersect_into_fact(f_int.clone(), i128::MIN, i128::MAX),
        f_int
    );
    let impure = EdgeFact::typed(ZirType::Int).with_purity(Purity::Impure);
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Add, &[c1, c2], impure.clone()),
        impure
    );
    assert!(plan_bv_peephole(&m, PrimOp::Neg, &[px], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::Add, &[px, py], &ZirType::Bool).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::Eq, &[px, py], &ZirType::Bool).is_none());
    // Extra partial-region coverage for negative/non-pow2/unbounded/shift-combine/self-alias paths.
    let mut self_repl = FastHashMap::default();
    self_repl.insert(px, px);
    assert_eq!(resolve_alias(&self_repl, px), px);
    assert!(plan_bv_peephole(&m, PrimOp::Mod, &[py, c3], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::Mod, &[py, px], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::Div, &[py, c3], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::Div, &[py, px], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::Mul, &[pneg, cbig], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::Shr, &[py, px], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::Shr, &[px, c2], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::Shl, &[px, c2], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::BitAnd, &[px, c3], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::BitAnd, &[c3, punk], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::BitOr, &[c3, punk], &ZirType::Int).is_none());
    assert!(plan_bv_peephole(&m, PrimOp::BitXor, &[c3, punk], &ZirType::Int).is_none());
    assert!(pure_prim_pair(&m, cbool, PrimOp::BitAnd).is_none());
    assert!(pure_prim_pair(&m, px, PrimOp::Shr).is_none());
    assert!(prim_int_bounds(&m, PrimOp::BitAnd, &[pneg, pneg]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::BitAnd, &[pneg, px]).is_some());
    assert!(prim_int_bounds(&m, PrimOp::BitAnd, &[px, pneg]).is_some());
    assert!(prim_int_bounds(&m, PrimOp::Mod, &[py, c0]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Div, &[pneg, c2]).is_some());
    assert!(prim_int_bounds(&m, PrimOp::Div, &[py, c0]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::BitOr, &[pneg, px]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Shr, &[pneg, c2]).is_some());
    assert!(prim_int_bounds(&m, PrimOp::Shr, &[py, pneg]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Shl, &[py, pneg]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Neg, &[punk]).is_none());
    // Cover invalid `node_outputs` skip in `propagate_region_joins`.
    if let Some(gn) = m.nodes.get_mut(gnid) {
        gn.outputs = IdSpan::new(9999, 1);
    }
    let _ = propagate_region_joins(&mut m, r);
    Ok(())
}
