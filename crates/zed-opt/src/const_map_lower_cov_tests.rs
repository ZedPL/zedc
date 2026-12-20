//! Extra coverage tests for `const_map_lower` remap retention, fixpoint helpers,
//! and `resolve_const_map_bounded` edge branches.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId,
    NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin, ZirRemapOp,
    ZirType,
};

use super::*;

type Res = Result<(), Box<dyn Error>>;
type VRes = Result<ValueId, Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::unknown()
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn ci(b: &mut ModuleBuilder, reg: RegionId, n: i64) -> VRes {
    Ok(
        b.emit_const(reg, ConstVal::Int(Int::from(n)), f_int(), sp())?
            .1,
    )
}
fn ca(b: &mut ModuleBuilder, reg: RegionId, s: SymId, fact: EdgeFact) -> VRes {
    Ok(b.emit_const(reg, ConstVal::Atom(s), fact, sp())?.1)
}
fn ep(b: &mut ModuleBuilder, reg: RegionId, op: PrimOp, ins: &[ValueId], fact: EdgeFact) -> VRes {
    Ok(b.emit_prim(reg, op, ins, fact, sp())?.1)
}

#[test]
fn const_map_lower_covers_remaps_retain_fixpoint_and_resolve_edges() -> Res {
    let mut interner = Interner::new();
    let k1 = interner.intern("k1");
    let k2 = interner.intern("k2");
    let mut b = ModuleBuilder::new();

    // Helper A returns a pure const map; Helper B calls Helper A (forces 2-pass fixpoint).
    let (f_a, ra, _) = b.begin_function(interner.intern("A"), &[], false, sp())?;
    let a1 = ca(&mut b, ra, k1, f_unk())?;
    let v1 = ci(&mut b, ra, 10)?;
    let a2 = ca(&mut b, ra, k2, f_unk())?;
    let v2 = ci(&mut b, ra, 20)?;
    let ma = ep(&mut b, ra, PrimOp::MapMake, &[a1, v1, a2, v2], f_unk())?;
    b.set_region_results(ra, &[ma])?;

    let (f_b, rb, _) = b.begin_function(interner.intern("B"), &[], false, sp())?;
    let call_a = b
        .emit_apply(rb, ApplyTarget::Direct(f_a), &[], &[f_unk()], sp())?
        .1[0];
    b.set_region_results(rb, &[call_a])?;

    // Main uses B() via MapLen -> folds to const and eliminates dead map, retaining valid remaps.
    let (f_main, rm, ps) = b.begin_function(interner.intern("main"), &[p(f_int())], true, sp())?;
    let (call_b_nid, call_b_outs) =
        b.emit_apply(rm, ApplyTarget::Direct(f_b), &[], &[f_unk()], sp())?;
    let call_b = call_b_outs[0];
    let mlen = ep(&mut b, rm, PrimOp::MapLen, &[call_b], f_int())?;

    // Multi-output Gamma + ElseHandle handler param + modified Theta loop param for resolver edges.
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    let gc0 = ci(&mut b, gb0, 1)?;
    let gc1 = ci(&mut b, gb0, 2)?;
    b.set_region_results(gb0, &[gc0, gc1])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    let gc2 = ci(&mut b, gb1, 3)?;
    let gc3 = ci(&mut b, gb1, 4)?;
    b.set_region_results(gb1, &[gc2, gc3])?;
    let pred = b.emit_const(rm, ConstVal::Bool(true), f_bool(), sp())?.1;
    let (_, gouts) = b.emit_gamma(rm, pred, &[ps[0]], &[gb0, gb1], &[f_int(), f_int()], sp())?;

    // ElseHandle with 2 handler params (idx=0 failure atom, idx=1 captured map).
    let (eb, eps) = b.create_region(RegionKind::ElseBody, &[p(f_unk())])?;
    b.set_region_results(eb, &[eps[0]])?;
    let (eh, ehps) = b.create_region(RegionKind::ElseHandler, &[p(f_unk()), p(f_unk())])?;
    b.set_region_results(eh, &[ehps[1]])?;
    let _ = b.emit_else_handle(rm, eb, &[], Some(eh), &[call_b], &[f_unk()], sp())?;

    // Theta with modified loop variable (result[1] != param[0]).
    let (tb, tps) = b.create_region(RegionKind::ThetaBody, &[p(f_unk())])?;
    let tcond = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?.1;
    let tnext = ep(&mut b, tb, PrimOp::MapMake, &[], f_unk())?;
    b.set_region_results(tb, &[tcond, tnext])?;
    let _ = b.emit_theta(rm, tb, &[call_b], &[f_unk()], sp())?;

    b.set_region_results(rm, &[mlen, gouts[1]])?;
    b.set_entry(f_main);
    let mut module = b.finish();

    // Attach a stale NodeRemapInfo to exercise `module.remaps.retain(...)` on dead-map elimination.
    module.remaps.push(NodeRemapInfo {
        node: call_b_nid,
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    // Direct resolver edge checks before lowering mutates the module.
    let (pre, _) = crate::wave_o8_util::compute_region_preorder_and_crypto(&module);
    let parents = build_region_parents(&module, &pre);
    let funcs = collect_const_map_funcs(&module, &parents);
    // Secondary output (`index == 1`) -> `ValueOrigin::NodeOutput { .. } => None`.
    assert!(resolve_const_map(&module, &funcs, &parents, gouts[1]).is_none());
    // ElseHandle handler param 0 (`idx.checked_sub(1) == None`) vs param 1 (traces to `call_b`).
    assert!(resolve_const_map(&module, &funcs, &parents, ehps[0]).is_none());
    assert_eq!(
        resolve_const_map(&module, &funcs, &parents, ehps[1]).map(|e| e.len()),
        Some(2)
    );
    // Modified Theta loop var -> `None`.
    assert!(resolve_const_map(&module, &funcs, &parents, tps[0]).is_none());
    // Non-existent hop budget (`hops_left == 0`) -> `None`.
    assert!(resolve_const_map_bounded(&module, &funcs, &parents, call_b, 0).is_none());
    // Synthetic non-existent node output -> `None` on `node_out_fact` fallback.
    assert_eq!(node_out_fact(&module, NodeId(9999), f_int()), f_int());
    let _ = ValueOrigin::RegionParam {
        region: rm,
        index: 0,
    };

    let rep = lower_const_maps_validated(&mut module, &interner);
    assert_eq!(rep.const_ops_folded, 1);
    assert!(rep.dead_maps_eliminated >= 1);
    assert!(module.remaps.is_empty());
    zed_zir::validate_module(&module)?;
    Ok(())
}
