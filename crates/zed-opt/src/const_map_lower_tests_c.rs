//! Unit tests (part C) for `const_map_lower`: duplicate-key `MapSet` overwrite,
//! tuple-key dynamic lowering bailout (`MapContains` / `MapGet`), arity guards,
//! missing `notFound` interning on dynamic `MapGet`, and invalid-module error propagation.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeKind,
    NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirRemapOp, ZirType,
};

use crate::const_map_lower::{lower_const_maps, lower_const_maps_validated};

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
fn ep(b: &mut ModuleBuilder, reg: RegionId, op: PrimOp, args: &[ValueId], fact: EdgeFact) -> VRes {
    Ok(b.emit_prim(reg, op, args, fact, sp())?.1)
}

#[test]
fn map_set_overwrite_and_tuple_key_dynamic_bailout() -> Res {
    let mut interner = Interner::new();
    let _ = interner.intern("notFound");
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(interner.intern("main"), &[p(f_unk())], true, sp())?;
    let p_k = params[0];
    let (c1, c2, c3, c4) = (
        ci(&mut b, body, 1)?,
        ci(&mut b, body, 2)?,
        ci(&mut b, body, 3)?,
        ci(&mut b, body, 4)?,
    );
    let (v10, v20) = (ci(&mut b, body, 10)?, ci(&mut b, body, 20)?);

    // Duplicate-key overwrite in MapSet: {1 => 10}.set(1, 20) -> get(1) == 20, len == 1.
    let m0 = ep(&mut b, body, PrimOp::MapMake, &[c1, v10], f_unk())?;
    let m1 = ep(&mut b, body, PrimOp::MapSet, &[m0, c1, v20], f_unk())?;
    let g1 = ep(&mut b, body, PrimOp::MapGet, &[m1, c1], f_int())?;
    let l1 = ep(&mut b, body, PrimOp::MapLen, &[m1], f_int())?;

    // Dead MapInverse with a NodeRemapInfo entry gets eliminated and pruned from `m.remaps`.
    let m_bi = ep(&mut b, body, PrimOp::MapMake, &[c1, v10, c2, v20], f_unk())?;
    let (inv_nid, m_inv) = b.emit_prim(body, PrimOp::MapInverse, &[m_bi], f_unk(), sp())?;
    let g_inv = ep(&mut b, body, PrimOp::MapGet, &[m_inv, v10], f_int())?;

    // Tuple-key MapMake queried with dynamic key: both MapContains and MapGet bail out.
    let tk1 = ep(&mut b, body, PrimOp::TupleMake, &[c1, c2], f_unk())?;
    let tk2 = ep(&mut b, body, PrimOp::TupleMake, &[c3, c4], f_unk())?;
    let m_tup = ep(
        &mut b,
        body,
        PrimOp::MapMake,
        &[tk1, v10, tk2, v20],
        f_unk(),
    )?;
    let tc = ep(&mut b, body, PrimOp::MapContains, &[m_tup, p_k], f_bool())?;
    let tg = ep(&mut b, body, PrimOp::MapGet, &[m_tup, p_k], f_unk())?;

    let ret = ep(
        &mut b,
        body,
        PrimOp::TupleMake,
        &[g1, l1, g_inv, tc, tg],
        f_unk(),
    )?;
    b.emit_return(body, &[ret], sp())?;
    b.set_region_results(body, &[ret])?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: inv_nid,
        op: ZirRemapOp::Inverse,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let rep = lower_const_maps(&mut m, &interner)?;
    assert_eq!(rep.const_ops_folded, 3);
    assert_eq!(rep.dynamic_ops_lowered, 0);
    assert!(m.remaps.is_empty());
    // Tuple-key MapContains and MapGet remain unlowered PrimOps.
    let remaining_prims: Vec<PrimOp> = m
        .regions
        .get(body)
        .ok_or("missing body")?
        .nodes
        .iter()
        .filter_map(|&nid| match m.nodes.get(nid)?.kind {
            NodeKind::Prim(op @ (PrimOp::MapContains | PrimOp::MapGet)) => Some(op),
            _ => None,
        })
        .collect();
    assert_eq!(remaining_prims, vec![PrimOp::MapContains, PrimOp::MapGet]);
    Ok(())
}

#[test]
fn wrong_arity_map_ops_missing_not_found_and_invalid_module_err() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(interner.intern("main"), &[p(f_int())], true, sp())?;
    let p_k = params[0];
    let (c1, c2, v10, v20) = (
        ci(&mut b, body, 1)?,
        ci(&mut b, body, 2)?,
        ci(&mut b, body, 10)?,
        ci(&mut b, body, 20)?,
    );
    let m0 = ep(&mut b, body, PrimOp::MapMake, &[c1, v10, c2, v20], f_unk())?;
    // Wrong-arity MapInverse (0 args) and MapSet (2 args) return None from resolver.
    let bad_inv = ep(&mut b, body, PrimOp::MapInverse, &[], f_unk())?;
    let bad_set = ep(&mut b, body, PrimOp::MapSet, &[m0, c1], f_unk())?;
    let l_inv = ep(&mut b, body, PrimOp::MapLen, &[bad_inv], f_int())?;
    let l_set = ep(&mut b, body, PrimOp::MapLen, &[bad_set], f_int())?;
    // Dynamic MapGet with can_miss=true but "notFound" NOT interned bails out cleanly.
    let g_nf = ep(&mut b, body, PrimOp::MapGet, &[m0, p_k], f_unk())?;
    let ret = ep(
        &mut b,
        body,
        PrimOp::TupleMake,
        &[l_inv, l_set, g_nf],
        f_unk(),
    )?;
    b.emit_return(body, &[ret], sp())?;
    b.set_region_results(body, &[ret])?;
    let mut m = b.finish();

    let rep = lower_const_maps_validated(&mut m, &interner);
    assert!(!rep.changed());

    // Invalid module triggers Err from lower_const_maps validation.
    m.regions
        .get_mut(body)
        .ok_or("missing body")?
        .results
        .push(ValueId(99_999));
    assert!(lower_const_maps(&mut m, &interner).is_err());
    Ok(())
}

#[test]
fn bug20_detaches_dead_const_map_captures_through_gamma_and_else_handle() -> Res {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let bad = interner.intern("badTag");
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(
        interner.intern("main"),
        &[p(EdgeFact::typed(ZirType::Bool)), p(f_int())],
        true,
        sp(),
    )?;
    let (flag, p_k) = (params[0], params[1]);
    let (c1, c2, v10, v20) = (
        ci(&mut b, body, 1)?,
        ci(&mut b, body, 2)?,
        ci(&mut b, body, 10)?,
        ci(&mut b, body, 20)?,
    );
    let m0 = ep(&mut b, body, PrimOp::MapMake, &[c1, v10, c2, v20], f_unk())?;

    // ElseHandle: body looks up `m0[k]`, arm handler looks up `m0[2]`, default returns `0`.
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[p(f_unk()), p(f_int())])?;
    let eg = ep(&mut b, eb, PrimOp::MapGet, &[ebp[0], ebp[1]], f_unk())?;
    b.set_region_results(eb, &[eg])?;

    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[p(f_unk()), p(f_unk()), p(f_int())],
    )?;
    let hc2 = ci(&mut b, eh, 2)?;
    let hg = ep(&mut b, eh, PrimOp::MapGet, &[ehp[1], hc2], f_int())?;
    b.set_region_results(eh, &[hg])?;

    let (ed, _edp) = b.create_region(
        RegionKind::ElseHandler,
        &[p(f_unk()), p(f_unk()), p(f_int())],
    )?;
    let dz = ci(&mut b, ed, 0)?;
    b.set_region_results(ed, &[dz])?;

    let (_, e_outs) = b.emit_else_handle(
        body,
        eb,
        &[ElseArm {
            atom: nf,
            handler: eh,
        }],
        Some(ed),
        &[m0, p_k],
        &[f_unk()],
        sp(),
    )?;

    // Gamma capturing `m0` and `p_k`: branch 0 reads `m0[p_k]`, branch 1 returns `e_outs[0]`.
    let (g0, g0p) = b.create_region(
        RegionKind::GammaBranch,
        &[p(f_unk()), p(f_int()), p(f_unk())],
    )?;
    let gg0 = ep(&mut b, g0, PrimOp::MapGet, &[g0p[0], g0p[1]], f_unk())?;
    b.set_region_results(g0, &[gg0])?;

    let (g1, g1p) = b.create_region(
        RegionKind::GammaBranch,
        &[p(f_unk()), p(f_int()), p(f_unk())],
    )?;
    b.set_region_results(g1, &[g1p[2]])?;

    let (_, g_outs) = b.emit_gamma(
        body,
        flag,
        &[m0, p_k, e_outs[0]],
        &[g0, g1],
        &[f_unk()],
        sp(),
    )?;
    let _ = bad;
    b.emit_return(body, &[g_outs[0]], sp())?;
    b.set_region_results(body, &[g_outs[0]])?;
    let mut m = b.finish();

    let rep = lower_const_maps(&mut m, &interner)?;
    assert!(
        rep.dynamic_ops_lowered >= 2,
        "expected dynamic lowers: {rep:?}"
    );
    assert!(rep.const_ops_folded >= 1, "expected handler fold: {rep:?}");
    assert!(
        rep.dead_maps_eliminated >= 1,
        "expected dead MapMake eliminated after detaching captures: {rep:?}"
    );
    let remaining_map_makes = m
        .nodes
        .values()
        .filter(|n| n.kind == NodeKind::Prim(PrimOp::MapMake))
        .count();
    assert_eq!(
        remaining_map_makes, 0,
        "dead MapMake leaked past Gamma/ElseHandle"
    );

    // Also cover: 0-capture Gamma, ElseHandle with default_arm=None, and live map capture preserved.
    let mut b2 = ModuleBuilder::new();
    let (_, b2_body, b2_ps) = b2.begin_function(
        interner.intern("keep_live"),
        &[p(EdgeFact::typed(ZirType::Bool)), p(f_int())],
        true,
        sp(),
    )?;
    let (k1, v1) = (ci(&mut b2, b2_body, 1)?, ci(&mut b2, b2_body, 10)?);
    let m_live = ep(&mut b2, b2_body, PrimOp::MapMake, &[k1, v1], f_unk())?;
    let (z0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let zc0 = ci(&mut b2, z0, 7)?;
    b2.set_region_results(z0, &[zc0])?;
    let (z1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let zc1 = ci(&mut b2, z1, 8)?;
    b2.set_region_results(z1, &[zc1])?;
    let (_, _) = b2.emit_gamma(b2_body, b2_ps[0], &[], &[z0, z1], &[f_int()], sp())?;
    let (eb2, eb2p) = b2.create_region(RegionKind::ElseBody, &[p(f_unk()), p(f_int())])?;
    let eg2 = ep(&mut b2, eb2, PrimOp::MapGet, &[eb2p[0], eb2p[1]], f_unk())?;
    b2.set_region_results(eb2, &[eg2])?;
    let (eh2, eh2p) = b2.create_region(
        RegionKind::ElseHandler,
        &[p(f_unk()), p(f_unk()), p(f_int())],
    )?;
    b2.set_region_results(eh2, &[eh2p[1]])?;
    let (_, eo2) = b2.emit_else_handle(
        b2_body,
        eb2,
        &[ElseArm {
            atom: nf,
            handler: eh2,
        }],
        None,
        &[m_live, b2_ps[1]],
        &[f_unk()],
        sp(),
    )?;
    b2.emit_return(b2_body, &[eo2[0]], sp())?;
    b2.set_region_results(b2_body, &[eo2[0]])?;
    let mut m2 = b2.finish();
    let rep2 = lower_const_maps(&mut m2, &interner)?;
    assert!(rep2.dynamic_ops_lowered >= 1 && rep2.dead_maps_eliminated == 0);

    // Dead MapMake with 0 MapGet/MapLen ops (left behind by S0 PE map_fold) must still be eliminated!
    let mut b3 = ModuleBuilder::new();
    let (_, b3_body, b3_ps) =
        b3.begin_function(interner.intern("s0_dead_map"), &[p(f_int())], true, sp())?;
    let (s_k, s_v) = (ci(&mut b3, b3_body, 1)?, ci(&mut b3, b3_body, 42)?);
    let _dead_m = ep(&mut b3, b3_body, PrimOp::MapMake, &[s_k, s_v], f_unk())?;
    b3.emit_return(b3_body, &[b3_ps[0]], sp())?;
    b3.set_region_results(b3_body, &[b3_ps[0]])?;
    let mut m3 = b3.finish();
    let rep3 = lower_const_maps(&mut m3, &interner)?;
    assert_eq!(rep3.const_ops_folded, 0);
    assert_eq!(rep3.dynamic_ops_lowered, 0);
    assert_eq!(rep3.dead_maps_eliminated, 1);
    assert_eq!(
        m3.nodes
            .values()
            .filter(|n| n.kind == NodeKind::Prim(PrimOp::MapMake))
            .count(),
        0
    );

    // Bug #20: BiMap.inv[k] emits `IsAnyAtom(m)` + `Gamma(cond, [MapGet(m, k), return m])`.
    // Folding `IsAnyAtom(m) -> false` must fold the dead `Gamma` arm and eliminate `MapMake`!
    let mut b4 = ModuleBuilder::new();
    let (_, b4_body, b4_ps) = b4.begin_function(
        interner.intern("bimap_inv_is_any_atom_dead_arm"),
        &[p(f_int())],
        true,
        sp(),
    )?;
    let (k1, v1, k2, v2) = (
        ci(&mut b4, b4_body, 1)?,
        ci(&mut b4, b4_body, 10)?,
        ci(&mut b4, b4_body, 2)?,
        ci(&mut b4, b4_body, 20)?,
    );
    let m4 = ep(
        &mut b4,
        b4_body,
        PrimOp::MapMake,
        &[k1, v1, k2, v2],
        f_unk(),
    )?;
    let is_atom = ep(
        &mut b4,
        b4_body,
        PrimOp::IsAnyAtom,
        &[m4],
        EdgeFact::typed(ZirType::Bool),
    )?;
    let (arm_else, p_else) =
        b4.create_region(RegionKind::GammaBranch, &[p(f_unk()), p(f_int())])?;
    let mg4 = ep(
        &mut b4,
        arm_else,
        PrimOp::MapGet,
        &[p_else[0], p_else[1]],
        f_unk(),
    )?;
    b4.set_region_results(arm_else, &[mg4])?;
    let (arm_then, p_then) =
        b4.create_region(RegionKind::GammaBranch, &[p(f_unk()), p(f_int())])?;
    b4.set_region_results(arm_then, &[p_then[0]])?;
    let (_, g4_out) = b4.emit_gamma(
        b4_body,
        is_atom,
        &[m4, b4_ps[0]],
        &[arm_else, arm_then],
        &[f_unk()],
        sp(),
    )?;
    b4.emit_return(b4_body, &[g4_out[0]], sp())?;
    b4.set_region_results(b4_body, &[g4_out[0]])?;
    let mut m4_mod = b4.finish();
    let rep4 = lower_const_maps(&mut m4_mod, &interner)?;
    assert!(rep4.const_ops_folded >= 1 && rep4.dynamic_ops_lowered >= 1);
    assert!(rep4.dead_maps_eliminated >= 1);
    assert_eq!(
        m4_mod
            .nodes
            .values()
            .filter(|n| n.kind == NodeKind::Prim(PrimOp::MapMake))
            .count(),
        0,
        "Bug #20: dead MapMake leaked past IsAnyAtom Gamma branch"
    );

    // Cover const_map_key depth==0 nested tuple, invert bailouts (Unit val + Tuple key),
    // dead TupleMake/MapSet elimination, and non-notFound Atom/Union type checks.
    let mut b5 = ModuleBuilder::new();
    let (_, b5_body, b5_ps) = b5.begin_function(
        interner.intern("key_invert_edges"),
        &[p(f_int())],
        true,
        sp(),
    )?;
    let c0 = ci(&mut b5, b5_body, 0)?;
    let mut deep = c0;
    for _ in 0..9 {
        deep = ep(&mut b5, b5_body, PrimOp::TupleMake, &[deep], f_unk())?;
    }
    let m_deep = ep(&mut b5, b5_body, PrimOp::MapMake, &[deep, c0], f_unk())?;
    let _len_deep = ep(&mut b5, b5_body, PrimOp::MapLen, &[m_deep], f_int())?;
    let (_, u_val) = b5.emit_const(
        b5_body,
        ConstVal::Unit,
        EdgeFact::typed(ZirType::Unit),
        sp(),
    )?;
    let m_uval = ep(&mut b5, b5_body, PrimOp::MapMake, &[c0, u_val], f_unk())?;
    let inv_uval = ep(&mut b5, b5_body, PrimOp::MapInverse, &[m_uval], f_unk())?;
    let _len_iu = ep(&mut b5, b5_body, PrimOp::MapLen, &[inv_uval], f_int())?;
    let tup1 = ep(&mut b5, b5_body, PrimOp::TupleMake, &[c0], f_unk())?;
    let m_tup = ep(&mut b5, b5_body, PrimOp::MapMake, &[tup1, c0], f_unk())?;
    let inv_tup = ep(&mut b5, b5_body, PrimOp::MapInverse, &[m_tup], f_unk())?;
    let _len_it = ep(&mut b5, b5_body, PrimOp::MapLen, &[inv_tup], f_int())?;
    // Dead MapSet + dead TupleMake + Union([Int, Atom(other)]) total MapGet:
    let other_atom = interner.intern("otherErr");
    let m_base = ep(&mut b5, b5_body, PrimOp::MapMake, &[c0, c0], f_unk())?;
    let c9 = ci(&mut b5, b5_body, 9)?;
    let m_set_dead = ep(&mut b5, b5_body, PrimOp::MapSet, &[m_base, c9, c9], f_unk())?;
    let union_no_nf = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(other_atom)),
    ]));
    let mg_u = ep(
        &mut b5,
        b5_body,
        PrimOp::MapGet,
        &[m_set_dead, b5_ps[0]],
        union_no_nf,
    )?;
    // Non-const TupleMake element, 1-entry MapContains, non-Int keys, and non-affine total MapGet.
    let fb = EdgeFact::typed(ZirType::Bool);
    let tup_dyn = ep(&mut b5, b5_body, PrimOp::TupleMake, &[b5_ps[0]], f_unk())?;
    let m_tdyn = ep(&mut b5, b5_body, PrimOp::MapMake, &[tup_dyn, c0], f_unk())?;
    let _ = ep(&mut b5, b5_body, PrimOp::MapLen, &[m_tdyn], f_int())?;
    let m_one = ep(&mut b5, b5_body, PrimOp::MapMake, &[c0, c9], f_unk())?;
    let _ = ep(
        &mut b5,
        b5_body,
        PrimOp::MapContains,
        &[m_one, b5_ps[0]],
        fb.clone(),
    )?;
    let (_, bt) = b5.emit_const(b5_body, ConstVal::Bool(true), fb.clone(), sp())?;
    let (_, bf) = b5.emit_const(b5_body, ConstVal::Bool(false), fb.clone(), sp())?;
    let m_bk = ep(
        &mut b5,
        b5_body,
        PrimOp::MapMake,
        &[bt, c0, bf, c9],
        f_unk(),
    )?;
    let _ = ep(&mut b5, b5_body, PrimOp::MapContains, &[m_bk, b5_ps[0]], fb)?;
    let _ = ep(&mut b5, b5_body, PrimOp::MapGet, &[m_bk, b5_ps[0]], f_int())?;
    let (c1, c42) = (ci(&mut b5, b5_body, 1)?, ci(&mut b5, b5_body, 42)?);
    let m_na = ep(
        &mut b5,
        b5_body,
        PrimOp::MapMake,
        &[c0, c9, c1, c42],
        f_unk(),
    )?;
    let _ = ep(&mut b5, b5_body, PrimOp::MapGet, &[m_na, b5_ps[0]], f_int())?;
    let m_ib = ep(
        &mut b5,
        b5_body,
        PrimOp::MapMake,
        &[c0, bt, c1, bf],
        f_unk(),
    )?;
    let _ = ep(&mut b5, b5_body, PrimOp::MapGet, &[m_ib, b5_ps[0]], f_int())?;
    b5.emit_return(b5_body, &[mg_u], sp())?;
    b5.set_region_results(b5_body, &[mg_u])?;
    let mut m5 = b5.finish();
    let rep5 = lower_const_maps(&mut m5, &interner)?;
    assert!(rep5.dynamic_ops_lowered >= 1 && rep5.dead_maps_eliminated >= 2);
    Ok(())
}
