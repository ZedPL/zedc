//! Wave O15-B preallocated `Theta` fast-push lowering (`0` `unsafe`):
//! - Preallocates small non-empty seed `ArrayMake([e0..ek])` (`1 <= k <= 4`)
//!   `Theta` loop builders (including in-place `ObjTag::Array` seeding).
//! - Installs preheader-verified `FastPushGuard`s with induction-derived
//!   `base_off = init_len - iv0`, eliding redundant `rc == 1` checks when UMP-unique.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::{ARRAY_PREALLOC_BOXED, ARRAY_PREALLOC_FLAT_F64, ARRAY_PREALLOC_FLAT_I64, ObjTag, tag};
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_flat_vec::{FLAT_CAP_OFF, FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF, FlatElemSsa};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_ext::ssa_ump_elide::{emit_ump_assert_unique_if_poison, should_elide_cow};

const MAX_SEED_ARRAY_LEN: usize = 4;

/// Active single-use preallocated `FlatI64`/`FlatF64` fast-push guard for a `Theta` param.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FastPushGuard {
    pub(crate) fast_ok: Value,
    pub(crate) want_tag: ObjTag,
    pub(crate) iv_pvid: ValueId,
    pub(crate) base_off: Value,
}

/// Restoration token returned by [`setup_prealloc_fast_pushes`].
pub(crate) struct FastPushScope {
    saved: Vec<ValueId>,
}

/// Restores prior fast-push entries after lowering a `Theta` body.
pub(crate) fn restore_fast_pushes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    scope: FastPushScope,
) {
    for vid in scope.saved.into_iter().rev() {
        fl.mctx.ext.o15b.fast_push_guards.remove(&vid);
    }
}

/// Preallocates small seeded `ArrayMake` `Theta` builders and installs `FastPushGuard`s.
pub(crate) fn setup_prealloc_fast_pushes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    body_params: &[ValueId],
    init_vals: &mut [SsaVal],
) -> FastPushScope {
    if !fl.mctx.opt.enabled {
        return FastPushScope { saved: Vec::new() };
    }
    let zir = fl.mctx.zir;
    let Some((iv_idx, bound_vid, inclusive, next_vids)) =
        detect_simple_induction(zir, body, body_params)
    else {
        return FastPushScope { saved: Vec::new() };
    };
    let iv_pvid = body_params[iv_idx];
    let Some(SsaVal::I64(iv0)) = init_vals.get(iv_idx).copied() else {
        return FastPushScope { saved: Vec::new() };
    };
    let Some(bound_v) = resolve_bound_i64(fl, body, body_params, &next_vids, init_vals, bound_vid)
    else {
        return FastPushScope { saved: Vec::new() };
    };
    let trips = compute_trip_count(fl, iv0, bound_v, inclusive);
    let mut saved = Vec::new();
    for (idx, (&inp, (&pvid, &nvid))) in inputs
        .iter()
        .zip(body_params.iter().zip(next_vids.iter()))
        .enumerate()
    {
        let Some(seed_elems) = small_array_make_elems(zir, inp) else {
            continue;
        };
        let Some(push_nid) = single_array_push_use(zir, body, pvid, nvid) else {
            continue;
        };
        let Some(elem_vid) = zir.node_inputs(push_nid).and_then(|s| s.get(1).copied()) else {
            continue;
        };
        let kind = classify_flat_kind(zir, fl.mctx.opt, pvid, elem_vid);
        let ump_unique = is_ump_unique_push_slot(fl, body, idx, inp, pvid, push_nid);
        if !seed_elems.is_empty() && !fl.mctx.ext.pingpong.is_claimed(body, idx) {
            prealloc_seeded_array(fl, idx, kind, &seed_elems, trips, init_vals, ump_unique);
        }
        let want_tag = match kind {
            ARRAY_PREALLOC_FLAT_I64 => ObjTag::FlatI64,
            ARRAY_PREALLOC_FLAT_F64 => ObjTag::FlatF64,
            _ => continue,
        };
        let (pt, pp) = box_to_word(&mut fl.builder, init_vals[idx]);
        let (fast_ok, base_off) =
            emit_fast_push_preheader_guard(fl, pt, pp, want_tag, trips, iv0, ump_unique);
        let guard = FastPushGuard {
            fast_ok,
            want_tag,
            iv_pvid,
            base_off,
        };
        fl.mctx.ext.o15b.fast_push_guards.insert(pvid, guard);
        saved.push(pvid);
    }
    FastPushScope { saved }
}

fn is_ump_unique_push_slot<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    slot_idx: usize,
    inp: ValueId,
    pvid: ValueId,
    push_nid: NodeId,
) -> bool {
    let ump = &fl.mctx.ext.ump;
    let st_excl = ump.is_stack_excluded(fl.mctx.zir, &fl.mctx.ext.o15b.stack_uniq_vids, inp);
    !fl.mctx.ext.pingpong.is_claimed(body, slot_idx)
        && should_elide_cow(fl, Some(push_nid), Some(pvid))
        && !st_excl
        && !ump.arena.is_arena_elided(inp)
}

fn prealloc_seeded_array<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    slot_idx: usize,
    kind: u8,
    seed_elems: &[ValueId],
    trips: Value,
    init_vals: &mut [SsaVal],
    ump_unique: bool,
) {
    let cap_v = fl.builder.ins().iadd_imm_s(trips, seed_elems.len() as i64);
    let kind_v = fl.builder.ins().iconst(types::I64, i64::from(kind));
    let atoms_ptr = fl.atoms_ptr_val();
    let fn_id = fl.mctx.rt.array_with_capacity;
    let alloc_fn = fl.mctx.clif.declare_func_in_func(fn_id, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(alloc_fn, &[fl.ctx_val, atoms_ptr, kind_v, cap_v]);
    let (mut at, mut ap) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    if !crate::ssa_ctrl::ssa_theta_fast_loop::ssa_min_reassoc::try_emit_inline_flat_seed_stores(
        fl, kind, at, ap, seed_elems,
    ) {
        let p_id = fl.mctx.rt.coll.pvec_push;
        for &ev in seed_elems {
            let ev_val = fl.val(ev);
            let (vt, vp) = box_to_word(&mut fl.builder, ev_val);
            drop_heap_if_live(fl, vt, vp, fl.mctx.rt.inc_rc);
            let pf = fl.mctx.clif.declare_func_in_func(p_id, fl.builder.func);
            let pc = fl
                .builder
                .ins()
                .call(pf, &[fl.ctx_val, atoms_ptr, at, ap, vt, vp]);
            let r = fl.builder.inst_results(pc);
            (at, ap) = (r[0], r[1]);
        }
    }
    let (ot, op) = box_to_word(&mut fl.builder, init_vals[slot_idx]);
    let drop_fn = if ump_unique && fl.restitute_mask.is_none() {
        fl.mctx.ext.ump.stats.unique_drops_elided += 1;
        fl.mctx.rt.ump.drop_unique
    } else {
        fl.mctx.rt.dec_rc
    };
    drop_heap_if_live(fl, ot, op, drop_fn);
    init_vals[slot_idx] = SsaVal::Word(at, ap);
}

fn drop_heap_if_live<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
    rc_fn_id: cranelift_module::FuncId,
) {
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0);
    let live = fl.builder.ins().band(is_heap, non_null);
    let (rc_blk, cont_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.ins().brif(live, rc_blk, &[], cont_blk, &[]);
    fl.builder.switch_to_block(rc_blk);
    fl.builder.seal_block(rc_blk);
    let callee = fl.mctx.clif.declare_func_in_func(rc_fn_id, fl.builder.func);
    fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
    fl.builder.ins().jump(cont_blk, &[]);
    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
}

fn emit_fast_push_preheader_guard<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    pt: Value,
    pp: Value,
    want_tag: ObjTag,
    trips: Value,
    iv0: Value,
    ump_unique: bool,
) -> (Value, Value) {
    let false_v = fl.builder.ins().iconst(types::I8, 0);
    let zero_v = fl.builder.ins().iconst(types::I64, 0);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, pt, tag::HEAP_PTR as i64);
    let (chk_blk, done_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.append_block_param(done_blk, types::I8);
    fl.builder.append_block_param(done_blk, types::I64);
    let def_args = [BlockArg::Value(false_v), BlockArg::Value(zero_v)];
    fl.builder
        .ins()
        .brif(is_heap, chk_blk, &[], done_blk, &def_args);
    fl.builder.switch_to_block(chk_blk);
    fl.builder.seal_block(chk_blk);
    if ump_unique {
        fl.mctx.ext.ump.stats.cow_checks_elided += 1;
        emit_ump_assert_unique_if_poison(fl, pt, pp);
    }
    let b = &mut fl.builder;
    let mf = MachMemFlags::trusted();
    let obj_tag = b.ins().uload8(types::I64, mf, pp, FLAT_TAG_OFF);
    let hdr_ok = if ump_unique {
        b.ins().icmp_imm_s(IntCC::Equal, obj_tag, want_tag as i64)
    } else {
        let rc = b.ins().load(types::I64, mf, pp, FLAT_RC_OFF);
        let rc_diff = b.ins().bxor_imm_s(rc, 1);
        let tag_diff = b.ins().bxor_imm_s(obj_tag, want_tag as i64);
        let hdr_diff = b.ins().bor(rc_diff, tag_diff);
        b.ins().icmp_imm_s(IntCC::Equal, hdr_diff, 0)
    };
    let len = b.ins().uload32(mf, pp, FLAT_LEN_OFF);
    let cap = b.ins().uload32(mf, pp, FLAT_CAP_OFF);
    let len_le_cap = b.ins().icmp(IntCC::UnsignedLessThanOrEqual, len, cap);
    let avail = b.ins().isub(cap, len);
    let trips_ok = b.ins().icmp(IntCC::UnsignedLessThanOrEqual, trips, avail);
    let cap_ok = b.ins().band(len_le_cap, trips_ok);
    let both = b.ins().band(hdr_ok, cap_ok);
    let base_off = b.ins().isub(len, iv0);
    let args = [BlockArg::Value(both), BlockArg::Value(base_off)];
    b.ins().jump(done_blk, &args);
    b.switch_to_block(done_blk);
    b.seal_block(done_blk);
    let params = b.block_params(done_blk);
    (params[0], params[1])
}

fn compute_trip_count<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    iv0: Value,
    bound_v: Value,
    inclusive: bool,
) -> Value {
    let b = &mut fl.builder;
    let (one, ovf) = (
        b.ins().iconst(types::I64, 1),
        b.ins().iconst(types::I64, i64::MAX - 8),
    );
    let diff = b.ins().isub(bound_v, iv0);
    let raw = if inclusive {
        b.ins().iadd_imm_s(diff, 1)
    } else {
        diff
    };
    let no_ovf = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, raw, 0);
    let safe_raw = b.ins().select(no_ovf, raw, ovf);
    let cc = if inclusive {
        IntCC::SignedLessThanOrEqual
    } else {
        IntCC::SignedLessThan
    };
    let ok = b.ins().icmp(cc, iv0, bound_v);
    b.ins().select(ok, safe_raw, one)
}

fn unwrap_gamma_param(zir: &ZirModule, mut vid: ValueId) -> ValueId {
    for _ in 0..4 {
        let Some(ValueOrigin::RegionParam { region, index }) =
            zir.values.get(vid).map(|v| v.origin)
        else {
            break;
        };
        let found = zir.nodes.iter_enumerated().find_map(|(gnid, gnode)| {
            let NodeKind::Gamma { branches } = gnode.kind else {
                return None;
            };
            zir.gamma_branches(branches)
                .is_some_and(|b| b.contains(&region))
                .then(|| zir.node_inputs(gnid)?.get(1 + index as usize).copied())
                .flatten()
        });
        let Some(outer) = found else { break };
        vid = outer;
    }
    vid
}

fn small_array_make_elems(zir: &ZirModule, vid: ValueId) -> Option<Vec<ValueId>> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(unwrap_gamma_param(zir, vid))?.origin
    else {
        return None;
    };
    (zir.nodes.get(node)?.kind == NodeKind::Prim(PrimOp::ArrayMake))
        .then(|| zir.node_inputs(node).unwrap_or(&[]))
        .filter(|e| e.len() <= MAX_SEED_ARRAY_LEN)
        .map(<[ValueId]>::to_vec)
}

fn single_array_push_use(
    zir: &ZirModule,
    body: RegionId,
    pvid: ValueId,
    nvid: ValueId,
) -> Option<NodeId> {
    let ValueOrigin::NodeOutput { node: push_nid, .. } = zir.values.get(nvid)?.origin else {
        return None;
    };
    if zir.nodes.get(push_nid)?.kind != NodeKind::Prim(PrimOp::ArrayPush)
        || zir
            .node_inputs(push_nid)
            .is_none_or(|p| p.len() != 2 || p[0] != pvid)
    {
        return None;
    }
    let mut uses = 0usize;
    for rid in crate::ssa_o15b_fast::collect_body_regions(zir, body) {
        if let Some(reg) = zir.regions.get(rid) {
            for &nid in &reg.nodes {
                uses += zir
                    .node_inputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .filter(|&&v| v == pvid)
                    .count();
            }
        }
    }
    (uses == 1).then_some(push_nid)
}

fn classify_flat_kind(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    out_param: ValueId,
    elem_vid: ValueId,
) -> u8 {
    match opt.repr(elem_vid) {
        ValRepr::UnboxedI64 => ARRAY_PREALLOC_FLAT_I64,
        ValRepr::UnboxedF64 => ARRAY_PREALLOC_FLAT_F64,
        _ => match zir.edge_fact(out_param).map(|f| &f.ty) {
            Some(ZirType::Array(inner)) if **inner == ZirType::Int => ARRAY_PREALLOC_FLAT_I64,
            Some(ZirType::Array(inner)) if **inner == ZirType::F64 => ARRAY_PREALLOC_FLAT_F64,
            _ => ARRAY_PREALLOC_BOXED,
        },
    }
}

pub(crate) fn detect_simple_induction(
    zir: &ZirModule,
    body: RegionId,
    body_params: &[ValueId],
) -> Option<(usize, ValueId, bool, Vec<ValueId>)> {
    let reg = zir.regions.get(body)?;
    let (&cond_vid, next_vids) = reg.results.split_first()?;
    if next_vids.len() != body_params.len() {
        return None;
    }
    let ValueOrigin::NodeOutput { node: cond_nid, .. } = zir.values.get(cond_vid)?.origin else {
        return None;
    };
    let inclusive = match zir.nodes.get(cond_nid)?.kind {
        NodeKind::Prim(PrimOp::Lt) => false,
        NodeKind::Prim(PrimOp::Le) => true,
        _ => return None,
    };
    let &[lhs, rhs] = zir.node_inputs(cond_nid)?.first_chunk::<2>()?;
    let iv_idx = body_params
        .iter()
        .zip(next_vids)
        .enumerate()
        .find_map(|(i, (&p, &n))| (n == lhs && is_add_one(zir, p, n)).then_some(i))?;
    Some((iv_idx, rhs, inclusive, next_vids.to_vec()))
}

fn is_add_one(zir: &ZirModule, p: ValueId, next: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(next).map(|v| v.origin) else {
        return false;
    };
    if zir.nodes.get(node).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::Add)) {
        return false;
    }
    let is_one = |v: ValueId| {
        let Some(ValueOrigin::NodeOutput { node: cn, .. }) = zir.values.get(v).map(|x| x.origin)
        else {
            return false;
        };
        let c1 =
            |cid| matches!(zir.const_val(cid), Some(ConstVal::Int(n)) if n.to_i64() == Some(1));
        matches!(zir.nodes.get(cn).map(|n| n.kind), Some(NodeKind::Const(cid)) if c1(cid))
    };
    matches!(zir.node_inputs(node), Some([a, b]) if (*a == p && is_one(*b)) || (*b == p && is_one(*a)))
}

pub(crate) fn resolve_bound_i64<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    next_vids: &[ValueId],
    init_vals: &[SsaVal],
    bound_vid: ValueId,
) -> Option<Value> {
    if let Some(pos) = body_params.iter().position(|&p| p == bound_vid) {
        return (next_vids.get(pos) == Some(&bound_vid))
            .then(|| match init_vals.get(pos).copied() {
                Some(SsaVal::I64(v)) => Some(v),
                _ => None,
            })
            .flatten();
    }
    if let Some(ValueOrigin::NodeOutput { node, .. }) =
        fl.mctx.zir.values.get(bound_vid).map(|v| v.origin)
        && fl
            .mctx
            .zir
            .nodes
            .get(node)
            .is_some_and(|n| n.region == body)
    {
        return None;
    }
    match fl.val(bound_vid) {
        SsaVal::I64(v) => Some(v),
        _ => None,
    }
}

/// Resolves the pre-verified `FastPushGuard` length (via `base_off + iv`) if active.
pub(crate) fn try_fast_push_len<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    elem: FlatElemSsa,
    _ap: Value,
    slow_blk: cranelift_codegen::ir::Block,
) -> Option<Value> {
    let want = match elem {
        FlatElemSsa::I64(_) => ObjTag::FlatI64,
        FlatElemSsa::F64(_) => ObjTag::FlatF64,
        FlatElemSsa::Word(_, _) => ObjTag::Array,
    };
    let guards = &fl.mctx.ext.o15b.fast_push_guards;
    let g = guards
        .get(inputs.first()?)
        .copied()
        .filter(|g| g.want_tag == want)?;
    let SsaVal::I64(iv) = fl.val(g.iv_pvid) else {
        return None;
    };
    crate::ssa_flat_vec::guard_step(&mut fl.builder, g.fast_ok, slow_blk);
    Some(fl.builder.ins().iadd(g.base_off, iv))
}

/// Runs both standard `Theta` preallocation and Wave O15-B fast-push guard setup.
pub(crate) fn setup_theta_prealloc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    body_params: &[ValueId],
    init_vals: &mut [SsaVal],
) -> FastPushScope {
    crate::ssa_loop_prealloc::prealloc_theta_builders(fl, body, inputs, body_params, init_vals);
    setup_prealloc_fast_pushes(fl, body, inputs, body_params, init_vals)
}

/// Restores both `FlatLicmScope` and `FastPushScope` after a `Theta` body.
pub(crate) fn restore_theta_scopes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    licm_arr: crate::ssa_flat_licm::FlatLicmScope,
    fp_scope: FastPushScope,
) {
    fl.mctx.ext.active_frame_slots.flat_licm.restore(licm_arr);
    restore_fast_pushes(fl, fp_scope);
}
