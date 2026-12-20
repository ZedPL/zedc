//! Inline `ObjTag::Array` / single-tail `PVecRoot` indexing, `Len` header dispatch,
//! and register-only (`0 B` heap) `RangeMake` / `RangeSlice` / `SeqSlice` ZIR scalarization.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_rt::ObjTag;
use zed_zir::{
    AliasClass, ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
    ZirType,
};

use crate::abi_map::{SsaVal, ValRepr};
use crate::proof_fold::domain_i128_bounds;
use crate::ssa_coll::emit_array_get_slow;
use crate::ssa_flat_vec::{
    FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, classify_index, create_slow_merge, guard_heap_pre,
    guard_step, jump_ssa,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_o15b_fast::{bounded_i64_fact, collect_body_regions, kill_zir_node, push_zir_node};

const BYTES_SLICE_LEN_OFF: i32 = FLAT_DATA_OFF + 24;
const PVEC_LEN_OFF: i32 = FLAT_DATA_OFF;
const PVEC_TAIL_PTR_OFF: i32 = FLAT_DATA_OFF + 32;
const PVEC_SHIFT_PAD_OFF: i32 = FLAT_DATA_OFF + 40;
const PVEC_SINGLE_TAIL_MAX: i64 = 32;
const SAFE_LIM: i128 = 1i128 << 60;
const LEN_AT_HDR_MASK: i64 = (1i64 << (ObjTag::Tuple as u8))
    | (1i64 << (ObjTag::Array as u8))
    | (1i64 << (ObjTag::Record as u8))
    | (1i64 << (ObjTag::BytesBuf as u8))
    | (1i64 << (ObjTag::FlatI64 as u8))
    | (1i64 << (ObjTag::FlatF64 as u8));

/// Inline tag-dispatched length load for `Flat*`/`BytesBuf`/`Array`/`Tuple`/`Record`/`PVecRoot`/`BytesSlice`.
pub(crate) fn emit_inline_len_dispatch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    mf: MachMemFlags,
    cp: Value,
    obj_tag: Value,
    slow_blk: Block,
) -> Value {
    let b = &mut fl.builder;
    let one = b.ins().iconst(types::I64, 1);
    let bit = b.ins().ishl(one, obj_tag);
    let hit = b.ins().band_imm_u(bit, LEN_AT_HDR_MASK);
    let is_hdr = b.ins().icmp_imm_u(IntCC::NotEqual, hit, 0);
    let (hb, ob, jb) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(jb, types::I64);
    b.ins().brif(is_hdr, hb, &[], ob, &[]);
    b.switch_to_block(hb);
    b.seal_block(hb);
    let hlen = b.ins().uload32(mf, cp, FLAT_LEN_OFF);
    b.ins().jump(jb, &[BlockArg::Value(hlen)]);
    b.switch_to_block(ob);
    b.seal_block(ob);
    let pv_t = ObjTag::PVecRoot as i64;
    let is_pv = b.ins().icmp_imm_u(IntCC::Equal, obj_tag, pv_t);
    let (pvb, bsb) = (b.create_block(), b.create_block());
    b.ins().brif(is_pv, pvb, &[], bsb, &[]);
    b.switch_to_block(pvb);
    b.seal_block(pvb);
    let plen = b.ins().load(types::I64, mf, cp, PVEC_LEN_OFF);
    b.ins().jump(jb, &[BlockArg::Value(plen)]);
    b.switch_to_block(bsb);
    b.seal_block(bsb);
    let bs_t = ObjTag::BytesSlice as i64;
    let is_bs = b.ins().icmp_imm_u(IntCC::Equal, obj_tag, bs_t);
    guard_step(b, is_bs, slow_blk);
    let slen = b.ins().load(types::I64, mf, cp, BYTES_SLICE_LEN_OFF);
    b.ins().jump(jb, &[BlockArg::Value(slen)]);
    b.switch_to_block(jb);
    b.seal_block(jb);
    b.block_params(jb)[0]
}

/// Emits inline `PrimOp::ArrayGet` for `ObjTag::Array` and single-tail `PVecRoot` (`len <= 32`).
pub(crate) fn try_emit_pvec_single_tail_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    coll: (Value, Value),
    idx_v: SsaVal,
    elide_bounds: bool,
) -> Option<SsaVal> {
    let ZirType::Array(elem) = &fl.mctx.zir.edge_fact(*inputs.first()?)?.ty else {
        return None;
    };
    use ZirType as T;
    if matches!(elem.as_ref(), T::Int | T::F64 | T::F32 | T::Unknown) {
        return None;
    }
    let (idx_ok, idx_reg, elide) = classify_index(&mut fl.builder, idx_v, elide_bounds)?;
    let (ct, cp) = coll;
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    guard_heap_pre(&mut fl.builder, ct, idx_ok, slow_blk);
    let mf = MachMemFlags::trusted();
    let base_ptr = emit_arr_or_pvec_base(&mut fl.builder, mf, cp, idx_reg, elide, slow_blk);
    let elem_off = fl.builder.ins().ishl_imm_u(idx_reg, 4);
    let ep_base = fl.builder.ins().iadd(base_ptr, elem_off);
    let et = fl
        .builder
        .ins()
        .load(types::I64, mf, ep_base, FLAT_DATA_OFF);
    let ep = fl
        .builder
        .ins()
        .load(types::I64, mf, ep_base, FLAT_DATA_OFF + 8);
    crate::ssa_stack_fast::emit_tuple_elem_inc_rc(fl, mf, et, ep, merge_blk);
    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let sv = emit_array_get_slow(fl, ct, cp, idx_v, ValRepr::BoxedWord, elide);
    jump_ssa(&mut fl.builder, merge_blk, sv);
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let p = fl.builder.block_params(merge_blk);
    Some(SsaVal::Word(p[0], p[1]))
}

fn emit_arr_or_pvec_base(
    b: &mut cranelift_frontend::FunctionBuilder<'_>,
    mf: MachMemFlags,
    cp: Value,
    idx_reg: Value,
    elide: bool,
    slow_blk: Block,
) -> Value {
    let tag_v = b.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let is_arr = b
        .ins()
        .icmp_imm_u(IntCC::Equal, tag_v, ObjTag::Array as i64);
    let (ab, pb, eb) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(eb, types::I64);
    b.ins().brif(is_arr, ab, &[], pb, &[]);
    b.switch_to_block(ab);
    b.seal_block(ab);
    if !elide {
        let alen = b.ins().uload32(mf, cp, FLAT_LEN_OFF);
        let in_b = b.ins().icmp(IntCC::UnsignedLessThan, idx_reg, alen);
        guard_step(b, in_b, slow_blk);
    }
    b.ins().jump(eb, &[BlockArg::Value(cp)]);
    b.switch_to_block(pb);
    b.seal_block(pb);
    let pv_t = ObjTag::PVecRoot as i64;
    let is_pv = b.ins().icmp_imm_u(IntCC::Equal, tag_v, pv_t);
    guard_step(b, is_pv, slow_blk);
    let sp = b.ins().load(types::I64, mf, cp, PVEC_SHIFT_PAD_OFF);
    let sp0 = b.ins().icmp_imm_u(IntCC::Equal, sp, 0);
    guard_step(b, sp0, slow_blk);
    let len = b.ins().load(types::I64, mf, cp, PVEC_LEN_OFF);
    let max_t = PVEC_SINGLE_TAIL_MAX;
    let sm = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, len, max_t);
    guard_step(b, sm, slow_blk);
    if !elide {
        let in_b = b.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
        guard_step(b, in_b, slow_blk);
    }
    let tail = b.ins().load(types::I64, mf, cp, PVEC_TAIL_PTR_OFF);
    b.ins().jump(eb, &[BlockArg::Value(tail)]);
    b.switch_to_block(eb);
    b.seal_block(eb);
    b.block_params(eb)[0]
}

#[derive(Clone, Copy)]
enum CKind {
    Make(ValueId, ValueId, bool),
    Slice(ValueId, ValueId, ValueId),
}

#[derive(Clone, Copy)]
struct Aff(Option<ValueId>, i64);

#[derive(Clone, Copy)]
struct Cand(RegionId, CKind, Aff, (i64, i64), i64);

type IdPairMap = FastHashMap<NodeId, (ValueId, ValueId)>;

/// Returns `true` when `zir` has any `RangeMake` eligible for register scalarization.
#[must_use]
pub(crate) fn has_scalarizable_ranges(zir: &ZirModule) -> bool {
    zir.keypaths.is_empty()
        && zir.nodes.iter_enumerated().any(|(nid, n)| {
            matches!(n.kind, NodeKind::Prim(PrimOp::RangeMake { .. }))
                && zir.node_inputs(nid).is_some_and(|s| {
                    s.len() == 2 && aff_of(zir, s[0]).is_some() && aff_of(zir, s[1]).is_some()
                })
        })
}

/// Scalarizes non-escaping proven-ordered `RangeMake` / `RangeSlice` / `SeqSlice` chains (`0 B` heap).
pub(crate) fn scalarize_non_escaping_ranges(zir: &mut ZirModule) -> usize {
    if !has_scalarizable_ranges(zir) {
        return 0;
    }
    let bodies: Vec<RegionId> = zir.funcs.iter_enumerated().map(|(_, f)| f.body).collect();
    let total: usize = bodies.into_iter().map(|b| scalarize_body(zir, b)).sum();
    if total > 0 {
        zir.ddg_ranks.clear();
        for f in &mut zir.edge_facts {
            f.alias = AliasClass::Unknown;
        }
    }
    total
}

fn scalarize_body(zir: &mut ZirModule, body: RegionId) -> usize {
    let regions = collect_body_regions(zir, body);
    let cands = find_cands(zir, &regions);
    if cands.is_empty() {
        return 0;
    }
    let (bad, l_map, g_map) = check_cand_uses(zir, &regions, &cands);
    if cands.keys().all(|v| bad.contains(v)) {
        return 0;
    }
    rewrite_cands(zir, &regions, &cands, &bad, &l_map, &g_map)
}

fn find_cands(zir: &ZirModule, regions: &[RegionId]) -> FastHashMap<ValueId, Cand> {
    let mut cands = FastHashMap::default();
    for &rid in regions {
        for &nid in zir.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            let out = zir.node_outputs(nid).and_then(|o| o.first());
            let (Some(n), Some(ins), Some(&ov)) = (zir.nodes.get(nid), zir.node_inputs(nid), out)
            else {
                continue;
            };
            if let (NodeKind::Prim(PrimOp::RangeMake { inclusive }), &[a, b]) = (n.kind, ins)
                && let (Some((aa, al, ah)), Some((ba, _, bh))) = (aff_of(zir, a), aff_of(zir, b))
                && let Some(la) = aff_diff_nonneg(ba, aa, i64::from(inclusive))
            {
                let d_hi = (i128::from(bh) - i128::from(al)) + i128::from(inclusive);
                let ck = CKind::Make(a, b, inclusive);
                cands.insert(ov, Cand(rid, ck, la, (al, ah), d_hi.max(0) as i64));
            } else if let (NodeKind::Prim(PrimOp::RangeSlice | PrimOp::SeqSlice), &[s, lo, hi]) =
                (n.kind, ins)
                && let Some(&p) = cands.get(&s).filter(|p| p.0 == rid)
                && let (Some((loa, lol, _)), Some((hia, _, _))) = (aff_of(zir, lo), aff_of(zir, hi))
                && lol >= 0
                && let Some(la) = aff_diff_nonneg(hia, loa, 0)
                && aff_diff_nonneg(p.2, hia, 0).is_some()
            {
                let sb = (p.3.0, p.3.1.saturating_add(p.4));
                cands.insert(ov, Cand(rid, CKind::Slice(s, lo, hi), la, sb, p.4));
            }
        }
    }
    cands
}

fn check_cand_uses(
    zir: &ZirModule,
    regions: &[RegionId],
    cands: &FastHashMap<ValueId, Cand>,
) -> (FastHashSet<ValueId>, IdPairMap, IdPairMap) {
    let mut bad = FastHashSet::default();
    let (mut l_map, mut g_map) = (IdPairMap::default(), IdPairMap::default());
    for &rid in regions {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &v in &reg.results {
            if cands.contains_key(&v) {
                bad.insert(v);
            }
        }
        for &nid in &reg.nodes {
            let Some(k) = zir.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            if matches!(k, NodeKind::Return) {
                continue;
            }
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            let outs = zir.node_outputs(nid).unwrap_or(&[]);
            for (s, &iv) in ins.iter().enumerate() {
                let Some(&c) = cands.get(&iv) else { continue };
                if s == 0 && outs.first().is_some_and(|o| cands.contains_key(o)) {
                    continue;
                }
                if s == 0 && k == NodeKind::Prim(PrimOp::RangeLen) && rid == c.0 && outs.len() == 1
                {
                    l_map.insert(nid, (iv, outs[0]));
                } else if s == 0
                    && k == NodeKind::Prim(PrimOp::RangeGet)
                    && ins.len() == 2
                    && outs.len() == 1
                    && is_inbounds_theta_iv(zir, c.0, iv, ins[1])
                {
                    g_map.insert(nid, (iv, outs[0]));
                } else {
                    bad.insert(iv);
                }
            }
        }
    }
    for _ in 0..cands.len() {
        for (&v, c) in cands {
            if let CKind::Slice(s, _, _) = c.1
                && (bad.contains(&v) || bad.contains(&s))
            {
                bad.extend([v, s]);
            }
        }
    }
    (bad, l_map, g_map)
}

fn is_inbounds_theta_iv(zir: &ZirModule, def_rid: RegionId, rv: ValueId, idx: ValueId) -> bool {
    match zir.values.get(idx).map(|v| v.origin) {
        Some(ValueOrigin::RegionParam {
            region: tb,
            index: 0,
        }) => {
            let res = zir.regions.get(tb).map_or(&[][..], |r| &r.results);
            let (Some(&cond), Some(&nxt)) = (res.first(), res.get(1)) else {
                return false;
            };
            let Some(ValueOrigin::NodeOutput { node: cn, .. }) =
                zir.values.get(cond).map(|v| v.origin)
            else {
                return false;
            };
            let Some(&[ca, cb]) = zir.node_inputs(cn) else {
                return false;
            };
            let is_len = |&ln: &NodeId| {
                zir.nodes.get(ln).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::RangeLen))
                    && zir.node_inputs(ln) == Some(&[rv])
                    && zir.node_outputs(ln) == Some(&[cb])
            };
            zir.nodes.get(cn).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::Lt))
                && ca == nxt
                && zir
                    .regions
                    .get(def_rid)
                    .is_some_and(|dr| dr.nodes.iter().any(is_len))
        }
        _ => false,
    }
}

fn rewrite_cands(
    zir: &mut ZirModule,
    regions: &[RegionId],
    cands: &FastHashMap<ValueId, Cand>,
    bad: &FastHashSet<ValueId>,
    l_map: &IdPairMap,
    g_map: &IdPairMap,
) -> usize {
    let (mut low, mut subst) = (FastHashMap::default(), FastHashMap::default());
    for &rid in regions {
        let Some(old) = zir.regions.get(rid).map(|r| r.nodes.clone()) else {
            continue;
        };
        let (mut ns, mut chg) = (Vec::with_capacity(old.len() + 6), false);
        for nid in old {
            if let Some(&ov) = zir.node_outputs(nid).and_then(|o| o.first())
                && let Some(&c) = cands.get(&ov)
                && !bad.contains(&ov)
            {
                let pair = emit_cand_nodes(zir, &mut ns, rid, c, &low);
                low.insert(ov, pair);
                kill_zir_node(zir, nid);
                chg = true;
            } else if let Some(&(rv, lo)) = l_map.get(&nid)
                && let Some(&(_, lv)) = low.get(&rv)
            {
                subst.insert(lo, lv);
                kill_zir_node(zir, nid);
                chg = true;
            } else if let Some(&(rv, gout)) = g_map.get(&nid)
                && let Some(&(sv, _)) = low.get(&rv)
            {
                let c = cands[&rv];
                if let Some(n) = zir.nodes.get_mut(nid) {
                    n.kind = NodeKind::Prim(PrimOp::Add);
                    zir.value_pool[n.inputs.start as usize] = sv;
                }
                if let Some(f) = zir.edge_facts.get_mut(gout.0 as usize) {
                    *f = bounded_i64_fact(c.3.0, c.3.1.saturating_add(c.4));
                }
            }
            ns.push(nid);
        }
        if chg && let Some(r) = zir.regions.get_mut(rid) {
            r.nodes = ns;
        }
    }
    if !subst.is_empty() {
        for &rid in regions {
            let Some(nids) = zir.regions.get(rid).map(|r| r.nodes.clone()) else {
                continue;
            };
            for nid in nids {
                if let Some(sp) = zir.nodes.get(nid).map(|n| n.inputs) {
                    let (a, b) = (sp.start as usize, (sp.start + sp.len) as usize);
                    for slot in &mut zir.value_pool[a..b] {
                        while let Some(&nv) = subst.get(slot) {
                            *slot = nv;
                        }
                    }
                }
            }
            if let Some(rm) = zir.regions.get_mut(rid) {
                for v in &mut rm.results {
                    while let Some(&nv) = subst.get(v) {
                        *v = nv;
                    }
                }
            }
        }
    }
    low.len()
}

fn emit_cand_nodes(
    zir: &mut ZirModule,
    ns: &mut Vec<NodeId>,
    rid: RegionId,
    c: Cand,
    low: &FastHashMap<ValueId, (ValueId, ValueId)>,
) -> (ValueId, ValueId) {
    let lf = bounded_i64_fact(0, c.4);
    let (sub_k, add_k) = (NodeKind::Prim(PrimOp::Sub), NodeKind::Prim(PrimOp::Add));
    match c.1 {
        CKind::Make(a, b, inc) => {
            let mut lv = push_zir_node(zir, ns, rid, sub_k, &[b, a], lf.clone());
            if inc {
                let oc = zir.consts.push(ConstVal::Int(Int::from(1)));
                let f1 = bounded_i64_fact(1, 1);
                let one = push_zir_node(zir, ns, rid, NodeKind::Const(oc), &[], f1);
                lv = push_zir_node(zir, ns, rid, add_k, &[lv, one], lf);
            }
            (a, lv)
        }
        CKind::Slice(src, lo, hi) => {
            let sf = bounded_i64_fact(c.3.0, c.3.1);
            let nst = push_zir_node(zir, ns, rid, add_k, &[low[&src].0, lo], sf);
            (nst, push_zir_node(zir, ns, rid, sub_k, &[hi, lo], lf))
        }
    }
}

fn aff_diff_nonneg(hi: Aff, lo: Aff, extra: i64) -> Option<Aff> {
    let d = hi.1.checked_sub(lo.1)?.checked_add(extra)?;
    match (hi.0, lo.0) {
        (b, a) if a == b && d >= 0 => Some(Aff(None, d)),
        (Some(v), None) if d >= 0 => Some(Aff(Some(v), d)),
        _ => None,
    }
}

fn aff_of(zir: &ZirModule, vid: ValueId) -> Option<(Aff, i64, i64)> {
    let f = zir.edge_fact(vid).filter(|f| f.ty == ZirType::Int)?;
    if let ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin {
        match zir.nodes.get(node)?.kind {
            NodeKind::Const(cid) => {
                let Some(ConstVal::Int(n)) = zir.const_val(cid) else {
                    return None;
                };
                let c = n
                    .to_i64()
                    .filter(|&c| (-SAFE_LIM..=SAFE_LIM).contains(&i128::from(c)))?;
                return Some((Aff(None, c), c, c));
            }
            NodeKind::Prim(PrimOp::Add) => {
                if let &[a, b] = zir.node_inputs(node)?
                    && let (Some((aa, al, ah)), Some((ba, bl, bh))) =
                        (aff_of(zir, a), aff_of(zir, b))
                    && let Some(k) = aa.1.checked_add(ba.1)
                {
                    let base = match (aa.0, ba.0) {
                        (x, None) => x,
                        (None, y) => y,
                        _ => return None,
                    };
                    let (lo, hi) = (
                        i128::from(al) + i128::from(bl),
                        i128::from(ah) + i128::from(bh),
                    );
                    if lo >= -SAFE_LIM && hi <= SAFE_LIM {
                        return Some((Aff(base, k), lo as i64, hi as i64));
                    }
                }
            }
            _ => {}
        }
    }
    let (lo, hi) = domain_i128_bounds(f.domain.as_ref()?)?;
    (lo >= 0 && hi <= SAFE_LIM && lo <= hi).then_some((Aff(Some(vid), 0), lo as i64, hi as i64))
}
