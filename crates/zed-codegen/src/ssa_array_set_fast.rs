//! Inline unboxed `FlatVec<i64>` / `FlatVec<f64>` `.set` fast path (`0` `unsafe`).
//!
//! Mirrors `#119`'s unboxed `emit_array_get_fast` for `PrimOp::ArraySet`: when proof
//! optimizations are enabled (`enable_proof_opts`), the enclosing function is not
//! `@cryptosafe`, the array's static element type is `ZirType::Int` (`FlatI64`) or
//! `ZirType::F64` (`FlatF64`), and the index is an unboxed `I64`, lowers directly to:
//! `tag == HEAP_PTR && ptr != 0 && rc == 1 && obj_tag == FlatI64|FlatF64 && idx < len`
//! followed by an in-place `[ptr + idx * 8 + 24] = val` store (with NaN canonicalization
//! for `f64`) and zero C-ABI calls. Shared (`rc >= 2`) CoW, `#outOfBounds`, and non-flat
//! arrays fall back through a cold block (`set_cold_block`) to `pvec_set` /
//! `pvec_set_restitute`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::{ObjTag, tag};
use zed_zir::{NodeId, ValueId, ZirType};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, canonicalize_f64_ssa, unbox_from_word};
use crate::ssa_flat_mut_licm::guard_mut_flat_set;
use crate::ssa_flat_vec::{
    FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, FlatElemSsa, call_array_set_slow_word,
    create_slow_merge, finish_word_merge, guard_step, ssa_flat_chain,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_ext::ssa_ump_elide::emit_ump_cow_guard_or_elide;
use crate::ssa_restitute::{compute_call_restitute_mask, emit_array_set_fast};

use super::is_cryptosafe_func;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ScalarFlatKind {
    I64,
    F64,
}

impl ScalarFlatKind {
    const fn obj_tag(self) -> ObjTag {
        match self {
            Self::I64 => ObjTag::FlatI64,
            Self::F64 => ObjTag::FlatF64,
        }
    }
}

#[derive(Clone, Copy)]
enum ScalarStore {
    DirectI64(Value),
    DirectF64(Value),
    BoxedI64(Value, Value),
    BoxedF64(Value, Value),
}

impl ScalarStore {
    fn from_kind_and_val(kind: ScalarFlatKind, val_v: SsaVal) -> Option<Self> {
        match (kind, val_v) {
            (ScalarFlatKind::I64, SsaVal::I64(v)) => Some(Self::DirectI64(v)),
            (ScalarFlatKind::F64, SsaVal::F64(v)) => Some(Self::DirectF64(v)),
            (ScalarFlatKind::I64, SsaVal::Word(vt, vp)) => Some(Self::BoxedI64(vt, vp)),
            (ScalarFlatKind::F64, SsaVal::Word(vt, vp)) => Some(Self::BoxedF64(vt, vp)),
            _ => None,
        }
    }

    const fn as_flat_elem(self) -> FlatElemSsa {
        match self {
            Self::DirectI64(v) | Self::BoxedI64(_, v) => FlatElemSsa::I64(v),
            Self::DirectF64(v) => FlatElemSsa::F64(v),
            Self::BoxedF64(vt, vp) => FlatElemSsa::Word(vt, vp),
        }
    }

    fn emit_val_tag_guard(self, b: &mut FunctionBuilder<'_>, slow_blk: Block) {
        let check = match self {
            Self::BoxedI64(vt, _) => Some((vt, tag::INT as i64)),
            Self::BoxedF64(vt, _) => Some((vt, tag::F64 as i64)),
            Self::DirectI64(_) | Self::DirectF64(_) => None,
        };
        if let Some((vt, expected_tag)) = check {
            let ok = b.ins().icmp_imm_s(IntCC::Equal, vt, expected_tag);
            guard_step(b, ok, slow_blk);
        }
    }

    fn emit_store(self, b: &mut FunctionBuilder<'_>, elem_ptr: Value) {
        let mf = MachMemFlags::trusted();
        match self {
            Self::DirectI64(v) | Self::BoxedI64(_, v) => {
                b.ins().store(mf, v, elem_ptr, FLAT_DATA_OFF);
            }
            Self::DirectF64(v) => {
                let canon = canonicalize_f64_ssa(b, v);
                b.ins().store(mf, canon, elem_ptr, FLAT_DATA_OFF);
            }
            Self::BoxedF64(_, vp) => {
                let f = b.ins().bitcast(types::F64, MachMemFlags::new(), vp);
                let canon = canonicalize_f64_ssa(b, f);
                b.ins().store(mf, canon, elem_ptr, FLAT_DATA_OFF);
            }
        }
    }
}

#[derive(Clone, Copy)]
struct ScalarSetSpec {
    kind: ScalarFlatKind,
    idx_reg: Value,
    store: ScalarStore,
    elide_bounds: bool,
}

fn static_scalar_flat_kind<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    arr_vid: Option<ValueId>,
) -> Option<ScalarFlatKind> {
    let ty = &fl.mctx.zir.edge_fact(arr_vid?)?.ty;
    match ty {
        ZirType::Array(elem) => match elem.as_ref() {
            ZirType::Int => Some(ScalarFlatKind::I64),
            ZirType::F64 => Some(ScalarFlatKind::F64),
            _ => None,
        },
        _ => None,
    }
}

fn emit_inline_guards<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    arr_vid: Option<ValueId>,
    at: Value,
    ap: Value,
    spec: ScalarSetSpec,
    slow_blk: Block,
) {
    let mf = MachMemFlags::trusted();
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, at, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, is_heap, slow_blk);
    let non_null = fl.builder.ins().icmp_imm_u(IntCC::NotEqual, ap, 0);
    guard_step(&mut fl.builder, non_null, slow_blk);
    emit_ump_cow_guard_or_elide(fl, Some(nid), arr_vid, at, ap, false, slow_blk);
    let otag = fl.builder.ins().uload8(types::I64, mf, ap, FLAT_TAG_OFF);
    let tag_ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, spec.kind.obj_tag() as i64);
    guard_step(&mut fl.builder, tag_ok, slow_blk);
    if !spec.elide_bounds {
        let len = fl.builder.ins().uload32(mf, ap, FLAT_LEN_OFF);
        let in_b = fl
            .builder
            .ins()
            .icmp(IntCC::UnsignedLessThan, spec.idx_reg, len);
        guard_step(&mut fl.builder, in_b, slow_blk);
    }
}

fn emit_scalar_array_set_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    out_repr: ValRepr,
    spec: ScalarSetSpec,
) -> SsaVal {
    let mask = compute_call_restitute_mask(fl, nid);
    let arr_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let idx_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let val_v = inputs.get(2).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (at, ap) = box_to_word(&mut fl.builder, arr_v);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let out_vid = fl
        .mctx
        .zir
        .node_outputs(nid)
        .and_then(|o| o.first())
        .copied();
    let mut_h = inputs
        .first()
        .and_then(|&v| fl.mctx.ext.hoisted_mut_flat_vecs.get(v))
        .and_then(|mh| (mh.known_tag == Some(spec.kind.obj_tag())).then_some(mh));

    let base_p = if let Some(mh) = mut_h {
        spec.store.emit_val_tag_guard(&mut fl.builder, slow_blk);
        let el = spec.elide_bounds
            || fl
                .mctx
                .ext
                .hoisted_mut_flat_vecs
                .proves_idx(inputs.get(1).copied(), mh);
        guard_mut_flat_set(
            fl,
            ap,
            mh,
            None,
            spec.idx_reg,
            spec.store.as_flat_elem(),
            el,
            slow_blk,
        );
        if ssa_flat_chain::can_chain_flat_out(fl, out_vid, false)
            && let Some(ovid) = out_vid
        {
            fl.mctx.ext.hoisted_mut_flat_vecs.insert(ovid, mh);
        }
        mh.pre_ptr
    } else {
        emit_inline_guards(fl, nid, inputs.first().copied(), at, ap, spec, slow_blk);
        spec.store.emit_val_tag_guard(&mut fl.builder, slow_blk);
        ap
    };

    let off = fl.builder.ins().ishl_imm_s(spec.idx_reg, 3);
    let ptr = fl.builder.ins().iadd(base_p, off);
    spec.store.emit_store(&mut fl.builder, ptr);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(at), BlockArg::Value(base_p)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (rt, rp) = call_array_set_slow_word(fl, mask, at, ap, idx_v, val_v);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    finish_word_merge(fl, merge_blk, out_repr)
}

/// Dispatches `PrimOp::ArraySet` through the inline unboxed `FlatVec<i64>`/`FlatVec<f64>`
/// fast path when proof optimizations are enabled and the function is not `@cryptosafe`.
pub(crate) fn emit_array_set_dispatch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    out_repr: ValRepr,
    elide_bounds: bool,
) -> SsaVal {
    if !fl.mctx.opt.enabled || is_cryptosafe_func(fl) {
        let mask = compute_call_restitute_mask(fl, nid);
        let arr_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
        let idx_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
        let val_v = inputs.get(2).map_or(SsaVal::Unit, |&v| fl.val(v));
        let (at, ap) = box_to_word(&mut fl.builder, arr_v);
        let (rt, rp) = call_array_set_slow_word(fl, mask, at, ap, idx_v, val_v);
        return unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    }
    let idx_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let val_v = inputs.get(2).map_or(SsaVal::Unit, |&v| fl.val(v));
    if let (Some(kind), SsaVal::I64(idx_reg)) =
        (static_scalar_flat_kind(fl, inputs.first().copied()), idx_v)
        && let Some(store) = ScalarStore::from_kind_and_val(kind, val_v)
    {
        return emit_scalar_array_set_fast(
            fl,
            nid,
            inputs,
            out_repr,
            ScalarSetSpec {
                kind,
                idx_reg,
                store,
                elide_bounds,
            },
        );
    }
    emit_array_set_fast(fl, nid, inputs, out_repr, elide_bounds)
}

#[cfg(test)]
#[path = "ssa_array_set_fast_tests.rs"]
mod tests;
