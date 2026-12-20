//! Native Cranelift SSA lowering and C-ABI symbol wiring for embedded PEG user
//! grammars (`PrimOp::GrammarParse`, `GrammarSerialize`, `GrammarParseRecover`,
//! `R7-03b/user-grammar`), including Buffa zero-copy / inline `SmallBytes` &
//! `SmallString` views and Wolaz non-escaping stack-preallocated staging.

#![forbid(unsafe_code)]

mod bin_bits;
mod bin_parse;
mod bin_scalar;
mod bin_ser;
mod codec_util;
mod plan;
mod text_parse;
mod text_ser;
mod wolaz;

use wolaz::{can_borrow_input_bytes, try_plan_wolaz_stage};

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, InstBuilder, MachMemFlags, StackSlotData, StackSlotKind, Type, Value, types,
};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::user_grammar_rt::{RtGrammarMode, RtGrammarProgram, decode_zug1};
use zed_rt::{ObjTag, SMALL_INLINE_CAP, abi, tag};
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_stack::STACK_UNIQ_RC;
use crate::ssa_flat_vec::{FLAT_CAP_OFF, FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF};
use crate::ssa_lower::FuncLowerCtx;

const I64: Type = types::I64;
const I32: Type = types::I32;
const WORD: &[Type] = &[I64, I64];
const GRAMMAR_ARGS: &[Type] = &[I64, I32, I32, I64, I64];
pub(super) const REC_KEY_BASE: i32 = 24;
pub(super) const REC_VAL_TAG_BASE: i32 = 32;
pub(super) const REC_VAL_PAY_BASE: i32 = 40;
pub(super) const REC_FIELD_STRIDE: i32 = 24;
pub(super) const HDR_RESERVED_OFF: i32 = 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StagedKind {
    Record,
    Bytes,
    Str,
    FlatI64,
}

/// Declared Cranelift `FuncId` handles for embedded user-grammar C-ABI shims.
#[derive(Clone, Copy, Debug)]
pub(crate) struct UserGrammarRtSymbols {
    pub(crate) parse: ClifFuncId,
    pub(crate) serialize: ClifFuncId,
    pub(crate) parse_recover: ClifFuncId,
}

/// Registers embedded user-grammar C-ABI symbols with Cranelift JIT.
pub(crate) fn register_user_grammar_symbols(builder: &mut JITBuilder) {
    for (name, ptr) in [
        (
            "zed_rt_user_grammar_parse",
            abi::zed_rt_user_grammar_parse as *const u8,
        ),
        (
            "zed_rt_user_grammar_serialize",
            abi::zed_rt_user_grammar_serialize as *const u8,
        ),
        (
            "zed_rt_user_grammar_parse_recover",
            abi::zed_rt_user_grammar_parse_recover as *const u8,
        ),
    ] {
        builder.symbol(name, ptr);
    }
}

/// Declares embedded user-grammar C-ABI symbols as imports in `module`.
pub(crate) fn declare_user_grammar_symbols<M: Module>(
    module: &mut M,
) -> Result<UserGrammarRtSymbols, CodegenError> {
    let sig = make_sig(module, GRAMMAR_ARGS, WORD);
    let mut decl = |name| {
        module
            .declare_function(name, Linkage::Import, &sig)
            .map_err(CodegenError::from)
    };
    Ok(UserGrammarRtSymbols {
        parse: decl("zed_rt_user_grammar_parse")?,
        serialize: decl("zed_rt_user_grammar_serialize")?,
        parse_recover: decl("zed_rt_user_grammar_parse_recover")?,
    })
}

/// Lowers `PrimOp::GrammarParse`, `GrammarSerialize`, or `GrammarParseRecover`.
pub(crate) fn try_emit_user_grammar_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let syms = fl.mctx.rt.r7.user_grammar;
    let can_spec = cfg!(target_endian = "little")
        && fl.mctx.opt.enabled
        && !crate::ssa_prim_domain::is_cryptosafe_func(fl)
        && !inputs
            .iter()
            .any(|&v| fl.mctx.ct_rc_scopes.is_ct(fl.mctx.zir, v));
    match op {
        PrimOp::GrammarParse | PrimOp::GrammarSerialize => {
            if can_spec && let Some((p, r)) = extract_const_zug1(fl.mctx.zir, inputs) {
                let spec = match (op, p.mode) {
                    (PrimOp::GrammarParse, RtGrammarMode::Binary) => {
                        bin_parse::try_emit_binary_parse(fl, &p, r, inputs, out_repr)
                    }
                    (PrimOp::GrammarParse, RtGrammarMode::Text) => {
                        text_parse::try_emit_text_parse(fl, &p, r, inputs, out_repr)
                    }
                    (_, RtGrammarMode::Binary) => {
                        bin_ser::try_emit_binary_serialize(fl, &p, r, inputs, out_repr)
                    }
                    (_, RtGrammarMode::Text) => {
                        text_ser::try_emit_text_serialize(fl, &p, r, inputs, out_repr)
                    }
                };
                if spec.is_some() {
                    return spec;
                }
            }
            let sym = if op == PrimOp::GrammarParse {
                syms.parse
            } else {
                syms.serialize
            };
            Some(emit_grammar_call(fl, sym, inputs, out_repr))
        }
        PrimOp::GrammarParseRecover => {
            Some(emit_grammar_call(fl, syms.parse_recover, inputs, out_repr))
        }
        _ => None,
    }
}

fn extract_const_zug1(zir: &ZirModule, inputs: &[ValueId]) -> Option<(RtGrammarProgram, u32)> {
    let [blob_vid, rule_vid, ..] = *inputs else {
        return None;
    };
    let ConstVal::Bytes(blob) = resolve_const_val(zir, blob_vid)? else {
        return None;
    };
    let ConstVal::Int(raw_rule) = resolve_const_val(zir, rule_vid)? else {
        return None;
    };
    let rule_idx = raw_rule.to_i64().and_then(|v| u32::try_from(v).ok())?;
    Some((decode_zug1(blob)?, rule_idx))
}

pub(super) fn resolve_const_val(zir: &ZirModule, mut vid: ValueId) -> Option<&ConstVal> {
    for _ in 0..16 {
        match zir.values.get(vid)?.origin {
            ValueOrigin::NodeOutput { node, .. } => {
                let nd = zir.nodes.get(node)?;
                match nd.kind {
                    NodeKind::Const(cid) => return zir.const_val(cid),
                    NodeKind::LoadParam { index } => {
                        vid = resolve_outer_region_input(zir, nd.region, index as usize)?;
                    }
                    _ => return None,
                }
            }
            ValueOrigin::RegionParam { region, index } => {
                vid = resolve_outer_region_input(zir, region, index as usize)?;
            }
        }
    }
    None
}

fn resolve_outer_region_input(zir: &ZirModule, target: RegionId, idx: usize) -> Option<ValueId> {
    for raw_idx in 0..zir.nodes.len() {
        let nid = NodeId(raw_idx as u32);
        let (Some(node), Some(ins)) = (zir.nodes.get(nid), zir.node_inputs(nid)) else {
            continue;
        };
        match node.kind {
            NodeKind::Theta { body } | NodeKind::ElseHandle { body, .. } if body == target => {
                return ins.get(idx).copied();
            }
            NodeKind::ElseHandle {
                arms, default_arm, ..
            } if default_arm == Some(target)
                || zir
                    .else_arms(arms)
                    .is_some_and(|as_| as_.iter().any(|a| a.handler == target)) =>
            {
                return idx.checked_sub(1).and_then(|k| ins.get(k).copied());
            }
            NodeKind::Gamma { branches }
                if zir
                    .gamma_branches(branches)
                    .is_some_and(|bs| bs.contains(&target)) =>
            {
                return ins.get(idx + 1).copied();
            }
            _ => {}
        }
    }
    None
}

pub(super) fn emit_grammar_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let arg_vals = fl.vals(inputs);
    let (args_ptr, args_len) = pack_words_to_slot(&mut fl.builder, &arg_vals);
    let at = fl.mctx.atoms;
    let invalid = fl.builder.ins().iconst(I32, i64::from(at.invalid));
    let alloc = fl.builder.ins().iconst(I32, i64::from(at.alloc_failed));
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, invalid, alloc, args_ptr, args_len]);
    let r = fl.builder.inst_results(call);
    let (rt, rp) = (r[0], r[1]);
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}

pub(super) fn finish_grammar_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    slow_blk: Block,
    merge_blk: Block,
    (ft, fp): (Value, Value),
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    fl.builder.ins().jump(merge_blk, &[ft.into(), fp.into()]);
    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let slow_res = emit_grammar_call(fl, sym, inputs, ValRepr::BoxedWord);
    let (st, sp) = box_to_word(&mut fl.builder, slow_res);
    fl.builder.ins().jump(merge_blk, &[st.into(), sp.into()]);
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    let (mt, mp) = (ps[0], ps[1]);
    unbox_from_word(&mut fl.builder, out_repr, mt, mp)
}

pub(super) fn alloc_stack_ptr<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, bytes: usize) -> Value {
    let ss = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        bytes.max(16) as u32,
        3,
    ));
    fl.builder.ins().stack_addr(I64, ss, 0)
}

pub(super) fn emit_rt_const_buf<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    ptr: Value,
    len_v: Value,
) -> (Value, Value) {
    let atoms = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms, ptr, len_v]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

pub(super) fn emit_stack_rc_header<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ptr: Value,
    obj_tag: ObjTag,
    len_i32: Value,
    cap_u32: u32,
    reserved_i32: Option<Value>,
) {
    let (b, mf) = (&mut fl.builder, MachMemFlags::trusted());
    let rc_v = b.ins().iconst(I64, STACK_UNIQ_RC);
    let (tag_v, cap_v) = (
        b.ins().iconst(I32, obj_tag as i64),
        b.ins().iconst(I32, i64::from(cap_u32)),
    );
    let res_v = reserved_i32.unwrap_or_else(|| b.ins().iconst(I32, 0));
    b.ins().store(mf, rc_v, ptr, FLAT_RC_OFF);
    for (off, v) in [
        (FLAT_TAG_OFF, tag_v),
        (FLAT_LEN_OFF, len_i32),
        (FLAT_CAP_OFF, cap_v),
        (HDR_RESERVED_OFF, res_v),
    ] {
        b.ins().store(mf, v, ptr, off);
    }
}

pub(super) fn emit_sorted_record_out<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    use_stack: bool,
    sorted_fields: &[(u32, usize)],
    slots: &[(Value, Value)],
) -> (Value, Value) {
    if use_stack {
        let count = sorted_fields.len();
        let ptr = alloc_stack_ptr(fl, 24 + count * 24);
        let len_v = fl.builder.ins().iconst(I32, count as i64);
        emit_stack_rc_header(fl, ptr, ObjTag::Record, len_v, count as u32, None);
        let (b, mf) = (&mut fl.builder, MachMemFlags::trusted());
        let z32 = b.ins().iconst(I32, 0);
        for (i, &(sym, slot_idx)) in sorted_fields.iter().enumerate() {
            let (off, k_v, (vt, vp)) = (
                (i as i32) * REC_FIELD_STRIDE,
                b.ins().iconst(I32, i64::from(sym)),
                slots[slot_idx],
            );
            b.ins().store(mf, k_v, ptr, REC_KEY_BASE + off);
            b.ins().store(mf, z32, ptr, REC_KEY_BASE + 4 + off);
            b.ins().store(mf, vt, ptr, REC_VAL_TAG_BASE + off);
            b.ins().store(mf, vp, ptr, REC_VAL_PAY_BASE + off);
        }
        return (b.ins().iconst(I64, tag::HEAP_PTR as i64), ptr);
    }
    let atom_tag = fl.builder.ins().iconst(I64, tag::ATOM as i64);
    let mut words = Vec::with_capacity(sorted_fields.len() * 2);
    for &(sym, slot_idx) in sorted_fields {
        let (sym_v, (vt, vp)) = (
            fl.builder.ins().iconst(I64, i64::from(sym)),
            slots[slot_idx],
        );
        words.extend([SsaVal::Word(atom_tag, sym_v), SsaVal::Word(vt, vp)]);
    }
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &words);
    emit_rt_const_buf(fl, fl.mctx.rt.record_make, ptr, len)
}

pub(super) fn emit_small_word_from_zeroed<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    dst_base: Value,
    len_val: Value,
    small_tag: u64,
) -> (Value, Value) {
    let (b, uf) = (&mut fl.builder, MachMemFlags::new());
    let (w0, wp) = (
        b.ins().load(I64, uf, dst_base, 0),
        b.ins().load(I64, uf, dst_base, 6),
    );
    let (len_sh, pay_lo) = (b.ins().ishl_imm_u(len_val, 8), b.ins().ishl_imm_u(w0, 16));
    let hdr = b.ins().bor_imm_u(len_sh, small_tag as i64);
    (b.ins().bor(hdr, pay_lo), wp)
}

pub(super) fn emit_finalize_flat_slot<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (slot_ptr, dst_base, out_len): (Value, Value, Value),
    cap: usize,
    (small_tag, obj_tag, is_rope_leaf): (u64, ObjTag, bool),
    wolaz_cond: Option<Value>,
    rt_sym: ClifFuncId,
) -> (Value, Value) {
    let (small_blk, large_blk, done) = (
        fl.builder.create_block(),
        fl.builder.create_block(),
        fl.builder.create_block(),
    );
    fl.builder.append_block_param(done, I64);
    fl.builder.append_block_param(done, I64);
    let is_small = fl.builder.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        out_len,
        SMALL_INLINE_CAP as i64,
    );
    fl.builder
        .ins()
        .brif(is_small, small_blk, &[], large_blk, &[]);

    fl.builder.switch_to_block(small_blk);
    fl.builder.seal_block(small_blk);
    let (st, sp) = emit_small_word_from_zeroed(fl, dst_base, out_len, small_tag);
    fl.builder.ins().jump(done, &[st.into(), sp.into()]);

    fl.builder.switch_to_block(large_blk);
    fl.builder.seal_block(large_blk);
    if let Some(cond) = wolaz_cond {
        let (stack_blk, heap_blk) = (fl.builder.create_block(), fl.builder.create_block());
        fl.builder.ins().brif(cond, stack_blk, &[], heap_blk, &[]);
        fl.builder.switch_to_block(stack_blk);
        fl.builder.seal_block(stack_blk);
        let len32 = fl.builder.ins().ireduce(I32, out_len);
        emit_stack_rc_header(
            fl,
            slot_ptr,
            obj_tag,
            len32,
            cap as u32,
            is_rope_leaf.then_some(len32),
        );
        let htag = fl.builder.ins().iconst(I64, tag::HEAP_PTR as i64);
        fl.builder.ins().jump(done, &[htag.into(), slot_ptr.into()]);
        fl.builder.switch_to_block(heap_blk);
        fl.builder.seal_block(heap_blk);
    }
    let (ht, hp) = emit_rt_const_buf(fl, rt_sym, dst_base, out_len);
    fl.builder.ins().jump(done, &[ht.into(), hp.into()]);

    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    let ps = fl.builder.block_params(done);
    (ps[0], ps[1])
}

#[cfg(test)]
#[path = "ssa_user_grammar_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "ssa_user_grammar_tests_plan.rs"]
mod tests_plan;
