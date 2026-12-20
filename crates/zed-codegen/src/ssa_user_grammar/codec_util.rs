//! Shared literal-batching, record-extraction, byte-copy, and string-retain
//! helpers for binary and text `ZUG1` user-grammar lowering.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::{ObjTag, tag};
use zed_zir::{ConstVal, NodeKind, PrimOp, ValueId, ValueOrigin};

use super::{
    REC_FIELD_STRIDE, REC_KEY_BASE, REC_VAL_PAY_BASE, REC_VAL_TAG_BASE, resolve_const_val,
};
use crate::ssa_flat_vec::{FLAT_LEN_OFF, FLAT_TAG_OFF, guard_step};
use crate::ssa_lower::FuncLowerCtx;

pub(super) fn emit_word_batched_lit_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    base: Value,
    lit: &[u8],
    slow_blk: Block,
) {
    let (b, uf, mut i) = (&mut fl.builder, MachMemFlags::new(), 0usize);
    while i + 8 <= lit.len() {
        let mut a = [0u8; 8];
        a.copy_from_slice(&lit[i..i + 8]);
        let got = b.ins().load(types::I64, uf, base, i as i32);
        let eq = b.ins().icmp_imm_s(IntCC::Equal, got, i64::from_le_bytes(a));
        guard_step(b, eq, slow_blk);
        i += 8;
    }
    if i + 4 <= lit.len() {
        let mut a = [0u8; 4];
        a.copy_from_slice(&lit[i..i + 4]);
        let got = b.ins().uload32(uf, base, i as i32);
        let eq = b
            .ins()
            .icmp_imm_s(IntCC::Equal, got, i64::from(u32::from_le_bytes(a)));
        guard_step(b, eq, slow_blk);
        i += 4;
    }
    while i < lit.len() {
        let got = b.ins().uload8(types::I64, uf, base, i as i32);
        let eq = b.ins().icmp_imm_s(IntCC::Equal, got, i64::from(lit[i]));
        guard_step(b, eq, slow_blk);
        i += 1;
    }
}

pub(super) fn emit_word_batched_lit_store<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    dst: Value,
    lit: &[u8],
) {
    let (b, uf, mut i) = (&mut fl.builder, MachMemFlags::new(), 0usize);
    while i + 8 <= lit.len() {
        let mut a = [0u8; 8];
        a.copy_from_slice(&lit[i..i + 8]);
        let v = b.ins().iconst(types::I64, i64::from_le_bytes(a));
        b.ins().store(uf, v, dst, i as i32);
        i += 8;
    }
    if i + 4 <= lit.len() {
        let mut a = [0u8; 4];
        a.copy_from_slice(&lit[i..i + 4]);
        let v = b.ins().iconst(types::I32, i64::from(u32::from_le_bytes(a)));
        b.ins().store(uf, v, dst, i as i32);
        i += 4;
    }
    while i < lit.len() {
        let v = b.ins().iconst(types::I8, i64::from(lit[i]));
        b.ins().store(uf, v, dst, i as i32);
        i += 1;
    }
}

pub(super) fn try_resolve_record_make_vids<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rec_vid: ValueId,
    sorted_syms: &[u32],
) -> Option<Vec<ValueId>> {
    let zir = fl.mctx.zir;
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(rec_vid).map(|v| v.origin)
    else {
        return None;
    };
    if !matches!(
        zir.nodes.get(node).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::RecordMake))
    ) {
        return None;
    }
    let rec_ins = zir.node_inputs(node).unwrap_or(&[]);
    if rec_ins.len() != sorted_syms.len() * 2 {
        return None;
    }
    let mut pairs: Vec<(u32, ValueId)> = Vec::with_capacity(sorted_syms.len());
    for pair in rec_ins.as_chunks::<2>().0 {
        let ConstVal::Atom(sym) = resolve_const_val(zir, pair[0])? else {
            return None;
        };
        let _ = fl.val_map.get(pair[1])?;
        pairs.push((sym.0, pair[1]));
    }
    pairs.sort_by_key(|&(sym, _)| sym);
    (!pairs.iter().zip(sorted_syms).any(|(&(g, _), &w)| g != w))
        .then(|| pairs.into_iter().map(|(_, v)| v).collect())
}

pub(super) fn emit_load_checked_record<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rt: Value,
    rp: Value,
    sorted_syms: &[u32],
    slow_blk: Block,
) -> Vec<(Value, Value)> {
    let (b, mf) = (&mut fl.builder, MachMemFlags::trusted());
    for cond in [
        b.ins().icmp_imm_s(IntCC::Equal, rt, tag::HEAP_PTR as i64),
        b.ins().icmp_imm_s(IntCC::NotEqual, rp, 0),
    ] {
        guard_step(b, cond, slow_blk);
    }
    let (otag, rlen) = (
        b.ins().uload8(types::I64, mf, rp, FLAT_TAG_OFF),
        b.ins().uload32(mf, rp, FLAT_LEN_OFF),
    );
    for cond in [
        b.ins()
            .icmp_imm_s(IntCC::Equal, otag, ObjTag::Record as i64),
        b.ins()
            .icmp_imm_s(IntCC::Equal, rlen, sorted_syms.len() as i64),
    ] {
        guard_step(b, cond, slow_blk);
    }
    let mut out = Vec::with_capacity(sorted_syms.len());
    for (i, &sym) in sorted_syms.iter().enumerate() {
        let stride = (i as i32) * REC_FIELD_STRIDE;
        let k = b.ins().uload32(mf, rp, REC_KEY_BASE + stride);
        let k_ok = b.ins().icmp_imm_s(IntCC::Equal, k, i64::from(sym));
        guard_step(b, k_ok, slow_blk);
        out.push((
            b.ins().load(types::I64, mf, rp, REC_VAL_TAG_BASE + stride),
            b.ins().load(types::I64, mf, rp, REC_VAL_PAY_BASE + stride),
        ));
    }
    out
}

pub(super) fn emit_byte_copy_loop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    dst_base: Value,
    dst_off: Value,
    src_ptr: Value,
    len: Value,
) {
    let b = &mut fl.builder;
    let (dst, zero) = (
        b.ins().iadd(dst_base, dst_off),
        b.ins().iconst(types::I64, 0),
    );
    let (hdr, body, done) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(hdr, types::I64);
    b.ins().jump(hdr, &[zero.into()]);
    b.switch_to_block(hdr);
    let idx = b.block_params(hdr)[0];
    let has = b.ins().icmp(IntCC::UnsignedLessThan, idx, len);
    b.ins().brif(has, body, &[], done, &[]);
    b.switch_to_block(body);
    b.seal_block(body);
    let mf = MachMemFlags::trusted();
    let (sp, dp) = (b.ins().iadd(src_ptr, idx), b.ins().iadd(dst, idx));
    let byte = b.ins().load(types::I8, mf, sp, 0);
    b.ins().store(mf, byte, dp, 0);
    let next = b.ins().iadd_imm_s(idx, 1);
    b.ins().jump(hdr, &[next.into()]);
    b.seal_block(hdr);
    b.switch_to_block(done);
    b.seal_block(done);
}

pub(super) fn emit_retain_input_str<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    st: Value,
    sp: Value,
) -> (Value, Value) {
    let (inc_blk, done) = (fl.builder.create_block(), fl.builder.create_block());
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, st, tag::HEAP_PTR as i64);
    fl.builder.ins().brif(is_heap, inc_blk, &[], done, &[]);
    fl.builder.switch_to_block(inc_blk);
    fl.builder.seal_block(inc_blk);
    let inc_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.inc_rc, fl.builder.func);
    fl.builder.ins().call(inc_fn, &[fl.ctx_val, st, sp]);
    fl.builder.ins().jump(done, &[]);
    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    (st, sp)
}
