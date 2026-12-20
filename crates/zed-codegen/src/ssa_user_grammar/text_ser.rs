//! Direct-to-Cranelift SSA lowering for constant `ZUG1` text `GrammarSerialize`
//! and shared `RecordMake` / heap `ObjTag::Record` field extractors.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::user_grammar_rt::{RtGExpr, RtGrammarProgram, RtRepeatKind, RtRuleKind};
use zed_rt::{ObjTag, tag};
use zed_zir::ValueId;

use super::codec_util::{
    emit_byte_copy_loop, emit_load_checked_record, emit_retain_input_str,
    emit_word_batched_lit_store, try_resolve_record_make_vids,
};
use super::{
    HDR_RESERVED_OFF, StagedKind, alloc_stack_ptr, emit_finalize_flat_slot, finish_grammar_merge,
    try_plan_wolaz_stage,
};
use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_flat_vec::{FLAT_DATA_OFF, FLAT_LEN_OFF, create_slow_merge, guard_step};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_str_fast::ssa_str_licm::emit_str_view;

const TEXT_SER_BUF_CAP: usize = 256;
const MAX_TEXT_DEPTH: usize = 16;
const MAX_TEXT_STEPS: usize = 128;

enum TextSerStep {
    Lit(Vec<u8>),
    Field(usize),
}

enum TextSerPlan {
    Token,
    Phrase {
        all_ascii_lits: bool,
        sorted_syms: Vec<u32>,
        steps: Vec<TextSerStep>,
    },
}

pub(super) fn try_emit_text_serialize<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    prog: &RtGrammarProgram,
    rule_idx: u32,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if inputs.len() != 3 {
        return None;
    }
    Some(match plan_text_serialize(prog, rule_idx)? {
        TextSerPlan::Token => emit_token_serialize(fl, inputs, out_repr),
        TextSerPlan::Phrase {
            all_ascii_lits,
            sorted_syms,
            steps,
        } => emit_phrase_serialize(fl, all_ascii_lits, &sorted_syms, &steps, inputs, out_repr),
    })
}

fn plan_text_serialize(prog: &RtGrammarProgram, rule_idx: u32) -> Option<TextSerPlan> {
    let rule = prog.rules.get(rule_idx as usize)?;
    if rule.is_lr {
        return None;
    }
    if rule.kind == RtRuleKind::Token {
        return Some(TextSerPlan::Token);
    }
    if rule.kind != RtRuleKind::StructPhrase {
        return None;
    }
    let (mut raw_steps, mut syms, mut all_ascii_lits) = (Vec::new(), Vec::new(), true);
    collect_text_ser_expr(
        prog,
        rule.root_expr,
        0,
        &mut raw_steps,
        &mut syms,
        &mut all_ascii_lits,
    )?;
    syms.sort_unstable();
    if syms.windows(2).any(|w| w[0] == w[1]) {
        return None;
    }
    let steps = raw_steps
        .into_iter()
        .map(|item| match item {
            Ok(lit) => Ok(TextSerStep::Lit(lit)),
            Err(sym) => syms.binary_search(&sym).map(TextSerStep::Field),
        })
        .collect::<Result<Vec<_>, _>>()
        .ok()?;
    Some(TextSerPlan::Phrase {
        all_ascii_lits,
        sorted_syms: syms,
        steps,
    })
}

fn collect_text_ser_expr(
    prog: &RtGrammarProgram,
    expr_idx: u32,
    depth: usize,
    out: &mut Vec<Result<Vec<u8>, u32>>,
    syms: &mut Vec<u32>,
    all_ascii_lits: &mut bool,
) -> Option<()> {
    if depth > MAX_TEXT_DEPTH || out.len() >= MAX_TEXT_STEPS {
        return None;
    }
    match &prog.exprs[expr_idx as usize] {
        RtGExpr::Literal(s) => {
            *all_ascii_lits &= s.is_ascii();
            if !s.is_empty() {
                out.push(Ok(s.as_bytes().to_vec()));
            }
            Some(())
        }
        RtGExpr::Seq { start, len } => {
            for &ch in &prog.children[*start as usize..*start as usize + usize::from(*len)] {
                collect_text_ser_expr(prog, ch, depth + 1, out, syms, all_ascii_lits)?;
            }
            Some(())
        }
        RtGExpr::Item {
            capture_sym,
            primary,
            repeat: RtRepeatKind::Once,
            sep: None,
            ..
        } => {
            let Some(sym) = capture_sym else {
                return collect_text_ser_expr(prog, *primary, depth + 1, out, syms, all_ascii_lits);
            };
            match &prog.exprs[*primary as usize] {
                RtGExpr::RuleRef(ri)
                    if prog
                        .rules
                        .get(*ri as usize)
                        .is_some_and(|r| r.kind == RtRuleKind::Token) => {}
                RtGExpr::CharClass(_) => {}
                _ => return None,
            }
            syms.push(*sym);
            out.push(Err(*sym));
            Some(())
        }
        _ => None,
    }
}

fn emit_token_serialize<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let val = fl.val(inputs[2]);
    let (st, sp) = box_to_word(&mut fl.builder, val);
    let view = emit_str_view(&mut fl.builder, st, sp, false);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::NotEqual, view.data_ptr, 0);
    guard_step(&mut fl.builder, ok, slow_blk);
    let res = emit_retain_input_str(fl, st, sp);
    finish_grammar_merge(
        fl,
        fl.mctx.rt.r7.user_grammar.serialize,
        slow_blk,
        merge_blk,
        res,
        inputs,
        out_repr,
    )
}

fn emit_phrase_serialize<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    all_ascii_lits: bool,
    sorted_syms: &[u32],
    steps: &[TextSerStep],
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let wolaz_ok = all_ascii_lits && try_plan_wolaz_stage(fl, out_repr, StagedKind::Str, &[]);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let (fields, all_ascii) = emit_resolve_or_load_str_fields(fl, inputs[2], sorted_syms, slow_blk);

    let slot_ptr = alloc_stack_ptr(fl, 24 + TEXT_SER_BUF_CAP);
    let dst_base = fl
        .builder
        .ins()
        .iadd_imm_s(slot_ptr, i64::from(FLAT_DATA_OFF));
    let (z, mf) = (
        fl.builder.ins().iconst(types::I64, 0),
        MachMemFlags::trusted(),
    );
    fl.builder.ins().store(mf, z, dst_base, 0);
    fl.builder.ins().store(mf, z, dst_base, 8);

    let (mut out_len, mut last_is_word) = (z, fl.builder.ins().iconst(types::I8, 0));
    for step in steps {
        match step {
            TextSerStep::Lit(lit) => {
                (out_len, last_is_word) =
                    emit_append_const_bytes(fl, dst_base, out_len, last_is_word, lit, slow_blk);
            }
            TextSerStep::Field(idx) => {
                (out_len, last_is_word) = emit_append_dyn_bytes(
                    fl,
                    dst_base,
                    out_len,
                    last_is_word,
                    fields[*idx],
                    slow_blk,
                );
            }
        }
    }
    let res = emit_finalize_flat_slot(
        fl,
        (slot_ptr, dst_base, out_len),
        TEXT_SER_BUF_CAP,
        (tag::SMALL_STR, ObjTag::RopeLeaf, true),
        wolaz_ok.then_some(all_ascii),
        fl.mctx.rt.const_str,
    );
    finish_grammar_merge(
        fl,
        fl.mctx.rt.r7.user_grammar.serialize,
        slow_blk,
        merge_blk,
        res,
        inputs,
        out_repr,
    )
}

fn emit_resolve_or_load_str_fields<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rec_vid: ValueId,
    sorted_syms: &[u32],
    slow_blk: Block,
) -> (Vec<(Value, Value)>, Value) {
    let words: Vec<(Value, Value)> =
        if let Some(vids) = try_resolve_record_make_vids(fl, rec_vid, sorted_syms) {
            vids.into_iter()
                .map(|v| {
                    let sv = fl.val(v);
                    box_to_word(&mut fl.builder, sv)
                })
                .collect()
        } else {
            let val = fl.val(rec_vid);
            let (rt, rp) = box_to_word(&mut fl.builder, val);
            emit_load_checked_record(fl, rt, rp, sorted_syms, slow_blk)
        };
    let mut all_ascii = fl.builder.ins().iconst(types::I8, 1);
    let mut out = Vec::with_capacity(words.len());
    for (vt, vp) in words {
        let view = emit_str_view(&mut fl.builder, vt, vp, false);
        let ok = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::NotEqual, view.data_ptr, 0);
        guard_step(&mut fl.builder, ok, slow_blk);
        let asc = emit_is_str_word_ascii(fl, vt, vp);
        all_ascii = fl.builder.ins().band(all_ascii, asc);
        out.push((view.data_ptr, view.byte_len));
    }
    (out, all_ascii)
}

fn emit_is_str_word_ascii<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vt: Value,
    vp: Value,
) -> Value {
    let b = &mut fl.builder;
    let (heap_blk, small_blk, done) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(done, types::I8);
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, vt, tag::HEAP_PTR as i64);
    b.ins().brif(is_heap, heap_blk, &[], small_blk, &[]);

    b.switch_to_block(heap_blk);
    b.seal_block(heap_blk);
    let mf = MachMemFlags::trusted();
    let (blen, clen) = (
        b.ins().uload32(mf, vp, FLAT_LEN_OFF),
        b.ins().uload32(mf, vp, HDR_RESERVED_OFF),
    );
    let eq = b.ins().icmp(IntCC::Equal, blen, clen);
    b.ins().jump(done, &[eq.into()]);

    b.switch_to_block(small_blk);
    b.seal_block(small_blk);
    let hi_t = b.ins().ushr_imm_u(vt, 16);
    let both = b.ins().bor(hi_t, vp);
    let mask = b
        .ins()
        .iconst(types::I64, 0x8080_8080_8080_8080u64.cast_signed());
    let hi_bits = b.ins().band(both, mask);
    let asc = b.ins().icmp_imm_s(IntCC::Equal, hi_bits, 0);
    b.ins().jump(done, &[asc.into()]);

    b.switch_to_block(done);
    b.seal_block(done);
    b.block_params(done)[0]
}

const fn is_word_byte_const(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn emit_is_word_byte<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, b: Value) -> Value {
    let bd = &mut fl.builder;
    let d0 = bd.ins().iadd_imm_s(b, -i64::from(b'0'));
    let is_d = bd.ins().icmp_imm_u(IntCC::UnsignedLessThan, d0, 10);
    let lower = bd.ins().bor_imm_u(b, 0x20);
    let a0 = bd.ins().iadd_imm_s(lower, -i64::from(b'a'));
    let is_a = bd.ins().icmp_imm_u(IntCC::UnsignedLessThan, a0, 26);
    let is_u = bd.ins().icmp_imm_s(IntCC::Equal, b, i64::from(b'_'));
    let da = bd.ins().bor(is_d, is_a);
    bd.ins().bor(da, is_u)
}

fn emit_append_const_bytes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    dst_base: Value,
    mut out_len: Value,
    last_is_word: Value,
    lit: &[u8],
    slow_blk: Block,
) -> (Value, Value) {
    if is_word_byte_const(lit[0]) {
        out_len = emit_maybe_space(fl, dst_base, out_len, last_is_word, slow_blk);
    }
    let next_len = fl.builder.ins().iadd_imm_s(out_len, lit.len() as i64);
    let fits = fl.builder.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        next_len,
        TEXT_SER_BUF_CAP as i64,
    );
    guard_step(&mut fl.builder, fits, slow_blk);
    let dst = fl.builder.ins().iadd(dst_base, out_len);
    emit_word_batched_lit_store(fl, dst, lit);
    let end_word = fl.builder.ins().iconst(
        types::I8,
        i64::from(lit.last().is_some_and(|&b| is_word_byte_const(b))),
    );
    (next_len, end_word)
}

fn emit_append_dyn_bytes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    dst_base: Value,
    out_len: Value,
    last_is_word: Value,
    (src_ptr, src_len): (Value, Value),
    slow_blk: Block,
) -> (Value, Value) {
    let (nonempty, done) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.append_block_param(done, types::I64);
    fl.builder.append_block_param(done, types::I8);
    let is_empty = fl.builder.ins().icmp_imm_s(IntCC::Equal, src_len, 0);
    fl.builder.ins().brif(
        is_empty,
        done,
        &[out_len.into(), last_is_word.into()],
        nonempty,
        &[],
    );

    fl.builder.switch_to_block(nonempty);
    fl.builder.seal_block(nonempty);
    let mf = MachMemFlags::trusted();
    let first_b = fl.builder.ins().uload8(types::I64, mf, src_ptr, 0);
    let first_w = emit_is_word_byte(fl, first_b);
    let need_sp = fl.builder.ins().band(last_is_word, first_w);
    let len_sp = emit_maybe_space(fl, dst_base, out_len, need_sp, slow_blk);
    let next_len = fl.builder.ins().iadd(len_sp, src_len);
    let fits = fl.builder.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        next_len,
        TEXT_SER_BUF_CAP as i64,
    );
    guard_step(&mut fl.builder, fits, slow_blk);
    emit_byte_copy_loop(fl, dst_base, len_sp, src_ptr, src_len);
    let last_idx = fl.builder.ins().iadd_imm_s(src_len, -1);
    let last_ptr = fl.builder.ins().iadd(src_ptr, last_idx);
    let last_b = fl.builder.ins().uload8(types::I64, mf, last_ptr, 0);
    let end_w = emit_is_word_byte(fl, last_b);
    fl.builder
        .ins()
        .jump(done, &[next_len.into(), end_w.into()]);

    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    let ps = fl.builder.block_params(done);
    (ps[0], ps[1])
}

fn emit_maybe_space<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    dst_base: Value,
    out_len: Value,
    cond: Value,
    slow_blk: Block,
) -> Value {
    let b = &mut fl.builder;
    let (put_sp, done) = (b.create_block(), b.create_block());
    b.append_block_param(done, types::I64);
    b.ins().brif(cond, put_sp, &[], done, &[out_len.into()]);
    b.switch_to_block(put_sp);
    b.seal_block(put_sp);
    let next = b.ins().iadd_imm_s(out_len, 1);
    let fits = b.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        next,
        TEXT_SER_BUF_CAP as i64,
    );
    guard_step(b, fits, slow_blk);
    let (p, sp_b) = (
        b.ins().iadd(dst_base, out_len),
        b.ins().iconst(types::I8, i64::from(b' ')),
    );
    b.ins().store(MachMemFlags::trusted(), sp_b, p, 0);
    b.ins().jump(done, &[next.into()]);
    b.switch_to_block(done);
    b.seal_block(done);
    b.block_params(done)[0]
}
