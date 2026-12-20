//! Direct-to-Cranelift SSA lowering for constant `ZUG1` text `GrammarParse`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::user_grammar_rt::{RtCharClass, RtGExpr, RtGrammarProgram, RtRepeatKind, RtRuleKind};
use zed_rt::{ObjTag, SMALL_INLINE_CAP, tag};
use zed_zir::ValueId;

use super::codec_util::{emit_retain_input_str, emit_word_batched_lit_check};
use super::{
    StagedKind, alloc_stack_ptr, emit_rt_const_buf, emit_small_word_from_zeroed,
    emit_sorted_record_out, emit_stack_rc_header, finish_grammar_merge, try_plan_wolaz_stage,
};
use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_flat_vec::{FLAT_DATA_OFF, create_slow_merge, guard_step};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_str_fast::ssa_str_licm::emit_str_view;

const MAX_TEXT_DEPTH: usize = 16;
const MAX_TEXT_STEPS: usize = 128;
const STACK_TEXT_FIELD_CAP: usize = 256;
const MAX_WOLAZ_TEXT_BYTES: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TextRepeat {
    Once,
    ZeroOrMore,
    OneOrMore,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum TextStep {
    SkipWs,
    Literal(Vec<u8>),
    CharClass(RtCharClass, TextRepeat),
    CaptureStart(usize),
    CaptureEnd(usize),
}

struct TextParsePlan {
    returns_record: bool,
    all_ascii: bool,
    steps: Vec<TextStep>,
    capture_syms: Vec<u32>,
    sorted_fields: Vec<(u32, usize)>,
}

struct TextPlanAcc {
    steps: Vec<TextStep>,
    capture_syms: Vec<u32>,
    all_ascii: bool,
}

/// Emits specialized inline Cranelift SSA for constant text `GrammarParse`.
pub(super) fn try_emit_text_parse<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    prog: &RtGrammarProgram,
    rule_idx: u32,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if inputs.len() != 3 {
        return None;
    }
    let plan = plan_text_parse(prog, rule_idx)?;
    Some(emit_text_parse_plan(fl, &plan, inputs, out_repr))
}

fn plan_text_parse(prog: &RtGrammarProgram, rule_idx: u32) -> Option<TextParsePlan> {
    let rule = prog.rules.get(rule_idx as usize)?;
    if rule.is_lr || !matches!(rule.kind, RtRuleKind::StructPhrase | RtRuleKind::Token) {
        return None;
    }
    let is_phrase = rule.kind == RtRuleKind::StructPhrase;
    let mut acc = TextPlanAcc {
        steps: Vec::new(),
        capture_syms: Vec::new(),
        all_ascii: true,
    };
    if is_phrase {
        acc.steps.push(TextStep::SkipWs);
    }
    flatten_text_expr(prog, rule.root_expr, is_phrase, 0, &mut acc)?;
    if is_phrase {
        acc.steps.push(TextStep::SkipWs);
    }
    let mut sorted_fields: Vec<(u32, usize)> = acc
        .capture_syms
        .iter()
        .enumerate()
        .map(|(slot, &sym)| (sym, slot))
        .collect();
    sorted_fields.sort_by_key(|&(sym, _)| sym);
    if sorted_fields.windows(2).any(|w| w[0].0 == w[1].0) {
        return None;
    }
    Some(TextParsePlan {
        returns_record: is_phrase,
        all_ascii: acc.all_ascii,
        steps: acc.steps,
        capture_syms: acc.capture_syms,
        sorted_fields,
    })
}

fn flatten_text_expr(
    prog: &RtGrammarProgram,
    expr_idx: u32,
    phrase: bool,
    depth: usize,
    acc: &mut TextPlanAcc,
) -> Option<()> {
    if depth > MAX_TEXT_DEPTH || acc.steps.len() >= MAX_TEXT_STEPS {
        return None;
    }
    match &prog.exprs[expr_idx as usize] {
        RtGExpr::Literal(s) => {
            acc.all_ascii &= s.is_ascii();
            if phrase {
                acc.steps.push(TextStep::SkipWs);
            }
            if !s.is_empty() {
                acc.steps.push(TextStep::Literal(s.as_bytes().to_vec()));
            }
            Some(())
        }
        RtGExpr::CharClass(cc) if *cc != RtCharClass::Any => {
            acc.steps.push(TextStep::CharClass(*cc, TextRepeat::Once));
            Some(())
        }
        RtGExpr::RuleRef(ri) => {
            let sub = &prog.rules[*ri as usize];
            (!sub.is_lr && sub.kind == RtRuleKind::Token)
                .then(|| flatten_text_expr(prog, sub.root_expr, false, depth + 1, acc))
                .flatten()
        }
        RtGExpr::Seq { start, len } => {
            for &ch in &prog.children[*start as usize..*start as usize + usize::from(*len)] {
                flatten_text_expr(prog, ch, phrase, depth + 1, acc)?;
            }
            Some(())
        }
        RtGExpr::Item {
            capture_sym,
            primary,
            repeat,
            sep: None,
            ..
        } => flatten_text_item(prog, (*capture_sym, *primary, *repeat), phrase, depth, acc),
        _ => None,
    }
}

fn flatten_text_item(
    prog: &RtGrammarProgram,
    (capture_sym, primary, repeat): (Option<u32>, u32, RtRepeatKind),
    phrase: bool,
    depth: usize,
    acc: &mut TextPlanAcc,
) -> Option<()> {
    if phrase {
        acc.steps.push(TextStep::SkipWs);
    }
    match (repeat, capture_sym) {
        (RtRepeatKind::Once, Some(sym)) => {
            let slot = acc.capture_syms.len();
            acc.capture_syms.push(sym);
            acc.steps.push(TextStep::CaptureStart(slot));
            flatten_text_expr(prog, primary, phrase, depth + 1, acc)?;
            acc.steps.push(TextStep::CaptureEnd(slot));
            Some(())
        }
        (RtRepeatKind::Once, None) => flatten_text_expr(prog, primary, phrase, depth + 1, acc),
        (RtRepeatKind::OneOrMore | RtRepeatKind::ZeroOrMore, None) if !phrase => {
            let RtGExpr::CharClass(cc) = &prog.exprs[primary as usize] else {
                return None;
            };
            (*cc != RtCharClass::Any).then(|| {
                let rep = if repeat == RtRepeatKind::OneOrMore {
                    TextRepeat::OneOrMore
                } else {
                    TextRepeat::ZeroOrMore
                };
                acc.steps.push(TextStep::CharClass(*cc, rep));
            })
        }
        _ => None,
    }
}

fn emit_text_parse_plan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &TextParsePlan,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let fkinds: Vec<(u32, StagedKind)> = if plan.all_ascii {
        plan.sorted_fields
            .iter()
            .map(|&(sym, _)| (sym, StagedKind::Str))
            .collect()
    } else {
        Vec::new()
    };
    let est_stack = 24 + plan.sorted_fields.len() * (48 + STACK_TEXT_FIELD_CAP);
    let wolaz_ok = plan.returns_record
        && est_stack <= MAX_WOLAZ_TEXT_BYTES
        && try_plan_wolaz_stage(fl, out_repr, StagedKind::Record, &fkinds);

    let input_val = fl.val(inputs[2]);
    let (st, sp) = box_to_word(&mut fl.builder, input_val);
    let view = emit_str_view(&mut fl.builder, st, sp, false);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let has_ptr = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::NotEqual, view.data_ptr, 0);
    guard_step(&mut fl.builder, has_ptr, slow_blk);

    let mut pos = fl.builder.ins().iconst(types::I64, 0);
    let mut cap_starts: Vec<Option<Value>> = vec![None; plan.capture_syms.len()];
    let mut cap_ends: Vec<Option<Value>> = vec![None; plan.capture_syms.len()];

    for step in &plan.steps {
        match step {
            TextStep::SkipWs => {
                pos = emit_cc_loop(fl, view.data_ptr, view.byte_len, pos, RtCharClass::Space)
            }
            TextStep::Literal(lit) => {
                pos = emit_match_literal(fl, view.data_ptr, view.byte_len, pos, lit, slow_blk)
            }
            TextStep::CharClass(cc, rep) => {
                pos = emit_match_cc(fl, view.data_ptr, view.byte_len, pos, *cc, *rep, slow_blk);
            }
            TextStep::CaptureStart(slot) => cap_starts[*slot] = Some(pos),
            TextStep::CaptureEnd(slot) => cap_ends[*slot] = Some(pos),
        }
    }
    let at_end = fl.builder.ins().icmp(IntCC::Equal, pos, view.byte_len);
    guard_step(&mut fl.builder, at_end, slow_blk);

    let res = if plan.returns_record {
        emit_text_record_commit(fl, plan, wolaz_ok, view.data_ptr, &cap_starts, &cap_ends)
    } else {
        emit_retain_input_str(fl, st, sp)
    };
    finish_grammar_merge(
        fl,
        fl.mctx.rt.r7.user_grammar.parse,
        slow_blk,
        merge_blk,
        res,
        inputs,
        out_repr,
    )
}

fn emit_match_literal<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    data_ptr: Value,
    byte_len: Value,
    pos: Value,
    lit: &[u8],
    slow_blk: Block,
) -> Value {
    let end = fl.builder.ins().iadd_imm_s(pos, lit.len() as i64);
    let in_b = fl
        .builder
        .ins()
        .icmp(IntCC::UnsignedLessThanOrEqual, end, byte_len);
    guard_step(&mut fl.builder, in_b, slow_blk);
    let base = fl.builder.ins().iadd(data_ptr, pos);
    emit_word_batched_lit_check(fl, base, lit, slow_blk);
    end
}

fn emit_match_cc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    data_ptr: Value,
    byte_len: Value,
    pos: Value,
    cc: RtCharClass,
    repeat: TextRepeat,
    slow_blk: Block,
) -> Value {
    match repeat {
        TextRepeat::Once => {
            let has = fl
                .builder
                .ins()
                .icmp(IntCC::UnsignedLessThan, pos, byte_len);
            guard_step(&mut fl.builder, has, slow_blk);
            let p = fl.builder.ins().iadd(data_ptr, pos);
            let b = fl
                .builder
                .ins()
                .uload8(types::I64, MachMemFlags::trusted(), p, 0);
            let ok = emit_is_ascii_class(fl, b, cc);
            guard_step(&mut fl.builder, ok, slow_blk);
            fl.builder.ins().iadd_imm_s(pos, 1)
        }
        TextRepeat::ZeroOrMore => emit_cc_loop(fl, data_ptr, byte_len, pos, cc),
        TextRepeat::OneOrMore => {
            let next = emit_cc_loop(fl, data_ptr, byte_len, pos, cc);
            let grew = fl.builder.ins().icmp(IntCC::UnsignedGreaterThan, next, pos);
            guard_step(&mut fl.builder, grew, slow_blk);
            next
        }
    }
}

fn emit_cc_loop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    data_ptr: Value,
    byte_len: Value,
    start_pos: Value,
    cc: RtCharClass,
) -> Value {
    let (hdr, body, done) = (
        fl.builder.create_block(),
        fl.builder.create_block(),
        fl.builder.create_block(),
    );
    fl.builder.append_block_param(hdr, types::I64);
    fl.builder.ins().jump(hdr, &[start_pos.into()]);
    fl.builder.switch_to_block(hdr);
    let cur = fl.builder.block_params(hdr)[0];
    let has = fl
        .builder
        .ins()
        .icmp(IntCC::UnsignedLessThan, cur, byte_len);
    fl.builder.ins().brif(has, body, &[], done, &[]);
    fl.builder.switch_to_block(body);
    fl.builder.seal_block(body);
    let ptr = fl.builder.ins().iadd(data_ptr, cur);
    let b = fl
        .builder
        .ins()
        .uload8(types::I64, MachMemFlags::trusted(), ptr, 0);
    let ok = emit_is_ascii_class(fl, b, cc);
    let next = fl.builder.ins().iadd_imm_s(cur, 1);
    fl.builder.ins().brif(ok, hdr, &[next.into()], done, &[]);
    fl.builder.seal_block(hdr);
    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    cur
}

fn emit_is_ascii_class<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    b: Value,
    cc: RtCharClass,
) -> Value {
    match cc {
        RtCharClass::Digit => {
            let d = fl.builder.ins().iadd_imm_s(b, -i64::from(b'0'));
            fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, d, 10)
        }
        RtCharClass::Alpha => {
            let lower = fl.builder.ins().bor_imm_u(b, 0x20);
            let d = fl.builder.ins().iadd_imm_s(lower, -i64::from(b'a'));
            fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, d, 26)
        }
        RtCharClass::Alnum => {
            let (d, a) = (
                emit_is_ascii_class(fl, b, RtCharClass::Digit),
                emit_is_ascii_class(fl, b, RtCharClass::Alpha),
            );
            fl.builder.ins().bor(d, a)
        }
        RtCharClass::Space | RtCharClass::Any => {
            let bd = &mut fl.builder;
            let [s, t, r, n] =
                (*b" \t\r\n").map(|c| bd.ins().icmp_imm_s(IntCC::Equal, b, i64::from(c)));
            let (st, rn) = (bd.ins().bor(s, t), bd.ins().bor(r, n));
            bd.ins().bor(st, rn)
        }
    }
}

fn emit_text_record_commit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &TextParsePlan,
    wolaz_ok: bool,
    data_ptr: Value,
    cap_starts: &[Option<Value>],
    cap_ends: &[Option<Value>],
) -> (Value, Value) {
    let dummy = fl.builder.ins().iconst(types::I64, 0);
    let mut slots = vec![(dummy, dummy); plan.capture_syms.len()];
    for &(_, slot) in &plan.sorted_fields {
        if let (Some(start), Some(end)) = (cap_starts[slot], cap_ends[slot]) {
            let (sptr, slen) = (
                fl.builder.ins().iadd(data_ptr, start),
                fl.builder.ins().isub(end, start),
            );
            slots[slot] = emit_materialize_str_slice(fl, sptr, slen, wolaz_ok && plan.all_ascii);
        }
    }
    emit_sorted_record_out(fl, wolaz_ok, &plan.sorted_fields, &slots)
}

fn emit_materialize_str_slice<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    slice_ptr: Value,
    slice_len: Value,
    can_stack_leaf: bool,
) -> (Value, Value) {
    let (small_blk, large_blk, done) = (
        fl.builder.create_block(),
        fl.builder.create_block(),
        fl.builder.create_block(),
    );
    fl.builder.append_block_param(done, types::I64);
    fl.builder.append_block_param(done, types::I64);
    let is_small = fl.builder.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        slice_len,
        SMALL_INLINE_CAP as i64,
    );
    fl.builder
        .ins()
        .brif(is_small, small_blk, &[], large_blk, &[]);

    fl.builder.switch_to_block(small_blk);
    fl.builder.seal_block(small_blk);
    let (sp16, z, mf) = (
        alloc_stack_ptr(fl, 16),
        fl.builder.ins().iconst(types::I64, 0),
        MachMemFlags::trusted(),
    );
    fl.builder.ins().store(mf, z, sp16, 0);
    fl.builder.ins().store(mf, z, sp16, 8);
    super::codec_util::emit_byte_copy_loop(fl, sp16, z, slice_ptr, slice_len);
    let (st, sp) = emit_small_word_from_zeroed(fl, sp16, slice_len, tag::SMALL_STR);
    fl.builder.ins().jump(done, &[st.into(), sp.into()]);

    fl.builder.switch_to_block(large_blk);
    fl.builder.seal_block(large_blk);
    if can_stack_leaf {
        let (leaf_blk, heap_blk) = (fl.builder.create_block(), fl.builder.create_block());
        let fits = fl.builder.ins().icmp_imm_u(
            IntCC::UnsignedLessThanOrEqual,
            slice_len,
            STACK_TEXT_FIELD_CAP as i64,
        );
        fl.builder.ins().brif(fits, leaf_blk, &[], heap_blk, &[]);
        fl.builder.switch_to_block(leaf_blk);
        fl.builder.seal_block(leaf_blk);
        let (lptr, len32) = (
            alloc_stack_ptr(fl, 24 + STACK_TEXT_FIELD_CAP),
            fl.builder.ins().ireduce(types::I32, slice_len),
        );
        emit_stack_rc_header(
            fl,
            lptr,
            ObjTag::RopeLeaf,
            len32,
            STACK_TEXT_FIELD_CAP as u32,
            Some(len32),
        );
        let off24 = fl
            .builder
            .ins()
            .iconst(types::I64, i64::from(FLAT_DATA_OFF));
        super::codec_util::emit_byte_copy_loop(fl, lptr, off24, slice_ptr, slice_len);
        let htag = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
        fl.builder.ins().jump(done, &[htag.into(), lptr.into()]);
        fl.builder.switch_to_block(heap_blk);
        fl.builder.seal_block(heap_blk);
    }
    let (ht, hp) = emit_rt_const_buf(fl, fl.mctx.rt.const_str, slice_ptr, slice_len);
    fl.builder.ins().jump(done, &[ht.into(), hp.into()]);
    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    let ps = fl.builder.block_params(done);
    (ps[0], ps[1])
}
