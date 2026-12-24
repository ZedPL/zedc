//! Coverage tests for Wolaz stack-staged text `GrammarParse` (`can_stack_leaf`)
//! and `plan_text_parse` edge cases in `ssa_user_grammar::text_parse`.

#![forbid(unsafe_code)]

#[expect(
    dead_code,
    reason = "shared test fixture helpers used by user_grammar_clif_spec_tests"
)]
mod user_grammar_clif_spec_common;

use user_grammar_clif_spec_common::{TestRes, item, mk_prog, rule, unk};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::user_grammar_rt::{
    RtCharClass, RtEndian, RtGExpr, RtGrammarMode, RtRepeatKind, RtRuleKind,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc,
};

fn once(c: Option<u32>, p: u32) -> RtGExpr {
    item(c, p, RtRepeatKind::Once, RtEndian::None)
}

#[test]
fn text_parse_wolaz_stack_leaf_small_medium_large_and_plan_guards() -> TestRes {
    let mut i = Interner::new();
    let fk = i.intern("val");
    let fk_u = fk.0;
    let mut ex = Vec::new();
    let mut p = |e: RtGExpr| -> u32 {
        ex.push(e);
        (ex.len() - 1) as u32
    };
    let alnum = p(RtGExpr::CharClass(RtCharClass::Alnum));
    let tok_val = p(item(None, alnum, RtRepeatKind::OneOrMore, RtEndian::None));
    let ref_tok = p(RtGExpr::RuleRef(0));
    let lit_k = p(RtGExpr::Literal("k=".to_owned()));
    let cap_k = p(once(Some(fk_u), ref_tok));
    let seq_ok = p(RtGExpr::Seq { start: 0, len: 2 });
    // Non-ASCII literal rule (disables all_ascii stack leaf)
    let lit_u = p(RtGExpr::Literal("é=".to_owned()));
    let seq_u = p(RtGExpr::Seq { start: 2, len: 2 });
    // Duplicate field capture (rejected by plan_text_parse -> fallback)
    let seq_dup = p(RtGExpr::Seq { start: 4, len: 2 });
    // CharClass::Any in token (rejected by flatten_text_item -> fallback)
    let any_cc = p(RtGExpr::CharClass(RtCharClass::Any));
    let any_rep = p(item(None, any_cc, RtRepeatKind::ZeroOrMore, RtEndian::None));
    let ch = vec![lit_k, cap_k, lit_u, cap_k, cap_k, cap_k];
    let blob = mk_prog(
        &mut i,
        RtGrammarMode::Text,
        vec![
            rule("Val", RtRuleKind::Token, false, tok_val, vec![]),
            rule("Rec", RtRuleKind::StructPhrase, false, seq_ok, vec![fk_u]),
            rule("RecU", RtRuleKind::StructPhrase, false, seq_u, vec![fk_u]),
            rule(
                "RecDup",
                RtRuleKind::StructPhrase,
                false,
                seq_dup,
                vec![fk_u],
            ),
            rule("AnyTok", RtRuleKind::Token, false, any_rep, vec![]),
        ],
        ex,
        ch,
    );

    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let rec_ty = EdgeFact::typed(ZirType::Record(vec![(fk, ZirType::Str)]));
    let str_ty = EdgeFact::typed(ZirType::Str);
    let int_ty = EdgeFact::typed(ZirType::Int);

    // Non-escaping StructPhrase parse -> RecordGet(val) -> StrByteLen (triggers wolaz_ok + can_stack_leaf)
    let f_wolaz = i.intern("parse_len_wolaz");
    {
        let (r, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(str_ty.clone())])?;
        let (_, cb) = b.emit_const(r, ConstVal::Bytes(blob.clone()), unk(), sp)?;
        let (_, cr) = b.emit_const(r, ConstVal::Int(Int::from(1)), int_ty.clone(), sp)?;
        let (_, rec) = b.emit_prim(
            r,
            PrimOp::GrammarParse,
            &[cb, cr, ps[0]],
            rec_ty.clone(),
            sp,
        )?;
        let (_, fv) = b.emit_prim(r, PrimOp::RecordGet(fk), &[rec], str_ty.clone(), sp)?;
        let (_, len) = b.emit_prim(r, PrimOp::StrByteLen, &[fv], int_ty.clone(), sp)?;
        b.set_region_results(r, &[len])?;
        b.add_function(f_wolaz, r, true, sp)?;
    }
    // Non-ASCII + duplicate-field + AnyTok fallback rules
    let f_uni = i.intern("parse_len_uni");
    for (fname, ridx) in [
        (f_uni, 2i64),
        (i.intern("parse_dup"), 3),
        (i.intern("parse_any"), 4),
    ] {
        let (r, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(str_ty.clone())])?;
        let (_, cb) = b.emit_const(r, ConstVal::Bytes(blob.clone()), unk(), sp)?;
        let (_, cr) = b.emit_const(r, ConstVal::Int(Int::from(ridx)), int_ty.clone(), sp)?;
        let (_, out) = b.emit_prim(r, PrimOp::GrammarParse, &[cb, cr, ps[0]], unk(), sp)?;
        b.set_region_results(r, &[out])?;
        b.add_function(fname, r, true, sp)?;
    }

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut i),
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for (label, n) in [
        ("small", 5usize),
        ("medium_stack_leaf", 48),
        ("large_heap", 300),
    ] {
        let txt = format!("k={}", "a".repeat(n));
        let arg = ctx.heap.alloc_rope_str_owned(&txt)?;
        let out = jit.call_by_name_owned(f_wolaz, &mut ctx, &[&arg])?;
        assert_eq!(out.as_int(), Some(n as i64), "{label}");
        ctx.heap.release(out)?;
        ctx.heap.release(arg)?;
    }
    let uni_arg = ctx.heap.alloc_rope_str_owned("é=hello")?;
    let uni_out = jit.call_by_name_owned(f_uni, &mut ctx, &[&uni_arg])?;
    ctx.heap.release(uni_out)?;
    ctx.heap.release(uni_arg)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
