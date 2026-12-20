//! Planner and Wolaz escape-analysis unit tests for `ssa_user_grammar`
//! (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

#[test]
fn plan_binary_all_arms_widths_and_rejections() -> Result<(), Box<dyn std::error::Error>> {
    use zed_rt::user_grammar_rt::{
        RtEndian as E, RtGExpr as G, RtGrammarMode, RtGrammarProgram, RtGrammarRule,
        RtRepeatKind as R, RtRuleKind as K, RtScalarType as S,
    };

    use super::plan::{BinStep, TaggedArm, is_int_scalar, plan_binary_struct, scalar_byte_len};

    let mk_item = |cap, primary, endian, len_sym, tag_sym, ts, tl| G::Item {
        capture_sym: cap,
        primary,
        repeat: R::Once,
        sep: None,
        endian,
        length_field_sym: len_sym,
        tagged_field_sym: tag_sym,
        tags_start: ts,
        tags_len: tl,
    };
    let mk_rule = |kind, is_lr, root_expr| RtGrammarRule {
        name: "R".into(),
        kind,
        is_lr,
        root_expr,
        field_syms: vec![],
    };

    for (s, w) in [(S::Bool, 1), (S::U16, 2), (S::F32, 4), (S::F64, 8)] {
        assert_eq!(scalar_byte_len(s), w);
    }
    assert!(
        !is_int_scalar(S::F64)
            && is_int_scalar(S::U32)
            && TaggedArm::BytesLit(vec![1, 2, 3]).byte_len() == 3
            && TaggedArm::Scalar(S::U32, E::Little).byte_len() == 4
    );

    let mut exprs = vec![
        G::Scalar(S::U8),
        G::BytesLit(vec![0u8; 16]),
        G::Choice { start: 0, len: 2 },
    ];
    exprs.push(mk_item(Some(10), 0, E::None, None, None, 0, 0));
    exprs.push(mk_item(Some(11), 1, E::None, None, None, 0, 0));
    exprs.push(G::BitField {
        capture_sym: Some(12),
        scalar: S::Bool,
        bits: 1,
        lsb: false,
    });
    exprs.push(G::BitField {
        capture_sym: None,
        scalar: S::I8,
        bits: 7,
        lsb: false,
    });
    exprs.push(mk_item(None, 0, E::Little, None, None, 0, 0));
    exprs.push(mk_item(Some(13), 2, E::Little, None, Some(10), 0, 2));
    exprs.push(mk_item(Some(14), 7, E::None, Some(10), None, 0, 0));
    exprs.push(G::RuleRef(1));
    exprs.push(mk_item(Some(15), 10, E::None, None, None, 0, 0));
    exprs.push(G::Seq { start: 2, len: 7 });
    exprs.push(G::BytesLit(vec![1u8; 4]));

    let prog = RtGrammarProgram {
        mode: RtGrammarMode::Binary,
        syntax_error_sym: 1,
        pos_sym: 2,
        expected_sym: 3,
        none_sym: 4,
        rules: vec![
            mk_rule(K::StructBinary, false, 12),
            mk_rule(K::StructBinary, false, 3),
            mk_rule(K::StructBinary, true, 3),
            mk_rule(K::Token, false, 3),
        ],
        exprs,
        children: vec![0, 13, 3, 4, 5, 6, 8, 9, 11],
        tags: vec![0, 1],
    };

    let plan = plan_binary_struct(&prog, 0).ok_or("expected valid dynamic plan")?;
    assert!(
        plan.fixed_bytes.is_none()
            && plan.has_cap_lit
            && plan.has_uncaptured_var
            && plan.has_length_repeat
    );
    let mut wf = Vec::new();
    assert!(plan.collect_wolaz_fields(&mut wf) > 500 && wf.len() == 3);
    for st in &plan.steps {
        let _ = st.fixed_width();
    }
    assert!(matches!(plan.steps[2], BinStep::BitGroup(1, false, _)));
    assert!(plan_binary_struct(&prog, 2).is_none());
    assert!(plan_binary_struct(&prog, 3).is_none());
    assert!(plan_binary_struct(&prog, 99).is_none());

    for bad_bf in [
        vec![G::BitField {
            capture_sym: Some(1),
            scalar: S::F32,
            bits: 8,
            lsb: true,
        }],
        vec![G::BitField {
            capture_sym: Some(1),
            scalar: S::U8,
            bits: 0,
            lsb: true,
        }],
        vec![G::BitField {
            capture_sym: Some(1),
            scalar: S::U8,
            bits: 4,
            lsb: true,
        }],
        vec![
            G::BitField {
                capture_sym: Some(1),
                scalar: S::U8,
                bits: 4,
                lsb: true,
            },
            G::BitField {
                capture_sym: Some(2),
                scalar: S::U8,
                bits: 4,
                lsb: false,
            },
        ],
    ] {
        let mut ex = bad_bf;
        let len = ex.len() as u16;
        let ch: Vec<u32> = (0..u32::from(len)).collect();
        ex.push(G::Seq { start: 0, len });
        let p = RtGrammarProgram {
            rules: vec![mk_rule(K::StructBinary, false, u32::from(len))],
            exprs: ex,
            children: ch,
            ..prog.clone()
        };
        assert!(plan_binary_struct(&p, 0).is_none());
    }
    // Uncaptured bare Scalar, equal-width Tagged, dynamic SubStruct, and rejection branches.
    let e2 = vec![
        G::Scalar(S::U8),                                    // 0
        G::Scalar(S::U16),                                   // 1
        G::Scalar(S::F32),                                   // 2
        G::BytesLit(vec![1, 2]),                             // 3
        G::Choice { start: 0, len: 2 },                      // 4 (U16, BytesLit(2))
        mk_item(Some(10), 0, E::None, None, None, 0, 0),     // 5: cap 10 u8
        mk_item(Some(11), 4, E::Big, None, Some(10), 0, 2),  // 6: equal-width tagged
        mk_item(Some(12), 0, E::None, Some(10), None, 0, 0), // 7: dyn length scalar
        G::RuleRef(1),                                       // 8: dyn sub-struct
        mk_item(Some(13), 8, E::None, None, None, 0, 0),     // 9: cap sub-struct
        G::Seq { start: 2, len: 4 },                         // 10: [5, 0, 6, 9]
        G::Seq { start: 6, len: 2 },                         // 11: [5, 7] (dyn sub)
    ];
    let p_eq = RtGrammarProgram {
        rules: vec![
            mk_rule(K::StructBinary, false, 10),
            mk_rule(K::StructBinary, false, 11),
        ],
        exprs: e2.clone(),
        children: vec![1, 3, 5, 0, 6, 9, 5, 7],
        tags: vec![0, 1],
        ..prog.clone()
    };
    let pl_eq = plan_binary_struct(&p_eq, 0).ok_or("equal-width tagged + dyn sub")?;
    assert!(pl_eq.fixed_bytes.is_none() && pl_eq.has_uncaptured_var);

    let u = G::Scalar(S::U8);
    let c10 = mk_item(Some(10), 0, E::None, None, None, 0, 0);
    let any = G::CharClass(zed_rt::user_grammar_rt::RtCharClass::Any);
    let it = |p, l, t, tl| mk_item(Some(11), p, E::None, l, t, 0, tl);
    let chk = |ex: Vec<G>, ch: Vec<u32>, tg: Vec<i64>, root: u32| {
        let r = vec![mk_rule(K::StructBinary, false, root)];
        let p = RtGrammarProgram {
            rules: r,
            exprs: ex,
            children: ch,
            tags: tg,
            ..prog.clone()
        };
        assert!(plan_binary_struct(&p, 0).is_none());
    };
    let bf4 = G::BitField {
        capture_sym: Some(1),
        scalar: S::U8,
        bits: 4,
        lsb: false,
    };
    let (s2, s1) = (G::Seq { start: 0, len: 2 }, G::Seq { start: 0, len: 1 });
    chk(vec![bf4, u.clone(), s2.clone()], vec![0, 1], vec![], 2);
    chk(
        vec![u.clone(), c10.clone(), it(1, Some(10), None, 0), s2.clone()],
        vec![1, 2],
        vec![],
        3,
    );
    chk(
        vec![
            u.clone(),
            c10.clone(),
            G::BytesLit(vec![1]),
            it(2, Some(10), None, 0),
            s2.clone(),
        ],
        vec![1, 3],
        vec![],
        4,
    );
    chk(
        vec![
            u.clone(),
            c10.clone(),
            G::Scalar(S::F32),
            it(2, Some(10), None, 0),
            s2.clone(),
        ],
        vec![1, 3],
        vec![],
        4,
    );
    chk(
        vec![u.clone(), c10.clone(), it(1, None, Some(10), 1), s2.clone()],
        vec![1, 2],
        vec![0],
        3,
    );
    chk(
        vec![u.clone(), c10.clone(), it(0, None, Some(10), 1), s2.clone()],
        vec![1, 2],
        vec![0],
        3,
    );
    chk(
        vec![
            u.clone(),
            c10.clone(),
            G::Choice { start: 0, len: 2 },
            it(2, None, Some(10), 1),
            G::Seq { start: 2, len: 2 },
        ],
        vec![0, 0, 1, 3],
        vec![0],
        4,
    );
    chk(
        vec![
            u.clone(),
            c10.clone(),
            G::Choice { start: 0, len: 1 },
            it(2, None, Some(10), 1),
            G::Seq { start: 1, len: 2 },
        ],
        vec![1, 1, 3],
        vec![0],
        4,
    );
    chk(
        vec![
            u.clone(),
            c10.clone(),
            G::Choice { start: 0, len: 2 },
            it(2, None, Some(10), 2),
            G::Seq { start: 2, len: 2 },
        ],
        vec![0, 0, 1, 3],
        vec![5, 5],
        4,
    );
    chk(
        vec![
            u.clone(),
            c10.clone(),
            any.clone(),
            G::Choice { start: 0, len: 1 },
            it(3, None, Some(10), 1),
            G::Seq { start: 1, len: 2 },
        ],
        vec![2, 1, 4],
        vec![0],
        5,
    );
    let mut dp = vec![u.clone()];
    for k in 0..10u32 {
        dp.push(it(k, None, None, 0));
    }
    for (es, ch, ts, rt) in [
        (vec![any, c10.clone(), s1.clone()], vec![1], vec![], 2),
        (
            vec![u.clone(), c10, it(1, None, None, 0), s1],
            vec![2],
            vec![],
            3,
        ),
        (vec![u.clone(), it(0, Some(99), None, 0)], vec![], vec![], 1),
        (
            vec![
                u.clone(),
                G::Choice { start: 0, len: 1 },
                it(1, None, Some(99), 1),
            ],
            vec![0],
            vec![1],
            2,
        ),
        (
            vec![u, G::RuleRef(0), it(1, None, None, 0)],
            vec![],
            vec![],
            2,
        ),
        (dp, vec![], vec![], 10),
    ] {
        chk(es, ch, ts, rt);
    }
    Ok(())
}

#[test]
fn wolaz_escape_all_control_and_prim_forms() -> Result<(), Box<dyn std::error::Error>> {
    use zed_intern::SymId;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
    };

    use super::StagedKind;
    use super::wolaz::WolazEscape;

    let sp = Span::synthetic();
    let unk = EdgeFact::unknown();
    let p_unk = ParamSpec::new(unk.clone());
    let mut mb = ModuleBuilder::new();
    let (_, fbody, fparams) =
        mb.begin_function(SymId(100), std::slice::from_ref(&p_unk), true, sp)?;
    let p0 = fparams[0];
    let (_, root) = mb.emit_prim(fbody, PrimOp::RecordMake, &[], unk.clone(), sp)?;
    let (_, fb) = mb.emit_prim(fbody, PrimOp::RecordGet(SymId(1)), &[root], unk.clone(), sp)?;
    let (_, fs) = mb.emit_prim(fbody, PrimOp::RecordGet(SymId(2)), &[root], unk.clone(), sp)?;
    let (_, fa) = mb.emit_prim(fbody, PrimOp::RecordGet(SymId(3)), &[root], unk.clone(), sp)?;
    let _ = mb.emit_prim(
        fbody,
        PrimOp::BytesLen,
        &[fb],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let _ = mb.emit_prim(
        fbody,
        PrimOp::StrLen,
        &[fs],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let _ = mb.emit_prim(
        fbody,
        PrimOp::ArrayLen,
        &[fa],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let _ = mb.emit_prim(
        fbody,
        PrimOp::Eq,
        &[fb, fb],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let _ = mb.emit_prim(
        fbody,
        PrimOp::GrammarSerialize,
        &[p0, p0, root],
        unk.clone(),
        sp,
    )?;
    let _ = mb.emit_prim(fbody, PrimOp::GrammarParse, &[p0, p0, fs], unk.clone(), sp)?;

    let (tbody, tparams) = mb.create_region(RegionKind::ThetaBody, std::slice::from_ref(&p_unk))?;
    let tp0 = tparams[0];
    let (_, tlp) = mb.emit_load_param(tbody, 0, unk.clone(), sp)?;
    let _ = mb.emit_prim(
        tbody,
        PrimOp::ArrayLen,
        &[tlp],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cbool) = mb.emit_const(
        tbody,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(tbody, &[cbool, tp0])?;
    let (_, touts) = mb.emit_theta(fbody, tbody, &[fa], std::slice::from_ref(&unk), sp)?;
    let _ = mb.emit_prim(
        fbody,
        PrimOp::ArrayLen,
        &[touts[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;

    let (g0, g0p) = mb.create_region(RegionKind::GammaBranch, std::slice::from_ref(&p_unk))?;
    let (g1, g1p) = mb.create_region(RegionKind::GammaBranch, std::slice::from_ref(&p_unk))?;
    mb.set_region_results(g0, &[g0p[0]])?;
    mb.set_region_results(g1, &[g1p[0]])?;
    let (_, pred) = mb.emit_const(
        fbody,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, gouts) = mb.emit_gamma(
        fbody,
        pred,
        &[fb],
        &[g0, g1],
        std::slice::from_ref(&unk),
        sp,
    )?;

    let (ebody, ebp) = mb.create_region(RegionKind::ElseBody, std::slice::from_ref(&p_unk))?;
    let (eh0, eh0p) = mb.create_region(RegionKind::ElseHandler, &[p_unk.clone(), p_unk.clone()])?;
    let (edef, edp) = mb.create_region(RegionKind::ElseHandler, &[p_unk.clone(), p_unk.clone()])?;
    mb.set_region_results(ebody, &[ebp[0]])?;
    mb.set_region_results(eh0, &[eh0p[1]])?;
    mb.set_region_results(edef, &[edp[1]])?;
    let (_, eouts) = mb.emit_else_handle(
        fbody,
        ebody,
        &[ElseArm {
            atom: SymId(9),
            handler: eh0,
        }],
        Some(edef),
        &[gouts[0]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    let (eb2, ep2) = mb.create_region(RegionKind::ElseBody, &[ParamSpec::new(unk.clone())])?;
    mb.set_region_results(eb2, &[ep2[0]])?;
    let _ = mb.emit_else_handle(
        fbody,
        eb2,
        &[],
        None,
        &[eouts[0]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    let _ = mb.emit_prim(
        fbody,
        PrimOp::BytesLen,
        &[eouts[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;

    let (lbody, _) = mb.create_region(RegionKind::Lambda, &[])?;
    let (_, lrec) = mb.emit_prim(lbody, PrimOp::RecordMake, &[], unk.clone(), sp)?;
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, li) = mb.emit_const(lbody, ConstVal::Int(0.into()), int_f.clone(), sp)?;
    mb.set_region_results(lbody, &[li])?;
    let _ = mb.emit_lambda(fbody, lbody, 0, 1, &[], unk.clone(), sp)?;
    let (_, ret) = mb.emit_const(fbody, ConstVal::Int(7.into()), int_f, sp)?;
    mb.set_region_results(fbody, &[ret])?;
    let zir = mb.finish();
    let fkinds = [
        (1, StagedKind::Bytes),
        (2, StagedKind::Str),
        (3, StagedKind::FlatI64),
    ];
    assert!(
        WolazEscape::analyze(&zir, fbody, root, StagedKind::Record, &fkinds)
            .ok_or("w")?
            .len()
            >= 10
    );
    assert!(WolazEscape::analyze(&zir, lbody, lrec, StagedKind::Record, &[]).is_some());
    assert!(WolazEscape::analyze(&zir, fbody, ret, StagedKind::Record, &[]).is_none());
    let mut mb_o = ModuleBuilder::new();
    let (ro, _) = mb_o.create_region(RegionKind::Function, &[])?;
    let vo = mb_o.emit_const(ro, ConstVal::Int(0.into()), unk, sp)?.1;
    mb_o.set_region_results(ro, &[vo])?;
    assert!(WolazEscape::analyze(&mb_o.finish(), ro, vo, StagedKind::Record, &[]).is_none());
    Ok(())
}
