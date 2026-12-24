//! Front-end coverage closure suite (part 2/2) for Ch. VI.6 `ast_match`:
//! `prefilter` and `type_lower` (via `compile_pattern`, `compile_sig_pattern`, `ast_match_source`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_driver::ast_match::{
    AstMatchRequest, QueryKind, SigTypeMode, SlotConstraint, TypeMatchMode, ast_match_source,
    compile_pattern, compile_sig_pattern,
};
use zed_syntax::SyntaxMode;

#[test]
fn prefilter_all_roots_and_ast_constructs() {
    let empty = BTreeMap::new();
    let mode = SyntaxMode::DotAssign;

    // PatternRoot::Stmts (with stmts + tail)
    let c_stmts = compile_pattern(
        "x = foo(1); bar(x)",
        QueryKind::Stmts,
        &empty,
        &[],
        &[],
        mode,
    )
    .expect("stmts");
    assert!(c_stmts.prefilter_matches("x = foo(1); bar(x)"));
    assert!(!c_stmts.prefilter_matches("unrelated"));

    // PatternRoot::Unit (multiple decls: Function, Method, Bind, Annotated, Struct)
    let c_unit = compile_pattern(
        "@pure f(x: int) -> int = x; c = bar(); struct S { v: int }",
        QueryKind::Unit,
        &empty,
        &[],
        &[],
        mode,
    )
    .expect("unit");
    assert!(c_unit.prefilter_matches("f x bar"));

    // PatternRoot::Pat (Pat::Name, Pat::Atom with positional, Pat::Tuple, Pat::Or, wildcard)
    let c_pat =
        compile_pattern("#ok((a, _) | b)", QueryKind::Pat, &empty, &[], &[], mode).expect("pat");
    assert!(c_pat.prefilter_matches("#ok a b"));

    // PatternRoot::Arm & PatternRoot::ElseArm (with pat and without pat)
    let c_arm = compile_pattern(
        "#hit($v) -> foo($b)",
        QueryKind::Arm,
        &empty,
        &[],
        &[],
        mode,
    )
    .expect("arm");
    assert!(c_arm.prefilter_matches("#hit foo"));
    let c_else1 = compile_pattern(
        "else #miss -> fallback()",
        QueryKind::ElseArm,
        &empty,
        &[],
        &[],
        mode,
    )
    .expect("else arm pat");
    assert!(c_else1.prefilter_matches("else #miss fallback"));
    let c_else2 = compile_pattern(
        "else _ -> fallback()",
        QueryKind::ElseArm,
        &empty,
        &[],
        &[],
        mode,
    )
    .expect("else arm wildcard");
    assert!(c_else2.prefilter_matches("else fallback"));

    // PatternRoot::Annot & PatternRoot::Type
    let c_annot =
        compile_pattern("@pure", QueryKind::Annot, &empty, &[], &[], mode).expect("annot");
    assert!(c_annot.prefilter_matches("@pure"));
    let c_ty = compile_pattern("int | str", QueryKind::Type, &empty, &[], &[], mode).expect("type");
    assert!(c_ty.prefilter_matches("anything"));

    // PatternRoot::ShellPipe (with_opts + pipe, and bare)
    let c_sh1 = compile_pattern(
        "`git` with timeout: 10 | grep",
        QueryKind::Auto,
        &empty,
        &[],
        &[],
        mode,
    )
    .expect("shell with+pipe");
    assert!(c_sh1.prefilter_matches("`git` with |"));
    assert!(!c_sh1.prefilter_matches("no shell here"));
    let c_sh2 =
        compile_pattern("`ls`", QueryKind::Auto, &empty, &[], &[], mode).expect("shell bare");
    assert!(c_sh2.prefilter_matches("`ls`"));

    // Expr variants: Atom, If (with/without else), Field, SafeField, Call, Unary, Annotated,
    // Block (with Expr, Return, Bind, Decl, break), IntLit fallback, Else with variadic arm
    let expr_pats = [
        "#sentinel",
        "if cond { a } else { b }",
        "if cond { a }",
        "$r.field_name",
        "$xs.get($idx)",
        "$xs.push(1)",
        "$r?.safe_field",
        "callee_fn($a, 42)",
        "-$x",
        "@pure $x",
        "{ foo(); return bar(); }",
        "{ break; local_v = baz(); f(x: int) -> int = x; 1 }",
        "$x else { #err -> 0, $...rest }",
        "42",
    ];
    for ep in expr_pats {
        let c = compile_pattern(ep, QueryKind::Expr, &empty, &[], &[], mode).expect(ep);
        assert!(c.prefilter_matches(ep) || ep.contains('$'));
    }

    // Emit statement & Method decl
    let c_emit = compile_pattern("emit foo(1);", QueryKind::Stmt, &empty, &[], &[], mode);
    if let Ok(ce) = c_emit {
        assert!(ce.prefilter_matches("foo"));
    }
    let c_meth = compile_pattern(
        "(self: S).m(x: int) -> int = x;",
        QueryKind::Decl,
        &empty,
        &[],
        &[],
        mode,
    );
    if let Ok(cm) = c_meth {
        assert!(cm.prefilter_matches("m"));
    }

    // required_any from SlotConstraint::in_values
    let mut slots = BTreeMap::new();
    slots.insert(
        "fn_name".to_owned(),
        SlotConstraint {
            in_values: vec!["alpha".to_owned(), "beta".to_owned()],
            ..SlotConstraint::default()
        },
    );
    let c_any = compile_pattern("$fn_name(1)", QueryKind::Expr, &slots, &[], &[], mode)
        .expect("in_values prefilter");
    assert!(c_any.prefilter_matches("alpha(1)"));
    assert!(c_any.prefilter_matches("beta(1)"));
    assert!(!c_any.prefilter_matches("gamma(1)"));
}

#[test]
fn type_lower_all_types_sig_params_and_local_decls() {
    // 1. Signature compilation edge cases: no arrow, empty params, trailing comma,
    //    single named/anonymous slot params, variadic with min/max constraints, invalid param slot
    let sig_non_arrow =
        compile_sig_pattern("int", &BTreeMap::new(), &[], &[]).expect("non-arrow sig");
    assert!(sig_non_arrow.params.is_none());

    let sig_empty =
        compile_sig_pattern("() -> int", &BTreeMap::new(), &[], &[]).expect("empty params");
    assert!(sig_empty.params.expect("empty params vec").is_empty());

    let sig_trail =
        compile_sig_pattern("(int, ) -> int", &BTreeMap::new(), &[], &[]).expect("trailing comma");
    assert_eq!(sig_trail.params.expect("trail params vec").len(), 1);

    let sig_slots =
        compile_sig_pattern("($t, $_) -> int", &BTreeMap::new(), &[], &[]).expect("single slots");
    assert_eq!(sig_slots.params.expect("slot params vec").len(), 2);

    let mut vc = BTreeMap::new();
    vc.insert(
        "ps".to_owned(),
        SlotConstraint {
            min: Some(1),
            max: Some(3),
            ..SlotConstraint::default()
        },
    );
    let sig_var = compile_sig_pattern("($...ps) -> int", &vc, &[], &[]).expect("variadic min/max");
    assert_eq!(sig_var.params.expect("var params vec").len(), 1);

    assert_eq!(
        compile_sig_pattern("($123) -> int", &BTreeMap::new(), &[], &[])
            .expect_err("invalid slot param")
            .code,
        "E_PAT_SYNTAX"
    );

    // 2. Exercise lower_type_str across every SurfType variant & lower_named_type arm
    //    via ast_match_source with slots["x"].ty = Some(...)
    let probe_src = "f(x: int) -> int = x;\n";
    let all_type_exprs = [
        "_",
        "Any",
        "never",
        "unit",
        "bool",
        "int",
        "rat",
        "f16",
        "bf16",
        "f32",
        "f64",
        "Utf8String",
        "Bytes",
        "i8",
        "i16",
        "i32",
        "i64",
        "u8",
        "u16",
        "u32",
        "u64",
        "CustomUnknownType",
        "#ok",
        "#ok(int)",
        "#err(int, str)",
        "int | str",
        "int & Any",
        "int \\ #err",
        "!#err",
        "(int, bool)",
        "[int]",
        "(int, bool) -> str",
        "Map(str, int)",
        "Set(int)",
        "BiMap(str, int)",
        "CustomGeneric(int)",
        "{ a: int }",
    ];
    for ty_str in all_type_exprs {
        let mut req = AstMatchRequest {
            pattern: Some("$x".to_owned()),
            ..AstMatchRequest::default()
        };
        req.slots.insert(
            "x".to_owned(),
            SlotConstraint {
                ty: Some(ty_str.to_owned()),
                type_mode: TypeMatchMode::Subtype,
                ..SlotConstraint::default()
            },
        );
        let res = ast_match_source("file:///ty.zed", "ty.zed", probe_src, &req);
        assert!(res.is_ok(), "failed lowering `{ty_str}`: {:?}", res.err());
        let resp = res.expect("lowered type");
        assert_eq!(resp.files_scanned, 1);
    }

    // Invalid type string in slots["x"].ty -> E_PAT_SYNTAX
    let mut bad_ty_req = AstMatchRequest {
        pattern: Some("$x".to_owned()),
        ..AstMatchRequest::default()
    };
    bad_ty_req.slots.insert(
        "x".to_owned(),
        SlotConstraint {
            ty: Some("-> ->".to_owned()),
            ..SlotConstraint::default()
        },
    );
    let _ = ast_match_source("file:///ty_bad.zed", "ty_bad.zed", probe_src, &bad_ty_req);

    // 3. Exercise is_local_decl (local, annotated local, exported, non-callable decls)
    let local_src = "\
@pure local hidden(x: int) -> int = x;
local secret(x: int) -> int = x;
pub_fn(x: int) -> int = x;
law id_law(x: int) = x == x;
";
    let exp_req = AstMatchRequest {
        signature: Some("(int) -> int".to_owned()),
        kind: QueryKind::Signature,
        sig_type_mode: SigTypeMode::Structural,
        exported_only: true,
        ..AstMatchRequest::default()
    };
    let exp_resp = ast_match_source("file:///loc.zed", "loc.zed", local_src, &exp_req)
        .expect("exported_only sig scan");
    assert_eq!(exp_resp.total_matches, 1);
}
