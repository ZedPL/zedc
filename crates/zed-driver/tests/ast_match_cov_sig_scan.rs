//! Coverage tests for `ast_match`: `mod.rs`, `matcher_walk.rs`, and `matcher_where.rs`.

#![forbid(unsafe_code)]
#![expect(clippy::expect_used, reason = "integration test assertions")]

use std::collections::BTreeMap;
use std::error::Error;

use zed_driver::ast_match::{
    AstMatchRequest, PatError, QueryKind, SigTypeMode, SlotConstraint, SlotKind, TypeMatchMode,
    WherePred, ast_match_source,
};

fn req_pat(pat: &str) -> AstMatchRequest {
    AstMatchRequest {
        pattern: Some(pat.to_owned()),
        ..AstMatchRequest::default()
    }
}

fn match_src(src: &str, req: &AstMatchRequest) -> zed_driver::ast_match::AstMatchResponse {
    ast_match_source("file:///cov_a.zed", "cov_a.zed", src, req).expect("ast_match_source")
}

#[test]
fn ast_match_mod_enums_and_pat_error_coverage() {
    let e_plain = PatError::new("E_PAT_SYNTAX", "bad token")
        .with_span(1, 4)
        .with_second_span(5, 8);
    assert_eq!(e_plain.span, Some((1, 4)));
    assert_eq!(e_plain.second_span, Some((5, 8)));
    assert_eq!(e_plain.to_string(), "[E_PAT_SYNTAX] bad token");
    assert!(e_plain.source().is_none());

    let e_sugg = e_plain.with_suggestion("try ${x:expr}");
    assert_eq!(
        e_sugg.to_string(),
        "[E_PAT_SYNTAX] bad token (suggestion: try ${x:expr})"
    );

    let qk_cases = [
        ("auto", QueryKind::Auto),
        ("expr", QueryKind::Expr),
        ("stmt", QueryKind::Stmt),
        ("stmts", QueryKind::Stmts),
        ("decl", QueryKind::Decl),
        ("type", QueryKind::Type),
        ("pat", QueryKind::Pat),
        ("arm", QueryKind::Arm),
        ("else_arm", QueryKind::ElseArm),
        ("annot", QueryKind::Annot),
        ("unit", QueryKind::Unit),
        ("signature", QueryKind::Signature),
    ];
    for (name, expected) in qk_cases {
        assert_eq!(QueryKind::parse(name), Some(expected));
        assert_eq!(QueryKind::parse(&format!(" {name} ")), Some(expected));
        assert_eq!(expected.as_str(), name);
    }
    assert_eq!(QueryKind::parse("bogus"), None);

    let sk_cases = [
        ("expr", SlotKind::Expr),
        ("stmt", SlotKind::Stmt),
        ("item", SlotKind::Item),
        ("decl", SlotKind::Decl),
        ("type", SlotKind::Type),
        ("pat", SlotKind::Pat),
        ("block", SlotKind::Block),
        ("ident", SlotKind::Ident),
        ("sym", SlotKind::Ident),
        ("path", SlotKind::Path),
        ("atom", SlotKind::Atom),
        ("annot", SlotKind::Annot),
        ("field", SlotKind::Field),
        ("method", SlotKind::Method),
        ("fn", SlotKind::Method),
        ("callee", SlotKind::Method),
        ("facet", SlotKind::Facet),
        ("bind", SlotKind::Bind),
        ("lit", SlotKind::Lit),
        ("const", SlotKind::Lit),
        ("int", SlotKind::Int),
        ("float", SlotKind::Float),
        ("rat", SlotKind::Rat),
        ("string", SlotKind::StringLit),
        ("string_interp", SlotKind::StringInterp),
        ("bool", SlotKind::BoolLit),
        ("op", SlotKind::BinOp),
        ("binop", SlotKind::BinOp),
        ("cmp", SlotKind::Cmp),
        ("arith", SlotKind::Arith),
        ("logic", SlotKind::Logic),
        ("unop", SlotKind::UnOp),
        ("range_op", SlotKind::RangeOp),
        ("infix", SlotKind::Infix),
        ("arm", SlotKind::Arm),
        ("else_arm", SlotKind::ElseArm),
        ("param", SlotKind::Param),
        ("arg", SlotKind::Arg),
        ("rec_field", SlotKind::RecField),
        ("update", SlotKind::Update),
        ("entry", SlotKind::Entry),
        ("gen", SlotKind::Gen),
        ("struct_field", SlotKind::StructField),
        ("iface_member", SlotKind::IfaceMember),
        ("type_arg", SlotKind::TypeArg),
        ("type_param", SlotKind::TypeParam),
        ("type_field", SlotKind::TypeField),
        ("refine", SlotKind::Refine),
        ("shape_dim", SlotKind::ShapeDim),
        ("test_case", SlotKind::TestCase),
        ("index_key", SlotKind::IndexKey),
        ("cmd", SlotKind::Cmd),
        ("with_opt", SlotKind::WithOpt),
    ];
    for (name, expected) in sk_cases {
        assert_eq!(SlotKind::parse(name), Some(expected));
    }
    assert_eq!(SlotKind::parse("unknown_slot_kind"), None);
    assert!(SlotKind::BinOp.is_infix_op());
    assert!(SlotKind::Cmp.is_infix_op());
    assert!(SlotKind::Arith.is_infix_op());
    assert!(SlotKind::Logic.is_infix_op());
    assert!(SlotKind::RangeOp.is_infix_op());
    assert!(SlotKind::Infix.is_infix_op());
    assert!(!SlotKind::Expr.is_infix_op());
    assert!(SlotKind::UnOp.is_unary_op());
    assert!(!SlotKind::BinOp.is_unary_op());

    let tm_cases = [
        ("exact", TypeMatchMode::Exact),
        ("subtype", TypeMatchMode::Subtype),
        ("supertype", TypeMatchMode::Supertype),
        ("overlaps", TypeMatchMode::Overlaps),
        ("disjoint", TypeMatchMode::Disjoint),
        ("assignable", TypeMatchMode::Assignable),
    ];
    for (name, expected) in tm_cases {
        assert_eq!(TypeMatchMode::parse(name), Some(expected));
    }
    assert_eq!(TypeMatchMode::parse("invalid"), None);

    assert_eq!(
        SigTypeMode::parse("structural"),
        Some(SigTypeMode::Structural)
    );
    assert_eq!(SigTypeMode::parse("subtype"), Some(SigTypeMode::Subtype));
    assert_eq!(
        SigTypeMode::parse("union_contains"),
        Some(SigTypeMode::UnionContains)
    );
    assert_eq!(SigTypeMode::parse("invalid"), None);
}

#[test]
fn ast_match_matcher_walk_all_decl_stmt_expr_children() {
    // Separate well-formed snippets so every Decl, Stmt, and Expr variant parses cleanly and is walked.
    let snippets = [
        "import foo.bar;\nno_ret(x: int) = x + 1;\nsig_only: (int) -> int;\n",
        r#"
walk_guards_and_shorthand(xs: [int], x: int, y: int, flag: bool) -> int = {
    r1 = 1..<10;
    r2 = 1..=10;
    r3 = 1..;
    rec = { x, y };
    c1 = f(x:, y: 1);
    m1 = xs.foo(x:, y: 1);
    e1 = xs.get(0) else 0;
    ma = match x { 0 where flag -> 1, v -> v };
    fo = for k in xs where k > 0 { k };
    x
};
"#,
        "type MyInt = int;\ntype Point = { x: int, y: int };\n.top_typed: int = 10;\n.top_untyped = 20;\n",
        "@pure\nann_fn(a: int, b) -> int = a + 10;\n",
        "Point.norm() -> int = this.x;\n",
        "law id_law(x: int) = x == x;\n",
        r#"
walk_exprs(xs: [int], flag: bool) -> int = {
    a: int = 10;
    b = 2;
    nested(k: int) -> int = k + 1;
    c = -a;
    d = xs[0];
    e = a is int;
    r1 = 1..10;
    r2 = 1..;
    cal = nested(a);
    m1 = xs.len();
    tup = (a, b);
    arr = [a, b];
    pb = flag &&& true;
    rec = { x: a, y: b };
    rec_up = rec with { x = 3 };
    i1 = if flag { 1 } else { 2 };
    i2 = if flag { 1 };
    el = xs.get(0) else { #outOfBounds -> 0, -> 1 };
    ma = match a { 0 if flag -> 1, v -> v };
    fo1 = for x in xs, if x > 0 { x };
    fo2 = for x in xs { x };
    return a;
};
"#,
        r#"
walk_stmts(xs: [int], flag: bool) -> int = {
    initial s = 0;
    loop {
        while flag;
        until !flag;
        emit s;
        xs <- 1;
        break;
    };
    f = (x) => x + 1;
    y = @inline (1 + 2);
    z = {
        k = 1;
    };
    s
};
"#,
    ];
    for src in snippets {
        let _ = match_src(src, &req_pat("999999"));
    }
    let resp = match_src(".top_typed: int = 10;\nf() -> int = 10;\n", &req_pat("10"));
    assert_eq!(resp.total_matches, 2);
}

#[test]
fn ast_match_matcher_where_symbol_ast_value_atom_lit_and_norm_keys() {
    // 1. SameSymbol / NotSameSymbol with sym_id (idents) and fallback (non-ident exprs)
    let src = "f(x: int, y: int) -> int = (x + x) + (x + y) + ((1 + 2) + (1 + 2)) + ((1 + 2) + (3 + 4));\n";
    let mut r_same_sym = req_pat("$a + $b");
    r_same_sym
        .where_clauses
        .push(WherePred::SameSymbol("a".to_owned(), "b".to_owned()));
    assert!(match_src(src, &r_same_sym).total_matches >= 2);

    let mut r_not_same_sym = req_pat("$a + $b");
    r_not_same_sym
        .where_clauses
        .push(WherePred::NotSameSymbol("a".to_owned(), "b".to_owned()));
    assert!(match_src(src, &r_not_same_sym).total_matches >= 2);

    // 2. Missing slot in where clause (optional slot absent -> check_where_clauses returns false)
    let mut r_missing = req_pat("f($a, ${b:expr?})");
    r_missing
        .where_clauses
        .push(WherePred::SameAst("a".to_owned(), "b".to_owned()));
    let resp_missing = match_src("g() -> int = f(1);\n", &r_missing);
    assert_eq!(resp_missing.total_matches, 0);

    // 3. SameAst / NotSameAst exercising norm_expr_key across Name, Atom, Int, Rat, Float, String,
    //    Bool, This, Field, Index, Annotated, and fallback Debug.
    let norm_src = r#"
type S = { v: int };
S.m(xs: [int]) -> bool = {
    a = #ok == #ok;
    b = 1 == 1;
    c = 1.5 == 1.5;
    d = 1/2 == 1/2;
    e = "hi" == "hi";
    f = true == true;
    g = this == this;
    h = this.v == this.v;
    i = xs[0] == xs[0];
    j = (@inline this.v) == this.v;
    k = (1 + 2) == (1 + 2);
    a
};
"#;
    let mut r_same_ast = req_pat("$a == $b");
    r_same_ast
        .where_clauses
        .push(WherePred::SameAst("a".to_owned(), "b".to_owned()));
    assert!(match_src(norm_src, &r_same_ast).total_matches >= 9);

    let mut r_diff_ast = req_pat("$a == $b");
    r_diff_ast
        .where_clauses
        .push(WherePred::NotSameAst("a".to_owned(), "b".to_owned()));
    assert!(match_src(norm_src, &r_diff_ast).total_matches >= 1);

    // 4. Value constraints: in_values (hit/miss), not_in_values (hit/miss), regex (hit/miss),
    //    has_payload (true/false hit/miss), plus is_atom_expr, is_lit_expr, extract_expr_atom.
    let val_src = r#"
f() -> int = {
    a = #ok;
    b = #err(42);
    c = #empty();
    d = g(1);
    e = 123;
    s = "abc";
    fl = 2.5;
    bl = false;
    e
};
"#;
    let mut r_atom_payload = req_pat("${a:atom}");
    r_atom_payload.slots.insert(
        "a".to_owned(),
        SlotConstraint {
            has_payload: Some(true),
            ..SlotConstraint::default()
        },
    );
    let resp_ap = match_src(val_src, &r_atom_payload);
    assert_eq!(resp_ap.total_matches, 1);

    let mut r_atom_bare = req_pat("${a:atom}");
    r_atom_bare.slots.insert(
        "a".to_owned(),
        SlotConstraint {
            has_payload: Some(false),
            in_values: vec!["#ok".to_owned(), "#empty".to_owned()],
            not_in_values: vec!["#empty".to_owned()],
            regex: Some("#o*".to_owned()),
            ..SlotConstraint::default()
        },
    );
    let resp_ab = match_src(val_src, &r_atom_bare);
    assert_eq!(resp_ab.total_matches, 1);

    let mut r_rx_fail = req_pat("${a:atom}");
    r_rx_fail.slots.insert(
        "a".to_owned(),
        SlotConstraint {
            regex: Some("#zzz*".to_owned()),
            ..SlotConstraint::default()
        },
    );
    assert_eq!(match_src(val_src, &r_rx_fail).total_matches, 0);

    let resp_lit = match_src(val_src, &req_pat("${v:lit}"));
    assert!(resp_lit.total_matches >= 4);
}

#[test]
fn ast_match_matcher_where_phase2_defs_types_and_in_scope_of() {
    let src = r#"
f(x: int, y: int, s: Utf8String) -> int = {
    a = x + x;
    b = x + y;
    c = x + 1;
    u: int | Utf8String = x;
    d = (x, s);
    e = (x, u);
    a
};
"#;
    let mut r_same_def = req_pat("$a + $b");
    r_same_def
        .where_clauses
        .push(WherePred::SameDef("a".to_owned(), "b".to_owned()));
    assert_eq!(match_src(src, &r_same_def).total_matches, 1);

    let mut r_not_same_def = req_pat("$a + $b");
    r_not_same_def
        .where_clauses
        .push(WherePred::NotSameDef("a".to_owned(), "b".to_owned()));
    assert_eq!(match_src(src, &r_not_same_def).total_matches, 1);

    let mut r_same_ty = req_pat("($a, $b)");
    r_same_ty
        .where_clauses
        .push(WherePred::SameType("a".to_owned(), "b".to_owned()));
    assert_eq!(match_src(src, &r_same_ty).total_matches, 0);

    let mut r_not_same_ty = req_pat("($a, $b)");
    r_not_same_ty
        .where_clauses
        .push(WherePred::NotSameType("a".to_owned(), "b".to_owned()));
    assert_eq!(match_src(src, &r_not_same_ty).total_matches, 2);

    let mut r_sub = req_pat("($a, $b)");
    r_sub
        .where_clauses
        .push(WherePred::Subtype("a".to_owned(), "b".to_owned()));
    assert_eq!(match_src(src, &r_sub).total_matches, 1);

    let mut r_disj = req_pat("($a, $b)");
    r_disj
        .where_clauses
        .push(WherePred::DisjointType("a".to_owned(), "b".to_owned()));
    assert_eq!(match_src(src, &r_disj).total_matches, 1);

    let mut r_ov = req_pat("($a, $b)");
    r_ov.where_clauses
        .push(WherePred::OverlapsType("a".to_owned(), "b".to_owned()));
    assert_eq!(match_src(src, &r_ov).total_matches, 1);

    let mut r_no_expr = req_pat("match $s { ${p:pat} -> $b }");
    r_no_expr
        .where_clauses
        .push(WherePred::SameType("p".to_owned(), "b".to_owned()));
    let m_src = "g(x: int) -> int = match x { v -> v };\n";
    assert_eq!(match_src(m_src, &r_no_expr).total_matches, 0);

    let scope_src = "h(k: int) -> int = { z = k; z + 1 };\n";
    let mut r_scope_same = req_pat("$u + $v");
    r_scope_same
        .where_clauses
        .push(WherePred::InScopeOf("u".to_owned(), "v".to_owned()));
    assert_eq!(
        match_src("h(k: int) -> int = k + k;\n", &r_scope_same).total_matches,
        1
    );

    let scope_src2 = "h(a: int, b: int) -> int = { x = a; y = b; y + x };\n";
    let mut r_scope_after = req_pat("$u + $v");
    r_scope_after
        .where_clauses
        .push(WherePred::InScopeOf("u".to_owned(), "v".to_owned()));
    assert_eq!(match_src(scope_src2, &r_scope_after).total_matches, 1);

    let mut r_scope_lit = req_pat("$u + $v");
    r_scope_lit
        .where_clauses
        .push(WherePred::InScopeOf("u".to_owned(), "v".to_owned()));
    assert_eq!(match_src(scope_src, &r_scope_lit).total_matches, 0);

    let scope_src3 = "h(a: int, b: int) -> int = { x = a; y = b; x + y };\n";
    let mut r_stmt_scope = AstMatchRequest {
        pattern: Some("$b = $v; $u".to_owned()),
        kind: QueryKind::Stmts,
        where_clauses: vec![WherePred::InScopeOf("u".to_owned(), "b".to_owned())],
        ..AstMatchRequest::default()
    };
    let _ = match_src(scope_src3, &r_stmt_scope);
    r_stmt_scope.where_clauses = vec![WherePred::SameDef("u".to_owned(), "b".to_owned())];
    let _ = match_src(scope_src, &r_stmt_scope);
    let _ = BTreeMap::<String, SlotConstraint>::new();
}
