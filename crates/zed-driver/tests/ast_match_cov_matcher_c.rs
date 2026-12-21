//! Coverage integration tests (part C) for ast_match matcher core, patterns, and shell classifiers.

#![forbid(unsafe_code)]

use zed_driver::ast_match::{
    AstMatchRequest, AstMatchResponse, PatError, QueryKind, SlotConstraint, ast_match_source,
};

fn req_pat(pat: &str) -> AstMatchRequest {
    AstMatchRequest {
        pattern: Some(pat.to_owned()),
        ..AstMatchRequest::default()
    }
}

fn match_src(file: &str, src: &str, req: &AstMatchRequest) -> Result<AstMatchResponse, PatError> {
    ast_match_source(&format!("file:///{file}"), file, src, req)
}

#[test]
fn core_expr_slot_kinds_this_hole_rat_and_mut_method() {
    let src = "\
struct Boxed { val: int }
Boxed.bump(n: int) -> int {
    r = 0.5r;
    h = ?;
    t = this;
    xs*.push(n);
    a = { x = 1; x };
    a + 1
}
";
    assert_eq!(
        match_src("s.zed", src, &req_pat("this"))
            .expect("this")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("s.zed", src, &req_pat("?"))
            .expect("hole")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("s.zed", src, &req_pat("0.5r"))
            .expect("rat")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("s.zed", src, &req_pat("${r}*.$m($a)"))
            .expect("mut method")
            .total_matches,
        1
    );

    // Every SlotKind in match_expr_slot
    assert!(
        match_src("s.zed", src, &req_pat("${x:int}"))
            .expect("int")
            .total_matches
            >= 2
    );
    assert_eq!(
        match_src("s.zed", src, &req_pat("${x:rat}"))
            .expect("rat slot")
            .total_matches,
        1
    );
    assert!(
        match_src("s.zed", src, &req_pat("${x:lit}"))
            .expect("lit")
            .total_matches
            >= 3
    );
    assert!(
        match_src("s.zed", src, &req_pat("${x:block}"))
            .expect("block")
            .total_matches
            >= 2
    );
    assert!(
        match_src("s.zed", src, &req_pat("${x:method}"))
            .expect("method")
            .total_matches
            >= 1
    );
    assert_eq!(
        match_src("s.zed", src, &req_pat("${x:decl}"))
            .expect("unsupported expr kind")
            .total_matches,
        0
    );

    let src2 = "f() -> int { a = 1.5; b = \"s\"; c = true; d = #ok; 0 }\n";
    assert_eq!(
        match_src("s2.zed", src2, &req_pat("${x:float}"))
            .expect("float")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("s2.zed", src2, &req_pat("${x:string}"))
            .expect("str")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("s2.zed", src2, &req_pat("${x:bool}"))
            .expect("bool")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("s2.zed", src2, &req_pat("${x:atom}"))
            .expect("atom")
            .total_matches,
        1
    );
}

#[test]
fn pat_stmt_decl_type_and_annot_matching() {
    let src = "\
top_val = 42;
@inline
f(a: int, b: int | #err) -> int | #err {
    _ = a;
    k = a;
    while a > 0;
    until a == 0;
    emit a;
    inner(z: int) -> int = z;
    m = match a {
        _ -> 0,
        -2 -> 1,
        1.5 -> 2,
        0.5r -> 3,
        \"s\" -> 4,
        true -> 5,
        #some(v) -> v,
        (1, 2) -> 6,
        (1 | 2) -> 7,
        other -> 8,
    };
    return m;
}
no_ret(x) = x;
";
    // Pattern variants via QueryKind::Pat
    for (pat, expect_min) in [
        ("_", 1usize),
        ("other", 1),
        ("\"s\"", 1),
        ("-2", 1),
        ("1.5", 1),
        ("0.5r", 1),
        ("true", 1),
        ("#some($v)", 1),
        ("($a, $b)", 1),
        ("(1 | 2)", 1),
        ("${p:ident}", 1),
        ("${p:bind}", 2),
        ("${p:atom}", 1),
        ("${p:lit}", 5),
        ("${p:block}", 0),
    ] {
        let mut r = req_pat(pat);
        r.kind = QueryKind::Pat;
        let got = match_src("pat.zed", src, &r).expect(pat).total_matches;
        assert!(
            got >= expect_min,
            "pat `{pat}` expected >= {expect_min}, got {got}"
        );
    }

    // Optional pattern slot inside match arm
    let mut r_opt_pat = req_pat("match $s { ${p?} -> $b, ${...rest} }");
    r_opt_pat.ordered = Some(true);
    assert_eq!(
        match_src("pat.zed", src, &r_opt_pat)
            .expect("opt pat")
            .total_matches,
        1
    );

    // Statement variants via QueryKind::Stmt
    for (pat, expect) in [
        ("${s:stmt};", 7usize),
        ("_ = $v;", 1),
        ("k = $v;", 1),
        ("while $c;", 1),
        ("until $c;", 1),
        ("emit $v;", 1),
        ("return $v;", 1),
        ("inner(z: int) -> int = z;", 1),
    ] {
        let mut r = req_pat(pat);
        r.kind = QueryKind::Stmt;
        let got = match_src("stmt.zed", src, &r).expect(pat).total_matches;
        assert!(
            got >= expect,
            "stmt `{pat}` expected >= {expect}, got {got}"
        );
    }
    // BindTarget mismatch (Name vs Wild)
    let mut r_bt_miss = req_pat("_ = 999;");
    r_bt_miss.kind = QueryKind::Stmt;
    assert_eq!(
        match_src("stmt.zed", src, &r_bt_miss)
            .expect("bt miss")
            .total_matches,
        0
    );

    // Decl variants via QueryKind::Decl
    for (pat, expect) in [
        ("top_val = $v;", 1usize),
        ("@$a $fn_name($p1: int, $p2) -> $rt { $...body }", 1),
        ("$fn_name($p: int) -> int = $b;", 1),
        ("no_ret($p) = $b;", 1),
        ("no_ret($p: int) -> int = $b;", 0),
        ("no_ret($p: int) = $b;", 0),
        ("f(a: int, b: int | #err) = $b;", 1),
    ] {
        let mut r = req_pat(pat);
        r.kind = QueryKind::Decl;
        let got = match_src("decl.zed", src, &r).expect(pat).total_matches;
        assert_eq!(got, expect, "decl `{pat}` expected {expect}, got {got}");
    }

    // Type variants via QueryKind::Type
    let ty_src =
        "type T1 = _;\ntype T2 = ?;\ntype T3 = int | #err;\ntype T4 = A & B;\ntype T5 = #err;\n";
    for (pat, expect) in [
        ("_", 1usize),
        ("?", 1),
        ("#err", 1),
        ("int | #err", 1),
        ("A & B", 1),
        ("A & C", 0),
        ("${t:type}", 5),
    ] {
        let mut r = req_pat(pat);
        r.kind = QueryKind::Type;
        let got = match_src("ty.zed", ty_src, &r).expect(pat).total_matches;
        assert!(
            got >= expect,
            "type `{pat}` expected >= {expect}, got {got}"
        );
    }

    // Else arm mismatch (pat vs catch-all)
    let else_src = "f(xs: [int]) -> int = xs[0] else _ -> 0;\n";
    let mut r_ea = req_pat("else #err -> 0");
    r_ea.kind = QueryKind::ElseArm;
    assert_eq!(
        match_src("ea.zed", else_src, &r_ea)
            .expect("ea miss")
            .total_matches,
        0
    );
}

#[test]
fn shell_classifiers_is_decl_local_decl_display_name_and_kinds() {
    let src = "\
local struct LS { x: int }
struct PS { x: int }
local interface LI { m(x: int) -> int }
interface PI { m(x: int) -> int }
local type LT = int;
type PT = int;
local bind_loc = 1;
bind_pub = 2;
@inline
local lf(x: int) -> int = x;
@inline
pf(x: int) -> int = x;
local PS.lm(x: int) -> int = x;
PS.pm(x: int) -> int {
    a = 1;
    b = 1.5;
    c = 0.5r;
    d = \"s\";
    e = true;
    f = #ok;
    g = -a;
    h = pf(a);
    p = { x: 1 };
    q = p.x;
    r = p?.x;
    arr = [1, 2];
    arr*.push(3);
    loop {
        while e;
        until e;
        emit a;
        break;
    };
    local inner(z: int) -> int = z;
    m = match a {
        _ -> 0,
        1 -> 1,
        \"s\" -> 2,
        true -> 3,
        #ok -> 4,
        (1, 2) -> 5,
        [x, y] -> 6,
        { x: y } -> 7,
        (1 | 2) -> 8,
        1.5 -> 9,
    };
    return m;
}
law id_law(x: int) = x == x;
";
    // exported_only exercises is_decl_local on Function, Method, Struct, Interface, TypeAlias, Bind, Annotated, Law
    let mut r_exp = req_pat("$x");
    r_exp.exported_only = true;
    let exp_resp = match_src("cls.zed", src, &r_exp).expect("exp all");
    assert!(exp_resp.total_matches > 10);
    // Verify PS.pm display name appears
    assert!(
        exp_resp
            .matches
            .iter()
            .any(|m| { m.root().and_then(|r| r.enclosing_symbol.as_deref()) == Some("PS.pm") })
    );

    // Exercise stmt_kind for all Stmt variants
    let mut r_stmt = req_pat("${s:stmt};");
    r_stmt.kind = QueryKind::Stmt;
    assert!(
        match_src("cls.zed", src, &r_stmt)
            .expect("all stmts")
            .total_matches
            >= 10
    );

    // Exercise pat_kind for all Pat variants
    let mut r_pat = req_pat("${p:pat}");
    r_pat.kind = QueryKind::Pat;
    assert!(
        match_src("cls.zed", src, &r_pat)
            .expect("all pats")
            .total_matches
            >= 8
    );

    // Exercise decl_kind via Decl::Bind, Decl::Function, Decl::Annotated
    let mut r_decl = req_pat("$n = $v;");
    r_decl.kind = QueryKind::Decl;
    assert_eq!(
        match_src("cls.zed", src, &r_decl)
            .expect("decl bind")
            .total_matches,
        2
    );

    // Exercise Phase 2 include_defs on literals (resolve_def_location -> None)
    let mut r_lit_def = req_pat("$a + $b");
    r_lit_def.include_types = true;
    r_lit_def.include_defs = true;
    let def_resp = match_src("d.zed", "f() -> int = 1 + 2;\n", &r_lit_def).expect("lit def");
    assert_eq!(def_resp.total_matches, 1);
    assert!(
        def_resp.matches[0]
            .get("$a")
            .expect("a")
            .def_location
            .is_none()
    );
}

#[test]
fn core_value_constraint_optional_slot_and_decl_seq_variadic() {
    // Value constraint rejection in bind_slot (matcher_core.rs)
    let mut r_val = req_pat("$x + 1");
    r_val.slots.insert(
        "x".to_owned(),
        SlotConstraint {
            not_in_values: vec!["a".to_owned()],
            ..SlotConstraint::default()
        },
    );
    assert_eq!(
        match_src("v.zed", "f(a: int) -> int = a + 1;\n", &r_val)
            .expect("val reject")
            .total_matches,
        0
    );

    // Optional expression slot (spec.quant.optional == true -> present: Some(true))
    let r_opt = req_pat("${x?} + 1");
    let opt_resp = match_src("o.zed", "g() -> int = 42 + 1;\n", &r_opt).expect("opt expr");
    assert_eq!(opt_resp.total_matches, 1);
    assert_eq!(
        opt_resp.matches[0].get("$x").expect("x").present,
        Some(true)
    );

    // Punned (value: None) vs value call arguments (matcher_seq.rs)
    let call_src = "g(a: int) -> int = f(a:) + f(2);\n";
    assert_eq!(
        match_src("ca.zed", call_src, &req_pat("f(a:)"))
            .expect("punned arg")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("ca.zed", call_src, &req_pat("f(2)"))
            .expect("value arg")
            .total_matches,
        1
    );
}
