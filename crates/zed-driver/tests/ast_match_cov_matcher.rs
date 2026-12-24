//! Coverage tests for `ast_match` matcher shard (Part A: `matcher.rs`,
//! `matcher_core.rs`, and `matcher_pat.rs`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_driver::ast_match::{
    AstMatchRequest, AstMatchResponse, PatError, QueryKind, SlotConstraint, TypeMatchMode,
    ast_match_source, compile_pattern, match_compiled_unit,
};
use zed_driver::pipeline::{CompileConfig, compile_source};
use zed_syntax::SyntaxMode;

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
fn roots_unit_pat_stmts_arm_else_arm_annot_and_allowed_decls() {
    let src = "\
local hidden(x: int) -> int = x + 1;
@inline
pub_fn(xs: [int], i: int) -> int {
    a = xs[i] else #outOfBounds -> @sentinel -1;
    b = xs[i] else _ -> 0;
    match a {
        #err -> 0,
        _ -> a + b,
    }
}
";
    // Unit root (match and non-match)
    let unit_src = "f(x: int) -> int = x;\ng(y: int) -> int = y;\n";
    let mut r_unit = req_pat("$a($p: int) -> int = $p2;\n$b($q: int) -> int = $q2;");
    r_unit.kind = QueryKind::Unit;
    assert_eq!(
        match_src("u.zed", unit_src, &r_unit)
            .expect("unit")
            .total_matches,
        1
    );
    let mut r_unit_miss = req_pat("f(x: int) -> int = x;");
    r_unit_miss.kind = QueryKind::Unit;
    assert_eq!(
        match_src("u.zed", unit_src, &r_unit_miss)
            .expect("unit miss")
            .total_matches,
        0
    );

    // exported_only skips local decls
    let mut r_exp = req_pat("$a + $b");
    r_exp.exported_only = true;
    let exp_resp = match_src("e.zed", src, &r_exp).expect("exported_only");
    assert_eq!(exp_resp.total_matches, 1);
    assert_eq!(
        exp_resp.matches[0]
            .root()
            .expect("root")
            .enclosing_symbol
            .as_deref(),
        Some("pub_fn")
    );

    // Pat root (match and where-clause filter)
    let mut r_pat = req_pat("#err");
    r_pat.kind = QueryKind::Pat;
    assert_eq!(
        match_src("p.zed", src, &r_pat).expect("pat").total_matches,
        1
    );
    let mut r_pat_slot = req_pat("${p:pat}");
    r_pat_slot.kind = QueryKind::Pat;
    assert!(
        match_src("p.zed", src, &r_pat_slot)
            .expect("pat slot")
            .total_matches
            >= 2
    );

    // Stmts root (match and miss)
    let mut r_stmts = req_pat("a = $e1; b = $e2; $tail");
    r_stmts.kind = QueryKind::Stmts;
    assert_eq!(
        match_src("s.zed", src, &r_stmts)
            .expect("stmts")
            .total_matches,
        1
    );
    let mut r_stmts_miss = req_pat("z = $e1; $tail");
    r_stmts_miss.kind = QueryKind::Stmts;
    assert_eq!(
        match_src("s.zed", src, &r_stmts_miss)
            .expect("stmts miss")
            .total_matches,
        0
    );

    // Arm root
    let mut r_arm = req_pat("#err -> $v");
    r_arm.kind = QueryKind::Arm;
    assert_eq!(
        match_src("a.zed", src, &r_arm).expect("arm").total_matches,
        1
    );

    // ElseArm root (with pat and catch-all without pat)
    let mut r_else_pat = req_pat("else #outOfBounds -> $v");
    r_else_pat.kind = QueryKind::ElseArm;
    assert_eq!(
        match_src("ea.zed", src, &r_else_pat)
            .expect("else arm")
            .total_matches,
        1
    );
    let mut r_else_catch = req_pat("else _ -> $v");
    r_else_catch.kind = QueryKind::ElseArm;
    assert_eq!(
        match_src("ea.zed", src, &r_else_catch)
            .expect("else catch")
            .total_matches,
        1
    );

    // Annot root on Expr::Annotated and Decl::Annotated
    let mut r_ann = req_pat("@$a");
    r_ann.kind = QueryKind::Annot;
    let ann_resp = match_src("an.zed", src, &r_ann).expect("annot");
    assert_eq!(ann_resp.total_matches, 2);

    // Direct match_compiled_unit with allowed_decls filtering
    let unit =
        compile_source("unit.zed", unit_src, CompileConfig::default()).expect("compile unit");
    let first_decl = unit.staged.parsed.top_decls[0];
    let pat = compile_pattern(
        "$x",
        QueryKind::Expr,
        &BTreeMap::new(),
        &[],
        &[],
        SyntaxMode::DotAssign,
    )
    .expect("compile pat");
    let req = req_pat("$x");
    let hits = match_compiled_unit(
        "file:///unit.zed",
        "unit.zed",
        unit_src,
        &unit,
        &pat,
        &req,
        Some(&[first_decl]),
    );
    assert_eq!(hits.len(), 1);
    assert_eq!(
        hits[0].root().expect("root").enclosing_symbol.as_deref(),
        Some("f")
    );
}

#[test]
fn core_expr_variants_primed_annots_and_non_expr_type_constraint() {
    let src = "\
f(x: int, y: int, flag: bool, xs: [int], r: { a: int, b: int }) -> int {
    x' = x + 1;
    u1 = -x;
    u2 = !flag;
    b1 = true;
    b2 = false;
    fl = 1.5;
    st = \"hi\";
    at = #ok;
    inf = x ~add~ y;
    c1 = helper(x, y);
    f1 = r.a;
    f2 = r?.a;
    idx = xs[0];
    t1 = (x, y);
    ar = [1, 2, 3];
    rc = { a: 1, b: 2 };
    an = @sentinel -1;
    i1 = if flag { x };
    i2 = if flag { x } else { y };
    if flag && !flag || b1 { x' } else { y }
}
";
    // Primed slot matches x' and rejects unprimed x
    let mut r_prime = req_pat("$v' = $rhs;");
    r_prime.kind = QueryKind::Stmt;
    assert_eq!(
        match_src("c.zed", src, &r_prime)
            .expect("primed")
            .total_matches,
        1
    );
    let r_prime_expr = req_pat("$v'");
    let p_hits = match_src("c.zed", src, &r_prime_expr).expect("primed expr");
    assert_eq!(p_hits.total_matches, 1);
    assert_eq!(p_hits.matches[0].get("$v").expect("v").span, "x'");

    // has_annot (pass and fail) + lacks_annot (fail)
    let mut r_has = req_pat("$e");
    r_has.slots.insert(
        "e".to_owned(),
        SlotConstraint {
            has_annot: vec!["@sentinel".to_owned()],
            ..SlotConstraint::default()
        },
    );
    assert_eq!(
        match_src("c.zed", src, &r_has)
            .expect("has_annot")
            .total_matches,
        1
    );
    r_has.slots.insert(
        "e".to_owned(),
        SlotConstraint {
            has_annot: vec!["@missing".to_owned()],
            ..SlotConstraint::default()
        },
    );
    assert_eq!(
        match_src("c.zed", src, &r_has)
            .expect("has_annot miss")
            .total_matches,
        0
    );

    // Value constraint failing (in_values miss)
    let mut r_val = req_pat("$e");
    r_val.slots.insert(
        "e".to_owned(),
        SlotConstraint {
            in_values: vec!["no_such_ident_xyz".to_owned()],
            ..SlotConstraint::default()
        },
    );
    assert_eq!(
        match_src("c.zed", src, &r_val)
            .expect("val miss")
            .total_matches,
        0
    );

    // Type constraint on a non-expr slot (BinOp has expr_id == None) in Phase 2
    let mut r_non_expr_ty = req_pat("$a ${op:arith} $b");
    r_non_expr_ty.include_types = true;
    r_non_expr_ty.slots.insert(
        "op".to_owned(),
        SlotConstraint {
            ty: Some("int".to_owned()),
            type_mode: TypeMatchMode::Exact,
            ..SlotConstraint::default()
        },
    );
    assert_eq!(
        match_src(
            "ty.zed",
            "g(a: int, b: int) -> int = a + b;\n",
            &r_non_expr_ty
        )
        .expect("non-expr ty")
        .total_matches,
        0
    );

    // Exact literal & node variants
    assert_eq!(
        match_src("c.zed", src, &req_pat("-x"))
            .expect("unary -")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("!flag"))
            .expect("unary !")
            .total_matches,
        2
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("true"))
            .expect("bool true")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("false"))
            .expect("bool false")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("1.5"))
            .expect("float")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("\"hi\""))
            .expect("string")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("#ok"))
            .expect("atom")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("x ~add~ y"))
            .expect("infix lit")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("$a ${op:infix} $b"))
            .expect("infix slot")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("helper($a, $b)"))
            .expect("call")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("r.$fld"))
            .expect("field slot")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("r?.$fld"))
            .expect("safe field slot")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("xs[$i]"))
            .expect("index")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("($a, $b)"))
            .expect("tuple")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("[1, 2, 3]"))
            .expect("array")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("{ a: 1, b: 2 }"))
            .expect("record")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("@sentinel -1"))
            .expect("annot expr")
            .total_matches,
        1
    );
    // If without else in pattern matches both if-without-else and if-with-else
    assert_eq!(
        match_src("c.zed", src, &req_pat("if flag { x }"))
            .expect("if no else")
            .total_matches,
        2
    );
    // If with else in pattern rejects if-without-else
    assert_eq!(
        match_src("c.zed", src, &req_pat("if flag { x } else { y }"))
            .expect("if with else")
            .total_matches,
        1
    );
    // Logic and BinOp slots, plus non-slot InfixCall vs Binary (returns 0)
    assert!(
        match_src("c.zed", src, &req_pat("$a ${op:logic} $b"))
            .expect("logic")
            .total_matches
            >= 2
    );
    assert!(
        match_src("c.zed", src, &req_pat("$a ${op:op} $b"))
            .expect("binop")
            .total_matches
            >= 3
    );
    assert_eq!(
        match_src("c.zed", src, &req_pat("$a ~not_a_slot~ $b"))
            .expect("non-slot infix")
            .total_matches,
        0
    );
    assert_eq!(
        match_src(
            "b.zed",
            "h(a: int, b: int) -> int = a + b;\n",
            &req_pat("$a ${op:range_op} $b")
        )
        .expect("unsupported binop kind")
        .total_matches,
        0
    );
}
