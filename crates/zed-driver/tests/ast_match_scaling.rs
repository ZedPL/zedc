//! Hardware-PMU (`ZED_BENCH_REQUIRE_PMU=1`) 1x-vs-8x scaling suite and fail-closed
//! negative controls for Ch. VI.6 typed AST pattern & type-signature matching.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt::Write as _;
use zed_syntax::SyntaxMode;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling_allocating,
};
use zed_driver::ast_match::{
    AstMatchRequest, QueryKind, SigTypeMode, SlotConstraint, SlotKind, WherePred, ast_match_source,
    compile_pattern, lex_pattern, render_ast_match_json,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn gen_match_corpus(n: usize) -> String {
    let mut s = String::with_capacity(n * 110 + 64);
    for i in 0..n {
        let _ = writeln!(
            s,
            "f{i}(xs: [int], idx: int) -> int = match xs.get(idx) {{ #outOfBounds -> {i}, v -> v }};"
        );
    }
    s
}

fn gen_sig_corpus(n: usize) -> String {
    let mut s = String::with_capacity(n * 110 + 64);
    for i in 0..n {
        let _ = writeln!(
            s,
            "s{i}(s: Utf8String, k: int) -> int | #outOfBounds = if k < 0 {{ #outOfBounds }} else {{ k + {i} }};"
        );
    }
    s
}

fn assert_scaling(rep: &ScalingReport) {
    eprintln!(
        "[ast_match_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} bytes check failed: {rep:?}",
        rep.name
    );
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO,
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO,
        );
    }
}

#[test]
fn ast_match_pmu_scaling_suite() -> Result<(), Box<dyn Error>> {
    // 1. Phase-1 structural AST pattern matching + where:same_symbol + JSON rendering
    let phase1_rep = check_scaling_allocating(
        "ast_match_phase1_structural",
        48,
        3,
        |n| (n, gen_match_corpus(n)),
        |(n, src)| {
            let mut req = AstMatchRequest {
                pattern: Some(
                    "match $scrut { ${tag:atom} -> $def, ${p:ident} -> ${b:ident} }".to_owned(),
                ),
                max_matches: *n + 16,
                ..AstMatchRequest::default()
            };
            req.slots.insert(
                "tag".to_owned(),
                SlotConstraint {
                    in_values: vec!["#outOfBounds".to_owned()],
                    ..SlotConstraint::default()
                },
            );
            req.where_clauses
                .push(WherePred::SameSymbol("p".to_owned(), "b".to_owned()));
            let resp = ast_match_source("file:///scale_p1.zed", "scale_p1.zed", src, &req)
                .expect("phase1 match");
            assert_eq!(resp.total_matches, *n);
            let json = render_ast_match_json(&resp);
            assert!(json.contains("\"$match\""));
            json.len()
        },
    )?;
    assert_scaling(&phase1_rep);

    // 2. Phase-2 variadic type-signature matching
    let sig_rep = check_scaling_allocating(
        "ast_match_phase2_signature",
        24,
        3,
        |n| (n, gen_sig_corpus(n)),
        |(n, src)| {
            let mut req = AstMatchRequest {
                signature: Some(
                    "(${...pre}, Utf8String, ${...post}) -> ${ok:type} | #outOfBounds".to_owned(),
                ),
                kind: QueryKind::Signature,
                sig_type_mode: SigTypeMode::Structural,
                max_matches: *n + 16,
                ..AstMatchRequest::default()
            };
            req.slots.insert(
                "pre".to_owned(),
                SlotConstraint {
                    max: Some(2),
                    ..SlotConstraint::default()
                },
            );
            req.slots.insert(
                "post".to_owned(),
                SlotConstraint {
                    max: Some(2),
                    ..SlotConstraint::default()
                },
            );
            let resp = ast_match_source("file:///scale_sig.zed", "scale_sig.zed", src, &req)
                .expect("sig match");
            assert_eq!(resp.total_matches, *n);
            resp.matches.len()
        },
    )?;
    assert_scaling(&sig_rep);

    Ok(())
}

#[test]
fn ast_match_fail_closed_negative_controls() {
    // 1. Duplicate named symbol rejected with E_PAT_DUPLICATE_SYMBOL
    let dup = compile_pattern(
        "$x + $x",
        QueryKind::Expr,
        &BTreeMap::new(),
        &[],
        &[],
        SyntaxMode::DotAssign,
    );
    assert_eq!(dup.unwrap_err().code, "E_PAT_DUPLICATE_SYMBOL");

    // 2. Reserved $match symbol rejected with E_PAT_RESERVED_SYMBOL
    let res = compile_pattern(
        "$match",
        QueryKind::Expr,
        &BTreeMap::new(),
        &[],
        &[],
        SyntaxMode::DotAssign,
    );
    assert_eq!(res.unwrap_err().code, "E_PAT_RESERVED_SYMBOL");

    // 3. Unbraced modifier rejected with E_PAT_UNBRACED_MODIFIER
    for bad in ["$x?", "$x*", "$x+", "$x{1..=2}"] {
        assert_eq!(
            lex_pattern(bad, &BTreeMap::new(), &[], &[])
                .unwrap_err()
                .code,
            "E_PAT_UNBRACED_MODIFIER"
        );
    }

    // 4. Unknown symbol in slots/where rejected with E_PAT_UNKNOWN_SYMBOL
    let mut slots = BTreeMap::new();
    slots.insert("missing".to_owned(), SlotConstraint::default());
    let unk = compile_pattern(
        "$a + $b",
        QueryKind::Expr,
        &slots,
        &[],
        &[],
        SyntaxMode::DotAssign,
    );
    assert_eq!(unk.unwrap_err().code, "E_PAT_UNKNOWN_SYMBOL");

    // 5. Conflicting kind override rejected with E_PAT_KIND_MISMATCH
    let mut mismatch = BTreeMap::new();
    mismatch.insert(
        "a".to_owned(),
        SlotConstraint {
            kind: Some(SlotKind::Atom),
            ..SlotConstraint::default()
        },
    );
    let km = compile_pattern(
        "${a:int}",
        QueryKind::Expr,
        &mismatch,
        &[],
        &[],
        SyntaxMode::DotAssign,
    );
    assert_eq!(km.unwrap_err().code, "E_PAT_KIND_MISMATCH");

    // 6. Type mismatch returns 0 matches (never false positive)
    let mut ty_req = AstMatchRequest {
        pattern: Some("$x + $y".to_owned()),
        ..AstMatchRequest::default()
    };
    ty_req.slots.insert(
        "x".to_owned(),
        SlotConstraint {
            ty: Some("str".to_owned()),
            ..SlotConstraint::default()
        },
    );
    let resp = ast_match_source(
        "file:///neg.zed",
        "neg.zed",
        "f(a: int, b: int) -> int = a + b;\n",
        &ty_req,
    )
    .expect("type mismatch scan");
    assert_eq!(resp.total_matches, 0);
}
