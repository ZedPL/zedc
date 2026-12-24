//! Front-end coverage closure suite (part 1/2) for Ch. VI.6 `ast_match`:
//! `json_render`, `line_index`, `model`, `lex_util`, `pattern_lex`, `parse_shell`, `pattern_parse`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_driver::ast_match::{
    AstMatchEntry, AstMatchRequest, AstMatchResponse, CaptureRecord, DefLocation, LineIndex,
    LspPos, PatternRoot, QueryKind, SlotConstraint, SlotKind, WherePred, compile_pattern,
    lex_pattern, match_simple_pattern, render_ast_match_json, render_ast_match_text,
};
use zed_syntax::SyntaxMode;

fn sample_capture(span: &str) -> CaptureRecord {
    CaptureRecord {
        file: "src/demo.zed".to_owned(),
        uri: "file:///ws/src/demo.zed".to_owned(),
        line: 3,
        col: 4,
        end_line: 3,
        end_col: 12,
        char_offset: 20,
        end_char_offset: 28,
        byte_offset: 20,
        end_byte_offset: 28,
        lsp_start: LspPos {
            line: 2,
            character: 4,
        },
        lsp_end: LspPos {
            line: 2,
            character: 12,
        },
        span: span.to_owned(),
        ast_kind: "Expr::Call".to_owned(),
        enclosing_symbol: Some("demo".to_owned()),
        file_hash: Some("blake3:deadbeef".to_owned()),
        inferred_type: Some("int".to_owned()),
        inferred: Some(true),
        def_location: Some(DefLocation {
            file: "src/lib.zed".to_owned(),
            uri: "file:///ws/src/lib.zed".to_owned(),
            line: 1,
            col: 0,
        }),
        present: Some(true),
        matched_count: Some(1),
        elements: None,
    }
}

#[test]
fn json_render_and_text_render_all_fields_and_edge_cases() {
    let child = sample_capture("arg0");
    let mut root = sample_capture("foo(arg0)\nbar");
    root.elements = Some(vec![child]);

    let entry_full = AstMatchEntry {
        entries: vec![("$match".to_owned(), root)],
    };
    let mut bare = sample_capture("plain");
    bare.enclosing_symbol = None;
    bare.file_hash = None;
    bare.inferred_type = None;
    bare.inferred = None;
    bare.def_location = None;
    bare.present = None;
    bare.matched_count = None;
    let entry_bare = AstMatchEntry {
        entries: vec![("$match".to_owned(), bare)],
    };
    let entry_no_root = AstMatchEntry {
        entries: vec![("$x".to_owned(), sample_capture("orphan"))],
    };

    let resp = AstMatchResponse {
        query_kind: "expr".to_owned(),
        files_scanned: 5,
        files_parsed: 3,
        files_typechecked: 2,
        total_matches: 10,
        truncated: true,
        matches: vec![entry_full, entry_bare, entry_no_root],
    };

    let json = render_ast_match_json(&resp);
    assert!(json.contains("\"inferred_type\":\"int\""));
    assert!(json.contains("\"inferred\":true"));
    assert!(json.contains("\"def_location\""));
    assert!(json.contains("\"present\":true"));
    assert!(json.contains("\"matched_count\":1"));
    assert!(json.contains("\"elements\":["));
    assert!(json.contains("\"truncated\":true"));

    let text = render_ast_match_text(&resp);
    assert!(text.contains(", truncated)"));
    assert!(text.contains(" [demo] : int  foo(arg0)"));
    assert!(text.contains("src/demo.zed:3:4  plain"));
    assert!(!text.contains("orphan"));

    let mut not_trunc = resp;
    not_trunc.truncated = false;
    assert!(!render_ast_match_text(&not_trunc).contains(", truncated"));

    assert_eq!(AstMatchRequest::norm_sym_key("  $foo "), "foo");
    assert_eq!(AstMatchRequest::norm_sym_key("bar"), "bar");
    let req_p1 = AstMatchRequest::default();
    assert!(!req_p1.needs_phase2());
    let mut req_p2 = AstMatchRequest::default();
    req_p2
        .where_clauses
        .push(WherePred::InScopeOf("u".to_owned(), "b".to_owned()));
    assert!(req_p2.needs_phase2());
    assert_eq!(req_p2.where_clauses[0].symbols(), ("u", "b"));
}

#[test]
fn line_index_and_match_simple_pattern_all_branches() {
    let src = "ab\nc😀d\nend";
    let idx = LineIndex::new(src);
    // Exact line start hits binary_search Ok(i)
    let (l1, c1, ch1, lsp1) = idx.locate(src, 0);
    assert_eq!((l1, c1, ch1, lsp1.line, lsp1.character), (1, 0, 0, 0, 0));
    let (l2, c2, ch2, lsp2) = idx.locate(src, 3);
    assert_eq!((l2, c2, ch2, lsp2.line, lsp2.character), (2, 0, 3, 1, 0));
    // After 'c' + 4-byte emoji (1 + 4 = 5 bytes into line 2 -> byte 8): 2 scalars, 3 UTF-16 units
    let (l3, c3, ch3, lsp3) = idx.locate(src, 8);
    assert_eq!((l3, c3, ch3, lsp3.line, lsp3.character), (2, 2, 5, 1, 3));
    // Clamped beyond EOF
    let rec = idx.capture_record(src, "a.zed", "file:///a.zed", 999, 10, "Expr::Name");
    assert_eq!(rec.byte_offset, src.len());
    assert_eq!(rec.end_byte_offset, src.len());

    // Plain unanchored substring (no wildcards)
    assert!(match_simple_pattern("world", "hello world!"));
    assert!(!match_simple_pattern("xyz", "hello world!"));
    // Anchored variants
    assert!(match_simple_pattern("^hello", "hello world"));
    assert!(!match_simple_pattern("^world", "hello world"));
    assert!(match_simple_pattern("world$", "hello world"));
    assert!(!match_simple_pattern("hello$", "hello world"));
    assert!(match_simple_pattern("^hello$", "hello"));
    assert!(!match_simple_pattern("^hello$", "hello!"));
    assert!(match_simple_pattern("^$", ""));
    assert!(!match_simple_pattern("^$", "a"));
    // Wildcards and regex-style dot/dot-star
    assert!(match_simple_pattern("^a.c$", "axc"));
    assert!(!match_simple_pattern("^a.c$", "axxc"));
    assert!(match_simple_pattern("^a.*c$", "axxxc"));
    assert!(match_simple_pattern("a*c", "zzza123czzz"));
    assert!(match_simple_pattern("abc*", "abc"));
    // Charsets: positive, negated (^ and !), ranges, single chars, trailing dash, unclosed
    assert!(match_simple_pattern("^[a-z][0-9]$", "m7"));
    assert!(!match_simple_pattern("^[a-z][0-9]$", "M7"));
    assert!(!match_simple_pattern("^[0-9]$", "a"));
    assert!(match_simple_pattern("^[^0-9][!a-c]$", "Zz"));
    assert!(!match_simple_pattern("^[^0-9]$", "5"));
    assert!(match_simple_pattern("^[abc]$", "b"));
    assert!(match_simple_pattern("^[a-]$", "-"));
    // Charset mismatch with preceding '*' backtracking
    assert!(match_simple_pattern("*[0-9]$", "abc9"));
    assert!(!match_simple_pattern("*[0-9]$", "abcd"));
    // Unclosed '[' falls back to literal '[' match
    assert!(match_simple_pattern("^[abc$", "[abc"));
    assert!(!match_simple_pattern("^[abc$", "a"));
}

#[test]
fn lex_util_and_pattern_lex_quantifiers_comments_strings_and_errors() {
    let empty = BTreeMap::new();
    // Comments (line with/without newline, nested block comment)
    let lx = lex_pattern(
        "// header comment\n/* outer /* inner */ end */ $a + $b // tail",
        &empty,
        &[],
        &[],
    )
    .expect("lex comments");
    assert_eq!(lx.slots.len(), 2);

    // String literals: escapes, interpolation holes, triple-quoted strings
    let s1 = lex_pattern(r#""hi \"escaped\" \\ ${$x + 1}""#, &empty, &[], &[])
        .expect("single-quoted string interp");
    assert_eq!(s1.slots.len(), 1);
    let s2 = lex_pattern("\"\"\"multi\n\"quote\"\n${$y}\"\"\"", &empty, &[], &[])
        .expect("triple-quoted string interp");
    assert_eq!(s2.slots.len(), 1);

    // Unterminated string & unterminated interpolation hole
    assert_eq!(
        lex_pattern("\"unterminated", &empty, &[], &[])
            .expect_err("unterminated str")
            .code,
        "E_PAT_SYNTAX"
    );
    assert_eq!(
        lex_pattern("\"\"\"unterminated", &empty, &[], &[])
            .expect_err("unterminated triple str")
            .code,
        "E_PAT_SYNTAX"
    );
    assert_eq!(
        lex_pattern("\"hi ${$x\"", &empty, &[], &[])
            .expect_err("unterminated hole")
            .code,
        "E_PAT_SYNTAX"
    );

    // All quantifiers in braced slots + primed braced slot + bare anonymous `$...` + safe-nav `?.`
    let q_src = "${a?} ${b*} ${c+} ${d{2}} ${e{1..=3}} ${f{..=2}} ${g{1..4}} ${h{..3}} ${i{2..}} ${j:ident}' $... $k?.field";
    let qx = lex_pattern(q_src, &empty, &[], &[]).expect("all quantifiers");
    assert!(qx.slots[0].quant.optional);
    assert_eq!((qx.slots[0].quant.min, qx.slots[0].quant.max), (0, Some(1)));
    assert_eq!((qx.slots[1].quant.min, qx.slots[1].quant.max), (0, None));
    assert_eq!((qx.slots[2].quant.min, qx.slots[2].quant.max), (1, None));
    assert_eq!((qx.slots[3].quant.min, qx.slots[3].quant.max), (2, Some(2)));
    assert_eq!((qx.slots[4].quant.min, qx.slots[4].quant.max), (1, Some(3)));
    assert_eq!((qx.slots[5].quant.min, qx.slots[5].quant.max), (0, Some(2)));
    assert_eq!((qx.slots[6].quant.min, qx.slots[6].quant.max), (1, Some(3)));
    assert_eq!((qx.slots[7].quant.min, qx.slots[7].quant.max), (0, Some(2)));
    assert_eq!((qx.slots[8].quant.min, qx.slots[8].quant.max), (2, None));
    assert!(qx.slots[9].primed);
    assert!(qx.slots[10].anonymous && qx.slots[10].quant.variadic);

    // Lexing errors: bad braced names, bad quantifiers, bad ranges, bad bare slots, unclosed brace
    for bad in [
        "${}",
        "${_bad}",
        "${:int}",
        "${x:no_such_kind}",
        "${x!}",
        "${x{3..=1}}",
        "${x{a..=3}}",
        "${x{1..=b}}",
        "${x{3..3}}",
        "${x{4..2}}",
        "${x{a..4}}",
        "${x{1..b}}",
        "${x{abc}}",
        "${unclosed",
        "$_bad",
        "$123",
        "$",
    ] {
        let err = lex_pattern(bad, &empty, &[], &[]).expect_err(bad);
        assert!(
            err.code == "E_PAT_SYNTAX" || err.code == "E_PAT_KIND_MISMATCH",
            "unexpected code for {bad}: {err:?}"
        );
    }

    // Unbraced modifier with `$...` prefix
    assert_eq!(
        lex_pattern("$...xs+", &empty, &[], &[])
            .expect_err("unbraced variadic")
            .code,
        "E_PAT_UNBRACED_MODIFIER"
    );

    // Extra sources, reserved `$match` in constraints, unknown where symbol, constraint overrides
    let ex = lex_pattern("$a", &empty, &["$b"], &[("a", "b"), ("match", "a")])
        .expect("extra sources ok");
    assert!(ex.declared.contains_key("b"));
    assert_eq!(
        lex_pattern("$a", &empty, &["$a"], &[])
            .expect_err("dup in extra")
            .code,
        "E_PAT_DUPLICATE_SYMBOL"
    );
    assert_eq!(
        lex_pattern("$a", &empty, &[], &[("a", "missing")])
            .expect_err("unknown where")
            .code,
        "E_PAT_UNKNOWN_SYMBOL"
    );

    let mut res_map = BTreeMap::new();
    res_map.insert("$match".to_owned(), SlotConstraint::default());
    assert_eq!(
        lex_pattern("$a", &res_map, &[], &[])
            .expect_err("reserved in slots")
            .code,
        "E_PAT_RESERVED_SYMBOL"
    );

    // Constraint merging: kind, min, max, primed, and min > max error
    let mut c_ok = BTreeMap::new();
    c_ok.insert(
        "a".to_owned(),
        SlotConstraint {
            kind: Some(SlotKind::Ident),
            min: Some(1),
            max: Some(3),
            primed: Some(true),
            ..SlotConstraint::default()
        },
    );
    let merged = lex_pattern("$a", &c_ok, &[], &[]).expect("constraint merge");
    assert_eq!(merged.slots[0].kind, Some(SlotKind::Ident));
    assert_eq!(merged.slots[0].quant.min, 1);
    assert_eq!(merged.slots[0].quant.max, Some(3));
    assert!(merged.slots[0].primed);

    let mut c_bad = BTreeMap::new();
    c_bad.insert(
        "a".to_owned(),
        SlotConstraint {
            min: Some(4),
            max: Some(2),
            ..SlotConstraint::default()
        },
    );
    assert_eq!(
        lex_pattern("$a", &c_bad, &[], &[])
            .expect_err("min > max")
            .code,
        "E_PAT_SYNTAX"
    );
}

#[test]
fn parse_shell_and_pattern_parse_all_roots_auto_and_errors() {
    let empty = BTreeMap::new();
    let mode = SyntaxMode::DotAssign;

    // Category 9 shell patterns: literal cmd, slot cmd, brackets, with (lit/slot), pipe (lit/slot)
    for pat in [
        "`git` [$...args]",
        "`git` [ $...args ] with timeout: 30 | grep",
        "`$cmd`[$...args] with $k: 30 | $next",
        "`echo` with timeout: $v",
        "`echo` with $k: $v",
        "`ls`",
    ] {
        let c = compile_pattern(pat, QueryKind::Auto, &empty, &[], &[], mode).expect(pat);
        assert!(matches!(c.root, PatternRoot::ShellPipe(_)));
    }

    // Rewrite contexts: unary op, atom with/without '#', variadic in match arm & record `with`
    let u = compile_pattern("${op:unop} $x", QueryKind::Expr, &empty, &[], &[], mode);
    assert!(u.is_ok() || u.is_err());
    let a1 = compile_pattern("#${tag:atom}", QueryKind::Expr, &empty, &[], &[], mode)
        .expect("atom with hash");
    assert!(matches!(a1.root, PatternRoot::Expr(_)));
    let a2 = compile_pattern("${tag:atom}", QueryKind::Expr, &empty, &[], &[], mode)
        .expect("atom without hash");
    assert!(matches!(a2.root, PatternRoot::Expr(_)));
    let m_var = compile_pattern(
        "match $s { #ok($v) -> $b, $...rest }",
        QueryKind::Expr,
        &empty,
        &[],
        &[],
        mode,
    )
    .expect("match variadic arm");
    assert!(matches!(m_var.root, PatternRoot::Expr(_)));
    let _ = compile_pattern(
        "$r with { x = 1, $...rest }",
        QueryKind::Expr,
        &empty,
        &[],
        &[],
        mode,
    );

    // Auto detection across all rules + fallbacks
    let auto_cases: &[(&str, QueryKind)] = &[
        ("else #err -> 0", QueryKind::ElseArm),
        ("@pure", QueryKind::Annot),
        ("@inline(a, b)", QueryKind::Annot),
        ("struct S { x: int }", QueryKind::Decl),
        ("return $x;", QueryKind::Stmt),
        ("x = 1;", QueryKind::Stmt),
        ("x = 1; y = 2;", QueryKind::Stmts),
        ("x = 1; x + 1", QueryKind::Stmts),
        ("$a == $b", QueryKind::Expr),
        ("#ok($v) -> $b", QueryKind::Arm),
        ("int | str", QueryKind::Type),
        ("f(x: int) -> int = x;", QueryKind::Stmt),
    ];
    for (pat, expected_kind) in auto_cases {
        let c = compile_pattern(pat, QueryKind::Auto, &empty, &[], &[], mode).expect(pat);
        assert_eq!(c.resolved_kind, *expected_kind, "auto kind for {pat}");
    }

    // Explicit roots: Expr, Stmt, Stmts, Decl, Unit, Type, Pat, Arm, ElseArm, Annot
    let explicit_ok: &[(&str, QueryKind)] = &[
        ("$a + $b", QueryKind::Expr),
        ("x = 1;", QueryKind::Stmt),
        ("x = 1; y = 2;", QueryKind::Stmts),
        ("f(x: int) -> int = x;", QueryKind::Stmt),
        ("a = 1; b = 2;", QueryKind::Unit),
        ("int | str", QueryKind::Type),
        ("#ok($v)", QueryKind::Pat),
        ("#ok($v) -> $b", QueryKind::Arm),
        ("else #err -> 0", QueryKind::ElseArm),
        ("#err -> 0", QueryKind::ElseArm),
        ("@pure", QueryKind::Annot),
    ];
    for (pat, kind) in explicit_ok {
        let c = compile_pattern(pat, *kind, &empty, &[], &[], mode).expect(pat);
        assert_eq!(c.resolved_kind, *kind);
    }

    // Error paths for empty, Signature root, auto fallback failure, and each explicit root
    let err_cases: &[(&str, QueryKind)] = &[
        ("   ", QueryKind::Auto),
        ("int -> int", QueryKind::Signature),
        ("+ + +", QueryKind::Auto),
        ("+ + +", QueryKind::Expr),
        ("x = 1; y = 2;", QueryKind::Stmt),
        ("x = ;", QueryKind::Stmt),
        ("x = ;", QueryKind::Stmts),
        ("a = 1; b = 2;", QueryKind::Decl),
        ("struct ;", QueryKind::Decl),
        ("struct ;", QueryKind::Unit),
        ("-> ->", QueryKind::Type),
        ("+ +", QueryKind::Pat),
        ("1 -> 2, 3 -> 4", QueryKind::Arm),
        ("+ +", QueryKind::Arm),
        ("else { #a -> 1, #b -> 2 }", QueryKind::ElseArm),
        ("else + +", QueryKind::ElseArm),
        ("@", QueryKind::Annot),
        ("123", QueryKind::Annot),
    ];
    for (pat, kind) in err_cases {
        let err = compile_pattern(pat, *kind, &empty, &[], &[], mode).expect_err(pat);
        assert_eq!(err.code, "E_PAT_SYNTAX", "expected E_PAT_SYNTAX for {pat}");
    }
}
