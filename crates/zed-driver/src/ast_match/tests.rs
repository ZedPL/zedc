//! Unit tests for Ch. VI.6 typed AST pattern and type-signature matching.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_syntax::SyntaxMode;

use super::pattern_lex::{LexedPattern, PatTokenKind};
use super::{
    AstMatchRequest, AstMatchResponse, DotExposedFilter, IfStyleFilter, LineIndex, PatError,
    QueryKind, SigTypeMode, SlotConstraint, SlotKind, TypeMatchMode, WherePred, ast_match_source,
    ast_match_workspace, compile_pattern, compile_sig_pattern, lex_pattern, match_simple_pattern,
    render_ast_match_json, render_ast_match_text,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zed-ast-match-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn req_pat(pat: &str) -> AstMatchRequest {
    AstMatchRequest {
        pattern: Some(pat.to_owned()),
        ..AstMatchRequest::default()
    }
}

fn lex_only(src: &str) -> Result<LexedPattern, PatError> {
    lex_pattern(src, &BTreeMap::new(), &[], &[])
}

fn compile_only(
    raw: &str,
    kind: QueryKind,
    slots: &BTreeMap<String, SlotConstraint>,
    where_clauses: &[WherePred],
) -> Result<super::CompiledPattern, PatError> {
    compile_pattern(raw, kind, slots, where_clauses, &[], SyntaxMode::DotAssign)
}

fn match_src(file: &str, src: &str, req: &AstMatchRequest) -> Result<AstMatchResponse, PatError> {
    ast_match_source(&format!("file:///{file}"), file, src, req)
}

fn has_raw(lp: &LexedPattern, needle: &str) -> bool {
    lp.tokens.iter().any(|t| match &t.kind {
        PatTokenKind::Raw(s) => s.contains(needle),
        PatTokenKind::MetaSlot(_) => false,
    })
}

#[test]
fn lex_and_compile_error_codes() {
    // E_PAT_RESERVED_SYMBOL
    let e = compile_only("$match + 1", QueryKind::Expr, &BTreeMap::new(), &[]).unwrap_err();
    assert_eq!(e.code, "E_PAT_RESERVED_SYMBOL");
    assert!(e.to_string().contains("E_PAT_RESERVED_SYMBOL"));

    // E_PAT_DUPLICATE_SYMBOL
    let e = compile_only("$x + $x", QueryKind::Expr, &BTreeMap::new(), &[]).unwrap_err();
    assert_eq!(e.code, "E_PAT_DUPLICATE_SYMBOL");
    assert!(e.span.is_some() && e.second_span.is_some());

    // E_PAT_UNBRACED_MODIFIER (all 4 forms)
    for bad in ["$x?", "$x*", "$x+", "$x{1..=3}"] {
        let e = lex_only(bad).unwrap_err();
        assert_eq!(e.code, "E_PAT_UNBRACED_MODIFIER", "failed for {bad}");
        assert!(e.suggestion.is_some());
    }

    // Bare `$x?.field` is NOT an unbraced modifier (Zed optional chaining!)
    let lp = lex_only("$x?.field").unwrap();
    assert!(lp.declared.contains_key("x"));
    assert!(has_raw(&lp, "?.field"));

    // Bare `$prop:` is plain slot `$prop` followed by `:` (zero conflict with `with` / type annots)
    let lp = lex_only("with $prop: $val").unwrap();
    assert!(lp.declared.contains_key("prop"));
    assert!(lp.declared.contains_key("val"));
    assert!(has_raw(&lp, ":"));

    // String interpolation `${$msg}` keeps outer string interp & lexes interior in pattern mode
    let lp = lex_only(r#""err: ${$msg}""#).unwrap();
    assert!(lp.declared.contains_key("msg"));

    // Primed identifier slot `$x'`
    let lp = lex_only("$x' = $v;").unwrap();
    assert!(lp.declared.contains_key("x") && lp.slots[0].primed);

    // Spread `[...$xs]` vs variadic `[$...xs]`
    let sp = lex_only("[...$xs]").unwrap();
    assert!(has_raw(&sp, "..."));
    assert!(!sp.slots[0].quant.variadic);
    let va = lex_only("[$...xs]").unwrap();
    assert!(va.slots[0].quant.variadic);

    // E_PAT_UNKNOWN_SYMBOL in slots and where
    let mut slots = BTreeMap::new();
    slots.insert("missing".to_owned(), SlotConstraint::default());
    let e = compile_only("$a + $b", QueryKind::Expr, &slots, &[]).unwrap_err();
    assert_eq!(e.code, "E_PAT_UNKNOWN_SYMBOL");

    let e = compile_only(
        "$a + $b",
        QueryKind::Expr,
        &BTreeMap::new(),
        &[WherePred::SameSymbol("a".to_owned(), "ghost".to_owned())],
    )
    .unwrap_err();
    assert_eq!(e.code, "E_PAT_UNKNOWN_SYMBOL");

    // E_PAT_KIND_MISMATCH
    let mut slots = BTreeMap::new();
    slots.insert(
        "x".to_owned(),
        SlotConstraint {
            kind: Some(SlotKind::Atom),
            ..SlotConstraint::default()
        },
    );
    let e = compile_only("${x:int}", QueryKind::Expr, &slots, &[]).unwrap_err();
    assert_eq!(e.code, "E_PAT_KIND_MISMATCH");

    // E_PAT_SYNTAX on unknown kind / malformed brace
    assert_eq!(
        lex_only("${x:no_such_kind}").unwrap_err().code,
        "E_PAT_KIND_MISMATCH"
    );
    assert_eq!(lex_only("${unclosed").unwrap_err().code, "E_PAT_SYNTAX");
}

#[test]
fn anonymous_wildcards_repeat_and_omit_from_output() {
    let src = "f(x: int, y: int) -> int = x + y;\n";
    let resp = match_src("a.zed", src, &req_pat("$_ + $_")).unwrap();
    assert_eq!(resp.total_matches, 1);
    let entry = &resp.matches[0];
    assert_eq!(entry.entries.len(), 1);
    assert_eq!(entry.entries[0].0, "$match");
    assert_eq!(entry.root().unwrap().span, "x + y");
}

#[test]
fn match_identity_unwrap_and_where_same_symbol() {
    let src = "\
f(xs: [int], i: int) -> int =
  match xs.get(i) {
    #outOfBounds -> 0,
    v -> v,
  };
g(xs: [int], i: int) -> int =
  match xs.get(i) {
    #outOfBounds -> 0,
    v -> v + 1,
  };
";
    let mut req = req_pat("match $scrut { ${tag:atom} -> $def, ${p:ident} -> ${b:ident} }");
    req.slots.insert(
        "tag".to_owned(),
        SlotConstraint {
            in_values: vec!["#outOfBounds".to_owned(), "#notFound".to_owned()],
            ..SlotConstraint::default()
        },
    );
    req.where_clauses
        .push(WherePred::SameSymbol("p".to_owned(), "b".to_owned()));
    let resp = match_src("m.zed", src, &req).unwrap();
    assert_eq!(resp.total_matches, 1);
    let m = &resp.matches[0];
    assert_eq!(m.get("$tag").unwrap().span, "#outOfBounds");
    assert_eq!(m.get("$def").unwrap().span, "0");
    assert_eq!(m.get("$p").unwrap().span, "v");
    assert_eq!(m.get("$b").unwrap().span, "v");
    assert_eq!(m.root().unwrap().enclosing_symbol.as_deref(), Some("f"));
    assert!(
        m.root()
            .unwrap()
            .file_hash
            .as_deref()
            .unwrap()
            .starts_with("blake3:")
    );

    // Render JSON & text
    let json = render_ast_match_json(&resp);
    assert!(json.contains("\"$match\""));
    assert!(json.contains("\"$tag\""));
    assert!(json.contains("\"lsp_range\""));
    let txt = render_ast_match_text(&resp);
    assert!(txt.contains("m.zed:"));
}

#[test]
fn set_else_cow_trap_same_ast_and_not_same_ast() {
    let src = "\
bad(xs: [int], i: int, v: int) -> [int] = xs.set(i, v) else #outOfBounds -> xs;
ok(xs: [int], ys: [int], i: int, v: int) -> [int] = xs.set(i, v) else #outOfBounds -> ys;
";
    let mut req = req_pat("$recv.set($idx, $val) else #outOfBounds -> $fallback");
    req.where_clauses
        .push(WherePred::SameAst("recv".to_owned(), "fallback".to_owned()));
    let resp = match_src("cow.zed", src, &req).unwrap();
    assert_eq!(resp.total_matches, 1);
    assert_eq!(
        resp.matches[0].root().unwrap().enclosing_symbol.as_deref(),
        Some("bad")
    );

    req.where_clauses = vec![WherePred::NotSameAst(
        "recv".to_owned(),
        "fallback".to_owned(),
    )];
    let resp2 = match_src("cow.zed", src, &req).unwrap();
    assert_eq!(resp2.total_matches, 1);
    assert_eq!(
        resp2.matches[0].root().unwrap().enclosing_symbol.as_deref(),
        Some("ok")
    );
}

#[test]
fn shell_pipe_with_option_category9() {
    let src = "run() -> Utf8String = `grep`[\"-n\", \"foo\"] with cwd: \"/tmp\" | `wc`[\"-l\"];\n";
    let req = req_pat("`${cmd:cmd}`[$...args] with ${opt:with_opt}: $val | $next");
    let resp = match_src("sh.zed", src, &req).unwrap();
    assert_eq!(resp.total_matches, 1);
    let m = &resp.matches[0];
    assert_eq!(m.get("$cmd").unwrap().span, "grep");
    assert_eq!(m.get("$opt").unwrap().span, "cwd");
    assert_eq!(m.get("$val").unwrap().span, "\"/tmp\"");
    assert!(m.get("$args").unwrap().matched_count == Some(2));
}

#[test]
fn operators_variadic_args_and_all_roots() {
    let src = "\
@inline
add_all(a: int, b: int) -> int {
  .res = a + b;
  if a < b { res } else { a - b }
}
";
    // Comparison operator slot
    let r_cmp = match_src("op.zed", src, &req_pat("$lhs ${op:cmp} $rhs")).unwrap();
    assert_eq!(r_cmp.total_matches, 1);
    assert_eq!(r_cmp.matches[0].get("$op").unwrap().span, "<");

    // Arithmetic operator slot
    let r_arith = match_src("op.zed", src, &req_pat("$lhs ${op:arith} $rhs")).unwrap();
    assert_eq!(r_arith.total_matches, 2);

    // Annot root
    let mut r_ann = req_pat("@inline");
    r_ann.kind = QueryKind::Annot;
    assert_eq!(match_src("op.zed", src, &r_ann).unwrap().total_matches, 1);

    // Stmt root with dot_exposed filter
    let mut r_stmt = req_pat(".$x = $v;");
    r_stmt.kind = QueryKind::Stmt;
    r_stmt.slots.insert(
        "x".to_owned(),
        SlotConstraint {
            dot_exposed: Some(DotExposedFilter::True),
            ..SlotConstraint::default()
        },
    );
    assert_eq!(match_src("op.zed", src, &r_stmt).unwrap().total_matches, 1);

    // If style filter
    let mut r_if = req_pat("if $c { $t } else { $e }");
    r_if.slots.insert(
        "c".to_owned(),
        SlotConstraint {
            if_style: Some(IfStyleFilter::Block),
            ..SlotConstraint::default()
        },
    );
    assert_eq!(match_src("op.zed", src, &r_if).unwrap().total_matches, 1);

    // Type root
    let mut r_ty = req_pat("int");
    r_ty.kind = QueryKind::Type;
    assert!(match_src("op.zed", src, &r_ty).unwrap().total_matches >= 3);

    // Decl root
    let mut r_decl = req_pat("add_all($...ps) -> $ret { $...body }");
    r_decl.kind = QueryKind::Decl;
    let d_res = match_src("op.zed", src, &r_decl).unwrap();
    assert_eq!(d_res.total_matches, 1);
    assert_eq!(d_res.matches[0].get("$ps").unwrap().matched_count, Some(2));
}

#[test]
fn phase2_typed_slots_and_where_relations() {
    let src = "\
f(a: int, b: int, c: int) -> int {
  x = a + b;
  x + c
}
";
    // Typed slot exact & subtype & overlaps & disjoint
    let mut req = req_pat("$lhs + $rhs");
    req.slots.insert(
        "lhs".to_owned(),
        SlotConstraint {
            ty: Some("int".to_owned()),
            type_mode: TypeMatchMode::Subtype,
            ..SlotConstraint::default()
        },
    );
    req.include_types = true;
    req.include_defs = true;
    req.where_clauses
        .push(WherePred::SameType("lhs".to_owned(), "rhs".to_owned()));
    let resp = match_src("t.zed", src, &req).unwrap();
    assert!(resp.files_typechecked == 1);
    assert_eq!(resp.total_matches, 2);
    assert!(resp.matches[0].get("$lhs").unwrap().inferred_type.is_some());

    // Disjoint type check fails when both are int
    req.where_clauses = vec![WherePred::DisjointType("lhs".to_owned(), "rhs".to_owned())];
    assert_eq!(match_src("t.zed", src, &req).unwrap().total_matches, 0);

    // Overlaps type passes when both are int
    req.where_clauses = vec![WherePred::OverlapsType("lhs".to_owned(), "rhs".to_owned())];
    assert_eq!(match_src("t.zed", src, &req).unwrap().total_matches, 2);

    // SameDef vs NotSameDef
    let mut req_def = req_pat("$a + $b");
    req_def
        .where_clauses
        .push(WherePred::NotSameDef("a".to_owned(), "b".to_owned()));
    assert_eq!(match_src("t.zed", src, &req_def).unwrap().total_matches, 2);
}

#[test]
fn signature_matching_variadic_union_and_effects() {
    let src = "\
take_one(s: Utf8String, i: int) -> int | #outOfBounds = if i < 0 { #outOfBounds } else { i };
take_three(a: int, s: Utf8String, b: int) -> Utf8String | #outOfBounds = if a < 0 { #outOfBounds } else { s };
local helper(s: Utf8String) -> int | #outOfBounds = 0;
pure_fn(x: int) -> int = x + 1;
";
    let compiled = compile_sig_pattern(
        "(${...pre}, Utf8String, ${...post}) -> ${ok:type} | #outOfBounds",
        &BTreeMap::new(),
        &[],
        &[],
    )
    .unwrap();
    assert_eq!(compiled.params.as_ref().unwrap().len(), 3);

    let mut req = AstMatchRequest {
        signature: Some(
            "(${...pre}, Utf8String, ${...post}) -> ${ok:type} | #outOfBounds".to_owned(),
        ),
        kind: QueryKind::Signature,
        sig_type_mode: SigTypeMode::Structural,
        exported_only: true,
        pure_only: true,
        no_writes: true,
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
    let resp = match_src("sig.zed", src, &req).unwrap();
    assert_eq!(resp.query_kind, "signature");
    assert_eq!(resp.total_matches, 2);
    assert_eq!(
        resp.matches[0].root().unwrap().enclosing_symbol.as_deref(),
        Some("take_one")
    );
    assert_eq!(
        resp.matches[1].root().unwrap().enclosing_symbol.as_deref(),
        Some("take_three")
    );
}

#[test]
fn line_index_unicode_and_utf16_and_workspace_scan() {
    let src = "a = \"😀\";\nb = 1 + 2;\n";
    let idx = LineIndex::new(src);
    // "😀" is 4 UTF-8 bytes, 1 Unicode scalar, 2 UTF-16 code units
    let after_emoji = src.find("\";").unwrap();
    let (line, col, ch_off, lsp) = idx.locate(src, after_emoji);
    assert_eq!(line, 1);
    assert_eq!(col, 6); // a, ' ', =, ' ', '"', '😀'
    assert_eq!(ch_off, 6);
    assert_eq!(lsp.line, 0);
    assert_eq!(lsp.character, 7); // 5 BMP chars + 2 UTF-16 units for '😀'

    // Simple pattern matcher
    assert!(match_simple_pattern("foo_*", "foo_bar"));
    assert!(!match_simple_pattern("foo_*", "bar_foo"));

    // Workspace scan with globs, pagination, and truncation
    let dir = tmp_dir("ws");
    fs::write(dir.join("a.zed"), "f(x: int) -> int = x + 1;\n").unwrap();
    fs::write(dir.join("b.zed"), "g(y: int) -> int = y + 2;\n").unwrap();
    let req = AstMatchRequest {
        pattern: Some("$a + $b".to_owned()),
        root: Some(dir.clone()),
        globs: vec!["*.zed".to_owned()],
        max_matches: 1,
        syntax_mode: SyntaxMode::DotAssign,
        ..AstMatchRequest::default()
    };
    let resp = ast_match_workspace(&req).unwrap();
    assert_eq!(resp.files_scanned, 2);
    assert_eq!(resp.total_matches, 2);
    assert_eq!(resp.matches.len(), 1);
    assert!(resp.truncated);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn else_atom_slot_sentinel_audit_query4() {
    let src = "\
f(xs: [int], i: int) -> int {
    a = xs[i] else #outOfBounds -> 0;
    b = xs[i] else #outOfBounds -> @sentinel -1;
    a + b
}
";
    let mut req = AstMatchRequest {
        pattern: Some("$expr else ${tag:atom} -> $val".to_owned()),
        include_types: true,
        ..AstMatchRequest::default()
    };
    req.slots.insert(
        "val".to_owned(),
        SlotConstraint {
            lacks_annot: vec!["sentinel".to_owned()],
            ..SlotConstraint::default()
        },
    );
    req.where_clauses
        .push(WherePred::OverlapsType("val".to_owned(), "expr".to_owned()));
    let resp = match_src("q4.zed", src, &req).unwrap();
    assert_eq!(resp.total_matches, 1);
    assert_eq!(resp.matches[0].get("$tag").unwrap().span, "#outOfBounds");
    assert_eq!(resp.matches[0].get("$val").unwrap().span, "0");
}

#[test]
fn signature_never_param_does_not_match_concrete_type() {
    let src = "\
unresolved(a: UnknownImportedType, i: int) -> int | #outOfBounds = if i < 0 { #outOfBounds } else { i };
real_utf8(s: Utf8String, i: int) -> int | #outOfBounds = if i < 0 { #outOfBounds } else { i };
";
    let req = AstMatchRequest {
        signature: Some(
            "(${...pre}, Utf8String, ${...post}) -> ${ok:type} | #outOfBounds".to_owned(),
        ),
        kind: QueryKind::Signature,
        sig_type_mode: SigTypeMode::Structural,
        ..AstMatchRequest::default()
    };
    let resp = match_src("q6.zed", src, &req).unwrap();
    assert_eq!(resp.total_matches, 1);
    assert_eq!(
        resp.matches[0].root().unwrap().enclosing_symbol.as_deref(),
        Some("real_utf8")
    );
}
