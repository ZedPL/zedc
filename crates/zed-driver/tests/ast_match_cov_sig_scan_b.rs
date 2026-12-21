//! Coverage tests for `ast_match`: `sig_match.rs`, `sig_match_util.rs`, and `workspace_scan.rs`.

#![forbid(unsafe_code)]
#![expect(clippy::expect_used, reason = "integration test assertions")]

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::ast_match::{
    AstMatchRequest, QueryKind, SigTypeMode, SlotConstraint, TypeMatchMode, WherePred,
    ast_match_source, ast_match_with_session, ast_match_workspace, collect_workspace_zed_files,
    compile_sig_pattern,
};
use zed_driver::lsp_session::{LspSessionConfig, LspWorkspaceSession};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zed-sig-scan-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).expect("create tmp dir");
    d
}

fn match_src(src: &str, req: &AstMatchRequest) -> zed_driver::ast_match::AstMatchResponse {
    ast_match_source("file:///cov_b.zed", "cov_b.zed", src, req).expect("ast_match_source")
}

#[test]
fn ast_match_sig_compile_errors_and_slot_type_modes() {
    let e = compile_sig_pattern("   ", &BTreeMap::new(), &[], &[]).expect_err("empty sig");
    assert_eq!(e.code, "E_PAT_SYNTAX");

    let e = compile_sig_pattern("(${bad", &BTreeMap::new(), &[], &[]).expect_err("lex err");
    assert_eq!(e.code, "E_PAT_SYNTAX");

    let p_non_call = compile_sig_pattern("int | | ${ok:type}", &BTreeMap::new(), &[], &[])
        .expect("non-callable sig");
    assert!(p_non_call.params.is_none());
    assert_eq!(p_non_call.ret_arms.len(), 2);

    let p_multi =
        compile_sig_pattern("int -> ${a:type} extra", &BTreeMap::new(), &[], &[]).expect("multi");
    assert_eq!(p_multi.ret_arms.len(), 1);

    let src = "f(x: int) -> int | Utf8String = x;\n";
    for (mode, ty, want) in [
        (TypeMatchMode::Exact, "int", 1usize),
        (TypeMatchMode::Subtype, "int | Utf8String", 1),
        (TypeMatchMode::Assignable, "int | Utf8String", 1),
        (TypeMatchMode::Supertype, "int", 1),
        (TypeMatchMode::Overlaps, "int | bool", 1),
        (TypeMatchMode::Disjoint, "bool", 1),
        (TypeMatchMode::Exact, "(((", 0),
    ] {
        let mut req = AstMatchRequest {
            pattern: Some("f($x)".to_owned()),
            ..AstMatchRequest::default()
        };
        req.slots.insert(
            "x".to_owned(),
            SlotConstraint {
                ty: Some(ty.to_owned()),
                type_mode: mode,
                ..SlotConstraint::default()
            },
        );
        let call_src = format!("{src}g(v: int) -> int | Utf8String = f(v);\n");
        let resp = match_src(&call_src, &req);
        assert_eq!(resp.total_matches, want, "mode={mode:?} ty={ty}");
    }
}

#[test]
fn ast_match_sig_match_filters_decl_kinds_receiver_return_and_where() {
    let src = r#"
import foo.bar;
type Alias = int;
my_sig: (int) -> int;
type Boxed = { v: int };
.top_val: int = 42;
@pure
pub_add(a: int, b: int) -> int = a + b;
plain_add(a: int, b: int) -> int = a + b;
local_only(x: int) -> int = x;
Boxed.get() -> int = this.v;
union_fn(a: int, b: Utf8String) -> int | Utf8String | #err = if a > 0 { a } else { #err };
two_atoms(a: int) -> int | #e1 | #e2 = if a > 0 { a } else { #e1 };
fn_with_box(b: Boxed) -> int = b.v;
"#;

    for kind_tag in [
        "function",
        "method",
        "bind",
        "type_alias",
        "signature",
        "other",
    ] {
        let req = AstMatchRequest {
            kind: QueryKind::Signature,
            pure_only: true,
            decl_kinds: vec![kind_tag.to_owned()],
            ..AstMatchRequest::default()
        };
        let _ = match_src(src, &req);
    }

    let req_filt = AstMatchRequest {
        exported_only: true,
        pure_only: true,
        no_writes: true,
        ..AstMatchRequest::default()
    };
    let resp_filt = match_src(src, &req_filt);
    assert!(resp_filt.total_matches >= 1);

    let req_recv = AstMatchRequest {
        receiver_type: Some("Boxed".to_owned()),
        ..AstMatchRequest::default()
    };
    let resp_recv = match_src(src, &req_recv);
    assert!(resp_recv.total_matches >= 1);

    let req_ov = AstMatchRequest {
        return_overlaps: Some("#err".to_owned()),
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(src, &req_ov).total_matches, 1);

    let req_non_call = AstMatchRequest {
        signature: Some("int".to_owned()),
        ..AstMatchRequest::default()
    };
    assert!(match_src(src, &req_non_call).total_matches >= 1);

    let req_slot_param = AstMatchRequest {
        signature: Some("(${a:type}, ${b:type}) -> ${r:type}".to_owned()),
        where_clauses: vec![
            WherePred::SameType("a".to_owned(), "b".to_owned()),
            WherePred::Subtype("a".to_owned(), "r".to_owned()),
            WherePred::OverlapsType("a".to_owned(), "r".to_owned()),
            WherePred::SameSymbol("a".to_owned(), "b".to_owned()),
        ],
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(src, &req_slot_param).total_matches, 1);

    let req_disj = AstMatchRequest {
        signature: Some("(${a:type}, ${b:type}) -> ${r:type}".to_owned()),
        where_clauses: vec![
            WherePred::NotSameType("a".to_owned(), "b".to_owned()),
            WherePred::DisjointType("a".to_owned(), "b".to_owned()),
        ],
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(src, &req_disj).total_matches, 1);

    let req_where_fail = AstMatchRequest {
        signature: Some("(${a:type}, ${b:type}) -> int".to_owned()),
        where_clauses: vec![WherePred::DisjointType("a".to_owned(), "b".to_owned())],
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(src, &req_where_fail).total_matches, 0);

    let req_sub_mode = AstMatchRequest {
        signature: Some("(int, ${..._}) -> int | #err | Utf8String".to_owned()),
        sig_type_mode: SigTypeMode::Subtype,
        ..AstMatchRequest::default()
    };
    assert!(match_src(src, &req_sub_mode).total_matches >= 1);

    let req_bad_param = AstMatchRequest {
        signature: Some("(???) -> int".to_owned()),
        ..AstMatchRequest::default()
    };
    let _ = ast_match_source("file:///bad2.zed", "bad2.zed", src, &req_bad_param);
}

#[test]
fn ast_match_sig_match_return_arms_edge_cases() {
    let src = r#"
u1(x: int) -> int | Utf8String | #err = if x > 0 { x } else { #err };
u2(x: int) -> int = x;
u3(x: int) -> int | Utf8String | bool = if x > 0 { x } else { true };
"#;

    let req_uc = AstMatchRequest {
        signature: Some("(${..._}) -> #err".to_owned()),
        sig_type_mode: SigTypeMode::UnionContains,
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(src, &req_uc).total_matches, 1);

    let req_multi_fail = AstMatchRequest {
        signature: Some("(int) -> int | #missing".to_owned()),
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(src, &req_multi_fail).total_matches, 0);

    let req_rem_empty = AstMatchRequest {
        signature: Some("(int) -> int | ${rest:type}".to_owned()),
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(src, &req_rem_empty).total_matches, 2);

    let req_atom = AstMatchRequest {
        signature: Some("(int) -> ${ok:type} | ${e:atom}".to_owned()),
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(src, &req_atom).total_matches, 1);

    let req_multi_slots = AstMatchRequest {
        signature: Some("(int) -> ${a:type} | ${_:type} | ${_:atom}".to_owned()),
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(src, &req_multi_slots).total_matches, 1);

    let req_two_slots = AstMatchRequest {
        signature: Some("(int) -> ${first:type} | ${rest:type}".to_owned()),
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(src, &req_two_slots).total_matches, 2);

    let req_bad_ret = AstMatchRequest {
        signature: Some("(int) -> ???".to_owned()),
        ..AstMatchRequest::default()
    };
    let _ = ast_match_source("file:///bad_r.zed", "bad_r.zed", src, &req_bad_ret);
}

#[test]
fn ast_match_workspace_scan_overlays_session_globs_caps_and_dir_walk() {
    let err_empty = ast_match_source(
        "file:///e.zed",
        "e.zed",
        "f() -> int = 1;",
        &AstMatchRequest::default(),
    )
    .expect_err("empty request");
    assert_eq!(err_empty.code, "E_PAT_SYNTAX");

    let err_ws = ast_match_workspace(&AstMatchRequest::default()).expect_err("empty ws req");
    assert_eq!(err_ws.code, "E_PAT_SYNTAX");

    let err_pat = ast_match_source(
        "file:///e.zed",
        "e.zed",
        "f() -> int = 1;",
        &AstMatchRequest {
            pattern: Some("${unclosed".to_owned()),
            ..AstMatchRequest::default()
        },
    )
    .expect_err("bad pat");
    assert_eq!(err_pat.code, "E_PAT_SYNTAX");

    let err_sig = ast_match_source(
        "file:///e.zed",
        "e.zed",
        "f() -> int = 1;",
        &AstMatchRequest {
            signature: Some("   ".to_owned()),
            ..AstMatchRequest::default()
        },
    )
    .expect_err("bad sig");
    assert_eq!(err_sig.code, "E_PAT_SYNTAX");

    let resp_pre = match_src(
        "f(x: int) -> int = x + 1;\n",
        &AstMatchRequest {
            pattern: Some("match $x { #neverFound -> 0 }".to_owned()),
            ..AstMatchRequest::default()
        },
    );
    assert_eq!(resp_pre.files_parsed, 0);
    assert_eq!(resp_pre.total_matches, 0);

    let combo_src = "f(x: int) -> int = x + 1;\ng(x: int) -> Utf8String = \"hi\";\n";
    let req_combo_hit = AstMatchRequest {
        pattern: Some("$a + 1".to_owned()),
        signature: Some("(int) -> int".to_owned()),
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(combo_src, &req_combo_hit).total_matches, 1);

    let req_combo_miss_sig = AstMatchRequest {
        pattern: Some("$a + 1".to_owned()),
        signature: Some("(bool) -> bool".to_owned()),
        ..AstMatchRequest::default()
    };
    assert_eq!(match_src(combo_src, &req_combo_miss_sig).total_matches, 0);

    let req_p1_fail = AstMatchRequest {
        pattern: Some("$a + $b + $c".to_owned()),
        include_types: true,
        ..AstMatchRequest::default()
    };
    let resp_p1_fail = match_src("f(x: int) -> int = x + 1;\n", &req_p1_fail);
    assert_eq!(resp_p1_fail.files_typechecked, 0);

    let dir = tmp_dir("ws");
    let sub = dir.join("sub");
    let ignored_git = dir.join(".git");
    let ignored_build = dir.join("build");
    let ignored_hidden = dir.join(".hidden");
    fs::create_dir_all(&sub).expect("mkdir sub");
    fs::create_dir_all(&ignored_git).expect("mkdir .git");
    fs::create_dir_all(&ignored_build).expect("mkdir build");
    fs::create_dir_all(&ignored_hidden).expect("mkdir .hidden");

    let f1 = dir.join("a.zed");
    let f2 = sub.join("b.zed");
    let f3 = dir.join("note.txt");
    let f_git = ignored_git.join("skip.zed");
    let f_build = ignored_build.join("skip.zed");
    let f_hidden = ignored_hidden.join("skip.zed");
    let src_a = "fa(x: int) -> int = x + 1;\n";
    let src_b = "fb(x: int) -> int = x + 2;\n";
    fs::write(&f1, src_a).expect("write a.zed");
    fs::write(&f2, src_b).expect("write b.zed");
    fs::write(&f3, "not zed").expect("write note.txt");
    fs::write(&f_git, src_a).expect("write git");
    fs::write(&f_build, src_a).expect("write build");
    fs::write(&f_hidden, src_a).expect("write hidden");

    #[cfg(unix)]
    {
        let _ = std::os::unix::fs::symlink(&f1, dir.join("link.zed"));
    }

    let mut out0 = Vec::new();
    collect_workspace_zed_files(&dir, 0, &mut out0);
    assert!(out0.is_empty());

    let mut out_file = Vec::new();
    collect_workspace_zed_files(&f1, 10, &mut out_file);
    assert_eq!(out_file.len(), 1);

    let mut out_txt = Vec::new();
    collect_workspace_zed_files(&f3, 10, &mut out_txt);
    assert!(out_txt.is_empty());

    let mut out_missing = Vec::new();
    collect_workspace_zed_files(&dir.join("does_not_exist"), 10, &mut out_missing);
    assert!(out_missing.is_empty());

    let mut out_lim = Vec::new();
    collect_workspace_zed_files(&dir, 1, &mut out_lim);
    assert_eq!(out_lim.len(), 1);

    let req_glob = AstMatchRequest {
        pattern: Some("$x + $y".to_owned()),
        root: Some(dir.clone()),
        globs: vec!["sub/*".to_owned()],
        ..AstMatchRequest::default()
    };
    let req_ws_pre_miss = AstMatchRequest {
        pattern: Some("match $x { #neverFoundWs -> 0 }".to_owned()),
        root: Some(dir.clone()),
        ..AstMatchRequest::default()
    };
    assert_eq!(
        ast_match_workspace(&req_ws_pre_miss)
            .expect("ws pre miss")
            .total_matches,
        0
    );

    let resp_glob = ast_match_workspace(&req_glob).expect("glob ws");
    assert_eq!(resp_glob.total_matches, 1);

    let req_cap = AstMatchRequest {
        pattern: Some("$x + $y".to_owned()),
        root: Some(dir.clone()),
        max_files: 1,
        max_matches: 1,
        offset: 0,
        ..AstMatchRequest::default()
    };
    let resp_cap = ast_match_workspace(&req_cap).expect("cap ws");
    assert!(resp_cap.truncated);
    assert_eq!(resp_cap.files_scanned, 1);

    let req_files = AstMatchRequest {
        pattern: Some("$x + $y".to_owned()),
        files: vec![
            sub.clone(),
            dir.join("missing.zed"),
            PathBuf::from("rel_missing.zed"),
        ],
        ..AstMatchRequest::default()
    };
    let resp_files = ast_match_workspace(&req_files).expect("files ws");
    assert_eq!(resp_files.total_matches, 1);

    let virt_path = dir.join("virtual.zed");
    let virt_src = "fv(x: int) -> int = x + 99;\n";
    let mut overlays = BTreeMap::new();
    overlays.insert(virt_path.clone(), virt_src.to_owned());

    let req_ov_only = AstMatchRequest {
        pattern: Some("$x + 99".to_owned()),
        ..AstMatchRequest::default()
    };
    let resp_ov_only = ast_match_with_session(&req_ov_only, None, &overlays).expect("ov only");
    assert_eq!(resp_ov_only.total_matches, 1);

    let mut session = LspWorkspaceSession::new(LspSessionConfig::default());
    let virt_uri = format!("file://{}", virt_path.to_string_lossy().replace('\\', "/"));
    session
        .open_unit(&virt_uri, virt_src, &[])
        .expect("open_unit");
    let req_sess = AstMatchRequest {
        pattern: Some("$x + 99".to_owned()),
        root: Some(dir.clone()),
        include_types: true,
        ..AstMatchRequest::default()
    };
    let resp_sess = ast_match_with_session(&req_sess, Some(&session), &overlays).expect("session");
    assert_eq!(resp_sess.total_matches, 1);
    assert_eq!(resp_sess.files_typechecked, 1);

    let _ = fs::remove_dir_all(&dir);
}
