//! Integration tests for LSP `zed/astSearch`, MCP `lsp_ast_match`, and CLI `zedc query --ast-match`.

#![forbid(unsafe_code)]

use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use zed_driver::SyntaxMode;
use zed_syntax::CANON_LINE_WIDTH;

use crate::lsp_ast_match::{AstMatchQueryOptions, cmd_ast_match_query};
use crate::lsp_commands::LspServer;
use crate::lsp_workspace::path_to_file_uri;
use crate::protocol_commands::serve_mcp_io_with_root;

static SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-ast-match-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn run_mcp(lines: &[String], root: Option<&Path>) -> Vec<Value> {
    let input = format!("{}\n", lines.join("\n"));
    let mut out = Vec::new();
    let _ =
        serve_mcp_io_with_root(&mut Cursor::new(input.as_bytes()), &mut out, false, root).unwrap();
    String::from_utf8(out)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect()
}

#[test]
fn lsp_initialize_advertises_ast_search_and_executes_queries() {
    let dir = tmp_dir("lsp");
    let file_a = dir.join("sample.zed");
    fs::write(
        &file_a,
        "f(xs: [int], i: int) -> int = match xs.get(i) { #outOfBounds -> 0, v -> v };\n\
         cow(xs: [int], i: int, v: int) -> [int] = xs.set(i, v) else #outOfBounds -> xs;\n",
    )
    .unwrap();

    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);
    let root_uri = path_to_file_uri(&dir);
    let init_req = format!(
        r##"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"rootUri":"{root_uri}"}}}}"##
    );
    let init_resp: Value = serde_json::from_str(&srv.handle_message(&init_req).unwrap()).unwrap();
    let cap = &init_resp["result"]["capabilities"]["experimental"]["zedAstSearch"];
    assert_eq!(cap["method"].as_str(), Some("zed/astSearch"));
    assert_eq!(cap["signatureMatching"].as_bool(), Some(true));
    assert_eq!(cap["uniqueSymbols"].as_bool(), Some(true));
    assert_eq!(cap["maxDefaultFiles"].as_u64(), Some(10_000));

    // Query 1: identity-unwrap match with where: same_symbol
    let q1 = r##"{"jsonrpc":"2.0","id":2,"method":"zed/astSearch","params":{"pattern":"match $scrut { ${tag:atom} -> $def, ${p:ident} -> ${b:ident} }","slots":{"$tag":{"in":["#outOfBounds"]}},"where":[{"same_symbol":["$p","$b"]}]}}"##;
    let r1: Value = serde_json::from_str(&srv.handle_message(q1).unwrap()).unwrap();
    assert_eq!(r1["result"]["total_matches"].as_u64(), Some(1));
    let m0 = &r1["result"]["matches"][0];
    assert_eq!(m0["$tag"]["span"].as_str(), Some("#outOfBounds"));
    assert_eq!(m0["$p"]["span"].as_str(), Some("v"));
    assert!(
        m0["$match"]["file_hash"]
            .as_str()
            .unwrap()
            .starts_with("blake3:")
    );

    // Live unsaved overlay via textDocument/didOpen overrides disk content
    let uri_a = path_to_file_uri(&file_a);
    let did_open = format!(
        r##"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri_a}","languageId":"zed","version":1,"text":"live(a: int, b: int) -> int = a + b;\n"}}}}}}"##
    );
    assert!(srv.handle_message(&did_open).is_none());
    let q_live =
        r##"{"jsonrpc":"2.0","id":3,"method":"zed/astSearch","params":{"pattern":"$lhs + $rhs"}}"##;
    let r_live: Value = serde_json::from_str(&srv.handle_message(q_live).unwrap()).unwrap();
    assert_eq!(r_live["result"]["total_matches"].as_u64(), Some(1));
    assert_eq!(
        r_live["result"]["matches"][0]["$match"]["enclosing_symbol"].as_str(),
        Some("live")
    );

    // Invalid patterns return JSON-RPC -32602 with normative E_PAT_* codes
    for (pat, code) in [
        ("$x + $x", "E_PAT_DUPLICATE_SYMBOL"),
        ("$match + 1", "E_PAT_RESERVED_SYMBOL"),
        ("$x?", "E_PAT_UNBRACED_MODIFIER"),
    ] {
        let req = format!(
            r##"{{"jsonrpc":"2.0","id":4,"method":"zed/astSearch","params":{{"pattern":"{pat}"}}}}"##
        );
        let resp: Value = serde_json::from_str(&srv.handle_message(&req).unwrap()).unwrap();
        assert_eq!(resp["error"]["code"].as_i64(), Some(-32602));
        assert!(resp["error"]["message"].as_str().unwrap().contains(code));
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mcp_lsp_ast_match_tool_and_root_confinement() {
    let dir = tmp_dir("mcp");
    let f = dir.join("m.zed");
    fs::write(
        &f,
        "take(s: Utf8String, i: int) -> int | #outOfBounds = if i < 0 { #outOfBounds } else { i };\n",
    )
    .unwrap();
    let outside = tmp_dir("outside");
    let out_file = outside.join("secret.zed");
    fs::write(&out_file, "s(x: int) -> int = x + 1;\n").unwrap();

    let reqs = vec![
        r##"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"##.to_owned(),
        r##"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"lsp_ast_match","arguments":{"kind":"signature","signature":"(${...pre}, Utf8String, ${...post}) -> ${ok:type} | #outOfBounds","slots":{"$pre":{"max":2},"$post":{"max":2}}}}}"##.to_owned(),
        format!(
            r##"{{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{{"name":"lsp_ast_match","arguments":{{"pattern":"$a + $b","files":["{}"]}}}}}}"##,
            out_file.display()
        ),
    ];
    let resps = run_mcp(&reqs, Some(&dir));
    assert_eq!(resps.len(), 3);

    // Signature query succeeded via MCP
    let text = resps[1]["result"]["content"][0]["text"].as_str().unwrap();
    let parsed: Value = serde_json::from_str(text).unwrap();
    assert_eq!(parsed["query_kind"].as_str(), Some("signature"));
    assert_eq!(parsed["total_matches"].as_u64(), Some(1));

    // Root escape fails closed
    assert_eq!(resps[2]["result"]["isError"].as_bool(), Some(true));

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_dir_all(&outside);
}

#[test]
fn cli_ast_match_and_sig_match_work_end_to_end() {
    let dir = tmp_dir("cli");
    let f = dir.join("c.zed");
    fs::write(&f, "f(x: int, y: int) -> int = x + y;\n").unwrap();

    let opts = AstMatchQueryOptions {
        ast_match: Some("$a + $b".to_owned()),
        sig_match: None,
        kind: "auto".to_owned(),
        slots_json: Some(r##"{"$a":{"kind":"ident"}}"##.to_owned()),
        where_json: Some(r##"[{"not_same_symbol":["$a","$b"]}]"##.to_owned()),
        root: Some(dir.clone()),
        globs: vec!["*.zed".to_owned()],
        max_matches: 100,
        include_types: true,
        include_defs: false,
        exported_only: false,
        type_mode: "structural".to_owned(),
    };
    let json_out = cmd_ast_match_query(opts, None, false, false, true, true).unwrap();
    let v: Value = serde_json::from_str(&json_out).unwrap();
    assert_eq!(v["total_matches"].as_u64(), Some(1));
    assert_eq!(v["matches"][0]["$a"]["span"].as_str(), Some("x"));

    // Plain text mode & invalid --kind fail-closed
    let opts_txt = AstMatchQueryOptions {
        ast_match: Some("$a + $b".to_owned()),
        sig_match: None,
        kind: "expr".to_owned(),
        slots_json: None,
        where_json: None,
        root: None,
        globs: Vec::new(),
        max_matches: 10,
        include_types: false,
        include_defs: false,
        exported_only: false,
        type_mode: "structural".to_owned(),
    };
    let txt = cmd_ast_match_query(opts_txt, Some(f.clone()), false, false, true, false).unwrap();
    assert!(txt.contains("x + y"));

    let bad_kind = AstMatchQueryOptions {
        ast_match: Some("$a".to_owned()),
        sig_match: None,
        kind: "bogus".to_owned(),
        slots_json: None,
        where_json: None,
        root: None,
        globs: Vec::new(),
        max_matches: 10,
        include_types: false,
        include_defs: false,
        exported_only: false,
        type_mode: "structural".to_owned(),
    };
    assert!(cmd_ast_match_query(bad_kind, Some(f), false, false, true, true).is_err());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn parse_ast_match_request_all_fields_and_errors() {
    use crate::lsp_ast_match::parse_ast_match_request;
    use crate::lsp_json::{JsonVal, parse_json};
    use zed_driver::ast_match::{QueryKind, SigTypeMode};

    let dir = tmp_dir("parse-req");
    let f = dir.join("a.zed");
    fs::write(&f, "f(x: int) -> int = x;\n").expect("write sample");
    let dir_uri = path_to_file_uri(&dir);
    let f_uri = path_to_file_uri(&f);

    assert!(parse_ast_match_request(None, None, SyntaxMode::DotAssign, None).is_err());
    assert!(
        parse_ast_match_request(Some(&JsonVal::Null), None, SyntaxMode::DotAssign, None).is_err()
    );

    let full_json = format!(
        r##"{{
            "pattern": "$a + $b",
            "signature": "(int) -> int",
            "kind": "expr",
            "decl_kinds": ["fn", "type"],
            "slots": {{"$a": {{"kind": "ident"}}}},
            "where": [{{"same_symbol": ["$a", "$b"]}}],
            "ordered": true,
            "type_mode": "subtype",
            "root": "{dir_uri}",
            "globs": ["*.zed"],
            "files": ["{f_uri}", 99],
            "file": "{}",
            "max_files": 42,
            "max_matches": 17,
            "offset": 3,
            "max_backtrack_steps": 0,
            "include_types": true,
            "include_defs": true,
            "pure_only": true,
            "no_writes": true,
            "exported_only": true,
            "receiver_type": "Foo",
            "return_overlaps": "int"
        }}"##,
        f.display()
    );
    let val = parse_json(&full_json).expect("parse full json");
    let req = parse_ast_match_request(Some(&val), None, SyntaxMode::DotAssign, None)
        .expect("parse full request");
    assert_eq!(req.kind, QueryKind::Expr);
    assert_eq!(req.decl_kinds, vec!["fn", "type"]);
    assert_eq!(req.ordered, Some(true));
    assert_eq!(req.sig_type_mode, SigTypeMode::Subtype);
    assert_eq!(req.globs, vec!["*.zed"]);
    assert_eq!(req.files.len(), 2);
    assert_eq!(req.max_files, 42);
    assert_eq!(req.max_matches, 17);
    assert_eq!(req.offset, 3);
    assert_eq!(req.max_backtrack_steps, 1);
    assert!(req.include_types && req.include_defs && req.pure_only && req.no_writes);
    assert!(req.exported_only);
    assert_eq!(req.receiver_type.as_deref(), Some("Foo"));
    assert_eq!(req.return_overlaps.as_deref(), Some("int"));

    let min_val = parse_json(r##"{"pattern":"$a","max_backtrack_steps":250}"##).expect("min");
    let min_req = parse_ast_match_request(Some(&min_val), None, SyntaxMode::DotAssign, None)
        .expect("min req");
    assert!(min_req.root.is_none());
    assert_eq!(min_req.max_backtrack_steps, 250);

    for bad in [
        r##"{"kind":"bogus"}"##,
        r##"{"type_mode":"bogus"}"##,
        r##"{"slots":123}"##,
        r##"{"where":{}}"##,
        r##"{"root":"file://relative/bad.zed"}"##,
        r##"{"file":"file://relative/bad.zed"}"##,
    ] {
        let v = parse_json(bad).expect("bad json parses");
        assert!(
            parse_ast_match_request(Some(&v), Some(&dir), SyntaxMode::DotAssign, None).is_err(),
            "expected error for {bad}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn parse_slots_and_where_json_complete_coverage() {
    use crate::lsp_ast_match::{parse_slots_json, parse_where_json};
    use zed_driver::ast_match::{DotExposedFilter, IfStyleFilter, TypeMatchMode, WherePred};

    let rich = r##"{
        "$a": {
            "kind": "ident",
            "min": 1,
            "max": 3,
            "in": ["x", "y"],
            "not_in": ["z"],
            "regex": "^[xy]$",
            "type": "int",
            "type_mode": "subtype",
            "has_annot": ["@pure"],
            "lacks_annot": ["@inline"],
            "pure": true,
            "primed": false,
            "has_payload": true,
            "dot_exposed": true,
            "if_style": "block"
        },
        "$b": { "dot_exposed": false, "if_style": "then_else" },
        "$c": { "dot_exposed": "any", "if_style": "any" }
    }"##;
    let slots = parse_slots_json(rich).expect("parse rich slots");
    let sa = &slots["a"];
    assert_eq!(sa.min, Some(1));
    assert_eq!(sa.max, Some(3));
    assert_eq!(sa.in_values, vec!["x", "y"]);
    assert_eq!(sa.not_in_values, vec!["z"]);
    assert_eq!(sa.regex.as_deref(), Some("^[xy]$"));
    assert_eq!(sa.ty.as_deref(), Some("int"));
    assert_eq!(sa.type_mode, TypeMatchMode::Subtype);
    assert_eq!(sa.has_annot, vec!["@pure"]);
    assert_eq!(sa.lacks_annot, vec!["@inline"]);
    assert_eq!(sa.pure, Some(true));
    assert_eq!(sa.primed, Some(false));
    assert_eq!(sa.has_payload, Some(true));
    assert_eq!(sa.dot_exposed, Some(DotExposedFilter::True));
    assert_eq!(sa.if_style, Some(IfStyleFilter::Block));
    assert_eq!(slots["b"].dot_exposed, Some(DotExposedFilter::False));
    assert_eq!(slots["b"].if_style, Some(IfStyleFilter::ThenElse));
    assert_eq!(slots["c"].dot_exposed, Some(DotExposedFilter::Any));
    assert_eq!(slots["c"].if_style, Some(IfStyleFilter::Any));

    for bad_slots in [
        "{bad",
        "[]",
        r##"{"$a": 1}"##,
        r##"{"$a": {"kind": "bogus"}}"##,
        r##"{"$a": {"type_mode": "bogus"}}"##,
        r##"{"$a": {"dot_exposed": 123}}"##,
        r##"{"$a": {"if_style": "bogus"}}"##,
    ] {
        assert!(
            parse_slots_json(bad_slots).is_err(),
            "expected slot error for {bad_slots}"
        );
    }

    let all_where = r##"[
        {"same_symbol": ["$a", "$b"]},
        {"not_same_symbol": ["$a", "$b"]},
        {"same_ast": ["$a", "$b"]},
        {"not_same_ast": ["$a", "$b"]},
        {"same_def": ["$a", "$b"]},
        {"not_same_def": ["$a", "$b"]},
        {"same_type": ["$a", "$b"]},
        {"not_same_type": ["$a", "$b"]},
        {"subtype": ["$a", "$b"]},
        {"disjoint_type": ["$a", "$b"]},
        {"overlaps_type": ["$a", "$b"]},
        {"in_scope_of": ["$a", "$b"]}
    ]"##;
    let preds = parse_where_json(all_where).expect("parse all 12 where preds");
    assert_eq!(preds.len(), 12);
    assert!(matches!(preds[0], WherePred::SameSymbol(_, _)));
    assert!(matches!(preds[11], WherePred::InScopeOf(_, _)));

    for bad_where in [
        "[bad",
        "{}",
        "[1]",
        r##"[{"same_symbol": ["$a"]}]"##,
        r##"[{"same_symbol": ["$a", 2]}]"##,
        r##"[{"unknown_pred": ["$a", "$b"]}]"##,
    ] {
        assert!(
            parse_where_json(bad_where).is_err(),
            "expected where error for {bad_where}"
        );
    }
}

#[test]
fn lsp_mcp_and_cli_error_and_overlay_paths() {
    let dir = tmp_dir("err-paths");
    let f = dir.join("e.zed");
    fs::write(&f, "f(x: int) -> int = x + 1;\n").expect("write e.zed");

    // LSP parse error (missing/null params) & non-file URI overlay fallback
    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);
    let bad_req = r##"{"jsonrpc":"2.0","id":10,"method":"zed/astSearch","params":null}"##;
    let bad_resp: Value =
        serde_json::from_str(&srv.handle_message(bad_req).expect("resp")).expect("json");
    assert_eq!(bad_resp["error"]["code"].as_i64(), Some(-32602));

    let raw_open = format!(
        r##"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"zed","version":1,"text":"g(x: int) -> int = x * 2;\n"}}}}}}"##,
        f.display()
    );
    assert!(srv.handle_message(&raw_open).is_none());
    let q_raw = format!(
        r##"{{"jsonrpc":"2.0","id":11,"method":"zed/astSearch","params":{{"pattern":"$a * $b","file":"{}"}}}}"##,
        f.display()
    );
    let r_raw: Value =
        serde_json::from_str(&srv.handle_message(&q_raw).expect("resp")).expect("json");
    assert_eq!(r_raw["result"]["total_matches"].as_u64(), Some(1));

    // MCP file+content sync and invalid pattern error
    let reqs = vec![
        r##"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"##.to_owned(),
        format!(
            r##"{{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{{"name":"lsp_ast_match","arguments":{{"file":"{}","content":"h(x: int) -> int = x - 7;\n","pattern":"$a - $b"}}}}}}"##,
            f.display()
        ),
        r##"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"lsp_ast_match","arguments":{"pattern":"$x + $x"}}}"##.to_owned(),
    ];
    let resps = run_mcp(&reqs, Some(&dir));
    assert_eq!(resps.len(), 3);
    let sync_txt = resps[1]["result"]["content"][0]["text"]
        .as_str()
        .expect("sync text");
    let sync_v: Value = serde_json::from_str(sync_txt).expect("sync json");
    assert_eq!(sync_v["total_matches"].as_u64(), Some(1));
    assert_eq!(resps[2]["result"]["isError"].as_bool(), Some(true));

    // CLI error paths: bad type-mode, bad slots-json, bad where-json, invalid pattern
    let mk_opts =
        |pat: &str, tm: &str, slots: Option<&str>, wh: Option<&str>| AstMatchQueryOptions {
            ast_match: Some(pat.to_owned()),
            sig_match: None,
            kind: "auto".to_owned(),
            slots_json: slots.map(str::to_owned),
            where_json: wh.map(str::to_owned),
            root: None,
            globs: Vec::new(),
            max_matches: 10,
            include_types: false,
            include_defs: false,
            exported_only: false,
            type_mode: tm.to_owned(),
        };
    for (pat, tm, slots, wh) in [
        ("$a", "bogus", None, None),
        ("$a", "structural", Some("{bad"), None),
        ("$a", "structural", None, Some("[bad")),
        ("$x + $x", "structural", None, None),
    ] {
        assert!(
            cmd_ast_match_query(
                mk_opts(pat, tm, slots, wh),
                Some(f.clone()),
                false,
                false,
                true,
                true
            )
            .is_err()
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
