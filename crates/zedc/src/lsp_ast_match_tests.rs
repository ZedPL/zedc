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
