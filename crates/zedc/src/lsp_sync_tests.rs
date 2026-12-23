//! Targeted unit tests verifying Rust Oracle LSP & MCP sync with latest Zed syntax,
//! semantics, diagnostics, code actions, completions, AST matching, and `zedpl` policies.

#![forbid(unsafe_code)]

use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use zed_driver::SyntaxMode;
use zed_syntax::CANON_LINE_WIDTH;

use crate::lsp_commands::LspServer;
use crate::lsp_workspace::path_to_file_uri;
use crate::mcp_resources_prompts::{URI_AUTHORING_PROMPT, URI_CLI_REFERENCE, URI_TOOLING_SYNC};
use crate::protocol_commands::serve_mcp_io_with_root;

static SYNC_SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = SYNC_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-sync-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).expect("mkdir");
    d
}

fn run_mcp(lines: &[String], root: Option<&Path>) -> Vec<Value> {
    let input = format!("{}\n", lines.join("\n"));
    let mut out = Vec::new();
    let _ =
        serve_mcp_io_with_root(&mut Cursor::new(input.as_bytes()), &mut out, false, root).unwrap();
    String::from_utf8(out)
        .expect("utf8")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("json"))
        .collect()
}

#[test]
fn mcp_prompts_resources_and_schemas_include_all_latest_sync_rules() {
    let reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"resources/list"}"#.to_owned(),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"resources/read","params":{{"uri":"{URI_AUTHORING_PROMPT}"}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"resources/read","params":{{"uri":"{URI_CLI_REFERENCE}"}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"resources/read","params":{{"uri":"{URI_TOOLING_SYNC}"}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":5,"method":"prompts/list"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":6,"method":"prompts/get","params":{"name":"zed-authoring","arguments":{"section":"11. Latest"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":7,"method":"prompts/get","params":{"name":"zed-engineering"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":8,"method":"prompts/get","params":{"name":"zed-cli","arguments":{"section":"10. Rattle"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":9,"method":"tools/list"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"skill_prompt","arguments":{"full":true}}}"#.to_owned(),
    ];
    let resps = run_mcp(&reqs, None);
    assert_eq!(resps.len(), reqs.len());

    let legacy_brand = concat!("zed", "lang");
    let auth_txt = resps[1]["result"]["contents"][0]["text"].as_str().unwrap();
    let cli_txt = resps[2]["result"]["contents"][0]["text"].as_str().unwrap();
    let sync_txt = resps[3]["result"]["contents"][0]["text"].as_str().unwrap();
    let p_latest = resps[5]["result"]["messages"][0]["content"]["text"]
        .as_str()
        .unwrap();
    let p_eng = resps[6]["result"]["messages"][0]["content"]["text"]
        .as_str()
        .unwrap();
    let p_cli_rattle = resps[7]["result"]["messages"][0]["content"]["text"]
        .as_str()
        .unwrap();
    let skill_json: Value =
        serde_json::from_str(resps[9]["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    let skill_txt = skill_json["content"].as_str().unwrap();
    assert_eq!(
        skill_json["tooling_sync_uri"].as_str(),
        Some(URI_TOOLING_SYNC)
    );

    for (label, doc) in [
        ("authoring", auth_txt),
        ("tooling-sync", sync_txt),
        ("prompt-11", p_latest),
        ("engineering", p_eng),
        ("skill_prompt", skill_txt),
    ] {
        assert!(
            !doc.to_ascii_lowercase().contains(legacy_brand),
            "legacy branding leak in {label}"
        );
        for needle in [
            "x = xs[i] else #outOfBounds -> @sentinel -1",
            "if i < 0 then @sentinel -1 else @sentinel MAX",
            "@sentinel if i < 0 then -1 else MAX",
            "user = users[uid] else #notFound -> #userNotFound",
            "W_SILENT_SENTINEL",
            "W_REDUNDANT_SENTINEL",
            "E_MISPLACED_SENTINEL",
            "s.byte_at(i)",
            "s.char_at(i)",
            "with prop: val",
            "${var:kind}",
            "lsp_ast_match",
            "lsp_range",
            "RP-DAG",
            "proof --audit",
            "zedc cache",
            "opt-audit",
            "packages",
            "zedpl",
        ] {
            assert!(doc.contains(needle), "{label} missing `{needle}`");
        }
    }

    for needle in ["proof --audit", "zedc cache", "opt-audit", "zedpl"] {
        assert!(cli_txt.contains(needle), "cli_ref missing `{needle}`");
        assert!(
            p_cli_rattle.contains(needle),
            "zed-cli section 10 missing `{needle}`"
        );
    }

    let tools = resps[8]["result"]["tools"].as_array().unwrap();
    assert_eq!(tools.len(), 20);
    let ast_tool = tools
        .iter()
        .find(|t| t["name"] == "lsp_ast_match")
        .expect("lsp_ast_match tool");
    let props = ast_tool["inputSchema"]["properties"].as_object().unwrap();
    for key in [
        "pattern",
        "signature",
        "kind",
        "decl_kinds",
        "slots",
        "where",
        "ordered",
        "type_mode",
        "file",
        "content",
        "max_files",
        "offset",
        "pure_only",
        "no_writes",
        "exported_only",
    ] {
        assert!(
            props.contains_key(key),
            "lsp_ast_match missing prop `{key}`"
        );
    }
    assert!(
        ast_tool["description"]
            .as_str()
            .unwrap()
            .contains("with prop: val")
    );
}

#[test]
fn lsp_parses_diagnoses_and_formats_sentinel_disjoint_atom_and_bounded_str_cleanly() {
    let src = concat!(
        "MAX = 99;\n",
        "single_sentinel(xs: [int], i: int) -> int {\n",
        "    x = xs[i] else #outOfBounds -> @sentinel -1;\n",
        "    y = xs[i] else #outOfBounds -> @sentinel (-1);\n",
        "    x + y\n",
        "}\n",
        "double_ended_branch(xs: [int], i: int) -> int {\n",
        "    x = xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else @sentinel MAX;\n",
        "    x\n",
        "}\n",
        "double_ended_wrap(xs: [int], i: int) -> int {\n",
        "    x = xs[i] else #outOfBounds -> @sentinel if i < 0 then -1 else MAX;\n",
        "    x\n",
        "}\n",
        "disjoint_rewrite(users: int ->? int, uid: int) -> int | #userNotFound {\n",
        "    user = users[uid] else #notFound -> #userNotFound;\n",
        "    user\n",
        "}\n",
        "bounded_str_ops(s: Utf8String, i: int, n: int[0..=15]) -> (int, Utf8String, Utf8String) {\n",
        "    b = if i >= 0 && i < s.byte_len { s.byte_at(i) } else { 0 };\n",
        "    c = if i >= 0 && i < s.len { s.char_at(i) } else { \"\" };\n",
        "    h = \"0123456789abcdef\".char_at(n);\n",
        "    (b, c, h)\n",
        "}\n",
    );
    let uri = "file:///lsp_sync_clean.zed";
    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);
    let open = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","languageId":"zed","version":1,"text":{}}}}}}}"#,
        serde_json::to_string(src).unwrap()
    );
    assert!(srv.handle_message(&open).is_none());
    let notifs = srv.drain_notifications();
    assert_eq!(notifs.len(), 1);
    let pub_diag: Value = serde_json::from_str(&notifs[0]).unwrap();
    let diags = pub_diag["params"]["diagnostics"].as_array().unwrap();
    assert!(
        diags.is_empty(),
        "expected 0 diagnostics (no false positives), got: {diags:?}"
    );

    let pull: Value = serde_json::from_str(
        &srv.handle_message(&format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/diagnostic","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
        ))
        .unwrap(),
    )
    .unwrap();
    assert_eq!(pull["result"]["items"].as_array().unwrap().len(), 0);

    let fmt: Value = serde_json::from_str(
        &srv.handle_message(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/formatting","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
        ))
        .unwrap(),
    )
    .unwrap();
    assert!(fmt["result"].is_array(), "formatting failed: {fmt}");

    let sem: Value = serde_json::from_str(
        &srv.handle_message(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/semanticTokens/full","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
        ))
        .unwrap(),
    )
    .unwrap();
    assert!(!sem["result"]["data"].as_array().unwrap().is_empty());
}

#[test]
fn lsp_sentinel_negative_controls_code_actions_and_trigger_completions() {
    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);
    let init: Value = serde_json::from_str(
        &srv.handle_message(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#)
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        init["result"]["capabilities"]["codeActionProvider"].as_bool(),
        Some(true)
    );
    assert_eq!(
        init["result"]["capabilities"]["completionProvider"]["triggerCharacters"],
        serde_json::json!([".", "?", ":", "@", "#"])
    );

    let bad_src = concat!(
        "silent_else(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> -1;\n",
        "silent_match(xs: [int], i: int) -> int = match xs[i] { #outOfBounds -> -1, v -> v };\n",
        "redundant_sent(users: int ->? int, uid: int) -> int | #userNotFound = users[uid] else #notFound -> @sentinel #userNotFound;\n",
        "misplaced_sent() -> int { x = @sentinel 42; x }\n",
    );
    let uri = "file:///lsp_sync_neg.zed";
    let open = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","languageId":"zed","version":1,"text":{}}}}}}}"#,
        serde_json::to_string(bad_src).unwrap()
    );
    assert!(srv.handle_message(&open).is_none());
    let notifs = srv.drain_notifications();
    let pub_diag: Value = serde_json::from_str(&notifs[0]).unwrap();
    let items = pub_diag["params"]["diagnostics"].as_array().unwrap();
    let codes: Vec<&str> = items.iter().filter_map(|d| d["code"].as_str()).collect();
    assert_eq!(
        codes.iter().filter(|&&c| c == "W_SILENT_SENTINEL").count(),
        2,
        "expected 2 W_SILENT_SENTINEL diagnostics, got: {codes:?}"
    );
    assert!(codes.contains(&"W_REDUNDANT_SENTINEL"), "codes={codes:?}");
    assert!(codes.contains(&"E_MISPLACED_SENTINEL"), "codes={codes:?}");

    // textDocument/codeAction returns @sentinel + disjoint atom + removal quick-fixes
    let ca: Value = serde_json::from_str(
        &srv.handle_message(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/codeAction","params":{{"textDocument":{{"uri":"{uri}"}},"range":{{"start":{{"line":0,"character":0}},"end":{{"line":4,"character":0}}}}}}}}"#
        ))
        .unwrap(),
    )
    .unwrap();
    let ca_str = ca.to_string();
    assert!(
        ca_str.contains("@sentinel"),
        "missing @sentinel fix: {ca_str}"
    );
    assert!(
        ca_str.contains("#invalidIndex") || ca_str.contains("#domainErr"),
        "missing disjoint atom fix: {ca_str}"
    );
    assert!(
        ca_str.contains("remove redundant") && ca_str.contains("remove misplaced"),
        "missing removal fixes: {ca_str}"
    );

    // Trigger-aware completions for @, ::, *., and #
    let comp_uri = "file:///lsp_sync_comp.zed";
    let comp_src = "@se\ns::\nxs*.\n#out\n";
    let open_c = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{comp_uri}","languageId":"zed","version":1,"text":{}}}}}}}"#,
        serde_json::to_string(comp_src).unwrap()
    );
    assert!(srv.handle_message(&open_c).is_none());
    let _ = srv.drain_notifications();

    for (id, line, ch, expected) in [
        (3, 0, 3, "sentinel"),
        (4, 1, 3, "shape"),
        (5, 2, 4, "push"),
        (6, 3, 4, "outOfBounds"),
    ] {
        let resp = srv
            .handle_message(&format!(
                r#"{{"jsonrpc":"2.0","id":{id},"method":"textDocument/completion","params":{{"textDocument":{{"uri":"{comp_uri}"}},"position":{{"line":{line},"character":{ch}}}}}}}"#
            ))
            .unwrap();
        assert!(
            resp.contains(&format!("\"label\":\"{expected}\"")),
            "line={line} ch={ch} missing `{expected}` in {resp}"
        );
    }
}

#[test]
fn lsp_and_mcp_ast_match_sentinel_disjoint_with_prop_and_var_kind_zero_conflicts() {
    let dir = tmp_dir("ast_sync");
    let zed_file = dir.join("sync_cases.zed");
    let src = concat!(
        "MAX = 99;\n",
        "s1(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> @sentinel -1;\n",
        "s2(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else @sentinel MAX;\n",
        "s3(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> @sentinel if i < 0 then -1 else MAX;\n",
        "u1(users: int ->? int, uid: int) -> int | #userNotFound = users[uid] else #notFound -> #userNotFound;\n",
        "b1(s: Utf8String, i: int) -> int = if i >= 0 && i < s.byte_len { s.byte_at(i) } else { 0 };\n",
        "t1() -> int { n: int = 42; n }\n",
    );
    fs::write(&zed_file, src).unwrap();

    let shell_file = dir.join("shell_pipe.zed");
    fs::write(
        &shell_file,
        "run() -> Utf8String = `grep`[\"-n\", \"foo\"] with cwd: \"/tmp\" | `wc`[\"-l\"];\n",
    )
    .unwrap();

    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);
    let root_uri = path_to_file_uri(&dir);
    let init_req = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"rootUri":"{root_uri}"}}}}"#
    );
    assert!(srv.handle_message(&init_req).is_some());

    // 1. Single & double-ended @sentinel patterns match cleanly with exact JSON span map
    for (id, pat, want_cnt) in [
        (2, "$e else #outOfBounds -> @sentinel $v", 2u64),
        (
            3,
            "$e else #outOfBounds -> if $c then @sentinel $lo else @sentinel $hi",
            1,
        ),
        (
            4,
            "$e else #outOfBounds -> @sentinel if $c then $lo else $hi",
            1,
        ),
    ] {
        let q = format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"zed/astSearch","params":{{"pattern":{},"file":{}}}}}"#,
            serde_json::to_string(pat).unwrap(),
            serde_json::to_string(zed_file.to_str().unwrap()).unwrap(),
        );
        let r: Value = serde_json::from_str(&srv.handle_message(&q).unwrap()).unwrap();
        assert_eq!(
            r["result"]["total_matches"].as_u64(),
            Some(want_cnt),
            "pat={pat} resp={r}"
        );
    }

    // 2. Disjoint domain-atom rewrite (`${dom:atom}` + `disjoint_type`) matches u1 only
    let q_disjoint = format!(
        r#"{{"jsonrpc":"2.0","id":5,"method":"zed/astSearch","params":{{"pattern":"$e else #notFound -> ${{dom:atom}}","where":[{{"disjoint_type":["$dom","$e"]}}],"file":{}}}}}"#,
        serde_json::to_string(zed_file.to_str().unwrap()).unwrap(),
    );
    let r_disjoint: Value =
        serde_json::from_str(&srv.handle_message(&q_disjoint).unwrap()).unwrap();
    assert_eq!(r_disjoint["result"]["total_matches"].as_u64(), Some(1));
    assert_eq!(
        r_disjoint["result"]["matches"][0]["$dom"]["span"].as_str(),
        Some("#userNotFound")
    );

    // 3. Typed binding bare `$x: int = $v;` has ZERO conflict with `:` slot-kind syntax
    let q_bind = format!(
        r#"{{"jsonrpc":"2.0","id":6,"method":"zed/astSearch","params":{{"pattern":"$x: int = $v;","kind":"stmt","file":{}}}}}"#,
        serde_json::to_string(zed_file.to_str().unwrap()).unwrap(),
    );
    let r_bind: Value = serde_json::from_str(&srv.handle_message(&q_bind).unwrap()).unwrap();
    assert_eq!(r_bind["result"]["total_matches"].as_u64(), Some(1));
    assert_eq!(
        r_bind["result"]["matches"][0]["$match"]["span"].as_str(),
        Some("n: int = 42;")
    );
    assert_eq!(
        r_bind["result"]["matches"][0]["$v"]["span"].as_str(),
        Some("42")
    );

    // 3b. Bounded `byte_at` query with type-constrained `$recv`
    let q_byte = format!(
        r#"{{"jsonrpc":"2.0","id":7,"method":"zed/astSearch","params":{{"pattern":"$recv.byte_at($idx)","slots":{{"$recv":{{"type":"Utf8String"}}}},"include_types":true,"file":{}}}}}"#,
        serde_json::to_string(zed_file.to_str().unwrap()).unwrap(),
    );
    let r_byte: Value = serde_json::from_str(&srv.handle_message(&q_byte).unwrap()).unwrap();
    assert_eq!(r_byte["result"]["total_matches"].as_u64(), Some(1));
    assert_eq!(
        r_byte["result"]["matches"][0]["$recv"]["span"].as_str(),
        Some("s")
    );
    assert_eq!(
        r_byte["result"]["matches"][0]["$idx"]["span"].as_str(),
        Some("i")
    );

    // 3c. Negative controls for AST match pattern errors
    for (bad_pat, code) in [
        ("$x + $x", "E_PAT_DUPLICATE_SYMBOL"),
        ("$match + 1", "E_PAT_RESERVED_SYMBOL"),
        ("$x?", "E_PAT_UNBRACED_MODIFIER"),
        ("${x:bogus}", "E_PAT_KIND_MISMATCH"),
    ] {
        let q_err = format!(
            r#"{{"jsonrpc":"2.0","id":8,"method":"zed/astSearch","params":{{"pattern":{}}}}}"#,
            serde_json::to_string(bad_pat).unwrap(),
        );
        let r_err: Value = serde_json::from_str(&srv.handle_message(&q_err).unwrap()).unwrap();
        assert_eq!(r_err["error"]["code"].as_i64(), Some(-32602));
        assert!(
            r_err["error"]["message"].as_str().unwrap().contains(code),
            "pat={bad_pat} expected {code}, got {r_err}"
        );
    }

    // 4. `with prop: val` pipe syntax via MCP `lsp_ast_match`: BOTH `${opt:with_opt}: $val` AND bare `$prop: $val`
    let sh_path = shell_file.to_str().unwrap();
    let mcp_reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#.to_owned(),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{{"name":"lsp_ast_match","arguments":{{"pattern":"`${{cmd:cmd}}`[$...args] with ${{opt:with_opt}}: $val | $next","files":[{}]}}}}}}"#,
            serde_json::to_string(sh_path).unwrap(),
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{{"name":"lsp_ast_match","arguments":{{"pattern":"`${{cmd:cmd}}`[$...args] with $prop: $val | $next","files":[{}]}}}}}}"#,
            serde_json::to_string(sh_path).unwrap(),
        ),
    ];
    let mcp_resps = run_mcp(&mcp_reqs, Some(&dir));
    for (idx, opt_key) in [(1usize, "$opt"), (2usize, "$prop")] {
        assert_eq!(mcp_resps[idx]["result"]["isError"].as_bool(), Some(false));
        let payload: Value = serde_json::from_str(
            mcp_resps[idx]["result"]["content"][0]["text"]
                .as_str()
                .unwrap(),
        )
        .unwrap();
        assert_eq!(payload["total_matches"].as_u64(), Some(1));
        let hit = &payload["matches"][0];
        assert_eq!(hit["$cmd"]["span"].as_str(), Some("grep"));
        assert_eq!(hit[opt_key]["span"].as_str(), Some("cwd"));
        assert_eq!(hit["$val"]["span"].as_str(), Some("\"/tmp\""));
        assert!(hit["$match"]["lsp_range"]["start"]["line"].is_u64());
        assert!(hit["$match"]["char_offset"].is_u64());
        assert!(hit["$match"]["byte_offset"].is_u64());
    }

    let _ = fs::remove_dir_all(&dir);
}
