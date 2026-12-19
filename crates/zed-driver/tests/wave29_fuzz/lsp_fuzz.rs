//! Adversarial incremental edit & protocol fuzzer for `zedc lsp` (`LspServer`):
//! - Seeded incremental `didOpen` / `didChange` / `didSave` / `didClose` sequences
//!   covering single-line, multi-line, CRLF, multi-change batch, and full-sync edits;
//! - UTF-8 & UTF-16 boundary torture (2-byte, 3-byte, 4-byte emoji surrogate pairs,
//!   mid-surrogate columns, out-of-bounds lines/cols, reversed ranges);
//! - Interleaved `hover`, pull/push `diagnostics`, `completion`, `definition`,
//!   `semanticTokens/full`, `formatting`, `onTypeFormatting`, and `zed/reflowComment`;
//! - Malformed JSON-RPC payloads and post-`shutdown` fail-closed enforcement;
//! - Byte-identical determinism across independent `LspServer` instances.

#![forbid(unsafe_code)]

use zed_syntax::SyntaxMode;
use zedc::LspServer;

use super::prng::{MASTER_SEED, Rng, TestRes, json_escape};

const DOC_URI: &str = "file:///wave29_lsp_ws/fuzz_edit.zed";

fn initial_utf8_zed_doc() -> &'static str {
    concat!(
        "/// UTF-8 comment: café π 中 → 🦀 🚀\n",
        "calc(a: int, b: int) -> int = a + b;\n",
        "\n",
        "struct Pair {\n",
        "    left: int,\n",
        "    right: int,\n",
        "}\n",
        "\n",
        "/// Emoji doc: 🚀 𝄞 end\n",
        "Pair.total() -> int = this.left + this.right;\n",
        "\n",
        "main() -> int = {\n",
        "    p = Pair(left: 10, right: 32);\n",
        "    calc(p.total(), 0)\n",
        "};\n",
    )
}

fn msg_did_open(uri: &str, text: &str) -> String {
    format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"zed","version":1,"text":"{}"}}}}}}"#,
        json_escape(uri),
        json_escape(text)
    )
}

fn msg_did_change_range(
    uri: &str,
    ver: usize,
    sl: usize,
    sc: usize,
    el: usize,
    ec: usize,
    text: &str,
) -> String {
    format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{}","version":{ver}}},"contentChanges":[{{"range":{{"start":{{"line":{sl},"character":{sc}}},"end":{{"line":{el},"character":{ec}}}}},"text":"{}"}}]}}}}"#,
        json_escape(uri),
        json_escape(text)
    )
}

fn msg_did_change_full(uri: &str, ver: usize, text: &str) -> String {
    format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{}","version":{ver}}},"contentChanges":[{{"text":"{}"}}]}}}}"#,
        json_escape(uri),
        json_escape(text)
    )
}

fn msg_pos_req(id: usize, method: &str, uri: &str, line: usize, ch: usize) -> String {
    format!(
        r#"{{"jsonrpc":"2.0","id":{id},"method":"{method}","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":{line},"character":{ch}}}}}}}"#,
        json_escape(uri)
    )
}

fn msg_doc_req(id: usize, method: &str, uri: &str) -> String {
    format!(
        r#"{{"jsonrpc":"2.0","id":{id},"method":"{method}","params":{{"textDocument":{{"uri":"{}"}}}}}}"#,
        json_escape(uri)
    )
}

fn build_seeded_edit_script(rng: &mut Rng, steps: usize) -> Vec<String> {
    let mut script = Vec::with_capacity(steps * 3 + 16);
    script.push(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#.to_owned());
    script.push(r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#.to_owned());
    script.push(msg_did_open(DOC_URI, initial_utf8_zed_doc()));

    let snippets = [
        " ",
        "x",
        " + 1",
        "\n// 🦀 café 中 →\n",
        "\r\n/// CRLF 🚀 doc\r\n",
        "",
        "𝄞",
        "calc(1, 2)",
        "(((",
        "/* unclosed",
        "é",
    ];
    let pos_methods = [
        "textDocument/hover",
        "textDocument/completion",
        "textDocument/definition",
        "zed/reflowComment",
    ];
    let doc_methods = [
        "textDocument/diagnostic",
        "textDocument/semanticTokens/full",
        "textDocument/formatting",
    ];

    let mut req_id = 10usize;
    for step in 0..steps {
        let ver = step + 2;
        if step % 15 == 14 {
            script.push(msg_did_change_full(DOC_URI, ver, initial_utf8_zed_doc()));
        } else if step % 9 == 0 {
            let sl = if rng.chance(1, 3) { 999 } else { rng.range(16) };
            let sc: usize = if rng.chance(1, 2) { 17 } else { 9999 };
            let el = sl.saturating_sub(rng.range(3));
            let ec = sc.saturating_sub(rng.range(5));
            script.push(msg_did_change_range(
                DOC_URI,
                ver,
                sl,
                sc,
                el,
                ec,
                rng.pick(&snippets),
            ));
        } else {
            let sl = rng.range(16);
            let sc = rng.range(40);
            let el = sl + rng.range(2);
            let ec = if el == sl {
                sc + rng.range(6)
            } else {
                rng.range(20)
            };
            script.push(msg_did_change_range(
                DOC_URI,
                ver,
                sl,
                sc,
                el,
                ec,
                rng.pick(&snippets),
            ));
        }

        let pm = rng.pick(&pos_methods);
        let ql = if rng.chance(1, 6) { 500 } else { rng.range(16) };
        let qc = if rng.chance(1, 6) { 500 } else { rng.range(35) };
        script.push(msg_pos_req(req_id, pm, DOC_URI, ql, qc));
        req_id += 1;

        let dm = rng.pick(&doc_methods);
        script.push(msg_doc_req(req_id, dm, DOC_URI));
        req_id += 1;
    }

    script.push(format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{}","version":900}},"contentChanges":[{{"range":{{"start":{{"line":0,"character":4}},"end":{{"line":0,"character":8}}}},"text":"🦀🚀"}},{{"range":{{"start":{{"line":0,"character":5}},"end":{{"line":0,"character":6}}}},"text":"é"}}]}}}}"#,
        json_escape(DOC_URI)
    ));
    script.push(format!(
        r#"{{"jsonrpc":"2.0","id":{req_id},"method":"textDocument/onTypeFormatting","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":0,"character":12}},"ch":" ","options":{{"maxWidth":80}}}}}}"#,
        json_escape(DOC_URI)
    ));
    req_id += 1;
    script.push(format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didSave","params":{{"textDocument":{{"uri":"{}"}},"text":"{}"}}}}"#,
        json_escape(DOC_URI),
        json_escape(initial_utf8_zed_doc())
    ));
    script.push(msg_pos_req(req_id, "textDocument/hover", DOC_URI, 1, 2));
    req_id += 1;
    script.push(msg_pos_req(
        req_id,
        "textDocument/completion",
        DOC_URI,
        13,
        6,
    ));
    script.push(format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didClose","params":{{"textDocument":{{"uri":"{}"}}}}}}"#,
        json_escape(DOC_URI)
    ));
    script
}

fn replay_lsp_script(script: &[String]) -> (Vec<Option<String>>, Vec<Vec<String>>) {
    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    let mut responses = Vec::with_capacity(script.len());
    let mut notifications = Vec::with_capacity(script.len());
    for payload in script {
        responses.push(srv.handle_message(payload));
        notifications.push(srv.drain_notifications());
    }
    (responses, notifications)
}

/// Fuzzes incremental `LspServer` edit sequences, UTF-8/UTF-16 boundaries, and queries.
pub fn fuzz_lsp_incremental_edits_and_utf8() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x33);
    let script = build_seeded_edit_script(&mut rng, 48);

    let (resp1, notif1) = replay_lsp_script(&script);
    let (resp2, notif2) = replay_lsp_script(&script);
    assert_eq!(
        resp1, resp2,
        "LSP responses must be byte-identical across runs"
    );
    assert_eq!(
        notif1, notif2,
        "LSP notifications must be byte-identical across runs"
    );

    let init = resp1[0].as_deref().ok_or("missing initialize response")?;
    assert!(
        init.contains(r#""capabilities""#),
        "bad initialize response: {init}"
    );

    for (idx, maybe_r) in resp1.iter().enumerate() {
        if let Some(r) = maybe_r {
            assert!(
                r.starts_with(r#"{"jsonrpc":"2.0""#) && r.ends_with('}'),
                "LSP response at step {idx} malformed: {r}"
            );
        }
    }
    let total_notifs: usize = notif1.iter().map(Vec::len).sum();
    assert!(
        total_notifs >= 48,
        "expected publishDiagnostics notifications, got {total_notifs}"
    );

    let hover_resp = resp1[resp1.len() - 3]
        .as_deref()
        .ok_or("missing post-didSave hover response")?;
    assert!(
        hover_resp.contains("calc") && !hover_resp.contains(r#""result":null"#),
        "expected hover for `calc` after didSave resync, got: {hover_resp}"
    );
    Ok(())
}

/// Fuzzes malformed LSP JSON-RPC payloads, unknown methods, and post-shutdown fail-closed state.
pub fn fuzz_lsp_malformed_and_shutdown() -> TestRes {
    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    let malformed = [
        "",
        "{",
        "[]",
        "123",
        r#"{"jsonrpc":"2.0","id":1,"method":"unknown/lspMethod"}"#,
        r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/formatting","params":{}}"#,
        r#"{"jsonrpc":"2.0","id":3,"method":"zed/reflowComment","params":{"text":"// hi"}}"#,
        r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///missing.zed"},"position":{"line":999,"character":999}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///ghost.zed"}}}"#,
        r#"{"jsonrpc":"2.0","id":5,"method":"\uD800"}"#,
    ];
    for payload in malformed {
        if let Some(resp) = srv.handle_message(payload) {
            assert!(
                resp.starts_with(r#"{"jsonrpc":"2.0""#) && resp.ends_with('}'),
                "malformed LSP input produced invalid JSON-RPC envelope: {resp}"
            );
        }
    }
    let shut = srv
        .handle_message(r#"{"jsonrpc":"2.0","id":99,"method":"shutdown"}"#)
        .ok_or("shutdown must return a response")?;
    assert!(
        shut.contains(r#""result":null"#),
        "unexpected shutdown response: {shut}"
    );
    let after = srv
        .handle_message(r#"{"jsonrpc":"2.0","id":100,"method":"textDocument/diagnostic"}"#)
        .ok_or("post-shutdown request must return error response")?;
    assert!(
        after.contains(r#""code":-32600"#),
        "post-shutdown request must fail closed with -32600, got: {after}"
    );
    assert!(
        srv.handle_message(r#"{"jsonrpc":"2.0","method":"exit"}"#)
            .is_none(),
        "exit notification must not emit a response"
    );
    Ok(())
}
