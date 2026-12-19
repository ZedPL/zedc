//! Adversarial JSON-RPC 2.0 protocol fuzzer for `zedc mcp`:
//! - Malformed frames, truncated/nested/non-object JSON, notifications vs requests,
//!   unknown methods, and path traversal confinement;
//! - All 19 MCP tools (`dev`, `explain`, `skills`, `ports`, `cover`, `patch_apply`,
//!   `skill_prompt`, plus all 12 `lsp_*` tools) with valid, edge, and adversarial args;
//! - All MCP resources (`zed://prompt/authoring`, `zed://docs/cli-reference`,
//!   `zed://grammar/full`, `syntax`, `lexical`, `notation`, `zed://skills/index`,
//!   and every `zed://skills/<topic>`) plus unknown URI rejection;
//! - All 5 MCP prompts (`zed-authoring`, `zed-engineering`, `zed-cli`, `zed-grammar`,
//!   `zed-skill`) plus invalid/unknown prompt rejection;
//! - Determinism verification across independent sessions.

#![forbid(unsafe_code)]

use std::io::Cursor;
use std::path::Path;

use zed_driver::{EMBEDDED_SKILLS, hash_source_hex};
use zedc::serve_mcp_io_with_root;

use super::prng::{MASTER_SEED, Rng, TempDirGuard, TestRes, json_escape};

/// Exact canonical list of all 19 MCP tools exposed by `zedc mcp`.
pub const ALL_19_TOOLS: [&str; 19] = [
    "dev",
    "explain",
    "skills",
    "ports",
    "cover",
    "patch_apply",
    "skill_prompt",
    "lsp_diagnostics",
    "lsp_hover",
    "lsp_definition",
    "lsp_references",
    "lsp_document_symbols",
    "lsp_workspace_symbols",
    "lsp_completions",
    "lsp_inlay_hints",
    "lsp_code_actions",
    "lsp_rename_preview",
    "lsp_format",
    "lsp_semantic_tokens",
];

/// Exact canonical list of all 5 MCP prompts exposed by `zedc mcp`.
pub const ALL_5_PROMPTS: [&str; 5] = [
    "zed-authoring",
    "zed-engineering",
    "zed-cli",
    "zed-grammar",
    "zed-skill",
];

/// Core static MCP resource URIs (plus dynamic `zed://skills/<topic>`).
pub const CORE_RESOURCE_URIS: [&str; 7] = [
    "zed://prompt/authoring",
    "zed://docs/cli-reference",
    "zed://grammar/full",
    "zed://grammar/syntax",
    "zed://grammar/lexical",
    "zed://grammar/notation",
    "zed://skills/index",
];

/// Runs a batch of JSON-RPC lines through `serve_mcp_io_with_root` and returns response lines.
pub fn run_mcp_batch(
    lines: &[String],
    root: Option<&Path>,
) -> Result<Vec<String>, Box<dyn std::error::Error>> {
    let input = format!("{}\n", lines.join("\n"));
    let mut out = Vec::new();
    let mut reader = Cursor::new(input.as_bytes());
    let _handled = serve_mcp_io_with_root(&mut reader, &mut out, false, root)?;
    let text = String::from_utf8(out)?;
    Ok(text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(str::to_owned)
        .collect())
}

fn sample_zed_source() -> &'static str {
    concat!(
        "/// Adds two integers.\n",
        "add_vals(a: int, b: int) -> int = a + b;\n\n",
        "struct Point {\n",
        "    x: int,\n",
        "    y: int,\n",
        "}\n\n",
        "Point.sum() -> int = this.x + this.y;\n\n",
        "main() -> int = {\n",
        "    p = Point(x: 20, y: 22);\n",
        "    add_vals(p.sum(), 0)\n",
        "};\n",
    )
}

fn build_malformed_frames(rng: &mut Rng) -> Vec<String> {
    let mut frames = vec![
        "{".to_owned(),
        "}".to_owned(),
        "null".to_owned(),
        "42".to_owned(),
        "true".to_owned(),
        "[]".to_owned(),
        r#""just a string""#.to_owned(),
        r#"{"jsonrpc":"2.0","id":1,"method":"ping""#.to_owned(),
        r#"{"jsonrpc":"2.0","id":2,"method":"\uD800"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":3,"method":"\uDC00"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":4,"method":"\u123"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":5,"method":"\x41"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":6,"method":"unknown/method"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":"str-id-7","method":"does/not/exist","params":{"a":[1,2,3]}}"#
            .to_owned(),
        format!(
            r#"{{"jsonrpc":"2.0","id":8,"method":"ping","params":{}{}}}"#,
            "[".repeat(120),
            "]".repeat(120)
        ),
        r#"{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"nonexistent_tool_w29","arguments":{}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"dev","arguments":{"file":"../../../etc/passwd"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"lsp_diagnostics","arguments":{"file":"../../etc/hosts"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":12,"method":"resources/read","params":{}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":13,"method":"prompts/get","params":{}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":14,"method":"tools/call","params":{}}"#.to_owned(),
    ];
    let atoms = [
        "{",
        "}",
        "[",
        "]",
        ":",
        ",",
        "\"a\"",
        "\"\\uD83D\\uDE00\"",
        "null",
        "true",
        "false",
        "-0",
        "1e999",
        "\\\"",
        " ",
    ];
    for i in 0..48 {
        let len = 3 + rng.range(18);
        let mut s = String::new();
        for _ in 0..len {
            s.push_str(rng.pick(&atoms));
        }
        if i % 4 == 0 {
            s = format!(
                r#"{{"jsonrpc":"2.0","id":{},"method":"{}"}}"#,
                100 + i,
                json_escape(&s)
            );
        }
        frames.push(s);
    }
    frames
}

/// Fuzzes malformed JSON-RPC 2.0 frames, notifications, unknown methods, and path confinement.
pub fn fuzz_mcp_malformed_and_confinement() -> TestRes {
    let ws = TempDirGuard::new("mcp_malformed")?;
    let mut rng = Rng::new(MASTER_SEED ^ 0x11);
    let mut batch = vec![
        r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":1}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":"ping-1","method":"ping"}"#.to_owned(),
    ];
    let malformed = build_malformed_frames(&mut rng);
    batch.extend(malformed);

    let r1 = run_mcp_batch(&batch, Some(ws.path()))?;
    let r2 = run_mcp_batch(&batch, Some(ws.path()))?;
    assert_eq!(
        r1, r2,
        "malformed MCP batch must be byte-identical across runs"
    );
    // Two notifications produce 0 responses; every other line produces 1 response.
    assert_eq!(r1.len(), batch.len() - 2);
    assert!(r1[0].contains(r#""protocolVersion":"2024-11-05""#));
    assert!(r1[1].contains(r#""id":"ping-1""#) && r1[1].contains(r#""result":{}"#));
    // Every response must be valid JSON-RPC 2.0 envelope.
    for (idx, line) in r1.iter().enumerate() {
        assert!(
            line.starts_with(r#"{"jsonrpc":"2.0""#) && line.ends_with('}'),
            "response {idx} is not a JSON-RPC 2.0 object: {line}"
        );
    }
    // Path traversal calls must fail closed with isError:true.
    let dev_trav = r1
        .iter()
        .find(|l| l.contains(r#""id":10,"#))
        .ok_or("missing id 10")?;
    assert!(
        dev_trav.contains(r#""isError":true"#),
        "dev traversal must fail closed: {dev_trav}"
    );
    let lsp_trav = r1
        .iter()
        .find(|l| l.contains(r#""id":11,"#))
        .ok_or("missing id 11")?;
    assert!(
        lsp_trav.contains(r#""isError":true"#),
        "lsp traversal must fail closed: {lsp_trav}"
    );
    Ok(())
}

/// Fuzzes all MCP resources (core + all embedded skills) and unknown/adversarial URIs.
pub fn fuzz_mcp_resources_and_unknown_uris() -> TestRes {
    let ws = TempDirGuard::new("mcp_resources")?;
    let mut reqs = vec![r#"{"jsonrpc":"2.0","id":1,"method":"resources/list"}"#.to_owned()];
    let mut id = 2usize;
    for uri in CORE_RESOURCE_URIS {
        reqs.push(format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"resources/read","params":{{"uri":"{uri}"}}}}"#
        ));
        id += 1;
    }
    for topic in EMBEDDED_SKILLS {
        reqs.push(format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"resources/read","params":{{"uri":"zed://skills/{}"}}}}"#,
            topic.id
        ));
        id += 1;
    }
    let bad_uris = [
        "",
        "zed://unknown/resource",
        "zed://docs/nonexistent",
        "zed://grammar/unknown",
        "zed://prompt/missing",
        "zed://skills/",
        "zed://skills/does-not-exist-w29",
        "file:///etc/passwd",
        "http://example.com/evil",
        "zed://../../etc/passwd",
    ];
    let bad_start = id;
    for bad in bad_uris {
        reqs.push(format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"resources/read","params":{{"uri":"{}"}}}}"#,
            json_escape(bad)
        ));
        id += 1;
    }

    let r1 = run_mcp_batch(&reqs, Some(ws.path()))?;
    let r2 = run_mcp_batch(&reqs, Some(ws.path()))?;
    assert_eq!(
        r1, r2,
        "resources/list + resources/read must be deterministic"
    );
    assert_eq!(r1.len(), reqs.len());

    // Verify resources/list advertises all core URIs and every embedded skill URI.
    for uri in CORE_RESOURCE_URIS {
        assert!(r1[0].contains(uri), "resources/list missing {uri}");
    }
    for topic in EMBEDDED_SKILLS {
        let u = format!("zed://skills/{}", topic.id);
        assert!(r1[0].contains(&u), "resources/list missing {u}");
    }

    // Verify core resource payloads are non-empty and carry expected anchors.
    assert!(r1[1].contains(r#""uri":"zed://prompt/authoring""#));
    assert!(r1[2].contains(r#""uri":"zed://docs/cli-reference""#) && r1[2].contains("zedc run"));
    assert!(r1[3].contains(r#""uri":"zed://grammar/full""#) && r1[3].contains("syntax.peg"));
    assert!(r1[4].contains(r#""uri":"zed://grammar/syntax""#));
    assert!(r1[5].contains(r#""uri":"zed://grammar/lexical""#));
    assert!(r1[6].contains(r#""uri":"zed://grammar/notation""#));
    assert!(r1[7].contains(r#""uri":"zed://skills/index""#));

    // Verify every unknown/adversarial URI returns JSON-RPC -32002 error.
    for offset in 0..bad_uris.len() {
        let resp = &r1[bad_start - 1 + offset];
        assert!(
            resp.contains(r#""code":-32002"#),
            "bad URI `{}` must fail with -32002, got: {resp}",
            bad_uris[offset]
        );
    }
    Ok(())
}

/// Fuzzes all 5 MCP prompts (`zed-authoring`, `zed-engineering`, `zed-cli`, `zed-grammar`,
/// `zed-skill`) plus invalid/unknown prompt arguments.
pub fn fuzz_mcp_all_5_prompts() -> TestRes {
    let ws = TempDirGuard::new("mcp_prompts")?;
    let first_skill = EMBEDDED_SKILLS.first().ok_or("no embedded skills")?.id;
    let reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"prompts/list"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":2,"method":"prompts/get","params":{"name":"zed-authoring"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":3,"method":"prompts/get","params":{"name":"zed-authoring","arguments":{"section":"Durable"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":4,"method":"prompts/get","params":{"name":"zed-authoring","arguments":{"focus":"Durable"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":5,"method":"prompts/get","params":{"name":"zed-engineering"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":6,"method":"prompts/get","params":{"name":"zed-cli"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":7,"method":"prompts/get","params":{"name":"zed-cli","arguments":{"section":"Global"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":8,"method":"prompts/get","params":{"name":"zed-grammar"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":9,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"syntax"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":10,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"lexical"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":11,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"notation"}}}"#.to_owned(),
        format!(
            r#"{{"jsonrpc":"2.0","id":12,"method":"prompts/get","params":{{"name":"zed-skill","arguments":{{"topic":"{first_skill}"}}}}}}"#
        ),
        // Negative / adversarial prompt requests -> -32602.
        r#"{"jsonrpc":"2.0","id":13,"method":"prompts/get","params":{"name":"zed-authoring","arguments":{"section":"no-such-section-w29"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":14,"method":"prompts/get","params":{"name":"zed-cli","arguments":{"section":"no-such-cli-section-w29"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":15,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"bogus"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":16,"method":"prompts/get","params":{"name":"zed-skill"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":17,"method":"prompts/get","params":{"name":"zed-skill","arguments":{"topic":"unknown-skill-w29"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":18,"method":"prompts/get","params":{"name":"nonexistent-prompt-w29"}}"#.to_owned(),
    ];
    let r1 = run_mcp_batch(&reqs, Some(ws.path()))?;
    let r2 = run_mcp_batch(&reqs, Some(ws.path()))?;
    assert_eq!(r1, r2, "prompts/list + prompts/get must be deterministic");
    assert_eq!(r1.len(), reqs.len());

    for pname in ALL_5_PROMPTS {
        assert!(
            r1[0].contains(&format!(r#""name":"{pname}""#)),
            "prompts/list missing {pname}"
        );
    }
    for (ok_idx, line) in r1.iter().enumerate().take(12).skip(1) {
        assert!(
            line.contains(r#""messages":[{"role":"user""#),
            "prompt call {} should succeed: {line}",
            ok_idx + 1,
        );
    }
    for (err_idx, line) in r1.iter().enumerate().take(18).skip(12) {
        assert!(
            line.contains(r#""code":-32602"#),
            "adversarial prompt call {} must return -32602: {line}",
            err_idx + 1,
        );
    }
    Ok(())
}

fn build_all_19_tool_calls(rel_file: &str, expect_hash: &str) -> Vec<String> {
    let f = json_escape(rel_file);
    vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"tools/list"}"#.to_owned(),
        // 7 Core tools
        format!(r#"{{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{{"name":"dev","arguments":{{"file":"{f}"}}}}}}"#),
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"explain","arguments":{"code":"list"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"skills","arguments":{}}}"#.to_owned(),
        format!(r#"{{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{{"name":"ports","arguments":{{"file":"{f}"}}}}}}"#),
        format!(r#"{{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{{"name":"cover","arguments":{{"file":"{f}"}}}}}}"#),
        r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"skill_prompt","arguments":{"full":false}}}"#.to_owned(),
        // 12 LSP tools
        format!(r#"{{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{{"name":"lsp_diagnostics","arguments":{{"file":"{f}"}}}}}}"#),
        format!(r#"{{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{{"name":"lsp_hover","arguments":{{"file":"{f}","line":1,"character":2}}}}}}"#),
        format!(r#"{{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{{"name":"lsp_definition","arguments":{{"file":"{f}","line":11,"character":6}}}}}}"#),
        format!(r#"{{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{{"name":"lsp_references","arguments":{{"file":"{f}","line":1,"character":2,"include_declaration":true}}}}}}"#),
        format!(r#"{{"jsonrpc":"2.0","id":12,"method":"tools/call","params":{{"name":"lsp_document_symbols","arguments":{{"file":"{f}"}}}}}}"#),
        r#"{"jsonrpc":"2.0","id":13,"method":"tools/call","params":{"name":"lsp_workspace_symbols","arguments":{"query":"add_vals"}}}"#.to_owned(),
        format!(r#"{{"jsonrpc":"2.0","id":14,"method":"tools/call","params":{{"name":"lsp_completions","arguments":{{"file":"{f}","line":11,"character":4}}}}}}"#),
        format!(r#"{{"jsonrpc":"2.0","id":15,"method":"tools/call","params":{{"name":"lsp_inlay_hints","arguments":{{"file":"{f}","start_line":0,"end_line":14}}}}}}"#),
        format!(r#"{{"jsonrpc":"2.0","id":16,"method":"tools/call","params":{{"name":"lsp_code_actions","arguments":{{"file":"{f}","line":1,"character":0}}}}}}"#),
        format!(r#"{{"jsonrpc":"2.0","id":17,"method":"tools/call","params":{{"name":"lsp_rename_preview","arguments":{{"file":"{f}","line":1,"character":2,"new_name":"sum_vals"}}}}}}"#),
        format!(r#"{{"jsonrpc":"2.0","id":18,"method":"tools/call","params":{{"name":"lsp_format","arguments":{{"file":"{f}"}}}}}}"#),
        format!(r#"{{"jsonrpc":"2.0","id":19,"method":"tools/call","params":{{"name":"lsp_semantic_tokens","arguments":{{"file":"{f}"}}}}}}"#),
        // patch_apply fail-closed on wrong hash, then valid edit
        format!(r#"{{"jsonrpc":"2.0","id":20,"method":"tools/call","params":{{"name":"patch_apply","arguments":{{"file":"{f}","expect_hash":"deadbeef","edits":[]}}}}}}"#),
        format!(r#"{{"jsonrpc":"2.0","id":21,"method":"tools/call","params":{{"name":"patch_apply","arguments":{{"file":"{f}","expect_hash":"{expect_hash}","edits":[{{"start":0,"end":0,"replacement":""}}]}}}}}}"#),
    ]
}

/// Exercises all 19 MCP tools (valid, edge, and adversarial arguments) and verifies determinism.
pub fn fuzz_mcp_all_19_tools() -> TestRes {
    let ws1 = TempDirGuard::new("mcp_tools_a")?;
    let ws2 = TempDirGuard::new("mcp_tools_b")?;
    let src = sample_zed_source();
    let _p1 = ws1.write_file("sample.zed", src)?;
    let _p2 = ws2.write_file("sample.zed", src)?;
    let hash = hash_source_hex(src);

    let reqs = build_all_19_tool_calls("sample.zed", &hash);
    let r1 = run_mcp_batch(&reqs, Some(ws1.path()))?;
    let r2 = run_mcp_batch(&reqs, Some(ws2.path()))?;
    assert_eq!(r1.len(), reqs.len());
    assert_eq!(r2.len(), reqs.len());

    // Verify tools/list advertises all 19 tools.
    for tool in ALL_19_TOOLS {
        assert!(
            r1[0].contains(&format!(r#""name":"{tool}""#)),
            "tools/list missing tool `{tool}`"
        );
    }

    // Core + LSP read tools (ids 2..=19) must succeed with isError:false.
    for (idx, line) in r1.iter().enumerate().take(19).skip(1) {
        assert!(
            line.contains(r#""isError":false"#),
            "tool call id={} failed unexpectedly: {line}",
            idx + 1,
        );
    }
    // Wrong-hash patch_apply (id=20) must fail closed; valid-hash patch_apply (id=21) succeeds.
    assert!(
        r1[19].contains(r#""isError":true"#),
        "wrong-hash patch_apply must fail closed"
    );
    assert!(
        r1[20].contains(r#""isError":false"#),
        "valid-hash patch_apply failed: {}",
        r1[20]
    );

    // Determinism on path-independent responses (tools/list, explain, skills, skill_prompt, lsp_format, lsp_semantic_tokens).
    let p1 = ws1.path().to_string_lossy();
    let p2 = ws2.path().to_string_lossy();
    for idx in [0, 2, 3, 6, 17, 18] {
        let n1 = r1[idx].replace(p1.as_ref(), "<WS>");
        let n2 = r2[idx].replace(p2.as_ref(), "<WS>");
        assert_eq!(n1, n2, "tool call index {idx} was non-deterministic");
    }

    // Seeded adversarial argument fuzzing across all 19 tools (missing/wrong-type/OOB args).
    let mut rng = Rng::new(MASTER_SEED ^ 0x22);
    let bad_args = [
        r#"{}"#,
        r#"{"file":"missing_file_w29.zed"}"#,
        r#"{"file":"sample.zed","line":99999,"character":99999}"#,
        r#"{"file":"sample.zed","line":-5,"character":-1}"#,
        r#"{"file":"sample.zed","content":"broken(((\n🦀 é 中"}"#,
        r#"{"file":"sample.zed","line":0,"character":999,"new_name":"123bad","content":"x = 1;\n"}"#,
        r#"{"query":"","start_line":999,"end_line":0}"#,
    ];
    let mut adv_reqs = Vec::new();
    for (i, &tool) in ALL_19_TOOLS.iter().enumerate() {
        for rep in 0..3 {
            let arg = rng.pick(&bad_args);
            let req_id = 200 + i * 3 + rep;
            adv_reqs.push(format!(
                r#"{{"jsonrpc":"2.0","id":{req_id},"method":"tools/call","params":{{"name":"{tool}","arguments":{arg}}}}}"#
            ));
        }
    }
    let adv1 = run_mcp_batch(&adv_reqs, Some(ws1.path()))?;
    let adv2 = run_mcp_batch(&adv_reqs, Some(ws1.path()))?;
    assert_eq!(adv1.len(), adv_reqs.len());
    assert_eq!(
        adv1, adv2,
        "adversarial 19-tool fuzz batch must be deterministic"
    );
    Ok(())
}
