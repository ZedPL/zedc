//! Unit tests verifying full normative Zed PEG grammar exposure via MCP
//! `resources/*`, `prompts/*`, `skill_prompt`, and `design/ZED_AUTHORING_PROMPT.md`.

#![forbid(unsafe_code)]

use std::io::Cursor;

use serde_json::Value;

use crate::mcp_access_notice::{CLAUDE_ACCESS_NOTICE, prepend_access_notice};
use crate::mcp_resources_prompts::{
    AUTHORING_PROMPT, CLI_REFERENCE, GRAMMAR_LEXICAL, GRAMMAR_NOTATION, GRAMMAR_SYNTAX,
    STYLE_GUIDE, URI_CLI_REFERENCE, URI_GRAMMAR_FULL, URI_GRAMMAR_LEXICAL, URI_GRAMMAR_NOTATION,
    URI_GRAMMAR_SYNTAX, URI_STYLE_GUIDE, full_authoring_prompt, full_cli_reference,
    render_full_grammar,
};
use crate::protocol_commands::serve_mcp_io;

fn run_mcp(lines: &[String]) -> Vec<Value> {
    let input = format!("{}\n", lines.join("\n"));
    let mut out = Vec::new();
    let mut reader = Cursor::new(input.as_bytes());
    serve_mcp_io(&mut reader, &mut out, false).expect("serve_mcp_io");
    String::from_utf8(out)
        .expect("utf8")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("json"))
        .collect()
}

#[test]
fn mcp_exposes_full_normative_peg_grammar_and_prompt_links() {
    assert!(AUTHORING_PROMPT.contains("zed/grammar/syntax.peg"));
    assert!(AUTHORING_PROMPT.contains("zed/grammar/lexical.peg"));
    assert!(AUTHORING_PROMPT.contains("zed/grammar/notation.peg"));
    assert!(AUTHORING_PROMPT.contains(URI_GRAMMAR_FULL));

    let reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"resources/list"}"#.to_owned(),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"resources/read","params":{{"uri":"{URI_GRAMMAR_FULL}"}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"resources/read","params":{{"uri":"{URI_GRAMMAR_SYNTAX}"}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"resources/read","params":{{"uri":"{URI_GRAMMAR_LEXICAL}"}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"resources/read","params":{{"uri":"{URI_GRAMMAR_NOTATION}"}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":6,"method":"prompts/get","params":{"name":"zed-grammar"}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":7,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"syntax"}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":8,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"lexical"}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":9,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"notation"}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":10,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"bogus"}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"skill_prompt","arguments":{"full":false}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":12,"method":"prompts/get","params":{"name":"zed-engineering"}}"#
            .to_owned(),
    ];
    let resps = run_mcp(&reqs);
    assert_eq!(resps.len(), reqs.len());

    let uris: Vec<&str> = resps[0]["result"]["resources"]
        .as_array()
        .expect("resources")
        .iter()
        .filter_map(|r| r["uri"].as_str())
        .collect();
    for u in [
        URI_GRAMMAR_FULL,
        URI_GRAMMAR_SYNTAX,
        URI_GRAMMAR_LEXICAL,
        URI_GRAMMAR_NOTATION,
    ] {
        assert!(uris.contains(&u), "missing grammar resource {u}");
    }

    let r_txt = |idx: usize| {
        resps[idx]["result"]["contents"][0]["text"]
            .as_str()
            .unwrap()
    };
    let full = render_full_grammar();
    assert_eq!(r_txt(1), full);
    assert_eq!(r_txt(2), GRAMMAR_SYNTAX);
    assert_eq!(r_txt(3), GRAMMAR_LEXICAL);
    assert_eq!(r_txt(4), GRAMMAR_NOTATION);

    let p_txt = |idx: usize| {
        resps[idx]["result"]["messages"][0]["content"]["text"]
            .as_str()
            .unwrap()
    };
    assert_eq!(p_txt(5), prepend_access_notice(&full));
    assert_eq!(p_txt(6), prepend_access_notice(GRAMMAR_SYNTAX));
    assert_eq!(p_txt(7), prepend_access_notice(GRAMMAR_LEXICAL));
    assert_eq!(p_txt(8), prepend_access_notice(GRAMMAR_NOTATION));
    assert!(p_txt(5).starts_with(CLAUDE_ACCESS_NOTICE.trim_end()));
    assert_eq!(resps[9]["error"]["code"].as_i64(), Some(-32602));
    assert!(
        resps[10]["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains(URI_GRAMMAR_FULL)
    );
    let eng = p_txt(11);
    for needle in [
        "Durable Software Engineering Standards",
        "make-no-mistakes",
        "<= 500",
        "DRY",
        ">= 95.0%",
        "1x -> 8x",
        "<= 9.0x",
        "normative-docstring--commenting-standard",
        "Static Totality",
    ] {
        assert!(eng.contains(needle), "missing engineering rule `{needle}`");
    }
}

#[test]
fn mcp_exposes_cli_switches_reference_and_prompt_links() {
    assert!(AUTHORING_PROMPT.contains("docs/CLI_REFERENCE.md"));
    assert!(AUTHORING_PROMPT.contains(URI_CLI_REFERENCE));
    assert!(AUTHORING_PROMPT.contains("zed-cli"));

    for cmd in [
        "`zedc run`",
        "`zedc build`",
        "`zedc check`",
        "`zedc fmt`",
        "`zedc pin`",
        "`zedc test`",
        "`zedc bench`",
        "`zedc trace`",
        "`zedc replay`",
        "`zedc cover`",
        "`zedc live-debug`",
        "`zedc mem`",
        "`zedc size`",
        "`zedc inspect`",
        "`zedc targets`",
        "`zedc ports`",
        "`zedc proof`",
        "`zedc abi`",
        "`zedc check-exe`",
        "`zedc info`",
        "`zedc dev`",
        "`zedc view`",
        "`zedc query`",
        "`zedc edit`",
        "`zedc rewrite`",
        "`zedc diff`",
        "`zedc merge-driver`",
        "`zedc explain`",
        "`zedc spec`",
        "`zedc context`",
        "`zedc skill`",
        "`zedc skills`",
        "`zedc doc`",
        "`zedc mcp`",
        "`zedc lsp`",
        "`zedc kernel`",
        "`zedc repl`",
    ] {
        assert!(CLI_REFERENCE.contains(cmd), "CLI_REFERENCE missing {cmd}");
    }

    let reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"resources/list"}"#.to_owned(),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"resources/read","params":{{"uri":"{URI_CLI_REFERENCE}"}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":3,"method":"prompts/list"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":4,"method":"prompts/get","params":{"name":"zed-cli"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":5,"method":"prompts/get","params":{"name":"zed-cli","arguments":{"section":"Global"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":6,"method":"prompts/get","params":{"name":"zed-cli","arguments":{"section":"NoSuchSection"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"skill_prompt","arguments":{"full":false}}}"#.to_owned(),
    ];
    let resps = run_mcp(&reqs);
    assert_eq!(resps.len(), reqs.len());

    let uris: Vec<&str> = resps[0]["result"]["resources"]
        .as_array()
        .expect("resources")
        .iter()
        .filter_map(|r| r["uri"].as_str())
        .collect();
    assert!(uris.contains(&URI_CLI_REFERENCE));
    assert_eq!(
        resps[1]["result"]["contents"][0]["text"].as_str().unwrap(),
        full_cli_reference()
    );
    let prompts: Vec<&str> = resps[2]["result"]["prompts"]
        .as_array()
        .expect("prompts")
        .iter()
        .filter_map(|p| p["name"].as_str())
        .collect();
    assert!(prompts.contains(&"zed-cli"));
    assert_eq!(
        resps[3]["result"]["messages"][0]["content"]["text"]
            .as_str()
            .unwrap(),
        prepend_access_notice(full_cli_reference())
    );
    assert!(
        resps[4]["result"]["messages"][0]["content"]["text"]
            .as_str()
            .unwrap()
            .contains("--cpu-tiers")
            || resps[4]["result"]["messages"][0]["content"]["text"]
                .as_str()
                .unwrap()
                .contains("--pgo-generate")
    );
    assert_eq!(resps[5]["error"]["code"].as_i64(), Some(-32602));
    assert!(
        resps[6]["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains(URI_CLI_REFERENCE)
    );
}

#[test]
fn mcp_payload_preserves_verbatim_access_notice_and_required_links() {
    let notice = CLAUDE_ACCESS_NOTICE.trim_end();
    assert!(notice.len() > 200);
    assert!(notice.contains("## Background"));
    assert!(notice.contains("## Agreement"));
    let legacy_brand = concat!("zed", "lang");
    assert!(
        !CLI_REFERENCE.to_ascii_lowercase().contains(legacy_brand),
        "branding leak in docs/CLI_REFERENCE.md"
    );
    assert!(
        !AUTHORING_PROMPT.to_ascii_lowercase().contains(legacy_brand),
        "branding leak in design/ZED_AUTHORING_PROMPT.md"
    );
    assert!(
        AUTHORING_PROMPT.contains(
            "06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard"
        ),
        "AUTHORING_PROMPT missing ZedDoc standard link"
    );

    let reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"resources/list"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":2,"method":"resources/read","params":{"uri":"zed://prompt/authoring"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":3,"method":"prompts/get","params":{"name":"zed-authoring"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":4,"method":"prompts/get","params":{"name":"zed-authoring","arguments":{"focus":"10. Durable"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":5,"method":"prompts/get","params":{"name":"zed-engineering"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":6,"method":"prompts/get","params":{"name":"zed-cli"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":7,"method":"prompts/get","params":{"name":"zed-skill","arguments":{"topic":"core"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"skill_prompt","arguments":{"full":true}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"skill_prompt","arguments":{"section":"10. Durable"}}}"#.to_owned(),
    ];
    let resps = run_mcp(&reqs);
    assert_eq!(resps.len(), reqs.len());

    let authoring_res_desc = resps[0]["result"]["resources"][0]["description"]
        .as_str()
        .expect("authoring resource description");
    for needle in [
        "docs/CLI_REFERENCE.md",
        URI_CLI_REFERENCE,
        "zed/grammar/{notation,lexical,syntax}.peg",
        URI_GRAMMAR_FULL,
        "design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard",
        "DAG architecture",
        "<=500 LOC",
        "DRY",
        ">=95% coverage",
        "O(n log n)",
        "idiomatic Zed",
    ] {
        assert!(
            authoring_res_desc.contains(needle),
            "resources/list authoring description missing `{needle}`"
        );
    }

    let read_auth = resps[1]["result"]["contents"][0]["text"].as_str().unwrap();
    assert!(read_auth.starts_with(notice));
    assert!(read_auth.ends_with(full_authoring_prompt()));

    for (idx, resp) in resps.iter().enumerate().take(7).skip(2) {
        let msg = resp["result"]["messages"][0]["content"]["text"]
            .as_str()
            .unwrap();
        assert!(
            msg.starts_with(notice),
            "prompt response idx={idx} missing verbatim access notice prefix"
        );
    }

    for idx in [7usize, 8] {
        let tool_json: Value =
            serde_json::from_str(resps[idx]["result"]["content"][0]["text"].as_str().unwrap())
                .expect("skill_prompt json");
        let content = tool_json["content"].as_str().unwrap();
        assert!(content.starts_with(notice));
        assert_eq!(tool_json["grammar_uri"].as_str(), Some(URI_GRAMMAR_FULL));
        assert_eq!(
            tool_json["cli_reference_uri"].as_str(),
            Some(URI_CLI_REFERENCE)
        );
    }
}

#[test]
fn cli_reference_exact_defaults_and_mcp_error_branches_covered() {
    for needle in [
        "4096",
        "1000000",
        "MAX_STANDALONE_AOT_BYTES",
        "100000000",
        "67108864",
        "--zed-isolate-worker",
        "--check --format",
        "ZED_PURE_ZED_ROOT",
        "ZED_PURE_ZED_BACKEND_BIN",
        "ZED_PURE_ZED_ALLOW_CWD_ROOT",
        "## 9. Common CLI Examples",
    ] {
        assert!(
            CLI_REFERENCE.contains(needle),
            "docs/CLI_REFERENCE.md missing `{needle}`"
        );
    }

    assert!(crate::mcp_resources_prompts::extract_markdown_section("## A\nx\n", "   ").is_none());
    let multi = crate::mcp_resources_prompts::extract_markdown_section(
        "## Alpha One\na\n## Beta\nb\n## Alpha Two\nc\n",
        "alpha",
    )
    .expect("multi-section match");
    assert!(multi.contains("## Alpha One\na\n\n## Alpha Two\nc\n"));

    let reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"resources/read","params":{"uri":"zed://skills/core"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":2,"method":"resources/read","params":{"uri":"zed://skills/nonexistent"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":3,"method":"resources/read","params":{"uri":"zed://unknown/uri"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":4,"method":"prompts/get","params":{"name":"zed-authoring","arguments":{"section":"NoSuchHeading"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":5,"method":"prompts/get","params":{"name":"zed-skill"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":6,"method":"prompts/get","params":{"name":"zed-skill","arguments":{"topic":"no-such-topic"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":7,"method":"prompts/get","params":{"name":"no-such-prompt"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"skill_prompt","arguments":{"topic":"core"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"skill_prompt","arguments":{"section":"NoSuchHeading"}}}"#.to_owned(),
    ];
    let resps = run_mcp(&reqs);
    assert_eq!(resps.len(), reqs.len());
    assert!(
        resps[0]["result"]["contents"][0]["text"]
            .as_str()
            .unwrap()
            .len()
            > 20
    );
    assert_eq!(resps[1]["error"]["code"].as_i64(), Some(-32002));
    assert_eq!(resps[2]["error"]["code"].as_i64(), Some(-32002));
    assert_eq!(resps[3]["error"]["code"].as_i64(), Some(-32602));
    assert_eq!(resps[4]["error"]["code"].as_i64(), Some(-32602));
    assert_eq!(resps[5]["error"]["code"].as_i64(), Some(-32602));
    assert_eq!(resps[6]["error"]["code"].as_i64(), Some(-32602));
    assert!(
        resps[7]["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .len()
            > 20
    );
    assert_eq!(resps[8]["result"]["isError"].as_bool(), Some(true));
}

#[test]
fn mcp_exposes_style_guide_resource_prompt_and_drilldown_links() {
    assert!(STYLE_GUIDE.lines().count() <= 495);
    assert!(
        !STYLE_GUIDE
            .to_ascii_lowercase()
            .contains(concat!("zed", "lang"))
    );
    for needle in [
        "docs/ZED_STYLE_GUIDE.md",
        URI_STYLE_GUIDE,
        "zed-style-guide",
        "Resource Drill-Down Directive",
        "zed/grammar/{notation,lexical,syntax}.peg",
        "docs/CLI_REFERENCE.md",
    ] {
        assert!(
            AUTHORING_PROMPT.contains(needle),
            "AUTHORING_PROMPT missing `{needle}`"
        );
    }
    for topic in [
        "K <-> V",
        ".inv",
        "x*.method()",
        ".where(",
        "struct ... grammar",
        "else #",
        "RC == 1",
        "IntervalSet",
        "with units(",
        "make-no-mistakes",
        "<= 500",
        ">= 95.0%",
        "normative-docstring--commenting-standard",
    ] {
        assert!(
            STYLE_GUIDE.contains(topic),
            "docs/ZED_STYLE_GUIDE.md missing `{topic}`"
        );
    }

    let reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"resources/list"}"#.to_owned(),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"resources/read","params":{{"uri":"{URI_STYLE_GUIDE}"}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":3,"method":"prompts/list"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":4,"method":"prompts/get","params":{"name":"zed-style-guide"}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":5,"method":"prompts/get","params":{"name":"zed-style-guide","arguments":{"section":"Perceus"}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":6,"method":"prompts/get","params":{"name":"zed-style-guide","arguments":{"section":"NoSuchStyleSection"}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"skill_prompt","arguments":{"full":false}}}"#
            .to_owned(),
    ];
    let resps = run_mcp(&reqs);
    assert_eq!(resps.len(), reqs.len());

    let uris: Vec<&str> = resps[0]["result"]["resources"]
        .as_array()
        .expect("resources")
        .iter()
        .filter_map(|r| r["uri"].as_str())
        .collect();
    assert!(uris.contains(&URI_STYLE_GUIDE));
    assert_eq!(
        resps[1]["result"]["contents"][0]["text"].as_str().unwrap(),
        STYLE_GUIDE
    );
    let prompts: Vec<&str> = resps[2]["result"]["prompts"]
        .as_array()
        .expect("prompts")
        .iter()
        .filter_map(|p| p["name"].as_str())
        .collect();
    assert!(prompts.contains(&"zed-style-guide"));
    assert_eq!(
        resps[3]["result"]["messages"][0]["content"]["text"]
            .as_str()
            .unwrap(),
        prepend_access_notice(STYLE_GUIDE)
    );
    assert!(
        resps[4]["result"]["messages"][0]["content"]["text"]
            .as_str()
            .unwrap()
            .contains("RC == 1")
    );
    assert_eq!(resps[5]["error"]["code"].as_i64(), Some(-32602));
    let tool_json: Value =
        serde_json::from_str(resps[6]["result"]["content"][0]["text"].as_str().unwrap())
            .expect("skill_prompt json");
    assert_eq!(tool_json["style_guide_uri"].as_str(), Some(URI_STYLE_GUIDE));
}
