//! MCP 2024-11-05 `resources/list`, `resources/read`, `prompts/list`, `prompts/get`,
//! and `skill_prompt` tool backing `zedc mcp` with the version-pinned authoring prompt
//! (`design/ZED_AUTHORING_PROMPT.md`) and embedded `zed_driver::skills`.

#![forbid(unsafe_code)]

use anyhow::{Result, bail};
use zed_driver::{
    EMBEDDED_SKILLS, JsonWriter, find_skill_topic, get_skill_topic, hash_source_hex,
    render_skill_slice, render_skills_list,
};

pub(crate) const AUTHORING_PROMPT: &str = include_str!("../../../design/ZED_AUTHORING_PROMPT.md");
pub(crate) const STYLE_GUIDE: &str = include_str!("../../../docs/ZED_STYLE_GUIDE.md");
pub(crate) const CLI_REFERENCE: &str = include_str!("../../../docs/CLI_REFERENCE.md");
pub(crate) const GRAMMAR_NOTATION: &str = include_str!("../../../zed/grammar/notation.peg");
pub(crate) const GRAMMAR_LEXICAL: &str = include_str!("../../../zed/grammar/lexical.peg");
pub(crate) const GRAMMAR_SYNTAX: &str = include_str!("../../../zed/grammar/syntax.peg");
use crate::lsp_json::JsonVal;
use crate::mcp_access_notice::prepend_access_notice;

#[path = "mcp_sync_addendum.rs"]
mod sync_addendum;

pub(crate) use sync_addendum::{
    AUTHORING_SYNC_ADDENDUM, PROMPT_SPECS, STATIC_GRAMMAR_AND_INDEX_RESOURCES, URI_TOOLING_SYNC,
    engineering_sync_prompt, full_authoring_prompt, full_cli_reference,
};

pub(crate) const URI_AUTHORING_PROMPT: &str = "zed://prompt/authoring";
pub(crate) const URI_STYLE_GUIDE: &str = "zed://docs/style-guide";
pub(crate) const URI_CLI_REFERENCE: &str = "zed://docs/cli-reference";
pub(crate) const URI_GRAMMAR_FULL: &str = "zed://grammar/full";
pub(crate) const URI_GRAMMAR_SYNTAX: &str = "zed://grammar/syntax";
pub(crate) const URI_GRAMMAR_LEXICAL: &str = "zed://grammar/lexical";
pub(crate) const URI_GRAMMAR_NOTATION: &str = "zed://grammar/notation";
pub(crate) const URI_SKILLS_INDEX: &str = "zed://skills/index";
const URI_SKILLS_PREFIX: &str = "zed://skills/";

/// Builds the full concatenated normative Zed PEG grammar (`notation` + `lexical` + `syntax`).
pub(crate) fn render_full_grammar() -> String {
    let mut out = String::with_capacity(
        GRAMMAR_NOTATION.len() + GRAMMAR_LEXICAL.len() + GRAMMAR_SYNTAX.len() + 128,
    );
    out.push_str("# === zed/grammar/notation.peg ===\n");
    out.push_str(GRAMMAR_NOTATION);
    out.push_str("\n# === zed/grammar/lexical.peg ===\n");
    out.push_str(GRAMMAR_LEXICAL);
    out.push_str("\n# === zed/grammar/syntax.peg ===\n");
    out.push_str(GRAMMAR_SYNTAX);
    out
}

const JSONRPC_INVALID_PARAMS: i64 = -32602;
const JSONRPC_RESOURCE_NOT_FOUND: i64 = -32002;

/// Extracts top-level `## ` section headings from a Markdown document.
fn markdown_sections(markdown: &str) -> Vec<&str> {
    markdown
        .lines()
        .filter_map(|line| line.strip_prefix("## ").map(str::trim))
        .collect()
}

/// Extracts all `## ` sections whose heading matches `query` (case-insensitive prefix or substring).
pub(crate) fn extract_markdown_section(markdown: &str, query: &str) -> Option<String> {
    let needle = query.trim().to_ascii_lowercase();
    if needle.is_empty() {
        return None;
    }
    let mut out = String::new();
    let mut active = false;
    for line in markdown.lines() {
        if let Some(title) = line.strip_prefix("## ") {
            let low = title.trim().to_ascii_lowercase();
            active = low.starts_with(&needle) || low.contains(&needle);
            if active && !out.is_empty() {
                out.push('\n');
            }
        }
        if active {
            out.push_str(line);
            out.push('\n');
        }
    }
    (!out.is_empty()).then_some(out)
}

/// Executes the `skill_prompt` MCP tool.
pub(crate) fn handle_skill_prompt_tool(
    topic: Option<&str>,
    section: Option<&str>,
    full: Option<bool>,
) -> Result<String> {
    if let Some(topic_id) = topic.map(str::trim).filter(|s| !s.is_empty()) {
        let sec = section.map(str::trim).filter(|s| !s.is_empty());
        let slice = get_skill_topic(topic_id, sec)?;
        return Ok(render_skill_slice(&slice, true));
    }
    let version = env!("CARGO_PKG_VERSION");
    let authored = full_authoring_prompt();
    let full_prompt = prepend_access_notice(authored);
    let digest = hash_source_hex(&full_prompt);
    let sections = markdown_sections(authored);
    let want_full = full.unwrap_or(true);
    let sec_filter = section.map(str::trim).filter(|s| !s.is_empty());
    let content = match sec_filter {
        Some(q) => match extract_markdown_section(authored, q) {
            Some(found) => prepend_access_notice(&found),
            None => bail!(
                "no section matching `{q}` in authoring prompt; available sections: {}",
                sections.join(", ")
            ),
        },
        None if want_full => full_prompt.clone(),
        None => prepend_access_notice(&format!(
            "zedc {version} authoring prompt (zedpl, blake3={digest}, sections={})",
            sections.len()
        )),
    };
    let mut w = JsonWriter::with_capacity(content.len() + 256);
    w.begin_obj();
    w.field_str("schema", "zedc.skill_prompt.v1");
    w.field_str("version", version);
    w.field_str("prompt_blake3", &digest);
    w.field_str("style_guide_uri", URI_STYLE_GUIDE);
    w.field_str("grammar_uri", URI_GRAMMAR_FULL);
    w.field_str("cli_reference_uri", URI_CLI_REFERENCE);
    w.field_str("tooling_sync_uri", URI_TOOLING_SYNC);
    w.field_bool("full", want_full && sec_filter.is_none());
    w.field_usize("bytes", full_prompt.len());
    w.field_usize("approx_tokens", full_prompt.len().div_ceil(4));
    if let Some(s) = sec_filter {
        w.field_str("section", s);
    }
    w.begin_field_arr("sections");
    for sec in &sections {
        w.str_val(sec);
    }
    w.end_arr();
    w.field_str("content", &content);
    w.end_obj();
    Ok(w.finish())
}

fn short_blake3(text: &str) -> String {
    let h = hash_source_hex(text);
    h[..12.min(h.len())].to_owned()
}

/// Writes the MCP 2024-11-05 `resources/list` `result` object.
pub(crate) fn write_mcp_resources_list_result(w: &mut JsonWriter) {
    let authored = full_authoring_prompt();
    let cli_ref = full_cli_reference();
    let prompt_desc = format!(
        "Version-pinned zedpl authoring & durable software engineering prompt for Zed packages (zedc {}, blake3:{}; DAG architecture, <=500 LOC, DRY, >=95% coverage, 1x->8x O(n log n) PMU benchmarks, idiomatic Zed, @sentinel & disjoint domain-atom rewrites, bounded byte_at/char_at, `with prop: val` pipe syntax, AST match `${{var:kind}}`/JSON span map, RP-DAG LSP watcher, Rattle/Rain `proof --audit`/`cache`/`opt-audit`; style guide docs/ZED_STYLE_GUIDE.md at {URI_STYLE_GUIDE}; ZedDoc Markdown docstrings at design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard; full PEG grammar zed/grammar/{{notation,lexical,syntax}}.peg at {URI_GRAMMAR_FULL}; all CLI switches docs/CLI_REFERENCE.md at {URI_CLI_REFERENCE}; sync digest at {URI_TOOLING_SYNC}).",
        env!("CARGO_PKG_VERSION"),
        short_blake3(authored)
    );
    let style_desc = format!(
        "Canonical zedpl idiomatic style guide & package durability standards with @sentinel, disjoint atom rewrites, bounded byte_at/char_at, and verified before/after examples (docs/ZED_STYLE_GUIDE.md, blake3:{}).",
        short_blake3(STYLE_GUIDE)
    );
    let cli_desc = format!(
        "Complete zedpl `zedc` compiler CLI reference covering all global switches, subcommands, Rattle/Rain tooling (`proof --audit`, `cache`, `opt-audit`), flags, and environment variables (docs/CLI_REFERENCE.md, blake3:{}).",
        short_blake3(cli_ref)
    );
    let gram_desc = format!(
        "Complete normative Zed PEG grammar (notation.peg + lexical.peg + syntax.peg, blake3:{}).",
        short_blake3(&render_full_grammar())
    );
    w.begin_field_obj("result");
    w.begin_field_arr("resources");
    for (u, n, d, m) in [
        (
            URI_AUTHORING_PROMPT,
            "Zed Authoring Prompt",
            prompt_desc.as_str(),
            "text/markdown",
        ),
        (
            URI_STYLE_GUIDE,
            "Zed Canonical Style Guide",
            style_desc.as_str(),
            "text/markdown",
        ),
        (
            URI_CLI_REFERENCE,
            "Zed Compiler CLI Reference (All Switches)",
            cli_desc.as_str(),
            "text/markdown",
        ),
        (
            URI_GRAMMAR_FULL,
            "Zed Full Normative Grammar (PEG)",
            gram_desc.as_str(),
            "text/plain",
        ),
    ] {
        write_resource_entry(w, u, n, d, m);
    }
    for (uri, name, desc, mime) in STATIC_GRAMMAR_AND_INDEX_RESOURCES {
        write_resource_entry(w, uri, name, desc, mime);
    }
    for topic in EMBEDDED_SKILLS {
        let uri = format!("{URI_SKILLS_PREFIX}{}", topic.id);
        write_resource_entry(w, &uri, topic.title, topic.summary, "text/markdown");
    }
    w.end_arr();
    w.end_obj();
}

fn write_resource_entry(
    w: &mut JsonWriter,
    uri: &str,
    name: &str,
    description: &str,
    mime_type: &str,
) {
    w.begin_obj();
    w.field_str("uri", uri);
    w.field_str("name", name);
    w.field_str("description", description);
    w.field_str("mimeType", mime_type);
    w.end_obj();
}

/// Resolves an MCP `resources/read` URI into `(mime_type, text)`.
pub(crate) fn read_mcp_resource(
    uri: &str,
) -> std::result::Result<(&'static str, String), (i64, String)> {
    match uri {
        URI_AUTHORING_PROMPT => {
            return Ok((
                "text/markdown",
                prepend_access_notice(full_authoring_prompt()),
            ));
        }
        URI_STYLE_GUIDE => return Ok(("text/markdown", STYLE_GUIDE.to_owned())),
        URI_CLI_REFERENCE => return Ok(("text/markdown", full_cli_reference().to_owned())),
        URI_TOOLING_SYNC => return Ok(("text/markdown", AUTHORING_SYNC_ADDENDUM.to_owned())),
        URI_GRAMMAR_FULL => return Ok(("text/plain", render_full_grammar())),
        URI_GRAMMAR_SYNTAX => return Ok(("text/plain", GRAMMAR_SYNTAX.to_owned())),
        URI_GRAMMAR_LEXICAL => return Ok(("text/plain", GRAMMAR_LEXICAL.to_owned())),
        URI_GRAMMAR_NOTATION => return Ok(("text/plain", GRAMMAR_NOTATION.to_owned())),
        URI_SKILLS_INDEX => return Ok(("application/json", render_skills_list(true))),
        _ => {}
    }
    if let Some(topic_id) = uri.strip_prefix(URI_SKILLS_PREFIX)
        && let Some(topic) = find_skill_topic(topic_id)
    {
        return Ok(("text/markdown", topic.content.to_owned()));
    }
    Err((
        JSONRPC_RESOURCE_NOT_FOUND,
        format!("resource not found: `{uri}`"),
    ))
}

/// Writes the MCP 2024-11-05 `resources/read` `result` object.
pub(crate) fn write_mcp_resource_read_result(
    w: &mut JsonWriter,
    uri: &str,
    mime_type: &str,
    text: &str,
) {
    w.begin_field_obj("result");
    w.begin_field_arr("contents");
    w.begin_obj();
    w.field_str("uri", uri);
    w.field_str("mimeType", mime_type);
    w.field_str("text", text);
    w.end_obj();
    w.end_arr();
    w.end_obj();
}

/// Writes the MCP 2024-11-05 `prompts/list` `result` object.
pub(crate) fn write_mcp_prompts_list_result(w: &mut JsonWriter) {
    w.begin_field_obj("result");
    w.begin_field_arr("prompts");
    for &(name, desc, args) in PROMPT_SPECS {
        write_prompt_entry(w, name, desc, args);
    }
    w.end_arr();
    w.end_obj();
}

fn write_prompt_entry(
    w: &mut JsonWriter,
    name: &str,
    description: &str,
    args: &[(&str, &str, bool)],
) {
    w.begin_obj();
    w.field_str("name", name);
    w.field_str("description", description);
    w.begin_field_arr("arguments");
    for &(aname, adesc, required) in args {
        w.begin_obj();
        w.field_str("name", aname);
        w.field_str("description", adesc);
        w.field_bool("required", required);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
}

fn resolve_section_prompt(
    doc: &str,
    label: &str,
    filter: Option<&str>,
    title: &str,
) -> std::result::Result<(String, String), (i64, String)> {
    let text = match filter {
        Some(q) => extract_markdown_section(doc, q).ok_or_else(|| {
            (
                JSONRPC_INVALID_PARAMS,
                format!("no {label} section matching `{q}`"),
            )
        })?,
        None => doc.to_owned(),
    };
    Ok((
        format!("{title} (zedc {})", env!("CARGO_PKG_VERSION")),
        text,
    ))
}

/// Resolves an MCP `prompts/get` request into `(description, message_text)`.
pub(crate) fn get_mcp_prompt(
    name: &str,
    args: Option<&JsonVal>,
) -> std::result::Result<(String, String), (i64, String)> {
    let arg_str = |k: &str| {
        args.and_then(|a| a.get(k))
            .and_then(JsonVal::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
    };
    let (desc, body) = match name {
        "zed-authoring" => resolve_section_prompt(
            full_authoring_prompt(),
            "authoring prompt",
            arg_str("section").or_else(|| arg_str("focus")),
            "Version-pinned zedpl authoring prompt",
        )?,
        "zed-style-guide" => resolve_section_prompt(
            STYLE_GUIDE,
            "style guide",
            arg_str("section"),
            "Canonical zedpl idiomatic style guide",
        )?,
        "zed-engineering" => (
            format!(
                "Durable software engineering standards for moderate-to-large zedpl packages (zedc {})",
                env!("CARGO_PKG_VERSION")
            ),
            engineering_sync_prompt().to_owned(),
        ),
        "zed-cli" => resolve_section_prompt(
            full_cli_reference(),
            "CLI reference",
            arg_str("section"),
            "Complete zedpl zedc CLI reference",
        )?,
        "zed-grammar" => resolve_grammar_prompt(arg_str("part").unwrap_or("full"))?,
        "zed-skill" => {
            let Some(topic) = arg_str("topic") else {
                return Err((
                    JSONRPC_INVALID_PARAMS,
                    "missing required `topic` argument for `zed-skill`".to_owned(),
                ));
            };
            let slice = get_skill_topic(topic, arg_str("section"))
                .map_err(|e| (JSONRPC_INVALID_PARAMS, e.to_string()))?;
            (slice.title.to_owned(), slice.content)
        }
        _ => return Err((JSONRPC_INVALID_PARAMS, format!("unknown prompt `{name}`"))),
    };
    Ok((desc, prepend_access_notice(&body)))
}

fn resolve_grammar_prompt(part: &str) -> std::result::Result<(String, String), (i64, String)> {
    let (title, body) = match part {
        "full" => (
            "Full normative Zed PEG grammar (notation + lexical + syntax)",
            render_full_grammar(),
        ),
        "syntax" => (
            "Normative Zed PEG syntax grammar (zed/grammar/syntax.peg)",
            GRAMMAR_SYNTAX.to_owned(),
        ),
        "lexical" => (
            "Normative Zed PEG lexical grammar (zed/grammar/lexical.peg)",
            GRAMMAR_LEXICAL.to_owned(),
        ),
        "notation" => (
            "Normative Zed PEG notation guide (zed/grammar/notation.peg)",
            GRAMMAR_NOTATION.to_owned(),
        ),
        other => {
            return Err((
                JSONRPC_INVALID_PARAMS,
                format!(
                    "unknown `part` `{other}` for `zed-grammar`; expected `full`, `syntax`, `lexical`, or `notation`"
                ),
            ));
        }
    };
    Ok((title.to_owned(), body))
}

/// Writes the MCP 2024-11-05 `prompts/get` `result` object.
pub(crate) fn write_mcp_prompt_get_result(w: &mut JsonWriter, description: &str, text: &str) {
    w.begin_field_obj("result");
    w.field_str("description", description);
    w.begin_field_arr("messages");
    w.begin_obj();
    w.field_str("role", "user");
    w.begin_field_obj("content");
    w.field_str("type", "text");
    w.field_str("text", text);
    w.end_obj();
    w.end_obj();
    w.end_arr();
    w.end_obj();
}

#[cfg(test)]
#[path = "mcp_grammar_tests.rs"]
mod grammar_tests;
