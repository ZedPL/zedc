//! Deterministic JSON/TOML config upserting and rendering for `zedc mcp install`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_driver::JsonWriter;
use zed_hash::FastHashMap;

use crate::lsp_json::{JsonVal, parse_json};
use crate::mcp_install::{ConfigFormat, InstallRecord, InstallStatus};

pub(crate) fn push_json_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

pub(crate) fn write_pretty_json(val: &JsonVal, indent: usize, out: &mut String) {
    match val {
        JsonVal::Null => out.push_str("null"),
        JsonVal::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        JsonVal::Num(n) => out.push_str(n),
        JsonVal::Str(s) => push_json_escaped(out, s),
        JsonVal::Arr(items) => write_pretty_arr(items, indent, out),
        JsonVal::Obj(map) => write_pretty_obj(map, indent, out),
    }
}

fn write_pretty_arr(items: &[JsonVal], indent: usize, out: &mut String) {
    if items.is_empty() {
        out.push_str("[]");
        return;
    }
    let simple = items.iter().all(|v| {
        matches!(
            v,
            JsonVal::Str(_) | JsonVal::Num(_) | JsonVal::Bool(_) | JsonVal::Null
        )
    });
    if simple && items.len() <= 6 {
        out.push('[');
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            write_pretty_json(item, indent, out);
        }
        out.push(']');
        return;
    }
    out.push_str("[\n");
    let child_ind = indent + 2;
    for (i, item) in items.iter().enumerate() {
        for _ in 0..child_ind {
            out.push(' ');
        }
        write_pretty_json(item, child_ind, out);
        if i + 1 < items.len() {
            out.push(',');
        }
        out.push('\n');
    }
    for _ in 0..indent {
        out.push(' ');
    }
    out.push(']');
}

fn write_pretty_obj(map: &FastHashMap<String, JsonVal>, indent: usize, out: &mut String) {
    if map.is_empty() {
        out.push_str("{}");
        return;
    }
    let sorted: BTreeMap<&str, &JsonVal> = map.iter().map(|(k, v)| (k.as_str(), v)).collect();
    out.push_str("{\n");
    let child_ind = indent + 2;
    let len = sorted.len();
    for (i, (k, v)) in sorted.into_iter().enumerate() {
        for _ in 0..child_ind {
            out.push(' ');
        }
        push_json_escaped(out, k);
        out.push_str(": ");
        write_pretty_json(v, child_ind, out);
        if i + 1 < len {
            out.push(',');
        }
        out.push('\n');
    }
    for _ in 0..indent {
        out.push(' ');
    }
    out.push('}');
}

fn zed_json_entry(fmt: ConfigFormat, bin: &str, root: &str) -> (&'static str, JsonVal) {
    let mut entry = FastHashMap::default();
    match fmt {
        ConfigFormat::JsonMcpServers => {
            entry.insert("command".to_owned(), JsonVal::Str(bin.to_owned()));
            entry.insert(
                "args".to_owned(),
                JsonVal::Arr(vec![
                    JsonVal::Str("mcp".to_owned()),
                    JsonVal::Str("--root".to_owned()),
                    JsonVal::Str(root.to_owned()),
                ]),
            );
            ("mcpServers", JsonVal::Obj(entry))
        }
        ConfigFormat::JsonVsCodeServers => {
            entry.insert("type".to_owned(), JsonVal::Str("stdio".to_owned()));
            entry.insert("command".to_owned(), JsonVal::Str(bin.to_owned()));
            entry.insert(
                "args".to_owned(),
                JsonVal::Arr(vec![
                    JsonVal::Str("mcp".to_owned()),
                    JsonVal::Str("--root".to_owned()),
                    JsonVal::Str(root.to_owned()),
                ]),
            );
            ("servers", JsonVal::Obj(entry))
        }
        ConfigFormat::JsonOpenCodeMcp => {
            entry.insert("type".to_owned(), JsonVal::Str("local".to_owned()));
            entry.insert(
                "command".to_owned(),
                JsonVal::Arr(vec![
                    JsonVal::Str(bin.to_owned()),
                    JsonVal::Str("mcp".to_owned()),
                    JsonVal::Str("--root".to_owned()),
                    JsonVal::Str(root.to_owned()),
                ]),
            );
            entry.insert("enabled".to_owned(), JsonVal::Bool(true));
            ("mcp", JsonVal::Obj(entry))
        }
        ConfigFormat::TomlCodex => unreachable!(),
    }
}

pub(crate) fn upsert_json_config(
    existing: Option<&str>,
    fmt: ConfigFormat,
    bin: &str,
    root: &str,
) -> std::result::Result<(String, bool), String> {
    let mut root_map = match existing {
        None => FastHashMap::default(),
        Some(raw) if raw.trim().is_empty() => FastHashMap::default(),
        Some(raw) => {
            let mut parsed = parse_json(raw)?;
            match &mut parsed {
                JsonVal::Obj(m) => std::mem::take(m),
                _ => return Err("existing config root is not a JSON object".to_owned()),
            }
        }
    };
    let (container_key, zed_entry) = zed_json_entry(fmt, bin, root);
    let mut servers_map = match root_map.remove(container_key) {
        None | Some(JsonVal::Null) => FastHashMap::default(),
        Some(mut prev) => match &mut prev {
            JsonVal::Obj(m) => std::mem::take(m),
            _ => {
                return Err(format!(
                    "existing `{container_key}` field is not a JSON object"
                ));
            }
        },
    };
    let mut old_entry_text = String::new();
    if let Some(prev) = servers_map.get("zed") {
        write_pretty_json(prev, 0, &mut old_entry_text);
    }
    let mut new_entry_text = String::new();
    write_pretty_json(&zed_entry, 0, &mut new_entry_text);
    let unchanged = existing.is_some() && old_entry_text == new_entry_text;
    servers_map.insert("zed".to_owned(), zed_entry);
    root_map.insert(container_key.to_owned(), JsonVal::Obj(servers_map));
    let mut rendered = String::new();
    write_pretty_json(&JsonVal::Obj(root_map), 0, &mut rendered);
    rendered.push('\n');
    Ok((rendered, !unchanged))
}

fn toml_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    push_json_escaped(&mut out, s);
    out
}

pub(crate) fn upsert_codex_toml(existing: Option<&str>, bin: &str, root: &str) -> (String, bool) {
    let block = format!(
        "[mcp_servers.zed]\ncommand = {}\nargs = [\"mcp\", \"--root\", {}]\n",
        toml_quote(bin),
        toml_quote(root)
    );
    let Some(raw) = existing else {
        return (block, true);
    };
    let mut out = String::with_capacity(raw.len() + block.len() + 4);
    let mut in_zed = false;
    let mut replaced = false;
    for line in raw.lines() {
        let trimmed = line.trim();
        if trimmed == "[mcp_servers.zed]" {
            if !replaced {
                out.push_str(&block);
                replaced = true;
            }
            in_zed = true;
            continue;
        }
        if in_zed && trimmed.starts_with('[') && trimmed.ends_with(']') {
            in_zed = false;
            out.push('\n');
        }
        if !in_zed {
            out.push_str(line);
            out.push('\n');
        }
    }
    if !replaced {
        if !out.is_empty() && !out.ends_with("\n\n") {
            if !out.ends_with('\n') {
                out.push('\n');
            }
            out.push('\n');
        }
        out.push_str(&block);
    }
    let changed = out != raw;
    (out, changed)
}

pub(crate) fn render_install_json(records: &[InstallRecord], dry_run: bool, bin: &str) -> String {
    let mut w = JsonWriter::with_capacity(512);
    w.begin_obj();
    w.field_str("schema", "zedc.mcp_install.v1");
    w.field_bool("dry_run", dry_run);
    w.field_str("binary", bin);
    w.field_usize("detected_count", records.len());
    w.begin_field_arr("harnesses");
    for rec in records {
        w.begin_obj();
        w.field_str("harness", rec.harness);
        w.field_str("detected_dir", &rec.detected_dir.to_string_lossy());
        w.field_str("config_path", &rec.config_path.to_string_lossy());
        w.field_str("status", rec.status.label());
        if let Some(note) = &rec.note {
            w.field_str("note", note);
        }
        w.end_obj();
    }
    w.end_arr();
    w.field_str(
        "next_step",
        "Restart your agent harnesses so they can see the Zed MCP server.",
    );
    w.end_obj();
    w.finish()
}

pub(crate) fn render_install_text(records: &[InstallRecord], dry_run: bool, bin: &str) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    if records.is_empty() {
        let _ = writeln!(
            out,
            "No supported AI agent harness directories were found on this machine."
        );
        let _ = writeln!(
            out,
            "Checked standard OS locations for Claude Code, Codex CLI, Gemini CLI, Google Antigravity, Cursor, Windsurf, Claude Desktop, VS Code, OpenCode, Cline, and Roo Code."
        );
        let _ = write!(
            out,
            "Once an agent harness is installed, re-run `zedc mcp install` (or configure `{bin} mcp --root .` manually; see https://github.com/ZedPL/zedc/blob/main/INSTALL.md)."
        );
        return out;
    }
    let verb = if dry_run {
        "Detected AI agent harnesses (dry run — no files modified):"
    } else {
        "Detected AI agent harnesses and installed the Zed MCP server:"
    };
    let _ = writeln!(out, "{verb}");
    let mut active = 0usize;
    for rec in records {
        let _ = write!(
            out,
            "  [{}] {} (dir: {}) -> {}",
            rec.status.label(),
            rec.harness,
            rec.detected_dir.display(),
            rec.config_path.display()
        );
        if let Some(note) = &rec.note {
            let _ = write!(out, " ({note})");
        }
        out.push('\n');
        if matches!(
            rec.status,
            InstallStatus::Installed
                | InstallStatus::AlreadyConfigured
                | InstallStatus::WouldInstall
        ) {
            active += 1;
        }
    }
    out.push('\n');
    if dry_run {
        let _ = write!(
            out,
            "Dry run complete ({active} harness(es) ready). Re-run without `--dry-run` to apply."
        );
    } else {
        let _ = write!(
            out,
            "Configured the Zed MCP server (`{bin} mcp`) in {active} agent harness(es).\nPlease restart your agent harnesses so they can see the Zed MCP server."
        );
    }
    out
}
