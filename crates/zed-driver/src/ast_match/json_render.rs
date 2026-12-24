//! Deterministic JSON and CLI text renderers for Ch. VI.6 `AstMatchResponse`.

#![forbid(unsafe_code)]

use crate::agent_json::JsonWriter;

use super::{AstMatchEntry, AstMatchResponse, CaptureRecord, DefLocation};

/// Renders an [`AstMatchResponse`] as a deterministic JSON string (Ch. VI.6 §6.6).
#[must_use]
pub fn render_ast_match_json(resp: &AstMatchResponse) -> String {
    let mut w = JsonWriter::with_capacity(512);
    w.begin_obj();
    write_ast_match_response_fields(&mut w, resp);
    w.end_obj();
    w.finish()
}

/// Writes the fields of an [`AstMatchResponse`] into an open [`JsonWriter`] object.
pub fn write_ast_match_response_fields(w: &mut JsonWriter, resp: &AstMatchResponse) {
    w.field_str("query_kind", &resp.query_kind);
    w.field_usize("files_scanned", resp.files_scanned);
    w.field_usize("files_parsed", resp.files_parsed);
    w.field_usize("files_typechecked", resp.files_typechecked);
    w.field_usize("total_matches", resp.total_matches);
    w.field_bool("truncated", resp.truncated);
    w.key("matches");
    w.begin_arr();
    for entry in &resp.matches {
        write_match_entry_json(w, entry);
    }
    w.end_arr();
}

fn write_match_entry_json(w: &mut JsonWriter, entry: &AstMatchEntry) {
    w.begin_obj();
    for (sym_key, rec) in &entry.entries {
        w.key(sym_key);
        write_capture_record_json(w, rec);
    }
    w.end_obj();
}

fn write_capture_record_json(w: &mut JsonWriter, rec: &CaptureRecord) {
    w.begin_obj();
    w.field_str("file", &rec.file);
    w.field_str("uri", &rec.uri);
    w.field_u64("line", u64::from(rec.line));
    w.field_u64("col", u64::from(rec.col));
    w.field_u64("end_line", u64::from(rec.end_line));
    w.field_u64("end_col", u64::from(rec.end_col));
    w.field_usize("char_offset", rec.char_offset);
    w.field_usize("end_char_offset", rec.end_char_offset);
    w.field_usize("byte_offset", rec.byte_offset);
    w.field_usize("end_byte_offset", rec.end_byte_offset);
    w.key("lsp_range");
    w.begin_obj();
    w.key("start");
    w.begin_obj();
    w.field_u64("line", u64::from(rec.lsp_start.line));
    w.field_u64("character", u64::from(rec.lsp_start.character));
    w.end_obj();
    w.key("end");
    w.begin_obj();
    w.field_u64("line", u64::from(rec.lsp_end.line));
    w.field_u64("character", u64::from(rec.lsp_end.character));
    w.end_obj();
    w.end_obj();
    w.field_str("span", &rec.span);
    w.field_str("ast_kind", &rec.ast_kind);
    if let Some(enc) = &rec.enclosing_symbol {
        w.field_str("enclosing_symbol", enc);
    }
    if let Some(h) = &rec.file_hash {
        w.field_str("file_hash", h);
    }
    if let Some(ty) = &rec.inferred_type {
        w.field_str("inferred_type", ty);
    }
    if let Some(inf) = rec.inferred {
        w.field_bool("inferred", inf);
    }
    if let Some(dl) = &rec.def_location {
        write_def_location_json(w, dl);
    }
    if let Some(p) = rec.present {
        w.field_bool("present", p);
    }
    if let Some(cnt) = rec.matched_count {
        w.field_usize("matched_count", cnt);
    }
    if let Some(elems) = &rec.elements {
        w.key("elements");
        w.begin_arr();
        for el in elems {
            write_capture_record_json(w, el);
        }
        w.end_arr();
    }
    w.end_obj();
}

fn write_def_location_json(w: &mut JsonWriter, dl: &DefLocation) {
    w.key("def_location");
    w.begin_obj();
    w.field_str("file", &dl.file);
    w.field_str("uri", &dl.uri);
    w.field_u64("line", u64::from(dl.line));
    w.field_u64("col", u64::from(dl.col));
    w.end_obj();
}

/// Renders an [`AstMatchResponse`] as concise human-readable text for CLI output.
#[must_use]
pub fn render_ast_match_text(resp: &AstMatchResponse) -> String {
    let mut out = format!(
        "ast-match ({}): {} matches ({} scanned, {} parsed, {} typechecked{})\n",
        resp.query_kind,
        resp.total_matches,
        resp.files_scanned,
        resp.files_parsed,
        resp.files_typechecked,
        if resp.truncated { ", truncated" } else { "" },
    );
    for entry in &resp.matches {
        let Some(root) = entry.root() else { continue };
        let enc = root
            .enclosing_symbol
            .as_deref()
            .map_or_else(String::new, |e| format!(" [{e}]"));
        let ty = root
            .inferred_type
            .as_deref()
            .map_or_else(String::new, |t| format!(" : {t}"));
        let one_line = root.span.lines().next().unwrap_or("").trim();
        out.push_str(&format!(
            "{}:{}:{}{enc}{ty}  {one_line}\n",
            root.file, root.line, root.col
        ));
    }
    out
}
