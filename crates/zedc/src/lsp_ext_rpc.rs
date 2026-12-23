//! Extended LSP 3.17 RPC handlers (`textDocument/codeAction`, expanded `initialize`
//! capabilities, and trigger-aware completions for `@`, `::`, `*.`, and `#`).

#![forbid(unsafe_code)]

use zed_driver::{JsonWriter, LspWorkspaceSession, SEMANTIC_TOKEN_TYPES};

use crate::lsp_json::{JsonVal, LineIndex, RpcId, line_span_at};
use crate::lsp_session_rpc::{
    begin_rpc_response, byte_offset_to_utf16_pos, extract_position, sync_doc_from_params,
};

/// Writes semantic LSP capabilities (`hoverProvider`, `definitionProvider`,
/// `inlayHintProvider`, `codeActionProvider`, expanded `completionProvider`
/// triggers, and `semanticTokensProvider`) inside `initialize.result.capabilities`.
pub(crate) fn write_semantic_capabilities(w: &mut JsonWriter) {
    w.field_bool("hoverProvider", true);
    w.field_bool("definitionProvider", true);
    w.field_bool("inlayHintProvider", true);
    w.field_bool("codeActionProvider", true);
    w.begin_field_obj("completionProvider");
    w.begin_field_arr("triggerCharacters");
    for trig in [".", "?", ":", "@", "#"] {
        w.str_val(trig);
    }
    w.end_arr();
    w.field_bool("resolveProvider", false);
    w.end_obj();
    w.begin_field_obj("semanticTokensProvider");
    w.begin_field_obj("legend");
    w.begin_field_arr("tokenTypes");
    for &tt in SEMANTIC_TOKEN_TYPES {
        w.str_val(tt);
    }
    w.end_arr();
    w.begin_field_arr("tokenModifiers");
    w.str_val("declaration");
    w.end_arr();
    w.end_obj();
    w.field_bool("full", true);
    w.end_obj();
}

/// Trigger-specific built-in completion candidate for `@`, `::`, `*.`, and `#`.
pub(crate) struct TriggerCompletion {
    pub(crate) label: &'static str,
    pub(crate) kind_code: usize,
    pub(crate) detail: &'static str,
}

const ANNOT_COMPLETIONS: &[(&str, &str)] = &[
    ("sentinel", "@sentinel — explicit in-domain fallback value"),
    (
        "idempotentWrite",
        "@idempotentWrite — replay-safe write effect",
    ),
    ("intrinsic", "@intrinsic — compiler target intrinsic"),
    (
        "equivalent",
        "@equivalent — verified equivalent branch switch",
    ),
    (
        "cryptosafe",
        "@cryptosafe — constant-time secret-flow guard",
    ),
    ("noAlloc", "@noAlloc — forbid heap allocation"),
    ("noHeap", "@noHeap — forbid heap references"),
    ("pure", "@pure — zero external effects"),
    ("foreign", "@foreign — external C FFI declaration"),
    ("inline", "@inline — request function inlining"),
    ("noInline", "@noInline — inhibit function inlining"),
    ("export", "@export — export C ABI symbol"),
];

const READ_FACET_COMPLETIONS: &[(&str, &str)] = &[
    ("shape", "::shape — tensor/collection dimensions"),
    ("chars", "::chars — Unicode scalar view"),
    ("nfc", "::nfc — Unicode Normalization Form C"),
    ("nfd", "::nfd — Unicode Normalization Form D"),
    ("nfkc", "::nfkc — Unicode Normalization Form KC"),
    ("nfkd", "::nfkd — Unicode Normalization Form KD"),
    ("len", "::len — static/runtime length facet"),
    ("domain", "::domain — refinement domain facet"),
    ("frames", "::frames — loop lookback frame history"),
    ("units", "::units — physical dimensional units"),
    ("cost", "::cost — static complexity/cost facet"),
    ("plan", "::plan — query/fusion execution plan"),
];

const DOT_ASSIGN_COMPLETIONS: &[(&str, &str)] = &[
    ("push", "(T) -> [T] — append element in place when RC == 1"),
    ("pop", "() -> ([T], T) | #empty — pop trailing element"),
    (
        "set",
        "(int, T) -> [T] — update element in place when RC == 1",
    ),
    ("remove", "(K) -> Map(K, V) — remove key"),
    ("insert", "(T) -> Set(T) — insert element"),
    ("clear", "() -> Self — clear collection"),
    ("concat", "([T]) -> [T] — concatenate sequence"),
    ("union", "(Set(T)) -> Set(T) — set union"),
    ("intersect", "(Set(T)) -> Set(T) — set intersection"),
    ("diff", "(Set(T)) -> Set(T) — set difference"),
    ("sort", "(...) -> [T] — deterministic sort"),
    ("where", "(T -> bool) -> Map/Seq — keep matching elements"),
    ("whereMap", "(T -> U | #none) -> [U] — map and keep present"),
];

const ATOM_COMPLETIONS: &[(&str, &str)] = &[
    (
        "outOfBounds",
        "#outOfBounds — index outside collection bounds",
    ),
    ("notFound", "#notFound — missing key or lookup target"),
    (
        "divByZero",
        "#divByZero — Euclidean integer division by zero",
    ),
    ("empty", "#empty — empty collection failure atom"),
    ("none", "#none — absent optional value atom"),
    ("ok", "#ok(V) — success payload atom"),
    ("err", "#err(E) — error payload atom"),
    ("syntaxError", "#syntaxError(...) — grammar parse failure"),
    ("collision", "#collision — non-injective key collision"),
    ("timeout", "#timeout — deadline exceeded"),
    ("cancelled", "#cancelled — structured cancellation"),
];

/// Returns trigger-aware completions when the cursor sits after `@`, `::`, `*.`, or `#`.
#[must_use]
pub(crate) fn collect_trigger_completions(
    src: &str,
    line: usize,
    scalar_col: usize,
) -> Vec<TriggerCompletion> {
    let Some(span) = line_span_at(src, line) else {
        return Vec::new();
    };
    let line_text = span.text;
    let byte_col = line_text
        .char_indices()
        .nth(scalar_col)
        .map_or(line_text.len(), |(b, _)| b);
    let prefix_start = line_text[..byte_col]
        .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .map_or(0, |i| i + 1);
    let prefix = &line_text[prefix_start..byte_col];
    let before = line_text[..prefix_start].trim_end_matches([' ', '\t']);

    let (catalog, kind_code): (&[(&str, &str)], usize) = if line_text[..prefix_start].ends_with('@')
    {
        (ANNOT_COMPLETIONS, 6)
    } else if line_text[..prefix_start].ends_with('#') {
        (ATOM_COMPLETIONS, 20)
    } else if before.ends_with("::") {
        (READ_FACET_COMPLETIONS, 5)
    } else if before.ends_with("*.") {
        (DOT_ASSIGN_COMPLETIONS, 2)
    } else {
        return Vec::new();
    };
    catalog
        .iter()
        .filter(|(lbl, _)| lbl.starts_with(prefix))
        .map(|&(label, detail)| TriggerCompletion {
            label,
            kind_code,
            detail,
        })
        .collect()
}

struct RenderedAction {
    title: String,
    is_preferred: bool,
    edits: Vec<(usize, usize, String)>,
}

/// Handles LSP 3.17 `"textDocument/codeAction"`, surfacing compiler repairs
/// (`W_SILENT_SENTINEL`, `W_REDUNDANT_SENTINEL`, `E_MISPLACED_SENTINEL`, etc.)
/// plus context-diagnostic quick-fixes as `WorkspaceEdit`s.
pub(crate) fn handle_code_action(
    session: &mut LspWorkspaceSession,
    docs: &zed_hash::FastHashMap<String, String>,
    id: &RpcId,
    params: Option<&JsonVal>,
) -> String {
    let (uri, src) = match sync_doc_from_params(session, docs, id, params) {
        Ok(v) => v,
        Err(r) => return r,
    };
    let idx = LineIndex::new(&src);
    let (range_start, range_end) = extract_byte_range(&src, &idx, params);
    let mut actions = collect_session_repair_actions(session, &uri, range_start, range_end);
    append_context_quick_fixes(&src, &idx, params, range_start, range_end, &mut actions);
    encode_code_actions_response(id, &uri, &src, &actions)
}

fn extract_byte_range(src: &str, idx: &LineIndex, params: Option<&JsonVal>) -> (usize, usize) {
    let Some(range) = params.and_then(|p| p.get("range")) else {
        return (0, src.len());
    };
    let s = extract_position(range.get("start"))
        .map_or(0, |(l, c)| idx.lsp_pos_to_byte_offset(src, l, c));
    let e = extract_position(range.get("end"))
        .map_or(s, |(l, c)| idx.lsp_pos_to_byte_offset(src, l, c))
        .max(s);
    (s, e)
}

fn collect_session_repair_actions(
    session: &LspWorkspaceSession,
    uri: &str,
    range_start: usize,
    range_end: usize,
) -> Vec<RenderedAction> {
    let diags = session.unit_diagnostics(uri).unwrap_or(&[]);
    let mut actions = Vec::new();
    for diag in diags {
        let overlaps = diag.labels.is_empty()
            || diag.labels.iter().any(|l| {
                let s = l.span.start.0 as usize;
                let e = l.span.end.0 as usize;
                s <= range_end && e >= range_start
            });
        if !overlaps {
            continue;
        }
        for (idx, rep) in diag.repairs.iter().enumerate() {
            let edits = rep
                .edits
                .iter()
                .map(|ed| {
                    (
                        ed.span.start.0 as usize,
                        ed.span.end.0 as usize,
                        ed.replacement.clone(),
                    )
                })
                .collect();
            actions.push(RenderedAction {
                title: rep.description.clone(),
                is_preferred: idx == 0,
                edits,
            });
        }
    }
    actions
}

fn append_context_quick_fixes(
    src: &str,
    idx: &LineIndex,
    params: Option<&JsonVal>,
    range_start: usize,
    range_end: usize,
    actions: &mut Vec<RenderedAction>,
) {
    let filter_needle = concat!(".", "filter(");
    if let Some(ctx_diags) = params
        .and_then(|p| p.get("context"))
        .and_then(|c| c.get("diagnostics"))
        .and_then(JsonVal::as_arr)
    {
        for d in ctx_diags {
            let code = d.get("code").and_then(JsonVal::as_str).unwrap_or("");
            let (ds, de) = extract_byte_range(src, idx, Some(d));
            if ds > range_end || de < range_start {
                continue;
            }
            if code == "W_SILENT_SENTINEL" && !has_edit_containing(actions, ds, "@sentinel") {
                actions.push(RenderedAction {
                    title: "Insert `@sentinel ` before fallback value".to_owned(),
                    is_preferred: true,
                    edits: vec![(ds, ds, "@sentinel ".to_owned())],
                });
                actions.push(RenderedAction {
                    title: "Rewrite fallback to disjoint domain atom `#domainErr`".to_owned(),
                    is_preferred: false,
                    edits: vec![(ds, de, "#domainErr".to_owned())],
                });
            } else if code == "W_REDUNDANT_SENTINEL" && !has_edit_containing(actions, ds, "") {
                let end = if src.get(ds..).is_some_and(|r| r.starts_with("@sentinel ")) {
                    ds + "@sentinel ".len()
                } else if src.get(ds..).is_some_and(|r| r.starts_with("@sentinel")) {
                    ds + "@sentinel".len()
                } else {
                    de
                };
                actions.push(RenderedAction {
                    title: "Remove redundant `@sentinel` annotation".to_owned(),
                    is_preferred: true,
                    edits: vec![(ds, end, String::new())],
                });
            }
        }
    }
    let scan_lo = src.floor_char_boundary(range_start.saturating_sub(filter_needle.len()));
    let scan_hi = src.ceil_char_boundary((range_end + filter_needle.len()).min(src.len()));
    if let Some(window) = src.get(scan_lo..scan_hi) {
        let mut off = 0usize;
        while let Some(rel) = window[off..].find(filter_needle) {
            let pos = scan_lo + off + rel;
            let end = pos + filter_needle.len();
            if pos <= range_end
                && end >= range_start
                && !has_edit_containing(actions, pos, ".where(")
            {
                actions.push(RenderedAction {
                    title: format!("Replace `{filter_needle}` with `.where(`"),
                    is_preferred: true,
                    edits: vec![(pos, end, ".where(".to_owned())],
                });
            }
            off += rel + filter_needle.len();
        }
    }
}

fn has_edit_containing(actions: &[RenderedAction], start: usize, needle: &str) -> bool {
    actions.iter().any(|a| {
        a.edits.iter().any(|(s, _, txt)| {
            *s == start
                && (needle.is_empty() && txt.is_empty()
                    || (!needle.is_empty() && txt.contains(needle)))
        })
    })
}

fn encode_code_actions_response(
    id: &RpcId,
    uri: &str,
    src: &str,
    actions: &[RenderedAction],
) -> String {
    let mut w = begin_rpc_response(128 + actions.len() * 192, id);
    w.begin_field_arr("result");
    for act in actions {
        w.begin_obj();
        w.field_str("title", &act.title);
        w.field_str("kind", "quickfix");
        w.field_bool("isPreferred", act.is_preferred);
        w.begin_field_obj("edit");
        w.begin_field_obj("changes");
        w.begin_field_arr(uri);
        for &(sb, eb, ref new_text) in &act.edits {
            let (sl, sc) = byte_offset_to_utf16_pos(src, sb);
            let (el, ec) = byte_offset_to_utf16_pos(src, eb.max(sb));
            w.begin_obj();
            w.begin_field_obj("range");
            w.begin_field_obj("start");
            w.field_usize("line", sl);
            w.field_usize("character", sc);
            w.end_obj();
            w.begin_field_obj("end");
            w.field_usize("line", el);
            w.field_usize("character", ec);
            w.end_obj();
            w.end_obj();
            w.field_str("newText", new_text);
            w.end_obj();
        }
        w.end_arr();
        w.end_obj();
        w.end_obj();
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

#[cfg(test)]
#[path = "lsp_sync_tests.rs"]
mod sync_tests;
