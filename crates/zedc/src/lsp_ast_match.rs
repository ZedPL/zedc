//! LSP (`zed/astSearch`), MCP (`lsp_ast_match`), and CLI JSON parameter parsing
//! and response dispatch for the Ch. VI.6 typed AST pattern & signature matcher.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::Result;
use clap::Args;
use zed_driver::ast_match::{
    AstMatchRequest, DEFAULT_MAX_FILES, PatError, QueryKind, SigTypeMode, SlotConstraint,
    WherePred, ast_match_with_session, render_ast_match_json, write_ast_match_response_fields,
};
use zed_driver::{JsonWriter, LspWorkspaceSession, SyntaxMode};
use zed_hash::FastHashMap;

use crate::lsp_ast_match_parse::{collect_str_arr, parse_slots_val, parse_where_val};
use crate::lsp_json::{JsonVal, RpcId, parse_json};
use crate::lsp_session_rpc::{begin_rpc_response, json_rpc_error};
use crate::lsp_workspace::file_uri_to_path;
use crate::mcp_lsp_bridge::McpLspBridge;
use crate::mcp_patch_rpc::resolve_confined_mcp_path;

/// Writes `experimental.zedAstSearch` capability metadata inside LSP `initialize`.
pub(crate) fn write_ast_search_experimental(w: &mut JsonWriter) {
    w.begin_field_obj("zedAstSearch");
    w.field_str("method", "zed/astSearch");
    w.field_bool("signatureMatching", true);
    w.field_bool("uniqueSymbols", true);
    w.field_usize("maxDefaultFiles", DEFAULT_MAX_FILES);
    w.end_obj();
}

/// Handles LSP `"zed/astSearch"` JSON-RPC requests against the live `LspWorkspaceSession`.
pub(crate) fn handle_lsp_ast_search(
    session: &mut LspWorkspaceSession,
    open_docs: &FastHashMap<String, String>,
    workspace_roots: &[PathBuf],
    id: &RpcId,
    params: Option<&JsonVal>,
    syntax_mode: SyntaxMode,
) -> String {
    let default_root = workspace_roots.first().map(PathBuf::as_path);
    let req = match parse_ast_match_request(params, default_root, syntax_mode, None) {
        Ok(r) => r,
        Err(err) => return json_rpc_error(id, -32602, &err.to_string()),
    };
    let overlays = open_docs_to_overlays(open_docs);
    let resp = match ast_match_with_session(&req, Some(&*session), &overlays) {
        Ok(r) => r,
        Err(err) => return json_rpc_error(id, -32602, &err.to_string()),
    };
    let mut w = begin_rpc_response(512 + resp.matches.len() * 256, id);
    w.begin_field_obj("result");
    write_ast_match_response_fields(&mut w, &resp);
    w.end_obj();
    w.end_obj();
    w.finish()
}

fn open_docs_to_overlays(open_docs: &FastHashMap<String, String>) -> BTreeMap<PathBuf, String> {
    let mut overlays = BTreeMap::new();
    for (uri, text) in open_docs {
        let pb = file_uri_to_path(uri).unwrap_or_else(|| PathBuf::from(uri));
        let canon = std::fs::canonicalize(&pb).unwrap_or(pb);
        overlays.insert(canon, text.clone());
    }
    overlays
}

/// Handles MCP `"lsp_ast_match"` tool calls with strict root confinement and live open overlays.
pub(crate) fn handle_mcp_ast_match(
    bridge: &mut McpLspBridge,
    args: Option<&JsonVal>,
) -> Result<String> {
    if let Some(file) = args.and_then(|a| a.get("file")).and_then(JsonVal::as_str) {
        let content = args
            .and_then(|a| a.get("content"))
            .and_then(JsonVal::as_str);
        let _ = bridge.sync_document(file, content)?;
    }
    let root = bridge.workspace_root.clone();
    let req = parse_ast_match_request(
        args,
        root.as_deref(),
        SyntaxMode::DotAssign,
        root.as_deref(),
    )
    .map_err(|e| anyhow::anyhow!("{e}"))?;
    let overlays = open_docs_to_overlays(bridge.lsp.open_docs());
    let resp = ast_match_with_session(&req, Some(bridge.lsp.session()), &overlays)
        .map_err(|e| anyhow::anyhow!("{e}"))?;
    Ok(render_ast_match_json(&resp))
}

/// Parses a JSON `slots` object string for CLI `--slots-json`.
pub(crate) fn parse_slots_json(raw: &str) -> Result<BTreeMap<String, SlotConstraint>> {
    let val = parse_json(raw).map_err(|e| anyhow::anyhow!("invalid --slots-json: {e}"))?;
    parse_slots_val(&val).map_err(|e| anyhow::anyhow!("{e}"))
}

/// Parses a JSON `where` array string for CLI `--where-json`.
pub(crate) fn parse_where_json(raw: &str) -> Result<Vec<WherePred>> {
    let val = parse_json(raw).map_err(|e| anyhow::anyhow!("invalid --where-json: {e}"))?;
    parse_where_val(&val).map_err(|e| anyhow::anyhow!("{e}"))
}

/// Parses an LSP/MCP JSON parameter object into an [`AstMatchRequest`].
pub(crate) fn parse_ast_match_request(
    params: Option<&JsonVal>,
    default_root: Option<&Path>,
    syntax_mode: SyntaxMode,
    confine_root: Option<&Path>,
) -> Result<AstMatchRequest, PatError> {
    let Some(obj) = params.and_then(JsonVal::as_obj) else {
        return Err(PatError::new(
            "E_PAT_SYNTAX",
            "expected JSON object parameters with `pattern` and/or `signature`",
        ));
    };
    let mut req = AstMatchRequest {
        syntax_mode,
        ..AstMatchRequest::default()
    };
    req.pattern = obj
        .get("pattern")
        .and_then(JsonVal::as_str)
        .map(str::to_owned);
    req.signature = obj
        .get("signature")
        .and_then(JsonVal::as_str)
        .map(str::to_owned);
    if let Some(k) = obj.get("kind").and_then(JsonVal::as_str) {
        req.kind = QueryKind::parse(k)
            .ok_or_else(|| PatError::new("E_PAT_SYNTAX", format!("unknown pattern kind `{k}`")))?;
    }
    if let Some(arr) = obj.get("decl_kinds").and_then(JsonVal::as_arr) {
        req.decl_kinds = collect_str_arr(arr);
    }
    if let Some(slots_v) = obj.get("slots") {
        req.slots = parse_slots_val(slots_v)?;
    }
    if let Some(where_v) = obj.get("where") {
        req.where_clauses = parse_where_val(where_v)?;
    }
    if let Some(ord) = obj.get("ordered").and_then(JsonVal::as_bool) {
        req.ordered = Some(ord);
    }
    if let Some(tm) = obj.get("type_mode").and_then(JsonVal::as_str) {
        req.sig_type_mode = SigTypeMode::parse(tm).ok_or_else(|| {
            PatError::new(
                "E_PAT_SYNTAX",
                format!("unknown signature type_mode `{tm}`"),
            )
        })?;
    }
    parse_scope_and_limits(obj, default_root, confine_root, &mut req)?;
    parse_semantic_flags(obj, &mut req);
    Ok(req)
}

fn parse_scope_and_limits(
    obj: &FastHashMap<String, JsonVal>,
    default_root: Option<&Path>,
    confine_root: Option<&Path>,
    req: &mut AstMatchRequest,
) -> Result<(), PatError> {
    if let Some(raw_root) = obj.get("root").and_then(JsonVal::as_str) {
        req.root = Some(resolve_checked_path(raw_root, confine_root)?);
    } else if let Some(def) = default_root {
        req.root = Some(std::fs::canonicalize(def).unwrap_or_else(|_| def.to_path_buf()));
    }
    if let Some(arr) = obj.get("globs").and_then(JsonVal::as_arr) {
        req.globs = collect_str_arr(arr);
    }
    if let Some(arr) = obj.get("files").and_then(JsonVal::as_arr) {
        for item in arr {
            if let Some(raw) = item.as_str() {
                req.files.push(resolve_checked_path(raw, confine_root)?);
            }
        }
    }
    if let Some(file) = obj.get("file").and_then(JsonVal::as_str) {
        req.files.push(resolve_checked_path(file, confine_root)?);
    }
    if let Some(n) = obj.get("max_files").and_then(JsonVal::as_usize) {
        req.max_files = n;
    }
    if let Some(n) = obj.get("max_matches").and_then(JsonVal::as_usize) {
        req.max_matches = n;
    }
    if let Some(n) = obj.get("offset").and_then(JsonVal::as_usize) {
        req.offset = n;
    }
    if let Some(n) = obj.get("max_backtrack_steps").and_then(JsonVal::as_usize) {
        req.max_backtrack_steps = n.max(1);
    }
    Ok(())
}

fn parse_semantic_flags(obj: &FastHashMap<String, JsonVal>, req: &mut AstMatchRequest) {
    if let Some(b) = obj.get("include_types").and_then(JsonVal::as_bool) {
        req.include_types = b;
    }
    if let Some(b) = obj.get("include_defs").and_then(JsonVal::as_bool) {
        req.include_defs = b;
    }
    if let Some(b) = obj.get("pure_only").and_then(JsonVal::as_bool) {
        req.pure_only = b;
    }
    if let Some(b) = obj.get("no_writes").and_then(JsonVal::as_bool) {
        req.no_writes = b;
    }
    if let Some(b) = obj.get("exported_only").and_then(JsonVal::as_bool) {
        req.exported_only = b;
    }
    if let Some(s) = obj.get("receiver_type").and_then(JsonVal::as_str) {
        req.receiver_type = Some(s.to_owned());
    }
    if let Some(s) = obj.get("return_overlaps").and_then(JsonVal::as_str) {
        req.return_overlaps = Some(s.to_owned());
    }
}

fn resolve_checked_path(raw: &str, confine_root: Option<&Path>) -> Result<PathBuf, PatError> {
    let pb = if raw.starts_with("file://") {
        file_uri_to_path(raw)
            .ok_or_else(|| PatError::new("E_PAT_SYNTAX", format!("invalid file URI `{raw}`")))?
    } else {
        PathBuf::from(raw)
    };
    let Some(root) = confine_root else {
        return Ok(std::fs::canonicalize(&pb).unwrap_or(pb));
    };
    resolve_confined_mcp_path(root, &pb)
        .map_err(|e| PatError::new("E_PAT_SYNTAX", format!("path escapes MCP root: {e}")))
}

/// CLI flags augmented onto `zedc query` for Ch. VI.6 AST & signature matching.
#[derive(Debug, Args)]
pub(crate) struct AstMatchQueryOptions {
    /// Structural AST pattern using self-delimited `${...}` metavariables.
    #[arg(long = "ast-match", value_name = "PATTERN")]
    pub(crate) ast_match: Option<String>,
    /// Type-signature pattern (e.g. `($T, int) -> $R | #outOfBounds`).
    #[arg(long = "sig-match", value_name = "SIG")]
    pub(crate) sig_match: Option<String>,
    /// Pattern root (`auto|expr|stmt|stmts|decl|type|pat|arm|else_arm|annot|unit|signature`).
    #[arg(long = "kind", value_name = "KIND", default_value = "auto")]
    pub(crate) kind: String,
    /// Per-slot constraints as a JSON object (`{"$tag":{"in":["#outOfBounds"]}}`).
    #[arg(long = "slots-json", value_name = "JSON")]
    pub(crate) slots_json: Option<String>,
    /// Cross-slot relations as a JSON array (`[{"same_symbol":["$p","$b"]}]`).
    #[arg(long = "where-json", value_name = "JSON")]
    pub(crate) where_json: Option<String>,
    /// Workspace root directory to scan recursively for `.zed` files.
    #[arg(long = "root", value_name = "DIR")]
    pub(crate) root: Option<PathBuf>,
    /// Workspace-relative glob filter (repeatable).
    #[arg(long = "glob", value_name = "GLOB")]
    pub(crate) globs: Vec<String>,
    /// Maximum matches returned (default `1000`).
    #[arg(long = "max-matches", value_name = "N", default_value_t = 1000)]
    pub(crate) max_matches: usize,
    /// Attach resolved `inferred_type` on captures.
    #[arg(long = "include-types")]
    pub(crate) include_types: bool,
    /// Attach resolved `def_location` on symbol captures.
    #[arg(long = "include-defs")]
    pub(crate) include_defs: bool,
    /// Restrict matches to exported (non-local) declarations.
    #[arg(long = "exported-only")]
    pub(crate) exported_only: bool,
    /// Signature matching mode (`structural|subtype|union_contains`).
    #[arg(long = "type-mode", value_name = "MODE", default_value = "structural")]
    pub(crate) type_mode: String,
}

/// Runs `zedc query --ast-match` / `--sig-match` and formats JSON or plain text output.
pub(crate) fn cmd_ast_match_query(
    opts: AstMatchQueryOptions,
    file: Option<PathBuf>,
    pure_only: bool,
    no_writes: bool,
    dot_assign: bool,
    json: bool,
) -> Result<String> {
    let kind = QueryKind::parse(&opts.kind)
        .ok_or_else(|| anyhow::anyhow!("unknown --kind `{}`", opts.kind))?;
    let sig_type_mode = SigTypeMode::parse(&opts.type_mode)
        .ok_or_else(|| anyhow::anyhow!("unknown --type-mode `{}`", opts.type_mode))?;
    let slots = match opts.slots_json.as_deref() {
        Some(raw) => parse_slots_json(raw)?,
        None => BTreeMap::new(),
    };
    let where_clauses = match opts.where_json.as_deref() {
        Some(raw) => parse_where_json(raw)?,
        None => Vec::new(),
    };
    let mut files = Vec::new();
    if let Some(f) = file {
        files.push(f);
    }
    let req = AstMatchRequest {
        pattern: opts.ast_match,
        signature: opts.sig_match,
        kind,
        slots,
        where_clauses,
        sig_type_mode,
        root: opts.root,
        globs: opts.globs,
        files,
        max_matches: opts.max_matches,
        include_types: opts.include_types,
        include_defs: opts.include_defs,
        pure_only,
        no_writes,
        exported_only: opts.exported_only,
        syntax_mode: crate::syntax_mode_flag(dot_assign),
        ..AstMatchRequest::default()
    };
    let resp =
        zed_driver::ast_match::ast_match_workspace(&req).map_err(|e| anyhow::anyhow!("{e}"))?;
    if json {
        Ok(render_ast_match_json(&resp))
    } else {
        Ok(zed_driver::ast_match::render_ast_match_text(&resp))
    }
}
