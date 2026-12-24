//! Whole-codebase two-phase `O(N log N)` AST pattern & type-signature scanner (Ch. VI.6 §6.7).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
type CandidateFile<'a> = (PathBuf, String, String, Option<&'a str>);

use std::path::{Path, PathBuf};

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

use crate::lsp_session::LspWorkspaceSession;
use crate::middle_end::MiddleEndLevel;
use crate::pipeline::{CompileConfig, compile_source_with_mode};

use super::matcher::{match_ast_in_source, match_compiled_unit};
use super::pattern_parse::{CompiledPattern, compile_pattern};
use super::sig_match::{CompiledSigPattern, compile_sig_pattern, match_signature_in_unit};
use super::{
    AstMatchEntry, AstMatchRequest, AstMatchResponse, PatError, QueryKind, match_simple_pattern,
};

/// Runs an AST pattern and/or type-signature query against a single in-memory source string.
pub fn ast_match_source(
    uri: &str,
    file: &str,
    source: &str,
    req: &AstMatchRequest,
) -> Result<AstMatchResponse, PatError> {
    let (pat, sig, resolved_kind) = compile_request(req)?;
    if let Some(p) = &pat
        && !p.prefilter_matches(source)
    {
        return Ok(empty_response(resolved_kind, 1, 0, 0));
    }
    let mut hits = Vec::new();
    let mut parsed_cnt = 0usize;
    let mut typed_cnt = 0usize;
    run_single_file(
        uri,
        file,
        source,
        pat.as_ref(),
        sig.as_ref(),
        req,
        None,
        &mut parsed_cnt,
        &mut typed_cnt,
        &mut hits,
    );
    Ok(finalize_response(
        resolved_kind,
        1,
        parsed_cnt,
        typed_cnt,
        false,
        hits,
        req,
    ))
}

/// Runs a whole-workspace two-phase AST pattern and/or type-signature search.
pub fn ast_match_workspace(req: &AstMatchRequest) -> Result<AstMatchResponse, PatError> {
    ast_match_with_session(req, None, &BTreeMap::new())
}

/// Runs a whole-workspace search integrating live LSP session snapshots and unsaved overlays.
pub fn ast_match_with_session(
    req: &AstMatchRequest,
    session: Option<&LspWorkspaceSession>,
    overlays: &BTreeMap<PathBuf, String>,
) -> Result<AstMatchResponse, PatError> {
    let (pat, sig, resolved_kind) = compile_request(req)?;
    let (targets, hit_file_cap) = collect_target_entries(req, overlays);
    let files_scanned = targets.len();
    let mut files_parsed = 0usize;
    let mut files_typechecked = 0usize;
    let mut hits = Vec::new();

    for (path, label, uri, opt_overlay) in targets {
        let owned_src;
        let source = match opt_overlay {
            Some(s) => s,
            None => {
                let Ok(s) = std::fs::read_to_string(&path) else {
                    continue;
                };
                owned_src = s;
                owned_src.as_str()
            }
        };
        if let Some(p) = &pat
            && !p.prefilter_matches(source)
        {
            continue;
        }
        run_single_file(
            &uri,
            &label,
            source,
            pat.as_ref(),
            sig.as_ref(),
            req,
            session,
            &mut files_parsed,
            &mut files_typechecked,
            &mut hits,
        );
    }
    Ok(finalize_response(
        resolved_kind,
        files_scanned,
        files_parsed,
        files_typechecked,
        hit_file_cap,
        hits,
        req,
    ))
}

fn compile_request(
    req: &AstMatchRequest,
) -> Result<
    (
        Option<CompiledPattern>,
        Option<CompiledSigPattern>,
        QueryKind,
    ),
    PatError,
> {
    let slot_type_strs: Vec<&str> = req.slots.values().filter_map(|c| c.ty.as_deref()).collect();
    let has_sig = req.signature.is_some() || req.kind == QueryKind::Signature;
    let pat = if let Some(raw) = &req.pattern {
        let mut extras = slot_type_strs.clone();
        if let Some(s) = &req.signature {
            extras.push(s.as_str());
        }
        Some(compile_pattern(
            raw,
            req.kind,
            &req.slots,
            &req.where_clauses,
            &extras,
            req.syntax_mode,
        )?)
    } else {
        None
    };
    let sig = if let Some(raw_sig) = &req.signature {
        let extras = if pat.is_none() {
            slot_type_strs.as_slice()
        } else {
            &[]
        };
        Some(compile_sig_pattern(
            raw_sig,
            &req.slots,
            &req.where_clauses,
            extras,
        )?)
    } else {
        None
    };
    if pat.is_none()
        && sig.is_none()
        && req.receiver_type.is_none()
        && req.return_overlaps.is_none()
        && !req.pure_only
        && !req.no_writes
    {
        return Err(PatError::new(
            "E_PAT_SYNTAX",
            "provide `pattern`, `signature`, or a semantic filter",
        ));
    }
    let resolved_kind = if let Some(p) = &pat {
        p.resolved_kind
    } else if has_sig || sig.is_some() {
        QueryKind::Signature
    } else {
        QueryKind::Decl
    };
    Ok((pat, sig, resolved_kind))
}

#[expect(
    clippy::too_many_arguments,
    reason = "dispatches Phase 1 vs Phase 2 per file"
)]
fn run_single_file(
    uri: &str,
    file: &str,
    source: &str,
    pat: Option<&CompiledPattern>,
    sig: Option<&CompiledSigPattern>,
    req: &AstMatchRequest,
    session: Option<&LspWorkspaceSession>,
    files_parsed: &mut usize,
    files_typechecked: &mut usize,
    out: &mut Vec<AstMatchEntry>,
) {
    if !req.needs_phase2() {
        let Some(p) = pat else { return };
        *files_parsed += 1;
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), source, &mut interner, req.syntax_mode);
        out.extend(match_ast_in_source(
            uri,
            file,
            source,
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            p,
            req,
        ));
        return;
    }
    if let Some(p) = pat {
        *files_parsed += 1;
        if !passes_phase1_structural_precheck(uri, file, source, p, req) {
            return;
        }
    }
    *files_typechecked += 1;
    let owned_unit;
    let unit = if let Some(s) = session
        && s.unit_source(uri) == Some(source)
        && let Some(cu) = s.unit_compiled(uri)
    {
        cu
    } else {
        let cfg = CompileConfig::at(MiddleEndLevel::Off);
        let Ok(cu) = compile_source_with_mode(file, source, cfg, req.syntax_mode) else {
            return;
        };
        owned_unit = cu;
        &owned_unit
    };
    let has_sig_filter = sig.is_some()
        || req.pure_only
        || req.no_writes
        || req.receiver_type.is_some()
        || req.return_overlaps.is_some();
    match pat {
        None => {
            let sig_hits = match_signature_in_unit(uri, file, source, unit, sig, req);
            out.extend(sig_hits.into_iter().map(|(_, h)| h));
        }
        Some(p) => {
            let allowed = if has_sig_filter {
                let sig_hits = match_signature_in_unit(uri, file, source, unit, sig, req);
                let decls: Vec<_> = sig_hits.into_iter().map(|(d, _)| d).collect();
                if decls.is_empty() {
                    return;
                }
                Some(decls)
            } else {
                None
            };
            out.extend(match_compiled_unit(
                uri,
                file,
                source,
                unit,
                p,
                req,
                allowed.as_deref(),
            ));
        }
    }
}

fn passes_phase1_structural_precheck(
    uri: &str,
    file: &str,
    source: &str,
    pat: &CompiledPattern,
    req: &AstMatchRequest,
) -> bool {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), source, &mut interner, req.syntax_mode);
    let mut p1_req = req.clone();
    p1_req.include_types = false;
    p1_req.include_defs = false;
    p1_req.where_clauses.retain(|w| !w.needs_phase2());
    for c in p1_req.slots.values_mut() {
        c.ty = None;
        c.pure = None;
    }
    !match_ast_in_source(
        uri,
        file,
        source,
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        pat,
        &p1_req,
    )
    .is_empty()
}

fn empty_response(
    kind: QueryKind,
    files_scanned: usize,
    files_parsed: usize,
    files_typechecked: usize,
) -> AstMatchResponse {
    AstMatchResponse {
        query_kind: kind.as_str().to_owned(),
        files_scanned,
        files_parsed,
        files_typechecked,
        total_matches: 0,
        truncated: false,
        matches: Vec::new(),
    }
}

fn finalize_response(
    kind: QueryKind,
    files_scanned: usize,
    files_parsed: usize,
    files_typechecked: usize,
    hit_file_cap: bool,
    mut hits: Vec<AstMatchEntry>,
    req: &AstMatchRequest,
) -> AstMatchResponse {
    hits.sort_by(|a, b| {
        let ra = a.root();
        let rb = b.root();
        let ka = ra.map(|r| (r.file.as_str(), r.byte_offset, r.end_byte_offset));
        let kb = rb.map(|r| (r.file.as_str(), r.byte_offset, r.end_byte_offset));
        ka.cmp(&kb)
    });
    let total_matches = hits.len();
    let start = req.offset.min(total_matches);
    let end = start.saturating_add(req.max_matches).min(total_matches);
    let truncated = hit_file_cap || end < total_matches;
    let matches = hits.drain(start..end).collect();
    AstMatchResponse {
        query_kind: kind.as_str().to_owned(),
        files_scanned,
        files_parsed,
        files_typechecked,
        total_matches,
        truncated,
        matches,
    }
}

fn collect_target_entries<'a>(
    req: &AstMatchRequest,
    overlays: &'a BTreeMap<PathBuf, String>,
) -> (Vec<CandidateFile<'a>>, bool) {
    let mut paths: Vec<PathBuf> = Vec::new();
    let mut hit_cap = false;
    if !req.files.is_empty() {
        for p in &req.files {
            if p.is_dir() {
                collect_workspace_zed_files(p, req.max_files.saturating_add(1), &mut paths);
            } else {
                paths.push(p.clone());
            }
        }
    } else if let Some(root) = &req.root {
        collect_workspace_zed_files(root, req.max_files.saturating_add(1), &mut paths);
    } else {
        for p in overlays.keys() {
            paths.push(p.clone());
        }
    }
    if req.files.is_empty()
        && let Some(root) = &req.root
    {
        for p in overlays.keys() {
            if p.starts_with(root) && !paths.contains(p) {
                paths.push(p.clone());
            }
        }
    }
    paths.sort();
    paths.dedup();
    if paths.len() > req.max_files {
        paths.truncate(req.max_files);
        hit_cap = true;
    }
    let out = paths
        .into_iter()
        .filter_map(|p| {
            let label = format_rel_label(&p, req.root.as_deref());
            if !req.globs.is_empty() && !req.globs.iter().any(|g| match_simple_pattern(g, &label)) {
                return None;
            }
            let uri = path_to_uri_str(&p);
            let ov = overlays.get(&p).map(String::as_str);
            Some((p, label, uri, ov))
        })
        .collect();
    (out, hit_cap)
}

/// Deterministic iterative directory walk collecting `.zed` files under `root` up to `limit`.
pub fn collect_workspace_zed_files(root: &Path, limit: usize, out: &mut Vec<PathBuf>) {
    if out.len() >= limit {
        return;
    }
    if root.is_file() {
        if root.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(root.to_path_buf());
        }
        return;
    }
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        if out.len() >= limit {
            break;
        }
        let Ok(rd) = std::fs::read_dir(&dir) else {
            continue;
        };
        let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
        entries.sort();
        for path in entries {
            let Ok(meta) = std::fs::symlink_metadata(&path) else {
                continue;
            };
            if meta.file_type().is_symlink() {
                continue;
            }
            if meta.is_dir() {
                let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
                if matches!(name, ".git" | "build" | "target" | "node_modules")
                    || name.starts_with('.')
                {
                    continue;
                }
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
                out.push(path);
                if out.len() >= limit {
                    break;
                }
            }
        }
    }
}

fn format_rel_label(path: &Path, root: Option<&Path>) -> String {
    if let Some(r) = root
        && let Ok(rel) = path.strip_prefix(r)
    {
        return rel.to_string_lossy().replace('\\', "/");
    }
    path.to_string_lossy().replace('\\', "/")
}

fn path_to_uri_str(path: &Path) -> String {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().map_or_else(|_| path.to_path_buf(), |cwd| cwd.join(path))
    };
    format!("file://{}", abs.to_string_lossy().replace('\\', "/"))
}
