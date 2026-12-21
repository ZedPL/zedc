//! Stackless iterative AST traversal and rich `CaptureRecord` assembly (Ch. VI.6 §6.6–6.7).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::{Interner, SymId};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId};

use crate::agent_json::hash_source_hex;
use crate::pipeline::CompiledUnit;

use super::matcher_shell::{
    build_entry, decl_display_name, decl_kind, expr_kind, is_decl_local,
    match_shell_pipe_in_source, pat_kind, stmt_kind,
};
use super::matcher_walk::{WalkItem, push_decl_children, push_expr_children, push_stmt_children};
use super::pattern_parse::{CompiledPattern, PatternRoot};
use super::sig_match::TypeCheckEnv;
use super::{AstMatchEntry, AstMatchRequest, LineIndex};

/// One element captured inside a variadic sequence slot.
#[derive(Clone, Debug)]
pub(crate) struct BoundElem {
    pub(crate) span: Span,
    pub(crate) ast_kind: &'static str,
    pub(crate) expr_id: Option<ExprId>,
}

/// Internal binding for a captured metavariable slot.
#[derive(Clone, Debug)]
pub(crate) struct BoundSlot {
    pub(crate) text: String,
    pub(crate) ast_kind: &'static str,
    pub(crate) span: Span,
    pub(crate) expr_id: Option<ExprId>,
    pub(crate) sym_id: Option<SymId>,
    pub(crate) norm_key: String,
    pub(crate) atom_tag: Option<String>,
    pub(crate) has_payload: Option<bool>,
    pub(crate) present: Option<bool>,
    pub(crate) elements: Option<Vec<BoundElem>>,
}

/// Active slot binding map during a candidate match attempt.
#[derive(Clone, Default)]
pub(crate) struct BindEnv {
    pub(crate) slots: BTreeMap<String, BoundSlot>,
}

/// Shared read-only matching context for a single source file.
pub(super) struct MatchCtx<'a> {
    pub(super) pat: &'a CompiledPattern,
    pub(super) tgt_arena: &'a AstArena,
    pub(super) tgt_interner: &'a Interner,
    pub(super) source: &'a str,
    pub(super) req: &'a AstMatchRequest,
    pub(super) type_env: Option<&'a TypeCheckEnv<'a>>,
}

/// Runs AST pattern matching over a single parsed source file.
#[must_use]
#[expect(
    clippy::too_many_arguments,
    reason = "entry point passes parsed AST and file metadata"
)]
pub fn match_ast_in_source(
    uri: &str,
    file: &str,
    source: &str,
    tgt_arena: &AstArena,
    top_decls: &[DeclId],
    tgt_interner: &Interner,
    pat: &CompiledPattern,
    req: &AstMatchRequest,
) -> Vec<AstMatchEntry> {
    let ctx = MatchCtx {
        pat,
        tgt_arena,
        tgt_interner,
        source,
        req,
        type_env: None,
    };
    collect_entries(&ctx, uri, file, top_decls, None)
}

/// Matches `pat` against a type-checked [`CompiledUnit`] (Phase 2).
#[must_use]
pub fn match_compiled_unit(
    uri: &str,
    file: &str,
    source: &str,
    unit: &CompiledUnit,
    pat: &CompiledPattern,
    req: &AstMatchRequest,
    allowed_decls: Option<&[DeclId]>,
) -> Vec<AstMatchEntry> {
    let type_env = TypeCheckEnv {
        typed: &unit.staged.typed,
        resolved: &unit.staged.resolved,
        interner: &unit.interner,
    };
    let ctx = MatchCtx {
        pat,
        tgt_arena: &unit.staged.parsed.arena,
        tgt_interner: &unit.interner,
        source,
        req,
        type_env: Some(&type_env),
    };
    collect_entries(
        &ctx,
        uri,
        file,
        &unit.staged.parsed.top_decls,
        allowed_decls,
    )
}

fn collect_entries(
    ctx: &MatchCtx<'_>,
    uri: &str,
    file: &str,
    top_decls: &[DeclId],
    allowed_decls: Option<&[DeclId]>,
) -> Vec<AstMatchEntry> {
    let idx = LineIndex::new(ctx.source);
    let file_hash = format!("blake3:{}", hash_source_hex(ctx.source));
    let mut hits = Vec::new();
    if let PatternRoot::ShellPipe(sp) = &ctx.pat.root {
        match_shell_pipe_in_source(ctx, sp, uri, file, &idx, &file_hash, &mut hits);
        return hits;
    }
    if let PatternRoot::Unit(p_decls) = &ctx.pat.root {
        let mut env = BindEnv::default();
        if ctx.match_decl_seq(p_decls, top_decls, &mut env) && ctx.check_where_clauses(&env) {
            let full_sp = Span::new(
                FileId(0),
                BytePos(0),
                BytePos(u32::try_from(ctx.source.len()).unwrap_or(u32::MAX)),
            );
            hits.push(build_entry(
                ctx, uri, file, &idx, &file_hash, full_sp, "Unit", None, None, &env,
            ));
        }
        return hits;
    }
    let mut decl_names: Vec<Option<String>> = Vec::with_capacity(top_decls.len());
    for &did in top_decls {
        decl_names.push(decl_display_name(ctx.tgt_arena, did, ctx.tgt_interner));
    }
    let mut stack: Vec<WalkItem<'_>> = Vec::with_capacity(top_decls.len().saturating_mul(4));
    for (i, &did) in top_decls.iter().enumerate().rev() {
        if ctx.req.exported_only && is_decl_local(ctx.tgt_arena, did) {
            continue;
        }
        if let Some(allowed) = allowed_decls
            && !allowed.contains(&did)
        {
            continue;
        }
        stack.push(WalkItem::Decl(did, decl_names[i].as_deref()));
    }
    while let Some(item) = stack.pop() {
        match item {
            WalkItem::Decl(did, enc) => {
                check_decl_root(ctx, did, enc, uri, file, &idx, &file_hash, &mut hits);
                push_decl_children(ctx.tgt_arena, did, enc, &mut stack);
            }
            WalkItem::Stmt(sid, enc) => {
                if let PatternRoot::Stmt(ps) = ctx.pat.root {
                    let mut env = BindEnv::default();
                    if ctx.match_stmt(ps, sid, &mut env) && ctx.check_where_clauses(&env) {
                        let sp = ctx.tgt_arena.stmt_span(sid).unwrap_or(Span::new(
                            zed_span::FileId(0),
                            zed_span::BytePos(0),
                            zed_span::BytePos(0),
                        ));
                        hits.push(build_entry(
                            ctx,
                            uri,
                            file,
                            &idx,
                            &file_hash,
                            sp,
                            stmt_kind(ctx.tgt_arena, sid),
                            enc,
                            None,
                            &env,
                        ));
                    }
                }
                push_stmt_children(ctx.tgt_arena, sid, enc, &mut stack);
            }
            WalkItem::Expr(eid, enc) => {
                check_expr_roots(ctx, eid, enc, uri, file, &idx, &file_hash, &mut hits);
                push_expr_children(ctx.tgt_arena, eid, enc, &mut stack);
            }
            WalkItem::Pat(pid, enc) => {
                if let PatternRoot::Pat(pp) = ctx.pat.root {
                    let mut env = BindEnv::default();
                    if ctx.match_pat(pp, pid, &mut env) && ctx.check_where_clauses(&env) {
                        let sp = ctx.tgt_arena.pat_span(pid).unwrap_or(Span::new(
                            zed_span::FileId(0),
                            zed_span::BytePos(0),
                            zed_span::BytePos(0),
                        ));
                        hits.push(build_entry(
                            ctx,
                            uri,
                            file,
                            &idx,
                            &file_hash,
                            sp,
                            pat_kind(ctx.tgt_arena, pid),
                            enc,
                            None,
                            &env,
                        ));
                    }
                }
            }
            WalkItem::Type(tid, enc) => {
                if let PatternRoot::Type(pt) = ctx.pat.root {
                    let mut env = BindEnv::default();
                    if ctx.match_type(pt, tid, &mut env) && ctx.check_where_clauses(&env) {
                        let sp = ctx.tgt_arena.type_span(tid).unwrap_or(Span::new(
                            zed_span::FileId(0),
                            zed_span::BytePos(0),
                            zed_span::BytePos(0),
                        ));
                        hits.push(build_entry(
                            ctx, uri, file, &idx, &file_hash, sp, "Type", enc, None, &env,
                        ));
                    }
                }
            }
        }
    }
    hits
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks decl/annot roots at a single DeclId"
)]
fn check_decl_root(
    ctx: &MatchCtx<'_>,
    did: DeclId,
    enc: Option<&str>,
    uri: &str,
    file: &str,
    idx: &LineIndex,
    file_hash: &str,
    hits: &mut Vec<AstMatchEntry>,
) {
    match &ctx.pat.root {
        PatternRoot::Decl(pd) => {
            let mut env = BindEnv::default();
            if ctx.match_decl(*pd, did, &mut env) && ctx.check_where_clauses(&env) {
                let sp = ctx.tgt_arena.decl_span(did).unwrap_or(Span::new(
                    zed_span::FileId(0),
                    zed_span::BytePos(0),
                    zed_span::BytePos(0),
                ));
                hits.push(build_entry(
                    ctx,
                    uri,
                    file,
                    idx,
                    file_hash,
                    sp,
                    decl_kind(ctx.tgt_arena, did),
                    enc,
                    None,
                    &env,
                ));
            }
        }
        PatternRoot::Annot(pa) => {
            if let Some(Decl::Annotated { annots, .. }) = ctx.tgt_arena.decl(did) {
                for a in annots {
                    let mut env = BindEnv::default();
                    if ctx.match_annot(pa, a, &mut env) && ctx.check_where_clauses(&env) {
                        hits.push(build_entry(
                            ctx, uri, file, idx, file_hash, a.span, "Annot", enc, None, &env,
                        ));
                    }
                }
            }
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks expr/stmts/arm/else_arm/annot roots at ExprId"
)]
fn check_expr_roots(
    ctx: &MatchCtx<'_>,
    eid: ExprId,
    enc: Option<&str>,
    uri: &str,
    file: &str,
    idx: &LineIndex,
    file_hash: &str,
    hits: &mut Vec<AstMatchEntry>,
) {
    match &ctx.pat.root {
        PatternRoot::Expr(pe) => {
            let mut env = BindEnv::default();
            if ctx.match_expr(*pe, eid, &mut env) && ctx.check_where_clauses(&env) {
                let sp = ctx.tgt_arena.expr_span(eid).unwrap_or(Span::new(
                    zed_span::FileId(0),
                    zed_span::BytePos(0),
                    zed_span::BytePos(0),
                ));
                hits.push(build_entry(
                    ctx,
                    uri,
                    file,
                    idx,
                    file_hash,
                    sp,
                    expr_kind(ctx.tgt_arena, eid),
                    enc,
                    Some(eid),
                    &env,
                ));
            }
        }
        PatternRoot::Stmts(p_stmts, p_tail) => {
            if let Some(Expr::Block { stmts, tail }) = ctx.tgt_arena.expr(eid) {
                let mut env = BindEnv::default();
                if ctx.match_block_items(p_stmts, *p_tail, stmts, *tail, &mut env)
                    && ctx.check_where_clauses(&env)
                {
                    let sp = ctx.tgt_arena.expr_span(eid).unwrap_or(Span::new(
                        zed_span::FileId(0),
                        zed_span::BytePos(0),
                        zed_span::BytePos(0),
                    ));
                    hits.push(build_entry(
                        ctx,
                        uri,
                        file,
                        idx,
                        file_hash,
                        sp,
                        "Expr::Block",
                        enc,
                        Some(eid),
                        &env,
                    ));
                }
            }
        }
        PatternRoot::Arm(pa) => {
            if let Some(Expr::Match { arms, .. }) = ctx.tgt_arena.expr(eid) {
                for a in arms {
                    let mut env = BindEnv::default();
                    if ctx.match_single_arm(pa, a, &mut env) && ctx.check_where_clauses(&env) {
                        let sp = ctx.tgt_arena.pat_span(a.pat).unwrap_or(Span::new(
                            zed_span::FileId(0),
                            zed_span::BytePos(0),
                            zed_span::BytePos(0),
                        ));
                        let end_sp = ctx.tgt_arena.expr_span(a.body).unwrap_or(sp);
                        let merged = Span::new(sp.file, sp.start, end_sp.end);
                        hits.push(build_entry(
                            ctx,
                            uri,
                            file,
                            idx,
                            file_hash,
                            merged,
                            "MatchArm",
                            enc,
                            Some(a.body),
                            &env,
                        ));
                    }
                }
            }
        }
        PatternRoot::ElseArm(pa) => {
            if let Some(Expr::Else { arms, .. }) = ctx.tgt_arena.expr(eid) {
                for a in arms {
                    let mut env = BindEnv::default();
                    if ctx.match_single_else_arm(pa, a, &mut env) && ctx.check_where_clauses(&env) {
                        let sp = a
                            .pat
                            .and_then(|p| ctx.tgt_arena.pat_span(p))
                            .unwrap_or(a.span);
                        let end_sp = ctx.tgt_arena.expr_span(a.body).unwrap_or(sp);
                        let merged = Span::new(sp.file, sp.start, end_sp.end);
                        hits.push(build_entry(
                            ctx,
                            uri,
                            file,
                            idx,
                            file_hash,
                            merged,
                            "ElseArm",
                            enc,
                            Some(a.body),
                            &env,
                        ));
                    }
                }
            }
        }
        PatternRoot::Annot(pa) => {
            if let Some(Expr::Annotated { annots, .. }) = ctx.tgt_arena.expr(eid) {
                for a in annots {
                    let mut env = BindEnv::default();
                    if ctx.match_annot(pa, a, &mut env) && ctx.check_where_clauses(&env) {
                        hits.push(build_entry(
                            ctx,
                            uri,
                            file,
                            idx,
                            file_hash,
                            a.span,
                            "Annot",
                            enc,
                            Some(eid),
                            &env,
                        ));
                    }
                }
            }
        }
        _ => {}
    }
}
