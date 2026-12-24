//! Category 9 shell matching, `CaptureRecord` assembly, and AST kind classifiers.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_resolve::Resolution;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Pat, PatId, Stmt, StmtId};

use super::matcher::{BindEnv, BoundElem, BoundSlot, MatchCtx};
use super::pattern_parse::{ShellPipePattern, SlotOrLit};
use super::sig_match::TypeCheckEnv;
use super::{AstMatchEntry, CaptureRecord, DefLocation, LineIndex};

/// Forward-compatible Category 9 matcher for backtick shell / `with opt: val` / `| next`.
pub(super) fn match_shell_pipe_in_source(
    ctx: &MatchCtx<'_>,
    sp: &ShellPipePattern,
    uri: &str,
    file: &str,
    idx: &LineIndex,
    file_hash: &str,
    hits: &mut Vec<AstMatchEntry>,
) {
    let mut off = 0usize;
    for line_str in ctx.source.split_inclusive('\n') {
        let trimmed = line_str.trim();
        if !trimmed.starts_with("//")
            && let Some(bt1) = line_str.find('`')
            && let Some(bt2_rel) = line_str[bt1 + 1..].find('`')
        {
            let bt2 = bt1 + 1 + bt2_rel;
            let cmd = &line_str[bt1 + 1..bt2];
            let rest = &line_str[bt2 + 1..];
            let mut ok = sp.cmd_literal.as_deref().is_none_or(|c| c == cmd);
            let mut env = BindEnv::default();
            if let Some(cid) = sp.cmd_slot {
                let s = &ctx.pat.slots[cid as usize];
                if !s.anonymous {
                    env.slots.insert(
                        s.name.clone(),
                        make_raw_bound(cmd, "ShellCmd", off + bt1 + 1, off + bt2),
                    );
                }
            }
            if let Some(aid) = sp.args_slot
                && let Some(lb) = rest.find('[')
                && let Some(rb) = rest[lb + 1..].find(']')
            {
                let args_txt = &rest[lb + 1..lb + 1 + rb];
                let s = &ctx.pat.slots[aid as usize];
                if !s.anonymous {
                    let mut b = make_raw_bound(
                        args_txt,
                        "ShellArgs",
                        off + bt2 + 1 + lb + 1,
                        off + bt2 + 1 + lb + 1 + rb,
                    );
                    let cnt = if args_txt.trim().is_empty() {
                        0
                    } else {
                        args_txt.split(',').count()
                    };
                    b.elements = Some(vec![
                        BoundElem {
                            span: b.span,
                            ast_kind: "Expr",
                            expr_id: None
                        };
                        cnt
                    ]);
                    env.slots.insert(s.name.clone(), b);
                }
            }
            if !sp.with_opts.is_empty() {
                if let Some(w_pos) = rest.find("with ") {
                    let after_w = &rest[w_pos + 5..];
                    let pipe_end = after_w.find('|').unwrap_or(after_w.len());
                    let clause = after_w[..pipe_end].trim();
                    if let Some((k, v)) = clause.split_once(':') {
                        let k_s = k.trim();
                        let v_s = v.trim();
                        for (ok_spec, ov_spec) in &sp.with_opts {
                            match ok_spec {
                                SlotOrLit::Lit(lit) if lit != k_s => ok = false,
                                SlotOrLit::Slot(sid) => {
                                    let sl = &ctx.pat.slots[*sid as usize];
                                    if !sl.anonymous {
                                        let ko = off + bt2 + 1 + w_pos + 5;
                                        env.slots.insert(
                                            sl.name.clone(),
                                            make_raw_bound(k_s, "WithOpt", ko, ko + k_s.len()),
                                        );
                                    }
                                }
                                _ => {}
                            }
                            match ov_spec {
                                SlotOrLit::Lit(lit) if lit != v_s => ok = false,
                                SlotOrLit::Slot(sid) => {
                                    let sl = &ctx.pat.slots[*sid as usize];
                                    if !sl.anonymous {
                                        let v_lead = v.len() - v.trim_start().len();
                                        let vo = off + bt2 + 1 + w_pos + 5 + k.len() + 1 + v_lead;
                                        env.slots.insert(
                                            sl.name.clone(),
                                            make_raw_bound(v_s, "Expr", vo, vo + v_s.len()),
                                        );
                                    }
                                }
                                _ => {}
                            }
                        }
                    } else {
                        ok = false;
                    }
                } else {
                    ok = false;
                }
            }
            if sp.has_pipe {
                if let Some(p_pos) = rest.find('|') {
                    let rhs = rest[p_pos + 1..].trim().trim_end_matches(';');
                    if let Some(SlotOrLit::Slot(sid)) = &sp.pipe_next {
                        let sl = &ctx.pat.slots[*sid as usize];
                        if !sl.anonymous {
                            let ro = off + bt2 + 1 + p_pos + 1;
                            env.slots.insert(
                                sl.name.clone(),
                                make_raw_bound(rhs, "Expr", ro, ro + rhs.len()),
                            );
                        }
                    }
                } else {
                    ok = false;
                }
            }
            if ok && ctx.check_where_clauses(&env) {
                let s0 = off + bt1;
                let e0 = off + line_str.trim_end().len();
                let sp_root = Span::new(
                    FileId(0),
                    BytePos(u32::try_from(s0).unwrap_or(0)),
                    BytePos(u32::try_from(e0).unwrap_or(0)),
                );
                hits.push(build_entry(
                    ctx,
                    uri,
                    file,
                    idx,
                    file_hash,
                    sp_root,
                    "ShellPipe",
                    None,
                    None,
                    &env,
                ));
            }
        }
        off += line_str.len();
    }
}

fn make_raw_bound(text: &str, kind: &'static str, s: usize, e: usize) -> BoundSlot {
    BoundSlot {
        text: text.to_owned(),
        ast_kind: kind,
        span: Span::new(
            FileId(0),
            BytePos(u32::try_from(s).unwrap_or(0)),
            BytePos(u32::try_from(e).unwrap_or(0)),
        ),
        expr_id: None,
        sym_id: None,
        norm_key: text.to_owned(),
        atom_tag: None,
        has_payload: None,
        present: None,
        elements: None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "assembles full Ch. VI.6 $symbol -> CaptureRecord map"
)]
pub(super) fn build_entry(
    ctx: &MatchCtx<'_>,
    uri: &str,
    file: &str,
    idx: &LineIndex,
    file_hash: &str,
    sp: Span,
    ast_kind: &str,
    enc: Option<&str>,
    root_expr: Option<ExprId>,
    env: &BindEnv,
) -> AstMatchEntry {
    let mut root = idx.capture_record(
        ctx.source,
        file,
        uri,
        sp.start.as_usize(),
        sp.end.as_usize(),
        ast_kind,
    );
    root.enclosing_symbol = enc.map(str::to_owned);
    root.file_hash = Some(file_hash.to_owned());
    if let Some(eid) = root_expr {
        root.inferred_type = format_expr_type(ctx.type_env, eid);
    }
    let mut entries = Vec::with_capacity(1 + ctx.pat.named_order.len());
    entries.push(("$match".to_owned(), root));
    for name in &ctx.pat.named_order {
        if let Some(b) = env.slots.get(name) {
            let mut rec = idx.capture_record(
                ctx.source,
                file,
                uri,
                b.span.start.as_usize(),
                b.span.end.as_usize(),
                b.ast_kind,
            );
            if let Some(eid) = b.expr_id {
                rec.inferred_type = format_expr_type(ctx.type_env, eid);
                rec.def_location =
                    resolve_def_location(ctx.type_env, eid, idx, ctx.source, file, uri);
            }
            rec.present = b.present;
            if let Some(elems) = &b.elements {
                rec.matched_count = Some(elems.len());
                let mapped: Vec<CaptureRecord> = elems
                    .iter()
                    .map(|el| {
                        let mut er = idx.capture_record(
                            ctx.source,
                            file,
                            uri,
                            el.span.start.as_usize(),
                            el.span.end.as_usize(),
                            el.ast_kind,
                        );
                        if let Some(eid) = el.expr_id {
                            er.inferred_type = format_expr_type(ctx.type_env, eid);
                        }
                        er
                    })
                    .collect();
                rec.elements = Some(mapped);
            }
            entries.push((format!("${name}"), rec));
        }
    }
    AstMatchEntry { entries }
}

fn format_expr_type(type_env: Option<&TypeCheckEnv<'_>>, eid: ExprId) -> Option<String> {
    let te = type_env?;
    let tid = te.typed.expr_type(eid)?;
    Some(te.typed.arena.format_type(tid, te.interner))
}

fn resolve_def_location(
    type_env: Option<&TypeCheckEnv<'_>>,
    eid: ExprId,
    idx: &LineIndex,
    source: &str,
    file: &str,
    uri: &str,
) -> Option<DefLocation> {
    let te = type_env?;
    let Resolution::Single(did) = te.resolved.expr_resolution(eid)? else {
        return None;
    };
    let info = te.resolved.def(*did)?;
    let (line, col, _, _) = idx.locate(source, info.span.start.as_usize());
    Some(DefLocation {
        file: file.to_owned(),
        uri: uri.to_owned(),
        line,
        col,
    })
}

pub(super) fn is_decl_local(arena: &AstArena, did: DeclId) -> bool {
    match arena.decl(did) {
        Some(
            Decl::Function { local, .. }
            | Decl::Method { local, .. }
            | Decl::Struct { local, .. }
            | Decl::Interface { local, .. }
            | Decl::TypeAlias { local, .. }
            | Decl::Bind { local, .. },
        ) => *local,
        Some(Decl::Annotated { decl, .. }) => is_decl_local(arena, *decl),
        _ => false,
    }
}

pub(super) fn decl_display_name(
    arena: &AstArena,
    did: DeclId,
    interner: &Interner,
) -> Option<String> {
    match arena.decl(did)? {
        Decl::Function { name, .. }
        | Decl::Struct { name, .. }
        | Decl::Interface { name, .. }
        | Decl::TypeAlias { name, .. }
        | Decl::Law { name, .. }
        | Decl::Signature { name, .. } => Some(interner.resolve_or_empty(*name).to_owned()),
        Decl::Method { receiver, name, .. } => Some(format!(
            "{}.{}",
            interner.resolve_or_empty(*receiver),
            interner.resolve_or_empty(*name)
        )),
        Decl::Annotated { decl, .. } => decl_display_name(arena, *decl, interner),
        _ => None,
    }
}

pub(super) fn expr_kind(arena: &AstArena, eid: ExprId) -> &'static str {
    match arena.expr(eid) {
        Some(Expr::Name(_)) => "Expr::Name",
        Some(Expr::Atom(_)) => "Expr::Atom",
        Some(Expr::Int(_)) => "Expr::Int",
        Some(Expr::Float(_)) => "Expr::Float",
        Some(Expr::Rat(_)) => "Expr::Rat",
        Some(Expr::String(_)) => "Expr::String",
        Some(Expr::Bool(_)) => "Expr::Bool",
        Some(Expr::Binary { .. }) => "Expr::Binary",
        Some(Expr::Unary { .. }) => "Expr::Unary",
        Some(Expr::Call { .. }) => "Expr::Call",
        Some(Expr::MethodCall { .. }) => "Expr::MethodCall",
        Some(Expr::MutMethodCall { .. }) => "Expr::MutMethodCall",
        Some(Expr::Field { .. }) => "Expr::Field",
        Some(Expr::SafeField { .. }) => "Expr::SafeField",
        Some(Expr::If { .. }) => "Expr::If",
        Some(Expr::Match { .. }) => "Expr::Match",
        Some(Expr::Else { .. }) => "Expr::Else",
        Some(Expr::Block { .. }) => "Expr::Block",
        Some(Expr::Annotated { .. }) => "Expr::Annotated",
        _ => "Expr",
    }
}

pub(super) fn stmt_kind(arena: &AstArena, sid: StmtId) -> &'static str {
    match arena.stmt(sid) {
        Some(Stmt::Bind { .. }) => "Stmt::Bind",
        Some(Stmt::Expr(_)) => "Stmt::Expr",
        Some(Stmt::Return(_)) => "Stmt::Return",
        Some(Stmt::Emit { .. }) => "Stmt::Emit",
        Some(Stmt::While(_)) => "Stmt::While",
        Some(Stmt::Until(_)) => "Stmt::Until",
        Some(Stmt::Decl(_)) => "Stmt::Decl",
        _ => "Stmt",
    }
}

pub(super) fn decl_kind(arena: &AstArena, did: DeclId) -> &'static str {
    match arena.decl(did) {
        Some(Decl::Function { .. }) => "Decl::Function",
        Some(Decl::Method { .. }) => "Decl::Method",
        Some(Decl::Struct { .. }) => "Decl::Struct",
        Some(Decl::Interface { .. }) => "Decl::Interface",
        Some(Decl::TypeAlias { .. }) => "Decl::TypeAlias",
        Some(Decl::Bind { .. }) => "Decl::Bind",
        Some(Decl::Annotated { .. }) => "Decl::Annotated",
        _ => "Decl",
    }
}

pub(super) fn pat_kind(arena: &AstArena, pid: PatId) -> &'static str {
    match arena.pat(pid) {
        Some(Pat::Name(_)) => "Pat::Name",
        Some(Pat::Wild) => "Pat::Wild",
        Some(Pat::Atom { .. }) => "Pat::Atom",
        Some(Pat::Int { .. }) => "Pat::Int",
        Some(Pat::String(_)) => "Pat::String",
        Some(Pat::Bool(_)) => "Pat::Bool",
        Some(Pat::Tuple(_)) => "Pat::Tuple",
        Some(Pat::List { .. }) => "Pat::List",
        Some(Pat::Record(_)) => "Pat::Record",
        Some(Pat::Or(_)) => "Pat::Or",
        _ => "Pat",
    }
}
