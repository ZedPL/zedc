//! Stage 3 `StructuralFingerprint` for Phase-1 `O(bytes)` workspace pre-filtering.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Pat, PatId, Stmt, StmtId};

use super::SlotConstraint;
use super::pattern_lex::SlotSpec;
use super::pattern_parse::PatternRoot;

/// Fast pre-filter extracted from a compiled AST pattern (Ch. VI.6 §6.3 Stage 3).
#[derive(Clone, Debug, Default)]
pub struct StructuralFingerprint {
    /// Tokens that MUST all appear as substrings in any matching file.
    pub required_all: Vec<String>,
    /// Token groups where at least one token from each group MUST appear.
    pub required_any: Vec<Vec<String>>,
}

impl StructuralFingerprint {
    /// Returns true if `source` passes the `O(bytes)` pre-filter.
    #[must_use]
    pub fn matches_source(&self, source: &str) -> bool {
        self.required_all
            .iter()
            .all(|tok| source.contains(tok.as_str()))
            && self
                .required_any
                .iter()
                .all(|grp| grp.iter().any(|tok| source.contains(tok.as_str())))
    }
}

/// Extracts a [`StructuralFingerprint`] from a parsed [`PatternRoot`].
pub(super) fn extract_fingerprint(
    arena: &AstArena,
    interner: &Interner,
    root: &PatternRoot,
    slots_by_sym: &FastHashMap<SymId, u32>,
    slots: &[SlotSpec],
    constraints: &BTreeMap<String, SlotConstraint>,
) -> StructuralFingerprint {
    let mut req = BTreeSet::new();
    let mut used = BTreeSet::new();
    match root {
        PatternRoot::Expr(e) => collect_expr(
            arena,
            interner,
            *e,
            slots_by_sym,
            slots,
            &mut req,
            &mut used,
        ),
        PatternRoot::Stmt(s) => collect_stmt(
            arena,
            interner,
            *s,
            slots_by_sym,
            slots,
            &mut req,
            &mut used,
        ),
        PatternRoot::Stmts(ss, tail) => {
            for s in ss {
                collect_stmt(
                    arena,
                    interner,
                    *s,
                    slots_by_sym,
                    slots,
                    &mut req,
                    &mut used,
                );
            }
            if let Some(t) = tail {
                collect_expr(
                    arena,
                    interner,
                    *t,
                    slots_by_sym,
                    slots,
                    &mut req,
                    &mut used,
                );
            }
        }
        PatternRoot::Decl(d) => collect_decl(
            arena,
            interner,
            *d,
            slots_by_sym,
            slots,
            &mut req,
            &mut used,
        ),
        PatternRoot::Unit(ds) => {
            for d in ds {
                collect_decl(
                    arena,
                    interner,
                    *d,
                    slots_by_sym,
                    slots,
                    &mut req,
                    &mut used,
                );
            }
        }
        PatternRoot::Pat(p) => collect_pat(
            arena,
            interner,
            *p,
            slots_by_sym,
            slots,
            &mut req,
            &mut used,
        ),
        PatternRoot::Arm(arm) => {
            collect_pat(
                arena,
                interner,
                arm.pat,
                slots_by_sym,
                slots,
                &mut req,
                &mut used,
            );
            collect_expr(
                arena,
                interner,
                arm.body,
                slots_by_sym,
                slots,
                &mut req,
                &mut used,
            );
        }
        PatternRoot::ElseArm(arm) => {
            req.insert("else".to_owned());
            if let Some(ap) = arm.pat {
                collect_pat(
                    arena,
                    interner,
                    ap,
                    slots_by_sym,
                    slots,
                    &mut req,
                    &mut used,
                );
            }
            collect_expr(
                arena,
                interner,
                arm.body,
                slots_by_sym,
                slots,
                &mut req,
                &mut used,
            );
        }
        PatternRoot::Annot(a) => {
            req.insert("@".to_owned());
            record_sym(
                a.name,
                interner,
                slots_by_sym,
                slots,
                &mut req,
                &mut used,
                false,
            );
        }
        PatternRoot::Type(_) => {}
        PatternRoot::ShellPipe(sp) => {
            if !sp.with_opts.is_empty() {
                req.insert("with".to_owned());
            }
            if sp.has_pipe {
                req.insert("|".to_owned());
            }
            req.insert("`".to_owned());
        }
    }
    let mut required_any = Vec::new();
    for slot_name in used {
        if let Some(c) = constraints.get(&slot_name)
            && !c.in_values.is_empty()
        {
            required_any.push(c.in_values.clone());
        }
    }
    StructuralFingerprint {
        required_all: req.into_iter().collect(),
        required_any,
    }
}

fn collect_expr(
    arena: &AstArena,
    interner: &Interner,
    eid: ExprId,
    slots_by_sym: &FastHashMap<SymId, u32>,
    slots: &[SlotSpec],
    req: &mut BTreeSet<String>,
    used: &mut BTreeSet<String>,
) {
    let Some(expr) = arena.expr(eid) else { return };
    match expr {
        Expr::Name(s) => record_sym(*s, interner, slots_by_sym, slots, req, used, false),
        Expr::Atom(s) => record_sym(*s, interner, slots_by_sym, slots, req, used, true),
        Expr::Match { scrutinee, arms } => {
            req.insert("match".to_owned());
            collect_expr(arena, interner, *scrutinee, slots_by_sym, slots, req, used);
            for a in arms {
                if !is_variadic_pat(arena, a.pat, slots_by_sym, slots) {
                    collect_pat(arena, interner, a.pat, slots_by_sym, slots, req, used);
                    collect_expr(arena, interner, a.body, slots_by_sym, slots, req, used);
                }
            }
        }
        Expr::Else { expr: inner, arms } => {
            req.insert("else".to_owned());
            collect_expr(arena, interner, *inner, slots_by_sym, slots, req, used);
            for a in arms {
                if let Some(ap) = a.pat
                    && !is_variadic_pat(arena, ap, slots_by_sym, slots)
                {
                    collect_pat(arena, interner, ap, slots_by_sym, slots, req, used);
                    collect_expr(arena, interner, a.body, slots_by_sym, slots, req, used);
                }
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            req.insert("if".to_owned());
            collect_expr(arena, interner, *cond, slots_by_sym, slots, req, used);
            collect_expr(
                arena,
                interner,
                *then_branch,
                slots_by_sym,
                slots,
                req,
                used,
            );
            if let Some(eb) = else_branch {
                collect_expr(arena, interner, *eb, slots_by_sym, slots, req, used);
            }
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => {
            collect_expr(arena, interner, *receiver, slots_by_sym, slots, req, used);
            record_sym(*method, interner, slots_by_sym, slots, req, used, false);
            for a in args {
                if let Some(v) = a.value {
                    collect_expr(arena, interner, v, slots_by_sym, slots, req, used);
                }
            }
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            collect_expr(arena, interner, *receiver, slots_by_sym, slots, req, used);
            record_sym(*field, interner, slots_by_sym, slots, req, used, false);
        }
        Expr::Call { callee, args } => {
            collect_expr(arena, interner, *callee, slots_by_sym, slots, req, used);
            for a in args {
                if let Some(v) = a.value {
                    collect_expr(arena, interner, v, slots_by_sym, slots, req, used);
                }
            }
        }
        Expr::Binary { lhs, rhs, .. } | Expr::InfixCall { lhs, rhs, .. } => {
            collect_expr(arena, interner, *lhs, slots_by_sym, slots, req, used);
            collect_expr(arena, interner, *rhs, slots_by_sym, slots, req, used);
        }
        Expr::Unary { operand, .. } | Expr::Annotated { expr: operand, .. } => {
            collect_expr(arena, interner, *operand, slots_by_sym, slots, req, used);
        }
        Expr::Block { stmts, tail } => {
            for &s in stmts {
                collect_stmt(arena, interner, s, slots_by_sym, slots, req, used);
            }
            if let Some(t) = tail {
                collect_expr(arena, interner, *t, slots_by_sym, slots, req, used);
            }
        }
        _ => {}
    }
}

fn collect_stmt(
    arena: &AstArena,
    interner: &Interner,
    sid: StmtId,
    slots_by_sym: &FastHashMap<SymId, u32>,
    slots: &[SlotSpec],
    req: &mut BTreeSet<String>,
    used: &mut BTreeSet<String>,
) {
    match arena.stmt(sid) {
        Some(Stmt::Expr(e) | Stmt::Emit { value: e, .. }) => {
            collect_expr(arena, interner, *e, slots_by_sym, slots, req, used);
        }
        Some(Stmt::Return(es)) => {
            for &e in es {
                collect_expr(arena, interner, e, slots_by_sym, slots, req, used);
            }
        }
        Some(Stmt::Bind { value, .. }) => {
            collect_expr(arena, interner, *value, slots_by_sym, slots, req, used);
        }
        Some(Stmt::Decl(d)) => collect_decl(arena, interner, *d, slots_by_sym, slots, req, used),
        _ => {}
    }
}

fn collect_decl(
    arena: &AstArena,
    interner: &Interner,
    did: DeclId,
    slots_by_sym: &FastHashMap<SymId, u32>,
    slots: &[SlotSpec],
    req: &mut BTreeSet<String>,
    used: &mut BTreeSet<String>,
) {
    match arena.decl(did) {
        Some(Decl::Function { name, body, .. } | Decl::Method { name, body, .. }) => {
            record_sym(*name, interner, slots_by_sym, slots, req, used, false);
            collect_expr(arena, interner, *body, slots_by_sym, slots, req, used);
        }
        Some(Decl::Bind { value, .. }) => {
            collect_expr(arena, interner, *value, slots_by_sym, slots, req, used);
        }
        Some(Decl::Annotated { decl, .. }) => {
            collect_decl(arena, interner, *decl, slots_by_sym, slots, req, used);
        }
        _ => {}
    }
}

fn collect_pat(
    arena: &AstArena,
    interner: &Interner,
    pid: PatId,
    slots_by_sym: &FastHashMap<SymId, u32>,
    slots: &[SlotSpec],
    req: &mut BTreeSet<String>,
    used: &mut BTreeSet<String>,
) {
    match arena.pat(pid) {
        Some(Pat::Name(s)) => record_sym(*s, interner, slots_by_sym, slots, req, used, false),
        Some(Pat::Atom {
            name, positional, ..
        }) => {
            record_sym(*name, interner, slots_by_sym, slots, req, used, true);
            for &a in positional {
                collect_pat(arena, interner, a, slots_by_sym, slots, req, used);
            }
        }
        Some(Pat::Tuple(ps) | Pat::Or(ps)) => {
            for &p in ps {
                collect_pat(arena, interner, p, slots_by_sym, slots, req, used);
            }
        }
        _ => {}
    }
}

fn record_sym(
    sym: SymId,
    interner: &Interner,
    slots_by_sym: &FastHashMap<SymId, u32>,
    slots: &[SlotSpec],
    req: &mut BTreeSet<String>,
    used: &mut BTreeSet<String>,
    is_atom: bool,
) {
    if let Some(&id) = slots_by_sym.get(&sym) {
        if let Some(s) = slots.get(id as usize)
            && !s.anonymous
            && !s.quant.variadic
            && !s.quant.optional
        {
            used.insert(s.name.clone());
        }
        return;
    }
    let name = interner.resolve_or_empty(sym);
    if !name.is_empty() && !name.starts_with("__zpat_") {
        if is_atom {
            req.insert(format!("#{name}"));
        } else {
            req.insert(name.to_owned());
        }
    }
}

fn is_variadic_pat(
    arena: &AstArena,
    pid: PatId,
    slots_by_sym: &FastHashMap<SymId, u32>,
    slots: &[SlotSpec],
) -> bool {
    if let Some(Pat::Name(sym)) = arena.pat(pid)
        && let Some(&id) = slots_by_sym.get(sym)
    {
        return slots
            .get(id as usize)
            .is_some_and(|s| s.quant.variadic || s.quant.optional);
    }
    false
}
