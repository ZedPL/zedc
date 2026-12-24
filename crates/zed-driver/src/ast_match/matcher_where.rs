//! Ch. VI.6 `where` relational predicates and value/atom normalization helpers.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_resolve::Resolution;
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_types::{is_disjoint, is_equiv, is_subtype};

use super::matcher::{BindEnv, BoundSlot, MatchCtx};
use super::{SlotConstraint, WherePred, match_simple_pattern};

impl<'a> MatchCtx<'a> {
    pub(super) fn check_where_clauses(&self, env: &BindEnv) -> bool {
        for pred in &self.req.where_clauses {
            let (a_name, b_name) = pred.symbols();
            let (Some(a), Some(b)) = (env.slots.get(a_name), env.slots.get(b_name)) else {
                return false;
            };
            let ok = match pred {
                WherePred::SameSymbol(..) => match (a.sym_id, b.sym_id) {
                    (Some(x), Some(y)) => x == y,
                    _ => a.text == b.text,
                },
                WherePred::NotSameSymbol(..) => match (a.sym_id, b.sym_id) {
                    (Some(x), Some(y)) => x != y,
                    _ => a.text != b.text,
                },
                WherePred::SameAst(..) => a.norm_key == b.norm_key,
                WherePred::NotSameAst(..) => a.norm_key != b.norm_key,
                WherePred::SameDef(..) => self
                    .resolve_slot_def(a)
                    .is_some_and(|da| Some(da) == self.resolve_slot_def(b)),
                WherePred::NotSameDef(..) => {
                    match (self.resolve_slot_def(a), self.resolve_slot_def(b)) {
                        (Some(da), Some(db)) => da != db,
                        _ => false,
                    }
                }
                WherePred::SameType(..) => self
                    .compare_slot_types(a, b, |ar, ta, tb| is_equiv(ar, ta, tb).unwrap_or(false)),
                WherePred::NotSameType(..) => self
                    .compare_slot_types(a, b, |ar, ta, tb| !is_equiv(ar, ta, tb).unwrap_or(true)),
                WherePred::Subtype(..) => self
                    .compare_slot_types(a, b, |ar, ta, tb| is_subtype(ar, ta, tb).unwrap_or(false)),
                WherePred::DisjointType(..) => self.compare_slot_types(a, b, |ar, ta, tb| {
                    is_disjoint(ar, ta, tb).unwrap_or(false)
                }),
                WherePred::OverlapsType(..) => self.compare_slot_types(a, b, |ar, ta, tb| {
                    !is_disjoint(ar, ta, tb).unwrap_or(true)
                }),
                WherePred::InScopeOf(..) => self.check_in_scope_of(a, b),
            };
            if !ok {
                return false;
            }
        }
        true
    }

    fn resolve_slot_def(&self, b: &BoundSlot) -> Option<zed_resolve::DefId> {
        let te = self.type_env?;
        if let Some(eid) = b.expr_id
            && let Some(Resolution::Single(did)) = te.resolved.expr_resolution(eid)
        {
            return Some(*did);
        }
        te.resolved
            .defs
            .iter_enumerated()
            .find(|(_, d)| d.span == b.span)
            .map(|(id, _)| id)
    }

    fn compare_slot_types<F>(&self, a: &BoundSlot, b: &BoundSlot, cmp: F) -> bool
    where
        F: FnOnce(&zed_types::TypeArena, zed_types::TypeId, zed_types::TypeId) -> bool,
    {
        let Some(te) = self.type_env else {
            return false;
        };
        let (Some(ea), Some(eb)) = (a.expr_id, b.expr_id) else {
            return false;
        };
        let (Some(ta), Some(tb)) = (te.typed.expr_type(ea), te.typed.expr_type(eb)) else {
            return false;
        };
        cmp(&te.typed.arena, ta, tb)
    }

    fn check_in_scope_of(&self, use_slot: &BoundSlot, bind_slot: &BoundSlot) -> bool {
        let Some(te) = self.type_env else {
            return false;
        };
        let Some(bind_def) = self.resolve_slot_def(bind_slot) else {
            return false;
        };
        let Some(def_info) = te.resolved.def(bind_def) else {
            return false;
        };
        if let Some(use_def) = self.resolve_slot_def(use_slot)
            && use_def == bind_def
        {
            return true;
        }
        use_slot.span.start >= def_info.span.start
    }
}

pub(super) fn check_value_constraints(c: &SlotConstraint, bound: &BoundSlot) -> bool {
    let val = bound.atom_tag.as_deref().unwrap_or(bound.text.as_str());
    if !c.in_values.is_empty() && !c.in_values.iter().any(|x| x == val || x == &bound.text) {
        return false;
    }
    if c.not_in_values.iter().any(|x| x == val || x == &bound.text) {
        return false;
    }
    if let Some(rx) = &c.regex
        && !match_simple_pattern(rx, val)
    {
        return false;
    }
    if let Some(want_payload) = c.has_payload
        && bound.has_payload != Some(want_payload)
    {
        return false;
    }
    true
}

pub(super) fn is_atom_expr(arena: &AstArena, expr: &Expr) -> bool {
    match expr {
        Expr::Atom(_) => true,
        Expr::Call { callee, .. } => matches!(arena.expr(*callee), Some(Expr::Atom(_))),
        _ => false,
    }
}

pub(super) fn is_lit_expr(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Int(_) | Expr::Rat(_) | Expr::Float(_) | Expr::String(_) | Expr::Bool(_)
    )
}

pub(super) fn extract_expr_atom(
    arena: &AstArena,
    interner: &Interner,
    expr: &Expr,
) -> (Option<String>, Option<bool>) {
    match expr {
        Expr::Atom(s) => (
            Some(format!("#{}", interner.resolve_or_empty(*s))),
            Some(false),
        ),
        Expr::Call { callee, args } => match arena.expr(*callee) {
            Some(Expr::Atom(s)) => (
                Some(format!("#{}", interner.resolve_or_empty(*s))),
                Some(!args.is_empty()),
            ),
            _ => (None, None),
        },
        _ => (None, None),
    }
}

pub(super) fn norm_expr_key(arena: &AstArena, interner: &Interner, eid: ExprId) -> String {
    let Some(e) = arena.expr(eid) else {
        return String::new();
    };
    match e {
        Expr::Name(s) => interner.resolve_or_empty(*s).to_owned(),
        Expr::Atom(s) => format!("#{}", interner.resolve_or_empty(*s)),
        Expr::Int(s) | Expr::Rat(s) | Expr::Float(s) => interner.resolve_or_empty(*s).to_owned(),
        Expr::String(s) => format!("\"{}\"", interner.resolve_or_empty(*s)),
        Expr::Bool(b) => b.to_string(),
        Expr::This => "this".to_owned(),
        Expr::Field { receiver, field } => {
            format!(
                "{}.{}",
                norm_expr_key(arena, interner, *receiver),
                interner.resolve_or_empty(*field)
            )
        }
        Expr::Index { receiver, index } => {
            format!(
                "{}[{}]",
                norm_expr_key(arena, interner, *receiver),
                norm_expr_key(arena, interner, *index)
            )
        }
        Expr::Annotated { expr, .. } => norm_expr_key(arena, interner, *expr),
        _ => format!("{e:?}"),
    }
}
