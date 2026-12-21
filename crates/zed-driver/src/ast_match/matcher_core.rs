//! Core AST node matching, per-slot constraint checks, and Ch. VI.6 `where` predicates.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{BinOp, Expr, ExprId};

use super::matcher::{BindEnv, BoundSlot, MatchCtx};
use super::matcher_shell::expr_kind;
use super::matcher_where::{
    check_value_constraints, extract_expr_atom, is_atom_expr, is_lit_expr, norm_expr_key,
};
use super::pattern_lex::SlotSpec;
use super::sig_match::check_slot_type_constraint;
use super::{SlotConstraint, SlotKind};

impl<'a> MatchCtx<'a> {
    pub(super) fn span_text(&self, sp: Span) -> String {
        let s = sp.start.as_usize().min(self.source.len());
        let e = sp.end.as_usize().clamp(s, self.source.len());
        self.source.get(s..e).unwrap_or("").to_owned()
    }

    pub(super) fn bind_slot(&self, spec: &SlotSpec, bound: BoundSlot, env: &mut BindEnv) -> bool {
        if spec.primed && !bound.text.ends_with('\'') {
            return false;
        }
        if let Some(c) = self.req.slots.get(&spec.name) {
            if !check_value_constraints(c, &bound) {
                return false;
            }
            if !self.check_annot_constraints(c, bound.expr_id) {
                return false;
            }
            if let Some(ty_str) = &c.ty
                && let Some(te) = self.type_env
            {
                let Some(eid) = bound.expr_id else {
                    return false;
                };
                if !check_slot_type_constraint(te, eid, ty_str, c.type_mode) {
                    return false;
                }
            }
        }
        if !spec.anonymous {
            env.slots.insert(spec.name.clone(), bound);
        }
        true
    }

    fn check_annot_constraints(&self, c: &SlotConstraint, expr_id: Option<ExprId>) -> bool {
        if c.has_annot.is_empty() && c.lacks_annot.is_empty() {
            return true;
        }
        let mut present: Vec<&str> = Vec::new();
        if let Some(eid) = expr_id
            && let Some(Expr::Annotated { annots, .. }) = self.tgt_arena.expr(eid)
        {
            for a in annots {
                present.push(self.tgt_interner.resolve_or_empty(a.name));
            }
        }
        for req_a in &c.has_annot {
            let clean = req_a.trim_start_matches('@');
            if !present.contains(&clean) {
                return false;
            }
        }
        for forbid_a in &c.lacks_annot {
            let clean = forbid_a.trim_start_matches('@');
            if present.contains(&clean) {
                return false;
            }
        }
        true
    }

    pub(super) fn match_expr(&self, pe: ExprId, te: ExprId, env: &mut BindEnv) -> bool {
        let (Some(p), Some(t)) = (self.pat.arena.ast.expr(pe), self.tgt_arena.expr(te)) else {
            return false;
        };
        if let Expr::Name(sym) | Expr::Atom(sym) = p
            && let Some(spec) = self.pat.slot_for_sym(*sym)
        {
            return self.match_expr_slot(spec, te, t, env);
        }
        match (p, t) {
            (Expr::Name(a), Expr::Name(b)) | (Expr::Atom(a), Expr::Atom(b)) => self.sym_eq(*a, *b),
            (Expr::Int(a), Expr::Int(b))
            | (Expr::Rat(a), Expr::Rat(b))
            | (Expr::Float(a), Expr::Float(b))
            | (Expr::String(a), Expr::String(b)) => self.sym_eq(*a, *b),
            (Expr::Bool(a), Expr::Bool(b)) => a == b,
            (Expr::This, Expr::This) | (Expr::Hole, Expr::Hole) => true,
            (
                Expr::Unary {
                    op: op1,
                    operand: e1,
                },
                Expr::Unary {
                    op: op2,
                    operand: e2,
                },
            ) => op1 == op2 && self.match_expr(*e1, *e2, env),
            (
                Expr::Binary {
                    op: op1,
                    lhs: l1,
                    rhs: r1,
                },
                Expr::Binary {
                    op: op2,
                    lhs: l2,
                    rhs: r2,
                },
            ) => op1 == op2 && self.match_expr(*l1, *l2, env) && self.match_expr(*r1, *r2, env),
            (
                Expr::InfixCall {
                    op: psym,
                    lhs: l1,
                    rhs: r1,
                },
                Expr::Binary {
                    op: top,
                    lhs: l2,
                    rhs: r2,
                },
            ) => {
                self.match_binop_slot(*psym, *top, te, *l2, *r2, env)
                    && self.match_expr(*l1, *l2, env)
                    && self.match_expr(*r1, *r2, env)
            }
            (
                Expr::InfixCall {
                    op: o1,
                    lhs: l1,
                    rhs: r1,
                },
                Expr::InfixCall {
                    op: o2,
                    lhs: l2,
                    rhs: r2,
                },
            ) => {
                self.match_sym_or_slot(*o1, *o2, te, "Expr::InfixCall", env)
                    && self.match_expr(*l1, *l2, env)
                    && self.match_expr(*r1, *r2, env)
            }
            _ => self.match_expr_compound(p, t, te, env),
        }
    }

    fn match_expr_compound(&self, p: &Expr, t: &Expr, te: ExprId, env: &mut BindEnv) -> bool {
        match (p, t) {
            (
                Expr::Call {
                    callee: c1,
                    args: a1,
                },
                Expr::Call {
                    callee: c2,
                    args: a2,
                },
            ) => self.match_expr(*c1, *c2, env) && self.match_call_args(a1, a2, env),
            (
                Expr::MethodCall {
                    receiver: r1,
                    method: m1,
                    args: a1,
                },
                Expr::MethodCall {
                    receiver: r2,
                    method: m2,
                    args: a2,
                },
            )
            | (
                Expr::MutMethodCall {
                    receiver: r1,
                    method: m1,
                    args: a1,
                },
                Expr::MutMethodCall {
                    receiver: r2,
                    method: m2,
                    args: a2,
                },
            ) => {
                self.match_expr(*r1, *r2, env)
                    && self.match_sym_or_slot(*m1, *m2, te, "Method", env)
                    && self.match_call_args(a1, a2, env)
            }
            (
                Expr::Field {
                    receiver: r1,
                    field: f1,
                },
                Expr::Field {
                    receiver: r2,
                    field: f2,
                },
            )
            | (
                Expr::SafeField {
                    receiver: r1,
                    field: f1,
                },
                Expr::SafeField {
                    receiver: r2,
                    field: f2,
                },
            ) => {
                self.match_expr(*r1, *r2, env) && self.match_sym_or_slot(*f1, *f2, te, "Field", env)
            }
            (
                Expr::Index {
                    receiver: r1,
                    index: i1,
                },
                Expr::Index {
                    receiver: r2,
                    index: i2,
                },
            ) => self.match_expr(*r1, *r2, env) && self.match_expr(*i1, *i2, env),
            (
                Expr::If {
                    cond: c1,
                    then_branch: t1,
                    else_branch: e1,
                },
                Expr::If {
                    cond: c2,
                    then_branch: t2,
                    else_branch: e2,
                },
            ) => {
                self.match_expr(*c1, *c2, env)
                    && self.match_expr(*t1, *t2, env)
                    && match (e1, e2) {
                        (None, _) => true,
                        (Some(pe2), Some(te2)) => self.match_expr(*pe2, *te2, env),
                        (Some(_), None) => false,
                    }
            }
            (
                Expr::Match {
                    scrutinee: s1,
                    arms: a1,
                },
                Expr::Match {
                    scrutinee: s2,
                    arms: a2,
                },
            ) => self.match_expr(*s1, *s2, env) && self.match_match_arms(a1, a2, env),
            (Expr::Else { expr: e1, arms: a1 }, Expr::Else { expr: e2, arms: a2 }) => {
                self.match_expr(*e1, *e2, env) && self.match_else_arms(a1, a2, env)
            }
            (
                Expr::Block {
                    stmts: s1,
                    tail: t1,
                },
                Expr::Block {
                    stmts: s2,
                    tail: t2,
                },
            ) => self.match_block_items(s1, *t1, s2, *t2, env),
            (Expr::Tuple(e1), Expr::Tuple(e2)) | (Expr::Array(e1), Expr::Array(e2)) => {
                self.match_expr_seq(e1, e2, env)
            }
            (Expr::Record(f1), Expr::Record(f2)) => self.match_record_fields(f1, f2, env),
            (
                Expr::Annotated {
                    annots: a1,
                    expr: e1,
                },
                Expr::Annotated {
                    annots: a2,
                    expr: e2,
                },
            ) => {
                a1.len() == a2.len()
                    && a1.iter().zip(a2).all(|(x, y)| self.match_annot(x, y, env))
                    && self.match_expr(*e1, *e2, env)
            }
            _ => false,
        }
    }

    fn match_expr_slot(&self, spec: &SlotSpec, te: ExprId, t: &Expr, env: &mut BindEnv) -> bool {
        let mut inner_id = te;
        while let Some(Expr::Annotated { expr, .. }) = self.tgt_arena.expr(inner_id) {
            inner_id = *expr;
        }
        let inner = self.tgt_arena.expr(inner_id).unwrap_or(t);
        let kind_ok = match spec.kind {
            None | Some(SlotKind::Expr) => true,
            Some(SlotKind::Ident | SlotKind::Bind) => matches!(inner, Expr::Name(_) | Expr::This),
            Some(SlotKind::Atom) => is_atom_expr(self.tgt_arena, inner),
            Some(SlotKind::Lit) => is_lit_expr(inner),
            Some(SlotKind::Int) => matches!(inner, Expr::Int(_)),
            Some(SlotKind::Float) => matches!(inner, Expr::Float(_)),
            Some(SlotKind::Rat) => matches!(inner, Expr::Rat(_)),
            Some(SlotKind::StringLit) => matches!(inner, Expr::String(_)),
            Some(SlotKind::BoolLit) => matches!(inner, Expr::Bool(_)),
            Some(SlotKind::Block) => matches!(inner, Expr::Block { .. }),
            Some(SlotKind::Method) => matches!(inner, Expr::Name(_) | Expr::Field { .. }),
            _ => false,
        };
        if !kind_ok {
            return false;
        }
        let sp = self.tgt_arena.expr_span(te).unwrap_or(Span::new(
            zed_span::FileId(0),
            zed_span::BytePos(0),
            zed_span::BytePos(0),
        ));
        let text = self.span_text(sp);
        let sym_id = match inner {
            Expr::Name(s) | Expr::Atom(s) => Some(*s),
            _ => None,
        };
        let (atom_tag, has_payload) = extract_expr_atom(self.tgt_arena, self.tgt_interner, inner);
        let bound = BoundSlot {
            text,
            ast_kind: expr_kind(self.tgt_arena, te),
            span: sp,
            expr_id: Some(te),
            sym_id,
            norm_key: norm_expr_key(self.tgt_arena, self.tgt_interner, te),
            atom_tag,
            has_payload,
            present: if spec.quant.optional {
                Some(true)
            } else {
                None
            },
            elements: None,
        };
        self.bind_slot(spec, bound, env)
    }

    fn match_binop_slot(
        &self,
        psym: SymId,
        top: BinOp,
        te: ExprId,
        lhs: ExprId,
        rhs: ExprId,
        env: &mut BindEnv,
    ) -> bool {
        let Some(spec) = self.pat.slot_for_sym(psym) else {
            return false;
        };
        let ok = match spec.kind {
            Some(SlotKind::Cmp) => matches!(
                top,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ),
            Some(SlotKind::Arith) => matches!(
                top,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::IntDiv
                    | BinOp::Mod
                    | BinOp::Pow
                    | BinOp::Concat
            ),
            Some(SlotKind::Logic) => matches!(top, BinOp::And | BinOp::Or),
            Some(SlotKind::BinOp) => true,
            _ => false,
        };
        if !ok {
            return false;
        }
        let op_str = top.as_str();
        let full = self.tgt_arena.expr_span(te).unwrap_or(Span::new(
            zed_span::FileId(0),
            zed_span::BytePos(0),
            zed_span::BytePos(0),
        ));
        let l_end = self
            .tgt_arena
            .expr_span(lhs)
            .map_or(full.start.as_usize(), |s| s.end.as_usize());
        let r_start = self
            .tgt_arena
            .expr_span(rhs)
            .map_or(full.end.as_usize(), |s| s.start.as_usize());
        let sp = if l_end <= r_start && r_start <= self.source.len() {
            if let Some(rel) = self.source[l_end..r_start].find(op_str) {
                let s0 = l_end + rel;
                Span::new(
                    full.file,
                    zed_span::BytePos(u32::try_from(s0).unwrap_or(0)),
                    zed_span::BytePos(u32::try_from(s0 + op_str.len()).unwrap_or(0)),
                )
            } else {
                full
            }
        } else {
            full
        };
        let bound = BoundSlot {
            text: op_str.to_owned(),
            ast_kind: "BinOp",
            span: sp,
            expr_id: None,
            sym_id: None,
            norm_key: op_str.to_owned(),
            atom_tag: None,
            has_payload: None,
            present: None,
            elements: None,
        };
        self.bind_slot(spec, bound, env)
    }

    pub(super) fn match_sym_or_slot(
        &self,
        psym: SymId,
        tsym: SymId,
        te: ExprId,
        ast_kind: &'static str,
        env: &mut BindEnv,
    ) -> bool {
        if let Some(spec) = self.pat.slot_for_sym(psym) {
            let name = self.tgt_interner.resolve_or_empty(tsym).to_owned();
            let sp = self.tgt_arena.expr_span(te).unwrap_or(Span::new(
                zed_span::FileId(0),
                zed_span::BytePos(0),
                zed_span::BytePos(0),
            ));
            let bound = BoundSlot {
                text: name.clone(),
                ast_kind,
                span: sp,
                expr_id: None,
                sym_id: Some(tsym),
                norm_key: name,
                atom_tag: None,
                has_payload: None,
                present: None,
                elements: None,
            };
            return self.bind_slot(spec, bound, env);
        }
        self.sym_eq(psym, tsym)
    }
}
