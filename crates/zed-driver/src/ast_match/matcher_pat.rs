//! Pattern, statement, declaration, type, and annotation matching helpers.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    Annot, BindTarget, Decl, DeclId, ElseArm, Expr, MatchArm, Pat, PatId, Stmt, StmtId,
    Type as SurfType, TypeId as SurfTypeId,
};

use super::SlotKind;
use super::matcher::{BindEnv, BoundSlot, MatchCtx};
use super::matcher_shell::{pat_kind, stmt_kind};
use super::pattern_lex::SlotSpec;

impl<'a> MatchCtx<'a> {
    pub(super) fn match_pat(&self, pp: PatId, tp: PatId, env: &mut BindEnv) -> bool {
        let (Some(p), Some(t)) = (self.pat.arena.ast.pat(pp), self.tgt_arena.pat(tp)) else {
            return false;
        };
        if let Pat::Name(sym) = p
            && let Some(spec) = self.pat.slot_for_sym(*sym)
        {
            return self.match_pat_slot(spec, tp, t, env);
        }
        match (p, t) {
            (Pat::Wild, Pat::Wild) => true,
            (Pat::Name(a), Pat::Name(b)) | (Pat::String(a), Pat::String(b)) => self.sym_eq(*a, *b),
            (Pat::Int { text: a, neg: na }, Pat::Int { text: b, neg: nb })
            | (Pat::Rat { text: a, neg: na }, Pat::Rat { text: b, neg: nb })
            | (Pat::Float { text: a, neg: na }, Pat::Float { text: b, neg: nb }) => {
                na == nb && self.sym_eq(*a, *b)
            }
            (Pat::Bool(a), Pat::Bool(b)) => a == b,
            (
                Pat::Atom {
                    name: n1,
                    positional: a1,
                    fields: f1,
                },
                Pat::Atom {
                    name: n2,
                    positional: a2,
                    fields: f2,
                },
            ) => {
                let name_ok = if let Some(spec) = self.pat.slot_for_sym(*n1) {
                    let tag = format!("#{}", self.tgt_interner.resolve_or_empty(*n2));
                    let sp = self.tgt_arena.pat_span(tp).unwrap_or(Span::new(
                        zed_span::FileId(0),
                        zed_span::BytePos(0),
                        zed_span::BytePos(0),
                    ));
                    let bound = BoundSlot {
                        text: tag.clone(),
                        ast_kind: "Pat::Atom",
                        span: sp,
                        expr_id: None,
                        sym_id: Some(*n2),
                        norm_key: tag.clone(),
                        atom_tag: Some(tag),
                        has_payload: Some(!a2.is_empty() || !f2.is_empty()),
                        present: None,
                        elements: None,
                    };
                    self.bind_slot(spec, bound, env)
                } else {
                    self.sym_eq(*n1, *n2)
                };
                let wildcard_payload =
                    self.pat.slot_for_sym(*n1).is_some() && a1.is_empty() && f1.is_empty();
                name_ok
                    && (wildcard_payload
                        || (f1.len() == f2.len()
                            && a1.len() == a2.len()
                            && a1.iter().zip(a2).all(|(x, y)| self.match_pat(*x, *y, env))))
            }
            (Pat::Tuple(a), Pat::Tuple(b)) | (Pat::Or(a), Pat::Or(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.match_pat(*x, *y, env))
            }
            _ => false,
        }
    }

    fn match_pat_slot(&self, spec: &SlotSpec, tp: PatId, t: &Pat, env: &mut BindEnv) -> bool {
        let kind_ok = match spec.kind {
            None | Some(SlotKind::Pat) => true,
            Some(SlotKind::Ident) => matches!(t, Pat::Name(_)),
            Some(SlotKind::Bind) => matches!(t, Pat::Name(_) | Pat::Wild),
            Some(SlotKind::Atom) => matches!(t, Pat::Atom { .. }),
            Some(SlotKind::Lit) => matches!(
                t,
                Pat::Int { .. }
                    | Pat::Rat { .. }
                    | Pat::Float { .. }
                    | Pat::String(_)
                    | Pat::Bool(_)
            ),
            _ => false,
        };
        if !kind_ok {
            return false;
        }
        let sp = self.tgt_arena.pat_span(tp).unwrap_or(Span::new(
            zed_span::FileId(0),
            zed_span::BytePos(0),
            zed_span::BytePos(0),
        ));
        let text = self.span_text(sp);
        let (atom_tag, has_payload, sym_id) = match t {
            Pat::Atom {
                name,
                positional,
                fields,
            } => (
                Some(format!("#{}", self.tgt_interner.resolve_or_empty(*name))),
                Some(!positional.is_empty() || !fields.is_empty()),
                Some(*name),
            ),
            Pat::Name(s) => (None, None, Some(*s)),
            _ => (None, None, None),
        };
        let bound = BoundSlot {
            text: text.clone(),
            ast_kind: pat_kind(self.tgt_arena, tp),
            span: sp,
            expr_id: None,
            sym_id,
            norm_key: text,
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

    pub(super) fn match_stmt(&self, ps: StmtId, ts: StmtId, env: &mut BindEnv) -> bool {
        let (Some(p), Some(t)) = (self.pat.arena.ast.stmt(ps), self.tgt_arena.stmt(ts)) else {
            return false;
        };
        if let Stmt::Expr(pe) = p
            && let Some(Expr::Name(sym)) = self.pat.arena.ast.expr(*pe)
            && let Some(spec) = self.pat.slot_for_sym(*sym)
            && matches!(spec.kind, None | Some(SlotKind::Stmt | SlotKind::Item))
        {
            let sp = self.tgt_arena.stmt_span(ts).unwrap_or(Span::new(
                zed_span::FileId(0),
                zed_span::BytePos(0),
                zed_span::BytePos(0),
            ));
            let text = self.span_text(sp);
            let bound = BoundSlot {
                text: text.clone(),
                ast_kind: stmt_kind(self.tgt_arena, ts),
                span: sp,
                expr_id: None,
                sym_id: None,
                norm_key: text,
                atom_tag: None,
                has_payload: None,
                present: None,
                elements: None,
            };
            return self.bind_slot(spec, bound, env);
        }
        match (p, t) {
            (Stmt::Expr(e1), Stmt::Expr(e2))
            | (Stmt::Emit { value: e1, .. }, Stmt::Emit { value: e2, .. }) => {
                self.match_expr(*e1, *e2, env)
            }
            (Stmt::Return(e1), Stmt::Return(e2)) => {
                e1.len() == e2.len() && e1.iter().zip(e2).all(|(x, y)| self.match_expr(*x, *y, env))
            }
            (
                Stmt::Bind {
                    targets: t1,
                    value: v1,
                    ..
                },
                Stmt::Bind {
                    targets: t2,
                    value: v2,
                    ..
                },
            ) => {
                t1.len() == t2.len()
                    && t1
                        .iter()
                        .zip(t2)
                        .all(|(x, y)| self.match_bind_target(x, y, ts, env))
                    && self.match_expr(*v1, *v2, env)
            }
            (Stmt::While(c1), Stmt::While(c2)) | (Stmt::Until(c1), Stmt::Until(c2)) => {
                self.match_expr(*c1, *c2, env)
            }
            (Stmt::Decl(d1), Stmt::Decl(d2)) => self.match_decl(*d1, *d2, env),
            _ => false,
        }
    }

    fn match_bind_target(
        &self,
        a: &BindTarget,
        b: &BindTarget,
        ts: StmtId,
        env: &mut BindEnv,
    ) -> bool {
        match (a, b) {
            (BindTarget::Name(n1), BindTarget::Name(n2)) => {
                if let Some(spec) = self.pat.slot_for_sym(*n1) {
                    let name = self.tgt_interner.resolve_or_empty(*n2).to_owned();
                    let sp = self.tgt_arena.stmt_span(ts).unwrap_or(Span::new(
                        zed_span::FileId(0),
                        zed_span::BytePos(0),
                        zed_span::BytePos(0),
                    ));
                    let bound = BoundSlot {
                        text: name.clone(),
                        ast_kind: "BindTarget::Name",
                        span: sp,
                        expr_id: None,
                        sym_id: Some(*n2),
                        norm_key: name,
                        atom_tag: None,
                        has_payload: None,
                        present: None,
                        elements: None,
                    };
                    return self.bind_slot(spec, bound, env);
                }
                self.sym_eq(*n1, *n2)
            }
            (BindTarget::Wild, BindTarget::Wild) => true,
            _ => false,
        }
    }

    pub(super) fn match_decl(&self, pd: DeclId, td: DeclId, env: &mut BindEnv) -> bool {
        let (Some(p), Some(t)) = (self.pat.arena.ast.decl(pd), self.tgt_arena.decl(td)) else {
            return false;
        };
        match (p, t) {
            (
                Decl::Function {
                    name: n1,
                    params: p1,
                    ret_ty: r1,
                    body: b1,
                    ..
                },
                Decl::Function {
                    name: n2,
                    params: p2,
                    ret_ty: r2,
                    body: b2,
                    ..
                },
            ) => {
                let ret_ok = match (r1, r2) {
                    (Some(rt1), Some(rt2)) => self.match_type(*rt1, *rt2, env),
                    (None, _) => true,
                    (Some(_), None) => false,
                };
                self.match_decl_name(*n1, *n2, td, env)
                    && self.match_fn_params(p1, p2, env)
                    && ret_ok
                    && self.match_expr(*b1, *b2, env)
            }
            (
                Decl::Bind {
                    targets: t1,
                    value: v1,
                    ..
                },
                Decl::Bind {
                    targets: t2,
                    value: v2,
                    ..
                },
            ) => {
                t1.len() == t2.len()
                    && t1
                        .iter()
                        .zip(t2)
                        .all(|(x, y)| self.match_bind_target(x, y, StmtId(0), env))
                    && self.match_expr(*v1, *v2, env)
            }
            (
                Decl::Annotated {
                    annots: a1,
                    decl: d1,
                },
                Decl::Annotated {
                    annots: a2,
                    decl: d2,
                },
            ) => {
                a1.len() == a2.len()
                    && a1.iter().zip(a2).all(|(x, y)| self.match_annot(x, y, env))
                    && self.match_decl(*d1, *d2, env)
            }
            _ => false,
        }
    }

    fn match_fn_params(
        &self,
        p1: &[zed_syntax::ast::Param],
        p2: &[zed_syntax::ast::Param],
        env: &mut BindEnv,
    ) -> bool {
        let mut memo = vec![false; (p1.len() + 1) * (p2.len() + 1)];
        self.match_seq_dp(
            p1,
            p2,
            0,
            0,
            p2.len() + 1,
            &mut memo,
            |pp| self.pat.slot_for_sym(pp.name).filter(|s| s.quant.variadic),
            |pp, tp, e| {
                let name_ok = if let Some(spec) = self.pat.slot_for_sym(pp.name) {
                    let name = self.tgt_interner.resolve_or_empty(tp.name).to_owned();
                    let bound = BoundSlot {
                        text: name.clone(),
                        ast_kind: "Param",
                        span: tp.span,
                        expr_id: None,
                        sym_id: Some(tp.name),
                        norm_key: name,
                        atom_tag: None,
                        has_payload: None,
                        present: None,
                        elements: None,
                    };
                    self.bind_slot(spec, bound, e)
                } else {
                    self.sym_eq(pp.name, tp.name)
                };
                let ty_ok = match (pp.ty, tp.ty) {
                    (Some(pt), Some(tt)) => self.match_type(pt, tt, e),
                    (None, _) => true,
                    (Some(_), None) => false,
                };
                name_ok && ty_ok
            },
            |tp| (tp.span, "Param", None),
            env,
        )
    }

    fn match_decl_name(&self, psym: SymId, tsym: SymId, td: DeclId, env: &mut BindEnv) -> bool {
        if let Some(spec) = self.pat.slot_for_sym(psym) {
            let name = self.tgt_interner.resolve_or_empty(tsym).to_owned();
            let sp = self.tgt_arena.decl_span(td).unwrap_or(Span::new(
                zed_span::FileId(0),
                zed_span::BytePos(0),
                zed_span::BytePos(0),
            ));
            let bound = BoundSlot {
                text: name.clone(),
                ast_kind: "Ident",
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

    pub(super) fn match_type(&self, pt: SurfTypeId, tt: SurfTypeId, env: &mut BindEnv) -> bool {
        let (Some(p), Some(t)) = (self.pat.arena.ast.ty(pt), self.tgt_arena.ty(tt)) else {
            return false;
        };
        if let SurfType::Name(path) = p
            && path.len() == 1
            && let Some(spec) = self.pat.slot_for_sym(path[0])
        {
            let sp = self.tgt_arena.type_span(tt).unwrap_or(Span::new(
                zed_span::FileId(0),
                zed_span::BytePos(0),
                zed_span::BytePos(0),
            ));
            let text = self.span_text(sp);
            let bound = BoundSlot {
                text: text.clone(),
                ast_kind: "Type",
                span: sp,
                expr_id: None,
                sym_id: None,
                norm_key: text,
                atom_tag: None,
                has_payload: None,
                present: None,
                elements: None,
            };
            return self.bind_slot(spec, bound, env);
        }
        match (p, t) {
            (SurfType::Infer, SurfType::Infer) | (SurfType::Hole, SurfType::Hole) => true,
            (SurfType::Name(a), SurfType::Name(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.sym_eq(*x, *y))
            }
            (SurfType::Atom(a), SurfType::Atom(b)) => self.sym_eq(*a, *b),
            (SurfType::Or(a), SurfType::Or(b)) | (SurfType::And(a), SurfType::And(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.match_type(*x, *y, env))
            }
            _ => false,
        }
    }

    pub(super) fn match_annot(&self, pa: &Annot, ta: &Annot, env: &mut BindEnv) -> bool {
        if let Some(spec) = self.pat.slot_for_sym(pa.name) {
            let name = self.tgt_interner.resolve_or_empty(ta.name).to_owned();
            let bound = BoundSlot {
                text: format!("@{name}"),
                ast_kind: "Annot",
                span: ta.span,
                expr_id: None,
                sym_id: Some(ta.name),
                norm_key: format!("@{name}"),
                atom_tag: None,
                has_payload: None,
                present: None,
                elements: None,
            };
            return self.bind_slot(spec, bound, env);
        }
        self.sym_eq(pa.name, ta.name)
    }

    pub(super) fn match_single_arm(&self, pa: &MatchArm, ta: &MatchArm, env: &mut BindEnv) -> bool {
        self.match_pat(pa.pat, ta.pat, env) && self.match_expr(pa.body, ta.body, env)
    }

    pub(super) fn match_single_else_arm(
        &self,
        pa: &ElseArm,
        ta: &ElseArm,
        env: &mut BindEnv,
    ) -> bool {
        let pat_ok = match (pa.pat, ta.pat) {
            (Some(pp), Some(tp)) => self.match_pat(pp, tp, env),
            (None, None) => true,
            _ => false,
        };
        pat_ok && self.match_expr(pa.body, ta.body, env)
    }
}
