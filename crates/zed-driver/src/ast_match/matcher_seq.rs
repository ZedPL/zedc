//! `O(P*K)` memoized DP ordered sequence matching and bounded concrete-first
//! unordered container matching (Ch. VI.6 §6.3.2 Category 7).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, DeclId, ElseArm, Expr, ExprId, MatchArm, Pat, PatId, Stmt, StmtId};

use super::matcher::{BindEnv, BoundElem, BoundSlot, MatchCtx};
use super::matcher_shell::{decl_kind, expr_kind, stmt_kind};
use super::pattern_lex::SlotSpec;

impl<'a> MatchCtx<'a> {
    pub(super) fn match_match_arms(
        &self,
        p_arms: &[MatchArm],
        t_arms: &[MatchArm],
        env: &mut BindEnv,
    ) -> bool {
        let ordered = self.req.ordered.unwrap_or(false);
        if !ordered {
            let mut steps = self.req.max_backtrack_steps;
            let mut used = vec![false; t_arms.len()];
            return self.match_arms_unordered(p_arms, t_arms, &mut used, env, &mut steps);
        }
        let mut memo = vec![false; (p_arms.len() + 1) * (t_arms.len() + 1)];
        self.match_seq_dp(
            p_arms,
            t_arms,
            0,
            0,
            t_arms.len() + 1,
            &mut memo,
            |pa| self.pat_variadic_spec(pa.pat),
            |pa, ta, e| self.match_single_arm(pa, ta, e),
            |ta| {
                (
                    self.tgt_arena.pat_span(ta.pat).unwrap_or(Span::new(
                        zed_span::FileId(0),
                        zed_span::BytePos(0),
                        zed_span::BytePos(0),
                    )),
                    "MatchArm",
                    Some(ta.body),
                )
            },
            env,
        )
    }

    fn match_arms_unordered(
        &self,
        p_arms: &[MatchArm],
        t_arms: &[MatchArm],
        used: &mut [bool],
        env: &mut BindEnv,
        steps: &mut usize,
    ) -> bool {
        let mut fixed: Vec<&MatchArm> = Vec::new();
        let mut variadics: Vec<&SlotSpec> = Vec::new();
        for pa in p_arms {
            if let Some(spec) = self.pat_variadic_spec(pa.pat) {
                variadics.push(spec);
            } else {
                fixed.push(pa);
            }
        }
        // Concrete-first ordering: concrete patterns before slot patterns.
        fixed.sort_by_key(|pa| u8::from(self.is_slot_pat(pa.pat)));
        self.match_fixed_arms_bt(&fixed, 0, t_arms, used, &variadics, env, steps)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "bounded backtracking over unordered match arms"
    )]
    fn match_fixed_arms_bt(
        &self,
        fixed: &[&MatchArm],
        idx: usize,
        t_arms: &[MatchArm],
        used: &mut [bool],
        variadics: &[&SlotSpec],
        env: &mut BindEnv,
        steps: &mut usize,
    ) -> bool {
        if *steps == 0 {
            return false;
        }
        *steps -= 1;
        if idx == fixed.len() {
            let rem: Vec<BoundElem> = t_arms
                .iter()
                .enumerate()
                .filter(|(i, _)| !used[*i])
                .map(|(_, ta)| BoundElem {
                    span: self.arm_span(ta.pat, ta.body),
                    ast_kind: "MatchArm",
                    expr_id: Some(ta.body),
                })
                .collect();
            return self.absorb_unordered_remainder(variadics, rem, env);
        }
        for i in 0..t_arms.len() {
            if used[i] {
                continue;
            }
            let saved = env.clone();
            if self.match_single_arm(fixed[idx], &t_arms[i], env) {
                used[i] = true;
                if self.match_fixed_arms_bt(fixed, idx + 1, t_arms, used, variadics, env, steps) {
                    return true;
                }
                used[i] = false;
            }
            *env = saved;
        }
        false
    }

    pub(super) fn match_call_args(
        &self,
        p_args: &[CallArg],
        t_args: &[CallArg],
        env: &mut BindEnv,
    ) -> bool {
        let mut memo = vec![false; (p_args.len() + 1) * (t_args.len() + 1)];
        self.match_seq_dp(
            p_args,
            t_args,
            0,
            0,
            t_args.len() + 1,
            &mut memo,
            |pa| pa.value.and_then(|v| self.expr_variadic_spec(v)),
            |pa, ta, e| match (pa.value, ta.value) {
                (Some(pv), Some(tv)) => self.match_expr(pv, tv, e),
                (None, None) => true,
                _ => false,
            },
            |ta| {
                let sp = ta
                    .value
                    .and_then(|v| self.tgt_arena.expr_span(v))
                    .unwrap_or(Span::new(
                        zed_span::FileId(0),
                        zed_span::BytePos(0),
                        zed_span::BytePos(0),
                    ));
                let kind = ta.value.map_or("CallArg", |v| expr_kind(self.tgt_arena, v));
                (sp, kind, ta.value)
            },
            env,
        )
    }

    pub(super) fn match_expr_seq(
        &self,
        p_es: &[ExprId],
        t_es: &[ExprId],
        env: &mut BindEnv,
    ) -> bool {
        let mut memo = vec![false; (p_es.len() + 1) * (t_es.len() + 1)];
        self.match_seq_dp(
            p_es,
            t_es,
            0,
            0,
            t_es.len() + 1,
            &mut memo,
            |&pe| self.expr_variadic_spec(pe),
            |&pe, &te, e| self.match_expr(pe, te, e),
            |&te| {
                (
                    self.tgt_arena.expr_span(te).unwrap_or(Span::new(
                        zed_span::FileId(0),
                        zed_span::BytePos(0),
                        zed_span::BytePos(0),
                    )),
                    expr_kind(self.tgt_arena, te),
                    Some(te),
                )
            },
            env,
        )
    }

    pub(super) fn match_decl_seq(
        &self,
        p_ds: &[DeclId],
        t_ds: &[DeclId],
        env: &mut BindEnv,
    ) -> bool {
        let mut memo = vec![false; (p_ds.len() + 1) * (t_ds.len() + 1)];
        self.match_seq_dp(
            p_ds,
            t_ds,
            0,
            0,
            t_ds.len() + 1,
            &mut memo,
            |_| None,
            |&pd, &td, e| self.match_decl(pd, td, e),
            |&td| {
                (
                    self.tgt_arena.decl_span(td).unwrap_or(Span::new(
                        zed_span::FileId(0),
                        zed_span::BytePos(0),
                        zed_span::BytePos(0),
                    )),
                    decl_kind(self.tgt_arena, td),
                    None,
                )
            },
            env,
        )
    }

    pub(super) fn match_block_items(
        &self,
        p_stmts: &[StmtId],
        p_tail: Option<ExprId>,
        t_stmts: &[StmtId],
        t_tail: Option<ExprId>,
        env: &mut BindEnv,
    ) -> bool {
        #[derive(Clone, Copy)]
        enum PItem {
            Stmt(StmtId),
            Tail(ExprId),
        }
        #[derive(Clone, Copy)]
        enum TItem {
            Stmt(StmtId),
            Tail(ExprId),
        }
        let mut p_items: Vec<PItem> = p_stmts.iter().copied().map(PItem::Stmt).collect();
        if let Some(pt) = p_tail {
            p_items.push(PItem::Tail(pt));
        }
        let mut t_items: Vec<TItem> = t_stmts.iter().copied().map(TItem::Stmt).collect();
        if let Some(tt) = t_tail {
            t_items.push(TItem::Tail(tt));
        }
        let mut memo = vec![false; (p_items.len() + 1) * (t_items.len() + 1)];
        self.match_seq_dp(
            &p_items,
            &t_items,
            0,
            0,
            t_items.len() + 1,
            &mut memo,
            |pi| match pi {
                PItem::Tail(e) => self.expr_variadic_spec(*e),
                PItem::Stmt(s) => match self.pat.arena.ast.stmt(*s) {
                    Some(Stmt::Expr(e)) => self.expr_variadic_spec(*e),
                    _ => None,
                },
            },
            |pi, ti, e| match (pi, ti) {
                (PItem::Stmt(ps), TItem::Stmt(ts)) => self.match_stmt(*ps, *ts, e),
                (PItem::Tail(pe), TItem::Tail(te)) => self.match_expr(*pe, *te, e),
                (PItem::Tail(pe), TItem::Stmt(ts)) => match self.tgt_arena.stmt(*ts) {
                    Some(Stmt::Expr(te)) => self.match_expr(*pe, *te, e),
                    _ => false,
                },
                (PItem::Stmt(ps), TItem::Tail(te)) => match self.pat.arena.ast.stmt(*ps) {
                    Some(Stmt::Expr(pe)) => self.match_expr(*pe, *te, e),
                    _ => false,
                },
            },
            |ti| match ti {
                TItem::Stmt(s) => (
                    self.tgt_arena.stmt_span(*s).unwrap_or(Span::new(
                        zed_span::FileId(0),
                        zed_span::BytePos(0),
                        zed_span::BytePos(0),
                    )),
                    stmt_kind(self.tgt_arena, *s),
                    None,
                ),
                TItem::Tail(e) => (
                    self.tgt_arena.expr_span(*e).unwrap_or(Span::new(
                        zed_span::FileId(0),
                        zed_span::BytePos(0),
                        zed_span::BytePos(0),
                    )),
                    expr_kind(self.tgt_arena, *e),
                    Some(*e),
                ),
            },
            env,
        )
    }

    #[expect(clippy::too_many_arguments, reason = "O(P*K) memoized sequence DP")]
    pub(super) fn match_seq_dp<P, T>(
        &self,
        p: &[P],
        t: &[T],
        pi: usize,
        ti: usize,
        stride: usize,
        failed: &mut [bool],
        variadic_fn: impl Fn(&P) -> Option<&'a SlotSpec> + Copy,
        elem_match: impl Fn(&P, &T, &mut BindEnv) -> bool + Copy,
        elem_meta: impl Fn(&T) -> (Span, &'static str, Option<ExprId>) + Copy,
        env: &mut BindEnv,
    ) -> bool {
        if pi == p.len() {
            return ti == t.len();
        }
        let key = pi * stride + ti;
        if failed[key] {
            return false;
        }
        if let Some(spec) = variadic_fn(&p[pi]) {
            let rem = t.len() - ti;
            let hi = spec.quant.max.map_or(rem, |m| m.min(rem));
            for take in spec.quant.min..=hi {
                let saved = env.clone();
                let elems: Vec<BoundElem> = t[ti..ti + take]
                    .iter()
                    .map(|x| {
                        let (span, ast_kind, expr_id) = elem_meta(x);
                        BoundElem {
                            span,
                            ast_kind,
                            expr_id,
                        }
                    })
                    .collect();
                if self.bind_variadic_elems(spec, elems, env)
                    && self.match_seq_dp(
                        p,
                        t,
                        pi + 1,
                        ti + take,
                        stride,
                        failed,
                        variadic_fn,
                        elem_match,
                        elem_meta,
                        env,
                    )
                {
                    return true;
                }
                *env = saved;
            }
            failed[key] = true;
            return false;
        }
        if ti == t.len() {
            failed[key] = true;
            return false;
        }
        let saved = env.clone();
        if elem_match(&p[pi], &t[ti], env)
            && self.match_seq_dp(
                p,
                t,
                pi + 1,
                ti + 1,
                stride,
                failed,
                variadic_fn,
                elem_match,
                elem_meta,
                env,
            )
        {
            return true;
        }
        *env = saved;
        failed[key] = true;
        false
    }

    pub(super) fn absorb_unordered_remainder(
        &self,
        variadics: &[&SlotSpec],
        rem: Vec<BoundElem>,
        env: &mut BindEnv,
    ) -> bool {
        if variadics.is_empty() {
            return rem.is_empty();
        }
        let spec = variadics[0];
        let n = rem.len();
        if n < spec.quant.min || spec.quant.max.is_some_and(|mx| n > mx) {
            return false;
        }
        self.bind_variadic_elems(spec, rem, env)
    }

    pub(super) fn bind_variadic_elems(
        &self,
        spec: &SlotSpec,
        elems: Vec<BoundElem>,
        env: &mut BindEnv,
    ) -> bool {
        let sp = match (elems.first(), elems.last()) {
            (Some(a), Some(b)) => Span::new(a.span.file, a.span.start, b.span.end),
            _ => Span::new(
                zed_span::FileId(0),
                zed_span::BytePos(0),
                zed_span::BytePos(0),
            ),
        };
        let text = self.span_text(sp);
        let present = if spec.quant.optional {
            Some(!elems.is_empty())
        } else {
            None
        };
        let bound = BoundSlot {
            text: text.clone(),
            ast_kind: if spec.quant.variadic { "Seq" } else { "Opt" },
            span: sp,
            expr_id: None,
            sym_id: None,
            norm_key: text,
            atom_tag: None,
            has_payload: None,
            present,
            elements: if spec.quant.variadic {
                Some(elems)
            } else {
                None
            },
        };
        self.bind_slot(spec, bound, env)
    }

    pub(super) fn else_arm_span(&self, ta: &ElseArm) -> Span {
        let s = ta
            .pat
            .and_then(|p| self.tgt_arena.pat_span(p))
            .unwrap_or(ta.span);
        let e = self.tgt_arena.expr_span(ta.body).unwrap_or(s);
        Span::new(s.file, s.start, e.end)
    }

    fn arm_span(&self, pat: PatId, body: ExprId) -> Span {
        let s = self.tgt_arena.pat_span(pat).unwrap_or(Span::new(
            zed_span::FileId(0),
            zed_span::BytePos(0),
            zed_span::BytePos(0),
        ));
        let e = self.tgt_arena.expr_span(body).unwrap_or(s);
        Span::new(s.file, s.start, e.end)
    }

    pub(super) fn is_slot_pat(&self, pid: PatId) -> bool {
        matches!(self.pat.arena.ast.pat(pid), Some(Pat::Name(s)) if self.pat.slot_for_sym(*s).is_some())
    }

    fn expr_variadic_spec(&self, eid: ExprId) -> Option<&'a SlotSpec> {
        let Expr::Name(sym) = self.pat.arena.ast.expr(eid)? else {
            return None;
        };
        let spec = self.pat.slot_for_sym(*sym)?;
        (spec.quant.variadic || spec.quant.optional).then_some(spec)
    }

    pub(super) fn pat_variadic_spec(&self, pid: PatId) -> Option<&'a SlotSpec> {
        let Pat::Name(sym) = self.pat.arena.ast.pat(pid)? else {
            return None;
        };
        let spec = self.pat.slot_for_sym(*sym)?;
        (spec.quant.variadic || spec.quant.optional).then_some(spec)
    }

    pub(super) fn sym_eq(&self, a: SymId, b: SymId) -> bool {
        self.pat.arena.interner.resolve_or_empty(a) == self.tgt_interner.resolve_or_empty(b)
    }
}
