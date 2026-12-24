//! Else-arm and record-field sequence matching helpers (Ch. VI.6 §6.2.4).

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::ast::{ElseArm, RecordField};

use super::matcher::{BindEnv, BoundElem, MatchCtx};
use super::pattern_lex::SlotSpec;

impl<'a> MatchCtx<'a> {
    pub(super) fn match_else_arms(
        &self,
        p_arms: &[ElseArm],
        t_arms: &[ElseArm],
        env: &mut BindEnv,
    ) -> bool {
        let ordered = self.req.ordered.unwrap_or(false);
        if !ordered {
            let mut steps = self.req.max_backtrack_steps;
            let mut used = vec![false; t_arms.len()];
            return self.match_else_unordered(p_arms, t_arms, &mut used, env, &mut steps);
        }
        let mut memo = vec![false; (p_arms.len() + 1) * (t_arms.len() + 1)];
        self.match_seq_dp(
            p_arms,
            t_arms,
            0,
            0,
            t_arms.len() + 1,
            &mut memo,
            |pa| pa.pat.and_then(|p| self.pat_variadic_spec(p)),
            |pa, ta, e| self.match_single_else_arm(pa, ta, e),
            |ta| (self.else_arm_span(ta), "ElseArm", Some(ta.body)),
            env,
        )
    }

    fn match_else_unordered(
        &self,
        p_arms: &[ElseArm],
        t_arms: &[ElseArm],
        used: &mut [bool],
        env: &mut BindEnv,
        steps: &mut usize,
    ) -> bool {
        let mut fixed: Vec<&ElseArm> = Vec::new();
        let mut variadics: Vec<&SlotSpec> = Vec::new();
        for pa in p_arms {
            if let Some(spec) = pa.pat.and_then(|p| self.pat_variadic_spec(p)) {
                variadics.push(spec);
            } else {
                fixed.push(pa);
            }
        }
        fixed.sort_by_key(|pa| u8::from(pa.pat.is_some_and(|p| self.is_slot_pat(p))));
        self.match_fixed_else_bt(&fixed, 0, t_arms, used, &variadics, env, steps)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "bounded backtracking over unordered else arms"
    )]
    fn match_fixed_else_bt(
        &self,
        fixed: &[&ElseArm],
        idx: usize,
        t_arms: &[ElseArm],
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
                    span: self.else_arm_span(ta),
                    ast_kind: "ElseArm",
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
            if self.match_single_else_arm(fixed[idx], &t_arms[i], env) {
                used[i] = true;
                if self.match_fixed_else_bt(fixed, idx + 1, t_arms, used, variadics, env, steps) {
                    return true;
                }
                used[i] = false;
            }
            *env = saved;
        }
        false
    }

    pub(super) fn match_record_fields(
        &self,
        p_fs: &[RecordField],
        t_fs: &[RecordField],
        env: &mut BindEnv,
    ) -> bool {
        let mut used = vec![false; t_fs.len()];
        let mut variadic: Option<&SlotSpec> = None;
        for pf in p_fs {
            if let Some(spec) = self.pat.slot_for_sym(pf.name)
                && (spec.quant.variadic || spec.quant.optional)
            {
                variadic = Some(spec);
                continue;
            }
            let Some(pos) = t_fs.iter().enumerate().position(|(i, tf)| {
                !used[i]
                    && self.sym_eq(pf.name, tf.name)
                    && match (pf.value, tf.value) {
                        (Some(pv), Some(tv)) => self.match_expr(pv, tv, env),
                        (None, None) => true,
                        _ => false,
                    }
            }) else {
                return false;
            };
            used[pos] = true;
        }
        let rem: Vec<BoundElem> = t_fs
            .iter()
            .enumerate()
            .filter(|(i, _)| !used[*i])
            .map(|(_, tf)| BoundElem {
                span: tf
                    .value
                    .and_then(|v| self.tgt_arena.expr_span(v))
                    .unwrap_or(Span::new(
                        zed_span::FileId(0),
                        zed_span::BytePos(0),
                        zed_span::BytePos(0),
                    )),
                ast_kind: "RecordField",
                expr_id: tf.value,
            })
            .collect();
        match variadic {
            None => rem.is_empty(),
            Some(spec) => self.absorb_unordered_remainder(&[spec], rem, env),
        }
    }
}
