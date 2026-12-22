//! Session closure pool with exact mark-and-sweep reclamation, native
//! `Prim::RecFix` self-recursive closures, and zero-clone tail self-calls.

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::closure_gc_mark::MarkState;
use crate::error::KernelError;
use crate::eval::{EvalOutcome, EvalSession, FrameResult, StepTarget};
use crate::eval_frames::Frame;
use crate::eval_fuel::FuelCallAction;
use crate::fix_tx::restore_env_binding;
use crate::term::{Prim, Term, TermId};
use crate::value::{Closure, Value};
use crate::value_into::ClosureId;

const INITIAL_GC_THRESHOLD: usize = 1024;

/// Arena slot holding a lexical closure and optional native self-recursion binding.
#[derive(Clone, Debug)]
pub(crate) struct ClosureSlot {
    pub(crate) closure: Closure,
    pub(crate) self_bind: Option<SymId>,
}

/// Reusable closure arena with freelist and exact mark-and-sweep GC.
#[derive(Clone, Debug)]
pub(crate) struct ClosurePool {
    slots: Vec<Option<ClosureSlot>>,
    free: Vec<u32>,
    allocs_since_gc: usize,
    gc_threshold: usize,
}

impl ClosurePool {
    pub(crate) const fn new() -> Self {
        Self {
            slots: Vec::new(),
            free: Vec::new(),
            allocs_since_gc: 0,
            gc_threshold: INITIAL_GC_THRESHOLD,
        }
    }

    pub(crate) const fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    pub(crate) const fn needs_gc(&self) -> bool {
        self.allocs_since_gc >= self.gc_threshold
    }

    pub(crate) fn get(&self, cid: ClosureId) -> Option<&Closure> {
        self.slots
            .get(cid.0 as usize)
            .and_then(Option::as_ref)
            .map(|s| &s.closure)
    }

    pub(crate) fn get_slot(&self, cid: ClosureId) -> Option<&ClosureSlot> {
        self.slots.get(cid.0 as usize).and_then(Option::as_ref)
    }

    pub(crate) fn borrow_val<'a>(&'a self, v: &'a Value) -> Option<&'a Closure> {
        match v {
            Value::Closure(c) => Some(c),
            Value::ClosureRef(cid) => self.get(*cid),
            _ => None,
        }
    }

    pub(crate) fn diff_eq_pair(
        &self,
        a: &Value,
        b: &Value,
        stack: &mut Vec<(Value, Value)>,
    ) -> Option<bool> {
        let (ca, cb) = (self.borrow_val(a)?, self.borrow_val(b)?);
        if ca.params != cb.params || ca.body != cb.body || ca.captures.len() != cb.captures.len() {
            return Some(false);
        }
        Some(
            ca.captures
                .iter()
                .zip(cb.captures.iter())
                .all(|((ka, va), (kb, vb))| {
                    if ka == kb {
                        stack.push((va.clone(), vb.clone()));
                        true
                    } else {
                        false
                    }
                }),
        )
    }

    pub(crate) fn alloc(&mut self, slot: ClosureSlot) -> Value {
        self.allocs_since_gc += 1;
        if let Some(idx) = self.free.pop() {
            self.slots[idx as usize] = Some(slot);
            return Value::ClosureRef(ClosureId(idx));
        }
        let id = ClosureId(u32::try_from(self.slots.len()).unwrap_or(u32::MAX));
        self.slots.push(Some(slot));
        Value::ClosureRef(id)
    }
}

fn tail_reaches_restore_env_cid(frames: &[Frame], target_cid: ClosureId) -> bool {
    for frame in frames.iter().rev() {
        match frame {
            Frame::RestoreBind { .. } => continue,
            Frame::RestoreEnv(_, active_cid) => return *active_cid == Some(target_cid),
            _ => return false,
        }
    }
    false
}

impl EvalSession<'_, '_> {
    pub(crate) fn maybe_gc_arenas(&mut self, frames: &[Frame], extra_val: Option<&Value>) {
        if self.eval_depth == 1
            && self.tx_journal_depth == 0
            && self.value_trace.is_none()
            && (self.closures.needs_gc() || self.families.pmaps.needs_gc())
        {
            self.gc_arenas(frames, extra_val);
        }
    }

    pub(crate) fn gc_arenas(&mut self, frames: &[Frame], extra_val: Option<&Value>) {
        let clen = self.closures.slots.len();
        let flen = self.families.nodes.len();
        let pnlen = self.families.pmaps.node_slot_count();
        let pelen = self.families.pmaps.entry_slot_count();
        if clen == 0 && pnlen == 0 && pelen == 0 {
            return;
        }
        let (marked, pmap_nodes, pmap_entries) = {
            let mut st = MarkState::new(clen, flen, pnlen, pelen);
            st.mark_map(&self.env);
            if let Some(v) = extra_val {
                st.mark_value(v);
            }
            for f in frames {
                st.mark_frame(f);
            }
            st.mark_family_side_roots(&self.families);
            for (fid, v) in &self.active_fixes {
                st.mark_fid(*fid);
                st.mark_value(v);
            }
            for fid in self.active_cap_fids.iter().flatten() {
                st.mark_fid(*fid);
            }
            if let Some(disc) = &self.fix_discovery {
                for v in &disc.deps {
                    st.mark_value(v);
                }
                for v in &disc.seen {
                    st.mark_value(v);
                }
            }
            if let Some(trace) = &self.fix_trace {
                for v in trace {
                    st.mark_value(v);
                }
            }
            if let Some(memo) = &self.func_memo {
                for v in memo.cache_values() {
                    st.mark_value(v);
                }
            }
            while !st.work.is_empty() || !st.fam_work.is_empty() {
                while let Some(cid) = st.work.pop() {
                    if let Some(slot) = self.closures.get_slot(cid) {
                        st.mark_map(&slot.closure.captures);
                    }
                }
                while let Some(fid) = st.fam_work.pop() {
                    st.mark_family_node(&self.families, fid);
                }
            }
            (st.marked, st.pmap_nodes, st.pmap_entries)
        };
        let mut live = 0usize;
        for (i, is_live) in marked.into_iter().enumerate() {
            if is_live {
                live += 1;
            } else if self.closures.slots[i].is_some() {
                self.closures.slots[i] = None;
                self.closures
                    .free
                    .push(u32::try_from(i).unwrap_or(u32::MAX));
            }
        }
        self.closures.allocs_since_gc = 0;
        self.closures.gc_threshold = (live * 2).max(INITIAL_GC_THRESHOLD);
        if pnlen > 0 || pelen > 0 {
            self.families.pmaps.sweep(&pmap_nodes, &pmap_entries);
        }
    }

    pub(crate) fn eval_lambda_term(
        &mut self,
        params: &[SymId],
        body: TermId,
        frames: &[Frame],
    ) -> StepTarget {
        self.maybe_gc_arenas(frames, None);
        let captures = self.capture_free_vars(body, params);
        StepTarget::Apply(self.alloc_closure(Closure {
            params: params.to_vec(),
            body,
            captures,
        }))
    }

    /// Evaluates `Prim::RecFix([λself. λparams. body])`, allocating a single
    /// self-recursive closure slot with zero per-iteration closure churn.
    pub(crate) fn eval_rec_fix_prim(
        &mut self,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, KernelError> {
        let [gen_val] = <[Value; 1]>::try_from(args)
            .map_err(|_| KernelError::TypeMismatch { prim: Prim::RecFix })?;
        if gen_val.is_atom() {
            return Ok(EvalOutcome::Value(gen_val));
        }
        let (fn_sym, inner_tid, captures) = {
            let Some(gen_cl) = self.borrow_closure(&gen_val) else {
                return Err(KernelError::NotCallable);
            };
            let [fn_sym] = gen_cl.params.as_slice() else {
                return Err(KernelError::ArityMismatch {
                    expected: 1,
                    got: gen_cl.params.len(),
                });
            };
            (*fn_sym, gen_cl.body, gen_cl.captures.clone())
        };
        let Some(Term::Lambda { params, body }) = self.arena.get(inner_tid) else {
            return Err(KernelError::NotCallable);
        };
        let slot = ClosureSlot {
            closure: Closure {
                params: params.clone(),
                body: *body,
                captures,
            },
            self_bind: Some(fn_sym),
        };
        Ok(EvalOutcome::Value(self.closures.alloc(slot)))
    }

    /// Zero-clone fast path for tail-recursive self-calls (`loop` iterations and
    /// tail-recursive functions), updating parameter bindings in place without
    /// cloning `closure.captures` or allocating a fresh `BTreeMap`.
    pub(crate) fn try_fast_tail_self_call(
        &mut self,
        callee: &Value,
        args: &mut Vec<Value>,
        frames: &mut Vec<Frame>,
    ) -> Result<Option<FrameResult>, KernelError> {
        let Value::ClosureRef(cid) = *callee else {
            return Ok(None);
        };
        if !tail_reaches_restore_env_cid(frames, cid) {
            return Ok(None);
        }
        let Some(slot) = self.closures.get_slot(cid) else {
            return Ok(None);
        };
        let expected = slot.closure.params.len();
        if expected != args.len() {
            return Err(KernelError::ArityMismatch {
                expected,
                got: args.len(),
            });
        }
        let body = slot.closure.body;
        if self.func_memo.as_ref().is_some_and(|m| m.has_body(body)) {
            return Ok(None);
        }
        match self.check_func_fuel_on_call(body, frames) {
            FuelCallAction::Exhausted(atom) => {
                return Ok(Some(FrameResult::Next(StepTarget::Apply(atom))));
            }
            FuelCallAction::PushBoundary(_) => return Ok(None),
            FuelCallAction::Proceed => {}
        }
        while matches!(frames.last(), Some(Frame::RestoreBind { .. })) {
            if let Some(Frame::RestoreBind { name, prev }) = frames.pop() {
                restore_env_binding(&mut self.env, name, prev);
            }
        }
        let params = self
            .closures
            .get_slot(cid)
            .map(|s| s.closure.params.clone())
            .unwrap_or_default();
        let taken_args = std::mem::take(args);
        for (param, arg) in params.into_iter().zip(taken_args) {
            if self.value_trace.is_some() {
                self.trace_var_bind(param, &arg);
            }
            self.env.insert(param, arg);
        }
        Ok(Some(FrameResult::Next(StepTarget::Eval(body))))
    }
}
