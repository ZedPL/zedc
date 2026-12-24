//! Exact parameter-flow slot forwarding, direct-parameter guards, pure-data
//! parameter filtering, and shape-deduplicated taint merging for higher-order
//! `ParamFnCall` / `OuterParamFnCall` propagation (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{Expr, ExprId};

use super::analyze::TaintBuilder;
use super::closure_env::{OuterParamFnCall, ParamFnCall, ParamFnCallArg};
use super::outer_calls::CallChainMap;
use super::param_flow::ParamPathBind;
use super::param_mask::{OuterCaptures, ParamMask};
use super::path_map::project_flow_by_path;
use super::sink_unresolved::{MappedArgSlot, ResolvedCallArg};
use super::transfer::TaintVal;

/// Per-callable sparse expression taint map cleared between callables so large
/// multi-thousand-unit graphs keep `expr_vals` L1-cache-resident (`O(|fn_body|)`)
/// instead of allocating multi-hundred-MiB `DenseMap<u32, TaintVal>` buffers.
#[derive(Default)]
pub(super) struct ExprValsMap(FastHashMap<u32, TaintVal>);

impl ExprValsMap {
    #[inline]
    pub(super) fn new() -> Self {
        Self(FastHashMap::default())
    }

    #[inline]
    pub(super) fn get(&self, key: u32) -> Option<&TaintVal> {
        self.0.get(&key)
    }

    #[inline]
    pub(super) fn insert(&mut self, key: u32, val: TaintVal) {
        if val.val.is_clean()
            && val.domain.is_clean()
            && val.secret.is_clean()
            && val.param_mask.is_empty()
            && val.outer.is_empty()
        {
            if !self.0.is_empty() {
                let _ = self.0.remove(&key);
            }
            return;
        }
        let _ = self.0.insert(key, val);
    }

    #[inline]
    pub(super) fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    pub(super) fn iter(&self) -> impl Iterator<Item = (u32, &TaintVal)> {
        self.0.iter().map(|(&k, v)| (k, v))
    }

    pub(super) fn flush_into_summaries(
        &self,
        dst: Option<&mut zed_ds::DenseMap<u32, super::TaintSummary>>,
        lattice: &super::lattice::TaintLattice,
    ) {
        if let Some(es) = dst {
            for (raw_eid, tv) in self.iter() {
                let _ = es.insert(raw_eid, super::tv_to_summary(tv, lattice));
            }
        }
    }
}

impl TaintBuilder<'_> {
    /// Returns the owning callable whose parameter `DefId`s are visible inside
    /// `nid` in `O(1)` (`R6-R9-U4`).
    pub(super) fn param_owner_for_node(&self, nid: u32) -> u32 {
        self.param_default_owner
            .get(&nid)
            .map_or(nid, |&(owner, _)| owner)
    }

    /// Returns `true` iff `param_idx` of `nid` (or its owning callable for
    /// `ParamDefault` nodes) is provably a pure-data parameter incapable of
    /// holding a callable or sink.
    pub(super) fn is_node_param_pure_data(&self, nid: usize, param_idx: usize) -> bool {
        let owner = self.param_owner_for_node(nid as u32) as usize;
        self.nodes
            .get(owner)
            .and_then(|m| m.params.get(param_idx))
            .and_then(|p| p.def_id)
            .is_some_and(|d| self.flows.pure_data_params.contains(&d))
    }

    /// Returns `true` iff `def_id` is a non-pure-data formal parameter (or
    /// preceding struct field inside a `StructFieldDefault`).
    pub(super) fn is_direct_param_def(&self, def_id: DefId) -> bool {
        if self.flows.pure_data_params.contains(&def_id) {
            return false;
        }
        if self
            .resolved
            .def(def_id)
            .is_some_and(|info| matches!(info.kind, zed_resolve::DefKind::Param))
        {
            return true;
        }
        self.cur_eval_nid.is_some_and(|cur| {
            self.struct_default_owner
                .get(&cur)
                .is_some_and(|&(decl_id, _)| {
                    self.struct_field_def_idx.contains_key(&(decl_id, def_id))
                })
        })
    }

    /// Returns `true` iff peeled `base` directly references `this` or a
    /// non-pure-data formal parameter (never a lambda, call, conditional, or
    /// local bound to a non-parameter expression).
    pub(super) fn is_direct_param_base(&self, base: ExprId) -> bool {
        match self.ast.expr(base) {
            Some(Expr::This) => true,
            Some(Expr::Name(_)) => matches!(
                self.resolved.expr_resolution(base),
                Some(Resolution::Single(d)) if self.is_direct_param_def(*d)
            ),
            _ => false,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "forwards slot parameter, outer-parameter, or chained-call invocations to cur_eval_nid"
    )]
    pub(super) fn maybe_forward_slot_call(
        &mut self,
        fn_slot: &MappedArgSlot,
        callee_path: &[SymId],
        resolved_args: &[ResolvedCallArg],
        remaining_chain: &[Vec<ResolvedCallArg>],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        call_chains: &CallChainMap,
        expr_vals: &ExprValsMap,
    ) {
        if callee_path.is_empty()
            && fn_slot.src_path.is_empty()
            && let Some(chain) = call_chains.get_expr_or_def(fn_slot.expr, fn_slot.pun_def)
        {
            self.forward_call_chain_slot(chain, resolved_args, remaining_chain);
            return;
        }
        let mut combined_path = fn_slot.src_path.clone();
        combined_path.extend_from_slice(callee_path);
        if let Some(e) = fn_slot.expr {
            if matches!(
                self.ast.expr(self.peel_tail_expr(e)),
                Some(Expr::Lambda { .. })
            ) {
                return;
            }
            if self.forward_expr_or_def_slot_flow(
                Some(e),
                None,
                &combined_path,
                resolved_args,
                remaining_chain,
            ) {
                return;
            }
            if let Some((pmask, mut prefix)) =
                self.extract_param_field_access(e, param_paths, expr_vals)
                && !pmask.is_empty()
            {
                prefix.extend_from_slice(&combined_path);
                self.forward_param_fn_call(&pmask, prefix, resolved_args, remaining_chain);
            }
            if self.flows.param_def_owner.is_empty() && !fn_slot.val.outer.is_empty() {
                let (base, mut prefix, _) = self.peel_field_chain_full(e);
                if self.is_direct_param_base(base) {
                    prefix.extend_from_slice(&combined_path);
                    self.forward_outer_slot_call(
                        &fn_slot.val.outer,
                        &prefix,
                        resolved_args,
                        remaining_chain,
                    );
                }
            }
            return;
        }
        if let Some(d) = fn_slot.pun_def {
            if self.forward_expr_or_def_slot_flow(
                None,
                Some(d),
                &combined_path,
                resolved_args,
                remaining_chain,
            ) {
                return;
            }
            if let Some(b) = param_paths.get(&d)
                && !b.pmask.is_empty()
            {
                let mut prefix = b.prefix.clone();
                prefix.extend_from_slice(&combined_path);
                self.forward_param_fn_call(&b.pmask, prefix, resolved_args, remaining_chain);
                return;
            }
            if !self.is_direct_param_def(d) {
                return;
            }
        }
        if !fn_slot.val.param_mask.is_empty() {
            self.forward_param_fn_call(
                &fn_slot.val.param_mask,
                combined_path.clone(),
                resolved_args,
                remaining_chain,
            );
        }
        if !fn_slot.val.outer.is_empty() {
            self.forward_outer_slot_call(
                &fn_slot.val.outer,
                &combined_path,
                resolved_args,
                remaining_chain,
            );
        }
    }

    fn forward_expr_or_def_slot_flow(
        &mut self,
        expr: Option<ExprId>,
        pun_def: Option<DefId>,
        combined_path: &[SymId],
        resolved_args: &[ResolvedCallArg],
        remaining_chain: &[Vec<ResolvedCallArg>],
    ) -> bool {
        let Some(cur_nid) = self.cur_eval_nid else {
            return false;
        };
        let effective_owner = self.param_owner_for_node(cur_nid);
        let raw_flow = if let Some(e) = expr {
            self.eval_expr_flow_in(e, Some(effective_owner))
        } else if let Some(d) = pun_def {
            self.flow_for_def_deps_in(d, Some(effective_owner), None)
        } else {
            return false;
        };
        let proj_refs = if combined_path.is_empty() {
            raw_flow.param_refs
        } else {
            project_flow_by_path(&raw_flow, combined_path).param_refs
        };
        if proj_refs.is_empty() {
            return false;
        }
        for r in proj_refs {
            if r.owner_nid == effective_owner {
                self.forward_param_fn_call(
                    &ParamMask::single(r.param_idx),
                    r.src_path,
                    resolved_args,
                    remaining_chain,
                );
            } else {
                let outer = OuterCaptures::single(r.owner_nid, ParamMask::single(r.param_idx));
                self.forward_outer_slot_call(&outer, &r.src_path, resolved_args, remaining_chain);
            }
        }
        true
    }

    fn forward_param_fn_call(
        &mut self,
        fn_pmask: &ParamMask,
        field_path: Vec<SymId>,
        resolved_args: &[ResolvedCallArg],
        remaining_chain: &[Vec<ResolvedCallArg>],
    ) {
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let to_arg = |r: &ResolvedCallArg| ParamFnCallArg {
            label: None,
            param_mask: r.slot.val.param_mask.clone(),
            taint: r.slot.val.effective(),
        };
        let fwd_args: Vec<ParamFnCallArg> = resolved_args.iter().map(to_arg).collect();
        let fwd_chain: Vec<Vec<ParamFnCallArg>> = remaining_chain
            .iter()
            .map(|step| step.iter().map(to_arg).collect())
            .collect();
        let mut params = Vec::new();
        fn_pmask.for_each_bit(|p| params.push(p));
        for caller_fn_param in params {
            self.push_param_fn_call(
                cur_nid as usize,
                ParamFnCall {
                    fn_param: caller_fn_param,
                    field_path: field_path.clone(),
                    args: fwd_args.clone(),
                    chained_args: fwd_chain.clone(),
                },
            );
        }
    }
}

pub(super) fn same_param_call_shape(a: &ParamFnCall, b: &ParamFnCall) -> bool {
    a.fn_param == b.fn_param
        && a.field_path == b.field_path
        && a.args.len() == b.args.len()
        && a.chained_args.len() == b.chained_args.len()
        && a.args
            .iter()
            .zip(&b.args)
            .all(|(x, y)| x.label == y.label && x.param_mask == y.param_mask)
        && a.chained_args.iter().zip(&b.chained_args).all(|(sa, sb)| {
            sa.len() == sb.len()
                && sa
                    .iter()
                    .zip(sb)
                    .all(|(x, y)| x.label == y.label && x.param_mask == y.param_mask)
        })
}

pub(super) fn merge_param_call_taint(dst: &mut ParamFnCall, src: &ParamFnCall) -> bool {
    let mut changed = false;
    for (ea, na) in dst.args.iter_mut().zip(&src.args) {
        let joined = ea.taint.join(na.taint);
        if joined != ea.taint {
            ea.taint = joined;
            changed = true;
        }
    }
    for (es, ns) in dst.chained_args.iter_mut().zip(&src.chained_args) {
        for (ea, na) in es.iter_mut().zip(ns) {
            let joined = ea.taint.join(na.taint);
            if joined != ea.taint {
                ea.taint = joined;
                changed = true;
            }
        }
    }
    changed
}

pub(super) fn merge_outer_call_taint(dst: &mut OuterParamFnCall, src: &OuterParamFnCall) -> bool {
    let mut changed = false;
    for (ea, na) in dst.args.iter_mut().zip(&src.args) {
        let joined = ea.taint.join(na.taint);
        if joined != ea.taint {
            ea.taint = joined;
            changed = true;
        }
    }
    for (es, ns) in dst.chained_args.iter_mut().zip(&src.chained_args) {
        for (ea, na) in es.iter_mut().zip(ns) {
            let joined = ea.taint.join(na.taint);
            if joined != ea.taint {
                ea.taint = joined;
                changed = true;
            }
        }
    }
    changed
}
