//! `State`-bearing `Function` signature compatibility, slot-type equality, and
//! escaping-lambda signature checks for [`super::validate_port_linearity`].

use zed_ds::Id;
use zed_intern::SymId;

use super::state_graph::{
    is_non_token_output, is_state_value_ty, type_has_state, type_has_state_with_scratch,
};
use super::summary::{CallableSummary, ParametricSolver, PolySlotAssign, PortViolation};
use super::{MSG_BAD_IN, MSG_ESC_LAM_SIG, MSG_STATE_ORIGIN, port_err};
use crate::error::ZirError;
use crate::facts::ZirType;
use crate::ir::{NodeId, NodeKind, RegionKind, ValueId, ValueOrigin, ZirModule};

/// Returns `true` iff `ty` contains a [`ZirType::Function`] (directly or nested
/// inside `Union`, `Tuple`, `Record`, `Array`, `Map`, `Set`, or `Range`) whose
/// signature mentions [`ZirType::State`] anywhere, reusing `stack` and `inner`.
pub(super) fn fn_type_has_state_with_scratch<'a>(
    ty: &'a ZirType,
    stack: &mut Vec<&'a ZirType>,
    inner: &mut Vec<&'a ZirType>,
) -> bool {
    if !matches!(
        ty,
        ZirType::Function { .. }
            | ZirType::Array(_)
            | ZirType::Set(_)
            | ZirType::Range(_)
            | ZirType::Map(_, _)
            | ZirType::Tuple(_)
            | ZirType::Union(_)
            | ZirType::Record(_)
    ) {
        return false;
    }
    stack.clear();
    stack.push(ty);
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Function { .. } if type_has_state_with_scratch(cur, inner) => return true,
            ZirType::Array(elem) | ZirType::Set(elem) | ZirType::Range(elem) => {
                stack.push(elem);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems.iter()),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            _ => {}
        }
    }
    false
}

/// Returns `true` iff `ty` contains a [`ZirType::Function`] (directly or nested
/// inside `Union`, `Tuple`, `Record`, `Array`, `Map`, `Set`, or `Range`) whose
/// signature mentions [`ZirType::State`] anywhere.
pub(super) fn fn_type_has_state(ty: &ZirType) -> bool {
    let mut stack = Vec::new();
    let mut inner = Vec::new();
    fn_type_has_state_with_scratch(ty, &mut stack, &mut inner)
}

fn fn_state_thread_count() -> usize {
    if let Ok(raw) = std::env::var("ZED_CODEGEN_THREADS")
        && let Ok(n) = raw.trim().parse::<usize>()
    {
        return n.max(1);
    }
    std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
        .min(16)
}

fn scan_fn_state_chunk(facts: &[crate::facts::EdgeFact]) -> Option<Vec<bool>> {
    let mut stack = Vec::new();
    let mut inner = Vec::new();
    let mut flags: Option<Vec<bool>> = None;
    for (i, fact) in facts.iter().enumerate() {
        if fn_type_has_state_with_scratch(&fact.ty, &mut stack, &mut inner) {
            let vec = flags.get_or_insert_with(|| vec![false; facts.len()]);
            vec[i] = true;
        }
    }
    flags
}

/// Precomputes `fn_type_has_state` once across all `m.edge_facts` in parallel using
/// reusable scratch stacks. Returns `None` when zero values carry `State`-bearing
/// function types so hot per-edge checks short-circuit in `O(1)`.
pub(super) fn precompute_fn_state_flags(m: &ZirModule) -> Option<Vec<bool>> {
    let total = m.edge_facts.len();
    let threads = fn_state_thread_count();
    if total < 8192 || threads <= 1 {
        return scan_fn_state_chunk(&m.edge_facts);
    }
    let chunk_size = total.div_ceil(threads).max(4096);
    let chunks: Vec<&[crate::facts::EdgeFact]> = m.edge_facts.chunks(chunk_size).collect();
    let parts: Vec<Option<Vec<bool>>> = std::thread::scope(|s| {
        let handles: Vec<_> = chunks
            .iter()
            .map(|&slice| s.spawn(move || scan_fn_state_chunk(slice)))
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().ok().flatten())
            .collect()
    });
    let mut out: Option<Vec<bool>> = None;
    for (ci, part_opt) in parts.into_iter().enumerate() {
        if let Some(part) = part_opt {
            let dst = out.get_or_insert_with(|| vec![false; total]);
            let base = ci * chunk_size;
            dst[base..base + part.len()].copy_from_slice(&part);
        }
    }
    out
}

/// Returns `true` iff `val_ty` disagrees with a concrete `State`-bearing `slot_ty`
/// (e.g. `State(io)` vs `Union([State(io), Int])`, `Unknown` vs a mixed state `Union`,
/// or mismatched port tags `State(a)` vs `State(b)`).
pub(super) fn state_slot_type_mismatch(val_ty: Option<&ZirType>, slot_ty: &ZirType) -> bool {
    !matches!(slot_ty, ZirType::Unknown)
        && val_ty.is_some_and(|vt| {
            let mismatch_concrete = !matches!(vt, ZirType::Unknown)
                && (is_state_value_ty(vt) || is_state_value_ty(slot_ty))
                && vt != slot_ty;
            let unk_into_union = matches!(vt, ZirType::Unknown)
                && matches!(slot_ty, ZirType::Union(_))
                && is_state_value_ty(slot_ty);
            mismatch_concrete || unk_into_union
        })
}

/// Returns `true` iff any parameter or result type of a function signature (or
/// nested `Function` / container inside it) is `Unknown`.
pub(super) fn fn_sig_has_unknown(params: &[ZirType], results: &[ZirType]) -> bool {
    let mut stack: Vec<&ZirType> = params.iter().chain(results).collect();
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Unknown => return true,
            ZirType::Function {
                params: ps,
                results: rs,
            } => {
                stack.extend(ps);
                stack.extend(rs);
            }
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            _ => {}
        }
    }
    false
}

/// Marks non-token outputs (`Prim`, `Lambda`, `Const`, `PortCall` data results) and
/// `ElseHandler` exception-atom parameters (`params[0]`) as concrete non-state roots
/// when they are not already fixed-state values.
pub(super) fn mark_initial_non_token_origins(
    m: &ZirModule,
    cls_fixed_state: &[bool],
    cls_concrete_non_state: &mut [bool],
) {
    for (nid, _) in m.nodes.iter_enumerated() {
        for (slot, &ov) in m.node_outputs(nid).unwrap_or(&[]).iter().enumerate() {
            if !cls_fixed_state[ov.index()] && is_non_token_output(m, nid, slot) {
                cls_concrete_non_state[ov.index()] = true;
            }
        }
    }
    for (_, reg) in m.regions.iter_enumerated() {
        if reg.kind == RegionKind::ElseHandler
            && let Some(&p0) = reg.params.first()
            && !cls_fixed_state[p0.index()]
        {
            cls_concrete_non_state[p0.index()] = true;
        }
    }
}

/// Returns `true` iff two types have compatible `State`-bearing `Function` signatures.
pub(super) fn fn_state_types_compatible(a: &ZirType, b: &ZirType) -> bool {
    let mut stack = vec![(a, b)];
    while let Some((ta, tb)) = stack.pop() {
        match (ta, tb) {
            (
                ZirType::Function {
                    params: pa,
                    results: ra,
                },
                ZirType::Function {
                    params: pb,
                    results: rb,
                },
            ) => {
                if pa.len() != pb.len() || ra.len() != rb.len() {
                    return false;
                }
                for (x, y) in pa.iter().zip(pb).chain(ra.iter().zip(rb)) {
                    if fn_type_has_state(x) || fn_type_has_state(y) {
                        stack.push((x, y));
                    } else if (type_has_state(x) || type_has_state(y)) && x != y {
                        return false;
                    }
                }
            }
            (
                ZirType::Union(_)
                | ZirType::Array(_)
                | ZirType::Set(_)
                | ZirType::Range(_)
                | ZirType::Map(_, _)
                | ZirType::Tuple(_)
                | ZirType::Record(_),
                _,
            ) => {
                if ta != tb {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

impl<'a> ParametricSolver<'a> {
    pub(super) fn collect_scc_minted(&self, comp: &[usize]) -> Vec<SymId> {
        let mut minted = Vec::new();
        for &cid in comp {
            let body = self.idx.callables[cid].body;
            for &tok in &self.region_sums[body.index()].fixed.consumed_outer {
                if let super::LinearToken::RootPort(port) = tok {
                    minted.push(port);
                }
            }
        }
        minted.sort_unstable();
        minted.dedup();
        minted.truncate(2);
        minted
    }

    pub(super) fn merge_state_ty(&mut self, root: usize, ty: Option<&'a ZirType>, blame: ValueId) {
        let Some(new_ty) = ty else {
            return;
        };
        match self.cls_state_ty[root] {
            None => self.cls_state_ty[root] = Some(new_ty),
            Some(old_ty) if old_ty != new_ty => {
                if self.cls_violation[root].is_none() {
                    let vdef = self.m.values.as_slice()[blame.index()];
                    let nid = match vdef.origin {
                        ValueOrigin::NodeOutput { node, .. } => node,
                        ValueOrigin::RegionParam { .. } => self.m.regions.as_slice()
                            [vdef.region.index()]
                        .nodes
                        .first()
                        .copied()
                        .unwrap_or(NodeId(0)),
                    };
                    self.cls_violation[root] = Some(PortViolation {
                        region: vdef.region,
                        node: nid,
                        value: blame,
                        reason: MSG_BAD_IN,
                    });
                }
            }
            Some(_) => {}
        }
    }

    pub(super) fn mark_fixed_state(&mut self, v: ValueId, ty: Option<&'a ZirType>) {
        let r = self.find(v);
        self.cls_fixed_state[r] = true;
        self.merge_state_ty(r, ty, v);
    }

    pub(super) fn mark_concrete_non_state(&mut self, v: ValueId) {
        let r = self.find(v);
        self.cls_concrete_non_state[r] = true;
    }

    pub(super) fn attach_violation(&mut self, v: ValueId, viol: PortViolation) {
        let r = self.find(v);
        if self.cls_violation[r].is_none() {
            self.cls_violation[r] = Some(viol);
        }
    }

    pub(super) fn check_non_token_origins(&self) -> Result<(), ZirError> {
        for (nid, _) in self.m.nodes.iter_enumerated() {
            for (slot, &ov) in self.m.node_outputs(nid).unwrap_or(&[]).iter().enumerate() {
                if self.state[ov.index()] && is_non_token_output(self.m, nid, slot) {
                    let rid = self.m.values.as_slice()[ov.index()].region;
                    return Err(port_err(rid, nid, ov, MSG_STATE_ORIGIN));
                }
            }
        }
        for (rid, reg) in self.m.regions.iter_enumerated() {
            if reg.kind == RegionKind::ElseHandler
                && let Some(&p0) = reg.params.first()
                && (self.state[p0.index()]
                    || self.m.edge_fact(p0).is_some_and(|f| type_has_state(&f.ty)))
            {
                let nid = reg.nodes.first().copied().unwrap_or(NodeId(0));
                return Err(port_err(rid, nid, p0, MSG_STATE_ORIGIN));
            }
        }
        Ok(())
    }

    pub(super) fn scc_has_internal_call(&self, scc_idx: usize, comp: &[usize]) -> bool {
        for &cid in comp {
            for &rid in &self.idx.callable_regions[cid] {
                for &nid in &self.m.regions.as_slice()[rid.index()].nodes {
                    if let NodeKind::Apply { target } = self.m.nodes.as_slice()[nid.index()].kind {
                        let ins = self.m.node_inputs(nid).unwrap_or(&[]);
                        if self
                            .idx
                            .resolve_apply_callable(self.m, target, ins)
                            .is_some_and(|c| self.idx.sccs.component_of[c] as usize == scc_idx)
                        {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    pub(super) fn store_scc_summaries(
        &mut self,
        scc_idx: usize,
        comp: &[usize],
        assign: PolySlotAssign<'a>,
        root_minted_ports: Vec<SymId>,
    ) {
        self.scc_poly_violations[scc_idx] = assign.violations;
        for (&cid, (param_slots, result_slots)) in comp.iter().zip(assign.slots) {
            self.summaries[cid] = CallableSummary {
                param_slots,
                result_slots,
                root_minted_ports: root_minted_ports.clone(),
            };
        }
    }

    pub(super) fn check_escaping_lambda_state(&self, cid: usize) -> Result<(), ZirError> {
        let info = self.idx.callables[cid];
        let Some(lam_nid) = info.owner_lambda else {
            return Ok(());
        };
        if !self.idx.lambda_escapes[lam_nid.index()] {
            return Ok(());
        }
        let Some(&lam_val) = self.m.node_outputs(lam_nid).and_then(|o| o.first()) else {
            return Ok(());
        };
        let lam_reg = self.m.nodes.as_slice()[lam_nid.index()].region;
        let breg = &self.m.regions.as_slice()[info.body.index()];
        let body_has_state = breg
            .params
            .iter()
            .take(info.call_param_count)
            .chain(breg.results.iter().take(info.result_count))
            .any(|&v| {
                self.state[v.index()] || self.m.edge_fact(v).is_some_and(|f| type_has_state(&f.ty))
            });
        let lam_ty = self.m.edge_fact(lam_val).map(|f| &f.ty);
        match lam_ty {
            Some(ty @ ZirType::Function { params, results }) => {
                if (body_has_state || fn_type_has_state(ty))
                    && (fn_sig_has_unknown(params, results)
                        || params.len() != info.call_param_count
                        || results.len() != info.result_count)
                {
                    return Err(port_err(lam_reg, lam_nid, lam_val, MSG_ESC_LAM_SIG));
                }
            }
            _ if body_has_state || lam_ty.is_some_and(fn_type_has_state) => {
                return Err(port_err(lam_reg, lam_nid, lam_val, MSG_ESC_LAM_SIG));
            }
            _ => {}
        }
        Ok(())
    }
}
