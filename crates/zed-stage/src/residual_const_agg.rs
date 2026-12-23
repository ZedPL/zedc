//! Stratum-`S0` constant aggregate (`RecordMake` / `TupleMake` and 0-arg
//! constant-record helpers like `spec = TargetSpec(os: target_os(), isa: target_isa())`)
//! projection folding and dead-producer cleanup for [`crate::residual_rewrite::ResidualRewriter`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ZirModule,
};

/// Tracks compile-time constant fields of records and tuples during residual ZIR rewriting.
#[derive(Default)]
pub(crate) struct ResidualConstAgg {
    record_fields: FastHashMap<ValueId, Vec<(SymId, ConstVal)>>,
    tuple_elems: FastHashMap<ValueId, Vec<Option<ConstVal>>>,
    func_const_records: FastHashMap<FuncId, Vec<(SymId, ConstVal)>>,
    func_const_tuples: FastHashMap<FuncId, Vec<Option<ConstVal>>>,
}

impl ResidualConstAgg {
    /// Pre-scans pure 0-arg functions in `src` whose body directly builds a constant
    /// record (`RecordMake`) or tuple (`TupleMake`), e.g. top-level `spec = { os: target_os(), isa: target_isa() };`.
    pub(crate) fn pre_scan_zero_arg_funcs(src: &ZirModule, func_is_pure: &[bool]) -> Self {
        let mut agg = Self::default();
        for (fid, func) in src.funcs.iter_enumerated() {
            if !func_is_pure.get(fid.index()).copied().unwrap_or(false) {
                continue;
            }
            let Some(reg) = src.regions.get(func.body) else {
                continue;
            };
            if !reg.params.is_empty() || reg.results.len() != 1 {
                continue;
            }
            let res_vid = reg.results[0];
            let mut locals: FastHashMap<ValueId, ConstVal> = FastHashMap::default();
            for &nid in &reg.nodes {
                let Some(node) = src.nodes.get(nid) else {
                    continue;
                };
                let outs = src.node_outputs(nid).unwrap_or(&[]);
                match node.kind {
                    NodeKind::Const(cid) => {
                        if let (Some(&ov), Some(cv)) = (outs.first(), src.const_val(cid)) {
                            locals.insert(ov, cv.clone());
                        }
                    }
                    NodeKind::Prim(PrimOp::RecordMake) if outs.first() == Some(&res_vid) => {
                        let ins = src.node_inputs(nid).unwrap_or(&[]);
                        if let Some(fields) = extract_record_const_fields(ins, |v| locals.get(&v)) {
                            agg.func_const_records.insert(fid, fields);
                        }
                    }
                    NodeKind::Prim(PrimOp::TupleMake) if outs.first() == Some(&res_vid) => {
                        let ins = src.node_inputs(nid).unwrap_or(&[]);
                        let elems: Vec<Option<ConstVal>> =
                            ins.iter().map(|v| locals.get(v).cloned()).collect();
                        if elems.iter().any(Option::is_some) {
                            agg.func_const_tuples.insert(fid, elems);
                        }
                    }
                    _ => {}
                }
            }
        }
        agg
    }

    /// Records constant fields/elements produced by `PrimOp::RecordMake` or `PrimOp::TupleMake`.
    pub(crate) fn record_prim<'a>(
        &mut self,
        op: PrimOp,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        lookup: impl Fn(ValueId) -> Option<&'a ConstVal>,
    ) {
        let Some(&out_vid) = old_outs.first() else {
            return;
        };
        match op {
            PrimOp::RecordMake => {
                if let Some(fields) = extract_record_const_fields(old_ins, lookup) {
                    self.record_fields.insert(out_vid, fields);
                }
            }
            PrimOp::TupleMake => {
                let elems: Vec<Option<ConstVal>> =
                    old_ins.iter().map(|&v| lookup(v).cloned()).collect();
                if elems.iter().any(Option::is_some) {
                    self.tuple_elems.insert(out_vid, elems);
                }
            }
            _ => {}
        }
    }

    /// Propagates constant aggregate metadata from a pure 0-arg `Apply(Direct(callee), [])`.
    pub(crate) fn record_zero_arg_apply(&mut self, callee: FuncId, old_outs: &[ValueId]) {
        let Some(&out_vid) = old_outs.first() else {
            return;
        };
        if let Some(fields) = self.func_const_records.get(&callee).cloned() {
            self.record_fields.insert(out_vid, fields);
        }
        if let Some(elems) = self.func_const_tuples.get(&callee).cloned() {
            self.tuple_elems.insert(out_vid, elems);
        }
    }

    /// Propagates constant aggregate metadata onto a forwarded region parameter (`Gamma`/`Else`).
    pub(crate) fn propagate_param(&mut self, param_vid: ValueId, src_vid: ValueId) {
        if let Some(fields) = self.record_fields.get(&src_vid).cloned() {
            self.record_fields.insert(param_vid, fields);
        }
        if let Some(elems) = self.tuple_elems.get(&src_vid).cloned() {
            self.tuple_elems.insert(param_vid, elems);
        }
    }

    /// Attempts to fold `PrimOp::RecordGet(sym)` or `PrimOp::TupleGet(idx)` onto a known `ConstVal`.
    pub(crate) fn try_fold_proj(&self, op: PrimOp, old_ins: &[ValueId]) -> Option<ConstVal> {
        let &agg_vid = old_ins.first()?;
        match op {
            PrimOp::RecordGet(sym) => self
                .record_fields
                .get(&agg_vid)?
                .iter()
                .rev()
                .find(|(k, _)| *k == sym)
                .map(|(_, v)| v.clone()),
            PrimOp::TupleGet(idx) => self
                .tuple_elems
                .get(&agg_vid)?
                .get(idx as usize)
                .and_then(Clone::clone),
            _ => None,
        }
    }

    /// Returns `true` when `fid` was identified as a pure 0-arg constant aggregate builder.
    pub(crate) fn is_const_agg_func(&self, fid: FuncId) -> bool {
        self.func_const_records.contains_key(&fid) || self.func_const_tuples.contains_key(&fid)
    }
}

fn extract_record_const_fields<'a>(
    ins: &[ValueId],
    lookup: impl Fn(ValueId) -> Option<&'a ConstVal>,
) -> Option<Vec<(SymId, ConstVal)>> {
    if !ins.len().is_multiple_of(2) || ins.is_empty() {
        return None;
    }
    let mut fields = Vec::with_capacity(ins.len() / 2);
    for pair in ins.as_chunks::<2>().0 {
        if let Some(ConstVal::Atom(sym)) = lookup(pair[0])
            && let Some(val) = lookup(pair[1])
        {
            fields.push((*sym, val.clone()));
        }
    }
    (!fields.is_empty()).then_some(fields)
}

/// Removes dead pure aggregate-construction nodes (`RecordMake`, `TupleMake`, or 0-arg
/// constant-aggregate `Apply`) whose output `ValueId` has zero remaining consumers after
/// projection folding, enabling immediate interprocedural tree-shaking at `S0`.
pub(crate) fn prune_dead_const_agg_producers(
    module: &mut ZirModule,
    const_agg_funcs: &FastHashSet<FuncId>,
) {
    if module.has_attached_plans() || !module.keypaths.is_empty() || !module.remaps.is_empty() {
        return;
    }
    let mut used = vec![false; module.values.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for &rv in &reg.results {
            if let Some(slot) = used.get_mut(rv.index()) {
                *slot = true;
            }
        }
    }
    for (nid, _) in module.nodes.iter_enumerated() {
        for &iv in module.node_inputs(nid).unwrap_or(&[]) {
            if let Some(slot) = used.get_mut(iv.index()) {
                *slot = true;
            }
        }
    }
    let mut dead_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for (nid, node) in module.nodes.iter_enumerated() {
        let is_candidate = match node.kind {
            NodeKind::Prim(PrimOp::RecordMake | PrimOp::TupleMake) => true,
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => {
                const_agg_funcs.contains(&fid) && module.node_inputs(nid).unwrap_or(&[]).is_empty()
            }
            _ => false,
        };
        if !is_candidate {
            continue;
        }
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        if outs.len() == 1
            && !used.get(outs[0].index()).copied().unwrap_or(true)
            && module
                .edge_fact(outs[0])
                .is_some_and(|f| f.purity == Purity::Pure)
        {
            dead_nodes.insert(nid);
        }
    }
    if dead_nodes.is_empty() {
        return;
    }
    let region_ids: Vec<RegionId> = module.regions.iter_enumerated().map(|(r, _)| r).collect();
    for rid in region_ids {
        if let Some(reg) = module.regions.get_mut(rid) {
            reg.nodes.retain(|nid| !dead_nodes.contains(nid));
        }
    }
}
