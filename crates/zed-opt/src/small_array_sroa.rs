//! Non-escaping small fixed-length `ArrayMake` Scalar Replacement of Aggregates
//! (SROA) pass (`O(|V| + |E|)`).
//!
//! Promotes non-escaping `ArrayMake(e_0, ..., e_{k-1})` (`0 <= k <= 8`) within
//! its enclosing region by:
//! - folding `ArrayLen(arr)` to `Const(k)`,
//! - folding constant-index `ArrayGet(arr, c)` (`0 <= c < k`) to `e_c` while
//!   preserving `#outOfBounds` for out-of-range indices,
//! - unrolling small counted `0..k` element-read `Theta` loops (`1 <= k <= 4`)
//!   and small `ArrayConcat` / `flatMap` `SeqConcat` accumulations into
//!   straight-line scalar/push ops, and
//! - neutralizing dead `ArrayMake` allocations whose output no longer escapes.

#![forbid(unsafe_code)]

mod flatmap;
mod unroll;

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstId, ConstVal, DomainSummary, EdgeFact, IdSpan, IntInterval, Node, NodeId, NodeKind,
    PrimOp, Purity, RegionId, ValueId, ValueOrigin, ValueRepr, ZirError, ZirModule, ZirType,
    compact_module_funcs, validate_module,
};

use crate::loop_record_sroa::{neutralize_dead_node, repr_conflict, set_edge_fact, val_repr};
use crate::wave_o8_util::{
    alloc_value, collect_used_values_in_region_tree, compute_region_preorder_and_crypto,
    domain_singleton, push_child_regions, push_value_pool, rewrite_uses_map_in_region_tree,
};

/// Maximum `ArrayMake` element count eligible for constant `ArrayLen`/`ArrayGet` SROA.
pub const MAX_SMALL_ARRAY_SROA_LEN: usize = 8;

/// Maximum `ArrayMake` element count eligible for counted `Theta` / concat unrolling.
pub const MAX_SMALL_ARRAY_UNROLL_LEN: usize = 4;

const MAX_SROA_PASSES: usize = 3;

/// Summary counters returned by [`sroa_small_arrays`] and [`sroa_small_arrays_validated`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SmallArraySroaReport {
    /// Number of `ArrayLen(arr)` nodes folded to integer constants.
    pub array_lens_folded: usize,
    /// Number of in-bounds constant `ArrayGet(arr, c)` nodes folded to `e_c`.
    pub array_gets_folded: usize,
    /// Number of small counted `0..k` `Theta` loops unrolled over `ArrayMake` elements.
    pub theta_loops_unrolled: usize,
    /// Number of `ArrayConcat` / `flatMap` `SeqConcat` accumulations unrolled to `ArrayPush`.
    pub concats_unrolled: usize,
    /// Number of small-array-returning indirect lambdas beta-reduced for SROA.
    pub lambdas_inlined: usize,
    /// Number of dead `ArrayMake` allocations neutralized after all uses were eliminated.
    pub array_makes_eliminated: usize,
}

impl SmallArraySroaReport {
    /// Returns `true` iff any rewrite was applied.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.array_lens_folded > 0
            || self.array_gets_folded > 0
            || self.theta_loops_unrolled > 0
            || self.concats_unrolled > 0
            || self.lambdas_inlined > 0
            || self.array_makes_eliminated > 0
    }
}

pub(crate) type SmallArrayMap = FastHashMap<ValueId, (NodeId, Vec<ValueId>)>;

/// Validates `module`, runs [`sroa_small_arrays_validated`] with fail-closed rollback,
/// and re-validates when any rewrite occurred.
///
/// # Errors
/// Returns [`ZirError`] if input or output ZIR fails structural validation.
pub fn sroa_small_arrays(module: &mut ZirModule) -> Result<SmallArraySroaReport, ZirError> {
    validate_module(module)?;
    let mut candidate = module.clone();
    let report = sroa_small_arrays_validated(&mut candidate);
    if report.changed() {
        validate_module(&candidate)?;
        *module = candidate;
    }
    Ok(report)
}

/// Runs non-escaping small `ArrayMake` SROA on an already-validated [`ZirModule`].
pub fn sroa_small_arrays_validated(module: &mut ZirModule) -> SmallArraySroaReport {
    let mut report = SmallArraySroaReport::default();
    let mut unit_cid: Option<ConstId> = None;
    for _ in 0..MAX_SROA_PASSES {
        let before = report;
        let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
        for &rid in &preorder {
            if in_crypto[rid.index()] {
                continue;
            }
            flatmap::beta_reduce_small_array_lambdas_in_region(
                module,
                rid,
                &in_crypto,
                &mut unit_cid,
                &mut report,
            );
            flatmap::promote_flatmap_seq_thetas_in_region(module, rid, &in_crypto, &mut report);
            sroa_region_arrays(module, rid, &in_crypto, &mut unit_cid, &mut report);
        }
        if report.theta_loops_unrolled > before.theta_loops_unrolled {
            let _ = compact_module_funcs(module);
            unit_cid = None;
        }
        if report == before {
            break;
        }
    }
    if report.changed() {
        module.ddg_ranks.clear();
    }
    report
}

pub(crate) fn const_int_i128(module: &ZirModule, vid: ValueId) -> Option<i128> {
    if let Some(def) = module.values.get(vid)
        && let ValueOrigin::NodeOutput { node, index: 0 } = def.origin
        && let Some(n) = module.nodes.get(node)
        && let NodeKind::Const(cid) = n.kind
        && let Some(ConstVal::Int(v)) = module.consts.get(cid)
    {
        return v.to_i128();
    }
    let fact = module.edge_fact(vid)?;
    if matches!(fact.ty, ZirType::Int) {
        return fact.domain.as_ref().and_then(domain_singleton);
    }
    None
}

pub(crate) fn singleton_int_fact(v: i128) -> EdgeFact {
    let iv = Int::from(v);
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(iv.clone(), iv)),
            ..DomainSummary::default()
        }),
        purity: Purity::Pure,
        ..EdgeFact::typed(ZirType::Int)
    }
}

pub(crate) fn is_known_array_value(module: &ZirModule, vid: ValueId) -> bool {
    if let Some(fact) = module.edge_fact(vid)
        && matches!(fact.ty, ZirType::Array(_))
    {
        return true;
    }
    let Some(def) = module.values.get(vid) else {
        return false;
    };
    let ValueOrigin::NodeOutput { node, index: 0 } = def.origin else {
        return false;
    };
    matches!(
        module.nodes.get(node).map(|n| n.kind),
        Some(NodeKind::Prim(
            PrimOp::ArrayMake | PrimOp::ArrayPush | PrimOp::ArraySet | PrimOp::ArrayConcat
        ))
    )
}

fn collect_small_array_makes(
    module: &ZirModule,
    parent_rid: RegionId,
) -> (SmallArrayMap, Vec<(NodeId, ValueId)>) {
    let mut makes = SmallArrayMap::default();
    let mut order = Vec::new();
    let nodes = module
        .regions
        .get(parent_rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    for nid in nodes {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        if node.kind != NodeKind::Prim(PrimOp::ArrayMake) {
            continue;
        }
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        if ins.len() <= MAX_SMALL_ARRAY_SROA_LEN
            && let &[arr_val] = outs
        {
            makes.insert(arr_val, (nid, ins.to_vec()));
            order.push((nid, arr_val));
        }
    }
    (makes, order)
}

struct DirectScanResult {
    len_folds: Vec<(NodeId, ValueId, usize)>,
    get_folds: Vec<(NodeId, ValueId, ValueId)>,
    seq_ov_folds: Vec<(NodeId, Vec<ValueId>)>,
}

fn scan_direct_array_uses(
    module: &ZirModule,
    parent_rid: RegionId,
    in_crypto: &[bool],
    makes: &SmallArrayMap,
) -> DirectScanResult {
    let mut res = DirectScanResult {
        len_folds: Vec::new(),
        get_folds: Vec::new(),
        seq_ov_folds: Vec::new(),
    };
    let mut stack = vec![(parent_rid, false)];
    while let Some((rid, _)) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        let crypto = in_crypto[rid.index()];
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            if !crypto {
                classify_direct_node(module, nid, node.kind, makes, &mut res);
            }
            push_child_regions(module, node.kind, false, &mut stack);
        }
    }
    res
}

fn classify_direct_node(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    makes: &SmallArrayMap,
    res: &mut DirectScanResult,
) {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    let &[out_vid] = outs else {
        return;
    };
    match kind {
        NodeKind::Prim(PrimOp::ArrayLen) => {
            if let &[arr] = ins
                && let Some((_, elems)) = makes.get(&arr)
                && !repr_conflict(ValueRepr::UnboxedScalar, val_repr(module, out_vid))
            {
                res.len_folds.push((nid, out_vid, elems.len()));
            }
        }
        NodeKind::Prim(PrimOp::ArrayGet) => {
            if let &[arr, idx_v] = ins
                && let Some((_, elems)) = makes.get(&arr)
                && let Some(c) = const_int_i128(module, idx_v)
                && let Ok(ci) = usize::try_from(c)
                && let Some(&elem_v) = elems.get(ci)
                && !repr_conflict(val_repr(module, elem_v), val_repr(module, out_vid))
            {
                res.get_folds.push((nid, out_vid, elem_v));
            }
        }
        NodeKind::Prim(PrimOp::SeqOrderedValues) => {
            if let &[arr] = ins
                && let Some((_, elems)) = makes.get(&arr)
            {
                res.seq_ov_folds.push((nid, elems.clone()));
            }
        }
        _ => {}
    }
}

fn apply_direct_folds(
    module: &mut ZirModule,
    parent_rid: RegionId,
    scan: DirectScanResult,
    unit_cid: &mut Option<ConstId>,
    report: &mut SmallArraySroaReport,
) {
    for (nid, out_vid, len) in scan.len_folds {
        let len_i128 = i128::try_from(len).unwrap_or(0);
        let cid = module.consts.push(ConstVal::Int(Int::from(len_i128)));
        if let Some(node) = module.nodes.get_mut(nid) {
            node.kind = NodeKind::Const(cid);
            node.inputs = IdSpan::EMPTY;
        }
        set_edge_fact(module, out_vid, singleton_int_fact(len_i128));
        report.array_lens_folded += 1;
    }
    let mut repl: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for (nid, out_vid, elem_v) in scan.get_folds {
        let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
        neutralize_dead_node(module, nid, cid);
        repl.insert(out_vid, elem_v);
        report.array_gets_folded += 1;
    }
    if !repl.is_empty() {
        let flat = flatten_replacements(&repl);
        rewrite_uses_map_in_region_tree(module, parent_rid, &flat);
    }
    for (nid, elems) in scan.seq_ov_folds {
        let new_in = crate::wave_o8_util::push_value_pool(module, &elems);
        if let Some(node) = module.nodes.get_mut(nid) {
            node.kind = NodeKind::Prim(PrimOp::SeqMake);
            node.inputs = new_in;
        }
    }
}

fn flatten_replacements(repl: &FastHashMap<ValueId, ValueId>) -> FastHashMap<ValueId, ValueId> {
    repl.keys()
        .map(|&k| {
            let mut cur = k;
            let mut seen = FastHashSet::default();
            while let Some(&next) = repl.get(&cur) {
                if !seen.insert(cur) {
                    break;
                }
                cur = next;
            }
            (k, cur)
        })
        .collect()
}

fn collect_non_crypto_subtree_regions(
    module: &ZirModule,
    root: RegionId,
    in_crypto: &[bool],
) -> Vec<RegionId> {
    let mut out = Vec::new();
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        if in_crypto.get(rid.index()).copied().unwrap_or(true) {
            continue;
        }
        out.push(rid);
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    push_child_regions(module, node.kind, false, &mut stack);
                }
            }
        }
    }
    out
}

fn sroa_region_arrays(
    module: &mut ZirModule,
    parent_rid: RegionId,
    in_crypto: &[bool],
    unit_cid: &mut Option<ConstId>,
    report: &mut SmallArraySroaReport,
) {
    let (makes, make_order) = collect_small_array_makes(module, parent_rid);
    if makes.is_empty() {
        return;
    }
    let scan = scan_direct_array_uses(module, parent_rid, in_crypto, &makes);
    apply_direct_folds(module, parent_rid, scan, unit_cid, report);
    for sub_rid in collect_non_crypto_subtree_regions(module, parent_rid, in_crypto) {
        unroll::unroll_array_concats_in_region(module, sub_rid, &makes, unit_cid, report);
        unroll::unroll_counted_thetas_in_region(module, sub_rid, &makes, report);
    }
    let used = collect_used_values_in_region_tree(module, parent_rid);
    for (make_nid, arr_val) in make_order {
        if !used.contains(&arr_val) {
            let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
            neutralize_dead_node(module, make_nid, cid);
            report.array_makes_eliminated += 1;
        }
    }
}

fn emit_const_node(
    module: &mut ZirModule,
    rid: RegionId,
    cid: ConstId,
    fact: EdgeFact,
    span: Span,
) -> (NodeId, ValueId) {
    let nid = module.nodes.push(Node {
        region: rid,
        kind: NodeKind::Const(cid),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);
    let vid = alloc_value(
        module,
        rid,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        fact,
    );
    let out = push_value_pool(module, &[vid]);
    if let Some(n) = module.nodes.get_mut(nid) {
        n.outputs = out;
    }
    (nid, vid)
}

fn emit_prim_node(
    module: &mut ZirModule,
    rid: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    fact: EdgeFact,
    span: Span,
) -> (NodeId, ValueId) {
    let in_span = push_value_pool(module, ins);
    let nid = module.nodes.push(Node {
        region: rid,
        kind: NodeKind::Prim(op),
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);
    let vid = alloc_value(
        module,
        rid,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        fact,
    );
    let out = push_value_pool(module, &[vid]);
    if let Some(n) = module.nodes.get_mut(nid) {
        n.outputs = out;
    }
    (nid, vid)
}

fn splice_before_node(module: &mut ZirModule, rid: RegionId, anchor: NodeId, extra: &[NodeId]) {
    if extra.is_empty() {
        return;
    }
    if let Some(reg) = module.regions.get_mut(rid)
        && let Some(pos) = reg.nodes.iter().position(|&n| n == anchor)
    {
        reg.nodes.splice(pos..pos, extra.iter().copied());
    }
}

#[cfg(test)]
#[path = "small_array_sroa/tests.rs"]
mod tests;

#[cfg(test)]
#[path = "small_array_sroa/tests_cov.rs"]
mod tests_cov;
