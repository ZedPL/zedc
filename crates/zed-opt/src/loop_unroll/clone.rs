//! Region snapshot, builder error recorder, and `Gamma`-preserving ZIR cloner
//! for counted `Theta` loop unrolling.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirError, ZirModule, ZirType,
};

/// Thin `ModuleBuilder` wrapper that records the first `ZirError` without
/// scattering repetitive `?` branches across every emission call site.
pub(super) struct EmitCtx {
    b: ModuleBuilder,
    err: Option<ZirError>,
}

impl EmitCtx {
    pub(super) fn new(module: ZirModule) -> Self {
        Self {
            b: ModuleBuilder::from_existing(module),
            err: None,
        }
    }

    fn take_or<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                self.err.get_or_insert(e);
                fallback
            }
        }
    }

    pub(super) fn create_region(
        &mut self,
        kind: RegionKind,
        specs: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.b.create_region(kind, specs);
        self.take_or(res, (RegionId::from_u32(0), Vec::new()))
    }

    pub(super) fn set_results(&mut self, reg: RegionId, results: &[ValueId]) {
        let res = self.b.set_region_results(reg, results);
        self.take_or(res, ());
    }

    pub(super) fn emit_const(
        &mut self,
        reg: RegionId,
        cv: ConstVal,
        fact: EdgeFact,
        sp: Span,
    ) -> ValueId {
        let res = self.b.emit_const(reg, cv, fact, sp).map(|(_, v)| v);
        self.take_or(res, ValueId::from_u32(0))
    }

    pub(super) fn emit_int(&mut self, reg: RegionId, k: i64, sp: Span) -> ValueId {
        self.emit_const(
            reg,
            ConstVal::Int(Int::from(k)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
    }

    pub(super) fn emit_prim(
        &mut self,
        reg: RegionId,
        op: PrimOp,
        ins: &[ValueId],
        fact: EdgeFact,
        sp: Span,
    ) -> ValueId {
        let res = self.b.emit_prim(reg, op, ins, fact, sp).map(|(_, v)| v);
        self.take_or(res, ValueId::from_u32(0))
    }

    pub(super) fn emit_op(
        &mut self,
        reg: RegionId,
        op: PrimOp,
        ins: &[ValueId],
        ty: ZirType,
        sp: Span,
    ) -> ValueId {
        self.emit_prim(reg, op, ins, EdgeFact::typed(ty), sp)
    }

    pub(super) fn emit_gamma(
        &mut self,
        reg: RegionId,
        cond: ValueId,
        ins: &[ValueId],
        brs: &[RegionId],
        facts: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let res = self
            .b
            .emit_gamma(reg, cond, ins, brs, facts, sp)
            .map(|(_, v)| v);
        self.take_or(res, Vec::new())
    }

    pub(super) fn emit_theta(
        &mut self,
        reg: RegionId,
        body: RegionId,
        ins: &[ValueId],
        facts: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let res = self.b.emit_theta(reg, body, ins, facts, sp).map(|(_, v)| v);
        self.take_or(res, Vec::new())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "emits pass-through false branch, true branch via callback, and Gamma join"
    )]
    pub(super) fn emit_guarded_gamma(
        &mut self,
        region: RegionId,
        cond: ValueId,
        inputs: &[ValueId],
        specs: &[ParamSpec],
        out_facts: &[EdgeFact],
        span: Span,
        build_true: impl FnOnce(&mut Self, RegionId, &[ValueId]) -> Vec<ValueId>,
    ) -> Vec<ValueId> {
        let (br_f, fp) = self.create_region(RegionKind::GammaBranch, specs);
        self.set_results(br_f, &fp);
        let (br_t, tp) = self.create_region(RegionKind::GammaBranch, specs);
        let outs_t = build_true(self, br_t, &tp);
        self.set_results(br_t, &outs_t);
        self.emit_gamma(region, cond, inputs, &[br_f, br_t], out_facts, span)
    }

    pub(super) fn finish(self) -> Result<ZirModule, ZirError> {
        match self.err {
            Some(e) => Err(e),
            None => Ok(self.b.finish()),
        }
    }
}

pub(super) struct RegionSnap {
    pub(super) params: Vec<(ValueId, EdgeFact)>,
    pub(super) node_order: Vec<NodeId>,
    pub(super) nodes: FxHashMap<NodeId, NodeSnap>,
    pub(super) results: Vec<ValueId>,
}

pub(super) struct NodeSnap {
    pub(super) kind: NodeKind,
    pub(super) const_val: Option<ConstVal>,
    pub(super) inputs: Vec<ValueId>,
    pub(super) outputs: Vec<ValueId>,
    pub(super) out_facts: Vec<EdgeFact>,
    pub(super) gamma_branches: Vec<RegionSnap>,
    pub(super) span: Span,
}

pub(super) fn snapshot_region(module: &ZirModule, rid: RegionId) -> RegionSnap {
    let reg = module.regions.get(rid);
    let params = reg
        .map_or(&[][..], |r| r.params.as_slice())
        .iter()
        .map(|&p| (p, module.edge_fact(p).cloned().unwrap_or_default()))
        .collect();
    let results = reg.map_or_else(Vec::new, |r| r.results.clone());
    let reg_nodes = reg.map_or(&[][..], |r| r.nodes.as_slice());
    let mut node_order = Vec::with_capacity(reg_nodes.len());
    let mut nodes = FxHashMap::default();

    for &nid in reg_nodes {
        if let Some(node) = module.nodes.get(nid) {
            let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
            let out_facts: Vec<EdgeFact> = outputs
                .iter()
                .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
                .collect();
            let const_val = match node.kind {
                NodeKind::Const(cid) => module.const_val(cid).cloned(),
                _ => None,
            };
            let gamma_branches = match node.kind {
                NodeKind::Gamma { branches } => module
                    .gamma_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .map(|&br| snapshot_region(module, br))
                    .collect(),
                _ => Vec::new(),
            };
            node_order.push(nid);
            nodes.insert(
                nid,
                NodeSnap {
                    kind: node.kind,
                    const_val,
                    inputs: module.node_inputs(nid).unwrap_or(&[]).to_vec(),
                    outputs,
                    out_facts,
                    gamma_branches,
                    span: module.node_span(nid).unwrap_or_else(Span::synthetic),
                },
            );
        }
    }
    RegionSnap {
        params,
        node_order,
        nodes,
        results,
    }
}

pub(super) fn clone_region_nodes(
    ctx: &mut EmitCtx,
    region_snap: &RegionSnap,
    dst: RegionId,
    vmap: &mut FxHashMap<ValueId, ValueId>,
    region_params: &[ValueId],
) {
    for &nid in &region_snap.node_order {
        if let Some(snap) = region_snap.nodes.get(&nid) {
            clone_node(ctx, snap, dst, vmap, region_params);
        }
    }
}

fn clone_node(
    ctx: &mut EmitCtx,
    snap: &NodeSnap,
    dst: RegionId,
    vmap: &mut FxHashMap<ValueId, ValueId>,
    region_params: &[ValueId],
) {
    match snap.kind {
        NodeKind::LoadParam { index } => {
            if let Some(&old_out) = snap.outputs.first()
                && let Some(&mapped) = region_params.get(index as usize)
            {
                vmap.insert(old_out, mapped);
            }
        }
        NodeKind::Const(_) => {
            if let (Some(&old_out), Some(fact)) = (snap.outputs.first(), snap.out_facts.first()) {
                let cv = snap.const_val.clone().unwrap_or(ConstVal::Unit);
                let out = ctx.emit_const(dst, cv, fact.clone(), snap.span);
                vmap.insert(old_out, out);
            }
        }
        NodeKind::Prim(op) => {
            if let (Some(&old_out), Some(fact)) = (snap.outputs.first(), snap.out_facts.first()) {
                let ins: Vec<ValueId> = snap
                    .inputs
                    .iter()
                    .map(|&iv| *vmap.get(&iv).unwrap_or(&iv))
                    .collect();
                let out = ctx.emit_prim(dst, op, &ins, fact.clone(), snap.span);
                vmap.insert(old_out, out);
            }
        }
        NodeKind::Gamma { .. } => clone_gamma_node(ctx, snap, dst, vmap),
        _ => {}
    }
}

fn clone_gamma_node(
    ctx: &mut EmitCtx,
    snap: &NodeSnap,
    dst: RegionId,
    vmap: &mut FxHashMap<ValueId, ValueId>,
) {
    let ins: Vec<ValueId> = snap
        .inputs
        .iter()
        .map(|&iv| *vmap.get(&iv).unwrap_or(&iv))
        .collect();
    let mut new_brs = Vec::with_capacity(snap.gamma_branches.len());
    for br in &snap.gamma_branches {
        let specs: Vec<ParamSpec> = br
            .params
            .iter()
            .map(|(_, f)| ParamSpec::new(f.clone()))
            .collect();
        let (nbr, nparams) = ctx.create_region(RegionKind::GammaBranch, &specs);
        let mut bmap = vmap.clone();
        for ((old_p, _), &new_p) in br.params.iter().zip(&nparams) {
            bmap.insert(*old_p, new_p);
        }
        clone_region_nodes(ctx, br, nbr, &mut bmap, &nparams);
        let nres: Vec<ValueId> = br
            .results
            .iter()
            .map(|&r| *bmap.get(&r).unwrap_or(&r))
            .collect();
        ctx.set_results(nbr, &nres);
        new_brs.push(nbr);
    }
    let new_outs = ctx.emit_gamma(dst, ins[0], &ins[1..], &new_brs, &snap.out_facts, snap.span);
    for (&old_out, &new_out) in snap.outputs.iter().zip(&new_outs) {
        vmap.insert(old_out, new_out);
    }
}
