//! Wolaz intra-procedural escape analysis and stack-preallocated output staging
//! for constant `ZUG1` user-grammar lowering.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstVal, FuncId, NodeId, NodeKind, PrimOp, RcOp, RegionId, ValueId, ValueOrigin, ZirModule,
};

use super::{StagedKind, resolve_const_val};
use crate::abi_map::ValRepr;
use crate::ssa_lower::FuncLowerCtx;
use cranelift_module::Module;

pub(super) fn try_plan_wolaz_stage<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    out_repr: ValRepr,
    root_kind: StagedKind,
    field_kinds: &[(u32, StagedKind)],
) -> bool {
    if fl.mctx.ext.active_fuel.is_some() || out_repr != ValRepr::BoxedWord {
        return false;
    }
    let Some(nid) = fl.mctx.ext.ump.active_node else {
        return false;
    };
    let zir = fl.mctx.zir;
    let (Some(node), Some(&out_vid)) = (
        zir.nodes.get(nid),
        zir.node_outputs(nid).and_then(|s| s.first()),
    ) else {
        return false;
    };
    if fl.mctx.share.is_atomic(zir, out_vid) || fl.mctx.ct_rc_scopes.is_ct(zir, out_vid) {
        return false;
    }
    let Some(tracked) = WolazEscape::analyze(zir, node.region, out_vid, root_kind, field_kinds)
    else {
        return false;
    };
    for vid in tracked {
        fl.mctx.ext.ump.mark_func_stack_resident(vid);
    }
    true
}

pub(super) fn can_borrow_input_bytes<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, iv: ValueId) -> bool {
    let zir = fl.mctx.zir;
    if matches!(resolve_const_val(zir, iv), Some(ConstVal::Bytes(_))) {
        return true;
    }
    let Some(fbody) = fl
        .mctx
        .ext
        .active_func_id
        .and_then(|f| zir.funcs.get(f))
        .map(|f| f.body)
    else {
        return false;
    };
    matches!(
        zir.values.get(iv).map(|v| v.origin),
        Some(ValueOrigin::RegionParam { region, .. }) if region == fbody
    ) && !fl.mctx.rc.node_ops.iter().any(|(_, ops)| {
        ops.pre
            .iter()
            .chain(&ops.post)
            .any(|op| matches!(op, RcOp::Drop(v) if *v == iv))
    })
}

pub(super) struct WolazEscape<'a> {
    zir: &'a ZirModule,
    all_regs: Vec<RegionId>,
    ancestors: FastHashSet<RegionId>,
    tracked: FastHashMap<ValueId, StagedKind>,
    queue: Vec<(ValueId, StagedKind)>,
}

impl<'a> WolazEscape<'a> {
    pub(super) fn analyze(
        zir: &'a ZirModule,
        alloc_reg: RegionId,
        root_vid: ValueId,
        root_kind: StagedKind,
        field_kinds: &[(u32, StagedKind)],
    ) -> Option<Vec<ValueId>> {
        let fn_reg = find_enclosing_root_region(zir, alloc_reg);
        let mut all_regs = Vec::new();
        collect_subregions(zir, fn_reg, &mut all_regs);
        let ancestors = all_regs
            .iter()
            .copied()
            .filter(|&r| region_contains(zir, r, alloc_reg))
            .collect();
        let mut use_nodes: FastHashMap<ValueId, Vec<NodeId>> = FastHashMap::default();
        let mut res_regs: FastHashMap<ValueId, Vec<RegionId>> = FastHashMap::default();
        for &rid in &all_regs {
            if let Some(reg) = zir.regions.get(rid) {
                for &nid in &reg.nodes {
                    for &iv in zir.node_inputs(nid).unwrap_or(&[]) {
                        use_nodes.entry(iv).or_default().push(nid);
                    }
                }
                if rid != fn_reg {
                    for &rv in &reg.results {
                        res_regs.entry(rv).or_default().push(rid);
                    }
                }
            }
        }
        let fn_res = zir.regions.get(fn_reg).map_or(&[][..], |r| &r.results);
        let mut st = Self {
            zir,
            all_regs,
            ancestors,
            tracked: FastHashMap::default(),
            queue: Vec::new(),
        };
        st.push(root_vid, root_kind)?;
        while let Some((v, kind)) = st.queue.pop() {
            if fn_res.contains(&v) || zir.values.get(v).is_none() {
                return None;
            }
            for &nid in use_nodes.get(&v).map_or(&[][..], Vec::as_slice) {
                st.check_use(nid, (v, kind), field_kinds)?;
            }
            for &rid in res_regs.get(&v).map_or(&[][..], Vec::as_slice) {
                st.propagate_exit(rid, (v, kind))?;
            }
        }
        Some(st.tracked.into_keys().collect())
    }

    fn push(&mut self, v: ValueId, kind: StagedKind) -> Option<()> {
        if let Some(&prev) = self.tracked.get(&v) {
            return (prev == kind).then_some(());
        }
        self.tracked.insert(v, kind);
        self.queue.push((v, kind));
        Some(())
    }

    fn check_use(
        &mut self,
        nid: NodeId,
        (v, kind): (ValueId, StagedKind),
        fkinds: &[(u32, StagedKind)],
    ) -> Option<()> {
        let ins = self.zir.node_inputs(nid).unwrap_or(&[]);
        let outs = self.zir.node_outputs(nid).unwrap_or(&[]);
        let first_only = ins.first() == Some(&v) && ins.get(1) != Some(&v);
        let arg2_only = ins.get(2) == Some(&v) && ins.first() != Some(&v) && ins.get(1) != Some(&v);
        match self.zir.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::RecordGet(sym)))
                if kind == StagedKind::Record && ins == [v] =>
            {
                let mut ok = true;
                if let Some(&(_, fk)) = fkinds.iter().find(|&&(s, _)| s == sym.0) {
                    for &ov in outs {
                        ok &= self.push(ov, fk).is_some();
                    }
                }
                ok.then_some(())
            }
            Some(NodeKind::Prim(op)) => match (kind, op) {
                (StagedKind::Bytes, PrimOp::BytesLen | PrimOp::BytesGet)
                | (StagedKind::Str, PrimOp::StrByteLen | PrimOp::StrLen | PrimOp::StrByteAt)
                | (StagedKind::FlatI64, PrimOp::ArrayLen | PrimOp::ArrayGet) => first_only,
                (
                    StagedKind::Record | StagedKind::Str | StagedKind::FlatI64,
                    PrimOp::GrammarSerialize,
                )
                | (StagedKind::Bytes | StagedKind::Str, PrimOp::GrammarParse) => arg2_only,
                (StagedKind::Bytes | StagedKind::Str, PrimOp::Eq | PrimOp::Ne) => true,
                _ => false,
            }
            .then_some(()),
            Some(NodeKind::Theta { body }) if !self.ancestors.contains(&body) => {
                self.fwd_params(body, ins, 0, (v, kind), Some(outs))
            }
            Some(NodeKind::Gamma { branches }) if ins.first() != Some(&v) => {
                let fwd = ins.get(1..).unwrap_or(&[]);
                let mut ok = true;
                for &br in self.zir.gamma_branches(branches).unwrap_or(&[]) {
                    ok &= self.fwd_params(br, fwd, 0, (v, kind), None).is_some();
                }
                ok.then_some(())
            }
            Some(NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            }) => {
                let mut ok = self.fwd_params(body, ins, 0, (v, kind), None).is_some();
                for a in self.zir.else_arms(arms).unwrap_or(&[]) {
                    ok &= self
                        .fwd_params(a.handler, ins, 1, (v, kind), None)
                        .is_some();
                }
                if let Some(da) = default_arm {
                    ok &= self.fwd_params(da, ins, 1, (v, kind), None).is_some();
                }
                ok.then_some(())
            }
            _ => None,
        }
    }

    fn fwd_params(
        &mut self,
        rid: RegionId,
        fwd: &[ValueId],
        bias: usize,
        (v, kind): (ValueId, StagedKind),
        theta_outs: Option<&[ValueId]>,
    ) -> Option<()> {
        let mut ok = false;
        if let Some(reg) = self.zir.regions.get(rid) {
            ok = true;
            for (idx, _) in fwd.iter().enumerate().filter(|&(_, &inp)| inp == v) {
                let pidx = idx + bias;
                ok &= reg
                    .params
                    .get(pidx)
                    .and_then(|&p| self.push(p, kind))
                    .is_some();
                if let Some(outs) = theta_outs {
                    ok &= outs.get(idx).and_then(|&o| self.push(o, kind)).is_some();
                }
                for &nid in &reg.nodes {
                    if let Some(NodeKind::LoadParam { index }) =
                        self.zir.nodes.get(nid).map(|n| n.kind)
                        && index == pidx as u32
                    {
                        for &ov in self.zir.node_outputs(nid).unwrap_or(&[]) {
                            ok &= self.push(ov, kind).is_some();
                        }
                    }
                }
            }
        }
        ok.then_some(())
    }

    fn propagate_exit(
        &mut self,
        child_rid: RegionId,
        (v, kind): (ValueId, StagedKind),
    ) -> Option<()> {
        let (mut matched, mut ok) = (false, true);
        if let Some(creg) = self.zir.regions.get(child_rid) {
            for i_reg in 0..self.all_regs.len() {
                let prid = self.all_regs[i_reg];
                let nodes = self.zir.regions.get(prid).map_or(&[][..], |r| &r.nodes);
                for &nid in nodes {
                    let outs = self.zir.node_outputs(nid).unwrap_or(&[]);
                    let is_theta = match self.zir.nodes.get(nid).map(|n| n.kind) {
                        Some(NodeKind::Theta { body }) if body == child_rid => {
                            (!self.ancestors.contains(&body)).then_some(true)
                        }
                        Some(NodeKind::Gamma { branches })
                            if self
                                .zir
                                .gamma_branches(branches)
                                .unwrap_or(&[])
                                .contains(&child_rid) =>
                        {
                            Some(false)
                        }
                        Some(NodeKind::ElseHandle {
                            body,
                            arms,
                            default_arm,
                        }) if body == child_rid
                            || default_arm == Some(child_rid)
                            || self
                                .zir
                                .else_arms(arms)
                                .unwrap_or(&[])
                                .iter()
                                .any(|a| a.handler == child_rid) =>
                        {
                            Some(false)
                        }
                        _ => continue,
                    }?;
                    matched = true;
                    for (i, _) in creg.results.iter().enumerate().filter(|&(_, &r)| r == v) {
                        let k = if is_theta { i.checked_sub(1)? } else { i };
                        ok &= outs.get(k).and_then(|&o| self.push(o, kind)).is_some();
                        if is_theta {
                            ok &= creg
                                .params
                                .get(k)
                                .and_then(|&p| self.push(p, kind))
                                .is_some();
                        }
                    }
                }
            }
        }
        (matched && ok).then_some(())
    }
}

fn find_enclosing_root_region(zir: &ZirModule, start: RegionId) -> RegionId {
    for idx in 0..zir.nodes.len() {
        if let Some(NodeKind::Lambda { body, .. }) =
            zir.nodes.get(NodeId(idx as u32)).map(|n| n.kind)
            && region_contains(zir, body, start)
        {
            return body;
        }
    }
    for i in 0..zir.funcs.len() {
        if let Some(f) = zir.funcs.get(FuncId(i as u32))
            && region_contains(zir, f.body, start)
        {
            return f.body;
        }
    }
    start
}

fn region_contains(zir: &ZirModule, root: RegionId, target: RegionId) -> bool {
    let mut regs = Vec::new();
    collect_subregions(zir, root, &mut regs);
    regs.contains(&target)
}

fn collect_subregions(zir: &ZirModule, rid: RegionId, out: &mut Vec<RegionId>) {
    out.push(rid);
    for &nid in zir.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
        match zir.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Theta { body }) => collect_subregions(zir, body, out),
            Some(NodeKind::Gamma { branches }) => {
                for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                    collect_subregions(zir, br, out);
                }
            }
            Some(NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            }) => {
                collect_subregions(zir, body, out);
                for a in zir.else_arms(arms).unwrap_or(&[]) {
                    collect_subregions(zir, a.handler, out);
                }
                if let Some(da) = default_arm {
                    collect_subregions(zir, da, out);
                }
            }
            _ => {}
        }
    }
}
