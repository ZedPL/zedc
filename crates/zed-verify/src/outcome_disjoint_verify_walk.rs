//! Region-tree and subtree-use traversal helpers for `outcome_disjoint_verify`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_zir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};

pub(super) struct RegionIndex {
    parent: BTreeMap<RegionId, RegionId>,
    pub(super) in_par: BTreeSet<RegionId>,
    pub(super) theta_body: BTreeMap<RegionId, RegionId>,
}

impl RegionIndex {
    pub(super) fn build(module: &ZirModule) -> Self {
        let mut parent = BTreeMap::new();
        let mut in_par = BTreeSet::new();
        let mut theta_body = BTreeMap::new();
        for (_, fdef) in module.funcs.iter_enumerated() {
            let mut stack = vec![(fdef.body, false, None::<RegionId>)];
            while let Some((rid, par, tb)) = stack.pop() {
                if par {
                    in_par.insert(rid);
                }
                if let Some(t) = tb {
                    theta_body.insert(rid, t);
                }
                if let Some(reg) = module.regions.get(rid) {
                    for &nid in &reg.nodes {
                        if let Some(node) = module.nodes.get(nid) {
                            let mut kids = Vec::new();
                            push_children(module, node.kind, &mut kids);
                            let is_par = matches!(
                                node.kind,
                                NodeKind::ParBool { .. }
                                    | NodeKind::ParFork { .. }
                                    | NodeKind::DagSchedule { .. }
                            );
                            let next_tb = match node.kind {
                                NodeKind::Theta { body } => Some(body),
                                NodeKind::Lambda { .. } => None,
                                _ => tb,
                            };
                            for child in kids {
                                parent.insert(child, rid);
                                stack.push((child, par || is_par, next_tb));
                            }
                        }
                    }
                }
            }
        }
        Self {
            parent,
            in_par,
            theta_body,
        }
    }

    pub(super) fn is_ancestor(&self, anc: RegionId, mut cur: RegionId) -> bool {
        while cur != anc {
            let Some(&p) = self.parent.get(&cur) else {
                return false;
            };
            cur = p;
        }
        true
    }
}

pub(super) fn node_subtree_uses(module: &ZirModule, nid: NodeId, vid: ValueId) -> bool {
    let (mut stack, mut seen) = (Vec::new(), BTreeSet::new());
    if let Some(node) = module.nodes.get(nid) {
        push_children(module, node.kind, &mut stack);
    }
    while let Some(rid) = stack.pop() {
        if seen.insert(rid)
            && let Some(reg) = module.regions.get(rid)
        {
            if reg.results.contains(&vid) {
                return true;
            }
            for &cnid in &reg.nodes {
                if module.node_inputs(cnid).unwrap_or(&[]).contains(&vid) {
                    return true;
                }
                if let Some(cn) = module.nodes.get(cnid) {
                    push_children(module, cn.kind, &mut stack);
                }
            }
        }
    }
    false
}

fn push_children(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            out.extend(
                module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .map(|a| a.handler),
            );
            out.extend(default_arm);
        }
        _ => {}
    }
}
