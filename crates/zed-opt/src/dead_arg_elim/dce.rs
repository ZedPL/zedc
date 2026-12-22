//! Pure dead-code marking for [`super::eliminate_dead_args_validated`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{NodeKind, ZirModule};

use super::scan_uses_and_calls;
use crate::laws::index::RewriteBatch;

fn is_pure_dce_kind(kind: NodeKind) -> bool {
    use zed_zir::PrimOp as P;
    const PURE: &[P] = &[
        P::Add,
        P::Sub,
        P::Mul,
        P::Neg,
        P::Abs,
        P::BitAnd,
        P::BitOr,
        P::BitXor,
        P::BitNot,
        P::Eq,
        P::Ne,
        P::Lt,
        P::Le,
        P::Gt,
        P::Ge,
        P::And,
        P::Or,
        P::Not,
        P::TupleMake,
        P::RecordMake,
    ];
    matches!(
        kind,
        NodeKind::Const(_) | NodeKind::Prim(P::TupleGet(_) | P::RecordGet(_))
    ) || matches!(kind, NodeKind::Prim(p) if PURE.contains(&p))
}

pub(super) fn mark_dead_pure_nodes(module: &ZirModule, batch: &mut RewriteBatch) {
    let (preorder, in_crypto) = crate::wave_o8_util::compute_region_preorder_and_crypto(module);
    let (mut uses, _) = scan_uses_and_calls(module);
    for &rid in preorder.iter().rev() {
        if in_crypto.get(rid.index()).copied().unwrap_or(true) {
            continue;
        }
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in reg.nodes.iter().rev() {
            if !module
                .nodes
                .get(nid)
                .is_some_and(|n| is_pure_dce_kind(n.kind))
            {
                continue;
            }
            let outs = module.node_outputs(nid).unwrap_or(&[]);
            if !outs.is_empty()
                && outs
                    .iter()
                    .all(|v| uses.get(v.index()).copied().unwrap_or(0) == 0)
            {
                batch.mark_dead(nid);
                for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                    if let Some(c) = uses.get_mut(iv.index()) {
                        *c = c.saturating_sub(1);
                    }
                }
            }
        }
    }
}
