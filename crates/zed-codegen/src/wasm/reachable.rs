//! Entry-rooted reachability analysis for dead-function and dead-region tree-shaking
//! during Wasm32/WASI lowering.
#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_zir::{ApplyTarget, FuncId, IdSpan, NodeKind, RegionId, ZirModule};

/// Reachable functions and regions transitively referenced from the Wasm entry point.
pub(super) struct Reachable {
    pub(super) funcs: FastHashSet<FuncId>,
    pub(super) regions: FastHashSet<RegionId>,
}

/// Computes the transitive closure of functions and regions reachable from `entry`.
pub(super) fn collect(z: &ZirModule, entry: FuncId) -> Reachable {
    let mut funcs = FastHashSet::default();
    let mut regions = FastHashSet::default();
    let mut work: Vec<RegionId> = Vec::new();
    let enqueue_reg =
        |rid: RegionId, regions: &mut FastHashSet<RegionId>, work: &mut Vec<RegionId>| {
            if regions.insert(rid) {
                work.push(rid);
            }
        };
    if let Some(f) = z.funcs.get(entry) {
        funcs.insert(entry);
        enqueue_reg(f.body, &mut regions, &mut work);
    }
    for tag in &z.intrinsics {
        if super::simd::kernel(tag.id).is_some()
            && funcs.insert(tag.func)
            && let Some(f) = z.funcs.get(tag.func)
        {
            enqueue_reg(f.body, &mut regions, &mut work);
        }
    }
    while let Some(rid) = work.pop() {
        let Some(reg) = z.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = z.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                } => {
                    if funcs.insert(fid)
                        && let Some(target_fn) = z.funcs.get(fid)
                    {
                        enqueue_reg(target_fn.body, &mut regions, &mut work);
                    }
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => {
                    enqueue_reg(body, &mut regions, &mut work);
                }
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    for &br in region_slice(z, branches) {
                        enqueue_reg(br, &mut regions, &mut work);
                    }
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    enqueue_reg(body, &mut regions, &mut work);
                    for arm in z.else_arms(arms).unwrap_or(&[]) {
                        enqueue_reg(arm.handler, &mut regions, &mut work);
                    }
                    if let Some(da) = default_arm {
                        enqueue_reg(da, &mut regions, &mut work);
                    }
                }
                NodeKind::Const(_)
                | NodeKind::Prim(_)
                | NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                }
                | NodeKind::PortCall { .. }
                | NodeKind::LoadParam { .. }
                | NodeKind::Return => {}
            }
        }
    }
    Reachable { funcs, regions }
}

fn region_slice(z: &ZirModule, span: IdSpan) -> &[RegionId] {
    let start = span.start as usize;
    let end = start.saturating_add(span.len());
    z.region_pool.get(start..end).unwrap_or(&[])
}
