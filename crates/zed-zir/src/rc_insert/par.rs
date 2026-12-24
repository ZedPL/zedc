//! Deterministic parallel LPT region driver for [`super::plan_module_rc`].

#![forbid(unsafe_code)]

use zed_ds::{BitSet, DenseMap};

use super::scratch::RegionInsertScratch;
use super::{RegionPlanCtx, plan_single_region};
use crate::ir::{NodeId, RegionId, ZirModule};
use crate::rc_borrow::BorrowPlan;
use crate::rc_liveness::ModuleLiveness;
use crate::rc_model::{RcPlanError, RegionRcPlan};
use crate::rc_restitute_plan::RestitutionPlan;
use crate::rc_reuse::RcOp;

const MIN_PARALLEL_REGIONS: usize = 64;
const MAX_RC_INSERT_WORKERS: usize = 8;

type NodeOpPatch = (NodeId, Vec<RcOp>, Vec<RcOp>);
type RegionInsertOut = (RegionId, RegionRcPlan, Vec<NodeOpPatch>);
type IndexedRegionResult = (usize, Result<RegionInsertOut, RcPlanError>);
type WorkerInsertBatch = (Vec<IndexedRegionResult>, BitSet);

/// Runs Perceus RC insertion across all regions in `liveness.region_postorder`
/// deterministically, parallelizing disjoint per-region plans across CPU cores.
pub(super) fn plan_regions_parallel(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
    rest: &RestitutionPlan,
    pre_map: &mut DenseMap<NodeId, Vec<RcOp>>,
    post_map: &mut DenseMap<NodeId, Vec<RcOp>>,
) -> Result<(DenseMap<RegionId, RegionRcPlan>, BitSet), RcPlanError> {
    let rids = &liveness.region_postorder;
    let n = rids.len();
    let jobs = zed_ds::par::compile_jobs_capped(MAX_RC_INSERT_WORKERS);
    let mut regions = DenseMap::with_capacity(module.regions.len());

    if n < MIN_PARALLEL_REGIONS || jobs <= 1 {
        let mut scratch = RegionInsertScratch::new(module.values.len());
        let mut child_buf = Vec::new();
        for &rid in rids {
            let mut patches = Vec::new();
            let mut pctx = RegionPlanCtx {
                module,
                liveness,
                borrows,
                rest,
                patches: &mut patches,
                scratch: &mut scratch,
                child_buf: &mut child_buf,
            };
            let rp = plan_single_region(&mut pctx, rid)?;
            regions.insert(rid, rp);
            apply_patches(patches, pre_map, post_map);
        }
        return Ok((regions, scratch.was_duped));
    }

    let workers = jobs.min(n);
    let mut indexed: Vec<(usize, usize, RegionId)> = rids
        .iter()
        .enumerate()
        .map(|(i, &rid)| {
            (
                i,
                module.regions.get(rid).map_or(1, |r| r.nodes.len() + 1),
                rid,
            )
        })
        .collect();
    indexed.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let mut buckets: Vec<Vec<(usize, RegionId)>> = (0..workers).map(|_| Vec::new()).collect();
    let mut loads = vec![0usize; workers];
    for (idx, w, rid) in indexed {
        let best = loads
            .iter()
            .enumerate()
            .min_by_key(|&(_, &load)| load)
            .map_or(0, |(bi, _)| bi);
        loads[best] = loads[best].saturating_add(w);
        buckets[best].push((idx, rid));
    }

    let nv = module.values.len();
    let worker_outs: Vec<WorkerInsertBatch> = std::thread::scope(|s| {
        let handles: Vec<_> = buckets
            .into_iter()
            .map(|bucket| {
                s.spawn(move || {
                    let mut scratch = RegionInsertScratch::new(nv);
                    let mut child_buf = Vec::new();
                    let mut local = Vec::with_capacity(bucket.len());
                    for (idx, rid) in bucket {
                        let mut patches = Vec::new();
                        let mut pctx = RegionPlanCtx {
                            module,
                            liveness,
                            borrows,
                            rest,
                            patches: &mut patches,
                            scratch: &mut scratch,
                            child_buf: &mut child_buf,
                        };
                        let res = plan_single_region(&mut pctx, rid).map(|rp| (rid, rp, patches));
                        local.push((idx, res));
                    }
                    (local, scratch.was_duped)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| match h.join() {
                Ok(out) => out,
                Err(payload) => std::panic::resume_unwind(payload),
            })
            .collect()
    });

    let mut ordered: Vec<Option<Result<RegionInsertOut, RcPlanError>>> =
        (0..n).map(|_| None).collect();
    let mut was_duped = BitSet::with_capacity(nv);
    for (batch, local_duped) in worker_outs {
        was_duped.union_with(&local_duped);
        for (idx, res) in batch {
            ordered[idx] = Some(res);
        }
    }
    for res in ordered.into_iter().flatten() {
        let (rid, rp, patches) = res?;
        regions.insert(rid, rp);
        apply_patches(patches, pre_map, post_map);
    }
    Ok((regions, was_duped))
}

fn apply_patches(
    patches: Vec<NodeOpPatch>,
    pre_map: &mut DenseMap<NodeId, Vec<RcOp>>,
    post_map: &mut DenseMap<NodeId, Vec<RcOp>>,
) {
    for (nid, pre, post) in patches {
        if !pre.is_empty()
            && let Some(dst) = pre_map.get_mut(nid)
        {
            *dst = pre;
        }
        if !post.is_empty()
            && let Some(dst) = post_map.get_mut(nid)
        {
            *dst = post;
        }
    }
}
