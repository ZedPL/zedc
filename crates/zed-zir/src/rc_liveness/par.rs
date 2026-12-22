//! Deterministic parallel LPT region driver for [`super::analyze_liveness`].

#![forbid(unsafe_code)]

use zed_ds::{BitSet, DenseMap};

use super::tree::RegionTreeIndex;
use super::{LastUseSite, RegionLiveness, analyze_single_region, compute_region_order};
use crate::error::ZirError;
use crate::ir::{RegionId, ValueId, ZirModule};

const MIN_PARALLEL_REGIONS: usize = 64;
const MAX_LIVENESS_WORKERS: usize = 8;

struct LivenessScratch {
    local_pos: Vec<u32>,
    seen: BitSet,
    touched: Vec<ValueId>,
    child_buf: Vec<RegionId>,
}

type RegionOut = (RegionId, RegionLiveness, Vec<(ValueId, LastUseSite)>);
type RegionLivenessTables = (
    DenseMap<RegionId, RegionLiveness>,
    DenseMap<ValueId, LastUseSite>,
);

/// Computes topological node orders, per-region liveness summaries, and exact
/// per-value last-use sites across all regions in `region_postorder` in
/// deterministic order, parallelizing across CPU cores for large modules.
pub(super) fn analyze_regions_parallel(
    module: &ZirModule,
    region_postorder: &[RegionId],
    tree: &RegionTreeIndex,
) -> Result<RegionLivenessTables, ZirError> {
    let mut regions: DenseMap<RegionId, RegionLiveness> =
        DenseMap::with_capacity(module.regions.len());
    let mut last_use: DenseMap<ValueId, LastUseSite> = DenseMap::with_capacity(module.values.len());
    for (vid, _) in module.values.iter_enumerated() {
        last_use.insert(vid, LastUseSite::Unused);
    }

    let jobs = zed_ds::par::compile_jobs_capped(MAX_LIVENESS_WORKERS);
    let n_nodes = module.nodes.len();
    let n_vals = module.values.len();
    let results: Vec<RegionOut> = zed_ds::par::par_map_lpt_stateful(
        region_postorder.to_vec(),
        |&rid| module.regions.get(rid).map_or(1, |r| r.nodes.len() + 1),
        jobs,
        MIN_PARALLEL_REGIONS,
        || LivenessScratch {
            local_pos: vec![u32::MAX; n_nodes],
            seen: BitSet::with_capacity(n_vals),
            touched: Vec::new(),
            child_buf: Vec::new(),
        },
        |sc, rid| {
            let order_sc = (
                &mut sc.local_pos[..],
                &mut sc.child_buf,
                &mut sc.seen,
                &mut sc.touched,
            );
            let node_order = compute_region_order(module, rid, tree, order_sc)?;
            let mut local_last = Vec::new();
            let summary = analyze_single_region(
                module,
                rid,
                node_order,
                tree,
                &mut local_last,
                &mut sc.seen,
                &mut sc.touched,
                &mut sc.child_buf,
            )?;
            Ok((rid, summary, local_last))
        },
    )?;

    for (rid, summary, local_last) in results {
        regions.insert(rid, summary);
        for (vid, site) in local_last {
            last_use.insert(vid, site);
        }
    }
    Ok((regions, last_use))
}
