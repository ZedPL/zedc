//! Deterministic parallel LPT region verifier for [`super::verify_rc_balance`].

#![forbid(unsafe_code)]

use zed_ds::DenseMap;

use super::{VerifyState, verify_region};
use crate::ir::{RegionId, ValueId, ZirModule};
use crate::rc_liveness::ModuleLiveness;
use crate::rc_model::{ModuleRcPlan, RcPlanError};
use crate::rc_outcomes::ModuleOutcomes;
use crate::rc_reuse::ReuseLayout;
use crate::rc_verify_ext::VerifyExt;

pub(crate) struct VerifyCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) plan: &'a ModuleRcPlan,
    pub(crate) liveness: &'a ModuleLiveness,
    pub(super) indep_live: &'a super::indep_liveness::IndepLiveness,
    pub(crate) outcomes: &'a ModuleOutcomes,
    pub(crate) layouts: &'a DenseMap<ValueId, Option<ReuseLayout>>,
    pub(crate) ext: &'a VerifyExt,
}

const MIN_PARALLEL_VERIFY_REGIONS: usize = 64;
const MAX_RC_VERIFY_WORKERS: usize = 8;

struct VerifyWorkerScratch {
    state: VerifyState,
    child_buf: Vec<RegionId>,
    pos_of: Vec<u32>,
}

/// Verifies every region in `region_postorder` across CPU cores with LPT
/// balancing, propagating the first error in exact `region_postorder` order.
pub(super) fn verify_regions_parallel(
    ctx: &VerifyCtx<'_>,
    region_postorder: &[RegionId],
) -> Result<(), RcPlanError> {
    let jobs = zed_ds::par::compile_jobs_capped(MAX_RC_VERIFY_WORKERS);
    let n_vals = ctx.module.values.len();
    let n_nodes = ctx.module.nodes.len();
    let _ = zed_ds::par::par_map_lpt_stateful(
        region_postorder.to_vec(),
        |&rid| ctx.module.regions.get(rid).map_or(1, |r| r.nodes.len() + 1),
        jobs,
        MIN_PARALLEL_VERIFY_REGIONS,
        || VerifyWorkerScratch {
            state: VerifyState::new(n_vals),
            child_buf: Vec::new(),
            pos_of: vec![u32::MAX; n_nodes],
        },
        |sc, rid| {
            let res = verify_region(ctx, rid, &mut sc.state, &mut sc.child_buf, &mut sc.pos_of);
            if res.is_err() {
                sc.state.reset();
            }
            res
        },
    )?;
    Ok(())
}
