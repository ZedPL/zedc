//! Parallel topological SCC wave driver for [`super::compute_all_func_digests_with_hasher`].
//!
//! Independent non-recursive functions at the same call-graph topological level
//! share read-only [`HashIndices`] and finalized callee
//! digests across CPU cores via `std::thread::scope`, then merge per-function,
//! per-region, and per-value digests back in exact deterministic SCC order.

use std::sync::atomic::{AtomicUsize, Ordering};

use zed_ds::{DenseMap, DiGraph, NodeId as DsNodeId, SccResult};
use zed_hash::Digest;
use zed_intern::Interner;

use crate::error::ZirError;
use crate::hash::{func_body, hash_recursive_scc, scc};
use crate::hash_region::RegionHasher;
use crate::ir::{FuncId, NodeId, RegionId, ValueId, ZirModule};
use crate::keypath_hash::build_keypath_index;
use crate::remap_hash::build_remap_index;
use zed_hash::FastHashMap;

/// Shared read-only module indices reused across parallel [`RegionHasher`] workers.
pub(crate) struct HashIndices {
    pub(crate) keypath_index: DenseMap<ValueId, usize>,
    pub(crate) remap_index: DenseMap<NodeId, usize>,
    pub(crate) control_capture_deps: FastHashMap<NodeId, Vec<NodeId>>,
}

impl HashIndices {
    pub(crate) fn build(module: &ZirModule) -> Self {
        Self {
            keypath_index: build_keypath_index(module),
            remap_index: build_remap_index(module),
            control_capture_deps: crate::hash::captures::build_control_capture_deps_sparse(module),
        }
    }
}

const MIN_PARALLEL_LEVEL_FUNCS: usize = 4;
const MAX_HASH_WORKERS: usize = 16;

type VisitedDigests = (Vec<(RegionId, Digest)>, Vec<(ValueId, Digest)>);
type SccRoundEntry = (Digest, FuncId, RegionId);
type SccRoundRes = Result<SccRoundEntry, ZirError>;

type FuncHashOut = (
    FuncId,
    Digest,
    Vec<(RegionId, Digest)>,
    Vec<(ValueId, Digest)>,
);

fn hash_thread_count() -> usize {
    if let Ok(raw) = std::env::var("ZED_CODEGEN_THREADS")
        && let Ok(n) = raw.trim().parse::<usize>()
    {
        return n.max(1);
    }
    std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
        .min(MAX_HASH_WORKERS)
}

fn compute_scc_levels(call_graph: &DiGraph, sccs: &SccResult) -> Vec<Vec<usize>> {
    let n = sccs.components.len();
    let mut scc_lvl = vec![0usize; n];
    let mut max_lvl = 0usize;
    for s_idx in 0..n {
        let mut lvl = 0usize;
        for &u in &sccs.components[s_idx] {
            for &v in call_graph.successors(u) {
                let callee_s = sccs.component_of[v.index()] as usize;
                if callee_s != s_idx {
                    lvl = lvl.max(scc_lvl[callee_s] + 1);
                }
            }
        }
        scc_lvl[s_idx] = lvl;
        max_lvl = max_lvl.max(lvl);
    }
    let mut levels: Vec<Vec<usize>> = vec![Vec::new(); max_lvl + 1];
    for (s_idx, &lvl) in scc_lvl.iter().enumerate() {
        levels[lvl].push(s_idx);
    }
    levels
}

/// Computes all per-function α-invariant BLAKE3 digests across topological SCC waves,
/// parallelizing wide independent non-recursive levels when multiple CPU cores exist.
pub(super) fn compute_scc_waves<'a>(
    module: &'a ZirModule,
    interner: &'a Interner,
    indices: &'a HashIndices,
    call_graph: &DiGraph,
    sccs: &SccResult,
    hasher: &mut RegionHasher<'a>,
    digests: &mut DenseMap<FuncId, Digest>,
) -> Result<(), ZirError> {
    let threads = hash_thread_count();
    let levels = compute_scc_levels(call_graph, sccs);
    let mut ranks: DenseMap<FuncId, u32> = DenseMap::new();
    let mut tied_scratch = scc::TiedSccScratch::default();
    let mut worker_pool: Vec<RegionHasher<'a>> = Vec::new();

    for level in levels {
        let mut nonrec: Vec<FuncId> = Vec::new();
        for s_idx in level {
            let comp = &sccs.components[s_idx];
            let is_recursive = comp.len() > 1
                || comp
                    .first()
                    .is_some_and(|&u| call_graph.successors(u).contains(&u));
            if is_recursive {
                hash_recursive_scc(
                    module,
                    interner,
                    indices,
                    comp,
                    hasher,
                    &mut worker_pool,
                    digests,
                    &mut ranks,
                    &mut tied_scratch,
                )?;
            } else {
                nonrec.push(FuncId(comp[0].0));
            }
        }
        if nonrec.is_empty() {
            continue;
        }
        if threads <= 1 || nonrec.len() < MIN_PARALLEL_LEVEL_FUNCS {
            for fid in nonrec {
                let body = func_body(module, fid)?;
                let d = hasher.hash_region_tree(body, digests, None, Some(fid))?;
                digests.insert(fid, d);
            }
            continue;
        }
        let want_workers = threads.min(nonrec.len());
        while worker_pool.len() < want_workers {
            worker_pool.push(RegionHasher::with_indices(module, interner, indices));
        }
        hash_nonrec_level_parallel(
            module,
            &nonrec,
            digests,
            &mut worker_pool[..want_workers],
            hasher,
        )?;
    }
    Ok(())
}

fn hash_nonrec_level_parallel<'a>(
    module: &'a ZirModule,
    nonrec: &[FuncId],
    digests: &mut DenseMap<FuncId, Digest>,
    workers: &mut [RegionHasher<'a>],
    main_hasher: &mut RegionHasher<'a>,
) -> Result<(), ZirError> {
    let n = nonrec.len();
    let next = AtomicUsize::new(0);
    let frozen_digests: &DenseMap<FuncId, Digest> = digests;

    let batches: Vec<Vec<(usize, Result<FuncHashOut, ZirError>)>> = std::thread::scope(|s| {
        let handles: Vec<_> = workers
            .iter_mut()
            .map(|worker| {
                let next_ref = &next;
                s.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                        if idx >= n {
                            break;
                        }
                        let fid = nonrec[idx];
                        let res = func_body(module, fid).and_then(|body| {
                            let (d, visited) = worker.hash_region_tree_recorded(
                                body,
                                frozen_digests,
                                Some(fid),
                            )?;
                            let (regs, vals) = collect_visited_digests(module, worker, &visited);
                            Ok((fid, d, regs, vals))
                        });
                        local.push((idx, res));
                    }
                    local
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_default())
            .collect()
    });

    let mut ordered: Vec<Option<Result<FuncHashOut, ZirError>>> = (0..n).map(|_| None).collect();
    for batch in batches {
        for (idx, res) in batch {
            ordered[idx] = Some(res);
        }
    }
    for res in ordered.into_iter().flatten() {
        let (fid, d, regs, vals) = res?;
        digests.insert(fid, d);
        main_hasher.merge_prehashed(regs, vals);
    }
    Ok(())
}

fn collect_visited_digests(
    module: &ZirModule,
    worker: &RegionHasher<'_>,
    visited: &[RegionId],
) -> VisitedDigests {
    let mut regs = Vec::with_capacity(visited.len());
    let mut vals = Vec::new();
    for &rid in visited {
        if let Some(&rd) = worker.region_digests_map().get(rid) {
            regs.push((rid, rd));
        }
        if let Some(reg) = module.regions.get(rid) {
            for &pv in &reg.params {
                if let Some(&vd) = worker.value_digests_map().get(pv) {
                    vals.push((pv, vd));
                }
            }
            for &nid in &reg.nodes {
                for &ov in module.node_outputs(nid).unwrap_or(&[]) {
                    if let Some(&vd) = worker.value_digests_map().get(ov) {
                        vals.push((ov, vd));
                    }
                }
            }
        }
    }
    (regs, vals)
}

#[expect(
    clippy::too_many_arguments,
    reason = "parallel 1-WL SCC refinement round"
)]
pub(super) fn hash_scc_round_parallel<'a>(
    module: &'a ZirModule,
    interner: &'a Interner,
    indices: &'a HashIndices,
    comp: &[DsNodeId],
    digests: &DenseMap<FuncId, Digest>,
    ranks: &DenseMap<FuncId, u32>,
    worker_pool: &mut Vec<RegionHasher<'a>>,
    round: &mut Vec<(Digest, FuncId, RegionId)>,
) -> Result<(), ZirError> {
    let threads = hash_thread_count();
    let n = comp.len();
    if threads <= 1 || n < MIN_PARALLEL_LEVEL_FUNCS {
        let mut h = RegionHasher::with_indices(module, interner, indices);
        for &u in comp {
            let fid = FuncId(u.0);
            let body = func_body(module, fid)?;
            let d = h.hash_region_tree_fresh(body, digests, Some(ranks), Some(fid))?;
            round.push((d, fid, body));
        }
        return Ok(());
    }
    let want = threads.min(n);
    while worker_pool.len() < want {
        worker_pool.push(RegionHasher::with_indices(module, interner, indices));
    }
    let next = AtomicUsize::new(0);
    let batches: Vec<Vec<(usize, SccRoundRes)>> = std::thread::scope(|s| {
        let handles: Vec<_> = worker_pool[..want]
            .iter_mut()
            .map(|worker| {
                let next_ref = &next;
                s.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                        if idx >= n {
                            break;
                        }
                        let fid = FuncId(comp[idx].0);
                        let res = func_body(module, fid).and_then(|body| {
                            let d = worker.hash_region_tree_fresh(
                                body,
                                digests,
                                Some(ranks),
                                Some(fid),
                            )?;
                            Ok((d, fid, body))
                        });
                        local.push((idx, res));
                    }
                    local
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_default())
            .collect()
    });
    let mut ordered: Vec<Option<SccRoundRes>> = (0..n).map(|_| None).collect();
    for batch in batches {
        for (idx, res) in batch {
            ordered[idx] = Some(res);
        }
    }
    for res in ordered.into_iter().flatten() {
        round.push(res?);
    }
    Ok(())
}

pub(super) fn finalize_scc_regions_parallel<'a>(
    module: &'a ZirModule,
    interner: &'a Interner,
    indices: &'a HashIndices,
    round: &[(Digest, FuncId, RegionId)],
    digests: &DenseMap<FuncId, Digest>,
    worker_pool: &mut Vec<RegionHasher<'a>>,
    main_hasher: &mut RegionHasher<'a>,
) -> Result<(), ZirError> {
    let threads = hash_thread_count();
    let n = round.len();
    if threads <= 1 || n < MIN_PARALLEL_LEVEL_FUNCS {
        for &(_, fid, body) in round {
            let _ = main_hasher.hash_region_tree(body, digests, None, Some(fid))?;
        }
        return Ok(());
    }
    let want = threads.min(n);
    while worker_pool.len() < want {
        worker_pool.push(RegionHasher::with_indices(module, interner, indices));
    }
    let next = AtomicUsize::new(0);
    let batches: Vec<Vec<(usize, Result<FuncHashOut, ZirError>)>> = std::thread::scope(|s| {
        let handles: Vec<_> = worker_pool[..want]
            .iter_mut()
            .map(|worker| {
                let next_ref = &next;
                s.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                        if idx >= n {
                            break;
                        }
                        let (_, fid, body) = round[idx];
                        let res = worker
                            .hash_region_tree_recorded(body, digests, Some(fid))
                            .map(|(d, visited)| {
                                let (regs, vals) =
                                    collect_visited_digests(module, worker, &visited);
                                (fid, d, regs, vals)
                            });
                        local.push((idx, res));
                    }
                    local
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_default())
            .collect()
    });
    let mut ordered: Vec<Option<Result<FuncHashOut, ZirError>>> = (0..n).map(|_| None).collect();
    for batch in batches {
        for (idx, res) in batch {
            ordered[idx] = Some(res);
        }
    }
    for res in ordered.into_iter().flatten() {
        let (_, _, regs, vals) = res?;
        main_hasher.merge_prehashed(regs, vals);
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "region effect and pure tail hashing"
)]
pub(crate) fn hash_region_effects_and_pure(
    module: &ZirModule,
    keypath_index: &DenseMap<ValueId, usize>,
    node_digests: &DenseMap<NodeId, Digest>,
    used_stamp: &mut [u64],
    stamp: u64,
    h: &mut zed_hash::Hasher,
    rid: RegionId,
    reg: &crate::ir::Region,
    order: &[NodeId],
) -> Result<(), ZirError> {
    use zed_ds::Id;
    let mut work: Vec<ValueId> = reg.results.clone();
    let mut effect_hashes: Vec<Digest> = Vec::new();
    for &nid in order {
        if crate::hash::is_order_sensitive(module, nid) {
            if let Some(&nd) = node_digests.get(nid) {
                effect_hashes.push(nd);
            }
            used_stamp[nid.index()] = stamp;
            work.extend_from_slice(crate::hash::module_inputs(module, nid)?);
            crate::keypath_hash::for_each_outputs_keypath_dep(
                module,
                keypath_index,
                crate::hash::module_outputs(module, nid)?,
                |dep| work.push(dep),
            );
        }
    }
    while let Some(vid) = work.pop() {
        if let Some(def) = module.values.get(vid)
            && def.region == rid
            && let crate::ir::ValueOrigin::NodeOutput { node: nid, .. } = def.origin
            && let Some(slot) = used_stamp.get_mut(nid.index())
            && *slot != stamp
        {
            *slot = stamp;
            work.extend_from_slice(crate::hash::module_inputs(module, nid)?);
            crate::keypath_hash::for_each_outputs_keypath_dep(
                module,
                keypath_index,
                crate::hash::module_outputs(module, nid)?,
                |dep| work.push(dep),
            );
        }
    }
    h.write_slice(&effect_hashes, |h, &d| h.write_digest(d));
    let mut unreached: Vec<Digest> = Vec::new();
    for &nid in order {
        if used_stamp[nid.index()] != stamp
            && let Some(&nd) = node_digests.get(nid)
        {
            unreached.push(nd);
        }
    }
    unreached.sort_unstable();
    h.write_slice(&unreached, |h, &d| h.write_digest(d));
    Ok(())
}
