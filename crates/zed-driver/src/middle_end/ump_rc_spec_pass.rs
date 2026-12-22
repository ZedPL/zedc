//! Release middle-end bridge for UMP-2 polyvariant Perceus ownership specialization
//! (`zed_opt::rc_specialize::specialize_rc_ownership`) certified fail-closed by
//! `zed_verify::verify_rc_spec_cert` (`Grade::Proved`) and `zed_verify::verify_memory_plan_cert`.

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_intern::Interner;
use zed_opt::rc_specialize::{RcSpecConfig, RcSpecError, RcSpecResult, specialize_rc_ownership};
use zed_verify::{
    build_memory_plan_cert, find_multi_use_unique_values, verify_memory_plan_cert,
    verify_rc_spec_cert,
};
use zed_zir::{
    AliasClass, ModuleRcPlan, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule,
    plan_static_memory,
};

use super::{MiddleEndReport, validate_and_plan_rc};
use crate::DriverError;
use crate::oracle_opt::ensure_proved_grade;

/// Injectable UMP-2 specialization hook (used by fail-closed tamper tests).
pub type RcSpecFn = fn(&ZirModule, &Interner, &RcSpecConfig) -> Result<RcSpecResult, RcSpecError>;

/// Runs certified polyvariant Perceus RC ownership specialization (`UMP-2`).
pub(super) fn run_ump_rc_spec_pass(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    let f = specialize_rc_ownership;
    run_ump_rc_spec_pass_with(opt, rc, interner, allow_rec_transform, report, f)
}

/// Runs UMP-2 RC specialization with an injectable `spec_fn`; every tiny-TCB
/// `zed-verify` check runs unconditionally so tampered clones fail closed.
pub fn run_ump_rc_spec_pass_with(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
    spec_fn: RcSpecFn,
) -> Result<bool, DriverError> {
    if !allow_rec_transform || !opt.cryptosafe_funcs.is_empty() {
        return Ok(false);
    }
    downgrade_conflicting_unique_in_place(opt);
    canonicalize_region_node_orders(opt);
    let out = spec_fn(opt, interner, &RcSpecConfig::release())
        .map_err(|e| DriverError::Runtime(format!("ump rc_specialize failed: {e}")))?;
    if out.stats.functions_specialized == 0 {
        return Ok(false);
    }
    let cert_report = verify_rc_spec_cert(opt, &out.module, interner, &out.cert)
        .map_err(|e| DriverError::Runtime(format!("ump rc_spec_cert rejected: {e}")))?;
    ensure_proved_grade(cert_report.grade)?;
    let had_ddg = !opt.ddg_ranks.is_empty();
    let mut candidate = out.module;
    let new_rc = out.rc_plan;
    zed_zir::apply_alias_facts(&mut candidate, &new_rc);
    downgrade_conflicting_unique_in_place(&mut candidate);
    if had_ddg {
        crate::ddg_emit::emit_module_ddg_ranks(&mut candidate, interner)?;
    }
    zed_zir::validate_module(&candidate).map_err(zed_opt::OptError::from)?;
    zed_zir::verify_rc_balance(&candidate, &new_rc)
        .map_err(zed_codegen::CodegenError::InvalidRcPlan)?;
    report.ump_rc_clones_emitted += out.stats.functions_specialized;
    *opt = candidate;
    *rc = new_rc;
    Ok(true)
}

/// Re-emits DDG ranks (when present), validates ZIR + Perceus RC, and certifies
/// the resulting [`zed_zir::StaticMemoryPlan`] (`Grade::Proved`), failing closed
/// on any structural or certificate error.
pub fn finalize_rc_spec_candidate(
    mut candidate: ZirModule,
    interner: &Interner,
    had_ddg: bool,
) -> Result<(ZirModule, ModuleRcPlan), DriverError> {
    if had_ddg {
        crate::ddg_emit::emit_module_ddg_ranks(&mut candidate, interner)?;
    }
    let new_rc = validate_and_plan_rc(&mut candidate)?;
    downgrade_conflicting_unique_in_place(&mut candidate);
    certify_ump_memory_plan(&candidate, interner, &new_rc)?;
    Ok((candidate, new_rc))
}

/// Builds and independently verifies a [`zed_zir::StaticMemoryPlan`] certificate
/// (`Grade::Proved`) for `candidate` against `rc`, failing closed on any mismatch.
pub fn certify_ump_memory_plan(
    candidate: &ZirModule,
    interner: &Interner,
    rc: &ModuleRcPlan,
) -> Result<(), DriverError> {
    let (mem_plan, mp_cert) = match build_plan_and_cert(candidate, interner, rc) {
        Ok(pair) => pair,
        Err(e) => return Err(DriverError::Runtime(format!("ump memory_plan failed: {e}"))),
    };
    verify_ump_memory_plan_cert(candidate, interner, rc, &mem_plan, &mp_cert)
}

fn build_plan_and_cert(
    candidate: &ZirModule,
    interner: &Interner,
    rc: &ModuleRcPlan,
) -> Result<(zed_zir::StaticMemoryPlan, zed_verify::MemoryPlanCert), Box<dyn std::error::Error>> {
    let mem_plan = plan_static_memory(candidate, rc)?;
    let mp_cert = build_memory_plan_cert(candidate, interner, &mem_plan)?;
    Ok((mem_plan, mp_cert))
}

/// Independently verifies `mp_cert` against `candidate`, `rc`, and `mem_plan`
/// and requires `Grade::Proved`.
pub fn verify_ump_memory_plan_cert(
    candidate: &ZirModule,
    interner: &Interner,
    rc: &ModuleRcPlan,
    mem_plan: &zed_zir::StaticMemoryPlan,
    mp_cert: &zed_verify::MemoryPlanCert,
) -> Result<(), DriverError> {
    let mp_report = match verify_memory_plan_cert(candidate, interner, rc, mem_plan, mp_cert) {
        Ok(r) => r,
        Err(e) => {
            return Err(DriverError::Runtime(format!(
                "ump memory_plan_cert rejected: {e}"
            )));
        }
    };
    ensure_proved_grade(mp_report.grade)
}

/// Conservatively widens any `AliasClass::Unique` edge flagged as multi-use
/// (e.g. atom-passthrough reads after `apply_alias_facts`) to `AliasClass::Shared`.
fn downgrade_conflicting_unique_in_place(module: &mut ZirModule) {
    for vid in find_multi_use_unique_values(module) {
        let _ = module
            .edge_facts
            .get_mut(vid.0 as usize)
            .map(|ef| ef.alias = AliasClass::Shared);
    }
}

/// Canonicalizes every region's `nodes` slice into a valid topological order
/// (respecting both direct intra-region edges and nested control-region captures)
/// in `O(|R| + |N| + |E|)` time, skipping already-ordered regions with zero
/// graph allocations.
fn canonicalize_region_node_orders(module: &mut ZirModule) {
    let r_count = module.regions.len();
    if r_count == 0 {
        return;
    }
    let mut local_pos = vec![u32::MAX; module.nodes.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for (pos, &nid) in reg.nodes.iter().enumerate() {
            if let Some(slot) = local_pos.get_mut(nid.0 as usize) {
                *slot = u32::try_from(pos).unwrap_or(u32::MAX);
            }
        }
    }
    let capture_edges = collect_capture_edges(module, r_count);
    let mut updates: Vec<(RegionId, Vec<NodeId>)> = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        if let Some(sorted) = topo_sort_region_if_needed(
            module,
            rid,
            &reg.nodes,
            &capture_edges[rid.0 as usize],
            &local_pos,
        ) {
            updates.push((rid, sorted));
        }
    }
    for (rid, sorted) in updates {
        let _ = module.regions.get_mut(rid).map(|r| r.nodes = sorted);
    }
}

struct CaptureFrame {
    rid: RegionId,
    child_idx: usize,
    active_ctrl: bool,
}

fn collect_capture_edges(module: &ZirModule, r_count: usize) -> Vec<Vec<(NodeId, NodeId)>> {
    let mut child_links: Vec<Vec<(NodeId, RegionId)>> = vec![Vec::new(); r_count];
    let mut has_parent = vec![false; r_count];
    let mut tmp = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                tmp.clear();
                push_child_regions(module, node.kind, &mut tmp);
                for &child in &tmp {
                    let c_idx = child.0 as usize;
                    if c_idx < r_count {
                        child_links[rid.0 as usize].push((nid, child));
                        has_parent[c_idx] = true;
                    }
                }
            }
        }
    }
    let mut capture_edges: Vec<Vec<(NodeId, NodeId)>> = vec![Vec::new(); r_count];
    let mut active_owner = vec![u32::MAX; r_count];
    let mut visited = vec![false; r_count];
    let mut stack: Vec<CaptureFrame> = Vec::new();
    for root_idx in 0..r_count {
        if has_parent[root_idx] || visited[root_idx] {
            continue;
        }
        let root_rid = RegionId(u32::try_from(root_idx).unwrap_or(u32::MAX));
        visited[root_idx] = true;
        stack.push(CaptureFrame {
            rid: root_rid,
            child_idx: 0,
            active_ctrl: false,
        });
        while let Some(top) = stack.last_mut() {
            let r_idx = top.rid.0 as usize;
            if top.active_ctrl {
                active_owner[r_idx] = u32::MAX;
                top.active_ctrl = false;
            }
            if top.child_idx < child_links[r_idx].len() {
                let (ctrl_nid, child_rid) = child_links[r_idx][top.child_idx];
                top.child_idx += 1;
                let c_idx = child_rid.0 as usize;
                if visited[c_idx] {
                    continue;
                }
                visited[c_idx] = true;
                active_owner[r_idx] = ctrl_nid.0;
                top.active_ctrl = true;
                record_region_outer_uses(module, child_rid, &active_owner, &mut capture_edges);
                stack.push(CaptureFrame {
                    rid: child_rid,
                    child_idx: 0,
                    active_ctrl: false,
                });
            } else {
                stack.pop();
            }
        }
    }
    capture_edges
}

fn push_child_regions(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[])),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            if let Some(def) = default_arm {
                out.push(def);
            }
        }
        _ => {}
    }
}

fn record_region_outer_uses(
    module: &ZirModule,
    rid: RegionId,
    active_owner: &[u32],
    capture_edges: &mut [Vec<(NodeId, NodeId)>],
) {
    let Some(reg) = module.regions.get(rid) else {
        return;
    };
    for &nid in &reg.nodes {
        for &vid in module.node_inputs(nid).unwrap_or(&[]) {
            record_outer_val_edge(module, rid, vid, active_owner, capture_edges);
        }
    }
    for &vid in &reg.results {
        record_outer_val_edge(module, rid, vid, active_owner, capture_edges);
    }
}

fn record_outer_val_edge(
    module: &ZirModule,
    use_rid: RegionId,
    vid: ValueId,
    active_owner: &[u32],
    capture_edges: &mut [Vec<(NodeId, NodeId)>],
) {
    let Some(vdef) = module.values.get(vid) else {
        return;
    };
    if vdef.region == use_rid {
        return;
    }
    let ValueOrigin::NodeOutput { node: src_nid, .. } = vdef.origin else {
        return;
    };
    let def_idx = vdef.region.0 as usize;
    if let Some(&owner_raw) = active_owner.get(def_idx)
        && owner_raw != u32::MAX
    {
        capture_edges[def_idx].push((src_nid, NodeId(owner_raw)));
    }
}

fn topo_sort_region_if_needed(
    module: &ZirModule,
    rid: RegionId,
    nodes: &[NodeId],
    capture_edges: &[(NodeId, NodeId)],
    local_pos: &[u32],
) -> Option<Vec<NodeId>> {
    let n = nodes.len();
    if n <= 1 {
        return None;
    }
    let mut ordered = true;
    for_each_intra_edge(module, rid, nodes, capture_edges, local_pos, |src, dst| {
        ordered &= src < dst;
    });
    if ordered {
        return None;
    }
    let mut indeg = vec![0usize; n];
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    for_each_intra_edge(module, rid, nodes, capture_edges, local_pos, |src, dst| {
        succs[src].push(dst);
        indeg[dst] += 1;
    });
    let mut queue: VecDeque<usize> = indeg
        .iter()
        .enumerate()
        .filter_map(|(idx, &d)| (d == 0).then_some(idx))
        .collect();
    let mut sorted = Vec::with_capacity(n);
    while let Some(u) = queue.pop_front() {
        sorted.push(nodes[u]);
        for &v in &succs[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                queue.push_back(v);
            }
        }
    }
    (sorted.len() == n).then_some(sorted)
}

fn for_each_intra_edge(
    module: &ZirModule,
    rid: RegionId,
    nodes: &[NodeId],
    capture_edges: &[(NodeId, NodeId)],
    local_pos: &[u32],
    mut f: impl FnMut(usize, usize),
) {
    for (dst_pos, &nid) in nodes.iter().enumerate() {
        for &vid in module.node_inputs(nid).unwrap_or(&[]) {
            if let Some(vdef) = module.values.get(vid)
                && vdef.region == rid
                && let ValueOrigin::NodeOutput { node: src_nid, .. } = vdef.origin
                && let Some(&src_raw) = local_pos.get(src_nid.0 as usize)
                && src_raw != u32::MAX
                && (src_raw as usize) != dst_pos
            {
                f(src_raw as usize, dst_pos);
            }
        }
    }
    for &(src_nid, dst_nid) in capture_edges {
        if let (Some(&s), Some(&d)) = (
            local_pos.get(src_nid.0 as usize),
            local_pos.get(dst_nid.0 as usize),
        ) && s != u32::MAX
            && d != u32::MAX
            && s != d
        {
            f(s as usize, d as usize);
        }
    }
}

/// Assigns unique `SymId` names to private RC-specialized duplicate clones and mirrors
/// matching 1-member `TerminationCert`s / caller `external_callees` in `rec_effects`.
pub(crate) fn disambiguate_rc_spec_clones_for_ddg(
    module: &mut ZirModule,
    rec_effects: &mut zed_stage::RecEffectsTable,
    interner: &mut Interner,
) {
    let renamed = rename_duplicate_rc_spec_clones(module, interner);
    if !renamed.is_empty() && !rec_effects.sccs.is_empty() {
        mirror_rc_spec_termination_certs(rec_effects, &renamed);
    }
}

fn rename_duplicate_rc_spec_clones(
    module: &mut ZirModule,
    interner: &mut Interner,
) -> Vec<(String, String)> {
    let (mut first, mut renamed, entry) =
        (zed_hash::FastHashMap::default(), Vec::new(), module.entry);
    for (fid, func) in module.funcs.iter_enumerated_mut() {
        let Some(base) = first.get(&func.name).cloned() else {
            if let Some(nm) = interner.resolve(func.name) {
                first.insert(func.name, nm.to_owned());
            }
            continue;
        };
        if func.exported || entry == Some(fid) {
            continue;
        }
        let mut cand = format!("{base}__rc_spec_{}", fid.0);
        for s in 1u32.. {
            if interner.get(&cand).is_none() {
                break;
            }
            cand = format!("{base}__rc_spec_{}_{s}", fid.0);
        }
        func.name = interner.intern(&cand);
        renamed.push((base, cand));
    }
    renamed
}

fn mirror_rc_spec_termination_certs(
    rec_effects: &mut zed_stage::RecEffectsTable,
    renamed: &[(String, String)],
) {
    let mut next_scc = rec_effects.sccs.iter().fold(0, |a, s| a.max(s.scc_id + 1));
    for (base_name, spec_name) in renamed {
        let pos = rec_effects.sccs.iter().position(|s| {
            s.cert
                .as_ref()
                .is_some_and(|c| c.scc.members.len() == 1 && c.scc.members[0].name == *base_name)
        });
        if let Some(pos) = pos
            && let Some(tc) = rec_effects.sccs[pos].cert.as_ref()
        {
            let mut scc = tc.scc.clone();
            (scc.scc_id, scc.members[0].name) = (next_scc, spec_name.clone());
            let mut cloned = rec_effects.sccs[pos].clone();
            (cloned.scc_id, cloned.cert) = (next_scc, Some(zed_verify::TerminationCert::new(scc)));
            rec_effects.sccs.insert(pos + 1, cloned);
            next_scc += 1;
        }
    }
    for scc_rec in &mut rec_effects.sccs {
        let Some(mut scc) = scc_rec.cert.as_ref().map(|tc| tc.scc.clone()) else {
            continue;
        };
        let mut changed = false;
        for m in &mut scc.members {
            for (base, spec) in renamed {
                if let Some(mut c) = m.external_callees.iter().find(|e| e.name == *base).cloned()
                    && !m.external_callees.iter().any(|e| e.name == *spec)
                {
                    c.name = spec.clone();
                    m.external_callees.push(c);
                    changed = true;
                }
            }
        }
        if changed {
            scc_rec.cert = Some(zed_verify::TerminationCert::new(scc));
        }
    }
}

#[cfg(test)]
#[path = "ump_rc_spec_pass_tests.rs"]
mod tests;
