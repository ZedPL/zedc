//! UMP-8B: Multi-Stage Allocation-Less Push-Automaton Codec Fusion (`Law M6`).
//!
//! Composes multi-stage codec and structured-data pipelines:
//! `raw: Bytes -> Stage 1 (1-to-N) -> Stage 2 (N-to-1 / RecordMake) -> Stage 3 (where/map) -> Sink`
//! iteratively into ONE single allocation-less `Theta` loop with `0 B` intermediate
//! buffer allocations, then hands off structured `RecordMake`/`RecordGet` sites to
//! [`crate::loop_record_sroa::sroa_loop_records_validated`] so every record field
//! scalarizes into SSA registers.

#![forbid(unsafe_code)]

pub mod cert;
mod clone;
mod emit;
pub(crate) mod fold_norm;
mod fuse_pair;
pub mod graph;
mod inline_stage;
mod scan;
mod scan_real;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_cov;
#[cfg(test)]
mod tests_cov_extra;
#[cfg(test)]
mod tests_cycle_guard;
#[cfg(test)]
mod tests_multistage;
#[cfg(test)]
mod tests_real;
#[cfg(test)]
mod tests_real_cov;
#[cfg(test)]
mod tests_real_extra;
mod unroll_undo;

use thiserror::Error;
use zed_ds::Id;
use zed_intern::Interner;
use zed_zir::{FuncId, ZirError, ZirModule, alpha_hash_module, validate_module};

use crate::codec_fuse::cert::build_codec_fuse_cert;
pub use crate::codec_fuse::cert::{
    CarrierKind, CodecFuseCert, CodecFuseCertError, CodecStageSummary, StageRole,
    compute_codec_fuse_cert_digest, verify_codec_fuse_cert,
};
use crate::codec_fuse::fold_norm::normalize_array_fold_concat_cand;
use crate::codec_fuse::fuse_pair::fuse_producer_consumer;
pub use crate::codec_fuse::graph::RejectReason;
use crate::codec_fuse::graph::scan_region_stage_graph;
use crate::codec_fuse::inline_stage::{LeafStageSummary, try_fuse_direct_callee_producer};
use crate::codec_fuse::scan_real::collect_else_atom_sequence;
use crate::codec_fuse::unroll_undo::{
    reconcile_unrolled_else_atoms, try_collapse_unrolled_func_candidate,
};
use crate::loop_record_sroa::sroa_loop_records_validated;
use crate::wave_o8_util::compute_region_preorder_and_crypto;

/// Default maximum fixed-point composition rounds per function.
pub const DEFAULT_MAX_ROUNDS: usize = 16;

/// Configuration for [`fuse_codec_pipelines`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodecFuseConfig {
    /// Master enable switch.
    pub enabled: bool,
    /// Maximum fixed-point fusion rounds per region.
    pub max_rounds: usize,
    /// When `true`, run `loop_record_sroa` after fusion to scalarize direct `RecordMake`s.
    pub run_sroa_handoff: bool,
    /// When `true`, emit and independently verify a framed [`CodecFuseCert`].
    pub certify: bool,
}

impl CodecFuseConfig {
    /// Standard release-mode configuration with SROA handoff and certification enabled.
    #[must_use]
    pub const fn release() -> Self {
        Self {
            enabled: true,
            max_rounds: DEFAULT_MAX_ROUNDS,
            run_sroa_handoff: true,
            certify: true,
        }
    }

    /// Disabled configuration (no-op pass).
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            max_rounds: 0,
            run_sroa_handoff: false,
            certify: false,
        }
    }
}

impl Default for CodecFuseConfig {
    fn default() -> Self {
        Self::release()
    }
}

/// Summary counters and diagnostics produced by [`fuse_codec_pipelines`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CodecFuseReport {
    /// Number of pairwise stage fusions performed across all fixed-point rounds.
    pub stages_fused: usize,
    /// Number of non-escaping intermediate buffers eliminated.
    pub buffers_eliminated: usize,
    /// Number of producer emit sites rewritten into inline consumer transitions.
    pub emit_sites_rewritten: usize,
    /// Number of `RecordMake` allocations eliminated by post-fusion SROA handoff.
    pub sroa_records_eliminated: usize,
    /// Number of `RecordGet` projections folded by post-fusion SROA handoff.
    pub sroa_gets_folded: usize,
    /// Fail-closed rejection reasons recorded for non-fusible candidate stages.
    pub rejections: Vec<RejectReason>,
}

impl CodecFuseReport {
    /// Returns `true` iff at least one stage pair was fused.
    #[must_use]
    pub const fn changed(&self) -> bool {
        self.stages_fused > 0
    }
}

/// Complete outcome of [`fuse_codec_pipelines`], including optional [`CodecFuseCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodecFuseResult {
    /// Quantitative fusion statistics and fail-closed rejection diagnostics.
    pub report: CodecFuseReport,
    /// Framed BLAKE3 certificate emitted when `config.certify` is `true` and fusion fired.
    pub cert: Option<CodecFuseCert>,
}

/// Errors returned by [`fuse_codec_pipelines`].
#[derive(Debug, Error)]
pub enum CodecFuseError {
    /// Input or output ZIR failed structural validation or α-hashing.
    #[error("zir error in codec fusion: {0}")]
    Zir(#[from] ZirError),
    /// Independent certificate verification failed.
    #[error("codec-fuse certificate verification failed: {0}")]
    Cert(#[from] CodecFuseCertError),
}

/// Runs iterative multi-stage push-automaton codec fusion (`Law M6`) across `module`.
///
/// # Errors
/// Returns [`CodecFuseError`] if `module` fails ZIR validation before or after
/// rewriting, or if certificate self-verification fails.
pub fn fuse_codec_pipelines(
    module: &mut ZirModule,
    interner: &Interner,
    config: &CodecFuseConfig,
) -> Result<CodecFuseResult, CodecFuseError> {
    if !config.enabled || config.max_rounds == 0 {
        return Ok(CodecFuseResult {
            report: CodecFuseReport::default(),
            cert: None,
        });
    }
    validate_module(module)?;
    let mut before_mod: Option<ZirModule> = None;

    let mut report = CodecFuseReport::default();
    let mut cert_stages: Vec<CodecStageSummary> = Vec::new();
    let mut region_to_func = map_regions_to_funcs(module);

    for _round in 0..config.max_rounds {
        if !run_codec_fuse_round(
            module,
            config.certify,
            &mut before_mod,
            &mut region_to_func,
            &mut report,
            &mut cert_stages,
        ) {
            break;
        }
    }

    if report.changed() {
        if config.run_sroa_handoff {
            let sroa = sroa_loop_records_validated(module);
            report.sroa_records_eliminated = sroa.record_makes_eliminated;
            report.sroa_gets_folded = sroa.record_gets_folded;
        }
        validate_module(module)?;
    }

    let cert = if let Some(before_mod) = before_mod
        && !cert_stages.is_empty()
    {
        let before_digest = alpha_hash_module(&before_mod, interner)?;
        let after_digest = alpha_hash_module(module, interner)?;
        let c = build_codec_fuse_cert(
            before_digest,
            after_digest,
            cert_stages,
            report.sroa_records_eliminated as u32,
        );
        verify_codec_fuse_cert(&before_mod, module, interner, &c)?;
        Some(c)
    } else {
        None
    };

    Ok(CodecFuseResult { report, cert })
}

fn commit_cand(
    module: &mut ZirModule,
    cand: ZirModule,
    capture_before: bool,
    before_mod: &mut Option<ZirModule>,
) {
    if capture_before && before_mod.is_none() {
        *before_mod = Some(std::mem::replace(module, cand));
    } else {
        *module = cand;
    }
}

fn run_codec_fuse_round(
    module: &mut ZirModule,
    capture_before: bool,
    before_mod: &mut Option<ZirModule>,
    region_to_func: &mut Vec<FuncId>,
    report: &mut CodecFuseReport,
    cert_stages: &mut Vec<CodecStageSummary>,
) -> bool {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let leaf_summary = LeafStageSummary::build(module);
    for &rid in &preorder {
        let is_crypto = in_crypto.get(rid.index()).copied().unwrap_or(false);
        let func = region_to_func
            .get(rid.index())
            .copied()
            .unwrap_or(FuncId(0));
        if let Some((cand, carrier, emits)) =
            normalize_array_fold_concat_cand(module, rid, is_crypto)
        {
            commit_cand(module, cand, capture_before, before_mod);
            report.stages_fused += 1;
            report.buffers_eliminated += 1;
            report.emit_sites_rewritten += emits as usize;
            cert_stages.push(CodecStageSummary {
                func,
                producer_role: StageRole::Producer1ToN,
                consumer_role: StageRole::TerminalSink,
                carrier,
                emit_sites_rewritten: emits,
                carried_state_slots: 1,
                has_early_stop: false,
            });
            return true;
        }
        let sg = scan_region_stage_graph(module, rid, is_crypto);
        for r in sg.rejections {
            if !report.rejections.contains(&r) {
                report.rejections.push(r);
            }
        }
        if let Some((prod, cons)) = sg.next_pair
            && let Some(fbody) = module.funcs.get(func).map(|f| f.body)
        {
            let pre_else = collect_else_atom_sequence(module, fbody);
            let mut cand = module.clone();
            if fuse_producer_consumer(&mut cand, rid, &prod, &cons).is_some()
                && reconcile_unrolled_else_atoms(&mut cand, fbody, &pre_else)
                && validate_module(&cand).is_ok()
            {
                commit_cand(module, cand, capture_before, before_mod);
                report.stages_fused += 1;
                report.buffers_eliminated += 1;
                report.emit_sites_rewritten += prod.emit_sites as usize;
                cert_stages.push(CodecStageSummary {
                    func,
                    producer_role: prod.role,
                    consumer_role: cons.role,
                    carrier: prod.carrier,
                    emit_sites_rewritten: prod.emit_sites,
                    carried_state_slots: cons.state_slots.len() as u32,
                    has_early_stop: cons.early_stop_pred.is_some(),
                });
                return true;
            }
        }
        if let Some((cand, summary)) =
            try_fuse_direct_callee_producer(module, rid, func, is_crypto, &leaf_summary)
        {
            commit_cand(module, cand, capture_before, before_mod);
            report.stages_fused += 1;
            report.buffers_eliminated += 1;
            report.emit_sites_rewritten += summary.emit_sites_rewritten as usize;
            cert_stages.push(summary);
            *region_to_func = map_regions_to_funcs(module);
            return true;
        }
    }
    if try_collapse_unrolled_intra(
        module,
        capture_before,
        before_mod,
        &in_crypto,
        report,
        cert_stages,
    ) {
        *region_to_func = map_regions_to_funcs(module);
        return true;
    }
    false
}

fn map_regions_to_funcs(module: &ZirModule) -> Vec<FuncId> {
    let mut owners = vec![FuncId(0); module.regions.len()];
    let mut stack = Vec::new();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        stack.push((fdef.body, false));
        while let Some((rid, _)) = stack.pop() {
            for slot in owners.get_mut(rid.index()).as_mut_slice() {
                **slot = fid;
            }
            for reg in module.regions.get(rid).as_slice() {
                for &nid in &reg.nodes {
                    for n in module.nodes.get(nid).as_slice() {
                        crate::wave_o8_util::push_child_regions(module, n.kind, false, &mut stack);
                    }
                }
            }
        }
    }
    owners
}

fn try_collapse_unrolled_intra(
    module: &mut ZirModule,
    capture_before: bool,
    before_mod: &mut Option<ZirModule>,
    in_crypto: &[bool],
    report: &mut CodecFuseReport,
    cert_stages: &mut Vec<CodecStageSummary>,
) -> bool {
    let fids: Vec<FuncId> = (0..module.funcs.len()).map(|i| FuncId(i as u32)).collect();
    for fid in fids {
        let Some(fbody) = module.funcs.get(fid).map(|f| f.body) else {
            continue;
        };
        if module.is_cryptosafe_func(fid) || in_crypto.get(fbody.index()).copied().unwrap_or(false)
        {
            continue;
        }
        let Some(mut cand) = try_collapse_unrolled_func_candidate(module, fid) else {
            continue;
        };
        let pre_else = collect_else_atom_sequence(module, fbody);
        let Some(cbody) = cand.funcs.get(fid).map(|f| f.body) else {
            continue;
        };
        if let Some((mut cand2, carrier, emits)) =
            normalize_array_fold_concat_cand(&cand, cbody, false)
            && reconcile_unrolled_else_atoms(&mut cand2, cbody, &pre_else)
            && validate_module(&cand2).is_ok()
        {
            commit_cand(module, cand2, capture_before, before_mod);
            report.stages_fused += 1;
            report.buffers_eliminated += 1;
            report.emit_sites_rewritten += emits as usize;
            cert_stages.push(CodecStageSummary {
                func: fid,
                producer_role: StageRole::Producer1ToN,
                consumer_role: StageRole::TerminalSink,
                carrier,
                emit_sites_rewritten: emits,
                carried_state_slots: 1,
                has_early_stop: false,
            });
            return true;
        }
        let sg = scan_region_stage_graph(&cand, cbody, false);
        if let Some((prod, cons)) = sg.next_pair
            && fuse_producer_consumer(&mut cand, cbody, &prod, &cons).is_some()
            && reconcile_unrolled_else_atoms(&mut cand, cbody, &pre_else)
            && validate_module(&cand).is_ok()
        {
            commit_cand(module, cand, capture_before, before_mod);
            report.stages_fused += 1;
            report.buffers_eliminated += 1;
            report.emit_sites_rewritten += prod.emit_sites as usize;
            cert_stages.push(CodecStageSummary {
                func: fid,
                producer_role: prod.role,
                consumer_role: cons.role,
                carrier: prod.carrier,
                emit_sites_rewritten: prod.emit_sites,
                carried_state_slots: cons.state_slots.len() as u32,
                has_early_stop: cons.early_stop_pred.is_some(),
            });
            return true;
        }
    }
    false
}
