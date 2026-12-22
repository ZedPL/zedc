//! Pure scalar sub-DAG e-graph saturation, independent `Grade::Proved`
//! certificate replay, and in-place splicing inside `Theta` loop bodies and
//! `Gamma` branch regions for [`super::egraph_pass`].

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicUsize, Ordering};

use zed_intern::Interner;
use zed_opt::egraph::cert::{emit_egraph_cert_for_extracted, rules_to_verified_custom};
use zed_opt::egraph::zir_bridge::{
    PureSubdag, SubdagConfig, SubdagReplacement, ZirBridgeError, collect_nested_regions,
    emit_extracted_to_zir_module, extract_pure_subdags_in_region, lower_pure_subdag_to_egraph,
    splice_extracted_subdags_into_module,
};
use zed_opt::egraph::{
    BackoffScheduler, CompiledRules, EGraph, EGraphRewriteRule, ExtractedDag, ExtractedNode,
    ProofLawFlag, distributive_rule, standard_algebraic_rules,
};
use zed_span::Span;
use zed_verify::egraph_verify::{CertLawFlags, CertSort, VerifyPolicy};
use zed_zir::{FuncId, NodeKind, PrimOp, Region, ZirModule, ZirType, validate_module};

use super::egraph_pass::{
    EGraphCertEntry, EGraphPassConfig, check_egraph_cert_with_policy, egraph_err, egraph_err_val,
    is_skippable_egraph_err, saturate_and_extract_compiled,
};
use crate::DriverError;

fn egraph_thread_count() -> usize {
    if let Ok(raw) = std::env::var("ZED_CODEGEN_THREADS")
        && let Ok(n) = raw.trim().parse::<usize>()
    {
        return n.max(1);
    }
    std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
}

/// Evaluates `f` over `items` across CPU cores with lock-free work-stealing and
/// returns outputs in exact `0..items.len()` deterministic order.
pub(super) fn run_parallel_ordered<T, R, F>(items: &[T], f: F) -> Result<Vec<R>, DriverError>
where
    T: Sync,
    R: Send,
    F: Fn(&T) -> Result<R, DriverError> + Sync,
{
    let n = items.len();
    let threads = egraph_thread_count();
    if n < 8 || threads <= 1 {
        let mut out = Vec::with_capacity(n);
        for item in items {
            out.push(f(item)?);
        }
        return Ok(out);
    }
    let workers = threads.min(n);
    let next = AtomicUsize::new(0);
    let batches: Vec<Vec<(usize, Result<R, DriverError>)>> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                let next_ref = &next;
                let f_ref = &f;
                s.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                        if idx >= n {
                            break;
                        }
                        local.push((idx, f_ref(&items[idx])));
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
    let mut ordered: Vec<Option<Result<R, DriverError>>> = (0..n).map(|_| None).collect();
    for batch in batches {
        for (idx, res) in batch {
            ordered[idx] = Some(res);
        }
    }
    let mut out = Vec::with_capacity(n);
    for slot in ordered {
        let res = slot
            .ok_or_else(|| DriverError::Runtime("parallel e-graph worker panicked".to_owned()))?;
        out.push(res?);
    }
    Ok(out)
}

/// Mutable accumulators updated by [`run_subdag_pass`].
pub(super) struct SubdagAccum<'a> {
    pub(super) funcs: &'a mut usize,
    pub(super) merges: &'a mut usize,
    pub(super) replaced_funcs: &'a mut usize,
    pub(super) newton_sccs: &'a mut usize,
    pub(super) certs: &'a mut Vec<EGraphCertEntry>,
}

struct PendingSubdag {
    subdag: PureSubdag,
    extracted: ExtractedDag,
    span: Span,
}

#[cfg(test)]
pub(super) fn run_subdag_pass(
    module: &ZirModule,
    candidates: &[(FuncId, bool)],
    cfg: &EGraphPassConfig,
    interner: &Interner,
    acc: &mut SubdagAccum<'_>,
) -> Result<Option<ZirModule>, DriverError> {
    let (rules, sched) = build_egraph_rules_and_sched(cfg)?;
    let compiled = sched.compile_rules(&rules).map_err(egraph_err_val)?;
    run_subdag_pass_compiled(
        module, candidates, cfg, interner, &rules, sched, &compiled, acc,
    )
}

/// Runs bounded pure scalar sub-DAG e-graph convergence over `candidates`
/// (functions containing `Theta`/`Gamma` or non-flat ops skipped by whole-func
/// lowering) in parallel and splices all independently verified improvements
/// into `module` in exact deterministic candidate order.
#[expect(
    clippy::too_many_arguments,
    reason = "shares precompiled e-graph rules across workers"
)]
pub(super) fn run_subdag_pass_compiled(
    module: &ZirModule,
    candidates: &[(FuncId, bool)],
    cfg: &EGraphPassConfig,
    interner: &Interner,
    rules: &[EGraphRewriteRule],
    sched: BackoffScheduler,
    compiled: &CompiledRules<'_>,
    acc: &mut SubdagAccum<'_>,
) -> Result<Option<ZirModule>, DriverError> {
    if candidates.is_empty() {
        return Ok(None);
    }
    let sd_cfg = SubdagConfig::default();
    let per_cand = run_parallel_ordered(candidates, |&(fid, is_cryptosafe)| {
        let Some(fdef) = module.funcs.get(fid) else {
            return Ok(Vec::new());
        };
        let regions = collect_nested_regions(module, fdef.body, sd_cfg.max_regions_per_func);
        let mut items: Vec<(EGraphCertEntry, PendingSubdag)> = Vec::new();
        for rid in regions {
            let subdags = extract_pure_subdags_in_region(module, rid, sd_cfg);
            for sd in subdags {
                let Some((entry, extracted)) = converge_one_subdag(
                    module,
                    fid,
                    fdef.name,
                    is_cryptosafe,
                    &sd,
                    cfg,
                    interner,
                    rules,
                    sched,
                    compiled,
                )?
                else {
                    continue;
                };
                items.push((
                    entry,
                    PendingSubdag {
                        subdag: sd,
                        extracted,
                        span: fdef.span,
                    },
                ));
            }
        }
        Ok(items)
    })?;
    let mut pending: Vec<PendingSubdag> = Vec::new();
    let mut touched_funcs = 0usize;
    for items in per_cand {
        if items.is_empty() {
            continue;
        }
        *acc.funcs += 1;
        touched_funcs += 1;
        for (entry, pend) in items {
            *acc.merges += entry.rule_merges;
            *acc.newton_sccs += entry.newton_sccs;
            acc.certs.push(entry);
            pending.push(pend);
        }
    }

    if pending.is_empty() {
        return Ok(None);
    }
    let repls: Vec<SubdagReplacement<'_>> = pending
        .iter()
        .map(|p| SubdagReplacement {
            region: p.subdag.region,
            root_node: p.subdag.root_node,
            root_value: p.subdag.root_value,
            root_type: p.subdag.root_type.clone(),
            var_values: p.subdag.var_values.clone(),
            var_types: p.subdag.var_types.clone(),
            extracted: &p.extracted,
            span: p.span,
        })
        .collect();
    let spliced =
        splice_extracted_subdags_into_module(module, &repls, interner).map_err(egraph_err_val)?;
    validate_module(&spliced).map_err(egraph_err_val)?;
    *acc.replaced_funcs += touched_funcs;
    Ok(Some(spliced))
}

fn skip_or_egraph_err(
    err: ZirBridgeError,
) -> Result<Option<(EGraphCertEntry, ExtractedDag)>, DriverError> {
    if is_skippable_egraph_err(&err) {
        Ok(None)
    } else {
        Err(egraph_err(&err))
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "shares precompiled e-graph rules across workers"
)]
fn converge_one_subdag(
    module: &ZirModule,
    fid: FuncId,
    fn_name: zed_intern::SymId,
    is_cryptosafe: bool,
    sd: &PureSubdag,
    cfg: &EGraphPassConfig,
    interner: &Interner,
    rules: &[EGraphRewriteRule],
    sched: BackoffScheduler,
    compiled: &CompiledRules<'_>,
) -> Result<Option<(EGraphCertEntry, ExtractedDag)>, DriverError> {
    let mut eg = EGraph::with_capacity(sd.node_ids.len() * 4 + 16, cfg.converge.limits)
        .map_err(egraph_err_val)?;
    let root = match lower_pure_subdag_to_egraph(module, sd, &mut eg, is_cryptosafe) {
        Ok(r) => r,
        Err(err) => return skip_or_egraph_err(err),
    };
    if let Err(err) = eg.rebuild() {
        return skip_or_egraph_err(ZirBridgeError::EGraph(err));
    }

    let result_is_float = matches!(sd.root_type, ZirType::F64 | ZirType::F32);
    let sat = saturate_and_extract_compiled(&mut eg, root, result_is_float, cfg, sched, compiled)?;
    let extracted_ops: usize = sat
        .extracted
        .nodes
        .iter()
        .map(|n| match n {
            ExtractedNode::Var(_) => 0,
            ExtractedNode::AcMulti(_, leaves) => leaves.len().saturating_sub(1),
            _ => 1,
        })
        .sum();
    let improved = extracted_ops < sd.node_ids.len();
    if !improved {
        return Ok(None);
    }

    let secret_vars: Vec<u32> = if is_cryptosafe {
        (0..sd.var_values.len())
            .filter_map(|i| u32::try_from(i).ok())
            .collect()
    } else {
        Vec::new()
    };
    let (cert_cfg, policy) = build_cert_and_policy(cfg, &sd.var_types, &secret_vars);
    let cert = emit_egraph_cert_for_extracted(&eg, root, &sat.extracted, rules, &cert_cfg)
        .map_err(egraph_err_val)?;
    let verify_report = check_egraph_cert_with_policy(&cert, &policy)?;
    let (_canon_mod, canonical_digest) = emit_extracted_to_zir_module(
        &sat.extracted,
        fn_name,
        &sd.var_types,
        &sd.root_type,
        interner,
    )
    .map_err(egraph_err_val)?;

    let entry = EGraphCertEntry {
        func_id: fid,
        func_name: interner.resolve_or_empty(fn_name).to_owned(),
        is_cryptosafe,
        rule_merges: sat.saturation.rule_merges,
        total_merges: sat.saturation.total_merges,
        newton_sccs: sat.newton_sccs,
        root_tree_cost: sat.extracted.total_tree_cost,
        root_dag_cost: sat.extracted.total_dag_cost,
        canonical_digest,
        cert,
        verify_report,
    };
    Ok(Some((entry, sat.extracted)))
}

pub(super) fn build_egraph_rules_and_sched(
    cfg: &EGraphPassConfig,
) -> Result<(Vec<EGraphRewriteRule>, BackoffScheduler), DriverError> {
    let mut rules = standard_algebraic_rules();
    if cfg.converge.include_distributive {
        rules.push(distributive_rule());
    }
    rules.extend(cfg.converge.extra_rules.iter().cloned());
    let mut sched_cfg = cfg.converge.scheduler;
    sched_cfg.active_flags = sched_cfg.active_flags.without(ProofLawFlag::ApproxOrReals);
    let sched = BackoffScheduler::new(sched_cfg).map_err(egraph_err_val)?;
    Ok((rules, sched))
}

pub(super) fn build_cert_and_policy(
    cfg: &EGraphPassConfig,
    param_types: &[ZirType],
    secret_params: &[u32],
) -> (zed_opt::egraph::cert::CertEmitConfig, VerifyPolicy) {
    let mut cert_cfg = cfg.converge.cert.clone();
    let clean_bits = cert_cfg.active_flags.bits() & !CertLawFlags::APPROX_OR_REALS_BIT;
    cert_cfg.active_flags =
        CertLawFlags::from_bits(clean_bits).unwrap_or(CertLawFlags::EXACT_DEFAULT);
    if cfg.converge.include_distributive {
        cert_cfg.active_flags = cert_cfg
            .active_flags
            .with_bits(CertLawFlags::DISTRIBUTIVE_BIT);
    }
    cert_cfg.extra_secret_vars.extend_from_slice(secret_params);
    cert_cfg.extra_secret_vars.sort_unstable();
    cert_cfg.extra_secret_vars.dedup();
    if cert_cfg.var_sorts.is_empty() {
        cert_cfg.var_sorts = derive_var_sorts(param_types);
    }
    let mut policy = VerifyPolicy::strict_default()
        .with_secret_vars(cert_cfg.extra_secret_vars.clone())
        .with_var_sorts(cert_cfg.var_sorts.clone());
    if cfg.converge.include_distributive {
        policy = policy.allow_distributive();
    }
    if !cfg.converge.extra_rules.is_empty() {
        policy = policy.with_custom_rules(rules_to_verified_custom(&cfg.converge.extra_rules));
    }
    (cert_cfg, policy)
}

pub(super) fn derive_var_sorts(param_types: &[ZirType]) -> Vec<(u32, CertSort)> {
    param_types
        .iter()
        .enumerate()
        .filter_map(|(i, ty)| {
            let s = match ty {
                ZirType::Int => CertSort::Int,
                ZirType::Rat => CertSort::Rat,
                ZirType::F64 => CertSort::F64,
                ZirType::F32 => CertSort::F32,
                ZirType::Bool => CertSort::Bool,
                _ => return None,
            };
            u32::try_from(i).ok().map(|v| (v, s))
        })
        .collect()
}

pub(super) fn region_has_ac_op(module: &ZirModule, region: &Region) -> bool {
    use PrimOp::{Add, And, BitAnd, BitOr, BitXor, Mul, Or};
    region.nodes.iter().any(|&nid| {
        module.nodes.get(nid).is_some_and(|n| {
            matches!(
                n.kind,
                NodeKind::Prim(Add | Mul | BitAnd | BitOr | BitXor | And | Or)
            )
        })
    })
}

#[cfg(test)]
#[path = "egraph_subdag_tests.rs"]
mod tests;
