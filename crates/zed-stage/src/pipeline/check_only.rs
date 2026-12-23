//! Memory-lean `zedc check` staging entry point that runs full frontend
//! checking, `Check <-> PE`, contracts, taint, theories, and `::residual`
//! auditing, then skips ZIR elaboration, `ResidualZir`, specialization,
//! `spec_dedup`, BTA, and `mix` whenever no ZIR-only check can fire.

#![forbid(unsafe_code)]

use zed_check::TypedUnit;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefKind, Resolution, ResolvedUnit};
use zed_syntax::ParseOutput;
use zed_syntax::ast::{Expr, ExprId};

use super::{InterleavedDagOut, InterleavedExecutor, PostCheckHook, compile_parsed_unit_core};
use crate::{StageError, StageLimits, StagedUnit};

/// Post-check staging mode controlling ZIR elaboration and `mix` settlement.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum StagePostCheckMode {
    Full,
    KernelCover,
    CheckOnly,
}

pub(super) fn finalize_interleaved_post_checks(
    exec: &mut InterleavedExecutor<'_>,
    parsed: &ParseOutput,
    fuel_exhaust_sym: SymId,
    metrics: crate::pe_barrier::ScheduleMetrics,
) -> InterleavedDagOut {
    zed_check::typed_holes::finalize_unrecorded_type_holes(
        exec.env,
        &exec.inputs,
        &parsed.top_decls,
    );
    zed_check::run_unit_post_checks(exec.env, &exec.inputs, &parsed.top_decls, fuel_exhaust_sym);
    zed_check::block_check::finalize_staged_unit_uniform_blocks(
        exec.env,
        &exec.inputs,
        &parsed.top_decls,
    );
    InterleavedDagOut {
        metrics,
        known: std::mem::take(&mut exec.known),
        pruned_if_arms: std::mem::take(&mut exec.pruned_if_arms),
        pruned_dead_exprs: std::mem::take(&mut exec.pruned_dead_exprs),
        pe_cache_hits: exec.pe_cache.hits,
        pe_cache_misses: exec.pe_cache.misses,
    }
}

/// Runs full `Check <-> PE`, `::residual` auditing, contracts, taint, and
/// `post_check_hook`, skipping ZIR elaboration, residual folding, specialization,
/// `spec_dedup`, BTA, and `mix` whenever [`check_mode_requires_zir`] proves no
/// ZIR-only diagnostic or error can fire (falling back to full settlement
/// automatically otherwise).
#[expect(
    clippy::too_many_arguments,
    reason = "check-only compilation driver accepts file, source, intrinsic/taint configs, interner, limits, mode, and post-check hook"
)]
pub fn compile_unit_for_check(
    file: zed_span::FileId,
    source: &str,
    intrinsic_cfg: zed_check::IntrinsicCheckConfig,
    interner: &mut Interner,
    limits: StageLimits,
    mode: zed_syntax::SyntaxMode,
    taint_cfg: Option<&zed_check::taint::TaintConfig>,
    post_check_hook: PostCheckHook<'_>,
) -> Result<StagedUnit, StageError> {
    let prof = zed_ds::PhaseProfiler::from_env();
    let start = intrinsic_cfg.trusted_prelude_start;
    let parsed = {
        let _g = prof.phase("stage.parse_linked");
        zed_syntax::parse_module_with_prelude(file, source, interner, mode, start)
    };
    let resolved = {
        let _g = prof.phase("stage.resolve_linked");
        let prelude = zed_check::standard_prelude_with_collections(interner);
        zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude)
    };
    compile_parsed_unit_core(
        parsed,
        resolved,
        Some(source),
        (intrinsic_cfg, limits, true, StagePostCheckMode::CheckOnly),
        interner,
        Some(post_check_hook),
        taint_cfg,
    )
}

/// Returns `true` iff `post_mode` is [`StagePostCheckMode::CheckOnly`] and
/// post-check ZIR elaboration / BTA / `mix` settlement can be skipped without
/// altering any diagnostic or error.
pub(super) fn should_skip_post_check(
    post_mode: StagePostCheckMode,
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    refused_cycles: &[crate::CycleWitness],
    interner: &Interner,
) -> bool {
    if post_mode != StagePostCheckMode::CheckOnly {
        return false;
    }
    let has_errors = !parsed.errors.is_empty()
        || !resolved.errors.is_empty()
        || typed.has_errors()
        || !refused_cycles.is_empty();
    has_errors || !check_mode_requires_zir(parsed, resolved, typed, interner)
}

/// Fail-closed `O(|AST|)` predicate returning `true` iff `zedc check` must
/// elaborate ZIR and run post-check settlement to preserve 100% identical
/// diagnostics and errors.
fn check_mode_requires_zir(
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> bool {
    if typed.theories.is_some()
        || zed_check::elab::verify::typed_unit_has_ad_calls(typed)
        || typed
            .termination_table()
            .verdicts
            .values()
            .any(|v| v.is_total_annotated || v.is_preallocated)
        || zed_check::elab::verify::unit_has_must_consume_decls(
            &parsed.arena,
            &parsed.top_decls,
            interner,
        )
    {
        return true;
    }
    let hint_syms: [Option<SymId>; 7] = [
        interner.get("cost"),
        interner.get("costWithMultipliers"),
        interner.get("depth"),
        interner.get("depthWithMultipliers"),
        interner.get("plan"),
        interner.get("zir"),
        interner.get("residual"),
    ];
    let has_hint = hint_syms.iter().any(Option::is_some);
    let store_begin = interner.get("storeBegin");
    let stdio_syms: [Option<SymId>; 5] = [
        interner.get("print"),
        interner.get("println"),
        interner.get("eprint"),
        interner.get("eprintln"),
        store_begin,
    ];
    let has_stdio = stdio_syms.iter().any(Option::is_some);
    if !has_hint && !has_stdio {
        return false;
    }
    for raw in 0..parsed.arena.expr_count() {
        let eid = ExprId(raw as u32);
        match parsed.arena.expr(eid) {
            Some(Expr::ReadFacet { facet, .. })
                if has_hint && hint_syms.contains(&Some(*facet)) =>
            {
                return true;
            }
            Some(Expr::Name(sym))
                if store_begin == Some(*sym) && is_prelude_resolution(resolved, eid) =>
            {
                return true;
            }
            Some(Expr::Call { callee, .. }) if has_stdio => {
                if let Some(Expr::Name(sym)) = parsed.arena.expr(*callee)
                    && stdio_syms.contains(&Some(*sym))
                    && !is_user_defined_expr(resolved, *callee)
                {
                    return true;
                }
            }
            Some(Expr::MethodCall { method, .. } | Expr::MutMethodCall { method, .. })
                if has_stdio
                    && stdio_syms.contains(&Some(*method))
                    && !is_user_selected_method(resolved, typed, eid) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn is_prelude_resolution(resolved: &ResolvedUnit, eid: ExprId) -> bool {
    matches!(
        resolved.expr_resolution(eid),
        Some(Resolution::Single(d))
            if matches!(resolved.defs.get(*d).map(|i| i.kind), Some(DefKind::Prelude { .. }))
    )
}

fn is_user_defined_expr(resolved: &ResolvedUnit, eid: ExprId) -> bool {
    matches!(
        resolved.expr_resolution(eid),
        Some(Resolution::Single(d))
            if matches!(
                resolved.defs.get(*d).map(|i| i.kind),
                Some(
                    DefKind::Func
                        | DefKind::Method { .. }
                        | DefKind::Local
                        | DefKind::Param
                        | DefKind::Value
                )
            )
    )
}

fn is_user_selected_method(resolved: &ResolvedUnit, typed: &TypedUnit, eid: ExprId) -> bool {
    typed
        .selected_calls
        .get(eid.0)
        .and_then(|d| resolved.defs.get(*d))
        .is_some_and(|i| matches!(i.kind, DefKind::Method { .. } | DefKind::Func))
}
