//! End-to-end interleaved `Check <-> PE` compilation driver (`compile_unit_interleaved`)
//! wiring `zed-check::cone`, [`CompileDag`], [`PeBarrierScheduler`], `eval_r1`,
//! `PreSpecZir` elaboration, and [`crate::ResidualZir`] folding.

#![forbid(unsafe_code)]

pub(crate) mod check_only;
pub(crate) mod queries;
pub(crate) mod settle;

use zed_check::cone::{KnownFacts, PendingPeBarrier, check_expr_frontier};
use zed_check::{
    CheckInputs, CheckMode, FnContext, IntrinsicCheckConfig, TypeEnv, TypedUnit,
    check_struct_defaults,
};
use zed_diag::Severity;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ParseOutput;
use zed_syntax::ast::{Decl, DeclId, ExprId};
use zed_types::TypeId;

pub use crate::StagedUnit;
use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind};
use crate::dag_build::{BuiltUnitDag, IfJoinInfo, build_unit_compile_dag};
use crate::eval_r1::{PeCache, PeEvalOutcome, PureFnTable};
pub use crate::intrinsics_stage::compile_unit_interleaved;
use crate::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use crate::pipeline_pe::bind_and_check_fn_params;
use crate::stage_guard::{apply_arm_narrowings, check_stage_limit_errors, emit_blocked_check_diag};
use crate::unit_env::{
    check_top_bind_decl, finalize_staged_if_join_blocks, fn_return_ctx, seed_unit_headers,
    verify_fn_return,
};
use crate::{StageError, StageLimits};

/// Optional post-check hook invoked after frontend contract checks and before ZIR elaboration.
pub type PostCheckHook<'a> =
    &'a mut dyn FnMut(&ParseOutput, &ResolvedUnit, &mut TypedUnit, &Interner);

pub(crate) use check_only::StagePostCheckMode;
pub(crate) use queries::compile_parsed_unit_with_intrinsics;

pub(crate) type CoreStageOpts = (IntrinsicCheckConfig, StageLimits, bool, StagePostCheckMode);
pub(crate) use crate::target_compile::compile_parsed_unit_core;

#[expect(
    clippy::too_many_arguments,
    reason = "target-aware core stage driver threads parsed/resolved units, options, target platform, interner, hook, and taint config"
)]
pub(crate) fn compile_parsed_unit_core_for_target(
    parsed: ParseOutput,
    mut resolved: ResolvedUnit,
    source: Option<&str>,
    (intrinsic_cfg, limits, settle_production, post_mode): CoreStageOpts,
    target_platform: zed_zir::TargetPlatform,
    interner: &mut Interner,
    post_check_hook: Option<PostCheckHook<'_>>,
    taint_cfg: Option<&zed_check::taint::TaintConfig>,
) -> Result<StagedUnit, StageError> {
    let prof = zed_ds::PhaseProfiler::from_env();
    let _g = prof.phase("stage.build_compile_dag");
    let mut built = build_unit_compile_dag(&parsed.arena, &parsed.top_decls, &resolved, interner);
    drop(_g);
    let mut active_pure_fns = PureFnTable {
        purity: built.pure_fns.purity.clone(),
        ..PureFnTable::default()
    };
    let _g = prof.phase("stage.interleaved_check_pe");
    let (mut typed, dag_out) = run_interleaved_dag(
        &built,
        &parsed,
        &resolved,
        source,
        intrinsic_cfg,
        target_platform,
        interner,
        &mut active_pure_fns,
        limits,
    )?;
    drop(_g);
    if settle_production {
        queries::audit(
            &parsed,
            &resolved,
            &mut typed,
            interner,
            &dag_out.pruned_dead_exprs,
        );
    }
    let _g = prof.phase("stage.finalize_unit_effects");
    let mut rec_effects = settle::finalize_unit_effects(
        (&parsed, &mut resolved, source, interner),
        (&dag_out.pruned_dead_exprs, &mut built.dag, &mut typed),
        taint_cfg,
    );
    drop(_g);
    if let Some(hook) = post_check_hook {
        hook(&parsed, &resolved, &mut typed, interner);
    }
    let skip_post_check = check_only::should_skip_post_check(
        post_mode,
        &parsed,
        &resolved,
        &typed,
        &dag_out.metrics.refused_cycles,
        interner,
    );
    let (folded, spec, spec_dedup) = if skip_post_check {
        (Default::default(), Default::default(), Default::default())
    } else if post_mode == StagePostCheckMode::KernelCover
        && !zed_check::elab::verify::typed_unit_has_ad_calls(&typed)
    {
        let f = queries::kernel_cover_only(&parsed, &resolved, &typed, interner)?;
        (f, Default::default(), Default::default())
    } else {
        settle::specialize(
            (&parsed, &resolved, &mut typed),
            &dag_out,
            &active_pure_fns,
            &mut built,
            &mut rec_effects,
            interner,
            limits,
        )?
    };
    let unit = StagedUnit {
        staging: Default::default(),
        parsed,
        resolved,
        known: dag_out.known,
        typed,
        metrics: dag_out.metrics,
        elaborated: folded.elaborated,
        residual: folded.residual,
        pre_spec_hash: folded.pre_spec_hash,
        pe_cache_hits: dag_out.pe_cache_hits,
        pe_cache_misses: dag_out.pe_cache_misses,
        rec_effects,
        spec,
        spec_dedup,
    };
    if settle_production && !skip_post_check {
        settle::finish(unit, interner, limits)
    } else {
        Ok(unit)
    }
}

pub(super) struct InterleavedDagOut {
    pub(super) metrics: crate::ScheduleMetrics,
    pub(super) known: KnownFacts,
    pub(super) pruned_if_arms: FastHashMap<ExprId, bool>,
    pub(super) pruned_dead_exprs: Vec<ExprId>,
    pub(super) pe_cache_hits: usize,
    pub(super) pe_cache_misses: usize,
}

#[expect(
    clippy::too_many_arguments,
    reason = "interleaved DAG runner threads unit inputs and intrinsic authority config"
)]
fn run_interleaved_dag(
    built: &BuiltUnitDag,
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    source: Option<&str>,
    intrinsic_cfg: IntrinsicCheckConfig,
    target_platform: zed_zir::TargetPlatform,
    interner: &mut Interner,
    active_pure_fns: &mut PureFnTable,
    limits: StageLimits,
) -> Result<(TypedUnit, InterleavedDagOut), StageError> {
    let mut env = TypeEnv::new(resolved, interner);
    env.intrinsic_config = intrinsic_cfg;
    env.target_platform = target_platform;
    let fuel_exhaust_sym = interner.intern("fuelExhausted");
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved,
        interner,
        source,
    };
    seed_unit_headers(&mut env, &inputs, &parsed.top_decls);
    zed_check::contracts::refine_signatures(&mut env, &inputs, &parsed.top_decls);
    let mut barrier = PendingPeBarrier::new();
    for &(def_id, _) in &built.bind_defs {
        barrier.block_def(def_id);
    }
    let mut known = KnownFacts::new();
    known.fn_purity = built.pure_fns.purity.clone();
    let mut exec = InterleavedExecutor {
        inputs,
        env: &mut env,
        known,
        barrier,
        all_pure_fns: &built.pure_fns,
        active_pure_fns,
        def_to_decl: &built.def_to_decl,
        arm_parent_if: &built.arm_parent_if,
        if_join_nodes: &built.if_join_nodes,
        guard_prune_subtrees: &built.guard_prune_subtrees,
        arm_narrowings: FastHashMap::default(),
        arm_rel_conds: FastHashMap::default(),
        arm_results: FastHashMap::default(),
        pruned_if_arms: FastHashMap::default(),
        pruned_dead_exprs: Vec::new(),
        limits,
        target_platform,
        pe_cache: PeCache::new(),
        limit_error: None,
        deferred_limit_errors: Vec::new(),
        errored_nodes: FastHashSet::default(),
        guard_feeders: None,
    };
    let mut scheduler = PeBarrierScheduler::new(&built.dag);
    let metrics = scheduler.run(&built.dag, &mut exec);
    check_stage_limit_errors(
        &built.dag,
        exec.limit_error.take(),
        std::mem::take(&mut exec.deferred_limit_errors),
        &exec.errored_nodes,
    )?;
    let out =
        check_only::finalize_interleaved_post_checks(&mut exec, parsed, fuel_exhaust_sym, metrics);
    zed_check::codec::check_staged_port_views(
        &mut env,
        &parsed.arena,
        &parsed.top_decls,
        resolved,
        interner,
    );
    Ok((env.into_typed_unit(), out))
}

pub(crate) struct InterleavedExecutor<'a> {
    pub(crate) inputs: CheckInputs<'a>,
    pub(crate) env: &'a mut TypeEnv,
    pub(crate) known: KnownFacts,
    pub(crate) barrier: PendingPeBarrier,
    pub(crate) all_pure_fns: &'a PureFnTable,
    pub(crate) active_pure_fns: &'a mut PureFnTable,
    pub(crate) def_to_decl: &'a FastHashMap<DefId, DeclId>,
    pub(crate) arm_parent_if: &'a FastHashMap<CompileNodeId, ExprId>,
    pub(crate) if_join_nodes: &'a FastHashMap<CompileNodeId, IfJoinInfo>,
    pub(crate) guard_prune_subtrees: &'a FastHashMap<CompileNodeId, Vec<CompileNodeId>>,
    pub(crate) arm_narrowings: FastHashMap<CompileNodeId, Vec<(DefId, TypeId)>>,
    pub(crate) arm_rel_conds: FastHashMap<CompileNodeId, Vec<(ExprId, bool)>>,
    pub(crate) arm_results: FastHashMap<ExprId, Vec<TypeId>>,
    pub(crate) pruned_if_arms: FastHashMap<ExprId, bool>,
    pub(crate) pruned_dead_exprs: Vec<ExprId>,
    pub(crate) limits: StageLimits,
    pub(crate) target_platform: zed_zir::TargetPlatform,
    pub(crate) pe_cache: PeCache,
    pub(crate) limit_error: Option<StageError>,
    pub(crate) deferred_limit_errors: Vec<(CompileNodeId, StageError)>,
    pub(crate) errored_nodes: FastHashSet<CompileNodeId>,
    pub(crate) guard_feeders: Option<Vec<bool>>,
}

impl DagExecutor for InterleavedExecutor<'_> {
    fn execute_check(&mut self, dag: &CompileDag, node_id: CompileNodeId) -> CheckOutcome {
        let out = match dag.node(node_id).map(|n| &n.kind) {
            Some(CompileNodeKind::CheckDecl { decl, def }) => {
                if let Some(info) = self.if_join_nodes.get(&node_id) {
                    self.check_if_join_node(node_id, *decl, *def, info)
                } else {
                    self.check_decl_node(*decl, *def)
                }
            }
            Some(CompileNodeKind::CheckExpr { decl, expr }) => {
                self.check_arm_node(node_id, *decl, *expr)
            }
            _ => CheckOutcome::SettledDynamic,
        };
        if matches!(out, CheckOutcome::Poisoned) {
            self.errored_nodes.insert(node_id);
        }
        out
    }

    fn execute_pe(&mut self, dag: &CompileDag, node_id: CompileNodeId) -> PeOutcome {
        let out = match dag.node(node_id).map(|n| &n.kind) {
            Some(CompileNodeKind::CheckDecl { decl, def }) => {
                self.eval_bind_pe(dag, node_id, *decl, *def)
            }
            Some(CompileNodeKind::GuardSelect {
                decl,
                if_expr,
                then_node,
                else_node,
            }) => self.eval_guard_pe(node_id, *decl, *if_expr, *then_node, *else_node),
            Some(CompileNodeKind::PeSpecialize { .. }) => {
                PeOutcome::Evaluated(zed_zir::ConstVal::Unit)
            }
            _ => PeOutcome::Residualized,
        };
        if matches!(out, PeOutcome::Poisoned) {
            self.errored_nodes.insert(node_id);
        }
        out
    }

    fn solve_iterable_scc(
        &mut self,
        dag: &CompileDag,
        members: &[CompileNodeId],
        wto: &[zed_ds::WtoElem],
    ) -> bool {
        settle::solve_sig_iterable_scc(self, dag, members, wto)
    }
}

impl InterleavedExecutor<'_> {
    pub(crate) fn record_limit_error(&mut self, err: StageError) {
        if self.limit_error.is_none() {
            self.limit_error = Some(err);
        }
    }

    pub(crate) fn has_new_error(&self, diag_before: usize) -> bool {
        self.env.diags[diag_before..]
            .iter()
            .any(|dg| dg.severity == Severity::Error)
    }

    fn outcome_from(&self, diag_before: usize) -> CheckOutcome {
        if self.has_new_error(diag_before) {
            CheckOutcome::Poisoned
        } else {
            CheckOutcome::SettledDynamic
        }
    }

    fn finish_fn_outcome(&mut self, diag_before: usize, def: Option<DefId>) -> CheckOutcome {
        if self.has_new_error(diag_before) {
            return CheckOutcome::Poisoned;
        }
        self.mark_fn_checked(def);
        CheckOutcome::SettledDynamic
    }

    pub(crate) fn check_decl_node(&mut self, decl: DeclId, def: Option<DefId>) -> CheckOutcome {
        let Some(d) = self.inputs.ast.decl(decl) else {
            return CheckOutcome::SettledDynamic;
        };
        match d {
            Decl::Bind {
                targets, ty, value, ..
            } => check_top_bind_decl(
                self.env,
                &self.inputs,
                &self.known,
                &mut self.barrier,
                decl,
                def,
                targets,
                *ty,
                *value,
            ),
            Decl::Function { body, .. } | Decl::Method { body, .. } => {
                self.check_fn_body(decl, def, *body)
            }
            Decl::Struct { .. } => {
                let diag_before = self.env.diags.len();
                check_struct_defaults(self.env, &self.inputs, decl);
                self.outcome_from(diag_before)
            }
            Decl::Expr(e) | Decl::Push { value: e, .. } => self.check_top_expr(*e),
            _ => CheckOutcome::SettledDynamic,
        }
    }

    pub(crate) fn check_top_expr(&mut self, expr: ExprId) -> CheckOutcome {
        let diag_before = self.env.diags.len();
        let out = check_expr_frontier(
            self.env,
            &self.inputs,
            &self.known,
            &self.barrier,
            expr,
            CheckMode::Synth,
            FnContext::default(),
        );
        if out.blocked || out.expr_ty.is_none() {
            emit_blocked_check_diag(self.env, &self.inputs, expr);
            return CheckOutcome::Poisoned;
        }
        self.outcome_from(diag_before)
    }

    pub(crate) fn check_fn_body(
        &mut self,
        decl: DeclId,
        def: Option<DefId>,
        expr: ExprId,
    ) -> CheckOutcome {
        let (diag_before, mark) = (self.env.diags.len(), self.env.begin_tx());
        let fn_ctx =
            bind_and_check_fn_params(self.env, &self.inputs, &self.known, &self.barrier, decl);
        zed_check::arrow_names::set_expected_fn_ret_shape(self.env, def, expr);
        let out = check_expr_frontier(
            self.env,
            &self.inputs,
            &self.known,
            &self.barrier,
            expr,
            fn_ctx.ret_ty.map_or(CheckMode::Synth, CheckMode::Check),
            fn_ctx,
        );
        let Some(body_ty) = out.expr_ty.filter(|_| !out.blocked) else {
            emit_blocked_check_diag(self.env, &self.inputs, expr);
            self.env.rollback_branch_narrowings(mark);
            return CheckOutcome::Poisoned;
        };
        verify_fn_return(self.env, &self.inputs, decl, expr, body_ty, fn_ctx);
        self.env.rollback_branch_narrowings(mark);
        self.finish_fn_outcome(diag_before, def)
    }

    pub(crate) fn check_arm_node(
        &mut self,
        node_id: CompileNodeId,
        decl: DeclId,
        expr: ExprId,
    ) -> CheckOutcome {
        let (diag_before, mark) = (self.env.diags.len(), self.env.begin_tx());
        let fn_ctx =
            bind_and_check_fn_params(self.env, &self.inputs, &self.known, &self.barrier, decl);
        apply_arm_narrowings(
            self.env,
            &self.inputs,
            &self.arm_narrowings,
            &self.arm_rel_conds,
            node_id,
        );
        let out = check_expr_frontier(
            self.env,
            &self.inputs,
            &self.known,
            &self.barrier,
            expr,
            fn_ctx.ret_ty.map_or(CheckMode::Synth, CheckMode::Check),
            fn_ctx,
        );
        let Some(arm_ty) = out.expr_ty.filter(|_| !out.blocked) else {
            emit_blocked_check_diag(self.env, &self.inputs, expr);
            self.env.rollback_branch_narrowings(mark);
            return CheckOutcome::Poisoned;
        };
        if let Some(&if_expr) = self.arm_parent_if.get(&node_id) {
            self.arm_results.entry(if_expr).or_default().push(arm_ty);
        }
        self.env.rollback_branch_narrowings(mark);
        self.outcome_from(diag_before)
    }

    pub(crate) fn check_if_join_node(
        &mut self,
        node_id: CompileNodeId,
        decl: DeclId,
        def: Option<DefId>,
        info: &IfJoinInfo,
    ) -> CheckOutcome {
        let diag_before = self.env.diags.len();
        let tys = self.arm_results.remove(&info.if_expr).unwrap_or_default();
        let joined = if tys.is_empty() {
            self.env.arena.unit
        } else {
            self.env.arena.union(tys)
        };
        finalize_staged_if_join_blocks(self.env, &self.inputs, info, joined, &self.pruned_if_arms);
        if !info.is_root {
            if let Some(&parent_if) = self.arm_parent_if.get(&node_id) {
                self.arm_results.entry(parent_if).or_default().push(joined);
            }
            return CheckOutcome::SettledDynamic;
        }
        let fn_ctx = fn_return_ctx(self.env, &self.inputs, decl);
        verify_fn_return(self.env, &self.inputs, decl, info.if_expr, joined, fn_ctx);
        self.finish_fn_outcome(diag_before, def)
    }

    fn mark_fn_checked(&mut self, def: Option<DefId>) {
        if let Some(d) = def
            && let Some(entry) = self.all_pure_fns.funcs.get(&d).cloned()
        {
            let (is_zero_arg, body) = (entry.1.is_empty(), entry.2);
            self.active_pure_fns.funcs.insert(d, entry);
            if is_zero_arg && let PeEvalOutcome::Evaluated(val) = self.eval_cached(body) {
                self.active_pure_fns.settled_zero_arg.insert(d, val);
            }
        }
    }
}
