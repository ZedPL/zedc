//! Hard polyvariant specialization budget controller for [`CompileDag`]
//! (`docs/TODO.md` §10.2).
//!
//! Enforces deterministic, fail-closed specialization caps across call-site
//! polyvariant specialization (`PeSpecialize` nodes in [`CompileDag`]):
//! - [`MAX_POLY_SPECS_PER_FN`]: hard cap on specialized clones per callee `DefId`.
//! - [`MAX_POLY_SPECS_PER_MODULE`]: hard cap on total specialized clones per module.
//! - [`MAX_POLY_NODE_GROWTH`]: hard cap on cumulative IR/DAG node growth.
//! - [`MAX_POLY_NESTING_DEPTH`]: hard cap on nested-polymorphic call depth.
//!
//! When any budget cap is reached, [`CompileDagPolyBudget`] falls back
//! gracefully to generic codegen (`SpecAdmission::FallbackGeneric`) with zero
//! exponential blowup on adversarial nested-polymorphic call graphs.

#![forbid(unsafe_code)]

use zed_hash::{Digest, FastHashMap};
use zed_resolve::DefId;
use zed_span::Span;
use zed_stage::StageLimits;
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
use zed_stage::spec::{SpecConfig, SpecKey};

use crate::middle_end::CompileConfig;
use crate::pipeline::CompiledUnit;
use crate::{DriverError, compile_source};

/// Hard default cap on polyvariant specializations per function (`DefId`).
pub const MAX_POLY_SPECS_PER_FN: usize = 8;
/// Hard default cap on total polyvariant specializations per module.
pub const MAX_POLY_SPECS_PER_MODULE: usize = 128;
/// Hard default cap on cumulative DAG/IR node growth from specialization.
pub const MAX_POLY_NODE_GROWTH: usize = 4096;
/// Hard default cap on nested-polymorphic specialization call depth.
pub const MAX_POLY_NESTING_DEPTH: usize = 8;

/// Deterministic budget limits governing polyvariant specialization in [`CompileDag`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolyBudgetConfig {
    /// Master switch; when `false`, all specialization requests fall back to generic codegen.
    pub enabled: bool,
    /// Maximum specialized clones permitted for any single `DefId`.
    pub max_specs_per_fn: usize,
    /// Maximum specialized clones permitted across the entire module.
    pub max_specs_per_module: usize,
    /// Maximum cumulative node growth across all admitted specializations.
    pub max_node_growth: usize,
    /// Maximum nested-polymorphic specialization depth.
    pub max_nesting_depth: usize,
}

impl Default for PolyBudgetConfig {
    fn default() -> Self {
        Self::strict()
    }
}

impl PolyBudgetConfig {
    /// Default hard-bounded production budget preventing exponential blowup.
    #[must_use]
    pub const fn strict() -> Self {
        Self {
            enabled: true,
            max_specs_per_fn: MAX_POLY_SPECS_PER_FN,
            max_specs_per_module: MAX_POLY_SPECS_PER_MODULE,
            max_node_growth: MAX_POLY_NODE_GROWTH,
            max_nesting_depth: MAX_POLY_NESTING_DEPTH,
        }
    }

    /// Disabled budget: forces all specialization requests to generic codegen.
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            ..Self::strict()
        }
    }

    /// Converts this budget into a compatible `zed-stage` [`SpecConfig`].
    #[must_use]
    pub const fn to_spec_config(self, limits: StageLimits) -> SpecConfig {
        SpecConfig {
            limits,
            k_spec: if self.enabled {
                self.max_specs_per_fn
            } else {
                0
            },
            d_spec: 0,
        }
    }
}

/// Deterministic reason why a polyvariant specialization fell back to generic codegen.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BudgetFallbackReason {
    /// Polyvariant specialization budget is disabled.
    BudgetDisabled,
    /// Nested-polymorphic call depth exceeded `max_nesting_depth`.
    NestingDepthExceeded,
    /// Per-function specialization count reached `max_specs_per_fn`.
    PerFnCapExceeded,
    /// Per-module specialization count reached `max_specs_per_module`.
    PerModuleCapExceeded,
    /// Cumulative node growth would exceed `max_node_growth`.
    NodeGrowthCapExceeded,
}

/// Outcome of requesting a polyvariant specialization in [`CompileDag`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecAdmission {
    /// Newly admitted `PeSpecialize` node inserted into [`CompileDag`].
    Admitted {
        /// Allocated node ID in [`CompileDag`].
        node_id: CompileNodeId,
        /// Dense monotonic specialization index (`0..admitted_specs`).
        spec_index: u32,
    },
    /// Existing memoized `(DefId, SpecKey)` specialization reused in `O(1)` at zero budget cost.
    Reused {
        /// Existing node ID in [`CompileDag`].
        node_id: CompileNodeId,
        /// Existing specialization index.
        spec_index: u32,
    },
    /// Gracefully fell back to generic base codegen (`DefId`) without spawning a `PeSpecialize`.
    FallbackGeneric {
        /// Target base definition to invoke generically.
        def: DefId,
        /// Exact deterministic budget cap that triggered fallback.
        reason: BudgetFallbackReason,
    },
}

/// Cumulative telemetry counters for a [`CompileDagPolyBudget`] session.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PolyBudgetReport {
    /// Total specialization admission requests processed.
    pub requests_total: usize,
    /// Distinct specializations newly admitted to [`CompileDag`].
    pub admitted_specs: usize,
    /// Memoized `(DefId, SpecKey)` hits reused without charging budget.
    pub reused_specs: usize,
    /// Fallbacks triggered by `max_specs_per_fn`.
    pub fallbacks_per_fn: usize,
    /// Fallbacks triggered by `max_specs_per_module`.
    pub fallbacks_per_module: usize,
    /// Fallbacks triggered by `max_node_growth`.
    pub fallbacks_node_growth: usize,
    /// Fallbacks triggered by `max_nesting_depth`.
    pub fallbacks_nesting_depth: usize,
    /// Fallbacks triggered because budget was disabled.
    pub fallbacks_disabled: usize,
    /// Cumulative node growth charged across admitted specializations.
    pub nodes_growth_used: usize,
    /// Maximum specializations admitted for any single `DefId`.
    pub peak_fn_specs: usize,
}

impl PolyBudgetReport {
    /// Total number of requests that gracefully fell back to generic codegen.
    #[must_use]
    pub const fn total_fallbacks(self) -> usize {
        self.fallbacks_per_fn
            + self.fallbacks_per_module
            + self.fallbacks_node_growth
            + self.fallbacks_nesting_depth
            + self.fallbacks_disabled
    }

    /// Returns `true` iff at least one request fell back to generic codegen.
    #[must_use]
    pub const fn any_fallback(self) -> bool {
        self.total_fallbacks() > 0
    }
}

/// Read-only `O(V)` audit summary of `PeSpecialize` nodes in a [`CompileDag`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DagBudgetAudit {
    /// Total `PeSpecialize` nodes found in the DAG.
    pub total_pe_specs: usize,
    /// Maximum `PeSpecialize` nodes sharing any single `DefId`.
    pub max_fn_pe_specs: usize,
    /// Number of `DefId`s exceeding `max_specs_per_fn`.
    pub per_fn_violations: usize,
    /// `true` iff `total_pe_specs <= max_specs_per_module && per_fn_violations == 0`.
    pub within_budget: bool,
}

/// Deterministic hard-budget controller wired into [`CompileDag`].
#[derive(Clone, Debug)]
pub struct CompileDagPolyBudget {
    config: PolyBudgetConfig,
    memo: FastHashMap<SpecKey, (CompileNodeId, u32)>,
    per_fn_counts: FastHashMap<DefId, usize>,
    report: PolyBudgetReport,
    next_spec_index: u32,
}

impl CompileDagPolyBudget {
    /// Creates a new controller enforcing `config`.
    #[must_use]
    pub fn new(config: PolyBudgetConfig) -> Self {
        Self {
            config,
            memo: FastHashMap::default(),
            per_fn_counts: FastHashMap::default(),
            report: PolyBudgetReport::default(),
            next_spec_index: 0,
        }
    }

    /// Returns the active [`PolyBudgetConfig`].
    #[must_use]
    pub const fn config(&self) -> PolyBudgetConfig {
        self.config
    }

    /// Returns the current [`PolyBudgetReport`] snapshot.
    #[must_use]
    pub const fn report(&self) -> PolyBudgetReport {
        self.report
    }

    /// Returns the number of admitted specializations for `def`.
    #[must_use]
    pub fn fn_spec_count(&self, def: DefId) -> usize {
        self.per_fn_counts.get(&def).copied().unwrap_or(0)
    }

    /// Requests admission of `(def, spec_key)` into `dag` under hard budget caps.
    ///
    /// Reuses existing memoized specializations in `O(1)` at zero budget cost;
    /// otherwise enforces nesting depth, per-function, per-module, and
    /// node-growth caps, gracefully falling back to generic codegen on overflow.
    #[expect(
        clippy::too_many_arguments,
        reason = "specialization admission requires DAG, target DefId, SpecKey digest, caller edge, cost, depth, label, and span"
    )]
    pub fn admit_specialization(
        &mut self,
        dag: &mut CompileDag,
        def: DefId,
        spec_key: Digest,
        caller_node: Option<CompileNodeId>,
        estimated_nodes: usize,
        nesting_depth: usize,
        label: &str,
        span: Span,
    ) -> SpecAdmission {
        self.report.requests_total += 1;
        let key = SpecKey {
            def,
            args_hash: spec_key,
        };
        if let Some(&(node_id, spec_index)) = self.memo.get(&key) {
            self.report.reused_specs += 1;
            if let Some(caller) = caller_node {
                dag.add_edge(node_id, caller, EdgeKind::PeOutcome);
            }
            return SpecAdmission::Reused {
                node_id,
                spec_index,
            };
        }
        if let Some(reason) = self.check_rejection(def, estimated_nodes, nesting_depth) {
            return SpecAdmission::FallbackGeneric { def, reason };
        }
        let node_id = dag.add_node(CompileNodeKind::PeSpecialize { def, spec_key }, label, span);
        if let Some(caller) = caller_node {
            dag.add_edge(node_id, caller, EdgeKind::PeOutcome);
        }
        let spec_index = self.next_spec_index;
        self.next_spec_index = self.next_spec_index.saturating_add(1);
        self.memo.insert(key, (node_id, spec_index));
        let fn_cnt = self.per_fn_counts.entry(def).or_insert(0);
        *fn_cnt += 1;
        if *fn_cnt > self.report.peak_fn_specs {
            self.report.peak_fn_specs = *fn_cnt;
        }
        self.report.admitted_specs += 1;
        self.report.nodes_growth_used = self
            .report
            .nodes_growth_used
            .saturating_add(estimated_nodes);
        SpecAdmission::Admitted {
            node_id,
            spec_index,
        }
    }

    fn check_rejection(
        &mut self,
        def: DefId,
        estimated_nodes: usize,
        nesting_depth: usize,
    ) -> Option<BudgetFallbackReason> {
        if !self.config.enabled {
            self.report.fallbacks_disabled += 1;
            return Some(BudgetFallbackReason::BudgetDisabled);
        }
        if nesting_depth > self.config.max_nesting_depth {
            self.report.fallbacks_nesting_depth += 1;
            return Some(BudgetFallbackReason::NestingDepthExceeded);
        }
        if self.fn_spec_count(def) >= self.config.max_specs_per_fn {
            self.report.fallbacks_per_fn += 1;
            return Some(BudgetFallbackReason::PerFnCapExceeded);
        }
        if self.report.admitted_specs >= self.config.max_specs_per_module {
            self.report.fallbacks_per_module += 1;
            return Some(BudgetFallbackReason::PerModuleCapExceeded);
        }
        if self
            .report
            .nodes_growth_used
            .saturating_add(estimated_nodes)
            > self.config.max_node_growth
        {
            self.report.fallbacks_node_growth += 1;
            return Some(BudgetFallbackReason::NodeGrowthCapExceeded);
        }
        None
    }
}

/// Audits an existing [`CompileDag`] in `O(V)` against `cfg`.
#[must_use]
pub fn audit_compile_dag(dag: &CompileDag, cfg: PolyBudgetConfig) -> DagBudgetAudit {
    let mut per_fn: FastHashMap<DefId, usize> = FastHashMap::default();
    let mut total = 0usize;
    for raw in 0..dag.len() {
        let id = CompileNodeId(raw as u32);
        if let Some(node) = dag.node(id)
            && let CompileNodeKind::PeSpecialize { def, .. } = node.kind
        {
            total += 1;
            *per_fn.entry(def).or_insert(0) += 1;
        }
    }
    let max_fn = per_fn.values().copied().max().unwrap_or(0);
    let cap = if cfg.enabled { cfg.max_specs_per_fn } else { 0 };
    let mod_cap = if cfg.enabled {
        cfg.max_specs_per_module
    } else {
        0
    };
    let per_fn_violations = per_fn.values().filter(|&&c| c > cap).count();
    DagBudgetAudit {
        total_pe_specs: total,
        max_fn_pe_specs: max_fn,
        per_fn_violations,
        within_budget: total <= mod_cap && per_fn_violations == 0,
    }
}

/// Rewrites `dag` in `O(V + E)` so every `PeSpecialize` node respects `cfg`,
/// replacing over-budget specializations with generic `Resolve(def)` fallback nodes.
#[must_use]
pub fn enforce_dag_poly_budget(
    dag: &CompileDag,
    cfg: PolyBudgetConfig,
    est_nodes_per_spec: usize,
) -> (CompileDag, PolyBudgetReport) {
    let mut out = CompileDag::new();
    let mut ctrl = CompileDagPolyBudget::new(cfg);
    let mut id_map: Vec<CompileNodeId> = Vec::with_capacity(dag.len());
    let mut generic_fallback_nodes: FastHashMap<DefId, CompileNodeId> = FastHashMap::default();

    for raw in 0..dag.len() {
        let old_id = CompileNodeId(raw as u32);
        let Some(node) = dag.node(old_id) else {
            continue;
        };
        let new_id = match node.kind {
            CompileNodeKind::PeSpecialize { def, spec_key } => {
                match ctrl.admit_specialization(
                    &mut out,
                    def,
                    spec_key,
                    None,
                    est_nodes_per_spec,
                    0,
                    &node.label,
                    node.span,
                ) {
                    SpecAdmission::Admitted { node_id, .. }
                    | SpecAdmission::Reused { node_id, .. } => node_id,
                    SpecAdmission::FallbackGeneric { def, .. } => {
                        *generic_fallback_nodes.entry(def).or_insert_with(|| {
                            out.add_node(
                                CompileNodeKind::Resolve(def),
                                format!("generic_fallback_def_{}", def.0),
                                node.span,
                            )
                        })
                    }
                }
            }
            _ => out.add_node(node.kind.clone(), node.label.clone(), node.span),
        };
        id_map.push(new_id);
    }
    for raw in 0..dag.len() {
        let old_u = CompileNodeId(raw as u32);
        let Some(&new_u) = id_map.get(raw) else {
            continue;
        };
        for &(old_v, kind) in dag.outgoing(old_u) {
            if let Some(&new_v) = id_map.get(old_v.0 as usize)
                && new_u != new_v
            {
                out.add_edge(new_u, new_v, kind);
            }
        }
    }
    (out, ctrl.report())
}

/// Compiles `source` with `budget_cfg` applied deterministically to staging
/// limits and returns the compiled unit plus a [`PolyBudgetReport`] summary.
///
/// # Errors
/// Propagates any [`DriverError`] from [`compile_source`].
pub fn compile_source_with_poly_budget(
    file_name: &str,
    source: &str,
    mut compile_cfg: CompileConfig,
    budget_cfg: PolyBudgetConfig,
) -> Result<(CompiledUnit, PolyBudgetReport), DriverError> {
    if !budget_cfg.enabled {
        compile_cfg.stage_limits = StageLimits {
            work_limit: compile_cfg.stage_limits.work_limit.min(1_000_000),
            ..compile_cfg.stage_limits
        };
    }
    let unit = compile_source(file_name, source, compile_cfg)?;
    let mut dag = CompileDag::new();
    let mut ctrl = CompileDagPolyBudget::new(budget_cfg);
    let span = Span::synthetic();
    for spec in &unit.staged.spec.specs {
        let _ = ctrl.admit_specialization(
            &mut dag,
            spec.def,
            spec.key.args_hash,
            None,
            16,
            0,
            "pe_spec",
            span,
        );
    }
    Ok((unit, ctrl.report()))
}
