//! First-iteration `Theta` loop peeling pass (`docs/TODO.md` §6.1).
//!
//! Identifies bounded `Theta` loops whose body contains a loop-entry-dependent
//! `Gamma` branch (monotonic induction variable `i == init` / `i != init` /
//! `i <= init` / `i > init`, one-shot boolean first-iteration flag, or one-shot
//! integer sentinel) and peels iteration `0` ahead of a guarded residual
//! `Theta` for iterations `1..N`.
//!
//! During peeling, entry-dependent `Gamma` nodes fold directly to their
//! iteration-0 branch in the peeled prefix and to their steady-state branch in
//! the residual `Theta`, turning iterations `1..N` into branch-free hot code.
//!
//! ## Safety & Budget Guards
//! - Strictly skips `@cryptosafe` functions (constant-time non-interference).
//! - Respects `@fuel` bounds (`has_fuel_bounds == true` skips peeling).
//! - Enforces `max_body_nodes`, `max_peels_per_func`, and
//!   `max_module_growth_nodes` binary-size caps so stripped ELFs stay `< 1 MB`.
//! - Validates ZIR structurally before and after rewriting (`zed-verify`).

#![forbid(unsafe_code)]

#[cfg(test)]
pub(crate) mod analyze;
#[cfg(not(test))]
mod analyze;
#[cfg(test)]
pub(crate) mod rewrite;
#[cfg(not(test))]
mod rewrite;

use zed_zir::{ZirError, ZirModule, compact_module_funcs, validate_module};

use self::analyze::{count_all_thetas, find_peel_candidates};
use self::rewrite::peel_one;

/// Default maximum ZIR node count in a `Theta` body eligible for peeling.
pub const DEFAULT_MAX_PEEL_BODY_NODES: usize = 48;
/// Default maximum module-wide ZIR node growth from loop peeling.
pub const DEFAULT_MAX_PEEL_MODULE_GROWTH: usize = 1024;
/// Default maximum peeled `Theta` loops per function.
pub const DEFAULT_MAX_PEELS_PER_FUNC: usize = 8;

/// Configuration governing `LoopPeel` profitability, `@fuel`, and code-size caps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopPeelConfig {
    /// Master enable switch.
    pub enabled: bool,
    /// When `true`, skip peeling to preserve explicit `@fuel` iteration budgets.
    pub has_fuel_bounds: bool,
    /// Maximum ZIR nodes in a `Theta` body eligible for peeling.
    pub max_body_nodes: usize,
    /// Hard module-wide ZIR node growth budget to prevent `.text` bloat.
    pub max_module_growth_nodes: usize,
    /// Maximum number of `Theta` loops peeled within a single function.
    pub max_peels_per_func: usize,
}

impl Default for LoopPeelConfig {
    fn default() -> Self {
        Self::release()
    }
}

impl LoopPeelConfig {
    /// Default release configuration with bounded code-size caps.
    #[must_use]
    pub const fn release() -> Self {
        Self {
            enabled: true,
            has_fuel_bounds: false,
            max_body_nodes: DEFAULT_MAX_PEEL_BODY_NODES,
            max_module_growth_nodes: DEFAULT_MAX_PEEL_MODULE_GROWTH,
            max_peels_per_func: DEFAULT_MAX_PEELS_PER_FUNC,
        }
    }

    /// Disabled configuration (no-op pass).
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            ..Self::release()
        }
    }

    /// Returns a copy of this configuration with `has_fuel_bounds` set.
    #[must_use]
    pub const fn with_fuel_bounds(mut self, has_fuel_bounds: bool) -> Self {
        self.has_fuel_bounds = has_fuel_bounds;
        self
    }
}

/// Summary counters returned by [`peel_loops`] and [`peel_loops_validated`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LoopPeelReport {
    /// Total `Theta` loops inspected outside `@cryptosafe` functions.
    pub loops_inspected: usize,
    /// Bounded `Theta` loops whose iteration `0` was peeled.
    pub loops_peeled: usize,
    /// Entry-dependent `Gamma` branches folded away in residual hot loops.
    pub gammas_folded: usize,
    /// Functions skipped because they are marked `@cryptosafe`.
    pub cryptosafe_skipped: usize,
    /// Loops skipped because the unit carries `@fuel` bounds.
    pub fuel_skipped: usize,
    /// Loops conservatively skipped (no entry branch, impure, or budget cap).
    pub loops_skipped: usize,
    /// Net ZIR nodes added across all peeled loops.
    pub nodes_added: usize,
}

impl LoopPeelReport {
    /// Returns `true` when at least one `Theta` loop was peeled.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.loops_peeled > 0
    }
}

fn peel_loops_inner(
    module: &mut ZirModule,
    cfg: &LoopPeelConfig,
) -> Result<LoopPeelReport, ZirError> {
    if !cfg.enabled {
        return Ok(LoopPeelReport::default());
    }
    if cfg.has_fuel_bounds {
        return Ok(LoopPeelReport {
            fuel_skipped: count_all_thetas(module),
            ..LoopPeelReport::default()
        });
    }
    let before_nodes = module.nodes.len();
    let (candidates, mut report) = find_peel_candidates(module, cfg);
    if candidates.is_empty() {
        return Ok(report);
    }
    for cand in &candidates {
        peel_one(module, cand)?;
        report.loops_peeled += 1;
        report.gammas_folded += cand.gamma_folds.len();
    }
    compact_module_funcs(module)?;
    report.nodes_added = module.nodes.len().saturating_sub(before_nodes);
    validate_module(module)?;
    Ok(report)
}

/// Peels iteration `0` of eligible bounded `Theta` loops in `module`,
/// validating ZIR structurally before and after rewriting.
///
/// # Errors
/// Returns [`ZirError`] if input or rewritten ZIR fails structural validation.
pub fn peel_loops(
    module: &mut ZirModule,
    cfg: &LoopPeelConfig,
) -> Result<LoopPeelReport, ZirError> {
    validate_module(module)?;
    peel_loops_inner(module, cfg)
}

/// Convenience entry point for already-validated middle-end modules.
/// Fails closed (restores `module` untouched) on any unexpected internal error.
pub fn peel_loops_validated(module: &mut ZirModule, allow_fuel_unbounded: bool) -> LoopPeelReport {
    let cfg = LoopPeelConfig::release().with_fuel_bounds(!allow_fuel_unbounded);
    let backup = module.clone();
    match peel_loops_inner(module, &cfg) {
        Ok(report) => report,
        Err(_) => {
            *module = backup;
            let (_, report) = find_peel_candidates(module, &cfg);
            LoopPeelReport {
                loops_inspected: report.loops_inspected,
                cryptosafe_skipped: report.cryptosafe_skipped,
                loops_skipped: report.loops_inspected,
                ..LoopPeelReport::default()
            }
        }
    }
}
