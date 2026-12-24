//! Perceus RC analysis extensions (including generalized Outcome-Disjoint Restitution).

#![forbid(unsafe_code)]

/// Generalized `ElseHandle` Outcome-Disjoint Restitution analysis and planning
/// backed by `verify/lean/ZedVerify/OutcomeDisjointRestitution{,V2}.lean`.
pub mod outcome_disjoint;
