//! Offline diagnostic rule catalog (part 10): explicit `@sentinel` failure-handling lint rules.

#![forbid(unsafe_code)]

use crate::diag_catalog::RuleExplain;
use crate::model::Severity;
use crate::repair::RepairSafety;

const ERR: Severity = Severity::Error;
const WARN: Severity = Severity::Warning;
const PRES: RepairSafety = RepairSafety::BehaviorPreserving;
const LOCAL: RepairSafety = RepairSafety::LocalControlOrFallback;

const SPEC_SENTINEL: &str =
    "design/04-type-system-and-verification/03-checking-and-narrowing.md §2.2";

pub(crate) const RULES_PART10: &[RuleExplain] = &[
    RuleExplain {
        code: "E_MISPLACED_SENTINEL",
        title: "`@sentinel` used outside a failure-handler arm",
        severity: ERR,
        summary: "`@sentinel` is permitted only on a return expression inside an `else` failure arm or the failure arm of a degenerate identity-unwrap `match` over a failure union.",
        spec_ref: SPEC_SENTINEL,
        bad_example: "x = @sentinel 42;",
        good_example: "x = xs[i] else #outOfBounds -> @sentinel -1;",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "W_REDUNDANT_SENTINEL",
        title: "Redundant `@sentinel` on a disjoint domain failure atom",
        severity: WARN,
        summary: "Rewriting a failure atom to a disjoint domain failure atom already preserves failure explicitly without hiding it in the success domain; `@sentinel` is unnecessary.",
        spec_ref: SPEC_SENTINEL,
        bad_example: "user = users[uid] else #notFound -> @sentinel #userNotFound;",
        good_example: "user = users[uid] else #notFound -> #userNotFound;",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "W_SILENT_SENTINEL",
        title: "Unannotated in-domain sentinel swallows a failure atom",
        severity: WARN,
        summary: "Returning an unannotated value whose type overlaps the tested success domain silently swallows a failure atom; rewrite to a disjoint domain atom or mark the intentional sentinel with `@sentinel`.",
        spec_ref: SPEC_SENTINEL,
        bad_example: "x = xs[i] else #outOfBounds -> -1;",
        good_example: "x = xs[i] else #outOfBounds -> @sentinel -1; // or: else #outOfBounds -> #invalidIndex(i)",
        typical_safety: LOCAL,
    },
];
