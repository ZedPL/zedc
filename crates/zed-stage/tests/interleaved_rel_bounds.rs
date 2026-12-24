//! Regression tests proving `InterleavedExecutor` propagates relational bounds
//! (`arm_rel_conds`) across top-level and nested staged `GuardSelect` -> `CheckExpr`
//! `if` arms (Wave 5D-15 totality parity between direct-`if` and multi-statement bodies).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved};

#[test]
fn staged_top_level_and_nested_if_preserves_relational_bounds_totality() {
    let mut interner = Interner::new();
    let src = "\
type OwnershipMode = #borrowed | #owned;
wrap_single(xs: [int]) -> int {
  if xs.len == 1 { xs[0] } else { 0 }
}
eq_single(xs: [int]) -> int = if xs.len == 1 { xs[0] } else { 0 };
nested_guard(xs: [int], i: int) -> int {
  if i < 0 { 0 } else if i >= xs.len { 0 } else { xs[i] }
}
lookup_reg_mode(rows: [[OwnershipMode]], rid: int, slot: int) -> #none | #some(OwnershipMode) {
  if rid < 0 || rid >= rows.len || slot < 0 { #none } else {
    ms = rows[rid];
    if slot >= ms.len { #none } else { #some(ms[slot]) }
  }
}
main() -> int = wrap_single([7]) + eq_single([8]) + nested_guard([10, 20], 1);
";
    let staged = compile_unit_interleaved(FileId(101), src, &mut interner, StageLimits::default())
        .expect("interleaved compile ok");
    assert!(
        !staged.typed.has_errors(),
        "expected 0 errors on staged relational bounds, got: {:?}",
        staged
            .typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    assert_eq!(
        staged.typed.diags.as_slice().len(),
        0,
        "expected 0 warnings, got: {:?}",
        staged.typed.diags.as_slice()
    );
    assert_eq!(staged.metrics.max_check_executions, 1);
}

#[test]
fn dead_else_handler_with_conflicting_repr_elaborates_without_boundary_mismatch() {
    let mut interner = Interner::new();
    let src = "\
lookup_str(xs: [Utf8String], i: int) -> Utf8String | #none {
  if i < 0 || i >= xs.len { #none } else { xs[i] else #outOfBounds -> #none }
}
main() -> Utf8String | #none = lookup_str([\"ok\"], 0);
";
    let staged = compile_unit_interleaved(FileId(102), src, &mut interner, StageLimits::default())
        .expect("dead else arm with HeapRc vs UnboxedScalar repr must elaborate cleanly");
    assert!(!staged.typed.has_errors());
    assert!(staged.elaborated.is_some());
    assert!(staged.residual.is_some());
}
