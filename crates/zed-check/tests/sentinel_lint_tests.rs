//! Comprehensive test suite for explicit `@sentinel` failure-handling lint
//! (`W_SILENT_SENTINEL`, `W_REDUNDANT_SENTINEL`, `E_MISPLACED_SENTINEL`),
//! kernel erasure parity, and `1x -> 8x` `zed-benchkit` scaling.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling_fresh,
};
use zed_check::elab::elaborate_module_source;
use zed_check::sentinel_lint::{is_disjoint_failure_atom, leaf_overlaps_ok};
use zed_check::{
    E_MISPLACED_SENTINEL, W_REDUNDANT_SENTINEL, W_SILENT_SENTINEL, check_module_source, check_unit,
    standard_prelude_with_collections,
};
use zed_diag::{DiagDoc, Severity};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_types::TypeArena;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn check_diags(src: &str) -> Vec<DiagDoc> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors in `{src}`: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "resolve errors in `{src}`: {:?}",
        resolved.errors
    );
    typed.diags.as_slice().to_vec()
}

fn codes(diags: &[DiagDoc]) -> Vec<&str> {
    diags.iter().map(|d| d.code.0).collect()
}

fn eval_kernel(src: &str) -> Result<Option<Value>, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (_, _, _, unit) = elaborate_module_source(FileId(0), src, &mut interner)?;
    Ok(unit.kernel.eval_entry(&mut interner)?)
}

#[test]
fn disjoint_domain_atom_rewrites_emit_zero_warnings() {
    let src = r#"
f(xs: [int], i: int) -> int | #invalidIndex = xs[i] else #outOfBounds -> #invalidIndex;
g(xs: [int], i: int) -> int | #invalidIndex(int) = xs[i] else #outOfBounds -> #invalidIndex(i);
h(xs: [int], i: int) -> int | #userMissing = xs[i] else _ -> #userMissing;
k(xs: [int], i: int) -> int | #errA | #errB = xs[i] else #outOfBounds -> if i < 0 then #errA else #errB;
"#;
    let diags = check_diags(src);
    assert!(
        diags.is_empty(),
        "expected 0 diagnostics for disjoint domain-atom rewrites, got: {diags:?}"
    );
}

#[test]
fn redundant_sentinel_on_disjoint_domain_atom_warns_with_repair() {
    let src = r#"
f(xs: [int], i: int) -> int | #userNotFound = xs[i] else #outOfBounds -> @sentinel #userNotFound;
g(xs: [int], i: int) -> int | #errA | #errB = xs[i] else #outOfBounds -> @sentinel if i < 0 then #errA else #errB;
"#;
    let diags = check_diags(src);
    assert_eq!(
        codes(&diags),
        vec![W_REDUNDANT_SENTINEL.0, W_REDUNDANT_SENTINEL.0],
        "got: {diags:?}"
    );
    for d in &diags {
        assert_eq!(d.severity, Severity::Warning);
        assert!(
            !d.repairs.is_empty(),
            "W_REDUNDANT_SENTINEL must attach removal repair: {d:?}"
        );
    }
}

#[test]
fn explicit_sentinel_forms_emit_zero_warnings() {
    let src = r#"
const_max() -> int = 9999;
direct(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> @sentinel -1;
paren_neg(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> @sentinel (-1);
paren_bin(xs: [int], i: int, a: int, b: int) -> int = xs[i] else #outOfBounds -> @sentinel (a + b);
double_ended(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else @sentinel const_max();
block_if(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> if i < 0 { @sentinel -1 } else { @sentinel const_max() };
whole_cond(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> @sentinel if i < 0 then -1 else const_max();
mixed_atom_and_sentinel(xs: [int], i: int) -> int | #invalidIndex(int) = xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else #invalidIndex(i);
block_tail(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> { d = 0 - 1; @sentinel d };
nested_match(xs: [int], i: int, flag: bool) -> int = xs[i] else #outOfBounds -> match flag { true -> @sentinel -1, false -> @sentinel 0 };
"#;
    let diags = check_diags(src);
    assert!(
        diags.is_empty(),
        "expected 0 diagnostics for valid @sentinel forms, got: {diags:?}"
    );
}

#[test]
fn unannotated_in_domain_sentinels_emit_w_silent_sentinel_with_required_repairs() {
    let src_oob = "f(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> -1;\n";
    let d_oob = check_diags(src_oob);
    assert_eq!(codes(&d_oob), vec![W_SILENT_SENTINEL.0], "got: {d_oob:?}");
    let doc = &d_oob[0];
    assert_eq!(doc.severity, Severity::Warning);
    assert!(
        doc.headline.contains("@sentinel"),
        "headline: {}",
        doc.headline
    );
    assert!(
        doc.headline.contains("#invalidIndex"),
        "headline: {}",
        doc.headline
    );
    assert_eq!(
        doc.repairs.len(),
        2,
        "must offer both @sentinel and domain atom repairs: {doc:?}"
    );
    assert!(
        doc.repairs[0].edits[0]
            .replacement
            .starts_with("@sentinel "),
        "repair 1: {:?}",
        doc.repairs[0]
    );
    assert!(
        doc.repairs[1].edits[0].replacement.starts_with('#'),
        "repair 2: {:?}",
        doc.repairs[1]
    );
    assert!(
        doc.notes.iter().any(|n| n.contains("i >= 0 && i < xs.len")),
        "missing #outOfBounds totality note: {:?}",
        doc.notes
    );

    // `#divByZero` includes static division guard note.
    let src_div = "f(a: int, d: int) -> int = (a div d) else #divByZero -> 0;\n";
    let d_div = check_diags(src_div);
    assert_eq!(codes(&d_div), vec![W_SILENT_SENTINEL.0]);
    assert!(
        d_div[0].notes.iter().any(|n| n.contains("d != 0")),
        "missing #divByZero totality note: {:?}",
        d_div[0].notes
    );

    // Half-annotated double-ended `if` warns ONLY on the unannotated leaf.
    let src_half = "f(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else 999;\n";
    let d_half = check_diags(src_half);
    assert_eq!(codes(&d_half), vec![W_SILENT_SENTINEL.0], "got: {d_half:?}");

    // Wildcard `else _ -> -1` also triggers `W_SILENT_SENTINEL`.
    let src_wild = "f(xs: [int], i: int) -> int = xs[i] else _ -> -1;\n";
    let d_wild = check_diags(src_wild);
    assert_eq!(codes(&d_wild), vec![W_SILENT_SENTINEL.0], "got: {d_wild:?}");

    // Refined array element domain `[10, 20, 30]` with `-1` (same `int` carrier) triggers `W_SILENT_SENTINEL`.
    let src_lit = "f(i: int) -> int = [10, 20, 30][i] else #outOfBounds -> -1;\n";
    let d_lit = check_diags(src_lit);
    assert_eq!(codes(&d_lit), vec![W_SILENT_SENTINEL.0], "got: {d_lit:?}");
}

#[test]
fn degenerate_match_anti_bypass_and_non_degenerate_no_false_positives() {
    // Degenerate identity-unwrap `match` (failure arm first).
    let src1 = "f(xs: [int], i: int) -> int = match xs[i] { #outOfBounds -> -1, x -> x };\n";
    assert_eq!(codes(&check_diags(src1)), vec![W_SILENT_SENTINEL.0]);

    // Degenerate identity-unwrap `match` (success arm first via `is`).
    let src2 =
        "f(xs: [int], i: int) -> int = match xs[i] { (x is int) -> x, #outOfBounds -> -1 };\n";
    assert_eq!(codes(&check_diags(src2)), vec![W_SILENT_SENTINEL.0]);

    // Annotated `@sentinel` in degenerate `match` -> 0 warnings.
    let src3 =
        "f(xs: [int], i: int) -> int = match xs[i] { #outOfBounds -> @sentinel (-1), x -> x };\n";
    assert!(check_diags(src3).is_empty(), "got: {:?}", check_diags(src3));

    // Disjoint domain atom in degenerate `match` -> 0 warnings; `@sentinel` on it -> `W_REDUNDANT_SENTINEL`.
    let src4 = "f(xs: [int], i: int) -> int | #missing = match xs[i] { #outOfBounds -> #missing, x -> x };\n";
    assert!(check_diags(src4).is_empty());
    let src5 = "f(xs: [int], i: int) -> int | #missing = match xs[i] { #outOfBounds -> @sentinel #missing, x -> x };\n";
    assert_eq!(codes(&check_diags(src5)), vec![W_REDUNDANT_SENTINEL.0]);

    // Non-degenerate `match`es that transform or structurally dispatch MUST NOT trigger `W_SILENT_SENTINEL`.
    let non_degen = r#"
transform(xs: [int], i: int) -> int = match xs[i] { #outOfBounds -> 0, v -> v + 1 };
guarded(xs: [int], i: int) -> int = match xs[i] { #outOfBounds -> 0, v where v > 0 -> v, _ -> 0 };
unpack(ps: [(int, int)], i: int) -> int = match ps[i] { #outOfBounds -> 0, (a, b) -> a + b };
"#;
    let diags = check_diags(non_degen);
    assert!(
        diags.is_empty(),
        "non-degenerate matches must not trigger false positives, got: {diags:?}"
    );
}

#[test]
fn misplaced_sentinel_is_hard_error() {
    // 1. Plain binding outside any failure handler.
    let d1 = check_diags("f() -> int = @sentinel 42;\n");
    assert_eq!(codes(&d1), vec![E_MISPLACED_SENTINEL.0], "got: {d1:?}");
    assert_eq!(d1[0].severity, Severity::Error);
    assert!(!d1[0].repairs.is_empty());

    // 2. Success arm of a `match`.
    let d2 = check_diags(
        "f(xs: [int], i: int) -> int = match xs[i] { #outOfBounds -> @sentinel -1, x -> @sentinel x };\n",
    );
    assert!(
        d2.iter()
            .any(|d| d.code == E_MISPLACED_SENTINEL && d.severity == Severity::Error),
        "expected E_MISPLACED_SENTINEL on match success arm, got: {d2:?}"
    );

    // 3. Non-return subexpression inside an `else` arm block.
    let d3 = check_diags(
        "f(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> { a = @sentinel 1; @sentinel (a + 1) };\n",
    );
    assert_eq!(codes(&d3), vec![E_MISPLACED_SENTINEL.0], "got: {d3:?}");

    // 4. Non-degenerate `match` failure arm.
    let d4 = check_diags(
        "f(xs: [int], i: int) -> int = match xs[i] { #outOfBounds -> @sentinel 0, v -> v + 1 };\n",
    );
    assert_eq!(codes(&d4), vec![E_MISPLACED_SENTINEL.0], "got: {d4:?}");
}

#[test]
fn dead_else_arm_and_type_helper_edge_cases() {
    // Dead `else` arm with `@sentinel` emits W_UNREACHABLE_HANDLER, never E_MISPLACED_SENTINEL or W_SILENT_SENTINEL.
    let d = check_diags("f() -> int = 42 else #outOfBounds -> @sentinel -1;\n");
    assert!(
        !d.iter()
            .any(|x| x.code == E_MISPLACED_SENTINEL || x.code == W_SILENT_SENTINEL),
        "got: {d:?}"
    );

    let mut arena = TypeArena::new();
    let mut it = Interner::new();
    let tag = it.intern("userNotFound");
    let atom_ty = arena.atom(tag);
    assert!(is_disjoint_failure_atom(&arena, atom_ty, arena.int_ty));
    assert!(!is_disjoint_failure_atom(&arena, arena.never, arena.int_ty));
    assert!(!is_disjoint_failure_atom(
        &arena,
        arena.int_ty,
        arena.int_ty
    ));
    assert!(!leaf_overlaps_ok(&arena, arena.never, arena.int_ty));
    assert!(!leaf_overlaps_ok(&arena, arena.int_ty, arena.never));
    assert!(!leaf_overlaps_ok(&arena, atom_ty, arena.int_ty));
    assert!(!leaf_overlaps_ok(&arena, arena.bool_ty, arena.int_ty));
    assert!(leaf_overlaps_ok(&arena, arena.int_ty, arena.int_ty));
}

#[test]
fn kernel_erasure_parity_for_all_sentinel_forms() -> TestRes {
    let src = r#"
clamp_direct(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> @sentinel -1;
clamp_whole(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> @sentinel if i < 0 then -1 else 999;
clamp_split(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else @sentinel 999;
rewrite_atom(xs: [int], i: int) -> int | #userNotFound = xs[i] else #outOfBounds -> #userNotFound;
main() -> int {
  xs = [10, 20, 30];
  a = clamp_direct(xs, 1) + clamp_direct(xs, 5);
  b = clamp_whole(xs, -2) + clamp_whole(xs, 9);
  c = clamp_split(xs, -1) + clamp_split(xs, 4);
  d = match rewrite_atom(xs, 7) { #userNotFound -> 100, v -> v };
  a + b + c + d
}
"#;
    // 20 + (-1) + (-1) + 999 + (-1) + 999 + 100 = 2115
    assert_eq!(eval_kernel(src)?, Some(Value::Int(Int::from(2115))));
    Ok(())
}

fn build_sentinel_module(n: usize) -> String {
    let mut s = String::with_capacity(n * 80);
    for i in 0..n {
        let _ = writeln!(
            s,
            "f{i}(xs: [int], k: int) -> int = xs[k] else #outOfBounds -> if k < 0 then @sentinel -1 else @sentinel {i};"
        );
    }
    s
}

#[test]
fn sentinel_lint_scales_linearly_1x_to_8x_with_negative_control() -> TestRes {
    let base_n = 32usize;
    let report: ScalingReport = check_scaling_fresh(
        "sentinel_lint_1x_to_8x",
        base_n,
        RUNS,
        |n| {
            let src = build_sentinel_module(n);
            let mut it = Interner::new();
            let parsed = parse_module(FileId(1), &src, &mut it);
            let pre = standard_prelude_with_collections(&mut it);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &it, &pre);
            (src, parsed, resolved, it)
        },
        |(src, parsed, resolved, mut it)| {
            let u = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut it,
                Some(&src),
            );
            black_box(u.diags.len())
        },
    )?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(report.work_ratio <= PREFERRED_RATIO, "{report:?}");

    // Negative control: ExpectZero on an allocating workload MUST fail closed.
    let neg_rep = check_scaling_fresh(
        "sentinel_lint_neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len())
        },
    )?;
    let neg_bytes = neg_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_bytes, Err(BenchError::UnexpectedAllocation { .. })),
        "negative control must reject unexpected allocations, got: {neg_bytes:?}"
    );
    Ok(())
}

#[test]
fn sentinel_lint_edge_branches_and_match_patterns() {
    // `#notFound` suggests `#domainNotFound`; custom atom suggests `#domainError`.
    let d_nf = check_diags("f(x: int | #notFound) -> int = x else #notFound -> -1;\n");
    assert_eq!(codes(&d_nf), vec![W_SILENT_SENTINEL.0]);
    assert!(
        d_nf[0].headline.contains("#domainNotFound"),
        "{}",
        d_nf[0].headline
    );

    let d_custom = check_diags("f(x: int | #timeout) -> int = x else #timeout -> -1;\n");
    assert_eq!(codes(&d_custom), vec![W_SILENT_SENTINEL.0]);
    assert!(
        d_custom[0].headline.contains("#domainError"),
        "{}",
        d_custom[0].headline
    );

    // Block-wrapped identity arm (`x -> { x }`) is degenerate; block with stmts (`x -> { _y = 1; x }`) is not.
    let d_blk_id = check_diags(
        "f(xs: [int], i: int) -> int = match xs[i] { #outOfBounds -> -1, x -> { x } };\n",
    );
    assert_eq!(codes(&d_blk_id), vec![W_SILENT_SENTINEL.0]);
    let d_blk_stmt = check_diags(
        "f(xs: [int], i: int) -> int = match xs[i] { #outOfBounds -> -1, x -> { _y = 1; x } };\n",
    );
    assert!(d_blk_stmt.is_empty(), "got: {d_blk_stmt:?}");

    // `Pat::Or` failure arm and wildcard `_` failure arm in degenerate `match`.
    let d_or = check_diags(
        "f(x: int | #errA | #errB) -> int = match x { (#errA | #errB) -> -1, v -> v };\n",
    );
    assert_eq!(codes(&d_or), vec![W_SILENT_SENTINEL.0]);
    let d_wild_m =
        check_diags("f(xs: [int], i: int) -> int = match xs[i] { (x is int) -> x, _ -> -1 };\n");
    assert_eq!(codes(&d_wild_m), vec![W_SILENT_SENTINEL.0]);

    // Multiple identity arms or atom `is` binder are non-degenerate / not passthrough.
    let d_two_id = check_diags(
        "f(x: int | bool | #err) -> int | bool = match x { (a is int) -> a, (b is bool) -> b, #err -> 0 };\n",
    );
    assert!(d_two_id.is_empty(), "got: {d_two_id:?}");
    let d_atom_is =
        check_diags("f(x: int | #err) -> int | #err = match x { (e is #err) -> e, v -> v };\n");
    assert!(d_atom_is.is_empty(), "got: {d_atom_is:?}");

    // Non-sentinel annotation inside `else` arm still checks inner leaf.
    let d_other_annot =
        check_diags("f(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> @inline -1;\n");
    assert!(
        d_other_annot.iter().any(|d| d.code == W_SILENT_SENTINEL),
        "got: {d_other_annot:?}"
    );
}
