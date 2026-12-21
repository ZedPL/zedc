//! Regression test ensuring `Expr::Annotated` (e.g., `@sentinel <outer_local>`) inside
//! conditional branches of `loop` bodies is scanned by `lower_gen_break` and `boundary_expr`
//! so outer locals are properly forwarded into `GammaBranch` / `ElseHandler` regions.

#![forbid(unsafe_code)]

use zed_check::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use zed_check::{CheckConfig, check_unit_with_config};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_zir::validate_module;

#[test]
fn sentinel_annotated_outer_local_in_loop_branch_elaborates_cleanly() {
    let src = r#"
sum_map_or_default(rev: Map(int, [int])) -> int {
    loop i {
        initial .acc = 0;
        while i < 3;
        if i >= 0 {
            empty_cs: [int] = [];
            callers = rev.get(i) else #notFound -> @sentinel empty_cs;
            acc' = acc + callers.len;
        };
    }.acc
}
main() -> int = sum_map_or_default(Map());
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::default(),
    );
    assert!(
        !typed.diags.has_errors() && typed.diags.warning_count() == 0,
        "unexpected check diagnostics: {:?}",
        typed.diags
    );
    let (zir, _) = lower_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .expect("ZIR elaboration must forward outer locals referenced inside `@sentinel <local>`");
    validate_module(&zir).expect("elaborated ZIR must validate cleanly");
    let _ = lower_unit_to_kernel(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .expect("kernel elaboration must succeed cleanly");
}

#[test]
fn guarded_match_break_and_for_block_break_elaborate_cleanly() {
    let src = r#"
loop_guarded_break(n: int) -> int {
    loop i {
        initial .acc = 0;
        while i < n;
        match i {
            v where v > 2 -> {
                res = acc + v;
                acc' = res;
                break;
            },
            v where v < 0 -> { break; },
            _ -> { acc' = acc + i; },
        };
    }.acc
}
for_block_break(xs: [int]) -> [int] = for x in xs {
    if x > 3 {
        y = x * 2;
        if y > 4 { break; };
    };
    x + 1
};
main() -> int = loop_guarded_break(5) + for_block_break([1, 2, 4, 5]).len;
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(1), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::default(),
    );
    assert!(!typed.diags.has_errors(), "check: {:?}", typed.diags);
    let (zir, _) = lower_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .expect("ZIR elab of guarded match break + for block break");
    validate_module(&zir).expect("ZIR validate");
}
