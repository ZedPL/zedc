//! Regression test proving multi-variable `CondTree` loop lowering in
//! `KernelLowerer` batches shared branch trees once (`O(N)`) instead of once
//! per carried variable (`O(k^N)`).

#![forbid(unsafe_code)]

use zed_check::elab::elaborate_unit_checked;
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

#[test]
fn cond_tree_3var_depth_18_loop_evaluates_in_linear_time() {
    let src = r#"
deep_walk(depth: int) -> (int, int, int) {
    if depth <= 0 {
        (1, 2, 3)
    } else {
        st = loop i {
            initial .a = 0;
            initial .b = 0;
            initial .c = 0;
            while i < 1;
            if depth > 0 {
                (da, db, dc) = deep_walk(depth - 1);
                a' = a + da + 1;
                b' = b + db + 2;
                c' = c + dc + 3;
            };
        };
        (st.a, st.b, st.c)
    }
}

run() -> int {
    (a, b, c) = deep_walk(18);
    a + b + c
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "resolve errors: {:?}",
        resolved.errors
    );
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .expect("elaborate_unit_checked must succeed");
    let run_sym = interner.intern("run");
    let out = elab
        .kernel
        .eval_call(run_sym, &[], &mut interner)
        .expect("depth-18 3-var CondTree loop must finish linearly without 3^18 blowup");
    // depth 0: (1, 2, 3), each level adds (1, 2, 3) -> depth 18: (19, 38, 57) -> sum = 114
    assert_eq!(out, Value::Int(Int::from(114)));
}

#[test]
fn cond_tree_batch_routes_mut_method_to_exact_slot_and_rebinds_primed_def() {
    let src = r#"
run() -> int {
    st = loop i {
        initial .ok = true;
        initial .xs: [int] = [];
        while i < 6;
        if i mod 2 == 0 {
            xs*.push(i);
        } else {
            ok' = ok && true;
        };
    };
    if st.ok then st.xs.len else -1
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "resolve errors: {:?}",
        resolved.errors
    );
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .expect("elaborate_unit_checked must succeed");
    let run_sym = interner.intern("run");
    let out = elab
        .kernel
        .eval_call(run_sym, &[], &mut interner)
        .expect("batched CondTree with MutMethodCall on slot 1 must succeed");
    assert_eq!(out, Value::Int(Int::from(3)));
}
