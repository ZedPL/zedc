//! Unit tests for [`super`] fail-closed stage limits, reachability, and guard helpers.

use zed_check::cone::{GuardDecision, KnownFacts, PendingPeBarrier};
use zed_check::{CheckInputs, TypeEnv, standard_prelude_with_collections};
use zed_diag::DiagCode;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{DefId, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{Decl, Expr};
use zed_syntax::parse_module;

use super::*;
use crate::dag::CompileDag;
use crate::eval_r1::{PeCache, PeEvalOutcome, PureFnTable, eval_r1_expr};
use crate::pe_barrier::CheckOutcome;
use crate::pipeline::InterleavedExecutor;
use crate::unit_env::{check_top_bind_decl, seed_unit_headers};

#[test]
fn limit_err_and_reachability_helpers_behave_deterministically() {
    let lim = StageLimits {
        work_limit: 7,
        mem_limit_bytes: 128,
    };
    assert_eq!(
        limit_err_from_reason(ResidualReason::WorkLimitExceeded, lim),
        Some(StageError::WorkLimitExceeded { limit: 7 })
    );
    assert_eq!(
        limit_err_from_reason(ResidualReason::MemoryLimitExceeded, lim),
        Some(StageError::MemoryLimitExceeded { limit: 128 })
    );
    assert_eq!(limit_err_from_reason(ResidualReason::Impure, lim), None);
    assert_eq!(
        limit_err_from_reason(ResidualReason::NonStaticOperand, lim),
        None
    );
    assert_eq!(
        limit_err_from_reason(ResidualReason::RuntimeFailure, lim),
        None
    );

    let mut dag = CompileDag::new();
    let n0 = dag.add_node(CompileNodeKind::Sig(DefId(0)), "n0", Span::synthetic());
    let n1 = dag.add_node(CompileNodeKind::Sig(DefId(1)), "n1", Span::synthetic());
    let n2 = dag.add_node(
        CompileNodeKind::GuardSelect {
            decl: zed_syntax::ast::DeclId(0),
            if_expr: ExprId(0),
            then_node: None,
            else_node: None,
        },
        "g",
        Span::synthetic(),
    );
    let n3 = dag.add_node(CompileNodeKind::Sig(DefId(3)), "n3", Span::synthetic());
    dag.add_edge(n0, n1, EdgeKind::HardDep);
    dag.add_edge(n1, n2, EdgeKind::PePrecondition);
    let feeders = compute_guard_feeders(&dag);
    assert!(feeders[n0.index()]);
    assert!(feeders[n1.index()]);
    assert!(!feeders[n3.index()]);
    let mut targets = FastHashSet::default();
    assert!(check_stage_limit_errors(&dag, None, vec![], &targets).is_ok());
    targets.insert(n2);
    let err = StageError::WorkLimitExceeded { limit: 7 };
    assert_eq!(
        check_stage_limit_errors(&dag, None, vec![(n0, err.clone())], &targets),
        Err(err.clone())
    );
    assert!(check_stage_limit_errors(&dag, None, vec![(n3, err)], &targets).is_ok());
}

#[test]
fn blocked_check_paths_fail_closed_with_diagnostic_never_silent_never() {
    let mut interner = Interner::new();
    let src = "\
k = 1 + 2;
b = k + 1;
k + 2;
f() -> int = k + 3;
g() -> int = if true { k + 4 } else { 0 };
";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    seed_unit_headers(&mut env, &inputs, &parsed.top_decls);
    let k_def = resolved.decl_def(parsed.top_decls[0]).expect("k def");
    let mut barrier = PendingPeBarrier::new();
    barrier.block_def(k_def);
    let known = KnownFacts::new();

    // 1. Top bind blocked (`unit_env::check_top_bind_decl`)
    let b_decl = parsed.top_decls[1];
    let b_def = resolved.decl_def(b_decl);
    let mut ran = 0usize;
    if let Some(Decl::Bind {
        targets, ty, value, ..
    }) = parsed.arena.decl(b_decl)
    {
        let b_out = check_top_bind_decl(
            &mut env,
            &inputs,
            &known,
            &mut barrier,
            b_decl,
            b_def,
            targets,
            *ty,
            *value,
        );
        assert!(matches!(b_out, CheckOutcome::Poisoned));
        ran += 1;
    }

    // 2-5. Top expr, fn body, if arm, and GuardDecision::Blocked (`pipeline` + `stage_guard`)
    let all_pure = PureFnTable::default();
    let mut active_pure = PureFnTable::default();
    let empty_arms = FastHashMap::default();
    let empty_joins = FastHashMap::default();
    let empty_subtrees = FastHashMap::default();
    let empty_def_to_decl = zed_hash::FastHashMap::default();
    let mut exec = InterleavedExecutor {
        def_to_decl: &empty_def_to_decl,
        inputs,
        env: &mut env,
        known,
        barrier,
        all_pure_fns: &all_pure,
        active_pure_fns: &mut active_pure,
        arm_parent_if: &empty_arms,
        if_join_nodes: &empty_joins,
        guard_prune_subtrees: &empty_subtrees,
        arm_narrowings: FastHashMap::default(),
        arm_rel_conds: FastHashMap::default(),
        arm_results: FastHashMap::default(),
        pruned_if_arms: FastHashMap::default(),
        pruned_dead_exprs: Vec::new(),
        limits: StageLimits::default(),
        target_platform: zed_zir::TargetPlatform::host(),
        pe_cache: PeCache::new(),
        limit_error: None,
        deferred_limit_errors: Vec::new(),
        errored_nodes: FastHashSet::default(),
        guard_feeders: None,
    };
    if let Some(Decl::Expr(top_e)) = parsed.arena.decl(parsed.top_decls[2]) {
        assert!(matches!(
            exec.check_top_expr(*top_e),
            CheckOutcome::Poisoned
        ));
        ran += 1;
    }

    let f_decl = parsed.top_decls[3];
    if let Some(Decl::Function { body, .. }) = parsed.arena.decl(f_decl) {
        assert!(matches!(
            exec.check_fn_body(f_decl, resolved.decl_def(f_decl), *body),
            CheckOutcome::Poisoned
        ));
        ran += 1;
    }

    let g_decl = parsed.top_decls[4];
    if let Some(Decl::Function { body: g_body, .. }) = parsed.arena.decl(g_decl)
        && let Some(Expr::If { then_branch, .. }) = parsed.arena.expr(*g_body)
    {
        assert!(matches!(
            exec.check_arm_node(CompileNodeId(0), g_decl, *then_branch),
            CheckOutcome::Poisoned
        ));
        let g_out = apply_guard_decision(
            exec.env,
            &exec.inputs,
            &mut exec.arm_narrowings,
            &mut exec.arm_results,
            *g_body,
            None,
            None,
            GuardDecision::Blocked { blockers: vec![] },
        );
        assert!(matches!(g_out, PeOutcome::Poisoned));
        ran += 2;
    }
    assert_eq!(ran, 5);

    let blocked_diags = exec
        .env
        .diags
        .iter()
        .filter(|d| d.code == DiagCode("E_STAGE_BLOCKED_CHECK"))
        .count();
    assert_eq!(blocked_diags, 5);

    // Also cover defensive non-matching arms of `InterleavedExecutor` and `unit_env` helpers.
    let mut dummy_dag = CompileDag::new();
    let sig_n = dummy_dag.add_node(CompileNodeKind::Sig(k_def), "sig", Span::synthetic());
    assert!(matches!(
        crate::pe_barrier::DagExecutor::execute_pe(&mut exec, &dummy_dag, sig_n),
        PeOutcome::Residualized
    ));
    let _ = crate::unit_env::bind_fn_params(exec.env, &exec.inputs, b_decl);
    let _ = crate::unit_env::fn_return_ctx(exec.env, &exec.inputs, b_decl);
    assert!(matches!(
        exec.check_decl_node(zed_syntax::ast::DeclId(99_999), None),
        CheckOutcome::SettledDynamic
    ));
    let dummy_join = crate::dag_build::IfJoinInfo {
        if_expr: ExprId(99_999),
        wrapper_blocks: Vec::new(),
        is_root: true,
    };
    assert!(matches!(
        exec.check_if_join_node(sig_n, f_decl, None, &dummy_join),
        CheckOutcome::Poisoned
    ));
    assert!(matches!(
        exec.eval_bind_pe(&dummy_dag, sig_n, f_decl, None),
        PeOutcome::Residualized
    ));
    exec.record_limit_error(StageError::WorkLimitExceeded { limit: 1 });
    exec.record_limit_error(StageError::WorkLimitExceeded { limit: 2 });
    assert_eq!(
        exec.limit_error,
        Some(StageError::WorkLimitExceeded { limit: 1 })
    );
    // Cover non-If `propagate_arm_rel_conds` guard.
    propagate_arm_rel_conds(
        &exec.inputs,
        &mut exec.arm_rel_conds,
        sig_n,
        ExprId(99_999),
        None,
        None,
    );
    assert!(exec.arm_rel_conds.is_empty());
}

#[test]
fn scope_frames_empty_stack_guards_return_exact_bytes() {
    let mut scopes = crate::eval_ops::ScopeFrames::new();
    assert_eq!(scopes.pop_block(), 0);
    assert_eq!(scopes.pop_call(), 0);
    assert_eq!(scopes.pop_call(), 0);
    assert_eq!(
        scopes.bind_local(zed_intern::SymId(0), ConstVal::Unit, 16),
        16
    );
    // Exercise non-blocked pipeline + settled_zero_arg memory limit in `--lib` test binary.
    let mut interner = Interner::new();
    let ok_src = "\
k = 1 + 2;
a: int = 1;
x, y = (1, 2);
k + 1;
f(x: int) -> int = if k == 3 { x + k } else { x / 0 };
g(x: int) -> int = if x > 0 { x } else { -x };
h(xs: [int], i: int) -> int = if i < 0 { 0 } else if i >= xs.len { 0 } else { xs[i] };
";
    let st =
        crate::compile_unit_interleaved(FileId(99), ok_src, &mut interner, StageLimits::default())
            .expect("lib smoke staging ok");
    assert!(!st.typed.has_errors());
    assert_eq!(st.metrics.pruned_nodes, 1);

    let zsrc = "z() -> int = 123456;\nc = z();\n";
    let zp = parse_module(FileId(100), zsrc, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let zr = resolve_unit(&zp.arena, &zp.top_decls, &interner, &prelude);
    let mut zfns = PureFnTable::default();
    for &d in &zp.top_decls {
        zfns.register_decl(&zp.arena, &zr, d);
    }
    if let Some(zdef) = zr.decl_def(zp.top_decls[0]) {
        zfns.settled_zero_arg
            .insert(zdef, ConstVal::Int(zed_num::Int::from(123_456)));
    }
    if let Some(Decl::Bind { value, .. }) = zp.arena.decl(zp.top_decls[1]) {
        assert_eq!(
            eval_r1_expr(
                &zp.arena,
                &zr,
                &interner,
                *value,
                &FastHashMap::default(),
                &zfns,
                StageLimits {
                    work_limit: 100,
                    mem_limit_bytes: 18,
                },
            ),
            PeEvalOutcome::Residualized {
                reason: ResidualReason::MemoryLimitExceeded
            }
        );
    }
}

#[test]
fn stage_guard_diamond_bfs_merge_narrowings_and_both_live_unit_else() {
    let mut dag = CompileDag::new();
    let n0 = dag.add_node(CompileNodeKind::Sig(DefId(0)), "n0", Span::synthetic());
    let n1 = dag.add_node(CompileNodeKind::Sig(DefId(1)), "n1", Span::synthetic());
    let n2 = dag.add_node(CompileNodeKind::Sig(DefId(2)), "n2", Span::synthetic());
    let n3 = dag.add_node(CompileNodeKind::Sig(DefId(3)), "n3", Span::synthetic());
    // Diamond + PeOutcome + multi-target error set exercises all BFS and visited paths.
    dag.add_edge(n0, n1, EdgeKind::HardDep);
    dag.add_edge(n0, n2, EdgeKind::HardDep);
    dag.add_edge(n1, n3, EdgeKind::PeOutcome);
    dag.add_edge(n2, n3, EdgeKind::PeOutcome);
    let feeders = compute_guard_feeders(&dag);
    assert!(feeders[n0.index()] && feeders[n1.index()] && feeders[n2.index()]);
    let mut errored = FastHashSet::default();
    errored.insert(n1);
    errored.insert(n2);
    errored.insert(n3);
    let err = StageError::WorkLimitExceeded { limit: 3 };
    assert_eq!(
        check_stage_limit_errors(&dag, Some(err.clone()), vec![], &errored),
        Err(err.clone())
    );
    assert_eq!(
        check_stage_limit_errors(&dag, None, vec![(n0, err.clone())], &errored),
        Err(err)
    );

    // Exercise `merge_inherited_narrowings` (both `None` and `Some` prepending onto an arm).
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(101), "f(x: int) -> int = x;\n", &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: None,
    };
    let mut arm_narrowings: FastHashMap<CompileNodeId, Vec<(DefId, TypeId)>> =
        FastHashMap::default();
    arm_narrowings.insert(n1, vec![(DefId(2), env.arena.any)]);
    merge_inherited_narrowings(&mut arm_narrowings, None, Some(n1), Some(n2));
    merge_inherited_narrowings(
        &mut arm_narrowings,
        Some(vec![(DefId(1), env.arena.bool_ty)]),
        Some(n1),
        Some(n2),
    );
    assert_eq!(
        arm_narrowings.get(&n1),
        Some(&vec![
            (DefId(1), env.arena.bool_ty),
            (DefId(2), env.arena.any)
        ])
    );

    // Exercise `GuardDecision::BothLive` (both `else=None` and `then=None, else=Some`) + `TakeElse`.
    let any_ty = env.arena.any;
    let mut arm_results: FastHashMap<ExprId, Vec<TypeId>> = FastHashMap::default();
    let out = apply_guard_decision(
        &mut env,
        &inputs,
        &mut arm_narrowings,
        &mut arm_results,
        ExprId(0),
        Some(n1),
        None,
        GuardDecision::BothLive {
            then_narrowed: vec![(DefId(3), any_ty)],
            else_narrowed: vec![],
            then_singletons: vec![],
            else_singletons: vec![],
        },
    );
    assert!(matches!(out, PeOutcome::Residualized));
    assert_eq!(arm_results.get(&ExprId(0)), Some(&vec![env.arena.unit]));
    let out2 = apply_guard_decision(
        &mut env,
        &inputs,
        &mut arm_narrowings,
        &mut arm_results,
        ExprId(1),
        None,
        Some(n2),
        GuardDecision::BothLive {
            then_narrowed: vec![],
            else_narrowed: vec![(DefId(4), any_ty)],
            then_singletons: vec![],
            else_singletons: vec![],
        },
    );
    assert!(matches!(out2, PeOutcome::Residualized));
    let out3 = apply_guard_decision(
        &mut env,
        &inputs,
        &mut arm_narrowings,
        &mut arm_results,
        ExprId(2),
        Some(n1),
        None,
        GuardDecision::TakeElse {
            pruned_then: ExprId(0),
            from_static: true,
        },
    );
    assert!(matches!(out3, PeOutcome::PrunedArms { .. }));
    assert_eq!(arm_results.get(&ExprId(2)), Some(&vec![env.arena.unit]));
}
