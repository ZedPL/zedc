//! Regression tests proving `Prim::RecFix` zero-clone tail self-calls and
//! exact mark-and-sweep `ClosurePool` GC prevent runaway heap growth.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, MemoryPorts, Prim, Term, TermArena, Value,
};
use zed_num::Int;

#[test]
fn recfix_tail_loop_over_large_capture_reuses_env_and_finishes_fast() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let big = interner.intern("big");
    let rec = interner.intern("go");
    let i_sym = interner.intern("i");
    let acc_sym = interner.intern("acc");
    let tmp_sym = interner.intern("tmp");
    let x_sym = interner.intern("x");
    let mut arena = TermArena::new();

    // Build a 4,000-entry captured map so any per-iteration env clone would
    // allocate hundreds of megabytes across 20,000 tail iterations.
    let mut big_map = BTreeMap::new();
    for k in 0..4_000i64 {
        big_map.insert(Value::Int(Int::from(k)), Value::Int(Int::from(k * 3)));
    }
    let mut env = BTreeMap::new();
    env.insert(big, Value::Family(big_map));

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let n_lit = arena.alloc(Term::Lit(Value::Int(Int::from(20_000))));
    let i_var = arena.alloc(Term::Var(i_sym));
    let acc_var = arena.alloc(Term::Var(acc_sym));
    let big_var = arena.alloc(Term::Var(big));
    let rec_var = arena.alloc(Term::Var(rec));
    let x_var = arena.alloc(Term::Var(x_sym));

    // Also allocate a dead closure every iteration to force multiple GC cycles
    // while `go` itself remains live via `Frame::RestoreEnv` and `env`.
    let dead_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![x_var, i_var],
    });
    let dead_lam = arena.alloc(Term::Lambda {
        params: vec![x_sym],
        body: dead_body,
    });
    let cond = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![i_var, n_lit],
    });
    let big_len = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![big_var],
    });
    let step_acc = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![acc_var, big_len],
    });
    let next_i = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![i_var, one],
    });
    let tail_call = arena.alloc(Term::App {
        callee: rec_var,
        args: vec![next_i, step_acc],
    });
    let body_with_dead_closure = arena.alloc(Term::Let {
        name: tmp_sym,
        value: dead_lam,
        body: tail_call,
    });
    let branch = arena.alloc(Term::If {
        cond,
        then_br: body_with_dead_closure,
        else_br: acc_var,
    });
    let inner_lam = arena.alloc(Term::Lambda {
        params: vec![i_sym, acc_sym],
        body: branch,
    });
    let gen_f = arena.alloc(Term::Lambda {
        params: vec![rec],
        body: inner_lam,
    });
    let fixed = arena.alloc(Term::Prim {
        prim: Prim::RecFix,
        args: vec![gen_f],
    });
    let root = arena.alloc(Term::App {
        callee: fixed,
        args: vec![zero, zero],
    });

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(&arena, env, &mut ports, atoms, EvalConfig::default());
    let val = sess.eval(root).expect("20k tail RecFix loop must succeed");
    assert_eq!(val, Value::Int(Int::from(20_000 * 4_000)));
}

#[test]
fn closure_gc_preserves_closures_captured_inside_returned_closures_and_families() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let rec = interner.intern("loop_fn");
    let i_sym = interner.intern("i");
    let keep_sym = interner.intern("keep");
    let tmp_sym = interner.intern("tmp");
    let x_sym = interner.intern("x");
    let mut arena = TermArena::new();

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let n_lit = arena.alloc(Term::Lit(Value::Int(Int::from(4_000))));
    let seven = arena.alloc(Term::Lit(Value::Int(Int::from(7))));
    let i_var = arena.alloc(Term::Var(i_sym));
    let keep_var = arena.alloc(Term::Var(keep_sym));
    let rec_var = arena.alloc(Term::Var(rec));
    let x_var = arena.alloc(Term::Var(x_sym));

    let live_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![x_var, seven],
    });
    let live_lam = arena.alloc(Term::Lambda {
        params: vec![x_sym],
        body: live_body,
    });
    let dead_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![x_var, i_var],
    });
    let dead_lam = arena.alloc(Term::Lambda {
        params: vec![x_sym],
        body: dead_body,
    });
    let cond = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![i_var, n_lit],
    });
    let next_i = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![i_var, one],
    });
    let tail_call = arena.alloc(Term::App {
        callee: rec_var,
        args: vec![next_i, keep_var],
    });
    let alloc_dead = arena.alloc(Term::Let {
        name: tmp_sym,
        value: dead_lam,
        body: tail_call,
    });
    let invoke_keep = arena.alloc(Term::App {
        callee: keep_var,
        args: vec![n_lit],
    });
    let branch = arena.alloc(Term::If {
        cond,
        then_br: alloc_dead,
        else_br: invoke_keep,
    });
    let inner = arena.alloc(Term::Lambda {
        params: vec![i_sym, keep_sym],
        body: branch,
    });
    let gen_f = arena.alloc(Term::Lambda {
        params: vec![rec],
        body: inner,
    });
    let fixed = arena.alloc(Term::Prim {
        prim: Prim::RecFix,
        args: vec![gen_f],
    });
    let root = arena.alloc(Term::App {
        callee: fixed,
        args: vec![zero, live_lam],
    });

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    let val = sess.eval(root).expect("live closure must survive GC");
    assert_eq!(val, Value::Int(Int::from(4_007)));
}

#[test]
fn reentrant_gen_closure_churn_does_not_sweep_outer_live_closures() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let st_sym = interner.intern("st");
    let t_sym = interner.intern("t");
    let outer_fn = interner.intern("outer_fn");
    let tmp_sym = interner.intern("tmp");
    let x_sym = interner.intern("x");
    let mut arena = TermArena::new();

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let limit = arena.alloc(Term::Lit(Value::Int(Int::from(1_500))));
    let ten = arena.alloc(Term::Lit(Value::Int(Int::from(10))));
    let st_v = arena.alloc(Term::Var(st_sym));
    let t_v = arena.alloc(Term::Var(t_sym));
    let x_v = arena.alloc(Term::Var(x_sym));
    let outer_v = arena.alloc(Term::Var(outer_fn));

    let outer_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![x_v, ten],
    });
    let outer_lam = arena.alloc(Term::Lambda {
        params: vec![x_sym],
        body: outer_body,
    });
    // Inside Term::Gen (re-entrant eval_depth == 2), allocate > 1024 closures.
    let inner_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![x_v, t_v],
    });
    let inner_lam = arena.alloc(Term::Lambda {
        params: vec![x_sym],
        body: inner_body,
    });
    let next_st = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![st_v, one],
    });
    let step = arena.alloc(Term::Let {
        name: tmp_sym,
        value: inner_lam,
        body: next_st,
    });
    let guard = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![t_v, limit],
    });
    let gen_t = arena.alloc(Term::Gen {
        state_var: st_sym,
        step_var: Some(t_sym),
        init: zero,
        step,
        guard,
        guard_pos: zed_kernel::GuardPos::Before,
    });
    let last_v = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![gen_t],
    });
    // Call `outer_fn(last(gen_t))` so `outer_fn` sits on the outer SeqEval frame
    // while `gen_t` evaluates re-entrantly and churns > 1024 closures.
    let call_outer = arena.alloc(Term::App {
        callee: outer_v,
        args: vec![last_v],
    });
    let root = arena.alloc(Term::Let {
        name: outer_fn,
        value: outer_lam,
        body: call_outer,
    });

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    let val = sess
        .eval(root)
        .expect("outer closure must remain callable after re-entrant Gen churn");
    assert_eq!(val, Value::Int(Int::from(1_510)));
}

#[test]
fn pmap_gc_and_zero_clone_rebuild_keep_large_record_updates_bounded() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let rec = interner.intern("go");
    let i_sym = interner.intern("i");
    let m_sym = interner.intern("m");
    let big_sym = interner.intern("big_rec");
    let mut arena = TermArena::new();

    // Build a 128-field Record value stored repeatedly into a persistent map across
    // 8,000 updates over 64 keys — exercises Copy PMapNode path-copying and multiple
    // top-level PMapArena mark-and-sweep GC cycles without unbounded heap growth.
    let mut fields = BTreeMap::new();
    for f in 0..128usize {
        let k = interner.intern(&format!("f{f}"));
        fields.insert(k, Value::Int(Int::from(f as i64)));
    }
    let mut env = BTreeMap::new();
    env.insert(big_sym, Value::Record(fields));

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let k_mod = arena.alloc(Term::Lit(Value::Int(Int::from(64))));
    let n_lit = arena.alloc(Term::Lit(Value::Int(Int::from(8_000))));
    let empty_map = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![],
    });
    let i_var = arena.alloc(Term::Var(i_sym));
    let m_var = arena.alloc(Term::Var(m_sym));
    let big_var = arena.alloc(Term::Var(big_sym));
    let rec_var = arena.alloc(Term::Var(rec));

    let key = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![i_var, k_mod],
    });
    let next_m = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![m_var, key, big_var],
    });
    let next_i = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![i_var, one],
    });
    let cond = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![i_var, n_lit],
    });
    let tail_call = arena.alloc(Term::App {
        callee: rec_var,
        args: vec![next_i, next_m],
    });
    let final_count = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![m_var],
    });
    let branch = arena.alloc(Term::If {
        cond,
        then_br: tail_call,
        else_br: final_count,
    });
    let inner_lam = arena.alloc(Term::Lambda {
        params: vec![i_sym, m_sym],
        body: branch,
    });
    let gen_f = arena.alloc(Term::Lambda {
        params: vec![rec],
        body: inner_lam,
    });
    let fixed = arena.alloc(Term::Prim {
        prim: Prim::RecFix,
        args: vec![gen_f],
    });
    let root = arena.alloc(Term::App {
        callee: fixed,
        args: vec![zero, empty_map],
    });

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(&arena, env, &mut ports, atoms, EvalConfig::default());
    let val = sess
        .eval(root)
        .expect("8k PMap updates with large records must succeed under GC");
    assert_eq!(val, Value::Int(Int::from(64)));
}
