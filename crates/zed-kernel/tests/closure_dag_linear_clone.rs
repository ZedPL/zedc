//! Regression test proving `Value::Closure(Arc<Closure>)` prevents `O(2^D)`
//! heap/time blowup when capturing a deep multi-function lexical call DAG.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Prim, Term, TermArena, Value, eval};
use zed_num::Int;

#[test]
fn closure_capture_diamond_dag_is_linear_not_exponential() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let depth = 50usize;
    let p_sym = interner.intern("x");
    let fn_syms: Vec<_> = (0..=depth)
        .map(|i| interner.intern(&format!("f_{i}")))
        .collect();

    // f_0(x) = x + 1
    // f_1(x) = f_0(x)
    // f_k(x) = if x == 0 then f_{k-1}(0) else f_{k-2}(0)  (references BOTH f_{k-1} & f_{k-2}!)
    // Without Arc-shared Value::Closure, building Let f_0 .. Let f_50 clones ~2^50 closures!
    let mut defs = Vec::with_capacity(depth + 1);
    let x_var = arena.alloc(Term::Var(p_sym));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let f0_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![x_var, one],
    });
    defs.push((
        fn_syms[0],
        arena.alloc(Term::Lambda {
            params: vec![p_sym],
            body: f0_body,
        }),
    ));
    let f0_var = arena.alloc(Term::Var(fn_syms[0]));
    let f1_body = arena.alloc(Term::App {
        callee: f0_var,
        args: vec![x_var],
    });
    defs.push((
        fn_syms[1],
        arena.alloc(Term::Lambda {
            params: vec![p_sym],
            body: f1_body,
        }),
    ));
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    for k in 2..=depth {
        let cond = arena.alloc(Term::Prim {
            prim: Prim::Eq,
            args: vec![x_var, zero],
        });
        let a_ref = arena.alloc(Term::Var(fn_syms[k - 1]));
        let b_ref = arena.alloc(Term::Var(fn_syms[k - 2]));
        let then_br = arena.alloc(Term::App {
            callee: a_ref,
            args: vec![zero],
        });
        let else_br = arena.alloc(Term::App {
            callee: b_ref,
            args: vec![zero],
        });
        let body = arena.alloc(Term::If {
            cond,
            then_br,
            else_br,
        });
        defs.push((
            fn_syms[k],
            arena.alloc(Term::Lambda {
                params: vec![p_sym],
                body,
            }),
        ));
    }

    let top_ref = arena.alloc(Term::Var(fn_syms[depth]));
    let mut root = arena.alloc(Term::App {
        callee: top_ref,
        args: vec![zero],
    });
    for &(sym, lam) in defs.iter().rev() {
        root = arena.alloc(Term::Let {
            name: sym,
            value: lam,
            body: root,
        });
    }

    let mut env = BTreeMap::new();
    let res = eval(&arena, root, &mut env, atoms)
        .expect("50-deep diamond closure DAG must evaluate linearly");
    assert_eq!(res, Value::Int(Int::from(1)));
}
