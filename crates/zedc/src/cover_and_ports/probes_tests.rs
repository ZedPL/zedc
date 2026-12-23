//! Native kernel failure-handler coverage, including its ordinary passthrough path.
#![forbid(unsafe_code)]
use super::*;
use zed_kernel::{BuiltinAtoms, MemoryPorts, eval_with_ports};
use zed_span::BytePos;

#[test]
fn kernel_else_emits_only_when_its_handler_executes() {
    let source = "recover(x: int | #bad) -> int = x else #bad -> 7;";
    let mut unit =
        crate::repl::native::check("handler.zed", source, zed_driver::SyntaxMode::Legacy).unwrap();
    let file = unit.file_id;
    let bad = unit.interner.intern("bad");
    let arg = unit.interner.intern("x");
    let port = unit.interner.intern("<coverage>");
    let atoms = BuiltinAtoms::from_interner(&mut unit.interner);
    let at = |byte: usize| Span::new(file, BytePos(byte as u32), BytePos(byte as u32 + 1));
    let arena = &mut unit.staged.elaborated.as_mut().unwrap().kernel.arena;
    let expr = arena.alloc_spanned(Term::Var(arg), at(source.find("x else").unwrap()));
    let fallback = arena.alloc_spanned(
        Term::Lit(Value::Int(7.into())),
        at(source.find('7').unwrap()),
    );
    let root = arena.alloc_spanned(
        Term::Else {
            expr,
            atoms: vec![bad],
            bind: None,
            fallback,
        },
        at(source.find("else").unwrap()),
    );
    let (traced, sites) = instrument(&unit, source.len(), port).unwrap();
    let site_id = sites.len() - 1;
    assert_eq!(sites[site_id].start_byte, source.find('7').unwrap() as u32);
    let mut ports = MemoryPorts::new();
    ports.add_log(port);
    let mut env = std::collections::BTreeMap::from([(arg, Value::Int(3.into()))]);
    assert_eq!(
        eval_with_ports(
            &traced,
            root,
            &mut env,
            &mut ports,
            atoms,
            Default::default()
        )
        .unwrap(),
        Value::Int(3.into())
    );
    assert!(ports.output_entries(port).is_empty());
    env.insert(
        arg,
        Value::Atom {
            name: bad,
            payload: Vec::new(),
        },
    );
    assert_eq!(
        eval_with_ports(
            &traced,
            root,
            &mut env,
            &mut ports,
            atoms,
            Default::default()
        )
        .unwrap(),
        Value::Int(7.into())
    );
    assert_eq!(
        ports.output_entries(port)[0].value,
        Value::Int((site_id as i64).into())
    );
}

#[test]
fn else_handler_and_shift_prelude_emit_no_phantom_branches() {
    let source = concat!(
        "recover(x: int | #bad) -> int = x else #bad -> 7;\n",
        "shift_bits(x: int) -> int = bitOr(shl(x, 1), shr(x, 2));\n",
    );
    let mut unit =
        crate::repl::native::check("phantom.zed", source, zed_driver::SyntaxMode::DotAssign)
            .unwrap();
    let port = unit.interner.intern("<coverage>");
    let (_traced, sites) = instrument(&unit, source.len(), port).unwrap();
    let recover_branches: Vec<_> = sites
        .iter()
        .filter(|s| s.func == "recover" && s.kind == "branch")
        .collect();
    assert_eq!(
        recover_branches.len(),
        2,
        "else #bad -> 7 must produce exactly 2 branches (handler + passthrough), got {}",
        recover_branches.len()
    );
    let shift_branches: Vec<_> = sites
        .iter()
        .filter(|s| s.func == "shift_bits" && s.kind == "branch")
        .collect();
    assert!(
        shift_branches.is_empty(),
        "shl/shr prelude calls must not inject synthetic user branch sites, got {}",
        shift_branches.len()
    );
}

#[test]
fn function_entry_uses_decl_span_and_skips_synthetic_zir_matches() {
    use zed_kernel::{DiscardMode, MatchArm, Pattern};

    let source = "add_one(x: int) -> int {\n    y = x + 1;\n    y\n}\n";
    let mut unit =
        crate::repl::native::check("fn_span.zed", source, zed_driver::SyntaxMode::DotAssign)
            .unwrap();
    let port = unit.interner.intern("<coverage>");
    let (_traced, sites) = instrument(&unit, source.len(), port).unwrap();
    let fn_site = sites
        .iter()
        .find(|s| s.func == "add_one" && s.kind == "function")
        .expect("add_one function site");
    assert_eq!(fn_site.start_byte, 0, "function site must start at decl");
    assert_eq!(fn_site.line, 1);
    assert_eq!(fn_site.end_line, 4);

    // Build synthetic `AtomTag`, `AtomPayload`, and `Discard` guard `Term::Match` nodes
    // matching `zir_to_kernel_coll::{lower_atom_access, lower_discard_prim}` and confirm
    // `is_synthetic_zir_match` rejects them while preserving ordinary user `match` nodes.
    let mut arena = TermArena::new();
    let tag_a = SymId(1);
    let tag_b = SymId(2);
    let bind_p = SymId(100);
    let scrut = arena.alloc(Term::Var(SymId(50)));
    let lit_a = arena.alloc(Term::Lit(Value::atom(tag_a)));
    let lit_b = arena.alloc(Term::Lit(Value::atom(tag_b)));
    let var_p = arena.alloc(Term::Var(bind_p));
    let lit_unit = arena.alloc(Term::Lit(Value::Unit));
    let lit_int = arena.alloc(Term::Lit(Value::Int(9.into())));
    let disc = arena.alloc(Term::Discard {
        source: scrut,
        key_var: SymId(101),
        val_var: SymId(102),
        pred: lit_int,
        mode: DiscardMode::Shallow,
    });

    let atom_tag_arms = vec![
        MatchArm {
            pattern: Pattern::Atom {
                name: tag_a,
                payload: vec![Pattern::Wildcard],
            },
            body: lit_a,
        },
        MatchArm {
            pattern: Pattern::Atom {
                name: tag_b,
                payload: vec![Pattern::Wildcard],
            },
            body: lit_b,
        },
        MatchArm {
            pattern: Pattern::Wildcard,
            body: scrut,
        },
    ];
    assert!(is_synthetic_zir_match(&arena, scrut, &atom_tag_arms));

    let atom_payload_arms = vec![
        MatchArm {
            pattern: Pattern::Atom {
                name: tag_a,
                payload: vec![Pattern::Bind(bind_p)],
            },
            body: var_p,
        },
        MatchArm {
            pattern: Pattern::Wildcard,
            body: lit_unit,
        },
    ];
    assert!(is_synthetic_zir_match(&arena, scrut, &atom_payload_arms));

    let discard_guard_arms = vec![
        MatchArm {
            pattern: Pattern::AnyAtom(Some(bind_p)),
            body: var_p,
        },
        MatchArm {
            pattern: Pattern::Wildcard,
            body: disc,
        },
    ];
    assert!(is_synthetic_zir_match(&arena, scrut, &discard_guard_arms));

    // A genuine user match returning a constant integer must NOT be filtered out.
    let user_arms = vec![
        MatchArm {
            pattern: Pattern::Atom {
                name: tag_a,
                payload: vec![Pattern::Wildcard],
            },
            body: lit_int,
        },
        MatchArm {
            pattern: Pattern::Wildcard,
            body: scrut,
        },
    ];
    assert!(!is_synthetic_zir_match(&arena, scrut, &user_arms));
}
