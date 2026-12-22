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
