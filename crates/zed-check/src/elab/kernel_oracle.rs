//! Evaluation entrypoints on [`KernelOracle`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, Commutes, EvalConfig, KernelError, MemoryPorts, Term, TermId, Value,
    eval_with_ports,
};
use zed_resolve::DefId;

use super::KernelOracle;

impl KernelOracle {
    /// Registers `"stdout"`, `"stderr"`, and `"log"` output ports on `ports`
    /// so `Term::Port(PortOp::Push)` statements execute cleanly in `zed-kernel`.
    pub fn register_stdio_outputs(ports: &mut MemoryPorts, interner: &mut Interner) {
        let stdout = interner.intern("stdout");
        let stderr = interner.intern("stderr");
        let log = interner.intern("log");
        ports.add_output(stdout, Commutes::None, None);
        ports.add_output(stderr, Commutes::None, None);
        ports.add_log(log);
    }

    /// Evaluates the module entry term (if present) using [`zed_kernel::eval_with_ports`].
    pub fn eval_entry(&self, interner: &mut Interner) -> Result<Option<Value>, KernelError> {
        let Some(entry) = self.entry else {
            return Ok(None);
        };
        let atoms = BuiltinAtoms::from_interner(interner);
        let mut ports = MemoryPorts::new();
        Self::register_stdio_outputs(&mut ports, interner);
        let v = eval_with_ports(
            &self.arena,
            entry,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default(),
        )?;
        Ok(Some(v))
    }

    /// Evaluates a named top-level function on concrete kernel argument values.
    pub fn eval_call(
        &self,
        func_name: SymId,
        args: &[Value],
        interner: &mut Interner,
    ) -> Result<Value, KernelError> {
        let mut ports = MemoryPorts::new();
        Self::register_stdio_outputs(&mut ports, interner);
        self.eval_call_with_ports(func_name, args, &mut ports, interner)
    }

    /// Evaluates a named top-level function against caller-supplied [`zed_kernel::PortHost`].
    pub fn eval_call_with_ports<P: zed_kernel::PortHost>(
        &self,
        func_name: SymId,
        args: &[Value],
        ports: &mut P,
        interner: &mut Interner,
    ) -> Result<Value, KernelError> {
        self.eval_call_with_ports_config(func_name, args, ports, interner, EvalConfig::default())
    }

    /// Evaluates a named top-level function with caller-supplied [`zed_kernel::PortHost`] and [`EvalConfig`].
    pub fn eval_call_with_ports_config<P: zed_kernel::PortHost>(
        &self,
        func_name: SymId,
        args: &[Value],
        ports: &mut P,
        interner: &mut Interner,
        config: EvalConfig,
    ) -> Result<Value, KernelError> {
        let sym = self
            .functions
            .iter()
            .find(|&&(n, _, _)| n == func_name)
            .map(|&(_, _, s)| s);
        self.eval_call_sym_with_ports(
            sym.ok_or(KernelError::UnboundVar(func_name))?,
            args,
            ports,
            interner,
            config,
        )
    }

    /// Evaluates a specific top-level callable [`DefId`] on concrete kernel argument values.
    pub fn eval_call_def(
        &self,
        def_id: DefId,
        args: &[Value],
        interner: &mut Interner,
    ) -> Result<Value, KernelError> {
        let sym = self
            .functions
            .iter()
            .find(|&&(_, d, _)| d == def_id)
            .map(|&(_, _, s)| s);
        let mut ports = MemoryPorts::new();
        Self::register_stdio_outputs(&mut ports, interner);
        self.eval_call_sym_with_ports(
            sym.ok_or(KernelError::UnboundVar(SymId(def_id.0)))?,
            args,
            &mut ports,
            interner,
            EvalConfig::default(),
        )
    }

    fn eval_call_sym_with_ports<P: zed_kernel::PortHost>(
        &self,
        fn_sym: SymId,
        args: &[Value],
        ports: &mut P,
        interner: &mut Interner,
        config: EvalConfig,
    ) -> Result<Value, KernelError> {
        let mut arena = self.arena.clone();
        let callee = arena.alloc(Term::Var(fn_sym));
        let arg_terms: Vec<TermId> = args
            .iter()
            .cloned()
            .map(|v| arena.alloc(Term::Lit(v)))
            .collect();
        let mut body = arena.alloc(Term::App {
            callee,
            args: arg_terms,
        });
        for &(sym, value) in self.preamble.iter().rev() {
            body = arena.alloc(Term::Let {
                name: sym,
                value,
                body,
            });
        }
        let atoms = BuiltinAtoms::from_interner(interner);
        eval_with_ports(&arena, body, &mut BTreeMap::new(), ports, atoms, config)
    }
}
