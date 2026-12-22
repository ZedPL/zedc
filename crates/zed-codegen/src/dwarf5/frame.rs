//! DWARF5 Call Frame Information (`.debug_frame`) capture and table assembly.
//!
//! Wraps [`ObjectModule`] transparently during AOT compilation to record
//! Cranelift System V unwind instructions for each defined function without
//! altering public debug-metadata structs.

use cranelift_codegen::control::ControlPlane;
use cranelift_codegen::isa::unwind::UnwindInfo;
use cranelift_codegen::isa::unwind::systemv::UnwindInfo as SysVUnwindInfo;
use cranelift_codegen::{Context, ir, isa};
use cranelift_module::{
    DataDescription, DataId, FuncId as ClifFuncId, Linkage, Module, ModuleDeclarations,
    ModuleError, ModuleReloc, ModuleResult,
};
use cranelift_object::{ObjectModule, ObjectProduct};
use gimli::write::{Address, CommonInformationEntry, Expression, FrameTable};
use zed_hash::{FastHashMap, FastHashSet};

/// Machine-code byte size and resolved `(code_offset, SourceLoc)` pairs captured
/// during parallel Cranelift compilation for post-flush DWARF5 hydration.
pub(crate) type CompiledSrcLocs = (u32, Vec<(u32, ir::SourceLoc)>);

/// Finalized [`ObjectProduct`] together with captured System V CFI and deferred
/// per-function DWARF5 source locations.
pub(crate) struct FinishedObject {
    pub(crate) product: ObjectProduct,
    pub(crate) cie: Option<CommonInformationEntry>,
    pub(crate) unwinds: FastHashMap<ClifFuncId, SysVUnwindInfo>,
    pub(crate) srclocs: FastHashMap<ClifFuncId, CompiledSrcLocs>,
}

struct PendingClifFunc {
    func_id: ClifFuncId,
    func: ir::Function,
    ctrl_plane: ControlPlane,
    optimize_clif: bool,
    capture_debug: bool,
}

struct CompiledClifFunc {
    func_id: ClifFuncId,
    alignment: u64,
    bytes: Vec<u8>,
    relocs: Vec<ModuleReloc>,
    unwind: Option<SysVUnwindInfo>,
    srclocs: Option<CompiledSrcLocs>,
}

type BoxedModRes<T> = Result<T, Box<ModuleError>>;

fn compile_pending_func(
    isa: &dyn isa::TargetIsa,
    ctx: &mut Context,
    mut job: PendingClifFunc,
) -> BoxedModRes<CompiledClifFunc> {
    if job.optimize_clif {
        crate::code_inspect::clif_opt::optimize_clif_function(&mut job.func);
        crate::code_inspect::clif_opt_peephole::optimize_clif_peepholes(&mut job.func);
    }
    ctx.func = job.func;
    let alignment = u64::from(
        ctx.compile(isa, &mut job.ctrl_plane)
            .map_err(|e| Box::new(ModuleError::Compilation(e.inner)))?
            .buffer
            .min_alignment,
    );
    let compiled = ctx.compiled_code().ok_or_else(|| {
        Box::new(ModuleError::InvalidImportDefinition(
            "missing compiled code".to_owned(),
        ))
    })?;
    let relocs: Vec<ModuleReloc> = compiled
        .buffer
        .relocs()
        .iter()
        .map(|r| ModuleReloc::from_mach_reloc(r, &ctx.func, job.func_id))
        .collect();
    let bytes = compiled.buffer.data().to_vec();
    let (unwind, srclocs) = if job.capture_debug {
        let unwind = match compiled.create_unwind_info(isa) {
            Ok(Some(UnwindInfo::SystemV(sysv))) => Some(sysv),
            _ => None,
        };
        let code_size = bytes.len() as u32;
        let base = ctx.func.params.base_srcloc();
        let locs: Vec<(u32, ir::SourceLoc)> = compiled
            .buffer
            .get_srclocs_sorted()
            .iter()
            .map(|msl| {
                (
                    msl.start,
                    crate::ssa_lower_ext::resolve_mach_srcloc(msl.loc, base),
                )
            })
            .collect();
        (unwind, Some((code_size, locs)))
    } else {
        (None, None)
    };
    Ok(CompiledClifFunc {
        func_id: job.func_id,
        alignment,
        bytes,
        relocs,
        unwind,
        srclocs,
    })
}

/// Transparent [`ObjectModule`] wrapper that compiles queued AOT functions
/// across CPU cores in deterministic insertion order while capturing System V
/// unwind metadata and DWARF5 source locations whenever `capture_unwind` is set.
pub(crate) struct UnwindObjectModule {
    inner: ObjectModule,
    capture_unwind: bool,
    parallel_threads: usize,
    optimize_clif: bool,
    unwinds: FastHashMap<ClifFuncId, SysVUnwindInfo>,
    compiled_srclocs: FastHashMap<ClifFuncId, CompiledSrcLocs>,
    defined_or_queued: FastHashSet<ClifFuncId>,
    pending: Vec<PendingClifFunc>,
}

impl UnwindObjectModule {
    pub(crate) fn new(inner: ObjectModule, capture_unwind: bool) -> Self {
        Self::with_threads(inner, capture_unwind, zed_ds::par::compile_jobs())
    }

    pub(crate) fn with_threads(
        inner: ObjectModule,
        capture_unwind: bool,
        parallel_threads: usize,
    ) -> Self {
        Self {
            inner,
            capture_unwind,
            parallel_threads: parallel_threads.max(1),
            optimize_clif: false,
            unwinds: FastHashMap::default(),
            compiled_srclocs: FastHashMap::default(),
            defined_or_queued: FastHashSet::default(),
            pending: Vec::new(),
        }
    }

    pub(crate) const fn set_optimize_clif(&mut self, enable: bool) {
        self.optimize_clif = enable;
    }

    fn flush_parallel(&mut self) -> BoxedModRes<()> {
        let pending = std::mem::take(&mut self.pending);
        if pending.is_empty() {
            return Ok(());
        }
        let isa = self.inner.isa();
        let compiled_all = zed_ds::par::par_map_lpt_stateful(
            pending,
            |p| p.func.dfg.num_insts(),
            self.parallel_threads,
            2,
            Context::new,
            |ctx, job| {
                let res = compile_pending_func(isa, ctx, job);
                ctx.clear();
                res
            },
        )?;
        for c in compiled_all {
            self.inner
                .define_function_bytes(c.func_id, c.alignment, &c.bytes, &c.relocs)
                .map_err(Box::new)?;
            if let Some(sysv) = c.unwind {
                self.unwinds.insert(c.func_id, sysv);
            }
            if let Some(sl) = c.srclocs {
                self.compiled_srclocs.insert(c.func_id, sl);
            }
        }
        Ok(())
    }

    /// Compiles any queued parallel functions in deterministic insertion order,
    /// captures the target System V CIE, and finalizes the underlying [`ObjectProduct`].
    pub(crate) fn finish(mut self) -> BoxedModRes<FinishedObject> {
        self.flush_parallel()?;
        let cie = self
            .capture_unwind
            .then(|| self.inner.isa().create_systemv_cie())
            .flatten();
        Ok(FinishedObject {
            product: self.inner.finish(),
            cie,
            unwinds: self.unwinds,
            srclocs: self.compiled_srclocs,
        })
    }
}

impl Module for UnwindObjectModule {
    fn isa(&self) -> &dyn isa::TargetIsa {
        self.inner.isa()
    }

    fn declarations(&self) -> &ModuleDeclarations {
        self.inner.declarations()
    }

    fn declare_function(
        &mut self,
        name: &str,
        linkage: Linkage,
        signature: &ir::Signature,
    ) -> ModuleResult<ClifFuncId> {
        self.inner.declare_function(name, linkage, signature)
    }

    fn declare_anonymous_function(
        &mut self,
        signature: &ir::Signature,
    ) -> ModuleResult<ClifFuncId> {
        self.inner.declare_anonymous_function(signature)
    }

    fn declare_data(
        &mut self,
        name: &str,
        linkage: Linkage,
        writable: bool,
        tls: bool,
    ) -> ModuleResult<DataId> {
        self.inner.declare_data(name, linkage, writable, tls)
    }

    fn declare_anonymous_data(&mut self, writable: bool, tls: bool) -> ModuleResult<DataId> {
        self.inner.declare_anonymous_data(writable, tls)
    }

    fn define_function_with_control_plane(
        &mut self,
        func: ClifFuncId,
        ctx: &mut Context,
        ctrl_plane: &mut ControlPlane,
    ) -> ModuleResult<()> {
        if !self.defined_or_queued.insert(func) {
            let name = self
                .inner
                .declarations()
                .get_function_decl(func)
                .name
                .clone()
                .unwrap_or_else(|| format!("func_{}", func.as_u32()));
            return Err(ModuleError::DuplicateDefinition(name));
        }
        if self.parallel_threads > 1 {
            let ir_func = std::mem::replace(&mut ctx.func, ir::Function::new());
            self.pending.push(PendingClifFunc {
                func_id: func,
                func: ir_func,
                ctrl_plane: ctrl_plane.clone(),
                optimize_clif: self.optimize_clif,
                capture_debug: self.capture_unwind,
            });
            return Ok(());
        }
        if self.optimize_clif {
            crate::code_inspect::clif_opt::optimize_clif_function(&mut ctx.func);
            crate::code_inspect::clif_opt_peephole::optimize_clif_peepholes(&mut ctx.func);
        }
        self.inner
            .define_function_with_control_plane(func, ctx, ctrl_plane)?;
        if self.capture_unwind
            && let Some(code) = ctx.compiled_code()
            && let Ok(Some(UnwindInfo::SystemV(sysv))) = code.create_unwind_info(self.inner.isa())
        {
            self.unwinds.insert(func, sysv);
        }
        Ok(())
    }

    fn define_function_bytes(
        &mut self,
        func_id: ClifFuncId,
        alignment: u64,
        bytes: &[u8],
        relocs: &[ModuleReloc],
    ) -> ModuleResult<()> {
        self.inner
            .define_function_bytes(func_id, alignment, bytes, relocs)?;
        self.defined_or_queued.insert(func_id);
        Ok(())
    }

    fn define_data(&mut self, data_id: DataId, data: &DataDescription) -> ModuleResult<()> {
        self.inner.define_data(data_id, data)
    }
}

/// Builds a DWARF `.debug_frame` [`FrameTable`] from `cie` and per-function
/// System V unwind entries aligned with `sym_table` indices.
pub(crate) fn build_frame_table(
    cie: Option<CommonInformationEntry>,
    entries: &[(ClifFuncId, usize)],
    unwinds: &FastHashMap<ClifFuncId, SysVUnwindInfo>,
) -> Option<FrameTable> {
    let cie = cie?;
    let mut table = FrameTable::default();
    let cie_id = table.add_cie(cie);
    for &(clif_id, sym_idx) in entries {
        if let Some(sysv) = unwinds.get(&clif_id) {
            let addr = Address::Symbol {
                symbol: sym_idx,
                addend: 0,
            };
            table.add_fde(cie_id, sysv.to_fde(addr));
        }
    }
    (table.fde_count() > 0).then_some(table)
}

/// Returns the DWARF location expression `DW_OP_call_frame_cfa` for `DW_AT_frame_base`.
pub(crate) fn frame_base_cfa_expr() -> Expression {
    let mut expr = Expression::new();
    expr.op(gimli::DW_OP_call_frame_cfa);
    expr
}

#[cfg(test)]
mod tests {
    use cranelift_codegen::ir::InstBuilder;
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
    use cranelift_module::{Module, default_libcall_names};
    use cranelift_object::{ObjectBuilder, ObjectModule};

    use super::*;
    use crate::{OptLevel, host_isa_pic};

    fn make_ret_ctx(m: &UnwindObjectModule, sig: &ir::Signature) -> Context {
        let fe_cfg = m.isa().frontend_config();
        let mut ctx = m.make_context();
        ctx.func.signature = sig.clone();
        let mut fbc = FunctionBuilderContext::new();
        {
            let mut fb = FunctionBuilder::new(&mut ctx.func, &mut fbc);
            let entry = fb.create_block();
            fb.switch_to_block(entry);
            fb.seal_block(entry);
            fb.ins().return_(&[]);
            fb.finalize(fe_cfg);
        }
        ctx
    }

    #[test]
    fn unwind_module_delegates_anonymous_and_raw_bytes_definitions() {
        let ok = host_isa_pic(OptLevel::Fast)
            .ok()
            .and_then(|isa| {
                ObjectBuilder::new(isa, "frame_unit".to_owned(), default_libcall_names()).ok()
            })
            .and_then(|builder| {
                let mut wrapped = UnwindObjectModule::new(ObjectModule::new(builder), true);
                let sig = wrapped.make_signature();
                let _ = wrapped.declarations();
                let dd_ok = wrapped
                    .declare_anonymous_data(false, false)
                    .ok()
                    .map(|did| {
                        let mut dd = DataDescription::new();
                        dd.define(vec![0_u8].into_boxed_slice());
                        wrapped.define_data(did, &dd).is_ok()
                    });
                assert_eq!(dd_ok, Some(true));
                wrapped
                    .declare_anonymous_function(&sig)
                    .ok()
                    .and_then(|fid| {
                        assert!(wrapped.define_function_bytes(fid, 1, &[0xC3], &[]).is_ok());
                        wrapped.declare_anonymous_function(&sig).ok().map(|fid2| {
                            let mut ok_ctx = make_ret_ctx(&wrapped, &sig);
                            let mut dup_ctx = make_ret_ctx(&wrapped, &sig);
                            let mut ctrl = ControlPlane::default();
                            assert!(
                                wrapped
                                    .define_function_with_control_plane(
                                        fid2,
                                        &mut ok_ctx,
                                        &mut ctrl
                                    )
                                    .is_ok()
                            );
                            assert!(
                                wrapped
                                    .define_function_with_control_plane(
                                        fid,
                                        &mut dup_ctx,
                                        &mut ctrl
                                    )
                                    .is_err()
                            );
                            let fin = wrapped.finish().unwrap();
                            assert!(fin.cie.is_some());
                            assert_eq!(fin.unwinds.len(), 1);
                            assert!(build_frame_table(None, &[], &fin.unwinds).is_none());
                            assert!(
                                build_frame_table(fin.cie, &[(fid2, 0), (fid, 1)], &fin.unwinds)
                                    .is_some()
                            );
                            fid
                        })
                    })
            })
            .and_then(|fid| {
                host_isa_pic(OptLevel::Fast)
                    .ok()
                    .and_then(|isa2| {
                        ObjectBuilder::new(isa2, "empty_unit".to_owned(), default_libcall_names())
                            .ok()
                    })
                    .map(|b2| {
                        let fin2 = UnwindObjectModule::new(ObjectModule::new(b2), true)
                            .finish()
                            .unwrap();
                        assert!(build_frame_table(fin2.cie, &[(fid, 0)], &fin2.unwinds).is_none());
                    })
            });
        assert!(ok.is_some());
    }

    #[test]
    fn parallel_object_emission_is_bit_identical_to_serial() {
        let build_obj = |capture_unwind: bool, threads: usize| -> (Vec<u8>, usize, usize) {
            let isa = host_isa_pic(OptLevel::Speed).expect("host isa");
            let builder =
                ObjectBuilder::new(isa, "par_det".to_owned(), default_libcall_names()).unwrap();
            let mut m = UnwindObjectModule::with_threads(
                ObjectModule::new(builder),
                capture_unwind,
                threads,
            );
            let mut sig = m.make_signature();
            sig.params.push(ir::AbiParam::new(ir::types::I64));
            sig.returns.push(ir::AbiParam::new(ir::types::I64));
            let fe_cfg = m.isa().frontend_config();
            for i in 0..16_i64 {
                let fid = m
                    .declare_function(&format!("fn_{i}"), Linkage::Export, &sig)
                    .unwrap();
                let mut ctx = m.make_context();
                ctx.func.signature = sig.clone();
                let mut fbc = FunctionBuilderContext::new();
                {
                    let mut fb = FunctionBuilder::new(&mut ctx.func, &mut fbc);
                    fb.set_srcloc(ir::SourceLoc::new(i as u32));
                    let entry = fb.create_block();
                    fb.append_block_params_for_function_params(entry);
                    fb.switch_to_block(entry);
                    fb.seal_block(entry);
                    let x = fb.block_params(entry)[0];
                    let k = fb.ins().iconst(ir::types::I64, i * 17 + 3);
                    let y = fb.ins().iadd(x, k);
                    fb.ins().return_(&[y]);
                    fb.finalize(fe_cfg);
                }
                m.define_function(fid, &mut ctx).unwrap();
            }
            let fin = m.finish().unwrap();
            assert_eq!(fin.cie.is_some(), capture_unwind);
            let n_unw = fin.unwinds.len();
            let n_sl = fin.srclocs.len();
            (fin.product.emit().unwrap(), n_unw, n_sl)
        };
        let (b1, u1, _) = build_obj(false, 1);
        let (b4, u4, _) = build_obj(false, 4);
        assert_eq!(b1, b4);
        assert_eq!((u1, u4), (0, 0));
        let (d1, du1, _) = build_obj(true, 1);
        let (d4, du4, dsl4) = build_obj(true, 4);
        assert_eq!(d1, d4);
        assert_eq!(du1, 16);
        assert_eq!(du4, 16);
        assert_eq!(dsl4, 16);
    }
}
