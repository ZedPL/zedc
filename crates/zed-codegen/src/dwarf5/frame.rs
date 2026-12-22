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

struct PendingClifFunc {
    func_id: ClifFuncId,
    func: ir::Function,
    ctrl_plane: ControlPlane,
    optimize_clif: bool,
}

struct CompiledClifFunc {
    func_id: ClifFuncId,
    alignment: u64,
    bytes: Vec<u8>,
    relocs: Vec<ModuleReloc>,
}

fn codegen_thread_count() -> usize {
    if let Ok(raw) = std::env::var("ZED_CODEGEN_THREADS")
        && let Ok(n) = raw.trim().parse::<usize>()
    {
        return n.max(1);
    }
    std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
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
    Ok(CompiledClifFunc {
        func_id: job.func_id,
        alignment,
        bytes,
        relocs,
    })
}

/// Transparent [`ObjectModule`] wrapper that captures System V unwind metadata
/// when `capture_unwind` is enabled and compiles queued AOT functions across
/// CPU cores in deterministic insertion order when `capture_unwind` is disabled.
pub(crate) struct UnwindObjectModule {
    inner: ObjectModule,
    capture_unwind: bool,
    parallel_threads: usize,
    optimize_clif: bool,
    unwinds: FastHashMap<ClifFuncId, SysVUnwindInfo>,
    defined_or_queued: FastHashSet<ClifFuncId>,
    pending: Vec<PendingClifFunc>,
}

impl UnwindObjectModule {
    pub(crate) fn new(inner: ObjectModule, capture_unwind: bool) -> Self {
        let threads = if capture_unwind {
            1
        } else {
            codegen_thread_count()
        };
        Self::with_threads(inner, capture_unwind, threads)
    }

    pub(crate) fn with_threads(
        inner: ObjectModule,
        capture_unwind: bool,
        parallel_threads: usize,
    ) -> Self {
        Self {
            inner,
            capture_unwind,
            parallel_threads: if capture_unwind {
                1
            } else {
                parallel_threads.max(1)
            },
            optimize_clif: false,
            unwinds: FastHashMap::default(),
            defined_or_queued: FastHashSet::default(),
            pending: Vec::new(),
        }
    }

    pub(crate) const fn is_parallel(&self) -> bool {
        !self.capture_unwind && self.parallel_threads > 1
    }

    pub(crate) const fn set_optimize_clif(&mut self, enable: bool) {
        self.optimize_clif = enable;
    }

    fn flush_parallel(&mut self) -> BoxedModRes<()> {
        let pending = std::mem::take(&mut self.pending);
        if pending.is_empty() {
            return Ok(());
        }
        if pending.len() == 1 || self.parallel_threads <= 1 {
            let mut ctx = Context::new();
            for job in pending {
                let c = compile_pending_func(self.inner.isa(), &mut ctx, job)?;
                self.inner
                    .define_function_bytes(c.func_id, c.alignment, &c.bytes, &c.relocs)
                    .map_err(Box::new)?;
                ctx.clear();
            }
            return Ok(());
        }
        let isa = self.inner.isa();
        let n = pending.len();
        let workers = self.parallel_threads.min(n);
        // Greedy longest-processing-time (LPT) partitioning by IR instruction
        // count balances compile time across threads with zero Mutex/OnceLock.
        let mut indexed: Vec<(usize, usize, PendingClifFunc)> = pending
            .into_iter()
            .enumerate()
            .map(|(i, p)| (i, p.func.dfg.num_insts(), p))
            .collect();
        indexed.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let mut buckets: Vec<Vec<(usize, PendingClifFunc)>> =
            (0..workers).map(|_| Vec::new()).collect();
        let mut loads = vec![0usize; workers];
        for (idx, weight, job) in indexed {
            let best = loads
                .iter()
                .enumerate()
                .min_by_key(|&(_, &w)| w)
                .map_or(0, |(bi, _)| bi);
            loads[best] += weight.max(1);
            buckets[best].push((idx, job));
        }
        let batches: Vec<Vec<(usize, BoxedModRes<CompiledClifFunc>)>> = std::thread::scope(|s| {
            let handles: Vec<_> = buckets
                .into_iter()
                .map(|bucket| {
                    s.spawn(move || {
                        let mut ctx = Context::new();
                        let mut out = Vec::with_capacity(bucket.len());
                        for (idx, job) in bucket {
                            let res = compile_pending_func(isa, &mut ctx, job);
                            out.push((idx, res));
                            ctx.clear();
                        }
                        out
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().unwrap_or_default())
                .collect()
        });
        let mut ordered: Vec<Option<BoxedModRes<CompiledClifFunc>>> =
            (0..n).map(|_| None).collect();
        for batch in batches {
            for (idx, res) in batch {
                ordered[idx] = Some(res);
            }
        }
        for res in ordered.into_iter().flatten() {
            let c = res?;
            self.inner
                .define_function_bytes(c.func_id, c.alignment, &c.bytes, &c.relocs)
                .map_err(Box::new)?;
        }
        Ok(())
    }

    /// Compiles any queued parallel functions in deterministic insertion order,
    /// captures the target System V CIE, and finalizes the underlying [`ObjectProduct`].
    pub(crate) fn finish(
        mut self,
    ) -> BoxedModRes<(
        ObjectProduct,
        Option<CommonInformationEntry>,
        FastHashMap<ClifFuncId, SysVUnwindInfo>,
    )> {
        self.flush_parallel()?;
        let cie = self
            .capture_unwind
            .then(|| self.inner.isa().create_systemv_cie())
            .flatten();
        Ok((self.inner.finish(), cie, self.unwinds))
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
        if !self.capture_unwind && self.parallel_threads > 1 {
            let ir_func = std::mem::replace(&mut ctx.func, ir::Function::new());
            self.pending.push(PendingClifFunc {
                func_id: func,
                func: ir_func,
                ctrl_plane: ctrl_plane.clone(),
                optimize_clif: self.optimize_clif,
            });
            return Ok(());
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
                            let (_product, cie, unwinds) = wrapped.finish().unwrap();
                            assert!(cie.is_some());
                            assert_eq!(unwinds.len(), 1);
                            assert!(build_frame_table(None, &[], &unwinds).is_none());
                            assert!(
                                build_frame_table(cie, &[(fid2, 0), (fid, 1)], &unwinds).is_some()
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
                        let (_p2, cie2, u2) = UnwindObjectModule::new(ObjectModule::new(b2), true)
                            .finish()
                            .unwrap();
                        assert!(build_frame_table(cie2, &[(fid, 0)], &u2).is_none());
                    })
            });
        assert!(ok.is_some());
    }

    #[test]
    fn parallel_object_emission_is_bit_identical_to_serial() {
        let build_obj = |threads: usize| -> Vec<u8> {
            let isa = host_isa_pic(OptLevel::Speed).expect("host isa");
            let builder =
                ObjectBuilder::new(isa, "par_det".to_owned(), default_libcall_names()).unwrap();
            let mut m =
                UnwindObjectModule::with_threads(ObjectModule::new(builder), false, threads);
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
            let (prod, cie, unwinds) = m.finish().unwrap();
            assert!(cie.is_none());
            assert!(unwinds.is_empty());
            prod.emit().unwrap()
        };
        assert_eq!(build_obj(1), build_obj(4));
    }
}
