//! Idiomatic zero-magic audit for `zed/backend/{abi,gpu_full,mlir_llvm}/**`:
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! zero live heap objects and zero poison trips under `ZED_RT_ASSERT_UNIQUE=1`, and Core-0
//! hardware-PMU `1x -> 8x` scaling (`MustAllocate` + `ExpectZero`) with fail-closed negative
//! controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `UnexpectedZeroBytes`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn load_linked_file(rel_from_repo: &str) -> Result<String, Box<dyn Error>> {
    let p = repo_root().join(rel_from_repo);
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&p, &pkg)?;
    assert!(!ws.has_errors(), "{rel_from_repo}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn read_with_main(rel_from_repo: &str, main_tail: &str) -> Result<String, Box<dyn Error>> {
    let mut src = fs::read_to_string(repo_root().join(rel_from_repo))?;
    src.push('\n');
    src.push_str(main_tail);
    Ok(src)
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_standalone(rel_from_repo: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let src = fs::read_to_string(repo_root().join(rel_from_repo))?;
        Self::compile_source(rel_from_repo, &src, names)
    }

    fn compile_source(label: &str, src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let mut fids = Vec::with_capacity(names.len());
        for &nm in names {
            let sym = unit
                .interner
                .get(nm)
                .ok_or_else(|| format!("missing `{nm}`"))?;
            let fid = res
                .residual_module
                .funcs
                .iter_enumerated()
                .find_map(|(id, f)| (f.name == sym).then_some(id))
                .ok_or_else(|| format!("missing residual func `{nm}`"))?;
            fids.push((nm.to_string(), fid));
        }
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fids })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        self.fids
            .iter()
            .find_map(|(n, id)| (n == name).then_some(*id))
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn call_and_release(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn run_4way_src(tag: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, want, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{tag}: pre-PE JIT mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, want,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, want, "{tag}: AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: aot_size={} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert!(rep.max_check_executions <= 1);
    Ok(())
}

fn check_linear_int_kernel(
    label: &str,
    cm: &CompiledMod,
    fn_name: &str,
    n_small: usize,
) -> TestRes {
    let fid = cm.fid(fn_name)?;
    let rep = check_scaling_fresh(
        label,
        n_small,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let tag = call_and_release(&cm.jit, fid, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "{label}: work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep.work_ratio
    );
    Ok(())
}

fn check_o1_zero_alloc_kernel(
    label: &str,
    cm: &CompiledMod,
    fn_name: &str,
    ctx: &mut RtContext,
) -> TestRes {
    let fid = cm.fid(fn_name)?;
    let rep = check_scaling(
        label,
        128,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut acc = 0u64;
            for _ in 0..64 {
                acc ^= call_and_release(&cm.jit, fid, ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}

#[test]
fn audit_4way_idiom_backend_abi_gpu_mlir() -> TestRes {
    // 1. ABI 6-profile + call_frame & regalloc + sched split into two < 1 MB standalone ELFs
    let abi_src = load_linked_file("zed/backend/abi/self_test.zed")?;
    let abi_base = abi_src
        .rsplit_once("main() -> int =")
        .map_or(abi_src.as_str(), |(h, _)| h);
    let abi_p1 = format!(
        "{abi_base}\nmain() -> int = verify_all_6_abi_profiles() + verify_call_frames_and_roundtrips();\n"
    );
    run_4way_src("idiom_backend_abi_profiles_frame_4way", &abi_p1, "int:200")?;
    let abi_p2 = format!(
        "{abi_base}\nmain() -> int = verify_regalloc_and_par_copy() + verify_sched_and_cryptosafe();\n"
    );
    run_4way_src("idiom_backend_abi_ra_sched_4way", &abi_p2, "int:200")?;

    // 2. GPU DLPack bijective device/code atom dispatch + wire roundtrip
    let dlp_src = read_with_main(
        "zed/backend/gpu_full/dlpack.zed",
        r#"
main() -> int {
  ok_dev = dlp_is_valid_device_type(2) && !dlp_is_valid_device_type(99);
  ok_o1 = dlp_lookup_descriptor_o1(7) > 0;
  mt = dlp_build_managed(DlDevice(device_type: 2, device_id: 0), DlDataType(code: 2, bits: 32, lanes: 1), [4, 8], [], 0, 128, 1);
  ok_wire = if mt is DlManagedTensor {
    w = dlp_encode_managed_words(mt);
    match dlp_verify_encoded_words(w, 128) { 128 -> true, _ -> false }
  } else { false };
  if ok_dev && ok_o1 && ok_wire then 111 else 0
}
"#,
    )?;
    run_4way_src("idiom_backend_gpu_dlpack_4way", &dlp_src, "int:111")?;

    // 3. GPU Quant formats bijective QF_CARRIER atom dispatch + policy gate
    let qf_src = read_with_main(
        "zed/backend/gpu_full/quant_formats.zed",
        r#"
main() -> int {
  i0 = qf_carrier_info(0);
  i11 = qf_carrier_info(11);
  i15 = qf_carrier_info(15);
  ok_meta = i0.storage_only && i11.is_cdna3_fnuz && i15.storage_only && qf_desc_lookup_o1(11) > 100;
  ok_pol = match qf_check_policy(99, true, false, false) { #unknownFormat -> true, _ -> false };
  if ok_meta && ok_pol then 222 else 0
}
"#,
    )?;
    run_4way_src("idiom_backend_gpu_quant_4way", &qf_src, "int:222")?;

    // 4. MLIR/LLVM device_abi + pipeline bijective atom dispatch
    let dabi_src = read_with_main(
        "zed/backend/mlir_llvm/device_abi.zed",
        r#"
main() -> int {
  s_cuda = device_field_size(10, 7) else _ -> -1;
  s_metal = device_field_size(12, 7) else _ -> -1;
  s_bad = match device_field_size(10, 99) { #abiRejected -> 1, _ -> 0 };
  if s_cuda == 12 && s_metal == 16 && s_bad == 1 then 333 else 0
}
"#,
    )?;
    run_4way_src("idiom_backend_mlir_dabi_4way", &dabi_src, "int:333")?;

    let pipe_src = read_with_main(
        "zed/backend/mlir_llvm/pipeline.zed",
        r#"
main() -> int {
  ok_be = match pipeline_backend_kind(10) { 1 -> true, _ -> false };
  ok_blk = match pipeline_backend_kind(1) { #targetBlocker -> true, _ -> false };
  plan = pipeline_verify_and_plan(10, 4, 4, 1, 1, 1, 1024, 1024);
  ok_plan = if plan is GpuPipelinePlan { plan.deadlock_free && plan.sync_op_count == 12 } else { false };
  if ok_be && ok_blk && ok_plan then 444 else 0
}
"#,
    )?;
    run_4way_src("idiom_backend_mlir_pipeline_4way", &pipe_src, "int:444")
}

#[test]
fn audit_pmu_linear_scaling_backend_abi_gpu_mlir() -> TestRes {
    // 1. O(n) MustAllocate: gpu_full/tile_schedule.zed ts_bench_plan_batch_linear (64 -> 512)
    let ts_mod = CompiledMod::compile_standalone(
        "zed/backend/gpu_full/tile_schedule.zed",
        &["ts_bench_plan_batch_linear"],
    )?;
    check_linear_int_kernel(
        "idiom_gpu_tile_schedule_64_to_512",
        &ts_mod,
        "ts_bench_plan_batch_linear",
        64,
    )?;

    // 2. O(n) MustAllocate: gpu_full/quant_microscale.zed qm_bench_mxfp_pack_linear (32 -> 256)
    let qm_mod = CompiledMod::compile_standalone(
        "zed/backend/gpu_full/quant_microscale.zed",
        &["qm_bench_mxfp_pack_linear"],
    )?;
    check_linear_int_kernel(
        "idiom_gpu_quant_microscale_32_to_256",
        &qm_mod,
        "qm_bench_mxfp_pack_linear",
        32,
    )?;

    // 3. O(n) MustAllocate: gpu_full/kernel_verify.zed kv_bench_verify_spirv_linear (64 -> 512)
    let kv_mod = CompiledMod::compile_standalone(
        "zed/backend/gpu_full/kernel_verify.zed",
        &["kv_bench_verify_spirv_linear"],
    )?;
    check_linear_int_kernel(
        "idiom_gpu_kernel_verify_64_to_512",
        &kv_mod,
        "kv_bench_verify_spirv_linear",
        64,
    )?;

    // 4. O(n) MustAllocate: mlir_llvm/llvm_text.zed llvm_bench_emit_text_linear (32 -> 256)
    let ll_mod = CompiledMod::compile_standalone(
        "zed/backend/mlir_llvm/llvm_text.zed",
        &["llvm_bench_emit_text_linear"],
    )?;
    check_linear_int_kernel(
        "idiom_mlir_llvm_text_32_to_256",
        &ll_mod,
        "llvm_bench_emit_text_linear",
        32,
    )
}

#[test]
fn audit_pmu_o1_expect_zero_backend_abi_gpu_mlir() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. O(1) ExpectZero: abi/spec.zed abi_o1_profile_probe
    let abi_src = format!(
        "{}\nbench_abi_o1(n: int) -> int = abi_o1_profile_probe(n, false);\n",
        load_linked_file("zed/backend/abi/spec.zed")?
    );
    let abi_mod = CompiledMod::compile_source("abi_spec_o1", &abi_src, &["bench_abi_o1"])?;
    check_o1_zero_alloc_kernel(
        "idiom_abi_profile_probe_o1",
        &abi_mod,
        "bench_abi_o1",
        &mut ctx,
    )?;

    // 2. O(1) ExpectZero: gpu_full/dlpack.zed dlp_lookup_descriptor_o1
    let dlp_mod = CompiledMod::compile_standalone(
        "zed/backend/gpu_full/dlpack.zed",
        &["dlp_lookup_descriptor_o1"],
    )?;
    check_o1_zero_alloc_kernel(
        "idiom_gpu_dlpack_o1",
        &dlp_mod,
        "dlp_lookup_descriptor_o1",
        &mut ctx,
    )?;

    // 3. O(1) ExpectZero: gpu_full/quant_formats.zed qf_desc_lookup_o1
    let qf_mod = CompiledMod::compile_standalone(
        "zed/backend/gpu_full/quant_formats.zed",
        &["qf_desc_lookup_o1"],
    )?;
    check_o1_zero_alloc_kernel("idiom_gpu_quant_o1", &qf_mod, "qf_desc_lookup_o1", &mut ctx)?;

    // 4. O(1) ExpectZero: mlir_llvm/targets.zed targets_bench_o1_lookup
    let tgt_mod = CompiledMod::compile_standalone(
        "zed/backend/mlir_llvm/targets.zed",
        &["targets_bench_o1_lookup"],
    )?;
    check_o1_zero_alloc_kernel(
        "idiom_mlir_targets_o1",
        &tgt_mod,
        "targets_bench_o1_lookup",
        &mut ctx,
    )?;

    // 5. O(1) ExpectZero: mlir_llvm/device_abi.zed device_abi_bench_o1_lookup
    let dabi_mod = CompiledMod::compile_standalone(
        "zed/backend/mlir_llvm/device_abi.zed",
        &["device_abi_bench_o1_lookup"],
    )?;
    check_o1_zero_alloc_kernel(
        "idiom_mlir_dabi_o1",
        &dabi_mod,
        "device_abi_bench_o1_lookup",
        &mut ctx,
    )
}

#[test]
fn audit_pmu_negative_controls_backend_abi_gpu_mlir() -> TestRes {
    // 1. Fail-closed negative control 1: WorkLimitExceeded (deliberate O(n^2))
    let neg_quad = check_scaling(
        "idiom_backend_neg_ctrl_quadratic",
        100,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 2. Fail-closed negative control 2: UnexpectedAllocation under ExpectZero
    let neg_alloc = check_scaling(
        "idiom_backend_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Fail-closed negative control 3: UnexpectedZeroBytes under MustAllocate
    let neg_zero = check_scaling(
        "idiom_backend_neg_ctrl_zero_bytes",
        128,
        3,
        |n| n,
        |&n| black_box((n as u64).wrapping_mul(31)),
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
