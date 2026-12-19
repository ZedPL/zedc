//! Idiomatic zero-magic audit for `zed/backend/wasm/**` and `zed/backend/wasm_full/**`:
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! bit-exact Wasm32/WASI/SIMD128 binary emission, zero live heap objects + zero poison trips under
//! `ZED_RT_ASSERT_UNIQUE=1`, and Core-0 hardware-PMU `1x -> 8x` scaling (`MustAllocate`, `ExpectZero`)
//! with fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn link_wasm_full_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed_idiom_wasm_{tag}_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let src_dir = repo_root().join("zed/backend/wasm_full");
    fs::copy(src_dir.join("zed.manifest"), dir.join("zed.manifest"))?;
    for ent in fs::read_dir(&src_dir)? {
        let ent = ent?;
        let p = ent.path();
        if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, dir.join(ent.file_name()))?;
        }
    }
    let entry = dir.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_standalone(rel: &str, extra: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let base = fs::read_to_string(repo_root().join(rel))?;
        let src = format!("{base}\n{extra}\n");
        Self::compile_source(rel, &src, names)
    }

    fn compile_wasm_full(tag: &str, entry: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let src = link_wasm_full_driver(tag, entry)?;
        Self::compile_source(tag, &src, names)
    }

    fn compile_source(label: &str, src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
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

fn alloc_ints(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(vals.len());
    for &v in vals {
        elems.push(OwnedWord::from_scalar(Word::int(v))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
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
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, want, "{tag} kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{tag} pre-PE JIT mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, want,
        "{tag} post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, want, "{tag} AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: aot_size={} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert!(rep.max_check_executions <= 1);
    Ok(())
}

fn assert_linear_report(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "{}: work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= LINEAR_CAP,
            "{}: bytes_ratio={br:.2} > {LINEAR_CAP:.2}",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn audit_4way_idiom_wasm_standalone_modules() -> TestRes {
    let bin_src = format!(
        "{}\nmain() -> int {{\n  h = wasm_bin_header();\n  h_ok = h.len == 8 && (h[0] else #outOfBounds -> -1) == 0 && (h[1] else #outOfBounds -> -1) == 97 && (h[4] else #outOfBounds -> -1) == 1;\n  if h_ok && wasm_bin_self_check() > 0 then 0 else 1\n}}\n",
        fs::read_to_string(repo_root().join("zed/backend/wasm/binary.zed"))?
    );
    run_4way_src("idiom_wasm_binary_4way", &bin_src, "int:0")?;

    let gc_src = format!(
        "{}\nmain() -> int {{\n  m = wasm_gc_emit_demo_module();\n  h_ok = m.len > 60 && (m[1] else #outOfBounds -> -1) == 97 && (m[3] else #outOfBounds -> -1) == 109;\n  if h_ok && wasm_gc_self_check() > 0 then 0 else 1\n}}\n",
        fs::read_to_string(repo_root().join("zed/backend/wasm/gc.zed"))?
    );
    run_4way_src("idiom_wasm_gc_4way", &gc_src, "int:0")?;

    let wasi_src = format!(
        "{}\nmain() -> int {{\n  a0 = wasm_wasi_browser_export_arity(0) else #invalidExport -> -1;\n  a4 = wasm_wasi_browser_export_arity(4) else #invalidExport -> -1;\n  bad = match wasm_wasi_browser_export_arity(99) {{ #invalidExport -> 1, _ -> 0 }};\n  if a0 == 0 && a4 == 2 && bad == 1 && wasm_wasi_self_check() > 0 then 0 else 1\n}}\n",
        fs::read_to_string(repo_root().join("zed/backend/wasm/wasi.zed"))?
    );
    run_4way_src("idiom_wasm_wasi_4way", &wasi_src, "int:0")?;

    let intr_src = format!(
        "{}\nmain() -> int = if wasm_intrinsics_self_check() == 1 then 0 else 1;\n",
        fs::read_to_string(repo_root().join("zed/backend/wasm/intrinsics.zed"))?
    );
    run_4way_src("idiom_wasm_intrinsics_4way", &intr_src, "int:0")?;

    let is_src = format!(
        "{}\nmain() -> int = if wasm_interval_set_self_check() == 1 then 0 else 1;\n",
        fs::read_to_string(repo_root().join("zed/backend/wasm/interval_set.zed"))?
    );
    run_4way_src("idiom_wasm_interval_set_4way", &is_src, "int:0")?;

    let sw_src = format!(
        "{}\nmain() -> int = if wasm_switch_self_check() == 1 then 0 else 1;\n",
        fs::read_to_string(repo_root().join("zed/backend/wasm/switch_br_table.zed"))?
    );
    run_4way_src("idiom_wasm_switch_4way", &sw_src, "int:0")?;
    Ok(())
}

#[test]
fn audit_4way_idiom_wasm_full_suite() -> TestRes {
    let drv_core = r#"
import consts.{WASM_CM_SEC, WASM_OP, WASM_SEC};
import opcodes_ext.{SIMD_OP};
import simd128_lower.{SIMD128_LANE_BYTES, SIMD_I8X16_BITMASK};
import wasip2.{component_header, wasip2_self_check};

main() -> int {
  wasi_ok = wasip2_self_check() > 0 && component_header().len == 8;
  simd_ok = SIMD128_LANE_BYTES() == 16 && SIMD_I8X16_BITMASK() == SIMD_OP[#i8x16Bitmask];
  sec_rt = match WASM_SEC.inv[WASM_SEC[#code]] { #code -> true, _ -> false };
  cm_rt = match WASM_CM_SEC.inv[WASM_CM_SEC[#canon]] { #canon -> true, _ -> false };
  op_rt = match WASM_OP.inv[WASM_OP[#i32LtS]] { #i32LtS -> true, _ -> false };
  if wasi_ok && simd_ok && sec_rt && cm_rt && op_rt then 0 else 1
}
"#;
    let src_core = link_wasm_full_driver("idiom_wasm_full_core", drv_core)?;
    run_4way_src("idiom_wasm_full_core", &src_core, "int:0")?;

    let drv_gc = r#"
import audit_regressions.{test_wasmgc_abstract_ref_subtyping};
main() -> int = if test_wasmgc_abstract_ref_subtyping() then 0 else 1;
"#;
    let src_gc = link_wasm_full_driver("idiom_wasm_full_gc", drv_gc)?;
    run_4way_src("idiom_wasm_full_gc", &src_gc, "int:0")
}

#[test]
fn audit_pmu_idiom_wasm_linear_scaling_1x_to_8x() -> TestRes {
    // 1. zed/backend/wasm/binary.zed: linear SLEB128 opcode stream emission (64 -> 512)
    let bin_mod = CompiledMod::compile_standalone(
        "zed/backend/wasm/binary.zed",
        "bench_bin(n: int) -> int = wasm_bin_bench_encode_stream(n).len;",
        &["bench_bin"],
    )?;
    let fid_bin = bin_mod.fid("bench_bin")?;
    let rep_bin = check_scaling_fresh(
        "idiom_wasm_bin_encode_stream_64_to_512",
        64,
        3,
        |n| (n, RtContext::new(DEFAULT_STACK_LIMIT)),
        |(n, mut ctx)| {
            let arg = OwnedWord::int(n as i64);
            let tag = call_and_release(&bin_mod.jit, fid_bin, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert_linear_report(&rep_bin)?;

    // 2. zed/backend/wasm/intrinsics.zed: linear gated batch emission (32 -> 256, pre-allocated outside closure)
    let intr_mod = CompiledMod::compile_standalone(
        "zed/backend/wasm/intrinsics.zed",
        "bench_ti(ids: [int]) -> int = wasm_ti_emit_batch(ids, 1048576);",
        &["bench_ti"],
    )?;
    let fid_ti = intr_mod.fid("bench_ti")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let ids_sm: Vec<i64> = (0..32).map(|i| [0, 1, 2, 3, 4, 7, 9, 24][i % 8]).collect();
    let ids_lg: Vec<i64> = (0..256).map(|i| [0, 1, 2, 3, 4, 7, 9, 24][i % 8]).collect();
    let arr_sm = alloc_ints(&mut ctx, &ids_sm)?;
    let arr_lg = alloc_ints(&mut ctx, &ids_lg)?;
    let rep_ti = check_scaling(
        "idiom_wasm_intrinsics_batch_32_to_256",
        32,
        3,
        |n| n == 32,
        |&is_sm| {
            let arg = if is_sm { &arr_sm } else { &arr_lg };
            call_and_release(&intr_mod.jit, fid_ti, &mut ctx, &[arg])
        },
    )?;
    ctx.heap.release(arr_sm)?;
    ctx.heap.release(arr_lg)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    assert_linear_report(&rep_ti)?;

    // 3. zed/backend/wasm_full: linear LEB128 + section framing (64 -> 512)
    let wf_mod = CompiledMod::compile_wasm_full(
        "idiom_wf_linear",
        r#"
import consts.{WASM_SEC};
import leb128.{encode_uleb32};
import sections.{frame_section};
bench_wf_sec(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  pl = encode_uleb32(i * 19 + 5) else #lebBoundsError -> [];
  sec = frame_section(WASM_SEC[#custom], pl) else #wasmSectionBounds -> [];
  acc' = acc + sec.len;
}.acc;
"#,
        &["bench_wf_sec"],
    )?;
    let fid_wf = wf_mod.fid("bench_wf_sec")?;
    let rep_wf = check_scaling_fresh(
        "idiom_wasm_full_frame_section_64_to_512",
        64,
        3,
        |n| (n, RtContext::new(DEFAULT_STACK_LIMIT)),
        |(n, mut ctx)| {
            let arg = OwnedWord::int(n as i64);
            let tag = call_and_release(&wf_mod.jit, fid_wf, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert_linear_report(&rep_wf)?;
    Ok(())
}

#[test]
fn audit_pmu_idiom_wasm_bimap_o1_and_negative_controls() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. O(1) ExpectZero: wasm/wasi.zed BiMap lookup `wasm_wasi_browser_export_arity`
    let wasi_mod = CompiledMod::compile_standalone(
        "zed/backend/wasm/wasi.zed",
        "bench_wasi_o1(x: int) -> int = wasm_wasi_browser_export_arity(x mod 5) else #invalidExport -> -1;",
        &["bench_wasi_o1"],
    )?;
    let fid_wasi = wasi_mod.fid("bench_wasi_o1")?;
    let rep_wasi = check_scaling(
        "idiom_wasm_wasi_bimap_o1_zero_alloc",
        64,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc ^= call_and_release(&wasi_mod.jit, fid_wasi, &mut ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep_wasi.metric, WorkMetric::RetiredInstructions));
    rep_wasi.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_wasi.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. O(1) ExpectZero: wasm_full/consts.zed BiMap inverse lookup `WASM_SEC.inv`
    let wf_o1 = CompiledMod::compile_wasm_full(
        "idiom_wf_o1",
        r#"
import consts.{WASM_SEC};
bench_sec_inv_o1(x: int) -> int = match WASM_SEC.inv[x mod 13] {
  #custom -> 0, #type -> 1, #import -> 2, #function -> 3, #table -> 4, #memory -> 5,
  #global -> 6, #export -> 7, #start -> 8, #element -> 9, #code -> 10, #data -> 11,
  #dataCount -> 12,
};
"#,
        &["bench_sec_inv_o1"],
    )?;
    let fid_sec = wf_o1.fid("bench_sec_inv_o1")?;
    let rep_sec = check_scaling(
        "idiom_wasm_full_sec_bimap_o1_zero_alloc",
        64,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc ^= call_and_release(&wf_o1.jit, fid_sec, &mut ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep_sec.metric, WorkMetric::RetiredInstructions));
    rep_sec.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_sec.assert_bytes(BytesExpectation::ExpectZero)?;

    // 3. Fail-closed negative control 1: WorkLimitExceeded (deliberate O(n^2))
    let neg_quad = check_scaling(
        "idiom_wasm_neg_ctrl_quadratic",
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

    // 4. Fail-closed negative control 2: UnexpectedAllocation under ExpectZero
    let neg_alloc = check_scaling(
        "idiom_wasm_neg_ctrl_unexpected_alloc",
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

    // 5. Fail-closed negative control 3: UnexpectedZeroBytes under MustAllocate
    assert!(matches!(
        rep_wasi.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}
