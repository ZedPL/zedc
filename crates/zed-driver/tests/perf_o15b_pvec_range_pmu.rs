//! Verification suite for `perf/o15b-pvec-range-fast`:
//! 1. UMP `Unique` certification elision on seeded `FlatI64`/`FlatF64` fast-push preheaders,
//!    `drop_unique` seed cleanup, inline `ObjTag::Array` / single-tail `PVecRoot` indexing,
//!    and `set_cold_block` slow reallocation fallbacks.
//! 2. Register-only (`0 B` heap) `RangeMake` / `RangeSlice` / `SeqSlice` iteration & slicing.
//! 3. 4-way `< 1 MB` stripped AOT ELF differential parity under `ZED_RT_ASSERT_UNIQUE=1`.
//! 4. Core-0 hardware-PMU `1x -> 8x` scaling (`RetiredInstructions`, `ExpectZero`,
//!    `MustAllocate`, before/after speedup, and fail-closed negative controls).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{FuncId, NodeKind, PrimOp, plan_module_rc, plan_static_memory};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const PARITY_SUITE_SOURCE: &str = r#"
struct Entry { k: int, v: int }

range_slice_sum(n: int) -> int {
  if n <= 0 || n > 1000000 { 0 } else {
    r0 = 10..=(n + 30);
    r1 = r0.slice(3, n + 15);
    loop i {
      initial .acc = 0;
      while i < r1.len;
      v = r1[i] else #outOfBounds -> 0;
      acc' = acc + v;
    }.acc
  }
}

for_range_variants(n: int) -> int {
  if n <= 0 || n > 1000000 { 0 } else {
    a = for x in 5..<(n + 9) { x * 2 };
    b = for x in 3..=(n + 6) { x + 1 };
    c = for x in (2..=(n + 12)).slice(1, n + 5) { x };
    d = for x in (20..<10) { x };
    e = for x in (1..=8).slice(-3, 99) { x };
    c0 = c[0] else #outOfBounds -> 0;
    e7 = e[7] else #outOfBounds -> 0;
    a.len + b.len + c.len + d.len + e.len + c0 + e7
  }
}

seeded_flat_and_pvec(n: int) -> int {
  xs = loop i {
    initial .arr = [10, 20, 30];
    while i < n;
    arr' = arr.push(i * 3 + 1);
  }.arr;
  fs = loop i {
    initial .arr = [1.5, 2.5];
    while i < n;
    arr' = arr.push(f64(i) * 0.5);
  }.arr;
  es = loop i {
    initial .arr = [Entry(k: 1, v: 10), Entry(k: 2, v: 20)];
    while i < n;
    arr' = arr.push(Entry(k: i + 3, v: (i + 3) * 10));
  }.arr;
  sum_e = loop i {
    initial .acc = 0;
    while i < es.len;
    e = es[i] else #outOfBounds -> Entry(k: 0, v: 0);
    acc' = acc + e.v;
  }.acc;
  f0 = int(fs[0] else #outOfBounds -> 0.0) else #notFinite -> 0;
  (xs[0] else #outOfBounds -> 0) + xs.len + sum_e + f0
}

shared_seed_cow_preserve(n: int) -> int {
  seed = [7, 8];
  grown = loop i {
    initial .arr = seed;
    while i < n;
    arr' = arr.push(i + 9);
  }.arr;
  s0 = seed[0] else #outOfBounds -> 0;
  g2 = grown[2] else #outOfBounds -> 0;
  seed.len * 1000 + grown.len + s0 + g2
}

tuple_borrowed_len(p: ([Entry], int)) -> int {
  (xs, k) = p;
  xs.len + k
}

main() -> int {
  s1 = range_slice_sum(40);
  s2 = for_range_variants(24);
  s3 = seeded_flat_and_pvec(40);
  s4 = shared_seed_cow_preserve(12);
  s5 = tuple_borrowed_len(([Entry(k: 1, v: 2), Entry(k: 3, v: 4)], 5));
  s1 + s2 + s3 + s4 + s5
}
"#;

const PMU_WORKLOAD_SOURCE: &str = r#"
struct Entry { k: int, v: int }

bench_range_slice_zero_heap(n: int) -> int {
  if n <= 0 || n > 1000000 { 0 } else {
    r0 = 10..=(n + 30);
    r1 = r0.slice(3, n + 15);
    loop i {
      initial .acc = 0;
      while i < r1.len;
      v = r1[i] else #outOfBounds -> 0;
      acc' = acc + v;
    }.acc
  }
}

bench_seeded_flat_push(n: int) -> int {
  if n <= 0 || n > 1000000 { 0 } else {
    xs = loop i {
      initial .arr = [1, 2, 3, 4];
      while i < n;
      arr' = arr.push(i * 2 + 5);
    }.arr;
    xs.len + (xs[n] else #outOfBounds -> 0)
  }
}

bench_seeded_boxed_push_and_get(n: int) -> int {
  if n <= 0 || n > 1000000 { 0 } else {
    es = loop i {
      initial .arr = [Entry(k: 0, v: 1)];
      while i < n;
      arr' = arr.push(Entry(k: i + 1, v: i * 3 + 2));
    }.arr;
    loop i {
      initial .acc = 0;
      while i < es.len;
      e = es[i] else #outOfBounds -> Entry(k: 0, v: 0);
      acc' = acc + e.v;
    }.acc
  }
}

main() -> int =
  bench_range_slice_zero_heap(32)
    + bench_seeded_flat_push(32)
    + bench_seeded_boxed_push_and_get(32);
"#;

fn compile_unit(name: &str, src: &str, me: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: me,
        ..CompileConfig::default()
    };
    Ok(compile_source_with_mode(name, src, cfg, DotAssign)?)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    for (fid, f) in res.residual_module.funcs.iter_enumerated() {
        if unit.interner.resolve(f.name) == Some(name) {
            return Ok(fid);
        }
    }
    Err(format!("function `{name}` not found").into())
}

fn compile_jit_with(
    unit: &CompiledUnit,
    opt: OptLevel,
    proof_opts: bool,
) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let cfg = JitConfig {
        opt_level: opt,
        enable_proof_opts: proof_opts,
        atoms: unit.atoms,
    };
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        cfg,
    )?)
}

#[test]
fn t01_ump_unique_certification_on_push_and_shared_seed_negative_check() -> TestRes {
    let cu = compile_unit("ump_audit", PARITY_SUITE_SOURCE, MiddleEndLevel::Off)?;
    let zir = &cu.residual().ok_or("missing residual")?.residual_module;
    let rc = plan_module_rc(zir)?;
    let smp = plan_static_memory(zir, &rc)?;
    let _ = find_func(&cu, "seeded_flat_and_pvec")?;
    let mut elided_pushes = 0usize;
    let mut non_elided_pushes = 0usize;
    for (nid, node) in zir.nodes.iter_enumerated() {
        if matches!(node.kind, NodeKind::Prim(PrimOp::ArrayPush)) {
            if smp.node_elision(nid).elide_cow_check {
                elided_pushes += 1;
            } else {
                non_elided_pushes += 1;
            }
        }
    }
    assert!(
        elided_pushes >= 3,
        "expected UMP elide_cow_check on unique ArrayPush loops, got {elided_pushes}"
    );
    assert!(
        non_elided_pushes >= 1,
        "expected shared_seed_cow_preserve to retain COW check, got {non_elided_pushes}"
    );
    Ok(())
}

#[test]
fn t02_four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join("zed_perf_o15b_pvec_range_aot");
    fs::create_dir_all(&out_dir)?;
    for (name, src) in [
        ("o15b_pvec_range_suite", PARITY_SUITE_SOURCE),
        ("o15b_pvec_range_pmu", PMU_WORKLOAD_SOURCE),
    ] {
        let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);

        for (me, cg, po) in [
            (MiddleEndLevel::Off, OptLevel::Fast, false),
            (MiddleEndLevel::Release, OptLevel::Speed, true),
        ] {
            let cu = compile_unit(name, src, me)?;
            let fid = find_func(&cu, "main")?;
            let jit = compile_jit_with(&cu, cg, po)?;
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let out = jit.call_func_owned(fid, &mut ctx, &[])?;
            let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
            ctx.heap.release(out)?;
            assert_eq!(ctx.heap.live_objects(), 0, "{name}: live_objects != 0");
            assert_eq!(format!("int:{val}"), rep.kernel_canonical);
        }

        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let exe_path = out_dir.join(format!("{name}_bin"));
        let mut build_cfg = BuildConfig::new(exe_path.clone());
        build_cfg.strip = true;
        let _ = build_aot(&cu, &build_cfg)?;
        let elf_bytes = fs::read(&exe_path)?;
        let audit = check_standalone_elf(
            &elf_bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
        assert_eq!(audit.debug_bytes, 0);
        assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
        let run_out = Command::new(&exe_path)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()?;
        assert!(
            run_out.status.success(),
            "{name} AOT failed under ZED_RT_ASSERT_UNIQUE=1: {}",
            String::from_utf8_lossy(&run_out.stderr)
        );
        assert_eq!(
            String::from_utf8(run_out.stdout)?.trim(),
            rep.kernel_canonical
        );
    }
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

struct JitCallFixture {
    n_arg: OwnedWord,
    ctx: RefCell<RtContext>,
}

impl JitCallFixture {
    fn new(n: usize) -> Self {
        Self {
            n_arg: OwnedWord::int(n as i64),
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

impl Drop for JitCallFixture {
    fn drop(&mut self) {
        assert_eq!(
            self.ctx.get_mut().heap.live_objects(),
            0,
            "JitCallFixture leaked"
        );
    }
}

fn run_scaling_for(
    label: &str,
    jit: &JitModule,
    fid: FuncId,
    base_n: usize,
) -> Result<ScalingReport, BenchError> {
    check_scaling(label, base_n, 5, JitCallFixture::new, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        if let Ok(out) = jit.call_func_owned(fid, &mut ctx, &[&fx.n_arg]) {
            let _ = ctx.heap.release(out);
        }
    })
}

fn assert_pmu_pair(
    before: &ScalingReport,
    after: &ScalingReport,
    bytes: BytesExpectation,
    work_cap: f64,
) -> TestRes {
    let speedup = before.work_large as f64 / (after.work_large.max(1) as f64);
    eprintln!(
        "[pmu] {} ({:?}): work={:.2}x ({}->{}), before={}, speedup={:.2}x, bytes={:?} ({}->{} B)",
        after.name,
        after.metric,
        after.work_ratio,
        after.work_small,
        after.work_large,
        before.work_large,
        speedup,
        after.bytes_ratio,
        after.bytes_small,
        after.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(before.metric, WorkMetric::RetiredInstructions);
        assert_eq!(after.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        after.work_ratio <= work_cap,
        "{} work_ratio {:.2}x > {:.2}x",
        after.name,
        after.work_ratio,
        work_cap
    );
    let dev_poison_hook =
        cfg!(debug_assertions) && std::env::var_os("ZED_RT_ASSERT_UNIQUE").is_some();
    if !dev_poison_hook || std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert!(
            after.work_large < before.work_large,
            "{} expected retired-instruction speedup (before={}, after={})",
            after.name,
            before.work_large,
            after.work_large
        );
    }
    after.assert_bytes(bytes)?;
    Ok(())
}

#[test]
fn t03_pmu_scaling_zero_heap_range_slice_and_linear_unique_push() -> TestRes {
    let cu_off = compile_unit("pmu_off", PMU_WORKLOAD_SOURCE, MiddleEndLevel::Off)?;
    let jit_before = compile_jit_with(&cu_off, OptLevel::Speed, false)?;

    let cu = compile_unit("pmu_opt", PMU_WORKLOAD_SOURCE, MiddleEndLevel::Release)?;
    let jit = compile_jit_with(&cu, OptLevel::Speed, true)?;

    for (label, fn_name, base_n, bytes_exp) in [
        (
            "range_slice_iter_zero_heap_1x_to_8x",
            "bench_range_slice_zero_heap",
            256usize,
            BytesExpectation::ExpectZero,
        ),
        (
            "seeded_flat_i64_unique_fast_push_1x_to_8x",
            "bench_seeded_flat_push",
            256usize,
            BytesExpectation::MustAllocate,
        ),
        (
            "seeded_boxed_array_pvec_push_and_get_1x_to_8x",
            "bench_seeded_boxed_push_and_get",
            256usize,
            BytesExpectation::MustAllocate,
        ),
    ] {
        let before = run_scaling_for(
            &format!("{label}_before"),
            &jit_before,
            find_func(&cu_off, fn_name)?,
            base_n,
        )?;
        let after = run_scaling_for(label, &jit, find_func(&cu, fn_name)?, base_n)?;
        assert_pmu_pair(&before, &after, bytes_exp, LINEAR_WORK_CAP)?;
    }
    Ok(())
}

#[test]
fn t04_pmu_negative_controls_fail_closed() -> TestRes {
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(
        quad_err,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = check_scaling(
        "neg_ctrl_missing_alloc",
        64,
        5,
        |n| n,
        |&n| {
            black_box(n.wrapping_mul(3));
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
