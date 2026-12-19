//! Wave 21 Adversarial 160-Program 4-Way Differential Fuzzer & Core-0 Hardware-PMU
//! `1x -> 8x` Scaling Suite attacking:
//! 1. `contify_scc` mutual recursion with `Return` inside nested `Gamma`/`ElseHandle`,
//! 2. `closure_defunc` multi-variant switches with asymmetric capture counts (`0, 1, 2, 3, 5`),
//! 3. `vmap_batch_lift` 2D/3D nests with affine `Sub`/`Add`/`Shl` and non-affine `BitXor` indices,
//! 4. `MayFailPure` `#divByZero` & `BigInt` overflow values pushed into `ArrayPush`/`FlatI64`,
//! 5. forged `AliasClass::Unique` sanitization under `promote_reuse_owned_params` + `rec_fuse`.

#![forbid(unsafe_code)]

mod fuzz_wave21_contify_defunc;

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::error::Error;
use std::hint::black_box;

use fuzz_wave21_contify_defunc::generate_full_corpus;
use fuzz_wave21_contify_defunc::oracle::{
    TestRes, check_elf_hygiene_invariants, check_four_way_canonical, check_heap_invariants,
    verify_forged_unique_sanitization, verify_fuzz_case_4way,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, compile_source_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5741_5645_3231_4655;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct RtFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}

impl RtFixture {
    fn new(n: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        ctx.heap.set_assert_unique_poison(true);
        Self {
            n: i64::try_from(n).unwrap_or(i64::MAX),
            ctx: RefCell::new(ctx),
        }
    }
}

/// Zero-allocation PMU kernel combining `contify_scc` mutual TCO + asymmetric
/// `0/1/2/3/5`-capture `closure_defunc` switch + 2D `Shl`/`Sub`/`BitXor` loop nest.
const PMU_WAVE21_ZERO_ALLOC_SRC: &str = r#"
local tco_a(n: int, acc: int) -> int {
  if n <= 0 { acc }
  else if n mod 7 == 0 { tco_b(n - 1, acc + 3) }
  else { tco_b(n - 1, acc + (n mod 5)) }
}

local tco_b(n: int, acc: int) -> int {
  if n <= 0 { acc + 1 }
  else { tco_a(n - 1, acc + bitXor(n, 3)) }
}

local run_asym_loop(sel: int, a: int, b: int, c: int, d: int, e: int, n: int) -> int {
  op: int -> int =
    if sel == 0 { (x -> x * 2 + 1) }
    else if sel == 1 { (x -> x + a) }
    else if sel == 2 { (x -> x * a + b) }
    else if sel == 3 { (x -> x * a + b - c) }
    else { (x -> x * a + b - c + d + e) };
  loop i {
    initial .acc = 0;
    while i < n;
    row = loop j {
      initial .s = 0;
      while j < 4;
      s' = s + op(shl(i, 2) + j) - bitXor(i, j);
    }.s;
    acc' = acc + row;
  }.acc
}

bench_wave21_zero_alloc(n: int) -> int {
  tco_a(n, 0)
    + run_asym_loop(0, 3, 5, 7, 11, 13, n)
    + run_asym_loop(1, 3, 5, 7, 11, 13, n)
    + run_asym_loop(2, 3, 5, 7, 11, 13, n)
    + run_asym_loop(3, 3, 5, 7, 11, 13, n)
    + run_asym_loop(4, 3, 5, 7, 11, 13, n)
}

main() -> int = bench_wave21_zero_alloc(32);
"#;

/// Allocating PMU kernel combining `MayFailPure` `ArrayPush` (`FlatI64`) +
/// linear `promote_reuse_owned_params` list build & rewrite.
const PMU_WAVE21_ALLOC_SRC: &str = r#"
bench_wave21_alloc(n: int) -> int {
  xs = loop i {
    initial .a: [int] = [];
    while i < n;
    v = (i * 13 + 7) div ((i mod 5) + 1) else #divByZero -> -1;
    a' = a.push(v);
  }.a;
  loop j {
    initial .acc = 0;
    while j < xs.len;
    val = xs[j] else #outOfBounds -> 0;
    rev = xs[xs.len - 1 - j] else #outOfBounds -> 0;
    acc' = acc + val + rev;
  }.acc
}

main() -> int = bench_wave21_alloc(32);
"#;

/// Intentional quadratic `O(N^2)` workload for fail-closed PMU negative control.
const PMU_NEG_QUADRATIC_SRC: &str = r#"
bench_quadratic(n: int) -> int = loop i {
  initial .tot = 0;
  while i < n;
  inner = loop j {
    initial .s = 0;
    while j < n;
    s' = s + bitXor(i + j, 5);
  }.s;
  tot' = tot + inner;
}.tot;

main() -> int = bench_quadratic(16);
"#;

fn compile_jit_entry(
    tag: &str,
    src: &str,
    entry: &str,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let sym = unit
        .interner
        .get(entry)
        .ok_or_else(|| format!("missing entry `{entry}`"))?;
    Ok((jit, sym))
}

fn invoke_i64(jit: &JitModule, sym: zed_intern::SymId, fix: &RtFixture) -> i64 {
    let mut ctx = fix.ctx.borrow_mut();
    let arg = OwnedWord::int(fix.n);
    let res = jit.call_by_name_owned(sym, &mut ctx, &[&arg]);
    assert!(res.is_ok(), "JIT call failed: {:?}", res.err());
    let Ok(out) = res else {
        return i64::MIN;
    };
    let val = out.as_raw_word().as_int().unwrap_or(0);
    assert!(ctx.heap.release(out).is_ok(), "heap release failed");
    assert_eq!(ctx.heap.live_objects(), 0, "live_objects() != 0");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "unique_poison_trips() != 0"
    );
    val
}

fn assert_pmu_linear(
    rep: &ScalingReport,
    expect_bytes: BytesExpectation,
    max_work: f64,
) -> TestRes {
    eprintln!(
        "[wave21-fuzz-pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    rep.assert_bytes(expect_bytes)?;
    if matches!(expect_bytes, BytesExpectation::MustAllocate)
        && let Some(br) = rep.bytes_ratio
    {
        assert!(
            br <= max_work,
            "{} bytes ratio {:.2}x > {:.2}x",
            rep.name,
            br,
            max_work
        );
    }
    Ok(())
}

#[test]
fn wave21_adversarial_160_programs_4way_elf_parity() -> TestRes {
    let corpus = generate_full_corpus(BASE_SEED);
    assert_eq!(
        corpus.len(),
        160,
        "expected exactly 160 adversarial fuzz programs, got {}",
        corpus.len()
    );
    let mut per_family: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut max_elf_bytes = 0u64;
    let mut total_contify_sccs = 0usize;
    for (idx, case) in corpus.iter().enumerate() {
        // Explicit RPATH + debug_bytes == 0 + check_standalone_elf audit on every 16th case
        // (10 full explicit audits) in addition to verify_unit_differential's built-in
        // check_standalone_elf on all 160 AOT ELFs.
        let explicit_rpath = idx % 16 == 0;
        let out = verify_fuzz_case_4way(case, explicit_rpath)?;
        assert_eq!(out.poison_trips, 0);
        max_elf_bytes = max_elf_bytes.max(out.aot_bytes);
        total_contify_sccs += out.contify_sccs_fused;
        *per_family.entry(case.family).or_insert(0) += 1;
        if (idx + 1) % 20 == 0 {
            eprintln!(
                "[wave21-fuzz-4way] progress {}/{} (last={}, canon={}, elf={} B, contify_sccs={})",
                idx + 1,
                corpus.len(),
                case.name,
                out.canonical,
                out.aot_bytes,
                total_contify_sccs
            );
        }
    }
    eprintln!(
        "[wave21-fuzz-4way] PASSED {}/{} programs | families={} | max_elf={} B (< {} B) | contify_sccs={} | live=0 | poison=0",
        corpus.len(),
        corpus.len(),
        per_family.len(),
        max_elf_bytes,
        MAX_STANDALONE_AOT_BYTES,
        total_contify_sccs
    );
    for (fam, cnt) in &per_family {
        eprintln!("  - {fam}: {cnt} programs verified 4-way");
    }
    assert_eq!(per_family.len(), 6);
    Ok(())
}

#[test]
fn wave21_forged_unique_alias_sanitization_matrix() -> TestRes {
    let cases =
        fuzz_wave21_contify_defunc::gen_rc_alias_rec_fuse::generate(BASE_SEED ^ 0xF026_ED1D, 12);
    for case in &cases {
        let canon = verify_forged_unique_sanitization(&case.name, &case.source)?;
        eprintln!(
            "[wave21-forged-unique] {}: sanitized & verified canonical={canon} (live=0, poison=0)",
            case.name
        );
    }
    Ok(())
}

#[test]
fn wave21_adversarial_pmu_1x_to_8x_scaling() -> TestRes {
    // 1. ExpectZero: contify_scc mutual TCO + asymmetric 0/1/2/3/5 closure switch + Shl/BitXor nest.
    let (jit_zero, sym_zero) = compile_jit_entry(
        "pmu_wave21_zero_alloc",
        PMU_WAVE21_ZERO_ALLOC_SRC,
        "bench_wave21_zero_alloc",
    )?;
    let rep_zero = check_scaling(
        "wave21_contify_defunc_vmap_expect_zero",
        256,
        2048,
        RtFixture::new,
        |fix| {
            black_box(invoke_i64(&jit_zero, sym_zero, fix));
        },
    )?;
    assert_pmu_linear(&rep_zero, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    // 2. MustAllocate: MayFailPure ArrayPush (FlatI64) + affine Sub reverse reads.
    let (jit_alloc, sym_alloc) = compile_jit_entry(
        "pmu_wave21_alloc",
        PMU_WAVE21_ALLOC_SRC,
        "bench_wave21_alloc",
    )?;
    let rep_alloc = check_scaling_allocating(
        "wave21_flat_push_affine_must_alloc",
        255,
        2040,
        RtFixture::new,
        |fix| {
            black_box(invoke_i64(&jit_alloc, sym_alloc, fix));
        },
    )?;
    assert_pmu_linear(&rep_alloc, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;

    // 3. Fuzzer corpus generator itself scales linearly O(N) in program count (8 -> 64).
    let rep_gen = check_scaling_allocating(
        "wave21_fuzzer_gen_linear",
        8,
        64,
        |n| n,
        |&n| {
            let cases = fuzz_wave21_contify_defunc::gen_closure_defunc::generate(BASE_SEED, n);
            black_box(cases.len());
        },
    )?;
    assert_pmu_linear(&rep_gen, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;
    Ok(())
}

#[test]
fn wave21_adversarial_fail_closed_negative_controls() -> TestRes {
    // 1. Fail-closed 4-way canonical divergence controls.
    assert!(check_four_way_canonical("neg_k_pre", "int:1", "int:2", "int:2", "int:2").is_err());
    assert!(check_four_way_canonical("neg_pre_post", "int:1", "int:1", "int:9", "int:9").is_err());
    assert!(check_four_way_canonical("neg_post_aot", "int:1", "int:1", "int:1", "int:0").is_err());

    // 2. Fail-closed ELF hygiene controls (>= 1 MB, debug bytes > 0, RPATH > 0).
    assert!(check_elf_hygiene_invariants("neg_size", MAX_STANDALONE_AOT_BYTES, 0, 0).is_err());
    assert!(check_elf_hygiene_invariants("neg_dbg", 40_000, 128, 0).is_err());
    assert!(check_elf_hygiene_invariants("neg_rpath", 40_000, 0, 1).is_err());

    // 3. Fail-closed heap leak & uniqueness poison controls.
    assert!(check_heap_invariants("neg_leak", 1, 0).is_err());
    assert!(check_heap_invariants("neg_poison", 0, 1).is_err());

    // 4. Fail-closed PMU quadratic complexity regression control.
    let (jit_quad, sym_quad) =
        compile_jit_entry("pmu_neg_quad", PMU_NEG_QUADRATIC_SRC, "bench_quadratic")?;
    let quad_res = check_scaling(
        "wave21_neg_quadratic_regression",
        64,
        512,
        RtFixture::new,
        |fix| {
            black_box(invoke_i64(&jit_quad, sym_quad, fix));
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!(
                "[wave21-neg-pmu] quadratic work={ratio:.2}x (fail-closed > {HARD_LIMIT_RATIO:.1}x)"
            );
            assert!(ratio > HARD_LIMIT_RATIO);
        }
        other => {
            return Err(
                format!("expected WorkLimitExceeded for quadratic control, got {other:?}").into(),
            );
        }
    }

    // 5. Fail-closed BytesExpectation controls (ExpectZero vs MustAllocate).
    let rep_unexpected_alloc = check_scaling_allocating(
        "wave21_neg_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        rep_unexpected_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    let rep_missing_alloc = check_scaling(
        "wave21_neg_missing_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let mut s = 0usize;
            for i in 0..n {
                s = s.wrapping_add(i);
            }
            black_box(s);
        },
    )?;
    assert!(
        rep_missing_alloc
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
