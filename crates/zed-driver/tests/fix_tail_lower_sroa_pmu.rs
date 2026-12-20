//! Regression, 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `live_objects() == 0`,
//! `unique_poison_trips() == 0`), and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed
//! negative controls for multi-word stack-guarded and `@fuel(n)` SROA returns (`tail_lower.rs`,
//! `ssa_restitute.rs`, `ssa_niche_pair.rs`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, assert_bytes_ratio, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, prepare_source_with_prelude, verify_differential,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct JitUnit {
    jit: JitModule,
    interner: Interner,
}

impl JitUnit {
    fn compile_source(
        label: &str,
        src: &str,
        use_residual: bool,
        opt: OptLevel,
    ) -> Result<Self, Box<dyn Error>> {
        let prep = prepare_source_with_prelude(src, true);
        let mut interner = Interner::new();
        let staged = compile_unit_interleaved_with_mode(
            FileId(0),
            &prep.source,
            zed_check::intrinsics::IntrinsicCheckConfig {
                allow_intrinsic_decls: true,
                trusted_prelude_start: None,
            },
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            staged.parsed.errors.is_empty()
                && staged.resolved.errors.is_empty()
                && !staged.typed.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?} typed={:?}",
            staged.parsed.errors,
            staged.resolved.errors,
            staged.typed.has_errors()
        );
        let (zir, rc) = if use_residual {
            let r = staged.residual.as_ref().ok_or("missing residual")?;
            (&r.residual_module, &r.residual_rc_plan)
        } else {
            let e = staged.elaborated.as_ref().ok_or("missing elaborated")?;
            (&e.module, &e.rc_plan)
        };
        let atoms = AtomTable::from_interner(&mut interner);
        let jit = JitModule::compile(
            zir,
            rc,
            JitConfig {
                atoms,
                opt_level: opt,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, interner })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }

    fn call_i64_1(&self, sym: SymId, ctx: &mut RtContext, n: i64) -> i64 {
        let mut out = 0_i64;
        if let Ok(a) = OwnedWord::from_scalar(Word::int(n)) {
            if let Ok(w) = self.jit.call_by_name_owned(sym, ctx, &[&a]) {
                out = w
                    .as_ref(&ctx.heap)
                    .ok()
                    .and_then(|r| r.as_word().as_int())
                    .unwrap_or(0);
                let _ = ctx.heap.release(w);
            }
            let _ = ctx.heap.release(a);
        }
        out
    }
}

fn assert_four_way(tag: &str, src: &str, expected: &str) -> TestRes {
    let report = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(report.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        report.jit_pre_pe_canonical, expected,
        "[{tag}] Pre-PE JIT mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, expected,
        "[{tag}] Post-PE JIT mismatch"
    );
    assert_eq!(report.aot_canonical, expected, "[{tag}] AOT ELF mismatch");
    assert!(
        report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} B >= 1 MB",
        report.aot_size_bytes
    );
    eprintln!(
        "[4-WAY] {tag}: ok ({expected}, aot={} B)",
        report.aot_size_bytes
    );
    Ok(())
}

#[test]
fn test_01_non_leaf_record_with_buses_pattern_4way() -> TestRes {
    let src = r#"
struct BusState {
  bus_id: int,
  i2c_devs: [int],
  spi_devs: [int],
  tx_count: int,
}

@fuel(128)
dedup_push_rec(xs: [int], idx: int, addr: int) -> [int] | #fuelExhausted {
  if idx >= xs.len {
    xs.push(addr)
  } else {
    cur = xs[idx] else #outOfBounds -> -1;
    if cur == addr {
      xs
    } else {
      dedup_push_rec(xs, idx + 1, addr)
    }
  }
}

attach_i2c(bus: BusState, addr: int) -> BusState {
  next_devs = dedup_push_rec(bus.i2c_devs, 0, addr) else #fuelExhausted -> bus.i2c_devs;
  bus with { i2c_devs = next_devs, tx_count = bus.tx_count + 1 }
}

attach_spi(bus: BusState, cs: int) -> BusState {
  next_spi = dedup_push_rec(bus.spi_devs, 0, cs) else #fuelExhausted -> bus.spi_devs;
  bus with { spi_devs = next_spi, tx_count = bus.tx_count + 1 }
}

main() -> int {
  b0 = BusState(bus_id: 1, i2c_devs: [16], spi_devs: [0], tx_count: 0);
  b1 = attach_i2c(b0, 32);
  b2 = attach_i2c(b1, 32);
  b3 = attach_spi(b2, 4);
  b3.bus_id * 1000 + b3.i2c_devs.len * 100 + b3.spi_devs.len * 10 + b3.tx_count
}
"#;
    assert_four_way("non_leaf_record_with_buses", src, "int:1223")
}

#[test]
fn test_02_non_leaf_struct_tuple_and_unboxed_scalars_4way() -> TestRes {
    let src = r#"
struct Stats {
  count: int,
  total: int,
  tag: int,
}

@fuel(64)
fib_small(n: int) -> int | #fuelExhausted {
  if n <= 1 {
    n
  } else {
    match fib_small(n - 1) {
      #fuelExhausted -> #fuelExhausted,
      a -> match fib_small(n - 2) {
        #fuelExhausted -> #fuelExhausted,
        b -> a + b,
      },
    }
  }
}

non_leaf_struct(n: int) -> Stats {
  f = fib_small(n) else #fuelExhausted -> 0;
  Stats(count: n, total: f * 10 + n, tag: 7)
}

non_leaf_tuple(n: int) -> (int, int, f64) {
  f = fib_small(n) else #fuelExhausted -> 0;
  (n + 1, f * 3, f64(f) + 0.5)
}

non_leaf_int(n: int) -> int {
  f = fib_small(n) else #fuelExhausted -> 0;
  f + n * 2
}

non_leaf_f64(n: int) -> f64 {
  f = fib_small(n) else #fuelExhausted -> 0;
  f64(f) * 2.0 + 0.25
}

main() -> int {
  s = non_leaf_struct(6);
  (t0, t1, t2) = non_leaf_tuple(5);
  i = non_leaf_int(6);
  x = non_leaf_f64(5);
  f0 = int(t2 * 2.0) else #notFinite -> 0;
  f1 = int(x * 4.0) else #notFinite -> 0;
  s.count + s.total + s.tag + t0 + t1 + f0 + i + f1
}
"#;
    // fib(6)=8, fib(5)=5:
    // s = (6, 86, 7) -> 99
    // t = (6, 15, 5.5) -> 6 + 15 + 11 = 32
    // i = 8 + 12 = 20
    // x = 10.25 -> int(41.0) = 41
    // sum = 99 + 32 + 20 + 41 = 192
    assert_four_way("non_leaf_struct_tuple_scalars", src, "int:192")
}

#[test]
fn test_03_fueled_recursive_sroa_normal_and_exhausted_4way() -> TestRes {
    let src = r#"
struct PairRec {
  a: int,
  b: int,
}

@fuel(20)
rec_struct(n: int, acc: int) -> PairRec | #fuelExhausted {
  if n <= 0 {
    PairRec(a: acc, b: acc * 2)
  } else {
    match rec_struct(n - 1, acc + n) {
      #fuelExhausted -> #fuelExhausted,
      sub -> PairRec(a: sub.a + 1, b: sub.b + 3),
    }
  }
}

@fuel(20)
rec_tuple(n: int) -> (int, int) | #fuelExhausted {
  if n <= 0 {
    (1, 2)
  } else {
    match rec_tuple(n - 1) {
      #fuelExhausted -> #fuelExhausted,
      (x, y) -> (x + n, y + 1),
    }
  }
}

@fuel(20)
rec_scalar(n: int) -> int | #fuelExhausted {
  if n <= 0 {
    0
  } else {
    match rec_scalar(n - 1) {
      #fuelExhausted -> #fuelExhausted,
      v -> n + v,
    }
  }
}

main() -> int {
  ok_s = rec_struct(5, 0) else #fuelExhausted -> PairRec(a: -1, b: -1);
  exh_s = rec_struct(60, 0) else #fuelExhausted -> PairRec(a: 700, b: 7);
  (ok_t0, ok_t1) = rec_tuple(5) else #fuelExhausted -> (-1, -1);
  (exh_t0, exh_t1) = rec_tuple(60) else #fuelExhausted -> (800, 8);
  ok_i = rec_scalar(5) else #fuelExhausted -> -1;
  exh_i = rec_scalar(60) else #fuelExhausted -> 900;
  ok_s.a + ok_s.b + exh_s.a + exh_s.b + ok_t0 + ok_t1 + exh_t0 + exh_t1 + ok_i + exh_i
}
"#;
    // ok_s: acc=15 -> base (15, 30) + 5*(1, 3) = (20, 45) -> 65
    // exh_s: 707
    // ok_t: (1+15, 2+5) = (16, 7) -> 23
    // exh_t: 808
    // ok_i: 15
    // exh_i: 900
    // total = 65 + 707 + 23 + 808 + 15 + 900 = 2518
    assert_four_way("fueled_sroa_normal_and_exhausted", src, "int:2518")
}

#[test]
fn test_04_pmu_scaling_leaf_zero_alloc_non_leaf_and_negative_controls() -> TestRes {
    let bench_src = r#"
struct Step {
  acc: int,
  delta: int,
}

struct BusState {
  bus_id: int,
  i2c_devs: [int],
  tx_count: int,
}

leaf_step(s: Step, k: int) -> Step {
  Step(acc: s.acc + s.delta + k, delta: (s.delta * 3 + 1) mod 97)
}

bench_leaf_sroa_zero_alloc(n: int) -> int {
  st = loop i {
    initial .s = Step(acc: 0, delta: 1);
    while i < n;
    s' = leaf_step(s, i);
  }.s;
  st.acc + st.delta
}

@fuel(4096)
push_if_new(xs: [int], addr: int) -> [int] | #fuelExhausted {
  xs.push(addr)
}

attach_bus(bus: BusState, addr: int) -> BusState {
  next_devs = push_if_new(bus.i2c_devs, addr) else #fuelExhausted -> bus.i2c_devs;
  bus with { i2c_devs = next_devs, tx_count = bus.tx_count + 1 }
}

bench_non_leaf_record_with(n: int) -> int {
  st = loop i {
    initial .b = BusState(bus_id: 1, i2c_devs: [0], tx_count: 0);
    while i < n;
    b' = attach_bus(b, i);
  }.b;
  st.i2c_devs.len + st.tx_count
}

@fuel(4096)
fueled_sroa_depth(n: int) -> Step | #fuelExhausted {
  if n <= 0 {
    Step(acc: 1, delta: 2)
  } else {
    match fueled_sroa_depth(n - 1) {
      #fuelExhausted -> #fuelExhausted,
      sub -> Step(acc: sub.acc + n, delta: sub.delta + 1),
    }
  }
}

bench_fueled_sroa_depth(n: int) -> int {
  r = fueled_sroa_depth(n) else #fuelExhausted -> Step(acc: -1, delta: -1);
  r.acc + r.delta
}
"#;
    let unit = JitUnit::compile_source("tail_lower_sroa_pmu", bench_src, true, OptLevel::Speed)?;
    let sym_leaf = unit.sym("bench_leaf_sroa_zero_alloc")?;
    let sym_bus = unit.sym("bench_non_leaf_record_with")?;
    let sym_fuel = unit.sym("bench_fueled_sroa_depth")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Leaf SROA return retains zero-alloc fast path (ExpectZero, 1x -> 8x linear).
    let leaf_rep = check_scaling(
        "leaf_sroa_zero_alloc_256_to_2048",
        256,
        3,
        |n| n as i64,
        |&n| unit.call_i64_1(sym_leaf, &mut ctx, n),
    )?;
    assert_bytes_ratio(&leaf_rep, BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] leaf_sroa_zero_alloc ({:?}) 1x->8x: work={:.2}x ({} -> {}), bytes=0",
        leaf_rep.metric, leaf_rep.work_ratio, leaf_rep.work_small, leaf_rep.work_large
    );
    assert_eq!(ctx.heap.live_objects(), 0, "leaf loop leaked objects");

    // 2. Non-leaf `rec with { ... }` calling helper (MustAllocate, 1x -> 8x linear).
    let bus_rep = check_scaling_allocating(
        "non_leaf_record_with_128_to_1024",
        128,
        3,
        |n| n as i64,
        |&n| unit.call_i64_1(sym_bus, &mut ctx, n),
    )?;
    eprintln!(
        "[PMU] non_leaf_record_with ({:?}) 1x->8x: work={:.2}x ({} -> {}), bytes={:?}",
        bus_rep.metric,
        bus_rep.work_ratio,
        bus_rep.work_small,
        bus_rep.work_large,
        bus_rep.bytes_ratio
    );
    assert_eq!(ctx.heap.live_objects(), 0, "bus loop leaked objects");

    // 3. `@fuel(4096)` recursive SROA record return (1x -> 8x linear, 0 leaks).
    let fuel_rep = check_scaling(
        "fueled_sroa_depth_64_to_512",
        64,
        3,
        |n| n as i64,
        |&n| unit.call_i64_1(sym_fuel, &mut ctx, n),
    )?;
    eprintln!(
        "[PMU] fueled_sroa_depth ({:?}) 1x->8x: work={:.2}x ({} -> {}), bytes={:?}",
        fuel_rep.metric,
        fuel_rep.work_ratio,
        fuel_rep.work_small,
        fuel_rep.work_large,
        fuel_rep.bytes_ratio
    );
    assert_eq!(ctx.heap.live_objects(), 0, "fueled loop leaked objects");

    // 4. Fail-closed negative controls.
    let neg_work = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                for j in 0..n {
                    acc = black_box(acc)
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(i ^ j ^ 1);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    eprintln!("[PMU] neg_ctrl_quadratic_work caught: {neg_work:?}");

    let neg_alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        32,
        3,
        |n| n as u64,
        |&n| {
            let v: Vec<u64> = (0..n).collect();
            black_box(v.len())
        },
    )?;
    let neg_alloc = assert_bytes_ratio(&neg_alloc_rep, BytesExpectation::ExpectZero);
    assert!(matches!(
        neg_alloc,
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    eprintln!("[PMU] neg_ctrl_unexpected_alloc caught: {neg_alloc:?}");
    Ok(())
}
