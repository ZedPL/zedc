//! 4-way differential parity, compile-time soundness negative controls, and
//! Core-0 Hardware-PMU `1x -> 8x` scaling test for `zed-check::rel_bounds`
//! (static relational bounds, map membership, divisor non-zero, and `where`
//! precondition totality prover).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 ZED_RT_ASSERT_UNIQUE=1 taskset -c 0 cargo test --profile bench-test -p zed-driver --test feat_static_relational_bounds_pmu -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    compile_source, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_TOTAL_PARITY: &str = r#"
struct BitSet { words: [int] }

bitset_trimmed_len(bs: BitSet) -> int = loop {
  initial .end = bs.words.len;
  while end > 0 && bs.words[end - 1] == 0;
  end' = end - 1;
}.end;

array_fill(n: int, v: int) -> [int] = loop i {
  initial .out: [int] = [];
  while i < n;
  out' = out.push(v);
}.out;

at(xs: [int], i: int) -> int where 0 <= i && i < xs.len = xs[i];
head_val(xs: [int]) -> int where xs.len > 0 = xs[0];
safe_div(a: int, d: int) -> int where d != 0 = a div d;
dot_sum(a: [int], b: [int]) -> int where a.len == b.len = loop i {
  initial .acc = 0;
  while i < a.len;
  acc' = acc + a[i] * b[i];
}.acc;

exercise_all(n: int) -> int {
  base = array_fill(n, 3);
  updated = if 0 < base.len { base.set(0, 7) } else { base };
  mapped = for x in updated { x + 1 };
  pair_sum = loop {
    initial .i = 0;
    initial .acc = 0;
    while i < mapped.len - 1;
    acc' = acc + mapped[i] + mapped[i + 1];
    i' = i + 1;
  }.acc;
  for_vals = for i in 0..<mapped.len { mapped.get(i) };
  bs = BitSet(words: [5, 9, 0, 0]);
  trimmed = bitset_trimmed_len(bs);
  m = Map((1, 10), (2, 20));
  k = 2;
  mv = if k in m { m[k] } else { 0 };
  mv2 = if m.contains(k) { m.get(k) } else { 0 };
  dv = if trimmed != 0 { safe_div(pair_sum + mv + mv2, trimmed) } else { 0 };
  hd = if !for_vals.isEmpty { head_val(for_vals) } else { 0 };
  last_pop = if for_vals.len > 0 {
    (_, v) = for_vals.pop();
    v
  } else {
    0
  };
  el0 = if 0 < for_vals.len { at(for_vals, 0) } else { 0 };
  dp = dot_sum(updated, mapped);
  dv + hd + last_pop + el0 + dp + trimmed
}

main() -> int = exercise_all(8);
"#;

const SRC_PMU_WORKLOAD: &str = r#"
struct BitSet { words: [int] }

bitset_trimmed_len(bs: BitSet) -> int = loop {
  initial .end = bs.words.len;
  while end > 0 && bs.words[end - 1] == 0;
  end' = end - 1;
}.end;

build_and_scan(n: int) -> int {
  ws = loop i {
    initial .out: [int] = [];
    while i < n;
    v = if i < n div 2 { i + 1 } else { 0 };
    out' = out.push(v);
  }.out;
  trimmed = bitset_trimmed_len(BitSet(words: ws));
  acc = loop {
    initial .i = 0;
    initial .sum = 0;
    while i < ws.len;
    sum' = sum + ws[i];
    i' = i + 1;
  }.sum;
  acc + trimmed
}

main() -> int = build_and_scan(16);
"#;

fn find_func(unit: &zed_driver::CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing func `{name}`").into())
}

#[test]
fn static_relational_bounds_4way_parity_and_negative_controls() -> TestRes {
    // 1. Verify zero `#outOfBounds` / `#notFound` / `#divByZero` errors & 4-way parity.
    let rep = verify_differential(
        "rel_bounds_4way",
        SRC_TOTAL_PARITY,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    eprintln!(
        "[4way] rel_bounds_4way: canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );

    // 2. Negative control: exact asymmetric-length bug `t.captures[c_idx]` under `c_idx < a.len`
    //    MUST be rejected at compile time!
    let asym_src = r#"
struct Table { captures: [int] }
bad_captures(a: [int], t: Table, c_idx: int) -> int =
  if 0 <= c_idx && c_idx < a.len { t.captures[c_idx] } else { 0 };
main() -> int = bad_captures([1, 2], Table(captures: [9]), 1);
"#;
    let asym_unit = compile_source("neg_asym", asym_src, CompileConfig::at(MiddleEndLevel::Off))?;
    assert!(
        asym_unit.has_errors(),
        "asymmetric-length bug t.captures[c_idx] under c_idx < a.len MUST fail to compile"
    );
    let asym_msg = asym_unit.render_diagnostics(DiagFormat::Plain);
    assert!(
        asym_msg.contains("outOfBounds"),
        "expected outOfBounds diagnostic, got:\n{asym_msg}"
    );

    // 3. Negative control: mutation invalidation (`m.remove(k)` and `xs.pop()`)
    let mut_src = r#"
bad_remove(m: Map(int, int), k: int) -> int =
  if k in m {
    m2 = m.remove(k);
    m2[k]
  } else {
    0
  };
main() -> int = bad_remove(Map((1, 2)), 1);
"#;
    let mut_unit = compile_source("neg_mut", mut_src, CompileConfig::at(MiddleEndLevel::Off))?;
    assert!(
        mut_unit.has_errors(),
        "m.remove(k) MUST invalidate k in m fail-closed"
    );

    // 4. Negative control: unproved `where` call site MUST be rejected fail-closed!
    let where_src = r#"
at(xs: [int], i: int) -> int where 0 <= i && i < xs.len = xs[i];
main() -> int = at([1, 2], 5);
"#;
    let where_unit = compile_source(
        "neg_where",
        where_src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    assert!(
        where_unit.has_errors(),
        "out-of-bounds call to where-refined function MUST be rejected"
    );
    let where_msg = where_unit.render_diagnostics(DiagFormat::Plain);
    assert!(
        where_msg.contains("E_WHERE_REFINEMENT_UNPROVED"),
        "expected E_WHERE_REFINEMENT_UNPROVED, got:\n{where_msg}"
    );
    Ok(())
}

#[test]
fn static_relational_bounds_pmu_scaling_1x_to_8x() -> TestRes {
    let unit = compile_source(
        "rel_bounds_pmu",
        SRC_PMU_WORKLOAD,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let fid = find_func(&unit, "build_and_scan")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small: usize = 512;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );
    let warm = jit.call_func_owned(fid, &mut ctx, &[&n_s])?;
    ctx.heap.release(warm)?;

    let rep = check_scaling(
        "rel_bounds_bitset_and_scan_1x_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit
                .call_func_owned(fid, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            black_box(v)
        },
    )?;
    eprintln!(
        "[PMU] rel_bounds_bitset_and_scan: work_s={} work_l={} ratio={:.2}x bytes_s={} bytes_l={}",
        rep.work_small, rep.work_large, rep.work_ratio, rep.bytes_small, rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO, "{rep:?}");
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);

    // Fail-closed PMU negative control: quadratic LCG workload MUST trip WorkLimitExceeded.
    let neg_quad = check_scaling(
        "rel_bounds_neg_quadratic_lcg",
        128,
        3,
        |n| n,
        |&n| {
            let mut st: u64 = 0x9E37_79B9_7F4A_7C15;
            for _ in 0..n {
                for _ in 0..n {
                    st = st.wrapping_mul(6364136223846793005).wrapping_add(1);
                }
            }
            black_box(st)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
