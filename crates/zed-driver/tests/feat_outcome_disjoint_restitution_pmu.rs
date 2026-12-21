//! Generalized `else _ -> xs` / `else #outOfBounds -> xs` Outcome-Disjoint Restitution
//! (`docs/TODO.md §6.0`) 4-way `< 1 MB` stripped ELF parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == AOT ELF`, `ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`,
//! `unique_poison_trips() == 0`), UMP `StaticCard::Unique` + CoW-elision certification,
//! Core-0 Hardware-PMU `1x -> 8x` `O(N)` / `0 B` heap scaling, and fail-closed negative controls.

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
use zed_verify::{
    OutcomeDisjointVerifyError, build_memory_plan_cert, verify_memory_plan_cert,
    verify_outcome_disjoint_plan,
};
use zed_zir::{RcOp, StaticCard, analyze_outcome_disjoint, plan_static_memory};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct CompiledUnit {
    jit: JitModule,
    interner: Interner,
    od_sites: usize,
    cow_elided: usize,
    od_verified: usize,
    zir: zed_zir::ZirModule,
    rc: zed_zir::ModuleRcPlan,
}

impl CompiledUnit {
    fn compile(label: &str, src: &str, opt: OptLevel) -> Result<Self, Box<dyn Error>> {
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
        let r = staged.residual.as_ref().ok_or("missing residual")?;
        let zir = r.residual_module.clone();
        let rc = r.residual_rc_plan.clone();
        let od = analyze_outcome_disjoint(&zir, &rc);
        let mp = plan_static_memory(&zir, &rc)?;
        let od_rep = verify_outcome_disjoint_plan(&zir, &rc, Some(&mp))?;
        let atoms = AtomTable::from_interner(&mut interner);
        let jit = JitModule::compile(
            &zir,
            &rc,
            JitConfig {
                atoms,
                opt_level: opt,
                ..JitConfig::default()
            },
        )?;
        let stats = jit.ump_stats();
        Ok(Self {
            jit,
            interner,
            od_sites: od.stats.sites_certified,
            cow_elided: stats.cow_checks_elided,
            od_verified: od_rep.edges_verified,
            zir,
            rc,
        })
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
        "[{tag}] AOT ELF {} B >= {} B",
        report.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    Ok(())
}

/// Natural pure-Zed loop: `xs = xs.set(i, v) else #outOfBounds -> xs` (in-bounds & OOB).
const SRC_ARRAY_EXPLICIT_PARITY: &str = r#"
update_explicit(n: int) -> int {
  seed = loop i {
    initial .xs = [];
    while i < n;
    xs' = xs.push(i);
  }.xs;
  res = loop i {
    initial .xs = seed;
    while i < n;
    xs' = xs.set(i, i * 3) else #outOfBounds -> xs;
  }.xs;
  recovered = res.set(n + 5, 999) else #outOfBounds -> res;
  (recovered[0] else #outOfBounds -> 0) + (recovered[n - 1] else #outOfBounds -> 0)
}
main() -> int = update_explicit(16);
"#;

/// Wildcard default arm: `xs = xs.set(i, v) else _ -> xs` (in-bounds & OOB).
const SRC_ARRAY_DEFAULT_PARITY: &str = r#"
update_default(n: int) -> int {
  seed = loop i {
    initial .xs = [];
    while i < n;
    xs' = xs.push(i + 1);
  }.xs;
  res = loop i {
    initial .xs = seed;
    while i < n;
    xs' = xs.set(i, i * 5) else _ -> xs;
  }.xs;
  recovered = res.set(-1, 777) else _ -> res;
  (recovered[0] else #outOfBounds -> 0) + (recovered[n - 1] else #outOfBounds -> 0)
}
main() -> int = update_default(16);
"#;

/// Genuinely shared alias (`RC == 2`) MUST preserve pure value semantics via CoW!
const SRC_SHARED_ALIAS_PARITY: &str = r#"
shared_alias(n: int) -> int {
  orig = loop i {
    initial .xs = [];
    while i < n;
    xs' = xs.push(i + 10);
  }.xs;
  mutated = loop i {
    initial .xs = orig;
    while i < n;
    xs' = xs.set(i, i * 2) else #outOfBounds -> xs;
  }.xs;
  (orig[0] else #outOfBounds -> 0) + (orig[n - 1] else #outOfBounds -> 0) + (mutated[0] else #outOfBounds -> 0) + (mutated[n - 1] else #outOfBounds -> 0)
}
main() -> int = shared_alias(16);
"#;

/// Equivalent fallible `Map` and `Bytes` updates with `else ... -> m` / `else _ -> bs`.
const SRC_MAP_AND_BYTES_PARITY: &str = r#"
map_set_checked(m: Map(int, int), k: int, v: int) -> Map(int, int) | #invalidKey =
  if k < 0 { #invalidKey } else { m.set(k, v) };

bytes_concat_checked(bs: Bytes, extra: Bytes, ok: bool) -> Bytes | #outOfBounds =
  if !ok { #outOfBounds } else { bs ++ extra };

main() -> int {
  m0: Map(int, int) = Map().set(0, 10).set(1, 20).set(2, 30);
  m1: Map(int, int) = map_set_checked(m0, 1, 99) else #invalidKey -> m0;
  m2: Map(int, int) = map_set_checked(m1, -5, 777) else _ -> m1;
  mv = m2[1] else #notFound -> 0;

  b0 = Bytes(1, 2, 3, 4);
  b1 = bytes_concat_checked(b0, Bytes(42), true) else #outOfBounds -> b0;
  b2 = bytes_concat_checked(b1, Bytes(77), false) else _ -> b1;
  bv = b2[4] else #outOfBounds -> 0;
  mv + bv
}
"#;

/// Pure hot-loop benchmark fixture: `bench_explicit` and `bench_default` mutate a unique
/// fixed-size array in-place `steps` times with `else #outOfBounds -> a` / `else _ -> a`
/// (`O(N)` work, `0 B` heap when `RtHeap` free-list is warm). `bench_shared_cow` keeps an
/// alias alive on every iteration so `RC == 2` forces CoW allocation (`MustAllocate`).
const SRC_PMU_HOT_LOOP: &str = r#"
bench_explicit(steps: int) -> int {
  res = loop i {
    initial .a = [0, 1, 2, 3, 4, 5, 6, 7];
    while i < steps;
    idx = i mod 8;
    a' = a.set(idx, i + 1) else #outOfBounds -> a;
  }.a;
  (res[0] else #outOfBounds -> 0) + (res[7] else #outOfBounds -> 0)
}

bench_default(steps: int) -> int {
  res = loop i {
    initial .a = [0, 1, 2, 3, 4, 5, 6, 7];
    while i < steps;
    idx = i mod 8;
    a' = a.set(idx, i + 1) else _ -> a;
  }.a;
  (res[0] else #outOfBounds -> 0) + (res[7] else #outOfBounds -> 0)
}

bench_param_dyn(xs: [int], steps: int) -> int {
  res = loop i {
    initial .a = xs;
    while i < steps;
    idx = i mod 8;
    a' = a.set(idx, i + 1) else #outOfBounds -> a;
  }.a;
  res[0] else #outOfBounds -> 0
}

bench_shared_cow(n: int) -> int {
  orig = loop i {
    initial .xs = [];
    while i < n;
    xs' = xs.push(i);
  }.xs;
  st = loop i {
    initial .acc = 0;
    while i < n;
    // `orig` stays live across every iteration -> RC >= 2 -> CoW copy on every `.set` -> O(N^2)!
    copied: [int] = orig.set(i, i * 2) else #outOfBounds -> orig;
    acc' = acc + (copied[i] else #outOfBounds -> 0);
  };
  st.acc + (orig[0] else #outOfBounds -> 0)
}
"#;

#[test]
fn four_way_parity_explicit_default_shared_map_bytes() -> TestRes {
    assert_four_way("od_explicit_array_set", SRC_ARRAY_EXPLICIT_PARITY, "int:45")?;
    assert_four_way("od_default_array_set", SRC_ARRAY_DEFAULT_PARITY, "int:75")?;
    assert_four_way("od_shared_alias_cow", SRC_SHARED_ALIAS_PARITY, "int:65")?;
    assert_four_way("od_map_and_bytes", SRC_MAP_AND_BYTES_PARITY, "int:141")?;
    Ok(())
}

#[test]
fn verifier_and_ump_certify_unique_elision_and_reject_forged_plan() -> TestRes {
    let unit = CompiledUnit::compile(
        "od_explicit_check",
        SRC_ARRAY_EXPLICIT_PARITY,
        OptLevel::Speed,
    )?;
    assert!(
        unit.od_sites >= 1 && unit.od_verified >= 1,
        "expected certified outcome-disjoint restitution sites, got sites={} verified={}",
        unit.od_sites,
        unit.od_verified
    );
    assert!(
        unit.cow_elided >= 1,
        "expected UMP CoW elision on unique outcome-disjoint ArraySet loop, got 0"
    );

    let unit_def = CompiledUnit::compile(
        "od_default_check",
        SRC_ARRAY_DEFAULT_PARITY,
        OptLevel::Speed,
    )?;
    assert!(
        unit_def.od_sites >= 1 && unit_def.od_verified >= 1 && unit_def.cow_elided >= 1,
        "expected wildcard default arm certification + CoW elision, got sites={} ver={} cow={}",
        unit_def.od_sites,
        unit_def.od_verified,
        unit_def.cow_elided
    );

    // Negative control 1: forge a Dup on an ElseHandle input -> tiny-TCB verifier rejects fail-closed!
    let mut forged_rc = unit.rc.clone();
    let mut mutated_one = false;
    for (nid, node) in unit.zir.nodes.iter_enumerated() {
        if matches!(node.kind, zed_zir::NodeKind::ElseHandle { .. })
            && let Some(&first_in) = unit.zir.node_inputs(nid).and_then(|ins| ins.first())
            && let Some(nops) = forged_rc.node_ops.get_mut(nid)
        {
            nops.pre.push(RcOp::Dup(first_in));
            mutated_one = true;
            break;
        }
    }
    if mutated_one {
        let err = verify_outcome_disjoint_plan(&unit.zir, &forged_rc, None)
            .expect_err("forged Dup on ElseHandle input must be rejected fail-closed");
        assert!(matches!(
            err,
            OutcomeDisjointVerifyError::InvalidRestitutionEdge { .. }
        ));
    }

    // Negative control 2: forge `StaticCard::Unique` on a Dynamic restituted parameter value.
    let shared_unit = CompiledUnit::compile("od_shared_neg", SRC_PMU_HOT_LOOP, OptLevel::Speed)?;
    let mut mp = plan_static_memory(&shared_unit.zir, &shared_unit.rc)?;
    let mut forged_val = None;
    for (_, rplan) in shared_unit.rc.regions.iter() {
        for &op in &rplan.entry_ops {
            if let RcOp::Restitute { value, .. } = op
                && !matches!(mp.card(value), StaticCard::Unique)
                && let Some(slot) = mp.value_card.get_mut(value)
            {
                *slot = StaticCard::Unique;
                forged_val = Some(value);
                break;
            }
        }
        if forged_val.is_some() {
            break;
        }
    }
    assert!(
        forged_val.is_some(),
        "expected Dynamic restituted parameter in bench_param_dyn(xs, steps)"
    );
    let forged_cert = build_memory_plan_cert(&shared_unit.zir, &shared_unit.interner, &mp)?;
    let err = verify_memory_plan_cert(
        &shared_unit.zir,
        &shared_unit.interner,
        &shared_unit.rc,
        &mp,
        &forged_cert,
    )
    .expect_err("forged Unique on Dynamic restituted param must fail closed");
    let _ = err;
    Ok(())
}

#[test]
fn pmu_scaling_1x_to_8x_linear_zero_alloc_and_negative_controls() -> TestRes {
    let unit = CompiledUnit::compile("od_pmu", SRC_PMU_HOT_LOOP, OptLevel::Speed)?;
    let sym_exp = unit.sym("bench_explicit")?;
    let sym_def = unit.sym("bench_default")?;
    let sym_cow = unit.sym("bench_shared_cow")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let before_trips = ctx.heap.unique_poison_trips();

    // Warm RtHeap free-list once outside measured closures so steady-state in-place loop is 0 B.
    let _ = black_box(unit.call_i64_1(sym_exp, &mut ctx, 16));
    let _ = black_box(unit.call_i64_1(sym_def, &mut ctx, 16));
    assert_eq!(ctx.heap.live_objects(), 0, "warmup leaked objects");

    // 1. Explicit `else #outOfBounds -> a`: strictly O(N) (~8x) with 0 B heap (`ExpectZero`).
    let rep_exp = check_scaling(
        "outcome_disjoint_explicit_1x_8x",
        2_000,
        3,
        |n| n as i64,
        |&steps| black_box(unit.call_i64_1(sym_exp, &mut ctx, steps)),
    )?;
    assert_bytes_ratio(&rep_exp, BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] outcome_disjoint_explicit ({:?}) 1x->8x: work={:.2}x ({} -> {}), bytes=0",
        rep_exp.metric, rep_exp.work_ratio, rep_exp.work_small, rep_exp.work_large
    );

    // 2. Wildcard `else _ -> a`: strictly O(N) (~8x) with 0 B heap (`ExpectZero`).
    let rep_def = check_scaling(
        "outcome_disjoint_default_1x_8x",
        2_000,
        3,
        |n| n as i64,
        |&steps| black_box(unit.call_i64_1(sym_def, &mut ctx, steps)),
    )?;
    assert_bytes_ratio(&rep_def, BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] outcome_disjoint_default ({:?}) 1x->8x: work={:.2}x ({} -> {}), bytes=0",
        rep_def.metric, rep_def.work_ratio, rep_def.work_small, rep_def.work_large
    );

    // 3. Negative control A: genuinely shared alias (`RC >= 2`) MUST CoW-copy in O(N^2)
    //    and fail the linear work cap (`WorkLimitExceeded`), proving CoW stays fail-closed!
    let neg_cow = check_scaling_allocating(
        "neg_ctrl_shared_alias_cow_quadratic",
        64,
        3,
        |n| n as i64,
        |&n| black_box(unit.call_i64_1(sym_cow, &mut ctx, n)),
    );
    assert!(
        matches!(
            neg_cow,
            Err(BenchError::WorkLimitExceeded { .. } | BenchError::BytesLimitExceeded { .. })
        ),
        "expected quadratic WorkLimitExceeded or super-linear CoW BytesLimitExceeded on shared RC>=2 loop, got {neg_cow:?}"
    );
    eprintln!("[PMU] neg_ctrl_shared_alias_cow_quadratic caught: {neg_cow:?}");

    // 4. Negative control B: unexpected heap allocation caught by `ExpectZero`.
    let neg_alloc_rep = check_scaling_allocating(
        "neg_ctrl_unexpected_alloc_baseline",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let neg_alloc = assert_bytes_ratio(&neg_alloc_rep, BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_alloc, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation on allocating closure, got {neg_alloc:?}"
    );
    eprintln!("[PMU] neg_ctrl_unexpected_alloc caught: {neg_alloc:?}");

    assert_eq!(ctx.heap.live_objects(), 0, "live objects leaked");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        before_trips,
        "unique poison tripped"
    );
    Ok(())
}
