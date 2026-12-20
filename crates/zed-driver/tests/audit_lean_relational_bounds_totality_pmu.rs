//! Zero-Trust Lean 4 Audit & Core-0 PMU Suite for
//! `verify/lean/ZedVerify/StaticRelationalBoundsTotality.lean`:
//! 1. Audits `StaticRelationalBoundsTotality.lean` (`<= 485` LOC, 0 forbidden
//!    proof-bypass tokens, every theorem guarded by `#print axioms`, verbatim
//!    anchors for all 5 relational totality families + 6 negative controls).
//! 2. Cross-checks 1-to-1 Rust executable mirror of Lean's `dischargeRelational`
//!    and `evalObligation` across positive, length-preserving, and fail-closed
//!    negative cases.
//! 3. Verifies 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//!    JIT == stripped AOT ELF < 1 MB`, `debug_bytes == 0`, `0` compiler symbols,
//!    `0` RPATHs, `live_objects() == 0`, `unique_poison_trips() == 0`).
//! 4. Verifies Core-0 Hardware-PMU (`ZED_BENCH_REQUIRE_PMU=1`) `1x -> 8x`
//!    linear scaling (`ExpectZero` + `MustAllocate`) and fail-closed negative
//!    controls.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "integration test includes shared xtask module")]
#[path = "../../xtask/src/lean_gate.rs"]
mod lean_gate;
#[path = "../../xtask/src/lean_gate_lex.rs"]
mod lean_gate_lex;
#[path = "../../xtask/src/lean_gate_sha256.rs"]
mod lean_gate_sha256;

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot, compile_source,
    verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LEAN_PROOF_REL: &str = "verify/lean/ZedVerify/StaticRelationalBoundsTotality.lean";
const LEAN_NS_PREFIX: &str = "ZedVerify.StaticRelationalBoundsTotality.";
const MAX_LEAN_LOC: usize = 485;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_lean_rel_bounds_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TotalResult {
    Ok(i64),
    OutOfBounds,
    NotFound,
    DivByZero,
}

#[derive(Clone, Copy, Debug)]
enum LenOp {
    Id,
    Set(usize, i64),
    MapAdd(i64),
}

fn apply_len_ops(xs: &[i64], ops: &[LenOp]) -> Vec<i64> {
    let mut out = xs.to_vec();
    for &op in ops {
        match op {
            LenOp::Id => {}
            LenOp::Set(idx, val) => {
                if let Some(slot) = out.get_mut(idx) {
                    *slot = val;
                }
            }
            LenOp::MapAdd(delta) => out.iter_mut().for_each(|x| *x = x.wrapping_add(delta)),
        }
    }
    out
}

fn checked_array_get(xs: &[i64], i: i64) -> TotalResult {
    if i >= 0 && (i as usize) < xs.len() {
        TotalResult::Ok(xs[i as usize])
    } else {
        TotalResult::OutOfBounds
    }
}

#[derive(Clone, Debug)]
enum RelationalObligation {
    ArrayIdx(Vec<i64>, Vec<LenOp>, i64),
    ArrayEndSubOne(Vec<i64>, Vec<LenOp>, i64),
    ArrayFillIdx(usize, i64, i64),
    MapKey(Vec<(i64, i64)>, i64),
    IntDiv(i64, i64),
    IntMod(i64, i64),
}

fn discharge_relational(ob: &RelationalObligation) -> bool {
    match ob {
        RelationalObligation::ArrayIdx(xs, _, i) => *i >= 0 && (*i as usize) < xs.len(),
        RelationalObligation::ArrayEndSubOne(xs, _, e) => *e >= 1 && (*e as usize) <= xs.len(),
        RelationalObligation::ArrayFillIdx(n, _, i) => *i >= 0 && (*i as usize) < *n,
        RelationalObligation::MapKey(m, k) => m.iter().any(|&(mk, _)| mk == *k),
        RelationalObligation::IntDiv(_, d) | RelationalObligation::IntMod(_, d) => *d != 0,
    }
}

fn eval_obligation(ob: &RelationalObligation) -> TotalResult {
    match ob {
        RelationalObligation::ArrayIdx(xs, ops, i) => {
            checked_array_get(&apply_len_ops(xs, ops), *i)
        }
        RelationalObligation::ArrayEndSubOne(xs, ops, e) => {
            checked_array_get(&apply_len_ops(xs, ops), *e - 1)
        }
        RelationalObligation::ArrayFillIdx(n, v, i) => checked_array_get(&vec![*v; *n], *i),
        RelationalObligation::MapKey(m, k) => m
            .iter()
            .find(|&&(mk, _)| mk == *k)
            .map_or(TotalResult::NotFound, |&(_, v)| TotalResult::Ok(v)),
        RelationalObligation::IntDiv(_, 0) | RelationalObligation::IntMod(_, 0) => {
            TotalResult::DivByZero
        }
        RelationalObligation::IntDiv(a, d) => TotalResult::Ok(a / d),
        RelationalObligation::IntMod(a, d) => TotalResult::Ok(a % d),
    }
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[lean_rel_bounds_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio < 10.5,
        "work ratio {:.2}x >= 10.5x cap",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn test_lean_proof_zero_trust_audit_and_anchors() -> TestRes {
    let raw = fs::read_to_string(repo_root().join(LEAN_PROOF_REL))?;
    let loc = raw.lines().count();
    assert!(
        loc <= MAX_LEAN_LOC,
        "{LEAN_PROOF_REL} has {loc} LOC (> {MAX_LEAN_LOC})"
    );

    let stripped = lean_gate::strip_lean_comments_and_strings(&raw)?;
    let hits = lean_gate::scan_forbidden_constructs(&stripped);
    assert!(
        hits.is_empty(),
        "forbidden Lean constructs in {LEAN_PROOF_REL}: {hits:?}"
    );

    let (mut theorems, mut guarded) = (BTreeSet::new(), BTreeSet::new());
    for line in stripped.lines() {
        let t = line.trim();
        if let Some(name) = t
            .strip_prefix("theorem ")
            .and_then(|r| r.split_whitespace().next())
        {
            theorems.insert(name.to_owned());
        } else if let Some(fq) = t
            .strip_prefix("#print axioms ")
            .and_then(|r| r.split_whitespace().next())
        {
            guarded.insert(fq.strip_prefix(LEAN_NS_PREFIX).unwrap_or(fq).to_owned());
        }
    }
    assert!(
        theorems.len() >= 20,
        "expected >= 20 theorems, found {}",
        theorems.len()
    );
    for thm in &theorems {
        assert!(
            guarded.contains(thm),
            "theorem `{thm}` missing `#print axioms` guard"
        );
    }
    for bad_ax in ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"] {
        assert!(
            !raw.contains(bad_ax),
            "forbidden axiom `{bad_ax}` in {LEAN_PROOF_REL}"
        );
    }

    for anchor in [
        "theorem idx_in_bounds_total",
        "theorem guard_idx_in_bounds_sound",
        "theorem end_sub_one_in_bounds",
        "theorem end_sub_one_total",
        "theorem array_set_preserves_len",
        "theorem array_map_preserves_len",
        "theorem array_fill_exact_len",
        "theorem array_set_preserves_totality",
        "theorem array_map_preserves_totality",
        "theorem array_fill_idx_total",
        "theorem len_ops_chain_preserves_totality",
        "theorem map_contains_implies_lookup_total",
        "theorem map_insert_preserves_lookup_total",
        "theorem div_nonzero_total",
        "theorem mod_nonzero_total",
        "theorem discharge_relational_sound",
        "theorem neg_ctrl_oob_at_len",
        "theorem neg_ctrl_oob_negative_idx",
        "theorem neg_ctrl_end_zero_underflow",
        "theorem neg_ctrl_pop_breaks_len_invariance",
        "theorem neg_ctrl_missing_key_not_found",
        "theorem neg_ctrl_div_mod_zero_faults",
    ] {
        assert!(
            raw.contains(anchor),
            "missing anchor `{anchor}` in {LEAN_PROOF_REL}"
        );
    }

    let bad_lean = "theorem fake : True := by sorry\naxiom bad_ax : False\n";
    let bad_stripped = lean_gate::strip_lean_comments_and_strings(bad_lean)?;
    let bad_hits = lean_gate::scan_forbidden_constructs(&bad_stripped);
    assert!(
        bad_hits.len() >= 2,
        "scanner failed to reject sorry/axiom: {bad_hits:?}"
    );
    eprintln!(
        "[lean_rel_bounds_audit] {LEAN_PROOF_REL}: {loc} LOC, {} theorems, 100% axiom-guarded, 0 bypasses",
        theorems.len()
    );
    Ok(())
}

#[test]
fn test_relational_totality_lean_rust_differential_oracle() -> TestRes {
    let base = vec![10_i64, 20, 30, 40, 50];
    let ops = vec![
        LenOp::Id,
        LenOp::Set(2, 99),
        LenOp::MapAdd(5),
        LenOp::Set(4, 77),
    ];
    let map = vec![(1_i64, 100_i64), (7, 700), (42, 4200)];
    let mut cases = Vec::new();
    for i in -2_i64..=7 {
        cases.push(RelationalObligation::ArrayIdx(base.clone(), ops.clone(), i));
        cases.push(RelationalObligation::ArrayEndSubOne(
            base.clone(),
            ops.clone(),
            i,
        ));
        cases.push(RelationalObligation::ArrayFillIdx(5, 11, i));
    }
    for k in [0_i64, 1, 2, 7, 41, 42, 99] {
        cases.push(RelationalObligation::MapKey(map.clone(), k));
    }
    for d in -5_i64..=5 {
        cases.push(RelationalObligation::IntDiv(84, d));
        cases.push(RelationalObligation::IntMod(84, d));
    }

    let (mut ok_cnt, mut fail_cnt) = (0usize, 0usize);
    for ob in &cases {
        let discharged = discharge_relational(ob);
        let res = eval_obligation(ob);
        assert_eq!(
            discharged,
            matches!(res, TotalResult::Ok(_)),
            "mismatch for {ob:?}: {res:?}"
        );
        if discharged {
            ok_cnt += 1;
        } else {
            fail_cnt += 1;
        }
    }
    assert!(ok_cnt >= 30 && fail_cnt >= 15);

    let mut popped = base.clone();
    popped.pop();
    assert_ne!(popped.len(), base.len());
    assert_eq!(
        checked_array_get(&popped, (base.len() - 1) as i64),
        TotalResult::OutOfBounds
    );
    eprintln!(
        "[lean_rel_bounds_oracle] {}/{} cases 100% parity (total={ok_cnt}, fail_closed={fail_cnt})",
        cases.len(),
        cases.len()
    );
    Ok(())
}

#[test]
fn test_four_way_stripped_aot_elf_parity_and_zero_leak() -> TestRes {
    let src = r#"
safe_idx(xs: [int], i: int) -> int =
    if i >= 0 && i < xs.len { xs[i] } else { -1 };
safe_end_sub_one(xs: [int], end: int) -> int =
    if end >= 1 && end <= xs.len { xs[end - 1] } else { -1 };
safe_div_mod(a: int, d: int) -> int =
    if d != 0 { (a / d) + (a mod d else #divByZero -> 0) } else { 0 };
main() -> int = {
    xs = [10, 20, 30, 40];
    ys = if 1 < xs.len { xs.set(1, 25) } else { xs };
    v1 = safe_idx(ys, 1);
    v2 = safe_end_sub_one(ys, ys.len);
    m = Map((#k1, 7), (#k2, 13));
    v3 = if #k2 in m { m[#k2] } else { 0 };
    v4 = safe_div_mod(29, 6);
    v1 + v2 + v3 + v4
};
"#;
    let mut unit = compile_source("lean_rel_bounds_4way.zed", src, CompileConfig::default())?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{:?}",
        unit.diagnostics
    );

    let expected = 87_i64;
    let rep =
        verify_unit_differential("lean_rel_bounds_4way", &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );

    let elf_path = temp_elf_path("4way");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "stripped ELF has debug bytes");
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    eprintln!(
        "[lean_rel_bounds_4way] 4-way=int:{expected}, stripped_elf={} B (< 1 MB), live=0, poison=0",
        elf_bytes.len()
    );
    Ok(())
}

#[test]
fn test_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let rep_zero = check_scaling(
        "rel_bounds_guard_zero_alloc_1x_8x",
        2_000,
        3,
        |n| {
            (0..n as i64)
                .map(|i| (i, n as i64, i + 1, (i & 7) + 1))
                .collect::<Vec<_>>()
        },
        |rows| {
            let mut ok = 0_i64;
            for &(i, len, end_idx, d) in rows {
                if i >= 0 && i < len && end_idx >= 1 && end_idx <= len && d != 0 {
                    ok += 1;
                }
            }
            assert_eq!(ok, rows.len() as i64);
            black_box(ok)
        },
    )?;
    assert_pmu_linear(&rep_zero, BytesExpectation::ExpectZero)?;

    let rep_alloc = check_scaling(
        "rel_bounds_len_preserve_alloc_1x_8x",
        512,
        3,
        |n| n,
        |&n| {
            let mut xs = vec![7_i64; n];
            for (i, slot) in xs.iter_mut().enumerate() {
                *slot += i as i64;
            }
            let mut acc = 0_i64;
            for i in 0..n as i64 {
                if let TotalResult::Ok(v) = checked_array_get(&xs, i) {
                    acc = acc.wrapping_add(v);
                }
            }
            black_box(acc)
        },
    )?;
    assert_pmu_linear(&rep_alloc, BytesExpectation::MustAllocate)?;

    let neg_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| black_box((0..n as i64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        160,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    let quad_ratio = match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => ratio,
        Ok(rep) => match rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 }) {
            Err(BenchError::WorkLimitExceeded { ratio, .. }) => ratio,
            other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
        },
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    };

    assert!(!discharge_relational(&RelationalObligation::IntDiv(10, 0)));
    assert!(!discharge_relational(
        &RelationalObligation::ArrayEndSubOne(vec![1, 2, 3], vec![], 0)
    ));
    eprintln!(
        "[lean_rel_bounds_neg_ctrl] all 3 fail-closed negative controls verified \
         (UnexpectedAllocation, WorkLimitExceeded={quad_ratio:.2}x, TamperedObligationRejected)"
    );
    Ok(())
}
