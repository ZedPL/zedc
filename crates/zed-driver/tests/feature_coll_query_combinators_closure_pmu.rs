//! End-to-end closure verification for `docs/TODO.md` §9 Collection Query / Filter /
//! Parallel Short-Circuit Combinators (`design/03-03 §3.4.1`):
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`),
//! `< 1 MB` stripped ELF audit, `@cryptosafe` full-scan ZIR verification for `>< (&&&)`/`(|||)`,
//! Core-0 hardware-PMU `1x -> 8x` scaling, and all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    build_aot, compile_source, inspect_elf64, verify_differential,
};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn assert_4way(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected, "mismatch on `{tag}`");
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT binary `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    Ok(())
}

fn compile_jit_fn(
    tag: &str,
    src: &str,
    fn_name: &str,
) -> Result<(JitModule, SymId), Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(MiddleEndLevel::Release))?;
    assert!(
        !unit.has_errors(),
        "compile `{tag}` failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let cfg = JitConfig {
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing `{fn_name}`"))?;
    Ok((jit, sym))
}

fn assert_scaling(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[coll_query_closure_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn q1_quantifiers_membership_emptiness_and_cryptosafe_4way_parity() -> TestRes {
    let src = r#"
@cryptosafe
secret_par_reduce(bs: [bool] with taint(#secret)) -> int = {
    a = (bs >< (&&&)) else #empty -> true;
    b = (bs >< (|||)) else #empty -> false;
    c = bs.any;
    d = bs.all;
    e = bs.none;
    (if a then 1 else 0) + (if b then 2 else 0)
        + (if c then 4 else 0) + (if d then 8 else 0) + (if e then 16 else 0)
};

main() -> int = {
    xs = [2, 4, 6, 8];
    q_any = if xs.any(v -> v > 5) then 1 else 0;
    q_all = if xs.all(v -> v mod 2 == 0) then 2 else 0;
    q_none = if xs.none(v -> v < 0) then 4 else 0;
    q_par = if xs.all(v -> v > 0) &&& xs.any(v -> v == 6) then 8 else 0;
    q_por = if xs.any(v -> v == 99) ||| xs.none(v -> v == 3) then 16 else 0;
    cnt = xs.count(v -> v >= 4);

    // Unannotated empty map {} and dense 0..1 map { 0 -> 10, 1 -> 20 } must use MapLen:
    m_empty = {};
    m_dense = { 0 -> 10, 1 -> 20 };
    e_map = if m_empty.isEmpty && m_dense.nonEmpty then 32 else 0;
    e_all = if [].isEmpty && xs.nonEmpty && Set().isEmpty && Set(1).nonEmpty
        && Bytes().isEmpty && Bytes(1).nonEmpty && "".isEmpty && "a".nonEmpty
        && (1..=3).nonEmpty && IntervalSet().isEmpty then 64 else 0;

    // Array & Bytes membership (`in`, `not in`, `.contains`):
    bs = Bytes(10, 20, 30);
    mem = if (4 in xs) && (5 not in xs) && xs.contains(8)
        && (20 in bs) && (99 not in bs) && bs.contains(30) then 128 else 0;

    // Set predicates (`isSubsetOf`, `isDisjoint`):
    s_pred = if Set(1, 2).isSubsetOf(Set(1, 2, 3)) && Set(1, 2).isDisjoint(Set(4, 5)) then 256 else 0;

    // Cryptosafe full-scan on >< (&&&), >< (|||), .any/.all/.none:
    cs = secret_par_reduce([true, false, true]);
    q_any + q_all + q_none + q_par + q_por + cnt + e_map + e_all + mem + s_pred + cs
};
"#;
    // 1+2+4+8+16 + 3 + 32 + 64 + 128 + 256 + (0+2+4+0+0=6) = 520
    assert_4way("q1_closure_parity", src, "int:520")?;

    // Verify @cryptosafe `>< (&&&)` / `>< (|||)` lowers with zero ParFold and uses branchless And/Or:
    let unit = compile_source("q1_cs_zir.zed", src, CompileConfig::at(MiddleEndLevel::Off))?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let zir = &unit
        .staged
        .residual
        .as_ref()
        .ok_or("missing zir")?
        .residual_module;
    let secret_sym = unit.interner.get("secret_par_reduce").ok_or("missing fn")?;
    let mut par_folds = 0usize;
    let mut branchless_bool_ops = 0usize;
    for func in zir.funcs.values() {
        if func.name != secret_sym {
            continue;
        }
        let mut stack = vec![func.body];
        while let Some(rid) = stack.pop() {
            let Some(reg) = zir.regions.get(rid) else {
                continue;
            };
            for node in reg.nodes.iter().filter_map(|&id| zir.nodes.get(id)) {
                match node.kind {
                    NodeKind::Prim(PrimOp::ParFold) => par_folds += 1,
                    NodeKind::Prim(PrimOp::And | PrimOp::Or) => branchless_bool_ops += 1,
                    NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                    NodeKind::Gamma { branches }
                    | NodeKind::ParBool { branches, .. }
                    | NodeKind::ParFork { branches, .. } => {
                        if let Some(r) = branches.checked_range(zir.region_pool.len()) {
                            stack.extend_from_slice(&zir.region_pool[r]);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    assert_eq!(
        par_folds, 0,
        "@cryptosafe >< (&&&)/(|||) must not emit ParFold"
    );
    assert!(
        branchless_bool_ops >= 2,
        "expected branchless PrimOp::And/Or in @cryptosafe secret_par_reduce"
    );
    Ok(())
}

#[test]
fn q2_witness_extrema_topk_and_reducers_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    xs = [30, 10, 50, 20, 40];
    f1 = xs.find(x -> x > 25) else #none -> 0;
    fl = xs.findLast(x -> x < 45) else #none -> 0;
    fa = xs.findAny(x -> x == 50) else #none -> 0;
    fk = xs.findKey(x -> x == 20) else #none -> 0;
    fe = match xs.findEntry(x -> x == 10) { #none -> 0, (k, v) -> k * 10 + v };
    fm = xs.findMap(x -> if x == 40 then x + 5 else #none) else #none -> 0;
    on = [7].only + (xs.only(x -> x == 30) else #none -> 0, #multiple -> 0);

    // Non-empty narrowing omits #empty and #none on statically non-empty xs:
    lo = xs.min;
    hi = xs.max;
    lo_by = xs.minBy(x -> 100 - x);
    hi_by = xs.maxBy(x -> 100 - x);
    (mm_lo, mm_hi) = xs.minMax;
    amin = xs.argMin(x -> x);
    amax = xs.argMax(x -> x);
    top2 = xs.topK(2, by: x -> x).sum;
    bot2 = xs.bottomK(2, by: x -> x).sum;
    fl_ends = xs.first + xs.last;

    s_fold = xs.fold(0, (a, b) -> a + b);
    s_foldr = [1, 2, 3].foldr(0, (x, acc) -> x - acc);
    s_red = xs.reduce((a, b) -> a + b, 0);
    s_arr = (1..=4).toArray.sum;

    f1 + fl + fa + fk + fe + fm + on
        + lo + hi + lo_by + hi_by + mm_lo + mm_hi + amin + amax
        + top2 + bot2 + fl_ends + s_fold + s_foldr + s_red + s_arr
};
"#;
    // 30+40+50+3+20+45+37 = 225
    // 10+50+50+10+10+50+1+2 = 183
    // 90+30+70+150+2+150+10 = 502 => total 910
    assert_4way("q2_closure_parity", src, "int:910")
}

#[test]
fn q3_partition_slice_subseq_windows_dedup_counts_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    xs = [1, 2, 2, 3, 2, 4, 4, 5];
    w_sum = xs.where(v -> v >= 3).sum;
    wm_sum = xs.whereMap(v -> if v mod 2 == 0 then v * 10 else #none).sum;
    ev: [#ok(int) | #skip] = [#ok(3), #skip, #ok(7)];
    fwm = (for e in ev where match { #ok(v) -> v }).sum;

    (evens, odds) = xs.partition(v -> v mod 2 == 0);
    pm = xs.partitionMap(v -> if v >= 4 then #hi(v) else #lo(v));
    p_sum = evens.sum + odds.sum + pm.hi.sum + pm.lo.sum;

    tw = xs.takeWhile(v -> v < 3).sum;
    dw = xs.dropWhile(v -> v < 3).sum;
    (sp_l, sp_r) = xs.span(v -> v < 3);
    sw = xs.splitWhen(v -> v == 3).len;
    sb = xs.splitBy(2).len;

    sub = if xs.startsWith([1, 2]) && xs.endsWith([4, 5]) && xs.containsSubseq([2, 3, 2])
        && Bytes(1, 2, 3).startsWith(Bytes(1, 2)) && "hello".endsWith("lo") then 10 else 0;
    idx = xs.indexOfSubseq([3, 2]) else #none -> -1;

    srt = if [1, 2, 3].isSorted && [3, 2, 1].isSortedBy(v -> -v) then 20 else 0;
    w_cnt = xs.windows(3).len + xs.chunks(3).len;
    (ce_full, ce_rem) = xs.chunksExact(3);
    ce_cnt = ce_full.len * 10 + ce_rem.len;
    pr_cnt = xs.pairs.len;

    d_sum = xs.distinct.sum + xs.distinctBy(v -> v mod 3).len;
    dd_sum = xs.dedup.sum + xs.dedupBy((a, b) -> a == b).len;
    f_cnt = (xs.frequencies[2] else #notFound -> 0)
        + (xs.countsBy(v -> v mod 2)[0] else #notFound -> 0);

    w_sum + wm_sum + fwm + p_sum + tw + dw + sp_l.sum + sp_r.sum + sw + sb
        + sub + idx + srt + w_cnt + ce_cnt + pr_cnt + d_sum + dd_sum + f_cnt
};
"#;
    // w_sum = 3+4+4+5 = 16; wm_sum = 20+20+20+40+40 = 140; fwm = 10
    // p_sum = 14+9+13+10 = 46; tw = 5; dw = 18; sp_l.sum+sp_r.sum = 23; sw = 2; sb = 4
    // sub = 10; idx = 3; srt = 20; w_cnt = 6+3 = 9; ce_cnt = 20+2 = 22; pr_cnt = 7
    // d_sum = 15+3 = 18; dd_sum = 17+6 = 23; f_cnt = 3+5 = 8
    // total = 16+140+10+46+5+18+23+2+4+10+3+20+9+22+7+18+23+8 = 384
    assert_4way("q3_closure_parity", src, "int:384")
}

#[test]
fn stripped_aot_elf_closure_audit() -> TestRes {
    let src = r#"
main() -> int = {
    xs = [5, 1, 4, 2, 3, 2, 5];
    (a, b) = xs.partition(v -> v >= 3);
    a.distinct.sum + b.dedup.sum + xs.topK(2, by: v -> v).sum
};
"#;
    let out_dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("coll_query_closure_elf");
    fs::create_dir_all(&out_dir)?;
    let bin = out_dir.join("closure_aot_bin");
    let unit = compile_source(
        "closure_aot.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let mut cfg = BuildConfig::new(&bin);
    cfg.strip = true;
    let report = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&bin)?;
    assert!(
        (bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "stripped ELF too large: {} bytes",
        bytes.len()
    );
    assert_eq!(report.binary.size_bytes as usize, bytes.len());
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(elf.debug_bytes, 0, "stripped ELF must have 0 debug bytes");
    assert!(
        extract_elf_rpaths(&bytes)?.is_empty(),
        "stripped ELF must have 0 RPATHs"
    );
    for sym in COMPILER_SYMBOL_DENYLIST {
        assert!(
            !elf.defined.iter().any(|s| s.name.contains(sym)),
            "leaked compiler symbol `{sym}`"
        );
    }
    check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn pmu_coll_query_linear_and_o1_scaling() -> TestRes {
    let src = r#"
mk_data(n: int) -> [int] { for i in 0 ..< n { (i * 7 + 3) mod 97 } }
mk_sorted(n: int) -> [int] { (0 ..< n).toArray }
run_pipeline(xs: [int]) -> int {
    (hi, lo) = xs.partition(v -> v >= 50);
    c = xs.count(v -> v mod 3 == 0);
    d = hi.distinct.len + lo.dedup.len;
    t = xs.topK(4, by: v -> v).sum;
    f = xs.frequencies[3] else #notFound -> 0;
    c + d + t + f
}
run_o1(xs: [int]) -> int {
    r = 0 ..< xs.len;
    ok = if r.isSorted && xs.nonEmpty && !xs.isEmpty then 1 else 0;
    a = xs.first else #none -> 0;
    b = xs.last else #none -> 0;
    ok + a + b
}
main() -> int { 0 }
"#;
    let run_jit =
        |label: &str, mk_fn: &str, run_fn: &str| -> Result<ScalingReport, Box<dyn Error>> {
            let (mk, mk_sym) = compile_jit_fn(label, src, mk_fn)?;
            let (run, run_sym) = compile_jit_fn(label, src, run_fn)?;
            let ctx = RefCell::new(RtContext::new(4096));
            let inputs: RefCell<Vec<OwnedWord>> = RefCell::new(Vec::new());
            let rep = check_scaling(
                label,
                512,
                5,
                |n| {
                    let arg = OwnedWord::int(n as i64);
                    let arr = mk
                        .call_by_name_owned(mk_sym, &mut ctx.borrow_mut(), &[&arg])
                        .expect("setup");
                    let idx = inputs.borrow().len();
                    inputs.borrow_mut().push(arr);
                    idx
                },
                |&idx| {
                    let b = inputs.borrow();
                    let out = run
                        .call_by_name_owned(run_sym, &mut ctx.borrow_mut(), &[&b[idx]])
                        .expect("run");
                    black_box(&out);
                    ctx.borrow_mut().heap.release(out).expect("release");
                },
            )?;
            for w in inputs.borrow_mut().drain(..) {
                ctx.borrow_mut().heap.release(w).expect("release");
            }
            assert_eq!(ctx.borrow().heap.live_objects(), 0);
            Ok(rep)
        };
    let rep_lin = run_jit("coll_query_pipeline_linear", "mk_data", "run_pipeline")?;
    assert_scaling(
        &rep_lin,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )?;
    let rep_o1 = run_jit("coll_query_is_sorted_first_last_o1", "mk_sorted", "run_o1")?;
    assert_scaling(
        &rep_o1,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        1.5,
    )
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    // 1. Quadratic loop with LCG perturbation must fail Linear work expectation:
    let rep_quad = check_scaling(
        "neg_sub",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0x9e37_79b9_7f4a_7c15;
            for i in 0..n {
                for j in 0..n {
                    acc = acc
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add((i ^ j) as u64 + 1);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(rep_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "neg_sub must fail closed on quadratic scaling (got {rep_quad:?})"
    );

    // 2. Unaccounted allocation must fail ZeroBytes expectation:
    let rep_alloc = check_scaling(
        "neg_alloc_unaccounted",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "neg_alloc_unaccounted must fail closed on ZeroBytes"
    );

    // 3. Zero-byte work must fail MustAllocate expectation:
    let rep_zero = check_scaling(
        "neg_zero_bytes_with_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let mut s: u64 = 0;
            for i in 0..n as u64 {
                s = s.wrapping_add(i.wrapping_mul(3));
            }
            black_box(s);
        },
    )?;
    assert!(
        matches!(
            rep_zero.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ),
        "neg_zero_bytes_with_alloc must fail closed on MustAllocate"
    );
    Ok(())
}
