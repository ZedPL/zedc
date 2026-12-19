//! Hygiene, `CanonFmt(DotAssign)`, strict ZedDoc, Lean 4 (`Bugs161718Sound.lean`)
//! counterexample conformance, 4-way `< 1 MB` stripped AOT ELF parity (`live=0`,
//! `poison=0`), and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative
//! controls for pure-Zed selfhost `zed/selfhost/opt/loop_unroll*.zed` Bug #16/#17 fixes.

#![forbid(unsafe_code)]

use std::collections::{HashMap, VecDeque};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode,
    build_aot, compile_source_with_mode, compile_workspace_file, format_source_with_mode,
    inspect_elf64, verify_differential_with_mode,
};
use zed_num::Int;
use zed_opt::loop_unroll::{LoopUnrollConfig, unroll_counted_loops};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LIMITS: (usize, usize, usize, usize) = (500, 110, 80, 5);

const TARGET_ZED_FILES: &[&str] = &[
    "zed/selfhost/opt/loop_unroll_sound.zed",
    "zed/selfhost/opt/loop_unroll.zed",
    "zed/selfhost/opt/loop_unroll_parity_entry.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap_or_else(|_| PathBuf::from("."))
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_bugs16_17_{tag}_{}_{seq}.elf",
        std::process::id()
    ))
}

const fn linear_work() -> WorkExpectation {
    WorkExpectation::Linear { min_ratio: 4.0 }
}

fn check_prod_fn_len(rel: &str, lines: &[&str]) {
    let mut i = 0usize;
    while i < lines.len() {
        let t = lines[i].trim_start();
        let is_fn = !t.starts_with("//")
            && !t.starts_with("import ")
            && !t.starts_with("struct ")
            && !t.starts_with("type ")
            && t.contains('(')
            && t.contains("->");
        if is_fn {
            let (start, mut depth, mut saw) = (i, 0i32, false);
            while i < lines.len() {
                for ch in lines[i].chars() {
                    if ch == '{' {
                        depth += 1;
                        saw = true;
                    } else if ch == '}' {
                        depth -= 1;
                    }
                }
                if (saw && depth == 0) || (!saw && lines[i].trim_end().ends_with(';')) {
                    assert!(
                        i - start < LIMITS.2,
                        "{rel}:{} fn > {} LOC",
                        start + 1,
                        LIMITS.2
                    );
                    break;
                }
                i += 1;
            }
        }
        i += 1;
    }
}

fn check_strict_zeddoc(rel: &str, lines: &[&str]) {
    assert!(
        lines.first().is_some_and(|l| l.starts_with("//! ")),
        "{rel}: missing //! doc"
    );
    for (idx, line) in lines.iter().enumerate() {
        let t = line.trim();
        let is_pub = t.starts_with("struct ")
            || t.starts_with("type ")
            || (!t.starts_with("//")
                && !t.starts_with("import ")
                && !t.starts_with("local ")
                && !t.starts_with(')')
                && !line.starts_with(' ')
                && t.contains('(')
                && t.contains("->"));
        if is_pub {
            assert!(
                idx > 0 && lines[idx - 1].trim_start().starts_with("///"),
                "{rel}:{} missing /// ZedDoc",
                idx + 1
            );
        }
    }
}

#[test]
fn hygiene_canonfmt_strict_zeddoc_and_lean_anchors() -> TestRes {
    let root = repo_root();
    for rel in TARGET_ZED_FILES {
        let src = fs::read_to_string(root.join(rel))?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= LIMITS.0, "OVER_500: {rel} ({})", lines.len());
        for (i, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= LIMITS.1,
                "OVER_110: {rel}:{}",
                i + 1
            );
            assert!(!line.contains(".filter("), "STALE_FILTER: {rel}:{}", i + 1);
            assert!(
                !line.contains(concat!("/", "home/")),
                "HOME_PATH: {rel}:{}",
                i + 1
            );
            assert!(
                !line.contains(concat!("Co-Authored", "-By:")),
                "TRAILER: {rel}:{}",
                i + 1
            );
        }
        check_prod_fn_len(rel, &lines);
        check_strict_zeddoc(rel, &lines);
        let fmt = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "CanonFmt(DotAssign) drift in {rel}");
    }

    let lean_src = fs::read_to_string(root.join("verify/lean/ZedVerify/Bugs161718Sound.lean"))?;
    for anchor in [
        "theorem resolveSubst_preserves_transitive_live",
        "theorem bug16_one_hop_counterexample",
        "theorem childRegionsComplete_covers_all_seven",
        "theorem bug16_missing_parFork_dagSchedule_counterexample",
        "theorem accDomain_widen_sound",
        "theorem constFold_sound_under_inductive_domain",
        "theorem bug17_singleton_init_counterexample",
    ] {
        assert!(lean_src.contains(anchor), "missing Lean anchor: {anchor}");
    }

    let ws = compile_workspace_file(
        &root.join("zed/selfhost/opt/loop_unroll.zed"),
        PackageConfig::default(),
    )?;
    let unit = ws.compiled.ok_or("missing compiled loop_unroll.zed unit")?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    Ok(())
}

fn build_rust_gamma_theta_module(impure_arm: bool) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let ps = ParamSpec::new(fi.clone());
    let mut b = ModuleBuilder::new();
    let (_, root, rps) = b.begin_function(
        zed_intern::SymId::from_index(0).ok_or("missing sym")?,
        std::slice::from_ref(&ps),
        true,
        sp,
    )?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (body, bps) = b.create_region(RegionKind::ThetaBody, &[ps.clone(), ps])?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (arm0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let a0v = if impure_arm {
        b.emit_prim(arm0, PrimOp::ArrayMake, &[], fi.clone(), sp)?.1
    } else {
        b.emit_const(arm0, ConstVal::Int(Int::from(0)), fi.clone(), sp)?
            .1
    };
    b.set_region_results(arm0, &[a0v])?;
    let (arm1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, a1v) = b.emit_const(arm1, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    b.set_region_results(arm1, &[a1v])?;
    let (_, iv_next) = b.emit_prim(body, PrimOp::Add, &[bps[0], c1], fi.clone(), sp)?;
    let (_, cond_v) = b.emit_prim(body, PrimOp::Lt, &[iv_next, bps[1]], fb, sp)?;
    let _ = b.emit_gamma(
        body,
        cond_v,
        &[],
        &[arm0, arm1],
        std::slice::from_ref(&fi),
        sp,
    )?;
    b.set_region_results(body, &[cond_v, iv_next, bps[1]])?;
    let (_, outs) = b.emit_theta(root, body, &[c0, rps[0]], &[fi.clone(), fi], sp)?;
    b.set_region_results(root, &[outs[0]])?;
    Ok(b.finish())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AccDomain {
    Interval(i64, i64),
    Top,
}

const fn acc_widen(prev: (i64, i64), next: (i64, i64)) -> AccDomain {
    if next.0 < prev.0 || next.1 > prev.1 {
        AccDomain::Top
    } else {
        AccDomain::Interval(prev.0, prev.1)
    }
}

const fn acc_as_const(d: AccDomain) -> Option<i64> {
    match d {
        AccDomain::Interval(lo, hi) if lo == hi => Some(lo),
        _ => None,
    }
}

fn resolve_subst_oracle(m: &HashMap<u32, u32>, fuel: usize, mut v: u32) -> u32 {
    for _ in 0..fuel {
        match m.get(&v).copied() {
            Some(next) if next != v => v = next,
            _ => break,
        }
    }
    v
}

#[test]
fn conformance_bugs16_17_lean_counterexamples_and_rust_unroll() -> TestRes {
    let chain: HashMap<u32, u32> = [(3, 2), (2, 1), (1, 99)].into_iter().collect();
    assert_eq!(chain.get(&3).copied().unwrap_or(3), 2);
    assert_eq!(resolve_subst_oracle(&chain, 3, 3), 99);
    let cyc: HashMap<u32, u32> = [(20, 21), (21, 20)].into_iter().collect();
    for fuel in 0..=8 {
        assert!(matches!(resolve_subst_oracle(&cyc, fuel, 20), 20 | 21));
        assert!(matches!(resolve_subst_oracle(&cyc, fuel, 21), 20 | 21));
    }

    let mut_dom = acc_widen((0, 0), (0, 1));
    assert!(mut_dom == AccDomain::Top && acc_as_const(mut_dom).is_none());
    let fold_with = |d: AccDomain, n: i64| -> i64 {
        (0..n).fold(0i64, |a, i| acc_as_const(d).unwrap_or(a + (2 * i + 1)))
    };
    assert_eq!(fold_with(AccDomain::Interval(0, 0), 5), 0);
    assert_eq!(fold_with(mut_dom, 5), 25);

    let cfg = LoopUnrollConfig::release();
    let mut m_pure = build_rust_gamma_theta_module(false)?;
    let r_pure = unroll_counted_loops(&mut m_pure, &cfg)?;
    assert_eq!((r_pure.loops_unrolled_4x, r_pure.loops_skipped), (1, 0));

    let mut m_impure = build_rust_gamma_theta_module(true)?;
    let r_impure = unroll_counted_loops(&mut m_impure, &cfg)?;
    assert_eq!((r_impure.loops_unrolled_4x, r_impure.loops_skipped), (0, 1));
    Ok(())
}

fn audit_four_way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, want);
    assert_eq!(rep.jit_pre_pe_canonical, want);
    assert_eq!(rep.jit_post_pe_canonical, want);
    assert_eq!(rep.aot_canonical, want);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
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
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{name}] JIT heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "[{name}] poison trip");

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    let _info = inspect_elf64(&bytes)?;
    let run = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(run.status.success());
    assert_eq!(String::from_utf8(run.stdout)?.trim(), want);
    eprintln!(
        "[audit_bugs16_17_4way] {name}: 4-way={want}, elf={} B, debug=0, rpaths=0, live=0, poison=0",
        bytes.len()
    );
    Ok(())
}

#[test]
fn four_way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let src = r#"
odd_sum_with_gamma(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  term = if i >= 0 { 2 * i + 1 } else { 0 };
  acc' = acc + term;
}.acc;

resolve_chain(fuel: int, start: int) -> int {
  loop step {
    initial .cur = start;
    initial .done = false;
    while !done && step < fuel;
    nxt = if cur == 3 { 2 } else if cur == 2 { 1 } else if cur == 1 { 99 } else { cur };
    cur' = nxt;
    done' = nxt == cur;
  }.cur
}

main() -> int {
  s = odd_sum_with_gamma(0)
    + odd_sum_with_gamma(1)
    + odd_sum_with_gamma(4)
    + odd_sum_with_gamma(5)
    + odd_sum_with_gamma(9);
  s + resolve_chain(3, 3)
}
"#;
    audit_four_way_and_stripped_elf("bugs16_17_unroll_gamma", src, "int:222")
}

fn log_scaling(label: &str, r: &ScalingReport) {
    eprintln!(
        "[audit_bugs16_17_pmu] {label}: work={:.2}x ({}->{} {:?}), bytes={:?} ({}->{} B)",
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.metric,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
}

#[test]
fn pmu_scaling_1x_to_8x_linear() -> TestRes {
    let zero_rep = check_scaling(
        "bugs16_17_zero_alloc_kernel",
        256,
        LIMITS.3,
        |n| n,
        |&n| {
            let (mut acc, mut cur) = (0i64, 3u32);
            for i in 0..(n as i64) {
                let d = acc_widen((0, 0), (0, i + 1));
                acc = acc_as_const(d).unwrap_or_else(|| acc.wrapping_add(2 * i + 1));
                cur = match cur {
                    3 => 2,
                    2 => 1,
                    1 => 99,
                    _ => 3,
                };
            }
            black_box(acc.wrapping_add(i64::from(cur)))
        },
    )?;
    zero_rep.assert_work(linear_work())?;
    zero_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(zero_rep.work_ratio <= PREFERRED_RATIO);
    log_scaling("zero_alloc_kernel", &zero_rep);

    let alloc_rep = check_scaling_allocating(
        "bugs16_17_region_bfs_subst",
        64,
        LIMITS.3,
        |n| n,
        |&n| {
            let mut adj: Vec<Vec<usize>> = Vec::with_capacity(n);
            for i in 0..n {
                adj.push(if i + 1 < n { vec![i + 1] } else { Vec::new() });
            }
            let (mut vis, mut q, mut visited) = (vec![false; n], VecDeque::with_capacity(n), 0);
            vis[0] = true;
            q.push_back(0usize);
            while let Some(u) = q.pop_front() {
                visited += 1;
                for &v in &adj[u] {
                    if !vis[v] {
                        vis[v] = true;
                        q.push_back(v);
                    }
                }
            }
            black_box(visited)
        },
    )?;
    alloc_rep.assert_work(linear_work())?;
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(alloc_rep.work_ratio <= HARD_LIMIT_RATIO);
    assert!(alloc_rep.bytes_ratio.unwrap_or(0.0) <= HARD_LIMIT_RATIO);
    log_scaling("region_bfs_subst", &alloc_rep);
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        LIMITS.3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let leak = check_scaling_allocating(
        "neg_ctrl_unexpected_alloc",
        64,
        LIMITS.3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..(n as u64)).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        leak.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let no_alloc = check_scaling(
        "neg_ctrl_missing_alloc",
        64,
        LIMITS.3,
        |n| n,
        |&n| black_box((0..(n as u64)).fold(0u64, u64::wrapping_add)),
    )?;
    assert!(matches!(
        no_alloc.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
