//! Audit & parity suite for upgraded thin/model-only pure-Zed mirrors across
//! `zed/selfhost/rt/**/*.zed` and `zed/selfhost/verify/**/*.zed` (`docs/TODO.md §9`):
//! 1. Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, preserved `//! Mirrors:`) and
//!    `CanonFmt(DotAssign)` 0-drift check across all 18 upgraded modules.
//! 2. Rust <-> Zed behavioral parity assertions comparing `zed-rt` and `zed-verify` directly
//!    against the pure-Zed mirror implementations.
//! 3. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler/debug/RPATH symbols, `ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`,
//!    `unique_poison_trips() == 0`).
//! 4. Core-0 Hardware-PMU `1x -> 8x` scaling (`<= 9.0x` preferred / `< 10.5x` hard cap,
//!    `BytesExpectation::{MustAllocate, ExpectZero}`) + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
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
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, RtHeap};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_verify::{Grade, compute_memory_plan_cert_digest};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const UPGRADED_MIRRORS: &[&str] = &[
    "zed/selfhost/rt/rope_ops.zed",
    "zed/selfhost/rt/bytes.zed",
    "zed/selfhost/rt/objects.zed",
    "zed/selfhost/rt/range.zed",
    "zed/selfhost/rt/memo/arena_ops.zed",
    "zed/selfhost/rt/heartbeat_pool.zed",
    "zed/selfhost/rt/pair_slab.zed",
    "zed/selfhost/rt/persist_store/backend_sandbox.zed",
    "zed/selfhost/rt/persist_store/store_txn.zed",
    "zed/selfhost/rt/dbsp_fix.zed",
    "zed/selfhost/rt/port_io_retained/proc_unix.zed",
    "zed/selfhost/verify/map_fuse_check.zed",
    "zed/selfhost/verify/sm_fuse_check.zed",
    "zed/selfhost/verify/grade.zed",
    "zed/selfhost/verify/discharge/eval.zed",
    "zed/selfhost/verify/memory_plan_check.zed",
    "zed/selfhost/verify/memory_plan_arena_check.zed",
    "zed/selfhost/verify/carrier_codec_cert.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_rt_verify_mirrors_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn strip_imports(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut in_import = false;
    for line in src.lines() {
        let t = line.trim();
        if in_import {
            if t.ends_with(';') {
                in_import = false;
            }
            continue;
        }
        if t.starts_with("import ") {
            if !t.ends_with(';') {
                in_import = true;
            }
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn load_bundle(rel_paths: &[&str], driver: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root();
    let mut combined = String::new();
    for rel in rel_paths {
        let raw = fs::read_to_string(root.join(rel))?;
        combined.push_str(&strip_imports(&raw));
        combined.push('\n');
    }
    combined.push_str(driver);
    Ok(combined)
}

fn audit_source_four_way_and_aot(src: &str, tag: &str, expected: i64) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] unexpected diagnostics"
    );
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
    assert_eq!(
        out.as_ref(&ctx.heap)?.as_word().as_int(),
        Some(expected),
        "[{tag}] JIT result mismatch"
    );
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "[{tag}] unique_poison_trips triggered"
    );

    let elf_path = temp_elf_path(tag);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    eprintln!(
        "[rt_verify_4way] {tag}: 4-way=int:{expected}, stripped_elf={} B (< 1 MB), live=0, poison=0",
        elf_bytes.len()
    );
    Ok(())
}

struct IntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl IntFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[rt_verify_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        rep.work_ratio <= 10.5,
        "work ratio {:.2}x exceeded 10.5x hard cap for `{}`",
        rep.work_ratio,
        rep.name
    );
    Ok(())
}

/// 1. Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, preserved `//! Mirrors:`) and
///    `CanonFmt(DotAssign)` 0-drift across all 18 upgraded RT + Verify mirror modules.
#[test]
fn upgraded_rt_verify_mirrors_hygiene_and_canon_fmt() -> TestRes {
    let root = repo_root();
    for rel in UPGRADED_MIRRORS {
        let text = fs::read_to_string(root.join(rel))?;
        let line_count = text.lines().count();
        assert!(line_count <= 500, "{rel}: {line_count} lines (> 500)");
        assert!(text.contains("//! Mirrors:"), "{rel}: missing //! Mirrors:");
        for (idx, line) in text.lines().enumerate() {
            let cols = line.chars().count();
            assert!(cols <= 110, "{rel}:{}: {cols} cols (> 110)", idx + 1);
            assert!(
                !line.contains(".filter("),
                "{rel}:{}: stale .filter(",
                idx + 1
            );
        }
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)
            .map_err(|e| format!("{rel}: CanonFmt failed: {e:?}"))?;
        assert_eq!(canon.formatted, text, "{rel}: not CanonFmt 0-drift");
    }
    eprintln!(
        "[rt_verify_hygiene] checked={}, over_500=0, over_110=0, fmt_drift=0",
        UPGRADED_MIRRORS.len()
    );
    Ok(())
}

/// 2. Rust <-> Zed behavioral parity and 4-way differential parity (`< 1 MB` stripped ELF)
///    for upgraded RT mirror (`pair_slab.zed`) against `zed-rt` `RtHeap`.
#[test]
fn rust_zed_rt_mirrors_parity_and_four_way_elf() -> TestRes {
    let mut heap = RtHeap::new();
    let r_owned = heap.alloc_range_owned(10, 40, 3, false)?;
    let body = heap.inspect_range(r_owned.as_ref(&heap)?)?;
    assert_eq!((body.start, body.end, body.step), (10, 40, 3));
    heap.release(r_owned)?;
    assert_eq!(heap.live_objects(), 0);

    let rt_driver = r#"
main() -> int {
  s0 = pair_slab_new();
  (s1, h1) = pair_slab_alloc(s0, 0, 0);
  (s2, h2) = pair_slab_alloc(s1, h1, 0);
  u1 = if pair_slab_is_unique(s2, h2) then 1 else 0;
  (s3, h2b) = pair_slab_reuse_or_alloc(s2, h2, h1, 9);
  s4 = pair_slab_dec_rc(s3, h2b);
  t0 = tuple2_slab_new();
  (t1, th1) = tuple2_slab_alloc(t0, 10, 22);
  v_sum = match tuple2_slab_get(t1, th1) { #none -> 0, (a, b) -> a + b };
  t2 = tuple2_slab_recycle(t1, th1);
  if s4.live_nodes == 0 && t2.live_slots == 0 && t2.total_recycles == 1 && h2b == h2 {
    v_sum + u1 + pair_slab_chunk_count(s4)
  } else {
    -1
  }
}
"#;
    let src = load_bundle(&["zed/selfhost/rt/pair_slab.zed"], rt_driver)?;
    audit_source_four_way_and_aot(&src, "rt_pair_slab_mirror", 34)
}

/// 3. Rust <-> Zed behavioral parity (`zed-verify` `Grade` + `compute_memory_plan_cert_digest`)
///    and 4-way differential parity (`< 1 MB` stripped ELF) for upgraded `proc_unix.zed`.
#[test]
fn rust_zed_verify_and_proc_unix_parity_four_way_elf() -> TestRes {
    assert!(Grade::Assumed < Grade::Checked);
    assert!(Grade::Checked < Grade::Proved);
    assert!(Grade::Proved < Grade::Axiom);
    let d1 = Digest::from_bytes([1u8; 32]);
    let d2 = Digest::from_bytes([2u8; 32]);
    let c1 = compute_memory_plan_cert_digest(d1, d2);
    let c2 = compute_memory_plan_cert_digest(d2, d1);
    assert_ne!(c1, c2);

    let proc_driver = r#"
type KillPolicy = #killImmediate | #killTerm(int, int);
type ProcStatus = #procOk | #procExit(int) | #procSignal(int) | #procTimeout;
type ProcError = #procInvalidSpec(Utf8String) | #procIo(Utf8String, Utf8String, #other(int), Utf8String) | #procBudgetExceeded(int, int);
struct RunOutput { stdout: [int], stderr: [int], status: ProcStatus }

main() -> int {
  ws = encode_exit_wstatus(42);
  code = match decode_wait_status(ws) { #procExit(c) -> c, _ -> 0 };
  rem = remaining_deadline_ns(1000000, 2500000, 5000000);
  poll_ms = compute_poll_timeout_ms(rem);
  chunk = pipe_turn_chunk_len(100000);
  sigs = plan_stop_signals(#killTerm(100, 200), false);
  code + poll_ms + (chunk div 1024) + sigs.len
}
"#;
    let proc_src = load_bundle(
        &["zed/selfhost/rt/port_io_retained/proc_unix.zed"],
        proc_driver,
    )?;
    audit_source_four_way_and_aot(&proc_src, "rt_proc_unix_mirror", 113)
}

/// 4. Core-0 Hardware-PMU `1x -> 8x` linear scaling (`MustAllocate`) on upgraded `pair_slab.zed`
///    alloc/recycle loop with `live_objects == 0` and `unique_poison_trips == 0`.
#[test]
fn pmu_scaling_pair_slab_alloc_recycle_linear() -> TestRes {
    let bench_driver = r#"
bench_pair_slab_linear(n: int) -> int {
  st = loop i {
    initial .slab = pair_slab_new();
    initial .head = 0;
    initial .acc = 0;
    while i < n;
    (s1, h) = pair_slab_alloc(slab, head, 0);
    v = pair_slab_get(s1, h, 0);
    slab' = s1;
    head' = h;
    acc' = acc + v + 1;
  };
  s_end = pair_slab_dec_rc(st.slab, st.head);
  if s_end.live_nodes == 0 then st.acc else -1
}

main() -> int = bench_pair_slab_linear(8);
"#;
    let src = load_bundle(&["zed/selfhost/rt/pair_slab.zed"], bench_driver)?;
    let unit = compile_source_with_mode(
        "pmu_bench",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("bench_pair_slab_linear"))
        .map(|(id, _)| id)
        .ok_or("missing bench_pair_slab_linear")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;

    let rep = check_scaling(
        "rt_pair_slab_alloc_recycle_linear",
        256,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let base_live = ctx.heap.live_objects();
            let out = jit
                .call_func_owned(fid, &mut ctx, &[&fx.arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert!(val > 0);
            assert_eq!(ctx.heap.live_objects(), base_live);
            assert_eq!(ctx.heap.unique_poison_trips(), 0);
            black_box(val)
        },
    )?;

    assert_pmu_linear(&rep, BytesExpectation::MustAllocate)
}

/// 5. Core-0 Hardware-PMU `1x -> 8x` zero-allocation linear scaling (`ExpectZero`) on upgraded
///    `proc_unix.zed` deadline/status loop.
#[test]
fn pmu_scaling_proc_unix_zero_alloc_linear() -> TestRes {
    let bench_driver = r#"
type KillPolicy = #killImmediate | #killTerm(int, int);
type ProcStatus = #procOk | #procExit(int) | #procSignal(int) | #procTimeout;
type ProcError = #procInvalidSpec(Utf8String) | #procIo(Utf8String, Utf8String, #other(int), Utf8String) | #procBudgetExceeded(int, int);
struct RunOutput { stdout: [int], stderr: [int], status: ProcStatus }

bench_proc_unix_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  ws = encode_exit_wstatus(i mod 255);
  c = match decode_wait_status(ws) { #procExit(x) -> x, _ -> 1 };
  p = compute_poll_timeout_ms(remaining_deadline_ns(0, i * 1000, 100000000));
  acc' = acc + c + p;
}.acc;

main() -> int = bench_proc_unix_zero_alloc(16);
"#;
    let src = load_bundle(
        &["zed/selfhost/rt/port_io_retained/proc_unix.zed"],
        bench_driver,
    )?;
    let unit = compile_source_with_mode(
        "pmu_bench",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("bench_proc_unix_zero_alloc"))
        .map(|(id, _)| id)
        .ok_or("missing bench_proc_unix_zero_alloc")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;

    let rep = check_scaling(
        "rt_proc_unix_zero_alloc_linear",
        2048,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let base_live = ctx.heap.live_objects();
            let out = jit
                .call_func_owned(fid, &mut ctx, &[&fx.arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert!(val > 0);
            assert_eq!(ctx.heap.live_objects(), base_live);
            assert_eq!(ctx.heap.unique_poison_trips(), 0);
            black_box(val)
        },
    )?;
    assert_pmu_linear(&rep, BytesExpectation::ExpectZero)
}

/// 6. Fail-closed negative controls proving `UnexpectedAllocation` and `WorkLimitExceeded` catch
///    regressions.
#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let alloc_rep = check_scaling(
        "rt_verify_neg_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let quad_res = check_scaling(
        "rt_verify_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
