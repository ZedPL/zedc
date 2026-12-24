//! Core-0 hardware-PMU `1x -> 8x` scaling, `>= 2x` retired-instruction speedup
//! (`enable_proof_opts = true` inline `FlatVec<i64>`/`FlatVec<f64>` `.set` vs
//! C-ABI slow path), 4-way `< 1 MB` stripped AOT ELF parity (`RC == 1` unique,
//! `RC >= 2` shared CoW, `#outOfBounds`, `@cryptosafe`), and all 3 fail-closed
//! negative controls (`neg_super`, `neg_sub` with LCG, `neg_alloc`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, WorkMetric,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, JitArg, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, run_jit, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = 9.0;
const MIN_SPEEDUP: f64 = 2.0;

const BENCH_SRC: &str = r#"
encode_varint_loop(i: int[0..=100000], reps: int[0..=100000], buf: [int]) -> [int] =
  if i >= reps { buf } else {
    b0 = 128 + i.bitAnd(127);
    b1 = 129 + (i + 1).bitAnd(127);
    b2 = 130 + (i + 2).bitAnd(127);
    b3 = i.bitAnd(127);
    s1 = buf.set(15, b3) else #outOfBounds -> buf;
    s2 = s1.set(14, b2) else #outOfBounds -> s1;
    s3 = s2.set(13, b1) else #outOfBounds -> s2;
    s4 = s3.set(12, b0) else #outOfBounds -> s3;
    s5 = s4.set(11, b3) else #outOfBounds -> s4;
    s6 = s5.set(10, b2) else #outOfBounds -> s5;
    s7 = s6.set(9, b1) else #outOfBounds -> s6;
    s8 = s7.set(8, b0) else #outOfBounds -> s7;
    s9 = s8.set(7, b3) else #outOfBounds -> s8;
    s10 = s9.set(6, b2) else #outOfBounds -> s9;
    s11 = s10.set(5, b1) else #outOfBounds -> s10;
    s12 = s11.set(4, b0) else #outOfBounds -> s11;
    s13 = s12.set(3, b3) else #outOfBounds -> s12;
    s14 = s13.set(2, b2) else #outOfBounds -> s13;
    s15 = s14.set(1, b1) else #outOfBounds -> s14;
    s16 = s15.set(0, b0) else #outOfBounds -> s15;
    ni = if i < 100000 then i + 1 else 100000;
    encode_varint_loop(ni, reps, s16)
  };

update_f64_loop(i: int[0..=100000], reps: int[0..=100000], fs: [f64]) -> [f64] =
  if i >= reps { fs } else {
    x = if i mod 2 == 0 { 1.5 } else { 2.25 };
    s1 = fs.set(0, x) else #outOfBounds -> fs;
    s2 = s1.set(1, x + 0.25) else #outOfBounds -> s1;
    s3 = s2.set(2, x + 0.5) else #outOfBounds -> s2;
    s4 = s3.set(3, x + 0.75) else #outOfBounds -> s3;
    s5 = s4.set(4, x) else #outOfBounds -> s4;
    s6 = s5.set(5, x + 0.25) else #outOfBounds -> s5;
    s7 = s6.set(6, x + 0.5) else #outOfBounds -> s6;
    s8 = s7.set(7, x + 0.75) else #outOfBounds -> s7;
    ni = if i < 100000 then i + 1 else 100000;
    update_f64_loop(ni, reps, s8)
  };

make_int_buf(n: int, seed: [int]) -> [int] = loop i {
  initial .out = seed;
  while i < n;
  out' = out.push(0);
}.out;

make_f64_buf(n: int, seed: [f64]) -> [f64] = loop i {
  initial .out = seed;
  while i < n;
  out' = out.push(0.0);
}.out;

local test_cow_shared() -> int {
  orig = [10, 20, 30, 40];
  copy = orig.set(1, 99);
  orig[0] + orig[1] + copy[1] + copy[3]
}

local test_oob() -> int {
  a = [10, 20, 30, 40];
  neg_hit = (a.set(-1, 5)[0]) else #outOfBounds -> 7;
  hi_hit = (a.set(99, 5)[0]) else #outOfBounds -> 11;
  neg_hit + hi_hit
}

@cryptosafe
local cs_set_check() -> int {
  a = [5, 6, 7, 8];
  b = a.set(2, 42);
  b[2]
}

main() -> int {
  b0 = make_int_buf(16, []);
  b1 = encode_varint_loop(0, 16, b0);
  f0 = make_f64_buf(16, []);
  f1 = update_f64_loop(0, 8, f0);
  f_chk = (if f1[0] > 1.0 && f1[3] > 2.0 { 1 } else { 0 }) else #outOfBounds -> 0;
  b_chk = (b1[0] + b1[3]) else #outOfBounds -> 0;
  b_chk + test_cow_shared() + test_oob() + cs_set_check() + f_chk
}
"#;

struct CompiledSetBench {
    jit: JitModule,
    sym_int_loop: SymId,
    sym_f64_loop: SymId,
    sym_make_int: SymId,
    sym_make_f64: SymId,
}

impl CompiledSetBench {
    fn compile(name: &str, enable_proof_opts: bool) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source_with_mode(
            name,
            BENCH_SRC,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "{name} diagnostics: {:?}",
            unit.diagnostics
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                enable_proof_opts,
            },
        )?;
        let sym_int_loop = unit
            .interner
            .get("encode_varint_loop")
            .ok_or("missing encode_varint_loop")?;
        let sym_f64_loop = unit
            .interner
            .get("update_f64_loop")
            .ok_or("missing update_f64_loop")?;
        let sym_make_int = unit
            .interner
            .get("make_int_buf")
            .ok_or("missing make_int_buf")?;
        let sym_make_f64 = unit
            .interner
            .get("make_f64_buf")
            .ok_or("missing make_f64_buf")?;
        Ok(Self {
            jit,
            sym_int_loop,
            sym_f64_loop,
            sym_make_int,
            sym_make_f64,
        })
    }
}

struct UniqueBufFixture {
    reps: i64,
    buf: RefCell<OwnedWord>,
    ctx: RefCell<RtContext>,
}

impl UniqueBufFixture {
    fn new(bench: &CompiledSetBench, sym_make: SymId, reps: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let n_arg = OwnedWord::int(16);
        let seed = match ctx.heap.alloc_pvec_owned(&[]) {
            Ok(v) => v,
            Err(e) => {
                assert_eq!(format!("{e}"), "", "empty pvec alloc failed");
                OwnedWord::unit()
            }
        };
        let buf = match bench
            .jit
            .call_by_name_owned(sym_make, &mut ctx, &[&n_arg, &seed])
        {
            Ok(v) => v,
            Err(e) => {
                assert_eq!(format!("{e}"), "", "buffer init failed");
                OwnedWord::unit()
            }
        };
        let _ = ctx.heap.release(seed);
        Self {
            reps: reps as i64,
            buf: RefCell::new(buf),
            ctx: RefCell::new(ctx),
        }
    }
}

impl Drop for UniqueBufFixture {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        let buf = std::mem::replace(&mut *self.buf.borrow_mut(), OwnedWord::unit());
        let _ = ctx.heap.release(buf);
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "Perceus RC leak in UniqueBufFixture"
        );
    }
}

fn call_unique_loop(bench: &CompiledSetBench, sym: SymId, fx: &UniqueBufFixture) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let moved_buf = std::mem::replace(&mut *fx.buf.borrow_mut(), OwnedWord::unit());
    let zero = OwnedWord::int(0);
    let reps = OwnedWord::int(fx.reps);
    let mut args = [
        JitArg::Borrow(&zero),
        JitArg::Borrow(&reps),
        JitArg::Move(moved_buf),
    ];
    let out = match bench.jit.call_by_name_move(sym, &mut ctx, &mut args) {
        Ok(v) => v,
        Err(e) => {
            assert_eq!(format!("{e}"), "", "unique loop call failed");
            return 0;
        }
    };
    let (len, diag) = match out.as_ref(&ctx.heap) {
        Ok(r) => {
            if let Ok(s) = ctx.heap.inspect_flat_i64_slice(r) {
                (s.len(), String::new())
            } else if let Ok(s) = ctx.heap.inspect_flat_f64_slice(r) {
                (s.len(), String::new())
            } else {
                let obj_tag = ctx.heap.inspect_obj_tag(r);
                let pv_len = ctx.heap.inspect_pvec_items(r).map(|v| v.len());
                (
                    0,
                    format!(
                        "non-flat word_tag={:?} obj_tag={obj_tag:?} pvec={pv_len:?}",
                        out.tag()
                    ),
                )
            }
        }
        Err(e) => (0, format!("as_ref err={e:?} tag={:?}", out.tag())),
    };
    *fx.buf.borrow_mut() = out;
    assert_eq!(len, 16, "expected 16-element FlatVec buffer ({diag})");
    black_box(len as u64)
}

fn assert_report(r: &ScalingReport, bytes: BytesExpectation, max_work: f64) -> TestRes {
    eprintln!(
        "[flatvec_set_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        r.work_ratio <= max_work,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        max_work
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

#[test]
fn flatvec_set_inline_pmu_speedup_and_1x_to_8x_scaling() -> TestRes {
    let fast = CompiledSetBench::compile("flatvec_set_fast", true)?;
    let slow = CompiledSetBench::compile("flatvec_set_slow_cabi", false)?;

    let rep_fast_i64 = check_scaling(
        "flatvec_set_i64_inline_256_to_2048",
        256,
        5,
        |n| UniqueBufFixture::new(&fast, fast.sym_make_int, n),
        |fx| call_unique_loop(&fast, fast.sym_int_loop, fx),
    )?;
    assert_report(&rep_fast_i64, BytesExpectation::ExpectZero, LINEAR_CAP)?;

    let rep_slow_i64 = check_scaling(
        "flatvec_set_i64_cabi_256_to_2048",
        256,
        5,
        |n| UniqueBufFixture::new(&slow, slow.sym_make_int, n),
        |fx| call_unique_loop(&slow, slow.sym_int_loop, fx),
    )?;
    assert_report(&rep_slow_i64, BytesExpectation::ExpectZero, LINEAR_CAP)?;

    let speedup_i64 = (rep_slow_i64.work_large as f64) / (rep_fast_i64.work_large.max(1) as f64);
    eprintln!(
        "[flatvec_set_pmu] i64_varint_speedup={speedup_i64:.2}x (slow={} vs fast={} insns)",
        rep_slow_i64.work_large, rep_fast_i64.work_large
    );
    assert!(
        speedup_i64 >= MIN_SPEEDUP,
        "expected >= {MIN_SPEEDUP:.2}x retired-insn speedup on FlatI64 .set, got {speedup_i64:.2}x"
    );

    let rep_fast_f64 = check_scaling(
        "flatvec_set_f64_inline_256_to_2048",
        256,
        5,
        |n| UniqueBufFixture::new(&fast, fast.sym_make_f64, n),
        |fx| call_unique_loop(&fast, fast.sym_f64_loop, fx),
    )?;
    assert_report(&rep_fast_f64, BytesExpectation::ExpectZero, LINEAR_CAP)?;
    Ok(())
}

#[test]
fn flatvec_set_four_way_parity_cow_oob_and_stripped_elf_under_1mb() -> TestRes {
    let rep = verify_differential_with_mode(
        "flatvec_set_4way",
        BENCH_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "flatvec_set_elf_audit",
        BENCH_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak in run_jit");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("zed-flatvec-set-elf-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let bin = dir.join("flatvec_set_aot");
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_dir_all(&dir);

    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!((audit.debug_bytes, elf.debug_bytes), (0, 0));
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    eprintln!(
        "[flatvec_set_4way] canonical={} stripped={} B debug=0 B rpaths=0 live_objects=0",
        rep.aot_canonical, elf.total_bytes
    );
    Ok(())
}

#[test]
fn flatvec_set_pmu_all_three_negative_controls_fail_closed() -> TestRes {
    // 1. neg_super: O(n^2) quadratic loop must fail closed with WorkLimitExceeded.
    let q_err = check_scaling(
        "neg_ctrl_superlinear_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(q_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {q_err:?}"
    );

    // 2. neg_sub: O(n) LCG loop must fail closed against Sublinear { max_ratio: 1.5 }.
    let neg_sub = check_scaling(
        "neg_ctrl_sublinear_lcg",
        128,
        5,
        |n| n,
        |&n| {
            let mut x = black_box(0x9e37_79b9_7f4a_7c15_u64);
            for _ in 0..n {
                x = x
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
            }
            black_box(x)
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded on O(n) LCG loop"
    );

    // 3. neg_alloc: heap allocation under ExpectZero must fail closed.
    let leak = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n).map(|i| black_box(i as u64)).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(
        matches!(
            leak.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation under ExpectZero"
    );
    Ok(())
}
