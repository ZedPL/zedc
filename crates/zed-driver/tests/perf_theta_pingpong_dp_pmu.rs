//! Zero-copy `Theta` ping-pong & unboxed state threading 4-way/PMU verification.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel,
    check_standalone_elf, inspect_module_codegen, list_elf_symbols,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};
struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed-pp-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const SRC_LEVENSHTEIN_DP: &str = r#"
lev_dp_rows(a: [int], b: [int], rows: int[0..=4096], n: int[0..=256]) -> int = {
    init_row = loop j { initial .r: [int] = []; while j <= n; r' = r.push(j); }.r;
    final_row = loop i {
        initial .row: [int] = init_row; while i < rows;
        ca = a[i] else #outOfBounds -> 0;
        row' = loop j {
            initial .out: [int] = [i + 1]; while j < n;
            cb = b[j] else #outOfBounds -> 0; cost = if ca == cb then 0 else 1;
            up = (row[j + 1] else #outOfBounds -> 0) + 1;
            left = (out[j] else #outOfBounds -> 0) + 1;
            diag = (row[j] else #outOfBounds -> 0) + cost;
            m1 = if up < left then up else left;
            out' = out.push(if m1 < diag then m1 else diag);
        }.out;
    }.row;
    final_row[n] else #outOfBounds -> -1
};
main() -> int = lev_dp_rows([107,105,116,116,101,110], [115,105,116,116,105,110,103], 6, 7);
"#;
const SRC_WAVEFRONT_LCS_DP: &str = r#"
lcs_dp_rows(a: [int], b: [int], rows: int[0..=4096], n: int[0..=256]) -> int = {
    init_row = loop j { initial .r: [int] = []; while j <= n; r' = r.push(0); }.r;
    final_row = loop i {
        initial .row: [int] = init_row; while i < rows;
        ca = a[i] else #outOfBounds -> 0;
        row' = loop j {
            initial .out: [int] = [0]; while n > j;
            cb = b[j] else #outOfBounds -> 0;
            best = if ca == cb { (row[j] else #outOfBounds -> 0) + 1 } else {
                up = row[j + 1] else #outOfBounds -> 0; left = out[j] else #outOfBounds -> 0;
                if up > left then up else left
            };
            out' = out.push(best);
        }.out;
    }.row;
    final_row[n] else #outOfBounds -> -1
};
main() -> int = lcs_dp_rows([1, 2, 3, 4, 1, 2, 3], [2, 3, 1, 2, 4, 3], 7, 6);
"#;
const SRC_STENCIL_1D_F64: &str = r#"
stencil_1d(init: [f64], steps: int[0..=4096], n: int[2..=256]) -> f64 = {
    limit = n - 1;
    final_grid = loop t {
        initial .grid: [f64] = init; while t < steps;
        left_b = grid[0] else #outOfBounds -> 0.0;
        mid = loop j {
            initial .out: [f64] = [left_b]; while j < limit;
            g_l = grid[j] else #outOfBounds -> 0.0;
            g_c = grid[j + 1] else #outOfBounds -> 0.0;
            g_r = grid[j + 2] else #outOfBounds -> 0.0;
            out' = out.push((g_l + 2.0 * g_c + g_r) * 0.25);
        }.out;
        right_b = grid[limit] else #outOfBounds -> 0.0;
        grid' = mid.push(right_b);
    }.grid;
    final_grid[n / 2] else #outOfBounds -> -1.0
};
main() -> int = { v = stencil_1d([0.0,4.0,8.0,12.0,8.0,4.0,0.0],4,7); if v>4.0 && v<12.0 then 1 else 0 };
"#;
const SRC_SM_SWAP_DP: &str = r#"
dp_row(j: int[1..=256], n: int[0..=256], ca: int, bs: [int], prev: [int], curr: [int]) -> [int] =
    if j > n { curr } else {
        cb = bs[j - 1] else #outOfBounds -> 0;
        up = (prev[j] else #outOfBounds -> 0) + 1;
        left = (curr[j - 1] else #outOfBounds -> 0) + 1;
        diag = (prev[j - 1] else #outOfBounds -> 0) + (if ca == cb then 0 else 1);
        m1 = if up < left then up else left;
        nc = curr.set(j, if m1 < diag then m1 else diag) else #outOfBounds -> curr;
        dp_row(if j < 256 then j + 1 else 256, n, ca, bs, prev, nc)
    };
dp_outer(i: int[1..=4096], m: int[0..=4096], n: int[0..=256], a: [int], b: [int], p: [int], c: [int]) -> int =
    if i > m { p[n] else #outOfBounds -> 0 } else {
        ca = a[i - 1] else #outOfBounds -> 0;
        c1 = dp_row(1, n, ca, b, p, c.set(0, i) else #outOfBounds -> c);
        dp_outer(if i < 4096 then i + 1 else 4096, m, n, a, b, c1, p)
    };
main() -> int = dp_outer(1,6,7,[107,105,116,116,101,110],[115,105,116,116,105,110,103],
    [0,1,2,3,4,5,6,7],[0,0,0,0,0,0,0,0]);
"#;
const SRC_SM_ZERO_ALLOC: &str = r#"
sm_even(i: int[0..=4096], n: int[0..=4096], xs: [int], ys: [int], acc: int) -> int =
    if i >= n { acc } else {
        d = (xs[i] else #outOfBounds -> 0) - (ys[i] else #outOfBounds -> 0);
        sm_odd(if i < 4096 then i + 1 else 4096, n, xs, ys, acc + d)
    };
sm_odd(i: int[0..=4096], n: int[0..=4096], xs: [int], ys: [int], acc: int) -> int =
    if i >= n { acc } else {
        s = (xs[i] else #outOfBounds -> 0) + (ys[i] else #outOfBounds -> 0);
        sm_even(if i < 4096 then i + 1 else 4096, n, xs, ys, acc + s)
    };
sm_scan_dp(n: int[0..=4096], xs: [int], ys: [int]) -> int = sm_even(0, n, xs, ys, 0);
main() -> int = sm_scan_dp(4, [10, 20, 30, 40], [1, 2, 3, 4]);
"#;
const SRC_CRYPTOSAFE_DP: &str = r#"
@cryptosafe
crypto_dp(a: [int], b: [int], rows: int[0..=64], n: int[0..=32]) -> int = {
    init_row = loop j { initial .r: [int] = []; while j <= n; r' = r.push(j); }.r;
    final_row = loop i {
        initial .row: [int] = init_row; while i < rows;
        ca = a[i] else #outOfBounds -> 0;
        row' = loop j {
            initial .out: [int] = [i + 1]; while j < n;
            cb = b[j] else #outOfBounds -> 0;
            diag = (row[j] else #outOfBounds -> 0) + (if ca == cb then 0 else 1);
            left = (out[j] else #outOfBounds -> 0) + 1;
            out' = out.push(if diag < left then diag else left);
        }.out;
    }.row;
    final_row[n] else #outOfBounds -> -1
};
main() -> int = crypto_dp([1, 2, 3], [1, 3, 2], 3, 3);
"#;
fn assert_4way_and_stripped_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let fname = format!("pp_dp_{tag}.zed");
    let rep = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, expected, "[{tag}]");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        &fname,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}]"
    );
    let tmp = TempDir::new(tag)?;
    let bin = tmp.0.join(format!("{tag}.elf"));
    let mut cfg = BuildConfig::new(&bin);
    (cfg.strip, cfg.emit_dwarf, cfg.opt_level) = (true, false, OptLevel::Speed);
    let _art = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&bin)?;
    assert!(bytes.len() < MAX_STANDALONE_AOT_BYTES as usize);
    assert_eq!(inspect_elf64(&bytes)?.debug_bytes, 0);
    check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let syms = list_elf_symbols(&bytes)?;
    assert!(
        COMPILER_SYMBOL_DENYLIST
            .iter()
            .all(|d| !syms.iter().any(|s| s.contains(d)))
    );
    Ok(())
}
fn compile_jit(
    tag: &str,
    src: &str,
    enable_proof_opts: bool,
    fn_filter: Option<&str>,
) -> Result<(JitModule, zed_intern::Interner, String), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let icfg = InspectConfig {
        opt_level: OptLevel::Speed,
        emit: EmitKind::Clif,
        enable_proof_opts,
    };
    let (rm, rp) = (&res.residual_module, &res.residual_rc_plan);
    let clifs = inspect_module_codegen(rm, rp, unit.atoms, Some(&unit.interner), icfg)?;
    let mut clif_all = String::new();
    for c in clifs {
        if fn_filter.is_none_or(|f| c.name == f) {
            clif_all.push_str(&c.clif);
        }
    }
    let jcfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        enable_proof_opts,
    };
    let jit = JitModule::compile(rm, rp, jcfg)?;
    Ok((jit, unit.interner, clif_all))
}
fn alloc_arr(ctx: &mut RtContext, ws: &[OwnedWord]) -> OwnedWord {
    let rs: Vec<_> = ws.iter().collect();
    ctx.heap
        .alloc_array_owned(&rs)
        .unwrap_or_else(|_| OwnedWord::unit())
}
struct HeapFx {
    p0: i64,
    p1: i64,
    ws: Vec<OwnedWord>,
    ctx: RefCell<RtContext>,
}
impl HeapFx {
    fn row_dp(rows: usize) -> Self {
        let cols = 64usize;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let aw: Vec<_> = (0..rows)
            .map(|i| OwnedWord::int((i % 7) as i64 + 65))
            .collect();
        let bw: Vec<_> = (0..cols)
            .map(|j| OwnedWord::int(((j * 3) % 7) as i64 + 65))
            .collect();
        let ws = vec![alloc_arr(&mut ctx, &aw), alloc_arr(&mut ctx, &bw)];
        Self {
            p0: rows as i64,
            p1: cols as i64,
            ws,
            ctx: RefCell::new(ctx),
        }
    }
    fn stencil(steps: usize) -> Self {
        let n = 64usize;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let iw: Vec<_> = (0..n).map(|j| OwnedWord::f64(j as f64 * 0.25)).collect();
        let ws = vec![alloc_arr(&mut ctx, &iw)];
        Self {
            p0: steps as i64,
            p1: n as i64,
            ws,
            ctx: RefCell::new(ctx),
        }
    }
}
impl Drop for HeapFx {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        for w in self.ws.drain(..) {
            let _ = ctx.heap.release(w);
        }
    }
}
fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[theta_pingpong_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{} B)",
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
    assert!(r.work_ratio <= WORK_CAP, "{} {:.2}x", r.name, r.work_ratio);
    r.assert_bytes(bytes)?;
    Ok(())
}
#[test]
fn theta_pingpong_dp_4way_parity_clif_and_cryptosafe_cow() -> TestRes {
    assert_4way_and_stripped_elf("levenshtein_dp", SRC_LEVENSHTEIN_DP, "int:3")?;
    assert_4way_and_stripped_elf("wavefront_lcs", SRC_WAVEFRONT_LCS_DP, "int:5")?;
    assert_4way_and_stripped_elf("stencil_1d_f64", SRC_STENCIL_1D_F64, "int:1")?;
    assert_4way_and_stripped_elf("sm_swap_dp", SRC_SM_SWAP_DP, "int:3")?;
    assert_4way_and_stripped_elf("sm_zero_alloc", SRC_SM_ZERO_ALLOC, "int:102")?;
    assert_4way_and_stripped_elf("cryptosafe_dp", SRC_CRYPTOSAFE_DP, "int:2")?;
    for (tag, src) in [
        ("lev", SRC_LEVENSHTEIN_DP),
        ("lcs", SRC_WAVEFRONT_LCS_DP),
        ("stencil", SRC_STENCIL_1D_F64),
    ] {
        let (_, _, clif_on) = compile_jit(tag, src, true, None)?;
        assert!(
            clif_on.contains("bxor ") && clif_on.contains("+16"),
            "[{tag}] no ping-pong"
        );
    }
    let (jit_cr, it_cr, _) = compile_jit("crypto", SRC_CRYPTOSAFE_DP, true, Some("crypto_dp"))?;
    let sym_cr = it_cr.get("crypto_dp").ok_or("missing crypto_dp")?;
    let mut ca = [0u64; 2];
    for (i, rows) in [4usize, 16].into_iter().enumerate() {
        let fx = HeapFx::row_dp(rows);
        let mut ctx = fx.ctx.borrow_mut();
        let b0 = ctx.heap.stats().total_allocs;
        let (ra, na) = (OwnedWord::int(rows as i64), OwnedWord::int(16));
        let out = jit_cr.call_by_name_owned(sym_cr, &mut ctx, &[&fx.ws[0], &fx.ws[1], &ra, &na])?;
        ca[i] = ctx.heap.stats().total_allocs - b0;
        ctx.heap.release(out)?;
    }
    assert!(ca[1] > ca[0], "@cryptosafe must bail out: {ca:?}");
    Ok(())
}
#[test]
fn pmu_theta_pingpong_dp_zero_per_row_alloc_and_speedup() -> TestRes {
    let (jit_lev, it_lev, _) = compile_jit("lev_on", SRC_LEVENSHTEIN_DP, true, None)?;
    let (jit_off, it_off, _) = compile_jit("lev_off", SRC_LEVENSHTEIN_DP, false, None)?;
    let sym_on = it_lev.get("lev_dp_rows").ok_or("no sym")?;
    let sym_off = it_off.get("lev_dp_rows").ok_or("no sym")?;

    let mut allocs = [0u64; 2];
    for (i, rows) in [64usize, 512].into_iter().enumerate() {
        let fx = HeapFx::row_dp(rows);
        let mut ctx = fx.ctx.borrow_mut();
        let b0 = ctx.heap.stats().total_allocs;
        let (ra, na) = (OwnedWord::int(fx.p0), OwnedWord::int(fx.p1));
        let out =
            jit_lev.call_by_name_owned(sym_on, &mut ctx, &[&fx.ws[0], &fx.ws[1], &ra, &na])?;
        allocs[i] = ctx.heap.stats().total_allocs - b0;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 2);
    }
    assert_eq!(allocs[0], allocs[1], "0 per-row allocs: {allocs:?}");
    assert!(allocs[0] <= 2, "expected <= 2 buffers, got {}", allocs[0]);

    let run_lev = |name: &str, jit: &JitModule, sym| {
        check_scaling(name, 64, 5, HeapFx::row_dp, |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let (r_a, n_a) = (OwnedWord::int(fx.p0), OwnedWord::int(fx.p1));
            let args = [&fx.ws[0], &fx.ws[1], &r_a, &n_a];
            let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &args) else {
                return 0;
            };
            let v = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int());
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.live_objects(), 2);
            black_box(v.unwrap_or(-1).cast_unsigned())
        })
    };
    let r_on = run_lev("lev_dp_pingpong_64_to_512", &jit_lev, sym_on)?;
    r_on.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&r_on, BytesExpectation::MustAllocate)?;
    assert!(r_on.bytes_ratio.unwrap_or(99.0) <= 1.5);
    let r_off = run_lev("lev_dp_no_pingpong_64_to_512", &jit_off, sym_off)?;
    let sp = r_off.work_large as f64 / r_on.work_large.max(1) as f64;
    eprintln!(
        "[pmu] lev@512: on={} off={} ({sp:.2}x) B:{} vs {}",
        r_on.work_large, r_off.work_large, r_on.bytes_large, r_off.bytes_large
    );
    assert!(r_on.work_large < r_off.work_large && r_on.bytes_large * 10 < r_off.bytes_large);

    let (jit_st, it_st, _) = compile_jit("stencil_on", SRC_STENCIL_1D_F64, true, None)?;
    let sym_st = it_st.get("stencil_1d").ok_or("missing stencil_1d")?;
    let r_st = check_scaling(
        "stencil_1d_f64_256_to_2048",
        256,
        5,
        HeapFx::stencil,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let (s_a, n_a) = (OwnedWord::int(fx.p0), OwnedWord::int(fx.p1));
            let Ok(out) = jit_st.call_by_name_owned(sym_st, &mut ctx, &[&fx.ws[0], &s_a, &n_a])
            else {
                return 0;
            };
            let b = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_f64());
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.live_objects(), 1);
            black_box(b.map_or(0, f64::to_bits))
        },
    )?;
    r_st.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&r_st, BytesExpectation::MustAllocate)?;
    assert!(r_st.bytes_ratio.unwrap_or(99.0) <= 1.5);
    Ok(())
}
#[test]
fn pmu_theta_sm_unboxed_expect_zero_and_neg_controls() -> TestRes {
    let (jit_sm, it_sm, _) = compile_jit("sm_zero", SRC_SM_ZERO_ALLOC, true, None)?;
    let sym_sm = it_sm.get("sm_scan_dp").ok_or("missing sm_scan_dp")?;
    let mut ctx0 = RtContext::new(DEFAULT_STACK_LIMIT);
    let xw: Vec<_> = (0..4096).map(|i| OwnedWord::int((i * 3) % 97)).collect();
    let yw: Vec<_> = (0..4096).map(|i| OwnedWord::int((i * 5) % 89)).collect();
    let (x0, y0) = (alloc_arr(&mut ctx0, &xw), alloc_arr(&mut ctx0, &yw));
    let ctx_cell = RefCell::new(ctx0);

    let r_zero = check_scaling(
        "sm_unboxed_expect_zero_512_to_4096",
        512,
        5,
        |n| i64::try_from(n).unwrap_or(i64::MAX),
        |&n| {
            let mut ctx = ctx_cell.borrow_mut();
            let n_a = OwnedWord::int(n);
            let before = ctx.heap.stats().total_allocs;
            let Ok(out) = jit_sm.call_by_name_owned(sym_sm, &mut ctx, &[&n_a, &x0, &y0]) else {
                return 0;
            };
            assert_eq!(ctx.heap.stats().total_allocs, before, "0 inner-loop allocs");
            let v = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int());
            assert!(ctx.heap.release(out).is_ok());
            black_box(v.unwrap_or(-1).cast_unsigned())
        },
    )?;
    r_zero.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&r_zero, BytesExpectation::ExpectZero)?;
    {
        let mut ctx = ctx_cell.borrow_mut();
        ctx.heap.release(x0)?;
        ctx.heap.release(y0)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let quad = check_scaling(
        "neg_ctrl_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            (0..n).fold(0u64, |a, i| {
                (0..n).fold(a, |b, j| b.wrapping_add(black_box((i ^ j) as u64)))
            })
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().iter().sum::<u64>()),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        r_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
