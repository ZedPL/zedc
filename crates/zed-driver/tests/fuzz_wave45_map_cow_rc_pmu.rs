//! Wave 45 Adversarial Perceus `RC=1`/`RC=2` `FlatMap`/`PMap`/`FlatVec`/`BiMap` CoW & Aliasing
//! Fuzzer: 312 deterministic Zed programs (6 families x 52) verified with 4-way differential
//! parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler/
//! debug/RPATH symbols, `ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`,
//! `unique_poison_trips() == 0`), plus Core-0 hardware-PMU `1x -> 8x` scaling (`n = 64 -> 512`,
//! above `FlatSlab`'s `BUCKET_POOL_LIMIT = 64` cliff) and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const CASES: usize = 52;
const PMU_N: usize = 64;

#[derive(Clone, Debug)]
struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        })
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn range(&mut self, n: usize) -> usize {
        if n <= 1 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }
}

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_w45_{tag}_{}_{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_4way_and_elf(tag: &str, src: &str, deep_elf: bool) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("{tag}: 4-way failed: {e}\n--- SRC ---\n{src}"))?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{tag}");
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical, "{tag}");
    assert_eq!(rep.kernel_canonical, rep.aot_canonical, "{tag}");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF >= 1 MB"
    );
    if !deep_elf {
        return Ok(rep.aot_size_bytes);
    }
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    let tmp = TmpDir::new(tag)?;
    let exe = tmp.0.join(tag);
    let mut cfg = BuildConfig::new(exe.clone());
    cfg.strip = true;
    let _ = build_aot(&unit, &cfg)?;
    let elf = fs::read(&exe)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "{tag}: RPATH leaked");
    let run = Command::new(&exe)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(
        run.status.success(),
        "{tag}: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        rep.kernel_canonical
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: JIT leaked heap objects");
    Ok(audit.total_bytes)
}

/// Family 1: `FlatMap` growth across `8->16->32->64->128` buckets + `RC=1`/`RC=2` snapshots.
fn gen_f1_flatmap_growth_alias(idx: usize, rng: &mut Rng) -> String {
    let n = [10usize, 18, 36, 72, 108][idx % 5];
    let snap = 3 + rng.range(n.saturating_sub(4).max(1));
    let (st, mu, pk) = (1 + rng.range(5), 2 + rng.range(7), rng.range(n));
    if idx % 3 != 0 {
        format!(
            "main() -> int {{\nres = loop i {{\n  initial .m: Map(int, int) = Map();\n  \
             initial .snap: Map(int, int) = Map();\n  while i < {n};\n  \
             k = (i * {st}) mod {n}; v = i * {mu} + 1; m1 = m.set(k, v);\n  \
             snap' = if i == {snap} {{ m1 }} else {{ snap }};\n  \
             m' = if i == {snap} {{ m1.set(k, v + 77) }} else {{ m1 }};\n}};\n\
             a = res.m[{pk}] else #notFound -> -1; b = res.snap[{pk}] else #notFound -> -2;\n\
             c = res.m[{snap}] else #notFound -> -3; d = res.snap[{snap}] else #notFound -> -4;\n\
             res.m.len * 1000 + res.snap.len * 100 + a + b + c + d\n}}"
        )
    } else {
        format!(
            "main() -> int {{\nm = loop i {{\n  initial .acc: Map(int, int) = Map();\n  \
             while i < {n};\n  acc' = acc.set((i * {st}) mod ({n} + 7), i * {mu} + 3);\n}}.acc;\n\
             v1 = m[{pk}] else #notFound -> -1; v2 = m[{snap}] else #notFound -> -5;\n\
             m.len * 100 + v1 + v2\n}}"
        )
    }
}

/// Family 2: `remove` + re-insert tombstones under unique `RC=1` and promoted `RC=2` `PMap`.
fn gen_f2_tombstones_remove_reinsert(idx: usize, rng: &mut Rng) -> String {
    let n = [12usize, 24, 48, 84][idx % 4];
    let (dm, rm) = (2 + rng.range(4), 3 + rng.range(4));
    let (snap, pa, pb) = (4 + rng.range(n / 2), rng.range(n), rng.range(n));
    let (si, ss, st) = if idx % 2 == 1 {
        (
            "initial .snap: Map(int, int) = Map();",
            format!("snap' = if i == {snap} {{ m2 }} else {{ snap }};"),
            format!("sv = res.snap[{pa}] else #notFound -> -9;\nres.snap.len * 10 + sv +"),
        )
    } else {
        ("", String::new(), String::new())
    };
    format!(
        "main() -> int {{\nres = loop i {{\n  initial .m: Map(int, int) = Map(); {si}\n  \
         while i < {n};\n  m1 = m.set(i, i * 11 + 5);\n  \
         m2 = if (i mod {dm}) == 0 {{ m1.remove(i / 2) }} else {{ m1 }};\n  {ss}\n  \
         m' = if (i mod {rm}) == 1 {{ m2.set(i / 2, i * 13 + 7) }} else {{ m2.remove(i + {n}) }};\n}};\n\
         v1 = res.m[{pa}] else #notFound -> -1; v2 = res.m[{pb}] else #notFound -> -2;\n\
         h1 = if res.m.contains({pa}) {{ 1 }} else {{ 0 }};\n\
         {st} res.m.len * 100 + v1 + v2 + h1\n}}"
    )
}

/// Family 3: `FlatVec` CoW (`push`, `set`, `pop`, `#outOfBounds`/`#empty`) `RC=1`/`RC=2`.
fn gen_f3_flatvec_cow(idx: usize, rng: &mut Rng) -> String {
    let n = [10usize, 24, 52, 80][idx % 4];
    let (snap, pm, om) = (3 + rng.range(n / 2), 4 + rng.range(4), 3 + rng.range(5));
    let pk = rng.range(n);
    if idx % 2 == 0 {
        format!(
            "main() -> int {{\nres = loop i {{\n  \
             initial .xs: [int] = []; initial .snap: [int] = []; initial .popped = 0;\n  \
             while i < {n};\n  xs1: [int] = xs.push(i * 3 + 1);\n  \
             snap' = if i == {snap} {{ xs1 }} else {{ snap }};\n  \
             idx = if (i mod {om}) == 0 {{ i + 50 }} else {{ i / 2 }};\n  \
             xs2: [int] = xs1.set(idx, i * 7 + 2) else #outOfBounds -> xs1;\n  \
             (xs3, pv) = if (i mod {pm}) == 3 {{ xs2.pop() else #empty -> ([], -1) }}
               else {{ (xs2, 0) }};\n  \
             xs' = xs3; popped' = popped + pv;\n}};\n\
             a = res.xs[{pk}] else #outOfBounds -> -11; b = res.snap[0] else #outOfBounds -> -13;\n\
             res.xs.len * 100 + res.snap.len * 10 + res.popped + a + b\n}}"
        )
    } else {
        format!(
            "main() -> int {{\nres = loop i {{\n  initial .xs: [int] = []; initial .acc = 0;\n  \
             while i < {n};\n  xs1: [int] = xs.push(i * 5 + 2);\n  \
             xs2: [int] = xs1.set(i / 2, i * 2 + 9) else #outOfBounds -> [];\n  \
             (xs3, pv) = if (i mod {pm}) == 2 {{ xs2.pop() else #empty -> ([], -3) }}
               else {{ (xs2, 1) }};\n  \
             xs' = xs3; acc' = acc + pv;\n}};\n\
             v = res.xs[{pk}] else #outOfBounds -> -7;\nres.xs.len * 100 + res.acc + v\n}}"
        )
    }
}

/// Family 4: `BiMap` overwrite invertibility & dynamic `.inverse else #collision`.
fn gen_f4_bimap_overwrite_invert(idx: usize, rng: &mut Rng) -> String {
    let base = 10 + (rng.range(40) as i64);
    let steps = 4 + rng.range(12);
    let ov = if idx % 2 == 1 { base + 1 } else { base + 500 };
    let (b1, b2, b3) = (base + 1, base + 2, base + 3);
    format!(
        "main() -> int {{\nbm = {{ #a <-> {base}, #b <-> {b1}, #c <-> {b2}, #d <-> {b3} }};\n\
         r1 = match bm.inv[{b2}] {{ #a -> 1, #b -> 2, #c -> 3, #d -> 4 }};\n\
         r2 = bm.inv.inv[#a];\n\
         res = loop i {{\n  initial .m: Map(int, int) = Map();\n  \
         initial .snap: Map(int, int) = Map();\n  while i < {steps};\n  \
         m1 = m.set(i, {base} + i);\n  snap' = if i == 2 {{ m1 }} else {{ snap }};\n  \
         m' = if i == 3 {{ m1.set(0, {ov}) }} else {{ m1 }};\n}};\n\
         inv_cur = res.m.inverse else #collision -> Map();\n\
         inv_snap = res.snap.inverse else #collision -> Map();\n\
         kc = inv_cur[{ov}] else #notFound -> -7; ks = inv_snap[{base}] else #notFound -> -9;\n\
         r1 + r2 + inv_cur.len * 10 + inv_snap.len + kc + ks\n}}"
    )
}

/// Family 5: Nested maps of lists of strings (`Map(int, [Utf8String])`) CoW & aliasing.
fn gen_f5_nested_map_list_str(idx: usize, rng: &mut Rng) -> String {
    let (n, bkts) = (8 + rng.range(24), 3 + rng.range(6));
    let (snap, del, pk) = (2 + rng.range(n / 2), 3 + rng.range(n / 2), rng.range(bkts));
    let words = ["alpha", "beta", "gamma", "delta", "omega", "sigma"];
    let (w0, w1) = (words[idx % words.len()], words[(idx + 2) % words.len()]);
    format!(
        "main() -> int {{\nempty: [Utf8String] = [];\nres = loop i {{\n  \
         initial .m: Map(int, [Utf8String]) = Map();\n  \
         initial .snap: Map(int, [Utf8String]) = Map();\n  while i < {n};\n  \
         k = i mod {bkts}; cur: [Utf8String] = m[k] else #notFound -> empty;\n  \
         tok = if (i mod 2) == 0 {{ \"{w0}\" }} else {{ \"{w1}\" }};\n  \
         m1 = m.set(k, cur.push(tok));\n  snap' = if i == {snap} {{ m1 }} else {{ snap }};\n  \
         m' = if i == {del} {{ m1.remove((k + 1) mod {bkts}) }} else {{ m1 }};\n}};\n\
         xs: [Utf8String] = res.m[{pk}] else #notFound -> empty;\n\
         sx: [Utf8String] = res.snap[{pk}] else #notFound -> empty;\n\
         j = xs.concat(\"-\"); sj = sx.concat(\":\"); b0 = j.byte_at(0) else #outOfBounds -> 0;\n\
         res.m.len * 100 + res.snap.len * 10 + j.len + sj.len + b0\n}}"
    )
}

/// Family 6: Conditional updates inside `Gamma`/`match`/`Theta`/`ElseHandle` loops.
fn gen_f6_gamma_match_theta_else(idx: usize, rng: &mut Rng) -> String {
    let (n, km, vm) = (14 + rng.range(36), 5 + rng.range(11), 2 + rng.range(5));
    let (snap, pk) = (4 + rng.range(n / 2), rng.range(km));
    format!(
        "main() -> int {{\nbm = {{ 10 <-> 100, 20 <-> 200, 30 <-> 300 }};\nres = loop i {{\n  \
         initial .m: Map(int, int) = Map(); initial .xs: [int] = [];\n  \
         initial .snap: Map(int, int) = Map(); initial .ea = 0;\n  while i < {n};\n  \
         k = i mod {km}; t = i mod 3;\n  fb = bm[(i mod 4) * 10] else #notFound -> 9;\n  \
         cv = m[k] else #notFound -> fb;\n  nm: Map(int, int) = match t {{\n    \
         0 -> m.set(k, i * {vm} + 1), 1 -> m.remove(k), _ -> m.set(k, cv + 1),\n  }};\n  \
         ov = xs[k + 10] else #outOfBounds -> -5;\n  nxs: [int] = match t {{\n    \
         0 -> xs.push(k), 1 -> xs.set(k, i) else #outOfBounds -> xs, _ -> xs.push(ov),\n  }};\n  \
         snap' = if i == {snap} {{ nm }} else {{ snap }};\n  \
         m' = nm; xs' = nxs; ea' = ea + t + 1;\n}};\n\
         mv = res.m[{pk}] else #notFound -> -1; sv = res.snap[{pk}] else #notFound -> -2;\n\
         bv = bm.inv[200];\n\
         res.m.len * 100 + res.xs.len * 10 + res.snap.len + res.ea + mv + sv + bv + {idx}\n}}"
    )
}

fn run_family(name: &str, seed: u64, make_src: fn(usize, &mut Rng) -> String) -> TestRes {
    let mut rng = Rng::new(seed);
    let mut max_elf = 0u64;
    for i in 0..CASES {
        let src = make_src(i, &mut rng);
        max_elf = max_elf.max(assert_4way_and_elf(
            &format!("w45_{name}_{i}"),
            &src,
            i % 13 == 0,
        )?);
    }
    eprintln!("[W45-{name}] {CASES}/{CASES} 4-way PASS (max ELF={max_elf} B)");
    Ok(())
}

#[test]
fn fuzz_wave45_312_programs_4way_parity_and_unique_rc() -> TestRes {
    run_family(
        "f1_flatmap_growth",
        0x4501_0001,
        gen_f1_flatmap_growth_alias,
    )?;
    run_family(
        "f2_tombstones",
        0x4502_0002,
        gen_f2_tombstones_remove_reinsert,
    )?;
    run_family("f3_flatvec_cow", 0x4503_0003, gen_f3_flatvec_cow)?;
    run_family("f4_bimap_inv", 0x4504_0004, gen_f4_bimap_overwrite_invert)?;
    run_family("f5_nested_str", 0x4505_0005, gen_f5_nested_map_list_str)?;
    run_family("f6_gamma_else", 0x4506_0006, gen_f6_gamma_match_theta_else)?;
    Ok(())
}

const PMU_BENCH_SRC: &str = r#"
local OPS = { #add <-> 1, #sub <-> 2, #mul <-> 3, #div <-> 4 };
bench_unique_flatmap(n: int) -> int {
  m = loop i {
    initial .acc: Map(int, int) = Map();
    while i < n;
    m1 = acc.set(i, i * 3 + 1);
    acc' = if (i mod 8) == 7 { m1.remove(i - 4).set(i - 4, i * 5) } else { m1 };
  }.acc;
  v0 = m[0] else #notFound -> -1;
  vn = m[n - 1] else #notFound -> -1;
  m.len + v0 + vn
}
bench_unique_flatvec(n: int) -> int {
  xs = loop i {
    initial .a: [int] = [];
    while i < n;
    a1 = a.push(i * 2 + 1);
    a' = a1.set(i / 2, i * 3) else #outOfBounds -> [];
  }.a;
  v = xs[n - 1] else #outOfBounds -> -1;
  xs.len + v
}
bench_const_bimap_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  op = match i mod 4 { 0 -> #add, 1 -> #sub, 2 -> #mul, _ -> #div };
  c = OPS[op];
  back = OPS.inv[c];
  inc = match back { #add -> 1, #sub -> 2, #mul -> 3, #div -> 4 };
  acc' = acc + c + inc;
}.acc;
main() -> int =
  bench_unique_flatmap(64) + bench_unique_flatvec(64) + bench_const_bimap_zero_alloc(64);
"#;

fn compile_jit_fn(tag: &str, src: &str, name: &str) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode(tag, src, cfg, DotAssign)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: unit.atoms,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let sym = unit.interner.get(name).ok_or("missing entry symbol")?;
    let fid = jit.func_by_name(sym).ok_or("missing compiled function")?;
    Ok((jit, fid))
}

fn call_jit_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
    let arg = OwnedWord::int(black_box(n));
    let out = jit.call_func_owned(fid, ctx, &[&arg]);
    assert!(out.is_ok(), "JIT call failed: {:?}", out.err());
    let mut val = -1;
    if let Ok(w) = out {
        if let Ok(r) = w.as_ref(&ctx.heap) {
            val = r.as_int().unwrap_or(-1);
        }
        assert!(ctx.heap.release(w).is_ok(), "release failed");
    }
    assert_eq!(ctx.heap.live_objects(), 0, "RC heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "unique poison tripped");
    val
}

fn assert_linear_pmu(rep: &ScalingReport, expect_bytes: BytesExpectation) -> TestRes {
    let cap = if cfg!(debug_assertions) {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    };
    eprintln!(
        "[W45-PMU] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= cap,
        "{}: work {:.2}x > {cap:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(expect_bytes)?;
    if let BytesExpectation::MustAllocate = expect_bytes {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(
            br <= HARD_LIMIT_RATIO,
            "{}: bytes {:.2}x > {HARD_LIMIT_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn pmu_wave45_flatmap_flatvec_linear_64_to_512_and_negative_controls() -> TestRes {
    let _ = assert_4way_and_elf("w45_pmu_bench_4way", PMU_BENCH_SRC, true)?;
    let (jit_map, fid_map) = compile_jit_fn("w45_pmu_map", PMU_BENCH_SRC, "bench_unique_flatmap")?;
    let (jit_vec, fid_vec) = compile_jit_fn("w45_pmu_vec", PMU_BENCH_SRC, "bench_unique_flatvec")?;
    let (jit_bm, fid_bm) =
        compile_jit_fn("w45_pmu_bm", PMU_BENCH_SRC, "bench_const_bimap_zero_alloc")?;
    let mk = |n: usize| {
        let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
        c.heap.set_assert_unique_poison(true);
        (n as i64, c)
    };
    let r_map = check_scaling_fresh(
        "w45_unique_flatmap_64_to_512",
        PMU_N,
        5,
        mk,
        |(n, mut c)| {
            let v = call_jit_i64(&jit_map, fid_map, &mut c, n);
            (black_box(v), c)
        },
    )?;
    assert_linear_pmu(&r_map, BytesExpectation::MustAllocate)?;
    let r_vec = check_scaling_fresh(
        "w45_unique_flatvec_64_to_512",
        PMU_N,
        5,
        mk,
        |(n, mut c)| {
            let v = call_jit_i64(&jit_vec, fid_vec, &mut c, n);
            (black_box(v), c)
        },
    )?;
    assert_linear_pmu(&r_vec, BytesExpectation::MustAllocate)?;
    let mut ctx_bm = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx_bm.heap.set_assert_unique_poison(true);
    let r_bm = check_scaling(
        "w45_const_bimap_zero_alloc",
        PMU_N,
        5,
        |n| n as i64,
        |&n| black_box(call_jit_i64(&jit_bm, fid_bm, &mut ctx_bm, n)),
    )?;
    assert_linear_pmu(&r_bm, BytesExpectation::ExpectZero)?;
    let neg_quad = check_scaling(
        "w45_neg_quadratic_lcg",
        64,
        3,
        |n| n,
        |&n| {
            let mut st = 0x1234_5678_9ABC_DEF1u64;
            for _ in 0..n {
                for _ in 0..n {
                    st = st.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                }
            }
            black_box(st)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(matches!(
        r_map.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        r_bm.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
