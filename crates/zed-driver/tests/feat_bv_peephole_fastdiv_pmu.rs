//! End-to-end 4-way differential parity (`< 1 MB` stripped ELF), CLIF zero-division
//! inspection, `@cryptosafe` constant-time audit, and Core-0 Hardware-PMU `1x -> 8x`
//! scaling suite for `bv_peephole` + Lemire/Montgomery `FastDiv` (`docs/TODO.md §6.1`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, dump_module_clif,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode,
    compile_source_with_mode, emit_aot_object, inspect_elf64, link_aot_object, run_zir_jit,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed-feat-bv-fastdiv-{tag}-{}-{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn audit_elf_bytes(tag: &str, elf_bytes: &[u8], max_bytes: u64) -> Result<u64, String> {
    let size_bytes = elf_bytes.len() as u64;
    if size_bytes >= max_bytes {
        return Err(format!("[{tag}] ELF {size_bytes} B >= {max_bytes} B"));
    }
    let info = inspect_elf64(elf_bytes).map_err(|e| format!("[{tag}] inspect: {e}"))?;
    if info.debug_bytes != 0 {
        return Err(format!("[{tag}] debug_bytes={}", info.debug_bytes));
    }
    for name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let lower = name.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            if lower.contains(bad) {
                return Err(format!("[{tag}] compiler symbol `{name}` matched `{bad}`"));
            }
        }
    }
    let rpaths = extract_elf_rpaths(elf_bytes).map_err(|e| format!("[{tag}] rpath: {e}"))?;
    if !rpaths.is_empty() {
        return Err(format!("[{tag}] host RPATHs: {rpaths:?}"));
    }
    Ok(size_bytes)
}

fn verify_four_way(tag: &str, src: &str, expected: &str) -> Result<u64, String> {
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .map_err(|e| format!("[{tag}] compile: {e}"))?;
    if unit.has_errors() {
        return Err(format!("[{tag}] diagnostics: {:?}", unit.diagnostics));
    }
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)
            .map_err(|e| format!("[{tag}] 4-way oracle: {e}"))?;
    for (tier, actual) in [
        ("zed-kernel", rep.kernel_canonical.as_str()),
        ("Pre-PE JIT", rep.jit_pre_pe_canonical.as_str()),
        ("Post-PE JIT", rep.jit_post_pe_canonical.as_str()),
        ("AOT ELF", rep.aot_canonical.as_str()),
    ] {
        if actual != expected {
            return Err(format!(
                "[{tag}] {tier}: expected `{expected}`, got `{actual}`"
            ));
        }
    }
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    for (label, m, rc, use_res) in [
        ("Pre-PE", &elab.module, &elab.rc_plan, false),
        ("Post-PE", &res.residual_module, &res.residual_rc_plan, true),
    ] {
        let cfg = RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: use_res,
            ..RunConfig::default()
        };
        let out = run_zir_jit(m, rc, unit.atoms, &unit.interner, &cfg, None)
            .map_err(|e| format!("[{tag}] {label} JIT: {e}"))?;
        if out.live_objects != 0 || out.canonical != expected {
            return Err(format!(
                "[{tag}] {label} JIT live={} out=`{}`",
                out.live_objects, out.canonical
            ));
        }
    }
    let tmp = TempDirGuard::new(tag).map_err(|e| format!("[{tag}] tmp: {e}"))?;
    let exe_path = tmp.0.join(tag);
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &build_cfg).map_err(|e| format!("[{tag}] obj: {e}"))?;
    let linked = link_aot_object(&obj, &build_cfg).map_err(|e| format!("[{tag}] link: {e}"))?;
    let elf_bytes = fs::read(&linked.binary.path).map_err(|e| format!("[{tag}] read: {e}"))?;
    let size = audit_elf_bytes(tag, &elf_bytes, MAX_STANDALONE_AOT_BYTES)?;
    let out = Command::new(&linked.binary.path)
        .output()
        .map_err(|e| format!("[{tag}] exec: {e}"))?;
    if !out.status.success() {
        return Err(format!("[{tag}] ELF exit failure: {out:?}"));
    }
    let stdout = String::from_utf8(out.stdout).map_err(|e| format!("[{tag}] utf8: {e}"))?;
    if stdout.trim() != expected {
        return Err(format!(
            "[{tag}] ELF stdout: expected `{expected}`, got `{}`",
            stdout.trim()
        ));
    }
    Ok(size)
}

fn clif_contains_hw_div(clif: &str) -> bool {
    clif.lines().any(|line| {
        let t = line.trim();
        [
            " sdiv ", " sdiv.", " udiv ", " udiv.", " srem ", " srem.", " urem ", " urem.",
        ]
        .iter()
        .any(|op| t.contains(op))
    })
}

const FASTDIV_EDGE_CASES_SRC: &str = r#"
div_suite(x: int) -> int {
  (x div 2) + (x div 8) + (x div 1024) + (x div -2) + (x div -7)
    + (x div 3) + (x div 7) + (x div 10) + (x div 13) + (x div 997)
    + (x mod 2) + (x mod 16) + (x mod 3) + (x mod 7) + (x mod 10) + (x mod 997)
}

div_zero_check(x: int) -> int {
  a = (x div 0) else #divByZero -> 101;
  b = (x mod 0) else #divByZero -> 202;
  c = (x mod -5) else #divByZero -> 303;
  a + b + c
}

div_min_neg1() -> int {
  imin = -9223372036854775807 - 1;
  big = imin div -1;
  self_div = imin div imin;
  pos_by_min = 42 div imin;
  neg_by_min = (-1) div imin;
  (big - 9223372036854775807) + self_div + pos_by_min + neg_by_min
}

main() -> int {
  imin = -9223372036854775807 - 1;
  imax = 9223372036854775807;
  s = div_suite(0) + div_suite(-1) + div_suite(42) + div_suite(-42) + div_suite(imax) + div_suite(imin);
  (s mod 1000000007) + div_zero_check(17) + div_min_neg1()
}
"#;

const BV_PEEPHOLE_AND_CRYPTOSAFE_SRC: &str = r#"
peephole_mix(x: int, y: int) -> int {
  a = bitAnd(x, 255);
  b = bitAnd(y, 255);
  inv_not = bitXor(bitXor(a, -1), -1);
  inv_neg = -(-a);
  xor_m1 = bitXor(a, -1);
  comp_and = bitAnd(a, bitXor(a, -1));
  comp_or = bitOr(a, bitXor(a, -1));
  comp_xor = bitXor(a, bitXor(a, -1));
  xor_cancel = bitXor(bitXor(a, b), b) + bitXor(bitXor(a, b), a);
  abs_or = bitOr(bitAnd(a, b), a);
  abs_and = bitAnd(bitOr(a, b), a);
  reassoc_and = bitAnd(bitAnd(a, 127), 15) + bitAnd(bitAnd(a, 3), 12) + bitAnd(bitAnd(a, -1), -1);
  reassoc_or = bitOr(bitOr(3, a), 12) + bitOr(bitOr(a, -1), 1);
  reassoc_xor = bitXor(bitXor(a, 85), 170) + bitXor(bitXor(a, 1), -2) + bitXor(bitXor(a, 7), 7);
  dead_mask = bitAnd(bitAnd(x, 15), 255);
  zero_mask = bitAnd(bitAnd(x, 15), 240);
  shl_c = shl(shl(a, 2), 3);
  shr_c = shr(shr(a, 1), 2) + shr(shr(a - 128, 1), 2) + shr(shr(a, 0), 0);
  neg_add = (-a) + b;
  add_cancel = (a - b) + b;
  sub_cancel = ((a + b) - b) + ((a + b) - a);
  blsr = bitXor(a, bitAnd(a, -a));
  rcmp = (if a == a { 1 } else { 0 }) + (if a != a { 10 } else { 0 })
    + (if a <= a { 2 } else { 0 }) + (if a < a { 20 } else { 0 })
    + (if zero_mask == 0 { 4 } else { 0 }) + (if 0 == bitAnd(a, 256) { 8 } else { 0 })
    + (if bitAnd(a, 3) == 0 { 16 } else { 0 });
  inv_not + inv_neg + bitAnd(xor_m1, 255) + comp_and + comp_or + comp_xor + xor_cancel
    + abs_or + abs_and + reassoc_and + reassoc_or + reassoc_xor + dead_mask + zero_mask
    + shl_c + shr_c + neg_add + add_cancel + sub_cancel + blsr + rcmp
}

@cryptosafe
ct_fastdiv_and_bv(secret: int) -> int {
  s = bitAnd(secret, 65535) - 32768;
  (s div 7) + (s mod 10) + (s div 8) + (s mod 16)
    + abs(s) + shr(shr(s, 1), 2) + bitXor(bitXor(s, -1), -1) + bitXor(bitXor(s, 12345), 12345)
}

main() -> int {
  peephole_mix(173, 91) + peephole_mix(-55, 204) + ct_fastdiv_and_bv(12345) + ct_fastdiv_and_bv(54321)
}
"#;

const CONST_DIV_CLIF_AUDIT_SRC: &str = r#"
const_div_kernel(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    x = bitAnd(i * 17 + 31, 65535) - 32768;
    q = (x div 2) + (x div 3) + (x div 7) + (x div 10) + (x div 997) + (x div -3);
    r = (x mod 2) + (x mod 16) + (x mod 3) + (x mod 7) + (x mod 10) + (x mod 997);
    z = (x div 0) else #divByZero -> 0;
    zm = (x mod -5) else #divByZero -> 0;
    bv = bitAnd(bitAnd(x, 3), 12) + bitOr(bitOr(x, -1), 1) + bitXor(bitXor(x, 85), 170)
      + bitXor(bitXor(x, 1), -2) + bitAnd(x, bitXor(x, -1));
    acc' = acc + q + r + z + zm + bv;
  }.acc
}

@cryptosafe
ct_const_div_kernel(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    x = bitAnd(i * 13 + 7, 4095) - 2048;
    acc' = acc + (x div 7) + (x mod 10) + (x div 8) + (x mod 16) + abs(x);
  }.acc
}

main() -> int { const_div_kernel(64) + ct_const_div_kernel(64) }
"#;

const DYN_DIV_NEG_CONTROL_SRC: &str = r#"
dyn_div_kernel(n: int, d: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    q = (i div d) else #divByZero -> 0;
    acc' = acc + q;
  }.acc
}

main() -> int { dyn_div_kernel(32, 7) }
"#;

const PMU_SCALING_KERNEL_SRC: &str = r#"
bench_fastdiv_peephole(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    x = bitAnd(i * 7 + 13, 65535);
    q = (x div 8) + (x div 7) + (x div 10) + (x div 997);
    r = (x mod 16) + (x mod 3) + (x mod 10) + (x mod 997);
    sh = shl(shl(bitAnd(x, 255), 2), 3) + shr(shr(x, 1), 2);
    bv = bitXor(bitXor(x, 255), 255) + bitAnd(bitAnd(x, 255), 15);
    acc' = acc + q + r + sh + bv;
  }.acc
}

main() -> int { bench_fastdiv_peephole(10) }
"#;

#[test]
fn four_way_elf_parity_fastdiv_edge_cases_and_bv_peephole_cryptosafe() -> TestRes {
    for (tag, src) in [
        ("fastdiv_edges", FASTDIV_EDGE_CASES_SRC),
        ("bv_peephole_ct", BV_PEEPHOLE_AND_CRYPTOSAFE_SRC),
        ("const_div_kernel", CONST_DIV_CLIF_AUDIT_SRC),
    ] {
        let rep = verify_differential_with_mode(
            tag,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        let elf_size = verify_four_way(tag, src, &rep.kernel_canonical)?;
        eprintln!(
            "feat_bv_fastdiv_4way_parity[{tag}]: out={} stripped={elf_size} B",
            rep.kernel_canonical
        );
    }

    // Negative controls: mutated expected output fails parity; oversized ELF fails audit.
    assert!(verify_four_way("neg_parity", BV_PEEPHOLE_AND_CRYPTOSAFE_SRC, "int:-999999").is_err());
    let bloated = vec![0u8; MAX_STANDALONE_AOT_BYTES as usize + 64];
    assert!(audit_elf_bytes("neg_bloated", &bloated, MAX_STANDALONE_AOT_BYTES).is_err());
    Ok(())
}

#[test]
fn clif_inspection_proves_zero_hw_div_on_constant_divisors_and_negative_control() -> TestRes {
    let unit = compile_source_with_mode(
        "const_div_clif.zed",
        CONST_DIV_CLIF_AUDIT_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        !clif_contains_hw_div(&clif),
        "constant-divisor CLIF emitted hw div:\n{clif}"
    );
    assert!(
        clif.contains("umulhi"),
        "expected Lemire/Montgomery umulhi FastDiv in CLIF:\n{clif}"
    );

    // Negative control: dynamic divisor loop MUST contain hardware sdiv/srem.
    let neg_unit = compile_source_with_mode(
        "dyn_div_neg.zed",
        DYN_DIV_NEG_CONTROL_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!neg_unit.has_errors(), "{:?}", neg_unit.diagnostics);
    let neg_res = neg_unit.residual().ok_or("missing residual ZIR")?;
    let neg_clif = dump_module_clif(
        &neg_res.residual_module,
        &neg_res.residual_rc_plan,
        neg_unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        clif_contains_hw_div(&neg_clif),
        "negative control expected hw sdiv:\n{neg_clif}"
    );
    Ok(())
}

#[test]
fn pmu_core0_scaling_fastdiv_peephole_zero_heap_and_negative_controls() -> TestRes {
    let unit = compile_source_with_mode(
        "pmu_fastdiv.zed",
        PMU_SCALING_KERNEL_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        !clif_contains_hw_div(&clif),
        "PMU kernel emitted hw division:\n{clif}"
    );

    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig::default(),
    )?;
    let sym = unit
        .interner
        .get("bench_fastdiv_peephole")
        .ok_or("missing symbol")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let linear = WorkExpectation::Linear { min_ratio: 5.0 };

    let report = check_scaling(
        "feat_bv_peephole_fastdiv_scalar_1x_8x",
        2_048,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[arg]) else {
                return 0i64;
            };
            let v = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|w| w.as_int())
                .unwrap_or(0);
            let _ = ctx.heap.release(out);
            v
        },
    )?;
    report.assert_work(linear)?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert!(
        report.work_ratio <= WORK_CAP,
        "work ratio {} > {WORK_CAP}",
        report.work_ratio
    );
    eprintln!(
        "pmu_fastdiv_peephole: metric={:?} work_ratio={:.3}x bytes_small={} bytes_large={}",
        report.metric, report.work_ratio, report.bytes_small, report.bytes_large
    );

    // Fail-closed negative controls: superlinear O(n^2), sublinear O(1), unexpected allocation.
    let neg_super = check_scaling(
        "neg_super",
        128,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..black_box(n) {
                for j in 0..black_box(n) {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            keep(&s);
            s
        },
    );
    assert!(matches!(
        neg_super,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_sub = check_scaling("neg_sub", 256, 3, |n| n, |&n| black_box(n) as u64 ^ 0x55AA)?;
    assert!(matches!(
        neg_sub.assert_work(linear),
        Err(BenchError::WorkBelowMinimum { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..black_box(n) as u64).collect();
            let s: u64 = v.iter().copied().sum();
            keep(&s);
            s
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
