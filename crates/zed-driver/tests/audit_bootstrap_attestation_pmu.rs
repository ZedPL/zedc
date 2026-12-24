//! 4-way differential parity (`zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//! `< 1 MB`, `0` compiler/debug/RPATH symbols, `live_objects() == 0`, `unique_poison_trips() == 0`),
//! fail-closed tamper/chain rejection matrix, and Core-0 Hardware-PMU `1x -> 8x` scaling audit
//! for `zed/bootstrap/attestation/`.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 ZED_RT_ASSERT_UNIQUE=1 taskset -c 0 \
//!   cargo test --profile bench-test -p zed-driver --test audit_bootstrap_attestation_pmu \
//!   --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, SyntaxMode, build_aot, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const GENESIS_TAG: &str = "rust-bootstrap-v0.1";
const GENESIS_DIGEST: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const REBUILD_CMD: &str =
    "env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 ./stage2 emit-obj main.zed stage3.o";
const TARGETS: [&str; 7] = [
    "zedc-x86_64-linux",
    "zedc-aarch64-linux",
    "zedc-x86_64-macos",
    "zedc-aarch64-macos",
    "zedc-x86_64-windows.exe",
    "zedc-aarch64-windows.exe",
    "zedc-wasm32-wasi.wasm",
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn link_attestation_package() -> Result<String, Box<dyn Error>> {
    let entry = repo_root().join("zed/bootstrap/attestation/main.zed");
    let ws = load_workspace_from_file(&entry, &PackageConfig::default())?;
    Ok(link_workspace_to_source(&ws))
}

fn make_hex64(prefix: char, idx: usize) -> String {
    format!("{prefix}{idx:063x}")
}

fn build_valid_ledger(steps: usize) -> String {
    let mut out = String::with_capacity(steps * 420);
    let mut parent_tag = GENESIS_TAG.to_owned();
    let mut parent_b3 = GENESIS_DIGEST.to_owned();
    for step in 1..=steps {
        let tag = format!("bootstrap-step-{step}");
        let sha = make_hex64('a', step);
        let b3 = make_hex64('b', step);
        out.push_str(&format!(
            "{tag}|{parent_tag}|{parent_b3}|{sha}|{b3}|{sha}|{b3}|step {step}|{REBUILD_CMD}\n"
        ));
        parent_tag = tag;
        parent_b3 = b3;
    }
    out
}

fn build_sums(prefix: char, omit: Option<usize>, tamper: Option<usize>) -> String {
    let mut out = String::with_capacity(7 * 96);
    for (idx, target) in TARGETS.iter().enumerate() {
        if omit == Some(idx) {
            continue;
        }
        let mut hex = make_hex64(prefix, idx + 1);
        if tamper == Some(idx) {
            hex.pop();
            hex.push('f');
        }
        out.push_str(&format!("{hex}  {target}\n"));
    }
    out
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing function `{name}`").into())
}

fn compile_release_jit(
    tag: &str,
    src: &str,
    fn_name: &str,
) -> Result<(JitModule, FuncId, CompiledUnit), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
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
    let fid = find_func(&unit, fn_name)?;
    Ok((jit, fid, unit))
}

fn call_i64_bytes(jit: &JitModule, fid: FuncId, bufs: &[&[u8]]) -> Result<i64, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut words = Vec::with_capacity(bufs.len());
    for b in bufs {
        words.push(ctx.heap.alloc_bytes_owned(b)?);
    }
    let refs: Vec<&OwnedWord> = words.iter().collect();
    let out = jit.call_func_owned(fid, &mut ctx, &refs)?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("expected int return")?;
    ctx.heap.release(out)?;
    for w in words {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after call");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "unique poison tripped");
    Ok(val)
}

/// 1. 4-way differential parity (`zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped AOT ELF)
///    plus `< 1 MB` standalone ELF hygiene and zero-leak / zero-poison checks.
#[test]
fn attestation_four_way_parity_and_slim_aot_elf() -> TestRes {
    let src = link_attestation_package()?;
    let expected: i64 = 70701;
    let rep = verify_differential_with_mode(
        "bootstrap_attestation",
        &src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let (jit, main_fid, unit) = compile_release_jit("bootstrap_attestation", &src, "main")?;
    assert_eq!(call_i64_bytes(&jit, main_fid, &[])?, expected);

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin = std::env::temp_dir().join(format!("zed_att_audit_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "non-zero debug bytes");
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "AOT ELF failed: {:?}", run.status);
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        stdout.trim() == "70701" || stdout.trim() == "int:70701",
        "unexpected AOT stdout: {stdout:?}"
    );
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

/// 2. Fail-closed negative-control matrix covering ledger chain breaks, DDC trojan divergence,
///    missing targets, and cross-host SHA-256 / BLAKE3 1-nibble tampers.
#[test]
fn attestation_fail_closed_tamper_and_chain_matrix() -> TestRes {
    let src = link_attestation_package()?;
    let (jit, led_fid, unit) = compile_release_jit("att_matrix", &src, "att_check_ledger_status")?;
    let rel_fid = find_func(&unit, "att_check_release7_status")?;
    let (gt, gd) = (GENESIS_TAG.as_bytes(), GENESIS_DIGEST.as_bytes());
    let good = build_valid_ledger(4);

    assert_eq!(
        call_i64_bytes(&jit, led_fid, &[gt, gd, good.as_bytes()])?,
        1
    );
    assert_eq!(
        call_i64_bytes(&jit, led_fid, &[b"bad-tag", gd, good.as_bytes()])?,
        1000
    );
    assert_eq!(call_i64_bytes(&jit, led_fid, &[gt, gd, b"\n"])?, 2000);
    assert_eq!(
        call_i64_bytes(&jit, led_fid, &[gt, gd, b"bootstrap-step-1|short\n"])?,
        3010
    );

    let skip = good.replacen("bootstrap-step-2|", "bootstrap-step-3|", 1);
    assert_eq!(
        call_i64_bytes(&jit, led_fid, &[gt, gd, skip.as_bytes()])?,
        4020
    );
    let broken_par = good.replacen(
        &format!("bootstrap-step-2|bootstrap-step-1|{}", make_hex64('b', 1)),
        &format!("bootstrap-step-2|bootstrap-step-1|{}", make_hex64('c', 99)),
        1,
    );
    assert_eq!(
        call_i64_bytes(&jit, led_fid, &[gt, gd, broken_par.as_bytes()])?,
        5020
    );
    let ddc_trojan = good.replacen(&make_hex64('b', 1), &make_hex64('d', 77), 1);
    assert_eq!(
        call_i64_bytes(&jit, led_fid, &[gt, gd, ddc_trojan.as_bytes()])?,
        7010
    );
    let non_herm = good.replacen("SOURCE_DATE_EPOCH=0", "SOURCE_DATE_EPOCH=1", 1);
    assert_eq!(
        call_i64_bytes(&jit, led_fid, &[gt, gd, non_herm.as_bytes()])?,
        8010
    );

    let sha_a = build_sums('1', None, None);
    let b3_a = build_sums('2', None, None);
    let (sa, ba) = (sha_a.as_bytes(), b3_a.as_bytes());
    assert_eq!(call_i64_bytes(&jit, rel_fid, &[sa, ba, sa, ba])?, 1);
    let sha_miss = build_sums('1', Some(6), None);
    assert_eq!(
        call_i64_bytes(&jit, rel_fid, &[sha_miss.as_bytes(), ba, sa, ba])?,
        1000
    );
    let sha_bad = build_sums('1', None, Some(3));
    assert_eq!(
        call_i64_bytes(&jit, rel_fid, &[sa, ba, sha_bad.as_bytes(), ba])?,
        5040
    );
    let b3_bad = build_sums('2', None, Some(4));
    assert_eq!(
        call_i64_bytes(&jit, rel_fid, &[sa, ba, sa, b3_bad.as_bytes()])?,
        6050
    );
    Ok(())
}

struct BytesBag {
    ctx: RefCell<RtContext>,
    words: Vec<OwnedWord>,
    n: Option<OwnedWord>,
    expected: i64,
}

impl BytesBag {
    fn new(bufs: &[&[u8]], n: Option<i64>, expected: i64) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let words = bufs
            .iter()
            .filter_map(|b| ctx.heap.alloc_bytes_owned(b).ok())
            .collect();
        Self {
            ctx: RefCell::new(ctx),
            words,
            n: n.map(OwnedWord::int),
            expected,
        }
    }
}

impl Drop for BytesBag {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        for w in self.words.drain(..) {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "BytesBag leaked heap");
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }
}

/// 3. Core-0 Hardware-PMU `1x -> 8x` scaling proving stepping-stone ledger verification scales
///    linearly in `RetiredInstructions` with `0 B` heap allocation (`BytesExpectation::ExpectZero`).
#[test]
fn pmu_scaling_stepping_stone_ledger_linear_zero_alloc() -> TestRes {
    let src = link_attestation_package()?;
    let (jit, fid, _unit) = compile_release_jit("pmu_ledger", &src, "att_count_verified_steps")?;
    let rep = check_scaling(
        "bootstrap_attestation_ledger_linear",
        64,
        5,
        |n| {
            let led = build_valid_ledger(n);
            BytesBag::new(
                &[
                    GENESIS_TAG.as_bytes(),
                    GENESIS_DIGEST.as_bytes(),
                    led.as_bytes(),
                ],
                None,
                n as i64,
            )
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let base_live = ctx.heap.live_objects();
            let args = [&fx.words[0], &fx.words[1], &fx.words[2]];
            let out = jit
                .call_func_owned(fid, &mut ctx, &args)
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert_eq!(val, fx.expected);
            assert_eq!(ctx.heap.live_objects(), base_live);
            black_box(val)
        },
    )?;
    eprintln!(
        "[pmu] {} {:?} {:.2}x ({}->{}) bytes={}->{}",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

/// 4. Core-0 Hardware-PMU `1x -> 8x` scaling proving 7-target `SHA256SUMS.txt` + `BLAKE3SUMS`
///    cross-host verification scales linearly with `0 B` heap allocation.
#[test]
fn pmu_scaling_release7_cross_host_linear_zero_alloc() -> TestRes {
    let src = link_attestation_package()?;
    let (jit, fid, _unit) = compile_release_jit("pmu_rel7", &src, "att_verify_release7_batch")?;
    let sha = build_sums('1', None, None);
    let b3 = build_sums('2', None, None);
    let rep = check_scaling(
        "bootstrap_attestation_release7_linear",
        32,
        5,
        |n| {
            BytesBag::new(
                &[sha.as_bytes(), b3.as_bytes(), sha.as_bytes(), b3.as_bytes()],
                Some(n as i64),
                (n * 7) as i64,
            )
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let base_live = ctx.heap.live_objects();
            let Some(n_word) = fx.n.as_ref() else {
                return black_box(-1);
            };
            let args = [
                &fx.words[0],
                &fx.words[1],
                &fx.words[2],
                &fx.words[3],
                n_word,
            ];
            let out = jit
                .call_func_owned(fid, &mut ctx, &args)
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert_eq!(val, fx.expected);
            assert_eq!(ctx.heap.live_objects(), base_live);
            black_box(val)
        },
    )?;
    eprintln!(
        "[pmu] {} {:?} {:.2}x ({}->{}) bytes={}->{}",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

/// 5. Fail-closed PMU negative controls proving both `WorkExpectation` and `BytesExpectation`
///    reject quadratic regressions and unexpected heap allocations.
#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![0x5a; black_box(n * 16)];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
