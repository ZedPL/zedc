//! Idiomatic zero-magic audit for `zed/lib/crypto.zed`, `zed/lib/crypto/{aead,x25519}.zed`,
//! `zed/lib/arch/*.zed`, and `zed/lib/math.zed`:
//! 1. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
//!    with `check_standalone_elf` (`debug_bytes == 0`, `0` compiler symbols, `0` RPATHs).
//! 2. Core-0 hardware-PMU `1x -> 8x` scaling (`MustAllocate` via `check_scaling_fresh` with
//!    `n_small >= 128` and `ExpectZero` `O(1)`), `live_objects() == 0`, `unique_poison_trips() == 0`.
//! 3. Fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, build_aot,
    compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_idiom_cam_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn load_linked_file(rel_from_repo: &str) -> Result<String, Box<dyn Error>> {
    let p = repo_root().join(rel_from_repo);
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&p, &pkg)?;
    assert!(!ws.has_errors(), "{rel_from_repo}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn link_arch_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let arch_dst = tmp.path().join("arch");
    fs::create_dir_all(&arch_dst)?;
    let lib_src = repo_root().join("zed/lib");
    fs::copy(
        lib_src.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for ent in fs::read_dir(lib_src.join("arch"))? {
        let ent = ent?;
        let p = ent.path();
        if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, arch_dst.join(ent.file_name()))?;
        }
    }
    let entry = tmp.path().join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_file(rel_from_repo: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let src = load_linked_file(rel_from_repo)?;
        Self::compile_source(rel_from_repo, &src, names)
    }

    fn compile_arch_driver(
        tag: &str,
        entry_src: &str,
        names: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        let src = link_arch_driver(tag, entry_src)?;
        Self::compile_source(tag, &src, names)
    }

    fn compile_source(label: &str, src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let mut fids = Vec::with_capacity(names.len());
        for &nm in names {
            let sym = unit
                .interner
                .get(nm)
                .ok_or_else(|| format!("missing `{nm}`"))?;
            let fid = res
                .residual_module
                .funcs
                .iter_enumerated()
                .find_map(|(id, f)| (f.name == sym).then_some(id))
                .ok_or_else(|| format!("missing residual func `{nm}`"))?;
            fids.push((nm.to_string(), fid));
        }
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fids })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        self.fids
            .iter()
            .find_map(|(n, id)| (n == name).then_some(*id))
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn alloc_bytes(ctx: &mut RtContext, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(bs.len());
    for &b in bs {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn call_and_release(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn verify_4way_and_elf(tag: &str, src: &str, want: &str) -> TestRes {
    let fname = format!("{tag}.zed");
    let rep = verify_differential_with_mode(
        &fname,
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, want, "[{tag}] kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "[{tag}] pre-PE mismatch");
    assert_eq!(rep.jit_post_pe_canonical, want, "[{tag}] post-PE mismatch");
    assert_eq!(rep.aot_canonical, want, "[{tag}] AOT mismatch");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let cu =
        compile_source_with_mode(&fname, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!cu.has_errors(), "[{tag}] compile failed");
    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.path().join(format!("{tag}.elf"));
    let _ = build_aot(&cu, &BuildConfig::new(&bin))?;
    let elf = fs::read(&bin)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "[{tag}] DWARF debug bytes leaked");
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    let run = Command::new(&bin).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), want);
    eprintln!(
        "[{tag}] 4-way PASS ({want}), stripped ELF={} B (< 1 MB), debug=0, rpath=0, syms=0",
        audit.total_bytes
    );
    Ok(())
}

fn assert_linear_alloc(label: &str, rep: &ScalingReport) -> TestRes {
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "{label} work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep.work_ratio
    );
    eprintln!(
        "[{label}] PMU Linear+MustAllocate PASS: work_ratio={:.2}x bytes_ratio={:.2}x",
        rep.work_ratio,
        rep.bytes_ratio.unwrap_or(0.0)
    );
    Ok(())
}

fn run_linear_int_bench(rel: &str, fn_name: &str, tag: &str, n_small: usize) -> TestRes {
    let m = CompiledMod::compile_file(rel, &[fn_name])?;
    let fid = m.fid(fn_name)?;
    let rep = check_scaling_fresh(
        tag,
        n_small,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let out = call_and_release(&m.jit, fid, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            out
        },
    )?;
    assert_linear_alloc(tag, &rep)
}

#[test]
fn audit_4way_elf_crypto_aead_x25519() -> TestRes {
    verify_4way_and_elf(
        "idiom_crypto_core",
        &load_linked_file("zed/lib/crypto.zed")?,
        "int:1111",
    )?;
    verify_4way_and_elf(
        "idiom_crypto_aead",
        &load_linked_file("zed/lib/crypto/aead.zed")?,
        "int:111",
    )?;
    verify_4way_and_elf(
        "idiom_crypto_x25519",
        &load_linked_file("zed/lib/crypto/x25519.zed")?,
        "int:11",
    )
}

#[test]
fn audit_4way_elf_math_and_arch() -> TestRes {
    verify_4way_and_elf(
        "idiom_math_core",
        &load_linked_file("zed/lib/math.zed")?,
        "int:1111",
    )?;
    let arch_src = link_arch_driver(
        "idiom_arch_driver",
        r#"
import arch.arch_test.{arch_self_check};
main() -> int = arch_self_check();
"#,
    )?;
    verify_4way_and_elf("idiom_arch_suite", &arch_src, "int:707")
}

#[test]
fn audit_pmu_linear_crypto_aead_math_arch() -> TestRes {
    run_linear_int_bench(
        "zed/lib/crypto.zed",
        "crypto_bench_sha256_bytes",
        "idiom_crypto_sha256_256_to_2048",
        256,
    )?;
    run_linear_int_bench(
        "zed/lib/crypto/aead.zed",
        "aead_bench_seal_bytes",
        "idiom_aead_seal_256_to_2048",
        256,
    )?;
    run_linear_int_bench(
        "zed/lib/math.zed",
        "math_bench_neumaier_linear",
        "idiom_math_neumaier_256_to_2048",
        256,
    )?;

    let arch_mod = CompiledMod::compile_arch_driver(
        "idiom_arch_utf16_bench",
        r#"
import arch.ffi_bridge.{utf8_to_utf16le_checked};
bench_utf8_to_utf16(bs: [int]) -> int {
  out = utf8_to_utf16le_checked(bs) else _ -> [];
  out.len()
}
main() -> int = bench_utf8_to_utf16([65, 66, 67]);
"#,
        &["bench_utf8_to_utf16"],
    )?;
    let fid = arch_mod.fid("bench_utf8_to_utf16")?;
    let rep_arch = check_scaling_fresh(
        "idiom_arch_utf8_utf16_256_to_2048",
        256,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let buf = alloc_bytes(&mut ctx, &vec![b'Z'; n])
                .unwrap_or_else(|e| unreachable!("alloc_bytes failed: {e:?}"));
            (ctx, buf)
        },
        |(mut ctx, buf)| {
            let out = call_and_release(&arch_mod.jit, fid, &mut ctx, &[&buf]);
            assert!(ctx.heap.release(buf).is_ok());
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            out
        },
    )?;
    assert_linear_alloc("idiom_arch_utf8_utf16_256_to_2048", &rep_arch)
}

#[test]
fn audit_pmu_o1_zero_alloc_and_negative_controls() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. O(1) ExpectZero: @cryptosafe crypto_bench_ct_o1
    let c_mod = CompiledMod::compile_file("zed/lib/crypto.zed", &["crypto_bench_ct_o1"])?;
    let fid_ct = c_mod.fid("crypto_bench_ct_o1")?;
    let rep_ct = check_scaling(
        "idiom_crypto_ct_o1_zero_alloc",
        128,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc ^= call_and_release(&c_mod.jit, fid_ct, &mut ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep_ct.metric, WorkMetric::RetiredInstructions));
    rep_ct.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_ct.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[idiom_crypto_ct_o1] PMU O(1)+ExpectZero PASS: work_ratio={:.2}x",
        rep_ct.work_ratio
    );

    // 2. O(1) ExpectZero: zed/lib/math.zed q16_mul
    let m_mod = CompiledMod::compile_file("zed/lib/math.zed", &["q16_mul"])?;
    let fid_q16 = m_mod.fid("q16_mul")?;
    let rep_q16 = check_scaling(
        "idiom_math_q16_mul_o1_zero_alloc",
        128,
        3,
        |n| (OwnedWord::int(n as i64 * 65536), OwnedWord::int(98304)),
        |(a, b)| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc ^= call_and_release(&m_mod.jit, fid_q16, &mut ctx, &[a, b]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep_q16.metric, WorkMetric::RetiredInstructions));
    rep_q16.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_q16.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[idiom_math_q16_mul] PMU O(1)+ExpectZero PASS: work_ratio={:.2}x",
        rep_q16.work_ratio
    );

    // 3. Fail-closed negative control 1: WorkLimitExceeded (deliberate O(n^2))
    let neg_quad = check_scaling(
        "idiom_neg_ctrl_quadratic_work_limit",
        100,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 4. Fail-closed negative control 2: UnexpectedAllocation under ExpectZero
    let neg_alloc = check_scaling(
        "idiom_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}
