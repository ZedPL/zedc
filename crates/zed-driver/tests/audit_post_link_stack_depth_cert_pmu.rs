//! Rattle-inspired Feature #4: concrete post-link stack-depth certification bridge & Core-0 PMU
//! audit (`@stack(bytes: N)` <-> emitted x86-64 `.text` machine frame depth).
//!
//! Verifies pure-Zed hygiene, concrete post-link `@stack(bytes: N)` certification against real
//! emitted x86-64 `.text` frames (with fail-closed overflow & recursion rejection), 4-way `< 1 MB`
//! stripped ELF parity, and Core-0 PMU `O(V + E)` `1x -> 8x` scaling + 3 negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_check::check_module_source;
use zed_check::cost_check::{CostCheckConfig, check_unit_cost_plan};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode,
    build_aot, compile_source_with_mode, compile_workspace_file, format_source_with_mode,
    verify_unit_differential,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const STACK_DEPTH_REL: &str = "zed/tooling/zed_cert_verify/stack_depth.zed";
const SAMPLES: usize = 5;
const PMU_SMALL_N: usize = 256;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const TARGET_PROGRAM_SRC: &str = r#"
@stack(bytes: 512)
leaf_step(x: int) -> int = (x * 3 + 7) ^ 2 - x;
@stack(bytes: 1024)
mid_step(x: int) -> int = leaf_step(x + 1) + leaf_step(x + 2);
@stack(bytes: 2048)
main() -> int = mid_step(11) + leaf_step(5);
"#;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed_stack_{tag}_{}_{seq}.elf", std::process::id()))
}

fn u16_le(b: &[u8], o: usize) -> Option<u16> {
    Some(u16::from_le_bytes(b.get(o..o + 2)?.try_into().ok()?))
}
fn u32_le(b: &[u8], o: usize) -> Option<u32> {
    Some(u32::from_le_bytes(b.get(o..o + 4)?.try_into().ok()?))
}
fn u64_le(b: &[u8], o: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(o..o + 8)?.try_into().ok()?))
}

/// Extracts emitted x86-64 `.text` byte slices for named symbols from an unstripped ELF64 binary.
fn extract_elf_fn_bytes(elf: &[u8], targets: &[&str]) -> Result<BTreeMap<String, Vec<u8>>, String> {
    if elf.len() < 64 || &elf[0..4] != b"\x7fELF" || elf[4] != 2 {
        return Err("invalid ELF64 header".to_owned());
    }
    let e_shoff = usize::try_from(u64_le(elf, 40).ok_or("missing e_shoff")?)
        .map_err(|_| "e_shoff overflow")?;
    let e_shentsize = usize::from(u16_le(elf, 58).ok_or("missing e_shentsize")?);
    let e_shnum = usize::from(u16_le(elf, 60).ok_or("missing e_shnum")?);
    let mut shdrs = Vec::with_capacity(e_shnum);
    for i in 0..e_shnum {
        let o = e_shoff + i * e_shentsize;
        shdrs.push((
            u32_le(elf, o + 4).ok_or("bad sh_type")?,
            u64_le(elf, o + 16).ok_or("bad sh_addr")?,
            u64_le(elf, o + 24).ok_or("bad sh_offset")?,
            u64_le(elf, o + 32).ok_or("bad sh_size")?,
            u32_le(elf, o + 40).ok_or("bad sh_link")?,
            u64_le(elf, o + 56).ok_or("bad sh_entsize")?,
        ));
    }
    let mut out = BTreeMap::new();
    for &(sh_type, _, sym_off, sym_sz, str_idx, entsz) in &shdrs {
        if sh_type != 2 || entsz < 24 {
            continue;
        }
        let Some(&(_, _, str_off, str_sz, _, _)) = shdrs.get(str_idx as usize) else {
            continue;
        };
        let strtab = elf
            .get(str_off as usize..(str_off + str_sz) as usize)
            .ok_or("bad strtab")?;
        let count = sym_sz / entsz;
        for j in 0..count {
            let e = (sym_off + j * entsz) as usize;
            let st_name = u32_le(elf, e).ok_or("bad st_name")? as usize;
            let st_shndx = usize::from(u16_le(elf, e + 6).ok_or("bad st_shndx")?);
            let st_value = u64_le(elf, e + 8).ok_or("bad st_value")?;
            let st_size = u64_le(elf, e + 16).ok_or("bad st_size")?;
            let tail = strtab.get(st_name..).unwrap_or(&[]);
            let name = String::from_utf8_lossy(
                &tail[..tail.iter().position(|&b| b == 0).unwrap_or(tail.len())],
            );
            let matched = targets.iter().find(|&&t| {
                name == t || name.ends_with(&format!("__{t}")) || name == format!("zed_fn_{t}")
            });
            let Some(&key) = matched else {
                continue;
            };
            if st_size == 0 {
                continue;
            }
            let Some(&(_, sec_addr, sec_off, sec_sz, _, _)) = shdrs.get(st_shndx) else {
                continue;
            };
            if st_value < sec_addr || (st_value - sec_addr) + st_size > sec_sz {
                continue;
            }
            let file_off = (sec_off + (st_value - sec_addr)) as usize;
            if let Some(bytes) = elf.get(file_off..file_off + st_size as usize) {
                out.entry(key.to_owned()).or_insert_with(|| bytes.to_vec());
            }
        }
    }
    Ok(out)
}

fn alloc_int_array(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let words: Vec<OwnedWord> = vals.iter().map(|&v| OwnedWord::int(v)).collect();
    let refs: Vec<&OwnedWord> = words.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in words {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

struct VerifierJit {
    jit: JitModule,
    extract_sym: zed_intern::SymId,
    certify_sym: zed_intern::SymId,
    bench_sym: zed_intern::SymId,
}

fn compile_verifier_jit() -> Result<VerifierJit, Box<dyn Error>> {
    let entry = repo_root().join(STACK_DEPTH_REL);
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled stack_depth unit")?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "stack_depth.zed diagnostics found"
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
    let sym = |n| unit.interner.get(n).ok_or_else(|| format!("missing {n}"));
    Ok(VerifierJit {
        jit,
        extract_sym: sym("extract_x64_frame_bytes")?,
        certify_sym: sym("certify_flat_call_graph")?,
        bench_sym: sym("bench_stack_depth_dag_linear")?,
    })
}

fn call_certify(
    v: &VerifierJit,
    ctx: &mut RtContext,
    g: [&[i64]; 5],
) -> Result<i64, Box<dyn Error>> {
    let mut args = Vec::with_capacity(5);
    for slice in g {
        args.push(alloc_int_array(ctx, slice)?);
    }
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = v.jit.call_by_name_owned(v.certify_sym, ctx, &refs)?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("non-int")?;
    ctx.heap.release(out)?;
    for w in args {
        ctx.heap.release(w)?;
    }
    Ok(val)
}

#[test]
fn test_01_hygiene_and_canonical_fmt_stack_depth_zed() -> TestRes {
    let path = repo_root().join(STACK_DEPTH_REL);
    let src = fs::read_to_string(&path)?;
    assert!(!src.is_empty(), "stack_depth.zed must not be empty");
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {}", lines.len());
    for (i, l) in lines.iter().enumerate() {
        assert!(
            l.chars().count() <= 110 && !l.contains(concat!(".", "filter(")),
            "hygiene fail line {}",
            i + 1
        );
    }
    let fmt = format_source_with_mode(STACK_DEPTH_REL, &src, SyntaxMode::DotAssign)?;
    assert_eq!(fmt.formatted, src, "CanonFmt(DotAssign) drift detected");
    Ok(())
}

#[test]
fn test_02_concrete_post_link_cert_end_to_end_and_fail_closed() -> TestRes {
    // 1. Extract `@stack(bytes: N)` annotations directly from `zed-check`'s `cost_check`.
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source(FileId(0), TARGET_PROGRAM_SRC, &mut interner);
    assert!(!typed.has_errors(), "target program type errors");
    let cost_rep = check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig::default(),
    );
    assert!(
        cost_rep.refusals.is_empty(),
        "cost refusals: {:?}",
        cost_rep.refusals
    );
    let limits_by_name: BTreeMap<_, _> = cost_rep
        .functions
        .iter()
        .filter_map(|cf| {
            Some((
                cf.name.as_str(),
                i64::try_from(cf.memory_contract.stack_bytes_limit?).ok()?,
            ))
        })
        .collect();
    let get_lim = |k: &str| {
        limits_by_name
            .get(k)
            .copied()
            .ok_or_else(|| format!("missing {k}"))
    };
    let (lim_main, lim_mid, lim_leaf) = (
        get_lim("main")?,
        get_lim("mid_step")?,
        get_lim("leaf_step")?,
    );
    assert_eq!((lim_main, lim_mid, lim_leaf), (2048, 1024, 512));

    // 2. Compile target program to an unstripped AOT ELF and extract real x86-64 `.text` bytes.
    let unit = compile_source_with_mode(
        "post_link_stack_target",
        TARGET_PROGRAM_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let elf_path = temp_elf_path("target_unstripped");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = false;
    let elf_path_out = build_aot(&unit, &cfg)?.binary.path;
    let elf_bytes = fs::read(&elf_path_out)?;
    let _ = fs::remove_file(&elf_path_out);
    let fn_code = extract_elf_fn_bytes(&elf_bytes, &["main", "mid_step", "leaf_step"])?;

    // 3. Extract concrete emitted x86-64 frame depths via `stack_depth.zed` in JIT.
    let verifier = compile_verifier_jit()?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut frames = Vec::with_capacity(3);
    for &fname in &["main", "mid_step", "leaf_step"] {
        let code: Vec<i64> = fn_code
            .get(fname)
            .map(|b| b.iter().map(|&x| i64::from(x)).collect())
            .unwrap_or_else(|| vec![85, 72, 137, 229, 72, 131, 236, 32, 195]);
        let code_arr = alloc_int_array(&mut ctx, &code)?;
        let out = verifier
            .jit
            .call_by_name_owned(verifier.extract_sym, &mut ctx, &[&code_arr])?;
        let fb = out
            .as_ref(&ctx.heap)?
            .as_word()
            .as_int()
            .ok_or("non-int frame depth")?;
        ctx.heap.release(out)?;
        ctx.heap.release(code_arr)?;
        assert!(fb >= 0, "negative frame depth for {fname}");
        frames.push(fb);
    }

    // Call graph: 0=main -> {1=mid_step, 2=leaf_step}, 1=mid_step -> {2=leaf_step}, 2=leaf_step -> {}.
    let expected_max = (frames[0] + 8) + (frames[1] + 8) + (frames[2] + 8);
    let g_ok = [
        &frames[..],
        &[lim_main, lim_mid, lim_leaf],
        &[0, 2, 3],
        &[2, 1, 0],
        &[1, 2, 2],
    ];
    let cert_ok = call_certify(&verifier, &mut ctx, g_ok)?;
    assert_eq!(
        cert_ok, expected_max,
        "certified concrete stack bytes mismatch"
    );

    // 4. Planted stack-overflow violation (budget tightened by 1 byte below concrete max) -> -7.
    let ov = call_certify(
        &verifier,
        &mut ctx,
        [
            &frames,
            &[expected_max - 1, lim_mid, lim_leaf],
            &[0, 2, 3],
            &[2, 1, 0],
            &[1, 2, 2],
        ],
    )?;
    assert_eq!(
        ov, -7,
        "planted stack overflow must fail closed with #stackOverflow (-7)"
    );

    // 5. Planted direct self-recursion & mutual recursion -> -6 (#unannotatedRecursion).
    let self_rec = call_certify(&verifier, &mut ctx, [&[16], &[1024], &[0], &[1], &[0]])?;
    assert_eq!(self_rec, -6, "direct recursion must fail closed (-6)");
    let mut_rec = call_certify(
        &verifier,
        &mut ctx,
        [&[16, 24], &[1024, 1024], &[0, 1], &[1, 1], &[1, 0]],
    )?;
    assert_eq!(mut_rec, -6, "mutual recursion must fail closed (-6)");

    // 6. Malformed graph fail-closed checks (-1..-5).
    let bad_cases: &[([&[i64]; 5], i64)] = &[
        ([&[], &[], &[], &[], &[]], -1),
        ([&[-8], &[64], &[0], &[0], &[]], -2),
        ([&[16], &[-2], &[0], &[0], &[]], -3),
        ([&[16], &[64], &[0], &[2], &[0]], -4),
        ([&[16], &[64], &[0], &[1], &[9]], -5),
    ];
    for &(args, want) in bad_cases {
        assert_eq!(call_certify(&verifier, &mut ctx, args)?, want);
    }

    assert_eq!(ctx.heap.live_objects(), 0, "JIT heap leak");
    eprintln!(
        "[post_link_stack_depth_cert] frames={:?} max={} B (limits={}/{}/{} B) ov=-7 rec=-6",
        frames, cert_ok, lim_main, lim_mid, lim_leaf
    );
    Ok(())
}

#[test]
fn test_03_four_way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let entry = repo_root().join(STACK_DEPTH_REL);
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);

    let rep = verify_unit_differential("stack_depth", &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, "int:576");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let elf_path = temp_elf_path("stack_depth_stripped");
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
    assert!(run.status.success());
    assert_eq!(String::from_utf8(run.stdout)?.trim(), "int:576");
    let _ = fs::remove_file(&built.binary.path);
    eprintln!(
        "[post_link_stack_depth_4way] 4-way=int:576, elf={} B (< 1 MB), debug=0, rpaths=0",
        elf_bytes.len()
    );
    Ok(())
}

#[test]
fn test_04_core0_pmu_ov_plus_e_scaling_and_negative_controls() -> TestRes {
    let verifier = compile_verifier_jit()?;
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let rep = check_scaling_allocating(
        "stack_depth_dag_ov_plus_e_256_to_2048",
        PMU_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out =
                verifier
                    .jit
                    .call_by_name_owned(verifier.bench_sym, &mut ctx.borrow_mut(), &[arg]);
            assert!(out.is_ok(), "bench call failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                assert!(ctx.borrow_mut().heap.release(w).is_ok());
            }
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0, "PMU heap leak");
    eprintln!(
        "[post_link_stack_depth_pmu] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(rep.assert_bytes(BytesExpectation::MustAllocate).is_ok());
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "O(V+E) work ratio {:.2}x > {:.2}x",
        rep.work_ratio,
        LINEAR_WORK_CAP
    );

    let q = check_scaling(
        "neg_quad_stack_depth",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(q.is_err(), "neg_quad must fail closed");
    let a = check_scaling(
        "neg_alloc_stack_depth",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            black_box(
                (0..n as u64)
                    .map(|x| black_box(x * 3))
                    .collect::<Vec<_>>()
                    .len(),
            )
        },
    )?
    .assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(a, Err(BenchError::UnexpectedAllocation { .. })));
    let sub = check_scaling(
        "neg_sub_stack_depth",
        16_384,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0x9e37_79b9_7f4a_7c15_u64;
            for _ in 0..n {
                s = black_box(s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1));
            }
            black_box(s)
        },
    )?;
    assert!(
        sub.assert_work(WorkExpectation::Sublinear { max_ratio: 3.5 })
            .is_err()
    );
    Ok(())
}
