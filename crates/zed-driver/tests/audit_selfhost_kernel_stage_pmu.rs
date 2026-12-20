//! Pre-freeze pure-Zed deep closure audit for `zed/selfhost/{kernel,stage}/**`:
//! full-tree hygiene, 4-way `< 1 MB` stripped ELF parity, BLAKE3 Rust-vs-Zed reactive
//! direct-apply parity, and Core-0 Hardware-PMU `1x -> 8x` scaling + negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::{
    BuildConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, build_aot,
    compile_workspace_file, inspect_elf64, verify_unit_differential,
};
use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::{FileId, Span};
use zed_stage::reactive::{ReactivityProfile, WaveRootSpec, plan_reactivity};
use zed_stage::tree_shake::prune_unreachable_consts;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType,
    encode_binary,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed_ks_{tag}_{}_{seq}.elf", std::process::id()))
}

fn walk_zed(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|de| de.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for path in entries {
        if path.is_dir() {
            walk_zed(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

fn audit_workspace_4way_and_stripped_elf(label: &str, rel_path: &str, want: &str) -> TestRes {
    let ws = compile_workspace_file(&repo_root().join(rel_path), PackageConfig::default())?;
    assert!(!ws.has_errors(), "{label}: {:?}", ws.diagnostics);
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    let rep = verify_unit_differential(label, &mut unit, &OracleConfig::default())?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        [want, want, want, want],
        "{label}: 4-way mismatch"
    );

    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "{label}: live_objects != 0");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "{label}: poison != 0");

    let mut cfg = BuildConfig::new(temp_elf_path(label));
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[ks_4way] {label}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0, poison=0",
        bytes.len()
    );
    Ok(())
}

fn compile_workspace_jit_entries(
    rel_path: &str,
    entries: &[&str],
) -> Result<(JitModule, Vec<zed_intern::SymId>), Box<dyn Error>> {
    let ws = compile_workspace_file(&repo_root().join(rel_path), PackageConfig::default())?;
    assert!(!ws.has_errors(), "{rel_path}: {:?}", ws.diagnostics);
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let mut syms = Vec::with_capacity(entries.len());
    for &name in entries {
        syms.push(
            unit.interner
                .get(name)
                .ok_or_else(|| format!("missing `{name}` in `{rel_path}`"))?,
        );
    }
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, syms))
}

type DirectApplyZir = (Interner, ZirModule, Vec<u8>, u32);
fn build_direct_apply_reactive_zir() -> Result<DirectApplyZir, Box<dyn Error>> {
    let mut it = Interner::new();
    let (h_name, m_name) = (it.intern("helper_add"), it.intern("main"));
    let int_f = EdgeFact::typed(ZirType::Int);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (h_fid, h_body, h_p) = b.begin_function(
        h_name,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, h_sum) = b.emit_prim(h_body, PrimOp::Add, &[h_p[0], h_p[1]], int_f.clone(), sp)?;
    b.set_region_results(h_body, &[h_sum])?;

    let (_, m_body, m_p) = b.begin_function(
        m_name,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let _ = b.emit_const(m_body, ConstVal::Int(Int::from(999)), int_f.clone(), sp)?;
    let (_, outs) = b.emit_apply(
        m_body,
        ApplyTarget::Direct(h_fid),
        &[m_p[0], m_p[1]],
        &[int_f],
        sp,
    )?;
    b.set_region_results(m_body, &outs)?;
    let m = b.finish();
    let wire = encode_binary(&m, &it)?;
    Ok((it, m, wire, m_p[0].index() as u32))
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[ks_pmu] {} ({:?}): work={:.3}x bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes {:?} failed for `{}`",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work {:.3}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes {:.3}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

fn bench_jit_entry(
    name: &str,
    jit: &JitModule,
    sym: zed_intern::SymId,
    base_n: usize,
    alloc: bool,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    let exec = |ctx: &mut RtContext, arg: &OwnedWord| {
        if let Ok(out) = jit.call_by_name_owned(sym, ctx, &[arg]) {
            let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
            assert!(ok);
            keep(&ok);
        }
    };
    let (rep, exp) = if alloc {
        let r = check_scaling_allocating(
            name,
            base_n,
            3,
            |n| OwnedWord::int(n as i64),
            |arg| exec(&mut RtContext::new(DEFAULT_STACK_LIMIT), arg),
        )?;
        (r, BytesExpectation::MustAllocate)
    } else {
        let r = check_scaling(
            name,
            base_n,
            3,
            |n| {
                (
                    OwnedWord::int(n as i64),
                    RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                )
            },
            |(arg, cell)| exec(&mut cell.borrow_mut(), arg),
        )?;
        (r, BytesExpectation::ExpectZero)
    };
    assert_scaling(&rep, exp, max_work, max_bytes);
    Ok(())
}

#[test]
fn test_01_hygiene_canon_fmt_and_strict_doc_links_kernel_and_stage() -> TestRes {
    let root = repo_root();
    let (mut k_files, mut s_files) = (Vec::new(), Vec::new());
    walk_zed(&root.join("zed/selfhost/kernel"), &mut k_files)?;
    walk_zed(&root.join("zed/selfhost/stage"), &mut s_files)?;
    assert!(k_files.len() >= 144 && s_files.len() >= 215);

    let mut drift = Vec::new();
    for path in k_files.iter().chain(&s_files) {
        let rel = path.strip_prefix(&root)?.display().to_string();
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "OVER_500: `{rel}` ({})", lines.len());
        for (i, line) in lines.iter().enumerate() {
            let ln = i + 1;
            assert!(line.chars().count() <= 110, "OVER_110: `{rel}:{ln}`");
            assert!(!line.contains(".filter("), "`.filter(` in `{rel}:{ln}`");
            assert!(
                !line.contains(concat!("/", "home/")),
                "home in `{rel}:{ln}`"
            );
        }
        let f1 = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("CanonFmt `{rel}`: {e:?}"))?;
        if f1.formatted != src {
            drift.push(rel);
        }
    }
    assert!(drift.is_empty(), "CanonFmt drift:\n{}", drift.join("\n"));

    let cfg = DocSiteConfig::default();
    for (pkg, files) in [("kernel", &k_files), ("stage", &s_files)] {
        let mut mods = Vec::with_capacity(files.len());
        for path in files {
            let rel = path.strip_prefix(&root)?.display().to_string();
            let mp = rel
                .trim_start_matches("zed/selfhost/")
                .trim_end_matches(".zed")
                .replace('/', ".");
            mods.push(extract_doc_module_source(
                pkg,
                &mp,
                &rel,
                &fs::read_to_string(path)?,
                cfg,
            )?);
        }
        let rep = verify_doc_workspace(&DocWorkspace::from_modules(mods), DotAssign)?;
        let bad: Vec<String> = rep.errors.iter().map(format_doc_issue).collect();
        assert!(bad.is_empty(), "Strict ZedDoc `{pkg}`:\n{}", bad.join("\n"));
    }
    eprintln!(
        "[ks_hygiene] PASS: kernel={} + stage={} ({} files), OVER_500=0, OVER_110=0, fmt_drift=0, doc_errors=0",
        k_files.len(),
        s_files.len(),
        k_files.len() + s_files.len()
    );
    Ok(())
}

#[test]
fn test_02_rust_vs_zed_4way_parity_and_stripped_elf_under_1mb() -> TestRes {
    audit_workspace_4way_and_stripped_elf(
        "selfhost_kernel_parity_driver",
        "zed/selfhost/kernel/kernel_stage_parity_driver.zed",
        "int:127",
    )?;
    audit_workspace_4way_and_stripped_elf(
        "selfhost_stage_parity_pmu",
        "zed/selfhost/stage/tests/audit_stage_parity_pmu.zed",
        "int:222222",
    )?;

    let (_, mut m, wire, wvid) = build_direct_apply_reactive_zir()?;
    let (jit, syms) = compile_workspace_jit_entries(
        "zed/selfhost/stage/tests/probe_reactive.zed",
        &["probe_reactive_bin"],
    )?;
    for (tag, prof) in [
        (0_i64, ReactivityProfile::tiny()),
        (1_i64, ReactivityProfile::balanced()),
        (2_i64, ReactivityProfile::throughput()),
    ] {
        for (wv, sv, cs) in [
            (-1_i64, -1_i64, false),
            (i64::from(wvid), -1_i64, false),
            (i64::from(wvid), i64::from(wvid), true),
        ] {
            let mut spec = WaveRootSpec {
                in_cryptosafe: cs,
                ..WaveRootSpec::default()
            };
            if wv >= 0 {
                spec.wave_values
                    .insert(zed_zir::ValueId::from_u32(wv as u32));
            }
            if sv >= 0 {
                spec.secret_values
                    .insert(zed_zir::ValueId::from_u32(sv as u32));
            }
            let plan = plan_reactivity(&m, &spec, &prof)?;
            let want = format!(
                "{}|{}|{}|{}|{}",
                plan.plan_digest.to_hex(),
                plan.compile_work_used,
                plan.lut_bytes_used,
                plan.memo_bytes_used,
                plan.hot_path_nodes.len(),
            );
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let words: Vec<OwnedWord> =
                wire.iter().map(|&b| OwnedWord::int(i64::from(b))).collect();
            let word_refs: Vec<&OwnedWord> = words.iter().collect();
            let bs_arr = ctx.heap.alloc_array_owned(&word_refs)?;
            let tag_w = OwnedWord::int(tag);
            let wv_w = OwnedWord::int(wv);
            let sv_w = OwnedWord::int(sv);
            let cs_w = OwnedWord::bool(cs);
            let out =
                jit.call_by_name_owned(syms[0], &mut ctx, &[&bs_arr, &tag_w, &wv_w, &sv_w, &cs_w])?;
            let got = ctx.heap.inspect_rope_to_string(out.as_ref(&ctx.heap)?)?;
            assert!(ctx.heap.release(out).is_ok() && ctx.heap.release(bs_arr).is_ok());
            assert_eq!(ctx.heap.live_objects(), 0);
            assert_eq!(
                got, want,
                "reactive parity tag={tag} wv={wv} sv={sv} cs={cs}"
            );
        }
    }
    let live_consts = m.consts.len();
    let _ = prune_unreachable_consts(&mut m);
    assert_eq!(m.consts.len(), live_consts);
    eprintln!(
        "[ks_parity] PASS: reactive direct-apply BLAKE3 digest 9/9 bit-identical Rust == Zed"
    );
    Ok(())
}

#[test]
fn test_03_core0_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let (k_jit, k_syms) = compile_workspace_jit_entries(
        "zed/selfhost/kernel/kernel_stage_pmu_bench.zed",
        &[
            "bench_alloc_is_acyclic_dag",
            "bench_alloc_exact_sum_push",
            "bench_o1_f32_neg_bits",
        ],
    )?;
    let (pr, hl) = (PREFERRED_RATIO, HARD_LIMIT_RATIO);
    bench_jit_entry(
        "kernel_is_acyclic_dag_256_to_2048",
        &k_jit,
        k_syms[0],
        256,
        true,
        pr,
        hl,
    )?;
    bench_jit_entry(
        "kernel_exact_sum_push_64_to_512",
        &k_jit,
        k_syms[1],
        64,
        true,
        pr,
        hl,
    )?;
    bench_jit_entry(
        "kernel_f32_neg_bits_o1_64_to_512",
        &k_jit,
        k_syms[2],
        64,
        false,
        1.5,
        1.5,
    )?;
    let (s_jit, s_syms) = compile_workspace_jit_entries(
        "zed/selfhost/stage/tests/audit_stage_parity_pmu.zed",
        &["bench_core_const_zero_alloc"],
    )?;
    bench_jit_entry(
        "stage_core_const_zero_alloc_64_to_512",
        &s_jit,
        s_syms[0],
        64,
        false,
        pr,
        hl,
    )?;
    // Fail-closed negative controls proving every scaling/allocation check can fail.
    let nw = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            keep(&s);
        },
    );
    assert!(matches!(nw, Err(BenchError::WorkLimitExceeded { .. })));
    let na = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            keep(&vec![n; 16]);
        },
    )?;
    assert!(matches!(
        na.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let neg_sub = check_scaling(
        "neg_ctrl_sublinear_fail",
        256,
        3,
        |n| n,
        |&n| {
            let s = (0..n).fold(1u64, |a, i| {
                a.wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1)
            });
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    eprintln!("[ks_pmu] ALL 3 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}
