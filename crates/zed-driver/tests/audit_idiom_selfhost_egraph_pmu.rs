//! Idiomatic zero-magic audit for `zed/selfhost/opt/egraph/**`:
//! zero bare magic discriminants, zero `RC=2` `.set` fallback traps, `OVER_500 = 0`, 0-drift
//! `CanonFmt(DotAssign)`, 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler
//! symbols/DWARF/RPATH, `live_objects() == 0`, `unique_poison_trips() == 0`), and Core-0
//! Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, format_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_eg_idiom_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), Box<dyn Error>> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_zed_files(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    Ok(())
}

fn copy_zed_dir(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for ent in fs::read_dir(src)? {
        let p = ent?.path();
        let d = dst.join(p.file_name().ok_or("missing name")?);
        if p.is_dir() {
            copy_zed_dir(&p, &d)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_selfhost_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = TempDirGuard::new(tag)?;
    let selfhost_root = repo_root().join("zed/selfhost");
    fs::write(
        dir.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n",
    )?;
    for sub in [
        "ds",
        "hash",
        "intern",
        "num",
        "span",
        "zir",
        "verify",
        "opt/egraph",
    ] {
        copy_zed_dir(&selfhost_root.join(sub), &dir.0.join(sub))?;
    }
    let entry = dir.0.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn assert_4way_and_clean_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    for tier in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(tier, expected, "[{tag}] 4-way canonical mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.0.join(format!("{tag}_aot"))))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    eprintln!(
        "[4way+elf] {tag}: canonical={} stripped={} B",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

struct JitBench {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl JitBench {
    fn compile(label: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source_with_mode(
            label,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: {}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        self.jit
            .func_by_name(sym)
            .ok_or_else(|| format!("missing FuncId `{name}`").into())
    }

    fn call_n(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
        let arg = OwnedWord::int(black_box(n));
        self.take_int(self.jit.call_func_owned(fid, ctx, &[&arg]).ok(), ctx)
    }

    fn take_int(&self, res: Option<OwnedWord>, ctx: &mut RtContext) -> i64 {
        let Some(w) = res else { return 0 };
        let val = w
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(w);
        val
    }
}

fn assert_pmu(
    rep: &ScalingReport,
    wexp: WorkExpectation,
    bexp: BytesExpectation,
    cap: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").ok().as_deref() == Some("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_work(wexp)?;
    rep.assert_bytes(bexp)?;
    assert!(
        rep.work_ratio <= cap && rep.bytes_ratio.unwrap_or(0.0) <= cap,
        "{}: exceeded cap {cap:.2}x",
        rep.name
    );
    Ok(())
}

fn run_alloc_n_pmu(u: &JitBench, (run_fn, tag): (&str, &str), n1: usize) -> TestRes {
    let f_run = u.fid(run_fn)?;
    let mut check_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let _ = u.call_n(f_run, &mut check_ctx, n1 as i64);
    assert_eq!(check_ctx.heap.live_objects(), 0);
    assert_eq!(check_ctx.heap.unique_poison_trips(), 0);
    let rep = check_scaling_fresh(
        tag,
        n1,
        5,
        |n| (RtContext::new(DEFAULT_STACK_LIMIT), n as i64),
        |(mut c, n)| black_box(u.call_n(f_run, &mut c, n)),
    )?;
    assert_pmu(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn test_01_hygiene_zero_magic_loc_fmt_and_no_rc2_traps() -> TestRes {
    let eg_dir = repo_root().join("zed/selfhost/opt/egraph");
    let mut files = Vec::new();
    collect_zed_files(&eg_dir, &mut files)?;
    assert_eq!(files.len(), 63, "expected 63 files in opt/egraph");
    for path in &files {
        let rel = path.strip_prefix(repo_root())?.to_string_lossy();
        let src = fs::read_to_string(path)?;
        assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
        assert!(!src.contains(".filter("), "{rel}: uses banned `.filter(`");
        let fmt = format_source_with_mode(&rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "{rel}: not formatted with `zedc fmt`");
        for (idx, line) in src.lines().enumerate() {
            let trimmed = line.trim();
            if trimmed.starts_with("//") {
                continue;
            }
            assert!(line.len() <= 110, "{rel}:{}: exceeds 110 columns", idx + 1);
            if trimmed.contains(".set(") && trimmed.contains("else #outOfBounds ->") {
                assert!(
                    trimmed.contains("else #outOfBounds -> []"),
                    "{rel}:{}: RC=2 `.set` fallback trap: {trimmed}",
                    idx + 1
                );
            }
        }
    }
    let no_flat_arms = [
        "zed/selfhost/opt/egraph/zir_bridge/emitter_ops.zed",
        "zed/selfhost/opt/egraph/zir_bridge/types.zed",
        "zed/selfhost/opt/egraph/extract/verify.zed",
    ];
    for rel in no_flat_arms {
        let src = fs::read_to_string(repo_root().join(rel))?;
        for (idx, line) in src.lines().enumerate() {
            let t = line.trim();
            if t.starts_with("//") {
                continue;
            }
            let first = t.split_whitespace().next().unwrap_or("");
            let is_int_arm =
                first.chars().all(|c| c.is_ascii_digit()) && !first.is_empty() && t.contains("->");
            assert!(
                !is_int_arm,
                "{rel}:{}: flat integer discriminant arm `{t}`",
                idx + 1
            );
        }
    }
    Ok(())
}

#[test]
fn test_02_four_way_egraph_idiom_parity_and_elf() -> TestRes {
    let src = link_selfhost_driver(
        "idiom_eg_4way",
        r#"
import opt.egraph.analysis.{mr_explicit, rs_secret_safe};
import opt.egraph.core.{eg_add, eg_find, eg_new};
import opt.egraph.core_ac.{eg_add_ac_flattened};
import opt.egraph.extract.model.{default_cost_model, extract_config_default};
import opt.egraph.extract.verify.{cmp_enode_canonical};
import opt.egraph.node.{eac_add, eac_mul, ebop_sub, enode_const_int, enode_var};
import opt.egraph.rebuild.{eg_rebuild, eg_union};
import opt.egraph.rules_catalog.{standard_algebraic_rules};
import opt.egraph.zir_bridge.emitter_ops.{ac_op_to_prim, bin_op_to_prim};
import opt.egraph.zir_bridge.types.{scalar_tag_to_zir_type, zir_type_scalar_tag};

main() -> int {
  r0 = eg_add(eg_new(), enode_var(0));
  r1 = eg_add(r0.eg, enode_var(1));
  r2 = eg_add(r1.eg, enode_const_int(0));
  r3 = eg_add_ac_flattened(r2.eg, eac_add(), [r0.id, r2.id]);
  r4 = eg_add_ac_flattened(r3.eg, eac_mul(), [r1.id, r3.id]);
  r5 = eg_add_ac_flattened(r4.eg, eac_mul(), [r1.id, r0.id]);
  u0 = eg_union(r5.eg, r3.id, r0.id, mr_explicit(1, rs_secret_safe()));
  rb = eg_rebuild(u0.eg);
  f4 = eg_find(rb.eg, r4.id);
  f5 = eg_find(f4.eg, r5.id);
  rules = standard_algebraic_rules();
  (ok_b, pb) = bin_op_to_prim(ebop_sub());
  pb_ok = ok_b && match pb { #sub -> true, _ -> false };
  (ok_a, pa, ta) = ac_op_to_prim(eac_add());
  pa_ok = ok_a && (match pa { #add -> true, _ -> false }) && (match ta { #int -> true, _ -> false });
  t_int = zir_type_scalar_tag(#int);
  rt_ok = match scalar_tag_to_zir_type(t_int) { #int -> true, _ -> false };
  m = default_cost_model();
  cfg = extract_config_default();
  cmp_ok = cmp_enode_canonical(enode_const_int(1), enode_var(0)) < 0;
  ok = u0.merged && rb.err.tag == 0 && rb.stats.congruence_merges == 1 && f4.id == f5.id
    && rules.len == 47 && pb_ok && pa_ok && rt_ok && m.pow_cost == 16
    && cfg.dag_refine_passes == 4 && cmp_ok;
  if ok then 5201 else 0
}
"#,
    )?;
    assert_4way_and_clean_elf("idiom_eg_4way", &src, "int:5201")
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let src = link_selfhost_driver(
        "pmu_eg_ops",
        r#"
import opt.egraph.analysis.{mr_explicit, rs_secret_safe};
import opt.egraph.core.{eg_add, eg_find, eg_new};
import opt.egraph.core_ac.{eg_add_ac_flattened};
import opt.egraph.extract.model.{default_cost_model};
import opt.egraph.extract.verify.{cmp_enode_canonical};
import opt.egraph.node.{eac_add, eac_mul, ebop_sub, enode_const_int, enode_var};
import opt.egraph.rebuild.{eg_rebuild, eg_union};
import opt.egraph.zir_bridge.emitter_ops.{ac_op_to_prim, bin_op_to_prim};
import opt.egraph.zir_bridge.types.{scalar_tag_to_zir_type, zir_type_scalar_tag};

bench_o1_dispatch(n: int) -> int {
  m = default_cost_model();
  loop i {
    initial .acc = 0;
    while i < 128;
    t = zir_type_scalar_tag(#int);
    rt = match scalar_tag_to_zir_type(t) { #int -> 1, _ -> 0 };
    (ok_b, pb) = bin_op_to_prim(ebop_sub());
    pb_ok = ok_b && match pb { #sub -> true, _ -> false };
    (ok_a, pa, ta) = ac_op_to_prim(eac_add());
    pa_ok = ok_a && (match pa { #add -> true, _ -> false }) && (match ta { #int -> true, _ -> false });
    c = cmp_enode_canonical(enode_const_int(n + i), enode_var(i));
    acc' = acc + rt + m.binary_cost + (if pb_ok && pa_ok && c < 0 then 1 else 0);
  }.acc
}

run_egraph_build_rebuild(n: int) -> int {
  r0 = eg_add(eg_new(), enode_const_int(0));
  r1 = eg_add(r0.eg, enode_const_int(1));
  built = loop i {
    initial .eg = r1.eg;
    initial .last = r0.id;
    while i < n;
    v = eg_add(eg, enode_var(i));
    s = eg_add_ac_flattened(v.eg, eac_add(), [v.id, r0.id]);
    u = eg_union(s.eg, s.id, v.id, mr_explicit(1, rs_secret_safe()));
    eg' = u.eg;
    last' = s.id;
  };
  rb = eg_rebuild(built.eg);
  f = eg_find(rb.eg, built.last);
  f.id + rb.stats.congruence_merges
}
"#,
    )?;
    let u = JitBench::compile("pmu_eg_ops", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let f_o1 = u.fid("bench_o1_dispatch")?;
    let r_o1 = check_scaling(
        "egraph_idiom_dispatch_o1",
        64,
        5,
        |n| n as i64,
        |&n| u.call_n(f_o1, &mut ctx, n),
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_pmu(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;
    run_alloc_n_pmu(
        &u,
        ("run_egraph_build_rebuild", "egraph_build_rebuild_o_n"),
        32,
    )
}

#[test]
fn test_04_pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quad_o_n2",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut acc: i64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling_allocating(
        "neg_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as i64)
        },
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    let lin = check_scaling(
        "neg_linear_not_o1",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut acc: i64 = 0;
            for i in 0..(n * 16) {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}
