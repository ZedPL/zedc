//! Pre-retirement full closure audit for `zed/apps/**`: 4-way `< 1 MB` stripped ELF parity
//! (`0` compiler/debug/RPATH, `live_objects() == 0`) and Core-0 Hardware-PMU `1x -> 8x` scaling.

#![forbid(unsafe_code)]

use std::cell::{Cell, RefCell};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::BenchError::{
    BytesLimitExceeded, SublinearLimitExceeded, UnexpectedAllocation, UnexpectedZeroBytes,
    WorkBelowMinimum, WorkLimitExceeded,
};
use zed_benchkit::{
    BytesExpectation::{self, ExpectZero, MustAllocate},
    CountingAllocator, HARD_LIMIT_RATIO as HARD, PREFERRED_RATIO as PREF, ScalingReport,
    WorkExpectation::{self, Linear, Sublinear},
    WorkMetric, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::{
    AotOutputMode, BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES,
    MiddleEndLevel, OracleConfig, PackageConfig, SyntaxMode, build_aot, build_workspace_aot,
    compile_source_with_mode, inspect_elf64, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_cli_differential_with_mode, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("zed_apps_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&p)?;
        Ok(Self(p))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}
fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(root().join(rel))?)
}
fn dot_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..Default::default()
    }
}
fn jit_cfg(atoms: AtomTable) -> JitConfig {
    JitConfig {
        atoms,
        opt_level: OptLevel::Speed,
        ..Default::default()
    }
}

fn strip_main(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let t = line.trim_start();
        if !t.starts_with("main()") && !t.starts_with("main(m:") {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

fn link_pkg(rel: &str) -> Result<String, Box<dyn Error>> {
    let ws = load_workspace_from_file(&root().join(rel), &dot_cfg())?;
    let diag = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
    assert!(!ws.has_errors(), "[{rel}] {diag}");
    Ok(link_workspace_to_source(&ws))
}

fn compose_conformance_bundle() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in [
        "zed/lib/crypto.zed",
        "zed/lib/net/protobuf.zed",
        "zed/lib/formats/csv_tsv.zed",
        "zed/apps/conformance/pins_diamond.zed",
        "zed/apps/conformance/pillars.zed",
        "zed/apps/conformance/corpus_backend.zed",
        "zed/apps/conformance.zed",
    ] {
        out.push_str(&strip_main(&read_rel(rel)?));
        out.push('\n');
    }
    let expr = "cp_self_check() + cf_run_all_pillars() + cb_self_check() + ec_self_check()";
    out.push_str(&format!("main() -> int = {expr};\n"));
    Ok(out)
}

fn audit_elf(tag: &str, elf: &[u8]) -> TestRes {
    let lim = Some(MAX_STANDALONE_AOT_BYTES);
    let rep = check_standalone_elf(elf, COMPILER_SYMBOL_DENYLIST, lim)?;
    assert_eq!(rep.debug_bytes, 0);
    let info = inspect_elf64(elf)?;
    let def = info.defined.iter().map(|s| s.name.as_str());
    for sym in def.chain(info.undefined.iter().map(String::as_str)) {
        for d in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.contains(d), "[{tag}] leaked `{sym}` (`{d}`)");
        }
    }
    assert!(extract_elf_rpaths(elf)?.is_empty(), "[{tag}] leaked RPATH");
    Ok(())
}

fn assert_zero_maps(tag: &str, unit: &CompiledUnit) -> TestRes {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let (mut mk, mut gt) = (0usize, 0usize);
    for n in res.residual_module.nodes.values() {
        mk += usize::from(matches!(n.kind, NodeKind::Prim(PrimOp::MapMake)));
        gt += usize::from(matches!(n.kind, NodeKind::Prim(PrimOp::MapGet)));
    }
    assert_eq!((mk, gt), (0, 0), "[{tag}] residual MapMake/MapGet");
    Ok(())
}

fn run_four_way(src: &str, tag: &str, want: i64, zero_maps: bool) -> TestRes {
    let ocfg = OracleConfig::default();
    let rep = verify_differential_with_mode(tag, src, &ocfg, SyntaxMode::DotAssign)?;
    assert!(rep.max_check_executions == 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, format!("int:{want}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);

    let cj = CompiledJit::from_src(tag, src, zero_maps)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = cj.jit.call_by_name_owned(cj.sym("main")?, &mut ctx, &[])?;
    assert_eq!(out.as_int(), Some(want));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let tmp = TempDir::new(tag)?;
    let built = build_aot(&cj.unit, &BuildConfig::new(tmp.0.join(tag)))?;
    audit_elf(tag, &fs::read(&built.binary.path)?)?;
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == rep.kernel_canonical);
    Ok(())
}

fn check_flagship(app: &str, packed: &str, test_fn: &str, out_dir: &Path) -> TestRes {
    let args: Vec<&str> = packed.split('|').collect();
    let rel = format!("zed/apps/flagship/{app}/main.zed");
    let linked = link_pkg(&rel)?;
    let ocfg = OracleConfig::default();
    let rep = verify_cli_differential_with_mode(app, &linked, &args, &ocfg, SyntaxMode::DotAssign)?;
    assert!(rep.exit_code == 0 && rep.aot_stderr.is_empty() && !rep.aot_stdout.is_empty());
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES && rep.max_check_executions <= 1);

    let exe = out_dir.join(app);
    let mut bcfg = BuildConfig::new(exe.clone());
    (bcfg.strip, bcfg.emit_dwarf, bcfg.opt_level) = (true, false, OptLevel::Speed);
    (bcfg.port_caps.stdout, bcfg.port_caps.stderr) = (true, true);
    bcfg.output_mode = AotOutputMode::PrintResult;
    let built = build_workspace_aot(&root().join(&rel), dot_cfg(), &bcfg)?;
    assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    audit_elf(app, &fs::read(&built.binary.path)?)?;
    let sub = Command::new(&exe).args(&args[1..]).output()?;
    assert!(sub.status.code() == Some(0) && sub.stdout == rep.aot_stdout);

    let cj = CompiledJit::from_src(app, &linked, false)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = cj.jit.call_by_name_owned(cj.sym(test_fn)?, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_bool(), Some(true));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{app}] JIT heap leak");
    Ok(())
}

struct OneArgFx {
    ctx: RefCell<RtContext>,
    arg: Option<OwnedWord>,
    base_live: u64,
    bad: Cell<bool>,
}
impl OneArgFx {
    fn run(&self, jit: &JitModule, sym: SymId) -> i64 {
        let mut ctx = self.ctx.borrow_mut();
        let Some(ref a) = self.arg else { return 0 };
        let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[a]) else {
            self.bad.set(true);
            return 0;
        };
        let v = out.as_int().unwrap_or(0);
        if ctx.heap.release(out).is_err() || ctx.heap.live_objects() != self.base_live || v <= 0 {
            self.bad.set(true);
        }
        black_box(v)
    }
}
impl Drop for OneArgFx {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        if let Some(w) = self.arg.take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "OneArgFx leaked objects");
    }
}

struct CompiledJit {
    unit: CompiledUnit,
    jit: JitModule,
}
impl CompiledJit {
    fn from_src(tag: &str, src: &str, zero_maps: bool) -> Result<Self, Box<dyn Error>> {
        let cfg = CompileConfig::at(MiddleEndLevel::Release);
        let unit = compile_source_with_mode(tag, src, cfg, SyntaxMode::DotAssign)?;
        if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
            return Err(unit.render_diagnostics(DiagFormat::Plain).into());
        }
        if zero_maps {
            assert_zero_maps(tag, &unit)?;
        }
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jcfg = jit_cfg(unit.atoms);
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self { unit, jit })
    }
    fn from_rel_glue(tag: &str, rel: &str, glue: &str) -> Result<Self, Box<dyn Error>> {
        Self::from_src(tag, &format!("{}{glue}", read_rel(rel)?), true)
    }
    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }
    fn pmu(
        &self,
        fns: (&str, usize, &str, &str),
        gate: (BytesExpectation, WorkExpectation, f64),
    ) -> TestRes {
        let (name, small_n, mk_fn, run_fn) = fns;
        let (bytes, work, cap) = gate;
        let run_sym = self.sym(run_fn)?;
        let mk_sym = (!mk_fn.is_empty()).then(|| self.sym(mk_fn)).transpose()?;
        let failed = Cell::new(false);
        let rep: ScalingReport = check_scaling(
            name,
            small_n,
            5,
            |n| {
                let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
                let nw = OwnedWord::int(n as i64);
                let arg = mk_sym
                    .and_then(|s| self.jit.call_by_name_owned(s, &mut ctx, &[&nw]).ok())
                    .unwrap_or(nw);
                let base_live = ctx.heap.live_objects();
                let bad = Cell::new(false);
                OneArgFx {
                    ctx: RefCell::new(ctx),
                    arg: Some(arg),
                    base_live,
                    bad,
                }
            },
            |fx| {
                let v = fx.run(&self.jit, run_sym);
                if fx.bad.get() {
                    failed.set(true);
                }
                v
            },
        )?;
        assert!(!failed.get() && rep.metric == WorkMetric::RetiredInstructions);
        eprintln!(
            "[pmu] {}: work={:.2}x, bytes={:?}",
            rep.name, rep.work_ratio, rep.bytes_ratio
        );
        rep.assert_bytes(bytes)?;
        rep.assert_work(work)?;
        assert!(rep.work_ratio <= cap && rep.bytes_ratio.is_none_or(|b| b <= cap));
        Ok(())
    }
    fn pmu_sub(&self, name: &str, n: usize, alloc: bool, cap: f64, mk: &str, run: &str) -> TestRes {
        let b = if alloc { MustAllocate } else { ExpectZero };
        self.pmu((name, n, mk, run), (b, Sublinear { max_ratio: cap }, cap))
    }
    fn pmu_lin(&self, name: &str, n: usize, alloc: bool, cap: f64, mk: &str, run: &str) -> TestRes {
        let b = if alloc { MustAllocate } else { ExpectZero };
        self.pmu((name, n, mk, run), (b, Linear { min_ratio: 4.0 }, cap))
    }
}

#[test]
fn apps_flagship_four_way_cli_and_aot_elf_audit() -> TestRes {
    let tmp = TempDir::new("flagship")?;
    let c1 = "browser_layout|<div class=\"c\">ok</div>|.c { display: flex; width: 96px; }|320";
    let c2 = concat!(
        "table_query|csv|dept,val\n\"R&&D\",30\n\"Ops\",10\n\"R&&D\",20\n|",
        "--filter|dept == \"R&&D\" && val >= 20|--group|dept:val|--out|table"
    );
    let c3 = "graph_engine|pagerank|edges|directed|0 1 1.0\n1 2 1.0\n2 0 1.0\n";
    for (app, cmd, tfn) in [
        ("browser_layout", c1, "test_layout_report_linear_output"),
        ("table_query", c2, "test_utf8_csv_jsonl_and_repeat_str"),
        ("graph_engine", c3, "test_disconnected_graph_edge_cases"),
    ] {
        check_flagship(app, cmd, tfn, &tmp.0)?;
    }
    Ok(())
}

#[test]
fn apps_single_and_linked_four_way_parity_and_aot_elf_audit() -> TestRes {
    for (rel, tag, want) in [
        ("zed/apps/layout_engine.zed", "layout_engine", 1108),
        ("zed/apps/layout_engine/blake3_digest.zed", "lay_b3", 1),
        ("zed/apps/conformance.zed", "conformance_top", 531),
        ("zed/apps/benchmarks/autograd.zed", "autograd", 112),
        ("zed/apps/benchmarks/codec_sim.zed", "codec_sim", 11),
        ("zed/apps/benchmarks/graph_dbsp.zed", "graph_dbsp", 11),
        ("zed/apps/benchmarks.zed", "benchmarks_coord", 151),
    ] {
        run_four_way(&read_rel(rel)?, tag, want, true)?;
    }
    let cr = link_pkg("zed/apps/conformance_real/conformance_runner.zed")?;
    run_four_way(&cr, "cr", 505, true)?;
    run_four_way(&compose_conformance_bundle()?, "conf_bundle", 1077, false)
}

#[test]
fn pmu_scaling_o1_and_sublinear_apps() -> TestRes {
    let dp_glue = concat!(
        "\nstruct DpFx { tbl: DiamondPinTable, hi: int[0..=4398046511103], lo: int[0..=4398046511103] }\n",
        "dp_mk(n: int) -> DpFx { ps = build_diamond_bench_pins(n); k = n div 2;\n",
        "  DpFx(tbl: build_pin_index_o1(ps), hi: bitAnd(pin_bench_key_hi(ps, k), 4398046511103), ",
        "lo: bitAnd(pin_bench_key_lo(ps, k), 4398046511103)) }\n",
        "dp_run(f: DpFx) -> int = loop i { initial .a = 0; while i < 32; ",
        "a' = a + lookup_pin_index_o1(f.tbl, f.hi, f.lo) + 1; }.a;\n",
    );
    let dp_base = link_pkg("zed/apps/conformance_real/diamond_pins.zed")?;
    let dp = CompiledJit::from_src("pmu_dp", &format!("{dp_base}{dp_glue}"), true)?;
    dp.pmu_sub("apps_diamond_o1", 64, false, 1.5, "dp_mk", "dp_run")?;

    let lay_glue = concat!(
        "\nlay_mk(n: int) -> LayState = lay_full_batch(lay_build_dom(n), ",
        "lay_init_viewport(1280, 720, 8, 20, 2, 16));\n",
        "lay_run(s: LayState) -> int { u = lay_apply_edit(s, 1, 2, 10, 0, 0); ",
        "if u.recomputed == 1 then u.early_cutoffs + 1 else 0 }\n",
    );
    let lay = CompiledJit::from_rel_glue("pmu_lay", "zed/apps/layout_engine.zed", lay_glue)?;
    lay.pmu_sub("apps_layout_cutoff", 64, false, 1.5, "lay_mk", "lay_run")
}

#[test]
fn pmu_scaling_linear_conformance_and_flagship() -> TestRes {
    let ec_glue = concat!(
        "\nec_run(n: int) -> int = loop i { initial .a = 0; while i < n; ",
        "c = if i mod 4 == 0 then 0 else -201 - (i mod 5);\n",
        "  t = ec_report_to_atom(c) else #pillarFailed -> 1, #diamondPinFailed -> 2, ",
        "#corpusRegression -> 3, #pushdownAuditFailed -> 4, #backendSignoffFailed -> 5; ",
        "a' = a + t + 1; }.a;\n",
    );
    let ec = CompiledJit::from_rel_glue("pmu_ec", "zed/apps/conformance.zed", ec_glue)?;
    ec.pmu_lin("apps_ec_zero_alloc", 4096, false, PREF, "", "ec_run")?;

    let mut tq_base = link_pkg("zed/apps/flagship/table_query/main.zed")?;
    if let Some(pos) = tq_base.find("\nmain(") {
        tq_base.truncate(pos);
    }
    let tq_glue = concat!(
        "\ntq_mk(n: int) -> Utf8String = \"dept,amt\\n\" ++ for i in 0..<n { ",
        "\"d\" ++ Utf8String(i mod 16) ++ \",\" ++ Utf8String((i * 37 + 13) mod 500) ",
        "}.concat(\"\\n\");\n",
        "tq_run(csv: Utf8String) -> int = match dispatch_cli([\"table_query\", \"csv\", ",
        "csv, \"--filter\", \"amt >= 10\", \"--group\", \"dept:amt\", \"--order\", ",
        "\"sum:desc\", \"--out\", \"table\"]) { #ok(s) -> s.byte_len, #err(_) -> 0 };\n",
        "main() -> int = 1;\n",
    );
    let tq = CompiledJit::from_src("pmu_tq", &format!("{tq_base}{tq_glue}"), false)?;
    tq.pmu_lin("apps_table_query", 128, true, HARD, "tq_mk", "tq_run")
}

#[test]
fn pmu_scaling_linear_benchmarks() -> TestRes {
    let ad_glue = concat!(
        "\nstruct AdFx { th: [f64], xs: [f64] }\n",
        "ad_mk(n: int) -> AdFx = AdFx(",
        "th: for i in 0..<n { f64(i mod 11 - 5) * 0.1 + 0.25 }, ",
        "xs: for i in 0..<n { f64(i mod 11 - 5) * 0.15 + 0.25 });\n",
        "ad_run(fx: AdFx) -> int = ad_vjp(fx.th, fx.xs).grad.len();\n",
    );
    let ad = CompiledJit::from_rel_glue("pmu_ad", "zed/apps/benchmarks/autograd.zed", ad_glue)?;
    ad.pmu_lin("apps_autograd_vjp", 64, true, PREF, "ad_mk", "ad_run")?;

    let cs_glue = concat!(
        "\ncs_mk(n: int) -> [int] = for i in 0..<n { if i mod 24 < 8 then 65 else 97 + i mod 6 };\n",
        "cs_run(src: [int]) -> int = match wk_lz_decompress(wk_lz_compress(src)) ",
        "{ #corruptStream -> 0, d -> d.len() };\n",
    );
    let cs = CompiledJit::from_rel_glue("pmu_cs", "zed/apps/benchmarks/codec_sim.zed", cs_glue)?;
    cs.pmu_lin("apps_codec_lz", 256, true, PREF, "cs_mk", "cs_run")
}

fn neg_quad_work(&n: &usize) -> u64 {
    let mut a = 0u64;
    for i in 0..n as u64 {
        for j in 0..n as u64 {
            a = a.wrapping_add(black_box(i ^ j));
        }
    }
    black_box(a)
}

fn neg_quad_bytes(&n: &usize) -> usize {
    let mut s = black_box(0u64);
    for i in 1..25_000u64 {
        s = s.wrapping_add(black_box(i));
    }
    black_box(vec![s; n * n].len())
}

fn neg_const_zero(&n: &usize) -> u64 {
    let mut a = n as u64;
    for i in 0..256u64 {
        a = a
            .wrapping_mul(6364136223846793005)
            .wrapping_add(black_box(i));
    }
    black_box(a)
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let qw = check_scaling("neg_qw", 64, 3, |n| n, neg_quad_work);
    assert!(matches!(qw, Err(WorkLimitExceeded { .. })));
    let qb = check_scaling("neg_qb", 16, 3, |n| n, neg_quad_bytes);
    assert!(matches!(qb, Err(BytesLimitExceeded { .. })));
    let la = check_scaling("neg_la", 128, 3, |n| n, |&n| black_box(vec![1u64; n].len()))?;
    assert!(matches!(
        la.assert_bytes(ExpectZero),
        Err(UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        la.assert_work(Sublinear { max_ratio: 2.0 }),
        Err(SublinearLimitExceeded { .. })
    ));
    let cz = check_scaling("neg_cz", 64, 3, |n| n, neg_const_zero)?;
    assert!(matches!(
        cz.assert_bytes(MustAllocate),
        Err(UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        cz.assert_work(Linear { min_ratio: 4.0 }),
        Err(WorkBelowMinimum { .. })
    ));
    Ok(())
}
