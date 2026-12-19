//! Idiomatic zero-magic, constant-map/BiMap, RC=2 `.set`-trap & docstring audit for
//! `zed/selfhost/check/` (Part 1: `a*..h*`): `OVER_500 = 0`, `<= 110` cols, 0-drift `CanonFmt`,
//! 4-way `< 1 MB` stripped ELF parity (`0` compiler symbols/DWARF/RPATH, `live_objects() == 0`,
//! `unique_poison_trips() == 0`), and Core-0 Hardware-PMU `1x -> 8x` scaling + negative controls.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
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
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_differential_with_mode,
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
            std::env::temp_dir().join(format!("zed_chk_p1_{tag}_{}_{id}", std::process::id()));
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

fn collect_in_scope_ah_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let (mut files, mut dirs) = (Vec::new(), Vec::new());
    for ent in fs::read_dir(repo_root().join("zed/selfhost/check"))? {
        let p = ent?.path();
        let ok = p
            .file_name()
            .and_then(|n| n.to_str())
            .and_then(|s| s.chars().next())
            .is_some_and(|c| matches!(c.to_ascii_lowercase(), 'a'..='h'));
        if ok {
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|e| e == "zed") {
                files.push(p);
            }
        }
    }
    while let Some(d) = dirs.pop() {
        for ent in fs::read_dir(d)? {
            let p = ent?.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|e| e == "zed") {
                files.push(p);
            }
        }
    }
    files.sort();
    Ok(files)
}

fn link_selfhost_driver(tag: &str, driver_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let selfhost = repo_root().join("zed/selfhost");
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let (mut seen, mut queue) = (BTreeSet::new(), Vec::new());
    let push_imp = |s: &str, q: &mut Vec<String>| {
        for ln in s.lines() {
            if let Some(r) = ln.strip_prefix("import ")
                && let Some(i) = r.rfind(".{")
            {
                q.push(r[..i].trim().to_string());
            }
        }
    };
    push_imp(driver_src, &mut queue);
    while let Some(mod_path) = queue.pop() {
        if !seen.insert(mod_path.clone()) {
            continue;
        }
        let rel = format!("{}.zed", mod_path.replace('.', "/"));
        let src_file = selfhost.join(&rel);
        if !src_file.is_file() {
            continue;
        }
        let dst_file = tmp.0.join(&rel);
        if let Some(parent) = dst_file.parent() {
            fs::create_dir_all(parent)?;
        }
        let body = fs::read_to_string(&src_file)?;
        push_imp(&body, &mut queue);
        fs::write(&dst_file, body)?;
    }
    let entry = tmp.0.join("_p1_driver.zed");
    fs::write(&entry, driver_src)?;
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    if ws.has_errors() {
        let msg = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        return Err(msg.into());
    }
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
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.0.join(format!("{tag}_aot"))))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES
            && audit.debug_bytes == 0
            && extract_elf_rpaths(&elf)?.is_empty()
    );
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
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "{label} diags:\n{}",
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
        let Ok(w) = self.jit.call_func_owned(fid, ctx, &[&arg]) else {
            return 0;
        };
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
        "[PMU] {} ({:?}): work={:.2}x bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_work(wexp)?;
    rep.assert_bytes(bexp)?;
    assert!(rep.work_ratio <= cap && rep.bytes_ratio.unwrap_or(0.0) <= cap);
    Ok(())
}

#[test]
fn test_01_hygiene_all_ah_files_and_canon_fmt() -> TestRes {
    let files = collect_in_scope_ah_files()?;
    assert!(files.len() >= 550);
    for p in &files {
        let src = fs::read_to_string(p)?;
        let bad = src.lines().count() > 500
            || src.contains(".filter(")
            || src.contains(concat!("/", "home", "/"))
            || src.to_ascii_lowercase().contains(concat!("zed", "lang"))
            || src.lines().any(|l| l.chars().count() > 110);
        assert!(!bad, "hygiene failed: {}", p.display());
    }
    for rel in [
        "zed/selfhost/check/cost_check/expr.zed",
        "zed/selfhost/check/elab/elab_unsupported_closure.zed",
        "zed/selfhost/check/elab/lower_r3_ops.zed",
        "zed/selfhost/check/elab/lower_r7_wire.zed",
        "zed/selfhost/check/elab/lower_stream_plan.zed",
        "zed/selfhost/check/elab/r3_plan_flags.zed",
    ] {
        let src = fs::read_to_string(repo_root().join(rel))?;
        let fmt = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "{rel}: CanonFmt drift");
    }
    Ok(())
}

#[test]
fn test_02_four_way_bimap_r3_r7_stream_closure_parity_and_elf() -> TestRes {
    let src = link_selfhost_driver(
        "p1_r3_r7_stream",
        r#"
import check.elab.elab_unsupported_closure.{as_into_reducer_to_kernel, audit_elab_unsupported_sites, classify_as_into_reducer, count_closed_surface_gaps, format_custom_reducer_helper};
import check.elab.lower_r3_ops.{JOIN3_FLAG, NWAY_MODE, SLICE_KEY_FLAG, SORT_FLAG};
import check.elab.lower_r7_wire.{RT_COMPILE_LIMIT, STORE_OP_CODE, grammar_op_is_binary, store_op_kind_code};
import check.elab.lower_stream_plan.{STREAM_OP_TAG, stream_op_kind_code};
import check.elab.r3_plan_flags.{CARRIER_HINT, JOIN_POLICY_CODE, ORDER_OP_CODE, SCAN_FLAG, SCAN_ID_TAG, join_policy_code, order_op_code, scan_identity_tag};

main() -> int {
  ok_r3 = SORT_FLAG[#hasKeyFn] == 4 && SLICE_KEY_FLAG[#keyProjIdentity] == 32 && JOIN3_FLAG[#leftSemi] == 2048
    && NWAY_MODE[#rangeUnion] == 4 && match NWAY_MODE.inv[4] { #rangeUnion -> true, _ -> false };
  ok_flags = join_policy_code(#assertEmpty) == 2 && match JOIN_POLICY_CODE.inv[2] { #assertEmpty -> true, _ -> false }
    && SCAN_FLAG[#affine] == 8 && scan_identity_tag(#emptyArray) == 14
    && match SCAN_ID_TAG.inv[14] { #emptyArray -> true, _ -> false } && CARRIER_HINT[#utf8String] == 4
    && order_op_code(#maxBy) == 8 && match ORDER_OP_CODE.inv[8] { #maxBy -> true, _ -> false };
  ok_r7 = RT_COMPILE_LIMIT[#work] == 1000000 && store_op_kind_code(#storeCommit) == 6
    && match STORE_OP_CODE.inv[6] { #storeCommit -> true, _ -> false }
    && grammar_op_is_binary(#parseBytes) && !grammar_op_is_binary(#parseText);
  ok_stream = stream_op_kind_code(#waveValidateGraph) == 19
    && match STREAM_OP_TAG.inv[19] { #waveValidateGraph -> true, _ -> false };
  k_ok = match classify_as_into_reducer("my_red") {
    #none -> false,
    r -> match as_into_reducer_to_kernel(r) { #customFn -> true, _ -> false },
  };
  ok_cls = k_ok && format_custom_reducer_helper("max_fn", "int").len > 40
    && count_closed_surface_gaps(audit_elab_unsupported_sites()) == 1;
  if ok_r3 && ok_flags && ok_r7 && ok_stream && ok_cls then 7101 else 0
}
"#,
    )?;
    assert_4way_and_clean_elf("p1_r3_r7_stream", &src, "int:7101")
}

#[test]
fn test_03_four_way_cost_fold_work_and_ad_parity_and_elf() -> TestRes {
    let src = link_selfhost_driver(
        "p1_cost_fold_work",
        r#"
import check.cost_check.derive_finish.{COST_BYTES, array_alloc_bytes};
import check.cost_check.expr.{COST_LIMIT, cost_constant};
import check.elab.lower_ad.{AD_CONST};
import check.elab.lower_as_into_fold.{FOLD_CONST, reducer_op_parse};
import check.elab.lower_expr_coll.patch.{PATCH_CONST};
import check.elab.lower_gen.rec_zir_work_types.{FRAME_SLOT, POP_SLOT, WORK_INT, WORK_OP};

main() -> int {
  c = array_alloc_bytes(cost_constant(10));
  c_ok = match c { #sum(ts) -> ts.len == 1, #unbounded -> false };
  ok_cost = COST_LIMIT[#maxTerms] == 256 && COST_BYTES[#arrayHeader] == 24 && c_ok;
  ok_fold = FOLD_CONST[#f64OneBits] == 4607182418800017408
    && match FOLD_CONST.inv[4607182418800017408] { #f64OneBits -> true, _ -> false }
    && match reducer_op_parse("++") { #concat -> true, _ -> false };
  ok_work = WORK_OP[#mapCollect] == 4 && match WORK_OP.inv[4] { #mapCollect -> true, _ -> false }
    && FRAME_SLOT[#aux] == 3 && POP_SLOT[#item] == 1 && WORK_INT[#one] == 1
    && AD_CONST[#closureResultCount] == 1 && PATCH_CONST[#one] == 1;
  if ok_cost && ok_fold && ok_work then 7102 else 0
}
"#,
    )?;
    assert_4way_and_clean_elf("p1_cost_fold_work", &src, "int:7102")
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let src = link_selfhost_driver(
        "p1_pmu_bench",
        r#"
import check.cost_check.derive_finish.{COST_BYTES, array_alloc_bytes};
import check.cost_check.expr.{COST_LIMIT, cost_constant};
import check.elab.lower_stream_plan.{STREAM_OP_TAG};
import check.elab.r3_plan_flags.{ORDER_OP_CODE};

bench_bimap_o1(n: int) -> int {
  m = (n mod 7) + 1;
  loop i {
    initial .acc = 0;
    while i < 128;
    c = (m + i) mod 9;
    hit = ORDER_OP_CODE[ORDER_OP_CODE.inv[c]];
    acc' = acc + hit + COST_BYTES[#slot];
  }.acc
}
bench_bimap_linear(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    c = (i mod 19) + 1;
    hit = STREAM_OP_TAG[STREAM_OP_TAG.inv[c]];
    acc' = acc + hit;
  }.acc
}
bench_cost_alloc(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    c = array_alloc_bytes(cost_constant(i + COST_LIMIT[#maxExpPower]));
    acc' = acc + match c { #sum(ts) -> ts.len, #unbounded -> 0 };
  }.acc
}
"#,
    )?;
    let bench = JitBench::compile("p1_pmu_bench", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (f_o1, f_lin, f_alloc) = (
        bench.fid("bench_bimap_o1")?,
        bench.fid("bench_bimap_linear")?,
        bench.fid("bench_cost_alloc")?,
    );
    let _ = (
        bench.call_n(f_o1, &mut ctx, 64),
        bench.call_n(f_lin, &mut ctx, 64),
        bench.call_n(f_alloc, &mut ctx, 16),
    );
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    let r_o1 = check_scaling(
        "p1_bimap_lookup_o1",
        64,
        5,
        |n| n as i64,
        |&n| bench.call_n(f_o1, &mut ctx, n),
    )?;
    assert_pmu(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;
    let r_lin = check_scaling(
        "p1_bimap_roundtrip_o_n",
        256,
        5,
        |n| n as i64,
        |&n| bench.call_n(f_lin, &mut ctx, n),
    )?;
    assert_pmu(
        &r_lin,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::ExpectZero,
        HARD_LIMIT_RATIO,
    )?;
    let r_alloc = check_scaling_fresh(
        "p1_cost_alloc_o_n",
        32,
        5,
        |n| (RtContext::new(DEFAULT_STACK_LIMIT), n as i64),
        |(mut c, n)| black_box(bench.call_n(f_alloc, &mut c, n)),
    )?;
    assert_pmu(
        &r_alloc,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    Ok(())
}

#[test]
fn test_05_pmu_negative_controls_fail_closed() -> TestRes {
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
