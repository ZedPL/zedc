//! Pure-Zed selfhost mirror audit for the 14 remaining `crates/zed-driver/src/` modules:
//! `analyzer_plugin`, `analyzer_plugin_meta`, `live_eval_shared_batch`, `lsp_span_lookup`,
//! `middle_end_pass_cert`, `middle_end_defunc`, `quartz_prof`, and
//! `pure_zed_be/{core,arm64,audit,cache,cross,link,private_dir}`.

#![forbid(unsafe_code)]

use std::{
    cell::RefCell, error::Error, fs, path::Path, path::PathBuf, sync::atomic::AtomicU64,
    sync::atomic::Ordering,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
    ffi_call::extract_elf_rpaths,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode,
    analyzer_plugin::AnalyzerSpec,
    build_aot, compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    quartz_prof::{
        TraceEdge, TraceSpan, TraceTaskKind, WaitKind, WorkStealingTrace, analyze_quartz_trace,
        quartz_report_to_pgo,
    },
    verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";
const LINK_LIBS: &[&str] = &[
    "hash", "num", "span", "ds", "intern", "diag", "syntax", "resolve", "rt", "zir", "codegen",
    "verify", "driver",
];
const TARGET_SELFHOST_FILES: &str = "analyzer_plugin,analyzer_plugin_meta,live_eval_shared_batch,lsp_span_lookup,middle_end_pass_cert,middle_end_defunc,quartz_prof,pure_zed_be/core,pure_zed_be/arm64,pure_zed_be/audit,pure_zed_be/cache,pure_zed_be/cross,pure_zed_be/link,pure_zed_be/private_dir";

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_sh_drv14_{tag}_{}_{seq}", std::process::id()));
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

fn copy_zed_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let d = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_zed_tree(&p, &d)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_selfhost_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
    for lib in LINK_LIBS {
        copy_zed_tree(&selfhost.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(format!("{:?}", ws.diagnostics).into());
    }
    Ok(link_workspace_to_source(&ws))
}

fn call_jit_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) {
    let arg = OwnedWord::int(black_box(n));
    let out = jit.call_func_owned(fid, ctx, &[&arg]);
    assert!(out.is_ok(), "JIT call failed: {out:?}");
    if let Ok(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
}

fn run_pmu_jit(
    name: &str,
    n_small: usize,
    fresh: bool,
    jit: &JitModule,
    fid: FuncId,
    bytes: BytesExpectation,
    cap: f64,
) -> Result<ScalingReport, Box<dyn Error>> {
    let mk = |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)));
    let rep = if fresh {
        check_scaling_fresh(name, n_small, 5, mk, |(n, c)| {
            call_jit_i64(jit, fid, &mut c.borrow_mut(), n)
        })?
    } else {
        check_scaling(name, n_small, 5, mk, |(n, c)| {
            call_jit_i64(jit, fid, &mut c.borrow_mut(), *n)
        })?
    };
    eprintln!(
        "[PMU] {} {:?}: w={:.2}x ({}->{}) b={:?} ({}->{})",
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
        "{}: {:.2}x > {cap:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        assert!(rep.bytes_ratio.ok_or("missing bytes_ratio")? <= cap);
    }
    Ok(rep)
}

fn build_parity_entry_src(spec_hex: &str, q: [u64; 5]) -> String {
    let [cp_ns, wall_ns, busy_ns, locks_ns, pgo_w1] = q;
    format!(
        r#"import driver.analyzer_plugin.{{AnalyzerDiagnostic, Rung8CertCandidate, analyzer_cache_len, analyzer_cache_new, analyzer_sandbox_config_default, analyzer_spec_pure, run_analyzer_sandbox}}; import driver.analyzer_plugin_meta.{{MetaDeclView, MetaRepairEdit, MetaSpan, build_meta_ir_view, validate_repair_edits}};
import driver.live_eval_shared_batch.{{SharedUnitRegSpec, live_add_shared_unit, remove_shared_slot, resolve_native_slot, shared_batch_table_new}}; import driver.lsp_session.features_sort.{{SpanFactEntry}}; import driver.lsp_span_lookup.{{span_lookup_at, span_lookup_build, span_lookup_exact_scan}};
import driver.middle_end_defunc.{{DefuncModuleSummary, DefuncPassOutcome, DefuncStats, InlineSmallOutcome, defunc_report_empty, run_closure_defunc_and_inline_phase}}; import driver.middle_end_pass_cert.{{emit_middle_end_pass_cert, verify_middle_end_pass_cert}};
import driver.pure_zed_be.arm64.{{arm64_suite_fn_name, check_no_rc_leak, validate_arm64_object_bytes}}; import driver.pure_zed_be.audit.{{audit_cross_binary}};
import driver.pure_zed_be.cache.{{CompilerSourceFile, cached_stage_bin_name, compute_pure_zed_compiler_fingerprint, is_compiler_source_filename, select_compiler_origin}}; import driver.pure_zed_be.core.{{detect_entry_abi_from_sig, pure_zed_arch_as_str, validate_emit_target, validate_exe_target}};
import driver.pure_zed_be.cross.{{check_cross_host_runnable, cross_build_config_for_triple, derive_codesign_ident, format_cross_output_payload, validate_cross_entry_mode}}; import driver.pure_zed_be.link.{{cc_link_exe_flags, classify_clib_kind, needs_rt_shim, render_entry_harness_c, validate_x64_elf64_header}}; import driver.pure_zed_be.private_dir.{{binary_sidecar_path, check_cached_binary_integrity, compute_binary_blake3_hex, unix_o_nofollow_for, verify_private_dir_policy}}; import driver.quartz_prof.{{QuartzPgoEntry, TraceEdge, TraceSpan, WorkStealingTrace, analyze_quartz_trace, quartz_report_to_pgo}};
mk_se(s: int, e: int, nm: Utf8String, is_def: bool) -> SpanFactEntry = SpanFactEntry(start_byte: s, end_byte: e, line: 0, col: s, name: nm, kind: "local", inferred_type: "int", failure_atoms: [], def_line: 0, def_col: 0, def_start_byte: s, def_end_byte: e, is_def:);
check_a() -> bool {{
  spec = analyzer_spec_pure("no-large-alloc", "v1", 5000);
  view = build_meta_ir_view(0, 120, [MetaDeclView(name: "main", kind: #function, span: MetaSpan(start_byte: 0, end_byte: 40), annotations: ["cryptosafe"], is_local: false, is_foreign: false)], [], []);
  diag = AnalyzerDiagnostic(code: "E1", headline: "ok", start_byte: 0, end_byte: 5, repairs: [MetaRepairEdit(start_byte: 2, end_byte: 5, replacement: "abc")]);
  cert = Rung8CertCandidate(name: "c1", kind: #farkasInfeasible, step_count: 3, require_infeasible: true, witness_valid: true, kernel_digest: "");
  cfg = analyzer_sandbox_config_default();
  ov_err = match validate_repair_edits("p", 100, [MetaRepairEdit(start_byte: 10, end_byte: 20, replacement: "a"), MetaRepairEdit(start_byte: 15, end_byte: 25, replacement: "b")]) {{ #ok -> false, #err(_) -> true }};
  match run_analyzer_sandbox(spec, view, cfg, analyzer_cache_new(), 42, [diag], [cert]) {{
    #err(_) -> false,
    #ok(o1) -> match run_analyzer_sandbox(spec, view, cfg, o1.cache, 42, [diag], [cert]) {{
      #err(_) -> false,
      #ok(o2) -> spec.analyzer_hash == "{spec_hex}" && ov_err && !o1.report.cache_hit && o1.report.fuel_used == 42 && o2.report.cache_hit && o2.report.fuel_used == 0 && analyzer_cache_len(o2.cache) == 1,
    }},
  }}
}}
check_b() -> bool {{
  specs = [SharedUnitRegSpec(func_id: 0, sig_hash: "s0", tier: #nativeCodePage, param_count: 1), SharedUnitRegSpec(func_id: 1, sig_hash: "s1", tier: #nativeCodePage, param_count: 2)];
  batch_ok = match live_add_shared_unit(shared_batch_table_new(), false, true, "ah0", specs) {{
    #err(_) -> false,
    #ok(res) -> {{
      r0 = match resolve_native_slot(res.table, 0) {{ #ok(b) -> b.entry_func == 0, #err(_) -> false }};
      t2 = remove_shared_slot(remove_shared_slot(res.table, 0), 1);
      r0 && (match resolve_native_slot(t2, 1) {{ #ok(_) -> false, #err(_) -> true }}) && t2.resident_pages.len == 0
    }},
  }};
  entries = [mk_se(0, 200, "outer", true), mk_se(10, 20, "inner_def", true), mk_se(10, 20, "inner_ref", false)];
  idx = span_lookup_build(entries);
  lsp_ok = match span_lookup_at(idx, 15) {{ #none -> false, e -> e.name == "inner_ref" }} && match span_lookup_exact_scan(entries, 100) {{ #none -> false, e -> e.name == "outer" }};
  cert = emit_middle_end_pass_cert(#adOpt, 11, 22, 3, 3, true, true, 1);
  cert_ok = match verify_middle_end_pass_cert(cert, 11, 22, 3, 3, true, true) {{ #ok -> true, #err(_) -> false }};
  m0 = DefuncModuleSummary(indirect_apply_count: 2, ddg_ranks_present: true, ddg_reemit_count: 0);
  p1 = DefuncPassOutcome(ok: true, has_audit: true, err_msg: "", stats: DefuncStats(devirtualized: 2, allocs_eliminated: 1), remaining_indirect: 0);
  i1 = InlineSmallOutcome(inlined_calls: 1, folded_tuple_gets: 2, folded_record_gets: 0, exposed_indirect: 0);
  def_ok = match run_closure_defunc_and_inline_phase(m0, defunc_report_empty(), true, p1, i1, p1, i1) {{
    #err(_) -> false,
    #ok(r) -> r.changed && r.report.closures_devirtualized == 2 && r.report.inlined_small_helpers == 1 && r.module.ddg_reemit_count == 1,
  }};
  batch_ok && lsp_ok && cert_ok && def_ok
}}
check_c() -> bool {{
  tr = WorkStealingTrace(num_workers: 2, spans: [
  TraceSpan(task_id: 0, fn_id: 1, worker_id: 0, kind: #serialRoot, start_ns: 0, end_ns: 100, wait_ns: 10, wait_kind: #lockContention), TraceSpan(task_id: 1, fn_id: 2, worker_id: 0, kind: #parForkBranch, start_ns: 100, end_ns: 300, wait_ns: 0, wait_kind: #none), TraceSpan(task_id: 2, fn_id: 3, worker_id: 1, kind: #parForkBranch, start_ns: 100, end_ns: 220, wait_ns: 20, wait_kind: #barrierWait),
  ], edges: [TraceEdge(from_task: 0, to_task: 1, handoff_ns: 15), TraceEdge(from_task: 0, to_task: 2, handoff_ns: 5)]);
  z_pgo = QuartzPgoEntry(fn_id: 0, entry_weight: 0, call_count: 0);
  qz_ok = match analyze_quartz_trace(tr) {{
    #err(_) -> false,
    #ok(rep) -> {{
      w1 = (quartz_report_to_pgo(rep)[0] else #outOfBounds -> z_pgo).entry_weight;
      rep.critical_path_ns == {cp_ns} && rep.total_wall_ns == {wall_ns} && rep.total_busy_ns == {busy_ns} && rep.total_locks_ns == {locks_ns} && rep.critical_path_tasks.len == 2 && w1 == {pgo_w1}
    }},
  }};
  be_ok = pure_zed_arch_as_str(#aarch64) == "aarch64" && (match detect_entry_abi_from_sig(0, "int") {{ #ok(#scalarInt) -> true, _ -> false }}) && (match validate_emit_target(#x86_64, #machO64) {{ #err(_) -> true, #ok -> false }}) && (match validate_exe_target(#x86_64, #elf64) {{ #ok -> true, #err(_) -> false }}) && arm64_suite_fn_name(#elf64) == "emit_suite_elf64" && (match check_no_rc_leak(0) {{ #ok -> true, #err(_) -> false }}) && (match validate_arm64_object_bytes([0, 1], #elf64) {{ #err(_) -> true, #ok(_) -> false }}) && (match audit_cross_binary(#wasm32Wasi, [0, 97, 115, 109, 1, 0, 0, 0]) {{ #err(_) -> true, #ok -> false }});
  fp = compute_pure_zed_compiler_fingerprint("linux", "x86_64", [CompilerSourceFile(rel_path: "a.zed", content: "main() -> int = 1;")]);
  c_ok = is_compiler_source_filename("foo.zed") && cached_stage_bin_name("stage1", fp).byte_len == 23 && select_compiler_origin(false, false, true, false) == #cachedStage1 && derive_codesign_ident("my app!") == "org.zedpl.my_app_" && cross_build_config_for_triple(#x86_64Linux).triple == #x86_64Linux && (match validate_cross_entry_mode(#scalarInt, #exitCode) {{ #ok -> true, #err(_) -> false }}) && format_cross_output_payload(#unit, #printResult, "()", "", 0).stdout_text == "()\n" && (match check_cross_host_runnable(#x86_64Linux, "x86_64", "linux", "a.zed") {{ #ok(n) -> n == "app", #err(_) -> false }}) && (match render_entry_harness_c(#scalarInt, #printResult) {{ #ok(_) -> true, #err(_) -> false }}) && (match validate_x64_elf64_header([0, 1]) {{ #err(_) -> true, #ok -> false }}) && classify_clib_kind("libfoo.a") == #staticArchive && needs_rt_shim(#mainArgsExit, 0) && cc_link_exe_flags(true).len == 9;
  bhex = compute_binary_blake3_hex([1, 2, 3, 4]);
  p_ok = binary_sidecar_path("/tmp/s1") == "/tmp/s1.blake3" && unix_o_nofollow_for("linux", "x86_64") == 131072 && (match verify_private_dir_policy("/tmp/d", false, true, 1000, 1000, 448) {{ #ok(false) -> true, _ -> false }}) && check_cached_binary_integrity("/tmp/s1", true, true, true, bhex, [1, 2, 3, 4]) == #verified;
  qz_ok && be_ok && c_ok && p_ok
}}
main() -> int = (if check_a() then 1 else 0) + (if check_b() then 2 else 0) + (if check_c() then 4 else 0);"#
    )
}

const PMU_ENTRY_SRC: &str = r#"import driver.live_eval_shared_batch.{SharedUnitRegSpec, live_add_shared_unit, shared_batch_table_new}; import driver.middle_end_pass_cert.{pass_kind_tag}; import driver.pure_zed_be.private_dir.{unix_o_nofollow_for}; import driver.quartz_prof.{TraceEdge, TraceSpan, WorkStealingTrace, analyze_quartz_trace};
bench_driver14_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0; while i < n;
  d = pass_kind_tag(#adOpt) + pass_kind_tag(#waveO8);
  acc' = acc + bitAnd(d + unix_o_nofollow_for("linux", "x86_64") + i, 255);
}.acc;
bench_shared_batch_linear(n: int) -> int {
  specs = for i in 0..<n { SharedUnitRegSpec(func_id: i, sig_hash: "sig", tier: #nativeCodePage, param_count: 1) };
  match live_add_shared_unit(shared_batch_table_new(), false, true, "ah", specs) { #err(_) -> 0, #ok(res) -> res.slot_ids.len + res.handles.len }
}
bench_quartz_chain_linear(n: int) -> int {
  spans = for i in 0..<n { TraceSpan(task_id: i, fn_id: bitAnd(i, 3), worker_id: 0, kind: #dagScheduleChunk, start_ns: i * 10, end_ns: i * 10 + 10, wait_ns: 0, wait_kind: #none) };
  edges = for i in 0..<(n - 1) { TraceEdge(from_task: i, to_task: i + 1, handoff_ns: 1) };
  match analyze_quartz_trace(WorkStealingTrace(num_workers: 2, spans:, edges:)) { #err(_) -> 0, #ok(rep) -> rep.critical_path_ns }
}
main() -> int = bench_driver14_zero_alloc(8);"#;

#[test]
fn selfhost_driver_14_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/driver");
    let mods: Vec<&str> = TARGET_SELFHOST_FILES.split(',').collect();
    assert_eq!(mods.len(), 14);
    for m in mods {
        let rel = format!("{m}.zed");
        let text = fs::read_to_string(base.join(&rel))?;
        let lines: Vec<&str> = text.lines().collect();
        assert!(
            !text.trim().is_empty() && lines.len() <= 500,
            "{rel}: {}",
            lines.len()
        );
        for (idx, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110 && !line.contains(".filter("),
                "{rel}:{}",
                idx + 1
            );
            assert!(!line.to_ascii_lowercase().contains(concat!("zed", "lang")));
            assert!(!line.contains(concat!("/", "home", "/")));
        }
        assert_eq!(
            format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?.formatted,
            text,
            "CanonFmt drift in {rel}"
        );
    }
    Ok(())
}

#[test]
fn selfhost_driver_14_rust_oracle_and_4way_elf_parity() -> TestRes {
    let rust_spec = AnalyzerSpec::pure("no-large-alloc", b"v1", 5000);
    let sp = |task_id, fn_id, worker_id, kind, start_ns, end_ns, wait_ns, wait_kind| TraceSpan {
        task_id,
        fn_id,
        worker_id,
        kind,
        start_ns,
        end_ns,
        wait_ns,
        wait_kind,
    };
    let rust_trace = WorkStealingTrace {
        num_workers: 2,
        spans: vec![
            sp(
                0,
                1,
                0,
                TraceTaskKind::SerialRoot,
                0,
                100,
                10,
                WaitKind::LockContention,
            ),
            sp(
                1,
                2,
                0,
                TraceTaskKind::ParForkBranch,
                100,
                300,
                0,
                WaitKind::None,
            ),
            sp(
                2,
                3,
                1,
                TraceTaskKind::ParForkBranch,
                100,
                220,
                20,
                WaitKind::BarrierWait,
            ),
        ],
        edges: vec![
            TraceEdge {
                from_task: 0,
                to_task: 1,
                handoff_ns: 15,
            },
            TraceEdge {
                from_task: 0,
                to_task: 2,
                handoff_ns: 5,
            },
        ],
    };
    let rr = analyze_quartz_trace(&rust_trace)?;
    let w1 = quartz_report_to_pgo(&rr)
        .functions
        .get(&1)
        .map_or(0, |f| f.entry_count);
    let q = [
        rr.critical_path_ns,
        rr.total_wall_ns,
        rr.total_busy_ns,
        rr.total_locks_ns,
        w1,
    ];
    let linked = link_selfhost_entry(
        "drv14_4way",
        &build_parity_entry_src(&rust_spec.analyzer_hash.to_hex(), q),
    )?;
    let mut unit = compile_source_with_mode(
        "drv14_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("drv14_4way", &mut unit, &OracleConfig::default())?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(
        outs.iter().all(|o| *o == "int:7") && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "mismatch: {outs:?}"
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: unit.atoms,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(
        unit.interner.get("main").ok_or("missing main")?,
        &mut ctx,
        &[],
    )?;
    assert!(
        ctx.heap.release(out).is_ok()
            && ctx.heap.live_objects() == 0
            && ctx.heap.unique_poison_trips() == 0
    );
    let tmp = TempDirGuard::new("drv14_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("drv14_aot"));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&unit, &bcfg)?.binary.path)?;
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
        "[4way+elf] selfhost_driver_14: canonical={} stripped={} B, live=0, poison=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn selfhost_driver_14_pmu_scaling_and_negative_controls() -> TestRes {
    let linked = link_selfhost_entry("drv14_pmu", PMU_ENTRY_SRC)?;
    let unit = compile_source_with_mode(
        "drv14_pmu",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: unit.atoms,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let fid = |nm| {
        jit.func_by_name(unit.interner.get(nm).ok_or("missing sym")?)
            .ok_or("missing fn")
    };
    let r_zero = run_pmu_jit(
        "driver14_zero_alloc",
        500,
        false,
        &jit,
        fid("bench_driver14_zero_alloc")?,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
    )?;
    let r_batch = run_pmu_jit(
        "shared_batch_linear",
        256,
        true,
        &jit,
        fid("bench_shared_batch_linear")?,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )?;
    let _r_qz = run_pmu_jit(
        "quartz_chain_linear",
        128,
        true,
        &jit,
        fid("bench_quartz_chain_linear")?,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )?;
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_sub = check_scaling(
        "neg_ctrl_sublinear_lcg",
        256,
        3,
        |n| n as u64,
        |&seed| {
            let mut x = seed.wrapping_add(1);
            for _ in 0..512 {
                x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            }
            let _ = black_box(x);
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(r_batch.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
