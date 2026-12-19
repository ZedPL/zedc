//! Pure-Zed parity & Hardware-PMU audit for the 4 newly ported `zed/selfhost/stage/` modules.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
    ffi_call::extract_elf_rpaths,
};
use zed_driver::{
    BuildConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode,
    build_aot, compile_workspace_file, inspect_elf64, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::StageLimits;
use zed_stage::grammar_mix::stage_user_grammar_source;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const NEW_STAGE_FILES: [&str; 4] = [
    "zed/selfhost/stage/grammar_mix_project_emit.zed",
    "zed/selfhost/stage/mix_spec_call_fanout_gate.zed",
    "zed/selfhost/stage/spec_dedup_emit.zed",
    "zed/selfhost/stage/spec_dedup_fold_proj.zed",
];

const SELFHOST_SUBDIRS: [&str; 17] = [
    "check", "diag", "domains", "ds", "hash", "intern", "kernel", "num", "opt", "resolve", "rt",
    "span", "stage", "syntax", "types", "verify", "zir",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn assert_zero_heap(ctx: &RtContext) {
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let s = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed_stg4_{tag}_{}_{s}.elf", std::process::id()))
}

fn copy_dir_all(src: &Path, dst: &Path) -> std::io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let e = entry?;
        let p = dst.join(e.file_name());
        if e.file_type()?.is_dir() {
            copy_dir_all(&e.path(), &p)?;
        } else if e.file_type()?.is_file() {
            fs::copy(e.path(), p)?;
        }
    }
    Ok(())
}

struct TempSelfhostWorkspace {
    dir: PathBuf,
    entry: PathBuf,
}

impl TempSelfhostWorkspace {
    fn new(tag: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let s = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_stgws_{tag}_{}_{s}", std::process::id()));
        fs::create_dir_all(&dir)?;
        let src_root = repo_root().join("zed/selfhost");
        fs::copy(src_root.join("zed.manifest"), dir.join("zed.manifest"))?;
        for sub in SELFHOST_SUBDIRS {
            let p = src_root.join(sub);
            if p.is_dir() {
                copy_dir_all(&p, &dir.join(sub))?;
            }
        }
        let entry = dir.join("audit_driver.zed");
        fs::write(&entry, src)?;
        Ok(Self { dir, entry })
    }
}

impl Drop for TempSelfhostWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn rust_static_param_mask(is_static: &[bool]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for (idx, &st) in is_static.iter().enumerate() {
        h ^= ((idx as u64) << 1) | u64::from(st);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) {
    eprintln!("[stage_new4_pmu] {rep:?}");
    assert!(rep.assert_bytes(bytes).is_ok(), "bytes: {rep:?}");
    assert!(
        rep.work_ratio <= max_w,
        "work {:.2}x>{max_w:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_b, "bytes {br:.2}x>{max_b:.2}x");
    }
}

fn compile_driver_jit(
    tag: &str,
    src: &str,
) -> Result<(TempSelfhostWorkspace, CompiledUnit, JitModule), Box<dyn Error>> {
    let tmp = TempSelfhostWorkspace::new(tag, src)?;
    let ws = compile_workspace_file(&tmp.entry, PackageConfig::default())?;
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    Ok((tmp, unit, jit))
}

fn build_audit_driver_source(expected_fnv_low48: i64) -> String {
    format!(
        r#"import hash.digest.{{digest_zero}};
import intern.interner.{{interner_new, interner_intern}};
import syntax.ast.{{arena_new}};
import span.types.{{span_synthetic}};
import syntax.user_grammar.ir.{{GExpr, GExprItem, GExprSlice, UserGrammarRule, UserGrammarSpec}};
import zir.builder.{{builder_new, builder_begin_function, builder_finish, param_spec_new}};
import zir.facts.{{edge_fact_typed}};
import zir.rc_model.{{module_rc_plan_empty}};
import zir.tree_shake.types.{{TreeShakeStats}};
import stage.bta.types.{{bta_seeds_default}};
import stage.p2_core.ast_util.{{stage_resolved_view_empty}};
import stage.p2_core.limits.{{stage_limits_default}};
import stage.residual.{{ResidualZir}};
import stage.residual_fold_eval.{{FoldCache, ResidualBudget}};
import stage.residual_topo.{{ModuleTopoDeps}};
import stage.spec.{{specialized_unit_empty}};
import stage.spec_dedup.{{spec_dedup_table_new}};
import stage.spec_dedup.fold_regions_ops.{{CandidateFolder, cf_record_lazy_const}};
import stage.spec_dedup.meta.{{DedupBudget, SpecDedupInput}};
import stage.grammar_mix_project_emit.{{analyze_fixed_binary_layout, emit_direct_projected_parser, fixed_int_scalar, projected_ok_type}};
import stage.mix_spec_call_fanout_gate.{{BodyMetrics, body_metrics_is_large_callee, body_metrics_zero, fanout_gate_should_skip_prespawn, is_alloc_prim, is_always_allowed_spec, is_profitable_spec, large_callee_min_nodes, max_low_yield_clones, spec_fanout_gate_new, static_param_mask}};
import stage.spec_dedup_emit.{{intern_unique_spec_name, resolve_spec_id}};
import stage.spec_dedup_fold_proj.{{projection_env_new, record_aggregate_def, try_fold_projection}};
check_fanout_budget() -> bool {{
  ok_c = large_callee_min_nodes() == 12 && max_low_yield_clones() == 2;
  mask = static_param_mask([#constArg(#int(1)), #dynamicArg, #constArg(#int(2))]);
  ok_fnv = bitAnd(mask, 0xffff_ffff_ffff) == {expected_fnv_low48};
  ok_al = is_alloc_prim(#arrayMake) && !is_alloc_prim(#add);
  src_m = BodyMetrics(nodes: 16, gammas: 2, thetas: 0, else_handles: 0, applies: 1, allocs: 1);
  em_s = BodyMetrics(nodes: 10, gammas: 2, thetas: 0, else_handles: 0, applies: 1, allocs: 1);
  ok_p = is_profitable_spec(src_m, em_s, false) && !is_profitable_spec(src_m, src_m, false)
    && is_profitable_spec(src_m, src_m, true) && body_metrics_is_large_callee(src_m)
    && !body_metrics_is_large_callee(body_metrics_zero());
  seeds = bta_seeds_default();
  ok_a = is_always_allowed_spec(0, body_metrics_zero(), [#dynamicArg], seeds, false)
    && !is_always_allowed_spec(0, src_m, [#dynamicArg], seeds, false)
    && is_always_allowed_spec(0, src_m, [#dynamicArg], seeds, true);
  g0 = spec_fanout_gate_new(2);
  ok_c && ok_fnv && ok_al && ok_p && ok_a && !fanout_gate_should_skip_prespawn(g0, 0, mask, false) }}
check_grammar_project_emit() -> bool {{
  ok_u8 = match fixed_int_scalar(#u8) {{ (1, false) -> true, _ -> false }};
  ok_i32 = match fixed_int_scalar(#i32) {{ (4, true) -> true, _ -> false }};
  ok_non = match fixed_int_scalar(#bool) {{ #none -> true, _ -> false }};
  (it1, r_sym) = interner_intern(interner_new(), "hdr");
  (it2, f_a) = interner_intern(it1, "ver");
  (it3, f_b) = interner_intern(it2, "len");
  sp = span_synthetic();
  rule = UserGrammarRule(name: r_sym, kind: #binaryStruct, body: 0, span: sp);
  spec = UserGrammarSpec(
    interner: it3, rules: [rule],
    exprs: [
      #seq(GExprSlice(start: 0, len: 3)),
      #item(GExprItem(capture: #none, primary: 4, repeat: #one, sep: #none, facets_start: 0, facets_len: 0)),
      #item(GExprItem(capture: f_a, primary: 5, repeat: #one, sep: #none, facets_start: 0, facets_len: 1)),
      #item(GExprItem(capture: f_b, primary: 6, repeat: #one, sep: #none, facets_start: 1, facets_len: 2)),
      #bytesLit([0x5a, 0x45]), #scalar(#u16), #scalar(#u32)], children: [1, 2, 3], facets: [#endian(#big), #at(8), #endian(#little)]);
  ret0: Map(Utf8String, bool) = Map();
  ret1 = ret0.set("ver", true).set("len", true);
  ok_lay = match analyze_fixed_binary_layout(spec, rule, ret1) {{
    #none -> false,
    lay -> {{
      ok_sz = lay.total_bytes == 12 && lay.magic_checks.len == 1 && lay.live_fields.len == 2;
      (it4, ok_ty) = projected_ok_type(spec.interner, lay.live_fields);
      ok_rec = match ok_ty {{ #record(fs) -> fs.len == 2, _ -> false }};
      ok_em = match emit_direct_projected_parser(it4, "hdr", lay) {{
        #err(_) -> false, #ok((_, zm)) -> zm.funcs.len == 1 && zm.nodes.len > 0,
      }};
      ok_sz && ok_rec && ok_em
    }},
  }};
  ok_u8 && ok_i32 && ok_non && ok_lay }}
check_spec_dedup_emit() -> bool {{
  tbl = spec_dedup_table_new();
  ok_r = match resolve_spec_id(tbl, #clone(3)) {{ #shared(3) -> true, _ -> false }};
  (it1, base_sym) = interner_intern(interner_new(), "work");
  used0: Map(int, bool) = Map();
  (it2, s1, used1) = intern_unique_spec_name(it1, base_sym, 0, used0);
  (_, s2, used2) = intern_unique_spec_name(it2, base_sym, 0, used1);
  ok_r && s1.raw != s2.raw && used2.contains(s1.raw) && used2.contains(s2.raw) }}
check_spec_dedup_fold_proj() -> bool {{
  sp = span_synthetic();
  (it1, k1) = interner_intern(interner_new(), "a");
  (it2, k2) = interner_intern(it1, "b");
  match builder_begin_function(builder_new(), k1, [param_spec_new(edge_fact_typed(#int))], true, sp) {{
    #err(_) -> false,
    (b1, _, rid, _) -> {{
      zm = builder_finish(b1);
      rc = module_rc_plan_empty();
      fc = FoldCache(calls: Map(), region_topo: Map(), topo_deps: ModuleTopoDeps(extra_preds: Map()));
      bd = DedupBudget(limits: stage_limits_default(), steps: 0, mem: 0, fold_budget: ResidualBudget(steps_used: 0, work_limit: 100, mem_used: 0, mem_limit: 100));
      ts = TreeShakeStats(funcs_before: 1, funcs_after: 1, funcs_removed: 0, regions_removed: 0, nodes_removed: 0, func_remap: [#some(0)]);
      res_z = ResidualZir(pre_spec_hash: digest_zero(), residual_module: zm, residual_rc_plan: rc, side_table: Map(), folded_values: 0, pruned_branches: 0, tree_shake_stats: ts);
      inp = SpecDedupInput(pre_spec: zm, func_ids: Map(), base_residual: res_z, spec: specialized_unit_empty(), ast: arena_new(), top_decls: [], resolved: stage_resolved_view_empty(), settled_fn_consts: Map(), extra_impure: [], fuel_limits: Map());
      f0 = CandidateFolder(input: inp, src: zm, interner: it2, func_is_pure: [true], fold_cache: fc, budget: bd, builder: builder_new(), base_cand_fids: [], base_new_bodies: [], clone_cand_fids: [], clone_new_bodies: [], clone_surviving_params: [], clone_param_remaps: [], clone_base_arity: [], remaps_by_node: Map(), keypaths_by_region: Map(), val_stamp: [1, 1, 1, 1, 1, 1, 1, 1], val_map: [0, 1, 2, 3, 4, 5, 6, 7], node_stamp: [], node_map: [], cur_stamp: 1, lazy_consts: Map(), touched_consts: [], closure_params: Map(), active_caller_spec: #none, has_param_remap: false, active_param_remap: [], suppress_callsite_rewrite: false, cur_func_cryptosafe: false, active_clone_simplified: false, unsimplified_clones: [], touched_remaps: [], touched_keypaths: [], stack: [], first_err: #none);
      p1 = record_aggregate_def(projection_env_new(), f0, rid, #tupleMake, [1, 2], [3]);
      (_, ft) = try_fold_projection(p1, f0, rid, #tupleGet(1), [3], [4], sp);
      (_, oob) = try_fold_projection(p1, f0, rid, #tupleGet(5), [3], [4], sp);
      f1 = cf_record_lazy_const(cf_record_lazy_const(f0, 6, #atom(k1), rid, sp, false), 7, #atom(k2), rid, sp, false);
      p2 = record_aggregate_def(p1, f1, rid, #recordMake, [6, 1, 7, 2, 6, 3], [4]);
      (_, fr) = try_fold_projection(p2, f1, rid, #recordGet(k1), [4], [5], sp);
      (_, cr) = try_fold_projection(p2, f1, rid + 1, #recordGet(k1), [4], [5], sp);
      ft && !oob && fr && !cr
    }},
  }}
}}
main() -> int {{
  if !check_fanout_budget() {{ -1 }} else if !check_grammar_project_emit() {{ -2 }}
  else if !check_spec_dedup_emit() {{ -3 }} else if !check_spec_dedup_fold_proj() {{ -4 }}
  else {{ 444444 }}
}}
"#
    )
}

const FANOUT_PMU_SRC: &str = r#"import stage.mix_spec_call_fanout_gate.{BodyMetrics, body_metrics_is_large_callee, is_alloc_prim, is_profitable_spec};
bench_fanout_gate_zero_alloc(n: int) -> int {
  src = BodyMetrics(nodes: 20, gammas: 3, thetas: 1, else_handles: 0, applies: 2, allocs: 1);
  em = BodyMetrics(nodes: 12, gammas: 1, thetas: 0, else_handles: 0, applies: 1, allocs: 0);
  loop i {
    initial .acc = 0; while i < n;
    p1 = if body_metrics_is_large_callee(src) then 1 else 0;
    p2 = if is_profitable_spec(src, em, false) then 1 else 0;
    p3 = if is_alloc_prim(#arrayMake) then 1 else 0;
    acc' = acc + p1 + p2 + p3;
  }.acc
}
main() -> int = bench_fanout_gate_zero_alloc(4);
"#;

const GRAMMAR_PMU_SRC: &str = r#"import intern.interner.{interner_new, interner_intern};
import span.types.{span_synthetic};
import syntax.user_grammar.ir.{GExpr, GExprItem, GExprSlice, UserGrammarRule, UserGrammarSpec};
import stage.grammar_mix_project_emit.{analyze_fixed_binary_layout};
bench_make_grammar_spec(n: int) -> (UserGrammarSpec, UserGrammarRule, Map(Utf8String, bool)) {
  sp = span_synthetic();
  (it0, r_sym) = interner_intern(interner_new(), "pkt");
  (it1, f_sym) = interner_intern(it0, "f");
  init_es: [GExpr] = [#seq(GExprSlice(start: 0, len: n)), #scalar(#u32)];
  built = loop i {
    initial .es: [GExpr] = init_es; initial .cs: [int] = []; while i < n;
    eid = es.len;
    it = #item(GExprItem(capture: f_sym, primary: 1, repeat: #one, sep: #none, facets_start: 0, facets_len: 1));
    es' = es.push(it); cs' = cs.push(eid);
  };
  rule = UserGrammarRule(name: r_sym, kind: #binaryStruct, body: 0, span: sp);
  spec = UserGrammarSpec(interner: it1, rules: [rule], exprs: built.es, children: built.cs, facets: [#endian(#little)]);
  ret0: Map(Utf8String, bool) = Map();
  (spec, rule, ret0.set("f", true))
}
bench_analyze_layout_only(pkg: (UserGrammarSpec, UserGrammarRule, Map(Utf8String, bool))) -> int {
  (spec, rule, ret) = pkg;
  match analyze_fixed_binary_layout(spec, rule, ret) { #none -> -1, lay -> lay.live_fields.len }
}
main() -> int = bench_analyze_layout_only(bench_make_grammar_spec(4));
"#;

#[test]
fn stage_spec_dedup_grammar_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    let (mut over_500, mut over_110, mut stale_filter, mut fmt_drift) = (0, 0, 0, 0);
    for rel in NEW_STAGE_FILES {
        let text = fs::read_to_string(root.join(rel))?;
        let lines: Vec<&str> = text.lines().collect();
        over_500 += usize::from(lines.len() > 500);
        for (idx, line) in lines.iter().enumerate() {
            over_110 += usize::from(line.chars().count() > 110);
            stale_filter += usize::from(line.contains(".filter("));
            assert!(
                !line.to_ascii_lowercase().contains(concat!("zed", "lang"))
                    && !line.contains(concat!("/", "home", "/")),
                "{rel}:{}",
                idx + 1
            );
        }
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        fmt_drift += usize::from(canon.formatted != text);
    }
    assert_eq!((over_500, over_110, stale_filter, fmt_drift), (0, 0, 0, 0));
    Ok(())
}

#[test]
fn stage_spec_dedup_grammar_four_way_parity_and_stripped_elf() -> TestRes {
    let rust_src = "struct Hdr grammar { bytes(0x5a, 0x45) ver: u16 with endian(#big) len: u32 with at(8) with endian(#little) }";
    assert_eq!(
        stage_user_grammar_source(rust_src, StageLimits::default())?
            .rule_plans
            .len(),
        1
    );
    let low48 = (rust_static_param_mask(&[true, false, true]) & 0xffff_ffff_ffff) as i64;
    let tmp = TempSelfhostWorkspace::new("parity4way", &build_audit_driver_source(low48))?;
    let ws = compile_workspace_file(&tmp.entry, PackageConfig::default())?;
    assert!(!ws.has_errors(), "compile errors: {:?}", ws.diagnostics);
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    let want = "int:444444";
    let rep = verify_unit_differential("stage_new4_parity", &mut unit, &OracleConfig::default())?;
    assert_eq!(
        (
            &rep.kernel_canonical[..],
            &rep.jit_pre_pe_canonical[..],
            &rep.jit_post_pe_canonical[..],
            &rep.aot_canonical[..]
        ),
        (want, want, want, want)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_zero_heap(&ctx);
    let mut cfg = BuildConfig::new(temp_elf_path("stage_new4_parity"));
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty() && inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[stage_new4_4way] 4-way={want}, stripped_elf={} B (< 1 MB), live=0, poison=0",
        bytes.len()
    );
    Ok(())
}

#[test]
fn pmu_scaling_stage_fanout_gate_zero_alloc() -> TestRes {
    let (_tmp, unit, jit) = compile_driver_jit("pmu_fanout_zero", FANOUT_PMU_SRC)?;
    let bench_sym = unit
        .interner
        .get("bench_fanout_gate_zero_alloc")
        .ok_or("missing bench fn")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "stage_fanout_gate_zero_alloc",
        512,
        5,
        |n| n,
        |&n| {
            let res = jit.call_by_name_owned(bench_sym, &mut ctx, &[&OwnedWord::int(n as i64)]);
            assert!(res.is_ok(), "bench_fanout_gate_zero_alloc failed: {res:?}");
            if let Ok(out) = res {
                let acc = out.payload_bits();
                assert!(ctx.heap.release(out).is_ok());
                keep(&acc);
            }
        },
    )?;
    assert_zero_heap(&ctx);
    assert_scaling(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
    Ok(())
}

struct FreshPkg(RtContext, Option<OwnedWord>);
impl Drop for FreshPkg {
    fn drop(&mut self) {
        if let Some(w) = self.1.take() {
            assert!(self.0.heap.release(w).is_ok());
        }
        assert_zero_heap(&self.0);
    }
}

#[test]
fn pmu_scaling_stage_grammar_project_layout_linear_alloc() -> TestRes {
    let (_tmp, unit, jit) = compile_driver_jit("pmu_grammar_linear", GRAMMAR_PMU_SRC)?;
    let make_sym = unit
        .interner
        .get("bench_make_grammar_spec")
        .ok_or("missing make fn")?;
    let run_sym = unit
        .interner
        .get("bench_analyze_layout_only")
        .ok_or("missing run fn")?;
    let rep = check_scaling_fresh(
        "stage_grammar_project_layout_linear",
        256,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            ctx.heap.set_assert_unique_poison(true);
            let pkg = jit
                .call_by_name_owned(make_sym, &mut ctx, &[&OwnedWord::int(n as i64)])
                .unwrap_or_else(|e| unreachable!("{e:?}"));
            FreshPkg(ctx, Some(pkg))
        },
        |mut g| {
            let pkg = g.1.as_ref().unwrap_or_else(|| unreachable!());
            let out = jit
                .call_by_name_owned(run_sym, &mut g.0, &[pkg])
                .unwrap_or_else(|e| unreachable!("{e:?}"));
            let cnt = out.payload_bits();
            assert!(g.0.heap.release(out).is_ok());
            (black_box(cnt), g)
        },
    )?;
    assert_scaling(&rep, BytesExpectation::MustAllocate, PREFERRED_RATIO, 9.5);
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
        "stage_new4_neg_ctrl_quadratic_work",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let alloc_rep = check_scaling_allocating(
        "stage_new4_neg_alloc",
        128,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
