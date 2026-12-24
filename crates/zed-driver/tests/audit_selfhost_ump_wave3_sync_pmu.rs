//! Wave 3 P0 UMP/RC/Dead-Slab/RegionArena selfhost sync audit (`zed/selfhost/{zir,verify,codegen,rt}/`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_unit_differential,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, RtError, RtHeap};
use zed_span::{FileId, Span};
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::memory_plan::classify::borrowed_slot_may_retain;
use zed_zir::{EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";
const LIBS_RT: &[&str] = &["hash", "num", "span", "ds", "intern", "rt"];
const LIBS_ZIR_VERIFY: &[&str] = &["hash", "num", "span", "ds", "intern", "zir", "verify"];
const LIBS_CODEGEN: &[&str] = &[
    "hash", "num", "span", "ds", "intern", "rt", "zir", "codegen",
];
const LIBS_CG_VERIFY: &[&str] = &[
    "hash", "num", "span", "ds", "intern", "rt", "zir", "verify", "codegen",
];
#[rustfmt::skip]
const OWNED_FILES: &[&str] = &[
    "zed/selfhost/zir/memory_plan_classify.zed", "zed/selfhost/codegen/ssa_ump_arena.zed",
    "zed/selfhost/codegen/ssa_ump_arena_plan.zed", "zed/selfhost/codegen/ssa_flat_mut.zed",
    "zed/selfhost/codegen/ssa_flat_map.zed", "zed/selfhost/codegen/ssa_flat_else.zed",
    "zed/selfhost/codegen/ssa_fast_loop_stack.zed", "zed/selfhost/codegen/ssa_fast_loop_2d.zed",
    "zed/selfhost/rt/rc_fast.zed", "zed/selfhost/rt/flat_slab.zed",
    "zed/selfhost/rt/heap_unique_drop.zed", "zed/selfhost/verify/memory_plan_arena_check.zed",
    "zed/selfhost/verify/memory_plan_check.zed",
];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_w3_{tag}_{}_{seq}", std::process::id()));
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

fn link_selfhost_entry(
    tag: &str,
    libs: &[&str],
    entry_src: &str,
) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in libs {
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
        let msg = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        return Err(msg.into());
    }
    Ok(link_workspace_to_source(&ws))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let mut unit = compile_source_with_mode(name, src, cfg, SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "compile errors for {name}");
    let rep = verify_unit_differential(name, &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, want, "{name}: kernel");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{name}: pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, want, "{name}: post-PE JIT");
    assert_eq!(rep.aot_canonical, want, "{name}: AOT");
    {
        let res = unit.residual().ok_or("missing residual")?;
        let main_sym = unit.interner.get("main").ok_or("missing main")?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        ctx.heap.set_assert_unique_poison(true);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0, "{name}: live_objects");
        assert_eq!(ctx.heap.unique_poison_trips(), 0, "{name}: poison_trips");
    }
    let tmp = TempDirGuard::new(name)?;
    let mut bcfg = BuildConfig::new(tmp.0.join(format!("{name}.elf")));
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let max_b = Some(MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, max_b)?;
    assert!(audit.debug_bytes == 0 && extract_elf_rpaths(&bytes) == Ok(Vec::new()));
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) {
    assert!(rep.assert_bytes(bytes).is_ok(), "{}: {rep:?}", rep.name);
    let lin = WorkExpectation::Linear { min_ratio: 4.0 };
    assert!(rep.assert_work(lin).is_ok(), "{}: {rep:?}", rep.name);
    assert!(
        rep.work_ratio <= max_w,
        "{}: {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_b, "{}: bytes {:.2}x", rep.name, br);
    }
}

#[test]
fn hygiene_wave3_sync_scope() -> TestRes {
    let (root, home_pat) = (repo_root(), concat!("/", "home/"));
    for rel in OWNED_FILES {
        let raw = fs::read_to_string(root.join(rel))?;
        let lines: Vec<&str> = raw.lines().collect();
        assert!(lines.len() <= 500, "{rel}: {} LOC > 500", lines.len());
        for (idx, l) in lines.iter().enumerate() {
            assert!(l.chars().count() <= 110, "{rel}:{} > 110 cols", idx + 1);
            assert!(!l.contains(".filter("), "{rel}:{} uses .filter(", idx + 1);
            assert!(!l.contains(home_pat), "{rel}:{} leaks home-dir", idx + 1);
        }
        let fmt = format_source_canonical_with_mode(FileId(0), &raw, SyntaxMode::DotAssign)?;
        assert_eq!(raw, fmt.formatted, "{rel}: CanonFmt drift");
    }
    Ok(())
}

fn check_rust_borrowed_atom_oracle() -> TestRes {
    use PrimOp as P;
    let (sp, mut it, mut mb) = (Span::synthetic(), Interner::new(), ModuleBuilder::new());
    let fx = it.intern("x");
    let (f_unk, f_rec, f_arr) = (
        EdgeFact::typed(ZirType::Unknown),
        EdgeFact::typed(ZirType::Record(vec![(fx, ZirType::Int)])),
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
    );
    let ps = [
        ParamSpec::new(f_unk.clone()),
        ParamSpec::new(f_rec.clone()),
        ParamSpec::new(f_arr.clone()),
    ];
    let (fid, r0, _) = mb.begin_function(it.intern("f"), &ps, true, sp)?;
    mb.set_entry(fid);
    let (_, v_atom) = mb.emit_load_param(r0, 0, f_unk, sp)?;
    let (_, v_rec) = mb.emit_load_param(r0, 1, f_rec, sp)?;
    let (_, v_arr) = mb.emit_load_param(r0, 2, f_arr, sp)?;
    let _ = mb.emit_return(r0, &[v_atom], sp)?;
    mb.set_region_results(r0, &[v_atom])?;
    let m = mb.finish();
    #[rustfmt::skip]
    let props = [
        P::ArrayLen, P::ArrayGet, P::TupleGet(0), P::RecordGet(fx), P::MapLen, P::MapGet,
        P::MapContains, P::SetLen, P::SetContains, P::BytesLen, P::BytesGet, P::StrLen,
        P::RangeLen, P::RangeContains, P::RangeGet, P::Lt, P::Le, P::Gt, P::Ge,
        P::AtomPayload, P::GrammarParseRecover,
    ];
    for op in props {
        let k = NodeKind::Prim(op);
        assert!(borrowed_slot_may_retain(&m, k, 0, &[v_atom], &[]));
        assert!(!borrowed_slot_may_retain(&m, k, 0, &[v_rec], &[]));
        assert!(!borrowed_slot_may_retain(&m, k, 0, &[v_arr], &[]));
    }
    for op in [P::Eq, P::Ne, P::AtomIs(fx), P::IsAnyAtom, P::AtomTag] {
        let k = NodeKind::Prim(op);
        assert!(!borrowed_slot_may_retain(&m, k, 0, &[v_atom], &[]));
    }
    Ok(())
}

#[test]
fn rust_vs_selfhost_p0_fix1_borrowed_atom_parity() -> TestRes {
    check_rust_borrowed_atom_oracle()?;
    let entry = r#"
import intern.interner.{sym_id};
import zir.facts.{ZirRecordField, edge_fact_typed};
import zir.ir.{Region, ValueDef, zir_module_new};
import zir.ir_ops.{PrimOp};
import zir.memory_plan_classify.{borrowed_slot_may_retain};
import verify.memory_plan_check.{verify_borrowed_atom_guard_sound};
main() -> int {
  fx = sym_id(1);
  m = zir_module_new() with {
    regions = [Region(kind: #function, params: [0, 1, 2], nodes: [], results: [])],
    values = [ValueDef(region: 0, origin: #regionParam(0, 0), name: #none),
      ValueDef(region: 0, origin: #regionParam(0, 1), name: #none),
      ValueDef(region: 0, origin: #regionParam(0, 2), name: #none)],
    edge_facts = [edge_fact_typed(#unknown),
      edge_fact_typed(#record([ZirRecordField(field: fx, ty: #int)])), edge_fact_typed(#array(#int))],
  };
  props: [PrimOp] = [#arrayLen, #arrayGet, #tupleGet(0), #recordGet(fx), #mapLen, #mapGet,
    #mapContains, #setLen, #setContains, #bytesLen, #bytesGet, #strLen, #rangeLen,
    #rangeContains, #rangeGet, #lt, #le, #gt, #ge, #atomPayload, #grammarParseRecover];
  ok1 = loop i {
    initial .ok = true; while i < props.len && ok;
    op = props[i] else #outOfBounds -> #arrayLen;
    ok' = borrowed_slot_may_retain(m, #prim(op), 0, [0], [])
      && !borrowed_slot_may_retain(m, #prim(op), 0, [1], [])
      && !borrowed_slot_may_retain(m, #prim(op), 0, [2], []);
  }.ok;
  non_props: [PrimOp] = [#eq, #ne, #atomIs(fx), #isAnyAtom, #atomTag];
  ok2 = loop i {
    initial .ok = true; while i < non_props.len && ok;
    op = non_props[i] else #outOfBounds -> #eq;
    ok' = !borrowed_slot_may_retain(m, #prim(op), 0, [0], []);
  }.ok;
  g_ok = !verify_borrowed_atom_guard_sound(true, false, true)
    && verify_borrowed_atom_guard_sound(true, true, true)
    && verify_borrowed_atom_guard_sound(false, false, true);
  if ok1 && ok2 && g_ok then 0 else 1
}
"#;
    let src = link_selfhost_entry("fix1_atom", LIBS_ZIR_VERIFY, entry)?;
    audit_4way_and_stripped_elf("fix1_borrowed_atom", &src, "int:0")
}

#[test]
fn rust_vs_selfhost_p0_fix2_fix3_rc_ceiling_and_stack_hdr_4way_parity() -> TestRes {
    let entry = r#"
import codegen.ssa_fast_loop_2d.{Scratch2dHeaderStore, plan_2d_stack_scratch_header_init, scratch_2d_header_covers_all_24_bytes};
import codegen.ssa_fast_loop_stack.{StackHeaderStore, plan_stack_1d_header_init, plan_stack_empty_array_header_init, stack_header_covers_all_24_bytes};
import codegen.ssa_flat_else.{gamma_short_circuit_order_sound, plan_gamma_short_circuit_steps};
import codegen.ssa_flat_map.{flat_map_rc_inline_limit};
import codegen.ssa_flat_mut.{non_atomic_rc_limit, rc_qualifies_inline_fast};
main() -> int {
  lim = 4611686018427387902;
  fix2_ok = non_atomic_rc_limit() == lim && flat_map_rc_inline_limit() == lim
    && rc_qualifies_inline_fast(lim, true) && !rc_qualifies_inline_fast(lim + 1, true)
    && rc_qualifies_inline_fast(lim + 1, false) && !rc_qualifies_inline_fast(lim + 2, false)
    && gamma_short_circuit_order_sound(plan_gamma_short_circuit_steps([0, 1], true))
    && !gamma_short_circuit_order_sound([#dropAbortedInputs, #incWord(0), #jumpMerge]);
  fix3_ok = stack_header_covers_all_24_bytes(plan_stack_empty_array_header_init())
    && stack_header_covers_all_24_bytes(plan_stack_1d_header_init(17, 16))
    && !stack_header_covers_all_24_bytes([StackHeaderStore(offset: 0, width_bytes: 8, value: 1), StackHeaderStore(offset: 8, width_bytes: 1, value: 1)])
    && scratch_2d_header_covers_all_24_bytes(plan_2d_stack_scratch_header_init(17))
    && !scratch_2d_header_covers_all_24_bytes([Scratch2dHeaderStore(offset: 0, width_bytes: 8, value: 1), Scratch2dHeaderStore(offset: 8, width_bytes: 1, value: 17)]);
  if fix2_ok && fix3_ok then 0 else 1
}
"#;
    let src = link_selfhost_entry("fix23_cg", LIBS_CODEGEN, entry)?;
    audit_4way_and_stripped_elf("fix23_rc_stack_hdr", &src, "int:0")
}

#[test]
fn rust_vs_selfhost_p0_fix5_ump_arena_escape_and_demote_4way_parity() -> TestRes {
    let entry = r#"
import codegen.abi_map.{ValRepr};
import codegen.ssa_ump_arena.{arena_lower_state_build};
import codegen.ssa_ump_arena_plan.{arena_demote_stack_local_for_arena, arena_lower_state_build_certified};
import intern.interner.{sym_id};
import span.types.{span_synthetic};
import verify.memory_plan_arena_check.{value_in_region_results, verify_region_arena_placements};
import zir.facts.{IntInterval, domain_summary_from_interval, edge_fact_typed, edge_fact_with_domain};
import zir.ir.{FuncDef, Node, Region, ValueDef, zir_module_new};
import zir.ir_ops.{IdSpan};
import zir.memory_plan.{StaticMemoryPlan, StaticMemoryPlanStats};
import zir.memory_plan_arena.{ArenaComponent, RegionArenaPlan};
import zir.rc_model.{module_rc_plan_empty};
main() -> int {
  i64_ef = edge_fact_with_domain(edge_fact_typed(#int), domain_summary_from_interval(IntInterval(lo: #some(0), hi: #some(100))));
  zir = zir_module_new() with {
    funcs = [FuncDef(name: sym_id(1), body: 0, exported: true, span: span_synthetic())],
    regions = [Region(kind: #function, params: [], nodes: [0, 1, 2], results: [2])],
    nodes = [Node(region: 0, kind: #constVal(0), inputs: IdSpan(start: 0, len: 0), outputs: IdSpan(start: 0, len: 1)),
      Node(region: 0, kind: #prim(#arrayMake), inputs: IdSpan(start: 0, len: 1), outputs: IdSpan(start: 1, len: 1)),
      Node(region: 0, kind: #prim(#arrayLen), inputs: IdSpan(start: 1, len: 1), outputs: IdSpan(start: 2, len: 1))],
    value_pool = [0, 1, 2],
    values = [ValueDef(region: 0, origin: #nodeOutput(0, 0), name: #none),
      ValueDef(region: 0, origin: #nodeOutput(1, 0), name: #none),
      ValueDef(region: 0, origin: #nodeOutput(2, 0), name: #none)],
    edge_facts = [i64_ef, edge_fact_typed(#array(#int)), i64_ef],
  };
  stats = StaticMemoryPlanStats(unique_values: 0, known_shared_values: 0, borrowed_values: 0, stack_local_values: 1,
    elided_cow_checks: 0, unconditional_reuses: 0, unconditional_dismantles: 0, unique_drops: 0, shared_drops: 0);
  mp_sl = StaticMemoryPlan(value_card: [#scalar, #unique, #scalar], value_placement: [#register, #stackLocal(0), #register],
    node_elisions: [], region_elisions: [], func_return_cards: [], func_param_seeds: [], stats:);
  mp_demoted = arena_demote_stack_local_for_arena(zir, mp_sl);
  demote_ok = match mp_demoted.value_placement[1] { #heap -> true, _ -> false };
  mp_arena = mp_demoted with { value_placement = [#register, #regionArena(0), #register] };
  ap = RegionArenaPlan(components: [ArenaComponent(enclosing_region: 0, values: [1])], promoted_values: 1);
  reprs: [ValRepr] = [#unboxedI64, #boxedWord, #unboxedI64];
  (st_ok, _) = arena_lower_state_build_certified(zir, module_rc_plan_empty(), mp_arena, ap, reprs, Set(), Set(), Set());
  zir_esc = zir with { regions = [Region(kind: #function, params: [], nodes: [0, 1, 2], results: [1])] };
  st_esc = arena_lower_state_build(zir_esc, module_rc_plan_empty(), mp_arena, ap, reprs, Set(), Set(), Set());
  v_esc = match verify_region_arena_placements(zir_esc, module_rc_plan_empty(), mp_arena) { #err(_) -> true, #ok(_) -> false };
  if demote_ok && st_ok.comps.len == 1 && st_esc.comps.len == 0 && v_esc && value_in_region_results(zir_esc, 0, 1) then 0 else 1
}
"#;
    let src = link_selfhost_entry("fix5_arena", LIBS_CG_VERIFY, entry)?;
    audit_4way_and_stripped_elf("fix5_ump_arena", &src, "int:0")
}

#[test]
fn rust_vs_selfhost_p0_fix4_dead_slab_and_poison_oracle_4way_parity() -> TestRes {
    let mut heap = RtHeap::new();
    heap.set_assert_unique_poison(true);
    let w = heap.alloc_flat_i64(&[1, 2, 3, 4], 4)?;
    heap.drop_unique_inner(w)?;
    for res in [
        heap.assert_unique_inner(w).map(|_| ()),
        heap.drop_unique_inner(w),
        heap.drop_unique_inner(w),
    ] {
        assert!(matches!(res, Err(RtError::RefCount { .. })));
    }
    assert_eq!(heap.unique_poison_trips(), 3);
    let entry = r#"
import rt.flat_slab.{flat_slab_new, flat_slab_pooled_len};
import rt.flat_vec.{heap_alloc_flat_i64};
import rt.heap.{heap_new};
import rt.heap_unique_drop.{check_zero_leaks, dec_rc_checked, drop_unique_inner, inc_rc_checked, unique_drop_state_new, unique_poison_trips};
import rt.rc_fast.{dead_slab_flag, dead_slab_link_bit, dead_slab_none_raw, fast_rc_ceil};
import rt.word.{word_unit};
main() -> int {
  consts_ok = dead_slab_flag() == 8192 && dead_slab_link_bit() == 4611686018427387904
    && dead_slab_none_raw() == 4611686018427387908 && fast_rc_ceil() == 4611686018427387904;
  (h1, w) = match heap_alloc_flat_i64(heap_new(), [1, 2, 3, 4], 4) { #rtErr(_) -> (heap_new(), word_unit()), p -> p };
  st0 = unique_drop_state_new(h1, true);
  (st1, sl1, r_free) = dec_rc_checked(st0, flat_slab_new(), w);
  free_ok = match r_free { #ok -> true, _ -> false } && flat_slab_pooled_len(sl1) == 1;
  (st2, r_inc) = inc_rc_checked(st1, w);
  (st3, sl2, r_dec) = dec_rc_checked(st2, sl1, w);
  (st4, _sl3, r_uniq) = drop_unique_inner(st3, sl2, w);
  uaf_ok = match r_inc { #rtErr(_) -> true, _ -> false } && match r_dec { #rtErr(_) -> true, _ -> false }
    && match r_uniq { #rtErr(_) -> true, _ -> false } && unique_poison_trips(st4) == 3;
  leak_fail = match check_zero_leaks(st4) { #rtErr(_) -> true, #ok -> false };
  clean_ok = match check_zero_leaks(st1) { #ok -> true, #rtErr(_) -> false };
  if consts_ok && free_ok && uaf_ok && leak_fail && clean_ok then 0 else 1
}
"#;
    let src = link_selfhost_entry("fix4_rt", LIBS_RT, entry)?;
    audit_4way_and_stripped_elf("fix4_dead_slab_poison", &src, "int:0")
}

#[test]
fn pmu_scaling_1x_to_8x_flat_slab_bit62_cycle() -> TestRes {
    let entry = r#"
import rt.flat_slab.{flat_slab_drain_dealloc, flat_slab_new, flat_slab_pop_recycled, flat_slab_try_recycle};
import rt.flat_vec.{heap_alloc_flat_i64};
import rt.heap.{heap_new};
import rt.heap_tags.{header_size, obj_tag_flat_i64};
import rt.iter_drop_raw.{intrusive_queue_new};
import rt.word.{word_heap_addr, word_unit};
bench_slab_cycle(n: int) -> int {
  sz4 = header_size() + 4 * 8;
  (h0, w0) = match heap_alloc_flat_i64(heap_new(), [1, 2, 3, 4], 4) { #rtErr(_) -> (heap_new(), word_unit()), p -> p };
  addr = word_heap_addr(w0) else #none -> 0;
  res = loop i {
    initial .h = h0; initial .sl = flat_slab_new(); initial .acc = 0; while i < n;
    (h1, sl1, _) = flat_slab_try_recycle(h, sl, addr, obj_tag_flat_i64(), sz4);
    (pop_a, sl2, _) = flat_slab_pop_recycled(h1, sl1, obj_tag_flat_i64(), 4, intrusive_queue_new());
    h' = h1; sl' = sl2; acc' = acc + pop_a;
  };
  (_h_end, _sl_end) = flat_slab_drain_dealloc(res.h, res.sl);
  res.acc
}
main() -> int = bench_slab_cycle(8);
"#;
    let src = link_selfhost_entry("pmu_slab", LIBS_RT, entry)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode("pmu_slab", &src, cfg, SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let bench_sym = unit.interner.get("bench_slab_cycle").ok_or("missing fn")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let ctx_cell = RefCell::new({
        let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
        c.heap.set_assert_unique_poison(true);
        c
    });
    let rep = check_scaling_allocating(
        "wave3_flat_slab_bit62_cycle",
        32,
        3,
        |n| n,
        |&n| {
            let mut ctx = ctx_cell.borrow_mut();
            let arg = OwnedWord::int(n as i64);
            let call_res = jit.call_by_name_owned(bench_sym, &mut ctx, &[&arg]);
            assert!(call_res.is_ok(), "jit failed");
            let v = call_res.map_or(0, |out| {
                let n_out = out.as_int().unwrap_or(0);
                let _ = ctx.heap.release(out);
                n_out
            });
            assert_eq!(ctx.heap.unique_poison_trips(), 0);
            black_box(v)
        },
    )?;
    assert_scaling(
        &rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let q = check_scaling(
        "neg_ctrl_quad",
        32,
        3,
        |n| n,
        |&n| {
            let mut a = 0u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add((i * j) as u64);
                }
            }
            black_box(a)
        },
    );
    assert!(matches!(q, Err(BenchError::WorkLimitExceeded { .. })));
    let r1 = check_scaling(
        "neg_ctrl_alloc",
        32,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        r1.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let r2 = check_scaling(
        "neg_ctrl_zero",
        32,
        3,
        |n| n,
        |&n| black_box((0..n as u64).fold(0, u64::wrapping_add)),
    )?;
    assert!(matches!(
        r2.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
