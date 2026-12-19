//! Pure-Zed parity, 4-way differential & Core-0 Hardware-PMU audit for Bug #20
//! (`const_map_lower` dead `BiMap.inv` elimination, `has_const_cond_gamma`-gated
//! `fold_gamma_constants`, `ElseHandle` `skip(1)` handler param offset, and
//! dead-capture detachment through `Gamma` / `ElseHandle`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::slice::from_ref;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_unit_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::lower_const_maps;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type VRes = Result<ValueId, Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let d = std::env::temp_dir().join(format!(
            "zed_b20_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d)?;
        Ok(Self(fs::canonicalize(&d)?))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn copy_zed(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for e in fs::read_dir(src)? {
        let p = e?.path();
        let d = dst.join(p.file_name().ok_or("missing name")?);
        if p.is_dir() {
            copy_zed(&p, &d)?;
        } else if p.extension().and_then(|x| x.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_selfhost(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDir::new(tag)?;
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n",
    )?;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
    for lib in [
        "hash", "num", "span", "ds", "intern", "zir", "verify", "opt",
    ] {
        copy_zed(&root.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn jit_one(
    tag: &str,
    src: &str,
    name: &str,
    level: MiddleEndLevel,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let cfg = CompileConfig::at(level);
    let unit = compile_source_with_mode(tag, src, cfg, SyntaxMode::DotAssign)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: unit.atoms,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing `{name}`"))?;
    let fid = jit
        .func_by_name(sym)
        .ok_or_else(|| format!("compiled missing `{name}`"))?;
    Ok((jit, fid))
}

fn call_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
    let out = jit.call_func_owned(fid, ctx, &[&OwnedWord::int(black_box(n))]);
    assert!(out.is_ok(), "JIT call failed: {out:?}");
    let val = out.map_or(0, |w| {
        let v = w
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(w);
        v
    });
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    val
}

fn assert_pmu(r: &ScalingReport, b: BytesExpectation, mw: f64, mb: f64) -> TestRes {
    eprintln!(
        "[PMU] {} ({:?}): work={:.2}x bytes={:?}",
        r.name, r.metric, r.work_ratio, r.bytes_ratio
    );
    assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        r.work_ratio <= mw,
        "{}: work {:.2}x > {mw:.2}x",
        r.name,
        r.work_ratio
    );
    r.assert_bytes(b)?;
    if let BytesExpectation::MustAllocate = b {
        assert!(r.bytes_ratio.ok_or("missing bytes_ratio")? <= mb);
    }
    Ok(())
}
fn ps(fact: &EdgeFact) -> ParamSpec {
    ParamSpec::new(fact.clone())
}
fn ci(b: &mut ModuleBuilder, r: RegionId, n: i64) -> VRes {
    Ok(b.emit_const(
        r,
        ConstVal::Int(Int::from(n)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?
    .1)
}
fn cis(b: &mut ModuleBuilder, r: RegionId, ns: &[i64]) -> Result<Vec<ValueId>, Box<dyn Error>> {
    ns.iter().map(|&n| ci(b, r, n)).collect()
}
fn ep(b: &mut ModuleBuilder, r: RegionId, op: PrimOp, a: &[ValueId], f: &EdgeFact) -> VRes {
    Ok(b.emit_prim(r, op, a, f.clone(), Span::synthetic())?.1)
}

fn eval_rust(mut m: ZirModule, it: &Interner, eh: Option<RegionId>) -> Result<i64, Box<dyn Error>> {
    let r = lower_const_maps(&mut m, it)?;
    let (mut mk, mut iv) = (0usize, 0usize);
    for reg in m.regions.values() {
        for &nid in &reg.nodes {
            match m.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Prim(PrimOp::MapMake)) => mk += 1,
                Some(NodeKind::Prim(PrimOp::MapInverse)) => iv += 1,
                _ => {}
            }
        }
    }
    let hp = eh
        .and_then(|id| m.regions.get(id))
        .map_or(0, |r| r.params.len());
    Ok((r.const_ops_folded as i64) * 100_000
        + (r.dynamic_ops_lowered as i64) * 10_000
        + (r.dead_maps_eliminated as i64) * 1_000
        + (mk as i64) * 100
        + (iv as i64) * 10
        + (hp as i64))
}

fn run_rust_bug20_cases() -> Result<[i64; 3], Box<dyn Error>> {
    let mut it = Interner::new();
    let (nf, ms, sp) = (it.intern("notFound"), it.intern("main"), Span::synthetic());
    let (fi, fb, fu) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::unknown(),
    );

    // Case A: IsAnyAtom(MapInverse(MapMake)) + Gamma(cond, [inv, k], then=[inv], else=[MapGet])
    let mut b = ModuleBuilder::new();
    let (_, body, p) = b.begin_function(ms, &[ps(&fi)], true, sp)?;
    let vs = cis(&mut b, body, &[0, 10, 1, 20])?;
    let m = ep(&mut b, body, PrimOp::MapMake, &vs, &fu)?;
    let inv = ep(&mut b, body, PrimOp::MapInverse, &[m], &fu)?;
    let cond = ep(&mut b, body, PrimOp::IsAnyAtom, &[inv], &fb)?;
    let (re, pe) = b.create_region(RegionKind::GammaBranch, &[ps(&fu), ps(&fi)])?;
    let got = ep(&mut b, re, PrimOp::MapGet, &[pe[0], pe[1]], &fu)?;
    b.set_region_results(re, &[got])?;
    let (rt, pt) = b.create_region(RegionKind::GammaBranch, &[ps(&fu), ps(&fi)])?;
    b.set_region_results(rt, &[pt[0]])?;
    let (_, go) = b.emit_gamma(body, cond, &[inv, p[0]], &[re, rt], from_ref(&fu), sp)?;
    b.set_region_results(body, &go)?;
    let ca = eval_rust(b.finish(), &it, None)?;

    // Case B: ElseHandle(inputs=[m], body=[MapGet(m, 0)], arm=#notFound -> handler(err, cap_m))
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(ms, &[], true, sp)?;
    let vs = cis(&mut b, body, &[0, 10, 1, 20])?;
    let m = ep(&mut b, body, PrimOp::MapMake, &vs, &fu)?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ps(&fu)])?;
    let gk = ci(&mut b, eb, 0)?;
    let got = ep(&mut b, eb, PrimOp::MapGet, &[ebp[0], gk], &fi)?;
    b.set_region_results(eb, &[got])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ps(&fu), ps(&fu)])?;
    let c99 = ci(&mut b, eh, 99)?;
    b.set_region_results(eh, &[c99])?;
    let arm = [ElseArm {
        atom: nf,
        handler: eh,
    }];
    let (_, eo) = b.emit_else_handle(body, eb, &arm, None, &[m], from_ref(&fi), sp)?;
    b.set_region_results(body, &eo)?;
    let cb = eval_rust(b.finish(), &it, Some(eh))?;

    // Case C: Nested Gamma(false, [m], then=[Gamma(true, [m], ...)], else=[42]), 0 map ops
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(ms, &[], true, sp)?;
    let vs = cis(&mut b, body, &[0, 10])?;
    let m = ep(&mut b, body, PrimOp::MapMake, &vs, &fu)?;
    let cf = b.emit_const(body, ConstVal::Bool(false), fb.clone(), sp)?.1;
    let (ce, _) = b.create_region(RegionKind::GammaBranch, &[ps(&fu)])?;
    let c42 = ci(&mut b, ce, 42)?;
    b.set_region_results(ce, &[c42])?;
    let (ct, ctp) = b.create_region(RegionKind::GammaBranch, &[ps(&fu)])?;
    let ctrue = b.emit_const(ct, ConstVal::Bool(true), fb, sp)?.1;
    let (ie, _) = b.create_region(RegionKind::GammaBranch, &[ps(&fu)])?;
    let c0 = ci(&mut b, ie, 0)?;
    b.set_region_results(ie, &[c0])?;
    let (it_r, itp) = b.create_region(RegionKind::GammaBranch, &[ps(&fu)])?;
    b.set_region_results(it_r, &[itp[0]])?;
    let (_, io) = b.emit_gamma(ct, ctrue, &[ctp[0]], &[ie, it_r], from_ref(&fu), sp)?;
    b.set_region_results(ct, &io)?;
    let (_, cgo) = b.emit_gamma(body, cf, &[m], &[ce, ct], &[fu], sp)?;
    b.set_region_results(body, &cgo)?;
    let cc = eval_rust(b.finish(), &it, None)?;

    assert_eq!((ca % 1_000, cb % 1_000, cc % 1_000), (0, 2, 0));
    Ok([ca, cb, cc])
}

const SELFHOST_BUG20_PARITY_SRC: &str = r#"
import intern.interner.{sym_id}; import opt.const_map_lower.{ConstMapEntry, dedup_const_map_entries, lower_const_maps};
import span.types.{span_synthetic};
import zir.builder.{ModuleBuilder, ParamSpec, builder_begin_function, builder_create_region, builder_finish, builder_new, builder_set_region_results, param_spec_new};
import zir.builder_emit.{builder_emit_const, builder_emit_else_handle, builder_emit_gamma, builder_emit_prim};
import zir.facts.{EdgeFact, edge_fact_typed, edge_fact_unknown}; import zir.hash.util.{default_node, default_region};
import zir.ir.{RegionKind, ZirModule}; import zir.ir_ops.{ElseArm, PrimOp};
ci(b: ModuleBuilder, r: int, n: int) -> (ModuleBuilder, int) = match builder_emit_const(b, r, #int(n), edge_fact_typed(#int), span_synthetic()) { #err(_) -> (b, 0), (b1, _, v) -> (b1, v) };
cb(b: ModuleBuilder, r: int, v: bool) -> (ModuleBuilder, int) = match builder_emit_const(b, r, #bool(v), edge_fact_typed(#bool), span_synthetic()) { #err(_) -> (b, 0), (b1, _, x) -> (b1, x) };
ep(b: ModuleBuilder, r: int, op: PrimOp, a: [int], f: EdgeFact) -> (ModuleBuilder, int) = match builder_emit_prim(b, r, op, a, f, span_synthetic()) { #err(_) -> (b, 0), (b1, _, v) -> (b1, v) };
mk_fn(b: ModuleBuilder, ps: [ParamSpec]) -> (ModuleBuilder, int, [int]) = match builder_begin_function(b, sym_id(1), ps, true, span_synthetic()) { #err(_) -> (b, 0, []), (b1, _, r, p) -> (b1, r, p) };
mk_reg(b: ModuleBuilder, k: RegionKind, ps: [ParamSpec]) -> (ModuleBuilder, int, [int]) = match builder_create_region(b, k, ps) { #err(_) -> (b, 0, []), ok -> ok };
mk_gam(b: ModuleBuilder, r: int, c: int, f: [int], bs: [int], of: [EdgeFact]) -> (ModuleBuilder, [int]) = match builder_emit_gamma(b, r, c, f, bs, of, span_synthetic()) { #err(_) -> (b, []), (b1, _, o) -> (b1, o) };
sr(b: ModuleBuilder, r: int, vs: [int]) -> ModuleBuilder = builder_set_region_results(b, r, vs) else _ -> b;
at(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> 0;
pack_out(m: ZirModule, f: int, l: int, d: int, hp: int) -> int {
  cnt = loop ri {
    initial .mk = 0; initial .iv = 0; while ri < m.regions.len;
    reg = m.regions[ri] else #outOfBounds -> default_region();
    sub = loop ni {
      initial .smk = 0; initial .siv = 0; while ni < reg.nodes.len;
      nd = m.nodes[reg.nodes[ni] else #outOfBounds -> -1] else #outOfBounds -> default_node();
      smk' = smk + match nd.kind { #prim(#mapMake) -> 1, _ -> 0 }; siv' = siv + match nd.kind { #prim(#mapInverse) -> 1, _ -> 0 };
    };
    mk' = mk + sub.smk; iv' = iv + sub.siv;
  };
  f * 100000 + l * 10000 + d * 1000 + cnt.mk * 100 + cnt.iv * 10 + hp
}
run_case_a() -> int {
  fi = edge_fact_typed(#int); fb = edge_fact_typed(#bool); fu = edge_fact_unknown(); (b0, body, p) = mk_fn(builder_new(), [param_spec_new(fi)]);
  (b1, k0) = ci(b0, body, 0); (b2, v10) = ci(b1, body, 10); (b3, k1) = ci(b2, body, 1); (b4, v20) = ci(b3, body, 20);
  (b5, m) = ep(b4, body, #mapMake, [k0, v10, k1, v20], fu); (b6, inv) = ep(b5, body, #mapInverse, [m], fu); (b7, is_a) = ep(b6, body, #isAnyAtom, [inv], fb);
  (b8, re, pe) = mk_reg(b7, #gammaBranch, [param_spec_new(fu), param_spec_new(fi)]); (b9, got) = ep(b8, re, #mapGet, [at(pe, 0), at(pe, 1)], fu); b10 = sr(b9, re, [got]);
  (b11, rt, pt) = mk_reg(b10, #gammaBranch, [param_spec_new(fu), param_spec_new(fi)]); b12 = sr(b11, rt, [at(pt, 0)]);
  (b13, go) = mk_gam(b12, body, is_a, [inv, at(p, 0)], [re, rt], [fu]);
  match lower_const_maps(builder_finish(sr(b13, body, go)), 0) { #err(_) -> -1, #ok(o) -> pack_out(o.module, o.report.const_ops_folded, o.report.dynamic_ops_lowered, o.report.dead_maps_eliminated, 0) }
}
run_case_b() -> int {
  fi = edge_fact_typed(#int); fu = edge_fact_unknown(); (b0, body, _) = mk_fn(builder_new(), []);
  (b1, k0) = ci(b0, body, 0); (b2, v10) = ci(b1, body, 10); (b3, k1) = ci(b2, body, 1); (b4, v20) = ci(b3, body, 20);
  (b5, m) = ep(b4, body, #mapMake, [k0, v10, k1, v20], fu); (b6, eb, ebp) = mk_reg(b5, #elseBody, [param_spec_new(fu)]); (b7, gk) = ci(b6, eb, 0);
  (b8, got) = ep(b7, eb, #mapGet, [at(ebp, 0), gk], fi); b9 = sr(b8, eb, [got]); (b10, eh, _) = mk_reg(b9, #elseHandler, [param_spec_new(fu), param_spec_new(fu)]);
  (b11, c99) = ci(b10, eh, 99); b12 = sr(b11, eh, [c99]);
  (b13, _, eo) = match builder_emit_else_handle(b12, body, eb, [ElseArm(atom: sym_id(0), handler: eh)], #none, [m], [fi], span_synthetic()) { #err(_) -> (b12, 0, []), ok -> ok };
  match lower_const_maps(builder_finish(sr(b13, body, eo)), 0) { #err(_) -> -1, #ok(o) -> pack_out(o.module, o.report.const_ops_folded, o.report.dynamic_ops_lowered, o.report.dead_maps_eliminated, (o.module.regions[eh] else #outOfBounds -> default_region()).params.len) }
}
run_case_c() -> int {
  fu = edge_fact_unknown(); (b0, body, _) = mk_fn(builder_new(), []);
  (b1, k0) = ci(b0, body, 0); (b2, v10) = ci(b1, body, 10); (b3, m) = ep(b2, body, #mapMake, [k0, v10], fu);
  (b4, cf) = cb(b3, body, false); (b5, re, _) = mk_reg(b4, #gammaBranch, [param_spec_new(fu)]); (b6, c42) = ci(b5, re, 42); b7 = sr(b6, re, [c42]);
  (b8, rt, ptp) = mk_reg(b7, #gammaBranch, [param_spec_new(fu)]); (b9, ct) = cb(b8, rt, true);
  (b10, ie, _) = mk_reg(b9, #gammaBranch, [param_spec_new(fu)]); (b11, c0) = ci(b10, ie, 0); b12 = sr(b11, ie, [c0]);
  (b13, it, itp) = mk_reg(b12, #gammaBranch, [param_spec_new(fu)]); b14 = sr(b13, it, [at(itp, 0)]);
  (b15, io) = mk_gam(b14, rt, ct, [at(ptp, 0)], [ie, it], [fu]); b16 = sr(b15, rt, io); (b17, go) = mk_gam(b16, body, cf, [m], [re, rt], [fu]);
  match lower_const_maps(builder_finish(sr(b17, body, go)), 0) { #err(_) -> -1, #ok(o) -> pack_out(o.module, o.report.const_ops_folded, o.report.dynamic_ops_lowered, o.report.dead_maps_eliminated, 0) }
}
bench_selfhost_const_map_linear(n: int) -> int {
  raw: [ConstMapEntry] = for i in 0..<n { ConstMapEntry(key: #int(i), val_cid: i + 1) };
  dedup_const_map_entries(raw).len
}
run_case(w: int) -> int = if w == 0 then run_case_a() else if w == 1 then run_case_b() else run_case_c();
main() -> int = run_case_a() + run_case_b() + run_case_c();
"#;

const BIMAP_ZERO_ALLOC_SRC: &str = r#"
local TAG_BIMAP = { #t0 <-> 0, #t1 <-> 1, #t2 <-> 2, #t3 <-> 3, #t4 <-> 4, #t5 <-> 5, #t6 <-> 6, #t7 <-> 7 };
bench_bimap_dead_map_dispatch(n: int) -> int = loop i {
  initial .acc = 0; while i < n; code = i mod 8;
  tag = TAG_BIMAP.inv[code];
  back = TAG_BIMAP[tag];
  has = if TAG_BIMAP.inv.contains(code) then 1 else 0;
  acc' = acc + back + has;
}.acc;
main() -> int = bench_bimap_dead_map_dispatch(8);
"#;

#[test]
fn bug20_rust_vs_selfhost_exact_parity() -> TestRes {
    let rust = run_rust_bug20_cases()?;
    let linked = link_selfhost("bug20_parity", SELFHOST_BUG20_PARITY_SRC)?;
    let (jit, fid) = jit_one("bug20_parity", &linked, "run_case", MiddleEndLevel::Off)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let selfhost = [0, 1, 2].map(|w| call_i64(&jit, fid, &mut ctx, w));
    assert_eq!(selfhost, rust, "Bug #20 Rust vs selfhost parity mismatch");
    eprintln!("[bug20_parity] Rust == Selfhost exact match: {rust:?}");
    Ok(())
}

#[test]
fn bug20_4way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let ccfg = CompileConfig::at(MiddleEndLevel::Release);
    let mut u_bm =
        compile_source_with_mode("b20_bm", BIMAP_ZERO_ALLOC_SRC, ccfg, SyntaxMode::DotAssign)?;
    let rep = verify_unit_differential("b20_bm", &mut u_bm, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, "int:36");
    assert_eq!(rep.jit_pre_pe_canonical, "int:36");
    assert_eq!(rep.jit_post_pe_canonical, "int:36");
    assert_eq!(rep.aot_canonical, "int:36");
    let tmp = TempDir::new("elf")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("b20_bm"));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&u_bm, &bcfg)?.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty());

    let sh4 = concat!(
        "import opt.const_map_lower_key.{ZirConstMapEntry, zir_const_key_eq, zir_find_key_index};\n",
        "main() -> int {\n",
        "  es = [ZirConstMapEntry(key: #int(10), key_cid: 0, val_cid: 1), ZirConstMapEntry(key: #int(20), key_cid: 2, val_cid: 3)];\n",
        "  ok = if zir_const_key_eq(#int(10), #int(10)) then 10 else 0;\n",
        "  ok + zir_find_key_index(es, #int(20))\n}\n",
    );
    let linked = link_selfhost("b20_sh", sh4)?;
    let mut u_sh = compile_source_with_mode(
        "b20_sh",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let srep = verify_unit_differential("b20_sh", &mut u_sh, &OracleConfig::default())?;
    assert_eq!(
        [
            &srep.kernel_canonical,
            &srep.jit_pre_pe_canonical,
            &srep.jit_post_pe_canonical,
            &srep.aot_canonical
        ],
        ["int:11"; 4]
    );
    assert!(srep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    eprintln!(
        "[4way+elf] bimap={} ({} B) selfhost={} ({} B)",
        rep.aot_canonical, audit.total_bytes, srep.aot_canonical, srep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn bug20_pmu_zero_alloc_and_linear_scaling_with_negative_controls() -> TestRes {
    let (j_bm, f_bm) = jit_one(
        "b20_bm_pmu",
        BIMAP_ZERO_ALLOC_SRC,
        "bench_bimap_dead_map_dispatch",
        MiddleEndLevel::Release,
    )?;
    let mk_ctx = |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)));
    let r0 = check_scaling("bug20_bimap_dead_map_dispatch", 512, 5, mk_ctx, |(n, c)| {
        let _ = call_i64(&j_bm, f_bm, &mut c.borrow_mut(), *n);
    })?;
    assert_pmu(
        &r0,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let linked = link_selfhost("b20_sh_pmu", SELFHOST_BUG20_PARITY_SRC)?;
    let (j_sh, f_sh) = jit_one(
        "b20_sh_pmu",
        &linked,
        "bench_selfhost_const_map_linear",
        MiddleEndLevel::Off,
    )?;
    let r1 = check_scaling_allocating(
        "bug20_selfhost_const_map_linear",
        256,
        3,
        mk_ctx,
        |(n, c)| {
            let _ = call_i64(&j_sh, f_sh, &mut c.borrow_mut(), *n);
        },
    )?;
    assert_pmu(
        &r1,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    let nq = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let a = (0..n).fold(0u64, |x, i| {
                (0..n).fold(x, |y, j| y.wrapping_add((i ^ j) as u64))
            });
            let _ = black_box(a);
        },
    );
    assert!(matches!(nq, Err(BenchError::WorkLimitExceeded { .. })));

    let ns = check_scaling(
        "neg_ctrl_sublinear_lcg",
        256,
        3,
        |n| n,
        |&_n| {
            let s = (0..64u64).fold(1u64, |a, i| {
                a.wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i | 1)
            });
            let _ = black_box(s);
        },
    )?;
    assert!(
        ns.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(r1.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r0.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
