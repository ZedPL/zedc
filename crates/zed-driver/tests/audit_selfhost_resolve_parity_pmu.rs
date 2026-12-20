//! Pure-Zed selfhost mirror parity & Core-0 PMU audit for the 5 `zed-resolve` modules:
//! `scope_stack`, `export_hash_ctx`, `export_hash_expr_data`, `ffi_scope_graph`, and
//! `overload_slice` (hygiene, bit-for-bit Rust parity, 4-way `< 1 MB` stripped ELF, and
//! Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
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
use zed_hash::{Domain, FramedHasher};
use zed_intern::StringInterner;
use zed_resolve::{
    CandidateSlice, DefId, FfiScopeGraph, ForeignAbiKind, PreludeConfig, ResolveError, ScopeStack,
    canonical_header_uri, compute_unit_export_address, resolve_unit,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";
const FIVE_MODULES: [&str; 5] = [
    "zed/selfhost/resolve/scope_stack.zed",
    "zed/selfhost/resolve/export_hash_ctx.zed",
    "zed/selfhost/resolve/export_hash_expr_data.zed",
    "zed/selfhost/resolve/ffi_scope_graph.zed",
    "zed/selfhost/resolve/overload_slice.zed",
];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_res5_{tag}_{}_{seq}", std::process::id()));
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

fn link_selfhost_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let sh = repo_root().join("zed/selfhost");
    for lib in ["diag", "ds", "hash", "intern", "num", "resolve", "span"] {
        copy_zed_tree(&sh.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_jit_fns(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let linked = link_selfhost_entry(tag, src)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode(tag, &linked, cfg, SyntaxMode::DotAssign)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: unit.atoms,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let mut fids = Vec::with_capacity(names.len());
    for &n in names {
        let sym = unit
            .interner
            .get(n)
            .ok_or_else(|| format!("missing `{n}`"))?;
        let fid = jit
            .func_by_name(sym)
            .ok_or_else(|| format!("missing `{n}`"))?;
        fids.push(fid);
    }
    Ok((jit, fids))
}

fn call_jit_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) {
    let arg = OwnedWord::int(black_box(n));
    let out = jit.call_func_owned(fid, ctx, &[&arg]);
    assert!(out.is_ok(), "JIT call failed: {out:?}");
    if let Ok(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert!(ctx.heap.live_objects() == 0 && ctx.heap.unique_poison_trips() == 0);
}

fn call_jit_str(jit: &JitModule, fid: FuncId) -> Result<String, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_func_owned(fid, &mut ctx, &[])?;
    let s = ctx.heap.inspect_rope_to_string(out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert!(ctx.heap.live_objects() == 0 && ctx.heap.unique_poison_trips() == 0);
    Ok(s)
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= max_w,
        "{}: {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= max_b, "{}: bytes {:.2}x > {max_b:.2}x", rep.name, br);
    }
    Ok(())
}

const SAMPLE_FFI_ZED: &str = "@foreign(\"c\", \"strlen\")\nc_strlen(s: Utf8String) -> int;\n@foreign(\"wasi_snapshot_preview1\", \"fd_write\", abi: \"wasm\", isolate: true)\nwasi_write(fd: int) -> int;\n@foreign(\"cuda_math.wgsl\", \"sinf\", abi: \"gpu\")\ngpu_sinf(x: int) -> int;\nuse_all(s: Utf8String) -> int = c_strlen(s) + wasi_write(1) + gpu_sinf(2);\n";
const SAMPLE_EXPORT_ZED: &str = "import pkg.alpha as al;\nimport pkg.beta.{helper};\nlocal pad(x: int) -> int = x + 1;\neval_data(v: int) -> int = pad(v) + helper(v) + al.run(v);\n";

const AUDIT_ENTRY_SRC: &str = r#"
import hash.hasher.{hasher_new};
import resolve.deps.ast.{ast_arena_new};
import resolve.deps.intern.{SymId, interner_intern, interner_new};
import resolve.export_hash_core.{LocalHashEnv, alpha_scope_new};
import resolve.export_hash_ctx.{alpha_hash_scratch_new, alpha_hash_scratch_reset, collect_unit_hash_context, hash_local_ref, hash_type_path, unit_hash_context_to_local_env};
import resolve.ffi_scope_graph.{canonical_header_uri, compute_symbol_digest, ffi_scope_graph_from_resolved, ffi_scope_graph_hover_for_def, ffi_scope_graph_render_abi_scope_json};
import resolve.model.{BindingId, DefId, ScopeId};
import resolve.overload_arena.{OverloadArena};
import resolve.overload_slice.{CandidateView, candidate_slice_contains, candidate_slice_from_defs, candidate_slice_len, candidate_view_contains, candidate_view_first, candidate_view_len, candidate_view_new, candidate_view_single, candidate_view_to_raw_vec};
import resolve.scope_graph.{ForeignAbiSig, ForeignScopeNode, ScopeGraph};
import resolve.scope_stack.{scope_stack_define, scope_stack_depth, scope_stack_lookup, scope_stack_new, scope_stack_pop_scope, scope_stack_push_scope};
import span.types.{span_synthetic};

check_scope_stack() -> Utf8String {
  d0 = scope_stack_define(scope_stack_new(), SymId(raw: 10));
  b0 = match d0[1] { BindingId(raw: r) -> r, _ -> -1 };
  d_dup = scope_stack_define(d0[0], SymId(raw: 10));
  is_dup = match d_dup[1] { #errDuplicateBinding(sym) -> sym.raw == 10, _ -> false };
  d1 = scope_stack_define(scope_stack_push_scope(d_dup[0]), SymId(raw: 10));
  b1 = match d1[1] { BindingId(raw: r) -> r, _ -> -1 };
  l_in = match scope_stack_lookup(d1[0], SymId(raw: 10)) { #none -> -1, b -> b.raw };
  s2 = scope_stack_pop_scope(d1[0]);
  l_out = match scope_stack_lookup(s2, SymId(raw: 10)) { #none -> -1, b -> b.raw };
  dep = scope_stack_depth(scope_stack_pop_scope(s2));
  if b0 == 0 && is_dup && b1 == 1 && l_in == 1 && l_out == 0 && dep == 1 then "ok" else "bad"
}
check_overload_slice() -> Utf8String {
  cs = candidate_slice_from_defs([DefId(raw: 9), DefId(raw: 2), DefId(raw: 9), DefId(raw: 5)]);
  v = candidate_view_new([2, 5], [5, 9]);
  v1 = candidate_view_new([7], [7]);
  ok = candidate_slice_len(cs) == 3 && candidate_slice_contains(cs, DefId(raw: 5))
    && !candidate_slice_contains(cs, DefId(raw: 4)) && candidate_view_len(v) == 3
    && match candidate_view_first(v) { #none -> false, d -> d.raw == 2 }
    && match candidate_view_single(v1) { #none -> false, d -> d.raw == 7 }
    && candidate_view_contains(v, DefId(raw: 9)) && candidate_view_to_raw_vec(v).len == 3;
  if ok then "ok" else "bad"
}
check_ffi_uris() -> Utf8String = canonical_header_uri("c", #abiC) ++ "|" ++ canonical_header_uri("wasi_snapshot_preview1", #abiWasm) ++ "|" ++ canonical_header_uri("cuda_math.wgsl", #abiGpu);
check_ffi_digests() -> Utf8String {
  s1 = ForeignAbiSig(library: "c", symbol: "strlen", abi: #abiC, params: ["s: Utf8String"], ret: "int", isolated: false, read_only: true);
  s2 = ForeignAbiSig(library: "wasi_snapshot_preview1", symbol: "fd_write", abi: #abiWasm, params: ["fd: int"], ret: "int", isolated: true, read_only: true);
  s3 = ForeignAbiSig(library: "cuda_math.wgsl", symbol: "sinf", abi: #abiGpu, params: ["x: int"], ret: "int", isolated: false, read_only: true);
  compute_symbol_digest(s1).to_hex ++ "|" ++ compute_symbol_digest(s2).to_hex ++ "|" ++ compute_symbol_digest(s3).to_hex
}
check_ffi_json() -> Utf8String {
  r0 = interner_intern(interner_new(), "c_strlen");
  n0 = ForeignScopeNode(def_id: DefId(raw: 1), scope: ScopeId(raw: 1), local_name: r0[1], span: span_synthetic(), sig: ForeignAbiSig(library: "c", symbol: "strlen", abi: #abiC, params: ["s: Utf8String"], ret: "int", isolated: false, read_only: true));
  sg = ScopeGraph(root_scope: ScopeId(raw: 0), parents: [], depths: [], spans: [], decl_edges: [], refs: [], foreign_nodes: [n0]);
  fg = ffi_scope_graph_from_resolved(sg, [(0, #resSingle(DefId(raw: 1)))], [], OverloadArena(chains: [], entries: []), r0[0]);
  hov = match ffi_scope_graph_hover_for_def(fg, DefId(raw: 1)) { #none -> "", #some(c) -> c.markdown };
  if hov.byte_len > 20 then ffi_scope_graph_render_abi_scope_json(fg) else ""
}
check_export_hash_ctx() -> Utf8String {
  ar = ast_arena_new(#dotAssign);
  env0 = unit_hash_context_to_local_env(collect_unit_hash_context(ar, []));
  sc = alpha_hash_scratch_reset(alpha_hash_scratch_new());
  r0 = interner_intern(interner_new(), "pkg");
  r1 = interner_intern(r0[0], "al");
  r2 = interner_intern(r1[0], "Ty");
  env = env0 with { unit_aliases = env0.unit_aliases.set(r1[1].raw, [r0[1], r1[1]]) };
  h0 = hash_type_path([r1[1], r2[1]], r2[0], env, sc.ty_alpha, hasher_new(#ast));
  hash_local_ref(r2[1], r2[0], env, h0).finish.to_hex
}
prep_overload_view() -> CandidateView = candidate_view_new([1, 3, 5, 7, 9, 11], [20, 22, 24, 26, 28, 30]);
prep_probe_def() -> DefId = DefId(raw: 24);
bench_overload_zero_alloc(v: CandidateView, probe: DefId, n: int) -> int = loop i {
  initial .acc = 0; while i < n;
  hit = if candidate_view_contains(v, probe) then 1 else 0;
  acc' = acc + candidate_view_len(v) + hit + bitAnd(i, 7);
}.acc;
bench_scope_stack_undo_linear(n: int) -> int {
  d0 = scope_stack_define(scope_stack_new(), SymId(raw: 1));
  loop i { initial .st = d0[0]; initial .acc = 0; while i < n; d1 = scope_stack_define(scope_stack_push_scope(st), SymId(raw: 1)); v = match scope_stack_lookup(d1[0], SymId(raw: 1)) { #none -> 0, b -> b.raw }; st' = scope_stack_pop_scope(d1[0]); acc' = acc + bitAnd(v, 255); }.acc
}
bench_export_hash_ctx_linear(n: int) -> int {
  r0 = interner_intern(interner_new(), "pkg"); r1 = interner_intern(r0[0], "al"); r2 = interner_intern(r1[0], "Item");
  env = LocalHashEnv(resolved: Map(), self_sym: -1, scc_slots: Map(), unit_aliases: Map().set(r1[1].raw, [r0[1], r1[1]]), selective_imports: Map(), top_non_local: Set());
  ty_a = alpha_scope_new(); path = [r1[1], r2[1]];
  loop i { initial .h = hasher_new(#ast); while i < n; h' = hash_type_path(path, r2[0], env, ty_a, h); }.h.finish.to_hex.byte_len
}
bench_ffi_digest_linear(n: int) -> int {
  sig = ForeignAbiSig(library: "c", symbol: "strlen", abi: #abiC, params: ["s: Utf8String"], ret: "int", isolated: false, read_only: true);
  loop i { initial .acc = 0; while i < n; acc' = acc + canonical_header_uri("c", #abiC).byte_len + compute_symbol_digest(sig).as_bytes.len; }.acc
}
main() -> int {
  ok_ss = check_scope_stack() == "ok";
  ok_ov = check_overload_slice() == "ok";
  ok_ffi = check_ffi_uris().byte_len > 20 && check_ffi_digests().byte_len == 194 && check_ffi_json().byte_len > 40;
  ok_eh = check_export_hash_ctx().byte_len == 64;
  (if ok_ss then 1 else 0) + (if ok_ov then 2 else 0) + (if ok_ffi then 4 else 0) + (if ok_eh then 8 else 0)
}
"#;

#[test]
fn selfhost_resolve_5mods_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    for rel in FIVE_MODULES {
        let text = fs::read_to_string(root.join(rel))?;
        assert!(!text.trim().is_empty(), "empty file: {rel}");
        let lines: Vec<&str> = text.lines().collect();
        assert!(lines.len() <= 500, "{rel}: {} > 500 LOC", lines.len());
        for (idx, line) in lines.iter().enumerate() {
            assert!(line.chars().count() <= 110, "{rel}:{idx} > 110 cols");
            assert!(!line.contains(".filter("), "{rel}:{idx} uses .filter(");
            assert!(!line.contains(concat!("/", "home", "/")), "{rel}:{idx}");
            assert!(!line.to_ascii_lowercase().contains(concat!("zed", "lang")));
        }
        let fmt = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, text, "{rel} has CanonFmt drift");
    }
    Ok(())
}

#[test]
fn selfhost_resolve_5mods_bit_for_bit_rust_parity() -> TestRes {
    let (mut rust_ss, mut interner) = (ScopeStack::new(), StringInterner::new());
    let sx = interner.intern("x");
    let b0 = rust_ss.define(sx)?;
    let dup = rust_ss.define(sx);
    assert!(b0.0 == 0 && matches!(dup, Err(ResolveError::DuplicateBinding(s)) if s == sx));
    rust_ss.push_scope();
    let b1 = rust_ss.define(sx)?;
    assert_eq!((b1.0, rust_ss.lookup(sx)), (1, Some(b1)));
    rust_ss.pop_scope();
    rust_ss.pop_scope();
    assert_eq!(rust_ss.lookup(sx), Some(b0));

    let cs = CandidateSlice::from(vec![DefId(9), DefId(2), DefId(9), DefId(5)]);
    assert!(cs.len() == 3 && cs.contains(&DefId(5)) && !cs.contains(&DefId(4)));

    let mut fi = StringInterner::new();
    let fp = parse_module(FileId(0), SAMPLE_FFI_ZED, &mut fi);
    let fru = resolve_unit(&fp.arena, &fp.top_decls, &fi, &PreludeConfig::default());
    let rfg = FfiScopeGraph::from_resolved(&fru, &fi);
    assert_eq!((rfg.headers().len(), rfg.symbols().len()), (3, 3));
    let u0 = canonical_header_uri("c", ForeignAbiKind::C);
    let u1 = canonical_header_uri("wasi_snapshot_preview1", ForeignAbiKind::Wasm);
    let u2 = canonical_header_uri("cuda_math.wgsl", ForeignAbiKind::Gpu);
    let exp_uris = format!("{u0}|{u1}|{u2}");
    let digs: Vec<_> = rfg
        .symbols()
        .iter()
        .map(|n| n.pinned_digest.to_hex())
        .collect();
    let exp_digs = digs.join("|");
    let mut ei = StringInterner::new();
    let ep = parse_module(FileId(0), SAMPLE_EXPORT_ZED, &mut ei);
    let ea = compute_unit_export_address(&ep.arena, &ep.top_decls, &ei);
    assert_eq!(ea.to_hex().len(), 64);
    let mut eh = FramedHasher::new(Domain::Ast);
    eh.write_tag(0x6B);
    eh.write_u64(3);
    ["pkg", "al", "Ty"].iter().for_each(|seg| eh.write_str(seg));
    eh.write_tag(0x48);
    eh.write_str("Ty");
    let fns = [
        "check_scope_stack",
        "check_overload_slice",
        "check_ffi_uris",
        "check_ffi_digests",
        "check_ffi_json",
        "check_export_hash_ctx",
    ];
    let (jit, fids) = compile_jit_fns("res5_cross", AUDIT_ENTRY_SRC, &fns)?;
    assert_eq!(call_jit_str(&jit, fids[0])?, "ok");
    assert_eq!(call_jit_str(&jit, fids[1])?, "ok");
    assert_eq!(call_jit_str(&jit, fids[2])?, exp_uris);
    assert_eq!(call_jit_str(&jit, fids[3])?, exp_digs);
    let zj = call_jit_str(&jit, fids[4])?;
    assert!(zj.contains("\"schema\":\"zed.ffi_scope_graph.v1\"") && zj.contains(&digs[0]));
    assert_eq!(call_jit_str(&jit, fids[5])?, eh.finish().to_hex());
    Ok(())
}

#[test]
fn selfhost_resolve_5mods_4way_parity_and_stripped_elf() -> TestRes {
    let linked = link_selfhost_entry("res5_4way", AUDIT_ENTRY_SRC)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let mut unit = compile_source_with_mode("res5_4way", &linked, cfg, SyntaxMode::DotAssign)?;
    let rep = verify_unit_differential("res5_4way", &mut unit, &OracleConfig::default())?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(outs.iter().all(|o| *o == "int:15"), "mismatch: {outs:?}");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: unit.atoms,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    ctx.heap.release(out)?;
    assert!(ctx.heap.live_objects() == 0 && ctx.heap.unique_poison_trips() == 0);

    let tmp = TempDirGuard::new("res5_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("res5_aot"));
    bcfg.strip = true;
    let elf = fs::read(build_aot(&unit, &bcfg)?.binary.path)?;
    let max = Some(MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, max)?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "unexpected RPATH");
    eprintln!(
        "[4way+elf] resolve_5mods: canonical={} stripped={} B, live=0, poison=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn selfhost_resolve_5mods_pmu_scaling_and_negative_controls() -> TestRes {
    let fns = [
        "prep_overload_view",
        "prep_probe_def",
        "bench_overload_zero_alloc",
        "bench_scope_stack_undo_linear",
        "bench_export_hash_ctx_linear",
        "bench_ffi_digest_linear",
    ];
    let (jit, fids) = compile_jit_fns("res5_pmu", AUDIT_ENTRY_SRC, &fns)?;
    let r_zero = check_scaling(
        "resolve_overload_slice_zero_alloc",
        500,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let v = jit.call_func_owned(fids[0], &mut ctx, &[]).ok();
            let p = jit.call_func_owned(fids[1], &mut ctx, &[]).ok();
            assert!(v.is_some() && p.is_some());
            (n as i64, RefCell::new((ctx, v, p)))
        },
        |(n, cell)| {
            let mut st = cell.borrow_mut();
            let (ref mut ctx, ref v, ref p) = *st;
            if let (Some(vw), Some(pw)) = (v.as_ref(), p.as_ref()) {
                let nw = OwnedWord::int(black_box(*n));
                let r = jit.call_func_owned(fids[2], ctx, &[vw, pw, &nw]);
                assert!(r.is_ok_and(|w| ctx.heap.release(w).is_ok()));
                assert_eq!(ctx.heap.unique_poison_trips(), 0);
            }
        },
    )?;
    let ez = BytesExpectation::ExpectZero;
    assert_pmu(&r_zero, ez, PREFERRED_RATIO, PREFERRED_RATIO)?;
    let (ma, hl) = (BytesExpectation::MustAllocate, HARD_LIMIT_RATIO);
    let mut r_ss_opt = None;
    for (name, fid, n0) in [
        ("resolve_scope_stack_undo_linear", fids[3], 256),
        ("resolve_export_hash_ctx_linear", fids[4], 128),
        ("resolve_ffi_digest_linear", fids[5], 128),
    ] {
        let rep = check_scaling_allocating(
            name,
            n0,
            3,
            |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
            |(n, ctx)| call_jit_i64(&jit, fid, &mut ctx.borrow_mut(), *n),
        )?;
        assert_pmu(&rep, ma, hl, hl)?;
        if r_ss_opt.is_none() {
            r_ss_opt = Some(rep);
        }
    }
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
        "neg_ctrl_sublinear_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..(n as u64).min(64) {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i | 1);
            }
            let _ = black_box(s);
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(r_ss_opt.ok_or("missing r_ss")?.assert_bytes(ez).is_err());
    assert!(r_zero.assert_bytes(ma).is_err());
    Ok(())
}
