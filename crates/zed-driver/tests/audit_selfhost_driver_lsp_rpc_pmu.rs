//! Pure-Zed selfhost mirror audit for `zed/selfhost/driver/lsp_session/{state,types,unit_image}.zed`
//! and `zed/selfhost/driver/rpc_split.zed` + `zed/selfhost/driver/rpc_split/{bus,codegen,plan,types}.zed`.

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicU64, Ordering};
use std::{cell::RefCell, error::Error, fmt::Write as _, fs, path::Path, path::PathBuf};
use zed_benchkit::*;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
    ffi_call::extract_elf_rpaths,
};
use zed_driver::lsp_session::unit_image::{PatchableUnitImage, RelocKind, RelocTarget, UnitReloc};
use zed_driver::lsp_session::{LspSessionConfig, PrelinkedHostImage, UnitImageError};
use zed_driver::rpc_split::{
    build_corpus_30_split_plan, emit_corpus_30_monolithic_zed, emit_corpus_30_split_zed,
    validate_corpus_30_store_schema,
};
use zed_driver::*;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";
const LIBS: &str = "hash num span ds intern diag syntax resolve rt zir opt codegen verify driver";
const OWNED: &str = "lsp_session/state.zed lsp_session/types.zed lsp_session/unit_image.zed rpc_split.zed rpc_split/bus.zed rpc_split/codegen.zed rpc_split/plan.zed rpc_split/types.zed";

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let s = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("zed_sh_{tag}_{}_{s}", std::process::id()));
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
        let d = dst.join(p.file_name().ok_or("no name")?);
        if p.is_dir() {
            copy_zed(&p, &d)?;
        } else if p.extension().and_then(|x| x.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}
fn link_entry(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDir::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), MANIFEST)?;
    let sh = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
    for lib in LIBS.split_whitespace() {
        copy_zed(&sh.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..Default::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(format!("{:?}", ws.diagnostics).into());
    }
    Ok(link_workspace_to_source(&ws))
}
fn hex32(bytes: &[u8; 32]) -> String {
    let mut o = String::with_capacity(64);
    bytes.iter().for_each(|b| {
        let _ = write!(o, "{b:02x}");
    });
    o
}
fn bytes32_zed(b: &[u8; 32]) -> String {
    let s: Vec<String> = b.iter().map(u8::to_string).collect();
    format!("[{}]", s.join(", "))
}
fn call_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) {
    let arg = OwnedWord::int(black_box(n));
    let res = jit.call_func_owned(fid, ctx, &[&arg]);
    assert!(res.is_ok());
    if let Ok(out) = res {
        assert!(ctx.heap.release(out).is_ok());
    }
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
}
fn compile_jit(u: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let r = u.residual().ok_or("missing residual ZIR")?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: u.atoms,
    };
    Ok(JitModule::compile(
        &r.residual_module,
        &r.residual_rc_plan,
        cfg,
    )?)
}
fn verify_4way_elf(tag: &str, entry: &str, exp: &str) -> TestRes {
    let linked = link_entry(tag, entry)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let mut u = compile_source_with_mode(tag, &linked, cfg, SyntaxMode::DotAssign)?;
    let r = verify_unit_differential(tag, &mut u, &OracleConfig::default())?;
    assert_eq!(r.kernel_canonical, exp);
    assert_eq!(r.jit_pre_pe_canonical, exp);
    assert_eq!(r.jit_post_pe_canonical, exp);
    assert_eq!(r.aot_canonical, exp);
    assert!(r.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let jit = compile_jit(&u)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sym = u.interner.get("main").ok_or("no main")?;
    let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    let tmp = TempDir::new(tag)?;
    let mut bcfg = BuildConfig::new(tmp.0.join(format!("{tag}_aot")));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&u, &bcfg)?.binary.path)?;
    let cap = Some(MAX_STANDALONE_AOT_BYTES);
    let a = check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, cap)?;
    assert!(a.total_bytes < MAX_STANDALONE_AOT_BYTES && a.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    eprintln!(
        "[4way+elf] {tag}: {} stripped={} B",
        r.aot_canonical, a.total_bytes
    );
    Ok(())
}
fn run_pmu(
    jit: &JitModule,
    fid: FuncId,
    spec: (&str, usize, bool, BytesExpectation, f64),
) -> Result<ScalingReport, Box<dyn Error>> {
    let (name, n0, fresh, bytes, cap) = spec;
    let mk = |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)));
    let rep = if fresh {
        check_scaling_fresh(name, n0, 5, mk, |(n, c)| {
            call_i64(jit, fid, &mut c.borrow_mut(), n)
        })?
    } else {
        check_scaling(name, n0, 5, mk, |(n, c)| {
            call_i64(jit, fid, &mut c.borrow_mut(), *n)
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
fn zed_reloc(r: &UnitReloc) -> String {
    let k = match r.kind {
        RelocKind::X86Pc32 => "#x86Pc32",
        RelocKind::X86Abs64 => "#x86Abs64",
        RelocKind::ArmCall26 => "#armCall26",
        RelocKind::PltStub => "#pltStub",
    };
    let t = match r.target {
        RelocTarget::LocalAtom(i) => format!("#localAtom({i})"),
        RelocTarget::HostRtSym(i) => format!("#hostRtSym({i})"),
    };
    format!(
        "UnitReloc(offset: {}, kind: {k}, target: {t}, addend: {})",
        r.offset, r.addend
    )
}
fn zed_atoms(img: &PatchableUnitImage) -> String {
    let items: Vec<String> = img.atoms.iter().map(|a| {
        let rs: Vec<String> = a.relocs.iter().map(zed_reloc).collect();
        let ab: Vec<String> = a.alpha_hash.as_bytes().iter().map(u8::to_string).collect();
        format!(
            "UnitAtom(name: {:?}, kind: #code, offset: {}, size: {}, capacity: {}, alpha_hash: digest_from_bytes([{}]), epoch: {}, line: {}, col: {}, relocs: [{}])",
            a.name, a.offset, a.size, a.capacity, ab.join(", "), a.epoch, a.line, a.col, rs.join(", ")
        )
    }).collect();
    format!("[{}]", items.join(", "))
}
fn lsp_entry_src(atoms_zed: &str, link_hex: &str) -> String {
    format!(
        r#"import driver.lsp_session.types.{{UnitReloc, edit_cutoff_kind_name, host_image_validate, host_rt_sym_name, lsp_session_config_default, lsp_session_config_with_mode, prelinked_host_image_default}};
import driver.lsp_session.unit_image.{{PatchableUnitImage, UnitAtom, hash_atom_seed, unit_image_eval_reloc, unit_image_fast_dev_link, unit_image_hot_patch_atom}};
import hash.digest.{{digest_from_bytes, digest_zero}};
main() -> int {{
  cfg = lsp_session_config_default(); cfg_leg = lsp_session_config_with_mode(#legacy);
  cfg_ok = cfg.syntax_mode == #dotAssign && cfg_leg.syntax_mode == #legacy && (match host_rt_sym_name(5) {{ #none -> false, nm -> nm == "zed_rt_stack_enter" }}) && (match host_rt_sym_name(99) {{ #none -> true, _ -> false }}) && edit_cutoff_kind_name(#interfaceEarlyCutoff) == "InterfaceEarlyCutoff";
  host = prelinked_host_image_default(); bad_host = host with {{ compiler_sym_count = 1 }};
  host_ok = (match host_image_validate(host) {{ #ok -> true, #err(_) -> false }}) && (match host_image_validate(bad_host) {{ #err(#compilerSymbolLeak(1)) -> true, _ -> false }});
  atoms = {atoms_zed};
  bn = loop i {{ initial .m: Map(Utf8String, int) = Map(); while i < atoms.len; m' = m.set(atoms[i].name, i); }}.m;
  img = PatchableUnitImage(uri: "file:///a.zed", atoms: atoms, by_name: bn, hot_patch_count: 0);
  link_ok = match unit_image_fast_dev_link(img, host) {{ #err(_) -> false, #ok(res) -> res.linked_atoms == atoms.len && res.lld_invocations == 0 && res.compiler_syms == 0 && res.image_digest.to_hex == "{link_hex}" }};
  patch_ok = match unit_image_hot_patch_atom(img, host, "main", 80, hash_atom_seed("main", 4, 2), #none) {{ #err(_) -> false, #ok(p) -> {{ (img2, pr) = p; pr.new_epoch == 2 && pr.lld_invocations == 0 && img2.hot_patch_count == 1 }} }};
  ov_ok = match unit_image_hot_patch_atom(img, host, "main", 512, digest_zero(), #none) {{ #err(#slotOverflow(_)) -> true, _ -> false }};
  oob_ok = match unit_image_eval_reloc(img, host, 0, 64, UnitReloc(offset: 62, kind: #x86Pc32, target: #hostRtSym(5), addend: 0)) {{ #err(#relocOutOfBounds(_)) -> true, _ -> false }};
  bad_arm_ok = match unit_image_eval_reloc(img, host, 1, 64, UnitReloc(offset: 9, kind: #armCall26, target: #localAtom(0), addend: 0)) {{ #err(#relocRangeOverflow(_)) -> true, _ -> false }};
  if cfg_ok && host_ok && link_ok && patch_ok && ov_ok && oob_ok && bad_arm_ok then 1 else 0
}}"#
    )
}
fn rpc_plan_entry_src(fp: u64, s: [&str; 7], lens: (usize, usize)) -> String {
    let ([hs_b, pd_b, g_b, wire, sh, ch, dh], (ml, sl)) = (s, lens);
    format!(
        r#"import driver.rpc_split.codegen.{{emit_corpus_30_monolithic_zed, emit_corpus_30_split_zed}};
import driver.rpc_split.plan.{{build_corpus_30_split_plan}};
import driver.rpc_split.types.{{rpc_wire_codec_mode_from_tag, rpc_wire_digest_hex}};
import hash.digest.{{digest_from_bytes}};
main() -> int {{
  hs = digest_from_bytes({hs_b}); pd = digest_from_bytes({pd_b}); gd = digest_from_bytes({g_b});
  mode_ok = rpc_wire_codec_mode_from_tag(1) == #rpcTextGrammar && rpc_wire_codec_mode_from_tag(2) == #rpcBinaryGrammar;
  plan_ok = match build_corpus_30_split_plan({fp}, hs, pd, gd) {{ #err(_) -> false, #ok(plan) -> rpc_wire_digest_hex(plan.wire_schema_digest) == "{wire}" && plan.split_digest.to_hex == "{sh}" && plan.client_stub.artifact_digest.to_hex == "{ch}" && plan.server_dispatch.artifact_digest.to_hex == "{dh}" && emit_corpus_30_monolithic_zed().byte_len == {ml} && emit_corpus_30_split_zed(plan).byte_len == {sl} }};
  if mode_ok && plan_ok then 2 else 0
}}"#
    )
}
fn rpc_cut_entry_src(hs_hex: &str, pd_hex: &str) -> String {
    format!(
        r#"import driver.rpc_split.plan.{{build_corpus_30_cut_graph, rpc_cut_plan_to_summary}};
import opt.rpc_cut.model.{{RpcCutPlan}};
import opt.rpc_cut.solver.{{solve_rpc_cut}};
import opt.rpc_cut.verify.{{verify_rpc_cut}};
main() -> int {{
  g = build_corpus_30_cut_graph(); solved = solve_rpc_cut(g);
  if solved is RpcCutPlan {{
    v = verify_rpc_cut(g, solved);
    if v is #ok {{ s = rpc_cut_plan_to_summary(solved); if s.cut_edges.len == 2 && s.handshake_digest.to_hex == "{hs_hex}" && s.plan_digest.to_hex == "{pd_hex}" then 4 else 0 }} else {{ 0 }}
  }} else {{ 0 }}
}}"#
    )
}

const PMU_ENTRY_SRC: &str = r#"import driver.lsp_session.types.{UnitReloc, host_rt_sym_addr, prelinked_host_image_default, reloc_kind_patch_width};
import driver.lsp_session.unit_image.{PatchableUnitImage, UnitAtom, hash_atom_seed, unit_image_fast_dev_link};
import driver.rpc_split.bus.{rpc_bus_accept_server_frame, rpc_bus_decode_client_response, rpc_bus_encode_client_request, rpc_bus_encode_server_response, rpc_bus_new};
import driver.rpc_split.codegen.{emit_split_artifacts};
import driver.rpc_split.plan.{build_corpus_30_split_plan_live};
import driver.rpc_split.sanitize.{RpcParsedDoc};
import driver.rpc_split.types.{CompiledRouteCodec, RpcWireSchemaDigest, rpc_wire_digest_zero};
import hash.digest.{digest_zero};
import resolve.deps.text.{int_to_str};
bench_host_sym_zero_alloc(n: int) -> int {
  host = prelinked_host_image_default();
  loop i { initial .acc = 0; while i < n; a = match host_rt_sym_addr(host, i mod 20) { #none -> 0, v -> v }; acc' = acc + bitAnd(a + reloc_kind_patch_width(#x86Pc32), 255); }.acc
}
bench_unit_image_fast_link_linear(n: int) -> int {
  host = prelinked_host_image_default();
  st = loop i { initial .atoms: [UnitAtom] = []; initial .by_name: Map(Utf8String, int) = Map(); while i < n; nm = "f" ++ int_to_str(i); a = UnitAtom(name: nm, kind: #code, offset: i * 256, size: 64, capacity: 256, alpha_hash: hash_atom_seed(nm, 2, 1), epoch: 1, line: i + 1, col: 1, relocs: [UnitReloc(offset: 8, kind: #pltStub, target: #hostRtSym(5), addend: 0)]); atoms' = atoms.push(a); by_name' = by_name.set(nm, i); };
  img = PatchableUnitImage(uri: "file:///bench.zed", atoms: st.atoms, by_name: st.by_name, hot_patch_count: 0);
  match unit_image_fast_dev_link(img, host) { #err(_) -> 0, #ok(r) -> r.resolved_relocs }
}
bench_rpc_codegen_routes_linear(n: int) -> int {
  wd = rpc_wire_digest_zero();
  routes = for i in 0..<n { CompiledRouteCodec(route_id: "r" ++ int_to_str(i), request_keypath: "api.Req", response_keypath: "api.Resp", request_rule: "Request", response_rule: "Response", required_server_cap: "store:prices", max_payload_bytes: 4096, wire_mode: #rpcTextGrammar, taint_on_server_entry: #rpcUntrusted, wire_schema_digest: wd) };
  (c_art, s_art) = emit_split_artifacts("svc", routes, wd, digest_zero(), ["port:stdin"], ["store:prices"], []);
  c_art.zed_source.byte_len + s_art.zed_source.byte_len
}
bench_rpc_bus_roundtrip_linear(n: int) -> int {
  match build_corpus_30_split_plan_live(42, digest_zero()) {
    #err(_) -> 0,
    #ok(plan) -> {
      doc = RpcParsedDoc(root_rule: "Request", raw_text: "get apple", leaves: []); payload = [103, 101, 116, 32, 97];
      loop i {
        initial .bus = rpc_bus_new(plan); initial .ok_cnt = 0; while i < n;
        (nb, nc) = match rpc_bus_encode_client_request(bus, "api.answer", payload) {
          #err(_) -> (bus, ok_cnt), #ok(p1) -> { (b1, w_req) = p1; match rpc_bus_accept_server_frame(b1, w_req, doc) { #err(_) -> (b1, ok_cnt), #ok(p2) -> { (b2, nonce, _) = p2; match rpc_bus_encode_server_response(b2, "api.answer", nonce, "Response", "apple=3", true) { #err(_) -> (b2, ok_cnt), #ok(p3) -> { (b3, w_resp) = p3; match rpc_bus_decode_client_response(b3, "api.answer", w_resp) { #err(_) -> (b3, ok_cnt), #ok(p4) -> { (b4, _) = p4; (b4, ok_cnt + 1) }, } }, } }, } },
        };
        bus' = nb; ok_cnt' = nc;
      }.ok_cnt
    },
  }
}
main() -> int = bench_host_sym_zero_alloc(8);"#;

#[test]
fn selfhost_driver_lsp_rpc_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/driver");
    let owned: Vec<&str> = OWNED.split_whitespace().collect();
    assert_eq!(owned.len(), 8);
    for rel in owned {
        let text = fs::read_to_string(base.join(rel))?;
        let lines: Vec<&str> = text.lines().collect();
        assert!(!text.trim().is_empty() && lines.len() <= 500, "{rel}");
        for (i, line) in lines.iter().enumerate() {
            let low = line.to_ascii_lowercase();
            assert!(
                line.chars().count() <= 110 && !line.contains(".filter("),
                "{rel}:{}",
                i + 1
            );
            assert!(!low.contains("model-only") && !low.contains("placeholder"));
            assert!(!low.contains(concat!("zed", "lang")));
            assert!(!line.contains(concat!("/", "home", "/")));
        }
        let fmt = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, text, "CanonFmt drift in {rel}");
    }
    Ok(())
}

#[test]
fn selfhost_driver_lsp_rpc_rust_oracle_and_4way_elf_parity() -> TestRes {
    assert_eq!(
        LspSessionConfig::default().syntax_mode,
        SyntaxMode::DotAssign
    );
    let host = PrelinkedHostImage::default();
    let leaked = PrelinkedHostImage {
        compiler_sym_count: 1,
        ..host
    };
    assert!(host.validate().is_ok());
    assert!(matches!(
        leaked.validate(),
        Err(UnitImageError::CompilerSymbolLeak { count: 1 })
    ));
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let tiny = "helper(x: int) -> int = x + 1;\nmain() -> int = helper(2);\n";
    let su = compile_source_with_mode("a", tiny, cfg, SyntaxMode::DotAssign)?;
    let r_mod = &su
        .staged
        .residual
        .as_ref()
        .ok_or("no residual")?
        .residual_module;
    let r_img = PatchableUnitImage::from_zir("file:///a.zed", r_mod, &su.interner, None);
    let r_link = r_img.fast_dev_link(host)?;
    let setup = validate_corpus_30_store_schema()?;
    let rp = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;
    let (rmono, rsplit) = (
        emit_corpus_30_monolithic_zed(),
        emit_corpus_30_split_zed(&rp),
    );
    let lsp_s = lsp_entry_src(&zed_atoms(&r_img), &r_link.image_digest.to_hex());
    verify_4way_elf("lsp_4way", &lsp_s, "int:1")?;
    let hs_b = bytes32_zed(&rp.cut_plan.handshake_digest);
    let pd_b = bytes32_zed(&rp.cut_plan.plan_digest);
    let g_b = bytes32_zed(rp.staged_grammar.summary.combined_digest.as_bytes());
    let s_h = hex32(&rp.split_digest);
    let c_h = hex32(&rp.client_stub.artifact_digest);
    let d_h = hex32(&rp.server_dispatch.artifact_digest);
    let fp = rp.server_dispatch.store_pins[0].schema_fingerprint;
    let w_h = rp.wire_schema_digest.to_hex();
    let args = [&hs_b[..], &pd_b, &g_b, &w_h, &s_h, &c_h, &d_h];
    let plan_s = rpc_plan_entry_src(fp, args, (rmono.len(), rsplit.len()));
    verify_4way_elf("rpc_plan_4way", &plan_s, "int:2")?;
    let cut_s = rpc_cut_entry_src(
        &hex32(&rp.cut_plan.handshake_digest),
        &hex32(&rp.cut_plan.plan_digest),
    );
    verify_4way_elf("rpc_cut_4way", &cut_s, "int:4")?;
    let mut um = compile_source_with_mode("c30_mono", &rmono, cfg, SyntaxMode::DotAssign)?;
    let mut us = compile_source_with_mode("c30_split", &rsplit, cfg, SyntaxMode::DotAssign)?;
    let rm = verify_unit_differential("c30_mono", &mut um, &OracleConfig::default())?;
    let rs = verify_unit_differential("c30_split", &mut us, &OracleConfig::default())?;
    assert_eq!(rm.aot_canonical, rs.aot_canonical);
    assert!(
        rm.aot_size_bytes < MAX_STANDALONE_AOT_BYTES
            && rs.aot_size_bytes < MAX_STANDALONE_AOT_BYTES
    );
    eprintln!(
        "[4way+elf] c30: {} ({} B / {} B)",
        rm.aot_canonical, rm.aot_size_bytes, rs.aot_size_bytes
    );
    Ok(())
}

#[test]
fn selfhost_driver_lsp_rpc_pmu_scaling_and_negative_controls() -> TestRes {
    let linked = link_entry("lsprpc_pmu", PMU_ENTRY_SRC)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode("lsprpc_pmu", &linked, cfg, SyntaxMode::DotAssign)?;
    let jit = compile_jit(&unit)?;
    let fid = |nm| {
        jit.func_by_name(unit.interner.get(nm).ok_or("no sym")?)
            .ok_or("no fn")
    };
    let (z, m) = (BytesExpectation::ExpectZero, BytesExpectation::MustAllocate);
    let (p, h) = (PREFERRED_RATIO, HARD_LIMIT_RATIO);
    let cases = [
        (
            "bench_host_sym_zero_alloc",
            "lsp_host_sym",
            500,
            false,
            z,
            p,
        ),
        (
            "bench_unit_image_fast_link_linear",
            "lsp_fast_link",
            64,
            true,
            m,
            h,
        ),
        (
            "bench_rpc_codegen_routes_linear",
            "rpc_codegen",
            32,
            true,
            m,
            h,
        ),
        (
            "bench_rpc_bus_roundtrip_linear",
            "rpc_bus_rt",
            32,
            true,
            m,
            h,
        ),
    ];
    let mut reps = Vec::with_capacity(cases.len());
    for (f, nm, n0, fresh, bytes, cap) in cases {
        reps.push(run_pmu(&jit, fid(f)?, (nm, n0, fresh, bytes, cap))?);
    }
    let nq = check_scaling(
        "neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut a = 0u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(a);
        },
    );
    assert!(matches!(nq, Err(BenchError::WorkLimitExceeded { .. })));
    let ns = check_scaling(
        "neg_ctrl_sublinear",
        256,
        3,
        |n| n as u64,
        |&s| {
            let mut x = s.wrapping_add(1);
            for _ in 0..512 {
                x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            }
            let _ = black_box(x);
        },
    )?;
    assert!(
        ns.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(reps[1].assert_bytes(z).is_err() && reps[0].assert_bytes(m).is_err());
    Ok(())
}
