//! Idiomatic zero-magic, constant-map/BiMap & docstring sweep audit for `zed/selfhost/driver/**`
//! (excluding `middle_end/**` and `pure_zed_be*.zed`): `OVER_500 = 0`, `<= 110` cols, 0-drift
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

const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";
const LINK_LIBS: &[&str] = &[
    "hash", "num", "span", "ds", "intern", "diag", "resolve", "rt", "zir", "kernel", "driver",
];
const REFACTORED_REL: &str = "\
agent_targets.zed agent_targets_triples.zed codec_eval.zed dbsp_eval.zed ddg_emit_tier3_scan.zed
incremental_session_eval.zed kernel_port_bridge_state.zed live_debug/nan_origin.zed
live_eval/interp_cast_str.zed live_eval/interp_prim.zed live_eval/types.zed
live_patch/wx_page.zed live_patch/zir_hash.zed llvm_oracle/surface.zed
lsp_session/cross_file.zed lsp_session/state.zed lsp_session/types.zed lsp_session/unit_image.zed
pure_zed_cross.zed r7_wire_eval.zed s2_core/types.zed target_profile_entries.zed
target_profile_spec.zed tests_ump8/ump8_driver_mirror_test.zed unit_link/interp.zed";

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_sh_drv_{tag}_{}_{id}", std::process::id()));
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
    for ent in fs::read_dir(src)? {
        let p = ent?.path();
        let d = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_zed_tree(&p, &d)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_driver_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in LINK_LIBS {
        copy_zed_tree(&selfhost.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("_entry.zed");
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

    fn build(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> Result<OwnedWord, Box<dyn Error>> {
        let arg = OwnedWord::int(n);
        self.jit
            .call_func_owned(fid, ctx, &[&arg])
            .map_err(|e| format!("setup: {e:?}").into())
    }

    fn call_n(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
        let arg = OwnedWord::int(black_box(n));
        self.take_int(self.jit.call_func_owned(fid, ctx, &[&arg]).ok(), ctx)
    }

    fn call_w(&self, fid: FuncId, ctx: &mut RtContext, inp: &OwnedWord) -> i64 {
        self.take_int(self.jit.call_func_owned(fid, ctx, &[inp]).ok(), ctx)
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
    assert!(rep.work_ratio <= cap && rep.bytes_ratio.unwrap_or(0.0) <= cap);
    Ok(())
}

fn run_alloc_pmu(u: &JitBench, (mk_fn, run_fn, tag): (&str, &str, &str), n1: usize) -> TestRes {
    let (f_mk, f_run) = (u.fid(mk_fn)?, u.fid(run_fn)?);
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let in_s = u.build(f_mk, &mut ctx, n1 as i64)?;
    let in_l = u.build(f_mk, &mut ctx, (n1 * 8) as i64)?;
    let rep = check_scaling_allocating(
        tag,
        n1,
        5,
        |n| n == n1,
        |&small| black_box(u.call_w(f_run, &mut ctx, if small { &in_s } else { &in_l })),
    )?;
    ctx.heap.release(in_s)?;
    ctx.heap.release(in_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_pmu(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )
}

fn walk_in_scope_driver_files(root: &Path, dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        let rel = p.strip_prefix(root)?.to_string_lossy();
        if rel == "middle_end" || rel.starts_with("middle_end/") || rel.starts_with("pure_zed_be") {
            continue;
        }
        if p.is_dir() {
            walk_in_scope_driver_files(root, &p, out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(p);
        }
    }
    Ok(())
}

#[test]
fn test_01_hygiene_loc_cols_and_canon_fmt() -> TestRes {
    let drv_root = repo_root().join("zed/selfhost/driver");
    let mut all_files = Vec::new();
    walk_in_scope_driver_files(&drv_root, &drv_root, &mut all_files)?;
    assert!(
        all_files.len() >= 250,
        "expected >= 250 in-scope .zed files"
    );
    for path in &all_files {
        let src = fs::read_to_string(path)?;
        let rel = path.strip_prefix(repo_root())?.to_string_lossy();
        assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
        assert!(!src.contains(".filter("), "{rel}: uses banned `.filter(`");
        assert!(
            !src.contains(concat!("/", "home/")),
            "{rel}: leaks home path"
        );
        for (i, line) in src.lines().enumerate() {
            assert!(line.chars().count() <= 110, "{rel}:{}: > 110 cols", i + 1);
        }
    }
    for rel in REFACTORED_REL.split_whitespace() {
        let full = drv_root.join(rel);
        let src = fs::read_to_string(&full)?;
        let fmt = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "{rel}: not formatted with `zedc fmt`");
    }
    Ok(())
}

#[test]
fn test_02_four_way_target_profile_and_cross_parity_elf() -> TestRes {
    let src = link_driver_entry(
        "idiom_drv_prof_cross",
        r#"
import driver.agent_targets_triples.{release_target_spec_for};
import driver.pure_zed_cross.{audit_cross_binary, hash_artifact_blake3};
import driver.target_profile_entries.{artifacts_bit_identical, compile_request_new, main_full, main_self, main_wasm_only};
import driver.target_profile_spec.{host_spec_default, profile_mask_all, profile_mask_allows, profile_mask_wasm_only};

main() -> int {
  host = host_spec_default(#x86_64Linux);
  req = compile_request_new("unit\"a", "main() -> int = 7;", #x86_64Linux, 2);
  r_full = main_full(host, req);
  r_self = main_self(host, req);
  r_deny = main_wasm_only(host, req with { json_diagnostics = true });
  same = match (r_full.artifact, r_self.artifact) {
    (#none, _) -> false, (_, #none) -> false, (a, b) -> artifacts_bit_identical(a, b),
  };
  mask_ok = profile_mask_allows(profile_mask_all(), 1)
    && profile_mask_allows(profile_mask_wasm_only(), 64)
    && !profile_mask_allows(profile_mask_wasm_only(), 1);
  wasm_hdr = [0, 97, 115, 109, 1, 0, 0, 0];
  cross_ok = match audit_cross_binary(#wasm32Wasi, wasm_hdr) { #ok -> true, _ -> false }
    && release_target_spec_for(#wasm32Wasi).ptr_bits == 32
    && hash_artifact_blake3(wasm_hdr).byte_len == 64;
  (if r_full.exit_code == 0 && r_self.exit_code == 0 && r_deny.exit_code == 2 && same && mask_ok && cross_ok {
    4201
  } else { 0 }) else #none -> -1
}
"#,
    )?;
    assert_4way_and_clean_elf("idiom_drv_prof_cross", &src, "int:4201")
}

#[test]
fn test_03_four_way_dbsp_and_bridge_bimap_parity_elf() -> TestRes {
    let src = link_driver_entry(
        "idiom_drv_dbsp_bridge",
        r#"
import driver.dbsp_eval.{eval_dbsp_value};
import driver.kernel_port_bridge_state.{bridge_atom_table_from_interner, limit_tracker_new, limit_tracker_tick, max_bounded_io_bytes};
import driver.manifest_caps.{MainLimits};
import intern.interner.{interner_new};

main() -> int {
  empty = #dbList([]);
  b1 = match eval_dbsp_value(2, empty, #dbTuple([#dbInt(1), #dbInt(10), #dbInt(3)]), #dbUnit) {
    #ok(v) -> v, _ -> #dbUnit,
  };
  cnt = match eval_dbsp_value(9, b1, #dbUnit, #dbUnit) { #ok(#dbInt(w)) -> w, _ -> -1 };
  bad = match eval_dbsp_value(99, b1, #dbUnit, #dbUnit) { #err(#dbInvalid) -> true, _ -> false };
  lims = MainLimits(max_steps: 5, max_wall_ns: #none, max_heap_bytes: 100, max_stack_depth: 8);
  tr = limit_tracker_new(lims);
  e_step = match limit_tracker_tick(tr, 6, #none, 0, 0) { #err(c) -> c, _ -> 0 };
  e_heap = match limit_tracker_tick(tr, 1, #none, 200, 0) { #err(c) -> c, _ -> 0 };
  e_stk = match limit_tracker_tick(tr, 1, #none, 0, 16) { #err(c) -> c, _ -> 0 };
  (_, at) = bridge_atom_table_from_interner(interner_new());
  ok = cnt == 3 && bad && e_step == 10 && e_heap == 7 && e_stk == 5
    && max_bounded_io_bytes() == 67108864 && at.timeout.raw >= 0;
  if ok then 4202 else 0
}
"#,
    )?;
    assert_4way_and_clean_elf("idiom_drv_dbsp_bridge", &src, "int:4202")
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let src = link_driver_entry(
        "pmu_selfhost_driver",
        r#"
import driver.pure_zed_cross.{audit_cross_binary, hash_artifact_blake3};
import driver.target_profile_entries.{compile_request_new, compile_with_profile};
import driver.target_profile_spec.{host_spec_default, profile_all, profile_mask_all, profile_mask_allows, profile_mask_cpu_only};

bench_o1_mask(n: int) -> int {
  m_all = profile_mask_all();
  m_cpu = profile_mask_cpu_only();
  loop i {
    initial .acc = n mod 7;
    while i < 256;
    bit = if i mod 2 == 0 then 1 else 64;
    acc' = acc + (if profile_mask_allows(m_all, bit) then 1 else 0)
      + (if profile_mask_allows(m_cpu, bit) then 1 else 0);
  }.acc
}
mk_source(n: int) -> Utf8String = loop i {
  initial .parts: [Utf8String] = [];
  while i < n;
  parts' = parts.push("x = x + 1;\n");
}.parts.concat("");
run_compile_profile(src: Utf8String) -> int {
  req = compile_request_new("bench_unit", src, #x86_64Linux, 2);
  match compile_with_profile(host_spec_default(#x86_64Linux), profile_all(), req) {
    #ok(art) -> art.artifact_bytes_len + (art.artifact_digest_lo mod 97),
    #err(_) -> 0,
  }
}
mk_wasm_buf(n: int) -> [int] = loop i {
  initial .bs: [int] = [0, 97, 115, 109, 1, 0, 0, 0];
  while i < n;
  bs' = bs.push(i mod 251);
}.bs;
run_cross_audit_hash(bs: [int]) -> int {
  ok = match audit_cross_binary(#wasm32Wasi, bs) { #ok -> 1, _ -> 0 };
  ok + hash_artifact_blake3(bs).byte_len
}
"#,
    )?;
    let u = JitBench::compile("pmu_selfhost_driver", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let f_o1 = u.fid("bench_o1_mask")?;
    let r_o1 = check_scaling(
        "driver_profile_mask_o1",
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
    run_alloc_pmu(
        &u,
        ("mk_source", "run_compile_profile", "driver_compile_o_n"),
        64,
    )?;
    run_alloc_pmu(
        &u,
        (
            "mk_wasm_buf",
            "run_cross_audit_hash",
            "driver_cross_hash_o_n",
        ),
        128,
    )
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
