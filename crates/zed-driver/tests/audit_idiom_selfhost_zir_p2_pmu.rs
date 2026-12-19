//! Idiomatic zero-magic, BiMap/constant-map & RC=1 CoW-detach audit for `zed/selfhost/zir/`
//! (`n*..z*.zed` & non-AD subdirs): `OVER_500 = 0`, `<= 110` cols, 0-drift `CanonFmt(DotAssign)`,
//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols/DWARF/RPATH,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), and Core-0 Hardware-PMU `1x -> 8x`
//! scaling + fail-closed negative controls.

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

const TOUCHED_ZED_FILES: [&str; 28] = [
    "zed/selfhost/zir/hash/merkle_ops.zed",
    "zed/selfhost/zir/hash/scc.zed",
    "zed/selfhost/zir/patch.zed",
    "zed/selfhost/zir/prim_meta.zed",
    "zed/selfhost/zir/prim_meta_ext.zed",
    "zed/selfhost/zir/rc_borrow.zed",
    "zed/selfhost/zir/rc_borrow_ctx.zed",
    "zed/selfhost/zir/rc_insert/scratch.zed",
    "zed/selfhost/zir/rc_outcomes_join_else.zed",
    "zed/selfhost/zir/rc_restitute_else.zed",
    "zed/selfhost/zir/rc_restitute_else/site.zed",
    "zed/selfhost/zir/rc_verify_ext/owned_fwd.zed",
    "zed/selfhost/zir/rec/eval_arena.zed",
    "zed/selfhost/zir/remap.zed",
    "zed/selfhost/zir/remap_codec_tags.zed",
    "zed/selfhost/zir/remap_hash_cert.zed",
    "zed/selfhost/zir/reuse_loop_trmc_purity_prim.zed",
    "zed/selfhost/zir/reuse_loop_types.zed",
    "zed/selfhost/zir/scan_types.zed",
    "zed/selfhost/zir/share.zed",
    "zed/selfhost/zir/share_analyze_wire.zed",
    "zed/selfhost/zir/stream_ir_codec_ops.zed",
    "zed/selfhost/zir/stream_ir_cycles.zed",
    "zed/selfhost/zir/stream_ir_hash_ops.zed",
    "zed/selfhost/zir/stream_ir_hash_scc_dep.zed",
    "zed/selfhost/zir/theta.zed",
    "zed/selfhost/zir/theta_codec_ty_zir.zed",
    "zed/selfhost/zir/theta_lower.zed",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_idiom_zir_p2_{tag}_{}_{id}",
            std::process::id()
        ));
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
        let entry = entry?;
        let p = entry.path();
        let d = dst.join(entry.file_name());
        if p.is_dir() {
            copy_zed_tree(&p, &d)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_selfhost_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in ["hash", "num", "span", "ds", "intern", "zir"] {
        copy_zed_tree(&selfhost.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(
        !ws.has_errors(),
        "{tag}: workspace errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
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
        let Some(w) = self.jit.call_func_owned(fid, ctx, &[&arg]).ok() else {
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

#[test]
fn test_01_hygiene_loc_cols_zero_filter_and_canon_fmt() -> TestRes {
    for rel in TOUCHED_ZED_FILES {
        let src = fs::read_to_string(repo_root().join(rel))?;
        assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
        for (idx, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel}:{}: exceeds 110 cols",
                idx + 1
            );
            let code = line.split("//").next().unwrap_or("");
            assert!(!code.contains(".filter("), "{rel}:{}: .filter(", idx + 1);
        }
        let fmt = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "{rel}: CanonFmt(DotAssign) drift");
    }
    Ok(())
}

#[test]
fn test_02_four_way_bimap_prim_meta_and_tags_parity_and_elf() -> TestRes {
    let src = link_selfhost_driver(
        "idiom_zir_p2_bimaps",
        r#"
import zir.prim_meta.{prim_from_simple_tag, prim_from_simple_text, prim_simple_meta};
import zir.scan_types.{blelloch_phase_tag, scan_direction_tag, scan_execution_strategy_tag, scan_monoid_op_tag, scan_scalar_carrier_tag, scan_semiring_tag};
import zir.patch.{patch_edit_kind_from_tag, patch_edit_kind_tag, patch_key_presence_from_tag, patch_key_presence_tag, patch_op_kind_from_tag, patch_op_kind_tag, patch_target_kind_from_tag, patch_target_kind_tag};
import zir.remap.{zir_catalog_entry_from_number, zir_catalog_entry_number};
import zir.theta.{theta_loop_kind_from_tag, theta_loop_kind_tag};
import zir.reuse_loop_types.{closure_alloc_mode_from_tag, closure_alloc_mode_tag, reuse_dispatch_kind_from_tag, reuse_dispatch_kind_tag, reuse_scope_from_tag, reuse_scope_tag, trmc_hole_op_from_tag, trmc_hole_op_tag};
import zir.share.{promote_kind_tag};

main() -> int {
  ok_prim = loop t {
    initial .cnt = 0;
    while t <= 135;
    cnt' = match prim_from_simple_tag(t) {
      #none -> cnt,
      p -> match prim_simple_meta(p) {
        #none -> cnt,
        meta -> match prim_from_simple_text(meta.name) {
          #none -> cnt,
          p2 -> match prim_simple_meta(p2) { #none -> cnt, m2 -> if meta.tag == t && m2.tag == t && m2.name == meta.name then cnt + 1 else cnt },
        },
      },
    };
  }.cnt;
  ok_scan = scan_direction_tag(#exclusive) == 2 && scan_scalar_carrier_tag(#array) == 8
    && scan_monoid_op_tag(#concat) == 11 && scan_semiring_tag(#orAnd) == 5
    && scan_execution_strategy_tag(#sequentialLeftToRight) == 3 && blelloch_phase_tag(#sequentialStep) == 6;
  ok_patch = patch_op_kind_from_tag(patch_op_kind_tag(#splice)) == #splice && patch_op_kind_from_tag(99) == #none
    && patch_target_kind_from_tag(patch_target_kind_tag(#functionOverride)) == #functionOverride
    && patch_edit_kind_from_tag(patch_edit_kind_tag(#update)) == #update
    && patch_key_presence_from_tag(patch_key_presence_tag(#dynamic)) == #dynamic;
  ok_remap = match zir_catalog_entry_from_number(zir_catalog_entry_number(#bitSwizzleAffine)) { #some(#bitSwizzleAffine) -> true, _ -> false }
    && match zir_catalog_entry_from_number(0) { #none -> true, _ -> false };
  ok_theta = match theta_loop_kind_from_tag(theta_loop_kind_tag(#forParallelFam)) { #some(#forParallelFam) -> true, _ -> false };
  ok_reuse = match reuse_scope_from_tag(reuse_scope_tag(#recursiveFunc)) { #some(#recursiveFunc) -> true, _ -> false }
    && match reuse_dispatch_kind_from_tag(reuse_dispatch_kind_tag(#staticUnconditionalInPlace)) { #some(#staticUnconditionalInPlace) -> true, _ -> false }
    && match trmc_hole_op_from_tag(trmc_hole_op_tag(#reverseReconstruct)) { #some(#reverseReconstruct) -> true, _ -> false }
    && match closure_alloc_mode_from_tag(closure_alloc_mode_tag(#frameCallable)) { #some(#frameCallable) -> true, _ -> false }
    && promote_kind_tag(#portChannelEscape) == 5;
  if ok_prim == 124 && ok_scan && ok_patch && ok_remap && ok_theta && ok_reuse then 5201 else 0
}
"#,
    )?;
    assert_4way_and_clean_elf("idiom_zir_p2_bimaps", &src, "int:5201")
}

#[test]
fn test_03_four_way_rc1_arena_and_merkle_parity_and_elf() -> TestRes {
    let src = link_selfhost_driver(
        "idiom_zir_p2_rc1",
        r#"
import intern.interner.{sym_id};
import zir.rec.eval_arena.{euler_arena_new, euler_arena_try_alloc};
import zir.hash.merkle_ops.{trie_alloc_node};
import zir.hash.merkle.{func_digest_trie_new};

main() -> int {
  a_res = loop i {
    initial .a = euler_arena_new();
    initial .ok = true;
    while i < 32 && ok;
    match euler_arena_try_alloc(a, 0, sym_id(i), []) {
      #err(_) -> { ok' = false; },
      (a2, id) -> { a' = a2; ok' = id == i; },
    };
  };
  t_res = loop i {
    initial .t = func_digest_trie_new();
    initial .ok = true;
    while i < 32 && ok;
    (t2, id) = trie_alloc_node(t, #free(i));
    t' = t2;
    ok' = id == i;
  };
  if a_res.ok && a_res.a.nodes.len == 32 && t_res.ok && t_res.t.nodes.len == 32 then 5202 else 0
}
"#,
    )?;
    assert_4way_and_clean_elf("idiom_zir_p2_rc1", &src, "int:5202")
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let bench_src = link_selfhost_driver(
        "pmu_zir_p2",
        r#"
import zir.prim_meta.{prim_from_simple_tag, prim_from_simple_text};
import zir.remap.{zir_catalog_entry_from_number};
import intern.interner.{sym_id};
import zir.rec.eval_arena.{euler_arena_new, euler_arena_try_alloc};

bench_bimap_o1(n: int) -> int {
  base = n mod 40;
  loop i {
    initial .acc = 0;
    while i < 128;
    tag = (base + i) mod 130;
    hit_t = match prim_from_simple_tag(tag) { #none -> 0, _ -> 1 };
    hit_c = match zir_catalog_entry_from_number((tag mod 12) + 1) { #some(_) -> 1, #none -> 0 };
    hit_s = match prim_from_simple_text("set-union") { #none -> 0, _ -> 1 };
    acc' = acc + hit_t + hit_c + hit_s;
  }.acc
}

bench_arena_rc1_on(n: int) -> int {
  res = loop i {
    initial .a = euler_arena_new();
    while i < n;
    a' = match euler_arena_try_alloc(a, 0, sym_id(i), []) { #err(_) -> a, (a2, _) -> a2 };
  };
  res.a.nodes.len
}
"#,
    )?;
    let u = JitBench::compile("pmu_zir_p2", &bench_src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let f_o1 = u.fid("bench_bimap_o1")?;
    let r_o1 = check_scaling(
        "zir_p2_bimap_lookup_o1",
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

    let f_on = u.fid("bench_arena_rc1_on")?;
    let mut check_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(u.call_n(f_on, &mut check_ctx, 64), 64);
    assert_eq!(check_ctx.heap.live_objects(), 0);
    assert_eq!(check_ctx.heap.unique_poison_trips(), 0);
    let r_on = check_scaling_fresh(
        "zir_p2_euler_arena_rc1_o_n",
        128,
        5,
        |n| (RtContext::new(DEFAULT_STACK_LIMIT), n as i64),
        |(mut c, n)| black_box(u.call_n(f_on, &mut c, n)),
    )?;
    assert_pmu(
        &r_on,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn test_05_pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quad_lcg_o_n2",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut st: u64 = (n as u64).wrapping_mul(6364136223846793005).wrapping_add(1);
            let mut acc: i64 = 0;
            for _ in 0..n {
                for _ in 0..n {
                    st = st
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    acc = acc.wrapping_add(black_box((st >> 33) as i64));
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
