//! Idiomatic zero-magic audit for `zed/selfhost/zir/**`: hygiene (`OVER_500 = 0`, 0 `.filter(`,
//! 0-drift `CanonFmt`), 4-way `< 1 MB` stripped ELF parity, Core-0 PMU scaling + negative controls.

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

type Res<T = ()> = Result<T, Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";

const TARGETS: [(&str, &str); 12] = [
    ("par_fold_flags.zed", "PAR_FOLD_OP = {"),
    ("port_ops.zed", "PORT_SYNC_OP = {"),
    ("attached_plans.zed", "COLL_PATCH_FLAG = {"),
    ("intrinsics.zed", "INTRINSIC_WIRE_TAG = {"),
    ("ml_kernel_fusion.zed", "ML_PLAN_TAG = {"),
    ("reuse_loop_trmc_purity_prim.zed", "type PrimTyClass ="),
    ("scan_hash.zed", "SCAN_ID_TAG = {"),
    ("keypath_codec.zed", "LINEAGE_TRANSFORM_TAG = {"),
    ("remap_codec_tags.zed", "REMAP_DETAIL_TAG = {"),
    ("remap_codec.zed", "REMAP_DETAIL_TAG["),
    ("remap_codec_dec.zed", "REMAP_DETAIL_TAG.inv["),
    ("stream_ir_codec_ops.zed", "STREAM_MAP_OP_TAG = {"),
];

struct TmpDir(PathBuf);
impl TmpDir {
    fn new(tag: &str) -> Res<Self> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("zed_id_zir_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d)?;
        Ok(Self(fs::canonicalize(&d)?))
    }
}
impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn copy_zed(src: &Path, dst: &Path) -> Res {
    fs::create_dir_all(dst)?;
    for e in fs::read_dir(src)? {
        let p = e?.path();
        let d = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_zed(&p, &d)?;
        } else if p.extension().and_then(|x| x.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_driver(tag: &str, entry_src: &str) -> Res<String> {
    let dir = TmpDir::new(tag)?;
    fs::write(dir.0.join("zed.manifest"), MANIFEST)?;
    let sh = repo_root().join("zed/selfhost");
    for lib in ["hash", "num", "span", "ds", "intern", "zir"] {
        copy_zed(&sh.join(lib), &dir.0.join(lib))?;
    }
    let entry = dir.0.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn assert_4way_elf(tag: &str, src: &str, expected: &str) -> Res {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    for t in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(t, expected, "[{tag}] 4-way mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let tmp = TmpDir::new(tag)?;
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
    fn compile(label: &str, src: &str) -> Res<Self> {
        let unit = compile_source_with_mode(
            label,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "{label}: {}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }
    fn fid(&self, name: &str) -> Res<FuncId> {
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

fn assert_pmu(rep: &ScalingReport, wexp: WorkExpectation, bexp: BytesExpectation, cap: f64) -> Res {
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
        "{}: > {cap:.2}x",
        rep.name
    );
    Ok(())
}

#[test]
fn test_01_hygiene_loc_fmt_and_zero_magic_regression() -> Res {
    let base = repo_root().join("zed/selfhost/zir");
    for (file, sentinel) in TARGETS {
        let src = fs::read_to_string(base.join(file))?;
        assert!(src.lines().count() <= 500, "{file}: >500 LOC");
        assert!(!src.contains(".filter("), "{file}: banned `.filter(`");
        assert!(src.contains(sentinel), "{file}: missing `{sentinel}`");
        assert_eq!(
            format_source_with_mode(file, &src, SyntaxMode::DotAssign)?.formatted,
            src,
            "{file}: fmt drift"
        );
    }
    Ok(())
}

#[test]
fn test_02_four_way_flags_intrinsics_port_ops_and_ml_parity() -> Res {
    let src = link_driver(
        "idiom_zir_core",
        r#"
import zir.attached_plans.{COLL_PATCH_FLAG, coll_patch_flag_may_update, coll_patch_flag_splice};
import zir.intrinsics.{CPU_FEAT_BIT, cpu_feat_avx2, cpu_feat_x86_v4_plus, intrinsic_all, intrinsic_canonical_name, intrinsic_category, intrinsic_from_canonical, intrinsic_from_u16, intrinsic_signature, intrinsic_to_u16};
import zir.ml_kernel_fusion.{ML_PLAN_TAG, ReduceFusionPlan, phys_dim_eq, phys_dim_meter, phys_dim_per, phys_dim_second, phys_dim_times, reduce_fusion_plan_digest, reduce_fusion_plan_validate};
import zir.par_fold_flags.{PAR_FOLD_CARRIER, PAR_FOLD_OP, PAR_FOLD_POLICY, ParFoldFlags, par_fold_flags_decode, par_fold_flags_encode};
import zir.port_ops.{PORT_SYNC_OP, is_store_txn_borrower, is_store_txn_consumer, op_store_commit};

main() -> int {
  f = ParFoldFlags(op: PAR_FOLD_OP[#bitXor], policy: PAR_FOLD_POLICY[#exactF64], carrier: PAR_FOLD_CARRIER[#f64], empty_returns_atom: true);
  ok_pf = match par_fold_flags_decode(par_fold_flags_encode(f)) { #some(d) -> d.op == 9 && d.policy == 2 && d.carrier == 2 && d.empty_returns_atom, #none -> false }
    && match par_fold_flags_decode(512) { #none -> true, #some(_) -> false };

  all = intrinsic_all();
  ok_intr = loop i {
    initial .ok = all.len == 26; while i < all.len && ok;
    id = all[i] else #outOfBounds -> #bitPopcount;
    u = intrinsic_to_u16(id);
    r1 = match intrinsic_from_u16(u) { #none -> false, x -> x == id };
    r2 = match intrinsic_from_canonical(intrinsic_canonical_name(id)) { #none -> false, x -> x == id };
    ok' = u == i && r1 && r2 && intrinsic_signature(id).params.len >= 1;
  }.ok && cpu_feat_avx2() == shl(1, CPU_FEAT_BIT[#avx2]) && cpu_feat_x86_v4_plus() > 0 && intrinsic_category(#mathFma) == #exactFpMath
    && match intrinsic_from_u16(99) { #none -> true, _ -> false } && match intrinsic_from_canonical("nope") { #none -> true, _ -> false };

  ok_port = is_store_txn_consumer(op_store_commit()) && is_store_txn_borrower(PORT_SYNC_OP[#storePut])
    && match PORT_SYNC_OP.inv[81] { #netTcpRecvBytes -> true, _ -> false }
    && coll_patch_flag_splice() == COLL_PATCH_FLAG[#splice] && coll_patch_flag_may_update() == 32;

  p = ReduceFusionPlan(buffer: 0, producer: #none, consumers: [1], levels: [0], kind: #softmaxWeighted, schedule: #leveledRemat, passes_before: 3, passes_after: 1, buffer_eliminated: true, tile: 64, nest_depth: 1);
  v_dim = phys_dim_per(phys_dim_meter(), phys_dim_second());
  ok_ml = ML_PLAN_TAG[#reduce] == 0xA2 && match reduce_fusion_plan_validate(p) { #ok -> true, _ -> false }
    && reduce_fusion_plan_digest(p).as_bytes != reduce_fusion_plan_digest(p with { schedule = #leveledBuffered }).as_bytes
    && phys_dim_eq(phys_dim_times(v_dim, phys_dim_second()), phys_dim_meter());
  if ok_pf && ok_intr && ok_port && ok_ml then 5201 else 0
}
"#,
    )?;
    assert_4way_elf("idiom_zir_core", &src, "int:5201")
}

#[test]
fn test_03_four_way_codecs_and_scan_hash_parity() -> Res {
    let src = link_driver(
        "idiom_zir_codecs",
        r#"
import zir.codec_bin_dec_reader.{bin_reader_new};
import zir.keypath.{LineageTransform};
import zir.keypath_codec.{read_transform, write_transform};
import zir.remap.{BitSwizzleDetail};
import zir.remap_codec_tags.{REMAP_DETAIL_TAG, decode_grade, decode_inv, encode_grade, encode_inv, read_bit_swizzle_detail, write_bit_swizzle_detail};
import zir.scan_hash.{compute_scan_plan_digest};
import hash.hasher.{hasher_new};
import zir.scan_plan.{ScanAlgebraicProof, ScanPlan};
import zir.stream_ir_codec_ops.{read_effect, read_fold_op, read_key_extractor, read_map_op, read_order, read_pred_op, write_effect, write_fold_op, write_key_extractor, write_map_op, write_order, write_pred_op};

main() -> int {
  t0: LineageTransform = #repack([2, 0, 1]);
  ok_kp = match read_transform(bin_reader_new(write_transform([], t0))) { #err(_) -> false, (_, #repack(xs)) -> xs.len == 3 && (xs[0] else #outOfBounds -> -1) == 2, _ -> false }
    && match read_transform(bin_reader_new([99])) { #err(#unknownTag(_, _, 99)) -> true, _ -> false };

  bb = write_bit_swizzle_detail([], BitSwizzleDetail(width_bits: 8, basis_masks: [1, 2], inverse_masks: [1, 2], outer_affine: #some(3, 5)));
  ok_rm = (bb[0] else #outOfBounds -> 0) == REMAP_DETAIL_TAG[#bitSwizzle]
    && match decode_inv(bin_reader_new([encode_inv(#finitelyInvertible)])) { #err(_) -> false, (_, #finitelyInvertible) -> true, _ -> false }
    && match decode_grade(bin_reader_new([encode_grade(#proved)])) { #err(_) -> false, (_, #proved) -> true, _ -> false }
    && match read_bit_swizzle_detail(bin_reader_new(bb.slice(1, bb.len))) { #err(_) -> false, (_, #bitSwizzle(d)) -> d.width_bits == 8 && d.basis_masks.len == 2, _ -> false };

  ok_st = match read_order(bin_reader_new(write_order([], #customComparator(42)))) { #ok((_, #customComparator(42))) -> true, _ -> false }
    && match read_effect(bin_reader_new(write_effect([], #mayFailPure(7)))) { #ok((_, #mayFailPure(7))) -> true, _ -> false }
    && match read_map_op(bin_reader_new(write_map_op([], #keyAffine(3, -1)))) { #ok((_, #keyAffine(3, -1))) -> true, _ -> false }
    && match read_pred_op(bin_reader_new(write_pred_op([], #valueModEq(8, 3)))) { #ok((_, #valueModEq(8, 3))) -> true, _ -> false }
    && match read_key_extractor(bin_reader_new(write_key_extractor([], #modBucket(16)))) { #ok((_, #modBucket(16))) -> true, _ -> false }
    && match read_fold_op(bin_reader_new(write_fold_op([], #maxValue))) { #ok((_, #maxValue)) -> true, _ -> false }
    && match read_map_op(bin_reader_new([77])) { #err(#unknownTag(_, _, 77)) -> true, _ -> false };

  laws = ScanAlgebraicProof(associative: true, commutative: true, idempotent: false, has_identity: true, monotone_non_decreasing: false, strictly_increasing: false);
  sp1 = ScanPlan(direction: #inclusive, combiner: #single(#directMonoid(#add, #int)), strategy: #blellochParallel, identity: #intZero, laws:, digest: hasher_new(#zir).finish);
  ok_sh = compute_scan_plan_digest(sp1).as_bytes != compute_scan_plan_digest(sp1 with { identity = #intOne }).as_bytes;
  if ok_kp && ok_rm && ok_st && ok_sh then 5202 else 0
}
"#,
    )?;
    assert_4way_elf("idiom_zir_codecs", &src, "int:5202")
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_zero_leak() -> Res {
    let src = link_driver(
        "pmu_idiom_zir",
        r#"
import zir.codec_bin_dec_reader.{bin_reader_new};
import zir.intrinsics.{INTRINSIC_WIRE_TAG, intrinsic_from_u16, intrinsic_to_u16};
import zir.keypath_codec.{read_transform, write_transform};
import zir.par_fold_flags.{PAR_FOLD_CARRIER, PAR_FOLD_OP, PAR_FOLD_POLICY, ParFoldFlags, par_fold_flags_decode, par_fold_flags_encode};
import zir.port_ops.{PORT_SYNC_OP};
import zir.stream_ir_codec_ops.{read_map_op, write_map_op};

bench_o1_bimap(n: int) -> int {
  k = n mod 26;
  loop i {
    initial .acc = 0; while i < 256;
    tag = (k + i) mod 26;
    v = match intrinsic_from_u16(tag) { #none -> 0, id -> intrinsic_to_u16(id) };
    p = match PORT_SYNC_OP.inv[60 + (tag mod 8)] { #storePut -> 2, _ -> 1 };
    acc' = acc + v + p + INTRINSIC_WIRE_TAG[#mathFma];
  }.acc
}

bench_on_par_fold(n: int) -> int {
  total = n * 32;
  loop i {
    initial .acc = 0; while i < total;
    raw = par_fold_flags_encode(ParFoldFlags(op: PAR_FOLD_OP[#add] + (i mod 11), policy: PAR_FOLD_POLICY[#canonicalTree] + (i mod 3), carrier: PAR_FOLD_CARRIER[#auto] + (i mod 4), empty_returns_atom: (i mod 2) == 1));
    acc' = acc + match par_fold_flags_decode(raw) { #some(d) -> d.op + d.policy, #none -> 0 };
  }.acc
}

bench_on_codec_alloc(n: int) -> int {
  loop i {
    initial .acc = 0; while i < n;
    r1 = match read_map_op(bin_reader_new(write_map_op([], #keyAffine(i + 1, i - 3)))) { #ok((_, #keyAffine(s, o))) -> s - o, _ -> 0 };
    r2 = match read_transform(bin_reader_new(write_transform([], #truncate(i)))) { #err(_) -> 0, (_, #truncate(k)) -> k, _ -> 0 };
    acc' = acc + r1 + r2;
  }.acc
}
"#,
    )?;
    let jb = JitBench::compile("pmu_idiom_zir", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (f_o1, f_pf, f_cd) = (
        jb.fid("bench_o1_bimap")?,
        jb.fid("bench_on_par_fold")?,
        jb.fid("bench_on_codec_alloc")?,
    );
    let r_o1 = check_scaling(
        "zir_bimap_lookup_o1",
        64,
        5,
        |n| n as i64,
        |&n| jb.call_n(f_o1, &mut ctx, n),
    )?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    assert_pmu(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;

    let r_pf = check_scaling(
        "zir_par_fold_flags_o_n",
        64,
        5,
        |n| n as i64,
        |&n| jb.call_n(f_pf, &mut ctx, n),
    )?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    assert_pmu(
        &r_pf,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::ExpectZero,
        HARD_LIMIT_RATIO,
    )?;

    let r_cd = check_scaling_fresh(
        "zir_codec_bimap_o_n",
        64,
        5,
        |n| (RtContext::new(DEFAULT_STACK_LIMIT), n as i64),
        |(mut c, n)| {
            let v = jb.call_n(f_cd, &mut c, n);
            assert_eq!(
                (c.heap.live_objects(), c.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        },
    )?;
    assert_pmu(
        &r_cd,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn test_05_pmu_negative_controls_fail_closed() -> Res {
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
