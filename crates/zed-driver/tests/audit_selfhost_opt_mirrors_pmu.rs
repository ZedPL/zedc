//! Audit of 20 upgraded thin/model-only pure-Zed optimizer mirrors in `zed/selfhost/opt/`:
//! hygiene (`<= 500` LOC, `<= 110` cols, 0 `.filter(`, 0 silent swallowers, 0 RC=2 `.set` traps,
//! 0 `CanonFmt` drift), Rust<->Zed parity + 4-way `< 1 MB` stripped AOT ELF parity under
//! `ZED_RT_ASSERT_UNIQUE=1` (`live_objects() == 0`, `unique_poison_trips() == 0`), and Core-0
//! hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_num::Int;
use zed_opt::{
    BilinearSchemeKind, checked_in_template_cert, eval_bilinear_cert_exact,
    symbolic::NoClosedFormReason,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n";

const UPGRADED_OPT_MIRRORS: &[&str] = &[
    "zed/selfhost/opt/ad_opt/inline_ad_elig.zed",
    "zed/selfhost/opt/bilinear_lower/templates.zed",
    "zed/selfhost/opt/converge/cert.zed",
    "zed/selfhost/opt/cross_fn_fuse_map.zed",
    "zed/selfhost/opt/cse_record_len.zed",
    "zed/selfhost/opt/interproc_arr_domain.zed",
    "zed/selfhost/opt/laws/cryptosafe.zed",
    "zed/selfhost/opt/laws/purity_fuse.zed",
    "zed/selfhost/opt/loop_nest_opt/par_vec_plan.zed",
    "zed/selfhost/opt/newton_fix/poly_ops.zed",
    "zed/selfhost/opt/rec_dp_dom.zed",
    "zed/selfhost/opt/rec_fuse/order.zed",
    "zed/selfhost/opt/rec_fuse_analyze.zed",
    "zed/selfhost/opt/rec_fuse_batch_trmc.zed",
    "zed/selfhost/opt/rpc_cut/verify.zed",
    "zed/selfhost/opt/rpc_cut/zir_bridge.zed",
    "zed/selfhost/opt/rpc_cut/zir_bridge_wire.zed",
    "zed/selfhost/opt/sm_fuse.zed",
    "zed/selfhost/opt/strategy/validate_dag.zed",
    "zed/selfhost/opt/symbolic/integral.zed",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_opt_mir_{tag}_{}_{id}", std::process::id()));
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

fn link_opt_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in [
        "hash", "num", "span", "ds", "intern", "zir", "verify", "opt",
    ] {
        copy_zed_tree(&selfhost.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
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
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: unit.atoms,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT live_objects != 0");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "[{tag}] unique_poison_trips != 0"
    );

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
        "[4way+elf] {tag}: {} ({} B, live=0, poison=0)",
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

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing fn `{name}`").into())
    }

    fn call_i64(&self, sym: SymId, ctx: &mut RtContext, arg: i64) -> Result<i64, Box<dyn Error>> {
        let w = OwnedWord::int(arg);
        let out = self.jit.call_by_name_owned(sym, ctx, &[&w])?;
        let val = out
            .as_ref(&ctx.heap)?
            .as_word()
            .as_int()
            .ok_or("expected int return")?;
        ctx.heap.release(out)?;
        Ok(val)
    }
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[pmu] {} ({:?}): work={:.2}x bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_none_or(|b| b <= PREFERRED_RATIO),
        "{} bytes {:?} > {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.bytes_ratio
    );
    Ok(())
}

fn assert_negative_controls() -> TestRes {
    let quad = check_scaling(
        "neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s
                        .wrapping_mul(1664525)
                        .wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let lin_vs_sub = check_scaling(
        "neg_linear_as_sublinear",
        1024,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(black_box(i as u64));
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        lin_vs_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    let alloc_vs_zero = check_scaling_allocating(
        "neg_alloc_as_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_vs_zero.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    assert!(matches!(
        lin_vs_sub.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}

#[test]
fn audit_01_upgraded_opt_mirrors_hygiene_zero_panic_and_fmt() -> TestRes {
    let root = repo_root();
    assert_eq!(UPGRADED_OPT_MIRRORS.len(), 20);
    for rel in UPGRADED_OPT_MIRRORS {
        assert_ne!(*rel, "zed/selfhost/opt/loop_peel.zed");
        let path = root.join(rel);
        let src = fs::read_to_string(&path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "{rel}: {} LOC > 500", lines.len());
        for (idx, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel}:{} exceeds 110 cols",
                idx + 1
            );
        }
        assert!(!src.contains(".filter("), "{rel}: contains `.filter(`");
        for pat in [
            "else #outOfBounds",
            "else #notFound",
            "else #divByZero",
            "else _ ->",
        ] {
            assert!(!src.contains(pat), "{rel}: contains forbidden `{pat}`");
        }
        let out = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        assert!(
            !out.changed && src == out.formatted,
            "{rel}: CanonFmt drift"
        );
    }
    Ok(())
}

#[test]
fn audit_02_rust_zed_parity_and_four_way_elf() -> TestRes {
    let rust_gauss_cert = checked_in_template_cert(BilinearSchemeKind::GaussComplex3Mul);
    let rust_gauss_out = eval_bilinear_cert_exact(
        &rust_gauss_cert,
        &[Int::from(3), Int::from(5)],
        &[Int::from(7), Int::from(11)],
    )?;
    assert_eq!(rust_gauss_out, vec![Int::from(-34), Int::from(68)]);
    assert_eq!(
        NoClosedFormReason::NotInCarrier.atom_name(),
        "#notInCarrier"
    );
    assert_eq!(
        NoClosedFormReason::NotElementary.atom_name(),
        "#notElementary"
    );

    let driver_src = r##"
import opt.bilinear_lower.templates.{
  bilinear_mul_savings,
  checked_in_template_cert,
  eval_bilinear_cert_exact,
};
import opt.cross_fn_fuse_map.{test_cross_fn_fuse_map};
import opt.interproc_arr_domain.{verify_interproc_arr_domain};
import opt.loop_nest_opt.par_vec_plan.{par_vec_plan_self_test};
import opt.rec_dp_dom.{check_dp_table_budget, compute_nd_strides, flatten_nd_coords};
import opt.sm_fuse.{test_sm_fuse_mirror};
import opt.symbolic.integral.{no_closed_form_atom, test_symbolic_integral};

main() -> int {
  ok_int = test_symbolic_integral()
    && no_closed_form_atom(#notInCarrier) == "#notInCarrier"
    && no_closed_form_atom(#notElementary) == "#notElementary";
  ok_map = test_cross_fn_fuse_map();
  ok_sm = test_sm_fuse_mirror();
  ok_arr = verify_interproc_arr_domain();
  ok_vec = par_vec_plan_self_test();
  strides = compute_nd_strides([4, 5, 6]);
  flat = flatten_nd_coords([2, 3, 4], strides);
  ok_dp = match check_dp_table_budget([64, 64, 16]) { #some(n) -> n == 65536, #none -> false }
    && match check_dp_table_budget([4096, 4096]) { #none -> true, _ -> false }
    && flat == 82;
  cert = checked_in_template_cert(#gaussComplex3Mul);
  gauss_sum = match eval_bilinear_cert_exact(cert, [3, 5], [7, 11]) {
    #certVerification(_) -> -999,
    #invalidProblemSize(_) -> -998,
    #ringIncompatibility(_) -> -997,
    #strictFloatForbidden(_) -> -996,
    #approxFloatUnsupportedScheme(_) -> -995,
    #cryptosafeApproxForbidden -> -994,
    #unsupportedFloatFormat(_) -> -993,
    #budgetBelowUnitRoundoff(_) -> -992,
    #fpTaylorVerification(_) -> -991,
    #complexityFloorViolation(_) -> -990,
    out -> if out.len == 2 && out[0] == -34 && out[1] == 68 {
      out[0] + out[1]
    } else { -989 },
  };
  savings = bilinear_mul_savings(#strassenWinograd2x2) + bilinear_mul_savings(#deGrooteQuat8Mul);
  if ok_int && ok_map && ok_sm && ok_arr && ok_vec && ok_dp && gauss_sum == 34 && savings == 9 {
    100 + gauss_sum + savings
  } else { 0 }
}
"##;
    let linked = link_opt_driver("mirrors_parity", driver_src)?;
    assert_4way_and_clean_elf("opt_mirrors_parity", &linked, "int:143")?;
    Ok(())
}

#[test]
fn audit_03_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    let bench_src = r#"
import opt.bilinear_lower.templates.{bilinear_mul_savings};
import opt.cross_fn_fuse_map.{check_law_eligibility, classify_prim_reduction_algebra, prove_affine_key};
import opt.symbolic.integral.{certify_poly_antiderivative, gcd_pos, integrate_poly_terms};

bench_symbolic_integral(n: int) -> int {
  terms = loop i {
    initial .ts: [(int, int, int)] = [];
    while i < n;
    exp = i mod 7;
    ts*.push(((exp + 1) * 3, 1, exp));
  }.ts;
  match integrate_poly_terms(terms, true) {
    #notInCarrier -> -1,
    #notElementary -> -2,
    #outsideFragment(_) -> -3,
    anti -> if certify_poly_antiderivative(terms, anti) { anti.len } else { -4 },
  }
}

bench_scalar_laws(n: int) -> int {
  inj = prove_affine_key(true, true, false, 1);
  alg = classify_prim_reduction_algebra(#add, true);
  sav = bilinear_mul_savings(#strassenWinograd2x2);
  loop i {
    initial .acc = 0;
    while i < n;
    out = check_law_eligibility(false, false, true, false, inj, alg);
    g = gcd_pos(i + 12, 18);
    add_v = if out == #injectiveStream { g + sav } else { 0 };
    acc' = acc + add_v;
  }.acc
}
"#;
    let linked = link_opt_driver("mirrors_pmu", bench_src)?;
    let jb = JitBench::compile("mirrors_pmu", &linked)?;
    let f_int = jb.sym("bench_symbolic_integral")?;
    let f_laws = jb.sym("bench_scalar_laws")?;

    let rep_int = check_scaling_allocating(
        "selfhost_opt_symbolic_integral",
        2048,
        5,
        |n| {
            (
                n,
                std::cell::RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            )
        },
        |(n, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            let out = jb.call_i64(f_int, &mut ctx, *n as i64).unwrap_or(-1);
            assert_eq!(out, *n as i64);
            assert_eq!(ctx.heap.live_objects(), 0);
            assert_eq!(ctx.heap.unique_poison_trips(), 0);
            black_box(out)
        },
    )?;
    assert_linear(&rep_int, BytesExpectation::MustAllocate)?;

    let mut ctx2 = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep_laws = check_scaling(
        "selfhost_opt_scalar_laws",
        1024,
        5,
        |n| n,
        |&n| {
            let out = jb.call_i64(f_laws, &mut ctx2, n as i64).unwrap_or(-1);
            assert!(out > 0);
            black_box(out)
        },
    )?;
    assert_eq!(ctx2.heap.live_objects(), 0);
    assert_eq!(ctx2.heap.unique_poison_trips(), 0);
    assert_linear(&rep_laws, BytesExpectation::ExpectZero)?;

    assert_negative_controls()?;
    Ok(())
}
