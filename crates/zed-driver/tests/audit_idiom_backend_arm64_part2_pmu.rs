//! Idiomatic zero-magic audit for `zed/backend/arm64_full` Lowering, MOp, Constant-Time Verify,
//! and Superopt passes (`lower*`, `mop_rules`, `mop_verify`, `ct_verify*`, `superopt*`):
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! zero live heap objects and zero poison trips under `ZED_RT_ASSERT_UNIQUE=1`, and Core-0
//! hardware-PMU `1x -> 8x` scaling (`MustAllocate` + `ExpectZero`) with fail-closed negative
//! controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `UnexpectedZeroBytes`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};
const O1_CAP: f64 = 1.5;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn load_linked_file(rel_from_repo: &str) -> Result<String, Box<dyn Error>> {
    let p = repo_root().join(rel_from_repo);
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&p, &pkg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn link_arm64_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed_idiom_arm64_p2_{tag}_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let src_dir = repo_root().join("zed/backend/arm64_full");
    fs::copy(src_dir.join("zed.manifest"), dir.join("zed.manifest"))?;
    for ent in fs::read_dir(&src_dir)? {
        let ent = ent?;
        let p = ent.path();
        if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, dir.join(ent.file_name()))?;
        }
    }
    let entry = dir.join("_audit_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_source(label: &str, src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let mut fids = Vec::with_capacity(names.len());
        for &nm in names {
            let sym = unit
                .interner
                .get(nm)
                .ok_or_else(|| format!("missing `{nm}`"))?;
            let fid = res
                .residual_module
                .funcs
                .iter_enumerated()
                .find_map(|(id, f)| (f.name == sym).then_some(id))
                .ok_or_else(|| format!("missing residual func `{nm}`"))?;
            fids.push((nm.to_string(), fid));
        }
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fids })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        self.fids
            .iter()
            .find_map(|(n, id)| (n == name).then_some(*id))
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

struct CfgFixture {
    ctx: RefCell<RtContext>,
    ir: Option<OwnedWord>,
}

impl CfgFixture {
    fn new(cm: &CompiledMod, build_fid: FuncId, n: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg = OwnedWord::int(n as i64);
        let ir = cm
            .jit
            .call_func_owned(build_fid, &mut ctx, &[&arg])
            .unwrap_or_else(|e| unreachable!("build_cfg({n}) failed: {e:?}"));
        Self {
            ctx: RefCell::new(ctx),
            ir: Some(ir),
        }
    }
}

impl Drop for CfgFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(ir) = self.ir.take() {
            assert!(ctx.heap.release(ir).is_ok(), "CfgFixture release failed");
        }
        assert_eq!(ctx.heap.live_objects(), 0, "CfgFixture heap leak");
        assert_eq!(ctx.heap.unique_poison_trips(), 0, "CfgFixture poison trip");
    }
}

struct IntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl IntFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

impl Drop for IntFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        assert_eq!(ctx.heap.live_objects(), 0, "IntFixture heap leak");
        assert_eq!(ctx.heap.unique_poison_trips(), 0, "IntFixture poison trip");
    }
}

fn call_owned_int(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, arg: &OwnedWord) -> i64 {
    let out = jit
        .call_func_owned(fid, ctx, &[arg])
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .unwrap_or(0);
    assert!(ctx.heap.release(out).is_ok(), "result release failed");
    black_box(val)
}

fn verify_4way_source(tag: &str, src: &str, expected: Option<&str>) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{tag}");
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical, "{tag}");
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "{tag}");
    if let Some(want) = expected {
        assert_eq!(rep.aot_canonical, format!("int:{want}"), "{tag}");
    }
    assert!(
        rep.aot_size_bytes > 0 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} B >= {} B",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert!(
        rep.max_check_executions <= 1,
        "{tag}: max_check_executions={} > 1",
        rep.max_check_executions
    );
    Ok(())
}

const PART2_SUPEROPT_DRIVER: &str = r#"
import superopt.{
  A64_LOGIC,
  arm64_encode_add_sub_lsl,
  arm64_encode_csneg,
  arm64_encode_extr_ror,
  arm64_encode_logic_not,
  arm64_encode_ubfx,
  test_arm64_dit_and_bitfield_superopt,
  test_arm64_shifted_alu_and_mul_superopt,
};
import superopt_peephole.{arm64_superopt_roundtrip_check};

probe_o1_superopt(n: int) -> int {
  r = n mod 16;
  w1 = arm64_encode_add_sub_lsl(false, r, 1, 2, 3);
  w2 = arm64_encode_logic_not(A64_LOGIC[#bic], r, 1, 2, 0);
  w3 = arm64_encode_csneg(r, 1, 2, 10);
  w4 = arm64_encode_ubfx(r, 1, 8, 8);
  w5 = arm64_encode_extr_ror(r, 1, 16);
  bitXor(bitXor(w1, w2), bitXor(w3, bitXor(w4, w5)))
}

main() -> int {
  sup1 = if test_arm64_shifted_alu_and_mul_superopt() then 1 else 0;
  sup2 = if test_arm64_dit_and_bitfield_superopt() then 1 else 0;
  rt9 = if arm64_superopt_roundtrip_check() == 9 then 1 else 0;
  sup1 * 100 + sup2 * 10 + rt9
}
"#;

const PART2_MOP_CT_DRIVER: &str = r#"
import consts.{A64_OP, A64_REG};
import ct_verify.{verify_ct_dit};
import encode.{encode_inst, mk_inst};
import lower_step.{RELOC_KIND, SYM_ID, reloc_call26, reloc_jump26, reloc_page21, reloc_pageoff12, sym_rodata};
import mop_verify.{lower_arm_to_mops, verify_meets_with_relocs};

main() -> int {
  rel_ok = if reloc_call26() == RELOC_KIND[#call26]
    && reloc_jump26() == RELOC_KIND[#jump26]
    && reloc_page21() == RELOC_KIND[#page21]
    && reloc_pageoff12() == RELOC_KIND[#pageoff12]
    && sym_rodata() == SYM_ID[#rodata] then 1 else 0;
  w_bl = mk_inst(A64_OP[#bl], 0, 0, 0, 0, 16, 0, 0);
  mop_ok = if lower_arm_to_mops(w_bl).len == 1 then 1 else 0;
  dit_words = [
    encode_inst(mk_inst(A64_OP[#msr_dit], 0, 0, 0, 0, 1, 0, 0)),
    encode_inst(mk_inst(A64_OP[#add_reg], 0, 0, 1, 0, 0, 0, 0)),
    encode_inst(mk_inst(A64_OP[#msr_dit], 0, 0, 0, 0, 0, 0, 0)),
    encode_inst(mk_inst(A64_OP[#ret], 0, A64_REG[#lr], 0, 0, 0, 0, 0)),
  ];
  m_ok = if verify_meets_with_relocs(dit_words, []).ok then 1 else 0;
  ct_ok = if verify_ct_dit(dit_words, 1).ok then 1 else 0;
  rel_ok * 1000 + m_ok * 100 + ct_ok * 10 + mop_ok
}
"#;

#[test]
fn audit_arm64_part2_4way_parity_and_aot_budget() -> TestRes {
    let sup_src = link_arm64_driver("part2_sup", PART2_SUPEROPT_DRIVER)?;
    verify_4way_source("arm64_part2_superopt_4way", &sup_src, Some("111"))?;
    let mop_src = link_arm64_driver("part2_mop", PART2_MOP_CT_DRIVER)?;
    verify_4way_source("arm64_part2_mop_ct_4way", &mop_src, Some("1111"))?;
    Ok(())
}

#[test]
fn audit_arm64_part2_pmu_linear_scaling() -> TestRes {
    let lib_src = load_linked_file("zed/backend/arm64_full/lib.zed")?;
    let cm = CompiledMod::compile_source(
        "arm64_full_lib_pmu",
        &lib_src,
        &["bench_build_cfg", "bench_lower_and_emit"],
    )?;
    let f_build = cm.fid("bench_build_cfg")?;
    let f_lower = cm.fid("bench_lower_and_emit")?;

    let rep = check_scaling(
        "arm64_part2_lower_meets_emit",
        40,
        5,
        |n| CfgFixture::new(&cm, f_build, n),
        |fix| {
            let mut ctx = fix.ctx.borrow_mut();
            let ir = fix.ir.as_ref().unwrap_or_else(|| unreachable!());
            let sz = call_owned_int(&cm.jit, f_lower, &mut ctx, ir);
            assert!(sz > 0, "bench_lower_and_emit returned 0");
        },
    )?;
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "work ratio {:.2}x > {:.2}x",
        rep.work_ratio,
        LINEAR_CAP
    );
    assert!(
        rep.bytes_ratio.ok_or("missing bytes_ratio")? <= LINEAR_CAP,
        "bytes ratio {:?} > {:.2}x",
        rep.bytes_ratio,
        LINEAR_CAP
    );
    Ok(())
}

#[test]
fn audit_arm64_part2_pmu_o1_expect_zero() -> TestRes {
    let drv_src = link_arm64_driver("part2_o1", PART2_SUPEROPT_DRIVER)?;
    let cm = CompiledMod::compile_source("arm64_part2_o1", &drv_src, &["probe_o1_superopt"])?;
    let f_probe = cm.fid("probe_o1_superopt")?;

    let rep = check_scaling(
        "arm64_part2_o1_superopt_const_maps",
        1024,
        5,
        IntFixture::new,
        |fix| {
            let mut ctx = fix.ctx.borrow_mut();
            let _ = call_owned_int(&cm.jit, f_probe, &mut ctx, &fix.arg);
        },
    )?;
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(rep.bytes_small, 0, "expected 0 B at 1x");
    assert_eq!(rep.bytes_large, 0, "expected 0 B at 8x");
    Ok(())
}

#[test]
fn audit_arm64_part2_pmu_negative_controls() -> TestRes {
    let quad = check_scaling(
        "arm64_part2_neg_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let unexp_alloc = check_scaling(
        "arm64_part2_neg_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        unexp_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let unexp_zero = check_scaling(
        "arm64_part2_neg_unexpected_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc);
        },
    )?;
    assert!(matches!(
        unexp_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
