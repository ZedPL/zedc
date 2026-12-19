//! Idiomatic zero-magic sweep audit for `zed/backend/x64_full/{lower*,mop*,superopt*,tests*}.zed`:
//!
//! Verifies:
//! 1. Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, zero bare `m.flag == 1`/`!= 1`
//!    discriminants in `mop_*.zed`, 0-drift `CanonFmt(DotAssign)`).
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `debug_bytes == 0`, `0` RPATHs, `0` compiler symbols) across lowering, MOp/CT
//!    verification, superopt peepholes, and Lemire tier checks.
//! 3. Core-0 Hardware-PMU `1x -> 8x` scaling (`live_objects() == 0`, `unique_poison_trips() == 0`,
//!    explicit `BytesExpectation`) plus all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

mod ump_pure_zed_backends_support;

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use ump_pure_zed_backends_support::{
    TempDirGuard, link_and_compile_dot, repo_root, stage_backend_driver,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, format_source_with_mode,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const PMU_RUNS: usize = 5;

const TARGET_FILES: [&str; 13] = [
    "zed/backend/x64_full/lower.zed",
    "zed/backend/x64_full/lower_bigint.zed",
    "zed/backend/x64_full/lower_clever.zed",
    "zed/backend/x64_full/lower_ops.zed",
    "zed/backend/x64_full/mop_checks.zed",
    "zed/backend/x64_full/mop_lower.zed",
    "zed/backend/x64_full/mop_verify.zed",
    "zed/backend/x64_full/superopt.zed",
    "zed/backend/x64_full/superopt_peephole.zed",
    "zed/backend/x64_full/superopt_peephole_core.zed",
    "zed/backend/x64_full/superopt_test.zed",
    "zed/backend/x64_full/tests_lemire_tiers.zed",
    "zed/backend/x64_full/tests_lemire_tiers_pmu.zed",
];

fn verify_four_way_unit(tag: &str, src: &str, cu: &CompiledUnit, expected: &str) -> TestRes {
    let fname = format!("{tag}.zed");
    let rep = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    for tier in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(tier, expected, "[{tag}] 4-way canonical mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.path().join(tag);
    let _ = build_aot(cu, &BuildConfig::new(&bin))?;
    let elf = fs::read(&bin)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    let run = Command::new(&bin).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    eprintln!(
        "[{tag}] 4-way PASS ({expected}), stripped AOT ELF={} B (< 1 MB), debug=0, syms=0",
        audit.total_bytes,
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
            DotAssign,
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
        let Ok(w) = self.jit.call_func_owned(fid, ctx, &[&arg]) else {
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
        rep.bytes_large,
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
fn test_01_hygiene_zero_magic_loc_cols_and_canon_fmt() -> TestRes {
    let root = repo_root();
    for rel in TARGET_FILES {
        let src = fs::read_to_string(root.join(rel))?;
        let lines = src.lines().count();
        assert!(lines <= 500, "{rel}: exceeds 500 LOC ({lines})");
        assert!(!src.contains(".filter("), "{rel}: uses banned `.filter(`");
        for (idx, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel}:{}: exceeds 110 cols ({})",
                idx + 1,
                line.chars().count()
            );
            let trimmed = line.trim();
            if rel.contains("/mop_") && !trimmed.starts_with("//") {
                assert!(
                    !trimmed.contains("m.flag == 1") && !trimmed.contains("m.flag != 1"),
                    "{rel}:{}: bare integer MOp flag discriminant",
                    idx + 1
                );
            }
        }
        let fmt = format_source_with_mode(rel, &src, DotAssign)?;
        assert_eq!(fmt.formatted, src, "{rel}: not formatted with `zedc fmt`");
    }
    eprintln!(
        "[test_01] {}/{} PASS (OVER_500=0, OVER_110=0, 0-drift fmt)",
        TARGET_FILES.len(),
        TARGET_FILES.len()
    );
    Ok(())
}

#[test]
fn test_02_four_way_superopt_and_mop_parity_and_elf() -> TestRes {
    let drv = r#"
import encode.{encode_inst};
import inst.{OP, REG, inst_rr, inst_zero, mk_inst};
import isa_tiers.{TIER_BASELINE_MASK};
import lower_bigint.{BI_RELOC, is_checked_int_op, reloc_helper_sym_name};
import mop_lower.{MOP, MOP_FLAG, MOP_REG, isa_lower_x64_to_mops};
import mop_verify.{verify_machine_code};
import superopt_peephole.{x64_superopt_roundtrip_check};
import superopt_test.{
  test_x64_bmi_and_doit_superopt,
  test_x64_lea_superopt_and_negative_controls,
  test_x64_part_c_mov_eax_imm32_unsigned_fix,
};
import x64_abi_consts.{ABI};

append_b(dst: [int], src: [int]) -> [int] = loop i {
  initial .out = dst;
  while i < src.len;
  out' = out.push(src[i] else #outOfBounds -> 0);
}.out;

main() -> int {
  s_ok = test_x64_part_c_mov_eax_imm32_unsigned_fix()
    && test_x64_lea_superopt_and_negative_controls()
    && test_x64_bmi_and_doit_superopt()
    && x64_superopt_roundtrip_check() == 7;
  bi_ok = is_checked_int_op(0) == false
    && reloc_helper_sym_name(BI_RELOC[#sym_add]) == "s1_int_add_slow"
    && reloc_helper_sym_name(BI_RELOC[#sym_cmp]) == "s1_int_cmp_slow";
  z_mops = isa_lower_x64_to_mops(inst_rr(OP[#xor_rr], REG[#rax], REG[#rax]), 0, 3);
  mop_ok = z_mops.len == 2
    && (z_mops[0] else #outOfBounds -> mk_mop_fallback()).flag == MOP_FLAG[#const]
    && (z_mops[0] else #outOfBounds -> mk_mop_fallback()).src1 == MOP_REG[#none];
  seq = [
    mk_inst(OP[#push_r], 0, REG[#rbp], 0, 0, 0, 0, 0),
    inst_rr(OP[#mov_rr], REG[#rbp], REG[#rsp]),
    inst_rr(OP[#xor_rr], REG[#rax], REG[#rax]),
    mk_inst(OP[#pop_r], REG[#rbp], 0, 0, 0, 0, 0, 0),
    inst_zero(OP[#ret]),
  ];
  code = loop k {
    initial .b: [int] = [];
    while k < seq.len;
    ins = seq[k] else #outOfBounds -> inst_zero(OP[#nop]);
    b' = match encode_inst(ins) { #invalidInst -> b, bs -> append_b(b, bs) };
  }.b;
  v_ok = match verify_machine_code(code, [], TIER_BASELINE_MASK, true, ABI[#ct_secret_rdi_mask], 0) {
    #decodeError -> false,
    #isaViolation -> false,
    #meetsViolation -> false,
    #ctViolation -> false,
    rep -> rep.inst_count == 5 && rep.wipe_count == 1 && rep.branch_count == 0,
  };
  if s_ok && bi_ok && mop_ok && v_ok then 6201 else 0
}

mk_mop_fallback() = isa_lower_x64_to_mops(inst_zero(OP[#ud2]), 0, 2)[0]
  else #outOfBounds -> isa_lower_x64_to_mops(inst_zero(OP[#ret]), 0, 1)[0];
"#;
    let (_tmp, entry) = stage_backend_driver("zed/backend/x64_full", "x64_p2_superopt_mop", drv)?;
    let (src, cu) = link_and_compile_dot("x64_p2_superopt_mop", &entry)?;
    verify_four_way_unit("x64_p2_superopt_mop", &src, &cu, "int:6201")
}

#[test]
fn test_03_four_way_lemire_tiers_and_lower_parity_and_elf() -> TestRes {
    let drv = r#"
import tests_lemire_tiers.{
  x64_full_bimap_involution_and_roundtrip,
  x64_full_evex_invalid_ll_and_non_evex_rejected,
  x64_full_evex_vl_decoupled_from_zmm512,
  x64_full_evex_vl_encode_decode_roundtrip,
  x64_full_pshufb_ssse3_gating,
};

main() -> int = if x64_full_pshufb_ssse3_gating()
  && x64_full_evex_vl_decoupled_from_zmm512()
  && x64_full_evex_vl_encode_decode_roundtrip()
  && x64_full_evex_invalid_ll_and_non_evex_rejected()
  && x64_full_bimap_involution_and_roundtrip() then 6202 else 0;
"#;
    let (_tmp, entry) = stage_backend_driver("zed/backend/x64_full", "x64_p2_lemire_tiers", drv)?;
    let (src, cu) = link_and_compile_dot("x64_p2_lemire_tiers", &entry)?;
    verify_four_way_unit("x64_p2_lemire_tiers", &src, &cu, "int:6202")
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let drv = r#"
import inst.{REG};
import isa_tiers.{TIER_V3_PLUS_MASK};
import superopt.{BMI, x64_lower_bmi_idiom, x64_lower_mul_const};
import tests_lemire_tiers_pmu.{bench_o1_evex_vl_and_ssse3_gate};

bench_o1_tier_probe(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < 64;
    acc' = acc + bench_o1_evex_vl_and_ssse3_gate(n + i);
  }.acc
}

bench_linear_superopt_emit(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    m_len = match x64_lower_mul_const(REG[#rax], REG[#rcx], 45) {
      #noMatch -> 0,
      #invalidInst -> 0,
      bs -> bs.len,
    };
    b_len = match x64_lower_bmi_idiom(TIER_V3_PLUS_MASK, BMI[#rorx], REG[#rax], REG[#rcx], 0, 13) {
      #unsupportedIsa -> 0,
      #invalidInst -> 0,
      bs -> bs.len,
    };
    acc' = acc + m_len + b_len;
  }.acc
}
"#;
    let (_tmp, entry) = stage_backend_driver("zed/backend/x64_full", "x64_p2_pmu", drv)?;
    let (src, _cu) = link_and_compile_dot("x64_p2_pmu", &entry)?;
    let bench = JitBench::compile("x64_p2_pmu.zed", &src)?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let f_o1 = bench.fid("bench_o1_tier_probe")?;
    let r_o1 = check_scaling(
        "x64_p2_tier_probe_o1",
        64,
        PMU_RUNS,
        |n| n as i64,
        |&n| bench.call_n(f_o1, &mut ctx, n),
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_pmu(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;

    let f_lin = bench.fid("bench_linear_superopt_emit")?;
    let mut check_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let _ = bench.call_n(f_lin, &mut check_ctx, 64);
    assert_eq!(check_ctx.heap.live_objects(), 0);
    assert_eq!(check_ctx.heap.unique_poison_trips(), 0);
    let r_lin = check_scaling_fresh(
        "x64_p2_superopt_emit_o_n",
        64,
        PMU_RUNS,
        |n| (RtContext::new(DEFAULT_STACK_LIMIT), n as i64),
        |(mut c, n)| black_box(bench.call_n(f_lin, &mut c, n)),
    )?;
    assert_pmu(
        &r_lin,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn test_05_pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quad_o_n2",
        64,
        PMU_RUNS,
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
        PMU_RUNS,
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
        PMU_RUNS,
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
