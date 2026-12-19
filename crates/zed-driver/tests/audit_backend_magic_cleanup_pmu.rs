//! Closure audit for §4 backend magic-check & `stage1_driver` flat-constant cleanup.

#![forbid(unsafe_code)]

mod ump_pure_zed_backends_support;

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::process::Command;

use ump_pure_zed_backends_support::{
    TempDirGuard, link_and_compile_dot, repo_root, stage_backend_driver,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const PMU_RUNS: usize = 5;

const TOUCHED_ZED_FILES: &[&str] = &[
    "zed/backend/arm64_full/consts.zed",
    "zed/backend/arm64_full/ccmp_fuse.zed",
    "zed/backend/arm64_full/decode.zed",
    "zed/backend/arm64_full/loop_idioms.zed",
    "zed/backend/arm64_full/superopt.zed",
    "zed/backend/gpu_full/dlpack.zed",
    "zed/backend/wasm_full/lower_ir.zed",
    "zed/backend/wasm_full/simd128_lower.zed",
    "zed/backend/wasm_full/superopt_peephole.zed",
    "zed/backend/wasm_full/validate_mod_types.zed",
    "zed/backend/wasm_full/simd128.zed",
    "zed/backend/wasm_full/facade.zed",
    "zed/backend/mcu_full/cordic_fixed.zed",
    "zed/backend/mcu_full/fixed_core.zed",
    "zed/selfhost/stage1_driver/classify.zed",
    "zed/selfhost/stage1_driver/lower_util.zed",
    "zed/selfhost/stage1_driver/lower_ops.zed",
    "zed/selfhost/stage1_driver/rc_meta.zed",
    "zed/selfhost/stage1_driver/rc_lower.zed",
    "zed/selfhost/stage1_driver/rc_pass.zed",
    "zed/selfhost/stage1_driver/rc_pass_emit.zed",
    "zed/selfhost/stage1_driver/rc_pass_live.zed",
];

fn verify_four_way_unit(tag: &str, src: &str, cu: &CompiledUnit, expected: &str) -> TestRes {
    let fname = format!("{tag}.zed");
    let rep = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "[{tag}] pre-PE");
    assert_eq!(rep.jit_post_pe_canonical, expected, "[{tag}] post-PE");
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT");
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
        "[{tag}] 4-way PASS ({expected}), ELF={} B",
        audit.total_bytes
    );
    Ok(())
}

fn compile_jit_fn(
    tag: &str,
    src: &str,
    entry_name: &str,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let cu = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = cu.residual().ok_or("missing optimized residual")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(entry_name))
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("entry `{entry_name}` not found"))?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid))
}

fn run_linear_jit_pmu(
    name: &str,
    small_n: usize,
    jit: &JitModule,
    fid: zed_zir::FuncId,
    min_ratio: f64,
    bytes: BytesExpectation,
) -> TestRes {
    let rep: ScalingReport = check_scaling(
        name,
        small_n,
        PMU_RUNS,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx, arg)| {
            let mut rt = ctx.borrow_mut();
            let mut acc = 0i64;
            if let Ok(w) = jit.call_func_owned(fid, &mut rt, &[black_box(arg)]) {
                acc = w.as_int().unwrap_or(0);
                let _ = rt.heap.release(w);
            }
            assert_eq!(rt.heap.live_objects(), 0);
            keep(&acc);
            acc
        },
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[magic_cleanup_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes=({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(rep.work_ratio >= min_ratio && rep.work_ratio < HARD_LIMIT_RATIO);
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[magic_cleanup_pmu] note: {} > {PREFERRED_RATIO}x",
            rep.name
        );
    }
    rep.assert_work(WorkExpectation::Linear { min_ratio })?;
    rep.assert_bytes(bytes)?;
    Ok(())
}

fn check_single_zed_hygiene(path: &Path) -> TestRes {
    let src = fs::read_to_string(path)?;
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "{} > 500 LOC", path.display());
    for (idx, line) in lines.iter().enumerate() {
        assert!(
            line.chars().count() <= 110,
            "{}:{} > 110 cols",
            path.display(),
            idx + 1
        );
        assert!(
            !line.contains(".filter("),
            "{}:{} .filter(",
            path.display(),
            idx + 1
        );
        assert!(
            !line.contains(concat!("/ho", "me/")),
            "{}:{} forbidden user-home path",
            path.display(),
            idx + 1
        );
    }
    let formatted = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("fmt failed for {}: {e}", path.display()))?;
    assert_eq!(src, formatted.formatted, "{} not canonical", path.display());
    let (mut i1, mut i2) = (zed_intern::Interner::new(), zed_intern::Interner::new());
    let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, DotAssign);
    let p2 = parse_module_with_mode(FileId(0), &formatted.formatted, &mut i2, DotAssign);
    assert!(p1.errors.is_empty(), "{} parse errors", path.display());
    assert!(
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            DotAssign,
        )
        .is_ok(),
        "{} AST drift",
        path.display()
    );
    Ok(())
}

fn is_pub_flat_int_const(line: &str) -> bool {
    let Some((lhs, rhs)) = line.split("//").next().unwrap_or("").trim().split_once('=') else {
        return false;
    };
    let lhs = lhs.trim();
    let ok_name = lhs.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        && lhs
            .chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_');
    let rhs = rhs.trim().trim_end_matches(';').trim();
    let rhs = rhs.strip_prefix('-').unwrap_or(rhs);
    ok_name && !rhs.is_empty() && rhs.chars().all(|c| c.is_ascii_digit())
}

#[test]
fn t01_hygiene_canon_fmt_and_zero_flat_consts() -> TestRes {
    let root = repo_root();
    for rel in TOUCHED_ZED_FILES {
        check_single_zed_hygiene(&root.join(rel))?;
    }
    let mut flat_hits = Vec::new();
    for ent in fs::read_dir(root.join("zed/selfhost/stage1_driver"))? {
        let fp = ent?.path();
        if fp.extension().and_then(|e| e.to_str()) != Some("zed") {
            continue;
        }
        for (i, line) in fs::read_to_string(&fp)?.lines().enumerate() {
            if is_pub_flat_int_const(line) {
                flat_hits.push(format!("{}:{}: {}", fp.display(), i + 1, line.trim()));
            }
        }
    }
    assert!(
        flat_hits.is_empty(),
        "stage1_driver flat consts:\n{}",
        flat_hits.join("\n")
    );
    Ok(())
}

#[test]
fn t02_four_way_parity_arm64_gpu_mcu() -> TestRes {
    let a64_drv = r#"
import ccmp_fuse.{CCMP_BASE_COND, eval_cond_nzcv};
import superopt.{arm64_lower_mul_const};
main() -> int {
  ok_bm = CCMP_BASE_COND[#eq] == 0 && CCMP_BASE_COND.inv[0] == #eq
    && CCMP_BASE_COND[#gt] == 6 && CCMP_BASE_COND.inv[6] == #gt
    && eval_cond_nzcv(0, 4) && !eval_cond_nzcv(1, 4) && eval_cond_nzcv(12, 0);
  ok_mul = match arm64_lower_mul_const(0, 1, 15) { #noMatch -> false, ws -> ws.len == 2 };
  if ok_bm && ok_mul then 401 else -1
}
"#;
    let (_t1, e1) = stage_backend_driver("zed/backend/arm64_full", "a64_magic_4way", a64_drv)?;
    let (l1, c1) = link_and_compile_dot("a64_magic_4way", &e1)?;
    verify_four_way_unit("a64_magic_4way", &l1, &c1, "int:401")?;

    let dlp_src = fs::read_to_string(repo_root().join("zed/backend/gpu_full/dlpack.zed"))?;
    let gpu_src = format!(
        "{dlp_src}\nmain() -> int {{\n  dev = DlDevice(device_type: 2, device_id: 0);\n  d1 = dlp_validate_dtype(dev, DlDataType(code: 4, bits: 16, lanes: 1));\n  d2 = dlp_validate_dtype(dev, DlDataType(code: 13, bits: 4, lanes: 1));\n  d3 = dlp_validate_dtype(dev, DlDataType(code: 14, bits: 6, lanes: 1));\n  sp = dlp_span_and_elems(DlDataType(code: 2, bits: 32, lanes: 1), [4, 4], [4, 1], 0);\n  ok = (match d1 {{ 1 -> true, _ -> false }}) && (match d2 {{ 1 -> true, _ -> false }}) && (match d3 {{ 1 -> true, _ -> false }}) && (match sp {{ (64, 16) -> true, _ -> false }});\n  if ok then 402 else -1\n}}\n"
    );
    let c2 = compile_source_with_mode(
        "gpu_magic_4way.zed",
        &gpu_src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    verify_four_way_unit("gpu_magic_4way", &gpu_src, &c2, "int:402")?;

    let mcu_drv = r#"
import cordic_fixed.{cordic_atan2_q30, cordic_sin_q30, cordic_sqrt_q30};
import fixed_core.{fixed_mul_wide};
main() -> int {
  s = cordic_sin_q30(0);
  q = cordic_sqrt_q30(1073741824) else #domainError -> -1;
  a = cordic_atan2_q30(1073741824, 1073741824);
  w = fixed_mul_wide(1099511627776, 1099511627776, 40);
  if s == 0 && q >= 1073741822 && q <= 1073741826 && a > 843314850 && w == 1099511627776 then 403 else -1
}
"#;
    let (_t3, e3) = stage_backend_driver("zed/backend/mcu_full", "mcu_magic_4way", mcu_drv)?;
    let (l3, c3) = link_and_compile_dot("mcu_magic_4way", &e3)?;
    verify_four_way_unit("mcu_magic_4way", &l3, &c3, "int:403")
}

#[test]
fn t03_four_way_parity_wasm_and_stage1_bimaps() -> TestRes {
    let wasm_drv = r#"
import lower_ir.{ZIR_OP};
import lower_ir.{is_valid_gc_op_args};
import simd128_lower.{ref_v128_store};
main() -> int {
  ok_gc = is_valid_gc_op_args(ZIR_OP[#gcArrayGet], 1, 0)
    && is_valid_gc_op_args(ZIR_OP[#gcArrayGetU], 2, 0)
    && !is_valid_gc_op_args(ZIR_OP[#gcArrayGetU], 1, 0);
  ok_v = match ref_v128_store([0, 0, 0, 0], 0, [1, 2, 3]) { #oobTrap -> true, _ -> false };
  if ok_gc && ok_v then 404 else -1
}
"#;
    let (_t4, e4) = stage_backend_driver("zed/backend/wasm_full", "wasm_magic_4way", wasm_drv)?;
    let (l4, c4) = link_and_compile_dot("wasm_magic_4way", &e4)?;
    verify_four_way_unit("wasm_magic_4way", &l4, &c4, "int:404")?;

    let s1_src = r#"
KW_CLASS = { #branch <-> 1, #loop <-> 2, #decl <-> 3, #scalar <-> 4 };
RC_KIND = { #none <-> 0, #ptr <-> 1, #int <-> 2, #tagZero <-> 4, #tagNz <-> 5, #tagEq <-> 6, #tagIn <-> 7, #tagNotin <-> 8 };
RC_LAYOUT = { #boxInlineMaxWords -> 48, #wordBytes -> 8 };
SAFE_I64_BOUNDS = { #constLim -> 1073741823, #negMin -> -9223372036854775807 };
main() -> int {
  ok = KW_CLASS[#branch] == 1 && KW_CLASS.inv[4] == #scalar
    && RC_KIND[#none] == 0 && RC_KIND.inv[8] == #tagNotin
    && RC_LAYOUT[#boxInlineMaxWords] == 48 && RC_LAYOUT[#wordBytes] == 8
    && SAFE_I64_BOUNDS[#constLim] == 1073741823;
  if ok then 405 else -1
}
"#;
    let c5 = compile_source_with_mode(
        "s1_bimap_4way.zed",
        s1_src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    verify_four_way_unit("s1_bimap_4way", s1_src, &c5, "int:405")
}

#[test]
fn t04_core0_pmu_scaling_positive() -> TestRes {
    let mcu_drv = r#"
import cordic_fixed.{cordic_sin_q30};
import fixed_core.{fixed_mul_wide};
run_mcu_o1(seed: int) -> int = cordic_sin_q30(seed mod 1000000) + fixed_mul_wide(1099511627776, 1099511627776, 40);
main() -> int = run_mcu_o1(17);
"#;
    let (_tm, em) = stage_backend_driver("zed/backend/mcu_full", "mcu_o1_pmu", mcu_drv)?;
    let (lm, _) = link_and_compile_dot("mcu_o1_pmu", &em)?;
    let (mcu_jit, fn_mcu) = compile_jit_fn("mcu_o1_jit", &lm, "run_mcu_o1")?;
    let o1_rep = check_scaling(
        "mcu_cordic_atan_lut_o1",
        64,
        PMU_RUNS,
        |n| {
            let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
            let args: Vec<OwnedWord> = (0..32i64)
                .map(|i| OwnedWord::int(n as i64 * 17 + i))
                .collect();
            (ctx, args)
        },
        |(ctx, args)| {
            let mut rt = ctx.borrow_mut();
            let mut acc = 0i64;
            for arg in args {
                if let Ok(w) = mcu_jit.call_func_owned(fn_mcu, &mut rt, &[black_box(arg)]) {
                    acc = acc.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = rt.heap.release(w);
                }
            }
            assert_eq!(rt.heap.live_objects(), 0);
            keep(&acc);
            acc
        },
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(o1_rep.metric, WorkMetric::RetiredInstructions);
    }
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    let a64_drv = r#"
import ccmp_fuse.{eval_cond_nzcv};
run_ccmp_lin(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  acc' = acc + (if eval_cond_nzcv(i mod 15, i mod 16) then 1 else 0);
}.acc;
main() -> int = run_ccmp_lin(16);
"#;
    let (_ta, ea) = stage_backend_driver("zed/backend/arm64_full", "a64_lin_pmu", a64_drv)?;
    let (la, _) = link_and_compile_dot("a64_lin_pmu", &ea)?;
    let (a64_jit, fn_a64) = compile_jit_fn("a64_lin_jit", &la, "run_ccmp_lin")?;
    run_linear_jit_pmu(
        "arm64_ccmp_bimap_linear",
        256,
        &a64_jit,
        fn_a64,
        4.0,
        BytesExpectation::ExpectZero,
    )?;

    let dlp_src = fs::read_to_string(repo_root().join("zed/backend/gpu_full/dlpack.zed"))?;
    let gpu_src = format!(
        "{dlp_src}\nrun_dlp_lin(n: int) -> int = loop i {{\n  initial .acc = 0;\n  while i < n;\n  dev = DlDevice(device_type: 2, device_id: 0);\n  c = i mod 16;\n  b = if c == 4 then 16 else if c == 13 then 4 else if c >= 14 then 6 else 8;\n  ok = match dlp_validate_dtype(dev, DlDataType(code: c, bits: b, lanes: 1)) {{ 1 -> 1, _ -> 0 }};\n  st = dlp_c_strides([2, 3, 4]) else #invalidShape -> [];\n  acc' = acc + ok + st.len;\n}}.acc;\nmain() -> int = run_dlp_lin(8);\n"
    );
    let (gpu_jit, fn_gpu) = compile_jit_fn("gpu_lin_jit", &gpu_src, "run_dlp_lin")?;
    run_linear_jit_pmu(
        "gpu_dlpack_lut_linear",
        128,
        &gpu_jit,
        fn_gpu,
        4.0,
        BytesExpectation::ExpectZero,
    )
}

#[test]
fn t05_core0_pmu_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "neg_quadratic_o_n2",
        64,
        PMU_RUNS,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..*n {
                for j in 0..*n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_unexpected_alloc",
        64,
        PMU_RUNS,
        |n| n,
        |n| {
            let v = vec![0u64; *n];
            keep(&v);
            v.len()
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_zero = check_scaling(
        "neg_missing_alloc",
        64,
        PMU_RUNS,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..*n {
                acc = acc.wrapping_add(i as u64);
            }
            keep(&acc);
            acc
        },
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
