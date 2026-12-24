//! P1 SmallBytes zero-alloc `PrimOp::BytesMake` 4-way `< 1 MB` stripped ELF parity,
//! edge-case soundness (`len = 0..=32`, error-atom propagation, `@cryptosafe`),
//! and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const BENCH_SOURCE: &str = r#"
type MaybeByte = int[0..=255] | #none;

local maybe_byte(v: int) -> MaybeByte = if v >= 0 { v mod 256 } else { #none };

bench_dyn_smallbytes(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  b = Bytes(i mod 256, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13);
  acc' = acc + b.len;
  acc'
};

bench_dyn_smallbytes_read(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  b = Bytes(i mod 256, (i + 1) mod 256, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, (i + 13) mod 256);
  x = b[0] else #_ -> 0;
  y = b[13] else #_ -> 0;
  acc' = acc + b.len + x + y;
  acc'
};

bench_dyn_smallbytes_boxed(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  v0 = maybe_byte(i);
  v1 = maybe_byte(i + 7);
  b = Bytes(v0, v1, 2, 3, 4, 5, 6, 7) else #none -> Bytes(0);
  x = b[0] else #_ -> 0;
  acc' = acc + b.len + x;
  acc'
};

bench_dyn_bytes_15_heap(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  b = Bytes(i mod 256, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14);
  acc' = acc + b.len;
  acc'
};

main() -> int = bench_dyn_smallbytes(8);
"#;

const PARITY_EDGE_SOURCE: &str = r#"
type DynByte = int[0..=255] | #boom | #other;

local dyn_byte(v: int) -> DynByte =
  if v == -999 { #boom } else if v == -998 { #other } else { v mod 256 };

local check_len_sum(b: Bytes, expected_len: int) -> bool {
  if b.len != expected_len { false } else {
    s = loop i {
      initial acc = 0;
      while i < expected_len;
      v = b[i] else #_ -> -1;
      acc' = acc + v;
      acc'
    };
    expected_sum = (expected_len * (expected_len - 1)) / 2;
    s == expected_sum
  }
}

@cryptosafe
local crypto_small_bytes(x: int) -> int {
  b = Bytes(x mod 256, 1, 2, 3);
  v = b[0] else #_ -> -1;
  b.len * 1000 + v
}

main() -> int {
  ok0 = check_len_sum(Bytes(), 0);
  ok1 = check_len_sum(Bytes(0), 1);
  ok2 = check_len_sum(Bytes(0, 1), 2);
  ok5 = check_len_sum(Bytes(0, 1, 2, 3, 4), 5);
  ok6 = check_len_sum(Bytes(0, 1, 2, 3, 4, 5), 6);
  ok7 = check_len_sum(Bytes(0, 1, 2, 3, 4, 5, 6), 7);
  ok13 = check_len_sum(Bytes(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12), 13);
  ok14 = check_len_sum(Bytes(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13), 14);
  ok15 = check_len_sum(Bytes(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14), 15);
  ok16 = check_len_sum(Bytes(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15), 16);
  ok32 = check_len_sum(Bytes(
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31
  ), 32);

  atom_dyn = (Bytes(1, dyn_byte(-999), 2) else #boom -> Bytes(94), #_ -> Bytes(0))[0] else #_ -> 0;
  atom_other = (Bytes(dyn_byte(-998), 2) else #other -> Bytes(93), #_ -> Bytes(0))[0] else #_ -> 0;
  atom_both = (Bytes(dyn_byte(-999), dyn_byte(-998)) else #errs -> Bytes(92), #_ -> Bytes(0))[0] else #_ -> 0;
  atom_heap = (Bytes(
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, dyn_byte(-999)
  ) else #boom -> Bytes(91), #_ -> Bytes(0))[0] else #_ -> 0;
  box_bytes = Bytes(dyn_byte(0), dyn_byte(1), dyn_byte(2), dyn_byte(3)) else #_ -> Bytes();
  box_ok = check_len_sum(box_bytes, 4);
  cs = crypto_small_bytes(42);

  all_ok = ok0 && ok1 && ok2 && ok5 && ok6 && ok7 && ok13 && ok14 && ok15 && ok16 && ok32 && box_ok;
  if all_ok && atom_dyn == 94 && atom_other == 93 && atom_both == 92 && atom_heap == 91 && cs == 4042
  { 1 } else { 0 }
}
"#;

fn build_len_sweep_source() -> String {
    let mut s = String::from(
        "local verify_len(b: Bytes, n: int) -> bool = if b.len != n { false } else {\n\
         \x20\x20sum = loop i { initial a = 0; while i < n; v = b[i] else #_ -> -1; a' = a + v; a' };\n\
         \x20\x20sum == (n * (n + 1)) / 2\n\
         };\n\
         local run_sweep(base: int) -> int {\n\
         \x20\x20ok0 = true;\n",
    );
    for len in 0usize..=32 {
        let mut args = String::new();
        for k in 0..len {
            if k > 0 {
                args.push_str(", ");
            }
            if k == 0 {
                args.push_str("(base + 1) mod 256");
            } else {
                args.push_str(&format!("{}", k + 1));
            }
        }
        s.push_str(&format!(
            "  ok{} = ok{len} && verify_len(Bytes({args}), {len});\n",
            len + 1
        ));
    }
    s.push_str("  if ok33 { 33 } else { 0 }\n}\nmain() -> int = run_sweep(0);\n");
    s
}

fn compile_bench_jit() -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "perf_smallbytes_bench",
        BENCH_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    Ok((unit, jit))
}

fn find_func_id(
    unit: &zed_driver::CompiledUnit,
    name: &str,
) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing function {name}").into())
}

#[test]
fn smallbytes_make_4way_parity_len_0_to_32_and_stripped_elf_under_1mb() -> TestRes {
    let sweep_src = build_len_sweep_source();
    for (name, src, expected) in [
        ("smallbytes_edge_parity", PARITY_EDGE_SOURCE, "int:1"),
        ("smallbytes_len_0_32_sweep", sweep_src.as_str(), "int:33"),
    ] {
        let diff = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(
            [
                diff.kernel_canonical.as_str(),
                diff.jit_pre_pe_canonical.as_str(),
                diff.jit_post_pe_canonical.as_str(),
                diff.aot_canonical.as_str(),
            ],
            [expected; 4],
            "4-way mismatch on {name}"
        );
        assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

        let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
        for (use_res, opt) in [(false, OptLevel::Fast), (true, OptLevel::Speed)] {
            let cfg = RunConfig {
                use_residual: use_res,
                opt_level: opt,
                ..RunConfig::default()
            };
            let out = run_jit(&unit, &cfg, None)?;
            assert_eq!(out.canonical, expected);
            assert_eq!(out.live_objects, 0, "{name} leaked objects");
        }
    }

    let unit = compile_source_with_mode(
        "smallbytes_elf_audit",
        PARITY_EDGE_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let elf_p = std::env::temp_dir().join(format!("zed_smallbytes_elf_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_p);
    let mut bcfg = BuildConfig::new(elf_p.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_p)?;
    let _ = fs::remove_file(&elf_p);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    eprintln!(
        "[smallbytes_4way] stripped_elf={} B debug_bytes={} live_objects=0",
        audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn smallbytes_make_core0_pmu_1x_to_8x_zero_alloc_and_negative_controls() -> TestRes {
    let (unit, jit) = compile_bench_jit()?;
    let mut ctx = RtContext::default();

    let cases: &[(&str, usize, usize, BytesExpectation)] = &[
        (
            "bench_dyn_smallbytes",
            2_000,
            16_000,
            BytesExpectation::ExpectZero,
        ),
        (
            "bench_dyn_smallbytes_read",
            2_000,
            16_000,
            BytesExpectation::ExpectZero,
        ),
        (
            "bench_dyn_smallbytes_boxed",
            2_000,
            16_000,
            BytesExpectation::ExpectZero,
        ),
        (
            "bench_dyn_bytes_15_heap",
            1_000,
            8_000,
            BytesExpectation::MustAllocate,
        ),
    ];

    let mut first_err: Option<BenchError> = None;
    for &(fname, n_small, n_large, bytes_exp) in cases {
        let fid = find_func_id(&unit, fname)?;
        let rep = check_scaling(
            fname,
            n_small,
            n_large,
            |n| n,
            |&n| {
                let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
                if let Ok(out) = jit.call_func_owned(fid, &mut ctx, &[&arg]) {
                    let _ = (
                        black_box(out.as_ref(&ctx.heap).is_ok()),
                        ctx.heap.release(out),
                    );
                }
                let _ = ctx.heap.release(arg);
            },
        )?;
        assert_eq!(ctx.heap.live_objects(), 0, "{fname} leaked heap objects");
        eprintln!(
            "[smallbytes_pmu] {} {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
            rep.name,
            rep.metric,
            rep.work_ratio,
            rep.work_small,
            rep.work_large,
            rep.bytes_ratio,
            rep.bytes_small,
            rep.bytes_large
        );
        if let Err(e) = rep.assert_bytes(bytes_exp)
            && first_err.is_none()
        {
            first_err = Some(e);
        }
        rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{} {:.2}x > {PREFERRED_RATIO}",
            rep.name,
            rep.work_ratio
        );
    }
    if let Some(e) = first_err {
        return Err(e.into());
    }

    // Fail-closed negative controls:
    let quad = check_scaling(
        "smallbytes_neg_quad",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "smallbytes_neg_alloc",
        64,
        512,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<u64>>().len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = check_scaling(
        "smallbytes_neg_zero",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(i as u64);
            }
            black_box(acc);
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    Ok(())
}
