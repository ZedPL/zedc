//! End-to-end UMP-8F/8G cross-stage codec & carrier deforestation, 4-way
//! differential parity, stripped AOT ELF, Core-0 hardware-PMU `1x -> 8x` zero-heap
//! scaling, and fail-closed negative-control suite.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, check_scaling,
    measure_with_threads,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn new_rt_ctx() -> RefCell<RtContext> {
    RefCell::new(RtContext::with_limits(
        DEFAULT_STACK_LIMIT,
        128 * 1024 * 1024,
    ))
}

const BYTES_FOLD_PIPELINE_SRC: &str = r#"
local expand_stage(data: Bytes) -> Bytes {
  chunks = loop i {
    initial out: [Bytes] = [];
    while i < data.len;
    b = data.get(i) else #outOfBounds -> 0;
    out' = out.push(Bytes(b, b));
    out'
  };
  chunks.fold(Bytes(), (acc: Bytes, x: Bytes) -> acc.concat(x))
}
local sum_stage(buf: Bytes) -> int = loop i {
  initial acc = 0;
  while i < buf.len;
  b = buf.get(i) else #outOfBounds -> 0;
  acc' = acc + b;
  acc'
};
run_bytes_fold(data: Bytes) -> int = sum_stage(expand_stage(data));
main() -> int = run_bytes_fold(Bytes(10, 20, 30, 40));
"#;

const BYTES_DIRECT_PIPELINE_SRC: &str = r#"
local expand_direct(data: Bytes) -> Bytes = loop i {
  initial out = Bytes();
  while i < data.len;
  b = data.get(i) else #outOfBounds -> 0;
  out' = out.concat(Bytes(b, b));
  out'
};
local sum_stage(buf: Bytes) -> int = loop i {
  initial acc = 0;
  while i < buf.len;
  b = buf.get(i) else #outOfBounds -> 0;
  acc' = acc + b;
  acc'
};
run_bytes_direct(data: Bytes) -> int = sum_stage(expand_direct(data));
main() -> int = run_bytes_direct(Bytes(11, 22, 33, 44));
"#;

const UTF8_ASCII_PIPELINE_SRC: &str = r#"
local prod_str(n: int) -> Utf8String = loop i {
  initial out = "";
  while i < n;
  out' = out ++ from_codepoint(97 + (i mod 26));
  out'
};
local cons_str(s: Utf8String) -> int = loop i {
  initial acc = 0;
  while i < s.byte_len;
  b = s.byte_at(i) else #outOfBounds -> 0;
  acc' = acc + b;
  acc'
};
run_utf8_ascii(n: int) -> int = cons_str(prod_str(n));
main() -> int = run_utf8_ascii(64);
"#;

const NEG_CRYPTOSAFE_SRC: &str = r#"
@cryptosafe
local expand_secret(data: Bytes) -> Bytes = loop i {
  initial out = Bytes();
  while i < data.len;
  b = data.get(i) else #outOfBounds -> 0;
  out' = out.concat(Bytes(b, b));
  out'
};
@cryptosafe
run_crypto(data: Bytes) -> int {
  buf = expand_secret(data);
  loop i {
    initial acc = 0;
    while i < buf.len;
    b = buf.get(i) else #outOfBounds -> 0;
    acc' = acc + b;
    acc'
  }
}
main() -> int = run_crypto(Bytes(1, 2, 3, 4));
"#;

const NEG_ESCAPING_INTERMEDIATE_SRC: &str = r#"
local expand_direct(data: Bytes) -> Bytes = loop i {
  initial out = Bytes();
  while i < data.len;
  b = data.get(i) else #outOfBounds -> 0;
  out' = out.concat(Bytes(b, b));
  out'
};
run_escape(data: Bytes) -> Bytes {
  buf = expand_direct(data);
  _s = loop i {
    initial acc = 0;
    while i < buf.len;
    b = buf.get(i) else #outOfBounds -> 0;
    acc' = acc + b;
    acc'
  };
  buf
}
main() -> int = run_escape(Bytes(1, 2, 3, 4)).len;
"#;

fn compile_unit(
    name: &str,
    src: &str,
    level: MiddleEndLevel,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(name, src, CompileConfig::at(level), DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn compile_jit(cu: &CompiledUnit, opt_level: OptLevel) -> Result<JitModule, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?)
}

fn make_bytes_arg(ctx: &mut RtContext, n: usize) -> Result<OwnedWord, Box<dyn Error>> {
    let raw: Vec<u8> = (0..n).map(|i| ((i * 17 + 3) % 251) as u8).collect();
    Ok(ctx.heap.alloc_bytes_owned(&raw)?)
}

fn measure_bytes_pipeline(
    name: &str,
    src: &str,
    fn_name: &str,
    n: usize,
    me: MiddleEndLevel,
    cg: OptLevel,
) -> Result<(i64, u64, u64, WorkMetric), Box<dyn Error>> {
    let cu = compile_unit(name, src, me)?;
    let fid = find_func(&cu, fn_name)?;
    let jit = compile_jit(&cu, cg)?;
    let mut ctx = new_rt_ctx().into_inner();
    let arg = make_bytes_arg(&mut ctx, n)?;
    let warm = jit.call_func_owned(fid, &mut ctx, &[&arg])?;
    ctx.heap.release(warm)?;
    let (out_res, sample) = measure_with_threads(|| jit.call_func_owned(fid, &mut ctx, &[&arg]))?;
    let out = out_res?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
    black_box(val);
    ctx.heap.release(out)?;
    ctx.heap.release(arg)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in {name}");
    Ok((val, sample.work, sample.bytes, sample.metric))
}

fn measure_int_pipeline(
    name: &str,
    src: &str,
    fn_name: &str,
    n: i64,
    me: MiddleEndLevel,
    cg: OptLevel,
) -> Result<(i64, u64, u64, WorkMetric), Box<dyn Error>> {
    let cu = compile_unit(name, src, me)?;
    let fid = find_func(&cu, fn_name)?;
    let jit = compile_jit(&cu, cg)?;
    let mut ctx = new_rt_ctx().into_inner();
    let arg = OwnedWord::int(n);
    let warm = jit.call_func_owned(fid, &mut ctx, &[&arg])?;
    ctx.heap.release(warm)?;
    let (out_res, sample) = measure_with_threads(|| jit.call_func_owned(fid, &mut ctx, &[&arg]))?;
    let out = out_res?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
    black_box(val);
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in {name}");
    Ok((val, sample.work, sample.bytes, sample.metric))
}

#[test]
fn ump8_multistage_codec_and_carrier_fusion_proves_and_beats_opt_off() -> TestRes {
    for (name, src, fn_name, is_bytes) in [
        (
            "bytes_fold",
            BYTES_FOLD_PIPELINE_SRC,
            "run_bytes_fold",
            true,
        ),
        (
            "bytes_direct",
            BYTES_DIRECT_PIPELINE_SRC,
            "run_bytes_direct",
            true,
        ),
        (
            "utf8_ascii",
            UTF8_ASCII_PIPELINE_SRC,
            "run_utf8_ascii",
            false,
        ),
    ] {
        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let rep = cu.middle_end.as_ref().ok_or("missing middle_end report")?;
        assert!(rep.applied, "{name}: middle_end not applied");
        assert!(
            rep.fusions > 0 && rep.deforested > 0,
            "{name}: expected carrier/codec fusion (got fusions={}, deforested={})",
            rep.fusions,
            rep.deforested
        );

        let (off_v, off_ins, off_bytes, off_m) = if is_bytes {
            measure_bytes_pipeline(
                name,
                src,
                fn_name,
                1024,
                MiddleEndLevel::Off,
                OptLevel::Fast,
            )?
        } else {
            measure_int_pipeline(
                name,
                src,
                fn_name,
                1024,
                MiddleEndLevel::Off,
                OptLevel::Fast,
            )?
        };
        let (rel_v, rel_ins, rel_bytes, rel_m) = if is_bytes {
            measure_bytes_pipeline(
                name,
                src,
                fn_name,
                1024,
                MiddleEndLevel::Release,
                OptLevel::Speed,
            )?
        } else {
            measure_int_pipeline(
                name,
                src,
                fn_name,
                1024,
                MiddleEndLevel::Release,
                OptLevel::Speed,
            )?
        };
        assert_eq!(off_v, rel_v, "{name}: --opt off vs --opt release mismatch");
        if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
            assert_eq!(off_m, WorkMetric::RetiredInstructions);
            assert_eq!(rel_m, WorkMetric::RetiredInstructions);
        }
        assert!(
            rel_ins < off_ins,
            "{name}: release ({rel_ins}) must retire fewer instructions than off ({off_ins})"
        );
        assert_eq!(
            rel_bytes, 0,
            "{name}: fused --opt release pipeline must allocate 0 B intermediate heap (got {rel_bytes} B)"
        );
        assert!(
            off_bytes > 0,
            "{name}: --opt off baseline should allocate intermediate carrier heap"
        );
    }
    Ok(())
}

#[test]
fn ump8_four_way_differential_parity_and_stripped_aot_elf() -> TestRes {
    let out_dir = std::env::temp_dir().join("zed_perf_ump8_carrier_codec_aot");
    fs::create_dir_all(&out_dir)?;

    for (name, src) in [
        ("bytes_fold_parity", BYTES_FOLD_PIPELINE_SRC),
        ("bytes_direct_parity", BYTES_DIRECT_PIPELINE_SRC),
        ("utf8_ascii_parity", UTF8_ASCII_PIPELINE_SRC),
    ] {
        let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);

        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let res = cu.residual().ok_or("missing residual")?;
        let exe_path = out_dir.join(format!("{name}_bin"));
        let aot_cfg = AotConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        };
        let obj = emit_module_object(
            &res.residual_module,
            &res.residual_rc_plan,
            None,
            None,
            &aot_cfg,
        )?;
        let mut link_cfg = LinkConfig::new(&exe_path);
        link_cfg.strip = true;
        link_executable(&obj, &link_cfg)?;
        let elf_bytes = fs::read(&exe_path)?;
        assert!(
            (elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES,
            "{name}: stripped ELF {} > 1 MB",
            elf_bytes.len()
        );
        let elf = inspect_elf64(&elf_bytes)?;
        assert_eq!(elf.debug_bytes, 0, "{name}: leaked debug bytes");
        assert!(
            extract_elf_rpaths(&elf_bytes)?.is_empty(),
            "{name}: leaked host RPATHs"
        );
        for sym in &elf.defined {
            for denied in COMPILER_SYMBOL_DENYLIST {
                assert!(
                    !sym.name.contains(denied),
                    "{name}: leaked compiler symbol `{}` matching `{denied}`",
                    sym.name
                );
            }
        }
        let run_out = Command::new(&exe_path)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()?;
        assert!(
            run_out.status.success(),
            "{name}: AOT failed under ZED_RT_ASSERT_UNIQUE=1: {}",
            String::from_utf8_lossy(&run_out.stderr)
        );
        assert_eq!(
            String::from_utf8(run_out.stdout)?.trim(),
            rep.kernel_canonical
        );
    }
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn ump8_pmu_linear_scaling_zero_heap_and_fail_closed_negatives() -> TestRes {
    for (name, src, fn_name) in [
        (
            "bytes_fold_scale",
            BYTES_FOLD_PIPELINE_SRC,
            "run_bytes_fold",
        ),
        (
            "bytes_direct_scale",
            BYTES_DIRECT_PIPELINE_SRC,
            "run_bytes_direct",
        ),
    ] {
        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let fid = find_func(&cu, fn_name)?;
        let jit = compile_jit(&cu, OptLevel::Speed)?;
        let ctx_cell = new_rt_ctx();
        let rep = check_scaling(
            name,
            512,
            5,
            |n| {
                let mut ctx = ctx_cell.borrow_mut();
                make_bytes_arg(&mut ctx, n).expect("alloc input bytes")
            },
            |arg| {
                let mut ctx = ctx_cell.borrow_mut();
                let w = jit
                    .call_func_owned(fid, &mut ctx, &[arg])
                    .expect("jit bytes");
                let v = w.as_int().unwrap_or(0);
                ctx.heap.release(w).expect("release");
                black_box(v)
            },
        )?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
    }
    // Utf8String ASCII pipeline: 1x -> 8x linear work & 0 -> 0 B heap allocation.
    {
        let cu = compile_unit(
            "utf8_scale",
            UTF8_ASCII_PIPELINE_SRC,
            MiddleEndLevel::Release,
        )?;
        let fid = find_func(&cu, "run_utf8_ascii")?;
        let jit = compile_jit(&cu, OptLevel::Speed)?;
        let ctx_cell = new_rt_ctx();
        let rep = check_scaling(
            "utf8_scale",
            512,
            5,
            |n| OwnedWord::int(n as i64),
            |arg| {
                let mut ctx = ctx_cell.borrow_mut();
                let w = jit
                    .call_func_owned(fid, &mut ctx, &[arg])
                    .expect("jit utf8");
                let v = w.as_int().unwrap_or(0);
                ctx.heap.release(w).expect("release");
                assert_eq!(ctx.heap.live_objects(), 0);
                black_box(v)
            },
        )?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
    }
    // Fail-closed negative controls: @cryptosafe and escaping intermediate MUST NOT fuse.
    for (name, src) in [
        ("neg_cryptosafe", NEG_CRYPTOSAFE_SRC),
        ("neg_escape", NEG_ESCAPING_INTERMEDIATE_SRC),
    ] {
        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let rep = cu.middle_end.as_ref().ok_or("missing report")?;
        assert_eq!(rep.fusions, 0, "{name}: must refuse fusion");
        assert_eq!(rep.deforested, 0, "{name}: must not deforest");
    }
    // Allocating negative control: --opt off MUST fail BytesExpectation::ExpectZero.
    {
        let cu = compile_unit("neg_alloc", UTF8_ASCII_PIPELINE_SRC, MiddleEndLevel::Off)?;
        let fid = find_func(&cu, "run_utf8_ascii")?;
        let jit = compile_jit(&cu, OptLevel::Fast)?;
        let ctx_cell = new_rt_ctx();
        let res = check_scaling(
            "neg_alloc",
            128,
            3,
            |n| OwnedWord::int(n as i64),
            |arg| {
                let mut ctx = ctx_cell.borrow_mut();
                let w = jit.call_func_owned(fid, &mut ctx, &[arg]).expect("jit off");
                let v = w.as_int().unwrap_or(0);
                ctx.heap.release(w).expect("release");
                black_box(v)
            },
        );
        let failed_closed = res.map_or(true, |r| {
            r.assert_bytes(BytesExpectation::ExpectZero).is_err()
        });
        assert!(failed_closed, "allocating --opt off MUST fail closed");
    }
    Ok(())
}
