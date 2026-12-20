//! Constant-map / `MapInverse` zero-alloc lowering (`O(log k)` balanced binary
//! search) & range-guided bit-vector peepholes (`div`/`mod`/`mul` power-of-2
//! strength reduction + redundant mask elimination):
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `debug_bytes == 0`, `0` compiler symbols,
//!   `0` RPATHs, `live_objects() == 0` under `ZED_RT_ASSERT_UNIQUE=1`),
//!   including negative signed inputs (`-1 div 8`, `-1 mod 8`, `i64::MIN`).
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`0 -> 0 B` heap) and
//!   `Off -> Release` retired-instruction reductions on:
//!   (a) 32-entry constant map + `.inverse` dynamic lookups, and
//!   (b) hot codec/hash loop with `x >= 0` `div 16` / `mod 256` / `BytesGet & 255`.
//! - Fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, check_scaling, keep,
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

const CONST_MAP_AND_BV_PARITY_SRC: &str = r#"
table32() -> Map(int, int) = Map(
    (0, 100), (1, 103), (2, 106), (3, 109), (4, 112), (5, 115), (6, 118), (7, 121),
    (8, 124), (9, 127), (10, 130), (11, 133), (12, 136), (13, 139), (14, 142), (15, 145),
    (16, 148), (17, 151), (18, 154), (19, 157), (20, 160), (21, 163), (22, 166), (23, 169),
    (24, 172), (25, 175), (26, 178), (27, 181), (28, 184), (29, 187), (30, 190), (31, 193)
);

lookup_both(k: int) -> int {
    t = table32();
    v = t[k] else #notFound -> -1;
    inv = t.inverse else #collision -> Map();
    rk = inv[v] else #notFound -> -7;
    v * 100 + rk
}

check_collision() -> int {
    dup = Map((0, 7), (1, 7));
    inv = dup.inverse else #collision -> Map((7, 99));
    inv[7] else #notFound -> -1
}

bv_signed_edge(x: int) -> int {
    q = x div 8;
    r = x mod 8;
    q * 17 + r
}

codec_check() -> int {
    bs = Bytes(
        48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102,
        65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
        81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 48, 49, 50, 51, 52, 53,
        54, 55, 56, 57, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108
    );
    loop i {
        initial .acc = 0;
        while i < 64;
        idx = i mod 64;
        b = bs[idx] else #outOfBounds -> 0;
        bm = bitAnd(b, 255);
        hi = bm div 16;
        lo = (i + bm) mod 256;
        m2 = bitAnd(bitAnd(lo, 1023), 255);
        acc' = acc + hi * 8 + m2;
    }.acc
}

main() -> int {
    s1 = loop i {
        initial .acc = 0;
        while i < 34;
        acc' = acc + lookup_both(i);
    }.acc;
    min_i64 = -9223372036854775807 - 1;
    s2 = bv_signed_edge(-1)
        + bv_signed_edge(-9)
        + bv_signed_edge(-17)
        + (min_i64 mod 8)
        + ((min_i64 div 8) mod 1024);
    s1 + s2 + check_collision() + codec_check()
}
"#;

const PMU_KERNELS_SRC: &str = r#"
table32() -> Map(int, int) = Map(
    (0, 100), (1, 103), (2, 106), (3, 109), (4, 112), (5, 115), (6, 118), (7, 121),
    (8, 124), (9, 127), (10, 130), (11, 133), (12, 136), (13, 139), (14, 142), (15, 145),
    (16, 148), (17, 151), (18, 154), (19, 157), (20, 160), (21, 163), (22, 166), (23, 169),
    (24, 172), (25, 175), (26, 178), (27, 181), (28, 184), (29, 187), (30, 190), (31, 193)
);

const_map32_inv_kernel(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    k = i mod 32;
    t = table32();
    v = t[k] else #notFound -> 0;
    inv = t.inverse else #collision -> Map();
    rk = inv[v] else #notFound -> 0;
    acc' = acc + v + rk;
}.acc;

bv_codec_kernel(bs: Bytes, n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    idx = i mod 64;
    b = bs[idx] else #outOfBounds -> 0;
    bm = bitAnd(b, 255);
    q1 = bm div 16;
    q2 = (i + bm) div 8;
    r1 = (i + bm) mod 256;
    r2 = (q2 + bm) mod 64;
    q3 = (r1 + r2) div 16;
    r3 = (q1 + r1 + r2) mod 256;
    m1 = bitAnd(r1, 255);
    m2 = bitAnd(r3, 255);
    s1 = q1 * 8;
    s2 = q3 * 16;
    acc' = acc + s1 + s2 + m1 + m2 + r2;
}.acc;

make_sample_bytes() -> Bytes = Bytes(
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
    81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 48, 49, 50, 51, 52, 53,
    54, 55, 56, 57, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108
);

main() -> int = 0;
"#;

fn compile_at(src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(
        "const_map_bv_peephole.zed",
        src,
        CompileConfig::at(level),
        DotAssign,
    )?;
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
        .ok_or_else(|| format!("missing func {name}").into())
}

fn call_int(
    jit: &JitModule,
    fid: zed_zir::FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<i64, Box<dyn Error>> {
    let out = jit.call_func_owned(fid, ctx, args)?;
    let val = out.as_int().ok_or("expected int")?;
    ctx.heap.release(out)?;
    Ok(val)
}

fn compile_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?)
}

#[test]
fn const_map_inv_and_bv_four_way_parity_and_tiny_stripped_elf() -> TestRes {
    let rep = verify_differential_with_mode(
        "const_map_bv_parity",
        CONST_MAP_AND_BV_PARITY_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let unit = compile_at(CONST_MAP_AND_BV_PARITY_SRC, MiddleEndLevel::Release)?;
    let jit = compile_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let main_fid = find_func(&unit, "main")?;
    let val = call_int(&jit, main_fid, &mut ctx, &[])?;
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    assert_eq!(rep.kernel_canonical, format!("int:{val}"));

    let res = unit.residual().ok_or("missing residual")?;
    let out_dir = std::env::temp_dir().join(format!("zed_perf_cm_bv_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let exe_path = out_dir.join("const_map_bv_elf");
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &cfg,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&exe_path)?;
    assert!(
        (elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES,
        "stripped ELF {} > 1 MB",
        elf_bytes.len()
    );
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0, "stripped ELF leaked debug bytes");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "stripped ELF leaked host RPATHs"
    );
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.name.contains(denied),
                "leaked compiler symbol `{}` matching `{denied}`",
                sym.name
            );
        }
    }
    let aot_out = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(aot_out.status.success());
    let aot_stdout = String::from_utf8(aot_out.stdout)?.trim().to_string();
    assert_eq!(aot_stdout, rep.kernel_canonical);
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn const_map32_inv_and_bv_codec_pmu_scaling_and_negative_controls() -> TestRes {
    let unit_off = compile_at(PMU_KERNELS_SRC, MiddleEndLevel::Off)?;
    let unit_rel = compile_at(PMU_KERNELS_SRC, MiddleEndLevel::Release)?;
    let jit_off = compile_jit(&unit_off)?;
    let jit_rel = compile_jit(&unit_rel)?;

    let map_off = find_func(&unit_off, "const_map32_inv_kernel")?;
    let map_rel = find_func(&unit_rel, "const_map32_inv_kernel")?;
    let bv_off = find_func(&unit_off, "bv_codec_kernel")?;
    let bv_rel = find_func(&unit_rel, "bv_codec_kernel")?;
    let mk_bs = find_func(&unit_rel, "make_sample_bytes")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sample_bs = jit_rel.call_func_owned(mk_bs, &mut ctx, &[])?;

    // Exact functional parity between Off and Release before timing.
    let w_512 = OwnedWord::int(512);
    assert_eq!(
        call_int(&jit_off, map_off, &mut ctx, &[&w_512])?,
        call_int(&jit_rel, map_rel, &mut ctx, &[&w_512])?
    );
    assert_eq!(
        call_int(&jit_off, bv_off, &mut ctx, &[&sample_bs, &w_512])?,
        call_int(&jit_rel, bv_rel, &mut ctx, &[&sample_bs, &w_512])?
    );

    // (a) 32-entry constant map + .inverse dynamic lookup: Release 1x -> 8x (0 B heap) vs Off.
    let rep_map_rel = check_scaling(
        "const_map32_inv_release",
        256,
        5,
        |n| n as i64,
        |&n| {
            let wn = OwnedWord::int(black_box(n));
            let v = call_int(&jit_rel, map_rel, &mut ctx, &[&wn]).unwrap_or(0);
            black_box(v)
        },
    )?;
    eprintln!(
        "[PMU] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {}",
        rep_map_rel.name,
        rep_map_rel.metric,
        rep_map_rel.work_ratio,
        rep_map_rel.work_small,
        rep_map_rel.work_large,
        rep_map_rel.bytes_small,
        rep_map_rel.bytes_large
    );
    rep_map_rel.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_map_rel.work_ratio <= PREFERRED_RATIO);
    rep_map_rel.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_map_off = check_scaling(
        "const_map32_inv_off",
        256,
        3,
        |n| n as i64,
        |&n| {
            let wn = OwnedWord::int(black_box(n));
            let v = call_int(&jit_off, map_off, &mut ctx, &[&wn]).unwrap_or(0);
            black_box(v)
        },
    )?;
    eprintln!(
        "[PMU BEFORE->AFTER const_map32+inv N=2048] Off={} ({} B) -> Release={} ({} B) ({:.2}x)",
        rep_map_off.work_large,
        rep_map_off.bytes_large,
        rep_map_rel.work_large,
        rep_map_rel.bytes_large,
        rep_map_off.work_large as f64 / rep_map_rel.work_large.max(1) as f64
    );
    assert!(
        rep_map_rel.work_large < rep_map_off.work_large,
        "Release const_map32+inv ({}) should beat Off ({})",
        rep_map_rel.work_large,
        rep_map_off.work_large
    );

    // (b) Hot codec/hash loop (div 16 / mod 256 / BytesGet & 255): Release 1x -> 8x (0 B heap) vs Off.
    let rep_bv_rel = check_scaling(
        "bv_codec_loop_release",
        1024,
        5,
        |n| n as i64,
        |&n| {
            let wn = OwnedWord::int(black_box(n));
            let v = call_int(&jit_rel, bv_rel, &mut ctx, &[&sample_bs, &wn]).unwrap_or(0);
            black_box(v)
        },
    )?;
    eprintln!(
        "[PMU] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {}",
        rep_bv_rel.name,
        rep_bv_rel.metric,
        rep_bv_rel.work_ratio,
        rep_bv_rel.work_small,
        rep_bv_rel.work_large,
        rep_bv_rel.bytes_small,
        rep_bv_rel.bytes_large
    );
    rep_bv_rel.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_bv_rel.work_ratio <= PREFERRED_RATIO);
    rep_bv_rel.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_bv_off = check_scaling(
        "bv_codec_loop_off",
        1024,
        5,
        |n| n as i64,
        |&n| {
            let wn = OwnedWord::int(black_box(n));
            let v = call_int(&jit_off, bv_off, &mut ctx, &[&sample_bs, &wn]).unwrap_or(0);
            black_box(v)
        },
    )?;
    eprintln!(
        "[PMU BEFORE->AFTER bv_codec N=8192] Off={} -> Release={} ({:.2}x)",
        rep_bv_off.work_large,
        rep_bv_rel.work_large,
        rep_bv_off.work_large as f64 / rep_bv_rel.work_large.max(1) as f64
    );
    assert!(
        rep_bv_rel.work_large < rep_bv_off.work_large,
        "Release bv_codec ({}) should retire fewer instructions than Off ({})",
        rep_bv_rel.work_large,
        rep_bv_off.work_large
    );

    ctx.heap.release(sample_bs)?;
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");

    // Fail-closed negative controls: WorkLimitExceeded & UnexpectedAllocation.
    let neg_quad = check_scaling(
        "neg_quadratic_cm_bv",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..black_box(n) {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(neg_quad.is_err(), "quadratic work must fail linear scaling");

    let neg_alloc = check_scaling(
        "neg_unexpected_alloc_cm_bv",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocation under ExpectZero must fail closed"
    );
    Ok(())
}
