//! Core-0 Hardware-PMU & 4-Way `< 1 MB` Stripped ELF Parity Suite for Buffa + Wolaz
//! Zero-Copy & Stack-Prealloc Optimization of `struct ... grammar` Codegen
//! (`ssa_user_grammar*.rs`).
//!
//! Verifies:
//! 1. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//!    AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `live_objects() == 0` under
//!    `ZED_RT_ASSERT_UNIQUE=1`) across a realistic `25 B` (`> 14 B` inline `SmallBytes`
//!    cap and non-8-byte-aligned so unpooled by `FlatSlab`) protobuf-like nested binary
//!    wire frame (`ProtoFrame` + `SubHdr`) plus `BoolU64Frame`.
//! 2. Exact fail-closed error semantics (`#syntaxError` on truncated input, trailing
//!    bytes, invalid bool wire byte `2`, and `u64 >= 2^63` fallback parity).
//! 3. Core-0 Hardware-PMU `1x -> 8x` linear scaling (`<= 9.0x` `RetiredInstructions`),
//!    `0 -> 0 B` heap (`BytesExpectation::ExpectZero` on decode+sum AND `25 B` round-trip
//!    encode+decode+sum), retired-instruction speedup vs `--opt off`
//!    (`BytesExpectation::MustAllocate`), and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_BUFFA_PROTO: &str = r#"
struct SubHdr grammar {
  flags: u8
  stream_id: u16 with endian(#big)
}

struct ProtoFrame grammar {
  magic: u16 with endian(#big)
  wire_hdr: u8
  seq_no: u64 with endian(#little)
  ts_delta: u32 with endian(#little)
  meta: SubHdr
  crc: u32 with endian(#big)
  plen: u16 with endian(#little)
  tail_tag: u8
}

make_sample_frame(seed: int) -> Bytes = ProtoFrame(
  magic: 0x5A50,
  wire_hdr: (seed mod 120) + 1,
  seq_no: seed * 4096 + 137,
  ts_delta: seed * 17 + 29,
  meta: SubHdr(flags: seed mod 15, stream_id: (seed mod 500) + 7),
  crc: 0x12345678,
  plen: (seed mod 900) + 3,
  tail_tag: (seed mod 250) + 1
).serializeBytes;

bench_decode_sum(raw: Bytes, n: int[0..=100000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  f = ProtoFrame.parseBytes(raw) else #syntaxError(_) -> ProtoFrame(
    magic: 0,
    wire_hdr: 0,
    seq_no: 0,
    ts_delta: 0,
    meta: SubHdr(flags: 0, stream_id: 0),
    crc: 0,
    plen: 0,
    tail_tag: 0
  );
  step = f.wire_hdr + f.seq_no + f.ts_delta + f.meta.flags + f.meta.stream_id + f.plen + f.tail_tag;
  acc' = (acc + step + (i mod 7)) mod 1000003;
}.acc;

bench_roundtrip(raw: Bytes, n: int[0..=100000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  f0 = ProtoFrame.parseBytes(raw) else #syntaxError(_) -> ProtoFrame(
    magic: 0,
    wire_hdr: 0,
    seq_no: 0,
    ts_delta: 0,
    meta: SubHdr(flags: 0, stream_id: 0),
    crc: 0,
    plen: 0,
    tail_tag: 0
  );
  b = f0.serializeBytes;
  f = ProtoFrame.parseBytes(b) else #syntaxError(_) -> ProtoFrame(
    magic: 0,
    wire_hdr: 0,
    seq_no: 0,
    ts_delta: 0,
    meta: SubHdr(flags: 0, stream_id: 0),
    crc: 0,
    plen: 0,
    tail_tag: 0
  );
  step = f.wire_hdr + f.seq_no + f.ts_delta + f.meta.flags + f.meta.stream_id + f.plen + f.tail_tag;
  acc' = (acc + step + (i mod 11)) mod 1000003;
}.acc;

check_fail_closed() -> int {
  trunc = Bytes(0x5A, 0x50, 0x01, 0x02);
  r_trunc = ProtoFrame.parseBytes(trunc) else #syntaxError(_) -> ProtoFrame(
    magic: 111,
    wire_hdr: 0,
    seq_no: 0,
    ts_delta: 0,
    meta: SubHdr(flags: 0, stream_id: 0),
    crc: 0,
    plen: 0,
    tail_tag: 0
  );
  extra = Bytes(
    0x5A, 0x50, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 4, 0, 0, 0, 5, 6, 0, 7, 0xFF
  );
  r_extra = ProtoFrame.parseBytes(extra) else #syntaxError(_) -> ProtoFrame(
    magic: 222,
    wire_hdr: 0,
    seq_no: 0,
    ts_delta: 0,
    meta: SubHdr(flags: 0, stream_id: 0),
    crc: 0,
    plen: 0,
    tail_tag: 0
  );
  r_trunc.magic + r_extra.magic
}

main() -> int {
  raw = make_sample_frame(42);
  bench_decode_sum(raw, 32) + bench_roundtrip(raw, 32) + check_fail_closed()
}
"#;

const SRC_BOOL_U64_FAIL_CLOSED: &str = r#"
struct BoolU64Frame grammar {
  ok: bool
  big: u64 with endian(#big)
}

check_bool_u64() -> int {
  bad_bool = Bytes(0x02, 0, 0, 0, 0, 0, 0, 0, 1);
  b_err = BoolU64Frame.parseBytes(bad_bool) else #syntaxError(_) -> BoolU64Frame(ok: false, big: 333);
  hi_u64 = Bytes(0x01, 0x80, 0, 0, 0, 0, 0, 0, 5);
  b_hi = BoolU64Frame.parseBytes(hi_u64) else #syntaxError(_) -> BoolU64Frame(ok: false, big: 0);
  hi_tag = if b_hi.ok && b_hi.big < 0 { 444 } else { 0 };
  b_err.big + hi_tag
}

main() -> int = check_bool_u64();
"#;

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn build_jit_pair() -> Result<(CompiledUnit, JitModule, CompiledUnit, JitModule), Box<dyn Error>> {
    let rel = compile_at("buffa_rel", SRC_BUFFA_PROTO, MiddleEndLevel::Release)?;
    let rel_res = rel.residual().ok_or("missing rel residual")?;
    let jit_rel = JitModule::compile(
        &rel_res.residual_module,
        &rel_res.residual_rc_plan,
        JitConfig {
            atoms: rel.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let off = compile_at("buffa_off", SRC_BUFFA_PROTO, MiddleEndLevel::Off)?;
    let off_res = off.residual().ok_or("missing off residual")?;
    let jit_off = JitModule::compile(
        &off_res.residual_module,
        &off_res.residual_rc_plan,
        JitConfig {
            atoms: off.atoms,
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
        },
    )?;
    Ok((rel, jit_rel, off, jit_off))
}

#[test]
fn buffa_wolaz_proto_frame_4way_elf_parity_and_fail_closed() -> TestRes {
    verify_differential_with_mode(
        "buffa_wolaz_proto_4way",
        SRC_BUFFA_PROTO,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    verify_differential_with_mode(
        "buffa_wolaz_bool_u64_4way",
        SRC_BOOL_U64_FAIL_CLOSED,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    Ok(())
}

#[test]
fn buffa_wolaz_core0_pmu_decode_and_roundtrip_zero_alloc() -> TestRes {
    let (rel, jit_rel, off, jit_off) = build_jit_pair()?;
    let bool_u = compile_at(
        "bool_u64",
        SRC_BOOL_U64_FAIL_CLOSED,
        MiddleEndLevel::Release,
    )?;
    let bool_res = bool_u.residual().ok_or("missing bool_u64 residual")?;
    let jit_bool = JitModule::compile(
        &bool_res.residual_module,
        &bool_res.residual_rc_plan,
        JitConfig {
            atoms: bool_u.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let f_mk = find_func(&rel, "make_sample_frame")?;
    let f_dec_rel = find_func(&rel, "bench_decode_sum")?;
    let f_rt_rel = find_func(&rel, "bench_roundtrip")?;
    let f_err_rel = find_func(&rel, "check_fail_closed")?;
    let f_bool_err = find_func(&bool_u, "check_bool_u64")?;
    let f_dec_off = find_func(&off, "bench_decode_sum")?;
    let f_rt_off = find_func(&off, "bench_roundtrip")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let err_out = jit_rel.call_func_owned(f_err_rel, &mut ctx, &[])?;
    assert_eq!(err_out.as_int(), Some(111 + 222));
    ctx.heap.release(err_out)?;
    let bool_out = jit_bool.call_func_owned(f_bool_err, &mut ctx, &[])?;
    assert_eq!(bool_out.as_int(), Some(333 + 444));
    ctx.heap.release(bool_out)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let seed = OwnedWord::int(42);
    let sample_frame = jit_rel.call_func_owned(f_mk, &mut ctx, &[&seed])?;
    assert_eq!(
        ctx.heap
            .inspect_bytes(sample_frame.as_ref(&ctx.heap)?)?
            .len(),
        25
    );

    let small: usize = 512;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );
    let rel_res = rel.residual().ok_or("missing rel residual")?;
    let clif = zed_codegen::dump_module_clif(
        &rel_res.residual_module,
        &rel_res.residual_rc_plan,
        rel.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        clif.contains("0x4000_0000"),
        "expected Wolaz STACK_UNIQ_RC stack-staged records and buffers in CLIF"
    );

    let a0 = ctx.heap.stats().total_allocs;
    let dec_rel_v = jit_rel.call_func_owned(f_dec_rel, &mut ctx, &[&sample_frame, &n_s])?;
    let a1 = ctx.heap.stats().total_allocs;
    let rt_rel_v = jit_rel.call_func_owned(f_rt_rel, &mut ctx, &[&sample_frame, &n_s])?;
    let a2 = ctx.heap.stats().total_allocs;
    let dec_off_v = jit_off.call_func_owned(f_dec_off, &mut ctx, &[&sample_frame, &n_s])?;
    let a3 = ctx.heap.stats().total_allocs;
    let rt_off_v = jit_off.call_func_owned(f_rt_off, &mut ctx, &[&sample_frame, &n_s])?;
    let a4 = ctx.heap.stats().total_allocs;
    let (rel_dec_a, rel_rt_a) = (a1 - a0, a2 - a1);
    let (off_dec_a, off_rt_a) = (a3 - a2, a4 - a3);
    eprintln!(
        "[perf-buffa] RtHeap allocs (n={small}): dec={rel_dec_a}/{off_dec_a} rt={rel_rt_a}/{off_rt_a}"
    );
    assert!(
        rel_dec_a + (2 * small as u64) <= off_dec_a,
        "Wolaz decode must eliminate >= 2*n record allocs (rel={rel_dec_a}, off={off_dec_a})"
    );
    assert!(
        rel_rt_a + (6 * small as u64) <= off_rt_a,
        "Wolaz roundtrip must eliminate >= 6*n record+bytes allocs (rel={rel_rt_a}, off={off_rt_a})"
    );
    assert_eq!(dec_rel_v.as_int(), dec_off_v.as_int());
    assert_eq!(rt_rel_v.as_int(), rt_off_v.as_int());
    for w in [dec_rel_v, rt_rel_v, dec_off_v, rt_off_v] {
        ctx.heap.release(w)?;
    }

    let res_dec_rel = check_scaling(
        "buffa_proto_25b_decode_sum_rel",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_rel
                .call_func_owned(f_dec_rel, &mut ctx, &[&sample_frame, arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let res_dec_off = check_scaling(
        "buffa_proto_25b_decode_sum_off",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_off
                .call_func_owned(f_dec_off, &mut ctx, &[&sample_frame, arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let res_rt_rel = check_scaling(
        "buffa_proto_25b_roundtrip_rel",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_rel
                .call_func_owned(f_rt_rel, &mut ctx, &[&sample_frame, arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let res_rt_off = check_scaling(
        "buffa_proto_25b_roundtrip_off",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_off
                .call_func_owned(f_rt_off, &mut ctx, &[&sample_frame, arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    ctx.heap.release(sample_frame)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let dec_speedup = res_dec_off.work_large as f64 / res_dec_rel.work_large.max(1) as f64;
    let rt_speedup = res_rt_off.work_large as f64 / res_rt_rel.work_large.max(1) as f64;
    eprintln!(
        concat!(
            "[buffa-pmu] decode_25b: metric={:?} rel_ratio={:.2}x ({}->{}) ",
            "bytes={}->{} off_large={} speedup={:.2}x",
        ),
        res_dec_rel.metric,
        res_dec_rel.work_ratio,
        res_dec_rel.work_small,
        res_dec_rel.work_large,
        res_dec_rel.bytes_small,
        res_dec_rel.bytes_large,
        res_dec_off.work_large,
        dec_speedup,
    );
    eprintln!(
        concat!(
            "[buffa-pmu] roundtrip_25b: metric={:?} rel_ratio={:.2}x ({}->{}) ",
            "bytes={}->{} off_bytes={}->{} off_large={} speedup={:.2}x",
        ),
        res_rt_rel.metric,
        res_rt_rel.work_ratio,
        res_rt_rel.work_small,
        res_rt_rel.work_large,
        res_rt_rel.bytes_small,
        res_rt_rel.bytes_large,
        res_rt_off.bytes_small,
        res_rt_off.bytes_large,
        res_rt_off.work_large,
        rt_speedup,
    );

    for res in [&res_dec_rel, &res_rt_rel] {
        res.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
        assert!(
            res.work_ratio <= PREFERRED_RATIO,
            "ratio {:.2}x > {PREFERRED_RATIO}",
            res.work_ratio
        );
        res.assert_bytes(BytesExpectation::ExpectZero)?;
    }
    res_rt_off.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        dec_speedup >= 3.0,
        "expected >= 3x decode speedup, got {dec_speedup:.2}x"
    );
    assert!(
        rt_speedup >= 3.0,
        "expected >= 3x roundtrip speedup, got {rt_speedup:.2}x"
    );

    // Fail-closed negative controls proving every check can fail.
    assert!(
        res_dec_rel
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.5 })
            .is_err()
    );
    assert!(
        res_rt_rel
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    assert!(
        res_rt_off
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}
