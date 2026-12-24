//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! across `zed/backend/{x64_full,arm64_full,wasm_full,link}` plus fail-closed
//! negative controls (Rust `O(n^2)`, Zed `O(n^2)`, LCG sublinear `O(1)` vs `Linear`,
//! and `BytesExpectation::{MustAllocate, ExpectZero}` polarity checks).

use std::cell::RefCell;

use zed_benchkit::{
    BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::harness::{TestRes, compile_backend_jit};

const SAMPLES: usize = 5;

const X64_PMU_SRC: &str = r#"
import decode.{decode_inst};
import encode.{encode_inst};
import inst.{mk_inst};

bench_x64_encode_decode(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  ins = mk_inst(9, i mod 16, 0, 0, 0, 0, 0, (i * 131) mod 4096 - 2048);
  step = match encode_inst(ins) {
    #invalidInst -> 0,
    bs -> match decode_inst(bs, 0) {
      #decodeError -> 0,
      d -> d.next_off + d.inst.dst,
    },
  };
  acc' = acc + step;
}.acc;

main() -> int = bench_x64_encode_decode(8);
"#;

const ARM64_PMU_SRC: &str = r#"
import bitmask_imm.{encode_bitmask_imm64_packed};
import decode.{decode_word};
import encode.{encode_inst, mk_inst};

bench_arm64_encode_decode(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  ins = mk_inst(0, i mod 30, (i + 1) mod 30, 0, 0, (i * 17) mod 4096, 0, 0);
  w = encode_inst(ins);
  d = decode_word(w);
  bm = encode_bitmask_imm64_packed(shl(1, (i mod 30) + 1) - 1);
  acc' = acc + d.rd + bm;
}.acc;

main() -> int = bench_arm64_encode_decode(8);
"#;

const WASM_PMU_SRC: &str = r#"
import leb128.{decode_sleb32, encode_sleb32};

bench_wasm_leb128(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = (i * 7919) mod 100000 - 50000;
  step = match encode_sleb32(v) {
    #lebBoundsError -> 0,
    bs -> match decode_sleb32(bs, 0) {
      #lebDecodeError -> 0,
      d -> d.next_pos,
    },
  };
  acc' = acc + step;
}.acc;

main() -> int = bench_wasm_leb128(8);
"#;

const LINK_PMU_SRC: &str = r#"
import reloc_apply.{reloc_patch};

bench_link_reloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  buf = [0, 0, 0, 0, 0, 0, 0, 0];
  step = match reloc_patch(buf, 0, 4198400, 1, 4198400 + i * 4, 0) {
    #relocOverflow -> 0,
    out -> out.len,
  };
  acc' = acc + step;
}.acc;

main() -> int = bench_link_reloc(8);
"#;

const ZED_NEG_QUAD_SRC: &str = r#"
inner_q(j: int, acc: int) -> int =
  if j <= 0 { acc } else { inner_q(j - 1, (acc + j * 3) mod 1000003) };

outer_q(i: int, n: int, acc: int) -> int =
  if i <= 0 { acc } else { outer_q(i - 1, n, inner_q(n, acc)) };

bench_neg_quad(n: int) -> int = outer_q(n, n, 0);

main() -> int = bench_neg_quad(4);
"#;

fn assert_linear_report(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[wave46-pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .map_err(|e| format!("{}: linear work check failed: {e}", rep.name))?;
    rep.assert_bytes(bytes_exp)
        .map_err(|e| format!("{}: bytes expectation failed: {e}", rep.name))?;
    if rep.work_ratio > HARD_LIMIT_RATIO {
        return Err(format!(
            "{}: work_ratio {:.2}x > hard cap {:.1}x",
            rep.name, rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{}: work_ratio {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > HARD_LIMIT_RATIO
    {
        return Err(format!(
            "{}: bytes_ratio {:.2}x > hard cap {:.1}x",
            rep.name, br, HARD_LIMIT_RATIO
        )
        .into());
    }
    Ok(())
}

fn run_backend_jit_pmu(
    backend: &str,
    bench_name: &str,
    fn_name: &str,
    src: &str,
    small_n: usize,
    bytes_exp: BytesExpectation,
) -> TestRes {
    let (jit, syms) = compile_backend_jit(backend, bench_name, src, &[fn_name])?;
    let sym = syms[0];
    let call_err: RefCell<Option<String>> = RefCell::new(None);
    let leak_err: RefCell<Option<String>> = RefCell::new(None);

    let rep = check_scaling(
        bench_name,
        small_n,
        SAMPLES,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            ctx.heap.set_assert_unique_poison(true);
            (n, RefCell::new(ctx), OwnedWord::int(n as i64))
        },
        |(n, ctx, arg)| {
            let _ = n;
            let mut rt = ctx.borrow_mut();
            match jit.call_by_name_owned(sym, &mut rt, &[arg]) {
                Ok(out) => {
                    black_box(&out);
                    let _ = rt.heap.release(out);
                    if rt.heap.unique_poison_trips() != 0 || rt.heap.live_objects() != 0 {
                        let mut slot = leak_err.borrow_mut();
                        if slot.is_none() {
                            *slot = Some(format!(
                                "[{bench_name}] poison={} live={}",
                                rt.heap.unique_poison_trips(),
                                rt.heap.live_objects()
                            ));
                        }
                    }
                }
                Err(e) => {
                    let mut slot = call_err.borrow_mut();
                    if slot.is_none() {
                        *slot = Some(format!("[{bench_name}] JIT call error: {e}"));
                    }
                }
            }
        },
    )?;
    if let Some(err) = call_err.into_inner() {
        return Err(err.into());
    }
    if let Some(err) = leak_err.into_inner() {
        return Err(err.into());
    }
    assert_linear_report(&rep, bytes_exp)
}

fn run_quad_negative_controls() -> TestRes {
    let r_quad = check_scaling(
        "wave46_neg_rust_quad",
        64,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(i.wrapping_mul(j ^ 0x5A));
                }
            }
            black_box(s);
        },
    );
    assert!(
        r_quad.is_err(),
        "fail-closed negative control: Rust O(n^2) unexpectedly passed"
    );

    let unit = compile_source_with_mode(
        "wave46_neg_quad.zed",
        ZED_NEG_QUAD_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let q_sym = unit
        .interner
        .get("bench_neg_quad")
        .ok_or("missing bench_neg_quad")?;
    let q_ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let z_quad = check_scaling(
        "wave46_neg_zed_quad",
        32,
        SAMPLES,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(n as i64);
            let mut rt = q_ctx.borrow_mut();
            if let Ok(out) = jit.call_by_name_owned(q_sym, &mut rt, &[&arg]) {
                black_box(&out);
                let _ = rt.heap.release(out);
            }
        },
    );
    assert!(
        z_quad.is_err(),
        "fail-closed negative control: Zed O(n^2) unexpectedly passed"
    );
    Ok(())
}

fn run_sublinear_and_bytes_negatives() -> TestRes {
    let sub_rep = check_scaling(
        "wave46_neg_lcg_sublinear",
        256,
        SAMPLES,
        |n| n,
        |&_n| {
            let mut x = 0x1234_5678_9ABC_DEF0u64;
            for _ in 0..64 {
                x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            }
            black_box(x);
        },
    )?;
    assert!(
        sub_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err(),
        "fail-closed negative control: O(1) LCG passed Linear work check"
    );
    assert!(
        sub_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "fail-closed negative control: zero-alloc passed MustAllocate"
    );
    let alloc_rep = check_scaling_allocating(
        "wave46_neg_alloc_polarity",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(|i| i.wrapping_mul(31)).collect();
            black_box(v);
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "fail-closed negative control: allocating closure passed ExpectZero"
    );
    eprintln!("[wave46-pmu] all 4 fail-closed negative controls verified PASS");
    Ok(())
}

pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    run_backend_jit_pmu(
        "x64_full",
        "wave46_x64_encode_decode_1x_8x",
        "bench_x64_encode_decode",
        X64_PMU_SRC,
        256,
        BytesExpectation::ExpectZero,
    )?;
    run_backend_jit_pmu(
        "arm64_full",
        "wave46_arm64_encode_decode_1x_8x",
        "bench_arm64_encode_decode",
        ARM64_PMU_SRC,
        256,
        BytesExpectation::MustAllocate,
    )?;
    run_backend_jit_pmu(
        "wasm_full",
        "wave46_wasm_leb128_1x_8x",
        "bench_wasm_leb128",
        WASM_PMU_SRC,
        256,
        BytesExpectation::ExpectZero,
    )?;
    run_backend_jit_pmu(
        "link",
        "wave46_link_reloc_patch_1x_8x",
        "bench_link_reloc",
        LINK_PMU_SRC,
        256,
        BytesExpectation::ExpectZero,
    )?;
    let zero_rep = check_scaling(
        "wave46_rust_zero_alloc_oracle_1x_8x",
        1024,
        SAMPLES,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                acc = acc.wrapping_add((i ^ 0x5A5A).rotate_left((i & 7) as u32));
            }
            black_box(acc);
        },
    )?;
    assert_linear_report(&zero_rep, BytesExpectation::ExpectZero)?;
    run_quad_negative_controls()?;
    run_sublinear_and_bytes_negatives()
}
