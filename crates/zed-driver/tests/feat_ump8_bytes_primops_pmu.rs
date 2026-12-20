//! UMP-8 unique-owner `Bytes` builder & multi-byte LE `PrimOp`s:
//! 4-way differential parity (`zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped `< 1 MB` AOT ELF),
//! `ZED_RT_ASSERT_UNIQUE=1` poison audit, selfhost `prim_bytes_mut.zed` parity, and
//! `zed-benchkit` Hardware-PMU `1x -> 8x` scaling (`<= 9.0x` insns/bytes, `ExpectZero` in-place)
//! with fail-closed negative controls.

#![forbid(unsafe_code)]

mod ump8_bytes_support;

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, check_standalone_elf, emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_verify::bytes_mut_verify::verify_bytes_mut_module;
use zed_verify::{build_memory_plan_cert, verify_memory_plan_cert};
use zed_zir::{plan_module_rc, plan_static_memory};

use ump8_bytes_support::{
    TempDirGuard, build_parity_zir_module, build_push_loop_zir, eval_parity_in_kernel,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn ump8_bytes_primops_4way_parity_elf_and_zero_leak() -> TestRes {
    let (module, mut it) = build_parity_zir_module()?;
    let rc_plan = plan_module_rc(&module)?;
    let mem_plan = plan_static_memory(&module, &rc_plan)?;
    let cert = build_memory_plan_cert(&module, &it, &mem_plan)?;
    verify_memory_plan_cert(&module, &it, &rc_plan, &mem_plan, &cert)?;
    verify_bytes_mut_module(&module, Some(&rc_plan), Some(&mem_plan))?;
    assert!(mem_plan.node_elisions.values().any(|e| e.elide_cow_check));

    let kernel_i64 = eval_parity_in_kernel()?;
    let atoms = AtomTable::from_interner(&mut it);
    for opt in [OptLevel::Fast, OptLevel::Speed] {
        let jcfg = JitConfig {
            opt_level: opt,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&module, &rc_plan, jcfg)?;
        let mut ctx = RtContext::new(256);
        ctx.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut ctx)?;
        assert_eq!(out.as_raw_word().as_int(), Some(kernel_i64));
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }

    let guard = TempDirGuard::new("aot")?;
    let exe = guard.0.join("ump8_bytes_aot");
    let acfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&module, &rc_plan, None, None, &acfg)?;
    let mut lcfg = LinkConfig::new(&exe);
    lcfg.strip = true;
    link_executable(&obj, &lcfg)?;
    let elf = fs::read(&exe)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    let run = Command::new(&exe)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(run.status.success(), "AOT ELF failed: {:?}", run.stderr);
    assert_eq!(
        String::from_utf8(run.stdout)?.trim(),
        format!("int:{kernel_i64}")
    );
    eprintln!(
        "[ump8_bytes_4way] val={kernel_i64} elf_bytes={}",
        audit.total_bytes
    );
    Ok(())
}

#[test]
fn ump8_bytes_primops_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let (module, mut it) = build_push_loop_zir()?;
    let rc_plan = plan_module_rc(&module)?;
    let atoms = AtomTable::from_interner(&mut it);
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        },
    )?;
    let fid_push = module
        .funcs
        .iter_enumerated()
        .next()
        .ok_or("missing entry")?
        .0;

    // 1. In-place writes within preallocated Bytes: ExpectZero allocations & <= 9.0x work.
    let rep_zero = check_scaling(
        "ump8_bytes_inplace_zero_alloc",
        256,
        5,
        |n| {
            let mut ctx = RtContext::new(256);
            ctx.heap.set_assert_unique_poison(true);
            let buf = ctx.heap.alloc_bytes_owned(&vec![0u8; n]).ok();
            (RefCell::new((ctx, buf)), n)
        },
        |(cell, n)| {
            let mut g = cell.borrow_mut();
            let (ctx, slot) = &mut *g;
            if let Some(mut w) = slot.take() {
                for idx in 0..*n {
                    if let Ok(next) = ctx
                        .heap
                        .bytes_set_at_owned(w, idx, ((idx * 7) & 0xFF) as u8)
                    {
                        w = next;
                    } else {
                        return;
                    }
                }
                if *n >= 16 {
                    let Ok(next) = ctx.heap.bytes_shift_range_owned(w, 0, 4, 8) else {
                        return;
                    };
                    w = next;
                }
                black_box(w.as_raw_word().payload());
                *slot = Some(w);
            }
        },
    )?;
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_zero.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    assert!(rep_zero.work_ratio <= PREFERRED_RATIO);

    // 2. Amortized O(n) BytesPushU64Le from BytesWithCap(16): MustAllocate, <= 9.0x work & bytes.
    let ctx2 = RefCell::new(RtContext::new(256));
    ctx2.borrow_mut().heap.set_assert_unique_poison(true);
    let rep_push = check_scaling(
        "ump8_bytes_amortized_push_u64_le",
        256,
        5,
        |n| n,
        |&n| {
            let mut c = ctx2.borrow_mut();
            let n_w = OwnedWord::int(i64::try_from(n).unwrap_or(256));
            if let Ok(v) = jit.call_func_owned(fid_push, &mut c, &[&n_w]) {
                black_box(v.as_raw_word().payload());
                let _ = c.heap.release(v);
            }
        },
    )?;
    assert_eq!(ctx2.borrow().heap.live_objects(), 0);
    assert_eq!(ctx2.borrow().heap.unique_poison_trips(), 0);
    rep_push.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_push.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    assert!(rep_push.work_ratio <= PREFERRED_RATIO);

    // 3. Fail-closed negative controls: O(n^2) must fail; unexpected alloc must fail ExpectZero.
    let quad = check_scaling(
        "ump8_bytes_neg_quad",
        64,
        3,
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
        "ump8_bytes_neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            black_box(vec![0u8; n].len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn ump8_selfhost_prim_bytes_mut_zed_4way_parity() -> TestRes {
    let selfhost = fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/zir/prim_bytes_mut.zed"),
    )?;
    let driver = r#"
main() -> int {
  m0 = bytes_mut_meta(#bytesWithCap);
  m8 = bytes_mut_meta(#bytesGetU64Le);
  b0 = ref_bytes_push([], 0x55) else #outOfBounds -> [];
  b1 = ref_bytes_push_u32_le(b0, 0x11223344) else #outOfBounds -> [];
  b2 = ref_bytes_set_at(b1, 0, 0x22) else #outOfBounds -> [];
  b3 = ref_bytes_shift_range(b2, 1, 2, 3) else #outOfBounds -> [];
  b4 = ref_bytes_append_slice(b3, b3, 0, 3) else #outOfBounds -> [];
  g32 = ref_bytes_get_u32_le(b4, 1) else #outOfBounds -> 0;
  oob = ref_bytes_get_u64_le(b4, 99) else #outOfBounds -> 7;
  m0.tag + m8.tag + bytes_mut_arity(#bytesAppendSlice) + g32 + oob
}
"#;
    let rep = verify_differential_with_mode(
        "ump8_selfhost_prim_bytes_mut",
        &format!("{selfhost}\n{driver}"),
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
