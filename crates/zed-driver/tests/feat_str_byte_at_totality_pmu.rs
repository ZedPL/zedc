//! Static totality 4-way differential parity + Core-0 Hardware-PMU `1x -> 8x`
//! scaling & negative controls for symbolic `Utf8String.byte_at` / `.char_at`
//! and `Bytes[i]` relational bounds.
//!
//! Run with:
//! `taskset -c 0 env ZED_RT_ASSERT_UNIQUE=1 ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-driver --test feat_str_byte_at_totality_pmu -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, MiddleEndLevel, OracleConfig, SyntaxMode, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_TOTAL_STR_AND_BYTES: &str = r#"
sum_bytes_loop(s: Utf8String) -> int = loop i {
  initial .acc = 0;
  while i < s.byte_len;
  acc' = acc + s.byte_at(i);
}.acc;

edge_bytes(s: Utf8String) -> int {
  n = s.byte_len;
  a = if n > 0 { s.byte_at(0) + s.byte_at(n - 1) } else { 0 };
  b = if s.byte_len >= 2 { s.byte_at(s.byte_len - 1) + s.byte_at(n - 2) } else { 0 };
  a + b
}

window_byte(s: Utf8String, start: int, i: int) -> int =
  if start >= 0 && i >= 0 && start + i < s.byte_len {
    s.byte_at(start + i)
  } else {
    0
  };

char_byte_sum(s: Utf8String) -> int = loop i {
  initial .acc = 0;
  while i < s.len;
  ch = s.char_at(i);
  acc' = acc + ch.byte_len;
}.acc;

bytes_sum(b: Bytes) -> int = loop i {
  initial .acc = 0;
  while i < b.len;
  acc' = acc + b[i];
}.acc;

main() -> int {
  s = "abcXYZ";
  utf = "héllo";
  b = s.bytes();
  sum_bytes_loop(s)
    + edge_bytes(s)
    + window_byte(s, 2, 3)
    + char_byte_sum(utf)
    + bytes_sum(b)
}
"#;

struct StrFixture {
    ctx: RefCell<RtContext>,
    arg_str: RefCell<OwnedWord>,
    expected: u64,
}

impl StrFixture {
    fn new(n: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let mut buf = String::with_capacity(n);
        let mut expected = 0u64;
        for i in 0..n {
            let b = b'a' + (i % 26) as u8;
            buf.push(b as char);
            expected += u64::from(b);
        }
        let arg_str = match ctx.heap.alloc_rope_str_owned(&buf) {
            Ok(w) => w,
            Err(e) => {
                assert_eq!(format!("{e:?}"), "", "alloc_str failed");
                OwnedWord::int(0)
            }
        };
        Self {
            ctx: RefCell::new(ctx),
            arg_str: RefCell::new(arg_str),
            expected,
        }
    }
}

impl Drop for StrFixture {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        let w = std::mem::replace(&mut *self.arg_str.borrow_mut(), OwnedWord::int(0));
        assert!(ctx.heap.release(w).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0, "fixture drop leak");
        assert_eq!(ctx.heap.unique_poison_trips(), 0, "fixture poison trip");
    }
}

fn assert_pmu_report(report: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "[{}] work ratio {:.2}x exceeded preferred cap {:.2}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    eprintln!(
        "[pmu] {}: work_ratio={:.2}x small_bytes={} large_bytes={}",
        report.name, report.work_ratio, report.bytes_small, report.bytes_large,
    );
    Ok(())
}

#[test]
fn four_way_differential_parity_str_byte_at_char_at_and_bytes() -> TestRes {
    // Expected:
    // "abcXYZ" bytes = 97+98+99+88+89+90 = 561
    // edge_bytes("abcXYZ") = (97+90) + (90+89) = 187 + 179 = 366
    // window_byte("abcXYZ", 2, 3) = 'Z' = 90
    // char_byte_sum("héllo") = 6 (1+2+1+1+1 UTF-8 bytes)
    // bytes_sum(b) = 561
    // Total = 561 + 366 + 90 + 6 + 561 = 1584
    let rep = verify_differential_with_mode(
        "str_byte_at_4way_total",
        SRC_TOTAL_STR_AND_BYTES,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "int:1584");
    assert_eq!(rep.jit_pre_pe_canonical, "int:1584");
    assert_eq!(rep.jit_post_pe_canonical, "int:1584");
    assert_eq!(rep.aot_canonical, "int:1584");
    assert!(
        rep.aot_size_bytes < 1_048_576,
        "stripped AOT ELF {} bytes >= 1 MiB",
        rep.aot_size_bytes,
    );
    eprintln!(
        "[4way] canonical={} aot_size_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn soundness_negative_controls_driver_level() -> TestRes {
    let cases = [
        (
            "char_at_from_byte_len",
            r#"
f(s: Utf8String, i: int) -> Utf8String =
  if 0 <= i && i < s.byte_len { s.char_at(i) } else { "" };
main() -> int = f("héllo", 0).byte_len;
"#,
        ),
        (
            "byte_at_off_by_one",
            r#"
f(s: Utf8String, i: int) -> int[0..=255] =
  if 0 <= i && i <= s.byte_len { s.byte_at(i) } else { 0 };
main() -> int = f("abc", 0);
"#,
        ),
        (
            "byte_at_possibly_negative",
            r#"
f(s: Utf8String, i: int) -> int[0..=255] =
  if i < s.byte_len { s.byte_at(i) } else { 0 };
main() -> int = f("abc", 0);
"#,
        ),
    ];
    for (tag, src) in cases {
        let unit = compile_source_with_mode(
            tag,
            src,
            CompileConfig::at(MiddleEndLevel::Off),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            unit.has_errors(),
            "[{tag}] expected compile error for unproved bounds"
        );
        let rendered = unit.render_diagnostics(DiagFormat::Plain);
        assert!(
            rendered.contains("outOfBounds"),
            "[{tag}] expected #outOfBounds diagnostic, got:\n{rendered}"
        );
    }
    Ok(())
}

#[test]
fn pmu_core0_scaling_1x_to_8x_str_byte_at_total_and_negative_controls() -> TestRes {
    let unit = compile_source_with_mode(
        "str_byte_at_pmu",
        SRC_TOTAL_STR_AND_BYTES,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = unit
        .interner
        .get("sum_bytes_loop")
        .ok_or("missing sum_bytes_loop")?;

    let report = check_scaling(
        "str_byte_at_loop_0B_128_to_1024",
        128,
        5,
        StrFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let arg = fx.arg_str.borrow();
            let out = match jit.call_by_name_owned(sym, &mut ctx, &[&*arg]) {
                Ok(v) => v,
                Err(e) => {
                    assert_eq!(format!("{e}"), "", "JIT call failed");
                    return 0;
                }
            };
            let val = out.as_raw_word().payload();
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.unique_poison_trips(), 0, "poison trip during PMU");
            assert_eq!(val, fx.expected, "byte sum mismatch");
            black_box(val)
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&report, BytesExpectation::ExpectZero)?;

    // Negative control 1: MustAllocate fails on 0-byte loop
    assert!(report.assert_bytes(BytesExpectation::MustAllocate).is_err());

    // Negative control 2: Quadratic O(n^2) exceeds work limit
    let quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => assert!(ratio > 20.0),
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // Negative control 3: UnexpectedAllocation fails ExpectZero
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<u64>>().iter().sum::<u64>()),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
