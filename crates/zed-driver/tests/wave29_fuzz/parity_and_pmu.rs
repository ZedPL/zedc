//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//! < 1 MB`, `0` compiler symbols, `live_objects() == 0`, `unique_poison_trips() == 0`) and
//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks + fail-closed negative controls for
//! `zedc mcp` and `zedc lsp`.

#![forbid(unsafe_code)]

use std::io::Cursor;

use zed_benchkit::{
    BenchError, BytesExpectation, PREFERRED_RATIO, ScalingReport, WorkExpectation, WorkMetric,
    black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    SyntaxMode, build_aot, compile_source_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zedc::{LspServer, serve_mcp_io_with_root};

use super::prng::{TempDirGuard, TestRes};

const SRC_PARITY_SUM: &str = r#"
struct Acc {
    total: int,
    step: int,
}

Acc.bump(d: int) -> Acc = this with { total = this.total + d };

sum_steps(k: int[0..=200000]) -> int {
    r = loop i {
        initial .a = Acc(total: 0, step: 3);
        while i < k;
        a' = a.bump(a.step + (i mod 5));
    };
    r.a.total
}

main() -> int = sum_steps(64);
"#;

const SRC_PARITY_UTF8: &str = r#"
/// Unicode comment: café π 中 → 🦀
greet_len() -> int {
    s = "café-🦀-zed";
    s.len()
}

main() -> int = greet_len();
"#;

/// Verifies 4-way differential parity, `< 1 MB` stripped AOT ELF with `0` compiler symbols,
/// and `live_objects() == 0` / `unique_poison_trips() == 0` under `ZED_RT_ASSERT_UNIQUE=1`.
pub fn verify_4way_parity_and_zero_leaks() -> TestRes {
    let ws = TempDirGuard::new("parity_4way")?;
    for (tag, src) in [
        ("wave29_sum", SRC_PARITY_SUM),
        ("wave29_utf8", SRC_PARITY_UTF8),
    ] {
        let mut unit = compile_source_with_mode(
            &format!("{tag}.zed"),
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        if unit.has_errors() {
            return Err(format!(
                "[{tag}] compile errors:\n{}",
                unit.render_diagnostics(DiagFormat::Plain)
            )
            .into());
        }
        let oracle_cfg = OracleConfig {
            middle_end: MiddleEndLevel::Release,
            strip_aot: true,
            ..OracleConfig::default()
        };
        let rep = verify_unit_differential(tag, &mut unit, &oracle_cfg)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "[{tag}] stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
            rep.aot_size_bytes
        );

        // Poisoned-heap zero-leak verification under unique-owner enforcement.
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
            },
        )?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        let canonical = {
            let wref = out.as_ref(&rt.heap)?;
            format_word_canonical(&rt, wref)
        };
        rt.heap.release(out)?;
        assert_eq!(canonical, rep.aot_canonical);
        assert_eq!(
            rt.heap.live_objects(),
            0,
            "[{tag}] leaked live heap objects"
        );
        assert_eq!(
            rt.heap.unique_poison_trips(),
            0,
            "[{tag}] unique poison trip"
        );

        // Deep stripped AOT ELF audit: < 1 MB, 0 compiler symbols, 0 debug bytes.
        let elf_path = ws.path().join(tag);
        let mut cfg = BuildConfig::new(&elf_path);
        cfg.strip = true;
        cfg.emit_dwarf = false;
        let _ = build_aot(&unit, &cfg)?;
        let elf_bytes = std::fs::read(&elf_path)?;
        let audit = check_standalone_elf(
            &elf_bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
        assert_eq!(audit.debug_bytes, 0, "stripped AOT ELF leaked debug bytes");
    }
    Ok(())
}

fn assert_linear_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok_and(|v| v == "1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{}: bytes ratio {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

/// Runs Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let ws = TempDirGuard::new("pmu_mcp_lsp")?;

    // 1. O(n) MustAllocate: `zedc mcp` JSON-RPC 2.0 batch dispatch (n vs 8n requests).
    let r_mcp = check_scaling_fresh(
        "wave29_mcp_jsonrpc_batch_linear",
        64,
        3,
        |n| {
            let mut buf = String::with_capacity(n * 48);
            for i in 0..n {
                use std::fmt::Write;
                let _ = writeln!(buf, r#"{{"jsonrpc":"2.0","id":{i},"method":"ping"}}"#);
            }
            buf
        },
        |input| {
            let mut reader = Cursor::new(input.as_bytes());
            let mut out = Vec::with_capacity(input.len());
            let n =
                serve_mcp_io_with_root(&mut reader, &mut out, false, Some(ws.path())).unwrap_or(0);
            black_box((n, out.len()))
        },
    )?;
    assert_linear_report(
        &r_mcp,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. O(n) MustAllocate: `zedc lsp` incremental single-line edits (n vs 8n edits).
    let r_lsp = check_scaling_fresh(
        "wave29_lsp_incremental_edits_linear",
        16,
        3,
        |n| {
            let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
            let _ =
                srv.handle_message(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#);
            let _ = srv.handle_message(
                r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///pmu.zed","languageId":"zed","version":1,"text":"// header\nmain() -> int = 1;\n"}}}"#,
            );
            let _ = srv.drain_notifications();
            let edits: Vec<String> = (0..n)
                .map(|i| {
                    let v = i + 2;
                    let digit = (i % 9) + 1;
                    format!(
                        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"file:///pmu.zed","version":{v}}},"contentChanges":[{{"range":{{"start":{{"line":1,"character":16}},"end":{{"line":1,"character":17}}}},"text":"{digit}"}}]}}}}"#
                    )
                })
                .collect();
            (srv, edits)
        },
        |(mut srv, edits)| {
            let mut notifs = 0usize;
            for msg in &edits {
                let _ = srv.handle_message(msg);
                notifs += srv.drain_notifications().len();
            }
            black_box(notifs)
        },
    )?;
    assert_linear_report(
        &r_lsp,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 3. O(n) ExpectZero: Compiled Zed JIT loop (0 B heap allocation).
    let unit = compile_source_with_mode(
        "wave29_pmu_zero_alloc.zed",
        SRC_PARITY_SUM,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let sym = unit.interner.get("sum_steps").ok_or("missing sum_steps")?;
    let fid = jit.func_by_name(sym).ok_or("missing compiled sum_steps")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let rt_cell = std::cell::RefCell::new(rt);
    let r_zero = check_scaling(
        "wave29_jit_sum_steps_zero_alloc",
        4_096,
        3,
        |n| n as i64,
        |&k| {
            let mut ctx = rt_cell.borrow_mut();
            let arg = OwnedWord::int(k);
            let val = match jit.call_func_owned(fid, &mut ctx, &[&arg]) {
                Ok(out) => {
                    let v = out.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(out);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    assert_linear_report(
        &r_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. O(1) control: constant-time `ping` request independent of N.
    let r_const = check_scaling(
        "wave29_mcp_ping_constant",
        64,
        3,
        |n| n,
        |&_n| {
            let req = b"{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}\n";
            let mut reader = Cursor::new(&req[..]);
            let mut out = Vec::with_capacity(64);
            let handled =
                serve_mcp_io_with_root(&mut reader, &mut out, true, Some(ws.path())).unwrap_or(0);
            black_box((handled, out.len()))
        },
    )?;
    assert!(
        r_const.work_ratio <= 1.5,
        "O(1) ping work ratio {:.2}x > 1.5x",
        r_const.work_ratio
    );

    verify_negative_controls()?;
    Ok(())
}

fn verify_negative_controls() -> TestRes {
    // Control A: O(n^2) quadratic loop must fail with WorkLimitExceeded.
    let quad = check_scaling(
        "wave29_neg_quadratic_work",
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
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail with WorkLimitExceeded, got {quad:?}"
    );

    // Control B: ExpectZero on an allocating closure must fail with UnexpectedAllocation.
    let alloc_rep = check_scaling_fresh(
        "wave29_neg_expect_zero_fails",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero must reject allocating closure"
    );

    // Control C: MustAllocate on a zero-alloc closure must fail with UnexpectedZeroBytes.
    let zero_rep = check_scaling(
        "wave29_neg_must_alloc_fails",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 0usize;
            for i in 0..n {
                s = s.wrapping_add(i);
            }
            black_box(s)
        },
    )?;
    assert!(
        matches!(
            zero_rep.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ),
        "MustAllocate must reject zero-alloc closure"
    );

    // Control D: O(1) workload checked as Linear must fail with WorkBelowMinimum.
    let o1_rep = check_scaling(
        "wave29_neg_o1_as_linear_fails",
        64,
        3,
        |n| n,
        |&n| black_box(n.wrapping_mul(3)),
    )?;
    assert!(
        matches!(
            o1_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
            Err(BenchError::WorkBelowMinimum { .. })
        ),
        "Linear check must reject O(1) workload"
    );
    eprintln!("[PMU negative controls] all 4 fail-closed controls PASS");
    Ok(())
}
