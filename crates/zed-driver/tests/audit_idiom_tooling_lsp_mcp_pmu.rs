//! Idiom audit for `zed/tooling/{lsp_handlers,agent_api,agent_review,sketchbook}/**` (§4):
//! eliminates bare numeric ASCII/JSON-RPC/protocol magic comparisons across `watch_probes.zed`,
//! `mcp_stdio.zed`, `explain_catalog.zed`, `vscode_proto.zed`, and sibling tooling modules using
//! named untyped singleton constants, grouped total maps / `BiMap`s, `IntervalSet`s, and `#atom`s.

#![forbid(unsafe_code)]

mod ump_pure_zed_backends_support;

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;

use ump_pure_zed_backends_support::{
    TempDirGuard, link_and_compile_dot, repo_root, stage_backend_driver,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, check_scaling, keep,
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
const TARGET_DIRS: &[&str] = &[
    "zed/tooling/lsp_handlers",
    "zed/tooling/agent_api",
    "zed/tooling/agent_review",
    "zed/tooling/sketchbook",
];

fn collect_target_zed_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let root = repo_root();
    let mut out = Vec::new();
    for rel in TARGET_DIRS {
        for ent in fs::read_dir(root.join(rel))? {
            let fp = ent?.path();
            if fp.extension().and_then(|e| e.to_str()) == Some("zed") {
                out.push(fp);
            }
        }
    }
    out.sort();
    Ok(out)
}

fn compile_source_dot(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let cu = compile_source_with_mode(&format!("{tag}.zed"), src, cfg, DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn verify_four_way_unit(tag: &str, src: &str, cu: &CompiledUnit, expected: &str) -> TestRes {
    let fname = format!("{tag}.zed");
    let rep = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "[{tag}] pre-PE");
    assert_eq!(rep.jit_post_pe_canonical, expected, "[{tag}] post-PE");
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT mismatch");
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
        "[{tag}] 4-way PASS ({expected}), stripped ELF={} B, debug=0, syms=0",
        audit.total_bytes
    );
    Ok(())
}

fn compile_jit_fn(
    tag: &str,
    src: &str,
    entry_name: &str,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let cu = compile_source_dot(tag, src)?;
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

fn assert_pmu_linear(rep: &ScalingReport, min_ratio: f64) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[idiom_tooling_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes=({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(rep.work_ratio >= min_ratio && rep.work_ratio < HARD_LIMIT_RATIO);
    rep.assert_work(WorkExpectation::Linear { min_ratio })?;
    Ok(())
}

fn assert_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "idiom_tooling_neg_ctrl_quadratic",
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
            keep(&acc);
            acc
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "idiom_tooling_neg_ctrl_unexpected_alloc",
        1024,
        3,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push((i as u64).wrapping_mul(3).wrapping_add(1));
            }
            keep(&v);
            v.len()
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "idiom_tooling_neg_ctrl_sublinear_lcg",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
            s
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn t01_hygiene_and_canon_fmt_tooling_lsp_mcp_sketch() -> TestRes {
    let files = collect_target_zed_files()?;
    assert!(files.len() >= 26);
    for path in &files {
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
                !line.contains(concat!("/", "home/")),
                "{}:{} forbidden home-dir path",
                path.display(),
                idx + 1
            );
        }
        let formatted = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("fmt failed for {}: {e}", path.display()))?;
        assert_eq!(src, formatted.formatted, "{} unformatted", path.display());
        let mut int1 = zed_intern::Interner::new();
        let mut int2 = zed_intern::Interner::new();
        let p1 = parse_module_with_mode(FileId(0), &src, &mut int1, DotAssign);
        let p2 = parse_module_with_mode(FileId(0), &formatted.formatted, &mut int2, DotAssign);
        assert!(p1.errors.is_empty(), "{} parse errors", path.display());
        assert!(
            check_modules_structurally_equal_with_mode(
                &p1.arena,
                &int1,
                &p1.top_decls,
                &p2.arena,
                &int2,
                &p2.top_decls,
                DotAssign,
            )
            .is_ok(),
            "{} AST drift under CanonFmt",
            path.display()
        );
    }
    let root = repo_root();
    let wp = fs::read_to_string(root.join("zed/tooling/lsp_handlers/watch_probes.zed"))?;
    assert!(
        wp.contains("local WP_ASCII")
            && wp.contains("local type WpDigit")
            && !wp.contains("wp_match_lit2")
    );
    let mcp = fs::read_to_string(root.join("zed/tooling/agent_api/mcp_stdio.zed"))?;
    assert!(
        mcp.contains("local MCP_DELIM")
            && mcp.contains("local MCP_METHOD")
            && mcp.contains("MCP_DELIM.inv")
    );
    let exp = fs::read_to_string(root.join("zed/tooling/agent_review/explain_catalog.zed"))?;
    assert!(
        exp.contains("local EXPLAIN_RULE")
            && exp.contains("local EXPLAIN_HASH")
            && exp.contains("EXPLAIN_HASH.inv")
    );
    let vsp = fs::read_to_string(root.join("zed/tooling/sketchbook/vscode_proto.zed"))?;
    assert!(
        vsp.contains("local VSP_DELIM")
            && vsp.contains("local VSP_ESC_CP")
            && !vsp.contains("[34, 122, 101, 100")
    );
    eprintln!(
        "[t01] {}/{} PASS (OVER_500=0, OVER_110=0)",
        files.len(),
        files.len()
    );
    Ok(())
}

#[test]
fn t02_four_way_parity_all_four_modules_under_1mb() -> TestRes {
    let root = repo_root();

    let mut wp_src = fs::read_to_string(root.join("zed/tooling/lsp_handlers/watch_probes.zed"))?;
    wp_src.push_str(
        r#"
main() -> int {
  base = "f(x: int) -> int = x + 1;\n".bytes();
  with_p = "f(x: int) -> int = x + 1;\n//> (x + 2) * 3 - 4 div 2\n//> fs + 1\n".bytes();
  s0 = wp_scan_and_hash_prod(base);
  s1 = wp_scan_and_hash_prod(with_p);
  xk = wp_ident_key("x".bytes(), 0, 1);
  p0 = promote_watch_to_test_row(with_p, 0, s0.prod_hash, [xk], [10]);
  p1 = promote_watch_to_test_row(with_p, 1, s0.prod_hash, [xk], [10]);
  if s0.prod_hash == s1.prod_hash && s1.probe_count == 2 && p0.ok && p0.eval_value == 34 && !p1.ok && p1.err == wp_err_impure() then 401 else -1
}
"#,
    );
    let cu_wp = compile_source_dot("idiom_wp_4way", &wp_src)?;
    verify_four_way_unit("idiom_wp_4way", &wp_src, &cu_wp, "int:401")?;

    let mut mcp_src = fs::read_to_string(root.join("zed/tooling/agent_api/mcp_stdio.zed"))?;
    mcp_src.push_str(
        r#"
main() -> int {
  nd = "{\"jsonrpc\":\"2.0\",\"method\":\"initialize\"}\r\n".bytes();
  fn_nd = mcp_parse_stdio_frame(nd);
  s0 = mcp_server_new(1);
  r0 = mcp_handle_request(s0, 1, mcp_m_initialize(), 0, 0, 0);
  r1 = mcp_handle_request(r0.srv, 2, mcp_m_tools_list(), 0, 0, 0);
  r2 = mcp_handle_request(r1.srv, 3, mcp_m_tools_call(), mcp_tool_repair_apply(), 3, 77);
  r3 = mcp_handle_request(r2.srv, 4, mcp_m_shutdown(), 0, 0, 0);
  r4 = mcp_handle_request(r3.srv, 5, mcp_m_tools_list(), 0, 0, 0);
  if test_mcp_stdio_frame_content_type_and_dup_cl() && fn_nd.ok && fn_nd.mode == mcp_frame_ndjson() && r0.ok && r1.ok && r2.ok && r3.ok && !r4.ok && r4.err_code == mcp_err_invalid_request() then 402 else -1
}
"#,
    );
    let cu_mcp = compile_source_dot("idiom_mcp_4way", &mcp_src)?;
    verify_four_way_unit("idiom_mcp_4way", &mcp_src, &cu_mcp, "int:402")?;

    let exp_drv = r#"
import explain_catalog.{
  explain_all_codes_json, explain_catalog_count, explain_category_tag_o1,
  explain_code_id_o1, explain_code_json, explain_code_probe_o1, explain_lookup,
};
main() -> int {
  id1 = explain_code_id_o1("E_CAPABILITY_DENIED");
  id16 = explain_code_id_o1("E_DUPLICATE_NEXT_STATE_ASSIGN");
  id0 = explain_code_id_o1("E_NO_SUCH_RULE");
  p1 = explain_code_probe_o1("E_CAPABILITY_DENIED");
  ok_lk = match explain_lookup("E_REPLAY_CHAIN_TAMPERED") { #notFound -> false, e -> e.id == 10 };
  j1 = explain_code_json("E_HOLE_REMAINING");
  ja = explain_all_codes_json();
  if explain_catalog_count() == 16 && id1 == 1 && id16 == 16 && id0 == 0 && p1 == 17 && explain_category_tag_o1(10) == 6 && ok_lk && j1.byte_len > 40 && ja.byte_len > 200 then 403 else -1
}
"#;
    let (_tmp_e, entry_e) =
        stage_backend_driver("zed/tooling/agent_review", "idiom_exp_4way", exp_drv)?;
    let (linked_e, cu_e) = link_and_compile_dot("idiom_exp_4way", &entry_e)?;
    verify_four_way_unit("idiom_exp_4way", &linked_e, &cu_e, "int:403")?;

    let mut vsp_src = fs::read_to_string(root.join("zed/tooling/sketchbook/vscode_proto.zed"))?;
    vsp_src.push_str(
        r#"
main() -> int {
  u = "file:///a\"b\\c.zed".bytes();
  n1 = vsp_encode_dag_margin(u, 3, 4, 2, 1, 0);
  n2 = vsp_encode_live_doc_sync(u, 3, 99, 5, 0);
  n3 = vsp_encode_cell_result(u, 7, 2, 42, 11, true);
  n4 = vsp_encode_watch_probe(u, 9, "x+1".bytes(), "11".bytes(), 77);
  d1 = vsp_decode_notification(n1.json.bytes());
  d2 = vsp_decode_notification(n2.json.bytes());
  d3 = vsp_decode_notification(n3.json.bytes());
  d4 = vsp_decode_notification(n4.json.bytes());
  bad = vsp_decode_notification("{\"jsonrpc\":\"2.0\",\"method\":\"zed/dagMargin\",\"params\":{}}".bytes());
  if n1.ok && n2.ok && n3.ok && n4.ok && d1.ok && d1.method_id == 1 && d2.ok && d2.method_id == 2 && d3.ok && d3.method_id == 3 && d4.ok && d4.method_id == 4 && !bad.ok && bad.err == vsp_err_invalid_params() then 404 else -1
}
"#,
    );
    let cu_vsp = compile_source_dot("idiom_vsp_4way", &vsp_src)?;
    verify_four_way_unit("idiom_vsp_4way", &vsp_src, &cu_vsp, "int:404")?;
    Ok(())
}

#[test]
fn t03_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let root = repo_root();

    let mut mcp_pmu_src = fs::read_to_string(root.join("zed/tooling/agent_api/mcp_stdio.zed"))?;
    mcp_pmu_src.push_str(
        r#"
bench_mcp_o1(n: int) -> int {
  tid = (abs(n) mod 6) + 1;
  mcp_dispatch_status_o1(true, false, mcp_m_tools_call(), tid, 3) + mcp_lookup_tool_arity(tid)
}
main() -> int = bench_mcp_o1(7);
"#,
    );
    let (o1_jit, fn_o1) = compile_jit_fn("idiom_mcp_o1_jit", &mcp_pmu_src, "bench_mcp_o1")?;
    let o1_rep = check_scaling(
        "idiom_mcp_bimap_dispatch_o1",
        64,
        PMU_RUNS,
        |n| {
            let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
            let args: Vec<OwnedWord> = (0..64i64).map(|i| OwnedWord::int(n as i64 + i)).collect();
            (ctx, args)
        },
        |(ctx, args)| {
            let mut rt = ctx.borrow_mut();
            let mut acc = 0i64;
            for arg in args {
                if let Ok(w) = o1_jit.call_func_owned(fn_o1, &mut rt, &[black_box(arg)]) {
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

    let mut wp_pmu_src =
        fs::read_to_string(root.join("zed/tooling/lsp_handlers/watch_probes.zed"))?;
    wp_pmu_src.push_str(
        r#"
bench_wp_linear(src: Bytes) -> int = wp_eval_all_probes_checksum(src, [], []);
main() -> int = bench_wp_linear("//> 1 + 2 * 3\n".bytes());
"#,
    );
    let (lin_jit, fn_lin) = compile_jit_fn("idiom_wp_lin_jit", &wp_pmu_src, "bench_wp_linear")?;
    let lin_rep = check_scaling(
        "idiom_watch_probes_scan_eval_linear",
        1024,
        PMU_RUNS,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            let mut buf = Vec::with_capacity(n * 32);
            for i in 0..n {
                buf.extend_from_slice(b"f(a: int) -> int = a + 1;\n");
                buf.extend_from_slice(format!("//> ({} + 2) * 3 - 1\n", i % 97).as_bytes());
            }
            let bs = rt
                .heap
                .alloc_bytes_owned(&buf)
                .unwrap_or_else(|_| OwnedWord::int(0));
            let before_live = rt.heap.live_objects();
            (RefCell::new(rt), bs, before_live)
        },
        |(ctx, bs, before_live)| {
            let mut rt = ctx.borrow_mut();
            let v = lin_jit
                .call_func_owned(fn_lin, &mut rt, &[black_box(bs)])
                .map_or(0, |w| {
                    let x = w.as_int().unwrap_or(0);
                    let _ = rt.heap.release(w);
                    x
                });
            assert_eq!(rt.heap.live_objects(), *before_live);
            keep(&v);
            v
        },
    )?;
    assert_pmu_linear(&lin_rep, 4.0)?;
    assert_negative_controls()?;
    eprintln!("[idiom_tooling_pmu] ALL 3 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}
