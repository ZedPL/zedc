//! Pre-v0.0.1 Pure-Zed selfhost closure: `zed/selfhost/driver/` thin-mirror upgrade audit,
//! Rust<->Zed semantic parity, 4-way `< 1 MB` stripped ELF parity, zero-leak/zero-poison
//! verification, and Core-0 `1x -> 8x` hardware-PMU scaling + fail-closed negative controls.

#![forbid(unsafe_code)]
use std::{
    cell::RefCell,
    collections::BTreeSet,
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const UPGRADED_MIRRORS: &str = concat!(
    "workspace_loader/resolve_grants.zed gardel/value_cursor.zed ",
    "gardel/relevant_laws.zed gardel/compat_diff_compare.zed ",
    "incremental_session_symbol.zed live_patch/txn.zed ",
    "gardel/black_box.zed doc_site/trust_box.zed ",
    "lsp_session/completion_dot.zed gardel/compat_diff_extract.zed ",
    "oracle_opt.zed oracle/tree_shake_bridge.zed ",
    "pure_zed_be/private_dir.zed agent_edit_member.zed ",
    "doc_site/markdown.zed unit_link.zed ",
    "compile_dag_budget.zed pure_zed_be/cache.zed"
);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let p = std::env::temp_dir().join(format!(
            "zed_drv_m_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&p)?;
        Ok(Self(fs::canonicalize(&p)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf()
}

fn extract_zed_items(src: &str, prefixes: &[&str]) -> Result<String, Box<dyn Error>> {
    let lines: Vec<&str> = src.lines().collect();
    let mut out = String::new();
    for pref in prefixes {
        let mut i = lines
            .iter()
            .position(|ln| ln.starts_with(pref))
            .ok_or_else(|| format!("missing `{pref}`"))?;
        let (mut depth, mut open) = (0i32, false);
        while let Some(&ln) = lines.get(i) {
            out.push_str(ln);
            out.push('\n');
            depth += ln.bytes().filter(|&b| b == b'{').count() as i32
                - ln.bytes().filter(|&b| b == b'}').count() as i32;
            open |= ln.contains('{');
            let e = ln.trim_end();
            i += 1;
            if (open && depth <= 0 && (e.ends_with('}') || e.ends_with(';')))
                || (!open && e.ends_with(';'))
            {
                break;
            }
        }
    }
    Ok(out)
}

fn build_mirrors_prelude() -> Result<String, Box<dyn Error>> {
    let root = repo_root().join("zed/selfhost/driver");
    let mut p = String::from(concat!(
        "import driver.compile_dag_budget.{CompileDagPolyBudget, PolyBudgetConfig, SpecRequest, ",
        "audit_compile_dag_specs, check_spec_budget, compile_dag_poly_budget_new, ",
        "poly_budget_config_strict, poly_budget_total_fallbacks, run_poly_budget_batch};\n",
        "import driver.gardel.black_box.{BlackBoxDecl, BlackBoxRef, PrivateFieldAccess, ",
        "PrivateFieldDecl, audit_black_box_with_fields};\n",
        "import driver.gardel.compat_diff_extract.{compat_align_up, solve_compat_struct_layout};\n",
        "import driver.gardel.relevant_laws.{RelevantLaw, count_laws_by_category, dedup_sort_relevant_laws};\n",
        "import driver.gardel.value_cursor.{ValueFieldEntry, value_cursor_depth, value_cursor_enter_field, value_cursor_with_redacted};\n",
        "import driver.pure_zed_be.private_dir.{parse_proc_uid_line, unix_o_nofollow_for, verify_private_dir_policy};\n\n",
    ));
    p.push_str(&extract_zed_items(
        &fs::read_to_string(root.join("oracle/tree_shake_bridge.zed"))?,
        &[
            "struct TreeShakeRemap {",
            "struct CallGraphEdge {",
            "compute_reachable_funcs(",
            "shake_for_executable_lowering_plan(",
            "build_func_remap_from_reach(",
        ],
    )?);
    Ok(p)
}

fn link_driver(tag: &str, body_src: &str) -> Result<String, Box<dyn Error>> {
    let full = format!("{}{body_src}", build_mirrors_prelude()?);
    let tmp = TempDirGuard::new(tag)?;
    let selfhost = repo_root().join("zed/selfhost");
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let (mut seen, mut q) = (BTreeSet::new(), Vec::new());
    let push_imp = |s: &str, q: &mut Vec<String>| {
        for ln in s.lines() {
            if let Some(r) = ln.strip_prefix("import ")
                && let Some(i) = r.rfind(".{")
            {
                q.push(r[..i].trim().to_string());
            }
        }
    };
    push_imp(&full, &mut q);
    while let Some(m) = q.pop() {
        if !seen.insert(m.clone()) {
            continue;
        }
        let rel = format!("{}.zed", m.replace('.', "/"));
        let sf = selfhost.join(&rel);
        if !sf.is_file() {
            continue;
        }
        let df = tmp.0.join(&rel);
        if let Some(p) = df.parent() {
            fs::create_dir_all(p)?;
        }
        let body = fs::read_to_string(&sf)?;
        push_imp(&body, &mut q);
        fs::write(&df, body)?;
    }
    let entry = tmp.0.join("_driver_mirrors_audit.zed");
    fs::write(&entry, &full)?;
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        },
    )?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_unit_jit(
    tag: &str,
    linked: &str,
    cfg: CompileConfig,
    fns: &[&str],
) -> Result<(zed_driver::CompiledUnit, JitModule, Vec<zed_intern::SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, linked, cfg, DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] {}",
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
    let syms: Vec<_> = fns
        .iter()
        .map(|n| {
            unit.interner
                .get(n)
                .ok_or_else(|| format!("missing `{n}`").into())
        })
        .collect::<Result<_, Box<dyn Error>>>()?;
    Ok((unit, jit, syms))
}

fn verify_four_way(tag: &str, body_src: &str, expected: i64) -> TestRes {
    let linked = link_driver(tag, body_src)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("[{tag}] verify_differential_with_mode: {e}"))?;
    let want = format!("int:{expected}");
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        [&want, &want, &want, &want]
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let (unit, jit, syms) = compile_unit_jit(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        &["main"],
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(syms[0], &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects() + ctx.heap.unique_poison_trips(), 0);
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_dmir_aot_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    eprintln!(
        "[driver_mirrors_pmu] 4-way OK ({tag}): {} elf={} B",
        rep.kernel_canonical,
        elf.len()
    );
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn call_one(
    jit: &JitModule,
    sym: zed_intern::SymId,
    ctx: &mut RtContext,
    arg: &OwnedWord,
    base: u64,
) {
    if let Ok(out) = jit.call_by_name_owned(sym, ctx, &[arg]) {
        black_box(
            out.as_ref(&ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int()),
        );
        let _ = ctx.heap.release(out);
    }
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (base, 0)
    );
}

fn run_jit_bench(
    name: &str,
    jit: &JitModule,
    mk_sym: Option<zed_intern::SymId>,
    sym: zed_intern::SymId,
    small: usize,
    bytes_exp: BytesExpectation,
) -> TestRes {
    let rep: ScalingReport = if matches!(bytes_exp, BytesExpectation::ExpectZero) {
        check_scaling(
            name,
            small,
            5,
            |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
            |(n, ctx)| call_one(jit, sym, &mut ctx.borrow_mut(), &OwnedWord::int(*n), 0),
        )?
    } else {
        check_scaling_fresh(
            name,
            small,
            5,
            |n| {
                let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
                let nw = OwnedWord::int(n as i64);
                let arg = mk_sym
                    .and_then(|m| jit.call_by_name_owned(m, &mut ctx, &[&nw]).ok())
                    .unwrap_or(nw);
                let base = ctx.heap.live_objects();
                (ctx, arg, base)
            },
            |(mut ctx, arg, base)| {
                call_one(jit, sym, &mut ctx, &arg, base);
                let _ = ctx.heap.release(arg);
            },
        )?
    };
    eprintln!(
        "[pmu] {} ({:?}): work={:.2}x bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if matches!(bytes_exp, BytesExpectation::MustAllocate) {
        assert!(rep.bytes_ratio.ok_or("missing bytes_ratio")? <= PREFERRED_RATIO);
    }
    Ok(())
}

const PARITY_BODY_SRC: &str = r#"main() -> int {
  vc = value_cursor_with_redacted(
    #record([ValueFieldEntry(name: "pub_x", value_repr: "42"), ValueFieldEntry(name: "secret", value_repr: "99")]),
    ["secret"],
  );
  s1 = match value_cursor_enter_field(vc, "secret") { #redacted -> 10, _ -> 0 } + match value_cursor_enter_field(vc, "pub_x") { #redacted -> 0, #notFound -> 0, c2 -> if value_cursor_depth(c2) == 1 then 10 else 0 };
  laws = dedup_sort_relevant_laws([
    RelevantLaw(category: #security, id: "sec.ct", name: "ct", formula: "ct", source: "annot"),
    RelevantLaw(category: #algebraic, id: "alg.comm", name: "comm", formula: "a+b=b+a", source: "iface"),
    RelevantLaw(category: #algebraic, id: "alg.comm", name: "comm", formula: "a+b=b+a", source: "iface"),
  ]);
  s3 = if laws.len == 2 && count_laws_by_category(laws, #algebraic) == 1 then 15 else 0;
  bb = audit_black_box_with_fields(
    [BlackBoxDecl(name: "helper", is_local: true, is_test: false)],
    [PrivateFieldDecl(struct_name: "Box", field_name: "raw")],
    [BlackBoxRef(test_name: "t1", target_symbol: "helper", line: 10, col: 4)],
    [PrivateFieldAccess(test_name: "t1", struct_name: "Box", field_name: "raw", line: 12, col: 8)],
  );
  s4 = if !bb.passed && bb.violations.len == 2 then 20 else 0;
  lay = solve_compat_struct_layout([1, 4, 2], [1, 4, 2], 0, 1);
  s5 = lay.size + lay.align;
  rep = run_poly_budget_batch([
    SpecRequest(def_id: 1, key_hash: 11, estimated_nodes: 10, nesting_depth: 1),
    SpecRequest(def_id: 1, key_hash: 11, estimated_nodes: 10, nesting_depth: 1),
    SpecRequest(def_id: 1, key_hash: 12, estimated_nodes: 10, nesting_depth: 1),
    SpecRequest(def_id: 1, key_hash: 13, estimated_nodes: 10, nesting_depth: 1),
  ], PolyBudgetConfig(enabled: true, max_specs_per_fn: 2, max_specs_per_module: 8, max_node_growth: 100, max_nesting_depth: 4));
  s6 = if rep.admitted_specs == 2 && rep.reused_specs == 1 && poly_budget_total_fallbacks(rep) == 1 then 25 else 0;
  uid_ok = match parse_proc_uid_line("Uid:	1000	1001	1000	1000") { 1001 -> true, _ -> false };
  pol_ok = match verify_private_dir_policy("/tmp/z", false, true, 1001, 1001, 493) { #ok(true) -> true, _ -> false };
  s7 = if unix_o_nofollow_for("linux", "x86_64") == 131072 && uid_ok && pol_ok then 15 else 0;
  rm = shake_for_executable_lowering_plan(4, [0], [CallGraphEdge(caller: 0, callee: 2), CallGraphEdge(caller: 2, callee: 3)]);
  s8 = if rm.funcs_removed == 1 then 10 else 0;
  s1 + s3 + s4 + s5 + s6 + s7 + s8
}
"#;

const PMU_MIRRORS_BODY_SRC: &str = r#"bench_driver_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  a = compat_align_up(i * 13 + 3, 8);
  f = unix_o_nofollow_for("linux", "x86_64");
  acc' = acc + (a mod 97) + (f mod 17);
}.acc;

mk_live_flags(n: int) -> [bool] = for i in 0..<n { i mod 2 == 0 };

bench_driver_linear_alloc(live: [bool]) -> int {
  rm = build_func_remap_from_reach(live);
  rm.funcs_removed + rm.func_remap.len
}

main() -> int = bench_driver_zero_alloc(12) + bench_driver_linear_alloc(mk_live_flags(16));
"#;

#[test]
fn hygiene_all_18_upgraded_driver_mirrors() -> TestRes {
    let drv_root = repo_root().join("zed/selfhost/driver");
    let (banned_home, sw) = (
        concat!("/ho", "me/"),
        [
            "else #outOfBounds",
            "else #notFound",
            "else #divByZero",
            "else _ ->",
        ],
    );
    let mirrors: Vec<&str> = UPGRADED_MIRRORS.split_whitespace().collect();
    for rel in &mirrors {
        let src = fs::read_to_string(drv_root.join(rel))?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "{rel}: {} LOC", lines.len());
        for (i, ln) in lines.iter().enumerate() {
            let code = ln.split("//").next().unwrap_or("");
            assert!(
                ln.chars().count() <= 110
                    && !ln.contains(banned_home)
                    && !code.contains(".filter("),
                "{rel}:{}",
                i + 1
            );
            assert!(
                sw.iter().all(|p| !code.contains(p)),
                "{rel}:{} swallower",
                i + 1
            );
        }
    }
    assert_eq!(mirrors.len(), 18);
    Ok(())
}

#[test]
fn four_way_parity_selfhost_driver_mirrors_under_1mb_elf() -> TestRes {
    let align_up = |v: i64, a: i64| if v % a == 0 { v } else { v + (a - v % a) };
    let (off, max_al) = [(1i64, 1i64), (4, 4), (2, 2)]
        .into_iter()
        .fold((0i64, 1i64), |(o, m), (s, a)| {
            (align_up(o, a) + s, m.max(a))
        });
    let expected = 10 + 10 + 15 + 20 + (align_up(off, max_al) + max_al) + 25 + 15 + 10;
    assert_eq!(expected, 121);
    verify_four_way("driver_mirrors_parity", PARITY_BODY_SRC, expected)
}

#[test]
fn pmu_core0_scaling_and_negative_controls() -> TestRes {
    let linked = link_driver("driver_mirrors_pmu", PMU_MIRRORS_BODY_SRC)?;
    let (_u, jit, syms) = compile_unit_jit(
        "driver_mirrors_pmu",
        &linked,
        CompileConfig::default(),
        &[
            "bench_driver_zero_alloc",
            "mk_live_flags",
            "bench_driver_linear_alloc",
            "main",
        ],
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(syms[3], &mut ctx, &[])?;
    assert!(out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("non-int")? > 0);
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects() + ctx.heap.unique_poison_trips(), 0);
    run_jit_bench(
        "selfhost_driver_mirrors_zero_alloc",
        &jit,
        None,
        syms[0],
        512,
        BytesExpectation::ExpectZero,
    )?;
    run_jit_bench(
        "selfhost_driver_mirrors_linear_alloc",
        &jit,
        Some(syms[1]),
        syms[2],
        256,
        BytesExpectation::MustAllocate,
    )?;
    let err_w = check_scaling(
        "neg_ctrl_quadratic_driver_mirrors",
        64,
        5,
        |n| n,
        |&n| {
            black_box((0..n).fold(0u64, |a, i| {
                (0..n).fold(a, |b, j| b.wrapping_add(black_box((i ^ j) as u64)))
            }));
        },
    )
    .and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(matches!(err_w, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc_driver_mirrors",
        64,
        5,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<_>>().len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
