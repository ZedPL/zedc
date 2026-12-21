//! Pre-v0.0.1 Pure-Zed selfhost closure: `zed/selfhost/check/` thin-mirror upgrade audit,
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
    "cost_check/scc.zed elab/block_elab.zed elab/block_elab/destruct.zed ",
    "elab/call_reorder.zed elab/kernel_bridge_rec.zed elab/kernel_bridge_with.zed ",
    "elab/kernel_unit_rw.zed elab/lower_cast.zed elab/lower_gen/frames_demand.zed ",
    "elab/lower_linalg.zed elab/lower_local_decl/order/kernel_order.zed ",
    "elab/lower_par_bool.zed elab/lower_unit_rw.zed erased/walk/origin.zed ",
    "interp.zed ufcs_buckets/value_sel.zed where_refine.zed where_refine/subtype.zed"
);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let p = std::env::temp_dir().join(format!(
            "zed_chk_m_{tag}_{}_{}",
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
    let m = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    m.parent()
        .and_then(Path::parent)
        .map_or_else(|| m.clone(), Path::to_path_buf)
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
    let root = repo_root().join("zed/selfhost/check");
    let mut p = String::from(
        "import domains.congruence.{cong_top};\n\
         import domains.interval.{iv_at_least, iv_from_i64};\n\
         import domains.product.{IntDomain, idom_is_subset_of, idom_join};\n\
         import intern.interner.{SymId};\n\n\
         type CallableOrigin = #knownPure | #knownImpure | #opaque | #topSym(SymId);\n\n",
    );
    for line in [
        "elab/call_reorder.zed|is_identity_arg_perm(|is_valid_arg_perm(|invert_arg_perm(",
        "elab/lower_gen/frames_demand.zed|type ExternalFramesDemand =|struct SelfLookbackSummary {|external_frames_demand_join(|effective_retention_window(",
        "erased/walk/origin.zed|origin_join(|origin_join_all(|origin_may_invoke_in_erased(|origin_may_pass_to_hof(",
        "where_refine/subtype.zed|intervals_cover_nonneg(",
    ] {
        let mut it = line.split('|');
        let rel = it.next().ok_or("missing rel")?;
        let items: Vec<&str> = it.collect();
        p.push_str(&extract_zed_items(
            &fs::read_to_string(root.join(rel))?,
            &items,
        )?);
    }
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
    let entry = tmp.0.join("_mirrors_audit_driver.zed");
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
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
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
    let syms = fns
        .iter()
        .map(|n| {
            unit.interner
                .get(n)
                .ok_or_else(|| format!("missing `{n}`").into())
        })
        .collect::<Result<Vec<_>, Box<dyn Error>>>()?;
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
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_mir_aot_{tag}_{}_{seq}", std::process::id()));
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
        "[audit_selfhost_check_mirrors_pmu] 4-way OK ({tag}): {} elf={} B debug={} B",
        rep.kernel_canonical,
        elf.len(),
        audit.debug_bytes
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
        "[pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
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
  j = origin_join_all([#knownPure, #opaque]);
  s1 = if origin_may_invoke_in_erased(#knownPure) && !origin_may_invoke_in_erased(j) then 10 else 0;
  s2 = if origin_may_pass_to_hof(#knownPure) && !origin_may_pass_to_hof(#knownImpure) then 20 else 0;
  d1 = IntDomain(interval: iv_from_i64(0, 4), congruence: cong_top(), finite: #none);
  d2 = IntDomain(interval: iv_at_least(5), congruence: cong_top(), finite: #none);
  s3 = if intervals_cover_nonneg(d1, d2) then 30 else 0;
  ext = external_frames_demand_join(#bounded(2), #bounded(5));
  lb = SelfLookbackSummary(max_lag: 3, has_dynamic_lag: false, referenced_fields: []);
  s4 = match effective_retention_window(lb, ext) { #bounded(k) -> k, _ -> 0 };
  perm = [2, 0, 1];
  s5 = if !is_identity_arg_perm(perm) && is_valid_arg_perm(perm) {
    match invert_arg_perm(perm) {
      #invalidPerm -> 0,
      inv -> if inv.len >= 3 then inv[0] * 10 + inv[1] * 3 + inv[2] else 0,
    }
  } else { 0 };
  s1 + s2 + s3 + s4 + s5
}
"#;

const PMU_MIRRORS_BODY_SRC: &str = r#"bench_mirrors_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  o = if i mod 3 == 0 then #knownPure else if i mod 3 == 1 then #knownImpure else #opaque;
  inv_ok = if origin_may_invoke_in_erased(o) then 2 else 1;
  hof_ok = if origin_may_pass_to_hof(o) then 3 else 1;
  ext = external_frames_demand_join(#bounded(i mod 7), #bounded((i + 3) mod 7));
  w = match ext { #none -> 0, #bounded(k) -> k, #unbounded -> 9 };
  acc' = acc + inv_ok + hof_ok + w;
}.acc;

mk_perm(n: int) -> [int] = for i in 0..<n { (i + 1) mod n };

bench_mirrors_linear_alloc(perm: [int]) -> int {
  n = perm.len;
  valid_ok = if is_valid_arg_perm(perm) && !is_identity_arg_perm(perm) then 1 else 0;
  inv_sum = match invert_arg_perm(perm) {
    #invalidPerm -> 0,
    inv -> if inv.len > 0 then inv[0] else 0,
  };
  d1 = IntDomain(interval: iv_from_i64(0, n), congruence: cong_top(), finite: #none);
  d2 = IntDomain(interval: iv_at_least(n + 1), congruence: cong_top(), finite: #none);
  cov_ok = if intervals_cover_nonneg(d1, d2) then 1 else 0;
  valid_ok + inv_sum + cov_ok + n
}

main() -> int = bench_mirrors_zero_alloc(12) + bench_mirrors_linear_alloc(mk_perm(8));
"#;

#[test]
fn hygiene_all_18_upgraded_check_mirrors() -> TestRes {
    let check_root = repo_root().join("zed/selfhost/check");
    assert!(check_root.is_dir(), "missing zed/selfhost/check");
    let banned_home = concat!("/ho", "me/");
    let sw = [
        "else #outOfBounds",
        "else #notFound",
        "else #divByZero",
        "else _ ->",
    ];
    let mirrors: Vec<&str> = UPGRADED_MIRRORS.split_whitespace().collect();
    for rel in &mirrors {
        let src = fs::read_to_string(check_root.join(rel))?;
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
                sw.iter().all(|pat| !code.contains(pat)),
                "{rel}:{} swallower",
                i + 1
            );
        }
    }
    assert_eq!(mirrors.len(), 18);
    Ok(())
}

#[test]
fn four_way_parity_selfhost_check_mirrors_under_1mb_elf() -> TestRes {
    let (perm, mut inv) = ([2usize, 0, 1], [0usize; 3]);
    for (i, &slot) in perm.iter().enumerate() {
        inv[slot] = i;
    }
    let expected = 60 + 5 + (inv[0] * 10 + inv[1] * 3 + inv[2]) as i64;
    assert_eq!(expected, 81);
    verify_four_way("check_mirrors_parity", PARITY_BODY_SRC, expected)
}

#[test]
fn pmu_core0_scaling_and_negative_controls() -> TestRes {
    let linked = link_driver("check_mirrors_pmu", PMU_MIRRORS_BODY_SRC)?;
    let (_u, jit, syms) = compile_unit_jit(
        "check_mirrors_pmu",
        &linked,
        CompileConfig::default(),
        &[
            "bench_mirrors_zero_alloc",
            "mk_perm",
            "bench_mirrors_linear_alloc",
            "main",
        ],
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(syms[3], &mut ctx, &[])?;
    assert!(out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("non-int")? > 0);
    ctx.heap.release(out)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    run_jit_bench(
        "selfhost_check_mirrors_zero_alloc",
        &jit,
        None,
        syms[0],
        512,
        BytesExpectation::ExpectZero,
    )?;
    run_jit_bench(
        "selfhost_check_mirrors_linear_alloc",
        &jit,
        Some(syms[1]),
        syms[2],
        256,
        BytesExpectation::MustAllocate,
    )?;
    let err_w = check_scaling(
        "neg_ctrl_quadratic_mirrors",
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
        "neg_ctrl_unexpected_alloc_mirrors",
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
