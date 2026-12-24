//! Hygiene audit, zero bare-magic-number / zero `RC=2` record-with CoW verification,
//! BiMap/IntervalSet coverage check, 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `debug_bytes == 0`, `0` compiler symbols, `0` RPATHs,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), and Core-0 Hardware-PMU `1x -> 8x`
//! scaling + fail-closed negative controls for `zed/selfhost/resolve/**`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, compile_workspace_file,
    format_source_with_mode, verify_unit_differential,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const BIMAP_FILES: &[&str] = &[
    "zed/selfhost/resolve/deps/ast_ops.zed",
    "zed/selfhost/resolve/deps/mini_lex.zed",
    "zed/selfhost/resolve/manifest_model.zed",
    "zed/selfhost/resolve/model_err.zed",
    "zed/selfhost/resolve/pins_model.zed",
    "zed/selfhost/resolve/prelude_interface_types.zed",
    "zed/selfhost/resolve/scope_graph.zed",
];

const INTERVAL_SET_FILES: &[&str] = &[
    "zed/selfhost/resolve/deps/str_decode.zed",
    "zed/selfhost/resolve/deps/text.zed",
    "zed/selfhost/resolve/pins_model.zed",
    "zed/selfhost/resolve/prelude_interface_codec.zed",
    "zed/selfhost/resolve/prelude_names.zed",
    "zed/selfhost/resolve/scope_graph_foreign.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_idiom_selfhost_resolve_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            collect_zed_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

fn has_rc2_record_with_cow(code: &str) -> bool {
    let Some(with_pos) = code.find(" with {") else {
        return false;
    };
    let lhs = code[..with_pos].trim_end();
    let ident: String = lhs
        .chars()
        .rev()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect::<String>()
        .chars()
        .rev()
        .collect();
    if ident.is_empty() {
        return false;
    }
    let rhs = &code[with_pos..];
    let prefix = format!("{ident}.");
    for method in [".push(", ".set(", ".pop(", ".insert(", ".append("] {
        if rhs.contains(&prefix) && rhs.contains(method) {
            return true;
        }
    }
    false
}

fn check_prod_fn_len(rel: &str, lines: &[&str]) -> TestRes {
    let mut in_fn: Option<(&str, usize)> = None;
    let mut depth: i32 = 0;
    for (idx, line) in lines.iter().enumerate() {
        let lineno = idx + 1;
        let trimmed = line.trim();
        if in_fn.is_none() {
            let cand = trimmed
                .strip_prefix("local ")
                .or_else(|| trimmed.strip_prefix("pub "))
                .unwrap_or(trimmed);
            if let Some(open) = cand.find('(') {
                let name = &cand[..open];
                let ok_ident = !name.is_empty()
                    && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    && !matches!(name, "if" | "while" | "match" | "loop" | "import" | "type");
                if ok_ident && trimmed.contains("->") && trimmed.contains('{') {
                    let delta = line.matches('{').count() as i32 - line.matches('}').count() as i32;
                    if delta > 0 {
                        in_fn = Some((name, lineno));
                        depth = delta;
                    }
                }
            }
        } else if let Some((name, start)) = in_fn {
            depth += line.matches('{').count() as i32 - line.matches('}').count() as i32;
            if depth <= 0 {
                let flen = lineno - start + 1;
                if flen > 80 && !name.starts_with("test_") {
                    return Err(format!("{rel}:{start}: fn `{name}` is {flen} LOC (> 80)").into());
                }
                in_fn = None;
            }
        }
    }
    Ok(())
}

#[test]
fn hygiene_zero_magic_bimap_and_rc1_resolve_sweep() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    collect_zed_files(&root.join("zed/selfhost/resolve"), &mut files)?;
    files.sort();
    assert_eq!(files.len(), 122, "expected 122 resolve .zed files");

    for path in &files {
        let rel = path
            .strip_prefix(&root)
            .unwrap_or(path)
            .to_string_lossy()
            .into_owned();
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "OVER_500: {rel} has {}", lines.len());
        for (i, line) in lines.iter().enumerate() {
            assert!(line.chars().count() <= 110, "OVER_110: {rel}:{}", i + 1);
            let code = line.split("//").next().unwrap_or("");
            assert!(!code.contains(".filter("), "STALE_FILTER: {rel}:{}", i + 1);
            assert!(
                !has_rc2_record_with_cow(code),
                "RC2_COW_WITH: {rel}:{}: {line}",
                i + 1
            );
        }
        check_prod_fn_len(&rel, &lines)?;
        let fmt = format_source_with_mode(&rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "CanonFmt(DotAssign) drift in {rel}");
    }

    for rel in BIMAP_FILES {
        let src = fs::read_to_string(root.join(rel))?;
        assert!(src.contains("<->"), "expected BiMap `<->` in {rel}");
    }
    for rel in INTERVAL_SET_FILES {
        let src = fs::read_to_string(root.join(rel))?;
        assert!(
            src.contains("IntervalSet")
                || src.contains("is Ascii")
                || src.contains("is UnicodeScalar")
                || src.contains("is HexLower"),
            "expected IntervalSet/refinement check in {rel}"
        );
    }

    // Flattened byte loops: zero `byte_at(` loops in spelling and str_bucket_map.
    for rel in [
        "zed/selfhost/resolve/deps/spelling.zed",
        "zed/selfhost/resolve/deps/str_bucket_map.zed",
    ] {
        let src = fs::read_to_string(root.join(rel))?;
        assert!(!src.contains("byte_at("), "stale byte_at() loop in {rel}");
    }

    // Negative control: RC=2 CoW detector MUST fail closed on `s with { f = s.f.push(x) }`.
    assert!(has_rc2_record_with_cow("s with { f = s.f.push(x) }"));
    assert!(!has_rc2_record_with_cow("s0 with { f = xs.push(x) }"));
    Ok(())
}

fn verify_stripped_elf(unit: &CompiledUnit, tag: &str, expected_canonical: &str) -> TestRes {
    let elf_path = temp_elf_path(tag);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] non-zero debug_bytes");
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(run.status.success(), "[{tag}] AOT ELF exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected_canonical);
    eprintln!(
        "[idiom_resolve_4way] {tag}: stripped_elf={} B (< 1 MB), debug_bytes=0, rpaths=0",
        elf_bytes.len()
    );
    Ok(())
}

fn compile_workspace_jit(rel_path: &str) -> Result<(JitModule, CompiledUnit), Box<dyn Error>> {
    let entry = repo_root().join(rel_path);
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled workspace unit")?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "bimap diags: {}",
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
    Ok((jit, unit))
}

#[test]
fn four_way_parity_resolve_and_stripped_elf() -> TestRes {
    let (tag, rel, expected) = (
        "resolve_parity_pmu",
        "zed/selfhost/resolve/tests/audit_resolve_parity_pmu.zed",
        "int:111111",
    );
    let entry = repo_root().join(rel);
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "bimap diags: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_unit_differential(tag, &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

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
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "[{tag}] poison trip");
    verify_stripped_elf(&unit, tag, &rep.kernel_canonical)?;
    Ok(())
}

struct RtOwnedFixture {
    ctx: RefCell<RtContext>,
    arg: Option<OwnedWord>,
}

impl Drop for RtOwnedFixture {
    fn drop(&mut self) {
        if let Some(val) = self.arg.take() {
            let mut ctx = self.ctx.borrow_mut();
            let _ = ctx.heap.release(val);
            assert_eq!(ctx.heap.live_objects(), 0, "RtOwnedFixture leak");
            assert_eq!(ctx.heap.unique_poison_trips(), 0, "RtOwnedFixture poison");
        }
    }
}

fn eval_jit_1arg(jit: &JitModule, sym: SymId, fx: &RtOwnedFixture) -> i64 {
    let mut ctx = fx.ctx.borrow_mut();
    let Some(arg) = fx.arg.as_ref() else {
        return -1;
    };
    let before_live = ctx.heap.live_objects();
    let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[arg]) else {
        return -1;
    };
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .unwrap_or(-1);
    let _ = ctx.heap.release(out);
    debug_assert_eq!(ctx.heap.live_objects(), before_live);
    debug_assert_eq!(ctx.heap.unique_poison_trips(), 0);
    val
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[idiom_resolve_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio < 10.5,
        "work ratio {:.2}x >= 10.5x hard cap for `{}`",
        rep.work_ratio,
        rep.name
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[idiom_resolve_pmu] note: {} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.name, rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br < 10.5,
            "bytes ratio {br:.2}x >= 10.5x for `{}`",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn pmu_scaling_1x_to_8x_resolve_bimap_zero_alloc() -> TestRes {
    let bimap_src = r#"//! Zero-alloc BiMap forward + inverse roundtrip scaling bench.
local DECL_KIND_TAG = { #pdkValue <-> 0, #pdkTypeAlias <-> 1, #pdkStruct <-> 2 };
bench_bimap_roundtrip(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  tag = i mod 4;
  v = DECL_KIND_TAG[DECL_KIND_TAG.inv[tag]] else #notFound -> 0;
  acc' = acc + v;
}.acc;
main() -> int = bench_bimap_roundtrip(12);
"#;
    let unit = compile_source_with_mode(
        "pmu_resolve_bimap",
        bimap_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "bimap diags: {}",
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
    let bench_sym = unit
        .interner
        .get("bench_bimap_roundtrip")
        .ok_or("missing bench_bimap_roundtrip")?;

    let rep = check_scaling(
        "resolve_bimap_roundtrip_1x_to_8x",
        512,
        5,
        |n| RtOwnedFixture {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: Some(OwnedWord::int(n as i64)),
        },
        |fx| black_box(eval_jit_1arg(&jit, bench_sym, fx)),
    )?;
    assert_pmu_linear(&rep, BytesExpectation::ExpectZero)
}

#[test]
fn pmu_scaling_1x_to_8x_resolve_str_join_linear() -> TestRes {
    let (jit, unit) =
        compile_workspace_jit("zed/selfhost/resolve/tests/audit_resolve_parity_pmu.zed")?;
    let mk_sym = unit
        .interner
        .get("bench_make_parts")
        .ok_or("missing bench_make_parts")?;
    let join_sym = unit
        .interner
        .get("bench_str_join_only")
        .ok_or("missing bench_str_join_only")?;

    let rep = check_scaling(
        "resolve_str_join_only_1x_to_8x",
        1200,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_word = OwnedWord::int(n as i64);
            let parts = jit.call_by_name_owned(mk_sym, &mut ctx, &[&n_word]).ok();
            RtOwnedFixture {
                ctx: RefCell::new(ctx),
                arg: parts,
            }
        },
        |fx| black_box(eval_jit_1arg(&jit, join_sym, fx)),
    )?;
    assert_pmu_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "resolve_idiom_neg_ctrl_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |data| {
            let mut acc = 0_u64;
            for &a in data {
                for &b in data {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let rep = check_scaling(
        "resolve_idiom_neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let alloc_err = rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
