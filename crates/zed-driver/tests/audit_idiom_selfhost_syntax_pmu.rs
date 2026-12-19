//! Idiomatic zero-magic, constant-map/BiMap, and `#atom` sweep audit for `zed/selfhost/syntax/**`:
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, `0` compiler symbols, `0` RPATHs, `live_objects() == 0`,
//!   `unique_poison_trips() == 0` under `ZED_RT_ASSERT_UNIQUE=1`)
//! - Zero residual `MapMake` / `MapGet` verification for auto-total constant-map & BiMap lookups
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`O(1)` `ExpectZero` + `O(n)` `MustAllocate`) and
//!   fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`)
//! - Static hygiene audit across all `.zed` files under `zed/selfhost/syntax/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{FuncId, NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn copy_dir_zed(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for ent in fs::read_dir(src)? {
        let ent = ent?;
        let p = ent.path();
        let out = dst.join(ent.file_name());
        if p.is_dir() {
            copy_dir_zed(&p, &out)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, &out)?;
        }
    }
    Ok(())
}

fn link_syntax_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed_idiom_syn_{tag}_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let sh = repo_root().join("zed/selfhost");
    fs::copy(sh.join("zed.manifest"), dir.join("zed.manifest"))?;
    for sub in ["ds", "intern", "span", "syntax"] {
        copy_dir_zed(&sh.join(sub), &dir.join(sub))?;
    }
    let entry = dir.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(
        !ws.has_errors(),
        "{tag}:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

struct CompiledMod {
    jit: JitModule,
    fid: FuncId,
}

impl CompiledMod {
    fn compile_driver(tag: &str, entry_src: &str, nm: &str) -> Result<Self, Box<dyn Error>> {
        let src = link_syntax_driver(tag, entry_src)?;
        let unit = compile_source_with_mode(
            tag,
            &src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "{tag}:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let sym = unit
            .interner
            .get(nm)
            .ok_or_else(|| format!("missing `{nm}`"))?;
        let fid = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find_map(|(id, f)| (f.name == sym).then_some(id))
            .ok_or_else(|| format!("missing residual func `{nm}`"))?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fid })
    }
}

fn call_i64_and_release(
    jit: &JitModule,
    fid: FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> i64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let val = out
        .as_ref(&ctx.heap)
        .unwrap_or_else(|e| unreachable!("out ref failed: {e:?}"))
        .as_word()
        .as_int()
        .unwrap_or_else(|| unreachable!("expected int return"));
    assert!(ctx.heap.release(out).is_ok());
    val
}

fn run_four_way_and_aot(src: &str, tag: &str, expected: i64, expect_zero_maps: bool) -> TestRes {
    let mut unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_unit_differential(tag, &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    if expect_zero_maps {
        let main_sym = unit.interner.get("main").ok_or("missing main")?;
        let rm = &res.residual_module;
        let mb = rm
            .funcs
            .values()
            .find(|f| f.name == main_sym)
            .ok_or("no main")?
            .body;
        let (mut stack, mut makes, mut gets) = (vec![mb], 0usize, 0usize);
        while let Some(rid) = stack.pop() {
            for &nid in rm.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                match rm.nodes.get(nid).map(|n| n.kind) {
                    Some(NodeKind::Prim(PrimOp::MapMake)) => makes += 1,
                    Some(NodeKind::Prim(PrimOp::MapGet)) => gets += 1,
                    Some(NodeKind::Theta { body } | NodeKind::Lambda { body, .. }) => {
                        stack.push(body)
                    }
                    Some(NodeKind::Gamma { branches }) => {
                        stack.extend_from_slice(rm.gamma_branches(branches).unwrap_or(&[]));
                    }
                    _ => {}
                }
            }
        }
        assert_eq!((makes, gets), (0, 0), "[{tag}] residual maps in main");
    }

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
    assert_eq!(
        out.as_ref(&ctx.heap)?.as_word().as_int(),
        Some(expected),
        "[{tag}] JIT result mismatch"
    );
    ctx.heap.release(out)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0),
        "[{tag}] JIT heap leak or poison trip"
    );

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin = std::env::temp_dir().join(format!(
        "zed_idiom_syn_aot_{tag}_{}_{seq}",
        std::process::id()
    ));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let rpaths = extract_elf_rpaths(&elf_bytes)?;
    assert!(rpaths.is_empty(), "[{tag}] unexpected RPATHs: {rpaths:?}");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

#[test]
fn four_way_parity_const_maps_bimaps_zero_residual_maps() -> TestRes {
    let src = link_syntax_driver(
        "const_maps_bimap",
        r#"
import syntax.consts.{ASCII, BITS, F32, F64, SYNTAX_LIMITS, UNICODE, UTF8};
import syntax.format.prec_const.{BIN_OP_PREC, EXPR_PREC, TYPE_PREC, bin_prec, par_bool_prec};

main() -> int {
  a = ASCII[#tab] + ASCII[#lf] + ASCII[#space] + ASCII[#del];
  u = UTF8[#asciiEnd] + UTF8[#maxByte] + UTF8[#bomLen];
  b = BITS[#decBase] + BITS[#hexBase] + BITS[#w64] + SYNTAX_LIMITS[#atxMaxHashes];
  f = F64[#expBias] + F32[#expBias] + (if UNICODE[#maxScalar] == 0x10FFFF then 1 else 0);
  p = EXPR_PREC[#atom] + TYPE_PREC[#atom] + BIN_OP_PREC[#pow] + bin_prec(#mul) + par_bool_prec(#and);
  inv = match TYPE_PREC.inv[6] { #atom -> 100, _ -> 0 };
  a + u + b + f + p + inv
}
"#,
    )?;
    // a = 9+10+32+127 = 178; u = 128+255+3 = 386; b = 10+16+64+6 = 96;
    // f = 1023+127+1 = 1151; p = 26+6+22+18+4 = 76; inv = 100 -> total = 1987.
    run_four_way_and_aot(&src, "const_maps_bimap", 1987, true)
}

#[test]
fn four_way_parity_atom_peg_compile_and_indent4_and_lexer() -> TestRes {
    let peg_src = link_syntax_driver(
        "atom_peg",
        r#"
import syntax.peg.compile.{compiled_peg_compile};
import syntax.peg.parse.{parse_peg};
main() -> int = match parse_peg("Rule = 'a'* 'b'+ 'c'? &'d' !'e'") {
  #syntax(_) -> 0,
  g -> match compiled_peg_compile(g) {
    #duplicateRule(_) -> 0, #invalidCharClass(_) -> 0, #nestingTooDeep(_) -> 0,
    #tableOverflow(_) -> 0, #undefinedRule(_) -> 0, #unknownTopRule(_) -> 0,
    c -> if c.clauses.len > 0 then 1 else 0,
  },
};
"#,
    )?;
    run_four_way_and_aot(&peg_src, "atom_peg", 1, false)?;
    let lex_src = link_syntax_driver(
        "indent4_lex_float",
        r#"
import intern.interner.{interner_new};
import span.types.{file_id_new};
import syntax.error.{format_diag_char};
import syntax.fmt_indent4.{canon4_imports_packed};
import syntax.lexer.{lex_recovering};
import syntax.user_grammar.float_ieee.{parse_dec_f64_bits};
main() -> int {
  p1 = if canon4_imports_packed("import a.{x};\nimport b.{y};\nf() = 1;\n") then 10 else 0;
  p2 = if !canon4_imports_packed("import a.{x};\n\nimport b.{y};\nf() = 1;\n") then 20 else 0;
  (_it, lx) = lex_recovering(file_id_new(0), "x = \"hello\\u{41}\";", interner_new());
  ch_ok = if format_diag_char(0x200B) == "U+200B" && format_diag_char(65) == "A" then 30 else 0;
  fbs = "1.5".bytes();
  f_ok = if parse_dec_f64_bits(fbs, 0, fbs.len) == 0x3FF8_0000_0000_0000 then 40 else 0;
  p1 + p2 + lx.tokens.len + ch_ok + f_ok
}
"#,
    )?;
    // p1=10; p2=20; lx.tokens: x, =, "helloA", ;, eof => 5; ch_ok=30; f_ok=40 -> 105.
    run_four_way_and_aot(&lex_src, "indent4_lex_float", 105, false)
}

#[test]
fn pmu_scaling_o1_const_maps_and_on_syntax_pipeline_plus_negative_controls() -> TestRes {
    // 1. O(1) ExpectZero: constant-map & BiMap forward/inverse lookups across 1x -> 8x dummy n.
    let o1_mod = CompiledMod::compile_driver(
        "pmu_o1_cmaps",
        r#"
import syntax.consts.{ASCII, BITS, UTF8};
import syntax.format.prec_const.{BIN_OP_PREC, EXPR_PREC, TYPE_PREC};

bench_o1(n: int) -> int {
  loop i {
    initial .acc = n;
    while i < 512;
    k = TYPE_PREC.inv[6];
    tag = match k { #atom -> TYPE_PREC[#atom], _ -> 0 };
    acc' = bitXor(acc, ASCII[#space] + UTF8[#maxByte] + BITS[#w64] + EXPR_PREC[#atom] + BIN_OP_PREC[#mul] + tag);
  }.acc
}
main() -> int = bench_o1(0);
"#,
        "bench_o1",
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep_o1 = check_scaling(
        "idiom_syntax_const_map_bimap_o1_zero_alloc",
        64,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let v = call_i64_and_release(&o1_mod.jit, o1_mod.fid, &mut ctx, &[arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v as u64)
        },
    )?;
    assert!(matches!(rep_o1.metric, WorkMetric::RetiredInstructions));
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. O(n) MustAllocate: lexing + canon4_imports_packed across n = 64 -> 512 declarations.
    let on_mod = CompiledMod::compile_driver(
        "pmu_on_syntax",
        r#"
import intern.interner.{interner_new};
import span.types.{file_id_new};
import syntax.fmt_indent4.{canon4_imports_packed};
import syntax.lexer.{lex_recovering};

bench_lex_and_packed(src: Utf8String) -> int {
  (_it, lx) = lex_recovering(file_id_new(0), src, interner_new());
  pk = if canon4_imports_packed(src) then 1 else 0;
  lx.tokens.len + lx.errors.len + pk
}
main() -> int = bench_lex_and_packed("import a.{x};\nf() = 1;\n");
"#,
        "bench_lex_and_packed",
    )?;
    let rep_on = check_scaling_fresh(
        "idiom_syntax_lex_and_packed_64_to_512",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 32 + 64);
            for i in 0..n {
                src.push_str(&format!("import m{i}.{{a{i}}};\n"));
            }
            src.push_str("\nf() -> int = 1 + 2;\n");
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let s_word = c
                .heap
                .alloc_rope_str_owned(&src)
                .unwrap_or_else(|e| unreachable!("alloc_rope_str_owned failed: {e:?}"));
            (c, s_word)
        },
        |(mut c, s_word)| {
            let v = call_i64_and_release(&on_mod.jit, on_mod.fid, &mut c, &[&s_word]);
            assert!(c.heap.release(s_word).is_ok());
            assert_eq!(
                (c.heap.live_objects(), c.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v as u64)
        },
    )?;
    assert!(matches!(rep_on.metric, WorkMetric::RetiredInstructions));
    rep_on.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_on.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_on.work_ratio <= LINEAR_CAP,
        "lex_and_packed work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_on.work_ratio
    );

    // 3. Fail-closed negative control 1: WorkLimitExceeded via LCG-driven O(n^2) loop.
    let neg_quad = check_scaling(
        "idiom_syntax_neg_ctrl_quadratic_lcg",
        96,
        3,
        |n| n,
        |&n| {
            let mut st: u64 = 0x9E37_79B9_7F4A_7C15;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    st = st
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(i ^ j ^ 1);
                }
            }
            black_box(st)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 4. Fail-closed negative control 2: UnexpectedAllocation under ExpectZero.
    let neg_alloc = check_scaling(
        "idiom_syntax_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
    Ok(())
}

#[test]
fn static_hygiene_selfhost_syntax_zero_drift() -> TestRes {
    let mut files = Vec::new();
    collect_zed_files(&repo_root().join("zed/selfhost/syntax"), &mut files)?;
    files.sort();
    assert_eq!(files.len(), 260, "expected 260 .zed files under syntax");
    for p in &files {
        let text = fs::read_to_string(p)?;
        let lines: Vec<&str> = text.lines().collect();
        assert!(lines.len() <= 500, "{}: {} > 500", p.display(), lines.len());
        for (i, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{}:{}: >110",
                p.display(),
                i + 1
            );
        }
        assert!(!text.contains(".filter("), "{}: .filter(", p.display());
    }
    Ok(())
}
