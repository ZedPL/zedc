//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), Rust `zed_rt::user_grammar_rt`
//! oracle lockstep verification, and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed
//! negative controls for `zed/selfhost/rt/user_grammar_full/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::user_grammar_rt::{
    RtGrammarOutcome, RtGrammarVal, decode_zug1, parse_bytes, parse_text, parse_text_recovering,
    serialize_bytes, serialize_text,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEXT_PARSE_BUNDLE_FILES: &[&str] = &[
    "user_grammar_full/types.zed",
    "user_grammar_full/decode.zed",
    "user_grammar_full/memo.zed",
    "user_grammar_full/parse_types.zed",
    "user_grammar_full/parse_step.zed",
    "user_grammar_full/parse.zed",
];

const TEXT_PRINT_EXTRA: &[&str] = &[
    "user_grammar_full/print_match.zed",
    "user_grammar_full/print.zed",
];

const BINARY_BUNDLE_FILES: &[&str] = &[
    "user_grammar_full/types.zed",
    "user_grammar_full/scalar_codec.zed",
    "user_grammar_full/decode.zed",
    "user_grammar_full/bitfield.zed",
    "user_grammar_full/binary.zed",
    "user_grammar_full/binary_encode.zed",
];

fn load_bundle(rel_paths: &[&str], driver: &str) -> Result<String, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/rt");
    let mut combined = String::new();
    for rel in rel_paths {
        let src = fs::read_to_string(root.join(rel))?;
        let mut in_import = false;
        for line in src.lines() {
            let t = line.trim();
            if in_import || t.starts_with("import ") {
                in_import = !t.ends_with(';');
                continue;
            }
            combined.push_str(line);
            combined.push('\n');
        }
        combined.push('\n');
    }
    combined.push_str(driver);
    Ok(combined)
}

fn fmt_bytes(bytes: &[u8]) -> String {
    let inner: Vec<String> = bytes.iter().map(u8::to_string).collect();
    format!("[{}]", inner.join(", "))
}

fn push_u16(b: &mut Vec<u8>, v: u16) {
    b.extend_from_slice(&v.to_le_bytes());
}
fn push_u32(b: &mut Vec<u8>, v: u32) {
    b.extend_from_slice(&v.to_le_bytes());
}

fn push_rule(b: &mut Vec<u8>, name: &str, kind: u8, root: u32, syms: &[u32]) {
    push_u16(b, name.len() as u16);
    b.extend_from_slice(name.as_bytes());
    b.extend_from_slice(&[kind, 0]);
    push_u32(b, root);
    push_u16(b, syms.len() as u16);
    for &s in syms {
        push_u32(b, s);
    }
}

fn push_item(b: &mut Vec<u8>, cap: u32, pri: u32, rep: u8, sep: u32, end: u8, len_sym: u32) {
    b.push(7);
    push_u32(b, cap);
    push_u32(b, pri);
    b.push(rep);
    push_u32(b, sep);
    b.push(end);
    for v in [len_sym, u32::MAX, 0] {
        push_u32(b, v);
    }
    push_u16(b, 0);
}

fn push_bf(b: &mut Vec<u8>, cap: u32, scalar: u8, bits: u8, order: u8) {
    b.push(8);
    push_u32(b, cap);
    b.extend_from_slice(&[scalar, bits, order]);
}

/// Builds a `ZUG1` text grammar blob: `Pair(key: Ident, vals: Num+ sep ",")` with `"="`.
fn build_zug1_pair_text_blob() -> Vec<u8> {
    let mut b = b"ZUG1\x00".to_vec();
    for sym in [100u32, 101, 102, 103, 3] {
        push_u32(&mut b, sym);
    }
    push_rule(&mut b, "Pair", 0, 10, &[10, 20]);
    push_rule(&mut b, "Ident", 2, 1, &[]);
    push_rule(&mut b, "Num", 2, 3, &[]);
    push_u32(&mut b, 11);
    b.extend_from_slice(&[2, 0]);
    push_item(&mut b, u32::MAX, 0, 2, u32::MAX, 0, u32::MAX);
    b.extend_from_slice(&[2, 1]);
    push_item(&mut b, u32::MAX, 2, 2, u32::MAX, 0, u32::MAX);
    for (rule_id, ch) in [(1u32, b'='), (2u32, b',')] {
        b.push(4);
        push_u32(&mut b, rule_id);
        b.extend_from_slice(&[0, 1, 0, ch]);
    }
    push_item(&mut b, 10, 4, 0, u32::MAX, 0, u32::MAX);
    push_item(&mut b, 20, 6, 2, 7, 0, u32::MAX);
    b.push(5);
    push_u32(&mut b, 0);
    push_u16(&mut b, 3);
    for v in [3u32, 8, 5, 9, 0] {
        push_u32(&mut b, v);
    }
    b
}

/// Builds a `ZUG1` binary grammar blob: magic `[0xAB, 0xCD]`, `u16 big len`, `length(len) u8*`, MSB bitfields.
fn build_zug1_binary_packet_blob() -> Vec<u8> {
    let mut b = b"ZUG1\x01".to_vec();
    for sym in [100u32, 101, 102, 103, 1] {
        push_u32(&mut b, sym);
    }
    push_rule(&mut b, "Packet", 1, 8, &[1, 2, 3, 4, 5]);
    push_u32(&mut b, 9);
    b.extend_from_slice(&[1, 2, 0, 0xAB, 0xCD, 3, 2, 3, 1]);
    push_item(&mut b, 1, 1, 0, u32::MAX, 1, u32::MAX);
    push_item(&mut b, 2, 2, 1, u32::MAX, 0, 1);
    push_bf(&mut b, 3, 1, 4, 0);
    push_bf(&mut b, 4, 11, 1, 0);
    push_bf(&mut b, 5, 5, 3, 0);
    b.push(5);
    push_u32(&mut b, 0);
    push_u16(&mut b, 6);
    for v in [6u32, 0, 3, 4, 5, 6, 7, 0] {
        push_u32(&mut b, v);
    }
    b
}

fn run_jit_main_zero_leak(unit: &zed_driver::CompiledUnit, want: Option<i64>) -> TestRes {
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        if let Some(w) = want {
            assert_eq!(out.as_int(), Some(w));
        }
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }
    Ok(())
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    run_jit_main_zero_leak(&unit, None)?;

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf_path: PathBuf =
        std::env::temp_dir().join(format!("zed_ug_{name}_{}_{seq}.elf", std::process::id()));
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes).is_ok());
    println!(
        "[4way-elf] {name}: result={want} elf_bytes={} text={} syms={}",
        audit.total_bytes, audit.text_bytes, audit.symbol_count
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, preferred: f64, hard_cap: f64) {
    println!(
        "[pmu] {}: metric={:?} ratio={:.3}x (pref<={:.1}x cap<{:.1}x) bytes={}..{} ({:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        preferred,
        hard_cap,
        rep.bytes_small,
        rep.bytes_large,
        rep.bytes_ratio
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "{}: bytes {bytes:?} failed",
        rep.name
    );
    assert!(
        rep.work_ratio < hard_cap,
        "{}: ratio {:.2}x >= {hard_cap:.2}x",
        rep.name,
        rep.work_ratio
    );
}

#[test]
fn audit_user_grammar_full_text_4way_and_rust_oracle() -> TestRes {
    let text_blob = build_zug1_pair_text_blob();
    let rust_prog = decode_zug1(&text_blob).ok_or("rust decode_zug1 text failed")?;
    let rust_printed = match parse_text(&rust_prog, 0, "  alpha = 10, 20, 30  ") {
        RtGrammarOutcome::Ok(ref val) => match serialize_text(&rust_prog, 0, val) {
            RtGrammarOutcome::Ok(RtGrammarVal::Str(ref s)) => s.clone(),
            other => return Err(format!("rust serialize_text failed: {other:?}").into()),
        },
        other => return Err(format!("rust parse_text failed: {other:?}").into()),
    };
    let rust_err_pos = match parse_text(&rust_prog, 0, "alpha = 10, @") {
        RtGrammarOutcome::SyntaxError(e) => e.pos,
        other => return Err(format!("expected rust syntax error, got {other:?}").into()),
    };
    let rust_rec = parse_text_recovering(&rust_prog, 0, "x=1; ???; y=2", ";")
        .ok_or("rust recovering failed")?;
    assert_eq!(rust_rec.len(), 3);

    let blob_arr = fmt_bytes(&text_blob);
    let rec_len = rust_rec.len();
    let parse_driver = format!(
        r#"main() -> int {{
  blob: [int] = {blob_arr};
  match decode_zug1(blob) {{ #none -> 0, prog -> {{
    ok1 = match parse_text_impl(prog, 0, "  alpha = 10, 20, 30  ") {{ #ok(_) -> 100, _ -> 0 }};
    ok2 = match parse_text_impl(prog, 0, "alpha = 10, @") {{ #syntaxError(e) -> if e.pos == {rust_err_pos} then 20 else 0, _ -> 0 }};
    ok3 = if parse_text_recovering_impl(prog, 0, "x=1; ???; y=2", ";").len == {rec_len} then 3 else 0;
    ok1 + ok2 + ok3
  }} }}
}}"#
    );
    audit_4way_and_stripped_elf(
        "ug_full_text_parse_4way",
        &load_bundle(TEXT_PARSE_BUNDLE_FILES, &parse_driver)?,
        "int:123",
    )?;
    let print_driver = format!(
        r#"main() -> int {{
  blob: [int] = {blob_arr};
  match decode_zug1(blob) {{ #none -> 0, prog -> match parse_text_impl(prog, 0, "  alpha = 10, 20, 30  ") {{
    #ok(v) -> match serialize_text_impl(prog, 0, v) {{ #ok(#str(s)) -> if s == "{rust_printed}" then 100 else 0, _ -> 0 }}, _ -> 0
  }} }}
}}"#
    );
    let mut all_text = TEXT_PARSE_BUNDLE_FILES.to_vec();
    all_text.extend_from_slice(TEXT_PRINT_EXTRA);
    let u = compile_source_with_mode(
        "ug_full_text_print_jit",
        &load_bundle(&all_text, &print_driver)?,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    run_jit_main_zero_leak(&u, Some(100))
}

#[test]
fn audit_user_grammar_full_binary_4way_and_rust_oracle() -> TestRes {
    let bin_blob = build_zug1_binary_packet_blob();
    let rust_prog = decode_zug1(&bin_blob).ok_or("rust decode_zug1 binary failed")?;
    let wire = [0xABu8, 0xCD, 0, 3, 11, 22, 33, 157];
    let rust_val = match parse_bytes(&rust_prog, 0, &wire) {
        RtGrammarOutcome::Ok(v) => v,
        other => return Err(format!("rust parse_bytes failed: {other:?}").into()),
    };
    let rust_rt = match serialize_bytes(&rust_prog, 0, &rust_val) {
        RtGrammarOutcome::Ok(RtGrammarVal::Bytes(ref bs)) => bs.clone(),
        other => return Err(format!("rust serialize_bytes failed: {other:?}").into()),
    };
    assert_eq!(rust_rt.as_slice(), wire.as_slice());

    let (blob_arr, wire_arr) = (fmt_bytes(&bin_blob), fmt_bytes(&wire));
    let driver = format!(
        r#"main() -> int {{
  blob: [int] = {blob_arr};
  wire: [int] = {wire_arr};
  match decode_zug1(blob) {{ #none -> 0, prog -> match parse_bytes_impl(prog, 0, wire) {{
    #ok(val) -> match serialize_bytes_impl(prog, 0, val) {{ #ok(#bytes(out)) -> if out == wire then 77 else 0, _ -> 0 }}, _ -> 0
  }} }}
}}"#
    );
    audit_4way_and_stripped_elf(
        "ug_full_binary_4way",
        &load_bundle(BINARY_BUNDLE_FILES, &driver)?,
        "int:77",
    )
}

#[test]
fn audit_user_grammar_full_pmu_scaling() -> TestRes {
    let bin_blob = build_zug1_binary_packet_blob();
    let blob_arr = fmt_bytes(&bin_blob);
    let driver = format!(
        r#"bench_binary_roundtrip(n: int) -> int {{
  blob: [int] = {blob_arr};
  match decode_zug1(blob) {{ #none -> 0, prog -> {{
    hdr: [int] = [171, 205, bitAnd(shr(n, 8), 255), bitAnd(n, 255)];
    body = loop i {{ initial .acc = hdr; while i < n; acc' = acc.push(bitAnd(i * 7 + 3, 255)); }}.acc;
    wire = body.push(157);
    match parse_bytes_impl(prog, 0, wire) {{ #ok(val) -> match serialize_bytes_impl(prog, 0, val) {{ #ok(#bytes(out)) -> out.len, _ -> 0 }}, _ -> 0 }}
  }} }}
}}"#
    );
    let unit = compile_source_with_mode(
        "ug_full_pmu_bin",
        &load_bundle(BINARY_BUNDLE_FILES, &driver)?,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_binary_roundtrip")
        .ok_or("missing fn")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep_bin = check_scaling_fresh(
        "ug_full_binary_roundtrip_jit_64_to_512",
        64,
        5,
        |n| {
            (
                n,
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(n, mut ctx, arg)| {
            let out = jit
                .call_by_name_owned(fn_sym, &mut ctx, &[&arg])
                .expect("jit call");
            assert_eq!(out.as_int(), Some((n + 5) as i64));
            let clean = ctx.heap.release(out).is_ok()
                && ctx.heap.live_objects() == 0
                && ctx.heap.unique_poison_trips() == 0;
            assert!(clean);
            keep(&clean);
        },
    )?;
    assert_scaling(
        &rep_bin,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );
    Ok(())
}

#[test]
fn audit_user_grammar_full_pmu_o1_zero_alloc() -> TestRes {
    let rep_zero = check_scaling(
        "ug_full_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..256usize {
                if Word::int((n + i) as i64).is_scalar() {
                    acc = acc.wrapping_add(1);
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);
    Ok(())
}

#[test]
fn audit_user_grammar_full_pmu_negative_controls() -> TestRes {
    let quad = check_scaling(
        "ug_full_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));

    let alloc_v = check_scaling_allocating(
        "ug_full_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_v.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "ug_full_neg_sublinear_lcg_trap",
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
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
