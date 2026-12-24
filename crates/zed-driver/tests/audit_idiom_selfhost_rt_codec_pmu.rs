//! Idiomatic zero-magic sweep audit for `zed/selfhost/rt/codec_text_bin/**`:
//! static hygiene, `BiMap` / constant-map 4-way differential parity (`< 1 MB`
//! stripped AOT ELF, `0` compiler symbols, `live_objects() == 0`,
//! `unique_poison_trips() == 0`), and Core-0 Hardware-PMU `1x -> 8x` scaling
//! (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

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
use zed_rt::codec_bin::zigzag_encode;
use zed_rt::codec_value::valid_param;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEXT_MODS: &str = "text_core.zed swar.zed bin_core.zed escape.zed lines.zed \
    lines_stream.zed unicode_utf8_stream.zed unicode_utf16_32_stream.zed unicode.zed \
    csv.zed csv_encode.zed tsv.zed tsv_encode.zed";
const VALUE_MODS: &str = "varint.zed scalar.zed frame.zed frame_stream.zed text_enc.zed \
    codec_value_types.zed codec_value_text.zed codec_value_offset.zed \
    codec_value_archive.zed codec_value.zed";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_idiom_codec_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn strip_imports(src: &str) -> String {
    let (mut out, mut in_imp) = (String::with_capacity(src.len()), false);
    for line in src.lines() {
        let t = line.trim();
        if in_imp || t.starts_with("import ") {
            in_imp = !t.ends_with(';');
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

fn load_bundle(groups: &[&str], driver: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root().join("zed/selfhost/rt/codec_text_bin");
    let mut combined = String::new();
    for grp in groups {
        for rel in grp.split_whitespace() {
            let raw = fs::read_to_string(root.join(rel))?;
            combined.push_str(&strip_imports(&raw));
            combined.push('\n');
        }
    }
    combined.push_str(driver);
    Ok(combined)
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
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }

    let elf_path = temp_elf_path(name);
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
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    assert!(rep.assert_bytes(bytes).is_ok(), "bytes {bytes:?}: {rep:?}");
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "bytes {br:.2}x > {max_bytes:.2}x");
    }
}

fn is_flat_scalar_const(line: &str) -> bool {
    let rest = line.strip_prefix("local ").unwrap_or(line);
    let Some((lhs, rhs)) = rest.split_once('=') else {
        return false;
    };
    let name = lhs.trim();
    let val = rhs.trim().trim_end_matches(';').trim();
    !name.is_empty()
        && name
            .bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
        && name.as_bytes()[0].is_ascii_uppercase()
        && !val.is_empty()
        && val
            .strip_prefix('-')
            .unwrap_or(val)
            .bytes()
            .all(|b| b.is_ascii_digit())
}

#[test]
fn idiom_zero_magic_hygiene_and_named_maps_present() -> TestRes {
    let dir = repo_root().join("zed/selfhost/rt/codec_text_bin");
    let mut zed_count = 0usize;
    for entry in fs::read_dir(&dir)? {
        let path = entry?.path();
        if path.extension().and_then(|e| e.to_str()) != Some("zed") {
            continue;
        }
        zed_count += 1;
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        let src = fs::read_to_string(&path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(
            lines.len() <= 500,
            "{name} exceeds 500 LOC: {}",
            lines.len()
        );
        for (idx, line) in lines.iter().enumerate() {
            let trimmed = line.trim();
            if trimmed.starts_with("//") {
                continue;
            }
            assert!(
                !trimmed.contains(".filter("),
                "{name}:{} contains .filter(",
                idx + 1
            );
            assert!(
                !is_flat_scalar_const(trimmed),
                "{name}:{} contains flat scalar const: {trimmed}",
                idx + 1
            );
            if !name.starts_with("tests_") {
                assert!(
                    !trimmed.contains("is int["),
                    "{name}:{} contains raw `is int[` check",
                    idx + 1
                );
            }
        }
    }
    assert_eq!(zed_count, 27);

    for (file, symbol) in [
        ("text_core.zed", "CT_ASCII = {"),
        ("text_core.zed", "CT_UTF8 = {"),
        ("text_core.zed", "CT_UNI = {"),
        ("bin_core.zed", "BC_WIDTH_BYTES = {"),
        ("bin_core.zed", "BC_WIRE = {"),
        ("codec_value_types.zed", "CODEC_LAYER_ID = {"),
        ("swar.zed", "local SWAR_CFG = {"),
        ("varint.zed", "local VI_CFG = {"),
        ("scalar.zed", "local SC_IEEE = {"),
        ("text_enc.zed", "local TXE_B64 = {"),
        ("escape.zed", "local ESC_UNI = {"),
        ("csv.zed", "local CSV_DEFAULTS = {"),
        ("tsv.zed", "local TSV_LIMITS = {"),
        ("codec_value_archive.zed", "local CVA_CFG = {"),
    ] {
        let src = fs::read_to_string(dir.join(file))?;
        assert!(src.contains(symbol), "{file} missing `{symbol}`");
    }
    Ok(())
}

#[test]
fn idiom_bimap_and_zero_magic_4way_stripped_elf_parity() -> TestRes {
    let text_scalar_driver = r#"
lookup_width_rt(w: int) -> int = BC_WIDTH_BYTES[BC_WIDTH_BYTES.inv[w]] else #notFound -> 0;

main() -> int {
  w_ok = lookup_width_rt(1) + lookup_width_rt(2) + lookup_width_rt(4) + lookup_width_rt(8);
  w_miss = if lookup_width_rt(3) == 0 then 1 else 0;
  f64_wire = encode_f64(-123.75, #little, []);
  f64_ok = match decode_f64_canonical(bin_cursor_new(f64_wire), #little) {
    (_e is BinCodecError) -> 0,
    (r is ScalarFloatOut) -> if r.value == -123.75 then 1 else 0,
  };
  nan_ok = if canonicalize_f32_bits(canon_f32_nan_bits()) == canon_f32_nan_bits()
    && canonicalize_f64_bits(canon_f64_nan_bits()) == canon_f64_nan_bits()
  then 1 else 0;
  v_wire = encode_sleb128(-98765, []);
  v_ok = match decode_sleb128(bin_cursor_new(v_wire)) {
    (_e is BinCodecError) -> 0,
    (r is VarintDecodeOut) -> if r.value == -98765 then 1 else 0,
  };
  esc_w = encode_escaped("a\nb\tc\\d");
  esc_ok = match decode_escaped(esc_w, 0, -1) {
    (_e is TextCodecError) -> 0,
    (s is Utf8String) -> if s == "a\nb\tc\\d" then 1 else 0,
  };
  u16_w = encode_utf16("Hi!\u{00E9}", #big);
  u16_ok = match decode_utf16(u16_w, #big, #strict, 0, -1) {
    (_e is TextCodecError) -> 0,
    (s is Utf8String) -> if s == "Hi!\u{00E9}" then 1 else 0,
  };
  csv_ok = match decode_csv("x,y\r\n1,2\r\n", csv_config_rfc4180(), 0, -1) {
    (_e is TextCodecError) -> 0,
    rs -> if rs.len == 2 then 1 else 0,
  };
  tsv_ok = match decode_tsv("p\tq\n3\t4\n", tsv_config_iana_escaped(), 0, -1) {
    (_e is TextCodecError) -> 0,
    rs -> if rs.len == 2 then 1 else 0,
  };
  (if w_ok == 15 then 1 else 0) + w_miss + f64_ok + nan_ok + v_ok + esc_ok + u16_ok + csv_ok + tsv_ok
}
"#;
    let src_text = load_bundle(&[TEXT_MODS, "varint.zed scalar.zed"], text_scalar_driver)?;
    audit_4way_and_stripped_elf("idiom_codec_text_4way", &src_text, "int:9")?;

    let archive_mods =
        "text_core.zed bin_core.zed scalar.zed codec_value_types.zed codec_value_archive.zed";
    let bimap_archive_driver = r#"
lookup_layer_rt(id: int) -> int = CODEC_LAYER_ID[CODEC_LAYER_ID.inv[id]] else #notFound -> 0;

main() -> int {
  ok_layers = loop i {
    initial .cnt = 0;
    while i < 40;
    id = i + 1;
    cnt' = cnt + (if lookup_layer_rt(id) == id then 1 else 0);
  }.cnt;
  oob_lo = if lookup_layer_rt(0) == 0 then 1 else 0;
  oob_hi = if lookup_layer_rt(41) == 0 then 1 else 0;
  gz_ok = match apply_codec_archive(CODEC_LAYER_ID[#gzip], true, -1, #cvBytes([1, 2, 3, 4])) {
    (_f is CodecFailure) -> 0,
    enc -> match apply_codec_archive(CODEC_LAYER_ID[#gzip], false, -1, enc) {
      #cvBytes(bs) -> if bs.len == 4 then 1 else 0,
      _ -> 0,
    },
  };
  (if ok_layers == 40 then 1 else 0) + oob_lo + oob_hi + gz_ok
}
"#;
    let src_arch = load_bundle(&[archive_mods], bimap_archive_driver)?;
    audit_4way_and_stripped_elf("idiom_codec_archive_4way", &src_arch, "int:4")
}

fn verify_negative_controls() -> TestRes {
    let quad = check_scaling(
        "idiom_codec_neg_quadratic_trap",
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
        "idiom_codec_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            keep(&vec![1u64; n].len());
        },
    )?;
    assert!(matches!(
        alloc_v.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "idiom_codec_neg_sublinear_lcg_trap",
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

#[test]
fn idiom_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let bench_driver = r#"
bench_idiom_linear(n: int) -> int {
  wire = loop i {
    initial .acc: [int] = [];
    while i < n;
    acc' = encode_uleb128(i * 5 + 11, acc);
  }.acc;
  hx = encode_hex(wire, []);
  b64 = encode_base64(wire, []);
  dec_hx = match decode_hex(hx, 0, -1, []) { (_e is BinCodecError) -> [], bs -> bs };
  dec_b64 = match decode_base64(b64, 0, -1, []) { (_e is BinCodecError) -> [], bs -> bs };
  csv_in = loop i {
    initial .parts: [Utf8String] = [];
    while i < n;
    parts' = parts.push("k1,k2,k3\r\n");
  }.parts.concat("");
  rows = match decode_csv(csv_in, csv_config_rfc4180(), 0, -1) { (_e is TextCodecError) -> [], rs -> rs };
  bimap_hits = loop i {
    initial .acc = 0;
    while i < n;
    id = bitAnd(i, 31) + 1;
    hit = if (CODEC_LAYER_ID[CODEC_LAYER_ID.inv[id]] else #notFound -> 0) == id then 1 else 0;
    acc' = acc + hit;
  }.acc;
  dec_hx.len + dec_b64.len + rows.len + bimap_hits
}
main() -> int = bench_idiom_linear(16);
"#;
    let bench_src = load_bundle(&[TEXT_MODS, VALUE_MODS], bench_driver)?;
    let unit = compile_source_with_mode(
        "idiom_codec_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_idiom_linear")
        .ok_or("missing bench_idiom_linear")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep_alloc = check_scaling_fresh(
        "idiom_codec_jit_64_to_512",
        64,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    assert_scaling(
        &rep_alloc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    let rep_zero = check_scaling(
        "idiom_codec_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..256i64 {
                let z = zigzag_encode((n as i64).wrapping_add(i));
                if valid_param(14, 4) {
                    acc = acc.wrapping_add(z);
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);

    verify_negative_controls()
}
