//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`), Rust `zed-rt` oracle cross-checks, and Core-0
//! Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed
//! negative controls for `zed/selfhost/rt/codec_archive/**`.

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
use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveError, ArchiveKind, ArchiveLimits, CompressionKind, RarMethod, ZipMethod,
    bzip2_decode, bzip2_encode, crc32_bzip2, crc32_ieee, crc64_xz, deflate_raw, detect_archive,
    detect_compression, extract_archive, gzip_decode, gzip_encode, inflate_raw,
    lzma2_decode_with_consumed, lzma2_encode, normalize_archive_path, rar_decode, rar5_encode,
    sha256, tar_decode_auto, tar_decode_raw, tar_encode, xz_decode, xz_encode, zip_decode,
    zip_encode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const GZIP_MODS: &str = "limits.zed crc.zed deflate_huff.zed deflate.zed deflate_enc.zed gzip.zed";
const BZIP2_MODS: &str = "limits.zed crc.zed bzip2_rnums_a.zed bzip2_rnums_b.zed     bzip2_rnums.zed bzip2_huff.zed bzip2.zed bzip2_enc.zed";
const XZ_MODS: &str =
    "limits.zed crc.zed lzma_rc.zed lzma_match.zed lzma.zed lzma2.zed lzma_enc.zed xz.zed";
const TAR_GZ_MODS: &str = "limits.zed crc.zed deflate_huff.zed deflate.zed deflate_enc.zed \
    gzip.zed tar.zed tar_enc.zed";
const ZIP_MODS: &str = "limits.zed crc.zed deflate_huff.zed deflate.zed deflate_enc.zed zip.zed";
const RAR_MODS: &str = "limits.zed crc.zed rar5_huff.zed rar5_lzss.zed rar5_lzss_enc.zed \
    rar4.zed rar.zed";

const TAR_DRV: &str = r#"
main() -> int {
  lim = archive_limits_default();
  msg = [122, 101, 100, 45, 99, 111, 100, 101, 99, 45, 49, 50, 51, 52];
  ents = [archive_entry_dir([115, 117, 98]), archive_entry_file([115, 117, 98, 47, 104, 105], msg)];
  match tar_encode(ents) {
    (w is [int]) -> match gzip_decode(gzip_encode(w), lim) {
      (raw is [int]) -> match tar_decode_raw(raw, lim) {
        (es is [ArchiveEntry]) -> {
          idx = archive_index_from_entries(es);
          match archive_index_fetch(idx, [115, 117, 98, 47, 104, 105]) {
            (e is ArchiveEntry) -> if ca_bytes_eq(e.data, msg) then 1 else 0,
            _ -> 0,
          }
        },
        _ -> 0,
      },
      _ -> 0,
    },
    _ -> 0,
  }
}
"#;
const ZIP_DRV: &str = r#"
main() -> int {
  lim = archive_limits_default();
  msg = [122, 101, 100, 45, 99, 111, 100, 101, 99, 45, 49, 50, 51, 52];
  ents = [archive_entry_file([104, 105], msg)];
  ok_z = match zip_encode(ents, #deflate) {
    (w is [int]) -> match zip_decode(w, lim) {
      (es is [ArchiveEntry]) -> es.len == 1,
      _ -> false,
    },
    _ -> false,
  };
  ok_slip = match normalize_archive_path_bytes([46, 46, 47, 97]) {
    #unsafeArchivePath -> true,
    _ -> false,
  };
  if ok_z && ok_slip then 1 else 0
}
"#;
const RAR_DRV: &str = r#"
main() -> int {
  lim = archive_limits_default();
  msg = [122, 101, 100, 45, 99, 111, 100, 101, 99, 45, 49, 50, 51, 52];
  ents = [archive_entry_file([104, 105], msg)];
  match rar5_encode(ents, #lzssHuffman) {
    (w is [int]) -> match rar_decode(w, lim) {
      (es is [ArchiveEntry]) -> if es.len == 1 then 1 else 0,
      _ -> 0,
    },
    _ -> 0,
  }
}
"#;

const BENCH_DRIVER: &str = r#"
bench_codec_archive_linear(n: int) -> int {
  lim = archive_limits_default();
  payload = loop i {
    initial .acc: [int] = [];
    while i < n;
    acc' = acc.push(65 + (i mod 26));
  }.acc;
  c = crc32_ieee(payload);
  gz = gzip_encode(payload);
  dec = match gzip_decode(gz, lim) {
    (out is [int]) -> out,
    _ -> [],
  };
  ent = [archive_entry_file([100, 97, 116, 97], dec)];
  tar_ok = match tar_encode(ent) {
    (wire is [int]) -> match tar_decode_raw(wire, lim) {
      (es is [ArchiveEntry]) -> {
        idx = archive_index_from_entries(es);
        match archive_index_fetch(idx, [100, 97, 116, 97]) {
          (e is ArchiveEntry) -> e.data.len,
          _ -> 0,
        }
      },
      _ -> 0,
    },
    _ -> 0,
  };
  tar_ok + bitAnd(c, 1)
}
main() -> int = bench_codec_archive_linear(64);
"#;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_codec_archive_audit_{tag}_{}_{}.elf",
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

fn load_bundle(mods: &str, driver: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root().join("zed/selfhost/rt/codec_archive");
    let mut combined = String::new();
    for rel in mods.split_whitespace() {
        let raw = fs::read_to_string(root.join(rel))?;
        combined.push_str(&strip_imports(&raw));
        combined.push('\n');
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

#[test]
fn selfhost_rt_codec_archive_stream_4way_and_rust_oracle_parity() -> TestRes {
    let lim = ArchiveLimits::default();
    let msg = b"zed-codec-1234";
    let oracle_crc = crc32_ieee(msg);
    let oracle_bz_crc = crc32_bzip2(msg);
    let oracle_xz_crc = crc64_xz(msg);
    let oracle_sha = sha256(msg);
    assert_eq!(inflate_raw(&deflate_raw(msg), &lim)?, msg);
    assert_eq!(gzip_decode(&gzip_encode(msg), &lim)?, msg);
    assert_eq!(bzip2_decode(&bzip2_encode(msg), &lim)?, msg);
    let (lz_out, _) = lzma2_decode_with_consumed(&lzma2_encode(msg), 64, &lim)?;
    assert_eq!(lz_out, msg);
    assert_eq!(xz_decode(&xz_encode(msg), &lim)?, msg);

    let gz_drv = format!(
        r#"
main() -> int {{
  msg = [122, 101, 100, 45, 99, 111, 100, 101, 99, 45, 49, 50, 51, 52];
  lim = archive_limits_default();
  ok_c = crc32_ieee(msg) == {oracle_crc} && crc32_bzip2(msg) == {oracle_bz_crc} &&
    crc64_xz(msg) == {oracle_xz_crc} && ca_byte(sha256(msg), 0) == {};
  ok_d = match inflate_raw(deflate_raw(msg), lim) {{ (o is [int]) -> ca_bytes_eq(o, msg), _ -> false }};
  ok_g = match gzip_decode(gzip_encode(msg), lim) {{ (o is [int]) -> ca_bytes_eq(o, msg), _ -> false }};
  if ok_c && ok_d && ok_g then 1 else 0
}}
"#,
        oracle_sha[0]
    );
    audit_4way_and_stripped_elf(
        "codec_archive_gzip_4way",
        &load_bundle(GZIP_MODS, &gz_drv)?,
        "int:1",
    )?;

    let bz_drv = r#"
main() -> int {
  msg = [122, 101, 100, 45, 99, 111, 100, 101, 99, 45, 49, 50, 51, 52];
  lim = archive_limits_default();
  match bzip2_decode(bzip2_encode(msg), lim) {
    (o is [int]) -> if ca_bytes_eq(o, msg) then 1 else 0,
    _ -> 0,
  }
}
"#;
    audit_4way_and_stripped_elf(
        "codec_archive_bzip2_4way",
        &load_bundle(BZIP2_MODS, bz_drv)?,
        "int:1",
    )?;

    let xz_drv = r#"
main() -> int {
  msg = [122, 101, 100, 45, 99, 111, 100, 101, 99, 45, 49, 50, 51, 52];
  lim = archive_limits_default();
  ok_l = match lzma2_decode_with_consumed(lzma2_encode(msg), 64, lim) {
    (e is ArchiveError) -> false,
    r -> ca_bytes_eq(r.out, msg),
  };
  ok_x = match xz_decode(xz_encode(msg), lim) {
    (o is [int]) -> ca_bytes_eq(o, msg),
    _ -> false,
  };
  if ok_l && ok_x then 1 else 0
}
"#;
    audit_4way_and_stripped_elf(
        "codec_archive_xz_4way",
        &load_bundle(XZ_MODS, xz_drv)?,
        "int:1",
    )
}

#[test]
fn selfhost_rt_codec_archive_container_4way_and_rust_oracle_parity() -> TestRes {
    let lim = ArchiveLimits::default();
    let ents = vec![
        ArchiveEntry::dir("sub"),
        ArchiveEntry::file("sub/hi.txt", b"zed-codec-1234".to_vec()),
    ];
    let tar_wire = tar_encode(&ents)?;
    assert_eq!(detect_archive(&tar_wire), ArchiveKind::Tar);
    assert_eq!(tar_decode_raw(&tar_wire, &lim)?.len(), 2);
    let tgz_wire = gzip_encode(&tar_wire);
    assert_eq!(detect_compression(&tgz_wire), CompressionKind::Gzip);
    assert_eq!(tar_decode_auto(&tgz_wire, &lim)?.len(), 2);
    let idx = extract_archive(&tgz_wire, &lim)?;
    assert_eq!(idx.fetch("sub/hi.txt")?.data, b"zed-codec-1234");
    let zip_wire = zip_encode(&ents, ZipMethod::Deflate)?;
    assert_eq!(zip_decode(&zip_wire, &lim)?.len(), 2);
    let rar_wire = rar5_encode(&ents, RarMethod::LzssHuffman)?;
    assert_eq!(rar_decode(&rar_wire, &lim)?.len(), 2);
    assert!(matches!(
        normalize_archive_path("../etc/passwd"),
        Err(ArchiveError::UnsafeArchivePath { .. })
    ));

    audit_4way_and_stripped_elf(
        "codec_archive_tar_gz_4way",
        &load_bundle(TAR_GZ_MODS, TAR_DRV)?,
        "int:1",
    )?;
    audit_4way_and_stripped_elf(
        "codec_archive_zip_4way",
        &load_bundle(ZIP_MODS, ZIP_DRV)?,
        "int:1",
    )?;
    audit_4way_and_stripped_elf(
        "codec_archive_rar5_4way",
        &load_bundle(RAR_MODS, RAR_DRV)?,
        "int:1",
    )
}

fn verify_negative_controls() -> TestRes {
    let quad = check_scaling(
        "codec_archive_neg_quadratic_trap",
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
        "codec_archive_neg_expect_zero_trap",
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
        "codec_archive_neg_sublinear_lcg_trap",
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
fn pmu_selfhost_rt_codec_archive_1x_to_8x_and_negative_controls() -> TestRes {
    let bench_src = load_bundle(TAR_GZ_MODS, BENCH_DRIVER)?;
    let unit = compile_source_with_mode(
        "codec_archive_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_codec_archive_linear")
        .ok_or("missing bench_codec_archive_linear")?;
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
        "codec_archive_jit_64_to_512",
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

    let sample_hdrs: [&[u8]; 4] = [
        b"\x1f\x8b\x08\x00\x00\x00",
        b"BZh9\x31\x41",
        b"\xfd7zXZ\x00",
        b"PK\x03\x04\x14\x00",
    ];
    let rep_zero = check_scaling(
        "codec_archive_o1_magic_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..256usize {
                let buf = sample_hdrs[(n + i) & 3];
                if detect_compression(buf) != CompressionKind::None
                    || detect_archive(buf) == ArchiveKind::Zip
                {
                    acc = acc.wrapping_add(1);
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);

    verify_negative_controls()
}
