//! Adversarial Wave 24 — Core-0 Hardware-PMU `1x -> 8x` Scaling, 4-Way
//! Differential Parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//! AOT ELF < 1 MB`, `0` compiler symbols, `debug_bytes == 0`, `live_objects() == 0`),
//! and Fail-Closed Negative Controls for `@foreign` ABI Layouts, `ffi_ctor_audit`,
//! `-MMD` BLAKE3-256 Pinning, and Generation-Tagged `ffi_handle` / `ffi_isolate`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_check::ffi::{FfiFieldSpec, FfiStructSpec, FfiTargetAbi, verify_ffi_struct};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::ffi_ctor_audit::{
    CtorAuditPolicy, HeaderPinEntry, HeaderPinManifest, audit_ffi_library_bytes,
    compute_header_pin_aggregate, parse_mmd_depfile,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf};
use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::ffi_handle::{
    FfiHandleRegistry, HandleConsumePolicy, HandleId, HandleKind, HandleSpec,
    compute_registry_digest,
};
use zed_rt::ffi_isolate::{IsolateFrame, IsolateFrameKind, decode_frame_slice, encode_frame_into};
use zed_span::{BytePos, FileId, Span};
use zed_types::{TypeArena, TypeId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PARITY_SRC: &str = r#"
local checksum(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  acc' = acc + (i * 3 + 1);
}.acc;
main() -> int = checksum(24);
"#;

fn unique_tmp_bin(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_w24_pmu_{tag}_{}_{}.bin",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn int_range(arena: &mut TypeArena, lo: i128, hi: i128) -> TypeId {
    let iv = Interval::closed(Bound::Finite(Int::from(lo)), Bound::Finite(Int::from(hi)));
    let dom = IntDomain::reduce(iv, Congruence::top(), None).unwrap_or_else(IntDomain::top);
    arena.int_domain(dom)
}

fn synth_elf64_clean(n_sections: usize) -> Vec<u8> {
    let mut shstrtab = vec![0u8];
    let mut name_offs = Vec::with_capacity(n_sections);
    for i in 0..n_sections {
        name_offs.push(shstrtab.len() as u32);
        shstrtab.extend_from_slice(format!(".text.f{i}").as_bytes());
        shstrtab.push(0);
    }
    let shstr_off = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab\0");

    let mut buf = vec![0u8; 64];
    buf[0..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    let mut data_offs = Vec::with_capacity(n_sections);
    for _ in 0..n_sections {
        data_offs.push(buf.len() as u64);
        buf.push(0xC3);
    }
    let str_off = buf.len() as u64;
    buf.extend_from_slice(&shstrtab);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for i in 0..n_sections {
        let mut sh = [0u8; 64];
        sh[0..4].copy_from_slice(&name_offs[i].to_le_bytes());
        sh[4..8].copy_from_slice(&1u32.to_le_bytes());
        sh[24..32].copy_from_slice(&data_offs[i].to_le_bytes());
        sh[32..40].copy_from_slice(&1u64.to_le_bytes());
        buf.extend_from_slice(&sh);
    }
    let mut sh_str = [0u8; 64];
    sh_str[0..4].copy_from_slice(&shstr_off.to_le_bytes());
    sh_str[4..8].copy_from_slice(&3u32.to_le_bytes());
    sh_str[24..32].copy_from_slice(&str_off.to_le_bytes());
    sh_str[32..40].copy_from_slice(&(shstrtab.len() as u64).to_le_bytes());
    buf.extend_from_slice(&sh_str);

    buf[40..48].copy_from_slice(&shoff.to_le_bytes());
    buf[58..60].copy_from_slice(&64u16.to_le_bytes());
    buf[60..62].copy_from_slice(&((n_sections + 2) as u16).to_le_bytes());
    buf[62..64].copy_from_slice(&((n_sections + 1) as u16).to_le_bytes());
    buf
}

fn synth_ar_clean(n_members: usize) -> Vec<u8> {
    let member_elf = synth_elf64_clean(2);
    let mut buf = b"!<arch>\n".to_vec();
    for i in 0..n_members {
        let mut hdr = [b' '; 60];
        let name = format!("m{i:04}.o/");
        hdr[..name.len()].copy_from_slice(name.as_bytes());
        let sz_s = member_elf.len().to_string();
        hdr[48..48 + sz_s.len()].copy_from_slice(sz_s.as_bytes());
        hdr[58] = 0x60;
        hdr[59] = 0x0A;
        buf.extend_from_slice(&hdr);
        buf.extend_from_slice(&member_elf);
        if member_elf.len() & 1 == 1 {
            buf.push(b'\n');
        }
    }
    buf
}

fn assert_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[W24-PMU] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{}: work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn wave24_4way_differential_and_stripped_elf_under_1mb() -> TestRes {
    let diff =
        verify_differential_with_mode("w24_4way", PARITY_SRC, &OracleConfig::default(), DotAssign)?;
    assert_eq!(
        [
            diff.kernel_canonical.as_str(),
            diff.jit_pre_pe_canonical.as_str(),
            diff.jit_post_pe_canonical.as_str(),
            diff.aot_canonical.as_str(),
        ],
        ["int:852"; 4]
    );
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit =
        compile_source_with_mode("w24_4way", PARITY_SRC, CompileConfig::default(), DotAssign)?;
    let jit = run_jit(
        &unit,
        &RunConfig {
            opt_level: OptLevel::Speed,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(jit.canonical, "int:852");
    assert_eq!(jit.live_objects, 0);

    let exe = unique_tmp_bin("4way");
    let _ = fs::remove_file(&exe);
    let mut bcfg = BuildConfig::new(exe.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&exe)?;
    let _ = fs::remove_file(&exe);

    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    eprintln!(
        "[W24-4WAY] canonical={} stripped_elf={} B debug_bytes=0 live_objects=0",
        diff.aot_canonical, audit.total_bytes
    );
    Ok(())
}

fn run_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "w24_neg_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "w24_neg_alloc",
        64,
        512,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<u64>>().len());
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_zero = check_scaling(
        "w24_neg_zero",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(i as u64);
            }
            black_box(acc);
        },
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}

#[test]
fn wave24_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let strict = CtorAuditPolicy::strict();

    assert_linear(
        &check_scaling(
            "w24_abi_struct_layout_32_to_256",
            32,
            256,
            |n| {
                let mut arena = TypeArena::new();
                let mut interner = Interner::new();
                let u32_t = int_range(&mut arena, 0, i128::from(u32::MAX));
                let u8_t = int_range(&mut arena, 0, 255);
                let sp = Span::new(FileId(0), BytePos(0), BytePos(8));
                let fields = (0..n)
                    .map(|i| FfiFieldSpec {
                        name: interner.intern(&format!("f{i}")),
                        ty: if i % 2 == 0 { u32_t } else { u8_t },
                        is_erased: i % 8 == 7,
                        is_local: false,
                        is_secret: false,
                        explicit_offset: None,
                        explicit_align: None,
                        bit_width: None,
                        span: sp,
                    })
                    .collect();
                let spec = FfiStructSpec {
                    name: interner.intern("ScaledStruct"),
                    fields,
                    pack: None,
                    min_align: None,
                    is_opaque: false,
                    has_layout_hint_without_wire: false,
                    span: sp,
                };
                (arena, interner, spec)
            },
            |(arena, interner, spec)| {
                let sz = verify_ffi_struct(spec, arena, FfiTargetAbi::SysVAmd64, interner)
                    .map_or(0, |r| r.size);
                black_box(sz);
            },
        )?,
        BytesExpectation::MustAllocate,
    )?;

    assert_linear(
        &check_scaling(
            "w24_ctor_audit_elf64_64_to_512",
            64,
            512,
            synth_elf64_clean,
            |elf| {
                black_box(audit_ffi_library_bytes("clean.so", elf, &strict).is_ok());
            },
        )?,
        BytesExpectation::MustAllocate,
    )?;
    assert_linear(
        &check_scaling(
            "w24_ctor_audit_ar_16_to_128",
            16,
            128,
            synth_ar_clean,
            |ar| {
                black_box(audit_ffi_library_bytes("clean.a", ar, &strict).is_ok());
            },
        )?,
        BytesExpectation::MustAllocate,
    )?;
    assert_linear(
        &check_scaling(
            "w24_mmd_parse_64_to_512",
            64,
            512,
            |n| {
                let mut s = String::from("unit.o:");
                for i in 0..n {
                    s.push_str(&format!(" \\\n  inc/h_{i:04}.h"));
                }
                s.push('\n');
                s
            },
            |dep| {
                black_box(parse_mmd_depfile(dep).map_or(0, |(_, v)| v.len()));
            },
        )?,
        BytesExpectation::MustAllocate,
    )?;
    assert_linear(
        &check_scaling(
            "w24_mmd_blake3_agg_64_to_512",
            64,
            512,
            |n| HeaderPinManifest {
                target: "unit.o".to_owned(),
                entries: (0..n)
                    .map(|i| HeaderPinEntry {
                        path: format!("inc/h_{i:04}.h"),
                        byte_len: 64 + i as u64,
                        blake3_hex: format!("{i:064x}"),
                    })
                    .collect(),
                aggregate_blake3_hex: String::new(),
            },
            |m| {
                black_box(compute_header_pin_aggregate(&m.target, &m.entries).len());
            },
        )?,
        BytesExpectation::MustAllocate,
    )?;
    assert_linear(
        &check_scaling(
            "w24_isolate_ipc_256_to_2048",
            256,
            2048,
            |n| {
                let frame = IsolateFrame::new(
                    IsolateFrameKind::Request,
                    7,
                    1,
                    vec![HandleId::new(0, 1)],
                    vec![0x5Au8; n],
                );
                let mut wire = Vec::new();
                let _ = encode_frame_into(&frame, 8192, &mut wire);
                wire
            },
            |wire| {
                black_box(decode_frame_slice(wire, 8192).map_or(0, |f| f.payload.len()));
            },
        )?,
        BytesExpectation::MustAllocate,
    )?;

    assert_linear(
        &check_scaling(
            "w24_handle_registry_digest_64_to_512",
            64,
            512,
            |n| {
                let mut reg = FfiHandleRegistry::default();
                for i in 0..n {
                    let _ = reg.register(HandleSpec {
                        kind: HandleKind::IntegerFd {
                            raw_fd: i as i64,
                            min_valid: 0,
                        },
                        policy: HandleConsumePolicy::AutoRelease {
                            release_fn: "close".to_owned(),
                        },
                        keeps: Vec::new(),
                        not_passed_during_stop: false,
                    });
                }
                reg
            },
            |reg| {
                black_box(compute_registry_digest(reg)[0]);
            },
        )?,
        BytesExpectation::ExpectZero,
    )?;

    let log_rep = check_scaling(
        "w24_ctor_policy_lookup_16_to_128",
        16,
        128,
        |n| {
            let mut p = CtorAuditPolicy::strict();
            for i in 0..n {
                p.waived_libs.insert(format!("libwaived_{i:04}.so"));
            }
            p
        },
        |p| {
            let mut hits = 0usize;
            for _ in 0..256 {
                if p.allows_library("libwaived_0007.so") {
                    hits += 1;
                }
            }
            black_box(hits);
        },
    )?;
    eprintln!(
        "[W24-PMU] {} ({:?}): work={:.2}x, bytes={:?}",
        log_rep.name, log_rep.metric, log_rep.work_ratio, log_rep.bytes_ratio
    );
    log_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    log_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    run_negative_controls()
}
