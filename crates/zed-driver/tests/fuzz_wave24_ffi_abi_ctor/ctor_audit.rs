//! Family 2 (40 cases): `ffi_ctor_audit` adversarial fuzzer across synthetic
//! ELF64 (`.init_array`/`.ctors`/`DT_INIT*` LE & BE), Mach-O 64 (`__mod_init_func`/
//! `__mod_term_func`/`LC_ROUTINES_64` + fat universal), PE/COFF (`.CRT$X*`/`.tls`/
//! `IMAGE_DIRECTORY_ENTRY_TLS`), Unix `ar` archives (including BSD `#1/` names &
//! odd-size padding), malformed/truncated headers, and `isolate: true` / manifest waivers.

use std::error::Error;

use zed_codegen::ffi_call::FfiCallError;
use zed_codegen::ffi_ctor_audit::{
    BinaryFormat, CtorAuditPolicy, CtorHookKind, audit_ffi_library_bytes,
};
use zed_driver::manifest_caps::{audit_foreign_native_bytes, parse_manifest_ffi_ctor_waivers};
use zed_resolve::PackageManifest;

pub(crate) fn synth_elf64_sections(le: bool, sections: &[(&str, u32, &[u8])]) -> Vec<u8> {
    let mut shstrtab = vec![0u8];
    let mut name_offs = Vec::with_capacity(sections.len());
    for &(name, _, _) in sections {
        name_offs.push(shstrtab.len() as u32);
        shstrtab.extend_from_slice(name.as_bytes());
        shstrtab.push(0);
    }
    let shstr_off = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab\0");

    let mut buf = vec![0u8; 64];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = if le { 1 } else { 2 };
    buf[6] = 1;

    let mut data_offs = Vec::with_capacity(sections.len());
    for &(_, _, payload) in sections {
        data_offs.push(buf.len() as u64);
        buf.extend_from_slice(payload);
    }
    let str_off = buf.len() as u64;
    buf.extend_from_slice(&shstrtab);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);

    let w16 = |v: u16| if le { v.to_le_bytes() } else { v.to_be_bytes() };
    let w32 = |v: u32| if le { v.to_le_bytes() } else { v.to_be_bytes() };
    let w64 = |v: u64| if le { v.to_le_bytes() } else { v.to_be_bytes() };

    for (idx, &(_, sh_type, payload)) in sections.iter().enumerate() {
        let mut sh = [0u8; 64];
        sh[0..4].copy_from_slice(&w32(name_offs[idx]));
        sh[4..8].copy_from_slice(&w32(sh_type));
        sh[24..32].copy_from_slice(&w64(data_offs[idx]));
        sh[32..40].copy_from_slice(&w64(payload.len() as u64));
        buf.extend_from_slice(&sh);
    }
    let mut sh_str = [0u8; 64];
    sh_str[0..4].copy_from_slice(&w32(shstr_off));
    sh_str[4..8].copy_from_slice(&w32(3));
    sh_str[24..32].copy_from_slice(&w64(str_off));
    sh_str[32..40].copy_from_slice(&w64(shstrtab.len() as u64));
    buf.extend_from_slice(&sh_str);

    buf[40..48].copy_from_slice(&w64(shoff));
    buf[58..60].copy_from_slice(&w16(64));
    buf[60..62].copy_from_slice(&w16((sections.len() + 2) as u16));
    buf[62..64].copy_from_slice(&w16((sections.len() + 1) as u16));
    buf
}

fn synth_elf64_pt_dynamic(tag: u64, val: u64) -> Vec<u8> {
    let mut buf = vec![0u8; 64];
    buf[0..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    let dyn_off = 64u64;
    buf.extend_from_slice(&tag.to_le_bytes());
    buf.extend_from_slice(&val.to_le_bytes());
    buf.extend_from_slice(&[0u8; 16]); // DT_NULL
    let phoff = buf.len() as u64;
    let mut ph = [0u8; 56];
    ph[0..4].copy_from_slice(&2u32.to_le_bytes()); // PT_DYNAMIC
    ph[8..16].copy_from_slice(&dyn_off.to_le_bytes());
    ph[32..40].copy_from_slice(&32u64.to_le_bytes());
    buf.extend_from_slice(&ph);
    buf[32..40].copy_from_slice(&phoff.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&1u16.to_le_bytes());
    buf
}

fn synth_macho64(le: bool, seg_name: &str, sect_name: &str, size: u64, flags: u32) -> Vec<u8> {
    let w32 = |v: u32| if le { v.to_le_bytes() } else { v.to_be_bytes() };
    let w64 = |v: u64| if le { v.to_le_bytes() } else { v.to_be_bytes() };
    let mut buf = vec![0u8; 32];
    buf[0..4].copy_from_slice(if le {
        &[0xCF, 0xFA, 0xED, 0xFE]
    } else {
        &[0xFE, 0xED, 0xFA, 0xCF]
    });
    buf[16..20].copy_from_slice(&w32(1));
    buf[20..24].copy_from_slice(&w32(152));
    let mut seg = vec![0u8; 72];
    seg[0..4].copy_from_slice(&w32(0x19));
    seg[4..8].copy_from_slice(&w32(152));
    seg[64..68].copy_from_slice(&w32(1));
    buf.extend_from_slice(&seg);
    let mut sect = [0u8; 80];
    let (sn, sg) = (sect_name.as_bytes(), seg_name.as_bytes());
    sect[..sn.len().min(16)].copy_from_slice(&sn[..sn.len().min(16)]);
    sect[16..16 + sg.len().min(16)].copy_from_slice(&sg[..sg.len().min(16)]);
    sect[40..48].copy_from_slice(&w64(size));
    sect[64..68].copy_from_slice(&w32(flags));
    buf.extend_from_slice(&sect);
    buf
}

fn synth_macho64_routines(init_addr: u64) -> Vec<u8> {
    let mut buf = vec![0u8; 32];
    buf[0..4].copy_from_slice(&[0xCF, 0xFA, 0xED, 0xFE]);
    buf[16..20].copy_from_slice(&1u32.to_le_bytes());
    buf[20..24].copy_from_slice(&72u32.to_le_bytes());
    let mut lc = vec![0u8; 72];
    lc[0..4].copy_from_slice(&0x1Bu32.to_le_bytes()); // LC_ROUTINES_64
    lc[4..8].copy_from_slice(&72u32.to_le_bytes());
    lc[8..16].copy_from_slice(&init_addr.to_le_bytes());
    buf.extend_from_slice(&lc);
    buf
}

fn synth_macho_fat(slice: &[u8]) -> Vec<u8> {
    let mut buf = Vec::new();
    buf.extend_from_slice(&[0xCA, 0xFE, 0xBA, 0xBE]); // FAT_MAGIC BE
    buf.extend_from_slice(&1u32.to_be_bytes());
    let mut ent = [0u8; 20];
    ent[8..12].copy_from_slice(&28u32.to_be_bytes());
    ent[12..16].copy_from_slice(&(slice.len() as u32).to_be_bytes());
    buf.extend_from_slice(&ent);
    buf.extend_from_slice(slice);
    buf
}

fn synth_coff_section(name: &str, sz: u32) -> Vec<u8> {
    let mut buf = vec![0u8; 20];
    buf[0..2].copy_from_slice(&0x8664u16.to_le_bytes());
    buf[2..4].copy_from_slice(&1u16.to_le_bytes());
    let mut sh = [0u8; 40];
    let nb = name.as_bytes();
    sh[..nb.len().min(8)].copy_from_slice(&nb[..nb.len().min(8)]);
    sh[8..12].copy_from_slice(&sz.to_le_bytes());
    sh[16..20].copy_from_slice(&sz.to_le_bytes());
    buf.extend_from_slice(&sh);
    buf
}

fn synth_pe64_tls(rva: u32, sz: u32) -> Vec<u8> {
    let mut buf = vec![0u8; 64];
    buf[0..2].copy_from_slice(b"MZ");
    buf[60..64].copy_from_slice(&64u32.to_le_bytes());
    buf.extend_from_slice(b"PE\0\0");
    let mut coff = [0u8; 20];
    coff[0..2].copy_from_slice(&0x8664u16.to_le_bytes());
    coff[16..18].copy_from_slice(&240u16.to_le_bytes());
    buf.extend_from_slice(&coff);
    let mut opt = vec![0u8; 240];
    opt[0..2].copy_from_slice(&0x020Bu16.to_le_bytes()); // PE32+
    opt[108..112].copy_from_slice(&16u32.to_le_bytes()); // NumberOfRvaAndSizes
    let tls_off = 112 + 9 * 8;
    opt[tls_off..tls_off + 4].copy_from_slice(&rva.to_le_bytes());
    opt[tls_off + 4..tls_off + 8].copy_from_slice(&sz.to_le_bytes());
    buf.extend_from_slice(&opt);
    buf
}

pub(crate) fn synth_unix_ar(members: &[(&str, &[u8])]) -> Vec<u8> {
    let mut buf = b"!<arch>\n".to_vec();
    for &(name, data) in members {
        let mut hdr = [b' '; 60];
        let nb = name.as_bytes();
        hdr[..nb.len().min(16)].copy_from_slice(&nb[..nb.len().min(16)]);
        let sz_s = data.len().to_string();
        hdr[48..48 + sz_s.len()].copy_from_slice(sz_s.as_bytes());
        hdr[58] = 0x60;
        hdr[59] = 0x0A;
        buf.extend_from_slice(&hdr);
        buf.extend_from_slice(data);
        if data.len() & 1 == 1 {
            buf.push(b'\n');
        }
    }
    buf
}

fn run_elf_and_macho_cases() -> Result<usize, Box<dyn Error>> {
    let strict = CtorAuditPolicy::strict();
    let iso = CtorAuditPolicy::isolated();
    let mut passed = 0usize;

    // Cases 0..8: ELF64 sections (LE & BE) + clean ELF64.
    for (sec, ty, le) in [
        (".init_array", 14u32, true),
        (".init_array.00100", 14, false),
        (".preinit_array", 16, true),
        (".ctors", 1, true),
        (".ctors.65435", 1, false),
        (".fini_array", 15, true),
        (".dtors", 1, true),
    ] {
        let bad = synth_elf64_sections(le, &[(sec, ty, &[0u8; 8])]);
        assert!(matches!(
            audit_ffi_library_bytes("libelf.so", &bad, &strict),
            Err(FfiCallError::StaticCtorViolation { .. })
        ));
        let w = audit_ffi_library_bytes("libelf.so", &bad, &iso)?;
        assert!(w.waived && w.format == BinaryFormat::Elf64);
        assert!(
            w.findings
                .iter()
                .any(|f| f.kind == CtorHookKind::ElfSection)
        );
        passed += 1;
    }
    let clean_elf =
        synth_elf64_sections(true, &[(".text", 1, &[0xC3; 8]), (".init_array", 14, &[])]);
    let ok = audit_ffi_library_bytes("clean.so", &clean_elf, &strict)?;
    assert!(!ok.waived && ok.findings.is_empty());
    passed += 1;

    // Cases 8..13: ELF64 PT_DYNAMIC tags (DT_INIT, DT_FINI, DT_INIT_ARRAY, DT_FINI_ARRAY, DT_PREINIT_ARRAY).
    for tag in [12u64, 13, 25, 26, 32] {
        let dyn_elf = synth_elf64_pt_dynamic(tag, 0x1000);
        assert!(matches!(
            audit_ffi_library_bytes("libdyn.so", &dyn_elf, &strict),
            Err(FfiCallError::StaticCtorViolation { .. })
        ));
        let w = audit_ffi_library_bytes("libdyn.so", &dyn_elf, &iso)?;
        assert!(w.waived && w.findings[0].kind == CtorHookKind::ElfDynamicTag);
        passed += 1;
    }

    // Cases 13..19: Mach-O 64 (LE, BE, __mod_term_func, LC_ROUTINES_64, fat universal, clean).
    for (le, seg, sect, flags) in [
        (true, "__DATA", "__mod_init_func", 0x09u32),
        (false, "__DATA_CONST", "__mod_term_func", 0x0A),
        (true, "__DATA_DIRTY", "__mod_init_func", 0x00),
    ] {
        let m = synth_macho64(le, seg, sect, 8, flags);
        assert!(audit_ffi_library_bytes("libm.dylib", &m, &strict).is_err());
        assert!(audit_ffi_library_bytes("libm.dylib", &m, &iso)?.waived);
        passed += 1;
    }
    let m_rt = synth_macho64_routines(0x4000);
    let r_rt = audit_ffi_library_bytes("librt.dylib", &m_rt, &iso)?;
    assert!(r_rt.waived && r_rt.findings[0].kind == CtorHookKind::MachORoutines);
    passed += 1;

    let fat = synth_macho_fat(&synth_macho64(true, "__DATA", "__mod_init_func", 8, 0x09));
    assert!(audit_ffi_library_bytes("libfat.dylib", &fat, &strict).is_err());
    passed += 1;

    let clean_m = synth_macho64(true, "__TEXT", "__text", 64, 0x00);
    assert!(!audit_ffi_library_bytes("ok.dylib", &clean_m, &strict)?.waived);
    passed += 1;

    Ok(passed)
}

fn run_pe_ar_and_malformed_cases() -> Result<usize, Box<dyn Error>> {
    let strict = CtorAuditPolicy::strict();
    let iso = CtorAuditPolicy::isolated();
    let mut passed = 0usize;

    // Cases 19..26: PE/COFF `.CRT$X*`, `.tls`, `IMAGE_DIRECTORY_ENTRY_TLS`, clean PE.
    for sec in [
        ".CRT$XCU", ".CRT$XIA", ".CRT$XPX", ".CRT$XTA", ".CRT$XLA", ".tls",
    ] {
        let coff = synth_coff_section(sec, 8);
        assert!(audit_ffi_library_bytes("bad.obj", &coff, &strict).is_err());
        let w = audit_ffi_library_bytes("bad.obj", &coff, &iso)?;
        assert!(w.waived && w.format == BinaryFormat::PeCoff);
        passed += 1;
    }
    let pe_tls = synth_pe64_tls(0x2000, 40);
    let w_tls = audit_ffi_library_bytes("tls.dll", &pe_tls, &iso)?;
    assert!(w_tls.waived && w_tls.findings[0].kind == CtorHookKind::PeTlsDirectory);
    passed += 1;

    // Cases 26..30: Unix `ar` archives (clean multi-member, poisoned member, BSD #1/ extended, manifest waiver).
    let clean_elf = synth_elf64_sections(true, &[(".text", 1, &[0x90; 7])]); // odd length!
    let bad_elf = synth_elf64_sections(true, &[(".init_array", 14, &[0u8; 8])]);
    let ar_clean = synth_unix_ar(&[("/", &[0u8; 4]), ("a.o/", &clean_elf), ("b.o/", &clean_elf)]);
    let r_ar = audit_ffi_library_bytes("libok.a", &ar_clean, &strict)?;
    assert_eq!(r_ar.format, BinaryFormat::UnixArchive);
    assert_eq!(r_ar.members_audited, 2);
    passed += 1;

    let ar_bad = synth_unix_ar(&[
        ("__.SYMDEF", &[0u8; 4]),
        ("ok.o/", &clean_elf),
        ("bad.o/", &bad_elf),
    ]);
    assert!(audit_ffi_library_bytes("libbad.a", &ar_bad, &strict).is_err());
    let w_ar = audit_ffi_library_bytes("libbad.a", &ar_bad, &iso)?;
    assert!(w_ar.waived && w_ar.findings[0].member.as_deref() == Some("bad.o"));
    passed += 1;

    let mut bsd_payload = b"long_member_name.o\0\0".to_vec();
    bsd_payload.extend_from_slice(&bad_elf);
    let ar_bsd = synth_unix_ar(&[("#1/20", &bsd_payload)]);
    let w_bsd = audit_ffi_library_bytes("libbsd.a", &ar_bsd, &iso)?;
    assert_eq!(
        w_bsd.findings[0].member.as_deref(),
        Some("long_member_name.o")
    );
    passed += 1;

    let manifest = PackageManifest {
        options: vec!["waive_ffi_ctors=libwaived.a".to_owned()],
        ..PackageManifest::default()
    };
    assert!(parse_manifest_ffi_ctor_waivers(&manifest.options).contains("libwaived.a"));
    assert!(audit_foreign_native_bytes("libwaived.a", &ar_bad, false, Some(&manifest))?.waived);
    assert!(audit_foreign_native_bytes("libother.a", &ar_bad, false, Some(&manifest)).is_err());
    passed += 1;

    // Cases 30..40: 10 malformed/truncated binary & archive headers (fail-closed StaticCtorAuditError).
    let malformed: [(&str, Vec<u8>); 10] = [
        ("empty", vec![]),
        ("random_magic", b"NOT_A_BINARY_HEADER_1234".to_vec()),
        ("trunc_elf", b"\x7fELF\x02\x01\x01".to_vec()),
        ("elf32_rejected", {
            let mut b = vec![0u8; 64];
            b[0..5].copy_from_slice(b"\x7fELF\x01");
            b
        }),
        ("elf_bad_endian", {
            let mut b = vec![0u8; 64];
            b[0..6].copy_from_slice(b"\x7fELF\x02\x09");
            b
        }),
        ("trunc_macho", vec![0xCF, 0xFA, 0xED, 0xFE, 0, 0, 0, 0]),
        ("empty_fat", vec![0xCA, 0xFE, 0xBA, 0xBE, 0, 0, 0, 0]),
        ("trunc_ar_hdr", b"!<arch>\nshort".to_vec()),
        ("bad_ar_magic", {
            let mut b = b"!<arch>\n".to_vec();
            b.extend_from_slice(&[b' '; 60]);
            b
        }),
        ("trunc_ar_payload", {
            let mut b = b"!<arch>\n".to_vec();
            let mut h = [b' '; 60];
            h[0..3].copy_from_slice(b"a.o");
            h[48..52].copy_from_slice(b"9999");
            h[58] = 0x60;
            h[59] = 0x0A;
            b.extend_from_slice(&h);
            b
        }),
    ];
    for (label, bytes) in malformed {
        let res = audit_ffi_library_bytes(label, &bytes, &iso);
        assert!(
            matches!(res, Err(FfiCallError::StaticCtorAuditError(_))),
            "{label}: expected StaticCtorAuditError even under isolate: true, got {res:?}"
        );
        passed += 1;
    }

    Ok(passed)
}

pub(crate) fn run_40_cases() -> Result<usize, Box<dyn Error>> {
    let total = run_elf_and_macho_cases()? + run_pe_ar_and_malformed_cases()?;
    assert_eq!(total, 40, "Family 2 must execute exactly 40 cases");
    Ok(total)
}
