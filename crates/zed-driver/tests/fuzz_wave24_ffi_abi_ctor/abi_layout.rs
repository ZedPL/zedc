//! Family 1 (40 cases): `@foreign` C-ABI layout verification, `@erased` ghost
//! invariance, SysV vs Win64 bit-fields, `@packed`/`@align`, `at(...)` overlap &
//! alignment traps, `u64` size overflow, non-FFI-safe scalar rejection,
//! `@cryptosafe` secret leaks, `#lost` handle requirements, and AST unit checks.

use std::error::Error;

use zed_check::ffi::{
    CReprKind, E_FFI_ALIGNMENT_MISMATCH, E_FFI_INVALID_ATTR, E_FFI_MISSING_LOST_ATOM,
    E_FFI_SECRET_LEAK, E_FFI_SIZE_OVERFLOW, E_FFI_UNREPRESENTABLE_TYPE, FfiDirection,
    FfiExportMode, FfiFieldSpec, FfiOwnershipFacet, FfiParamSpec, FfiReturnSpec, FfiSigSpec,
    FfiStructSpec, FfiTargetAbi, align_up_checked, check_type_c_representable, check_unit_ffi,
    verify_ffi_signature, verify_ffi_struct,
};
use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeId};

use crate::{Rng, assert_4way_and_elf};

const ALL_ABIS: [FfiTargetAbi; 6] = [
    FfiTargetAbi::SysVAmd64,
    FfiTargetAbi::Aarch64Aapcs64,
    FfiTargetAbi::Win64,
    FfiTargetAbi::Wasm32,
    FfiTargetAbi::Rv32Im,
    FfiTargetAbi::CortexM,
];

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(16))
}

fn int_range(arena: &mut TypeArena, lo: i128, hi: i128) -> TypeId {
    let iv = Interval::closed(Bound::Finite(Int::from(lo)), Bound::Finite(Int::from(hi)));
    let dom = IntDomain::reduce(iv, Congruence::top(), None).unwrap_or_else(IntDomain::top);
    arena.int_domain(dom)
}

fn make_field(name: zed_intern::SymId, ty: TypeId) -> FfiFieldSpec {
    FfiFieldSpec {
        name,
        ty,
        is_erased: false,
        is_local: false,
        is_secret: false,
        explicit_offset: None,
        explicit_align: None,
        bit_width: None,
        span: sp(),
    }
}

fn scalar_pool(arena: &mut TypeArena) -> Vec<(TypeId, u64)> {
    vec![
        (int_range(arena, 0, 255), 1),
        (int_range(arena, -128, 127), 1),
        (int_range(arena, 0, 65_535), 2),
        (int_range(arena, -32_768, 32_767), 2),
        (int_range(arena, 0, i128::from(u32::MAX)), 4),
        (
            int_range(arena, i128::from(i32::MIN), i128::from(i32::MAX)),
            4,
        ),
        (int_range(arena, 0, i128::from(u64::MAX)), 8),
        (
            int_range(arena, i128::from(i64::MIN), i128::from(i64::MAX)),
            8,
        ),
        (arena.f32_ty, 4),
        (arena.f64_ty, 8),
        (arena.bool_ty, 1),
    ]
}

fn run_erased_and_target_layout_cases(
    arena: &mut TypeArena,
    interner: &mut Interner,
    rng: &mut Rng,
) -> Result<usize, Box<dyn Error>> {
    let pool = scalar_pool(arena);
    let mut passed = 0usize;

    // Cases 0..12: randomized multi-field C structs across all 6 ABIs verifying
    // `@erased` ghost-field invariance and `@packed`/`@align` invariants.
    for idx in 0..12 {
        let abi = ALL_ABIS[idx % ALL_ABIS.len()];
        let pack = [None, Some(1u32), Some(2), Some(4)][idx % 4];
        let min_align =
            [None, Some(8u32), Some(16)][idx % 3].filter(|&a| u64::from(a) <= abi.max_align());
        let sname = interner.intern(&format!("FfiStruct_{idx}"));
        let nfields = 3 + rng.range(6);
        let mut base_fields = Vec::with_capacity(nfields);
        let mut ghost_fields = Vec::with_capacity(nfields + 2);
        for f in 0..nfields {
            let (ty, _) = pool[rng.range(pool.len())];
            let fname = interner.intern(&format!("f{f}"));
            let spec = make_field(fname, ty);
            base_fields.push(spec.clone());
            ghost_fields.push(spec);
            if f == 0 || f == nfields / 2 {
                let mut ghost = make_field(interner.intern(&format!("ghost_{f}")), arena.int_ty);
                ghost.is_erased = true;
                ghost_fields.push(ghost);
            }
        }
        let base_spec = FfiStructSpec {
            name: sname,
            fields: base_fields,
            pack,
            min_align,
            is_opaque: false,
            has_layout_hint_without_wire: false,
            span: sp(),
        };
        let ghost_spec = FfiStructSpec {
            fields: ghost_fields,
            ..base_spec.clone()
        };
        let r_base = verify_ffi_struct(&base_spec, arena, abi, interner)
            .map_err(|e| format!("case {idx} base layout: {e:?}"))?;
        let r_ghost = verify_ffi_struct(&ghost_spec, arena, abi, interner)
            .map_err(|e| format!("case {idx} ghost layout: {e:?}"))?;
        assert_eq!(r_base.size, r_ghost.size);
        assert_eq!(r_base.align, r_ghost.align);
        assert_eq!(r_base.runtime_fields, r_ghost.runtime_fields);
        assert_eq!(r_base.ffi_layout_digest, r_ghost.ffi_layout_digest);
        assert_eq!(r_ghost.erased_fields.len(), 2);
        assert_eq!(r_base.size % r_base.align, 0);
        passed += 1;
    }
    Ok(passed)
}

fn run_bitfield_and_explicit_offset_cases(
    arena: &mut TypeArena,
    interner: &mut Interner,
) -> Result<usize, Box<dyn Error>> {
    let u8_t = int_range(arena, 0, 255);
    let u16_t = int_range(arena, 0, 65_535);
    let u32_t = int_range(arena, 0, i128::from(u32::MAX));
    let mut passed = 0usize;

    // Cases 12..18: bit-field packing across all 6 ABIs (SysV/AAPCS64 vs Win64 MSVC unit rule).
    for (idx, abi) in ALL_ABIS.iter().copied().enumerate() {
        let mut f0 = make_field(interner.intern("lo"), u8_t);
        f0.bit_width = Some(3);
        let mut f1 = make_field(interner.intern("hi"), u16_t);
        f1.bit_width = Some(5);
        let mut f2 = make_field(interner.intern("tail"), u32_t);
        f2.bit_width = Some(12);
        let spec = FfiStructSpec {
            name: interner.intern(&format!("BitRec_{idx}")),
            fields: vec![f0, f1, f2],
            pack: None,
            min_align: None,
            is_opaque: false,
            has_layout_hint_without_wire: false,
            span: sp(),
        };
        let rep = verify_ffi_struct(&spec, arena, abi, interner)
            .map_err(|e| format!("bitfield {abi:?}: {e:?}"))?;
        if abi.msvc_bitfield_rules() {
            assert!(rep.size >= 8, "Win64 distinct storage units must not merge");
        } else {
            assert!(rep.size <= 8);
        }
        assert_eq!(rep.runtime_fields.len(), 3);
        passed += 1;
    }

    // Cases 18..24: explicit `at(...)` alignment, overlap, invalid pack/align, overflow traps.
    let mut ok_a = make_field(interner.intern("a"), u8_t);
    ok_a.explicit_offset = Some(0);
    let mut ok_b = make_field(interner.intern("b"), u32_t);
    ok_b.explicit_offset = Some(8);
    let ok_spec = FfiStructSpec {
        name: interner.intern("ExplicitOk"),
        fields: vec![ok_a, ok_b],
        pack: None,
        min_align: None,
        is_opaque: false,
        has_layout_hint_without_wire: false,
        span: sp(),
    };
    let ok_rep = verify_ffi_struct(&ok_spec, arena, FfiTargetAbi::SysVAmd64, interner)
        .map_err(|e| format!("ExplicitOk: {e:?}"))?;
    assert_eq!(ok_rep.size, 12);
    passed += 1;

    let mut bad_align = make_field(interner.intern("mis"), u32_t);
    bad_align.explicit_offset = Some(2);
    let bad_align_spec = FfiStructSpec {
        name: interner.intern("BadAlign"),
        fields: vec![bad_align],
        pack: None,
        min_align: None,
        is_opaque: false,
        has_layout_hint_without_wire: false,
        span: sp(),
    };
    let errs = verify_ffi_struct(&bad_align_spec, arena, FfiTargetAbi::SysVAmd64, interner)
        .err()
        .ok_or("expected alignment mismatch")?;
    assert!(errs.iter().any(|v| v.code() == E_FFI_ALIGNMENT_MISMATCH));
    passed += 1;

    let mut ov0 = make_field(interner.intern("x"), u32_t);
    ov0.explicit_offset = Some(0);
    let mut ov1 = make_field(interner.intern("y"), u32_t);
    ov1.explicit_offset = Some(2);
    let ov_spec = FfiStructSpec {
        name: interner.intern("Overlap"),
        fields: vec![ov0, ov1],
        pack: Some(1),
        min_align: None,
        is_opaque: false,
        has_layout_hint_without_wire: false,
        span: sp(),
    };
    let errs = verify_ffi_struct(&ov_spec, arena, FfiTargetAbi::SysVAmd64, interner)
        .err()
        .ok_or("expected overlap mismatch")?;
    assert!(errs.iter().any(|v| v.code() == E_FFI_ALIGNMENT_MISMATCH));
    passed += 1;

    let bad_pack_spec = FfiStructSpec {
        name: interner.intern("BadPack"),
        fields: vec![make_field(interner.intern("x"), u32_t)],
        pack: Some(3),
        min_align: None,
        is_opaque: false,
        has_layout_hint_without_wire: false,
        span: sp(),
    };
    let errs = verify_ffi_struct(&bad_pack_spec, arena, FfiTargetAbi::SysVAmd64, interner)
        .err()
        .ok_or("expected invalid pack")?;
    assert!(errs.iter().any(|v| v.code() == E_FFI_ALIGNMENT_MISMATCH));
    passed += 1;

    let mut ovf = make_field(interner.intern("big"), u32_t);
    ovf.explicit_offset = Some(u64::MAX - 2);
    let ovf_spec = FfiStructSpec {
        name: interner.intern("Overflow"),
        fields: vec![ovf],
        pack: Some(1),
        min_align: None,
        is_opaque: false,
        has_layout_hint_without_wire: false,
        span: sp(),
    };
    let errs = verify_ffi_struct(&ovf_spec, arena, FfiTargetAbi::SysVAmd64, interner)
        .err()
        .ok_or("expected size overflow")?;
    assert!(errs.iter().any(|v| v.code() == E_FFI_SIZE_OVERFLOW));
    assert_eq!(align_up_checked(u64::MAX - 1, 8), None);
    passed += 1;

    let hint_spec = FfiStructSpec {
        name: interner.intern("HintOnly"),
        fields: vec![make_field(interner.intern("x"), u32_t)],
        pack: None,
        min_align: None,
        is_opaque: false,
        has_layout_hint_without_wire: true,
        span: sp(),
    };
    let errs = verify_ffi_struct(&hint_spec, arena, FfiTargetAbi::SysVAmd64, interner)
        .err()
        .ok_or("expected invalid attr for layout hint without wire")?;
    assert!(errs.iter().any(|v| v.code() == E_FFI_INVALID_ATTR));
    passed += 1;

    Ok(passed)
}

fn run_sig_and_unrepresentable_cases(
    arena: &mut TypeArena,
    interner: &mut Interner,
) -> Result<usize, Box<dyn Error>> {
    let i32_t = int_range(arena, i128::from(i32::MIN), i128::from(i32::MAX));
    let huge_t = int_range(arena, -10, i128::from(u64::MAX) + 7);
    let mut passed = 0usize;

    // Cases 24..28: unrepresentable scalar/domain rejections.
    for (idx, bad_ty) in [arena.int_ty, arena.rat_ty, arena.f16_ty, huge_t]
        .into_iter()
        .enumerate()
    {
        let err = check_type_c_representable(
            arena,
            bad_ty,
            FfiTargetAbi::SysVAmd64,
            FfiExportMode::RawCAbi,
            false,
            &format!("bad_{idx}"),
            sp(),
        )
        .err()
        .ok_or("expected unrepresentable error")?;
        assert_eq!(err.code(), E_FFI_UNREPRESENTABLE_TYPE);
        passed += 1;
    }

    // Cases 28..32: signature checks — secret leak, declassified ok, isolated missing #lost,
    // isolated with #lost ok.
    let secret_sig = FfiSigSpec {
        name: interner.intern("leak_key"),
        direction: FfiDirection::ForeignImport {
            library: "crypto".to_owned(),
            symbol: "c_leak".to_owned(),
            commutes_all: false,
            isolated: false,
        },
        target: FfiTargetAbi::SysVAmd64,
        params: vec![FfiParamSpec {
            name: interner.intern("k"),
            ty: i32_t,
            ownership: FfiOwnershipFacet::None,
            is_secret: true,
            declassified: false,
            is_handle: false,
            is_callback: false,
            span: sp(),
        }],
        ret: FfiReturnSpec {
            ty: i32_t,
            ownership: FfiOwnershipFacet::None,
            is_secret: false,
            declassified: false,
            is_handle: false,
            span: sp(),
        },
        in_cryptosafe_scope: true,
        span: sp(),
    };
    let errs = verify_ffi_signature(&secret_sig, arena, interner)
        .err()
        .ok_or("expected secret leak rejection")?;
    assert!(errs.iter().any(|v| v.code() == E_FFI_SECRET_LEAK));
    passed += 1;

    let mut declass_sig = secret_sig.clone();
    declass_sig.params[0].declassified = true;
    declass_sig.in_cryptosafe_scope = false;
    let ok = verify_ffi_signature(&declass_sig, arena, interner)
        .map_err(|e| format!("declass ok: {e:?}"))?;
    assert_eq!(
        ok.param_reprs[0].kind,
        CReprKind::Int {
            bytes: 4,
            signed: true
        }
    );
    passed += 1;

    let iso_no_lost = FfiSigSpec {
        name: interner.intern("iso_call"),
        direction: FfiDirection::ForeignImport {
            library: "sandboxed".to_owned(),
            symbol: "c_iso".to_owned(),
            commutes_all: false,
            isolated: true,
        },
        target: FfiTargetAbi::SysVAmd64,
        params: vec![],
        ret: FfiReturnSpec {
            ty: i32_t,
            ownership: FfiOwnershipFacet::None,
            is_secret: false,
            declassified: false,
            is_handle: false,
            span: sp(),
        },
        in_cryptosafe_scope: false,
        span: sp(),
    };
    let errs = verify_ffi_signature(&iso_no_lost, arena, interner)
        .err()
        .ok_or("expected missing #lost on isolated import")?;
    assert!(errs.iter().any(|v| v.code() == E_FFI_MISSING_LOST_ATOM));
    passed += 1;

    let lost_sym = interner.intern("lost");
    let lost_atom = arena.atom(lost_sym);
    let i32_or_lost = arena.union([i32_t, lost_atom]);
    let mut iso_with_lost = iso_no_lost;
    iso_with_lost.ret.ty = i32_or_lost;
    let ok = verify_ffi_signature(&iso_with_lost, arena, interner)
        .map_err(|e| format!("iso_with_lost: {e:?}"))?;
    assert_eq!(ok.name, iso_with_lost.name);
    passed += 1;

    Ok(passed)
}

fn run_ast_unit_and_parity_cases() -> Result<usize, Box<dyn Error>> {
    let mut passed = 0usize;
    let valid_srcs = [
        "main() -> int = 40 + 2;",
        "local f(x: int) -> int = x * 3 + 1;\nmain() -> int = f(13);",
    ];
    for (idx, src) in valid_srcs.iter().enumerate() {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty());
        let rep = check_unit_ffi(
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            FfiTargetAbi::SysVAmd64,
        );
        assert!(rep.is_ok());
        let _ = assert_4way_and_elf(&format!("w24_abi_ok_{idx}"), src, idx == 0)?;
        passed += 1;
    }

    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    for (idx, abi) in ALL_ABIS.iter().copied().enumerate() {
        let opaque = FfiStructSpec {
            name: interner.intern(&format!("OpaqueHandle_{idx}")),
            fields: Vec::new(),
            pack: None,
            min_align: None,
            is_opaque: true,
            has_layout_hint_without_wire: false,
            span: sp(),
        };
        let r1 = verify_ffi_struct(&opaque, &arena, abi, &interner)
            .map_err(|e| format!("opaque {abi:?}: {e:?}"))?;
        let r2 = verify_ffi_struct(&opaque, &arena, abi, &interner)
            .map_err(|e| format!("opaque2 {abi:?}: {e:?}"))?;
        assert_eq!(r1.size, 0);
        assert_eq!(r1.ffi_layout_digest, r2.ffi_layout_digest);
        let _ = int_range(&mut arena, 0, 255);
        passed += 1;
    }
    Ok(passed)
}

pub(crate) fn run_40_cases() -> Result<usize, Box<dyn Error>> {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let mut rng = Rng::new(0x2401_A810);
    let mut total = 0usize;
    total += run_erased_and_target_layout_cases(&mut arena, &mut interner, &mut rng)?;
    total += run_bitfield_and_explicit_offset_cases(&mut arena, &mut interner)?;
    total += run_sig_and_unrepresentable_cases(&mut arena, &mut interner)?;
    total += run_ast_unit_and_parity_cases()?;
    assert_eq!(total, 40, "Family 1 must execute exactly 40 cases");
    Ok(total)
}
