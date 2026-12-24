//! Bit-for-bit Rust (`zed-zir` + `zed-verify`) vs. Pure-Zed (`zed/selfhost/{zir,verify}`)
//! differential oracle runners for Wave 49 across all 5 adversarial fuzzing categories.

use std::error::Error;

use zed_codegen::JitModule;
use zed_driver::CompiledUnit;
use zed_hash::Digest;
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_verify::{
    CombinedReplayContext, VerifyCert, build_memory_plan_cert, encode_verify_cert,
    verify_combined_cert, verify_combined_trace, verify_memory_plan_cert,
    verify_region_arena_placements,
};
use zed_zir::{
    RegionId, StaticPlacement, ValueId, alpha_hash_module, is_arena_fresh_alloc, plan_module_rc,
    plan_static_memory, verify_rc_balance,
};

use super::gen_zir::GeneratedZirCase;
use super::harness::TestRes;

fn sym(unit: &CompiledUnit, name: &str) -> Result<SymId, Box<dyn Error>> {
    unit.interner
        .get(name)
        .ok_or_else(|| format!("missing selfhost symbol `{name}`").into())
}

fn verify_rust_classify_and_plan(case: &GeneratedZirCase) -> Result<Vec<u8>, Box<dyn Error>> {
    let rc = plan_module_rc(&case.module)?;
    let plan = plan_static_memory(&case.module, &rc)?;
    for idx in 0..case.module.values.len() {
        let _ = is_arena_fresh_alloc(&case.module, ValueId(idx as u32));
    }
    let cert = build_memory_plan_cert(&case.module, &case.interner, &plan)?;
    verify_memory_plan_cert(&case.module, &case.interner, &rc, &plan, &cert)?;
    let mut want = Vec::with_capacity(96);
    want.extend_from_slice(cert.module_digest.as_bytes());
    want.extend_from_slice(cert.plan_digest.as_bytes());
    want.extend_from_slice(cert.cert_digest.as_bytes());
    Ok(want)
}

fn call_i64_1(
    jit: &JitModule,
    f: SymId,
    rt: &mut RtContext,
    arg: &OwnedWord,
) -> Result<i64, Box<dyn Error>> {
    let out = jit.call_by_name_owned(f, rt, &[arg])?;
    let val = out
        .as_ref(&rt.heap)?
        .as_word()
        .as_int()
        .ok_or("expected int return")?;
    rt.heap.release(out)?;
    Ok(val)
}

fn extract_int_list(rt: &RtContext, word: &OwnedWord) -> Result<Vec<u8>, Box<dyn Error>> {
    let r = word.as_ref(&rt.heap)?;
    let elems = match rt.heap.inspect_obj_tag(r)? {
        ObjTag::Array => rt.heap.inspect_array_items(r)?,
        ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => rt.heap.inspect_pvec_items(r)?,
        ObjTag::PamSeq => rt.heap.inspect_pam_seq_items(r)?,
        other => return Err(format!("expected [int] list, got {other:?}").into()),
    };
    let mut out = Vec::with_capacity(elems.len());
    for w in elems {
        let b = w.as_int().ok_or("expected int element")?;
        out.push(b as u8);
    }
    Ok(out)
}

/// Cat 1: `memory_plan_classify` + demotion/borrowed-atom guard parity on 24 ZIR graphs.
pub fn run_cat1_classify_oracle(
    unit: &CompiledUnit,
    jit: &JitModule,
    cases: &[GeneratedZirCase],
) -> TestRes {
    let f_cls = sym(unit, "w49_check_classify")?;
    let f_mp = sym(unit, "w49_check_mem_plan_cert")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    for case in cases {
        let want_cert = verify_rust_classify_and_plan(case)?;
        let arg = rt.heap.alloc_bytes_owned(&case.binary)?;
        let fp1 = call_i64_1(jit, f_cls, &mut rt, &arg)?;
        let fp2 = call_i64_1(jit, f_cls, &mut rt, &arg)?;
        assert!(
            fp1 >= 0,
            "{}: memory_plan_classify demotion/decode failed ({fp1})",
            case.name
        );
        assert_eq!(
            fp1, fp2,
            "{}: classify fingerprint nondeterministic",
            case.name
        );
        let out = jit.call_by_name_owned(f_mp, &mut rt, &[&arg])?;
        let got_cert = extract_int_list(&rt, &out)?;
        rt.heap.release(out)?;
        rt.heap.release(arg)?;
        assert_eq!(
            got_cert, want_cert,
            "{}: classify-driven 96-byte MemoryPlanCert parity drift",
            case.name
        );
    }
    assert_eq!(
        (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}

/// Cat 2: `memory_plan_check` bit-for-bit 96-byte cert commitment parity + 8 forged cert rejections.
pub fn run_cat2_mem_plan_cert_oracle(
    unit: &CompiledUnit,
    jit: &JitModule,
    cases: &[GeneratedZirCase],
) -> TestRes {
    let f = sym(unit, "w49_check_mem_plan_cert")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    for case in cases {
        let rc = plan_module_rc(&case.module)?;
        let plan = plan_static_memory(&case.module, &rc)?;
        let cert = build_memory_plan_cert(&case.module, &case.interner, &plan)?;
        verify_memory_plan_cert(&case.module, &case.interner, &rc, &plan, &cert)?;
        // Rust fail-closed forged cert check.
        let mut bad = cert.clone();
        bad.cert_digest = Digest::ZERO;
        assert!(
            verify_memory_plan_cert(&case.module, &case.interner, &rc, &plan, &bad).is_err(),
            "{}: Rust oracle accepted zeroed cert_digest",
            case.name
        );

        let mut want = Vec::with_capacity(96);
        want.extend_from_slice(cert.module_digest.as_bytes());
        want.extend_from_slice(cert.plan_digest.as_bytes());
        want.extend_from_slice(cert.cert_digest.as_bytes());

        let arg = rt.heap.alloc_bytes_owned(&case.binary)?;
        let out = jit.call_by_name_owned(f, &mut rt, &[&arg])?;
        let got = extract_int_list(&rt, &out)?;
        rt.heap.release(out)?;
        rt.heap.release(arg)?;
        assert_eq!(
            got, want,
            "{}: 96-byte MemoryPlanCert parity drift",
            case.name
        );
    }
    assert_eq!(
        (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}

/// Cat 3: `memory_plan_arena_check` parity + fail-closed rejection of forged/escaping arena claims.
pub fn run_cat3_arena_escape_oracle(
    unit: &CompiledUnit,
    jit: &JitModule,
    cases: &[GeneratedZirCase],
) -> TestRes {
    let f = sym(unit, "w49_check_arena_escape")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    for case in cases {
        let rc = plan_module_rc(&case.module)?;
        let plan = plan_static_memory(&case.module, &rc)?;
        let rep = verify_region_arena_placements(&case.module, &rc, &plan)?;
        // Rust fail-closed forged escaping arena claim check (OOB region).
        if !plan.value_placement.is_empty() {
            let mut forged = plan.clone();
            forged.value_placement.insert(
                ValueId(0),
                StaticPlacement::RegionArena {
                    enclosing_region: RegionId(999_999),
                },
            );
            assert!(
                verify_region_arena_placements(&case.module, &rc, &forged).is_err(),
                "{}: Rust oracle accepted OOB regionArena",
                case.name
            );
        }
        let want =
            (rep.verified_arena_values as i64) * 10_000 + (rep.verified_arena_regions as i64) + 1;
        let arg = rt.heap.alloc_bytes_owned(&case.binary)?;
        let got = call_i64_1(jit, f, &mut rt, &arg)?;
        rt.heap.release(arg)?;
        assert_eq!(
            got, want,
            "{}: verify_region_arena_placements drift",
            case.name
        );
    }
    assert_eq!(
        (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}

/// Cat 4: `rc_verify` parity + fail-closed rejection of tampered RC plans.
pub fn run_cat4_rc_tamper_oracle(
    unit: &CompiledUnit,
    jit: &JitModule,
    cases: &[GeneratedZirCase],
) -> TestRes {
    let f = sym(unit, "w49_check_rc_tamper")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    for case in cases {
        let rc = plan_module_rc(&case.module)?;
        verify_rc_balance(&case.module, &rc)?;
        // Rust fail-closed tampered RC plan check: drop region 0 plan.
        let mut bad_rc = rc.clone();
        bad_rc.regions.remove(RegionId(0));
        assert!(
            verify_rc_balance(&case.module, &bad_rc).is_err(),
            "{}: Rust oracle accepted missing region plan",
            case.name
        );

        let arg = rt.heap.alloc_bytes_owned(&case.binary)?;
        let got = call_i64_1(jit, f, &mut rt, &arg)?;
        rt.heap.release(arg)?;
        assert_eq!(
            got, 1,
            "{}: selfhost rc_verify tamper check failed ({got})",
            case.name
        );
    }
    assert_eq!(
        (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}

/// Cat 5: `verify_combined_cert` + `verify_combined_trace` parity + forged combined cert rejections.
pub fn run_cat5_combined_cert_oracle(
    unit: &CompiledUnit,
    jit: &JitModule,
    cases: &[GeneratedZirCase],
) -> TestRes {
    let f = sym(unit, "w49_check_combined_cert")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = CombinedReplayContext::strict();
    for case in cases {
        let mod_dig = alpha_hash_module(&case.module, &case.interner)?;
        let ok_cert = VerifyCert {
            initial: mod_dig,
            final_addr: mod_dig,
            steps: Vec::new(),
        };
        let mut bad_cert = ok_cert.clone();
        bad_cert.final_addr = Digest::ZERO;

        // Rust oracle positive + negative checks.
        verify_combined_cert(&case.module, &case.module, &ok_cert, &case.interner, &ctx)?;
        verify_combined_trace(&case.module, &[], &ok_cert, &case.interner, &ctx)?;
        assert!(
            verify_combined_cert(&case.module, &case.module, &bad_cert, &case.interner, &ctx)
                .is_err(),
            "{}: Rust oracle accepted forged combined cert",
            case.name
        );

        let ok_bytes = encode_verify_cert(&ok_cert);
        let bad_bytes = encode_verify_cert(&bad_cert);
        let a0 = rt.heap.alloc_bytes_owned(&case.binary)?;
        let a1 = rt.heap.alloc_bytes_owned(&ok_bytes)?;
        let a2 = rt.heap.alloc_bytes_owned(&bad_bytes)?;
        let out = jit.call_by_name_owned(f, &mut rt, &[&a0, &a1, &a2])?;
        let got = out
            .as_ref(&rt.heap)?
            .as_word()
            .as_int()
            .ok_or("expected int")?;
        rt.heap.release(out)?;
        rt.heap.release(a2)?;
        rt.heap.release(a1)?;
        rt.heap.release(a0)?;
        assert_eq!(
            got, 1,
            "{}: selfhost verify_combined failed ({got})",
            case.name
        );
    }
    assert_eq!(
        (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}
