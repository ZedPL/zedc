//! Wave 42 Adversarial Differential Fuzzer (`96` deterministic seeded programs across
//! 4 families) + Core-0 Hardware-PMU `1x -> 8x` scaling and all 3 fail-closed negative
//! controls for:
//! 1. `BiMap` (`{ #a <-> 1, ... }`) `.inv[k]` inside nested `else` handlers, `Gamma`
//!    branches, `match` arms, and `Theta` loops (4-way parity, `live_objects() == 0`,
//!    `unique_poison_trips() == 0`, `0 B` `BytesExpectation::ExpectZero`).
//! 2. `IsAnyAtom` / `AtomIs` checks on constant maps + non-bijective `#collision` maps.
//! 3. Counted `Theta` loops with `ArrayGet` inside `else #outOfBounds -> ...` handlers.
//! 4. `s with { field = ... }` RC=1 vs RC=2 update patterns + combined mega-interactions.
//! 5. Core-0 PMU `1x -> 8x` scaling + all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

mod wave42_fuzz {
    pub mod gen_atoms_collision;
    pub mod gen_bimap_else;
    pub mod gen_struct_with_rc;
    pub mod gen_theta_arrayget;
    pub mod harness;
    pub mod pmu_suite;
}

use wave42_fuzz::gen_atoms_collision::run_family_b;
use wave42_fuzz::gen_bimap_else::run_family_a;
use wave42_fuzz::gen_struct_with_rc::run_family_d;
use wave42_fuzz::gen_theta_arrayget::run_family_c;
use wave42_fuzz::harness::TestRes;
use wave42_fuzz::pmu_suite::run_pmu_suite;
use zed_benchkit::CountingAllocator;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn fuzz_wave42_family_a_bimap_inv_else_gamma_match_theta_24_4way() -> TestRes {
    let s = run_family_a()?;
    assert_eq!(s.passed, 24);
    eprintln!(
        "[wave42_fuzz] Family A (BiMap.inv + else/Gamma/match/Theta): {}/24 4-way PASS, ELF {}..{} B",
        s.passed, s.min_elf_bytes, s.max_elf_bytes
    );
    Ok(())
}

#[test]
fn fuzz_wave42_family_b_is_any_atom_const_map_collision_24_4way() -> TestRes {
    let s = run_family_b()?;
    assert_eq!(s.passed, 24);
    eprintln!(
        "[wave42_fuzz] Family B (IsAnyAtom/AtomIs + #collision maps): {}/24 4-way PASS, ELF {}..{} B",
        s.passed, s.min_elf_bytes, s.max_elf_bytes
    );
    Ok(())
}

#[test]
fn fuzz_wave42_family_c_theta_arrayget_else_oob_24_4way() -> TestRes {
    let s = run_family_c()?;
    assert_eq!(s.passed, 24);
    eprintln!(
        "[wave42_fuzz] Family C (Counted Theta + ArrayGet else #outOfBounds): {}/24 4-way PASS, ELF {}..{} B",
        s.passed, s.min_elf_bytes, s.max_elf_bytes
    );
    Ok(())
}

#[test]
fn fuzz_wave42_family_d_struct_with_rc1_rc2_and_mega_24_4way() -> TestRes {
    let s = run_family_d()?;
    assert_eq!(s.passed, 24);
    eprintln!(
        "[wave42_fuzz] Family D (s with RC=1/RC=2 + Mega): {}/24 4-way PASS, ELF {}..{} B",
        s.passed, s.min_elf_bytes, s.max_elf_bytes
    );
    Ok(())
}

#[test]
fn pmu_wave42_bimap_inv_theta_rc_scaling_and_3_negative_controls() -> TestRes {
    run_pmu_suite()
}
