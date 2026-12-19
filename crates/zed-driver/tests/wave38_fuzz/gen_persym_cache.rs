//! Category 5 (deep stacked diamonds + `PerSymbolQuery` fine-grained cutoff)
//! and Category 6 (adversarial `$ZED_CACHE_DIR` bounded-LRU eviction, on-disk
//! corruption fail-closed recovery, and `--no-cache` bypass).

use zed_driver::CutoffGranularity;

use super::prng::{
    CachePerturbation, CutoffExpectation, DiamondFuzzCase, SeedRng, UnitSpec, pure_export,
};

/// Category 5: 20 stacked two-tier diamond graphs (`d0 -> {a1, b1} -> mid -> {a2, b2} -> main`)
/// under `CutoffGranularity::PerSymbolQuery`.
///
/// Half mutate an UNQUERIED export `unused_fn` in `d0` (proving `PerSymbolQuery` cuts off
/// all 5 downstream nodes even though `d0`'s full export surface changed); half mutate
/// `used_fn` in `d0` (propagating glitch-free through both stacked diamonds).
pub fn generate_cat5_stacked_diamond_persym(rng: &mut SeedRng) -> Vec<DiamondFuzzCase> {
    let mut cases = Vec::with_capacity(20);
    for idx in 0..20usize {
        let p = rng.range_i64(2, 15);
        let q = rng.range_i64(3, 19);
        let r = rng.range_i64(1, 11);
        let edit_unused = idx % 2 == 0;

        let d0_v1 = format!(
            "used_fn(x: int) -> int = x * {p} + {q};\n\n\
             unused_fn(x: int) -> int = x + {r};\n"
        );
        let a1_src = format!(
            "import d0.{{used_fn}};\n\n\
             a1_op(x: int) -> int = used_fn(x) + {r};\n"
        );
        let b1_src = format!(
            "import d0.{{used_fn}};\n\n\
             b1_op(x: int) -> int = used_fn(x + 1) - {r};\n"
        );
        let mid_src = "import a1.{a1_op};\n\
                       import b1.{b1_op};\n\n\
                       mid_join(x: int) -> int = a1_op(x) + b1_op(x);\n"
            .to_owned();
        let a2_src = format!(
            "import mid.{{mid_join}};\n\n\
             a2_op(x: int) -> int = mid_join(x) + {p};\n"
        );
        let b2_src = format!(
            "import mid.{{mid_join}};\n\n\
             b2_op(x: int) -> int = mid_join(x + 2) + {q};\n"
        );
        let main_src = format!(
            "import a2.{{a2_op}};\n\
             import b2.{{b2_op}};\n\n\
             main() -> int = a2_op({r}) + b2_op({p});\n"
        );

        let d0_u1 = UnitSpec {
            name: "d0".to_owned(),
            rel_path: "d0.zed".to_owned(),
            deps: Vec::new(),
            source: d0_v1,
            zedi_exports: vec![
                pure_export("used_fn", "(x: int) -> int"),
                pure_export("unused_fn", "(x: int) -> int"),
            ],
            zedi_private_body: format!("used={p},{q};unused={r}"),
        };
        let a1_u = UnitSpec {
            name: "a1".to_owned(),
            rel_path: "a1.zed".to_owned(),
            deps: vec!["d0".to_owned()],
            source: a1_src,
            zedi_exports: vec![pure_export("a1_op", "(x: int) -> int")],
            zedi_private_body: format!("used_fn(x) + {r}"),
        };
        let b1_u = UnitSpec {
            name: "b1".to_owned(),
            rel_path: "b1.zed".to_owned(),
            deps: vec!["d0".to_owned()],
            source: b1_src,
            zedi_exports: vec![pure_export("b1_op", "(x: int) -> int")],
            zedi_private_body: format!("used_fn(x + 1) - {r}"),
        };
        let mid_u = UnitSpec {
            name: "mid".to_owned(),
            rel_path: "mid.zed".to_owned(),
            deps: vec!["a1".to_owned(), "b1".to_owned()],
            source: mid_src,
            zedi_exports: vec![pure_export("mid_join", "(x: int) -> int")],
            zedi_private_body: "a1_op(x) + b1_op(x)".to_owned(),
        };
        let a2_u = UnitSpec {
            name: "a2".to_owned(),
            rel_path: "a2.zed".to_owned(),
            deps: vec!["mid".to_owned()],
            source: a2_src,
            zedi_exports: vec![pure_export("a2_op", "(x: int) -> int")],
            zedi_private_body: format!("mid_join(x) + {p}"),
        };
        let b2_u = UnitSpec {
            name: "b2".to_owned(),
            rel_path: "b2.zed".to_owned(),
            deps: vec!["mid".to_owned()],
            source: b2_src,
            zedi_exports: vec![pure_export("b2_op", "(x: int) -> int")],
            zedi_private_body: format!("mid_join(x + 2) + {q}"),
        };
        let main_u = UnitSpec {
            name: "main".to_owned(),
            rel_path: "main.zed".to_owned(),
            deps: vec!["a2".to_owned(), "b2".to_owned()],
            source: main_src,
            zedi_exports: vec![pure_export("main", "() -> int")],
            zedi_private_body: format!("a2_op({r}) + b2_op({p})"),
        };

        let delta = rng.range_i64(4, 29);
        let (d0_u2, never_inv, expect_sess_cutoff) = if edit_unused {
            let u2 = UnitSpec {
                name: "d0".to_owned(),
                rel_path: "d0.zed".to_owned(),
                deps: Vec::new(),
                source: format!(
                    "used_fn(x: int) -> int = x * {p} + {q};\n\n\
                     unused_fn(x: int) -> int = x * 3 + {r} + {delta};\n"
                ),
                zedi_exports: vec![
                    pure_export("used_fn", "(x: int) -> int"),
                    pure_export("unused_fn", "(x: int) -> int"),
                ],
                zedi_private_body: format!("used={p},{q};unused_v2={r},{delta}"),
            };
            (
                u2,
                vec![
                    "a1".to_owned(),
                    "a2".to_owned(),
                    "b1".to_owned(),
                    "b2".to_owned(),
                    "main".to_owned(),
                    "mid".to_owned(),
                ],
                true,
            )
        } else {
            let u2 = UnitSpec {
                name: "d0".to_owned(),
                rel_path: "d0.zed".to_owned(),
                deps: Vec::new(),
                source: format!(
                    "used_fn(x: int) -> int = x * {p} + {q} + {delta};\n\n\
                     unused_fn(x: int) -> int = x + {r};\n"
                ),
                zedi_exports: vec![
                    pure_export("used_fn", "(x: int) -> int"),
                    pure_export("unused_fn", "(x: int) -> int"),
                ],
                zedi_private_body: format!("used_v2={p},{q},{delta};unused={r}"),
            };
            (u2, Vec::new(), false)
        };

        cases.push(DiamondFuzzCase {
            tag: format!("w38_cat5_{idx:02}"),
            category: "cat5_stacked_diamond_persym",
            initial_units: vec![
                d0_u1,
                a1_u.clone(),
                b1_u.clone(),
                mid_u.clone(),
                a2_u.clone(),
                b2_u.clone(),
                main_u.clone(),
            ],
            mutated_units: vec![d0_u2, a1_u, b1_u, mid_u, a2_u, b2_u, main_u],
            edited_unit_names: vec!["d0".to_owned()],
            cutoff_expect: CutoffExpectation {
                granularity: CutoffGranularity::PerSymbolQuery,
                expect_zedi_cutoff: true,
                expected_zedi_invalidated: Vec::new(),
                never_invalidated: never_inv,
                expect_session_cutoff: expect_sess_cutoff,
            },
            cache_perturbation: CachePerturbation::WarmNormal,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    cases
}

/// Category 6: 20 adversarial `$ZED_CACHE_DIR` disk-cache stress cases over
/// mutated diamond graphs exercising tight LRU eviction, on-disk `.zedi` bit-flip
/// corruption fail-closed recovery, and `--no-cache` bypass equivalence.
pub fn generate_cat6_cache_adversarial(rng: &mut SeedRng) -> Vec<DiamondFuzzCase> {
    let mut cases = Vec::with_capacity(20);
    for idx in 0..20usize {
        let a = rng.range_i64(2, 17);
        let b = rng.range_i64(3, 23);
        let c = rng.range_i64(1, 13);
        let bump = rng.range_i64(2, 19);

        let perturbation = match idx % 3 {
            0 => CachePerturbation::CorruptOnDisk,
            1 => CachePerturbation::TightLruEvict,
            _ => CachePerturbation::NoCacheBypass,
        };

        let leaf_v1 = format!("leaf_fn(x: int) -> int = x * {a} + {b};\n");
        let leaf_v2 = format!("leaf_fn(x: int) -> int = x * {a} + {b} + {bump};\n");
        let l_src = format!(
            "import leaf.{{leaf_fn}};\n\n\
             l_wrap(x: int) -> int = leaf_fn(x) + {c};\n"
        );
        let r_src = format!(
            "import leaf.{{leaf_fn}};\n\n\
             r_wrap(x: int) -> int = leaf_fn(x + 2) * 2 - {c};\n"
        );
        let main_src = format!(
            "import l.{{l_wrap}};\n\
             import r.{{r_wrap}};\n\n\
             main() -> int = l_wrap({a}) + r_wrap({b});\n"
        );

        let leaf_u1 = UnitSpec {
            name: "leaf".to_owned(),
            rel_path: "leaf.zed".to_owned(),
            deps: Vec::new(),
            source: leaf_v1,
            zedi_exports: vec![pure_export("leaf_fn", "(x: int) -> int")],
            zedi_private_body: format!("x * {a} + {b}"),
        };
        let leaf_u2 = UnitSpec {
            name: "leaf".to_owned(),
            rel_path: "leaf.zed".to_owned(),
            deps: Vec::new(),
            source: leaf_v2,
            zedi_exports: vec![pure_export("leaf_fn", "(x: int) -> int")],
            zedi_private_body: format!("x * {a} + {b} + {bump}"),
        };
        let l_u = UnitSpec {
            name: "l".to_owned(),
            rel_path: "l.zed".to_owned(),
            deps: vec!["leaf".to_owned()],
            source: l_src,
            zedi_exports: vec![pure_export("l_wrap", "(x: int) -> int")],
            zedi_private_body: format!("leaf_fn(x) + {c}"),
        };
        let r_u = UnitSpec {
            name: "r".to_owned(),
            rel_path: "r.zed".to_owned(),
            deps: vec!["leaf".to_owned()],
            source: r_src,
            zedi_exports: vec![pure_export("r_wrap", "(x: int) -> int")],
            zedi_private_body: format!("leaf_fn(x + 2) * 2 - {c}"),
        };
        let main_u = UnitSpec {
            name: "main".to_owned(),
            rel_path: "main.zed".to_owned(),
            deps: vec!["l".to_owned(), "r".to_owned()],
            source: main_src,
            zedi_exports: vec![pure_export("main", "() -> int")],
            zedi_private_body: format!("l_wrap({a}) + r_wrap({b})"),
        };

        cases.push(DiamondFuzzCase {
            tag: format!("w38_cat6_{idx:02}"),
            category: "cat6_cache_adversarial",
            initial_units: vec![leaf_u1, l_u.clone(), r_u.clone(), main_u.clone()],
            mutated_units: vec![leaf_u2, l_u, r_u, main_u],
            edited_unit_names: vec!["leaf".to_owned()],
            cutoff_expect: CutoffExpectation {
                granularity: CutoffGranularity::InterfaceOnly,
                expect_zedi_cutoff: true,
                expected_zedi_invalidated: Vec::new(),
                never_invalidated: vec!["l".to_owned(), "main".to_owned(), "r".to_owned()],
                expect_session_cutoff: true,
            },
            cache_perturbation: perturbation,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    cases
}
