//! Category 3 (constant & `#atom` edits) and Category 4 (multi-hop re-export chains
//! & aliased/selective imports) generators over diamond import DAGs.

use zed_driver::CutoffGranularity;

use super::prng::{
    CachePerturbation, CutoffExpectation, DiamondFuzzCase, SeedRng, UnitSpec, pure_export,
};

/// Category 3: 20 constant & `#atom` mutation cases across a diamond graph
/// (`defs -> {left, right} -> main`, plus isolated `island`).
///
/// Mutates exported constant values (`BASE_K`), `#atom` union variants (`#ok | #warn`
/// -> `#ok | #warn | #halt`), and downstream `match` arms.
pub fn generate_cat3_const_atom_edits(rng: &mut SeedRng) -> Vec<DiamondFuzzCase> {
    let mut cases = Vec::with_capacity(20);
    for idx in 0..20usize {
        let c1 = rng.range_i64(3, 41);
        let c2 = rng.range_i64(42, 97);
        let thresh = rng.range_i64(5, 25);
        let island_k = rng.range_i64(1, 30);
        let atom_edit = idx % 2 == 1;

        let island = UnitSpec {
            name: "island".to_owned(),
            rel_path: "island.zed".to_owned(),
            deps: Vec::new(),
            source: format!("ISLAND_C = {island_k};\n"),
            zedi_exports: vec![pure_export("ISLAND_C", "const:int")],
            zedi_private_body: format!("{island_k}"),
        };

        let defs_v1 = format!(
            "BASE_K = {c1};\n\n\
             classify(x: int) -> #ok | #warn = if x >= {thresh} {{ #ok }} else {{ #warn }};\n"
        );
        let left_v1 = "import defs.{BASE_K, classify};\n\n\
             l_tag(v: int) -> int = match classify(v) { #ok -> BASE_K + v, #warn -> BASE_K - 1 };\n"
            .to_owned();
        let right_v1 = "import defs.{BASE_K, classify};\n\n\
             r_tag(v: int) -> int = match classify(v + 3) { #ok -> BASE_K * 2, #warn -> BASE_K };\n"
            .to_owned();
        let main_v1 = format!(
            "import left.{{l_tag}};\n\
             import right.{{r_tag}};\n\
             import island.{{ISLAND_C}};\n\n\
             main() -> int = l_tag({thresh}) + r_tag({c1}) + ISLAND_C;\n"
        );

        let defs_u1 = UnitSpec {
            name: "defs".to_owned(),
            rel_path: "defs.zed".to_owned(),
            deps: Vec::new(),
            source: defs_v1,
            zedi_exports: vec![
                pure_export("BASE_K", &format!("const:int={c1}")),
                pure_export("classify", "(x: int) -> #ok | #warn"),
            ],
            zedi_private_body: format!("thresh={thresh}"),
        };
        let left_u1 = UnitSpec {
            name: "left".to_owned(),
            rel_path: "left.zed".to_owned(),
            deps: vec!["defs".to_owned()],
            source: left_v1,
            zedi_exports: vec![pure_export("l_tag", "(v: int) -> int")],
            zedi_private_body: "match classify(v)".to_owned(),
        };
        let right_u1 = UnitSpec {
            name: "right".to_owned(),
            rel_path: "right.zed".to_owned(),
            deps: vec!["defs".to_owned()],
            source: right_v1,
            zedi_exports: vec![pure_export("r_tag", "(v: int) -> int")],
            zedi_private_body: "match classify(v + 3)".to_owned(),
        };
        let main_u1 = UnitSpec {
            name: "main".to_owned(),
            rel_path: "main.zed".to_owned(),
            deps: vec!["left".to_owned(), "right".to_owned(), "island".to_owned()],
            source: main_v1,
            zedi_exports: vec![pure_export("main", "() -> int")],
            zedi_private_body: format!("l_tag({thresh}) + r_tag({c1}) + ISLAND_C"),
        };

        if atom_edit {
            // Add `#halt` atom variant to `defs.classify` and update `left` and `right` matches.
            let defs_u2 = UnitSpec {
                name: "defs".to_owned(),
                rel_path: "defs.zed".to_owned(),
                deps: Vec::new(),
                source: format!(
                    "BASE_K = {c2};\n\n\
                     classify(x: int) -> #ok | #warn | #halt = \
                     if x < 0 {{ #halt }} else if x >= {thresh} {{ #ok }} else {{ #warn }};\n"
                ),
                zedi_exports: vec![
                    pure_export("BASE_K", &format!("const:int={c2}")),
                    pure_export("classify", "(x: int) -> #ok | #warn | #halt"),
                ],
                zedi_private_body: format!("thresh={thresh},c2={c2}"),
            };
            let left_u2 = UnitSpec {
                name: "left".to_owned(),
                rel_path: "left.zed".to_owned(),
                deps: vec!["defs".to_owned()],
                source: "import defs.{BASE_K, classify};\n\n\
                         l_tag(v: int) -> int = match classify(v) { \
                         #ok -> BASE_K + v, #warn -> BASE_K - 1, #halt -> 0 };\n"
                    .to_owned(),
                zedi_exports: vec![pure_export("l_tag", "(v: int) -> int")],
                zedi_private_body: "match classify(v) with #halt".to_owned(),
            };
            let right_u2 = UnitSpec {
                name: "right".to_owned(),
                rel_path: "right.zed".to_owned(),
                deps: vec!["defs".to_owned()],
                source: "import defs.{BASE_K, classify};\n\n\
                         r_tag(v: int) -> int = match classify(v + 3) { \
                         #ok -> BASE_K * 2, #warn -> BASE_K, #halt -> -1 };\n"
                    .to_owned(),
                zedi_exports: vec![pure_export("r_tag", "(v: int) -> int")],
                zedi_private_body: "match classify(v + 3) with #halt".to_owned(),
            };
            cases.push(DiamondFuzzCase {
                tag: format!("w38_cat3_{idx:02}"),
                category: "cat3_const_atom_edits",
                initial_units: vec![defs_u1, left_u1, right_u1, island.clone(), main_u1.clone()],
                mutated_units: vec![defs_u2, left_u2, right_u2, island, main_u1],
                edited_unit_names: vec!["defs".to_owned()],
                cutoff_expect: CutoffExpectation {
                    granularity: CutoffGranularity::ExportAddress,
                    expect_zedi_cutoff: false,
                    expected_zedi_invalidated: vec![
                        "left".to_owned(),
                        "main".to_owned(),
                        "right".to_owned(),
                    ],
                    never_invalidated: vec!["island".to_owned()],
                    expect_session_cutoff: false,
                },
                cache_perturbation: CachePerturbation::WarmNormal,
                audit_elf_deep: idx % 5 == 0,
            });
        } else {
            // Pure constant value edit `BASE_K: c1 -> c2` propagates through diamond.
            let defs_u2 = UnitSpec {
                name: "defs".to_owned(),
                rel_path: "defs.zed".to_owned(),
                deps: Vec::new(),
                source: format!(
                    "BASE_K = {c2};\n\n\
                     classify(x: int) -> #ok | #warn = if x >= {thresh} {{ #ok }} else {{ #warn }};\n"
                ),
                zedi_exports: vec![
                    pure_export("BASE_K", &format!("const:int={c2}")),
                    pure_export("classify", "(x: int) -> #ok | #warn"),
                ],
                zedi_private_body: format!("thresh={thresh},c2={c2}"),
            };
            cases.push(DiamondFuzzCase {
                tag: format!("w38_cat3_{idx:02}"),
                category: "cat3_const_atom_edits",
                initial_units: vec![
                    defs_u1,
                    left_u1.clone(),
                    right_u1.clone(),
                    island.clone(),
                    main_u1.clone(),
                ],
                mutated_units: vec![defs_u2, left_u1, right_u1, island, main_u1],
                edited_unit_names: vec!["defs".to_owned()],
                cutoff_expect: CutoffExpectation {
                    granularity: CutoffGranularity::ExportAddress,
                    expect_zedi_cutoff: false,
                    expected_zedi_invalidated: vec![
                        "left".to_owned(),
                        "main".to_owned(),
                        "right".to_owned(),
                    ],
                    never_invalidated: vec!["island".to_owned()],
                    expect_session_cutoff: false,
                },
                cache_perturbation: CachePerturbation::WarmNormal,
                audit_elf_deep: idx % 5 == 0,
            });
        }
    }
    cases
}

/// Category 4: 20 multi-hop re-export chains & aliased/selective imports
/// (`core -> {re_l, re_r} -> facade -> main`, plus isolated `island`).
///
/// Half mutate a re-export wrapper's private implementation (cutting off at `facade`
/// under `InterfaceOnly`), half mutate `core` constants/functions flowing through
/// aliased `import core as c;` re-exports.
pub fn generate_cat4_reexport_chains(rng: &mut SeedRng) -> Vec<DiamondFuzzCase> {
    let mut cases = Vec::with_capacity(20);
    for idx in 0..20usize {
        let m1 = rng.range_i64(2, 11);
        let m2 = rng.range_i64(3, 19);
        let bias = rng.range_i64(1, 25);
        let edit_reexport_body = idx % 2 == 0;

        let core_v1 = format!(
            "CORE_BIAS = {bias};\n\n\
             core_mul(x: int) -> int = x * {m1} + CORE_BIAS;\n"
        );
        let re_l_v1 = format!(
            "import core as c;\n\n\
             RE_L_K = c.CORE_BIAS;\n\n\
             re_l_fn(x: int) -> int = c.core_mul(x) + {m2};\n"
        );
        let re_r_v1 = format!(
            "import core.{{CORE_BIAS, core_mul}};\n\n\
             RE_R_K = CORE_BIAS;\n\n\
             re_r_fn(x: int) -> int = core_mul(x + 1) - {m1};\n"
        );
        let facade_v1 = "import re_l.{RE_L_K, re_l_fn};\n\
                         import re_r.{RE_R_K, re_r_fn};\n\n\
                         facade_sum(x: int) -> int = re_l_fn(x) + re_r_fn(x) + RE_L_K + RE_R_K;\n"
            .to_owned();
        let main_v1 = format!(
            "import facade.{{facade_sum}};\n\n\
             main() -> int = facade_sum({m2});\n"
        );

        let core_u1 = UnitSpec {
            name: "core".to_owned(),
            rel_path: "core.zed".to_owned(),
            deps: Vec::new(),
            source: core_v1,
            zedi_exports: vec![
                pure_export("CORE_BIAS", &format!("const:int={bias}")),
                pure_export("core_mul", "(x: int) -> int"),
            ],
            zedi_private_body: format!("x * {m1} + {bias}"),
        };
        let re_l_u1 = UnitSpec {
            name: "re_l".to_owned(),
            rel_path: "re_l.zed".to_owned(),
            deps: vec!["core".to_owned()],
            source: re_l_v1,
            zedi_exports: vec![
                pure_export("RE_L_K", "const:int"),
                pure_export("re_l_fn", "(x: int) -> int"),
            ],
            zedi_private_body: format!("c.core_mul(x) + {m2}"),
        };
        let re_r_u1 = UnitSpec {
            name: "re_r".to_owned(),
            rel_path: "re_r.zed".to_owned(),
            deps: vec!["core".to_owned()],
            source: re_r_v1,
            zedi_exports: vec![
                pure_export("RE_R_K", "const:int"),
                pure_export("re_r_fn", "(x: int) -> int"),
            ],
            zedi_private_body: format!("core_mul(x + 1) - {m1}"),
        };
        let facade_u1 = UnitSpec {
            name: "facade".to_owned(),
            rel_path: "facade.zed".to_owned(),
            deps: vec!["re_l".to_owned(), "re_r".to_owned()],
            source: facade_v1,
            zedi_exports: vec![pure_export("facade_sum", "(x: int) -> int")],
            zedi_private_body: "re_l_fn(x) + re_r_fn(x) + RE_L_K + RE_R_K".to_owned(),
        };
        let main_u1 = UnitSpec {
            name: "main".to_owned(),
            rel_path: "main.zed".to_owned(),
            deps: vec!["facade".to_owned()],
            source: main_v1,
            zedi_exports: vec![pure_export("main", "() -> int")],
            zedi_private_body: format!("facade_sum({m2})"),
        };

        if edit_reexport_body {
            // Body-only edit inside `re_l`: interface hash unchanged, cuts off before `facade` & `main`.
            let bump = rng.range_i64(2, 14);
            let re_l_u2 = UnitSpec {
                name: "re_l".to_owned(),
                rel_path: "re_l.zed".to_owned(),
                deps: vec!["core".to_owned()],
                source: format!(
                    "import core as c;\n\n\
                     RE_L_K = c.CORE_BIAS;\n\n\
                     re_l_fn(x: int) -> int = c.core_mul(x) + {m2} + {bump};\n"
                ),
                zedi_exports: vec![
                    pure_export("RE_L_K", "const:int"),
                    pure_export("re_l_fn", "(x: int) -> int"),
                ],
                zedi_private_body: format!("c.core_mul(x) + {m2} + {bump}"),
            };
            cases.push(DiamondFuzzCase {
                tag: format!("w38_cat4_{idx:02}"),
                category: "cat4_reexport_chains",
                initial_units: vec![
                    core_u1.clone(),
                    re_l_u1,
                    re_r_u1.clone(),
                    facade_u1.clone(),
                    main_u1.clone(),
                ],
                mutated_units: vec![core_u1, re_l_u2, re_r_u1, facade_u1, main_u1],
                edited_unit_names: vec!["re_l".to_owned()],
                cutoff_expect: CutoffExpectation {
                    granularity: CutoffGranularity::InterfaceOnly,
                    expect_zedi_cutoff: true,
                    expected_zedi_invalidated: Vec::new(),
                    never_invalidated: vec![
                        "core".to_owned(),
                        "facade".to_owned(),
                        "main".to_owned(),
                        "re_r".to_owned(),
                    ],
                    expect_session_cutoff: true,
                },
                cache_perturbation: CachePerturbation::WarmNormal,
                audit_elf_deep: idx % 5 == 0,
            });
        } else {
            // Mutate `core.CORE_BIAS` -> invalidates `re_l`, `re_r`, `facade`, `main`.
            let bias2 = bias + rng.range_i64(3, 19);
            let core_u2 = UnitSpec {
                name: "core".to_owned(),
                rel_path: "core.zed".to_owned(),
                deps: Vec::new(),
                source: format!(
                    "CORE_BIAS = {bias2};\n\n\
                     core_mul(x: int) -> int = x * {m1} + CORE_BIAS;\n"
                ),
                zedi_exports: vec![
                    pure_export("CORE_BIAS", &format!("const:int={bias2}")),
                    pure_export("core_mul", "(x: int) -> int"),
                ],
                zedi_private_body: format!("x * {m1} + {bias2}"),
            };
            cases.push(DiamondFuzzCase {
                tag: format!("w38_cat4_{idx:02}"),
                category: "cat4_reexport_chains",
                initial_units: vec![
                    core_u1,
                    re_l_u1.clone(),
                    re_r_u1.clone(),
                    facade_u1.clone(),
                    main_u1.clone(),
                ],
                mutated_units: vec![core_u2, re_l_u1, re_r_u1, facade_u1, main_u1],
                edited_unit_names: vec!["core".to_owned()],
                cutoff_expect: CutoffExpectation {
                    granularity: CutoffGranularity::ExportAddress,
                    expect_zedi_cutoff: false,
                    expected_zedi_invalidated: vec![
                        "facade".to_owned(),
                        "main".to_owned(),
                        "re_l".to_owned(),
                        "re_r".to_owned(),
                    ],
                    never_invalidated: Vec::new(),
                    expect_session_cutoff: false,
                },
                cache_perturbation: CachePerturbation::WarmNormal,
                audit_elf_deep: idx % 5 == 0,
            });
        }
    }
    cases
}
