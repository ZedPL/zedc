//! Category 1 (body-only edits) and Category 2 (public signature edits)
//! generators over multi-module diamond import DAGs (`base -> left, right -> main`
//! plus isolated sibling `island`).

use zed_driver::CutoffGranularity;

use super::prng::{
    CachePerturbation, CutoffExpectation, DiamondFuzzCase, SeedRng, UnitSpec, pure_export,
};

fn build_island_unit(k: i64) -> UnitSpec {
    let source = format!("island_val(x: int) -> int = x + {k};\n");
    UnitSpec {
        name: "island".to_owned(),
        rel_path: "island.zed".to_owned(),
        deps: Vec::new(),
        source,
        zedi_exports: vec![pure_export("island_val", "(x: int) -> int")],
        zedi_private_body: format!("x + {k}"),
    }
}

/// Category 1: 20 body-only edits on diamond leaf `base` (comments, whitespace,
/// alpha-renamed params, unreferenced local helpers, and private body expressions).
///
/// Half test pure alpha/comment/local-helper cutoffs (both `ExportAddress` and
/// `ZediWorkspaceCutoff` cut off with 0 downstream invalidations); half test
/// semantic private-body mutations (`InterfaceOnly` and `ZediWorkspaceCutoff` cut off
/// while cold-vs-warm outputs match bit-for-bit on the new semantics).
pub fn generate_cat1_body_only_edits(rng: &mut SeedRng) -> Vec<DiamondFuzzCase> {
    let mut cases = Vec::with_capacity(20);
    for idx in 0..20usize {
        let a = rng.range_i64(2, 19);
        let b = rng.range_i64(3, 29);
        let c = rng.range_i64(1, 17);
        let d = rng.range_i64(5, 31);
        let island_k = rng.range_i64(10, 99);
        let pure_alpha_mode = idx % 2 == 0;

        let base_v1 = format!(
            "local helper(v: int) -> int = v + {a};\n\n\
             calc(x: int, y: int) -> int = helper(x) + y * {b};\n"
        );
        let left_src = format!(
            "import base.{{calc}};\n\n\
             left_op(n: int) -> int = calc(n, {c}) + {a};\n"
        );
        let right_src = format!(
            "import base.{{calc}};\n\n\
             right_op(n: int) -> int = calc(n + 1, {d}) - {c};\n"
        );
        let main_src = format!(
            "import left.{{left_op}};\n\
             import right.{{right_op}};\n\
             import island.{{island_val}};\n\n\
             main() -> int = left_op({a}) + right_op({b}) + island_val({c});\n"
        );

        let (base_v2, zedi_sig_v2, zedi_body_v2, granularity, expect_sess_cutoff) =
            if pure_alpha_mode {
                let extra = rng.range_i64(1, 11);
                let src = format!(
                    "// wave38 body-comment edit {idx}\n\
                     local _unused_aux(z: int) -> int = z * {extra};\n\n\
                     local helper(w: int) -> int = w + {a};\n\n\
                     calc(x: int, y: int) -> int = helper(x) + y * {b};\n"
                );
                (
                    src,
                    "(x: int, y: int) -> int",
                    format!("helper(x) + y * {b} // aux={extra}"),
                    CutoffGranularity::InterfaceOnly,
                    true,
                )
            } else {
                let delta = rng.range_i64(2, 15);
                let src = format!(
                    "local helper(v: int) -> int = v * 2 + {a} + {delta};\n\n\
                     calc(x: int, y: int) -> int = helper(x) + y * {b} + {delta};\n"
                );
                (
                    src,
                    "(x: int, y: int) -> int",
                    format!("helper(x) + y * {b} + {delta}"),
                    CutoffGranularity::InterfaceOnly,
                    true,
                )
            };

        let island = build_island_unit(island_k);
        let base_u1 = UnitSpec {
            name: "base".to_owned(),
            rel_path: "base.zed".to_owned(),
            deps: Vec::new(),
            source: base_v1,
            zedi_exports: vec![pure_export("calc", "(x: int, y: int) -> int")],
            zedi_private_body: format!("helper(x) + y * {b}"),
        };
        let base_u2 = UnitSpec {
            name: "base".to_owned(),
            rel_path: "base.zed".to_owned(),
            deps: Vec::new(),
            source: base_v2,
            zedi_exports: vec![pure_export("calc", zedi_sig_v2)],
            zedi_private_body: zedi_body_v2,
        };
        let left_u = UnitSpec {
            name: "left".to_owned(),
            rel_path: "left.zed".to_owned(),
            deps: vec!["base".to_owned()],
            source: left_src,
            zedi_exports: vec![pure_export("left_op", "(n: int) -> int")],
            zedi_private_body: format!("calc(n, {c}) + {a}"),
        };
        let right_u = UnitSpec {
            name: "right".to_owned(),
            rel_path: "right.zed".to_owned(),
            deps: vec!["base".to_owned()],
            source: right_src,
            zedi_exports: vec![pure_export("right_op", "(n: int) -> int")],
            zedi_private_body: format!("calc(n + 1, {d}) - {c}"),
        };
        let main_u = UnitSpec {
            name: "main".to_owned(),
            rel_path: "main.zed".to_owned(),
            deps: vec!["left".to_owned(), "right".to_owned(), "island".to_owned()],
            source: main_src,
            zedi_exports: vec![pure_export("main", "() -> int")],
            zedi_private_body: format!("left_op({a}) + right_op({b}) + island_val({c})"),
        };

        cases.push(DiamondFuzzCase {
            tag: format!("w38_cat1_{idx:02}"),
            category: "cat1_body_only_cutoff",
            initial_units: vec![
                base_u1,
                left_u.clone(),
                right_u.clone(),
                island.clone(),
                main_u.clone(),
            ],
            mutated_units: vec![base_u2, left_u, right_u, island, main_u],
            edited_unit_names: vec!["base".to_owned()],
            cutoff_expect: CutoffExpectation {
                granularity,
                expect_zedi_cutoff: true,
                expected_zedi_invalidated: Vec::new(),
                never_invalidated: vec![
                    "island".to_owned(),
                    "left".to_owned(),
                    "right".to_owned(),
                    "main".to_owned(),
                ],
                expect_session_cutoff: expect_sess_cutoff,
            },
            cache_perturbation: CachePerturbation::WarmNormal,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    cases
}

/// Category 2: 20 public signature edits on either the diamond root `base`
/// (invalidating `left`, `right`, `main`, NEVER `island`) or the mid-tier `left`
/// (invalidating ONLY `main`, NEVER sibling `right` or `island`).
pub fn generate_cat2_signature_edits(rng: &mut SeedRng) -> Vec<DiamondFuzzCase> {
    let mut cases = Vec::with_capacity(20);
    for idx in 0..20usize {
        let k1 = rng.range_i64(2, 17);
        let k2 = rng.range_i64(3, 23);
        let k3 = rng.range_i64(1, 13);
        let island_k = rng.range_i64(7, 50);
        let edit_base = idx % 2 == 0;
        let island = build_island_unit(island_k);

        let base_v1 = format!("score(x: int) -> int = x * {k1} + {k2};\n");
        let left_v1 = format!(
            "import base.{{score}};\n\n\
             l_eval(v: int) -> int = score(v) + {k3};\n"
        );
        let right_v1 = format!(
            "import base.{{score}};\n\n\
             r_eval(v: int) -> int = score(v + 2) - {k3};\n"
        );
        let main_v1 = format!(
            "import left.{{l_eval}};\n\
             import right.{{r_eval}};\n\
             import island.{{island_val}};\n\n\
             main() -> int = l_eval({k1}) + r_eval({k2}) + island_val({k3});\n"
        );

        let base_u1 = UnitSpec {
            name: "base".to_owned(),
            rel_path: "base.zed".to_owned(),
            deps: Vec::new(),
            source: base_v1,
            zedi_exports: vec![pure_export("score", "(x: int) -> int")],
            zedi_private_body: format!("x * {k1} + {k2}"),
        };
        let left_u1 = UnitSpec {
            name: "left".to_owned(),
            rel_path: "left.zed".to_owned(),
            deps: vec!["base".to_owned()],
            source: left_v1,
            zedi_exports: vec![pure_export("l_eval", "(v: int) -> int")],
            zedi_private_body: format!("score(v) + {k3}"),
        };
        let right_u1 = UnitSpec {
            name: "right".to_owned(),
            rel_path: "right.zed".to_owned(),
            deps: vec!["base".to_owned()],
            source: right_v1,
            zedi_exports: vec![pure_export("r_eval", "(v: int) -> int")],
            zedi_private_body: format!("score(v + 2) - {k3}"),
        };
        let main_u1 = UnitSpec {
            name: "main".to_owned(),
            rel_path: "main.zed".to_owned(),
            deps: vec!["left".to_owned(), "right".to_owned(), "island".to_owned()],
            source: main_v1,
            zedi_exports: vec![pure_export("main", "() -> int")],
            zedi_private_body: format!("l_eval({k1}) + r_eval({k2}) + island_val({k3})"),
        };

        if edit_base {
            // Change `base.score` arity from 1 param to 2 params and update callers.
            let base_u2 = UnitSpec {
                name: "base".to_owned(),
                rel_path: "base.zed".to_owned(),
                deps: Vec::new(),
                source: format!("score(x: int, w: int) -> int = x * {k1} + w + {k2};\n"),
                zedi_exports: vec![pure_export("score", "(x: int, w: int) -> int")],
                zedi_private_body: format!("x * {k1} + w + {k2}"),
            };
            let left_u2 = UnitSpec {
                name: "left".to_owned(),
                rel_path: "left.zed".to_owned(),
                deps: vec!["base".to_owned()],
                source: format!(
                    "import base.{{score}};\n\n\
                     l_eval(v: int) -> int = score(v, {k3}) + {k3};\n"
                ),
                zedi_exports: vec![pure_export("l_eval", "(v: int) -> int")],
                zedi_private_body: format!("score(v, {k3}) + {k3}"),
            };
            let right_u2 = UnitSpec {
                name: "right".to_owned(),
                rel_path: "right.zed".to_owned(),
                deps: vec!["base".to_owned()],
                source: format!(
                    "import base.{{score}};\n\n\
                     r_eval(v: int) -> int = score(v + 2, {k1}) - {k3};\n"
                ),
                zedi_exports: vec![pure_export("r_eval", "(v: int) -> int")],
                zedi_private_body: format!("score(v + 2, {k1}) - {k3}"),
            };
            cases.push(DiamondFuzzCase {
                tag: format!("w38_cat2_{idx:02}"),
                category: "cat2_signature_edits",
                initial_units: vec![base_u1, left_u1, right_u1, island.clone(), main_u1.clone()],
                mutated_units: vec![base_u2, left_u2, right_u2, island, main_u1],
                edited_unit_names: vec!["base".to_owned()],
                cutoff_expect: CutoffExpectation {
                    granularity: CutoffGranularity::InterfaceOnly,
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
            // Change `left.l_eval` return type from `int` to `bool` and update `main`.
            // Sibling `right` and `island` must NEVER be invalidated!
            let left_u2 = UnitSpec {
                name: "left".to_owned(),
                rel_path: "left.zed".to_owned(),
                deps: vec!["base".to_owned()],
                source: format!(
                    "import base.{{score}};\n\n\
                     l_eval(v: int) -> bool = score(v) + {k3} > 0;\n"
                ),
                zedi_exports: vec![pure_export("l_eval", "(v: int) -> bool")],
                zedi_private_body: format!("score(v) + {k3} > 0"),
            };
            let main_u2 = UnitSpec {
                name: "main".to_owned(),
                rel_path: "main.zed".to_owned(),
                deps: vec!["left".to_owned(), "right".to_owned(), "island".to_owned()],
                source: format!(
                    "import left.{{l_eval}};\n\
                     import right.{{r_eval}};\n\
                     import island.{{island_val}};\n\n\
                     main() -> int = if l_eval({k1}) {{ 10 }} else {{ 0 }} \
                     + r_eval({k2}) + island_val({k3});\n"
                ),
                zedi_exports: vec![pure_export("main", "() -> int")],
                zedi_private_body: format!("if l_eval({k1}) + r_eval({k2}) + island_val({k3})"),
            };
            cases.push(DiamondFuzzCase {
                tag: format!("w38_cat2_{idx:02}"),
                category: "cat2_signature_edits",
                initial_units: vec![
                    base_u1.clone(),
                    left_u1,
                    right_u1.clone(),
                    island.clone(),
                    main_u1,
                ],
                mutated_units: vec![base_u1, left_u2, right_u1, island, main_u2],
                edited_unit_names: vec!["left".to_owned()],
                cutoff_expect: CutoffExpectation {
                    granularity: CutoffGranularity::InterfaceOnly,
                    expect_zedi_cutoff: false,
                    expected_zedi_invalidated: vec!["main".to_owned()],
                    never_invalidated: vec![
                        "base".to_owned(),
                        "island".to_owned(),
                        "right".to_owned(),
                    ],
                    expect_session_cutoff: false,
                },
                cache_perturbation: CachePerturbation::WarmNormal,
                audit_elf_deep: idx % 5 == 0,
            });
        }
    }
    cases
}
