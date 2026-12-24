//! Unit tests and negative controls for [`super::run`] (`zedc cover --workspace`).

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use super::run;
use crate::cover_and_ports::CoverArgs;

fn tmp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!("zed_ws_cov_{tag}_{nanos}"));
    fs::create_dir_all(&dir).expect("mkdir");
    dir
}

#[test]
fn workspace_cover_enforces_anti_shadow_and_unimported_prod_gates() {
    let dir = tmp_dir("gates");
    fs::write(
        dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .unwrap();
    fs::write(
        dir.join("math.zed"),
        "abs_i(x: int) -> int = if x < 0 then -x else x;\n",
    )
    .unwrap();
    fs::write(
        dir.join("untested.zed"),
        "dead_fn(x: int) -> int = x + 1;\n",
    )
    .unwrap();
    fs::write(
        dir.join("shadow_test.zed"),
        "local_dup(x: int) -> int = x * 2;\ntest_shadow() -> bool = local_dup(3) == 6;\n",
    )
    .unwrap();

    // 1. Shadow test rejected by Anti-Shadow Gate
    let err_shadow = run(CoverArgs {
        file: dir.clone(),
        workspace: true,
        dot_assign: true,
        json: true,
        jobs: Some(1),
        ..CoverArgs::default()
    })
    .unwrap_err();
    assert!(err_shadow.to_string().contains("Anti-Shadow Gate"));

    // 2. Replace shadow test with a real importing test covering both arms of abs_i
    fs::remove_file(dir.join("shadow_test.zed")).unwrap();
    fs::write(
        dir.join("math_test.zed"),
        "import math.{abs_i};\ntest_abs() -> bool = abs_i(-3) == 3 && abs_i(4) == 4;\n",
    )
    .unwrap();
    // Fails --min-pct 95 because `untested.zed` is unimported (0%)
    let err_min = run(CoverArgs {
        file: dir.clone(),
        workspace: true,
        dot_assign: true,
        json: false,
        min_pct: Some(95.0),
        jobs: Some(2),
        ..CoverArgs::default()
    })
    .unwrap_err();
    assert!(err_min.to_string().contains("untested.zed"));

    // 3. Excluding untested.zed passes 100% >= 95%
    let ok = run(CoverArgs {
        file: dir.clone(),
        workspace: true,
        dot_assign: true,
        json: true,
        min_pct: Some(95.0),
        exclude: vec!["untested.zed".to_owned()],
        jobs: Some(2),
        ..CoverArgs::default()
    })
    .unwrap();
    assert!(ok.contains("\"schema\":\"zedc.cover.workspace.v1\""));
    assert!(ok.contains("\"below_min_count\":0"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn workspace_cover_unions_sites_across_test_files_with_distinct_unit_ids() {
    use super::canonicalize_site_func;
    assert_eq!(canonicalize_site_func("__zed_u11_pub_abs_i"), "abs_i");
    assert_eq!(canonicalize_site_func("__zed_u4_loc_helper"), "helper");
    assert_eq!(canonicalize_site_func("__zed_u0_raw"), "raw");
    assert_eq!(canonicalize_site_func("__zed_u_bad"), "__zed_u_bad");
    assert_eq!(canonicalize_site_func("plain_fn"), "plain_fn");

    let dir = tmp_dir("union_uids");
    fs::write(
        dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .unwrap();
    fs::write(dir.join("helper.zed"), "id_i(x: int) -> int = x;\n").unwrap();
    fs::write(
        dir.join("math.zed"),
        "abs_i(x: int) -> int = if x < 0 then -x else x;\n",
    )
    .unwrap();
    // Test 1 imports only `math` -> `math` gets unit id 0, covers negative arm.
    fs::write(
        dir.join("neg_test.zed"),
        "import math.{abs_i};\ntest_neg() -> bool = abs_i(-5) == 5;\n",
    )
    .unwrap();
    // Test 2 imports `helper` then `math` -> `math` gets unit id 1, covers non-negative arm.
    fs::write(
        dir.join("pos_test.zed"),
        "import helper.{id_i};\nimport math.{abs_i};\ntest_pos() -> bool = abs_i(id_i(4)) == 4;\n",
    )
    .unwrap();

    let out = run(CoverArgs {
        file: dir.clone(),
        workspace: true,
        dot_assign: true,
        json: true,
        min_pct: Some(100.0),
        jobs: Some(2),
        ..CoverArgs::default()
    })
    .expect("two test files with different unit IDs must union to 100%");
    assert!(out.contains("\"below_min_count\":0"));
    assert!(out.contains("\"imported_func_pct\":100.0"));
    assert!(out.contains("\"imported_branch_pct\":100.0"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn workspace_cover_dedups_local_methods_and_preserves_subdir_vs_whole_package_invariance() {
    use super::{
        SiteKey, TestRunOutcome, canonicalize_site_func, merge_outcome, merge_stream_acc,
        new_stream_acc,
    };
    use crate::cover_and_ports::probes::Site;

    // Canonicalize Receiver.method segments, prelude prefixes, and overload shims cleanly.
    assert_eq!(
        canonicalize_site_func("__zed_u1_pub_Boxed.__zed_u1_loc_classify"),
        "Boxed.classify"
    );
    assert_eq!(
        canonicalize_site_func("Utf8String.__zed_u7_loc_trim_ascii"),
        "Utf8String.trim_ascii"
    );
    assert_eq!(
        canonicalize_site_func("__zed_prel_Point.__zed_u3_loc_norm"),
        "Point.norm"
    );
    assert_eq!(canonicalize_site_func("__zed_ov2_format"), "format");

    // Commutative/associative merge invariance even if two runs differ in salted/mangled `func`.
    let prod = PathBuf::from("/virtual/mod_a.zed");
    let mk = |func: &str, hits: usize| TestRunOutcome {
        test_rel: "t.zed".to_owned(),
        err: None,
        is_zir_lowered: false,
        prod_sites_hit: usize::from(hits > 0),
        prod_sites: vec![(
            prod.clone(),
            Site {
                func: func.to_owned(),
                file: "/virtual/mod_a.zed".to_owned(),
                kind: "branch",
                arm: 0,
                line: 6,
                end_line: 6,
                start_byte: 120,
                end_byte: 145,
                hits,
            },
        )],
    };
    let mut a_then_b = new_stream_acc();
    merge_outcome(&mut a_then_b, 0, mk("__zed_u1_pub_s1_classify", 2));
    let mut part_b = new_stream_acc();
    merge_outcome(&mut part_b, 1, mk("__zed_u9_loc_classify", 3));
    merge_stream_acc(&mut a_then_b, part_b);

    let mut b_then_a = new_stream_acc();
    merge_outcome(&mut b_then_a, 1, mk("__zed_u9_loc_classify", 3));
    let mut part_a = new_stream_acc();
    merge_outcome(&mut part_a, 0, mk("__zed_u1_pub_s1_classify", 2));
    merge_stream_acc(&mut b_then_a, part_a);

    let key = SiteKey {
        kind: "branch".to_owned(),
        start_byte: 120,
        end_byte: 145,
        arm: 0,
    };
    let sa = &a_then_b.merged[&prod].direct_branches;
    let sb = &b_then_a.merged[&prod].direct_branches;
    assert_eq!(sa.len(), 1);
    assert_eq!(sb.len(), 1);
    assert_eq!(sa[&key].hits, 5);
    assert_eq!(sb[&key].hits, 5);
    assert_eq!(sa[&key].func, "classify");
    assert_eq!(sb[&key].func, "classify");

    // End-to-end invariance: subdir run vs whole-package run with local struct methods,
    // public methods, and transitive imports under distinct unit IDs.
    let dir = tmp_dir("subdir_vs_pkg_invariance");
    fs::create_dir_all(dir.join("sub/tests")).unwrap();
    fs::write(
        dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .unwrap();
    fs::write(
        dir.join("sub/mod_a.zed"),
        concat!(
            "struct Boxed { val: int }\n",
            "local Boxed.classify() -> int {\n",
            "    b = this;\n",
            "    if b.val < 0 then -1 else if b.val == 0 then 0 else 1\n",
            "}\n",
            "Boxed.eval() -> int {\n",
            "    b = this;\n",
            "    b.classify()\n",
            "}\n",
            "run_a(x: int) -> int = Boxed(val: x).eval();\n",
        ),
    )
    .unwrap();
    fs::write(dir.join("helper.zed"), "bump(x: int) -> int = x + 1;\n").unwrap();
    fs::write(
        dir.join("sub/tests/a_test.zed"),
        concat!(
            "import sub.mod_a.{run_a};\n",
            "test_all_arms() -> bool = run_a(-5) == -1 && run_a(0) == 0 && run_a(5) == 1;\n",
        ),
    )
    .unwrap();
    fs::write(
        dir.join("parent_test.zed"),
        concat!(
            "import helper.{bump};\n",
            "import sub.mod_a.{run_a};\n",
            "test_partial() -> bool = run_a(bump(1)) == 1;\n",
        ),
    )
    .unwrap();

    let sub_json = run(CoverArgs {
        file: dir.join("sub"),
        workspace: true,
        dot_assign: true,
        json: true,
        min_pct: Some(100.0),
        jobs: Some(1),
        ..CoverArgs::default()
    })
    .expect("subdir run must hit 100%");
    let pkg_json_1 = run(CoverArgs {
        file: dir.clone(),
        workspace: true,
        dot_assign: true,
        json: true,
        min_pct: Some(100.0),
        jobs: Some(1),
        ..CoverArgs::default()
    })
    .expect("whole-package jobs=1 must preserve 100% with zero denominator inflation");
    let pkg_json_4 = run(CoverArgs {
        file: dir.clone(),
        workspace: true,
        dot_assign: true,
        json: true,
        min_pct: Some(100.0),
        jobs: Some(4),
        ..CoverArgs::default()
    })
    .expect("whole-package jobs=4 must match jobs=1 identically");

    let sub_v: serde_json::Value = serde_json::from_str(&sub_json).unwrap();
    let pkg1_v: serde_json::Value = serde_json::from_str(&pkg_json_1).unwrap();
    let pkg4_v: serde_json::Value = serde_json::from_str(&pkg_json_4).unwrap();
    assert_eq!(pkg1_v, pkg4_v, "jobs=1 and jobs=4 must be identical");

    let sub_row = sub_v["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["file"].as_str() == Some("mod_a.zed"))
        .expect("sub mod_a row");
    let pkg_row = pkg1_v["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["file"].as_str() == Some("sub/mod_a.zed"))
        .expect("pkg sub/mod_a row");

    for field in [
        "funcs_hit",
        "funcs_total",
        "branches_hit",
        "branches_total",
        "func_pct",
        "branch_pct",
    ] {
        assert_eq!(
            sub_row[field], pkg_row[field],
            "whole-package `{field}` drifted from subdir run: sub={sub_row}, pkg={pkg_row}"
        );
    }
    assert_eq!(pkg_row["funcs_total"].as_u64(), Some(3));
    assert_eq!(pkg_row["branches_total"].as_u64(), Some(4));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn workspace_cover_unifies_non_ad_sites_across_ad_and_non_ad_tests() {
    // Regression test for BOTH whole-tree divergence symptoms:
    // 1. Doubled function/branch denominators when one test uses direct AST->kernel and an
    //    `e2e_*` test triggers ZIR-AD fallback via a sibling AD import (`grad(...)`).
    // 2. Exploded `AtomTag`/`AtomPayload` synthetic `Term::Match` arms on tagged-atom `match`
    //    when linked with extra atoms in an AD-containing test.
    let dir = tmp_dir("ad_vs_non_ad_invariance");
    fs::create_dir_all(dir.join("pure/tests")).unwrap();
    fs::create_dir_all(dir.join("ad")).unwrap();
    fs::write(
        dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .unwrap();
    fs::write(
        dir.join("pure/scene.zed"),
        concat!(
            "type Shape = #rect(w: int, h: int) | #circle(r: int) | #dot;\n",
            "clamp_pos(xs: [int], idx: int) -> int = if idx >= 0 && idx < xs.len { xs[idx] } else { 0 };\n",
            "shape_score(s: Shape) -> int = match s {\n",
            "    #rect(w:, h:) -> w * h,\n",
            "    #circle(r:) -> r * r,\n",
            "    _ -> 1,\n",
            "};\n",
            "sum_to(n: int) -> int {\n",
            "    loop i {\n",
            "        initial .acc = 0;\n",
            "        while i < n;\n",
            "        acc' = acc + i;\n",
            "    }.acc\n",
            "}\n",
        ),
    )
    .unwrap();
    fs::write(
        dir.join("ad/grad_mod.zed"),
        concat!(
            "type ExtraTags = #t0 | #t1 | #t2 | #t3 | #t4 | #t5 | #t6 | #t7;\n",
            "sq_loss(x: f64) -> f64 = 0.5 * x * x;\n",
            "sq_grad(x: f64) -> f64 = grad(sq_loss, x);\n",
            "tag_num(t: ExtraTags) -> int = match t {\n",
            "    #t0 -> 0, #t1 -> 1, #t2 -> 2, #t3 -> 3,\n",
            "    #t4 -> 4, #t5 -> 5, #t6 -> 6, #t7 -> 7,\n",
            "};\n",
        ),
    )
    .unwrap();
    // Test 1: pure non-AD test covering 100% of `pure/scene.zed`.
    fs::write(
        dir.join("pure/tests/scene_tests.zed"),
        concat!(
            "import pure.scene.{clamp_pos, shape_score, sum_to};\n",
            "test_scene_full() -> bool {\n",
            "    c = clamp_pos([7, 8], 1) == 8 && clamp_pos([7], -1) == 0 && clamp_pos([7], 5) == 0;\n",
            "    m = shape_score(#rect(w: 2, h: 3)) == 6 && shape_score(#circle(r: 4)) == 16 && shape_score(#dot) == 1;\n",
            "    l = sum_to(0) == 0 && sum_to(4) == 6;\n",
            "    c && m && l\n",
            "}\n",
        ),
    )
    .unwrap();
    // Test 2: cross-package e2e test importing BOTH `pure/scene.zed` (partially exercised) and
    // `ad/grad_mod.zed` (triggering ZIR-AD lowering, including primal `sq_loss` called only via `grad`).
    fs::write(
        dir.join("e2e_ad_test.zed"),
        concat!(
            "import pure.scene.{shape_score};\n",
            "import ad.grad_mod.{sq_grad, sq_loss, tag_num};\n",
            "test_e2e_ad() -> bool {\n",
            "    v = sq_loss(3.0);\n",
            "    g = sq_grad(3.0);\n",
            "    t = tag_num(#t0) + tag_num(#t1) + tag_num(#t2) + tag_num(#t3)\n",
            "        + tag_num(#t4) + tag_num(#t5) + tag_num(#t6) + tag_num(#t7);\n",
            "    shape_score(#dot) == 1 && v > 4.49 && v < 4.51 && g > 2.99 && g < 3.01 && t == 28\n",
            "}\n",
        ),
    )
    .unwrap();

    let sub_json = run(CoverArgs {
        file: dir.join("pure"),
        workspace: true,
        dot_assign: true,
        json: true,
        min_pct: Some(100.0),
        jobs: Some(1),
        ..CoverArgs::default()
    })
    .expect("pure subdir run must hit 100%");

    let whole_json = run(CoverArgs {
        file: dir.clone(),
        workspace: true,
        dot_assign: true,
        json: true,
        min_pct: Some(100.0),
        jobs: Some(2),
        ..CoverArgs::default()
    })
    .expect("whole-tree run mixing AD and non-AD tests must stay at 100%");

    let sub_v: serde_json::Value = serde_json::from_str(&sub_json).unwrap();
    let whole_v: serde_json::Value = serde_json::from_str(&whole_json).unwrap();
    let sub_scene = sub_v["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["file"].as_str() == Some("scene.zed"))
        .expect("sub scene.zed row");
    let whole_scene = whole_v["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["file"].as_str() == Some("pure/scene.zed"))
        .expect("whole pure/scene.zed row");

    for field in [
        "funcs_hit",
        "funcs_total",
        "branches_hit",
        "branches_total",
        "func_pct",
        "branch_pct",
    ] {
        assert_eq!(
            sub_scene[field], whole_scene[field],
            "whole-tree `{field}` drifted under AD sibling import: sub={sub_scene}, whole={whole_scene}"
        );
    }
    assert_eq!(whole_scene["funcs_total"].as_u64(), Some(3));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn workspace_cover_reconciles_mixed_lowering_schemas_per_function_and_fails_closed() {
    use super::{TestRunOutcome, build_rows, merge_outcome, merge_stream_acc, new_stream_acc};
    use crate::cover_and_ports::probes::Site;

    let root = PathBuf::from("/virtual");
    let prod = PathBuf::from("/virtual/lib.zed");
    let prod_set = std::collections::BTreeSet::from([prod.clone()]);
    let mk_site = |func: &str, kind: &'static str, s: u32, e: u32, arm: usize, hits: usize| {
        (
            prod.clone(),
            Site {
                func: func.to_owned(),
                file: "/virtual/lib.zed".to_owned(),
                kind,
                arm,
                line: 1,
                end_line: 2,
                start_byte: s,
                end_byte: e,
                hits,
            },
        )
    };

    // DirectAst covers `f_a` (2/2), misses `f_b` (0/2), partially hits `f_c` (1/2),
    // and sees branchless `f_prim` (0 branches, e.g. `max(0, n)`).
    let direct_out = TestRunOutcome {
        test_rel: "direct_test.zed".to_owned(),
        err: None,
        is_zir_lowered: false,
        prod_sites_hit: 5,
        prod_sites: vec![
            mk_site("__zed_u1_pub_f_a", "function", 0, 40, 0, 2),
            mk_site("__zed_u1_pub_f_a", "branch", 10, 20, 0, 1),
            mk_site("__zed_u1_pub_f_a", "branch", 25, 35, 1, 1),
            mk_site("__zed_u1_pub_f_b", "function", 50, 90, 0, 0),
            mk_site("__zed_u1_pub_f_b", "branch", 60, 70, 0, 0),
            mk_site("__zed_u1_pub_f_b", "branch", 75, 85, 1, 0),
            mk_site("__zed_u1_pub_f_c", "function", 100, 140, 0, 1),
            mk_site("__zed_u1_pub_f_c", "branch", 110, 120, 0, 1),
            mk_site("__zed_u1_pub_f_c", "branch", 125, 135, 1, 0),
            mk_site("__zed_u1_pub_f_prim", "function", 150, 180, 0, 1),
        ],
    };
    // ZirAd misses `f_a` (0/2 on enclosing if span), covers `f_b` (2/2 on enclosing if span),
    // misses `f_c` (0/2 on enclosing if span), and expands `f_prim`'s `max(0, n)` into 2 synthetic Gammas.
    let zir_out = TestRunOutcome {
        test_rel: "zir_ad_test.zed".to_owned(),
        err: None,
        is_zir_lowered: true,
        prod_sites_hit: 3,
        prod_sites: vec![
            mk_site("__zed_u9_pub_f_a", "function", 0, 40, 0, 0),
            mk_site("__zed_u9_pub_f_a", "branch", 5, 39, 0, 0),
            mk_site("__zed_u9_pub_f_a", "branch", 5, 39, 1, 0),
            mk_site("__zed_u9_pub_f_b", "function", 50, 90, 0, 2),
            mk_site("__zed_u9_pub_f_b", "branch", 55, 89, 0, 1),
            mk_site("__zed_u9_pub_f_b", "branch", 55, 89, 1, 1),
            mk_site("__zed_u9_pub_f_c", "function", 100, 140, 0, 0),
            mk_site("__zed_u9_pub_f_c", "branch", 105, 139, 0, 0),
            mk_site("__zed_u9_pub_f_c", "branch", 105, 139, 1, 0),
            mk_site("__zed_u9_pub_f_prim", "function", 150, 180, 0, 0),
            mk_site("__zed_u9_pub_f_prim", "branch", 160, 175, 0, 0),
            mk_site("__zed_u9_pub_f_prim", "branch", 160, 175, 1, 0),
        ],
    };

    let mut acc = new_stream_acc();
    merge_outcome(&mut acc, 0, direct_out);
    let mut part = new_stream_acc();
    merge_outcome(&mut part, 1, zir_out);
    merge_stream_acc(&mut acc, part);

    let rows = build_rows(&root, &prod_set, &acc.merged);
    assert_eq!(rows.len(), 1);
    let r = &rows[0];
    // Functions: 4/4 (decl spans unified across both schemas, zero doubling).
    assert_eq!((r.funcs_hit, r.funcs_total), (4, 4));
    // Branches: f_a=2/2 (direct) + f_b=2/2 (zir) + f_c=1/2 (direct, fails closed!) + f_prim=0/0 (direct).
    assert_eq!((r.branches_hit, r.branches_total), (5, 6));
    assert_eq!(r.uncovered.len(), 1);
    assert!(r.uncovered[0].starts_with("f_c(branch[1])"));
}
