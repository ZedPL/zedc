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
