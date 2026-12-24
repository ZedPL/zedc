//! End-to-end Phase F RP-DAG incremental LSP watcher, dirty-cone recomputation,
//! AST splicing parity, and `1x -> 8x` (`16 -> 128` modules) scaling verification.
//!
//! Verifies:
//! (a) Body-only edits trigger export-signature early cutoff (`dirty_cone == 1`,
//!     zero re-check of unchanged siblings or downstream dependents);
//! (b) Signature edits propagate strictly to transitive dependents
//!     (`dirty_cone == |dependents|`, zero re-check of unchanged siblings);
//! (c) AST splicing updates diagnostics, hover, definitions, and semantic tokens
//!     cleanly and matches a full cold workspace rebuild bit-for-bit;
//! (d) `zed-benchkit` proves 1-file edit work scales `O(1)` (`<= 1.5x` across
//!     `16 -> 128` modules), with a negative control proving a full cold rebuild
//!     scales `O(N)` and fails the `<= 1.5x` ceiling.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::{error::Error, fs};

use serde_json::json;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_driver::{
    CutoffGranularity, EditCutoffKind, IncrementalSessionConfig, IncrementalUnitInput,
    IncrementalWorkspaceSession, LspSessionConfig, LspWorkspaceSession,
};
use zed_syntax::{CANON_LINE_WIDTH, SyntaxMode};
use zedc::LspServer;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SMALL_MODS: usize = 16;
const LARGE_MODS: usize = 128;
const BENCH_RUNS: usize = 5;
const O1_CAP: f64 = 1.5;
const COLD_MIN_LINEAR: f64 = 4.5;

const LEAF_V1: &str = "/// Initial leaf transform.\nleaf_calc(x: int) -> int = x + 10;\n";
const LEAF_BODY_V2: &str = "// body-only edit shifting byte offsets\n\
    // preserves public export signature\n\
    /// Spliced leaf transform.\nleaf_calc(x: int) -> int = x + 25;\n";
const LEAF_BODY_V3: &str = "// alternate body-only edit preserving signature\n\
    /// Spliced leaf transform.\nleaf_calc(x: int) -> int = x + 40;\n";
const LEAF_SIG_V4: &str =
    "/// Spliced leaf with scale parameter.\nleaf_calc(x: int, k: int) -> int = x + k;\n";
const MID_A_V1: &str = "import core_leaf.{leaf_calc};\n/// Mid layer A.\nmid_a_fn(x: int) -> int = leaf_calc(x) + 1;\n";
const MID_A_BODY_V2: &str = "import core_leaf.{leaf_calc};\n/// Mid layer A.\nmid_a_fn(x: int) -> int = leaf_calc(x) + 7;\n";
const MID_A_SIG_V3: &str = "import core_leaf.{leaf_calc};\n/// Mid layer A with extra param.\n\
    mid_a_fn(x: int, y: int) -> int = leaf_calc(x, y) + 1;\n";
const MID_B_V1: &str = "import core_leaf.{leaf_calc};\n/// Mid layer B.\nmid_b_fn(x: int) -> int = leaf_calc(x) * 2;\n";
const APP_V1: &str = "import mid_a.{mid_a_fn};\nimport mid_b.{mid_b_fn};\n\
    /// Top-level diamond entry.\napp_run(x: int) -> int = mid_a_fn(x) + mid_b_fn(x);\n";
const APP_SIG_V2: &str = "import mid_a.{mid_a_fn};\nimport mid_b.{mid_b_fn};\n\
    /// Top-level diamond entry.\napp_run(x: int) -> int = mid_a_fn(x, 3) + mid_b_fn(x);\n";

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempWorkspace(PathBuf);

fn temp_ws(tag: &str) -> Result<TempWorkspace, Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("zed-r12-rp-lsp-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(TempWorkspace(fs::canonicalize(&dir)?))
}

impl Drop for TempWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn sib_src(i: usize) -> String {
    format!("/// Unchanged sibling {i}.\nsib_fn_{i}(x: int) -> int = x + {i};\n")
}

fn inc_cfg() -> IncrementalSessionConfig {
    IncrementalSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        cutoff: CutoffGranularity::InterfaceOnly,
        ..IncrementalSessionConfig::default()
    }
}

fn unit(name: impl Into<String>, source: impl Into<String>, deps: &[&str]) -> IncrementalUnitInput {
    IncrementalUnitInput {
        name: name.into(),
        source: source.into(),
        deps: deps.iter().map(|&d| d.to_owned()).collect(),
    }
}

/// Builds an `n`-module DAG (`core_leaf -> {mid_a, mid_b} -> app_top` + `n - 4` unchanged siblings).
fn build_inc_units(n: usize) -> Vec<IncrementalUnitInput> {
    let mut out = vec![
        unit("core_leaf", LEAF_V1, &[]),
        unit("mid_a", MID_A_V1, &["core_leaf"]),
        unit("mid_b", MID_B_V1, &["core_leaf"]),
        unit("app_top", APP_V1, &["mid_a", "mid_b"]),
    ];
    out.extend((4..n).map(|i| unit(format!("sib_{i}"), sib_src(i), &[])));
    out
}

fn build_lsp_sess(n: usize) -> Result<LspWorkspaceSession, Box<dyn Error>> {
    let mut sess = LspWorkspaceSession::new(LspSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..LspSessionConfig::default()
    });
    let leaf = "file:///ws/core_leaf.zed";
    let (ma, mb) = ("file:///ws/mid_a.zed", "file:///ws/mid_b.zed");
    sess.open_unit(leaf, LEAF_V1, &[])?;
    sess.open_unit(ma, MID_A_V1, &[leaf])?;
    sess.open_unit(mb, MID_B_V1, &[leaf])?;
    sess.open_unit("file:///ws/app_top.zed", APP_V1, &[ma, mb])?;
    for i in 4..n {
        sess.open_unit(&format!("file:///ws/sib_{i}.zed"), &sib_src(i), &[])?;
    }
    Ok(sess)
}

fn assert_siblings_untouched(sess: &IncrementalWorkspaceSession, n: usize) -> TestRes {
    for i in 4..n {
        let name = format!("sib_{i}");
        let s = sess.snapshot(&name).ok_or("missing sibling snapshot")?;
        assert_eq!((s.eval_count, s.last_epoch), (1, 1), "`{name}` touched");
    }
    Ok(())
}

fn verify_dirty_cone_semantics(n: usize) -> TestRes {
    // 1. RP-DAG DirtyConeEngine session (`CutoffGranularity::InterfaceOnly`).
    let (mut inc, w1) = IncrementalWorkspaceSession::from_units(build_inc_units(n), inc_cfg())?;
    assert!(inc.verify_rank_consistency());
    assert_eq!((inc.unit_count(), w1.evaluated_units.len()), (n, n));
    assert!(
        inc.apply_edits(&[("core_leaf", LEAF_V1)])?
            .evaluated_units
            .is_empty()
    );

    // (a) Leaf & internal body-only edits -> export-signature early cutoff (`dirty_cone == 1`).
    let wb = inc.apply_edits(&[("core_leaf", LEAF_BODY_V2)])?;
    assert_eq!(wb.evaluated_units, ["core_leaf"]);
    assert_eq!(wb.cutoff_units, ["core_leaf"]);
    for dep in ["mid_a", "mid_b", "app_top"] {
        assert_eq!(inc.snapshot(dep).map(|s| s.eval_count), Some(1));
    }
    assert_siblings_untouched(&inc, n)?;

    let wm = inc.apply_edits(&[("mid_a", MID_A_BODY_V2)])?;
    assert_eq!(wm.evaluated_units, ["mid_a"]);
    assert_eq!(wm.cutoff_units, ["mid_a"]);
    assert_eq!(inc.snapshot("app_top").map(|s| s.eval_count), Some(1));
    assert_siblings_untouched(&inc, n)?;

    // (b) Signature edits propagate strictly to transitive dependents (`|cone| == |dependents|`).
    let ws = inc.apply_edits(&[("core_leaf", LEAF_SIG_V4)])?;
    assert_eq!(
        ws.evaluated_units,
        vec!["core_leaf", "mid_a", "mid_b", "app_top"]
    );
    assert_eq!(inc.snapshot("app_top").map(|s| s.eval_count), Some(2));
    assert_siblings_untouched(&inc, n)?;

    let wms = inc.apply_edits(&[("mid_a", MID_A_SIG_V3)])?;
    assert_eq!(wms.evaluated_units, vec!["mid_a", "app_top"]);
    assert_eq!(inc.snapshot("mid_b").map(|s| s.eval_count), Some(2));
    assert_siblings_untouched(&inc, n)?;
    let _ = inc.close()?;

    // 2. Compiler-backed `LspWorkspaceSession` early cutoff and dirty-cone propagation.
    let mut lsp = build_lsp_sess(n)?;
    assert_eq!(lsp.open_unit_count(), n);
    let leaf = "file:///ws/core_leaf.zed";
    let steps: &[(&str, &str, EditCutoffKind, usize, &[&str])] = &[
        (leaf, LEAF_V1, EditCutoffKind::SourceIdentical, 0, &[]),
        (
            leaf,
            LEAF_BODY_V2,
            EditCutoffKind::InterfaceEarlyCutoff,
            1,
            &[],
        ),
        (
            leaf,
            LEAF_SIG_V4,
            EditCutoffKind::DirtyConePropagated,
            3,
            &["file:///ws/mid_a.zed", "file:///ws/mid_b.zed"],
        ),
        (
            "file:///ws/mid_a.zed",
            MID_A_SIG_V3,
            EditCutoffKind::DirtyConePropagated,
            2,
            &["file:///ws/app_top.zed"],
        ),
    ];
    for &(uri, src, kind, count, down) in steps {
        let r = lsp.apply_unit_edit(uri, src)?;
        assert_eq!(
            (r.cutoff, r.units_recompiled, r.lld_invocations),
            (kind, count, 0)
        );
        assert_eq!(r.downstream_recompiled, down);
    }
    Ok(())
}

#[test]
fn r12_dirty_cone_early_cutoff_and_transitive_propagation_1x_and_8x() -> TestRes {
    verify_dirty_cone_semantics(SMALL_MODS)?;
    verify_dirty_cone_semantics(LARGE_MODS)
}

fn rpc_notify(srv: &mut LspServer, method: &str, params: serde_json::Value) {
    let msg = json!({"jsonrpc": "2.0", "method": method, "params": params}).to_string();
    assert!(srv.handle_message(&msg).is_none());
}

fn rpc_call(srv: &mut LspServer, id: usize, method: &str, params: serde_json::Value) -> String {
    let req = json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}).to_string();
    srv.handle_message(&req).unwrap_or_default()
}

fn open_docs(srv: &mut LspServer, root: &str, docs: &[(&str, &str)]) {
    let r = rpc_call(srv, 1, "initialize", json!({"rootUri": root}));
    assert!(r.contains("\"hoverProvider\":true"));
    for &(uri, text) in docs {
        let td = json!({"uri": uri, "languageId": "zed", "version": 1, "text": text});
        rpc_notify(srv, "textDocument/didOpen", json!({"textDocument": td}));
    }
}

fn edit_save(srv: &mut LspServer, p: &Path, uri: &str, ver: usize, txt: &str) -> TestRes {
    fs::write(p, txt)?;
    let ch =
        json!({"textDocument": {"uri": uri, "version": ver}, "contentChanges": [{"text": txt}]});
    rpc_notify(srv, "textDocument/didChange", ch);
    rpc_notify(
        srv,
        "textDocument/didSave",
        json!({"textDocument": {"uri": uri}, "text": txt}),
    );
    Ok(())
}

fn rpc_pos(srv: &mut LspServer, id: usize, m: &str, uri: &str, pos: (usize, usize)) -> String {
    let p = json!({"textDocument": {"uri": uri}, "position": {"line": pos.0, "character": pos.1}});
    rpc_call(srv, id, m, p)
}

fn rpc_diag(srv: &mut LspServer, id: usize, uri: &str) -> String {
    rpc_call(
        srv,
        id,
        "textDocument/diagnostic",
        json!({"textDocument": {"uri": uri}}),
    )
}

#[test]
fn r12_lsp_ast_splicing_diagnostics_hover_defs_match_cold_rebuild_bit_for_bit() -> TestRes {
    let ws = temp_ws("splice_parity")?;
    fs::write(ws.0.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let [leaf_p, mid_a_p, mid_b_p, app_p, sib4_p] =
        ["core_leaf", "mid_a", "mid_b", "app_top", "sib_4"].map(|m| ws.0.join(format!("{m}.zed")));
    for (p, s) in [
        (&leaf_p, LEAF_V1),
        (&mid_a_p, MID_A_V1),
        (&mid_b_p, MID_B_V1),
        (&app_p, APP_V1),
    ] {
        fs::write(p, s)?;
    }
    for i in 4..SMALL_MODS {
        fs::write(ws.0.join(format!("sib_{i}.zed")), sib_src(i))?;
    }

    let root_u = format!("file://{}", ws.0.display());
    let [leaf_u, mid_a_u, app_u, sib4_u] =
        [&leaf_p, &mid_a_p, &app_p, &sib4_p].map(|p| format!("file://{}", p.display()));
    let sib4_txt = sib_src(4);
    let mut inc = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);
    let docs0 = [
        (&leaf_u[..], LEAF_V1),
        (&mid_a_u[..], MID_A_V1),
        (&app_u[..], APP_V1),
        (&sib4_u[..], &sib4_txt),
    ];
    open_docs(&mut inc, &root_u, &docs0);
    let _ = inc.drain_notifications();

    // Baseline: clean diagnostics and cross-file definition pointing to `core_leaf.zed` line 1.
    assert!(rpc_diag(&mut inc, 10, &leaf_u).contains("\"items\":[]"));
    let def0 = rpc_pos(&mut inc, 11, "textDocument/definition", &mid_a_u, (2, 28));
    assert!(def0.contains(&leaf_u) && def0.contains("\"line\":1"));

    // Inject type error via `didChange` -> spliced AST immediately reports error diagnostic.
    let bad = "/// Broken leaf.\nleaf_calc(x: int) -> int = \"bad\";\n";
    let bad_p =
        json!({"textDocument": {"uri": leaf_u, "version": 2}, "contentChanges": [{"text": bad}]});
    rpc_notify(&mut inc, "textDocument/didChange", bad_p);
    assert!(
        inc.drain_notifications()
            .iter()
            .any(|n| n.contains("\"severity\":1"))
    );
    assert!(rpc_diag(&mut inc, 12, &leaf_u).contains("\"severity\":1"));

    // Splice body-only fix shifting `leaf_calc` line 1 -> line 3 with updated doc comment.
    edit_save(&mut inc, &leaf_p, &leaf_u, 3, LEAF_BODY_V2)?;
    assert!(rpc_diag(&mut inc, 13, &leaf_u).contains("\"items\":[]"));
    let hov_leaf = rpc_pos(&mut inc, 14, "textDocument/hover", &leaf_u, (3, 2));
    assert!(hov_leaf.contains("Spliced leaf transform.") && hov_leaf.contains("(int) -> int"));
    let hov_mid = rpc_pos(&mut inc, 15, "textDocument/hover", &mid_a_u, (2, 28));
    assert!(hov_mid.contains("\"symbol\":\"leaf_calc\"") && hov_mid.contains("(int) -> int"));
    let def_sp = rpc_pos(&mut inc, 16, "textDocument/definition", &mid_a_u, (2, 28));
    assert!(def_sp.contains(&leaf_u) && def_sp.contains("\"line\":3"));

    // Signature edit to `core_leaf` + matching callers in `mid_a` & `app_top` on disk + LSP.
    edit_save(&mut inc, &leaf_p, &leaf_u, 4, LEAF_SIG_V4)?;
    edit_save(&mut inc, &mid_a_p, &mid_a_u, 2, MID_A_SIG_V3)?;
    edit_save(&mut inc, &app_p, &app_u, 2, APP_SIG_V2)?;

    // Fresh cold rebuild over identical final workspace files -> bit-for-bit parity.
    let mut cold = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);
    let docs1 = [
        (&leaf_u[..], LEAF_SIG_V4),
        (&mid_a_u[..], MID_A_SIG_V3),
        (&app_u[..], APP_SIG_V2),
        (&sib4_u[..], &sib4_txt),
    ];
    open_docs(&mut cold, &root_u, &docs1);

    for (i, uri) in [&leaf_u, &mid_a_u, &app_u, &sib4_u].iter().enumerate() {
        assert_eq!(
            rpc_diag(&mut inc, 20 + i, uri),
            rpc_diag(&mut cold, 20 + i, uri)
        );
        assert_eq!(
            inc.session().semantic_tokens(uri),
            cold.session().semantic_tokens(uri)
        );
    }
    let queries = [
        (&leaf_u, (1, 2)),
        (&mid_a_u, (2, 36)),
        (&app_u, (3, 28)),
        (&sib4_u, (1, 2)),
    ];
    for (i, &(uri, pos)) in queries.iter().enumerate() {
        let ih = rpc_pos(&mut inc, 40 + i, "textDocument/hover", uri, pos);
        assert!(!ih.contains("\"result\":null") && !ih.contains("\"never\""));
        assert_eq!(
            ih,
            rpc_pos(&mut cold, 40 + i, "textDocument/hover", uri, pos)
        );
        let id = rpc_pos(&mut inc, 60 + i, "textDocument/definition", uri, pos);
        assert!(!id.contains("\"result\":null"));
        assert_eq!(
            id,
            rpc_pos(&mut cold, 60 + i, "textDocument/definition", uri, pos)
        );
    }
    Ok(())
}

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[r12_lsp_rp_dirty_cone_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
}

fn bench_o1<R>(name: &str, mut run: impl FnMut(bool) -> R) -> TestRes {
    let rep = check_scaling(
        name,
        SMALL_MODS,
        BENCH_RUNS,
        |n| n == LARGE_MODS,
        |&large| black_box(run(large)),
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = rep.bytes_ratio.ok_or("missing bytes ratio")?;
    assert!(br <= O1_CAP, "{} bytes {br:.2}x > {O1_CAP:.2}x", rep.name);
    Ok(())
}

#[test]
fn r12_benchkit_scaling_single_file_edit_o1_and_cold_rebuild_linear_neg_control() -> TestRes {
    // 1. O(1) 1-file body edit in `LspWorkspaceSession` across 1x (16) -> 8x (128) modules.
    let (mut lsp_s, mut lsp_l) = (build_lsp_sess(SMALL_MODS)?, build_lsp_sess(LARGE_MODS)?);
    let (mut lf_s, mut lf_l) = (false, false);
    bench_o1("r12_lsp_session_1file_body_edit_16_to_128", |large| {
        let (s, f) = if large {
            (&mut lsp_l, &mut lf_l)
        } else {
            (&mut lsp_s, &mut lf_s)
        };
        *f = !*f;
        let r = s.apply_unit_edit(
            "file:///ws/core_leaf.zed",
            black_box(if *f { LEAF_BODY_V2 } else { LEAF_BODY_V3 }),
        );
        assert!(
            matches!(r, Ok(ref x) if x.cutoff == EditCutoffKind::InterfaceEarlyCutoff && x.units_recompiled == 1 && x.lld_invocations == 0)
        );
        r
    })?;

    // 2 & 3. O(1) RP-DAG leaf body cutoff (cone=1) & internal sig edit (cone=2) across 16 -> 128.
    let mut pair = (
        IncrementalWorkspaceSession::from_units(build_inc_units(SMALL_MODS), inc_cfg())?.0,
        IncrementalWorkspaceSession::from_units(build_inc_units(LARGE_MODS), inc_cfg())?.0,
    );
    for (name, u, a, b, cone) in [
        (
            "r12_rp_dag_leaf_early_cutoff_16_to_128",
            "core_leaf",
            LEAF_BODY_V2,
            LEAF_BODY_V3,
            1,
        ),
        (
            "r12_rp_dag_internal_sig_cone2_16_to_128",
            "mid_a",
            MID_A_SIG_V3,
            MID_A_V1,
            2,
        ),
    ] {
        let (mut fs_f, mut fl_f) = (false, false);
        bench_o1(name, |large| {
            let (s, f) = if large {
                (&mut pair.1, &mut fl_f)
            } else {
                (&mut pair.0, &mut fs_f)
            };
            *f = !*f;
            let w = s.apply_edits(&[(u, black_box(if *f { a } else { b }))]);
            assert!(matches!(w, Ok(ref x) if x.evaluated_units.len() == cone));
            w
        })?;
    }
    let _ = pair.0.close()?;
    let _ = pair.1.close()?;

    // 4. Negative control: full cold rebuild across 16 -> 128 modules scales O(N), NOT O(1).
    let rep_cold = check_scaling(
        "r12_neg_ctrl_full_cold_rebuild_linear_16_to_128",
        SMALL_MODS,
        BENCH_RUNS,
        build_inc_units,
        |units| {
            let built =
                IncrementalWorkspaceSession::from_units(black_box(units.clone()), inc_cfg());
            assert!(matches!(built, Ok((_, ref w)) if w.evaluated_units.len() == units.len()));
            black_box(built.map(|(s, w)| {
                let n = w.evaluated_units.len();
                let _ = s.close();
                n
            }))
        },
    )?;
    log_rep(&rep_cold);
    rep_cold.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_cold.assert_work(WorkExpectation::Linear {
        min_ratio: COLD_MIN_LINEAR,
    })?;
    assert!(rep_cold.work_ratio <= HARD_LIMIT_RATIO);
    assert!(matches!(
        rep_cold.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
