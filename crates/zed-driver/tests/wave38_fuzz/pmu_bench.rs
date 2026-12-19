//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! proving `O(edited_units)` incremental `.zedi` cutoff & `DirtyConeEngine` scaling
//! over diamond import DAGs + fail-closed negative controls.

use std::cell::RefCell;

use zed_benchkit::{
    BytesExpectation, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_driver::{
    CutoffGranularity, IncrementalSessionConfig, IncrementalUnitInput, IncrementalWorkspaceSession,
    SyntaxMode, ZEDI_ABI_TAG, ZediCodecError, ZediDepDigest, ZediExportItem, ZediLruIndex,
    ZediUnitInput, ZediWorkspaceCutoff, build_zedi_summary, compute_zedi_cache_key, decode_zedi,
    encode_zedi,
};
use zed_hash::{Digest, Domain, Hasher};

use super::harness::TestRes;

const SAMPLES: usize = 5;

fn digest_label(s: &str) -> Digest {
    let mut h = Hasher::new(Domain::Source);
    h.write_str(s);
    h.finish()
}

fn make_zedi_unit(
    name: &str,
    deps: Vec<ZediDepDigest>,
    body: &str,
    payload_len: usize,
) -> ZediUnitInput {
    ZediUnitInput {
        unit_path: name.to_owned(),
        abi_tag: ZEDI_ABI_TAG.to_owned(),
        exports: vec![ZediExportItem {
            name: "f".to_owned(),
            signature: "(x: int) -> int".to_owned(),
            effects: vec!["pure".to_owned()],
            caps: Vec::new(),
        }],
        private_body: body.to_owned(),
        deps,
        s0_payload: vec![0x5Au8; payload_len],
    }
}

/// Builds a chain of `diamonds` stacked diamonds (`4 * diamonds` units total) in `ZediWorkspaceCutoff`.
fn build_zedi_diamond_chain(diamonds: usize) -> (ZediWorkspaceCutoff, ZediUnitInput) {
    let mut ws = ZediWorkspaceCutoff::new();
    let leaf_inp = make_zedi_unit("d0_base", Vec::new(), "x + 1", 96);
    let leaf_sum = build_zedi_summary(&leaf_inp);
    let mut prev_dep = ZediDepDigest {
        unit: leaf_sum.unit_path.clone(),
        interface_hash: leaf_sum.interface_hash,
    };
    ws.register_unit(leaf_sum);

    for i in 0..diamonds {
        let l_inp = make_zedi_unit(&format!("d{i}_l"), vec![prev_dep.clone()], "f(x) + 1", 64);
        let r_inp = make_zedi_unit(&format!("d{i}_r"), vec![prev_dep.clone()], "f(x) + 2", 64);
        let l_sum = build_zedi_summary(&l_inp);
        let r_sum = build_zedi_summary(&r_inp);
        let join_deps = vec![
            ZediDepDigest {
                unit: l_sum.unit_path.clone(),
                interface_hash: l_sum.interface_hash,
            },
            ZediDepDigest {
                unit: r_sum.unit_path.clone(),
                interface_hash: r_sum.interface_hash,
            },
        ];
        ws.register_unit(l_sum);
        ws.register_unit(r_sum);
        let j_inp = make_zedi_unit(&format!("d{i}_join"), join_deps, "f(x) + 3", 64);
        let j_sum = build_zedi_summary(&j_inp);
        prev_dep = ZediDepDigest {
            unit: j_sum.unit_path.clone(),
            interface_hash: j_sum.interface_hash,
        };
        ws.register_unit(j_sum);
    }

    let mut edited = leaf_inp;
    edited.private_body = "x * 3 + 7".to_owned();
    (ws, edited)
}

/// Runs all Wave 38 Core-0 hardware-PMU `1x -> 8x` scaling checks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(1) single-leaf private-body cutoff across 1x -> 8x diamond-chain depth (32 -> 256 diamonds).
    let rep_zedi_o1 = check_scaling(
        "wave38_zedi_diamond_cutoff_o1",
        32,
        SAMPLES,
        |n| {
            let (ws, edit) = build_zedi_diamond_chain(n);
            (RefCell::new(ws), edit)
        },
        |(ws_cell, edit)| {
            let mut ws = ws_cell.borrow_mut();
            let mut cutoffs = 0usize;
            for _ in 0..32 {
                let plan = ws.apply_edits(std::slice::from_ref(edit));
                assert_eq!(plan.cutoff_units.len(), 1);
                assert!(plan.invalidated_dependents.is_empty());
                cutoffs += plan.cutoff_units.len();
            }
            black_box(cutoffs)
        },
    )?;
    rep_zedi_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_zedi_o1.assert_bytes(BytesExpectation::MustAllocate)?;
    eprintln!(
        "[wave38-pmu] zedi_diamond_cutoff_o1: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep_zedi_o1.work_ratio,
        rep_zedi_o1.metric,
        rep_zedi_o1.bytes_small,
        rep_zedi_o1.bytes_large
    );

    // 2. O(edited_units) linear scaling in `k` edited leaves (16 -> 128) inside a fixed 256-unit workspace.
    let rep_edited_k = check_scaling(
        "wave38_zedi_o_edited_units_linear",
        16,
        SAMPLES,
        |k| {
            let mut ws = ZediWorkspaceCutoff::new();
            let mut edits = Vec::with_capacity(k);
            for i in 0..256usize {
                let inp = make_zedi_unit(&format!("leaf_{i:03}"), Vec::new(), "x + 1", 64);
                ws.register_unit(build_zedi_summary(&inp));
                if i < k {
                    let mut ed = inp;
                    ed.private_body = format!("x + {}", i + 99);
                    edits.push(ed);
                }
            }
            (RefCell::new(ws), edits)
        },
        |(ws_cell, edits)| {
            let mut ws = ws_cell.borrow_mut();
            let plan = ws.apply_edits(edits);
            assert_eq!(plan.cutoff_units.len(), edits.len());
            assert!(plan.invalidated_dependents.is_empty());
            black_box(plan.cutoff_units.len())
        },
    )?;
    rep_edited_k.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_edited_k.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_edited_k.work_ratio <= 9.0,
        "O(edited_units) ratio {:.3}x exceeded preferred 9.0x",
        rep_edited_k.work_ratio
    );
    eprintln!(
        "[wave38-pmu] zedi_o_edited_units_linear: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep_edited_k.work_ratio,
        rep_edited_k.metric,
        rep_edited_k.bytes_small,
        rep_edited_k.bytes_large
    );

    // 3. O(1) IncrementalWorkspaceSession (`DirtyConeEngine`) single-leaf alpha-rename cutoff
    //    across 1x -> 8x diamond-chain depth (16 -> 128 stacked diamonds).
    let rep_session_o1 = check_scaling(
        "wave38_session_diamond_cutoff_o1",
        16,
        SAMPLES,
        |n| {
            let mut units = Vec::with_capacity(1 + 3 * n);
            units.push(IncrementalUnitInput {
                name: "d0".to_owned(),
                source: "f(x: int) -> int = x + 1;\n".to_owned(),
                deps: Vec::new(),
            });
            let mut prev = "d0".to_owned();
            for i in 0..n {
                let l = format!("l{i}");
                let r = format!("r{i}");
                let j = format!("j{i}");
                units.push(IncrementalUnitInput {
                    name: l.clone(),
                    source: format!("import {prev}.{{f}};\nf(x: int) -> int = x + 1;\n"),
                    deps: vec![prev.clone()],
                });
                units.push(IncrementalUnitInput {
                    name: r.clone(),
                    source: format!("import {prev}.{{f}};\nf(x: int) -> int = x + 2;\n"),
                    deps: vec![prev.clone()],
                });
                units.push(IncrementalUnitInput {
                    name: j.clone(),
                    source: format!("import {l}.{{f}};\nf(x: int) -> int = x + 3;\n"),
                    deps: vec![l, r],
                });
                prev = j;
            }
            let cfg = IncrementalSessionConfig {
                syntax_mode: SyntaxMode::DotAssign,
                cutoff: CutoffGranularity::InterfaceOnly,
                ..IncrementalSessionConfig::default()
            };
            #[expect(
                clippy::expect_used,
                reason = "benchmark setup uses static valid diamond DAG"
            )]
            let (sess, _) =
                IncrementalWorkspaceSession::from_units(units, cfg).expect("valid diamond DAG");
            let alt_a = "f(x: int) -> int = x + 10;\n".to_owned();
            let alt_b = "f(x: int) -> int = x + 20;\n".to_owned();
            (RefCell::new((sess, false)), alt_a, alt_b)
        },
        |(state_cell, alt_a, alt_b)| {
            let mut guard = state_cell.borrow_mut();
            let (sess, toggle) = &mut *guard;
            *toggle = !*toggle;
            let src = if *toggle {
                alt_a.as_str()
            } else {
                alt_b.as_str()
            };
            #[expect(
                clippy::expect_used,
                reason = "benchmark step uses valid body-only edit"
            )]
            let wave = sess.apply_edits(&[("d0", src)]).expect("cutoff wave");
            assert_eq!(wave.evaluated_units, vec!["d0"]);
            assert!(!wave.cutoff_units.is_empty());
            black_box(wave.cutoff_units.len())
        },
    )?;
    rep_session_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_session_o1.assert_bytes(BytesExpectation::MustAllocate)?;
    eprintln!(
        "[wave38-pmu] session_diamond_cutoff_o1: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep_session_o1.work_ratio,
        rep_session_o1.metric,
        rep_session_o1.bytes_small,
        rep_session_o1.bytes_large
    );

    // 4. O(1) zero-allocation warm `.zedi` LRU index lookup (`ExpectZero`).
    let rep_lru_zero = check_scaling(
        "wave38_zedi_lru_zero_alloc_o1",
        256,
        SAMPLES,
        |n| {
            let mut idx = ZediLruIndex::new(u64::MAX, n + 16);
            let mut hot = Digest::ZERO;
            for i in 0..n {
                let k = compute_zedi_cache_key(
                    &format!("u/{i}"),
                    ZEDI_ABI_TAG,
                    digest_label(&i.to_string()),
                    &[],
                );
                idx.insert_and_evict(k, 128);
                if i + 1 == n {
                    hot = k;
                }
            }
            (RefCell::new(idx), hot)
        },
        |(idx_cell, hot)| {
            let mut idx = idx_cell.borrow_mut();
            let mut hits = 0usize;
            for _ in 0..256 {
                if idx.contains(hot) && idx.touch(*hot) {
                    hits += 1;
                }
            }
            assert_eq!(hits, 256);
            black_box(hits)
        },
    )?;
    rep_lru_zero.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_lru_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[wave38-pmu] zedi_lru_zero_alloc_o1: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep_lru_zero.work_ratio,
        rep_lru_zero.metric,
        rep_lru_zero.bytes_small,
        rep_lru_zero.bytes_large
    );

    // 5. Fail-closed negative controls proving every check rejects regressions/corruption.
    run_negative_controls()?;
    Ok(())
}

fn run_negative_controls() -> TestRes {
    // Negative control A: quadratic O(n^2) work must fail closed (> 10.5x hard cap).
    let quad = check_scaling_fresh(
        "wave38_neg_quadratic",
        128,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(quad.is_err(), "quadratic negative control must fail closed");

    // Negative control B: hidden heap allocation must fail ExpectZero.
    let alloc_rep = check_scaling_fresh(
        "wave38_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v = vec![0xAAu8; n];
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "unexpected allocation must fail ExpectZero"
    );

    // Negative control C: constant O(1) work must fail Linear { min_ratio: 5.0 }.
    let const_rep = check_scaling(
        "wave38_neg_const_vs_linear",
        64,
        3,
        |n| n,
        |_| {
            let mut acc = 0u64;
            for i in 0..1024u64 {
                acc = acc.wrapping_add(i.wrapping_mul(3));
            }
            black_box(acc)
        },
    )?;
    assert!(
        const_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
            .is_err(),
        "constant work must fail Linear expectation"
    );

    // Negative control D: tampered `.zedi` frame fails closed with DigestMismatch.
    let sum = build_zedi_summary(&make_zedi_unit("neg/unit", Vec::new(), "x + 1", 32));
    let mut frame = encode_zedi(&sum);
    let last = frame.len() - 1;
    frame[last] ^= 0x01;
    assert_eq!(decode_zedi(&frame), Err(ZediCodecError::DigestMismatch));

    // Negative control E: cyclic diamond import graph rejected fail-closed by IncrementalWorkspaceSession.
    let cyclic = vec![
        IncrementalUnitInput {
            name: "a".to_owned(),
            source: "fa() -> int = 1;\n".to_owned(),
            deps: vec!["b".to_owned()],
        },
        IncrementalUnitInput {
            name: "b".to_owned(),
            source: "fb() -> int = 2;\n".to_owned(),
            deps: vec!["a".to_owned()],
        },
    ];
    assert!(
        IncrementalWorkspaceSession::from_units(cyclic, IncrementalSessionConfig::default())
            .is_err(),
        "cyclic import graph must fail closed"
    );

    eprintln!("[wave38-pmu] all 5 fail-closed negative controls verified PASS");
    Ok(())
}
