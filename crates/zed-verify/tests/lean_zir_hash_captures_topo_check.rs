//! Zero-trust Lean 4 (`--trust=0`) check, 1-to-1 executable conformance mirror
//! (with real `zed_ds::topo_sort` and `zed_hash::Hasher(Domain::Zir)` BLAKE3 digests),
//! and Core-0 hardware-PMU `1x -> 8x` scaling verification for
//! `verify/lean/ZedVerify/ZirHashCapturesTopoSound.lean`
//! (`crates/zed-zir/src/hash/captures.rs`, `crates/zed-zir/src/hash_region.rs`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, topo_sort};
use zed_hash::{Digest, Domain, Hasher};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const TAG_NODE: u8 = 0x40;
const TAG_REGION: u8 = 0x20;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/ZirHashCapturesTopoSound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if let Some(b) = std::env::var_os("LEAN_BIN")
        .map(PathBuf::from)
        .filter(|p| p.is_file())
    {
        return Some(b);
    }
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    [
        "lean4/bin/lean",
        ".local/lean436/bin/lean",
        ".elan/bin/lean",
    ]
    .into_iter()
    .map(|rel| home.join(rel))
    .find(|cand| cand.is_file())
}

fn strip_lean_comments(src: &str) -> String {
    let b = src.as_bytes();
    let (mut out, mut i, mut depth) = (String::with_capacity(src.len()), 0, 0usize);
    while i < b.len() {
        if depth == 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'-' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            if depth == 0 || b[i] == b'\n' {
                out.push(b[i] as char);
            }
            i += 1;
        }
    }
    out
}

fn forbidden_hits(src: &str) -> Vec<&'static str> {
    let s = strip_lean_comments(src);
    const BAD: &[&str] = &[
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "opaque",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "debug.skipKernelTC",
    ];
    let mut hits: Vec<_> = s
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
        .flat_map(|t| {
            BAD.iter()
                .copied()
                .filter(move |&b| t == b || t.strip_suffix(b).is_some_and(|p| p.ends_with('.')))
        })
        .collect();
    hits.extend(
        ["@[implemented_by", "@[extern", "partial def"]
            .into_iter()
            .filter(|p| s.contains(p)),
    );
    hits
}

#[test]
fn lean_zir_hash_captures_topo_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path)?;
    assert!(forbidden_hits(&raw).is_empty(), "forbidden Lean constructs");
    for bad in [
        "theorem x : False := by sorry",
        "axiom x : False",
        "partial def f := f",
        "@[extern \"c\"] def g := 1",
    ] {
        assert!(!forbidden_hits(bad).is_empty());
    }
    let stripped = strip_lean_comments(&raw);
    let (mut theorems, mut guards) = (BTreeSet::new(), BTreeSet::new());
    for t in stripped.lines().map(str::trim) {
        if let Some(n) = t
            .strip_prefix("theorem ")
            .and_then(|r| r.split_whitespace().next())
        {
            theorems.insert(n.to_owned());
        }
        if let Some(n) = t
            .strip_prefix("#guard_msgs in #print axioms ")
            .and_then(|r| r.rsplit('.').next())
        {
            guards.insert(n.to_owned());
        }
    }
    assert!(
        theorems.len() >= 35,
        "expected >= 35 theorems, got {}",
        theorems.len()
    );
    assert_eq!(
        theorems, guards,
        "every theorem must have a matching axiom guard"
    );
    let lean = find_lean_binary().ok_or("lean 4 binary not found")?;
    let out = Command::new(&lean)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&path)
        .output()?;
    assert!(
        out.status.success(),
        "lean --trust=0 failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}

type ValDef = (usize, Option<usize>);
type Visit = (usize, Vec<(usize, Option<usize>)>, Vec<usize>);

fn capture_edge(
    defs: &BTreeMap<usize, ValDef>,
    anc: &[(usize, Option<usize>)],
    use_rid: usize,
    vid: usize,
) -> Option<(usize, usize)> {
    let &(def_rid, def_node) = defs.get(&vid)?;
    if def_rid == use_rid {
        return None;
    }
    let dn = def_node?;
    anc.iter()
        .find(|&&(p, _)| p == def_rid)
        .and_then(|&(_, c)| c)
        .map(|ow| (ow, dn))
}

fn sparse_capture_table(
    defs: &BTreeMap<usize, ValDef>,
    visits: &[Visit],
) -> BTreeMap<usize, Vec<usize>> {
    let mut tbl: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (rid, anc, uses) in visits {
        if anc.iter().all(|(_, c)| c.is_none()) {
            continue;
        }
        for &vid in uses {
            if let Some((ow, dn)) = capture_edge(defs, anc, *rid, vid) {
                let list = tbl.entry(ow).or_default();
                if list.last() != Some(&dn) {
                    list.push(dn);
                }
            }
        }
    }
    tbl
}

fn dense_capture_table(
    defs: &BTreeMap<usize, ValDef>,
    visits: &[Visit],
    all_nodes: &[usize],
) -> BTreeMap<usize, Vec<usize>> {
    let mut edges = Vec::new();
    for (rid, anc, uses) in visits {
        for &vid in uses {
            if let Some(e) = capture_edge(defs, anc, *rid, vid) {
                edges.push(e);
            }
        }
    }
    all_nodes
        .iter()
        .map(|&nid| {
            (
                nid,
                edges
                    .iter()
                    .filter(|&&(o, _)| o == nid)
                    .map(|&(_, d)| d)
                    .collect(),
            )
        })
        .collect()
}

struct DagRegion {
    nodes: Vec<usize>,
    direct: Vec<Vec<usize>>,
    keypath: Vec<Vec<usize>>,
    capture: Vec<Vec<usize>>,
    results: Vec<usize>,
}

fn blake3_eval_order(reg: &DagRegion, ord: &[usize]) -> (Vec<Option<Digest>>, Digest) {
    let mut digests: Vec<Option<Digest>> = vec![None; reg.nodes.len()];
    for &u in ord {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(TAG_NODE);
        h.write_u64(u as u64);
        for deps in [&reg.direct[u], &reg.keypath[u], &reg.capture[u]] {
            h.write_u64(deps.len() as u64);
            for &d in deps {
                h.write_option(digests[d].as_ref(), |hh, &dg| hh.write_digest(dg));
            }
        }
        digests[u] = Some(h.finish());
    }
    let mut rh = Hasher::new(Domain::Zir);
    rh.write_tag(TAG_REGION);
    for &res in &reg.results {
        rh.write_option(digests[res].as_ref(), |hh, &dg| hh.write_digest(dg));
    }
    (digests, rh.finish())
}

fn topo_order_with_fast_path(reg: &DagRegion) -> Result<Vec<usize>, Box<dyn Error>> {
    let n = reg.nodes.len();
    let mut local_pos = vec![u32::MAX; n];
    for (pos, &nid) in reg.nodes.iter().enumerate() {
        local_pos[nid] = pos as u32;
    }
    let mut ordered = true;
    for (u_pos, &nid) in reg.nodes.iter().enumerate() {
        for deps in [&reg.direct[nid], &reg.keypath[nid], &reg.capture[nid]] {
            for &d in deps {
                if (local_pos[d] as usize) >= u_pos {
                    ordered = false;
                }
            }
        }
    }
    if ordered {
        return Ok(reg.nodes.clone());
    }
    let mut gb = DiGraphBuilder::with_nodes(n);
    for (u_pos, &nid) in reg.nodes.iter().enumerate() {
        for deps in [&reg.direct[nid], &reg.keypath[nid], &reg.capture[nid]] {
            for &d in deps {
                gb.add_edge(DsNodeId(local_pos[d]), DsNodeId(u_pos as u32));
            }
        }
    }
    let sorted = topo_sort(&gb.build()).map_err(|_| "unexpected cycle in DAG region")?;
    Ok(sorted
        .into_iter()
        .map(|ds| reg.nodes[ds.0 as usize])
        .collect())
}

#[test]
fn sparse_vs_dense_capture_table_and_blake3_topo_invariance() -> TestRes {
    let defs = BTreeMap::from([(10, (0, Some(0))), (11, (0, None)), (12, (1, Some(2)))]);
    let visits = vec![
        (0, vec![], vec![10, 11]),
        (1, vec![(0, Some(1))], vec![10, 10, 11, 12]),
        (2, vec![(1, Some(3)), (0, Some(1))], vec![10, 12]),
    ];
    let sparse = sparse_capture_table(&defs, &visits);
    let dense = dense_capture_table(&defs, &visits, &[0, 1, 2, 3]);
    assert!(sparse.values().all(|ps| !ps.is_empty()));
    assert!(!sparse.contains_key(&0) && !sparse.contains_key(&2));
    for ow in 0..4 {
        let s_set: BTreeSet<_> = sparse.get(&ow).into_iter().flatten().copied().collect();
        let d_set: BTreeSet<_> = dense.get(&ow).into_iter().flatten().copied().collect();
        assert_eq!(s_set, d_set);
    }

    let reg = DagRegion {
        nodes: vec![0, 1, 2, 3, 4],
        direct: vec![vec![], vec![], vec![0], vec![2], vec![1, 3]],
        keypath: vec![vec![], vec![0], vec![], vec![], vec![2]],
        capture: vec![vec![], vec![], vec![], vec![1], vec![]],
        results: vec![3, 4],
    };
    let fast_ord = topo_order_with_fast_path(&reg)?;
    assert_eq!(fast_ord, vec![0, 1, 2, 3, 4]);
    let mut rev_reg = DagRegion {
        nodes: vec![4, 3, 2, 1, 0],
        direct: reg.direct.clone(),
        keypath: reg.keypath.clone(),
        capture: reg.capture.clone(),
        results: reg.results.clone(),
    };
    let sorted_ord = topo_order_with_fast_path(&rev_reg)?;
    let (d_fast, r_fast) = blake3_eval_order(&reg, &fast_ord);
    let (d_sort, r_sort) = blake3_eval_order(&reg, &sorted_ord);
    let (d_alt, r_alt) = blake3_eval_order(&reg, &[0, 2, 1, 3, 4]);
    assert_eq!((&d_fast, r_fast), (&d_sort, r_sort));
    assert_eq!((&d_fast, r_fast), (&d_alt, r_alt));

    // Concrete counterexample: omitting capture edge (3 -> 1) allows invalid reorder [0, 2, 3, 1, 4]
    // and breaks both node digest[3] and region digest.
    rev_reg.capture = vec![vec![]; 5];
    let (d_broken, r_broken) = blake3_eval_order(&reg, &[0, 2, 3, 1, 4]);
    assert_ne!(d_broken[3], d_fast[3]);
    assert_ne!(r_broken, r_fast);
    Ok(())
}

fn is_already_topo_fast_path(nodes: &[u32], dep_of: &[u32]) -> bool {
    nodes.iter().enumerate().all(|(u_pos, &nid)| {
        let d = dep_of[nid as usize];
        d == u32::MAX || (d as usize) < u_pos
    })
}

fn build_linear_capture_region(n: usize) -> DagRegion {
    let nodes: Vec<usize> = (0..n).rev().collect();
    let direct: Vec<Vec<usize>> = (0..n)
        .map(|i| {
            if i > 0 && i % 2 == 1 {
                vec![i - 1]
            } else {
                vec![]
            }
        })
        .collect();
    let keypath: Vec<Vec<usize>> = (0..n)
        .map(|i| {
            if i >= 2 && i % 4 == 0 {
                vec![i - 2]
            } else {
                vec![]
            }
        })
        .collect();
    let capture: Vec<Vec<usize>> = (0..n)
        .map(|i| {
            if i > 0 && i % 2 == 0 {
                vec![i - 1]
            } else {
                vec![]
            }
        })
        .collect();
    DagRegion {
        nodes,
        direct,
        keypath,
        capture,
        results: vec![n - 1],
    }
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!("{label}: work_ratio {:.2}x out of range", rep.work_ratio).into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work_ratio {:.2}x > preferred",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_zir_hash_captures_topo_1x_to_8x_scaling() -> TestRes {
    let fast = check_scaling(
        "topo_fast_path_zero_alloc",
        4_096,
        RUNS,
        |n| {
            let nodes: Vec<u32> = (0..n as u32).collect();
            let dep_of: Vec<u32> = (0..n as u32)
                .map(|i| if i == 0 { u32::MAX } else { i - 1 })
                .collect();
            (nodes, dep_of)
        },
        |(nodes, dep_of)| {
            black_box(is_already_topo_fast_path(
                black_box(nodes),
                black_box(dep_of),
            ))
        },
    )?;
    fast.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("topo_fast_path_zero_alloc", &fast)?;

    let topo_hash = check_scaling(
        "topo_sort_and_blake3_hash_linear",
        512,
        RUNS,
        build_linear_capture_region,
        |reg| {
            let ord = topo_order_with_fast_path(black_box(reg))
                .unwrap_or_else(|e| unreachable!("topo_sort failed: {e}"));
            let (_, digest) = blake3_eval_order(reg, &ord);
            black_box(digest)
        },
    )?;
    topo_hash.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("topo_sort_and_blake3_hash_linear", &topo_hash)
}

#[test]
fn pmu_zir_hash_captures_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        256,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        256,
        RUNS,
        |n| n,
        |&n| black_box(vec![0x5Au8; n].len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero = check_scaling(
        "neg_ctrl_missing_alloc",
        1_024,
        RUNS,
        |n| n,
        |&n| black_box((0..n).fold(0u64, |acc, i| acc.wrapping_add(i as u64))),
    )?;
    assert!(zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
