//! Zero-trust Lean 4 (`--trust=0`) gate, `zed_ds` Tarjan SCC + shortest-cycle
//! witness conformance, compile-order invariance, and Core-0 hardware-PMU
//! `1x -> 8x` scaling + negative controls for
//! `verify/lean/ZedVerify/TarjanSccImportDag.lean`.

#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_ds::{DiGraph, DiGraphBuilder, NodeId, SccResult, tarjan_scc, topo_sort};
use zed_hash::{Digest, Domain, Hasher};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const CONST_HARD_LIMIT: f64 = 1.5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/TarjanSccImportDag.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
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
    let (mut out, mut i, mut depth) = (String::with_capacity(src.len()), 0usize, 0usize);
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

#[test]
fn lean_tarjan_scc_import_dag_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path)?;
    assert!(raw.lines().count() <= 500, "Lean proof must be <= 500 LOC");
    let stripped = strip_lean_comments(&raw);
    let banned = [
        "sorry",
        "admit",
        "axiom ",
        "unsafe ",
        "opaque ",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "debug.skipKernelTC",
        "partial def",
        "@[implemented_by",
        "@[extern",
    ];
    for tok in banned {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 30, "expected >= 30 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.TarjanSccImportDag.{thm}");
        assert!(stripped.contains(&needle), "missing guard for `{thm}`");
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    if let Some(lean) = find_lean_binary() {
        let out = Command::new(&lean)
            .args(["--trust=0", "-DwarningAsError=true"])
            .arg(&path)
            .output()?;
        assert!(
            out.status.success(),
            "lean --trust=0 failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
    Ok(())
}

fn build_graph(n: usize, edges: &[(usize, usize)]) -> DiGraph {
    let mut b = DiGraphBuilder::with_nodes(n);
    for &(u, v) in edges {
        b.add_edge(
            NodeId(u32::try_from(u).unwrap_or(u32::MAX)),
            NodeId(u32::try_from(v).unwrap_or(u32::MAX)),
        );
    }
    b.build()
}

fn has_edge(g: &DiGraph, u: usize, v: usize) -> bool {
    let uid = NodeId(u32::try_from(u).unwrap_or(u32::MAX));
    let vid = NodeId(u32::try_from(v).unwrap_or(u32::MAX));
    g.successors(uid).contains(&vid)
}

fn reachable(g: &DiGraph, start: usize) -> Vec<bool> {
    let mut seen = vec![false; g.node_count()];
    let mut q = VecDeque::new();
    seen[start] = true;
    q.push_back(start);
    while let Some(u) = q.pop_front() {
        let uid = NodeId(u32::try_from(u).unwrap_or(u32::MAX));
        for &v in g.successors(uid) {
            if !seen[v.index()] {
                seen[v.index()] = true;
                q.push_back(v.index());
            }
        }
    }
    seen
}

fn verify_cycle_witness(g: &DiGraph, w: &[usize]) -> bool {
    if w.len() < 2 || w.first() != w.last() {
        return false;
    }
    w.windows(2).all(|pair| has_edge(g, pair[0], pair[1]))
}

fn shortest_cycle_from(g: &DiGraph, scc: &SccResult, start: usize) -> Option<Vec<usize>> {
    if has_edge(g, start, start) {
        return Some(vec![start, start]);
    }
    let n = g.node_count();
    let target_comp = scc.component_of[start];
    let mut seen = vec![false; n];
    let mut prev = vec![usize::MAX; n];
    let mut q = VecDeque::new();
    seen[start] = true;
    q.push_back(start);
    let mut closing = None;
    'bfs: while let Some(u) = q.pop_front() {
        let uid = NodeId(u32::try_from(u).unwrap_or(u32::MAX));
        for &vid in g.successors(uid) {
            let v = vid.index();
            if v == u || scc.component_of[v] != target_comp {
                continue;
            }
            if v == start {
                closing = Some(u);
                break 'bfs;
            }
            if !seen[v] {
                seen[v] = true;
                prev[v] = u;
                q.push_back(v);
            }
        }
    }
    let mut cur = closing?;
    let mut rev = vec![cur];
    while cur != start {
        cur = prev[cur];
        rev.push(cur);
    }
    rev.reverse();
    rev.push(start);
    Some(rev)
}

fn eval_dag_in_order(g: &DiGraph, order: &[NodeId], seeds: &[u64], out: &mut [Digest]) {
    let rev = g.reverse();
    for &uid in order {
        let m = uid.index();
        let mut h = Hasher::new(Domain::Module);
        h.write_tag(0xC1);
        h.write_u64(seeds[m]);
        for &dep in rev.successors(uid) {
            h.write_digest(out[dep.index()]);
        }
        out[m] = h.finish();
    }
}

#[test]
fn tarjan_scc_partition_and_condensation_dag_conformance() -> TestRes {
    let edges = [
        (0, 1),
        (1, 2),
        (2, 0),
        (2, 3),
        (3, 4),
        (4, 3),
        (4, 5),
        (5, 6),
        (6, 7),
        (5, 7),
    ];
    let g = build_graph(8, &edges);
    let scc = tarjan_scc(&g);
    assert!(!scc.is_dag(&g));

    let reach: Vec<Vec<bool>> = (0..8).map(|u| reachable(&g, u)).collect();
    for u in 0..8 {
        for v in 0..8 {
            let mut_reach = reach[u][v] && reach[v][u];
            assert_eq!(scc.component_of[u] == scc.component_of[v], mut_reach);
        }
    }
    for &(u, v) in &edges {
        if scc.component_of[u] != scc.component_of[v] {
            assert!(scc.component_of[v] < scc.component_of[u]);
        }
    }

    let perm = [5usize, 7, 3, 0, 6, 2, 4, 1];
    let p_edges: Vec<(usize, usize)> = edges.iter().map(|&(u, v)| (perm[u], perm[v])).collect();
    let gp = build_graph(8, &p_edges);
    let scc_p = tarjan_scc(&gp);
    for u in 0..8 {
        for v in 0..8 {
            assert_eq!(
                scc.component_of[u] == scc.component_of[v],
                scc_p.component_of[perm[u]] == scc_p.component_of[perm[v]]
            );
        }
    }
    Ok(())
}

#[test]
fn shortest_cycle_witness_and_compile_order_invariance() -> TestRes {
    let chord = build_graph(3, &[(0, 1), (1, 0), (1, 2), (2, 0)]);
    let chord_scc = tarjan_scc(&chord);
    let w = shortest_cycle_from(&chord, &chord_scc, 0).ok_or("expected cycle")?;
    assert_eq!(w, vec![0, 1, 0]);
    assert!(verify_cycle_witness(&chord, &w));
    for &x in &w {
        assert_eq!(chord_scc.component_of[x], chord_scc.component_of[0]);
    }
    assert!(topo_sort(&chord).is_err());

    let self_g = build_graph(2, &[(0, 0), (0, 1)]);
    let self_scc = tarjan_scc(&self_g);
    assert!(!self_scc.is_dag(&self_g));
    let sw = shortest_cycle_from(&self_g, &self_scc, 0).ok_or("expected self-loop")?;
    assert_eq!(sw, vec![0, 0]);
    assert!(verify_cycle_witness(&self_g, &sw));

    let dag = build_graph(6, &[(0, 2), (0, 3), (1, 3), (2, 4), (3, 4), (4, 5)]);
    let dag_scc = tarjan_scc(&dag);
    assert!(dag_scc.is_dag(&dag));
    let kahn = topo_sort(&dag).map_err(|c| format!("unexpected cycle: {c:?}"))?;
    let mut rev_tarjan: Vec<NodeId> = dag_scc.components.iter().rev().map(|c| c[0]).collect();
    assert_eq!(rev_tarjan.len(), 6);
    let seeds = [11u64, 22, 33, 44, 55, 66];
    let (mut out_kahn, mut out_tarjan) = ([Digest::ZERO; 6], [Digest::ZERO; 6]);
    eval_dag_in_order(&dag, &kahn, &seeds, &mut out_kahn);
    eval_dag_in_order(&dag, &rev_tarjan, &seeds, &mut out_tarjan);
    assert_eq!(out_kahn, out_tarjan);

    rev_tarjan.swap(0, 1);
    let mut out_swapped = [Digest::ZERO; 6];
    eval_dag_in_order(&dag, &rev_tarjan, &seeds, &mut out_swapped);
    assert_eq!(out_kahn, out_swapped);
    Ok(())
}

#[test]
fn fail_closed_negative_controls() -> TestRes {
    let self_g = build_graph(1, &[(0, 0)]);
    assert!(!tarjan_scc(&self_g).is_dag(&self_g));
    let cyc = topo_sort(&self_g).err().ok_or("self-loop must fail")?;
    assert_eq!(cyc, vec![NodeId(0), NodeId(0)]);

    let two_cyc = build_graph(2, &[(0, 1), (1, 0)]);
    assert!(!tarjan_scc(&two_cyc).is_dag(&two_cyc));
    let cyc2 = topo_sort(&two_cyc).err().ok_or("2-cycle must fail")?;
    let cyc2_idx: Vec<usize> = cyc2.iter().map(|n| n.index()).collect();
    assert!(verify_cycle_witness(&two_cyc, &cyc2_idx));

    let chord = build_graph(3, &[(0, 1), (1, 0), (1, 2), (2, 0)]);
    assert!(!verify_cycle_witness(&chord, &[0, 2, 0]));
    assert!(!verify_cycle_witness(&chord, &[0]));
    assert!(!verify_cycle_witness(&chord, &[0, 1, 2]));
    Ok(())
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
        return Err(format!(
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    if rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

fn layered_scc_graph(n: usize) -> DiGraph {
    let mut b = DiGraphBuilder::with_nodes(n);
    for i in 0..n {
        let u = NodeId(u32::try_from(i).unwrap_or(u32::MAX));
        if i + 1 < n {
            b.add_edge(u, NodeId(u32::try_from(i + 1).unwrap_or(u32::MAX)));
        }
        if i % 4 == 3 {
            b.add_edge(u, NodeId(u32::try_from(i - 3).unwrap_or(u32::MAX)));
        }
    }
    b.build()
}

#[test]
fn pmu_tarjan_scc_and_compile_order_linear_scaling() -> TestRes {
    let scc_rep = check_scaling(
        "tarjan_scc_import_dag_256_to_2048",
        256,
        RUNS,
        layered_scc_graph,
        |g| black_box(tarjan_scc(g).components.len()),
    )?;
    scc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("tarjan_scc_import_dag_256_to_2048", &scc_rep)?;

    let compile_rep = check_scaling(
        "topo_compile_order_eval_512_to_4096",
        512,
        RUNS,
        |n| {
            let mut b = DiGraphBuilder::with_nodes(n);
            for i in 1..n {
                b.add_edge(
                    NodeId(u32::try_from(i - 1).unwrap_or(u32::MAX)),
                    NodeId(u32::try_from(i).unwrap_or(u32::MAX)),
                );
            }
            let g = b.build();
            let rev = g.reverse();
            let order: Vec<NodeId> = (0..n)
                .map(|i| NodeId(u32::try_from(i).unwrap_or(u32::MAX)))
                .collect();
            let seeds: Vec<u64> = (0..n as u64).map(|i| i.wrapping_mul(0x9E37_79B9)).collect();
            let buf = vec![Digest::ZERO; n];
            (rev, order, seeds, buf)
        },
        |(rev, order, seeds, buf)| {
            let mut acc = 0u64;
            for &uid in order {
                let m = uid.index();
                let mut h = Hasher::new(Domain::Module);
                h.write_tag(0xC1);
                h.write_u64(seeds[m]);
                for &dep in rev.successors(uid) {
                    h.write_digest(buf[dep.index()]);
                }
                let d = h.finish();
                acc = acc.wrapping_add(u64::from(d.as_bytes()[0]));
            }
            black_box(acc)
        },
    )?;
    compile_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("topo_compile_order_eval_512_to_4096", &compile_rep)
}

#[test]
fn pmu_o1_scc_membership_and_negative_controls() -> TestRes {
    let o1_rep = check_scaling(
        "scc_component_lookup_o1_256_to_2048",
        256,
        RUNS,
        |n| tarjan_scc(&layered_scc_graph(n)),
        |scc| {
            let mut same = 0usize;
            for k in 0..256u32 {
                let a = NodeId(k & 63);
                let b = NodeId((k + 1) & 63);
                if scc.component_id(a) == scc.component_id(b) {
                    same += 1;
                }
            }
            black_box(same)
        },
    )?;
    eprintln!(
        "[bench] scc_component_lookup_o1_256_to_2048: {:?} work={:.2}x ({} -> {}) bytes={:?}",
        o1_rep.metric, o1_rep.work_ratio, o1_rep.work_small, o1_rep.work_large, o1_rep.bytes_ratio,
    );
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(o1_rep.work_ratio <= CONST_HARD_LIMIT);

    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_alloc",
        128,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
