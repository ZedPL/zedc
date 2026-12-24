//! Zero-trust Lean 4 (`--trust=0`) verification, executable Rust mirror conformance,
//! and Core-0 hardware-PMU `1x -> 8x` scaling tests for
//! `verify/lean/ZedVerify/ReadFacetUnicodeNormSound.lean`.

#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const CONST_HARD_LIMIT: f64 = 1.5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StrFacetOp {
    Chars,
    Nfc,
    Nfd,
    Nfkc,
    Nfkd,
}

impl StrFacetOp {
    const fn is_norm(self) -> bool {
        !matches!(self, Self::Chars)
    }
    const fn is_compat(self) -> bool {
        matches!(self, Self::Nfkc | Self::Nfkd)
    }
    const fn is_comp(self) -> bool {
        matches!(self, Self::Nfc | Self::Nfkc)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum FacetVal {
    Str(Vec<u8>),
    Chars(Vec<u32>),
    Err,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum FacetExpr {
    Lit(FacetVal),
    Var(usize),
    Apply(StrFacetOp, Box<FacetExpr>),
}

const fn ccc(cp: u32) -> u8 {
    match cp {
        0x0323 | 0x0327 => 220,
        0x0300 | 0x0301 | 0x0302 | 0x0308 => 230,
        0x0345 => 240,
        _ => 0,
    }
}

fn decomp_one(cp: u32, compat: bool, out: &mut Vec<u32>) {
    match cp {
        0x00E0 => out.extend_from_slice(&[0x61, 0x0300]),
        0x00E9 => out.extend_from_slice(&[0x65, 0x0301]),
        0x1EB9 => out.extend_from_slice(&[0x65, 0x0323]),
        0x1EBF => out.extend_from_slice(&[0x65, 0x0302, 0x0301]),
        0x00C7 => out.extend_from_slice(&[0x43, 0x0327]),
        0xAC01 => out.extend_from_slice(&[0x1100, 0x1161, 0x11A8]),
        0xAC00 => out.extend_from_slice(&[0x1100, 0x1161]),
        0xFB01 if compat => out.extend_from_slice(&[0x66, 0x69]),
        0x00B2 if compat => out.push(0x32),
        0xFF21..=0xFF3A if compat => out.push(cp - 0xFEE0),
        _ => out.push(cp),
    }
}

const fn compose_pair(s: u32, c: u32) -> Option<u32> {
    match (s, c) {
        (0x61, 0x0300) => Some(0x00E0),
        (0x65, 0x0301) => Some(0x00E9),
        (0x65, 0x0323) => Some(0x1EB9),
        (0x43, 0x0327) => Some(0x00C7),
        (0x1100, 0x1161) => Some(0xAC00),
        (0xAC00, 0x11A8) => Some(0xAC01),
        _ => None,
    }
}

fn canon_order(buf: &mut [u32]) {
    for i in 1..buf.len() {
        let mut j = i;
        while j > 0 && ccc(buf[j - 1]) != 0 && ccc(buf[j]) != 0 && ccc(buf[j - 1]) > ccc(buf[j]) {
            buf.swap(j - 1, j);
            j -= 1;
        }
    }
}

fn canon_compose(buf: &mut Vec<u32>) {
    if buf.len() < 2 {
        return;
    }
    let (mut out, mut i) = (Vec::with_capacity(buf.len()), 0usize);
    while i < buf.len() {
        if ccc(buf[i]) != 0 {
            out.push(buf[i]);
            i += 1;
            continue;
        }
        let (mut starter, pos, mut last_ccc) = (buf[i], out.len(), 0u8);
        out.push(starter);
        i += 1;
        while i < buf.len() {
            let (c, cc) = (buf[i], ccc(buf[i]));
            if (last_ccc == 0 || last_ccc < cc)
                && let Some(comp) = compose_pair(starter, c)
            {
                starter = comp;
                out[pos] = comp;
            } else if cc == 0 {
                break;
            } else {
                out.push(c);
                last_ccc = cc;
            }
            i += 1;
        }
    }
    *buf = out;
}

fn norm_scalars(xs: &[u32], op: StrFacetOp) -> Vec<u32> {
    let mut buf = Vec::with_capacity(xs.len());
    for &cp in xs {
        decomp_one(cp, op.is_compat(), &mut buf);
    }
    canon_order(&mut buf);
    if op.is_comp() {
        canon_compose(&mut buf);
    }
    buf
}

fn norm_cow(xs: &[u32], op: StrFacetOp) -> Cow<'_, [u32]> {
    if xs.iter().all(|&cp| cp < 128) {
        Cow::Borrowed(xs)
    } else {
        Cow::Owned(norm_scalars(xs, op))
    }
}

fn encode_utf8(cs: &[u32]) -> Vec<u8> {
    cs.iter()
        .filter_map(|&cp| char::from_u32(cp))
        .collect::<String>()
        .into_bytes()
}

fn decode_chars(bs: &[u8]) -> Option<Vec<u32>> {
    std::str::from_utf8(bs)
        .ok()
        .map(|s| s.chars().map(u32::from).collect())
}

fn eval_facet(fast: bool, op: StrFacetOp, v: &FacetVal) -> FacetVal {
    let FacetVal::Str(bs) = v else {
        return FacetVal::Err;
    };
    let Some(cs) = decode_chars(bs) else {
        return FacetVal::Err;
    };
    if !op.is_norm() {
        return FacetVal::Chars(cs);
    }
    FacetVal::Str(if fast {
        encode_utf8(&norm_cow(&cs, op))
    } else {
        encode_utf8(&norm_scalars(&cs, op))
    })
}

fn eval_expr(env: &[FacetVal], e: &FacetExpr) -> FacetVal {
    match e {
        FacetExpr::Lit(v) => v.clone(),
        FacetExpr::Var(id) => env.get(*id).cloned().unwrap_or(FacetVal::Err),
        FacetExpr::Apply(op, arg) => eval_facet(true, *op, &eval_expr(env, arg)),
    }
}

fn const_fold(e: &FacetExpr) -> FacetExpr {
    match e {
        FacetExpr::Lit(v) => FacetExpr::Lit(v.clone()),
        FacetExpr::Var(id) => FacetExpr::Var(*id),
        FacetExpr::Apply(op, arg) => match const_fold(arg) {
            FacetExpr::Lit(v) => FacetExpr::Lit(eval_facet(false, *op, &v)),
            FacetExpr::Apply(io, ia) if *op == io && op.is_norm() => FacetExpr::Apply(*op, ia),
            other => FacetExpr::Apply(*op, Box::new(other)),
        },
    }
}

fn resolve_lean_bin() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    [("ELAN_HOME", "bin/lean"), ("HOME", ".elan/bin/lean")]
        .into_iter()
        .filter_map(|(v, rel)| std::env::var_os(v).map(|b| PathBuf::from(b).join(rel)))
        .find(|p| p.is_file())
}

fn strip_lean_comments(src: &str) -> String {
    let (b, mut out, mut i, mut d) = (src.as_bytes(), String::with_capacity(src.len()), 0, 0usize);
    while i < b.len() {
        match (d, b[i], b.get(i + 1).copied().unwrap_or(0)) {
            (_, b'/', b'-') => (d, i) = (d + 1, i + 2),
            (n, b'-', b'/') if n > 0 => (d, i) = (n - 1, i + 2),
            (n, b'\n', _) if n > 0 => (out.push('\n'), i += 1).0,
            (n, _, _) if n > 0 => i += 1,
            (0, b'-', b'-') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            _ => (out.push(b[i] as char), i += 1).0,
        }
    }
    out
}

fn assert_linear(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio.is_finite() && rep.work_ratio > 0.0 && rep.work_ratio < HARD_LIMIT_RATIO
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!("[bench] note: {label} > {PREFERRED_RATIO:.2}x");
    }
    assert!(
        !rep.bytes_ratio
            .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO)
    );
    Ok(())
}

#[test]
fn lean_readfacet_unicode_norm_passes_zero_trust_and_hygiene_check() -> TestRes {
    let lean_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/ReadFacetUnicodeNormSound.lean");
    let raw = fs::read_to_string(&lean_path)?;
    assert!(raw.lines().count() <= 500, "Lean file exceeds 500 LOC");
    let stripped = strip_lean_comments(&raw);
    for bad in "sorry|admit|axiom |unsafe |opaque |native_decide|sorryAx|Lean.ofReduceBool|Lean.trustCompiler|debug.skipKernelTC|partial def|@[implemented_by|@[extern".split('|') {
        assert!(!stripped.contains(bad), "forbidden Lean bypass `{bad}`");
    }
    let thms: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        thms.len() >= 26,
        "expected >= 26 theorems, got {}",
        thms.len()
    );
    for thm in &thms {
        assert!(
            raw.contains(&format!(
                "#print axioms ZedVerify.ReadFacetUnicodeNormSound.{thm}"
            )),
            "missing axiom guard `{thm}`"
        );
    }
    let lean_bin = resolve_lean_bin().ok_or("lean binary not found")?;
    let out = Command::new(&lean_bin)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&lean_path)
        .output()?;
    assert!(
        out.status.success(),
        "lean failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(!String::from_utf8_lossy(&out.stdout).contains("sorryAx"));
    Ok(())
}

#[test]
fn rust_mirror_norm_idempotence_ascii_utf8_and_const_fold() {
    use StrFacetOp::*;
    let norm_ops = [Nfc, Nfd, Nfkc, Nfkd];
    let samples: &[&[u32]] = &[
        &[],
        &[0x61, 0x62, 0x7A],
        &[0x65, 0x0301, 0x0323],
        &[0x65, 0x0323, 0x0301],
        &[0x00E9, 0x0323],
        &[0x1EB9, 0x0301],
        &[0x1100, 0x1161, 0x11A8],
        &[0xAC01, 0xFB01, 0xFF21, 0x00B2],
    ];
    for &xs in samples {
        for op in norm_ops {
            let n1 = norm_scalars(xs, op);
            assert_eq!(norm_scalars(&n1, op), n1);
            assert_eq!(norm_cow(xs, op).as_ref(), n1.as_slice());
        }
        assert_eq!(
            norm_scalars(&norm_scalars(xs, Nfc), Nfd),
            norm_scalars(xs, Nfd)
        );
        assert_eq!(
            norm_scalars(&norm_scalars(xs, Nfkc), Nfkd),
            norm_scalars(xs, Nfkd)
        );
    }
    assert_eq!(
        norm_scalars(&[0x65, 0x0301, 0x0323], Nfc),
        norm_scalars(&[0x65, 0x0323, 0x0301], Nfc)
    );
    let ascii: Vec<u32> = b"ZedPL-ReadFacet-ASCII"
        .iter()
        .map(|&b| u32::from(b))
        .collect();
    for op in norm_ops {
        assert!(matches!(norm_cow(&ascii, op), Cow::Borrowed(_)));
    }
    let sc = vec![
        0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x1_0000, 0x10_FFFF,
    ];
    assert_eq!(decode_chars(&encode_utf8(&sc)), Some(sc));
    let bads: &[&[u8]] = &[
        &[0x80],
        &[0xC0, 0xAF],
        &[0xE0, 0x80, 0xAF],
        &[0xED, 0xA0, 0x80],
        &[0xF0, 0x80, 0x80, 0x80],
        &[0xF4, 0x90, 0x80, 0x80],
    ];
    assert!(bads.iter().all(|b| decode_chars(b).is_none()));
    let env = vec![
        FacetVal::Str("e\u{0301}\u{0323}ﬁＡ".as_bytes().to_vec()),
        FacetVal::Str(b"plain-ascii".to_vec()),
    ];
    for op in [Chars, Nfc, Nfd, Nfkc, Nfkd] {
        let lit = FacetExpr::Apply(op, Box::new(FacetExpr::Lit(env[0].clone())));
        assert_eq!(eval_expr(&env, &const_fold(&lit)), eval_expr(&env, &lit));
        let nested = FacetExpr::Apply(
            op,
            Box::new(FacetExpr::Apply(op, Box::new(FacetExpr::Var(0)))),
        );
        let folded = const_fold(&nested);
        assert_eq!(eval_expr(&env, &folded), eval_expr(&env, &nested));
        if op.is_norm() {
            assert_eq!(folded, FacetExpr::Apply(op, Box::new(FacetExpr::Var(0))));
            let asc = FacetExpr::Apply(op, Box::new(FacetExpr::Lit(env[1].clone())));
            assert_eq!(const_fold(&asc), FacetExpr::Lit(env[1].clone()));
        }
    }
}

#[test]
fn pmu_readfacet_unicode_norm_1x_to_8x_scaling() -> TestRes {
    use StrFacetOp::*;
    let ascii_rep = check_scaling(
        "readfacet_ascii_fastpath_zero_alloc_4k_to_32k",
        4096,
        RUNS,
        |n| (0..n).map(|i| 0x20 + (i as u32 % 95)).collect::<Vec<u32>>(),
        |xs| {
            let cow = norm_cow(xs, Nfc);
            black_box((matches!(cow, Cow::Borrowed(_)), cow.len()))
        },
    )?;
    ascii_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear("readfacet_ascii_fastpath_zero_alloc_4k_to_32k", &ascii_rep)?;

    let utf8_rep = check_scaling(
        "readfacet_utf8_chars_roundtrip_4k_to_32k",
        4096,
        RUNS,
        |n| {
            "aé€🦀"
                .as_bytes()
                .iter()
                .copied()
                .cycle()
                .take(n - (n % 10))
                .collect::<Vec<u8>>()
        },
        |bs| {
            let cs = decode_chars(bs).unwrap_or_default();
            black_box((cs.len(), encode_utf8(&cs).len()))
        },
    )?;
    utf8_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("readfacet_utf8_chars_roundtrip_4k_to_32k", &utf8_rep)?;

    let norm_rep = check_scaling(
        "readfacet_nfc_decomposed_combining_1k_to_8k",
        1024,
        RUNS,
        |n| {
            let p = [
                0x65u32, 0x0301, 0x0323, 0x61, 0x0300, 0x1100, 0x1161, 0x11A8,
            ];
            (0..n).map(|i| p[i % p.len()]).collect::<Vec<u32>>()
        },
        |xs| black_box(norm_scalars(xs, Nfc).len()),
    )?;
    norm_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("readfacet_nfc_decomposed_combining_1k_to_8k", &norm_rep)?;

    let o1_rep = check_scaling(
        "readfacet_compose_pair_and_ccc_o1_lookup",
        4096,
        RUNS,
        |n| (0..n).map(|i| 0x61 + (i as u32 % 26)).collect::<Vec<u32>>(),
        |xs| black_box((compose_pair(xs[xs.len() / 2], 0x0300), ccc(0x0301))),
    )?;
    o1_rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: CONST_HARD_LIMIT,
    })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_lcg",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 0x1234_5678_9ABC_DEF0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add((i ^ j) as u64 | 1);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u8; n]),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let zero = check_scaling(
        "neg_ctrl_zero_alloc",
        1024,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i as u64 | 1);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        zero.assert_work(WorkExpectation::Sublinear {
            max_ratio: CONST_HARD_LIMIT
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
