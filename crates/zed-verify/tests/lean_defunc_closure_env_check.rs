//! Zero-trust Lean 4 (`--trust=0`) gate, Rust mirror conformance, and Core-0
//! PMU `1x -> 8x` scaling checks for `verify/lean/ZedVerify/DefuncClosureEnv.lean`
//! (asymmetric capture-layout safety, tag-dispatch totality, beta-equivalence).

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const MAX_SWITCH_TAGS: usize = 4;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verify/lean/ZedVerify/DefuncClosureEnv.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    [
        "lean4/bin/lean",
        ".elan/bin/lean",
        ".local/lean436/bin/lean",
    ]
    .into_iter()
    .map(|rel| home.join(rel))
    .find(|p| p.is_file())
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
fn lean_defunc_closure_env_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read DefuncClosureEnv.lean");
    let line_count = raw.lines().count();
    assert!(
        line_count <= 500,
        "DefuncClosureEnv.lean > 500 LOC ({line_count})"
    );
    let stripped = strip_lean_comments(&raw);
    for tok in [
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
    ] {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }
    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        theorems.len() >= 23,
        "expected >= 23 theorems, found {}",
        theorems.len()
    );
    for thm in &theorems {
        assert!(
            stripped.contains(&format!("#print axioms ZedVerify.DefuncClosureEnv.{thm}")),
            "missing `#print axioms` for `{thm}`"
        );
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());
    if let Some(lean) = find_lean_binary() {
        let out = Command::new(&lean)
            .args(["--trust=0", "-DwarningAsError=true"])
            .arg(&path)
            .output()
            .expect("invoke lean --trust=0");
        assert!(
            out.status.success(),
            "lean --trust=0 failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

// --- Executable Rust Mirror of DefuncClosureEnv.lean ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Outcome {
    Ok(i64, u32),
    Fail(u32, u32),
    OutOfFuel,
}

type ClosureBody = fn(&[i64], &[i64], u32) -> Outcome;

#[derive(Clone, Copy)]
struct ClosureSpec {
    param_arity: usize,
    cap_arity: usize,
    body: ClosureBody,
}

fn eval_call(spec: ClosureSpec, caps: &[i64], args: &[i64], fuel: u32) -> Option<Outcome> {
    (args.len() == spec.param_arity && caps.len() == spec.cap_arity)
        .then(|| (spec.body)(args, caps, fuel))
}

fn slot_offset(arities: &[usize], tag: usize) -> usize {
    arities.iter().take(tag).sum()
}

fn slice_env_safe(env: &[i64], off: usize, len: usize) -> Option<&[i64]> {
    env.get(off..off.checked_add(len)?)
}

fn pack_env(arities: &[usize], tag: usize, caps: &[i64], defaults: &[i64]) -> Vec<i64> {
    let (total, off) = (arities.iter().sum::<usize>(), slot_offset(arities, tag));
    let arity = arities.get(tag).copied().unwrap_or(0);
    (0..total)
        .map(|slot| {
            if slot >= off && slot < off + arity {
                caps.get(slot - off).copied().unwrap_or(0)
            } else {
                defaults.get(slot).copied().unwrap_or(0)
            }
        })
        .collect()
}

fn dispatch_packed(
    table: &[ClosureSpec],
    tag: usize,
    env: &[i64],
    args: &[i64],
    fuel: u32,
) -> Option<Outcome> {
    let spec = (2..=MAX_SWITCH_TAGS)
        .contains(&table.len())
        .then(|| table.get(tag))
        .flatten()?;
    if args.len() != spec.param_arity {
        return None;
    }
    let off: usize = table.iter().take(tag).map(|s| s.cap_arity).sum();
    let caps = slice_env_safe(env, off, spec.cap_arity)?;
    Some((spec.body)(args, caps, fuel))
}

fn dispatch_fwd(
    table: &[ClosureSpec],
    cap_pos: &[&[usize]],
    tag: usize,
    fwd: &[i64],
    call_arity: usize,
    fuel: u32,
) -> Option<Outcome> {
    if !(2..=MAX_SWITCH_TAGS).contains(&table.len()) || call_arity > fwd.len() {
        return None;
    }
    let (spec, pos) = (table.get(tag)?, *cap_pos.get(tag)?);
    if call_arity != spec.param_arity || pos.len() != spec.cap_arity || pos.len() > 8 {
        return None;
    }
    let mut cap_buf = [0i64; 8];
    for (dst, &p) in cap_buf.iter_mut().zip(pos.iter()) {
        *dst = *fwd.get(p)?;
    }
    Some((spec.body)(&fwd[..call_arity], &cap_buf[..pos.len()], fuel))
}

fn at(xs: &[i64], i: usize) -> i64 {
    xs.get(i).copied().unwrap_or(0)
}

fn var0(a: &[i64], _: &[i64], f: u32) -> Outcome {
    if f == 0 {
        Outcome::OutOfFuel
    } else {
        Outcome::Ok(at(a, 0).wrapping_add(1), f - 1)
    }
}

fn var1(a: &[i64], c: &[i64], f: u32) -> Outcome {
    if f < 2 {
        Outcome::OutOfFuel
    } else if at(c, 2) == 0 {
        Outcome::Fail(17, f - 2)
    } else {
        Outcome::Ok(
            at(a, 0).wrapping_mul(at(c, 0)).wrapping_add(at(c, 1)),
            f - 2,
        )
    }
}

fn var2(args: &[i64], caps: &[i64], fuel: u32) -> Outcome {
    if fuel == 0 {
        Outcome::OutOfFuel
    } else {
        Outcome::Ok(at(args, 0).wrapping_sub(at(caps, 0)), fuel - 1)
    }
}

fn var3(args: &[i64], caps: &[i64], fuel: u32) -> Outcome {
    if fuel == 0 {
        Outcome::OutOfFuel
    } else {
        Outcome::Ok(
            at(args, 0)
                .wrapping_add(at(caps, 0))
                .wrapping_add(at(caps, 1)),
            fuel - 1,
        )
    }
}

fn asym_table_4() -> [ClosureSpec; 4] {
    let mk = |param_arity, cap_arity, body| ClosureSpec {
        param_arity,
        cap_arity,
        body,
    };
    [
        mk(1, 0, var0),
        mk(1, 3, var1),
        mk(1, 1, var2),
        mk(1, 2, var3),
    ]
}

fn run_pipeline(
    table: &[ClosureSpec],
    arities: &[usize],
    steps: &[(usize, &[i64])],
    defaults: &[i64],
    packed: bool,
    mut acc: i64,
    mut fuel: u32,
) -> Option<Outcome> {
    for &(tag, caps) in steps {
        let out = if packed {
            let env = pack_env(arities, tag, caps, defaults);
            dispatch_packed(table, tag, &env, &[acc], fuel)?
        } else {
            eval_call(*table.get(tag)?, caps, &[acc], fuel)?
        };
        match out {
            Outcome::Ok(v, f) => (acc, fuel) = (v, f),
            other => return Some(other),
        }
    }
    Some(Outcome::Ok(acc, fuel))
}

#[test]
fn asymmetric_packed_fwd_beta_equiv_and_negative_controls() {
    let table = asym_table_4();
    let (arities, defaults) = ([0usize, 3, 1, 2], [9i64; 6]);
    assert_eq!(arities.iter().sum::<usize>(), 6);
    let fwd_vals = [10i64, 3, 5, 1, 7];
    let pos_table: [&[usize]; 4] = [&[], &[1, 2, 3], &[4], &[2, 4]];

    let cases: &[(usize, &[i64], u32, Outcome, bool)] = &[
        (0, &[], 5, Outcome::Ok(11, 4), true),
        (1, &[3, 5, 1], 5, Outcome::Ok(35, 3), true),
        (1, &[3, 5, 0], 5, Outcome::Fail(17, 3), false),
        (1, &[3, 5, 1], 1, Outcome::OutOfFuel, true),
        (2, &[7], 5, Outcome::Ok(3, 4), true),
        (3, &[5, 7], 5, Outcome::Ok(22, 4), true),
    ];
    for &(tag, caps, fuel, expected, check_fwd) in cases {
        let env = pack_env(&arities, tag, caps, &defaults);
        assert_eq!(eval_call(table[tag], caps, &[10], fuel), Some(expected));
        assert_eq!(
            dispatch_packed(&table, tag, &env, &[10], fuel),
            Some(expected)
        );
        if check_fwd {
            assert_eq!(
                dispatch_fwd(&table, &pos_table, tag, &fwd_vals, 1, fuel),
                Some(expected)
            );
        }
        let off = slot_offset(&arities, tag);
        for s in 0..env.len() {
            if s < off || s >= off + arities[tag] {
                let mut mutated = env.clone();
                mutated[s] = -777;
                assert_eq!(
                    dispatch_packed(&table, tag, &mutated, &[10], fuel),
                    Some(expected)
                );
            }
        }
    }
    let steps: &[(usize, &[i64])] = &[(0, &[]), (1, &[3, 5, 1]), (2, &[7]), (3, &[5, 7])];
    for fuel in 0..=8 {
        assert_eq!(
            run_pipeline(&table, &arities, steps, &defaults, true, 10, fuel),
            run_pipeline(&table, &arities, steps, &defaults, false, 10, fuel)
        );
    }

    // Fail-closed negative controls: OOB tag, bad table arity, truncated env, OOB capPos.
    let env0 = pack_env(&arities, 0, &[], &defaults);
    assert_eq!(dispatch_packed(&table, 4, &env0, &[10], 5), None);
    assert_eq!(dispatch_packed(&table[..1], 0, &env0, &[10], 5), None);
    assert_eq!(dispatch_packed(&[table[0]; 5], 0, &env0, &[10], 5), None);
    assert_eq!(dispatch_packed(&table, 1, &[3, 5], &[10], 5), None);
    assert_eq!(dispatch_packed(&table, 0, &env0, &[10, 20], 5), None);
    assert_eq!(slice_env_safe(&[1, 2], 0, 3), None);
    let bad_pos: [&[usize]; 4] = [&[], &[1, 2, 99], &[4], &[2, 4]];
    assert_eq!(dispatch_fwd(&table, &bad_pos, 1, &fwd_vals, 1, 5), None);
    assert_eq!(dispatch_fwd(&table, &pos_table, 4, &fwd_vals, 1, 5), None);
    assert_eq!(dispatch_fwd(&table, &pos_table, 0, &[], 1, 5), None);
}

// --- Core-0 Hardware-PMU 1x -> 8x Scaling & Negative Controls ---

fn assert_linear_report(label: &str, rep: &ScalingReport) -> BenchRes {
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
        return Err(format!("{label}: work_ratio {:.2}x >= limit", rep.work_ratio).into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work_ratio {:.2}x > preferred",
            rep.work_ratio
        );
    }
    if rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio {:?} >= limit", rep.bytes_ratio).into());
    }
    Ok(())
}

#[test]
fn pmu_asymmetric_packed_and_fwd_dispatch_linear_zero_alloc() -> BenchRes {
    let table = asym_table_4();
    let rep_packed = check_scaling(
        "defunc_env_packed_dispatch_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            let (arities, defaults) = ([0usize, 3, 1, 2], [9i64; 6]);
            let envs = [
                pack_env(&arities, 0, &[], &defaults),
                pack_env(&arities, 1, &[3, 5, 1], &defaults),
                pack_env(&arities, 2, &[7], &defaults),
                pack_env(&arities, 3, &[5, 7], &defaults),
            ];
            (envs, (0..n).map(|i| i & 3).collect::<Vec<usize>>())
        },
        |(envs, tags)| {
            let mut acc = 0i64;
            for &t in tags {
                if let Some(Outcome::Ok(v, _)) = dispatch_packed(&table, t, &envs[t], &[acc], 10) {
                    acc = v;
                }
            }
            black_box(acc)
        },
    )?;
    rep_packed.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("defunc_env_packed_dispatch_10k_to_80k", &rep_packed)?;

    let pos_table: [&[usize]; 4] = [&[], &[1, 2, 3], &[4], &[2, 4]];
    let rep_fwd = check_scaling(
        "defunc_env_fwd_dedup_dispatch_10k_to_80k",
        10_000,
        RUNS,
        |n| (0..n).map(|i| i & 3).collect::<Vec<usize>>(),
        |tags| {
            let mut fwd = [0i64, 3, 5, 1, 7];
            for &t in tags {
                if let Some(Outcome::Ok(v, _)) = dispatch_fwd(&table, &pos_table, t, &fwd, 1, 10) {
                    fwd[0] = v;
                }
            }
            black_box(fwd[0])
        },
    )?;
    rep_fwd.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("defunc_env_fwd_dedup_dispatch_10k_to_80k", &rep_fwd)
}

#[test]
fn pmu_pack_env_linear_alloc_and_fail_closed_negative_controls() -> BenchRes {
    let rep_pack = check_scaling(
        "defunc_env_pack_batch_4096_to_32768",
        4_096,
        RUNS,
        |n| (0..n).map(|i| i & 3).collect::<Vec<usize>>(),
        |tags| {
            let (arities, defaults) = ([0usize, 3, 1, 2], [9i64; 6]);
            let mut sum = 0i64;
            for &t in tags {
                let caps: &[i64] = match t {
                    0 => &[],
                    1 => &[3, 5, 1],
                    2 => &[7],
                    _ => &[5, 7],
                };
                let env = pack_env(&arities, t, caps, &defaults);
                sum = sum.wrapping_add(env[slot_offset(&arities, t)]);
            }
            black_box(sum)
        },
    )?;
    rep_pack.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("defunc_env_pack_batch_4096_to_32768", &rep_pack)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic_lcg_fails_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        64,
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
