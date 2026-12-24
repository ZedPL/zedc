//! Zero-trust Lean 4 gate, `ElseHandle` `skip(1)` conformance, ZIR witness,
//! and Core-0 PMU scaling for `verify/lean/ZedVerify/SsaThetaElseHandleSound.lean`.

#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::slice;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal as ZirConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/SsaThetaElseHandleSound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    [".elan/bin/lean", ".local/lean436/bin/lean"]
        .into_iter()
        .map(|r| home.join(r))
        .find(|c| c.is_file())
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
fn lean_ssa_theta_elsehandle_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read SsaThetaElseHandleSound.lean");
    let stripped = strip_lean_comments(&raw);
    let bad = concat!(
        "sorry|admit|axiom |unsafe |opaque |native_decide|sorryAx|",
        "Lean.ofReduceBool|Lean.trustCompiler|debug.skipKernelTC|",
        "partial def|@[implemented_by|@[extern",
    );
    for tok in bad.split('|') {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }
    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 32, "expected >= 32 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.SsaThetaElseHandleSound.{thm}");
        assert!(stripped.contains(&needle), "missing guard for `{thm}`");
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Val {
    Unit,
    Int(i64),
    Atom(u32, i64),
    Array(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ElseChild {
    Body,
    Handler(usize),
    DefaultArm,
}

impl ElseChild {
    fn param_skip(self) -> usize {
        usize::from(!matches!(self, Self::Body))
    }

    fn resolve_origin(self, inputs: &[u32], param_idx: usize) -> Option<u32> {
        match self {
            Self::Body => inputs.get(param_idx).copied(),
            Self::Handler(_) | Self::DefaultArm => param_idx
                .checked_sub(1)
                .and_then(|k| inputs.get(k).copied()),
        }
    }
}

#[derive(Clone, Debug)]
struct HandlerRegion {
    atom_param: u32,
    cap_params: Vec<u32>,
}

#[derive(Clone, Debug)]
struct ElseHandleModel {
    inputs: Vec<u32>,
    body_params: Vec<u32>,
    handlers: Vec<HandlerRegion>,
}

#[derive(Clone, Debug)]
enum RegionExpr {
    Var(u32),
    Add(Box<RegionExpr>, Box<RegionExpr>),
    AtomPayload(Box<RegionExpr>),
}

fn eval_expr(env: &HashMap<u32, Val>, expr: &RegionExpr) -> Val {
    match expr {
        RegionExpr::Var(x) => env.get(x).copied().unwrap_or(Val::Unit),
        RegionExpr::Add(a, b) => match (eval_expr(env, a), eval_expr(env, b)) {
            (Val::Int(x), Val::Int(y)) => Val::Int(x.wrapping_add(y)),
            _ => Val::Unit,
        },
        RegionExpr::AtomPayload(e) => match eval_expr(env, e) {
            Val::Atom(_, p) => Val::Int(p),
            _ => Val::Unit,
        },
    }
}

fn subst_expr(aliases: &HashMap<u32, u32>, expr: &RegionExpr) -> RegionExpr {
    match expr {
        RegionExpr::Var(x) => RegionExpr::Var(aliases.get(x).copied().unwrap_or(*x)),
        RegionExpr::Add(a, b) => RegionExpr::Add(
            Box::new(subst_expr(aliases, a)),
            Box::new(subst_expr(aliases, b)),
        ),
        RegionExpr::AtomPayload(e) => RegionExpr::AtomPayload(Box::new(subst_expr(aliases, e))),
    }
}

fn bind_handler_env(
    outer: &HashMap<u32, Val>,
    inputs: &[u32],
    h: &HandlerRegion,
    atom_val: Val,
) -> HashMap<u32, Val> {
    let mut env = outer.clone();
    env.insert(h.atom_param, atom_val);
    for (&p, &inp) in h.cap_params.iter().zip(inputs.iter()) {
        env.insert(p, outer.get(&inp).copied().unwrap_or(Val::Unit));
    }
    env
}

fn record_handler_aliases_skip1(inputs: &[u32], h: &HandlerRegion) -> HashMap<u32, u32> {
    h.cap_params
        .iter()
        .copied()
        .zip(inputs.iter().copied())
        .collect()
}

fn buggy_record_handler_aliases(inputs: &[u32], h: &HandlerRegion) -> HashMap<u32, u32> {
    std::iter::once(h.atom_param)
        .chain(h.cap_params.iter().copied())
        .zip(inputs.iter().copied())
        .collect()
}

fn detach_dead_captures(used: &[bool], node: &ElseHandleModel, unit_id: u32) -> Vec<u32> {
    let is_used = |p: Option<&u32>| {
        p.and_then(|&id| used.get(id as usize))
            .copied()
            .unwrap_or(false)
    };
    node.inputs
        .iter()
        .enumerate()
        .map(|(c, &inp)| {
            let live = is_used(node.body_params.get(c))
                || node.handlers.iter().any(|h| is_used(h.cap_params.get(c)));
            if live { inp } else { unit_id }
        })
        .collect()
}

#[test]
fn else_handle_skip1_soundness_and_negative_controls() {
    let inputs = vec![10, 11];
    let handler = HandlerRegion {
        atom_param: 20,
        cap_params: vec![21, 22],
    };
    let node = ElseHandleModel {
        inputs: inputs.clone(),
        body_params: vec![30, 31],
        handlers: vec![handler.clone()],
    };
    let atom_val = Val::Atom(7, 123);
    let env: HashMap<u32, Val> = [(10, Val::Array(42)), (11, Val::Int(99))].into();

    assert_eq!(ElseChild::Handler(0).resolve_origin(&inputs, 0), None);
    assert_eq!(ElseChild::DefaultArm.resolve_origin(&inputs, 0), None);
    for c in 0..inputs.len() {
        for child in [
            ElseChild::Body,
            ElseChild::Handler(0),
            ElseChild::DefaultArm,
        ] {
            assert_eq!(
                child.resolve_origin(&inputs, child.param_skip() + c),
                Some(inputs[c])
            );
        }
    }
    let h_env = bind_handler_env(&env, &inputs, &handler, atom_val);
    assert_eq!(
        (h_env[&20], h_env[&21], h_env[&22]),
        (atom_val, Val::Array(42), Val::Int(99))
    );

    let aliases = record_handler_aliases_skip1(&inputs, &handler);
    assert!(!aliases.contains_key(&20));
    let mut atom_only = env.clone();
    atom_only.insert(20, atom_val);
    let expr = RegionExpr::Add(
        Box::new(RegionExpr::AtomPayload(Box::new(RegionExpr::Var(20)))),
        Box::new(RegionExpr::Var(22)),
    );
    assert_eq!(
        eval_expr(&atom_only, &subst_expr(&aliases, &expr)),
        Val::Int(222)
    );
    assert_eq!(eval_expr(&h_env, &expr), Val::Int(222));

    let mut used = vec![false; 64];
    (used[20], used[22]) = (true, true);
    let detached = detach_dead_captures(&used, &node, 999);
    assert_eq!(detached, vec![999, 11]);
    let det_env = bind_handler_env(&env, &detached, &handler, atom_val);
    assert_eq!(eval_expr(&det_env, &expr), eval_expr(&h_env, &expr));

    let buggy = buggy_record_handler_aliases(&inputs, &handler);
    assert_ne!(
        std::mem::discriminant(&env[&buggy[&20]]),
        std::mem::discriminant(&h_env[&20])
    );
    let atom_expr = RegionExpr::AtomPayload(Box::new(RegionExpr::Var(20)));
    assert_ne!(
        eval_expr(&atom_only, &subst_expr(&buggy, &atom_expr)),
        eval_expr(&h_env, &atom_expr)
    );
    let cap0 = RegionExpr::Var(21);
    assert_ne!(
        eval_expr(&atom_only, &subst_expr(&buggy, &cap0)),
        eval_expr(&h_env, &cap0)
    );
}

#[test]
fn zir_else_handle_skip1_structural_witness() -> BenchRes {
    let (mut interner, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let (nf, fi, fu) = (
        interner.intern("notFound"),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::unknown(),
    );
    let ps = |f: EdgeFact| ParamSpec {
        name: None,
        fact: f,
    };
    let (_, body, params) = b.begin_function(
        interner.intern("else_skip1"),
        &[ps(fi.clone()), ps(fi.clone())],
        true,
        sp,
    )?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ps(fi.clone()), ps(fi.clone())])?;
    let (_, b_sum) = b.emit_prim(eb, PrimOp::Add, &[ebp[0], ebp[1]], fi.clone(), sp)?;
    b.set_region_results(eb, &[b_sum])?;

    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[ps(fu.clone()), ps(fi.clone()), ps(fi.clone())],
    )?;
    let (_, h_sum) = b.emit_prim(eh, PrimOp::Add, &[ehp[1], ehp[2]], fi.clone(), sp)?;
    b.set_region_results(eh, &[h_sum])?;

    let (da, dap) = b.create_region(
        RegionKind::ElseHandler,
        &[ps(fu), ps(fi.clone()), ps(fi.clone())],
    )?;
    let (_, c1) = b.emit_const(da, ZirConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, d_sum) = b.emit_prim(da, PrimOp::Add, &[dap[1], c1], fi.clone(), sp)?;
    b.set_region_results(da, &[d_sum])?;

    let arm = [ElseArm {
        atom: nf,
        handler: eh,
    }];
    let (_, eo) = b.emit_else_handle(
        body,
        eb,
        &arm,
        Some(da),
        &[params[0], params[1]],
        slice::from_ref(&fi),
        sp,
    )?;
    b.emit_return(body, &[eo[0]], sp)?;
    b.set_region_results(body, &[eo[0]])?;
    validate_module(&b.finish())?;
    Ok(())
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!(
            "{label}: bytes {:?} >= {HARD_LIMIT_RATIO:.2}x",
            rep.bytes_ratio
        )
        .into());
    }
    Ok(())
}

#[test]
fn pmu_else_handle_skip1_o1_and_linear_scaling() -> BenchRes {
    let rep_o1 = check_scaling(
        "else_handle_resolve_origin_o1_4k_to_32k",
        4_096,
        RUNS,
        |n| (0..n as u32).collect::<Vec<u32>>(),
        |inputs| {
            let (mut acc, mut idx) = (0u64, 1usize);
            for _ in 0..4_096 {
                let q = 1 + (idx % inputs.len());
                acc = acc.wrapping_add(u64::from(
                    ElseChild::Handler(0).resolve_origin(inputs, q).unwrap_or(0),
                ));
                idx = idx.wrapping_mul(6364136223846793005).wrapping_add(1);
            }
            black_box(acc)
        },
    )?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    let rep_detach = check_scaling(
        "else_handle_detach_dead_captures_4k_to_32k",
        4_096,
        RUNS,
        |n| {
            let inputs: Vec<u32> = (0..n as u32).collect();
            let body_params: Vec<u32> = (n as u32..2 * n as u32).collect();
            let cap_params: Vec<u32> = (2 * n as u32 + 1..3 * n as u32 + 1).collect();
            let mut used = vec![false; 3 * n + 2];
            for (i, &p) in cap_params.iter().enumerate() {
                if i % 2 == 0 {
                    used[p as usize] = true;
                }
            }
            let h = HandlerRegion {
                atom_param: 2 * n as u32,
                cap_params,
            };
            (
                used,
                ElseHandleModel {
                    inputs,
                    body_params,
                    handlers: vec![h],
                },
            )
        },
        |(used, node)| black_box(detach_dead_captures(used, node, u32::MAX).len()),
    )?;
    rep_detach.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("else_handle_detach_dead_captures_4k_to_32k", &rep_detach)?;

    let rep_alias = check_scaling(
        "else_handle_skip1_alias_map_2k_to_16k",
        2_048,
        RUNS,
        |n| {
            let inputs: Vec<u32> = (0..n as u32).collect();
            let cap_params = (n as u32 + 1..2 * n as u32 + 1).collect();
            (
                inputs,
                HandlerRegion {
                    atom_param: n as u32,
                    cap_params,
                },
            )
        },
        |(inputs, handler)| black_box(record_handler_aliases_skip1(inputs, handler).len()),
    )?;
    rep_alias.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("else_handle_skip1_alias_map_2k_to_16k", &rep_alias)
}

#[test]
fn pmu_else_handle_skip1_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut state = 0x9E37_79B9_7F4A_7C15u64;
            for i in 0..n {
                for j in 0..n {
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add((i ^ j) as u64);
                }
            }
            black_box(state)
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
