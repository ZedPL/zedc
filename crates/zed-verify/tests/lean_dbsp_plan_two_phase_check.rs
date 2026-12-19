//! Zero-trust Lean 4 (`--trust=0`) verification, executable Rust mirror conformance,
//! and `zed-benchkit` hardware-PMU `1x -> 8x` scaling tests for
//! `verify/lean/ZedVerify/DbspPlanTwoPhase.lean`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const CONST_HARD_LIMIT: f64 = 1.5;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct ZMap(BTreeMap<i64, i64>);

impl ZMap {
    fn of(pairs: &[(i64, i64)]) -> Self {
        pairs.iter().fold(Self::default(), |mut z, &(k, w)| {
            Self::bump(&mut z.0, k, w);
            z
        })
    }
    fn bump(map: &mut BTreeMap<i64, i64>, k: i64, dw: i64) {
        let next = map.get(&k).copied().unwrap_or(0) + dw;
        if next == 0 {
            map.remove(&k);
        } else {
            map.insert(k, next);
        }
    }
    fn lin(&self, other: &Self, sign: i64) -> Self {
        let mut out = self.0.clone();
        for (&k, &w) in &other.0 {
            Self::bump(&mut out, k, sign * w);
        }
        Self(out)
    }
    fn mul(&self, other: &Self) -> Self {
        let mut out = BTreeMap::new();
        for (&k, &wl) in &self.0 {
            if let Some(&wr) = other.0.get(&k) {
                Self::bump(&mut out, k, wl * wr);
            }
        }
        Self(out)
    }
}

fn alt_neu(a: &ZMap, da: &ZMap, b: &ZMap, db: &ZMap) -> ZMap {
    if da.0.is_empty() && db.0.is_empty() {
        ZMap::default()
    } else {
        da.mul(b).lin(&a.lin(da, 1).mul(db), 1)
    }
}

fn batch_delta(a: &ZMap, da: &ZMap, b: &ZMap, db: &ZMap) -> ZMap {
    a.lin(da, 1).mul(&b.lin(db, 1)).lin(&a.mul(b), -1)
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Staged {
    committed: ZMap,
    staged: Option<ZMap>,
}

impl Staged {
    fn stage_integrate(&mut self, delta: &ZMap) {
        let cur = self.staged.as_ref().unwrap_or(&self.committed);
        self.staged = Some(cur.lin(delta, 1));
    }
    fn commit(&mut self) {
        if let Some(next) = self.staged.take() {
            self.committed = next;
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Phase {
    #[default]
    Open,
    Prepared,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StepControl {
    Continue,
    Abort,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum PlanErr {
    PhaseViolation,
    Aborted,
    OpFailed,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PlanSnapshot(u64, ZMap, ZMap);

#[derive(Clone, Debug, Default)]
struct PlanHandle {
    phase: Phase,
    epoch: u64,
    arr: Staged,
    intg: Staged,
    pending: ZMap,
    last_delta: ZMap,
    noop: bool,
}

impl PlanHandle {
    fn snap(&self) -> PlanSnapshot {
        PlanSnapshot(
            self.epoch,
            self.arr.committed.clone(),
            self.intg.committed.clone(),
        )
    }
    fn stage(&mut self, d: &ZMap) -> Result<(), PlanErr> {
        if self.phase == Phase::Prepared {
            return Err(PlanErr::PhaseViolation);
        }
        self.pending = self.pending.lin(d, 1);
        Ok(())
    }
    fn prepare_noop(&mut self) -> Result<(), PlanErr> {
        if self.phase == Phase::Prepared {
            return Err(PlanErr::PhaseViolation);
        }
        (self.last_delta, self.noop, self.phase) = (ZMap::default(), true, Phase::Prepared);
        Ok(())
    }
    fn prepare_with(&mut self, ctrl: StepControl, op_fail: bool) -> Result<(), PlanErr> {
        if self.phase == Phase::Prepared {
            return Err(PlanErr::PhaseViolation);
        }
        let d = std::mem::take(&mut self.pending);
        self.arr.stage_integrate(&d);
        self.intg.stage_integrate(&d);
        (self.last_delta, self.noop, self.phase) = (d, false, Phase::Prepared);
        if op_fail || ctrl == StepControl::Abort {
            self.rollback();
            return Err(if op_fail {
                PlanErr::OpFailed
            } else {
                PlanErr::Aborted
            });
        }
        Ok(())
    }
    fn commit(&mut self) -> Result<(), PlanErr> {
        if self.phase != Phase::Prepared {
            return Err(PlanErr::PhaseViolation);
        }
        if !self.noop {
            self.arr.commit();
            self.intg.commit();
        }
        (self.noop, self.epoch, self.phase) = (false, self.epoch.saturating_add(1), Phase::Open);
        Ok(())
    }
    fn rollback(&mut self) {
        if !self.noop {
            (self.arr.staged, self.intg.staged) = (None, None);
            (self.pending, self.last_delta) = (ZMap::default(), ZMap::default());
        }
        (self.noop, self.phase) = (false, Phase::Open);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
}

fn resolve_lean_bin() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var("HOME").ok()?);
    ["lean4/bin/lean", ".elan/bin/lean"]
        .into_iter()
        .map(|rel| home.join(rel))
        .find(|p| p.is_file())
}

fn strip_lean_comments(src: &str) -> String {
    let (b, mut out, mut i, mut d) = (src.as_bytes(), String::with_capacity(src.len()), 0, 0usize);
    while i < b.len() {
        match (d, b[i], b.get(i + 1).copied().unwrap_or(0)) {
            (_, b'/', b'-') => (d, i) = (d + 1, i + 2),
            (n, b'-', b'/') if n > 0 => (d, i) = (n - 1, i + 2),
            (n, b'\n', _) if n > 0 => {
                out.push('\n');
                i += 1;
            }
            (n, _, _) if n > 0 => i += 1,
            (0, b'-', b'-') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            _ => {
                out.push(b[i] as char);
                i += 1;
            }
        }
    }
    out
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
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
        return Err(format!("{label}: bytes_ratio >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn lean_dbsp_plan_two_phase_passes_zero_trust_and_hygiene_check() -> TestRes {
    let lean_path = repo_root().join("verify/lean/ZedVerify/DbspPlanTwoPhase.lean");
    let raw = fs::read_to_string(&lean_path)?;
    let stripped = strip_lean_comments(&raw);
    for bad in [
        "sorry",
        "admit",
        "axiom ",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "implemented_by",
        "partial def",
    ] {
        assert!(!stripped.contains(bad), "forbidden Lean bypass `{bad}`");
    }
    let thms: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        thms.len() >= 25,
        "expected >= 25 theorems, got {}",
        thms.len()
    );
    for thm in &thms {
        assert!(
            raw.contains(&format!("#print axioms ZedVerify.DbspPlanTwoPhase.{thm}")),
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
    Ok(())
}

#[test]
fn rust_mirror_two_phase_prepare_commit_rollback_conformance() -> TestRes {
    let (mut h, d1, d2) = (
        PlanHandle::default(),
        ZMap::of(&[(1, 3), (2, -1), (5, 4)]),
        ZMap::of(&[(2, 1), (3, 7)]),
    );
    assert_eq!(h.commit(), Err(PlanErr::PhaseViolation));
    h.stage(&d1).map_err(|e| format!("{e:?}"))?;
    h.stage(&d2).map_err(|e| format!("{e:?}"))?;
    let before = h.snap();
    h.prepare_with(StepControl::Continue, false)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(h.stage(&d1), Err(PlanErr::PhaseViolation));
    assert_eq!(
        h.prepare_with(StepControl::Continue, false),
        Err(PlanErr::PhaseViolation)
    );
    h.rollback();
    assert_eq!((h.snap(), h.phase), (before.clone(), Phase::Open));

    for (ctrl, fail, err) in [
        (StepControl::Abort, false, PlanErr::Aborted),
        (StepControl::Continue, true, PlanErr::OpFailed),
    ] {
        h.stage(&d1).map_err(|e| format!("{e:?}"))?;
        assert_eq!(h.prepare_with(ctrl, fail), Err(err));
        assert_eq!(h.snap(), before);
    }

    h.stage(&d1).map_err(|e| format!("{e:?}"))?;
    h.stage(&d2).map_err(|e| format!("{e:?}"))?;
    h.prepare_with(StepControl::Continue, false)
        .map_err(|e| format!("{e:?}"))?;
    h.commit().map_err(|e| format!("{e:?}"))?;
    let exp = d1.lin(&d2, 1);
    assert_eq!(h.snap(), PlanSnapshot(1, exp.clone(), exp));

    let committed = h.snap();
    h.prepare_noop().map_err(|e| format!("{e:?}"))?;
    h.rollback();
    assert_eq!(h.snap(), committed);
    h.prepare_noop().map_err(|e| format!("{e:?}"))?;
    h.commit().map_err(|e| format!("{e:?}"))?;
    assert_eq!((h.epoch, &h.arr.committed), (2, &committed.1));
    Ok(())
}

#[test]
fn rust_mirror_alt_neu_and_multi_wave_id_di_conformance() {
    let waves_a = [
        ZMap::of(&[(1, 2), (2, -3), (3, 5)]),
        ZMap::of(&[(1, -2), (2, 4), (4, 1)]),
        ZMap::of(&[(2, -1), (3, -2), (5, 3)]),
        ZMap::default(),
        ZMap::of(&[(1, 6), (4, -1), (5, -3)]),
    ];
    let waves_b = [
        ZMap::of(&[(1, 3), (2, 2), (4, -4)]),
        ZMap::of(&[(2, -2), (3, 5), (4, 6)]),
        ZMap::of(&[(1, -1), (3, -2), (5, 2)]),
        ZMap::default(),
        ZMap::of(&[(1, 2), (2, 3), (5, -2)]),
    ];
    let (mut ia, mut ib, mut ij) = (ZMap::default(), ZMap::default(), ZMap::default());
    let mut s = Vec::with_capacity(waves_a.len());
    for (da, db) in waves_a.iter().zip(&waves_b) {
        let inc = alt_neu(&ia, da, &ib, db);
        assert_eq!(inc, batch_delta(&ia, da, &ib, db));
        (ia, ib, ij) = (ia.lin(da, 1), ib.lin(db, 1), ij.lin(&inc, 1));
        assert_eq!(ij, ia.mul(&ib));
        s.push(ia.clone());
    }
    let zero = ZMap::default();
    let diff_s: Vec<ZMap> = (0..s.len())
        .map(|i| s[i].lin(if i == 0 { &zero } else { &s[i - 1] }, -1))
        .collect();
    assert_eq!(diff_s, waves_a);
    let mut acc = ZMap::default();
    let recon: Vec<ZMap> = diff_s
        .iter()
        .map(|d| {
            acc = acc.lin(d, 1);
            acc.clone()
        })
        .collect();
    assert_eq!(recon, s);

    let (z0, z1) = (ZMap::default(), ZMap::of(&[(1, 1)]));
    let truth = batch_delta(&z0, &z1, &z0, &z1);
    assert_ne!(z1.mul(&z0).lin(&z0.mul(&z1), 1), truth);
    assert_ne!(
        z0.lin(&z1, 1).mul(&z1).lin(&z1.mul(&z0.lin(&z1, 1)), 1),
        truth
    );
}

#[test]
fn pmu_dbsp_plan_two_phase_and_alt_neu_1x_to_8x_scaling() -> TestRes {
    let join_rep = check_scaling(
        "dbsp_alt_neu_join_delta_256_to_2048",
        256,
        RUNS,
        |n| {
            let mk = |m: i64, off: i64| (0..n).map(|i| (i as i64 % m) - off).collect::<Vec<_>>();
            (mk(7, 3), mk(5, 2), mk(11, 5), mk(3, 1))
        },
        |(a, da, b, db)| {
            let mut out = Vec::with_capacity(a.len());
            for i in 0..a.len() {
                out.push(da[i] * b[i] + (a[i] + da[i]) * db[i]);
            }
            black_box(out)
        },
    )?;
    join_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("dbsp_alt_neu_join_delta_256_to_2048", &join_rep)?;

    let id_di_rep = check_scaling(
        "dbsp_multi_wave_id_di_zero_alloc_1k_to_8k",
        1024,
        RUNS,
        |n| {
            let w: Vec<i64> = (0..n).map(|i| ((i * 17) as i64 % 23) - 11).collect();
            (w, RefCell::new(vec![0i64; n]), RefCell::new(vec![0i64; n]))
        },
        |(waves, dc, rc)| {
            let (mut diff, mut recon) = (dc.borrow_mut(), rc.borrow_mut());
            let (mut prev, mut acc) = (0i64, 0i64);
            for (i, &w) in waves.iter().enumerate() {
                diff[i] = w - prev;
                prev = w;
            }
            for (i, &d) in diff.iter().enumerate() {
                acc += d;
                recon[i] = acc;
            }
            black_box(recon[waves.len() - 1])
        },
    )?;
    id_di_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("dbsp_multi_wave_id_di_zero_alloc_1k_to_8k", &id_di_rep)?;

    let noop_rep = check_scaling(
        "dbsp_plan_two_phase_noop_const",
        1024,
        RUNS,
        |n| (RefCell::new(PlanHandle::default()), n as u64),
        |(cell, seed)| {
            let mut h = cell.borrow_mut();
            let _ = h.prepare_noop();
            if seed & 1 == 0 {
                let _ = h.commit();
            } else {
                h.rollback();
            }
            black_box(h.epoch)
        },
    )?;
    noop_rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: CONST_HARD_LIMIT,
    })?;
    noop_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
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
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0i64; n]),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
