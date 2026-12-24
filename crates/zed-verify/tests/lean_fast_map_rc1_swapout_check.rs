//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust mirror conformance
//! (`zed/selfhost/hash/fast_map.zed` & `zed/selfhost/domains/finite_set.zed`),
//! and Core-0 hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for
//! `verify/lean/ZedVerify/FastMapRc1SwapOutSound.lean`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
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
const SLOT_EMPTY: u8 = 0;
const SLOT_FULL: u8 = 1;
const SLOT_TOMB: u8 = 2;
const MIN_CAP: usize = 8;

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let h = PathBuf::from(std::env::var_os("HOME")?);
    [".local/lean436/bin/lean", ".elan/bin/lean"]
        .into_iter()
        .map(|r| h.join(r))
        .find(|c| c.is_file())
}

fn strip_lean_comments(src: &str) -> String {
    let (b, mut out, mut i, mut depth) = (src.as_bytes(), String::with_capacity(src.len()), 0, 0);
    while i < b.len() {
        if depth == 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'-' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            (depth, i) = (depth + 1, i + 2);
        } else if depth > 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
            (depth, i) = (depth - 1, i + 2);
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
fn lean_fast_map_rc1_swapout_zero_trust_gate() -> TestRes {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/FastMapRc1SwapOutSound.lean");
    let raw = std::fs::read_to_string(&path)?;
    assert!(raw.lines().count() <= 500, "Lean file exceeds 500 LOC");
    let stripped = strip_lean_comments(&raw);
    let banned = "sorry|admit|axiom |unsafe |opaque |native_decide|sorryAx|\
        Lean.ofReduceBool|Lean.trustCompiler|debug.skipKernelTC|partial def|\
        @[implemented_by|@[extern";
    for tok in banned.split('|') {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }
    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 28, "expected >= 28 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.FastMapRc1SwapOutSound.{thm}");
        assert!(stripped.contains(&needle), "missing guard for `{thm}`");
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());
    let lean = find_lean_binary().ok_or("lean binary not found")?;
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
    Ok(())
}

#[inline]
fn fx_mix(k: u64) -> usize {
    (k.wrapping_mul(0x517C_C1B7_2722_0A95) ^ (k >> 29)) as usize
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RcHeap {
    rc_container: usize,
    rc_arr: usize,
    rc_sentinel: usize,
    cow_copies: usize,
}

impl RcHeap {
    fn unique() -> Self {
        Self {
            rc_container: 1,
            rc_arr: 1,
            rc_sentinel: 0,
            cow_copies: 0,
        }
    }
    fn total_refs(self) -> usize {
        self.rc_container + self.rc_arr + self.rc_sentinel
    }
    fn swap_out_update(&mut self) {
        self.rc_arr += 1;
        self.rc_arr -= 1;
        self.rc_sentinel += 1;
        if self.rc_arr != 1 {
            self.cow_copies += 1;
        }
        self.rc_sentinel -= 1;
    }
    fn naive_update_without_swap(&mut self) {
        self.rc_arr += 1;
        if self.rc_arr != 1 {
            self.cow_copies += 1;
        }
    }
}

#[derive(Clone)]
struct FastHashMapModel {
    states: Vec<u8>,
    keys: Vec<u64>,
    vals: Vec<i64>,
    count: usize,
    used: usize,
    rc: RcHeap,
}

impl FastHashMapModel {
    fn with_cap(cap: usize) -> Self {
        let n = cap.max(MIN_CAP);
        Self {
            states: vec![SLOT_EMPTY; n],
            keys: vec![0; n],
            vals: vec![0; n],
            count: 0,
            used: 0,
            rc: RcHeap::unique(),
        }
    }
    fn cap(&self) -> usize {
        self.states.len()
    }
    fn insert_no_grow(&mut self, key: u64, val: i64) {
        let (cap, mask) = (self.cap(), self.cap() - 1);
        let start = fx_mix(key) & mask;
        let (mut slot, mut first_tomb, mut found) = (None, None, false);
        for step in 0..cap {
            let idx = (start + step) & mask;
            match self.states[idx] {
                SLOT_EMPTY => {
                    slot = Some(first_tomb.unwrap_or(idx));
                    break;
                }
                SLOT_FULL if self.keys[idx] == key => {
                    (slot, found) = (Some(idx), true);
                    break;
                }
                SLOT_TOMB if first_tomb.is_none() => first_tomb = Some(idx),
                _ => {}
            }
        }
        let target = slot.unwrap_or(start);
        let was_tomb = self.states[target] == SLOT_TOMB;
        self.rc.swap_out_update();
        (self.states[target], self.keys[target], self.vals[target]) = (SLOT_FULL, key, val);
        if !found {
            self.count += 1;
            if !was_tomb {
                self.used += 1;
            }
        }
    }
    fn rehash(&mut self) {
        let next_cap = if self.count * 2 >= self.cap() {
            self.cap() * 2
        } else {
            self.cap()
        };
        let mut fresh = Self::with_cap(next_cap);
        for i in 0..self.cap() {
            if self.states[i] == SLOT_FULL {
                fresh.insert_no_grow(self.keys[i], self.vals[i]);
            }
        }
        *self = fresh;
    }
    fn insert(&mut self, key: u64, val: i64) {
        if (self.used + 1) * 10 >= self.cap() * 7 {
            self.rehash();
        }
        self.insert_no_grow(key, val);
    }
    fn get(&self, key: u64) -> Option<i64> {
        let (cap, mask) = (self.cap(), self.cap() - 1);
        let start = fx_mix(key) & mask;
        for step in 0..cap {
            let idx = (start + step) & mask;
            match self.states[idx] {
                SLOT_EMPTY => return None,
                SLOT_FULL if self.keys[idx] == key => return Some(self.vals[idx]),
                _ => {}
            }
        }
        None
    }
    fn remove(&mut self, key: u64) -> bool {
        let (cap, mask) = (self.cap(), self.cap() - 1);
        let start = fx_mix(key) & mask;
        for step in 0..cap {
            let idx = (start + step) & mask;
            match self.states[idx] {
                SLOT_EMPTY => return false,
                SLOT_FULL if self.keys[idx] == key => {
                    self.rc.swap_out_update();
                    self.states[idx] = SLOT_TOMB;
                    self.count -= 1;
                    return true;
                }
                _ => {}
            }
        }
        false
    }
}

fn is_non_decreasing(xs: &[i64]) -> bool {
    xs.windows(2).all(|w| w[0] <= w[1])
}

fn merge_runs_into(src: &[i64], start: usize, mid: usize, end: usize, dst: &mut Vec<i64>) {
    let (mut i, mut j) = (start, mid);
    while i < mid && j < end {
        if src[i] <= src[j] {
            dst.push(src[i]);
            i += 1;
        } else {
            dst.push(src[j]);
            j += 1;
        }
    }
    dst.extend_from_slice(&src[i..mid]);
    dst.extend_from_slice(&src[j..end]);
}

fn sort_ints_zero_slice(xs: &[i64]) -> Vec<i64> {
    if xs.len() <= 1 || is_non_decreasing(xs) {
        return xs.to_vec();
    }
    let (n, mut cur, mut next, mut width) =
        (xs.len(), xs.to_vec(), Vec::with_capacity(xs.len()), 1usize);
    while width < n {
        next.clear();
        let mut start = 0usize;
        while start < n {
            let (mid, end) = ((start + width).min(n), (start + 2 * width).min(n));
            merge_runs_into(&cur, start, mid, end, &mut next);
            start += 2 * width;
        }
        std::mem::swap(&mut cur, &mut next);
        width *= 2;
    }
    cur
}

#[test]
fn lockstep_fast_map_and_rc1_swapout_conformance() -> TestRes {
    let (mut map, mut spec) = (FastHashMapModel::with_cap(16), BTreeMap::new());
    let (mut st, init_refs) = (0x1234_5678_9ABC_DEF1u64, map.rc.total_refs());
    for step in 0..400u64 {
        st = st
            .wrapping_mul(6364136223846793005)
            .wrapping_add(0x9E37_79B9_7F4A_7C15);
        let (key, val) = ((st >> 40) % 64, (st & 0xFFFF) as i64 - 32_768);
        match (st >> 32) % 5 {
            0..=2 => {
                map.insert(key, val);
                spec.insert(key, val);
            }
            3 => assert_eq!(map.remove(key), spec.remove(&key).is_some()),
            _ if step % 17 == 0 => {
                map.rehash();
                assert_eq!(map.used, map.count);
            }
            _ => {
                map.insert(key, val);
                spec.insert(key, val);
            }
        }
        assert!(map.used < map.cap() && map.count <= map.used && map.count == spec.len());
        assert_eq!(
            (map.rc.cow_copies, map.rc.rc_arr, map.rc.total_refs()),
            (0, 1, init_refs)
        );
        for k in 0..64u64 {
            assert_eq!(map.get(k), spec.get(&k).copied());
        }
    }
    let mut naive = RcHeap::unique();
    naive.naive_update_without_swap();
    assert_eq!((naive.rc_arr, naive.cow_copies), (2, 1));
    Ok(())
}

#[test]
fn lockstep_merge_runs_into_and_fastpath_conformance() -> TestRes {
    assert!(!is_non_decreasing(&[3, 1, 2]));
    assert!(is_non_decreasing(&[]) && is_non_decreasing(&[42]));
    assert!(is_non_decreasing(&[-5, -5, 0, 7, 7, 99]));
    let mut st = 0xCAFE_BABE_DEAD_BEEFu64;
    for len in [0usize, 1, 2, 3, 7, 8, 15, 16, 63, 64, 129, 257] {
        let mut raw = Vec::with_capacity(len);
        for _ in 0..len {
            st = st
                .wrapping_mul(6364136223846793005)
                .wrapping_add(0x9E37_79B9_7F4A_7C15);
            raw.push(((st >> 48) as i64) - 32_768);
        }
        let mut expected = raw.clone();
        expected.sort_unstable();
        let got = sort_ints_zero_slice(&raw);
        assert_eq!(got, expected);
        assert!(is_non_decreasing(&got));
        assert_eq!(sort_ints_zero_slice(&got), got);
    }
    Ok(())
}

fn assert_linear(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    let bad_w =
        !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO;
    let bad_b = rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO);
    if bad_w || bad_b {
        return Err(format!("{label}: ratio limit exceeded ({:.2}x)", rep.work_ratio).into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    Ok(())
}

#[test]
fn pmu_fast_map_and_merge_runs_scaling_and_negative_controls() -> TestRes {
    let churn_rep = check_scaling(
        "fast_map_insert_churn_256_to_2048",
        256,
        RUNS,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |keys| {
            let mut m = FastHashMapModel::with_cap(16);
            for &k in keys {
                m.insert(k, (k as i64) ^ 0x55);
                if k & 3 == 0 {
                    let _ = m.remove(k >> 1);
                }
            }
            black_box((m.count, m.rc.cow_copies))
        },
    )?;
    churn_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("fast_map_insert_churn_256_to_2048", &churn_rep)?;

    let o1_rep = check_scaling(
        "fast_map_get_o1_256_to_2048",
        256,
        RUNS,
        |n| {
            let mut m = FastHashMapModel::with_cap(16);
            for k in 0..n as u64 {
                m.insert(k, k as i64 * 3);
            }
            (m, (n as u64) / 2)
        },
        |(m, target)| {
            let mut sum = 0i64;
            for d in 0..256u64 {
                if let Some(v) = m.get(target.wrapping_add(d) & 255) {
                    sum = sum.wrapping_add(v);
                }
            }
            black_box(sum)
        },
    )?;
    eprintln!(
        "[bench] fast_map_get_o1: {:?} work={:.2}x",
        o1_rep.metric, o1_rep.work_ratio
    );
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(o1_rep.work_ratio <= 1.5);

    let sort_rep = check_scaling(
        "merge_runs_sort_256_to_2048",
        256,
        RUNS,
        |n| {
            let mut st = 0xA5A5_5A5A_1111_2222u64;
            (0..n)
                .map(|_| {
                    st = st
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(0x9E37_79B9_7F4A_7C15);
                    (st >> 32) as i64
                })
                .collect::<Vec<_>>()
        },
        |raw| black_box(sort_ints_zero_slice(raw).len()),
    )?;
    sort_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("merge_runs_sort_256_to_2048", &sort_rep)?;

    let fast_rep = check_scaling(
        "is_non_decreasing_fastpath_1024_to_8192",
        1_024,
        RUNS,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |sorted| black_box(is_non_decreasing(sorted)),
    )?;
    fast_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear("is_non_decreasing_fastpath_1024_to_8192", &fast_rep)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic_lcg",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_mul(6364136223846793005).wrapping_add(i ^ j ^ 1);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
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
