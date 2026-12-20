//! Core-0 Hardware-PMU, 4-Way `< 1 MB` Stripped ELF Parity, Head-to-Head 70%-Load Robin Hood
//! vs 87.5%-Load 8-Slot SWAR Tag-Window Benchmark, and 3 Fail-Closed Negative Controls for
//! Zero-Tombstone Tag-Window `FlatMap`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::time::Instant;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::map_fast::FlatMapSlot;
use zed_rt::map_tag_window::{
    InsertProbe, delete_at, find_slot, fits_load_875, next_tag_window_cap, place_new_distinct,
    probe_insert, write_at_empty,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_TAG_WINDOW_MAP: &str = r#"
type WorkMap = Map(int, int);

build_map(n: int[0..=4000]) -> WorkMap = loop i {
  initial .m: WorkMap = Map();
  while i < n;
  m' = m.set(i * 3 + 1, i * 7 + 5);
}.m;
bench_tag_probe(m: WorkMap, n: int[0..=200000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  k_hit = (i mod 64) * 3 + 1;
  k_miss = (i mod 64) * 3 + 2;
  v1 = m[k_hit] else #notFound -> 0;
  v2 = m[k_miss] else #notFound -> 1;
  c = if m.contains(k_hit) && !m.contains(k_miss) { 1 } else { 0 };
  acc' = (acc + v1 + v2 + c) mod 1000003;
}.acc;
bench_unique_inplace_set(m: WorkMap, n: int[0..=200000]) -> WorkMap = loop i {
  initial .cur = m;
  while i < n;
  k = (i mod 32) * 3 + 1;
  v = cur[k] else #notFound -> 0;
  cur' = cur.set(k, (v + 1) mod 1000003);
}.cur;
bench_ins_del_churn(n: int[0..=2000]) -> int {
  m0 = build_map(28);
  m1 = loop i {
    initial .cur = m0;
    while i < n;
    rm_k = (i mod 28) * 3 + 1;
    ins_k = (i + 100) * 3 + 1;
    c1 = cur.remove(rm_k);
    c2 = c1.set(ins_k, i + 1);
    cur' = c2.remove(ins_k).set(rm_k, (i mod 28) * 7 + 5);
  }.cur;
  m_cow = m1.set(99999, 42);
  v_old = m1[99999] else #notFound -> -1;
  v_new = m_cow[99999];
  v_keep = m1[1] else #notFound -> -1;
  m1.len + v_old + v_new + v_keep
}
main() -> int {
  m = build_map(64);
  r1 = bench_tag_probe(m, 128);
  m2 = bench_unique_inplace_set(build_map(32), 128);
  r2 = m2[1] else #notFound -> 0;
  r3 = bench_ins_del_churn(64);
  r1 + r2 + r3
}
"#;

fn compile_at(tag: &str, src: &str, lvl: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let u = compile_source_with_mode(tag, src, CompileConfig::at(lvl), SyntaxMode::DotAssign)?;
    assert!(
        !u.has_errors(),
        "{tag}: {}",
        u.render_diagnostics(DiagFormat::Plain)
    );
    Ok(u)
}

fn compile_jit(unit: &CompiledUnit, opt: bool) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let cfg = JitConfig {
        atoms: unit.atoms,
        opt_level: if opt { OptLevel::Speed } else { OptLevel::Fast },
        enable_proof_opts: opt,
    };
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        cfg,
    )?)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing func `{name}`").into())
}

#[inline]
const fn splitmix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    let out = x ^ (x >> 31);
    if out == 0 { 1 } else { out }
}

/// Reference 70%-load scalar Robin Hood table for head-to-head comparison.
struct RobinHoodRef(Vec<FlatMapSlot>);

impl RobinHoodRef {
    fn with_entries(n: usize) -> Self {
        let cap = n.saturating_mul(10).div_ceil(7).max(8).next_power_of_two();
        Self(vec![FlatMapSlot::EMPTY; cap])
    }
    #[inline]
    fn dist(idx: usize, hash: u64, mask: usize) -> usize {
        idx.wrapping_sub(hash as usize) & mask
    }
    #[inline]
    fn get(&self, key: i64, hash: u64) -> Option<i64> {
        let (mask, kw) = (self.0.len() - 1, Word::int(key));
        let (mut idx, mut d) = ((hash as usize) & mask, 0usize);
        loop {
            let s = self.0[idx];
            if s.hash == 0 || d > Self::dist(idx, s.hash, mask) {
                return None;
            }
            if s.hash == hash && s.key == kw {
                return s.val.as_int();
            }
            idx = (idx + 1) & mask;
            d += 1;
        }
    }

    fn insert(&mut self, key: i64, val: i64, hash: u64) {
        let mask = self.0.len() - 1;
        let (mut idx, mut cur_d) = ((hash as usize) & mask, 0usize);
        let mut cur = FlatMapSlot {
            hash,
            key: Word::int(key),
            val: Word::int(val),
        };
        loop {
            let s = self.0[idx];
            if s.hash == 0 {
                self.0[idx] = cur;
                return;
            }
            if s.hash == cur.hash && s.key == cur.key {
                self.0[idx].val = cur.val;
                return;
            }
            let sd = Self::dist(idx, s.hash, mask);
            if cur_d > sd {
                (self.0[idx], cur, cur_d) = (cur, s, sd);
            }
            (idx, cur_d) = ((idx + 1) & mask, cur_d + 1);
        }
    }

    fn delete(&mut self, key: i64, hash: u64) -> bool {
        let (mask, kw) = (self.0.len() - 1, Word::int(key));
        let (mut idx, mut d) = ((hash as usize) & mask, 0usize);
        let mut hole = loop {
            let s = self.0[idx];
            if s.hash == 0 || d > Self::dist(idx, s.hash, mask) {
                return false;
            }
            if s.hash == hash && s.key == kw {
                break idx;
            }
            idx = (idx + 1) & mask;
            d += 1;
        };
        loop {
            let next = (hole + 1) & mask;
            let ns = self.0[next];
            if ns.hash == 0 || Self::dist(next, ns.hash, mask) == 0 {
                self.0[hole] = FlatMapSlot::EMPTY;
                return true;
            }
            self.0[hole] = ns;
            hole = next;
        }
    }
}

/// Tag-Window 87.5%-load table built directly on `zed_rt::map_tag_window`.
struct TagWindowBench {
    slots: Vec<FlatMapSlot>,
    ctrl: Vec<u64>,
}

impl TagWindowBench {
    fn with_entries(entries: usize) -> Result<Self, Box<dyn Error>> {
        let cap = next_tag_window_cap(entries)? as usize;
        assert!(fits_load_875(entries, cap));
        Ok(Self {
            slots: vec![FlatMapSlot::EMPTY; cap],
            ctrl: vec![0u64; cap >> 3],
        })
    }
    #[inline]
    fn get(&self, key: i64, hash: u64) -> Option<i64> {
        let kw = Word::int(key);
        find_slot(&self.slots, &self.ctrl, hash, |sk| Ok(sk == kw))
            .ok()
            .flatten()
            .and_then(|i| self.slots[i].val.as_int())
    }
    fn insert(&mut self, key: i64, val: i64, hash: u64) {
        let (kw, vw) = (Word::int(key), Word::int(val));
        if let Ok(p) = probe_insert(&self.slots, &self.ctrl, hash, |sk| Ok(sk == kw)) {
            match p {
                InsertProbe::Existing(i) => self.slots[i].val = vw,
                InsertProbe::Empty {
                    slot_idx,
                    home_group,
                } => write_at_empty(
                    &mut self.slots,
                    &mut self.ctrl,
                    home_group,
                    slot_idx,
                    hash,
                    kw,
                    vw,
                ),
                InsertProbe::Full => {}
            }
        }
    }
    fn delete(&mut self, key: i64, hash: u64) -> bool {
        let kw = Word::int(key);
        match find_slot(&self.slots, &self.ctrl, hash, |sk| Ok(sk == kw)) {
            Ok(Some(idx)) => {
                let _ = delete_at(&mut self.slots, &mut self.ctrl, idx);
                true
            }
            _ => false,
        }
    }
}

#[test]
fn tag_window_4way_differential_parity_and_stripped_elf() -> TestRes {
    verify_differential_with_mode(
        "perf_map_tag_window_4way",
        SRC_TAG_WINDOW_MAP,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    Ok(())
}

fn time_lookups(
    rounds: usize,
    pairs: &[(i64, u64)],
    mut f: impl FnMut(i64, u64) -> i64,
) -> (u128, i64) {
    let t0 = Instant::now();
    let mut sum = 0i64;
    for _ in 0..rounds {
        for &(k, h) in pairs {
            sum = sum.wrapping_add(f(k, h));
        }
    }
    (t0.elapsed().as_nanos(), black_box(sum))
}

fn time_churn<T>(
    tbl: &mut T,
    keys: &[(i64, u64)],
    del: fn(&mut T, i64, u64) -> bool,
    ins: fn(&mut T, i64, i64, u64),
) -> u128 {
    let n = keys.len();
    let t0 = Instant::now();
    for round in 0..8usize {
        for i in 0..512usize {
            let (k_old, h_old) = keys[(round * 64 + i) % n];
            assert!(del(tbl, k_old, h_old));
            let k_new = 5_000_000 + (round * 512 + i) as i64;
            let h_new = splitmix64(k_new as u64 ^ 0x9e37_79b9_7f4a_7c15);
            ins(tbl, k_new, k_new, h_new);
            assert!(del(tbl, k_new, h_new));
            ins(tbl, k_old, k_old * 3 + 1, h_old);
        }
    }
    t0.elapsed().as_nanos()
}

#[test]
fn head_to_head_robin_hood_70pct_vs_tag_window_875pct() -> TestRes {
    const N: usize = 3500;
    const ROUNDS: usize = 64;

    let mut rh = RobinHoodRef::with_entries(N);
    let mut tw = TagWindowBench::with_entries(N)?;
    assert_eq!(rh.0.len(), 8192);
    assert_eq!(tw.slots.len(), 4096);

    let h_of = |k: i64| splitmix64(k as u64 ^ 0x9e37_79b9_7f4a_7c15);
    let keys: Vec<(i64, u64)> = (0..N as i64).map(|k| (k, h_of(k))).collect();
    let misses: Vec<(i64, u64)> = (0..N as i64)
        .map(|i| (i + 1_000_000, h_of(i + 1_000_000)))
        .collect();

    for &(k, h) in &keys {
        rh.insert(k, k * 3 + 1, h);
        place_new_distinct(
            &mut tw.slots,
            &mut tw.ctrl,
            h,
            Word::int(k),
            Word::int(k * 3 + 1),
        );
    }
    for &(k, h) in &keys {
        assert_eq!(rh.get(k, h), tw.get(k, h));
    }

    let rh_bytes = rh.0.len() * std::mem::size_of::<FlatMapSlot>();
    let tw_bytes = tw.slots.len() * std::mem::size_of::<FlatMapSlot>() + tw.ctrl.len() * 8;
    let (rh_hit_ns, s_rh_hit) = time_lookups(ROUNDS, &keys, |k, h| rh.get(k, h).unwrap_or(0));
    let (tw_hit_ns, s_tw_hit) = time_lookups(ROUNDS, &keys, |k, h| tw.get(k, h).unwrap_or(0));
    assert_eq!(s_rh_hit, s_tw_hit);
    let (rh_miss_ns, s_rh_miss) = time_lookups(ROUNDS, &misses, |k, h| rh.get(k, h).unwrap_or(1));
    let (tw_miss_ns, s_tw_miss) = time_lookups(ROUNDS, &misses, |k, h| tw.get(k, h).unwrap_or(1));
    assert_eq!(s_rh_miss, s_tw_miss);
    let rh_churn_ns = time_churn(&mut rh, &keys, RobinHoodRef::delete, RobinHoodRef::insert);
    type Tw = TagWindowBench;
    let tw_churn_ns = time_churn(&mut tw, &keys, Tw::delete, Tw::insert);

    assert_eq!(
        tw.slots
            .iter()
            .map(|s| usize::from(s.hash != 0))
            .sum::<usize>(),
        N
    );
    eprintln!(
        "[h2h-tag-window] entries={N} rh=8192({rh_bytes}B) tw=4096({tw_bytes}B, {:.1}%mem) \
         hit_ns={rh_hit_ns}/{tw_hit_ns} ({:.2}x) miss_ns={rh_miss_ns}/{tw_miss_ns} ({:.2}x) \
         churn_ns={rh_churn_ns}/{tw_churn_ns} ({:.2}x)",
        (tw_bytes as f64 / rh_bytes as f64) * 100.0,
        rh_hit_ns as f64 / tw_hit_ns.max(1) as f64,
        rh_miss_ns as f64 / tw_miss_ns.max(1) as f64,
        rh_churn_ns as f64 / tw_churn_ns.max(1) as f64,
    );
    assert!(tw_bytes * 2 <= rh_bytes + 8192);
    Ok(())
}

#[test]
fn core0_pmu_tag_window_probe_and_unique_set_scaling() -> TestRes {
    let rel = compile_at("tw_rel", SRC_TAG_WINDOW_MAP, MiddleEndLevel::Release)?;
    let jit_rel = compile_jit(&rel, true)?;
    let f_build = find_func(&rel, "build_map")?;
    let f_probe = find_func(&rel, "bench_tag_probe")?;
    let f_set = find_func(&rel, "bench_unique_inplace_set")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let n64 = OwnedWord::int(64);
    let map64 = jit_rel.call_func_owned(f_build, &mut ctx, &[&n64])?;
    let (small, n_s, n_l) = (512usize, OwnedWord::int(512), OwnedWord::int(4096));
    let m_probe = check_scaling(
        "tag_window_probe_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_rel
                .call_func_owned(f_probe, &mut ctx, &[&map64, arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    ctx.heap.release(map64)?;

    let n32 = OwnedWord::int(32);
    let umap = jit_rel.call_func_owned(f_build, &mut ctx, &[&n32])?;
    let m_set = check_scaling(
        "tag_window_unique_set_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            if let Ok(next) = jit_rel.call_func_owned(f_set, &mut ctx, &[&umap, arg]) {
                let _ = ctx.heap.release(next);
            }
            black_box(n as i64)
        },
    )?;
    ctx.heap.release(umap)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    eprintln!(
        "[pmu-tag] {:?} probe={:.2}x({}->{},{}->{}B) set={:.2}x({}->{},{}->{}B)",
        m_probe.metric,
        m_probe.work_ratio,
        m_probe.work_small,
        m_probe.work_large,
        m_probe.bytes_small,
        m_probe.bytes_large,
        m_set.work_ratio,
        m_set.work_small,
        m_set.work_large,
        m_set.bytes_small,
        m_set.bytes_large,
    );
    m_probe.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(m_probe.work_ratio <= PREFERRED_RATIO);
    m_probe.assert_bytes(BytesExpectation::ExpectZero)?;
    m_set.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(m_set.work_ratio <= PREFERRED_RATIO);
    assert!(m_set.bytes_large <= m_set.bytes_small + 64);
    Ok(())
}

#[test]
fn neg_controls_scaling_zero_heap_and_unhashable_fail_closed() -> TestRes {
    // 1. Quadratic scaling must fail closed under Linear expectation.
    let q_res = check_scaling(
        "neg_ctrl_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j ^ 0x55));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        q_res.is_err()
            || q_res.is_ok_and(|q| q
                .assert_work(WorkExpectation::Linear { min_ratio: 3.0 })
                .is_err())
    );

    // 2. Allocating path must fail closed under ExpectZero heap-bytes gate.
    let h = check_scaling(
        "neg_ctrl_heap",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(h.assert_bytes(BytesExpectation::ExpectZero).is_err());

    // 3. Unhashable closure key must fail closed with zero leaks.
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let m = ctx.heap.alloc_pmap_owned(&[])?;
    let cl = ctx.heap.alloc_closure_owned(0x1000, 1, &[])?;
    let Err(re) = ctx.heap.pmap_inc_or_insert_owned(m, &cl, 1) else {
        return Err("expected unhashable closure key to fail closed".into());
    };
    ctx.heap.release(re.owned)?;
    ctx.heap.release(cl)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    let _ = format!("{:?}", re.error);
    Ok(())
}
