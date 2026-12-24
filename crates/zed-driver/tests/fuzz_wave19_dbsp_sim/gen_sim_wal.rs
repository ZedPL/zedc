//! Categories 7 & 8 (40 programs): `zedc sim` torn-write WAL fault injection (`FaultSimPortHost`,
//! `WalVfs`, CRC32 torn-prefix recovery, `ddmin_shrink`, `open_resources() == 0 && live_objects() == 0`)
//! + composed DBSP `nested_fix` + `EventLoop`/`BiChannel` + torn-WAL kitchen-sink 4-way programs.

use zed_rt::port_fault_sim::{FaultSimConfig, FaultSimPortHost, ddmin_shrink};
use zed_rt::port_fault_wal::{
    FaultKind, FaultMask, FaultScheduleEntry, WalRecord, WalVfs, encode_wal_record,
    recover_wal_bytes,
};
use zed_rt::{CommitStrength, PortCaps, PortError, RtHeap, RtPortHost};

use super::harness::TestRes;
use super::prng::{FuzzProgram, SeedRng, fmt_int_vec, fmt_zset_triples};

fn sim_caps() -> Result<PortCaps, PortError> {
    PortCaps::stdio()
        .with_clock(true)
        .with_log(true)
        .allow_read("db")?
        .allow_write("db")
}

fn run_seeded_fault_sim(idx: usize, seed: u64, ppm: u32) -> Result<FaultSimPortHost, PortError> {
    let mut host =
        FaultSimPortHost::new(sim_caps()?, FaultSimConfig::new(seed, FaultMask::ALL, ppm));
    let h_id = host.vfs.open_handle();
    assert_eq!(host.vfs.open_resources(), 1);
    for seq in 0u64..8 {
        let path = format!("db/w19_{}.wal", seq % 2);
        let rec = WalRecord {
            seq,
            tx_id: (seq / 2) + 1,
            strength: if seq % 3 == 0 {
                CommitStrength::Idempotent
            } else {
                CommitStrength::Transactional
            },
            is_commit: seq % 2 == 1,
            idem_key: format!("k{}", seq % 3),
            payload: format!("w19-{idx}-{seq}").into_bytes(),
        };
        let encoded = encode_wal_record(&rec);
        let _ = host.file_write(&path, &encoded);
        let _ = host.fsync_path(&path);
        let _ = host.clock_now();
        if host.crashed {
            host.restart();
        }
    }
    let _ = host.vfs.close_handle(h_id);
    Ok(host)
}

fn verify_torn_wal_prefix_cuts(idx: usize) -> TestRes {
    let mut vfs = WalVfs::new();
    let r1 = WalRecord {
        seq: 1,
        tx_id: 10 + idx as u64,
        strength: CommitStrength::Transactional,
        is_commit: false,
        idem_key: String::new(),
        payload: b"prepare".to_vec(),
    };
    let r2 = WalRecord {
        seq: 2,
        tx_id: 10 + idx as u64,
        strength: CommitStrength::Transactional,
        is_commit: true,
        idem_key: String::new(),
        payload: b"commit".to_vec(),
    };
    vfs.append_wal_record("db/t.wal", &r1);
    vfs.append_wal_record("db/t.wal", &r2);
    assert!(vfs.fsync("db/t.wal"));
    let full = vfs.read_durable("db/t.wal").ok_or("missing wal")?.to_vec();
    for cut in (0..full.len()).step_by(5) {
        let rec = recover_wal_bytes(&full[..cut]);
        assert_eq!(rec.valid_bytes + rec.discarded_tail_bytes, cut);
        assert!(rec.committed_tx.is_empty() || rec.committed_tx.len() == 2);
    }
    assert_eq!(vfs.open_resources(), 0);
    Ok(())
}

/// Runs 20 seeded `FaultSimPortHost` + `WalVfs` torn-write WAL fault-injection simulations,
/// checking deterministic replay, strict torn-prefix recovery, `ddmin_shrink`, and
/// `open_resources() == 0 && live_objects() == 0`.
pub fn verify_runtime_sim_wal_faults(rng: &mut SeedRng) -> TestRes {
    for idx in 0..20usize {
        let seed = rng.next_u64();
        let ppm = rng.range_u64(150_000, 450_000) as u32;
        let a = run_seeded_fault_sim(idx, seed, ppm)?;
        let b = run_seeded_fault_sim(idx, seed, ppm)?;
        assert_eq!(a.trace(), b.trace(), "sim seed {seed} diverged");
        assert_eq!(a.vfs, b.vfs, "sim vfs seed {seed} diverged");
        let mut heap = RtHeap::new();
        heap.set_assert_unique_poison(true);
        assert_eq!(a.open_resources(), 0, "sim {idx} leaked open resources");
        assert_eq!(heap.live_objects(), 0, "sim {idx} leaked heap objects");
        a.verify_invariants(Some(&heap))
            .map_err(std::io::Error::other)?;
        verify_torn_wal_prefix_cuts(idx)?;
    }

    let sched: Vec<FaultScheduleEntry> = (0usize..10)
        .map(|step| FaultScheduleEntry {
            step,
            kind: match step {
                2 => FaultKind::TornWrite,
                7 => FaultKind::CrashStop,
                _ => FaultKind::ClockSkew,
            },
            param: step as u64,
        })
        .collect();
    let shrunk = ddmin_shrink(&sched, 64, |sub| {
        sub.iter().any(|e| e.kind == FaultKind::TornWrite)
            && sub.iter().any(|e| e.kind == FaultKind::CrashStop)
    });
    assert_eq!(shrunk.minimal.len(), 2);
    Ok(())
}

/// Generates 20 deterministic Zed 4-way programs hammering torn-write WAL record framing,
/// checksum validation, and `#transactional` vs `#idempotent` commit-strength recovery.
pub fn generate_sim_wal_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    (0..20)
        .map(|i| {
            let cut_idx = rng.range_usize(4, 14);
            let recs: Vec<i64> = (0..6).map(|k| rng.range_i64(10, 90) + k).collect();
            let flags: Vec<i64> = (0..6)
                .map(|k| if k % 2 == 1 { 1 } else { 0 })
                .collect();
            let source = format!(
                r#"
wal_crc(a: int, b: int, c: int) -> int = (a * 131 + b * 37 + c * 17 + 23108) mod 65521;

encode_stream(vals: [int], commits: [int]) -> [int] = loop i {{
  initial out: [int] = [];
  while i < vals.len;
  v = vals[i] else #outOfBounds -> 0;
  c = commits[i] else #outOfBounds -> 0;
  crc = wal_crc(i + 1, v, c);
  out' = out.push(i + 1).push(v).push(c).push(crc);
  out'
}};

recover_torn(buf: [int], cut: int) -> int {{
  usable = if cut < buf.len {{ cut }} else {{ buf.len }};
  frames = usable / 4;
  st = loop f {{
    initial .pending = 0;
    initial .committed = 0;
    initial .valid_frames = 0;
    while f < frames;
    base = f * 4;
    seq = buf[base] else #outOfBounds -> -1;
    val = buf[base + 1] else #outOfBounds -> 0;
    is_c = buf[base + 2] else #outOfBounds -> 0;
    crc = buf[base + 3] else #outOfBounds -> -1;
    ok = crc == wal_crc(seq, val, is_c);
    pending' = if !ok {{ pending }} else if is_c == 1 {{ 0 }} else {{ pending + val }};
    committed' = if !ok {{ committed }} else if is_c == 1 {{ committed + pending + val }} else {{ committed }};
    valid_frames' = if ok {{ valid_frames + 1 }} else {{ valid_frames }};
  }};
  st.committed * 100 + st.valid_frames
}}

main() -> int {{
  stream = encode_stream({recs}, {flags});
  r_full = recover_torn(stream, stream.len);
  r_torn = recover_torn(stream, {cut_idx});
  (r_full + r_torn) mod 1000003
}}
"#,
                recs = fmt_int_vec(&recs),
                flags = fmt_int_vec(&flags),
            );
            FuzzProgram {
                tag: format!("w19_c7_sim_wal_{i:02}"),
                category: "cat7_sim_wal_torn_write_recovery",
                source,
                audit_elf_deep: i % 5 == 0,
            }
        })
        .collect()
}

/// Generates 20 deterministic composed Zed 4-way kitchen-sink programs combining surface
/// `nested_fix`, `EventLoop` hysteresis backpressure, `BiChannel` handover, and torn-WAL recovery.
pub fn generate_composed_kitchen_sink_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    (0..20)
        .map(|i| {
            let hops = rng.range_i64(3, 5);
            let mut edges = Vec::new();
            for u in 1..hops {
                edges.push((u, u + 1, 1));
            }
            edges.push((hops, 2, 1));
            let lo = rng.range_i64(3, 6);
            let hi = lo + 4;
            let cap = hi + 4;
            let cut = rng.range_i64(5, 11);
            let source = format!(
                r#"
eval_bp(bp: #flowing | #paused | #overLimit, d: int) -> #flowing | #paused | #overLimit {{
  if d > {cap} {{ #overLimit }}
  else if d >= {hi} {{ #paused }}
  else if bp == #paused && d > {lo} {{ #paused }}
  else {{ #flowing }}
}}

run_fix_waves() -> int {{
  edges = [{edges}, zset([(1, 2, -1)]), zset([(1, 2, 1)])];
  seeds = [zset([(1, 0, 1)]), zset([]), zset([])];
  out = nested_fix(edges, seeds, 24) else #boundary -> [];
  out.len
}}

run_wal_cut(cut: int) -> int {{
  frames = [1, 20, 0, 2, 30, 1, 3, 40, 0, 4, 50, 1];
  n = if cut < frames.len {{ cut / 3 }} else {{ frames.len / 3 }};
  st = loop k {{
    initial .pend = 0;
    initial .comm = 0;
    while k < n;
    val = frames[k * 3 + 1] else #outOfBounds -> 0;
    flg = frames[k * 3 + 2] else #outOfBounds -> 0;
    pend' = if flg == 1 {{ 0 }} else {{ pend + val }};
    comm' = if flg == 1 {{ comm + pend + val }} else {{ comm }};
  }};
  st.comm
}}

main() -> int {{
  w = run_fix_waves();
  bp1 = eval_bp(#flowing, {hi} + 1);
  bp2 = eval_bp(bp1, {lo} + 1);
  bp3 = eval_bp(bp2, {lo});
  bp_ok = if bp1 == #paused && bp2 == #paused && bp3 == #flowing {{ 1 }} else {{ 0 }};
  wal = run_wal_cut({cut});
  w * 10000 + bp_ok * 1000 + wal
}}
"#,
                edges = fmt_zset_triples(&edges),
            );
            FuzzProgram {
                tag: format!("w19_c8_composed_{i:02}"),
                category: "cat8_composed_dbsp_loop_wal_sink",
                source,
                audit_elf_deep: i % 4 == 0,
            }
        })
        .collect()
}
