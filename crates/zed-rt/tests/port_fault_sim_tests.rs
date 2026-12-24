//! Integration tests for deterministic fault-injection simulation (`FaultSimPortHost`),
//! durable-vs-pending torn-write WAL VFS double (`WalVfs`), CRC32 WAL recovery
//! (`#transactional` vs `#idempotent(key)`), 1-minimal `ddmin_shrink`, and leak invariants.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::port_fault_sim::{
    DEFAULT_CLOCK_SKEW_NS, DEFAULT_WALL_NS, FaultSimConfig, FaultSimPortHost, ddmin_shrink,
};
use zed_rt::port_fault_wal::{
    ALL_FAULT_KINDS, FAULT_PPM_SCALE, FaultKind, FaultMask, FaultPrng, FaultScheduleEntry,
    WAL_CRC_BYTES, WAL_HEADER_BYTES, WalRecord, WalVfs, encode_wal_record, recover_wal_bytes,
};
use zed_rt::{CommitStrength, PortCaps, PortError, RtHeap, RtPortHost};

type TestRes = Result<(), Box<dyn Error>>;

fn full_caps() -> Result<PortCaps, PortError> {
    PortCaps::stdio()
        .with_clock(true)
        .with_log(true)
        .allow_read("db")?
        .allow_write("db")
}

fn run_seeded_workload(
    seed: u64,
    mask: FaultMask,
    ppm: u32,
) -> Result<FaultSimPortHost, PortError> {
    let mut host = FaultSimPortHost::new(full_caps()?, FaultSimConfig::new(seed, mask, ppm))
        .with_stdin("line1\r\nline2\n");
    let _ = host.stdin_read_line()?;
    let _ = host.stdout_write(b"ok");
    let _ = host.stderr_write(b"err");
    let _ = host.log_write("start");
    for i in 0u64..12 {
        let path = format!("db/seg_{}.wal", i % 3);
        let rec = WalRecord {
            seq: i,
            tx_id: i / 2,
            strength: if i % 2 == 0 {
                CommitStrength::Transactional
            } else {
                CommitStrength::Idempotent
            },
            is_commit: i % 2 == 1,
            idem_key: format!("k{}", i % 4),
            payload: format!("payload-{i:04}").into_bytes(),
        };
        let bytes = encode_wal_record(&rec);
        let _ = host.file_write(&path, &bytes);
        let _ = host.fsync_path(&path);
        let _ = host.file_read(&path);
        let _ = host.clock_now();
        if host.crashed {
            host.restart();
        }
    }
    Ok(host)
}

#[test]
fn multi_seed_determinism_and_fault_metadata() -> TestRes {
    for (idx, kind) in ALL_FAULT_KINDS.iter().enumerate() {
        assert_eq!(kind.bit(), 1u32 << idx);
        assert!(!kind.atom_name().is_empty());
        assert!(FaultMask::ALL.contains(*kind));
        assert!(FaultMask::of(*kind).contains(*kind));
        assert!(!FaultMask::NONE.contains(*kind));
    }
    assert!(FaultMask::NONE.is_empty());

    let mut prng = FaultPrng::new(77);
    assert_eq!(prng.state(), 77);
    assert_eq!(prng.next_range(0), 0);
    assert!(!prng.next_bool_ppm(0));
    assert!(prng.next_bool_ppm(FAULT_PPM_SCALE));

    let mask = FaultMask::ALL;
    for seed in [1u64, 42, 9_999, 0xDEAD_BEEF] {
        let a = run_seeded_workload(seed, mask, 350_000)?;
        let b = run_seeded_workload(seed, mask, 350_000)?;
        assert_eq!(a.trace(), b.trace(), "trace diverged for seed {seed}");
        assert_eq!(a.injected_schedule(), b.injected_schedule());
        assert_eq!(a.vfs, b.vfs);
        assert_eq!(a.stdout, b"ok");
        assert_eq!(a.stderr, b"err");
        assert_eq!(a.logs, vec!["start".to_owned()]);
        a.verify_invariants(None).map_err(std::io::Error::other)?;
    }

    let s1 = run_seeded_workload(101, mask, 400_000)?;
    let s2 = run_seeded_workload(202, mask, 400_000)?;
    assert_ne!(
        s1.trace(),
        s2.trace(),
        "distinct seeds must explore distinct fault schedules"
    );
    Ok(())
}

#[test]
fn wal_torn_write_prefix_and_tx_vs_idempotent_recovery() -> TestRes {
    let mut vfs = WalVfs::new();
    let tx1_a = make_tx_rec(1, 10, false, b"debit-50");
    let tx1_b = make_tx_rec(2, 10, true, b"credit-50");
    let idem_1 = WalRecord {
        seq: 3,
        tx_id: 0,
        strength: CommitStrength::Idempotent,
        is_commit: true,
        idem_key: "order-42".to_owned(),
        payload: b"v1".to_vec(),
    };
    let idem_dup = WalRecord {
        seq: 4,
        tx_id: 0,
        strength: CommitStrength::Idempotent,
        is_commit: true,
        idem_key: "order-42".to_owned(),
        payload: b"v1-retry".to_vec(),
    };
    let raw_rec = WalRecord {
        seq: 5,
        tx_id: 0,
        strength: CommitStrength::Raw,
        is_commit: false,
        idem_key: String::new(),
        payload: b"metric".to_vec(),
    };
    let tx2_uncommitted = make_tx_rec(6, 20, false, b"partial-tx");

    for r in [
        &tx1_a,
        &tx1_b,
        &idem_1,
        &idem_dup,
        &raw_rec,
        &tx2_uncommitted,
    ] {
        vfs.append_wal_record("db/main.wal", r);
    }
    assert!(vfs.read_durable("db/main.wal").is_none());
    assert!(vfs.fsync("db/main.wal"));
    assert!(!vfs.fsync("db/missing.wal"));

    let full = vfs
        .read_durable("db/main.wal")
        .ok_or("missing durable")?
        .to_vec();
    let rec_full = vfs.recover_wal("db/main.wal");
    assert_eq!(rec_full.valid_bytes, full.len());
    assert_eq!(rec_full.discarded_tail_bytes, 0);
    assert_eq!(rec_full.committed_tx.len(), 2);
    assert_eq!(rec_full.rolled_back_tx_records, 1);
    assert_eq!(
        rec_full
            .idempotent_entries
            .get("order-42")
            .map(Vec::as_slice),
        Some(b"v1".as_slice())
    );
    assert_eq!(rec_full.deduplicated_retries, 1);
    assert_eq!(rec_full.raw_records.len(), 1);

    // Every strict torn-prefix cut must decode cleanly with zero partial garbage.
    for cut in 0..full.len() {
        let r = recover_wal_bytes(&full[..cut]);
        assert_eq!(r.valid_bytes + r.discarded_tail_bytes, cut);
        assert!(r.committed_tx.is_empty() || r.committed_tx.len() == 2);
    }

    // Corrupting one byte inside the final record's CRC or payload truncates only that tail.
    let mut bad_crc = full.clone();
    let last = bad_crc.len() - 1;
    bad_crc[last] ^= 0xFF;
    let r_crc = recover_wal_bytes(&bad_crc);
    assert!(r_crc.discarded_tail_bytes > 0);
    assert_eq!(r_crc.committed_tx.len(), 2);

    // Invalid strength tag and invalid UTF-8 key fail closed.
    let mut bad_tag = encode_wal_record(&tx1_a);
    bad_tag[5] = 99;
    assert_eq!(recover_wal_bytes(&bad_tag).valid_bytes, 0);
    let mut bad_utf8 = encode_wal_record(&idem_1);
    bad_utf8[WAL_HEADER_BYTES] = 0xFF;
    let body_len = bad_utf8.len() - WAL_CRC_BYTES;
    let crc = zed_rt::crc32_ieee(&bad_utf8[..body_len]);
    bad_utf8[body_len..].copy_from_slice(&crc.to_le_bytes());
    assert_eq!(recover_wal_bytes(&bad_utf8).valid_bytes, 0);
    assert_eq!(vfs.recover_wal("db/nonexistent.wal").valid_bytes, 0);
    Ok(())
}

#[test]
fn crash_stop_reorder_torn_and_open_resource_invariants() -> TestRes {
    let mut vfs = WalVfs::new();
    let h1 = vfs.open_handle();
    let h2 = vfs.open_handle();
    assert_eq!(vfs.open_resources(), 2);
    assert!(vfs.close_handle(h1));
    assert_eq!(vfs.open_resources(), 1);

    vfs.write_pending("db/a.wal", b"aaaa-pending-1".to_vec());
    vfs.write_pending("db/b.wal", b"bbbb-pending-2".to_vec());
    let summary = vfs.simulate_crash(
        1337,
        FaultMask::of(FaultKind::ReorderPending).union(FaultMask::of(FaultKind::TornWrite)),
    );
    assert_eq!(summary.closed_handles, 1);
    assert_eq!(summary.reordered_writes, 1);
    assert_eq!(vfs.open_resources(), 0);
    assert!(!vfs.close_handle(h2));

    // Drop unflushed pending write when TORN_WRITE is off.
    vfs.write_pending("db/c.wal", b"unflushed".to_vec());
    let drop_sum = vfs.simulate_crash(99, FaultMask::of(FaultKind::FsyncDrop));
    assert_eq!(drop_sum.dropped_paths, 1);
    assert!(vfs.read_durable("db/c.wal").is_none());

    // Verify verify_invariants catches both leaked handles and leaked RtHeap objects.
    let mut host = FaultSimPortHost::new(full_caps()?, FaultSimConfig::new(7, FaultMask::NONE, 0));
    let mut heap = RtHeap::new();
    assert!(host.verify_invariants(Some(&heap)).is_ok());

    let leaked_h = host.vfs.open_handle();
    assert!(host.verify_invariants(Some(&heap)).is_err());
    assert!(host.vfs.close_handle(leaked_h));

    let leaked_w = heap.alloc_bytes_owned(b"0123456789abcdef-heap-leak")?;
    assert!(host.verify_invariants(Some(&heap)).is_err());
    heap.release(leaked_w).map_err(|e| format!("{e:?}"))?;
    assert!(host.verify_invariants(Some(&heap)).is_ok());
    Ok(())
}

#[test]
fn scheduled_faults_all_kinds_and_cap_checks() -> TestRes {
    // Capability denials on deny-all host.
    let mut denied = FaultSimPortHost::new(
        PortCaps::deny_all(),
        FaultSimConfig::new(1, FaultMask::NONE, 0),
    );
    assert!(matches!(
        denied.stdin_read_line(),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.stdout_write(b"x"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.stderr_write(b"x"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.file_read("db/a"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.file_write("db/a", b"x"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.file_exists("db/a"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.file_list("db"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.clock_now(),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.log_write("m"),
        Err(PortError::PermissionDenied { .. })
    ));

    // Explicit schedule exercising every fault kind deterministically.
    let fse = |step, kind, param| FaultScheduleEntry { step, kind, param };
    let sched = [
        fse(0, FaultKind::IoTimeout, 1),
        fse(1, FaultKind::Eintr, 2),
        fse(2, FaultKind::TornWrite, 5),
        fse(3, FaultKind::FsyncDrop, 3),
        fse(4, FaultKind::FsyncDrop, 4),
        fse(5, FaultKind::PermissionDenied, 6),
        fse(6, FaultKind::ClockSkew, 1234),
        fse(7, FaultKind::CrashStop, 77),
    ];
    let mut cfg = FaultSimConfig::new(42, FaultMask::ALL, 0);
    cfg.max_disk_bytes = 64;
    let mut host = FaultSimPortHost::new(full_caps()?, cfg).with_schedule(&sched);
    assert!(host.caps().clock);
    for _ in 0..3 {
        assert!(matches!(
            host.file_write("db/a", b"hello-world"),
            Err(PortError::Io { .. })
        ));
    }
    assert!(host.file_write("db/b", b"buffered").is_ok());
    assert!(host.fsync_path("db/b").is_ok()); // fsyncDrop silently drops durability
    assert!(matches!(
        host.file_read("db/a"),
        Err(PortError::PermissionDenied { .. })
    ));
    let clk = host.clock_now()?;
    assert!(
        clk.wall_ns > DEFAULT_WALL_NS && clk.wall_ns <= DEFAULT_WALL_NS + DEFAULT_CLOCK_SKEW_NS
    );
    assert_eq!(host.monotonic_ns_unchecked(), clk.monotonic_ns);
    assert!(matches!(host.file_read("db/a"), Err(PortError::Io { .. })));
    assert!(host.crashed);
    assert!(matches!(host.file_read("db/a"), Err(PortError::Io { .. })));
    assert!(matches!(
        host.file_write("db/a", b"x"),
        Err(PortError::Io { .. })
    ));
    host.restart();
    assert!(host.file_exists("db/a")?);
    assert!(!host.file_list("db")?.is_empty());
    assert!(matches!(
        host.file_read("db/nope"),
        Err(PortError::NotFound { .. })
    ));
    // Quota enforcement -> #diskFull
    assert!(matches!(
        host.file_write("db/big", &[7u8; 100]),
        Err(PortError::Io { .. })
    ));
    assert_eq!(host.open_resources(), 0);
    assert!(host.recover_wal("db/a").is_ok());
    Ok(())
}

#[test]
fn ddmin_shrink_proves_one_minimality_on_single_and_pair_faults() -> TestRes {
    // 1. Pair-interaction failure: fails iff BOTH step 3 (#tornWrite) AND step 9 (#crashStop) are present.
    let mut full = Vec::new();
    for step in 0..16 {
        let kind = ALL_FAULT_KINDS[step % ALL_FAULT_KINDS.len()];
        full.push(FaultScheduleEntry {
            step,
            kind,
            param: step as u64 + 1,
        });
    }
    full[3].kind = FaultKind::TornWrite;
    full[9].kind = FaultKind::CrashStop;

    let oracle = |cand: &[FaultScheduleEntry]| -> bool {
        let has_a = cand
            .iter()
            .any(|e| e.step == 3 && e.kind == FaultKind::TornWrite);
        let has_b = cand
            .iter()
            .any(|e| e.step == 9 && e.kind == FaultKind::CrashStop);
        has_a && has_b
    };
    assert!(oracle(&full));
    let res = ddmin_shrink(&full, 200, oracle);
    assert_eq!(res.original_len, 16);
    assert_eq!(res.minimal.len(), 2);
    assert!(res.is_one_minimal);
    assert!(oracle(&res.minimal));
    // Directly verify 1-minimality: dropping either remaining fault clears the failure.
    assert!(!oracle(&res.minimal[..1]));
    assert!(!oracle(&res.minimal[1..]));

    // 2. Budget-exhausted shrinker reports is_one_minimal = false cleanly.
    let tight = ddmin_shrink(&full, 2, oracle);
    assert!(!tight.is_one_minimal);
    assert_eq!(tight.iterations, 2);

    // 3. End-to-end FaultSimPortHost shrink: find minimal fault causing file_write error.
    let mut host = FaultSimPortHost::new(
        full_caps()?,
        FaultSimConfig::new(5, FaultMask::ALL, 500_000),
    );
    for _ in 0..8 {
        let _ = host.file_write("db/k", b"data-payload");
        if host.crashed {
            host.restart();
        }
    }
    let injected = host.injected_schedule().to_vec();
    assert!(!injected.is_empty());
    let shrunk = ddmin_shrink(&injected, 128, |cand| {
        let mut h = FaultSimPortHost::new(
            full_caps().unwrap_or_else(|_| PortCaps::deny_all()),
            FaultSimConfig::new(5, FaultMask::ALL, 0),
        )
        .with_schedule(cand);
        let mut failed = false;
        for _ in 0..8 {
            if h.file_write("db/k", b"data-payload").is_err() {
                failed = true;
            }
            if h.crashed {
                h.restart();
            }
        }
        failed
    });
    assert_eq!(shrunk.minimal.len(), 1);
    assert!(shrunk.is_one_minimal);
    Ok(())
}

fn make_tx_rec(seq: u64, tx_id: u64, is_commit: bool, payload: &[u8]) -> WalRecord {
    WalRecord {
        seq,
        tx_id,
        strength: CommitStrength::Transactional,
        is_commit,
        idem_key: String::new(),
        payload: payload.to_vec(),
    }
}

#[test]
fn wal_vfs_append_interleaved_fsync_crash_torn_and_initial_file() -> TestRes {
    let mut vfs = WalVfs::new();
    let r0 = make_tx_rec(1, 1, false, b"init-a");
    let r1 = make_tx_rec(2, 1, true, b"init-b");
    let r2 = make_tx_rec(3, 2, false, b"post-fsync-a");
    let r3 = make_tx_rec(4, 2, true, b"post-fsync-b");

    // 1. Non-existing-file initial append populates pending only, never durable.
    assert!(vfs.read_visible("db/seq.wal").is_none());
    vfs.append_wal_record("db/seq.wal", &r0);
    assert_eq!(
        vfs.read_visible("db/seq.wal"),
        Some(encode_wal_record(&r0).as_slice())
    );
    assert!(vfs.read_durable("db/seq.wal").is_none());

    // 2. Sequential append + fsync persists exact concatenation; post-fsync append dropped on FsyncDrop crash.
    vfs.append_wal_record("db/seq.wal", &r1);
    assert!(vfs.fsync("db/seq.wal"));
    let synced_len = vfs
        .read_durable("db/seq.wal")
        .ok_or("missing durable")?
        .len();
    vfs.append_wal_record("db/seq.wal", &r2);
    vfs.append_wal_record("db/seq.wal", &r3);
    assert!(vfs.total_bytes() > synced_len);
    let drop_sum = vfs.simulate_crash(17, FaultMask::of(FaultKind::FsyncDrop));
    assert_eq!(drop_sum.dropped_paths, 1);
    assert_eq!(
        vfs.read_durable("db/seq.wal").map(<[u8]>::len),
        Some(synced_len)
    );
    assert_eq!(vfs.recover_wal("db/seq.wal").committed_tx.len(), 2);

    // 3. Re-append after crash + TornWrite crash truncates pending tail; recovery discards only torn tail.
    vfs.append_wal_record("db/seq.wal", &r2);
    vfs.append_wal_record("db/seq.wal", &r3);
    let torn_sum = vfs.simulate_crash(29, FaultMask::of(FaultKind::TornWrite));
    assert_eq!(torn_sum.torn_paths, 1);
    let dur = vfs
        .read_durable("db/seq.wal")
        .ok_or("missing torn durable")?;
    let rec_torn = vfs.recover_wal("db/seq.wal");
    assert_eq!(
        rec_torn.valid_bytes + rec_torn.discarded_tail_bytes,
        dur.len()
    );

    // 4. Explicit write_torn_prefix followed by append_wal_record + ReorderPending + write_pending overwrite.
    let mut full = encode_wal_record(&r0);
    full.extend_from_slice(&encode_wal_record(&r1));
    vfs.write_torn_prefix("db/torn.wal", &full, encode_wal_record(&r0).len() + 5);
    let rec_pre = vfs.recover_wal("db/torn.wal");
    assert_eq!(rec_pre.discarded_tail_bytes, 5);
    assert_eq!(rec_pre.rolled_back_tx_records, 1);

    let mut rvfs = WalVfs::new();
    rvfs.append_wal_record("db/r.wal", &r0);
    rvfs.append_wal_record("db/r.wal", &r1);
    let r_sum = rvfs.simulate_crash(7, FaultMask::of(FaultKind::ReorderPending));
    assert_eq!(r_sum.reordered_writes, 1);
    assert!(rvfs.read_durable("db/r.wal").is_some());

    let mut ovfs = WalVfs::new();
    ovfs.append_wal_record("db/o.wal", &r0);
    ovfs.write_pending("db/o.wal", b"overwritten".to_vec());
    let o_sum = ovfs.simulate_crash(3, FaultMask::of(FaultKind::ReorderPending));
    assert_eq!(o_sum.reordered_writes, 1);
    assert!(ovfs.read_durable("db/o.wal").is_some());
    Ok(())
}
