//! Family 4 (40 cases): Generation-tagged `ffi_handle` double-consume,
//! use-after-stop, ABA stale-generation traps, DAG-postorder `stop_release_into`,
//! `HeldBuffer` ordering, `HandleLossTracker` `#lost` cleanup, framed IPC
//! integrity/corruption rejection, and `ffi_isolate` Landlock + seccomp-bpf
//! policy verification.

use std::error::Error;

use zed_rt::ffi_handle::{
    ConsumeMode, ConsumeOutcome, FailureAtom, FfiHandleError, FfiHandleRegistry,
    FinalizerReturnMapping, HandleConsumePolicy, HandleId, HandleKind, HandleSpec, HandleState,
    StopReleaseReport, compute_registry_digest,
};
use zed_rt::ffi_isolate::{
    AUDIT_ARCH_X86_64, HandleLossTracker, IPC_FRAME_HEADER_BYTES, IsolateConfig, IsolateFailure,
    IsolateFrame, IsolateFrameKind, SECCOMP_RET_ALLOW, SECCOMP_RET_KILL_PROCESS,
    compile_sandbox_policy, decode_frame_slice, decode_sandbox_policy_bytes, encode_frame_into,
    encode_sandbox_policy_bytes, verify_and_eval_seccomp_bpf,
};
use zed_rt::{ResourceConsumeContract, RtHeap};

use crate::Rng;

fn auto_ptr(addr: u64, keeps: Vec<HandleId>) -> HandleSpec {
    HandleSpec {
        kind: HandleKind::OpaquePtr {
            raw_addr: addr,
            type_tag: "c_obj".to_owned(),
            required_align: 8,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "c_free".to_owned(),
        },
        keeps,
        not_passed_during_stop: false,
    }
}

fn tx_contract(on_abort: Option<&str>) -> Result<ResourceConsumeContract, Box<dyn Error>> {
    Ok(ResourceConsumeContract::new(
        "Txn",
        vec!["commit".to_owned(), "rollback".to_owned()],
        "call commit or rollback",
        on_abort.map(ToOwned::to_owned),
    )?)
}

fn run_handle_double_consume_and_aba_cases(rng: &mut Rng) -> Result<usize, Box<dyn Error>> {
    let mut passed = 0usize;
    let map = FinalizerReturnMapping::ZeroIsOk {
        nonzero_atom: FailureAtom::CloseFailed,
        overrides: vec![(5, FailureAtom::Busy)],
    };

    // Cases 0..10: double-consume + slot-reuse ABA stale-generation traps with RtHeap zero-leak.
    for idx in 0..10 {
        let mut reg = FfiHandleRegistry::default();
        let mut heap = RtHeap::new();
        let word = heap.alloc_bytes_owned(format!("w24_h_{idx}").as_bytes())?;
        let addr = 0x1000 + ((idx as u64 + 1) * 16);
        let h1 = reg.register_with_pinned_word(
            HandleSpec {
                kind: HandleKind::OpaquePtr {
                    raw_addr: addr,
                    type_tag: "txn".to_owned(),
                    required_align: 8,
                },
                policy: HandleConsumePolicy::MustConsume {
                    contract: tx_contract(Some("rollback"))?,
                },
                keeps: Vec::new(),
                not_passed_during_stop: false,
            },
            &word,
            &mut heap,
        )?;

        assert!(matches!(
            reg.consume_with_finalizer(
                h1,
                "evil_drop",
                ConsumeMode::Unconditional,
                &map,
                Some(&mut heap),
                |_| 0
            ),
            Err(FfiHandleError::UnauthorizedConsumer { .. })
        ));
        assert!(matches!(
            reg.consume_with_finalizer(h1, "commit", ConsumeMode::Unconditional, &map, None, |_| 0),
            Err(FfiHandleError::MissingHeapForPinnedWord { .. })
        ));
        let busy = reg.consume_with_finalizer(
            h1,
            "commit",
            ConsumeMode::UnlessCode(5),
            &map,
            Some(&mut heap),
            |_| 5,
        )?;
        assert!(matches!(
            busy,
            ConsumeOutcome::FailedAtom { retained: true, .. }
        ));
        assert!(reg.is_live(h1));

        let rc = if idx % 2 == 0 { 0 } else { 77 };
        let _ = reg.consume_with_finalizer(
            h1,
            "commit",
            ConsumeMode::Unconditional,
            &map,
            Some(&mut heap),
            |_| rc,
        )?;
        assert!(!reg.is_live(h1));

        assert!(matches!(
            reg.consume_with_finalizer(
                h1,
                "commit",
                ConsumeMode::Unconditional,
                &map,
                Some(&mut heap),
                |_| 0
            ),
            Err(FfiHandleError::AlreadyConsumed { id, .. }) if id == h1
        ));

        let h2 = reg.register(auto_ptr(addr + 8, Vec::new()))?;
        assert_eq!(h2.slot, h1.slot);
        assert_eq!(h2.generation, h1.generation + 1);
        assert!(matches!(
            reg.consume_with_finalizer(
                h1,
                "c_free",
                ConsumeMode::Unconditional,
                &map,
                Some(&mut heap),
                |_| 0
            ),
            Err(FfiHandleError::StaleGeneration { id, current_generation })
                if id == h1 && current_generation == h2.generation
        ));
        let _ = reg.stop_release_all(Some(&mut heap), |_, _, _| 0)?;
        heap.release(word)?;
        assert_eq!(heap.live_objects(), 0);
        let _ = rng.next_u64();
        passed += 1;
    }

    Ok(passed)
}

fn run_use_after_stop_and_dag_cases() -> Result<usize, Box<dyn Error>> {
    let mut passed = 0usize;
    let map = FinalizerReturnMapping::zero_is_ok_close_failed();

    // Cases 10..18: 8 DAG-postorder stop-release + use-after-stop traps.
    for depth in 2..=9usize {
        let mut reg = FfiHandleRegistry::default();
        let mut heap = RtHeap::new();
        let mut words = Vec::with_capacity(depth);
        let mut chain = Vec::with_capacity(depth);
        for k in 0..depth {
            let w = heap.alloc_bytes_owned(format!("dag_{depth}_{k}").as_bytes())?;
            let keeps = if k == 0 { vec![] } else { vec![chain[k - 1]] };
            let id = reg.register_with_pinned_word(
                auto_ptr(0x2000 + (k as u64) * 16, keeps),
                &w,
                &mut heap,
            )?;
            words.push(w);
            chain.push(id);
        }
        assert!(matches!(
            reg.consume_with_finalizer(
                chain[0],
                "c_free",
                ConsumeMode::Unconditional,
                &map,
                Some(&mut heap),
                |_| 0
            ),
            Err(FfiHandleError::HasActiveDependents { .. })
        ));

        let mut report = StopReleaseReport::with_capacity(depth);
        reg.stop_release_into(&mut report, Some(&mut heap), |_, _, _| 0)?;
        assert_eq!(report.entries.len(), depth);
        assert_eq!(report.entries[0].id, chain[depth - 1]);
        assert_eq!(report.entries[depth - 1].id, chain[0]);

        for &id in &chain {
            assert!(matches!(
                reg.consume_with_finalizer(
                    id,
                    "c_free",
                    ConsumeMode::Unconditional,
                    &map,
                    Some(&mut heap),
                    |_| 0
                ),
                Err(FfiHandleError::AlreadyConsumed {
                    state: HandleState::StopReleased,
                    ..
                })
            ));
        }
        for w in words {
            heap.release(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
        passed += 1;
    }

    // Cases 18..24: 6 registration validation traps.
    let mut reg = FfiHandleRegistry::default();
    let bad_specs: [HandleSpec; 5] = [
        auto_ptr(0, vec![]),
        HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: 0x1003,
                type_tag: "aligned8".to_owned(),
                required_align: 8,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "f".to_owned(),
            },
            keeps: vec![],
            not_passed_during_stop: false,
        },
        HandleSpec {
            kind: HandleKind::IntegerFd {
                raw_fd: -1,
                min_valid: 0,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "close".to_owned(),
            },
            keeps: vec![],
            not_passed_during_stop: false,
        },
        HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: 0x1000,
                type_tag: "bad_align".to_owned(),
                required_align: 3,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "f".to_owned(),
            },
            keeps: vec![],
            not_passed_during_stop: false,
        },
        HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: 0x1000,
                type_tag: "   ".to_owned(),
                required_align: 8,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "f".to_owned(),
            },
            keeps: vec![],
            not_passed_during_stop: false,
        },
    ];
    for spec in bad_specs {
        assert!(reg.register(spec).is_err());
        passed += 1;
    }
    assert!(matches!(
        reg.consume_with_finalizer(
            HandleId::new(999, 1),
            "f",
            ConsumeMode::Unconditional,
            &map,
            None,
            |_| 0,
        ),
        Err(FfiHandleError::UnknownHandle { .. })
    ));
    let _ = compute_registry_digest(&reg);
    passed += 1;

    Ok(passed)
}

fn run_isolate_loss_ipc_and_sandbox_cases(rng: &mut Rng) -> Result<usize, Box<dyn Error>> {
    let mut passed = 0usize;

    // Cases 24..30: 6 HandleLossTracker topological `#lost` cleanup + post-loss traps.
    for idx in 0..6 {
        let mut reg = FfiHandleRegistry::default();
        let mut heap = RtHeap::new();
        let mut tracker = HandleLossTracker::new();
        let w1 = heap.alloc_bytes_owned(b"iso_parent")?;
        let w2 = heap.alloc_bytes_owned(b"iso_child")?;
        let h1 = reg.register_with_pinned_word(
            auto_ptr(0x5000 + (idx as u64) * 32, vec![]),
            &w1,
            &mut heap,
        )?;
        let h2 = reg.register_with_pinned_word(
            auto_ptr(0x6000 + (idx as u64) * 32, vec![h1]),
            &w2,
            &mut heap,
        )?;
        tracker.track(h1);
        tracker.track(h2);
        assert!(tracker.mark_all_lost(&mut reg, None).is_err());
        assert_eq!(tracker.len(), 2);
        let lost_n = tracker.mark_all_lost(&mut reg, Some(&mut heap))?;
        assert_eq!(lost_n, 2);
        assert_eq!(reg.state(h1), Some(HandleState::Lost));
        assert_eq!(reg.state(h2), Some(HandleState::Lost));
        assert!(matches!(
            reg.consume_with_finalizer(
                h1,
                "c_free",
                ConsumeMode::Unconditional,
                &FinalizerReturnMapping::zero_is_ok_close_failed(),
                Some(&mut heap),
                |_| 0,
            ),
            Err(FfiHandleError::AlreadyConsumed {
                state: HandleState::Lost,
                ..
            })
        ));
        heap.release(w1)?;
        heap.release(w2)?;
        assert_eq!(heap.live_objects(), 0);
        passed += 1;
    }

    // Cases 30..36: 6 framed IPC round-trip + corruption/truncation/bad-magic/oversize rejections.
    let frame = IsolateFrame::new(
        IsolateFrameKind::Request,
        42,
        7,
        vec![HandleId::new(0, 1), HandleId::new(1, 2)],
        vec![0xAB; 64],
    );
    let mut wire = Vec::new();
    encode_frame_into(&frame, 4096, &mut wire)?;
    let decoded = decode_frame_slice(&wire, 4096)?;
    assert_eq!(decoded, frame);
    passed += 1;

    let mut flipped = wire.clone();
    flipped[IPC_FRAME_HEADER_BYTES + 20] ^= 0xFF;
    assert!(decode_frame_slice(&flipped, 4096).is_err());
    passed += 1;

    let mut bad_magic = wire.clone();
    bad_magic[0] = b'X';
    assert!(matches!(
        decode_frame_slice(&bad_magic, 4096),
        Err(IsolateFailure::ProtocolError { .. })
    ));
    passed += 1;

    let mut bad_ver = wire.clone();
    bad_ver[8] = 99;
    assert!(matches!(
        decode_frame_slice(&bad_ver, 4096),
        Err(IsolateFailure::ProtocolError { .. })
    ));
    passed += 1;

    assert!(decode_frame_slice(&wire[..wire.len() - 5], 4096).is_err());
    passed += 1;

    assert!(matches!(
        decode_frame_slice(&wire, 16),
        Err(IsolateFailure::ResourceLimit { .. })
    ));
    passed += 1;

    // Cases 36..40: 4 deterministic Landlock + seccomp-bpf policy compile/wire/eval checks.
    for abi in [1u32, 3, 4, 6] {
        let cfg = IsolateConfig::new("w24_iso");
        let pol = compile_sandbox_policy(&cfg, abi)?;
        let raw = encode_sandbox_policy_bytes(&pol);
        let dec = decode_sandbox_policy_bytes(&raw)?;
        assert_eq!(dec.policy_digest, pol.policy_digest);
        let ok_act = verify_and_eval_seccomp_bpf(&pol.seccomp, AUDIT_ARCH_X86_64, 0)?;
        assert_eq!(ok_act, SECCOMP_RET_ALLOW);
        let kill_act = verify_and_eval_seccomp_bpf(&pol.seccomp, AUDIT_ARCH_X86_64, 101)?;
        assert_ne!(kill_act, SECCOMP_RET_ALLOW);
        let wrong_arch = verify_and_eval_seccomp_bpf(&pol.seccomp, 0xDEAD_BEEF, 0)?;
        assert_eq!(wrong_arch, SECCOMP_RET_KILL_PROCESS);
        let _ = rng.next_u64();
        passed += 1;
    }

    Ok(passed)
}

pub(crate) fn run_40_cases() -> Result<usize, Box<dyn Error>> {
    let mut rng = Rng::new(0x2404_F150);
    let mut total = 0usize;
    total += run_handle_double_consume_and_aba_cases(&mut rng)?;
    total += run_use_after_stop_and_dag_cases()?;
    total += run_isolate_loss_ipc_and_sandbox_cases(&mut rng)?;
    assert_eq!(total, 40, "Family 4 must execute exactly 40 cases");
    Ok(total)
}
