//! Unit and negative-control tests for [`crate::random`] (Xoshiro256++,
//! ChaCha20 DRBG, OS entropy, and NIST SP 800-90B continuous health monitoring).

#![forbid(unsafe_code)]

use super::*;

#[test]
fn seeded_prng_is_deterministic_splits_independently_and_rejects_crypto_use() {
    let mut a = Random::from_seed(42);
    let mut b = Random::from_seed(42);
    assert_eq!(a.mode(), RandomMode::SeededPrng);
    assert!(!a.is_crypto_safe());
    assert_eq!(a.status().entropy_bits_estimated, 0);

    // Same seed produces bit-identical sequences across u64, f64, range, and bytes.
    for _ in 0..32 {
        assert_eq!(a.next_u64(), b.next_u64());
    }
    for _ in 0..16 {
        let fa = a.next_f64().expect("f64 a");
        let fb = b.next_f64().expect("f64 b");
        assert_eq!(fa.to_bits(), fb.to_bits());
        assert!((0.0..1.0).contains(&fa));
    }
    for _ in 0..32 {
        let ra = a.next_range(-10, 10).expect("range a");
        let rb = b.next_range(-10, 10).expect("range b");
        assert_eq!(ra, rb);
        assert!((-10..10).contains(&ra));
    }
    assert!(matches!(
        a.next_range(5, 5),
        Err(EntropyError::InvalidRange { lo: 5, hi: 5 })
    ));
    assert!(matches!(
        a.next_range(10, 2),
        Err(EntropyError::InvalidRange { lo: 10, hi: 2 })
    ));

    // Seeded 256-bit constructor normalizes all-zero seeds safely.
    let mut z = Random::from_seed256([0, 0, 0, 0]);
    assert_ne!(z.next_u64().expect("nonzero"), 0);

    // Deterministic split yields independent non-overlapping sibling streams.
    let mut child1 = a.split().expect("split 1");
    let mut child2 = a.split().expect("split 2");
    let p_out = a.next_u64().expect("parent");
    let c1_out = child1.next_u64().expect("child1");
    let c2_out = child2.next_u64().expect("child2");
    assert_ne!(p_out, c1_out);
    assert_ne!(c1_out, c2_out);
    assert_ne!(p_out, c2_out);

    // Negative controls: seeded PRNG MUST fail closed on cryptographic APIs.
    assert_eq!(a.require_crypto_safe(), Err(EntropyError::NonCryptoRng));
    assert_eq!(a.crypto_bytes(32), Err(EntropyError::NonCryptoRng));
    let mut buf = [0u8; 16];
    assert_eq!(
        a.crypto_fill_bytes(&mut buf),
        Err(EntropyError::NonCryptoRng)
    );
    assert_eq!(a.reseed(), Err(EntropyError::NonCryptoRng));
    assert_eq!(
        EntropyError::NonCryptoRng.to_atom(),
        Word::atom(builtin_atom::NON_CRYPTO_RNG)
    );
}

#[test]
fn os_csprng_produces_healthy_non_repeating_bytes_and_tracks_reseed_budget() {
    let mut os_buf1 = [0u8; 64];
    let mut os_buf2 = [0u8; 64];
    os_entropy_fill(&mut os_buf1).expect("os entropy 1");
    os_entropy_fill(&mut os_buf2).expect("os entropy 2");
    assert_ne!(os_buf1, os_buf2);

    let mut rng = Random::system().expect("Random::system");
    assert_eq!(rng.mode(), RandomMode::CryptoCsprng);
    assert!(rng.is_crypto_safe());
    assert_eq!(rng.health(), EntropyHealth::Healthy);
    assert!(rng.require_crypto_safe().is_ok());

    let st0 = rng.status();
    assert!(st0.entropy_bits_estimated >= DEFAULT_MIN_ENTROPY_BITS);
    assert_eq!(st0.reseed_count, 1);

    let k1 = rng.crypto_bytes(32).expect("crypto_bytes 1");
    let k2 = rng.crypto_bytes(32).expect("crypto_bytes 2");
    assert_eq!(k1.len(), 32);
    assert_ne!(k1, k2);
    assert_eq!(rng.status().bytes_since_reseed, 64);

    // Explicit reseed resets bytes_since_reseed and increments reseed_count.
    rng.reseed().expect("reseed");
    assert_eq!(rng.status().bytes_since_reseed, 0);
    assert_eq!(rng.status().reseed_count, 2);

    // Split produces a healthy independent child CSPRNG.
    let mut child = rng.split().expect("crypto split");
    assert!(child.is_crypto_safe());
    assert_ne!(
        rng.crypto_bytes(32).expect("parent key"),
        child.crypto_bytes(32).expect("child key")
    );
}

#[test]
fn negative_control_stuck_zeros_triggers_rct_health_failure() {
    assert_eq!(rct_cutoff_for(4.0, 20.0), 6);
    assert_eq!(rct_cutoff_for(2.0, 20.0), 11);

    let stuck = Box::new(ScriptedEntropySource::repeating_byte(0x00));
    let err = Random::crypto_with_source(stuck).expect_err("stuck zeros must trip RCT");
    assert!(
        matches!(err, EntropyError::HealthCheckFailed { test: "RCT", .. }),
        "expected RCT health failure, got {err:?}"
    );
    assert_eq!(
        err.to_atom(),
        Word::atom(builtin_atom::ENTROPY_HEALTH_FAILED)
    );
}

#[test]
fn negative_control_biased_stream_triggers_apt_health_failure() {
    // Alternating two-byte pattern never triggers RCT (run length is always 1),
    // so it specifically exercises the Adaptive Proportion Test (APT)!
    let biased_2 = Box::new(ScriptedEntropySource::cyclic_pattern(vec![0xAA, 0x55]));
    let err =
        Random::crypto_with_source(biased_2).expect_err("alternating 2-byte bias must trip APT");
    assert!(
        matches!(err, EntropyError::HealthCheckFailed { test: "APT", .. }),
        "expected APT failure on alternating bias, got {err:?}"
    );

    // Direct 512-sample sliding APT test: 16 distinct values cycling (each appears 32 times
    // in 512 samples -> hits DEFAULT_APT_CUTOFF = 32 without ever repeating consecutively).
    let mut mon = EntropyHealthMonitor::new(HealthMonitorConfig::default());
    let skewed_512: Vec<u8> = (0..512).map(|i| (i % 16) as u8).collect();
    let err2 = mon
        .ingest_entropy_samples(&skewed_512)
        .expect_err("16-value biased 512-byte stream must trip APT");
    assert!(
        matches!(err2, EntropyError::HealthCheckFailed { test: "APT", .. }),
        "expected APT failure on 512-sample biased window, got {err2:?}"
    );
    assert_eq!(mon.health(), EntropyHealth::Failed);
    assert_eq!(mon.apt_failures(), 1);
}

#[test]
fn auto_reseed_budget_exhaustion_and_midstream_source_failure_fail_closed() {
    // Build a healthy deterministic 96-byte entropy stream (3 x 32-byte seeds).
    let mut prng = Random::from_seed(0xCAFE_BABE_1234_5678);
    let mut good_bytes = vec![0u8; 64];
    prng.fill_bytes(&mut good_bytes).expect("fill good");
    // Append 32 stuck zero bytes so the 3rd reseed trips RCT and fails closed!
    good_bytes.extend_from_slice(&[0u8; 32]);

    let cfg = HealthMonitorConfig {
        reseed_limit_bytes: 32,
        auto_reseed: true,
        ..HealthMonitorConfig::default()
    };
    let mut rng = Random::crypto_with_source_and_config(
        Box::new(ScriptedEntropySource::finite(good_bytes)),
        cfg,
    )
    .expect("initial seed healthy");
    assert_eq!(rng.status().reseed_count, 1);

    // Draw 32 bytes (within first reseed budget).
    let _ = rng.crypto_bytes(32).expect("draw 1");
    assert_eq!(rng.status().reseed_count, 1);

    // Next 32 bytes trigger auto-reseed from bytes 32..64 (healthy).
    let _ = rng.crypto_bytes(32).expect("draw 2 auto-reseeds");
    assert_eq!(rng.status().reseed_count, 2);

    // Next draw triggers 3rd reseed from stuck zeros -> MUST FAIL CLOSED with RCT!
    let err = rng
        .crypto_bytes(16)
        .expect_err("3rd reseed from stuck zeros must fail closed");
    assert!(matches!(
        err,
        EntropyError::HealthCheckFailed { test: "RCT", .. }
    ));
    assert_eq!(rng.health(), EntropyHealth::Failed);
    // Subsequent calls remain permanently latched closed.
    assert!(matches!(
        rng.next_u64(),
        Err(EntropyError::HealthCheckFailed { .. })
    ));

    // When auto_reseed == false, exceeding reseed_limit_bytes fails closed with InsufficientEntropy.
    let mut seed2 = vec![0u8; 32];
    prng.fill_bytes(&mut seed2).expect("seed2");
    let no_auto = HealthMonitorConfig {
        reseed_limit_bytes: 16,
        auto_reseed: false,
        ..HealthMonitorConfig::default()
    };
    let mut manual_rng = Random::crypto_with_source_and_config(
        Box::new(ScriptedEntropySource::finite(seed2)),
        no_auto,
    )
    .expect("manual rng");
    let _ = manual_rng.crypto_bytes(16).expect("within budget");
    let budget_err = manual_rng
        .crypto_bytes(1)
        .expect_err("exceeding manual budget must fail closed");
    assert!(matches!(
        budget_err,
        EntropyError::InsufficientEntropy { .. }
    ));
    assert_eq!(
        budget_err.to_atom(),
        Word::atom(builtin_atom::INSUFFICIENT_ENTROPY)
    );
}
