//! Unified `Random` object providing:
//! 1. Deterministic settable-seed PRNG (**Xoshiro256++** seeded via SplitMix64, `is_crypto_safe() == false`),
//! 2. OS-seeded cryptographic CSPRNG (**ChaCha20 DRBG**) with continuous **NIST SP 800-90B**
//!    entropy health monitoring (Repetition Count Test, 512-sample Adaptive Proportion Test,
//!    entropy-bit estimation, and automatic reseed-budget enforcement).
//!
//! Calling `crypto_bytes()` or `require_crypto_safe()` on a seeded PRNG fails closed with
//! [`EntropyError::NonCryptoRng`] (`#nonCryptoRng`).

#![forbid(unsafe_code)]

mod drbg;
pub mod health;
/// Cross-OS cryptographic entropy source and injectable testing doubles.
pub mod os_entropy {
    pub use crate::random_os_entropy::{
        EntropySource, OsEntropySource, ScriptedEntropySource, os_entropy_fill,
    };
}
#[cfg(test)]
mod tests;

use thiserror::Error;

use crate::word::{Word, builtin_atom};

pub use health::{
    APT_WINDOW_SIZE, DEFAULT_APT_CUTOFF, DEFAULT_APT_DEGRADED_THRESHOLD, DEFAULT_MIN_ENTROPY_BITS,
    DEFAULT_RCT_ALPHA_NEG_LOG2, DEFAULT_RCT_H_MIN_BITS, DEFAULT_RESEED_LIMIT_BYTES, EntropyHealth,
    EntropyHealthMonitor, HealthMonitorConfig, rct_cutoff_for,
};
pub use os_entropy::{EntropySource, OsEntropySource, ScriptedEntropySource, os_entropy_fill};

use drbg::{ChaCha20Drbg, Xoshiro256PlusPlus};

/// Distinguishes deterministic seeded PRNGs from OS-seeded cryptographic CSPRNGs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RandomMode {
    /// Deterministic Xoshiro256++ PRNG (`is_crypto_safe() == false`).
    SeededPrng,
    /// OS-seeded ChaCha20 DRBG with continuous SP 800-90B entropy monitoring (`is_crypto_safe() == true`).
    CryptoCsprng,
}

/// Fail-closed error returned by [`Random`] and [`os_entropy_fill`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum EntropyError {
    /// Cryptographic bytes or guard requested from a non-cryptographic seeded PRNG (`#nonCryptoRng`).
    #[error("non-cryptographic seeded PRNG cannot be used for cryptographic randomness")]
    NonCryptoRng,
    /// Available estimated entropy fell below the required security strength or reseed budget exhausted (`#insufficientEntropy`).
    #[error(
        "insufficient cryptographic entropy: {available_bits} bits available, {required_bits} required"
    )]
    InsufficientEntropy {
        /// Estimated entropy bits available.
        available_bits: u32,
        /// Minimum required entropy bits.
        required_bits: u32,
    },
    /// Continuous NIST SP 800-90B health test (`RCT` or `APT`) failed (`#entropyHealthFailed`).
    #[error("entropy health check ({test}) failed: {detail}")]
    HealthCheckFailed {
        /// Failing NIST SP 800-90B test name (`"RCT"`, `"APT"`, or `"LATched"`).
        test: &'static str,
        /// Human-readable diagnostic detail.
        detail: String,
    },
    /// Operating-system or pluggable entropy source returned an error.
    #[error("OS entropy source unavailable: {detail}")]
    OsEntropyUnavailable {
        /// Underlying OS/source failure detail.
        detail: String,
    },
    /// Invalid half-open range `[lo, hi)` (`lo >= hi`).
    #[error(
        "invalid random range [{lo}, {hi}): lower bound must be strictly less than upper bound"
    )]
    InvalidRange {
        /// Inclusive lower bound.
        lo: i64,
        /// Exclusive upper bound.
        hi: i64,
    },
}

impl EntropyError {
    /// Maps this error to its canonical built-in failure atom [`Word`].
    #[must_use]
    pub const fn to_atom(&self) -> Word {
        let id = match self {
            Self::NonCryptoRng => builtin_atom::NON_CRYPTO_RNG,
            Self::InsufficientEntropy { .. } | Self::OsEntropyUnavailable { .. } => {
                builtin_atom::INSUFFICIENT_ENTROPY
            }
            Self::HealthCheckFailed { .. } => builtin_atom::ENTROPY_HEALTH_FAILED,
            Self::InvalidRange { .. } => builtin_atom::INVALID_LIMIT,
        };
        Word::atom(id)
    }
}

/// Immutable telemetry snapshot of a [`Random`] instance's mode, health, and reseed budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EntropyStatus {
    /// Active generator mode (`SeededPrng` vs `CryptoCsprng`).
    pub mode: RandomMode,
    /// Continuous health monitor state (`Healthy`, `Degraded`, or `Failed`).
    pub health: EntropyHealth,
    /// `true` iff this generator is a healthy/active cryptographic CSPRNG.
    pub is_crypto_safe: bool,
    /// Estimated cryptographic entropy bits held (`0` for seeded PRNGs).
    pub entropy_bits_estimated: u32,
    /// Bytes emitted since the last reseed.
    pub bytes_since_reseed: u64,
    /// Configured byte budget per reseed cycle.
    pub reseed_limit_bytes: u64,
    /// Number of successful seed/reseed operations completed.
    pub reseed_count: u64,
    /// Cumulative Repetition Count Test failures observed.
    pub rct_failures: u64,
    /// Cumulative Adaptive Proportion Test failures observed.
    pub apt_failures: u64,
}

#[derive(Debug)]
struct CryptoState {
    drbg: ChaCha20Drbg,
    source: Box<dyn EntropySource + Send>,
    monitor: EntropyHealthMonitor,
}

#[derive(Debug)]
enum RandomInner {
    Seeded(Xoshiro256PlusPlus),
    Crypto(Box<CryptoState>),
}

/// Unified random generator supporting both deterministic settable-seed PRNGs
/// (`Random::from_seed` / `Random::from_seed256`) and health-monitored OS CSPRNGs
/// (`Random::system` / `Random::crypto_with_source`).
#[derive(Debug)]
pub struct Random {
    inner: RandomInner,
}

impl Random {
    /// Creates a deterministic non-cryptographic Xoshiro256++ PRNG seeded from `seed`.
    #[must_use]
    pub fn from_seed(seed: u64) -> Self {
        Self {
            inner: RandomInner::Seeded(Xoshiro256PlusPlus::from_seed(seed)),
        }
    }

    /// Creates a deterministic non-cryptographic Xoshiro256++ PRNG seeded from 256 bits.
    #[must_use]
    pub fn from_seed256(seed: [u64; 4]) -> Self {
        Self {
            inner: RandomInner::Seeded(Xoshiro256PlusPlus::from_seed256(seed)),
        }
    }

    /// Creates a cryptographic ChaCha20 DRBG seeded with 256 bits of live OS entropy
    /// and guarded by continuous NIST SP 800-90B health monitoring.
    pub fn system() -> Result<Self, EntropyError> {
        Self::crypto_with_source(Box::new(OsEntropySource))
    }

    /// Creates a cryptographic ChaCha20 DRBG backed by a custom [`EntropySource`]
    /// using default NIST SP 800-90B health monitoring parameters.
    pub fn crypto_with_source(source: Box<dyn EntropySource + Send>) -> Result<Self, EntropyError> {
        Self::crypto_with_source_and_config(source, HealthMonitorConfig::default())
    }

    /// Creates a cryptographic ChaCha20 DRBG backed by `source` and explicit [`HealthMonitorConfig`].
    pub fn crypto_with_source_and_config(
        mut source: Box<dyn EntropySource + Send>,
        config: HealthMonitorConfig,
    ) -> Result<Self, EntropyError> {
        let mut monitor = EntropyHealthMonitor::new(config);
        let mut seed = [0u8; 32];
        if let Err(err) = source.fill_entropy(&mut seed) {
            monitor.mark_failed();
            return Err(err);
        }
        monitor.ingest_entropy_samples(&seed)?;
        let drbg = ChaCha20Drbg::from_seed(&seed);
        crate::tls_tcp::wipe_bytes(&mut seed);
        Ok(Self {
            inner: RandomInner::Crypto(Box::new(CryptoState {
                drbg,
                source,
                monitor,
            })),
        })
    }

    /// Returns whether this generator is [`RandomMode::SeededPrng`] or [`RandomMode::CryptoCsprng`].
    #[must_use]
    pub const fn mode(&self) -> RandomMode {
        match &self.inner {
            RandomInner::Seeded(_) => RandomMode::SeededPrng,
            RandomInner::Crypto(_) => RandomMode::CryptoCsprng,
        }
    }

    /// Returns `true` iff this generator is a cryptographic CSPRNG (always `false` for seeded PRNGs).
    #[must_use]
    pub const fn is_crypto_safe(&self) -> bool {
        matches!(self.inner, RandomInner::Crypto(_))
    }

    /// Returns the current [`EntropyHealth`] state.
    #[must_use]
    pub fn health(&self) -> EntropyHealth {
        match &self.inner {
            RandomInner::Seeded(_) => EntropyHealth::Healthy,
            RandomInner::Crypto(st) => st.monitor.health(),
        }
    }

    /// Returns a full telemetry snapshot of mode, health, entropy estimate, and reseed budget.
    #[must_use]
    pub fn status(&self) -> EntropyStatus {
        match &self.inner {
            RandomInner::Seeded(_) => EntropyStatus {
                mode: RandomMode::SeededPrng,
                health: EntropyHealth::Healthy,
                is_crypto_safe: false,
                entropy_bits_estimated: 0,
                bytes_since_reseed: 0,
                reseed_limit_bytes: 0,
                reseed_count: 0,
                rct_failures: 0,
                apt_failures: 0,
            },
            RandomInner::Crypto(st) => EntropyStatus {
                mode: RandomMode::CryptoCsprng,
                health: st.monitor.health(),
                is_crypto_safe: true,
                entropy_bits_estimated: st.monitor.entropy_bits_estimated(),
                bytes_since_reseed: st.monitor.bytes_since_reseed(),
                reseed_limit_bytes: st.monitor.config().reseed_limit_bytes,
                reseed_count: st.monitor.reseed_count(),
                rct_failures: st.monitor.rct_failures(),
                apt_failures: st.monitor.apt_failures(),
            },
        }
    }

    /// Fail-closed guard verifying that this generator is a healthy cryptographic CSPRNG.
    pub fn require_crypto_safe(&self) -> Result<(), EntropyError> {
        match &self.inner {
            RandomInner::Seeded(_) => Err(EntropyError::NonCryptoRng),
            RandomInner::Crypto(st) => {
                if st.monitor.health() == EntropyHealth::Failed {
                    Err(EntropyError::HealthCheckFailed {
                        test: "LATCHED",
                        detail: "CSPRNG health monitor is in Failed state".to_owned(),
                    })
                } else {
                    Ok(())
                }
            }
        }
    }

    /// Pulls 256 bits of fresh entropy from the attached source, verifies SP 800-90B health
    /// checks, and reseeds the ChaCha20 DRBG. Fails closed on seeded PRNGs or unhealthy sources.
    pub fn reseed(&mut self) -> Result<(), EntropyError> {
        match &mut self.inner {
            RandomInner::Seeded(_) => Err(EntropyError::NonCryptoRng),
            RandomInner::Crypto(st) => {
                reseed_crypto_inner(&mut st.drbg, st.source.as_mut(), &mut st.monitor)
            }
        }
    }

    /// Fills `buf` with random bytes (auto-reseeding CSPRNGs when the reseed budget is reached).
    pub fn fill_bytes(&mut self, buf: &mut [u8]) -> Result<(), EntropyError> {
        match &mut self.inner {
            RandomInner::Seeded(prng) => {
                prng.fill_bytes(buf);
                Ok(())
            }
            RandomInner::Crypto(st) => {
                fill_crypto_bytes(&mut st.drbg, st.source.as_mut(), &mut st.monitor, buf)
            }
        }
    }

    /// Generates `len` cryptographically secure bytes; fails closed with
    /// [`EntropyError::NonCryptoRng`] on seeded PRNGs.
    pub fn crypto_bytes(&mut self, len: usize) -> Result<Vec<u8>, EntropyError> {
        self.require_crypto_safe()?;
        let mut out = vec![0u8; len];
        self.fill_bytes(&mut out)?;
        Ok(out)
    }

    /// Fills `buf` with cryptographically secure bytes; fails closed with
    /// [`EntropyError::NonCryptoRng`] on seeded PRNGs.
    pub fn crypto_fill_bytes(&mut self, buf: &mut [u8]) -> Result<(), EntropyError> {
        self.require_crypto_safe()?;
        self.fill_bytes(buf)
    }

    /// Generates the next 64-bit random integer.
    pub fn next_u64(&mut self) -> Result<u64, EntropyError> {
        match &mut self.inner {
            RandomInner::Seeded(prng) => Ok(prng.next_u64()),
            RandomInner::Crypto(st) => {
                let mut buf = [0u8; 8];
                fill_crypto_bytes(&mut st.drbg, st.source.as_mut(), &mut st.monitor, &mut buf)?;
                Ok(u64::from_le_bytes(buf))
            }
        }
    }

    /// Generates a uniform IEEE-754 `f64` in `[0.0, 1.0)` with full 53-bit significand precision.
    pub fn next_f64(&mut self) -> Result<f64, EntropyError> {
        let bits = self.next_u64()? >> 11;
        Ok((bits as f64) * (1.0 / ((1u64 << 53) as f64)))
    }

    /// Generates an unbiased uniform integer in the half-open interval `[lo, hi)`.
    pub fn next_range(&mut self, lo: i64, hi: i64) -> Result<i64, EntropyError> {
        if lo >= hi {
            return Err(EntropyError::InvalidRange { lo, hi });
        }
        let span = hi.wrapping_sub(lo) as u64;
        if span == u64::MAX {
            return Ok(lo.wrapping_add(self.next_u64()? as i64));
        }
        // Rejection sampling eliminating modulo bias cleanly over all `span` in `1..u64::MAX`.
        let zone = u64::MAX - (u64::MAX % span);
        loop {
            let v = self.next_u64()?;
            if v < zone {
                return Ok(lo.wrapping_add((v % span) as i64));
            }
        }
    }

    /// Creates an independent child [`Random`] stream:
    /// - For [`RandomMode::SeededPrng`]: deterministically forks an independent Xoshiro256++ stream.
    /// - For [`RandomMode::CryptoCsprng`]: derives a fresh ChaCha20 DRBG backed by [`OsEntropySource`].
    pub fn split(&mut self) -> Result<Self, EntropyError> {
        match &mut self.inner {
            RandomInner::Seeded(prng) => Ok(Self {
                inner: RandomInner::Seeded(prng.split()),
            }),
            RandomInner::Crypto(st) => {
                let mut child_seed = [0u8; 32];
                fill_crypto_bytes(
                    &mut st.drbg,
                    st.source.as_mut(),
                    &mut st.monitor,
                    &mut child_seed,
                )?;
                let mut child_mon = EntropyHealthMonitor::new(st.monitor.config());
                child_mon.ingest_entropy_samples(&child_seed)?;
                let child_drbg = ChaCha20Drbg::from_seed(&child_seed);
                crate::tls_tcp::wipe_bytes(&mut child_seed);
                Ok(Self {
                    inner: RandomInner::Crypto(Box::new(CryptoState {
                        drbg: child_drbg,
                        source: Box::new(OsEntropySource),
                        monitor: child_mon,
                    })),
                })
            }
        }
    }
}

fn reseed_crypto_inner(
    drbg: &mut ChaCha20Drbg,
    source: &mut dyn EntropySource,
    monitor: &mut EntropyHealthMonitor,
) -> Result<(), EntropyError> {
    if monitor.health() == EntropyHealth::Failed {
        return Err(EntropyError::HealthCheckFailed {
            test: "LATCHED",
            detail: "cannot reseed CSPRNG after latched health failure".to_owned(),
        });
    }
    let mut fresh = [0u8; 32];
    if let Err(err) = source.fill_entropy(&mut fresh) {
        monitor.mark_failed();
        return Err(err);
    }
    if let Err(err) = monitor.ingest_entropy_samples(&fresh) {
        crate::tls_tcp::wipe_bytes(&mut fresh);
        return Err(err);
    }
    drbg.reseed(&fresh);
    crate::tls_tcp::wipe_bytes(&mut fresh);
    Ok(())
}

fn fill_crypto_bytes(
    drbg: &mut ChaCha20Drbg,
    source: &mut dyn EntropySource,
    monitor: &mut EntropyHealthMonitor,
    buf: &mut [u8],
) -> Result<(), EntropyError> {
    if monitor.health() == EntropyHealth::Failed {
        return Err(EntropyError::HealthCheckFailed {
            test: "LATCHED",
            detail: "CSPRNG refused output after health failure".to_owned(),
        });
    }
    if monitor.needs_reseed(buf.len()) {
        if !monitor.config().auto_reseed {
            return Err(EntropyError::InsufficientEntropy {
                available_bits: 0,
                required_bits: monitor.config().min_entropy_bits,
            });
        }
        reseed_crypto_inner(drbg, source, monitor)?;
    }
    let limit = usize::try_from(monitor.config().reseed_limit_bytes.max(1)).unwrap_or(usize::MAX);
    let mut offset = 0usize;
    while offset < buf.len() {
        let take = (buf.len() - offset).min(limit);
        if monitor.needs_reseed(take) {
            if !monitor.config().auto_reseed {
                return Err(EntropyError::InsufficientEntropy {
                    available_bits: 0,
                    required_bits: monitor.config().min_entropy_bits,
                });
            }
            reseed_crypto_inner(drbg, source, monitor)?;
        }
        drbg.fill_bytes(&mut buf[offset..offset + take]);
        monitor.record_output_bytes(take);
        offset += take;
    }
    Ok(())
}
