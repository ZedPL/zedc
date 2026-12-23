//! Continuous NIST SP 800-90B cryptographic entropy health monitor
//! (Repetition Count Test, 512-sample Adaptive Proportion Test, min-entropy
//! estimation, and reseed-budget enforcement).

#![forbid(unsafe_code)]

use super::EntropyError;

/// Sliding window size mandated by NIST SP 800-90B §4.4.2 for non-binary samples.
pub const APT_WINDOW_SIZE: usize = 512;
/// Default minimum cryptographic security strength in bits.
pub const DEFAULT_MIN_ENTROPY_BITS: u32 = 128;
/// Default byte budget before forcing a fresh OS CSPRNG reseed (1 MiB).
pub const DEFAULT_RESEED_LIMIT_BYTES: u64 = 1 << 20;
/// Default conservative min-entropy assumption per byte for RCT cutoff (`H_min = 4.0`).
pub const DEFAULT_RCT_H_MIN_BITS: f64 = 4.0;
/// Default false-positive parameter `-log2(alpha)` for RCT (`alpha = 2^-20`).
pub const DEFAULT_RCT_ALPHA_NEG_LOG2: f64 = 20.0;
/// Default full-window APT failure cutoff (`max_freq >= 32` in 512 bytes).
pub const DEFAULT_APT_CUTOFF: u16 = 32;
/// Default full-window APT degraded warning threshold (`max_freq >= 18` in 512 bytes).
pub const DEFAULT_APT_DEGRADED_THRESHOLD: u16 = 18;

/// Continuous health state of a cryptographic entropy source / DRBG.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EntropyHealth {
    /// All continuous health checks passed and entropy budget is healthy.
    Healthy,
    /// Statistical skew or near-limit budget observed; reseed recommended/pending.
    Degraded,
    /// Continuous health test failed (RCT/APT/low entropy); generator fails closed.
    Failed,
}

/// Configuration for [`EntropyHealthMonitor`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HealthMonitorConfig {
    /// Conservative min-entropy `H_min` (bits/byte) used for RCT cutoff calculation.
    pub rct_h_min_bits: f64,
    /// Negative base-2 logarithm of RCT false-positive rate (`20.0` => `2^-20`).
    pub rct_alpha_neg_log2: f64,
    /// Maximum allowed frequency of any single byte in the 512-sample APT window.
    pub apt_cutoff: u16,
    /// Soft frequency threshold in the 512-sample APT window marking [`EntropyHealth::Degraded`].
    pub apt_degraded_threshold: u16,
    /// Minimum estimated entropy bits required for cryptographic output.
    pub min_entropy_bits: u32,
    /// Maximum DRBG output bytes allowed between reseeds.
    pub reseed_limit_bytes: u64,
    /// Automatically reseed from the attached source when reseed budget is reached.
    pub auto_reseed: bool,
}

impl Default for HealthMonitorConfig {
    fn default() -> Self {
        Self {
            rct_h_min_bits: DEFAULT_RCT_H_MIN_BITS,
            rct_alpha_neg_log2: DEFAULT_RCT_ALPHA_NEG_LOG2,
            apt_cutoff: DEFAULT_APT_CUTOFF,
            apt_degraded_threshold: DEFAULT_APT_DEGRADED_THRESHOLD,
            min_entropy_bits: DEFAULT_MIN_ENTROPY_BITS,
            reseed_limit_bytes: DEFAULT_RESEED_LIMIT_BYTES,
            auto_reseed: true,
        }
    }
}

/// Computes the NIST SP 800-90B §4.4.1 Repetition Count Test cutoff:
/// `C = 1 + ceil(-log2(alpha) / H_min)`.
#[must_use]
pub fn rct_cutoff_for(h_min_bits: f64, alpha_neg_log2: f64) -> usize {
    if !h_min_bits.is_finite() || h_min_bits <= 0.0 || !alpha_neg_log2.is_finite() {
        return 2;
    }
    let ratio = (alpha_neg_log2.max(1.0) / h_min_bits).ceil();
    1usize.saturating_add(ratio.clamp(1.0, 1024.0) as usize)
}

/// Continuous NIST SP 800-90B health monitor tracking RCT, 512-sample sliding APT,
/// estimated entropy bits, and DRBG reseed budget.
#[derive(Clone, Debug)]
pub struct EntropyHealthMonitor {
    config: HealthMonitorConfig,
    rct_cutoff: usize,
    last_sample: Option<u8>,
    run_count: usize,
    window: [u8; APT_WINDOW_SIZE],
    window_len: usize,
    window_pos: usize,
    counts: [u16; 256],
    unique_bytes: u16,
    max_freq: u16,
    entropy_bits_estimated: u32,
    bytes_since_reseed: u64,
    reseed_count: u64,
    rct_failures: u64,
    apt_failures: u64,
    health: EntropyHealth,
}

impl EntropyHealthMonitor {
    /// Creates a new health monitor governed by `config`.
    #[must_use]
    pub fn new(config: HealthMonitorConfig) -> Self {
        let rct_cutoff = rct_cutoff_for(config.rct_h_min_bits, config.rct_alpha_neg_log2);
        Self {
            config,
            rct_cutoff,
            last_sample: None,
            run_count: 0,
            window: [0u8; APT_WINDOW_SIZE],
            window_len: 0,
            window_pos: 0,
            counts: [0u16; 256],
            unique_bytes: 0,
            max_freq: 0,
            entropy_bits_estimated: 0,
            bytes_since_reseed: 0,
            reseed_count: 0,
            rct_failures: 0,
            apt_failures: 0,
            health: EntropyHealth::Healthy,
        }
    }

    /// Active monitor configuration.
    #[must_use]
    pub const fn config(&self) -> HealthMonitorConfig {
        self.config
    }

    /// Configured NIST SP 800-90B RCT cutoff `C`.
    #[must_use]
    pub const fn rct_cutoff(&self) -> usize {
        self.rct_cutoff
    }

    /// Current health state.
    #[must_use]
    pub const fn health(&self) -> EntropyHealth {
        self.health
    }

    /// Conservative estimate of currently held seed entropy bits (`0..=256`).
    #[must_use]
    pub const fn entropy_bits_estimated(&self) -> u32 {
        self.entropy_bits_estimated
    }

    /// Bytes emitted by the DRBG since the last successful seed/reseed.
    #[must_use]
    pub const fn bytes_since_reseed(&self) -> u64 {
        self.bytes_since_reseed
    }

    /// Total successful seed/reseed cycles completed.
    #[must_use]
    pub const fn reseed_count(&self) -> u64 {
        self.reseed_count
    }

    /// Total RCT failure events recorded.
    #[must_use]
    pub const fn rct_failures(&self) -> u64 {
        self.rct_failures
    }

    /// Total APT failure events recorded.
    #[must_use]
    pub const fn apt_failures(&self) -> u64 {
        self.apt_failures
    }

    /// Permanently latches [`EntropyHealth::Failed`].
    pub fn mark_failed(&mut self) {
        self.health = EntropyHealth::Failed;
        self.entropy_bits_estimated = 0;
    }

    /// Returns `true` when outputting `next_bytes` requires a reseed first.
    #[must_use]
    pub fn needs_reseed(&self, next_bytes: usize) -> bool {
        let projected = self.bytes_since_reseed.saturating_add(next_bytes as u64);
        projected > self.config.reseed_limit_bytes
            || self.entropy_bits_estimated < self.config.min_entropy_bits
    }

    /// Records `emitted` DRBG output bytes against the reseed budget.
    pub fn record_output_bytes(&mut self, emitted: usize) {
        self.bytes_since_reseed = self.bytes_since_reseed.saturating_add(emitted as u64);
    }

    /// Feeds raw entropy `samples` through RCT + sliding 512-sample APT and updates
    /// estimated seed entropy bits; fails closed on any health test violation.
    pub fn ingest_entropy_samples(&mut self, samples: &[u8]) -> Result<u32, EntropyError> {
        if self.health == EntropyHealth::Failed {
            return Err(EntropyError::HealthCheckFailed {
                test: "LATched",
                detail: "entropy health monitor previously failed and latched closed".to_owned(),
            });
        }
        for &byte in samples {
            self.step_rct(byte)?;
            self.step_apt(byte)?;
        }
        let est_bits = self.estimate_seed_bits(samples.len());
        if samples.len() >= 32 && est_bits < self.config.min_entropy_bits {
            self.apt_failures = self.apt_failures.saturating_add(1);
            self.mark_failed();
            return Err(EntropyError::InsufficientEntropy {
                available_bits: est_bits,
                required_bits: self.config.min_entropy_bits,
            });
        }
        self.entropy_bits_estimated = est_bits;
        self.bytes_since_reseed = 0;
        self.reseed_count = self.reseed_count.saturating_add(1);
        Ok(est_bits)
    }

    fn step_rct(&mut self, sample: u8) -> Result<(), EntropyError> {
        if self.last_sample == Some(sample) {
            self.run_count = self.run_count.saturating_add(1);
            if self.run_count >= self.rct_cutoff {
                self.rct_failures = self.rct_failures.saturating_add(1);
                self.mark_failed();
                return Err(EntropyError::HealthCheckFailed {
                    test: "RCT",
                    detail: format!(
                        "repetition count {} reached cutoff {} on byte 0x{sample:02x}",
                        self.run_count, self.rct_cutoff
                    ),
                });
            }
        } else {
            self.last_sample = Some(sample);
            self.run_count = 1;
        }
        Ok(())
    }

    fn step_apt(&mut self, sample: u8) -> Result<(), EntropyError> {
        let mut need_recompute_max = false;
        if self.window_len == APT_WINDOW_SIZE {
            let evicted = self.window[self.window_pos];
            let slot = &mut self.counts[usize::from(evicted)];
            let prev = *slot;
            *slot = prev.saturating_sub(1);
            if *slot == 0 {
                self.unique_bytes = self.unique_bytes.saturating_sub(1);
            }
            if prev == self.max_freq {
                need_recompute_max = true;
            }
        } else {
            self.window_len += 1;
        }
        self.window[self.window_pos] = sample;
        self.window_pos = (self.window_pos + 1) % APT_WINDOW_SIZE;

        let slot = &mut self.counts[usize::from(sample)];
        if *slot == 0 {
            self.unique_bytes = self.unique_bytes.saturating_add(1);
        }
        *slot = slot.saturating_add(1);
        if *slot > self.max_freq {
            self.max_freq = *slot;
        } else if need_recompute_max {
            self.max_freq = self.counts.iter().copied().max().unwrap_or(0);
        }

        self.check_apt_thresholds()
    }

    fn check_apt_thresholds(&mut self) -> Result<(), EntropyError> {
        if self.window_len == APT_WINDOW_SIZE {
            if self.max_freq >= self.config.apt_cutoff {
                self.apt_failures = self.apt_failures.saturating_add(1);
                self.mark_failed();
                return Err(EntropyError::HealthCheckFailed {
                    test: "APT",
                    detail: format!(
                        "adaptive proportion max frequency {} reached cutoff {} in {APT_WINDOW_SIZE}-byte window",
                        self.max_freq, self.config.apt_cutoff
                    ),
                });
            }
            if self.max_freq >= self.config.apt_degraded_threshold {
                self.health = EntropyHealth::Degraded;
            } else if self.health == EntropyHealth::Degraded {
                self.health = EntropyHealth::Healthy;
            }
        } else if self.window_len >= 32 {
            // Early spike guard for biased partial windows before 512 samples accumulate.
            // Uniform 32..511-byte draws have Pr[max_freq >= partial_cutoff] < 10^-18.
            let scaled = (u32::from(self.config.apt_cutoff) * self.window_len as u32)
                .div_ceil(APT_WINDOW_SIZE as u32);
            let partial_cutoff = scaled
                .saturating_add(10)
                .min(u32::from(self.config.apt_cutoff));
            if u32::from(self.max_freq) >= partial_cutoff {
                self.apt_failures = self.apt_failures.saturating_add(1);
                self.mark_failed();
                return Err(EntropyError::HealthCheckFailed {
                    test: "APT",
                    detail: format!(
                        "early adaptive proportion frequency {} reached cutoff {partial_cutoff} in {}-byte window",
                        self.max_freq, self.window_len
                    ),
                });
            }
        }
        Ok(())
    }

    fn estimate_seed_bits(&self, sample_bytes: usize) -> u32 {
        let n = self.window_len;
        if n == 0 || sample_bytes == 0 {
            return 0;
        }
        let h_per_byte = if n >= APT_WINDOW_SIZE {
            // NIST SP 800-90B Most Common Value upper confidence bound (z = 2.576).
            let p_hat = f64::from(self.max_freq) / (n as f64);
            let se = (p_hat * (1.0 - p_hat) / ((n - 1) as f64)).max(0.0).sqrt();
            let p_u = (p_hat + 2.576 * se).clamp(1.0 / 256.0, 1.0);
            (-p_u.log2()).clamp(0.0, 8.0)
        } else {
            // Finite-sample bias-corrected estimate for small windows (N < 512).
            let expected_unique = 256.0 * (1.0 - (255.0_f64 / 256.0).powi(n as i32));
            let uniq_ratio = (f64::from(self.unique_bytes) / expected_unique.max(1.0)).min(1.0);
            let excess = f64::from(self.max_freq.saturating_sub(4)) / (n as f64);
            (8.0 * uniq_ratio * (1.0 - excess).clamp(0.0, 1.0)).clamp(0.0, 8.0)
        };
        let total = (h_per_byte * (sample_bytes.min(32) as f64)).floor();
        (total.clamp(0.0, 256.0)) as u32
    }
}
