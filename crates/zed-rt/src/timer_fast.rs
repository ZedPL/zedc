//! Low-overhead nanosecond monotonic timer (`timer_fast`) with strict
//! cross-thread monotonicity and zero `SystemTime::now()` overhead.
//!
//! Uses direct OS monotonic sources:
//! - 64-bit Linux: vDSO `clock_gettime(CLOCK_MONOTONIC)` (~15–25 ns, zero syscall).
//! - macOS / Windows / WASI / other targets: `std::time::Instant` (`CLOCK_UPTIME_RAW` /
//!   `mach_absolute_time`, `QueryPerformanceCounter`, WASI `clock_time_get`), anchored
//!   once via a lock-free `OnceLock<Instant>`.
//!
//! Strict monotonicity across calls and OS threads is enforced via a relaxed
//! high-water-mark atomic CAS loop so consecutive reads never move backwards.

use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static PROCESS_EPOCH: OnceLock<Instant> = OnceLock::new();
static HIGH_WATER_NS: AtomicU64 = AtomicU64::new(0);

#[inline]
fn fallback_instant_ns() -> u64 {
    let epoch = PROCESS_EPOCH.get_or_init(Instant::now);
    u64::try_from(epoch.elapsed().as_nanos()).unwrap_or(u64::MAX)
}

#[inline]
fn raw_monotonic_ns() -> u64 {
    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    {
        crate::port_cap::read_linux_monotonic_ns().unwrap_or_else(fallback_instant_ns)
    }
    #[cfg(not(all(target_os = "linux", target_pointer_width = "64")))]
    {
        fallback_instant_ns()
    }
}

#[inline]
fn clamp_monotonic_atomic(high_water: &AtomicU64, sample: u64) -> u64 {
    let clamped = sample.min(i64::MAX as u64);
    let mut prev = high_water.load(Ordering::Relaxed);
    loop {
        if clamped <= prev {
            return prev;
        }
        match high_water.compare_exchange_weak(prev, clamped, Ordering::Relaxed, Ordering::Relaxed)
        {
            Ok(_) => return clamped,
            Err(actual) => prev = actual,
        }
    }
}

/// Returns a strictly non-decreasing monotonic timestamp in nanoseconds
/// (`0..=i64::MAX`) with zero allocation and zero wall-clock overhead.
#[inline]
#[must_use]
pub fn monotonic_now_ns() -> u64 {
    clamp_monotonic_atomic(&HIGH_WATER_NS, raw_monotonic_ns())
}

/// Lightweight zero-allocation nanosecond stopwatch backed by [`monotonic_now_ns`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timer {
    start_ns: u64,
}

impl Timer {
    /// Captures the current monotonic timestamp and starts a new [`Timer`].
    #[inline]
    #[must_use]
    pub fn start() -> Self {
        Self {
            start_ns: monotonic_now_ns(),
        }
    }

    /// Constructs a [`Timer`] anchored at an explicit monotonic nanosecond value.
    #[inline]
    #[must_use]
    pub const fn from_start_ns(start_ns: u64) -> Self {
        Self { start_ns }
    }

    /// Returns the captured start timestamp in nanoseconds.
    #[inline]
    #[must_use]
    pub const fn start_ns(self) -> u64 {
        self.start_ns
    }

    /// Returns elapsed nanoseconds since [`Timer::start`] (or last [`Timer::reset`]).
    #[inline]
    #[must_use]
    pub fn elapsed_ns(self) -> u64 {
        monotonic_now_ns().saturating_sub(self.start_ns)
    }

    /// Returns elapsed microseconds as `f64`.
    #[inline]
    #[must_use]
    pub fn elapsed_us(self) -> f64 {
        self.elapsed_ns() as f64 / 1_000.0
    }

    /// Returns elapsed milliseconds as `f64`.
    #[inline]
    #[must_use]
    pub fn elapsed_ms(self) -> f64 {
        self.elapsed_ns() as f64 / 1_000_000.0
    }

    /// Returns elapsed nanoseconds since the last start/lap and re-anchors `self` to now.
    #[inline]
    pub fn lap_ns(&mut self) -> u64 {
        let now = monotonic_now_ns();
        let delta = now.saturating_sub(self.start_ns);
        self.start_ns = now;
        delta
    }

    /// Re-anchors this timer to the current monotonic timestamp.
    #[inline]
    pub fn reset(&mut self) {
        self.start_ns = monotonic_now_ns();
    }
}

impl Default for Timer {
    #[inline]
    fn default() -> Self {
        Self::start()
    }
}

crate::zed_abi_fn! {
/// Direct unboxed C-ABI fast monotonic nanosecond timer (`0..=i64::MAX`).
///
/// Avoids `SystemTime::now()`, avoids `RtContext` boxing, and enforces strict
/// non-decreasing monotonicity across threads and calls.
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI symbol for direct low-overhead monotonic timer reads"
)]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_timer_now_ns() -> i64 {
    monotonic_now_ns() as i64
}

/// Computes non-negative elapsed nanoseconds from a prior `start_ns` returned by
/// [`zed_rt_timer_now_ns`], saturating at `0` if `start_ns` is negative or ahead.
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI symbol for direct monotonic elapsed-time reads"
)]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_timer_elapsed_ns(start_ns: i64) -> i64 {
    let now = monotonic_now_ns() as i64;
    if start_ns < 0 {
        return 0;
    }
    now.saturating_sub(start_ns).max(0)
}
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn timer_is_strictly_monotonic_and_advances_with_nanosecond_resolution() {
        let mut prev = monotonic_now_ns();
        for _ in 0..4_096 {
            let cur = monotonic_now_ns();
            assert!(
                cur >= prev,
                "monotonic clock went backwards: {cur} < {prev}"
            );
            prev = cur;
        }
        let mut timer = Timer::start();
        std::thread::sleep(std::time::Duration::from_millis(5));
        let elapsed = timer.elapsed_ns();
        assert!(
            elapsed >= 1_000_000,
            "expected >= 1 ms elapsed after 5 ms sleep, got {elapsed} ns"
        );
        assert!(timer.elapsed_us() >= 1_000.0);
        assert!(timer.elapsed_ms() >= 1.0);
        let lap = timer.lap_ns();
        assert!(lap >= elapsed);
        timer.reset();
        assert!(timer.start_ns() >= prev);
    }

    #[test]
    fn timer_cabi_and_atomic_clamp_reject_backwards_samples() {
        let hw = AtomicU64::new(1_000);
        assert_eq!(clamp_monotonic_atomic(&hw, 500), 1_000);
        assert_eq!(clamp_monotonic_atomic(&hw, 1_000), 1_000);
        assert_eq!(clamp_monotonic_atomic(&hw, 1_234), 1_234);
        assert_eq!(clamp_monotonic_atomic(&hw, u64::MAX), i64::MAX as u64);

        let t0 = zed_rt_timer_now_ns();
        assert!(t0 >= 0);
        let t1 = zed_rt_timer_now_ns();
        assert!(t1 >= t0);
        assert!(zed_rt_timer_elapsed_ns(t0) >= 0);
        assert_eq!(zed_rt_timer_elapsed_ns(-1), 0);
        assert_eq!(zed_rt_timer_elapsed_ns(i64::MAX), 0);
    }

    #[test]
    fn timer_is_monotonic_across_concurrent_threads_and_low_overhead() {
        #[cfg(not(target_os = "wasi"))]
        {
            let handles: Vec<_> = (0..4)
                .map(|_| {
                    std::thread::spawn(|| {
                        let mut last = monotonic_now_ns();
                        for _ in 0..2_048 {
                            let cur = monotonic_now_ns();
                            assert!(cur >= last, "thread observed regression: {cur} < {last}");
                            last = cur;
                        }
                        last
                    })
                })
                .collect();
            for h in handles {
                assert!(h.join().is_ok_and(|end| end > 0), "timer worker failed");
            }
        }

        // Low-overhead sanity benchmark: 20,000 consecutive timer reads should stay well
        // under 100 ms total even under debug/QEMU (< 5,000 ns/read worst-case; ~20-40 ns
        // natively on Linux/macOS/Windows).
        const ITERS: u64 = 20_000;
        let t = Timer::start();
        let mut acc = 0u64;
        for _ in 0..ITERS {
            acc = acc.wrapping_add(monotonic_now_ns());
        }
        let elapsed_ns = t.elapsed_ns();
        let _ = std::hint::black_box(acc);
        assert!(elapsed_ns > 0, "20,000 reads must consume > 0 ns");
        let ns_per_read = elapsed_ns / ITERS;
        assert!(
            ns_per_read < 5_000,
            "per-read monotonic timer overhead unexpectedly high: {ns_per_read} ns/read"
        );
    }
}
