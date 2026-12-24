//! Zero-overhead opt-in compilation phase timing and RSS profiler (`ZED_PROFILE_PHASES=1`).
//!
//! When `ZED_PROFILE_PHASES` is unset or `"0"`, [`PhaseProfiler::phase`] compiles
//! to a single predicted branch with zero heap allocations, zero syscalls, and
//! zero hidden global state.

#![forbid(unsafe_code)]

use std::time::Instant;

/// Environment variable enabling compilation phase timing on `stderr`.
pub const ENV_PROFILE_PHASES: &str = "ZED_PROFILE_PHASES";

/// Returns `true` when `ZED_PROFILE_PHASES` is set to a non-empty value other than `"0"`.
#[must_use]
pub fn phase_profiling_enabled() -> bool {
    std::env::var_os(ENV_PROFILE_PHASES).is_some_and(|v| !v.is_empty() && v != "0")
}

/// Lightweight pass-scoped profiler handle (`Copy`, 1 byte).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PhaseProfiler {
    enabled: bool,
}

impl PhaseProfiler {
    /// Captures the current `ZED_PROFILE_PHASES` setting once for a compilation stage.
    #[must_use]
    pub fn from_env() -> Self {
        Self {
            enabled: phase_profiling_enabled(),
        }
    }

    /// Creates an explicitly disabled profiler (zero overhead).
    #[must_use]
    pub const fn disabled() -> Self {
        Self { enabled: false }
    }

    /// Creates an explicitly enabled or disabled profiler.
    #[must_use]
    pub const fn with_enabled(enabled: bool) -> Self {
        Self { enabled }
    }

    /// Returns `true` when phase timing output is active.
    #[must_use]
    pub const fn is_enabled(self) -> bool {
        self.enabled
    }

    /// Starts timing `name`; drops by printing wall time and current/peak RSS when enabled.
    #[must_use]
    pub fn phase(self, name: &'static str) -> PhaseGuard {
        if !self.enabled {
            return PhaseGuard::noop();
        }
        PhaseGuard {
            name,
            detail: None,
            start: Some(Instant::now()),
        }
    }

    /// Starts timing `name` with lazy `detail` text evaluated only when profiling is enabled.
    #[must_use]
    pub fn phase_detail(self, name: &'static str, detail: impl FnOnce() -> String) -> PhaseGuard {
        if !self.enabled {
            return PhaseGuard::noop();
        }
        PhaseGuard {
            name,
            detail: Some(detail()),
            start: Some(Instant::now()),
        }
    }

    /// Logs a point-in-time counter line when profiling is enabled (no-op otherwise).
    pub fn note(self, name: &'static str, detail: impl FnOnce() -> String) {
        if !self.enabled {
            return;
        }
        let (rss, peak) = read_self_rss_mib();
        eprintln!(
            "[zed-prof] {name:<42}          -- | rss={rss:6.1} MiB | peak={peak:6.1} MiB | {}",
            detail()
        );
    }
}

/// RAII phase timer emitted to `stderr` on drop when [`PhaseProfiler`] is enabled.
pub struct PhaseGuard {
    name: &'static str,
    detail: Option<String>,
    start: Option<Instant>,
}

impl PhaseGuard {
    const fn noop() -> Self {
        Self {
            name: "",
            detail: None,
            start: None,
        }
    }

    /// Attaches lazy post-phase summary text (e.g., rewrite/function counts) only if active.
    pub fn set_detail(&mut self, detail: impl FnOnce() -> String) {
        if self.start.is_some() {
            self.detail = Some(detail());
        }
    }
}

impl Drop for PhaseGuard {
    fn drop(&mut self) {
        let Some(t0) = self.start else {
            return;
        };
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        let (rss, peak) = read_self_rss_mib();
        match self.detail.as_deref() {
            Some(extra) if !extra.is_empty() => {
                eprintln!(
                    "[zed-prof] {:<42} {ms:8.2} ms | rss={rss:6.1} MiB | peak={peak:6.1} MiB | {extra}",
                    self.name
                );
            }
            _ => {
                eprintln!(
                    "[zed-prof] {:<42} {ms:8.2} ms | rss={rss:6.1} MiB | peak={peak:6.1} MiB",
                    self.name
                );
            }
        }
    }
}

/// Reads `(VmRSS MiB, VmHWM MiB)` from `/proc/self/status` on Linux (`(0.0, 0.0)` elsewhere).
#[must_use]
pub fn read_self_rss_mib() -> (f64, f64) {
    #[cfg(target_os = "linux")]
    {
        let Ok(text) = std::fs::read_to_string("/proc/self/status") else {
            return (0.0, 0.0);
        };
        parse_proc_status_rss_mib(&text)
    }
    #[cfg(not(target_os = "linux"))]
    {
        (0.0, 0.0)
    }
}

/// Parses Linux `/proc/self/status` text into `(VmRSS MiB, VmHWM MiB)`.
#[must_use]
pub fn parse_proc_status_rss_mib(text: &str) -> (f64, f64) {
    let mut rss_kb = 0u64;
    let mut hwm_kb = 0u64;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            rss_kb = parse_kb_field(rest);
        } else if let Some(rest) = line.strip_prefix("VmHWM:") {
            hwm_kb = parse_kb_field(rest);
        }
    }
    (rss_kb as f64 / 1024.0, hwm_kb as f64 / 1024.0)
}

fn parse_kb_field(rest: &str) -> u64 {
    rest.split_whitespace()
        .next()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn disabled_profiler_never_invokes_detail_closures() {
        let p = PhaseProfiler::disabled();
        assert!(!p.is_enabled());
        let mut called = false;
        let mut g = p.phase_detail("noop", || {
            called = true;
            "x".to_owned()
        });
        g.set_detail(|| {
            called = true;
            "y".to_owned()
        });
        p.note("noop", || {
            called = true;
            "z".to_owned()
        });
        drop(g);
        assert!(!called);
    }

    #[test]
    fn enabled_profiler_and_proc_status_parser_work() {
        let p = PhaseProfiler::with_enabled(true);
        assert!(p.is_enabled());
        let mut g = p.phase("unit_test_phase");
        g.set_detail(|| "items=3".to_owned());
        drop(g);
        let (rss, peak) =
            parse_proc_status_rss_mib("Name:\tzedc\nVmHWM:\t2048 kB\nVmRSS:\t1024 kB\n");
        assert!((rss - 1.0).abs() < 1e-6);
        assert!((peak - 2.0).abs() < 1e-6);
    }
}
