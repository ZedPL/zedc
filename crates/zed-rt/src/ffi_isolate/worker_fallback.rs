//! Fail-closed non-Linux fallback stubs for [`super::IsolatedWorker`] when Linux
//! Landlock/seccomp/memfd kernel sandboxing is unavailable (`macOS` / `Windows`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ffi_arena::FfiArenaLimits;
use crate::ffi_handle::{FailureAtom, FfiHandleRegistry, HandleId};
use crate::heap::RtHeap;
use crate::owned::OwnedWord;

use super::config::{IsolateConfig, LauncherMode, SandboxReport};
use super::error::IsolateFailure;
use super::sandbox::{CompiledSandboxPolicy, compile_sandbox_policy};
pub use super::server::{WorkerDispatchResult, serve_worker_io};

/// Child-side dedicated IPC read descriptor (unused on non-Linux hosts).
pub const ISOLATE_IPC_RX_FD: i32 = 3;
/// Child-side dedicated IPC write descriptor (unused on non-Linux hosts).
pub const ISOLATE_IPC_TX_FD: i32 = 4;

/// Probes Landlock ABI support (always `0` on non-Linux hosts).
#[must_use]
pub fn probe_kernel_landlock_abi() -> u32 {
    0
}

/// Probes Linux `memfd_create` support (always `false` on non-Linux hosts).
#[must_use]
pub fn probe_kernel_memfd_support() -> bool {
    false
}

/// Child fault-signal hook (no-op on non-Linux hosts).
pub fn trigger_child_fault_signal(_sig: i32) {}

/// Fail-closed non-Linux child IPC entrypoint.
pub fn run_child_worker_ipc_fds<F>(
    _max_payload_bytes: usize,
    _handler: F,
) -> Result<usize, IsolateFailure>
where
    F: FnMut(u32, &[HandleId], &[u8]) -> WorkerDispatchResult,
{
    Err(IsolateFailure::SandboxViolation {
        mechanism: "isolate",
        detail: "process-isolated FFI workers require 64-bit Linux Landlock/seccomp".to_owned(),
        atom: FailureAtom::Lost,
    })
}

/// Fail-closed handle placeholder on non-Linux hosts (`spawn` always returns
/// [`IsolateFailure::SandboxViolation`]).
#[derive(Debug)]
pub struct IsolatedWorker {
    config: IsolateConfig,
    compiled_policy: CompiledSandboxPolicy,
    sandbox_report: SandboxReport,
}

impl IsolatedWorker {
    /// Fails closed on non-Linux hosts where Linux Landlock/seccomp sandboxing is unavailable.
    pub fn spawn(
        config: IsolateConfig,
        _embedded_launcher_elf: Option<&[u8]>,
        _extra_child_args: &[String],
        _child_env: &BTreeMap<String, String>,
    ) -> Result<Self, IsolateFailure> {
        config.validate()?;
        let _ = compile_sandbox_policy(&config, 0)?;
        Err(IsolateFailure::SandboxViolation {
            mechanism: "isolate",
            detail: "process-isolated FFI workers require 64-bit Linux Landlock/seccomp".to_owned(),
            atom: FailureAtom::Lost,
        })
    }

    /// Returns `0` (no live worker on non-Linux hosts).
    #[must_use]
    pub const fn pid(&self) -> i32 {
        0
    }

    /// Returns `false`.
    #[must_use]
    pub const fn is_alive(&self) -> bool {
        false
    }

    /// Returns `true`.
    #[must_use]
    pub const fn is_reaped(&self) -> bool {
        true
    }

    /// Returns `false`.
    #[must_use]
    pub fn pgroup_alive(&self) -> bool {
        false
    }

    /// Returns the validated [`IsolateConfig`].
    #[must_use]
    pub const fn config(&self) -> &IsolateConfig {
        &self.config
    }

    /// Returns the compiled sandbox policy.
    #[must_use]
    pub const fn compiled_policy(&self) -> &CompiledSandboxPolicy {
        &self.compiled_policy
    }

    /// Returns the empty sandbox report.
    #[must_use]
    pub const fn sandbox_report(&self) -> SandboxReport {
        let _ = LauncherMode::SelfExeFallback;
        self.sandbox_report
    }

    /// Tracks a handle ID (no-op on non-Linux hosts).
    pub fn track_handle(&mut self, _id: HandleId) {}

    /// Untracks a handle ID (returns `false`).
    pub fn untrack_handle(&mut self, _id: HandleId) -> bool {
        false
    }

    /// Returns `0`.
    #[must_use]
    pub fn tracked_handle_count(&self) -> usize {
        0
    }

    /// Marks tracked handles lost (returns `Ok(0)`).
    pub fn mark_tracked_handles_lost(
        &mut self,
        _reg: &mut FfiHandleRegistry,
        _heap: Option<&mut RtHeap>,
    ) -> Result<usize, IsolateFailure> {
        Ok(0)
    }

    /// Always fails closed with `#lost`.
    pub fn call_raw(
        &mut self,
        _opcode: u32,
        _handles: &[HandleId],
        _payload: &[u8],
        _reg: Option<&mut FfiHandleRegistry>,
        _heap: Option<&mut RtHeap>,
    ) -> Result<Vec<u8>, IsolateFailure> {
        Err(IsolateFailure::Lost {
            reason: "isolated worker unsupported on non-Linux host".to_owned(),
            atom: FailureAtom::Lost,
        })
    }

    /// Always fails closed with `#lost`.
    pub fn call_word(
        &mut self,
        _opcode: u32,
        _handles: &[HandleId],
        _heap: &mut RtHeap,
        _arg_word: &OwnedWord,
        _arena_limits: &FfiArenaLimits,
        _reg: Option<&mut FfiHandleRegistry>,
    ) -> Result<OwnedWord, IsolateFailure> {
        Err(IsolateFailure::Lost {
            reason: "isolated worker unsupported on non-Linux host".to_owned(),
            atom: FailureAtom::Lost,
        })
    }

    /// No-op orderly shutdown.
    pub fn shutdown(&mut self) -> Result<(), IsolateFailure> {
        Ok(())
    }
}
