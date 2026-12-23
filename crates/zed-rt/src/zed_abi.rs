//! Target calling-convention bridge for Zed's 16-byte [`Word`] runtime ABI.
//!
//! On SystemV x86_64 (Linux, macOS), AAPCS64 (Linux, macOS, Windows ARM64),
//! RISC-V 64, and WASI, a 16-byte `#[repr(C)] Word { tag: u64, payload: u64 }`
//! is passed and returned directly in two 64-bit registers, matching
//! Cranelift's `[I64, I64]` multi-value ABI under `extern "C"`.
//!
//! On `x86_64-pc-windows-msvc` ONLY, the Win64 `extern "C"` ABI passes structs
//! larger than 8 bytes by indirect pointer and returns them via a hidden `sret`
//! pointer in `RCX`. Using `extern "sysv64"` on `x86_64-windows` (paired with
//! `CallConv::SystemV` in Cranelift's `abi_map::make_sig`) preserves zero-spill
//! two-register `Word` passing and returning across all `zed_rt_*`, `zed_jit_*`,
//! `zed_entry_*`, and closure-trampoline boundaries with zero overhead.

use crate::{RtContext, Word};

/// Uniform compiled Zed entrypoint wrapper function pointer (`entry_wrapper_sig`).
#[cfg(not(all(target_os = "windows", target_arch = "x86_64")))]
pub type ZedEntryFn = unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word;

/// Uniform compiled Zed entrypoint wrapper function pointer (`entry_wrapper_sig`).
#[cfg(all(target_os = "windows", target_arch = "x86_64"))]
pub type ZedEntryFn = unsafe extern "sysv64" fn(*mut RtContext, *const Word, usize) -> Word;

/// Declares a function-pointer type alias using Zed's register-`Word` ABI
/// (`extern "sysv64"` on `x86_64-windows`, `extern "C"` everywhere else).
#[macro_export]
macro_rules! zed_abi_fn_type {
    (
        $(#[$meta:meta])*
        $vis:vis type $name:ident = unsafe extern "C" fn($($arg:tt)*) $(-> $ret:ty)?;
    ) => {
        #[cfg(not(all(target_os = "windows", target_arch = "x86_64")))]
        $(#[$meta])*
        $vis type $name = unsafe extern "C" fn($($arg)*) $(-> $ret)?;

        #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
        $(#[$meta])*
        $vis type $name = unsafe extern "sysv64" fn($($arg)*) $(-> $ret)?;
    };
}

/// Defines one or more `zed_rt_*` / `zed_jit_*` ABI functions using
/// `extern "sysv64"` on `x86_64-windows` and `extern "C"` on all other targets.
#[macro_export]
macro_rules! zed_abi_fn {
    () => {};
    (
        $(#[$meta:meta])*
        $vis:vis unsafe extern "C" fn $name:ident ($($arg:tt)*) $(-> $ret:ty)? $body:block
        $($rest:tt)*
    ) => {
        #[cfg(not(all(target_os = "windows", target_arch = "x86_64")))]
        $(#[$meta])*
        $vis unsafe extern "C" fn $name ($($arg)*) $(-> $ret)? $body

        #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
        $(#[$meta])*
        $vis unsafe extern "sysv64" fn $name ($($arg)*) $(-> $ret)? $body

        $crate::zed_abi_fn!($($rest)*);
    };
    (
        $(#[$meta:meta])*
        $vis:vis extern "C" fn $name:ident ($($arg:tt)*) $(-> $ret:ty)? $body:block
        $($rest:tt)*
    ) => {
        #[cfg(not(all(target_os = "windows", target_arch = "x86_64")))]
        $(#[$meta])*
        $vis extern "C" fn $name ($($arg)*) $(-> $ret)? $body

        #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
        $(#[$meta])*
        $vis extern "sysv64" fn $name ($($arg)*) $(-> $ret)? $body

        $crate::zed_abi_fn!($($rest)*);
    };
}
