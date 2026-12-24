//! Cross-OS zero-extra-crate operating-system entropy source (`os_entropy_fill`)
//! and injectable [`EntropySource`] trait for deterministic testing.
//!
//! Supported platforms:
//! - Linux: `getrandom` libc syscall (with `EINTR` retry and `/dev/urandom` fallback on `ENOSYS`).
//! - macOS: `getentropy` in `<= 256`-byte chunks (with `/dev/urandom` fallback).
//! - Windows: `BCryptGenRandom` (`BCRYPT_USE_SYSTEM_PREFERRED_RNG`).
//! - WASI: `wasi_snapshot_preview1::random_get` (Preview 1) / `getentropy` (Preview 2+).
//! - Other Unix: `/dev/urandom`.

use crate::random::EntropyError;

/// Pluggable raw entropy provider for [`crate::random::Random`] CSPRNG seeding and
/// deterministic negative-control testing.
pub trait EntropySource: std::fmt::Debug {
    /// Fills `buf` with raw entropy bytes or fails closed with [`EntropyError`].
    fn fill_entropy(&mut self, buf: &mut [u8]) -> Result<(), EntropyError>;
}

/// Operating-system cryptographic entropy source backed by [`os_entropy_fill`].
#[derive(Clone, Copy, Debug, Default)]
pub struct OsEntropySource;

impl EntropySource for OsEntropySource {
    fn fill_entropy(&mut self, buf: &mut [u8]) -> Result<(), EntropyError> {
        os_entropy_fill(buf)
    }
}

/// Deterministic mock/injectable [`EntropySource`] for unit and negative-control tests.
#[derive(Clone, Debug)]
pub struct ScriptedEntropySource {
    kind: ScriptKind,
    cursor: usize,
}

#[derive(Clone, Debug)]
enum ScriptKind {
    RepeatingByte(u8),
    CyclicPattern(Vec<u8>),
    Finite(Vec<u8>),
    AlwaysFail(&'static str),
}

impl ScriptedEntropySource {
    /// Emits an infinite stream of identical `byte` values (trips RCT health check).
    #[must_use]
    pub const fn repeating_byte(byte: u8) -> Self {
        Self {
            kind: ScriptKind::RepeatingByte(byte),
            cursor: 0,
        }
    }

    /// Cycles endlessly through `pattern` (useful for biased APT negative controls).
    #[must_use]
    pub fn cyclic_pattern(pattern: Vec<u8>) -> Self {
        Self {
            kind: ScriptKind::CyclicPattern(pattern),
            cursor: 0,
        }
    }

    /// Serves exact `bytes` sequentially and fails closed once exhausted.
    #[must_use]
    pub fn finite(bytes: Vec<u8>) -> Self {
        Self {
            kind: ScriptKind::Finite(bytes),
            cursor: 0,
        }
    }

    /// Always fails with [`EntropyError::OsEntropyUnavailable`].
    #[must_use]
    pub const fn failing(reason: &'static str) -> Self {
        Self {
            kind: ScriptKind::AlwaysFail(reason),
            cursor: 0,
        }
    }
}

impl EntropySource for ScriptedEntropySource {
    fn fill_entropy(&mut self, buf: &mut [u8]) -> Result<(), EntropyError> {
        match &self.kind {
            ScriptKind::RepeatingByte(b) => {
                buf.fill(*b);
                self.cursor = self.cursor.saturating_add(buf.len());
                Ok(())
            }
            ScriptKind::CyclicPattern(pat) => {
                if pat.is_empty() {
                    return Err(EntropyError::OsEntropyUnavailable {
                        detail: "empty cyclic entropy pattern".to_owned(),
                    });
                }
                for slot in buf.iter_mut() {
                    *slot = pat[self.cursor % pat.len()];
                    self.cursor = self.cursor.wrapping_add(1);
                }
                Ok(())
            }
            ScriptKind::Finite(data) => {
                let end = self.cursor.checked_add(buf.len()).ok_or_else(|| {
                    EntropyError::OsEntropyUnavailable {
                        detail: "scripted entropy cursor overflow".to_owned(),
                    }
                })?;
                if end > data.len() {
                    return Err(EntropyError::OsEntropyUnavailable {
                        detail: "scripted entropy source exhausted".to_owned(),
                    });
                }
                buf.copy_from_slice(&data[self.cursor..end]);
                self.cursor = end;
                Ok(())
            }
            ScriptKind::AlwaysFail(msg) => Err(EntropyError::OsEntropyUnavailable {
                detail: (*msg).to_owned(),
            }),
        }
    }
}

/// Fills `buf` with cryptographically strong bytes directly from the host OS CSPRNG.
pub fn os_entropy_fill(buf: &mut [u8]) -> Result<(), EntropyError> {
    if buf.is_empty() {
        return Ok(());
    }
    os_entropy_fill_impl(buf)
}

#[cfg(unix)]
fn read_dev_urandom(buf: &mut [u8]) -> Result<(), EntropyError> {
    use std::io::Read as _;
    let mut file =
        std::fs::File::open("/dev/urandom").map_err(|err| EntropyError::OsEntropyUnavailable {
            detail: format!("failed to open /dev/urandom: {err}"),
        })?;
    file.read_exact(buf)
        .map_err(|err| EntropyError::OsEntropyUnavailable {
            detail: format!("failed to read /dev/urandom: {err}"),
        })
}

#[cfg(target_os = "linux")]
fn os_entropy_fill_impl(buf: &mut [u8]) -> Result<(), EntropyError> {
    #[expect(unsafe_code, reason = "declaring Linux libc getrandom syscall wrapper")]
    unsafe extern "C" {
        fn getrandom(buf: *mut u8, buflen: usize, flags: std::ffi::c_uint) -> isize;
    }

    let mut filled = 0usize;
    while filled < buf.len() {
        let rest = &mut buf[filled..];
        #[expect(
            unsafe_code,
            reason = "calling Linux getrandom into valid mutable byte slice"
        )]
        // SAFETY: `rest.as_mut_ptr()` points to `rest.len()` writable initialized bytes.
        let rc = unsafe { getrandom(rest.as_mut_ptr(), rest.len(), 0) };
        if rc > 0 {
            let n = usize::try_from(rc).unwrap_or(0).min(rest.len());
            if n == 0 {
                return Err(EntropyError::OsEntropyUnavailable {
                    detail: "getrandom returned zero bytes".to_owned(),
                });
            }
            filled += n;
            continue;
        }
        let err = std::io::Error::last_os_error();
        if err.kind() == std::io::ErrorKind::Interrupted {
            continue;
        }
        if err.raw_os_error() == Some(38) {
            // ENOSYS on legacy kernels: fall back cleanly to /dev/urandom.
            return read_dev_urandom(&mut buf[filled..]);
        }
        return Err(EntropyError::OsEntropyUnavailable {
            detail: format!("Linux getrandom failed: {err}"),
        });
    }
    Ok(())
}

#[cfg(target_os = "macos")]
fn os_entropy_fill_impl(buf: &mut [u8]) -> Result<(), EntropyError> {
    #[expect(unsafe_code, reason = "declaring macOS libc getentropy symbol")]
    unsafe extern "C" {
        fn getentropy(buf: *mut std::ffi::c_void, buflen: usize) -> std::ffi::c_int;
    }

    for chunk in buf.chunks_mut(256) {
        #[expect(
            unsafe_code,
            reason = "calling macOS getentropy into <=256-byte mutable slice"
        )]
        // SAFETY: `chunk` has length `<= 256` per POSIX/Darwin `getentropy` contract.
        let rc = unsafe { getentropy(chunk.as_mut_ptr().cast::<std::ffi::c_void>(), chunk.len()) };
        if rc != 0 {
            return read_dev_urandom(buf);
        }
    }
    Ok(())
}

#[cfg(target_os = "windows")]
fn os_entropy_fill_impl(buf: &mut [u8]) -> Result<(), EntropyError> {
    const BCRYPT_USE_SYSTEM_PREFERRED_RNG: u32 = 0x0000_0002;
    const MAX_CHUNK: usize = 1 << 20;

    #[link(name = "bcrypt")]
    #[expect(
        unsafe_code,
        reason = "declaring Win32 BCryptGenRandom from bcrypt.dll"
    )]
    unsafe extern "system" {
        fn BCryptGenRandom(
            h_algorithm: *mut std::ffi::c_void,
            pb_buffer: *mut u8,
            cb_buffer: u32,
            dw_flags: u32,
        ) -> i32;
    }

    for chunk in buf.chunks_mut(MAX_CHUNK) {
        let len = u32::try_from(chunk.len()).unwrap_or(u32::MAX);
        #[expect(
            unsafe_code,
            reason = "calling Win32 BCryptGenRandom into valid mutable byte slice"
        )]
        // SAFETY: `chunk` is valid for `len` writable bytes; `h_algorithm` is NULL per BCRYPT_USE_SYSTEM_PREFERRED_RNG.
        let status = unsafe {
            BCryptGenRandom(
                std::ptr::null_mut(),
                chunk.as_mut_ptr(),
                len,
                BCRYPT_USE_SYSTEM_PREFERRED_RNG,
            )
        };
        if status != 0 {
            return Err(EntropyError::OsEntropyUnavailable {
                detail: format!("Win32 BCryptGenRandom failed with NTSTATUS 0x{status:08x}"),
            });
        }
    }
    Ok(())
}

#[cfg(all(target_os = "wasi", target_env = "p1"))]
fn os_entropy_fill_impl(buf: &mut [u8]) -> Result<(), EntropyError> {
    #[link(wasm_import_module = "wasi_snapshot_preview1")]
    #[expect(unsafe_code, reason = "declaring WASI preview1 random_get host import")]
    unsafe extern "C" {
        fn random_get(buf: *mut u8, buf_len: usize) -> u16;
    }

    #[expect(
        unsafe_code,
        reason = "calling WASI random_get into valid mutable byte slice"
    )]
    // SAFETY: `buf.as_mut_ptr()` points to `buf.len()` writable bytes.
    let errno = unsafe { random_get(buf.as_mut_ptr(), buf.len()) };
    if errno != 0 {
        return Err(EntropyError::OsEntropyUnavailable {
            detail: format!("WASI random_get failed with errno {errno}"),
        });
    }
    Ok(())
}

#[cfg(all(target_os = "wasi", not(target_env = "p1")))]
fn os_entropy_fill_impl(buf: &mut [u8]) -> Result<(), EntropyError> {
    #[expect(unsafe_code, reason = "declaring WASI libc getentropy symbol")]
    unsafe extern "C" {
        fn getentropy(buf: *mut std::ffi::c_void, buflen: usize) -> std::ffi::c_int;
    }

    for chunk in buf.chunks_mut(256) {
        #[expect(
            unsafe_code,
            reason = "calling WASI getentropy into <=256-byte mutable slice"
        )]
        // SAFETY: `chunk` has length `<= 256` per `getentropy` contract.
        let rc = unsafe { getentropy(chunk.as_mut_ptr().cast::<std::ffi::c_void>(), chunk.len()) };
        if rc != 0 {
            return Err(EntropyError::OsEntropyUnavailable {
                detail: format!("WASI getentropy failed with code {rc}"),
            });
        }
    }
    Ok(())
}

#[cfg(all(unix, not(any(target_os = "linux", target_os = "macos"))))]
fn os_entropy_fill_impl(buf: &mut [u8]) -> Result<(), EntropyError> {
    read_dev_urandom(buf)
}

#[cfg(not(any(unix, target_os = "windows", target_os = "wasi")))]
fn os_entropy_fill_impl(_buf: &mut [u8]) -> Result<(), EntropyError> {
    Err(EntropyError::OsEntropyUnavailable {
        detail: "no OS cryptographic entropy source available on this target".to_owned(),
    })
}
