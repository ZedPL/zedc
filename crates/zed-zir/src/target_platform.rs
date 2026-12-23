//! Compile-time target platform descriptors (`TargetPlatform`, `PlatformOs`,
//! `PlatformIsa`) driving stratum-`S0` `target_os()` / `target_isa()` constant
//! folding and cross-platform guard tree-shaking.

#![forbid(unsafe_code)]

use crate::TargetArch;

/// Target operating system / runtime substrate folded into `target_os()` at `S0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlatformOs {
    /// Linux (`#linux`).
    Linux,
    /// Apple macOS / Darwin (`#macos`).
    MacOs,
    /// Microsoft Windows (`#windows`).
    Windows,
    /// WebAssembly System Interface (`#wasi`).
    Wasi,
}

impl PlatformOs {
    /// Returns the compile-host [`PlatformOs`].
    #[must_use]
    pub const fn host() -> Self {
        #[cfg(target_os = "macos")]
        {
            Self::MacOs
        }
        #[cfg(target_os = "windows")]
        {
            Self::Windows
        }
        #[cfg(target_os = "wasi")]
        {
            Self::Wasi
        }
        #[cfg(not(any(target_os = "macos", target_os = "windows", target_os = "wasi")))]
        {
            Self::Linux
        }
    }

    /// Canonical Zed atom name returned by `target_os()` (`"linux"`, `"macos"`, `"windows"`, `"wasi"`).
    #[inline]
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::Linux => "linux",
            Self::MacOs => "macos",
            Self::Windows => "windows",
            Self::Wasi => "wasi",
        }
    }

    /// Parses a case-insensitive OS slug (`"linux"`, `"macos"`, `"darwin"`, `"windows"`, `"wasi"`).
    #[must_use]
    pub fn from_slug(raw: &str) -> Option<Self> {
        let s = raw.trim();
        if s.eq_ignore_ascii_case("linux") {
            Some(Self::Linux)
        } else if s.eq_ignore_ascii_case("macos") || s.eq_ignore_ascii_case("darwin") {
            Some(Self::MacOs)
        } else if s.eq_ignore_ascii_case("windows") || s.eq_ignore_ascii_case("win32") {
            Some(Self::Windows)
        } else if s.eq_ignore_ascii_case("wasi")
            || s.eq_ignore_ascii_case("wasip1")
            || s.eq_ignore_ascii_case("wasip2")
        {
            Some(Self::Wasi)
        } else {
            None
        }
    }
}

/// Target instruction set architecture folded into `target_isa()` at `S0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlatformIsa {
    /// 64-bit x86 (`#x86_64`).
    X86_64,
    /// 64-bit ARM (`#aarch64`).
    Aarch64,
    /// 64-bit RISC-V (`#riscv64`).
    Riscv64,
    /// 32-bit WebAssembly (`#wasm32`).
    Wasm32,
}

impl PlatformIsa {
    /// Returns the compile-host [`PlatformIsa`].
    #[must_use]
    pub const fn host() -> Self {
        #[cfg(target_arch = "aarch64")]
        {
            Self::Aarch64
        }
        #[cfg(target_arch = "riscv64")]
        {
            Self::Riscv64
        }
        #[cfg(target_arch = "wasm32")]
        {
            Self::Wasm32
        }
        #[cfg(not(any(
            target_arch = "aarch64",
            target_arch = "riscv64",
            target_arch = "wasm32"
        )))]
        {
            Self::X86_64
        }
    }

    /// Canonical Zed atom name returned by `target_isa()` (`"x86_64"`, `"aarch64"`, `"riscv64"`, `"wasm32"`).
    #[inline]
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
            Self::Wasm32 => "wasm32",
        }
    }

    /// Converts this ISA into the corresponding [`TargetArch`] for intrinsic tiers.
    #[inline]
    #[must_use]
    pub const fn to_target_arch(self) -> TargetArch {
        match self {
            Self::X86_64 => TargetArch::X86_64,
            Self::Aarch64 => TargetArch::Aarch64,
            Self::Riscv64 => TargetArch::Riscv64,
            Self::Wasm32 => TargetArch::Wasm32,
        }
    }

    /// Parses a case-insensitive ISA slug (`"x86_64"`, `"amd64"`, `"aarch64"`, `"arm64"`, `"riscv64"`, `"wasm32"`).
    #[must_use]
    pub fn from_slug(raw: &str) -> Option<Self> {
        let s = raw.trim();
        if s.eq_ignore_ascii_case("x86_64") || s.eq_ignore_ascii_case("amd64") {
            Some(Self::X86_64)
        } else if s.eq_ignore_ascii_case("aarch64") || s.eq_ignore_ascii_case("arm64") {
            Some(Self::Aarch64)
        } else if s.eq_ignore_ascii_case("riscv64") || s.eq_ignore_ascii_case("riscv64gc") {
            Some(Self::Riscv64)
        } else if s.eq_ignore_ascii_case("wasm32") || s.eq_ignore_ascii_case("wasm") {
            Some(Self::Wasm32)
        } else {
            None
        }
    }
}

/// Active compile-time `(os, isa)` target platform folded at stratum `S0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TargetPlatform {
    /// Active target operating system (`target_os()`).
    pub os: PlatformOs,
    /// Active target ISA (`target_isa()`).
    pub isa: PlatformIsa,
}

impl Default for TargetPlatform {
    fn default() -> Self {
        Self::host()
    }
}

impl TargetPlatform {
    /// Constructs a [`TargetPlatform`] from explicit `(os, isa)`.
    #[inline]
    #[must_use]
    pub const fn new(os: PlatformOs, isa: PlatformIsa) -> Self {
        Self { os, isa }
    }

    /// Returns the compile-host [`TargetPlatform`].
    #[inline]
    #[must_use]
    pub const fn host() -> Self {
        Self {
            os: PlatformOs::host(),
            isa: PlatformIsa::host(),
        }
    }

    /// Canonical Zed atom name for `target_os()`.
    #[inline]
    #[must_use]
    pub const fn os_atom_name(self) -> &'static str {
        self.os.atom_name()
    }

    /// Canonical Zed atom name for `target_isa()`.
    #[inline]
    #[must_use]
    pub const fn isa_atom_name(self) -> &'static str {
        self.isa.atom_name()
    }

    /// Converts this platform's ISA into [`TargetArch`].
    #[inline]
    #[must_use]
    pub const fn to_target_arch(self) -> TargetArch {
        self.isa.to_target_arch()
    }

    /// Parses a canonical Zed or Rust/LLVM target triple (e.g. `"x86_64-linux"`,
    /// `"aarch64-macos"`, `"x86_64-windows"`, `"riscv64-linux"`, `"wasm32-wasi"`,
    /// `"aarch64-apple-darwin"`, `"x86_64-pc-windows-msvc"`, `"wasm32-wasip1"`).
    #[must_use]
    pub fn from_triple(triple: &str) -> Option<Self> {
        let lower = triple.trim().to_ascii_lowercase();
        if lower == "wasm" || lower == "wasi" || lower == "wasm32" {
            return Some(Self::new(PlatformOs::Wasi, PlatformIsa::Wasm32));
        }
        let mut os = None;
        let mut isa = None;
        for part in lower.split('-') {
            if isa.is_none() {
                isa = PlatformIsa::from_slug(part);
            }
            if os.is_none() {
                os = PlatformOs::from_slug(part);
            }
        }
        match (os, isa) {
            (Some(o), Some(i)) => Some(Self::new(o, i)),
            (None, Some(PlatformIsa::Wasm32)) => {
                Some(Self::new(PlatformOs::Wasi, PlatformIsa::Wasm32))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_canonical_and_llvm_target_triples() {
        let cases = [
            ("x86_64-linux", PlatformOs::Linux, PlatformIsa::X86_64),
            (
                "x86_64-unknown-linux-gnu",
                PlatformOs::Linux,
                PlatformIsa::X86_64,
            ),
            ("aarch64-linux", PlatformOs::Linux, PlatformIsa::Aarch64),
            ("riscv64-linux", PlatformOs::Linux, PlatformIsa::Riscv64),
            (
                "riscv64gc-unknown-linux-gnu",
                PlatformOs::Linux,
                PlatformIsa::Riscv64,
            ),
            ("x86_64-macos", PlatformOs::MacOs, PlatformIsa::X86_64),
            ("aarch64-macos", PlatformOs::MacOs, PlatformIsa::Aarch64),
            (
                "aarch64-apple-darwin",
                PlatformOs::MacOs,
                PlatformIsa::Aarch64,
            ),
            ("x86_64-windows", PlatformOs::Windows, PlatformIsa::X86_64),
            (
                "x86_64-pc-windows-msvc",
                PlatformOs::Windows,
                PlatformIsa::X86_64,
            ),
            ("aarch64-windows", PlatformOs::Windows, PlatformIsa::Aarch64),
            ("wasm32-wasi", PlatformOs::Wasi, PlatformIsa::Wasm32),
            ("wasm32-wasip1", PlatformOs::Wasi, PlatformIsa::Wasm32),
        ];
        for (triple, want_os, want_isa) in cases {
            let p = TargetPlatform::from_triple(triple).expect("valid triple");
            assert_eq!(p.os, want_os, "os mismatch for {triple}");
            assert_eq!(p.isa, want_isa, "isa mismatch for {triple}");
            assert_eq!(p.os_atom_name(), want_os.atom_name());
            assert_eq!(p.isa_atom_name(), want_isa.atom_name());
        }
        assert!(TargetPlatform::from_triple("unknown-arch-os").is_none());
        let host = TargetPlatform::host();
        assert!(!host.os_atom_name().is_empty());
        assert!(!host.isa_atom_name().is_empty());
    }
}
