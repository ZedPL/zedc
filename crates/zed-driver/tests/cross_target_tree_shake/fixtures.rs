//! Shared multi-OS × multi-ISA Zed test sources and sentinel partition tables
//! for `cross_target_tree_shake`.

#![forbid(unsafe_code)]

use zed_zir::{PlatformIsa, PlatformOs, TargetPlatform};

pub(crate) const MULTI_TARGET_SOURCE: &str = r#"
struct TargetSpec {
  os: #linux | #macos | #windows | #wasi,
  isa: #x86_64 | #aarch64 | #riscv64 | #wasm32,
}

local linux_os_backend() -> Utf8String = "SENTINEL_OS_LINUX_VDSO_7F1A";
local macos_os_backend() -> Utf8String = "SENTINEL_OS_MACOS_MACH_8E2B";
local windows_os_backend() -> Utf8String = "SENTINEL_OS_WINDOWS_WIN32_9D3C";
local wasi_os_backend() -> Utf8String = "SENTINEL_OS_WASI_PREVIEW1_AC4D";

local x86_64_isa_kernel() -> Utf8String = "SENTINEL_ISA_X86_64_AVX2_11AA";
local aarch64_isa_kernel() -> Utf8String = "SENTINEL_ISA_AARCH64_NEON_22BB";
local riscv64_isa_kernel() -> Utf8String = "SENTINEL_ISA_RISCV64_RVV_33CC";
local wasm32_isa_kernel() -> Utf8String = "SENTINEL_ISA_WASM32_SIMD128_44DD";

local spec_os_linux_helper() -> Utf8String = "SENTINEL_SPEC_OS_LINUX_01A0";
local spec_os_macos_helper() -> Utf8String = "SENTINEL_SPEC_OS_MACOS_02B0";
local spec_os_windows_helper() -> Utf8String = "SENTINEL_SPEC_OS_WINDOWS_03C0";
local spec_os_wasi_helper() -> Utf8String = "SENTINEL_SPEC_OS_WASI_04D0";

local spec_isa_x86_64_helper() -> Utf8String = "SENTINEL_SPEC_ISA_X86_64_10E0";
local spec_isa_aarch64_helper() -> Utf8String = "SENTINEL_SPEC_ISA_AARCH64_20F0";
local spec_isa_riscv64_helper() -> Utf8String = "SENTINEL_SPEC_ISA_RISCV64_30A1";
local spec_isa_wasm32_helper() -> Utf8String = "SENTINEL_SPEC_ISA_WASM32_40B2";

local linux_if_only_helper() -> Utf8String = "SENTINEL_IF_LINUX_ONLY_55EE";
local non_linux_if_only_helper() -> Utf8String = "SENTINEL_IF_NON_LINUX_66FF";

local current_spec() -> TargetSpec = TargetSpec(os: target_os(), isa: target_isa());

main() -> Utf8String {
  os_part = match target_os() {
    #linux -> linux_os_backend(),
    #macos -> macos_os_backend(),
    #windows -> windows_os_backend(),
    #wasi -> wasi_os_backend(),
  };
  isa_part = match target_isa() {
    #x86_64 -> x86_64_isa_kernel(),
    #aarch64 -> aarch64_isa_kernel(),
    #riscv64 -> riscv64_isa_kernel(),
    #wasm32 -> wasm32_isa_kernel(),
  };
  spec = current_spec();
  spec_os_part = match spec.os {
    #linux -> spec_os_linux_helper(),
    #macos -> spec_os_macos_helper(),
    #windows -> spec_os_windows_helper(),
    #wasi -> spec_os_wasi_helper(),
  };
  spec_isa_part = match spec.isa {
    #x86_64 -> spec_isa_x86_64_helper(),
    #aarch64 -> spec_isa_aarch64_helper(),
    #riscv64 -> spec_isa_riscv64_helper(),
    #wasm32 -> spec_isa_wasm32_helper(),
  };
  if_part = if target_os() == #linux then linux_if_only_helper() else non_linux_if_only_helper();
  os_part ++ "|" ++ isa_part ++ "|" ++ spec_os_part ++ "|" ++ spec_isa_part ++ "|" ++ if_part
}
"#;

pub(crate) const PUBLIC_HELPERS_SOURCE: &str = r#"
pub_linux_helper(n: int) -> Utf8String = "PUB_SENTINEL_LINUX_" ++ Utf8String(n);
pub_macos_helper(n: int) -> Utf8String = "PUB_SENTINEL_MACOS_" ++ Utf8String(n);
pub_windows_helper(n: int) -> Utf8String = "PUB_SENTINEL_WINDOWS_" ++ Utf8String(n);
pub_wasi_helper(n: int) -> Utf8String = "PUB_SENTINEL_WASI_" ++ Utf8String(n);

main() -> Utf8String {
  match target_os() {
    #linux -> pub_linux_helper(7),
    #macos -> pub_macos_helper(7),
    #windows -> pub_windows_helper(7),
    #wasi -> pub_wasi_helper(7),
  }
}
"#;

pub(crate) const INLINE_SPEC_SOURCE: &str = r#"
struct Spec {
  os: #linux | #macos | #windows | #wasi,
  isa: #x86_64 | #aarch64 | #riscv64 | #wasm32,
}
main() -> Utf8String {
  spec = Spec(os: target_os(), isa: target_isa());
  a = match spec.os {
    #linux -> "INLINE_LINUX_DEAD_1",
    #macos -> "INLINE_MACOS_LIVE_2",
    #windows -> "INLINE_WINDOWS_DEAD_3",
    #wasi -> "INLINE_WASI_DEAD_4",
  };
  b = match spec.isa {
    #x86_64 -> "INLINE_X64_DEAD_5",
    #aarch64 -> "INLINE_ARM64_LIVE_6",
    #riscv64 -> "INLINE_RV64_DEAD_7",
    #wasm32 -> "INLINE_WASM_DEAD_8",
  };
  a ++ ":" ++ b
}
"#;

const ALL_OS: &[(PlatformOs, &str, &str, &str, &str)] = &[
    (
        PlatformOs::Linux,
        "SENTINEL_OS_LINUX_VDSO_7F1A",
        "linux_os_backend",
        "SENTINEL_SPEC_OS_LINUX_01A0",
        "spec_os_linux_helper",
    ),
    (
        PlatformOs::MacOs,
        "SENTINEL_OS_MACOS_MACH_8E2B",
        "macos_os_backend",
        "SENTINEL_SPEC_OS_MACOS_02B0",
        "spec_os_macos_helper",
    ),
    (
        PlatformOs::Windows,
        "SENTINEL_OS_WINDOWS_WIN32_9D3C",
        "windows_os_backend",
        "SENTINEL_SPEC_OS_WINDOWS_03C0",
        "spec_os_windows_helper",
    ),
    (
        PlatformOs::Wasi,
        "SENTINEL_OS_WASI_PREVIEW1_AC4D",
        "wasi_os_backend",
        "SENTINEL_SPEC_OS_WASI_04D0",
        "spec_os_wasi_helper",
    ),
];

const ALL_ISA: &[(PlatformIsa, &str, &str, &str, &str)] = &[
    (
        PlatformIsa::X86_64,
        "SENTINEL_ISA_X86_64_AVX2_11AA",
        "x86_64_isa_kernel",
        "SENTINEL_SPEC_ISA_X86_64_10E0",
        "spec_isa_x86_64_helper",
    ),
    (
        PlatformIsa::Aarch64,
        "SENTINEL_ISA_AARCH64_NEON_22BB",
        "aarch64_isa_kernel",
        "SENTINEL_SPEC_ISA_AARCH64_20F0",
        "spec_isa_aarch64_helper",
    ),
    (
        PlatformIsa::Riscv64,
        "SENTINEL_ISA_RISCV64_RVV_33CC",
        "riscv64_isa_kernel",
        "SENTINEL_SPEC_ISA_RISCV64_30A1",
        "spec_isa_riscv64_helper",
    ),
    (
        PlatformIsa::Wasm32,
        "SENTINEL_ISA_WASM32_SIMD128_44DD",
        "wasm32_isa_kernel",
        "SENTINEL_SPEC_ISA_WASM32_40B2",
        "spec_isa_wasm32_helper",
    ),
];

const IF_LINUX: &str = "SENTINEL_IF_LINUX_ONLY_55EE";
const IF_NON_LINUX: &str = "SENTINEL_IF_NON_LINUX_66FF";

pub(crate) struct TargetPartition {
    pub(crate) active_sentinels: Vec<&'static str>,
    pub(crate) dead_sentinels: Vec<&'static str>,
    pub(crate) dead_helpers: Vec<&'static str>,
}

pub(crate) fn partition_for(platform: TargetPlatform) -> TargetPartition {
    let (mut active, mut dead_s, mut dead_f) = (Vec::with_capacity(5), Vec::new(), Vec::new());
    for &(os, s1, fn1, s2, fn2) in ALL_OS {
        if os == platform.os {
            active.extend([s1, s2]);
        } else {
            dead_s.extend([s1, s2]);
            dead_f.extend([fn1, fn2]);
        }
    }
    for &(isa, s1, fn1, s2, fn2) in ALL_ISA {
        if isa == platform.isa {
            active.extend([s1, s2]);
        } else {
            dead_s.extend([s1, s2]);
            dead_f.extend([fn1, fn2]);
        }
    }
    if platform.os == PlatformOs::Linux {
        active.push(IF_LINUX);
        dead_s.push(IF_NON_LINUX);
        dead_f.push("non_linux_if_only_helper");
    } else {
        active.push(IF_NON_LINUX);
        dead_s.push(IF_LINUX);
        dead_f.push("linux_if_only_helper");
    }
    TargetPartition {
        active_sentinels: active,
        dead_sentinels: dead_s,
        dead_helpers: dead_f,
    }
}

pub(crate) fn expected_output(platform: TargetPlatform) -> String {
    let os_e = ALL_OS.iter().find(|e| e.0 == platform.os);
    let isa_e = ALL_ISA.iter().find(|e| e.0 == platform.isa);
    let if_s = if platform.os == PlatformOs::Linux {
        IF_LINUX
    } else {
        IF_NON_LINUX
    };
    format!(
        "{}|{}|{}|{}|{if_s}",
        os_e.map_or("", |e| e.1),
        isa_e.map_or("", |e| e.1),
        os_e.map_or("", |e| e.3),
        isa_e.map_or("", |e| e.3),
    )
}
