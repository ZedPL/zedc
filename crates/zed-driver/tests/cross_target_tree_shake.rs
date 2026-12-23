//! End-to-end verification of guaranteed stratum-`S0` cross-platform OS/ISA
//! guard folding and tree-shaking across lowered ZIR, AOT relocatable `.o`
//! objects, and linked standalone ELF binaries.

#![forbid(unsafe_code)]

#[path = "cross_target_tree_shake/fixtures.rs"]
mod fixtures;

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use fixtures::{
    INLINE_SPEC_SOURCE, MULTI_TARGET_SOURCE, PUBLIC_HELPERS_SOURCE, TargetPartition,
    expected_output, partition_for,
};
use zed_codegen::{AotOutputMode, OptLevel, list_elf_symbols};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MiddleEndLevel, PackageConfig, RunConfig, build_aot,
    compile_source_for_target, compile_source_for_triple, compile_workspace_file_for_target,
    emit_aot_object, inspect_elf64, run_jit,
};
use zed_stage::TreeShakeRoots;
use zed_zir::{
    ConstVal, NodeKind, PlatformIsa, PlatformOs, TargetPlatform, ZirModule, compute_reachable_funcs,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_cross_shake_{tag}_{}_{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    !needle.is_empty() && haystack.windows(needle.len()).any(|w| w == needle)
}

fn const_strings(module: &ZirModule) -> Vec<&str> {
    module
        .consts
        .iter_enumerated()
        .filter_map(|(_, cv)| match cv {
            ConstVal::Str(s) => Some(s.as_str()),
            _ => None,
        })
        .collect()
}

fn assert_zir_shaken(
    triple: &str,
    unit: &CompiledUnit,
    part: &TargetPartition,
) -> Result<usize, Box<dyn Error>> {
    assert!(
        !unit.diagnostics.has_errors(),
        "{triple}: errors: {:?}",
        unit.diagnostics.as_slice()
    );
    assert_eq!(
        unit.diagnostics.warning_count(),
        0,
        "{triple}: warnings: {:?}",
        unit.diagnostics.as_slice()
    );
    let module = &unit
        .residual()
        .ok_or("missing residual ZIR")?
        .residual_module;

    let gammas = module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Gamma { .. }))
        .count();
    assert_eq!(
        gammas, 0,
        "{triple}: expected 0 surviving Gamma guard nodes at S0, found {gammas}"
    );

    let reach = compute_reachable_funcs(module, &TreeShakeRoots::EntryAndExported)?;
    assert!(
        reach.iter().all(|&live| live),
        "{triple}: unreachable functions survived in ZIR"
    );

    let strs = const_strings(module);
    for active in &part.active_sentinels {
        assert!(
            strs.iter().any(|s| s.contains(active)),
            "{triple}: missing `{active}` in ZIR: {strs:?}"
        );
    }
    for dead in &part.dead_sentinels {
        assert!(
            !strs.iter().any(|s| s.contains(dead)),
            "{triple}: dead `{dead}` leaked in ZIR: {strs:?}"
        );
    }
    let fn_names: BTreeSet<&str> = module
        .funcs
        .iter_enumerated()
        .filter_map(|(_, f)| unit.interner.resolve(f.name))
        .collect();
    for dead_fn in &part.dead_helpers {
        assert!(
            !fn_names.contains(dead_fn),
            "{triple}: dead helper `{dead_fn}` leaked in ZIR: {fn_names:?}"
        );
    }
    Ok(module.funcs.len())
}

fn assert_object_shaken(
    triple: &str,
    obj_bytes: &[u8],
    part: &TargetPartition,
    max_funcs: usize,
) -> TestRes {
    for active in &part.active_sentinels {
        assert!(
            contains_bytes(obj_bytes, active.as_bytes()),
            "{triple}: `{active}` missing in .o"
        );
    }
    for dead in &part.dead_sentinels {
        assert!(
            !contains_bytes(obj_bytes, dead.as_bytes()),
            "{triple}: dead `{dead}` leaked in .o"
        );
    }
    let elf = inspect_elf64(obj_bytes)?;
    let defined_fns = elf
        .defined
        .iter()
        .filter(|s| {
            s.name
                .strip_prefix("zed_fn_")
                .is_some_and(|r| !r.is_empty() && r.bytes().all(|b| b.is_ascii_digit()))
        })
        .count();
    assert!(
        defined_fns >= 1 && defined_fns <= max_funcs,
        "{triple}: expected 1..={max_funcs} zed_fn_* symbols in .o, got {defined_fns}"
    );
    let syms = list_elf_symbols(obj_bytes)?;
    for dead_fn in &part.dead_helpers {
        assert!(
            !syms.iter().any(|s| s.contains(dead_fn)),
            "{triple}: dead symbol `{dead_fn}` in .o"
        );
    }
    Ok(())
}

#[test]
fn cross_target_zir_and_aot_object_tree_shake_all_os_and_isa_triples() -> TestRes {
    let triples = [
        "x86_64-linux",
        "aarch64-linux",
        "riscv64-linux",
        "aarch64-macos",
        "x86_64-windows",
        "wasm32-wasi",
    ];
    let tmp = TempDirGuard::new("objs")?;

    for triple in triples {
        let platform = TargetPlatform::from_triple(triple).ok_or("bad test triple")?;
        let part = partition_for(platform);

        // Verify at MiddleEndLevel::Off (proving folding + tree-shaking happen at S0 BEFORE
        // zed-opt and zed-codegen!) AND at MiddleEndLevel::Release.
        for level in [MiddleEndLevel::Off, MiddleEndLevel::Release] {
            let unit = compile_source_for_triple(
                "multi_target.zed",
                MULTI_TARGET_SOURCE,
                CompileConfig::at(level),
                triple,
            )?;
            let live_funcs = assert_zir_shaken(triple, &unit, &part)?;

            let mut bcfg = BuildConfig::new(tmp.0.join(format!("{triple}_{level:?}.bin")));
            bcfg.opt_level = OptLevel::Speed;
            let obj = emit_aot_object(&unit, &bcfg)?;
            assert_object_shaken(triple, &obj.bytes, &part, live_funcs)?;
        }
    }
    Ok(())
}

#[test]
fn linked_standalone_elf_and_jit_contain_only_active_target_sentinels() -> TestRes {
    let tmp = TempDirGuard::new("elfs")?;

    for triple in [
        "x86_64-linux",
        "aarch64-macos",
        "x86_64-windows",
        "wasm32-wasi",
    ] {
        let platform = TargetPlatform::from_triple(triple).ok_or("bad triple")?;
        let part = partition_for(platform);
        let unit = compile_source_for_triple(
            "elf_shake.zed",
            MULTI_TARGET_SOURCE,
            CompileConfig::default(),
            triple,
        )?;
        let exe_path = tmp.0.join(format!("app_{triple}"));
        let mut bcfg = BuildConfig::new(&exe_path);
        bcfg.output_mode = AotOutputMode::PrintResult;
        let built = build_aot(&unit, &bcfg)?;
        let elf_bytes = fs::read(&built.binary.path)?;
        for active in &part.active_sentinels {
            assert!(
                contains_bytes(&elf_bytes, active.as_bytes()),
                "{triple}: `{active}` missing in ELF"
            );
        }
        for dead in &part.dead_sentinels {
            assert!(
                !contains_bytes(&elf_bytes, dead.as_bytes()),
                "{triple}: dead `{dead}` in ELF"
            );
        }

        if platform == TargetPlatform::host() {
            let expected = expected_output(platform);
            let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
            assert_eq!(jit_out.live_objects, 0);
            assert_eq!(jit_out.canonical, format!("str:\"{expected}\""));

            let out = Command::new(&built.binary.path).output()?;
            assert!(out.status.success(), "linked ELF failed: {:?}", out.status);
            assert_eq!(
                String::from_utf8(out.stdout)?.trim(),
                format!("str:\"{expected}\"")
            );
        }
    }
    Ok(())
}

#[test]
fn executable_aot_also_shakes_non_local_public_target_helpers_to_zero_bytes() -> TestRes {
    let tmp = TempDirGuard::new("pub_shake")?;
    let cases = [
        ("x86_64-linux", "PUB_SENTINEL_LINUX_"),
        ("aarch64-macos", "PUB_SENTINEL_MACOS_"),
        ("x86_64-windows", "PUB_SENTINEL_WINDOWS_"),
        ("wasm32-wasi", "PUB_SENTINEL_WASI_"),
    ];
    for (triple, active) in cases {
        let unit = compile_source_for_triple(
            "pub_helpers.zed",
            PUBLIC_HELPERS_SOURCE,
            CompileConfig::default(),
            triple,
        )?;
        let obj = emit_aot_object(&unit, &BuildConfig::new(tmp.0.join(format!("p_{triple}"))))?;
        assert!(
            contains_bytes(&obj.bytes, active.as_bytes()),
            "{triple}: missing `{active}` in .o"
        );
        for (_, other) in cases {
            if other != active {
                assert!(
                    !contains_bytes(&obj.bytes, other.as_bytes()),
                    "{triple}: dead `{other}` in .o"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn inline_spec_guard_workspace_target_and_unknown_triple_negative_control() -> TestRes {
    let err = compile_source_for_triple(
        "bad_triple.zed",
        "main() -> int = 1;",
        CompileConfig::default(),
        "sparc64-solaris",
    )
    .expect_err("unknown triple must fail");
    assert!(err.to_string().contains("unsupported target triple"));

    let tmp = TempDirGuard::new("ws_inline")?;
    let entry = tmp.0.join("main.zed");
    fs::write(&entry, INLINE_SPEC_SOURCE)?;
    let mac_arm = TargetPlatform::new(PlatformOs::MacOs, PlatformIsa::Aarch64);
    let ws = compile_workspace_file_for_target(&entry, PackageConfig::default(), mac_arm)?;
    let strs = const_strings(
        &ws.require_compiled()?
            .residual()
            .ok_or("no res")?
            .residual_module,
    );
    assert!(strs.iter().any(|s| s.contains("INLINE_MACOS_LIVE_2")));
    assert!(strs.iter().any(|s| s.contains("INLINE_ARM64_LIVE_6")));
    for dead in [
        "INLINE_LINUX_DEAD_1",
        "INLINE_WINDOWS_DEAD_3",
        "INLINE_WASI_DEAD_4",
        "INLINE_X64_DEAD_5",
        "INLINE_RV64_DEAD_7",
        "INLINE_WASM_DEAD_8",
    ] {
        assert!(
            !strs.iter().any(|s| s.contains(dead)),
            "dead `{dead}` leaked"
        );
    }

    let host_unit = compile_source_for_target(
        "host_inline.zed",
        MULTI_TARGET_SOURCE,
        CompileConfig::default(),
        TargetPlatform::host(),
    )?;
    let jit = run_jit(&host_unit, &RunConfig::default(), None)?;
    assert_eq!(
        jit.canonical,
        format!("str:\"{}\"", expected_output(TargetPlatform::host()))
    );
    assert_eq!(jit.live_objects, 0);
    Ok(())
}
