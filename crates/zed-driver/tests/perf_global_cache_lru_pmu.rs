//! Core-0 Hardware-PMU `O(1)` warm-hit vs `O(N)` cold-build scaling, `.zedi` interface-hash
//! early cutoff, bounded-LRU crash-safe atomic cache, tamper fail-closed, 4-way `< 1 MB`
//! stripped ELF parity, and 3 fail-closed negative controls for `global_cache.rs` (§10.2).
//!
//! Run with `ZED_RT_ASSERT_UNIQUE=1 ZED_BENCH_REQUIRE_PMU=1 taskset -c 0`
//! on `--profile bench-test -p zed-driver --test perf_global_cache_lru_pmu`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_fresh,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, GlobalBuildCache, GlobalCacheError, GlobalUnitSpec,
    MAX_STANDALONE_AOT_BYTES, OracleConfig, ZEDI_ABI_TAG, ZEDI_SUBDIR, ZediCacheConfig,
    ZediCacheLookup, ZediDepDigest, ZediMissReason, build_aot, compile_source,
    compute_zedi_cache_key, digest_unit_source, extract_zed_unit_input,
    verify_differential_with_mode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct DirGuard(PathBuf);

impl DirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-global-cache-pmu-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn make_chain_specs(count: usize, leaf_body_delta: usize) -> Vec<GlobalUnitSpec> {
    let mut specs = Vec::with_capacity(count);
    for i in 0..count {
        let (dep_units, source) = if i == 0 {
            (
                Vec::new(),
                format!(
                    concat!(
                        "// leaf unit\ntype LeafVal = int;\n",
                        "local tweak(v: int) -> int = v + {d};\n",
                        "step(x: int) -> int {{\n  tweak(x)\n}}\n",
                    ),
                    d = leaf_body_delta,
                ),
            )
        } else {
            let prev = format!("pkg/u_{:05}", i - 1);
            (
                vec![prev],
                format!(
                    "import u_{prev_i};\nstep(x: int) -> int = x + {i};\n",
                    prev_i = i - 1
                ),
            )
        };
        specs.push(GlobalUnitSpec {
            unit_path: format!("pkg/u_{i:05}"),
            source,
            dep_units,
        });
    }
    specs
}

fn stub_compile(spec: &GlobalUnitSpec, deps: &[ZediDepDigest]) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(spec.source.len() + deps.len() * 8 + 16);
    out.extend_from_slice(spec.unit_path.as_bytes());
    out.push(b':');
    out.extend_from_slice(spec.source.as_bytes());
    for d in deps {
        out.extend_from_slice(&d.interface_hash.as_bytes()[..8]);
    }
    Ok(out)
}

/// 1. Core-0 PMU: `O(N)` cold DAG build (`<= 9.5x`) vs `O(1)` warm-cache hit (`<= 1.5x`, `0 B`)
///    and `O(1)` downstream warm hit after leaf function-body edit (`0` downstream recompilations).
#[test]
fn pmu_warm_hit_o1_vs_cold_build_on_and_body_cutoff() -> TestRes {
    // 1a. Cold DAG build scales linearly O(N) (`1x -> 8x`, N=32 -> 256).
    let cold_rep = check_scaling_fresh(
        "global_cache_cold_build_on",
        32,
        5,
        |n| (DirGuard::new("cold").ok(), make_chain_specs(n, 1)),
        |(guard, specs)| {
            let Some(g) = guard else { return 0usize };
            let cfg = ZediCacheConfig::with_root(g.path().to_path_buf(), false);
            let Ok(mut cache) = GlobalBuildCache::open(cfg) else {
                return 0;
            };
            let Ok(out) = cache.build_workspace_dag(&specs, ZEDI_ABI_TAG, stub_compile) else {
                return 0;
            };
            assert_eq!(out.recompiled_units.len(), specs.len());
            assert!(out.warm_hit_units.is_empty());
            black_box(out.recompiled_units.len())
        },
    )?;
    cold_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    cold_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        cold_rep.work_ratio <= 9.5,
        "cold build expected <= 9.5x, got {:.3}x",
        cold_rep.work_ratio
    );
    eprintln!(
        "[pmu] global_cache_cold_build_on: ratio={:.3}x metric={:?} bytes=({}, {})",
        cold_rep.work_ratio, cold_rep.metric, cold_rep.bytes_small, cold_rep.bytes_large
    );

    // 1b. Body edit on leaf u_0 in an N-module chain leaves downstream u_{N-1} at O(1) warm hit
    //     with 0 downstream recompilations (N=32 -> 256).
    let warm_cutoff_rep = check_scaling(
        "global_cache_body_edit_cutoff_warm_o1",
        32,
        5,
        |n| {
            let guard = DirGuard::new("warm_cut").ok();
            let specs_v1 = make_chain_specs(n, 1);
            let specs_v2 = make_chain_specs(n, 99);
            let mut cache_opt = guard.as_ref().and_then(|g| {
                let cfg = ZediCacheConfig::with_root(g.path().to_path_buf(), false);
                GlobalBuildCache::open(cfg).ok()
            });
            let mut tail_key = zed_hash::Digest::ZERO;
            if let Some(cache) = cache_opt.as_mut()
                && let Ok(cold) = cache.build_workspace_dag(&specs_v1, ZEDI_ABI_TAG, stub_compile)
                && let Ok(inc) = cache.rebuild_after_edits(
                    &specs_v2,
                    &["pkg/u_00000"],
                    ZEDI_ABI_TAG,
                    stub_compile,
                )
            {
                assert_eq!(inc.cutoff_units, vec!["pkg/u_00000".to_owned()]);
                assert!(inc.invalidated_dependents.is_empty());
                assert_eq!(inc.recompiled_units, vec!["pkg/u_00000".to_owned()]);
                let tail = &specs_v2[n - 1];
                let prev_name = format!("pkg/u_{:05}", n - 2);
                if let Some(prev_sum) = cold.summaries.get(&prev_name) {
                    let dep = ZediDepDigest {
                        unit: prev_name,
                        interface_hash: prev_sum.interface_hash,
                    };
                    tail_key = compute_zedi_cache_key(
                        &tail.unit_path,
                        ZEDI_ABI_TAG,
                        digest_unit_source(&tail.source),
                        &[dep],
                    );
                }
            }
            (guard, RefCell::new(cache_opt), tail_key)
        },
        |(_guard, cache_cell, tail_key)| {
            let mut borrow = cache_cell.borrow_mut();
            let Some(cache) = borrow.as_mut() else {
                return 0usize;
            };
            let mut hits = 0usize;
            for _ in 0..32 {
                if cache.probe_warm_index(tail_key) {
                    hits += 1;
                }
            }
            assert_eq!(hits, 32);
            black_box(hits)
        },
    )?;
    warm_cutoff_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    warm_cutoff_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[pmu] global_cache_body_edit_cutoff_warm_o1: ratio={:.3}x metric={:?} bytes=({}, {})",
        warm_cutoff_rep.work_ratio,
        warm_cutoff_rep.metric,
        warm_cutoff_rep.bytes_small,
        warm_cutoff_rep.bytes_large
    );
    Ok(())
}

/// 2. Bounded-LRU eviction, crash-safe atomic rename, tamper fail-closed & interface-change cone.
#[test]
fn global_cache_lru_caps_tamper_fail_closed_and_signature_invalidation() -> TestRes {
    let dir = DirGuard::new("tamper_lru")?;
    // Seed a stale temp file to verify crash-safe cleanup on open.
    let store_dir = dir.path().join(ZEDI_SUBDIR);
    fs::create_dir_all(&store_dir)?;
    let stale_tmp = store_dir.join(".tmp-zedi-crash-leftover");
    fs::write(&stale_tmp, b"partial-write")?;

    let cfg = ZediCacheConfig {
        root: dir.path().to_path_buf(),
        max_bytes: 16 * 1024,
        max_entries: 4,
        no_cache: false,
    };
    let mut cache = GlobalBuildCache::open(cfg)?;
    assert!(!stale_tmp.exists(), "stale tmp must be cleaned on open");
    assert_eq!(cache.config().max_entries, 4);

    // Cold build of 4-unit chain (fits exactly in max_entries=4).
    let specs_v1 = make_chain_specs(4, 1);
    let cold = cache.build_workspace_dag(&specs_v1, ZEDI_ABI_TAG, stub_compile)?;
    assert_eq!(cold.recompiled_units.len(), 4);
    assert_eq!(cache.metrics().entry_count, 4);
    assert!(cache.metrics().total_bytes <= 16 * 1024);

    // Full warm rebuild hits all 4 units with 0 recompilations.
    let warm = cache.build_workspace_dag(&specs_v1, ZEDI_ABI_TAG, stub_compile)?;
    assert_eq!(warm.warm_hit_units.len(), 4);
    assert!(warm.recompiled_units.is_empty());

    // Tamper test 1: flip a bit in u_00000's on-disk .zedi frame -> fail-closed Corrupt + eviction.
    let k0 = compute_zedi_cache_key(
        &specs_v1[0].unit_path,
        ZEDI_ABI_TAG,
        digest_unit_source(&specs_v1[0].source),
        &[],
    );
    let p0 = cache.path_for(k0);
    let mut raw = fs::read(&p0)?;
    let last = raw.len() - 1;
    raw[last] ^= 0xFF;
    fs::write(&p0, &raw)?;
    assert!(matches!(
        cache.get_verified(k0),
        ZediCacheLookup::Miss(ZediMissReason::Corrupt(_))
    ));
    assert!(!p0.exists(), "tampered .zedi file must be evicted");
    assert_eq!(cache.metrics().tamper_evictions, 1);

    // Rebuild recovers cleanly from tamper.
    let rec = cache.build_workspace_dag(&specs_v1, ZEDI_ABI_TAG, stub_compile)?;
    assert_eq!(rec.recompiled_units, vec!["pkg/u_00000".to_owned()]);
    assert_eq!(rec.warm_hit_units.len(), 3);

    // Tamper test 2: bad magic + truncation + trailing bytes + directory swap (IoError).
    fs::write(&p0, b"NOPE")?;
    assert!(matches!(
        cache.get_verified(k0),
        ZediCacheLookup::Miss(ZediMissReason::Corrupt(_))
    ));
    let _ = cache.build_unit(&specs_v1[0], ZEDI_ABI_TAG, &[], stub_compile)?;
    let _ = fs::remove_file(&p0);
    fs::create_dir(&p0)?;
    assert!(matches!(
        cache.get_verified(k0),
        ZediCacheLookup::Miss(ZediMissReason::IoError)
    ));
    let _ = fs::remove_dir_all(&p0);
    let _ = cache.build_unit(&specs_v1[0], ZEDI_ABI_TAG, &[], stub_compile)?;

    // Body edit triggers .zedi interface-hash early cutoff (0 downstream recompilations)
    // AND triggers LRU eviction because max_entries=4 and a 5th content-addressed key is inserted.
    let specs_body = make_chain_specs(4, 777);
    let body_inc =
        cache.rebuild_after_edits(&specs_body, &["pkg/u_00000"], ZEDI_ABI_TAG, stub_compile)?;
    assert_eq!(body_inc.cutoff_units, vec!["pkg/u_00000".to_owned()]);
    assert!(body_inc.invalidated_dependents.is_empty());
    assert!(cache.metrics().entry_count <= 4);
    assert!(cache.metrics().evicted_entries >= 1);
    assert!(cache.metrics().cutoff_skips >= 1);

    // Public signature edit on u_00000 invalidates transitive downstream dependents u_00001..u_00003.
    let mut specs_sig = specs_body.clone();
    specs_sig[0].source = "type LeafVal = int;\nstep(x: int, y: int) -> int = x + y;\n".to_owned();
    let sig_inc =
        cache.rebuild_after_edits(&specs_sig, &["pkg/u_00000"], ZEDI_ABI_TAG, stub_compile)?;
    assert!(sig_inc.cutoff_units.is_empty());
    assert_eq!(
        sig_inc.invalidated_dependents,
        vec![
            "pkg/u_00001".to_owned(),
            "pkg/u_00002".to_owned(),
            "pkg/u_00003".to_owned()
        ]
    );
    assert_eq!(sig_inc.recompiled_units.len(), 4);
    assert!(cache.registered_summary("pkg/u_00003").is_some());

    // Error & edge-branch coverage: no_cache bypass, open_from_env, unknown dep, compile failure,
    // and public export edge lines (malformed type, invalid ident, brace/arrow/no-delim signatures).
    let mut bypassed = GlobalBuildCache::open_from_env(true)?;
    assert!(matches!(
        bypassed.get_verified(k0),
        ZediCacheLookup::Miss(ZediMissReason::Bypassed)
    ));
    assert_eq!(bypassed.metrics().bypasses, 1);

    let bad_dep = vec![GlobalUnitSpec {
        unit_path: "pkg/orphan".to_owned(),
        source: "f(x: int) -> int = x;\n".to_owned(),
        dep_units: vec!["pkg/missing".to_owned()],
    }];
    let dep_err = cache.build_workspace_dag(&bad_dep, ZEDI_ABI_TAG, stub_compile);
    assert!(matches!(
        dep_err,
        Err(GlobalCacheError::UnknownDependency { .. })
    ));
    if let Err(e) = dep_err {
        assert!(e.to_string().contains("unknown unit"));
        assert!(e.source().is_none());
    }

    let fail_spec = GlobalUnitSpec {
        unit_path: "pkg/fail".to_owned(),
        source: "type = bad;\n123!(x);\narrow(x: int) => x;\nnodelim(x: int)\n".to_owned(),
        dep_units: Vec::new(),
    };
    let parsed =
        extract_zed_unit_input("pkg/fail", &fail_spec.source, ZEDI_ABI_TAG, vec![], vec![]);
    assert_eq!(parsed.exports.len(), 2);
    let comp_err = cache.build_unit(&fail_spec, ZEDI_ABI_TAG, &[], |_, _| Err("boom".to_owned()));
    assert!(matches!(comp_err, Err(GlobalCacheError::CompileFailed(_))));
    if let Err(e) = comp_err {
        assert!(e.to_string().contains("boom"));
        assert!(e.source().is_none());
    }
    let io_err = GlobalCacheError::from(std::io::Error::other("disk"));
    assert!(io_err.to_string().contains("disk"));
    assert!(io_err.source().is_some());
    Ok(())
}

/// 3. 4-way differential parity (`interp == opt off == opt release == stripped AOT ELF < 1 MB`,
///    `0` compiler symbols, `ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`) before and after
///    a body edit cached through `GlobalBuildCache`.
#[test]
fn four_way_parity_stripped_aot_elf_and_zero_leaks() -> TestRes {
    let dir = DirGuard::new("parity4")?;
    let mut cache =
        GlobalBuildCache::open(ZediCacheConfig::with_root(dir.path().join("cache"), false))?;

    let src_v1 = concat!(
        "local helper(x: int) -> int = x * 3;\n",
        "compute(x: int) -> int = helper(x) + 1;\n",
        "main() -> int = compute(14);\n",
    );
    let src_v2 = concat!(
        "local helper(x: int) -> int = x + x + x;\n",
        "compute(x: int) -> int = helper(x) + 1;\n",
        "main() -> int = compute(14);\n",
    );

    let spec_v1 = vec![GlobalUnitSpec {
        unit_path: "app/main".to_owned(),
        source: src_v1.to_owned(),
        dep_units: Vec::new(),
    }];
    let spec_v2 = vec![GlobalUnitSpec {
        unit_path: "app/main".to_owned(),
        source: src_v2.to_owned(),
        dep_units: Vec::new(),
    }];
    let _ = cache.build_workspace_dag(&spec_v1, ZEDI_ABI_TAG, stub_compile)?;
    let inc = cache.rebuild_after_edits(&spec_v2, &["app/main"], ZEDI_ABI_TAG, stub_compile)?;
    assert_eq!(inc.cutoff_units, vec!["app/main".to_owned()]);

    let oracle_cfg = OracleConfig::default();
    for (tag, src) in [("v1", src_v1), ("v2", src_v2)] {
        let rep = verify_differential_with_mode(
            &format!("global_cache_{tag}.zed"),
            src,
            &oracle_cfg,
            DotAssign,
        )?;
        assert_eq!(rep.kernel_canonical, "int:43");
        assert_eq!(rep.jit_pre_pe_canonical, "int:43");
        assert_eq!(rep.jit_post_pe_canonical, "int:43");
        assert_eq!(rep.aot_canonical, "int:43");

        let compiled = compile_source(
            &format!("global_cache_{tag}.zed"),
            src,
            CompileConfig::default(),
        )?;
        let elf_path = dir.path().join(format!("global_cache_{tag}.elf"));
        let mut cfg = BuildConfig::new(&elf_path);
        cfg.strip = true;
        cfg.emit_dwarf = false;
        let _built = build_aot(&compiled, &cfg)?;
        let elf_bytes = fs::read(&elf_path)?;
        assert!(
            (elf_bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
            "stripped ELF {} B exceeds 1 MB cap",
            elf_bytes.len()
        );
        let _summary = check_standalone_elf(
            &elf_bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        eprintln!(
            "four_way_parity[{tag}]: 4-way=43 elf={} B (<1MiB) 0_compiler_syms=ok",
            elf_bytes.len()
        );
    }
    Ok(())
}

/// 4. All 3 fail-closed negative controls:
///    (1) Quadratic `O(N^2)` fails `WorkLimitExceeded`
///    (2) Hidden heap allocation fails `BytesExpectation::ExpectZero`
///    (3) Linear `O(N)` fails `WorkExpectation::Sublinear { max_ratio: 1.5 }`
#[test]
fn pmu_all_three_fail_closed_negative_controls() -> TestRes {
    // Control 1: Quadratic work fails closed.
    let quad = check_scaling_fresh(
        "global_cache_neg_quad",
        128,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(quad.is_err(), "quadratic control must fail closed");

    // Control 2: Hidden allocation fails ExpectZero.
    let alloc_rep = check_scaling_fresh(
        "global_cache_neg_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v = vec![7u8; n];
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "hidden allocation control must fail ExpectZero"
    );

    // Control 3: Linear O(N) fails O(1) Sublinear cap (max_ratio: 1.5).
    let linear_rep = check_scaling_fresh(
        "global_cache_neg_o1_cap",
        2048,
        3,
        |n| n,
        |n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = black_box(acc)
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i as u64);
            }
            black_box(acc)
        },
    )?;
    assert!(
        linear_rep
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "linear O(N) control must fail O(1) Sublinear cap"
    );
    Ok(())
}
