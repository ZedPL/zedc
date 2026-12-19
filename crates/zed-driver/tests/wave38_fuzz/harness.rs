//! End-to-end Wave 38 differential harness verifying:
//! 1. 0-drift canonical formatting (`format_source_verified_with_mode`),
//! 2. `.zedi` interface-hash cutoff & bounded-LRU `$ZED_CACHE_DIR` invariants,
//! 3. `IncrementalWorkspaceSession` (`DirtyConeEngine`) cutoff & zero-leak teardown,
//! 4. Cold-build == Warm-incremental-build bit-identical ZIR, JIT, and stripped AOT ELF
//!    (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `0` debug bytes, `0` RPATHs, `ZED_RT_ASSERT_UNIQUE=1`,
//!    `unique_poison_trips() == 0`, `live_objects() == 0`).

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompiledUnit, DiagFormat, IncrementalSessionConfig, IncrementalUnitInput,
    IncrementalWorkspaceSession, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, ZEDI_ABI_TAG, ZediCacheConfig, ZediCacheLookup, ZediDepDigest,
    ZediDiskCache, ZediMissReason, ZediUnitInput, ZediWorkspaceCutoff, build_aot,
    build_zedi_summary, compile_workspace_file, compute_zedi_cache_key,
    format_source_verified_with_mode, verify_unit_differential,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_zir::encode_binary;

use super::prng::{CachePerturbation, DiamondFuzzCase, UnitSpec};

pub type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary metrics for one verified diamond mutation case.
#[derive(Clone, Debug)]
pub struct CaseOutcome {
    pub aot_size_bytes: u64,
    pub zir_bytes_len: usize,
    pub deep_elf_audited: bool,
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_w38_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn digest_str(s: &str) -> Digest {
    let mut h = Hasher::new(Domain::Source);
    h.write_str(s);
    h.finish()
}

fn write_workspace_files(root: &Path, units: &[UnitSpec]) -> Result<PathBuf, Box<dyn Error>> {
    fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    for u in units {
        let path = root.join(&u.rel_path);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&path, &u.source)?;
    }
    Ok(root.join("main.zed"))
}

fn to_zedi_input(u: &UnitSpec, iface_map: &BTreeMap<String, Digest>) -> ZediUnitInput {
    let deps = u
        .deps
        .iter()
        .map(|d| ZediDepDigest {
            unit: d.clone(),
            interface_hash: iface_map.get(d).copied().unwrap_or(Digest::ZERO),
        })
        .collect();
    ZediUnitInput {
        unit_path: u.name.clone(),
        abi_tag: ZEDI_ABI_TAG.to_owned(),
        exports: u.zedi_exports.clone(),
        private_body: u.zedi_private_body.clone(),
        deps,
        s0_payload: u.source.as_bytes().to_vec(),
    }
}

fn verify_fmt_zero_drift(tag: &str, units: &[UnitSpec]) -> TestRes {
    for u in units {
        let fmt = format_source_verified_with_mode(&u.rel_path, &u.source, SyntaxMode::DotAssign)?;
        if fmt.changed {
            return Err(format!("[{tag}:{}] fmt drift:\n{}", u.name, fmt.formatted).into());
        }
    }
    Ok(())
}

fn verify_zedi_cutoff_and_cache(case: &DiamondFuzzCase) -> TestRes {
    let (mut ws, mut iface_map, mut keys) =
        (ZediWorkspaceCutoff::new(), BTreeMap::new(), BTreeMap::new());
    let cache_guard = TempDirGuard::new(&format!("{}_cache", case.tag))?;
    let is_no_cache = case.cache_perturbation == CachePerturbation::NoCacheBypass;
    let cache_root = if is_no_cache {
        cache_guard.0.join("unused_nocache")
    } else {
        cache_guard.0.clone()
    };
    let mut cfg = ZediCacheConfig::with_root(cache_root.clone(), is_no_cache);
    if case.cache_perturbation == CachePerturbation::TightLruEvict {
        cfg.max_entries = 2;
    }
    let mut cache = ZediDiskCache::open(cfg)?;

    for u in &case.initial_units {
        let inp = to_zedi_input(u, &iface_map);
        let sum = build_zedi_summary(&inp);
        let key = compute_zedi_cache_key(&u.name, ZEDI_ABI_TAG, digest_str(&u.source), &inp.deps);
        cache.put(key, &sum)?;
        iface_map.insert(u.name.clone(), sum.interface_hash);
        keys.insert(u.name.clone(), key);
        ws.register_unit(sum);
    }

    match case.cache_perturbation {
        CachePerturbation::WarmNormal => {
            for (name, key) in &keys {
                if !matches!(cache.get(*key), ZediCacheLookup::Hit(_)) {
                    return Err(format!("[{}] missing warm .zedi hit for {name}", case.tag).into());
                }
            }
        }
        CachePerturbation::TightLruEvict => {
            if cache.stats().entry_count > 2 {
                return Err(format!("[{}] LRU cap > 2", case.tag).into());
            }
        }
        CachePerturbation::CorruptOnDisk => {
            let key = keys[&case.edited_unit_names[0]];
            fs::write(
                cache.path_for(key),
                b"ZEDI\x01\x00\x00\x00corrupt-wave38-frame-payload-0123456789",
            )?;
            let res = cache.get(key);
            if !matches!(res, ZediCacheLookup::Miss(ZediMissReason::Corrupt(_))) {
                return Err(format!("[{}] expected Miss(Corrupt), got {res:?}", case.tag).into());
            }
            if cache.path_for(key).exists() {
                return Err(format!("[{}] corrupt .zedi not evicted", case.tag).into());
            }
        }
        CachePerturbation::NoCacheBypass => {
            let first_key = *keys.values().next().ok_or("empty keys")?;
            if cache.get(first_key) != ZediCacheLookup::Miss(ZediMissReason::Bypassed)
                || cache_root.exists()
            {
                return Err(format!("[{}] --no-cache bypass failed", case.tag).into());
            }
        }
    }

    let edited_inputs: Vec<ZediUnitInput> = case
        .mutated_units
        .iter()
        .filter(|u| case.edited_unit_names.contains(&u.name))
        .map(|u| to_zedi_input(u, &iface_map))
        .collect();
    let plan = ws.apply_edits(&edited_inputs);

    if case.cutoff_expect.expect_zedi_cutoff != !plan.cutoff_units.is_empty() {
        return Err(format!(
            "[{}] ZediWorkspaceCutoff mismatch: cutoff={:?}",
            case.tag, plan.cutoff_units
        )
        .into());
    }
    if plan.invalidated_dependents != case.cutoff_expect.expected_zedi_invalidated {
        return Err(format!(
            "[{}] invalidated mismatch: got {:?}, want {:?}",
            case.tag, plan.invalidated_dependents, case.cutoff_expect.expected_zedi_invalidated
        )
        .into());
    }
    for protected in &case.cutoff_expect.never_invalidated {
        if plan.invalidated_dependents.contains(protected) {
            return Err(format!("[{}] protected `{protected}` invalidated", case.tag).into());
        }
    }
    for inp in &edited_inputs {
        let sum = build_zedi_summary(inp);
        let key = compute_zedi_cache_key(&inp.unit_path, ZEDI_ABI_TAG, sum.body_hash, &inp.deps);
        cache.put(key, &sum)?;
        if !is_no_cache && !matches!(cache.get(key), ZediCacheLookup::Hit(_)) {
            return Err(format!("[{}] post-rebuild miss: {}", case.tag, inp.unit_path).into());
        }
    }
    Ok(())
}

fn verify_incremental_session(case: &DiamondFuzzCase) -> TestRes {
    let init_inputs: Vec<IncrementalUnitInput> = case
        .initial_units
        .iter()
        .map(|u| IncrementalUnitInput {
            name: u.name.clone(),
            source: u.source.clone(),
            deps: u.deps.clone(),
        })
        .collect();
    let cfg = IncrementalSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        cutoff: case.cutoff_expect.granularity,
        ..IncrementalSessionConfig::default()
    };
    let (mut session, init_sum) = IncrementalWorkspaceSession::from_units(init_inputs, cfg)?;
    if !session.verify_rank_consistency() || init_sum.total_syntax_errors != 0 {
        return Err(format!("[{}] initial session invalid", case.tag).into());
    }

    let edit_pairs: Vec<(&str, &str)> = case
        .mutated_units
        .iter()
        .filter(|u| case.edited_unit_names.contains(&u.name))
        .map(|u| (u.name.as_str(), u.source.as_str()))
        .collect();
    let wave = session.apply_edits(&edit_pairs)?;
    if wave.total_syntax_errors != 0 {
        return Err(format!("[{}] post-edit syntax errors", case.tag).into());
    }
    if case.cutoff_expect.expect_session_cutoff && wave.cutoff_units.is_empty() {
        return Err(format!(
            "[{}] missing session cutoff under {:?}",
            case.tag, case.cutoff_expect.granularity
        )
        .into());
    }
    for protected in &case.cutoff_expect.never_invalidated {
        if wave.evaluated_units.contains(protected) {
            return Err(format!(
                "[{}] protected `{protected}` evaluated: {:?}",
                case.tag, wave.evaluated_units
            )
            .into());
        }
    }
    if session.close()? == 0 {
        return Err(format!("[{}] session.close() released 0 cached words", case.tag).into());
    }
    Ok(())
}

fn run_poisoned_jit(tag: &str, unit: &CompiledUnit) -> Result<String, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut rt)?;
    let canonical = {
        let wref = out.as_ref(&rt.heap)?;
        format_word_canonical(&rt, wref)
    };
    rt.heap.release(out)?;
    if rt.heap.unique_poison_trips() != 0 {
        return Err(format!("[{tag}] unique_poison_trips != 0").into());
    }
    if rt.heap.live_objects() != 0 {
        return Err(format!("[{tag}] live_objects() == {}", rt.heap.live_objects()).into());
    }
    Ok(canonical)
}

fn audit_stripped_elf_deep(tag: &str, unit: &CompiledUnit) -> TestRes {
    let guard = TempDirGuard::new(&format!("{tag}_elf"))?;
    let elf_path = guard.0.join(tag);
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.strip = true;
    build_cfg.opt_level = OptLevel::Speed;
    build_cfg.enable_proof_opts = true;
    let _ = build_aot(unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    if audit.total_bytes >= MAX_STANDALONE_AOT_BYTES
        || audit.debug_bytes != 0
        || !extract_elf_rpaths(&elf_bytes)?.is_empty()
    {
        return Err(format!("[{tag}] stripped ELF audit failed").into());
    }
    Ok(())
}

/// Executes full Wave 38 differential verification on one diamond mutation case.
pub fn verify_diamond_case(case: &DiamondFuzzCase) -> Result<CaseOutcome, Box<dyn Error>> {
    let _cat = case.category;
    assert!(!_cat.is_empty());
    verify_fmt_zero_drift(&case.tag, &case.initial_units)?;
    verify_fmt_zero_drift(&case.tag, &case.mutated_units)?;
    verify_zedi_cutoff_and_cache(case)?;
    verify_incremental_session(case)?;

    let warm_dir = TempDirGuard::new(&format!("{}_warm", case.tag))?;
    let warm_entry = write_workspace_files(&warm_dir.0, &case.initial_units)?;
    let init_ws = compile_workspace_file(&warm_entry, PackageConfig::default())?;
    if init_ws.has_errors() || init_ws.diagnostics.warning_count() != 0 {
        return Err(format!(
            "[{}] init diag:\n{}",
            case.tag,
            init_ws.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let _ = write_workspace_files(&warm_dir.0, &case.mutated_units)?;
    let mut warm_ws = compile_workspace_file(&warm_entry, PackageConfig::default())?;
    if warm_ws.has_errors() || warm_ws.diagnostics.warning_count() != 0 {
        return Err(format!(
            "[{}] warm diag:\n{}",
            case.tag,
            warm_ws.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }

    let cold_dir = TempDirGuard::new(&format!("{}_cold", case.tag))?;
    let cold_entry = write_workspace_files(&cold_dir.0, &case.mutated_units)?;
    let cold_ws = compile_workspace_file(&cold_entry, PackageConfig::default())?;
    if cold_ws.has_errors() || cold_ws.diagnostics.warning_count() != 0 {
        return Err(format!(
            "[{}] cold diag:\n{}",
            case.tag,
            cold_ws.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    if warm_ws.linked_source != cold_ws.linked_source {
        return Err(format!("[{}] warm vs cold linked_source diverged", case.tag).into());
    }
    let warm_unit = warm_ws.compiled.as_mut().ok_or("missing warm unit")?;
    let cold_unit = cold_ws.compiled.as_ref().ok_or("missing cold unit")?;
    let warm_res = warm_unit.residual().ok_or("missing warm ZIR")?;
    let cold_res = cold_unit.residual().ok_or("missing cold ZIR")?;
    let warm_zir = encode_binary(&warm_res.residual_module, &warm_unit.interner)?;
    let cold_zir = encode_binary(&cold_res.residual_module, &cold_unit.interner)?;
    if warm_zir != cold_zir {
        return Err(format!("[{}] warm vs cold ZIR binary diverged", case.tag).into());
    }

    let oracle_cfg = OracleConfig {
        middle_end: MiddleEndLevel::Release,
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = verify_unit_differential(&case.tag, warm_unit, &oracle_cfg)?;
    if rep.kernel_canonical != rep.jit_pre_pe_canonical
        || rep.kernel_canonical != rep.jit_post_pe_canonical
        || rep.kernel_canonical != rep.aot_canonical
        || rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES
    {
        return Err(format!("[{}] 4-way parity or ELF size failed", case.tag).into());
    }

    let warm_jit = run_poisoned_jit(&format!("{}_warm", case.tag), warm_unit)?;
    let cold_jit = run_poisoned_jit(&format!("{}_cold", case.tag), cold_unit)?;
    if warm_jit != cold_jit || warm_jit != rep.aot_canonical {
        return Err(format!("[{}] cold/warm JIT vs AOT mismatch", case.tag).into());
    }
    if case.audit_elf_deep {
        audit_stripped_elf_deep(&case.tag, warm_unit)?;
        audit_stripped_elf_deep(&format!("{}_cold", case.tag), cold_unit)?;
    }
    Ok(CaseOutcome {
        aot_size_bytes: rep.aot_size_bytes,
        zir_bytes_len: warm_zir.len(),
        deep_elf_audited: case.audit_elf_deep,
    })
}

/// Runs a batch of diamond mutation cases and logs compact verification telemetry.
pub fn verify_batch(
    batch_name: &str,
    cases: &[DiamondFuzzCase],
) -> Result<Vec<CaseOutcome>, Box<dyn Error>> {
    let mut outcomes = Vec::with_capacity(cases.len());
    let (mut max_elf, mut deep_count, mut total_zir_bytes) = (0u64, 0usize, 0usize);
    for case in cases {
        let out = verify_diamond_case(case)?;
        max_elf = max_elf.max(out.aot_size_bytes);
        total_zir_bytes += out.zir_bytes_len;
        if out.deep_elf_audited {
            deep_count += 1;
        }
        outcomes.push(out);
    }
    eprintln!(
        "[wave38-diff] {batch_name}: {}/{} PASS | zir_bytes={} | \
         max_elf={} B (< 1 MB) | deep_elf_audits={} | poison=0 | live=0",
        outcomes.len(),
        cases.len(),
        total_zir_bytes,
        max_elf,
        deep_count
    );
    Ok(outcomes)
}
