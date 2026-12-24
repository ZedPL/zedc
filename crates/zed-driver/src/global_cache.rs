//! Global content-addressed LRU-capped build cache (`$ZED_CACHE_DIR`) and
//! `.zedi` interface-hash early-cutoff orchestrator (`DOCS/TODO §10.2`).
//!
//! Layers workspace-level DAG caching, Zed source public-interface extraction,
//! crash-safe atomic publication, fail-closed tamper eviction, and `O(1)` warm-hit
//! early cutoff on top of [`crate::zedi_cache`] and [`crate::zedi_codec`].

use std::error::Error;
use std::fmt;
use std::io;
use std::path::PathBuf;

use zed_hash::{Digest, Domain, FxHashMap, FxHashSet, Hasher};

use crate::zedi_cache::{
    ZediCacheConfig, ZediCacheLookup, ZediDiskCache, ZediMissReason, ZediWorkspaceCutoff,
    compute_zedi_cache_key,
};
use crate::zedi_codec::{
    ZediDepDigest, ZediExportItem, ZediSummary, ZediUnitInput, build_zedi_summary,
    interface_cutoff_unchanged,
};

/// Errors produced by [`GlobalBuildCache`] operations.
#[derive(Debug)]
pub enum GlobalCacheError {
    /// Underlying filesystem or atomic-rename I/O failure.
    Io(io::Error),
    /// A unit declared a dependency that was not built earlier in topological order.
    UnknownDependency {
        /// Unit declaring the missing dependency.
        unit: String,
        /// Missing dependency unit path.
        dependency: String,
    },
    /// User-provided compilation callback failed for a cold unit.
    CompileFailed(String),
}

impl fmt::Display for GlobalCacheError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(err) => write!(f, "global cache I/O error: {err}"),
            Self::UnknownDependency { unit, dependency } => {
                write!(f, "unit '{unit}' depends on unknown unit '{dependency}'")
            }
            Self::CompileFailed(msg) => write!(f, "cold unit compilation failed: {msg}"),
        }
    }
}

impl Error for GlobalCacheError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Io(err) => Some(err),
            Self::UnknownDependency { .. } | Self::CompileFailed(_) => None,
        }
    }
}

impl From<io::Error> for GlobalCacheError {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}

/// Cumulative counters and live occupancy stats for [`GlobalBuildCache`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GlobalCacheMetrics {
    /// Verified warm-cache hits served without recompiling.
    pub warm_hits: u64,
    /// Cold builds that invoked the compiler callback and published a `.zedi` frame.
    pub cold_builds: u64,
    /// Edited units whose unchanged `interface_hash` cut off downstream rebuilds.
    pub cutoff_skips: u64,
    /// Corrupt or tampered `.zedi` entries rejected fail-closed and evicted.
    pub tamper_evictions: u64,
    /// Entries evicted by bounded-LRU capacity enforcement.
    pub evicted_entries: u64,
    /// Total bytes reclaimed by bounded-LRU capacity enforcement.
    pub evicted_bytes: u64,
    /// Lookups bypassed because `no_cache` was enabled.
    pub bypasses: u64,
    /// Live entries currently retained in the bounded-LRU store.
    pub entry_count: usize,
    /// Total on-disk bytes currently retained in the bounded-LRU store.
    pub total_bytes: u64,
}

/// Declarative unit specification supplied to [`GlobalBuildCache`] DAG builds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlobalUnitSpec {
    /// Canonical unit path (e.g. `"pkg/math"`).
    pub unit_path: String,
    /// Full Zed source text for this unit.
    pub source: String,
    /// Direct upstream dependency unit paths.
    pub dep_units: Vec<String>,
}

/// Structured outcome returned by workspace DAG build and incremental rebuild passes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GlobalBuildOutcome {
    /// Verified [`ZediSummary`] for every unit built or hit in this pass.
    pub summaries: FxHashMap<String, ZediSummary>,
    /// Units served directly from the global cache without recompilation.
    pub warm_hit_units: Vec<String>,
    /// Units that ran the cold compilation callback in this pass.
    pub recompiled_units: Vec<String>,
    /// Edited units whose unchanged `interface_hash` stopped downstream invalidation.
    pub cutoff_units: Vec<String>,
    /// Downstream units invalidated because an upstream `interface_hash` changed.
    pub invalidated_dependents: Vec<String>,
    /// Snapshot of cumulative cache metrics after this pass.
    pub metrics: GlobalCacheMetrics,
}

/// Computes the deterministic BLAKE3 source digest for a unit's source text.
pub fn digest_unit_source(source: &str) -> Digest {
    let mut hasher = Hasher::new(Domain::Source);
    hasher.write_str(source);
    hasher.finish()
}

/// Extracts public exported signatures from Zed source text into a [`ZediUnitInput`].
///
/// Editing a function body (`= ...` or `{ ... }`) or `local` helper preserves every
/// extracted [`ZediExportItem`], keeping `interface_hash` bit-identical for early cutoff.
pub fn extract_zed_unit_input(
    unit_path: &str,
    source: &str,
    abi_tag: &str,
    deps: Vec<ZediDepDigest>,
    s0_payload: Vec<u8>,
) -> ZediUnitInput {
    let mut exports = Vec::new();
    for raw_line in source.lines() {
        if raw_line.starts_with(' ') || raw_line.starts_with('\t') {
            continue;
        }
        let line = raw_line.trim();
        if line.is_empty()
            || line.starts_with("//")
            || line.starts_with("import ")
            || line.starts_with("local ")
        {
            continue;
        }
        if let Some(item) = parse_public_export_line(line) {
            exports.push(item);
        }
    }
    ZediUnitInput {
        unit_path: unit_path.to_owned(),
        abi_tag: abi_tag.to_owned(),
        exports,
        private_body: source.to_owned(),
        deps,
        s0_payload,
    }
}

fn parse_public_export_line(line: &str) -> Option<ZediExportItem> {
    if let Some(rest) = line.strip_prefix("type ") {
        let head = rest.split(';').next()?.trim();
        let (name_part, rhs) = head.split_once('=')?;
        let name = name_part.trim();
        if name.is_empty() {
            return None;
        }
        return Some(ZediExportItem {
            name: format!("type:{name}"),
            signature: rhs.trim().to_owned(),
            effects: Vec::new(),
            caps: Vec::new(),
        });
    }
    let open = line.find('(')?;
    let name = line[..open].trim();
    if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return None;
    }
    let after_open = &line[open..];
    let sig_end = find_signature_end(after_open);
    let sig = after_open[..sig_end].trim();
    Some(ZediExportItem {
        name: name.to_owned(),
        signature: sig.to_owned(),
        effects: Vec::new(),
        caps: Vec::new(),
    })
}

fn find_signature_end(after_open: &str) -> usize {
    let mut depth = 0u32;
    let bytes = after_open.as_bytes();
    for (idx, &b) in bytes.iter().enumerate() {
        match b {
            b'(' => depth = depth.saturating_add(1),
            b')' => depth = depth.saturating_sub(1),
            b'{' | b';' if depth == 0 => return idx,
            b'=' if depth == 0 && bytes.get(idx + 1) != Some(&b'>') => return idx,
            _ => {}
        }
    }
    after_open.len()
}

/// Global content-addressed bounded-LRU build cache with `.zedi` interface-hash cutoff.
#[derive(Debug)]
pub struct GlobalBuildCache {
    disk: ZediDiskCache,
    cutoff: ZediWorkspaceCutoff,
    metrics: GlobalCacheMetrics,
    key_index: FxHashSet<Digest>,
}

impl GlobalBuildCache {
    /// Opens or initializes a global build cache using an explicit [`ZediCacheConfig`].
    pub fn open(config: ZediCacheConfig) -> Result<Self, GlobalCacheError> {
        let disk = ZediDiskCache::open(config)?;
        let st = disk.stats();
        let metrics = GlobalCacheMetrics {
            entry_count: st.entry_count,
            total_bytes: st.total_bytes,
            ..GlobalCacheMetrics::default()
        };
        Ok(Self {
            disk,
            cutoff: ZediWorkspaceCutoff::new(),
            metrics,
            key_index: FxHashSet::default(),
        })
    }

    /// Opens the global build cache resolved from `$ZED_CACHE_DIR` / `XDG_CACHE_HOME`.
    pub fn open_from_env(no_cache: bool) -> Result<Self, GlobalCacheError> {
        Self::open(ZediCacheConfig::from_env(no_cache))
    }

    /// Returns the active cache configuration.
    pub fn config(&self) -> &ZediCacheConfig {
        self.disk.config()
    }

    /// Returns a snapshot of cumulative metrics and live occupancy.
    pub fn metrics(&self) -> GlobalCacheMetrics {
        let st = self.disk.stats();
        GlobalCacheMetrics {
            entry_count: st.entry_count,
            total_bytes: st.total_bytes,
            ..self.metrics
        }
    }

    /// Returns the on-disk `.zedi` file path for `key`.
    pub fn path_for(&self, key: Digest) -> PathBuf {
        self.disk.path_for(key)
    }

    /// Returns the cached [`ZediSummary`] currently registered in the cutoff tracker.
    pub fn registered_summary(&self, unit_path: &str) -> Option<&ZediSummary> {
        self.cutoff.summary(unit_path)
    }

    /// Zero-allocation `O(1)` warm-cache index probe for a content-addressed key.
    pub fn probe_warm_index(&self, key: &Digest) -> bool {
        !self.disk.config().no_cache && self.key_index.contains(key)
    }

    /// Verifies and loads a cached `.zedi` entry, tracking hits and fail-closed tamper evictions.
    pub fn get_verified(&mut self, key: Digest) -> ZediCacheLookup {
        let lookup = self.disk.get(key);
        match &lookup {
            ZediCacheLookup::Hit(_) => {
                self.metrics.warm_hits = self.metrics.warm_hits.saturating_add(1);
                self.key_index.insert(key);
            }
            ZediCacheLookup::Miss(ZediMissReason::Bypassed) => {
                self.metrics.bypasses = self.metrics.bypasses.saturating_add(1);
            }
            ZediCacheLookup::Miss(ZediMissReason::Corrupt(_)) => {
                self.metrics.tamper_evictions = self.metrics.tamper_evictions.saturating_add(1);
                self.key_index.remove(&key);
            }
            ZediCacheLookup::Miss(ZediMissReason::IoError) => {
                self.key_index.remove(&key);
            }
            ZediCacheLookup::Miss(ZediMissReason::NotFound) => {}
        }
        lookup
    }

    fn build_unit_raw<F>(
        &mut self,
        spec: &GlobalUnitSpec,
        abi_tag: &str,
        deps: &[ZediDepDigest],
        compile_fn: F,
    ) -> Result<(ZediSummary, bool), GlobalCacheError>
    where
        F: FnOnce(&GlobalUnitSpec, &[ZediDepDigest]) -> Result<Vec<u8>, String>,
    {
        let src_digest = digest_unit_source(&spec.source);
        let key = compute_zedi_cache_key(&spec.unit_path, abi_tag, src_digest, deps);
        if let ZediCacheLookup::Hit(summary) = self.get_verified(key) {
            return Ok((summary, true));
        }

        let payload = compile_fn(spec, deps).map_err(GlobalCacheError::CompileFailed)?;
        let input = extract_zed_unit_input(
            &spec.unit_path,
            &spec.source,
            abi_tag,
            deps.to_vec(),
            payload,
        );
        let summary = build_zedi_summary(&input);
        let st = self.disk.put(key, &summary)?;
        self.metrics.cold_builds = self.metrics.cold_builds.saturating_add(1);
        self.metrics.evicted_entries = self
            .metrics
            .evicted_entries
            .saturating_add(st.evicted_entries as u64);
        self.metrics.evicted_bytes = self.metrics.evicted_bytes.saturating_add(st.evicted_bytes);
        if !self.disk.config().no_cache && st.entry_count > 0 {
            self.key_index.insert(key);
        }
        Ok((summary, false))
    }

    /// Builds or fetches one unit from the global cache, returning `(summary, was_warm_hit)`.
    pub fn build_unit<F>(
        &mut self,
        spec: &GlobalUnitSpec,
        abi_tag: &str,
        deps: &[ZediDepDigest],
        compile_fn: F,
    ) -> Result<(ZediSummary, bool), GlobalCacheError>
    where
        F: FnOnce(&GlobalUnitSpec, &[ZediDepDigest]) -> Result<Vec<u8>, String>,
    {
        let (summary, was_hit) = self.build_unit_raw(spec, abi_tag, deps, compile_fn)?;
        self.cutoff.register_unit(summary.clone());
        Ok((summary, was_hit))
    }

    /// Builds a topologically ordered workspace DAG through the global content-addressed cache.
    pub fn build_workspace_dag<F>(
        &mut self,
        specs: &[GlobalUnitSpec],
        abi_tag: &str,
        mut compile_fn: F,
    ) -> Result<GlobalBuildOutcome, GlobalCacheError>
    where
        F: FnMut(&GlobalUnitSpec, &[ZediDepDigest]) -> Result<Vec<u8>, String>,
    {
        let mut outcome = GlobalBuildOutcome::default();
        for spec in specs {
            let deps = resolve_dep_digests(spec, &outcome.summaries, &self.cutoff)?;
            let (summary, was_hit) = self.build_unit(spec, abi_tag, &deps, &mut compile_fn)?;
            if was_hit {
                outcome.warm_hit_units.push(spec.unit_path.clone());
            } else {
                outcome.recompiled_units.push(spec.unit_path.clone());
            }
            outcome.summaries.insert(spec.unit_path.clone(), summary);
        }
        outcome.metrics = self.metrics();
        Ok(outcome)
    }

    /// Applies edited units and enforces `.zedi` interface-hash early cutoff across the DAG.
    ///
    /// When an edited unit preserves its `interface_hash` (e.g. a function-body edit),
    /// downstream modules are skipped (`0` downstream recompilations) and stay at `O(1)`
    /// warm-cache hits. When `interface_hash` changes, only transitive dependents rebuild.
    pub fn rebuild_after_edits<F>(
        &mut self,
        all_specs: &[GlobalUnitSpec],
        edited_units: &[&str],
        abi_tag: &str,
        mut compile_fn: F,
    ) -> Result<GlobalBuildOutcome, GlobalCacheError>
    where
        F: FnMut(&GlobalUnitSpec, &[ZediDepDigest]) -> Result<Vec<u8>, String>,
    {
        let edited_set: FxHashSet<&str> = edited_units.iter().copied().collect();
        let mut outcome = GlobalBuildOutcome::default();
        let mut edited_inputs = Vec::new();

        for spec in all_specs {
            if !edited_set.contains(spec.unit_path.as_str()) {
                continue;
            }
            let prev = self.cutoff.summary(&spec.unit_path).cloned();
            let deps = resolve_dep_digests(spec, &outcome.summaries, &self.cutoff)?;
            let (summary, was_hit) = self.build_unit_raw(spec, abi_tag, &deps, &mut compile_fn)?;
            record_unit_hit(&mut outcome, &spec.unit_path, was_hit);
            if prev
                .as_ref()
                .is_some_and(|p| interface_cutoff_unchanged(p, &summary))
            {
                self.cutoff.register_unit(summary.clone());
                outcome.cutoff_units.push(spec.unit_path.clone());
                self.metrics.cutoff_skips = self.metrics.cutoff_skips.saturating_add(1);
            } else {
                edited_inputs.push(extract_zed_unit_input(
                    &spec.unit_path,
                    &spec.source,
                    abi_tag,
                    deps,
                    summary.s0_payload.clone(),
                ));
            }
            outcome.summaries.insert(spec.unit_path.clone(), summary);
        }

        if !edited_inputs.is_empty() {
            let plan = self.cutoff.apply_edits(&edited_inputs);
            let inv_set: FxHashSet<&str> = plan
                .invalidated_dependents
                .iter()
                .map(String::as_str)
                .collect();
            for spec in all_specs {
                if !inv_set.contains(spec.unit_path.as_str()) {
                    continue;
                }
                let deps = resolve_dep_digests(spec, &outcome.summaries, &self.cutoff)?;
                let (summary, was_hit) = self.build_unit(spec, abi_tag, &deps, &mut compile_fn)?;
                record_unit_hit(&mut outcome, &spec.unit_path, was_hit);
                outcome.summaries.insert(spec.unit_path.clone(), summary);
            }
            outcome.invalidated_dependents = plan.invalidated_dependents;
        }

        outcome.metrics = self.metrics();
        Ok(outcome)
    }
}

fn record_unit_hit(outcome: &mut GlobalBuildOutcome, unit_path: &str, was_hit: bool) {
    if was_hit {
        outcome.warm_hit_units.push(unit_path.to_owned());
    } else {
        outcome.recompiled_units.push(unit_path.to_owned());
    }
}

fn resolve_dep_digests(
    spec: &GlobalUnitSpec,
    built: &FxHashMap<String, ZediSummary>,
    cutoff: &ZediWorkspaceCutoff,
) -> Result<Vec<ZediDepDigest>, GlobalCacheError> {
    let mut deps = Vec::with_capacity(spec.dep_units.len());
    for dep_name in &spec.dep_units {
        let iface = built
            .get(dep_name)
            .or_else(|| cutoff.summary(dep_name))
            .map(|s| s.interface_hash)
            .ok_or_else(|| GlobalCacheError::UnknownDependency {
                unit: spec.unit_path.clone(),
                dependency: dep_name.clone(),
            })?;
        deps.push(ZediDepDigest {
            unit: dep_name.clone(),
            interface_hash: iface,
        });
    }
    Ok(deps)
}
