//! Deterministic SplitMix64 PRNG and diamond import graph case descriptors
//! for Wave 38 incremental `.zedi` export-hash cutoff fuzzing.

use zed_driver::{CutoffGranularity, ZediExportItem};

/// Deterministic SplitMix64 PRNG for reproducible 120-program generation.
#[derive(Clone, Debug)]
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
    /// Initializes a PRNG from an explicit 64-bit seed.
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Advances SplitMix64 and returns the next 64-bit word.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Returns a uniform integer in `[lo, hi]` inclusive.
    pub fn range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        debug_assert!(lo <= hi);
        let span = (hi - lo) as u64 + 1;
        lo + (self.next_u64() % span) as i64
    }
}

/// One `.zed` module in a multi-unit diamond workspace.
#[derive(Clone, Debug)]
pub struct UnitSpec {
    /// Canonical dotted unit name (e.g. `"base"`, `"left"`, `"mid.right"`, `"main"`).
    pub name: String,
    /// Relative path inside the temporary package (e.g. `"base.zed"`, `"mid/right.zed"`).
    pub rel_path: String,
    /// Direct upstream unit names imported by this unit.
    pub deps: Vec<String>,
    /// Canonical `.zed` source text.
    pub source: String,
    /// Structured `.zedi` export descriptors for `ZediWorkspaceCutoff`.
    pub zedi_exports: Vec<ZediExportItem>,
    /// Private implementation body string for `ZediUnitInput`.
    pub zedi_private_body: String,
}

/// Expected cutoff behavior after applying mutations to the diamond DAG.
#[derive(Clone, Debug)]
pub struct CutoffExpectation {
    /// Granularity used by `IncrementalWorkspaceSession`.
    pub granularity: CutoffGranularity,
    /// Whether `ZediWorkspaceCutoff` must cut off with zero invalidated dependents.
    pub expect_zedi_cutoff: bool,
    /// Exact sorted list of downstream dependents `ZediWorkspaceCutoff` must invalidate.
    pub expected_zedi_invalidated: Vec<String>,
    /// Units that must NEVER be invalidated or re-evaluated on this mutation.
    pub never_invalidated: Vec<String>,
    /// Whether `IncrementalWorkspaceSession` must record at least one early cutoff.
    pub expect_session_cutoff: bool,
}

/// Optional adversarial disk-cache perturbation injected between cold and warm runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CachePerturbation {
    /// Normal warm cache hit path.
    WarmNormal,
    /// Tight bounded-LRU cap forcing eviction before warm lookup.
    TightLruEvict,
    /// Corrupt on-disk `.zedi` bytes to test fail-closed `Miss(Corrupt(_))` recovery.
    CorruptOnDisk,
    /// `--no-cache` bypass verifying identical outputs with zero disk writes.
    NoCacheBypass,
}

/// One end-to-end adversarial diamond mutation test case.
#[derive(Clone, Debug)]
pub struct DiamondFuzzCase {
    /// Unique deterministic tag (e.g. `"w38_cat1_00"`).
    pub tag: String,
    /// Category label for structured reporting.
    pub category: &'static str,
    /// Initial workspace units (must include `"main"` as entry unit).
    pub initial_units: Vec<UnitSpec>,
    /// Post-mutation workspace units (full updated snapshot).
    pub mutated_units: Vec<UnitSpec>,
    /// Names of units edited between `initial_units` and `mutated_units`.
    pub edited_unit_names: Vec<String>,
    /// Expected cutoff and invalidation invariants.
    pub cutoff_expect: CutoffExpectation,
    /// Disk cache stress perturbation.
    pub cache_perturbation: CachePerturbation,
    /// Whether to run deep stripped AOT ELF section/symbol/RPATH audit.
    pub audit_elf_deep: bool,
}

/// Helper to construct a pure [`ZediExportItem`] with empty effects and capabilities.
pub fn pure_export(name: &str, signature: &str) -> ZediExportItem {
    ZediExportItem {
        name: name.to_owned(),
        signature: signature.to_owned(),
        effects: vec!["pure".to_owned()],
        caps: Vec::new(),
    }
}
