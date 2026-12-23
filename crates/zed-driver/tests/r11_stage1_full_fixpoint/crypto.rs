//! Pure-Rust FIPS 180-4 SHA-256, BLAKE3, RAII temp dirs, optimization profiles,
//! `StageArtifact`, and hermetic `env -i SOURCE_DATE_EPOCH=0 PATH=...` command building.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_hash::Hasher;

/// Shared error result alias for R11 harness helpers and tests.
pub type TestResult<T> = Result<T, Box<dyn Error>>;

/// Minimal deterministic `PATH` used when a stage binary invokes system linkers.
pub const HERMETIC_MINIMAL_PATH: &str = "/usr/bin:/bin";

/// Fully isolated `PATH` used when a stage binary must not invoke ambient host tools.
pub const HERMETIC_ISOLATED_PATH: &str = "/nonexistent";

/// FIPS 180-4 SHA-256 initial hash state `H^(0)`.
const SHA256_IV: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

/// FIPS 180-4 SHA-256 round constants `K_0..K_63`.
const SHA256_K: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// RAII temporary directory canonicalized on creation and removed on drop.
pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    /// Creates a fresh unique temporary directory tagged with `tag`.
    pub fn new(tag: &str) -> TestResult<Self> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r11_full_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    /// Returns the canonicalized path of this temporary directory.
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Optimization profile distinguishing the primary release build from the DDC `--opt-level=0` path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptProfile {
    /// Standard release optimization pipeline (`--opt release`).
    Release,
    /// Unoptimized Diverse Double-Compiling path (`--opt-level=0` / `--opt off`).
    OptLevel0,
}

impl OptProfile {
    /// Returns a concise stable label for logs and diagnostics.
    pub const fn label(self) -> &'static str {
        match self {
            Self::Release => "release",
            Self::OptLevel0 => "opt-level-0",
        }
    }
}

/// Computes a pure-Rust FIPS 180-4 lowercase 64-hex SHA-256 digest of `data`.
pub fn sha256_bytes(data: &[u8]) -> String {
    let mut state = SHA256_IV;
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let (blocks, rem) = data.as_chunks::<64>();
    for chunk in blocks {
        compress_sha256_block(&mut state, chunk);
    }
    let mut tail = [0u8; 128];
    tail[..rem.len()].copy_from_slice(rem);
    tail[rem.len()] = 0x80;
    let total_tail = if rem.len() + 9 <= 64 { 64 } else { 128 };
    tail[total_tail - 8..total_tail].copy_from_slice(&bit_len.to_be_bytes());
    for block in tail[..total_tail].as_chunks::<64>().0 {
        compress_sha256_block(&mut state, block);
    }
    let mut out = String::with_capacity(64);
    for word in state {
        let _ = write!(out, "{word:08x}");
    }
    out
}

fn compress_sha256_block(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for (idx, chunk) in block.as_chunks::<4>().0.iter().enumerate() {
        w[idx] = u32::from_be_bytes(*chunk);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(SHA256_K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    for (slot, delta) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *slot = slot.wrapping_add(delta);
    }
}

/// Computes the pure-Rust SHA-256 hex digest of the file at `path`.
pub fn sha256_file(path: &Path) -> TestResult<String> {
    let bytes = fs::read(path)?;
    Ok(sha256_bytes(&bytes))
}

/// Computes a domain-separated BLAKE3-256 lowercase hex digest of `data`.
pub fn blake3_hex(domain: &str, data: &[u8]) -> String {
    let mut h = Hasher::with_domain(domain);
    h.write_bytes(data);
    h.finish().to_hex()
}

/// Returns `true` iff `hex` is a canonical 64-character lowercase SHA-256 hex string.
pub fn is_valid_sha256_hex(hex: &str) -> bool {
    hex.len() == 64
        && hex
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Returns a deterministic copy of `bytes` with bit 0 flipped at `offset` (for negative controls).
pub fn mutate_byte_copy(bytes: &[u8], offset: usize) -> Vec<u8> {
    let mut mutated = bytes.to_vec();
    if let Some(slot) = mutated.get_mut(offset) {
        *slot ^= 0x01;
    }
    mutated
}

/// Hermetic subprocess environment specification (`env -i SOURCE_DATE_EPOCH=0 PATH=...`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HermeticEnvSpec {
    /// Sanitized absolute `PATH` value (`HERMETIC_MINIMAL_PATH` or `HERMETIC_ISOLATED_PATH`).
    pub path: String,
    /// `SOURCE_DATE_EPOCH` value (must equal `0`).
    pub source_date_epoch: u64,
    /// Deterministic worker count propagated via `ZED_COMPILE_JOBS` and `ZED_CODEGEN_THREADS`.
    pub jobs: usize,
    /// Locale pinned to `"C"`.
    pub lc_all: String,
    /// Timezone pinned to `"UTC"`.
    pub tz: String,
}

impl HermeticEnvSpec {
    /// Creates a hermetic spec with minimal system `PATH` (`/usr/bin:/bin`) for compiler builds.
    pub fn for_build(jobs: usize) -> Self {
        Self {
            path: HERMETIC_MINIMAL_PATH.to_owned(),
            source_date_epoch: 0,
            jobs,
            lc_all: "C".to_owned(),
            tz: "UTC".to_owned(),
        }
    }

    /// Creates a strictly isolated spec (`PATH=/nonexistent`) for pure stage invocations.
    pub fn isolated(jobs: usize) -> Self {
        Self {
            path: HERMETIC_ISOLATED_PATH.to_owned(),
            source_date_epoch: 0,
            jobs,
            lc_all: "C".to_owned(),
            tz: "UTC".to_owned(),
        }
    }

    /// Validates that this specification satisfies strict Phase D hermetic invariants.
    pub fn validate(&self) -> Result<(), String> {
        if self.source_date_epoch != 0 {
            return Err(format!(
                "hermetic env requires SOURCE_DATE_EPOCH=0, got {}",
                self.source_date_epoch
            ));
        }
        if self.jobs == 0 {
            return Err("hermetic env requires jobs >= 1".to_owned());
        }
        if self.lc_all != "C" || self.tz != "UTC" {
            return Err(format!(
                "hermetic env requires LC_ALL=C and TZ=UTC, got {} / {}",
                self.lc_all, self.tz
            ));
        }
        if self.path.trim().is_empty() {
            return Err("hermetic env requires non-empty sanitized PATH".to_owned());
        }
        for entry in self.path.split(':') {
            if !entry.starts_with('/') || entry.contains("..") {
                return Err(format!("non-absolute or relative PATH entry `{entry}`"));
            }
            if entry.contains(".cargo") || entry.contains(".rustup") {
                return Err(format!("ambient toolchain PATH entry `{entry}` disallowed"));
            }
        }
        Ok(())
    }

    /// Builds a `std::process::Command` configured as `env -i SOURCE_DATE_EPOCH=0 PATH=...`.
    pub fn build_command(
        &self,
        program: &Path,
        cwd: &Path,
        args: &[String],
    ) -> Result<Command, String> {
        self.validate()?;
        let jobs_str = self.jobs.to_string();
        let mut cmd = Command::new(program);
        cmd.current_dir(cwd)
            .env_clear()
            .env("SOURCE_DATE_EPOCH", self.source_date_epoch.to_string())
            .env("PATH", &self.path)
            .env("LC_ALL", &self.lc_all)
            .env("TZ", &self.tz)
            .env("ZED_COMPILE_JOBS", &jobs_str)
            .env("ZED_CODEGEN_THREADS", &jobs_str)
            .args(args);
        Ok(cmd)
    }
}

/// Cryptographic digest and provenance record for one compiled stage binary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageArtifact {
    /// Logical stage identifier (e.g., `"stage1_full"`, `"stage2_full"`, `"stage3_full"`).
    pub stage_name: String,
    /// Independent build workspace directory used to emit this artifact.
    pub workdir: PathBuf,
    /// Output binary path on disk.
    pub bin_path: PathBuf,
    /// Canonical lowercase 64-hex FIPS 180-4 SHA-256 digest of the emitted binary.
    pub bin_sha256: String,
    /// Domain-separated BLAKE3-256 digest of the emitted binary.
    pub bin_blake3: String,
    /// Emitted binary size in bytes.
    pub byte_size: usize,
    /// Optimization profile used to build this stage (or its genesis compiler).
    pub opt_profile: OptProfile,
}

impl StageArtifact {
    /// Builds a `StageArtifact` by reading and hashing `bin_path` on disk.
    pub fn from_file(
        stage_name: impl Into<String>,
        workdir: PathBuf,
        bin_path: PathBuf,
        opt_profile: OptProfile,
    ) -> TestResult<Self> {
        let bytes = fs::read(&bin_path)?;
        Ok(Self::from_bytes(
            stage_name,
            workdir,
            bin_path,
            &bytes,
            opt_profile,
        ))
    }

    /// Builds a `StageArtifact` directly from an in-memory byte slice.
    pub fn from_bytes(
        stage_name: impl Into<String>,
        workdir: PathBuf,
        bin_path: PathBuf,
        bytes: &[u8],
        opt_profile: OptProfile,
    ) -> Self {
        Self {
            stage_name: stage_name.into(),
            workdir,
            bin_path,
            bin_sha256: sha256_bytes(bytes),
            bin_blake3: blake3_hex("r11_full_stage_bin", bytes),
            byte_size: bytes.len(),
            opt_profile,
        }
    }
}
