//! Shared staging, PRNG, JIT execution (`ZED_RT_ASSERT_UNIQUE=1`, `live=0`, `poison=0`),
//! and 4-way stripped ELF `< 1 MB` differential parity harness for Wave 46.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Deterministic SplitMix64 PRNG for adversarial test generation.
#[derive(Clone, Debug)]
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn range_i64(&mut self, lo: i64, hi_inclusive: i64) -> i64 {
        let span = (hi_inclusive as i128 - lo as i128 + 1) as u64;
        lo.wrapping_add((self.next_u64() % span) as i64)
    }
}

/// Deterministic signed-safe polynomial rolling hash matching our pure-Zed digest helper.
pub const HASH_MOD: i64 = 2_147_483_647;
pub const HASH_MUL: i64 = 131_542_391;

pub fn hash_step(acc: i64, val: i64) -> i64 {
    let v = val.rem_euclid(HASH_MOD);
    ((acc as i128 * HASH_MUL as i128 + v as i128 + 17) % HASH_MOD as i128) as i64
}

pub fn hash_bytes(mut acc: i64, bytes: &[u8]) -> i64 {
    acc = hash_step(acc, bytes.len() as i64);
    for &b in bytes {
        acc = hash_step(acc, b as i64);
    }
    acc
}

/// Shared Zed snippet implementing the exact same `hash_step` / `hash_bytes` digest.
pub const ZED_HASH_HELPERS: &str = r#"
h_step(acc: int, val: int) -> int {
  m = 2147483647;
  r = val mod m;
  v = if r < 0 then r + m else r;
  (acc * 131542391 + v + 17) mod m
}

h_bytes(acc: int, bs: [int]) -> int = loop i {
  initial .h = h_step(acc, bs.len);
  while i < bs.len;
  b = bs[i];
  h' = h_step(h, b);
}.h;
"#;

/// RAII temporary directory guard.
pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_wave46_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn repo_root() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(manifest)
}

/// Copies a `zed/backend/<subpath>` directory into a temp dir, writes `_wave46_driver.zed`,
/// and links the workspace into a single pure-Zed source string.
pub fn link_backend_dir(
    backend_subpath: &str,
    tag: &str,
    driver_src: &str,
) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let src_dir = repo_root().join("zed/backend").join(backend_subpath);
    for entry in fs::read_dir(&src_dir)? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    if !tmp.path().join("zed.manifest").exists() {
        fs::write(
            tmp.path().join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
    }
    let entry_path = tmp.path().join("_wave46_driver.zed");
    fs::write(&entry_path, driver_src)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

/// Compiles a staged backend driver to Post-PE JIT and resolves requested function symbols.
pub fn compile_backend_jit(
    backend_subpath: &str,
    tag: &str,
    driver_src: &str,
    fns: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let linked = link_backend_dir(backend_subpath, tag, driver_src)?;
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() || unit.diagnostics.warning_count() != 0 {
        return Err(format!(
            "[{tag}] compile diagnostics:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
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
    let mut syms = Vec::with_capacity(fns.len());
    for name in fns {
        syms.push(
            unit.interner
                .get(name)
                .ok_or_else(|| format!("[{tag}] missing fn `{name}`"))?,
        );
    }
    Ok((jit, syms))
}

/// Executes a JIT function returning `int` under `ZED_RT_ASSERT_UNIQUE=1` poisoned heap,
/// asserting `unique_poison_trips() == 0` and `live_objects() == 0`.
pub fn call_jit_i64_clean(
    tag: &str,
    jit: &JitModule,
    sym: SymId,
    args: &[&OwnedWord],
) -> Result<i64, Box<dyn Error>> {
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let out = jit.call_by_name_owned(sym, &mut rt, args)?;
    let val = out
        .as_ref(&rt.heap)?
        .as_word()
        .as_int()
        .ok_or_else(|| format!("[{tag}] expected int return"))?;
    rt.heap.release(out)?;
    if rt.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "[{tag}] ZED_RT_ASSERT_UNIQUE poison tripped {} times",
            rt.heap.unique_poison_trips()
        )
        .into());
    }
    if rt.heap.live_objects() != 0 {
        return Err(format!(
            "[{tag}] heap leak: live_objects() == {}",
            rt.heap.live_objects()
        )
        .into());
    }
    Ok(val)
}

/// Verifies 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`),
/// `< 1 MB` stripped ELF, `0` compiler symbols, `0` debug bytes, `0` RPATHs, `poison == 0`, `live == 0`.
pub fn verify_four_way_backend(
    backend_subpath: &str,
    tag: &str,
    driver_src: &str,
    expected: i64,
) -> Result<u64, Box<dyn Error>> {
    let linked = link_backend_dir(backend_subpath, tag, driver_src)?;
    let oracle_cfg = OracleConfig {
        middle_end: MiddleEndLevel::Release,
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = verify_differential_with_mode(tag, &linked, &oracle_cfg, DotAssign)
        .map_err(|e| format!("[{tag}] verify_differential_with_mode: {e}"))?;
    let want = format!("int:{expected}");
    if rep.kernel_canonical != want
        || rep.kernel_canonical != rep.jit_pre_pe_canonical
        || rep.kernel_canonical != rep.jit_post_pe_canonical
        || rep.kernel_canonical != rep.aot_canonical
    {
        return Err(format!(
            "[{tag}] 4-way mismatch: want={want} kernel={} pre={} post={} aot={}",
            rep.kernel_canonical,
            rep.jit_pre_pe_canonical,
            rep.jit_post_pe_canonical,
            rep.aot_canonical
        )
        .into());
    }
    if rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!("[{tag}] stripped AOT ELF {} B >= 1 MB", rep.aot_size_bytes).into());
    }

    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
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
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let got = call_jit_i64_clean(tag, &jit, main_sym, &[])?;
    if got != expected {
        return Err(format!("[{tag}] poisoned JIT got {got}, want {expected}").into());
    }

    let tmp = TempDirGuard::new(&format!("{tag}_elf"))?;
    let out_bin = tmp.path().join(tag);
    let mut build_cfg = BuildConfig::new(&out_bin);
    build_cfg.strip = true;
    build_cfg.opt_level = OptLevel::Speed;
    build_cfg.enable_proof_opts = true;
    let built = build_aot(&unit, &build_cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    if audit.debug_bytes != 0 {
        return Err(format!("[{tag}] stripped ELF debug_bytes == {}", audit.debug_bytes).into());
    }
    if !extract_elf_rpaths(&elf_bytes)?.is_empty() {
        return Err(format!("[{tag}] stripped ELF retained RPATH").into());
    }
    let run = Command::new(&built.binary.path).output()?;
    if !run.status.success() || String::from_utf8(run.stdout)?.trim() != want {
        return Err(format!("[{tag}] AOT execution mismatch").into());
    }
    Ok(audit.total_bytes)
}
