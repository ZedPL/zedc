//! Cached native `zed/selfhost/stage1_driver` toolchain builder and x86-64 hardware executor.
//!
//! Builds the standalone native `stage1_driver` ELF, `rt_shim.o`, and `harness_main.o` once
//! per test binary via `OnceLock`, then compiles and runs each fuzz program hermetically
//! (`PATH=/nonexistent`) to compare bit-exact `i64` outputs against Stage0 (Rust).

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, check_standalone_elf, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, DiagFormat, MiddleEndLevel, PackageConfig, compile_workspace_file, emit_aot_object,
};
use zed_rt::PortCaps;

use super::prng::FuzzProgram;

static STAGE1_SEQ: AtomicU64 = AtomicU64::new(0);
static TOOLCHAIN: OnceLock<Result<Stage1Toolchain, String>> = OnceLock::new();

/// Shared pre-built Stage1 native compiler binary and precompiled C runtime objects.
pub struct Stage1Toolchain {
    _root_dir: PathBuf,
    pub stage1_exe: PathBuf,
    pub rt_shim_obj: PathBuf,
    pub harness_main_obj: PathBuf,
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = STAGE1_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_w22_s1_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn copy_tree(src: &Path, dst: &Path) -> Result<(), Box<dyn Error>> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let path = entry?.path();
        let target = dst.join(path.file_name().ok_or("missing file name")?);
        if path.is_dir() {
            copy_tree(&path, &target)?;
        } else {
            fs::copy(&path, &target)?;
        }
    }
    Ok(())
}

fn stage_stage1_workspace(dst: &Path) -> Result<(), Box<dyn Error>> {
    let root = repo_root();
    let selfhost = root.join("zed/selfhost");
    fs::copy(
        selfhost.join("stage1_driver/zed.manifest"),
        dst.join("zed.manifest"),
    )?;
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        copy_tree(&selfhost.join(pkg), &dst.join(pkg))?;
    }
    let _ = fs::remove_file(dst.join("stage1_driver/zed.manifest"));
    for entry in fs::read_dir(root.join("zed/backend/x64_full"))? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            let name = p.file_name().ok_or("missing file name")?;
            fs::copy(&p, dst.join(name))?;
        }
    }
    Ok(())
}

fn build_toolchain_inner() -> Result<Stage1Toolchain, Box<dyn Error>> {
    let root_dir = std::env::temp_dir().join("zed_w22_stage1_cache_v1");
    fs::create_dir_all(&root_dir)?;
    let stage1_exe = root_dir.join("stage1_driver_bin");
    let rt_shim_obj = root_dir.join("rt_shim.o");
    let harness_main_obj = root_dir.join("harness_main.o");

    if stage1_exe.is_file()
        && rt_shim_obj.is_file()
        && harness_main_obj.is_file()
        && fs::metadata(&stage1_exe).map(|m| m.len()).unwrap_or(0) > 100_000
    {
        return Ok(Stage1Toolchain {
            _root_dir: root_dir,
            stage1_exe,
            rt_shim_obj,
            harness_main_obj,
        });
    }

    let ws_dir = root_dir.join(format!("ws_{}", std::process::id()));
    let _ = fs::remove_dir_all(&ws_dir);
    fs::create_dir_all(&ws_dir)?;
    stage_stage1_workspace(&ws_dir)?;

    let entry = ws_dir.join("stage1_driver/main.zed");
    let pkg_cfg = PackageConfig {
        syntax_mode: DotAssign,
        middle_end: MiddleEndLevel::Off,
        ..PackageConfig::default()
    };
    let cw = compile_workspace_file(&entry, pkg_cfg)?;
    if cw.has_errors() || cw.diagnostics.warning_count() != 0 {
        let _ = fs::remove_dir_all(&ws_dir);
        return Err(format!(
            "stage1_driver/main.zed compile failed:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let unit = cw.require_compiled()?;

    let mut bcfg = BuildConfig::new(&stage1_exe);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    bcfg.opt_level = OptLevel::Fast;
    bcfg.enable_proof_opts = false;
    bcfg.stack_limit = 4096;
    bcfg.port_caps = PortCaps::stdio()
        .allow_read("/")?
        .allow_read(".")?
        .allow_write("/")?
        .allow_write(".")?;
    let obj = emit_aot_object(unit, &bcfg)?;
    let mut lcfg = LinkConfig::new(&stage1_exe);
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    let elf_bytes = fs::read(&linked.path)?;
    let summary = check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, None)?;
    if summary.debug_bytes != 0 || !extract_elf_rpaths(&elf_bytes)?.is_empty() {
        return Err("stage1_driver ELF retained debug bytes or RPATH".into());
    }

    let _ = fs::remove_dir_all(&ws_dir);
    let rt_shim_c = repo_root().join("zed/selfhost/stage1_driver/rt_shim.c");
    let cc_rt = Command::new("/usr/bin/cc")
        .args(["-O2", "-no-pie", "-fno-strict-aliasing", "-c"])
        .arg(&rt_shim_c)
        .args(["-o"])
        .arg(&rt_shim_obj)
        .output()?;
    if !cc_rt.status.success() {
        return Err(format!(
            "rt_shim.c compile failed: {}",
            String::from_utf8_lossy(&cc_rt.stderr)
        )
        .into());
    }

    let harness_c = root_dir.join("harness_main.c");
    fs::write(
        &harness_c,
        "#include <stdint.h>\n#include <stdio.h>\nextern int64_t zed_main(void);\nint main(void) { printf(\"%lld\\n\", (long long)zed_main()); return 0; }\n",
    )?;
    let cc_main = Command::new("/usr/bin/cc")
        .args(["-O2", "-no-pie", "-fno-strict-aliasing", "-c"])
        .arg(&harness_c)
        .args(["-o"])
        .arg(&harness_main_obj)
        .output()?;
    if !cc_main.status.success() {
        return Err(format!(
            "harness_main.c compile failed: {}",
            String::from_utf8_lossy(&cc_main.stderr)
        )
        .into());
    }

    eprintln!(
        "[wave22-stage1] built native stage1_driver ELF: {} B (0 compiler syms, 0 debug B)",
        linked.size_bytes
    );
    Ok(Stage1Toolchain {
        _root_dir: root_dir,
        stage1_exe,
        rt_shim_obj,
        harness_main_obj,
    })
}

/// Returns the lazily initialized Stage1 native compiler toolchain.
pub fn get_stage1_toolchain() -> Result<&'static Stage1Toolchain, Box<dyn Error>> {
    let res = TOOLCHAIN.get_or_init(|| build_toolchain_inner().map_err(|e| e.to_string()));
    match res {
        Ok(tc) => Ok(tc),
        Err(msg) => Err(msg.clone().into()),
    }
}

/// Compiles `prog` with native `stage1_driver emit-obj`, links with `rt_shim.o`, and executes
/// the resulting x86-64 ELF, returning the canonical `"int:<val>"` result string.
pub fn run_program_stage1(prog: &FuzzProgram) -> Result<String, Box<dyn Error>> {
    let tc = get_stage1_toolchain()?;
    let work = TempDirGuard::new(&prog.tag)?;
    let entry_path = if prog.extra_modules.is_empty() {
        let p = work.path().join("main.zed");
        fs::write(&p, &prog.source)?;
        p
    } else {
        fs::write(
            work.path().join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        for mf in &prog.extra_modules {
            let mp = work.path().join(&mf.rel_path);
            if let Some(parent) = mp.parent() {
                fs::create_dir_all(parent)?;
            }
            fs::write(&mp, &mf.source)?;
        }
        let p = work.path().join("main.zed");
        fs::write(&p, &prog.source)?;
        p
    };

    let obj_path = work.path().join("prog.o");
    let emit = Command::new(&tc.stage1_exe)
        .env_clear()
        .env("PATH", "/nonexistent")
        .arg("emit-obj")
        .arg(&entry_path)
        .arg(&obj_path)
        .output()?;
    if !emit.status.success() {
        return Err(format!(
            "[{}] stage1 emit-obj failed (status={:?}):\nstderr: {}\nsource:\n{}",
            prog.tag,
            emit.status.code(),
            String::from_utf8_lossy(&emit.stderr),
            prog.source
        )
        .into());
    }

    let exe_path = work.path().join("prog_s1");
    let link = Command::new("/usr/bin/cc")
        .args(["-no-pie"])
        .arg(&tc.harness_main_obj)
        .arg(&tc.rt_shim_obj)
        .arg(&obj_path)
        .args(["-o"])
        .arg(&exe_path)
        .output()?;
    if !link.status.success() {
        return Err(format!(
            "[{}] stage1 cc link failed:\n{}",
            prog.tag,
            String::from_utf8_lossy(&link.stderr)
        )
        .into());
    }

    let run = Command::new(&exe_path).output()?;
    if !run.status.success() {
        return Err(format!(
            "[{}] stage1 native execution failed (status={:?}): stderr={}",
            prog.tag,
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        )
        .into());
    }
    let val: i64 = String::from_utf8(run.stdout)?.trim().parse()?;
    Ok(format!("int:{val}"))
}

/// Runs `stage1_driver emit-obj` on an intentionally invalid source and asserts fail-closed rejection.
pub fn assert_stage1_rejects_invalid(
    tag: &str,
    bad_source: &str,
    expected_err_substr: &str,
) -> Result<(), Box<dyn Error>> {
    let tc = get_stage1_toolchain()?;
    let work = TempDirGuard::new(tag)?;
    let src_path = work.path().join("bad.zed");
    let obj_path = work.path().join("bad.o");
    fs::write(&src_path, bad_source)?;
    let out = Command::new(&tc.stage1_exe)
        .env_clear()
        .env("PATH", "/nonexistent")
        .arg("emit-obj")
        .arg(&src_path)
        .arg(&obj_path)
        .output()?;
    if out.status.success() {
        return Err(format!("[{tag}] stage1 unexpectedly accepted invalid program").into());
    }
    if obj_path.exists() {
        return Err(format!("[{tag}] stage1 wrote .o file on compilation error").into());
    }
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !stderr.contains(expected_err_substr) {
        return Err(
            format!("[{tag}] stage1 stderr `{stderr}` missing `{expected_err_substr}`").into(),
        );
    }
    Ok(())
}
