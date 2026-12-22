//! Deterministic-parallelism regression test proving that `ZED_COMPILE_JOBS=1`
//! and `ZED_COMPILE_JOBS=4` produce bit-for-bit identical ZIR alpha-hashes,
//! relocatable ELF `.o` object bytes (with DWARF5), and linked standalone ELF
//! executables across the full multi-unit release compilation pipeline.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf};
use zed_driver::{
    AotOutputMode, BuildConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    PackageConfig, compile_workspace_for_build, emit_aot_object, link_aot_object,
};
use zed_zir::{alpha_hash_module, alpha_hash_module_with_funcs};

type TestRes = Result<(), Box<dyn Error>>;

const CHILD_ENTRY_ENV: &str = "ZED_PAR_DET_TEST_ENTRY";
const CHILD_OUT_ENV: &str = "ZED_PAR_DET_TEST_OUT";
const CHILD_EXPECT_JOBS_ENV: &str = "ZED_PAR_DET_EXPECT_JOBS";
const MODULE_COUNT: usize = 6;
const FUNCS_PER_MODULE: usize = 8;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn unique_temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "zed_par_det_{tag}_{}_{}_{seq}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn generate_worker_module(mod_idx: usize) -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "struct Bucket{mod_idx} {{ total: int, tag: Utf8String }}"
    );
    let _ = writeln!(
        s,
        "spin_{mod_idx}(n: int, acc: int) -> int = \
         if n <= 0 then acc else spin_{mod_idx}(n - 1, acc + (n * {} + {}));",
        mod_idx + 3,
        mod_idx + 1
    );
    for f_idx in 0..FUNCS_PER_MODULE {
        let k = mod_idx * FUNCS_PER_MODULE + f_idx + 1;
        let _ = writeln!(
            s,
            "work_{mod_idx}_{f_idx}(x: int, seed: int) -> int {{\n\
             \x20\x20a = spin_{mod_idx}(4 + (x mod 3), seed + {k});\n\
             \x20\x20b = Bucket{mod_idx}(total: a + x * {k}, tag: if (a + {k}) mod 2 == 0 then \"even_{k}\" else \"odd_{k}\");\n\
             \x20\x20xs = [x + {k}, b.total, a - {k}, if x > {k} then b.total + 5 else b.total - 3];\n\
             \x20\x20t = if b.tag == \"even_{k}\" then xs[0] + xs[1] + xs.len else xs[2] + xs[3] + xs.len;\n\
             \x20\x20if t mod 3 == 0 then t + b.total else if t mod 3 == 1 then t * 2 - a else t + a + {k}\n\
             }}"
        );
    }
    s
}

fn write_multi_unit_workspace(ws_dir: &Path) -> Result<PathBuf, Box<dyn Error>> {
    fs::create_dir_all(ws_dir)?;
    fs::write(
        ws_dir.join("zed.manifest"),
        "version = \"0.1.0\";\ngrants = \"main: stdio;\";\n",
    )?;
    let mut main_src = String::new();
    for m in 0..MODULE_COUNT {
        let mod_name = format!("mod_{m}");
        fs::write(
            ws_dir.join(format!("{mod_name}.zed")),
            generate_worker_module(m),
        )?;
        let names: Vec<String> = (0..FUNCS_PER_MODULE)
            .map(|f| format!("work_{m}_{f}"))
            .collect();
        let _ = writeln!(main_src, "import {mod_name}.{{{}}};", names.join(", "));
    }
    main_src.push_str(
        "aggregate(n: int) -> int {\n\
         \x20\x20s0 = 0;\n",
    );
    let mut prev = "s0".to_owned();
    let mut step = 0usize;
    for m in 0..MODULE_COUNT {
        for f in 0..FUNCS_PER_MODULE {
            step += 1;
            let next = format!("s{step}");
            let _ = writeln!(
                main_src,
                "  {next} = {prev} + work_{m}_{f}(n + {step}, {prev} mod 97);"
            );
            prev = next;
        }
    }
    let _ = writeln!(main_src, "  {prev}\n}}");
    main_src.push_str(
        "main(m: MainArgs) -> int {\n\
         \x20\x20res = aggregate(m.args.len + 7);\n\
         \x20\x20m.stdout <- if res > 0 then \"ok_pos\\n\" else \"ok_nonpos\\n\";\n\
         \x20\x20res mod 127\n\
         }\n",
    );
    let entry = ws_dir.join("main.zed");
    fs::write(&entry, main_src)?;
    Ok(entry)
}

fn run_child_compile(entry: &Path, out_dir: &Path, jobs: usize) -> TestRes {
    fs::create_dir_all(out_dir)?;
    let exe = std::env::current_exe()?;
    let output = Command::new(exe)
        .args([
            "--exact",
            "parallel_determinism_child_worker",
            "--ignored",
            "--nocapture",
        ])
        .env("ZED_COMPILE_JOBS", jobs.to_string())
        .env("ZED_CODEGEN_THREADS", jobs.to_string())
        .env(CHILD_ENTRY_ENV, entry)
        .env(CHILD_OUT_ENV, out_dir)
        .env(CHILD_EXPECT_JOBS_ENV, jobs.to_string())
        .output()?;
    if !output.status.success() {
        return Err(format!(
            "child worker (jobs={jobs}) failed with {}:\nstdout:\n{}\nstderr:\n{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        )
        .into());
    }
    Ok(())
}

/// Child helper invoked with isolated `ZED_COMPILE_JOBS` env vars by
/// [`parallel_compile_jobs_1_vs_4_bit_identical_zir_obj_and_elf`].
#[test]
#[ignore = "invoked as an env-isolated child process by the parent determinism test"]
fn parallel_determinism_child_worker() -> TestRes {
    let entry = PathBuf::from(std::env::var_os(CHILD_ENTRY_ENV).ok_or("missing child entry env")?);
    let out_dir = PathBuf::from(std::env::var_os(CHILD_OUT_ENV).ok_or("missing child out env")?);
    let expect_jobs: usize = std::env::var(CHILD_EXPECT_JOBS_ENV)?.parse()?;
    assert_eq!(
        zed_ds::compile_jobs(),
        expect_jobs,
        "ZED_COMPILE_JOBS env must govern zed_ds::compile_jobs()"
    );

    let pkg_cfg = PackageConfig {
        middle_end: MiddleEndLevel::Release,
        ..PackageConfig::default()
    };
    let (cw, policy) = compile_workspace_for_build(&entry, pkg_cfg)?;
    if cw.has_errors() {
        return Err(format!("workspace compile errors: {:?}", cw.diagnostics).into());
    }
    let unit = cw.compiled.ok_or("missing compiled unit")?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }

    let pre_mod = &unit.elaborated().ok_or("missing elaborated")?.module;
    let res_mod = &unit.residual().ok_or("missing residual")?.residual_module;
    assert!(
        res_mod.funcs.len() >= 32,
        "expected >= 32 residual functions to exercise parallel workers, got {}",
        res_mod.funcs.len()
    );
    assert!(
        res_mod.regions.len() >= 64,
        "expected >= 64 residual regions to trigger parallel RC/verify/hash paths, got {}",
        res_mod.regions.len()
    );

    let pre_alpha = alpha_hash_module(pre_mod, &unit.interner)?;
    let (res_alpha, func_digests) = alpha_hash_module_with_funcs(res_mod, &unit.interner)?;

    let elf_path = out_dir.join("prog_elf");
    let mut bcfg = BuildConfig::new(&elf_path);
    bcfg.opt_level = OptLevel::Speed;
    bcfg.emit_dwarf = true;
    bcfg.strip = true;
    bcfg.port_caps = policy.port_caps;
    bcfg.output_mode = AotOutputMode::ExitCode;

    let obj = emit_aot_object(&unit, &bcfg)?;
    let built = link_aot_object(&obj, &bcfg)?;
    fs::write(out_dir.join("module.o"), &obj.bytes)?;

    let mut summary = String::new();
    let _ = writeln!(summary, "pre_alpha={pre_alpha}");
    let _ = writeln!(summary, "res_alpha={res_alpha}");
    let _ = writeln!(summary, "funcs={}", res_mod.funcs.len());
    let _ = writeln!(summary, "regions={}", res_mod.regions.len());
    let _ = writeln!(summary, "obj_len={}", obj.bytes.len());
    let _ = writeln!(summary, "elf_len={}", built.binary.size_bytes);
    let _ = writeln!(summary, "dwarf={:?}", obj.debug_summary);
    for (fid, digest) in func_digests.iter() {
        let _ = writeln!(summary, "fn_{}={digest}", fid.0);
    }
    fs::write(out_dir.join("digests.txt"), summary)?;
    Ok(())
}

/// Proves `ZED_COMPILE_JOBS=1` vs `ZED_COMPILE_JOBS=4` produce bit-for-bit
/// identical `PreSpecZir` / `ResidualZir` alpha-hashes, per-function alpha
/// digests, DWARF5 relocatable `.o` bytes, and stripped standalone ELF bytes.
#[test]
fn parallel_compile_jobs_1_vs_4_bit_identical_zir_obj_and_elf() -> TestRes {
    let base = unique_temp_dir("jobs1_vs_4")?;
    let ws_dir = base.join("ws");
    let out1 = base.join("jobs_1");
    let out4 = base.join("jobs_4");
    let entry = write_multi_unit_workspace(&ws_dir)?;

    let res = (|| -> TestRes {
        run_child_compile(&entry, &out1, 1)?;
        run_child_compile(&entry, &out4, 4)?;

        let digests1 = fs::read_to_string(out1.join("digests.txt"))?;
        let digests4 = fs::read_to_string(out4.join("digests.txt"))?;
        assert_eq!(
            digests1, digests4,
            "ZIR alpha-hashes / per-function digests / DWARF summaries diverged between jobs=1 and jobs=4"
        );

        let obj1 = fs::read(out1.join("module.o"))?;
        let obj4 = fs::read(out4.join("module.o"))?;
        assert!(!obj1.is_empty(), "emitted .o must be non-empty");
        assert_eq!(
            obj1,
            obj4,
            "relocatable ELF .o bytes diverged between ZED_COMPILE_JOBS=1 ({} B) and ZED_COMPILE_JOBS=4 ({} B)",
            obj1.len(),
            obj4.len()
        );

        let elf1 = fs::read(out1.join("prog_elf"))?;
        let elf4 = fs::read(out4.join("prog_elf"))?;
        assert!(!elf1.is_empty(), "linked ELF must be non-empty");
        assert_eq!(
            elf1,
            elf4,
            "standalone linked ELF bytes diverged between ZED_COMPILE_JOBS=1 ({} B) and ZED_COMPILE_JOBS=4 ({} B)",
            elf1.len(),
            elf4.len()
        );

        let audit = check_standalone_elf(
            &elf4,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert_eq!(audit.debug_bytes, 0, "stripped ELF must have 0 debug bytes");

        let run1 = Command::new(out1.join("prog_elf"))
            .args(["a", "b"])
            .output()?;
        let run4 = Command::new(out4.join("prog_elf"))
            .args(["a", "b"])
            .output()?;
        assert_eq!(run1.status.code(), run4.status.code());
        assert_eq!(run1.stdout, run4.stdout);
        assert!(
            String::from_utf8_lossy(&run4.stdout).starts_with("ok_"),
            "unexpected ELF stdout: {:?}",
            String::from_utf8_lossy(&run4.stdout)
        );
        Ok(())
    })();

    let _ = fs::remove_dir_all(&base);
    res
}
