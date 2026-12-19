//! End-to-end self-certifying pure-Zed backend verification pipeline audit (`docs/TODO.md` §6.2):
//! connects `zed/backend/{x64_full,arm64_full,link}/` -> `zed/backend/mop_verify/selfcert_e2e.zed`
//! -> `zed/tooling/zed_cert_verify/`, verifying valid binaries (PASS), 15+11 adversarial tampered
//! binaries/certificates (fail-closed REJECT), 4-way `< 1 MB` stripped AOT ELF parity, zero
//! Perceus leaks / unique-poison trips, and Core-0 hardware-PMU `1x -> 8x` scaling + negative
//! controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_workspace_jit, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_selfcert_e2e_{tag}_{}_{seq}",
            std::process::id()
        ));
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
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(manifest)
}

fn dot_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

fn stage_pkg_entry(
    rel_dir: &str,
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    for entry in fs::read_dir(repo_root().join(rel_dir))? {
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
    let entry_path = tmp.path().join("_selfcert_driver.zed");
    fs::write(&entry_path, driver_src)?;
    Ok((tmp, entry_path))
}

fn stage_pkg_source(rel_dir: &str, tag: &str, driver_src: &str) -> Result<String, Box<dyn Error>> {
    let (_tmp, entry_path) = stage_pkg_entry(rel_dir, tag, driver_src)?;
    let ws = load_workspace_from_file(&entry_path, &dot_cfg())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn run_pkg_jit_canonical(
    rel_dir: &str,
    tag: &str,
    driver_src: &str,
) -> Result<String, Box<dyn Error>> {
    let (_tmp, entry_path) = stage_pkg_entry(rel_dir, tag, driver_src)?;
    let out = run_workspace_jit(&entry_path, dot_cfg(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] Perceus RC leak in JIT");
    Ok(out.canonical)
}

fn parse_int_array_canonical(tag: &str, canon: &str) -> Result<Vec<i64>, Box<dyn Error>> {
    let inner = canon
        .strip_prefix("array:[")
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("[{tag}] expected array:[...], got {canon}"))?;
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    inner
        .split(',')
        .map(|tok| {
            tok.trim()
                .strip_prefix("int:")
                .ok_or_else(|| format!("[{tag}] expected int:<n>, got {tok}"))?
                .parse::<i64>()
                .map_err(Into::into)
        })
        .collect()
}

fn fmt_int_array(vals: &[i64]) -> String {
    let body: Vec<String> = vals.iter().map(i64::to_string).collect();
    format!("[{}]", body.join(", "))
}

fn compile_unit_jit(
    tag: &str,
    linked: &str,
    cfg: CompileConfig,
    fns: &[&str],
) -> Result<(zed_driver::CompiledUnit, JitModule, Vec<zed_intern::SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, linked, cfg, DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut syms = Vec::with_capacity(fns.len());
    for name in fns {
        syms.push(
            unit.interner
                .get(name)
                .ok_or_else(|| format!("missing `{name}`"))?,
        );
    }
    Ok((unit, jit, syms))
}

fn verify_four_way_under_1mb(rel_dir: &str, tag: &str, driver_src: &str, expected: i64) -> TestRes {
    let linked = stage_pkg_source(rel_dir, tag, driver_src)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("[{tag}] verify_differential_with_mode: {e}"))?;
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let (unit, jit, syms) = compile_unit_jit(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        &["main"],
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(syms[0], &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "[{tag}] poison trip");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin = std::env::temp_dir().join(format!(
        "zed_selfcert_aot_{tag}_{}_{seq}",
        std::process::id()
    ));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    Ok(())
}

/// 1. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
///    < 1 MB`, `0` compiler symbols, `0` debug bytes, `live_objects() == 0`,
///    `unique_poison_trips() == 0`) over `selfcert_e2e_tests::sc_run_e2e_suite` (4 valid + 15
///    adversarial cases = 19 checks).
#[test]
fn audit_selfcert_01_four_way_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let driver =
        "import selfcert_e2e_tests.{sc_run_e2e_suite};\nmain() -> int = sc_run_e2e_suite();\n";
    verify_four_way_under_1mb("zed/backend/mop_verify", "selfcert_e2e_suite", driver, 19)
}

/// 2. Cross-package E2E wiring:
///    `zed/backend/link/elf64_link.zed` -> `zed/backend/mop_verify/selfcert_e2e.zed` ->
///    `zed/tooling/zed_cert_verify/verify_core.zed`, verifying BOTH valid `x86_64` & `aarch64`
///    certified ELF64 binaries (PASS) AND 11 adversarial tampered binaries/certs (fail-closed
///    REJECT).
#[test]
fn audit_selfcert_02_cross_package_handoff_to_zed_cert_verify() -> TestRes {
    let link_drv = r#"import elf64_link.{elf64_link};
import unit_image.{UI_SEC, ui_add_atom, ui_set_entry, unit_image_new};
main() -> [int] {
  img = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "_start", UI_SEC[#text], [72, 137, 248, 195], 16, 0), 0);
  elf64_link(img) else #linkError -> []
}
"#;
    let linked_elf = parse_int_array_canonical(
        "link_emit_x64",
        &run_pkg_jit_canonical("zed/backend/link", "link_emit_x64", link_drv)?,
    )?;
    assert!(linked_elf.len() >= 64 && linked_elf[0] == 127 && linked_elf[1] == 69);
    let extract_drv = format!(
        "import selfcert_e2e.{{sc_extract_elf_text}};\nmain() -> int = match sc_extract_elf_text({}) {{ #elfError -> -1, bs -> bs.len }};\n",
        fmt_int_array(&linked_elf)
    );
    assert_eq!(
        run_pkg_jit_canonical("zed/backend/mop_verify", "extract_linked", &extract_drv)?,
        "int:4"
    );

    let x64_elf = parse_int_array_canonical(
        "emit_x64_elf",
        &run_pkg_jit_canonical(
            "zed/backend/mop_verify",
            "emit_x64_elf",
            "import selfcert_e2e_tests.{sc_emit_valid_x64_elf};\nmain() -> [int] = sc_emit_valid_x64_elf(8);\n",
        )?,
    )?;
    let a64_elf = parse_int_array_canonical(
        "emit_a64_elf",
        &run_pkg_jit_canonical(
            "zed/backend/mop_verify",
            "emit_a64_elf",
            "import selfcert_e2e_tests.{sc_emit_valid_a64_elf};\nmain() -> [int] = sc_emit_valid_a64_elf(8);\n",
        )?,
    )?;
    assert!(x64_elf.len() > 256 && a64_elf.len() > 256);

    let zcv_drv = format!(
        r#"import cert_fixtures.{{flip_single_bit}};
import elf_reader.{{build_synthetic_elf64}};
import verify_core.{{VerifyOptions, verify_binary_and_cert}};
local slice_bytes(xs: [int], start: int, len: int) -> [int] = loop i {{
  initial .out: [int] = [];
  while i < len;
  out' = out.push(xs[start + i] else #outOfBounds -> 0);
}}.out;
main() -> int {{
  x64_elf = {x64_arr};
  a64_elf = {a64_arr};
  strict = VerifyOptions(strict_cryptosafe: true, require_kernels: 15);
  rx = verify_binary_and_cert(x64_elf, [], false, strict);
  ra = verify_binary_and_cert(a64_elf, [], false, strict);
  v1 = rx.ok && rx.status_code == "ok" && rx.isa_name == "x86_64" && rx.presburger_count == 8 && rx.mop_count == 12 && rx.rel_seg_count == 1;
  v2 = ra.ok && ra.status_code == "ok" && ra.isa_name == "aarch64" && ra.presburger_count == 8 && ra.mop_count == 12 && ra.rel_seg_count == 1;
  t1 = verify_binary_and_cert(flip_single_bit(x64_elf, 0, 0, []), [], false, strict).status_code == "elf_bad_magic";
  t2 = verify_binary_and_cert(slice_bytes(x64_elf, 0, 32), [], false, strict).status_code == "elf_truncated";
  t3 = verify_binary_and_cert(flip_single_bit(x64_elf, 64, 0, []), [], false, strict).status_code == "text_digest_mismatch";
  t4 = verify_binary_and_cert(flip_single_bit(a64_elf, 64, 0, []), [], false, strict).status_code == "text_digest_mismatch";
  cert_off = 64 + rx.text_len;
  t5 = verify_binary_and_cert(flip_single_bit(x64_elf, cert_off, 0, []), [], false, strict).status_code == "cert_bad_magic";
  t6 = verify_binary_and_cert(flip_single_bit(x64_elf, cert_off + 5, 0, []), [], false, strict).status_code == "cert_bad_version";
  t7 = verify_binary_and_cert(flip_single_bit(x64_elf, cert_off + 6, 0, []), [], false, strict).status_code == "cert_bad_isa";
  t8 = verify_binary_and_cert(x64_elf, [], false, VerifyOptions(strict_cryptosafe: true, require_kernels: 16)).status_code == "kernel_attestation_missing";
  no_cert_elf = build_synthetic_elf64([72, 137, 248, 195], []);
  t9 = verify_binary_and_cert(no_cert_elf, [], false, strict).status_code == "missing_certificate";
  t10 = verify_binary_and_cert(no_cert_elf, [90, 67, 69, 82, 84], true, strict).status_code == "cert_truncated";
  cert_len = x64_elf.len - cert_off - 27 - 256;
  raw_cert = slice_bytes(x64_elf, cert_off, cert_len);
  t11 = verify_binary_and_cert(x64_elf, raw_cert.push(0), true, strict).status_code == "cert_trailing_bytes";
  if !v1 {{ -1 }} else if !v2 {{ -2 }} else if !t1 {{ -3 }} else if !t2 {{ -4 }} else if !t3 {{ -5 }} else if !t4 {{ -6 }} else if !t5 {{ -7 }} else if !t6 {{ -8 }} else if !t7 {{ -9 }} else if !t8 {{ -10 }} else if !t9 {{ -11 }} else if !t10 {{ -12 }} else if !t11 {{ -13 }} else {{ 13 }}
}}
"#,
        x64_arr = fmt_int_array(&x64_elf),
        a64_arr = fmt_int_array(&a64_elf),
    );
    let zcv_res = run_pkg_jit_canonical("zed/tooling/zed_cert_verify", "zcv_handoff", &zcv_drv)?;
    assert_eq!(
        zcv_res, "int:13",
        "zed_cert_verify handoff failed: {zcv_res}"
    );
    Ok(())
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[audit_selfcert_e2e_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work {:.2}x > {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!("{} bytes {:.2}x > {:.1}x", rep.name, br, PREFERRED_RATIO).into());
    }
    Ok(())
}

fn run_selfcert_scaling(
    tag: &str,
    bench_name: &str,
    build_fn: &str,
    bench_fn: &str,
    small: usize,
) -> TestRes {
    let driver = format!(
        "import selfcert_e2e.{{SelfCertInput}};\nimport selfcert_e2e_tests.{{{build_fn}, {bench_fn}}};\nbuild_inp(n: int) -> SelfCertInput = {build_fn}(n);\nrun_bench(inp: SelfCertInput) -> int = {bench_fn}(inp);\nmain() -> int = run_bench(build_inp(4));\n"
    );
    let linked = stage_pkg_source("zed/backend/mop_verify", tag, &driver)?;
    let (_unit, jit, syms) = compile_unit_jit(
        tag,
        &linked,
        CompileConfig::default(),
        &["build_inp", "run_bench"],
    )?;
    let (build_sym, bench_sym) = (syms[0], syms[1]);
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let built: RefCell<Vec<OwnedWord>> = RefCell::new(Vec::new());
    let rep = check_scaling(
        bench_name,
        small,
        5,
        |n| {
            let mut c = ctx.borrow_mut();
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
            let inp = jit
                .call_by_name_owned(build_sym, &mut c, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let mut inputs = built.borrow_mut();
            let idx = inputs.len();
            inputs.push(inp);
            idx
        },
        |&idx| {
            let mut c = ctx.borrow_mut();
            let inputs = built.borrow();
            let out = jit
                .call_by_name_owned(bench_sym, &mut c, &[&inputs[idx]])
                .ok();
            let v = out
                .as_ref()
                .and_then(|w| w.as_ref(&c.heap).ok())
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            if let Some(w) = out {
                let _ = c.heap.release(w);
            }
            black_box(v);
        },
    )?;
    let mut c = ctx.borrow_mut();
    for w in built.into_inner() {
        c.heap.release(w)?;
    }
    assert_eq!(c.heap.live_objects(), 0, "[{tag}] leaked objects");
    assert_eq!(c.heap.unique_poison_trips(), 0, "[{tag}] poison trip");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

/// 3. Core-0 hardware-PMU `1x -> 8x` linear scaling (`16 -> 128` steps) for BOTH `x86_64` and
///    `aarch64` end-to-end self-certifying pipelines (`RetiredInstructions` & heap bytes `<= 9.0x`).
#[test]
fn audit_selfcert_03_pmu_x64_and_a64_1x_to_8x_scaling() -> TestRes {
    run_selfcert_scaling(
        "pmu_selfcert_x64",
        "selfcert_e2e_x64_16_to_128",
        "sc_valid_x64_input",
        "sc_bench_run_x64",
        16,
    )?;
    run_selfcert_scaling(
        "pmu_selfcert_a64",
        "selfcert_e2e_a64_16_to_128",
        "sc_valid_a64_input",
        "sc_bench_run_a64",
        16,
    )
}

/// 4. Fail-closed PMU negative controls proving `WorkExpectation::Linear`,
///    `BytesExpectation::ExpectZero`, and `BytesExpectation::MustAllocate` reject regressions.
#[test]
fn audit_selfcert_04_pmu_negative_controls() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = check_scaling(
        "neg_ctrl_missing_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let mut s: u64 = 0;
            for i in 0..n {
                s = s.wrapping_add(i as u64);
            }
            black_box(s);
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
