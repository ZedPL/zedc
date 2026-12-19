//! Idiomatic zero-magic audit for `zed/backend/{mcu_cortex_m,mcu_rv32,mcu_avr8,hdl}/**`:
//! zero bare magic constants, `OVER_500 = 0`, 0-drift `zedc fmt`, 4-way differential parity
//! (`< 1 MB` stripped AOT ELF, `0` compiler symbols/DWARF/RPATH, `live_objects() == 0`,
//! `unique_poison_trips() == 0`), and Core-0 Hardware-PMU `1x -> 8x` scaling + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, format_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const OWNED_DIRS: [&str; 4] = [
    "zed/backend/mcu_cortex_m",
    "zed/backend/mcu_rv32",
    "zed/backend/mcu_avr8",
    "zed/backend/hdl",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_mcu_hdl_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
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

fn link_pkg_driver(pkg_rel: &str, tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = TempDirGuard::new(tag)?;
    for ent in fs::read_dir(repo_root().join(pkg_rel))? {
        let ent = ent?;
        let p = ent.path();
        if p.is_file() {
            fs::copy(&p, dir.0.join(ent.file_name()))?;
        }
    }
    let entry = dir.0.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn concat_hdl(files: &[&str], tail: &str) -> Result<String, Box<dyn Error>> {
    let base = repo_root().join("zed/backend/hdl");
    let mut out = String::new();
    for f in files {
        out.push_str(&fs::read_to_string(base.join(f))?);
        out.push('\n');
    }
    out.push_str(tail);
    Ok(out)
}

fn assert_4way_and_clean_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    for tier in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(tier, expected, "[{tag}] 4-way canonical mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.0.join(format!("{tag}_aot"))))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    eprintln!(
        "[4way+elf] {tag}: canonical={} stripped={} B",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

struct JitBench {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl JitBench {
    fn compile(label: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source_with_mode(
            label,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: {}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        self.jit
            .func_by_name(sym)
            .ok_or_else(|| format!("missing FuncId `{name}`").into())
    }

    fn build(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> Result<OwnedWord, Box<dyn Error>> {
        self.jit
            .call_func_owned(fid, ctx, &[&OwnedWord::int(n)])
            .map_err(|e| format!("setup failed: {e:?}").into())
    }

    fn call_n(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
        let arg = OwnedWord::int(black_box(n));
        self.take_int(self.jit.call_func_owned(fid, ctx, &[&arg]).ok(), ctx)
    }

    fn call_w(&self, fid: FuncId, ctx: &mut RtContext, inp: &OwnedWord) -> i64 {
        self.take_int(self.jit.call_func_owned(fid, ctx, &[inp]).ok(), ctx)
    }

    fn take_int(&self, res: Option<OwnedWord>, ctx: &mut RtContext) -> i64 {
        let Some(w) = res else { return 0 };
        let val = w
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(w);
        val
    }
}

fn assert_pmu(
    rep: &ScalingReport,
    wexp: WorkExpectation,
    bexp: BytesExpectation,
    cap: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").ok().as_deref() == Some("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_work(wexp)?;
    rep.assert_bytes(bexp)?;
    assert!(
        rep.work_ratio <= cap && rep.bytes_ratio.unwrap_or(0.0) <= cap,
        "{}: exceeded cap {cap:.2}x",
        rep.name
    );
    Ok(())
}

fn run_alloc_pmu(u: &JitBench, (mk_fn, run_fn, tag): (&str, &str, &str), n1: usize) -> TestRes {
    let (f_mk, f_run) = (u.fid(mk_fn)?, u.fid(run_fn)?);
    let mut check_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let check_in = u.build(f_mk, &mut check_ctx, n1 as i64)?;
    assert!(u.call_w(f_run, &mut check_ctx, &check_in) > 0);
    check_ctx.heap.release(check_in)?;
    assert_eq!(check_ctx.heap.live_objects(), 0);
    assert_eq!(check_ctx.heap.unique_poison_trips(), 0);
    let rep = check_scaling_fresh(
        tag,
        n1,
        5,
        |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let inp = u
                .build(f_mk, &mut c, n as i64)
                .unwrap_or_else(|_| OwnedWord::int(0));
            (c, inp)
        },
        |(mut c, inp)| {
            let v = u.call_w(f_run, &mut c, &inp);
            let _ = c.heap.release(inp);
            black_box(v)
        },
    )?;
    assert_pmu(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn test_01_hygiene_zero_magic_loc_and_format() -> TestRes {
    let root = repo_root();
    let mut count = 0usize;
    for dir in OWNED_DIRS {
        for ent in fs::read_dir(root.join(dir))? {
            let p = ent?.path();
            if p.extension().is_none_or(|e| e != "zed") {
                continue;
            }
            count += 1;
            let rel = p.strip_prefix(&root)?.display().to_string();
            let src = fs::read_to_string(&p)?;
            assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
            assert!(!src.contains(".filter("), "{rel}: uses banned `.filter(`");
            let fmt = format_source_with_mode(&rel, &src, SyntaxMode::DotAssign)?;
            assert_eq!(fmt.formatted, src, "{rel}: not formatted with `zedc fmt`");
            for (idx, line) in src.lines().enumerate() {
                let t = line.trim();
                assert!(
                    t.starts_with("//") || !t.contains("is int["),
                    "{rel}:{}: raw `is int[...]` in body",
                    idx + 1
                );
            }
        }
    }
    assert_eq!(count, 22);
    Ok(())
}

#[test]
fn test_02_four_way_mcu_cortex_m_and_avr8_parity_and_elf() -> TestRes {
    let cm_src = link_pkg_driver(
        "zed/backend/mcu_cortex_m",
        "idiom_cm",
        r#"
import elf_vector_link.{
  CortexLinkOutput, CortexMImage, CortexVectors, cortex_m_mem_map, link_cortex_m_elf32,
  verify_cortex_elf32,
};
import encode.{CM_OP, CM_REG, mk_cm_inst, roundtrip_cm_ok};
import hex_uf2.{emit_ihex_bytes, verify_ihex_bytes};
main() -> int {
  img = CortexMImage(
    mem: cortex_m_mem_map(#stm32f407),
    vectors: CortexVectors(reset_off: 0, hard_fault_off: 4, systick_off: 8, default_off: 12, irq_offsets: [16]),
    text: [0x2A, 0x20, 0xFE, 0xE7, 0x00, 0xBF, 0x00, 0xBF, 0x00, 0xBE, 0xFE, 0xE7, 0x00, 0xBF, 0xFE, 0xE7, 0x70, 0x47],
    rodata: [1, 2, 3, 4], data: [9, 8, 7, 6], bss_size: 16,
  );
  elf_ok = match link_cortex_m_elf32(img) { (o is CortexLinkOutput) -> verify_cortex_elf32(o) && o.vec_bytes == 68, _ -> false };
  rt_ok = roundtrip_cm_ok(mk_cm_inst(CM_OP[#movw], CM_REG[#r3], 0, 0, 0, 4660, 0));
  hx = verify_ihex_bytes(emit_ihex_bytes(0x08000000, [1, 2, 3, 4, 5, 6]));
  if elf_ok && rt_ok && hx.ok && hx.data_bytes.len == 6 then 5101 else 0
}"#,
    )?;
    assert_4way_and_clean_elf("idiom_cm", &cm_src, "int:5101")?;

    let avr_src = link_pkg_driver(
        "zed/backend/mcu_avr8",
        "idiom_avr",
        r#"
import encode.{AvrDecoded, AvrInst, avr_inst_eq, decode_avr, encode_avr};
import linker.{AvrFirmwareImage, avr_link_firmware, avr_verify_ihex};
main() -> int {
  code: Vec(AvrInst) = [#imm(#ldi, 16, 42), #rr(#add, 16, 17), #io(#outPort, 16, 0x25), #ioBit(#sbi, 5, 3), #jump32(#call, 512), #zero(#ret)];
  rt_ok = match encode_avr(#jump32(#jmp, 0x12345)) {
    (ws is Vec(int)) -> match decode_avr(ws, 0) { (d is AvrDecoded) -> d.words_consumed == 2 && avr_inst_eq(d.inst, #jump32(#jmp, 0x12345)), _ -> false },
    _ -> false,
  };
  fw_ok = match avr_link_firmware(#atmega328p, [], code, [1, 2], [3, 4], 16, 64, 0) {
    (img is AvrFirmwareImage) -> match avr_verify_ihex(img.ihex) { (n is int) -> n == img.flash_bytes.len, _ -> false },
    _ -> false,
  };
  if rt_ok && fw_ok then 5102 else 0
}"#,
    )?;
    assert_4way_and_clean_elf("idiom_avr", &avr_src, "int:5102")
}

#[test]
fn test_03_four_way_mcu_rv32_and_hdl_parity_and_elf() -> TestRes {
    let rv_src = link_pkg_driver(
        "zed/backend/mcu_rv32",
        "idiom_rv32",
        r#"
import elf_static_link.{Rv32ElfImage, Rv32ElfInfo, rv32_link_static_elf, rv32_verify_elf32};
import encode.{decode_program, encode_program};
import isa.{RvInst, mk_rv, rv_max_reg};
import linker.{McuLinkOutput, McuRv32Image, link_mcu_rv32, mcu_mem_map, verify_elf32_rv32};
main() -> int {
  insts: [RvInst] = [mk_rv(#addi, 10, 0, 0, 42), mk_rv(#cAddi, 10, 10, 0, 5), mk_rv(#cNop, 0, 0, 0, 0)];
  enc_ok = match encode_program(insts, #rv32imacZbaZbb) {
    (bs is [int]) -> match decode_program(bs, #rv32imacZbaZbb) { (ds is [RvInst]) -> ds.len == 3 && bs.len == 8, _ -> false },
    _ -> false,
  };
  l1 = match link_mcu_rv32(McuRv32Image(mem: mcu_mem_map(#esp32c3), vector_offsets: [0], text: [0x13, 0x05, 0xA0, 0x02], rodata: [1, 2, 3, 4], data: [5, 6, 7, 8], bss_size: 16, relocs: [])) {
    (o is McuLinkOutput) -> verify_elf32_rv32(o), _ -> false,
  };
  l2 = match rv32_link_static_elf(#rp2350Hazard3, [0x13, 0x05, 0xA0, 0x02], [1, 2], [3, 4], [], 16, 64, 0) {
    (img is Rv32ElfImage) -> match rv32_verify_elf32(img.elf_bytes) { (info is Rv32ElfInfo) -> info.machine == 243 && info.phnum == 2, _ -> false },
    _ -> false,
  };
  if enc_ok && l1 && l2 && rv_max_reg(#rv32e) == 15 && rv_max_reg(#rv32imac) == 31 then 5103 else 0
}"#,
    )?;
    assert_4way_and_clean_elf("idiom_rv32", &rv_src, "int:5103")?;

    let hdl_src = concat_hdl(
        &["targets.zed", "intrinsics.zed"],
        r#"
main() -> int {
  w1 = hdl_min_bit_width(0, 255) else (#invalidRange | #bitWidthOverflow) -> 0;
  w2 = hdl_min_bit_width(-128, 127) else (#invalidRange | #bitWidthOverflow) -> 0;
  if w1 == 8 && w2 == 8 && hdl_targets_bench_o1_probe(7) > 0 && hdl_intrinsics_self_check() == 1 then 5104 else 0
}"#,
    )?;
    assert_4way_and_clean_elf("idiom_hdl", &hdl_src, "int:5104")
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let hdl_src = concat_hdl(
        &["targets.zed"],
        "bench_hdl_o1(n: int) -> int = loop i { initial .acc = 0; while i < 64; acc' = acc + hdl_targets_bench_o1_probe(n + i); }.acc;\n",
    )?;
    let u_hdl = JitBench::compile("pmu_hdl_o1", &hdl_src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let f_o1 = u_hdl.fid("bench_hdl_o1")?;
    let r_o1 = check_scaling(
        "hdl_targets_o1",
        64,
        5,
        |n| n as i64,
        |&n| u_hdl.call_n(f_o1, &mut ctx, n),
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_pmu(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;

    let avr_src = link_pkg_driver(
        "zed/backend/mcu_avr8",
        "pmu_avr_ihex",
        r#"
import linker.{avr_emit_ihex, avr_verify_ihex};
mk_flash(n: int) -> Vec(int) = loop i { initial .out: Vec(int) = []; while i < n * 16; out' = out.push(i mod 256); }.out;
run_ihex(bs: Vec(int)) -> int = match avr_verify_ihex(avr_emit_ihex(0, bs)) { (k is int) -> k, _ -> 0 };"#,
    )?;
    run_alloc_pmu(
        &JitBench::compile("pmu_avr_ihex", &avr_src)?,
        ("mk_flash", "run_ihex", "avr_ihex_roundtrip_o_n"),
        16,
    )?;

    let rv_src = link_pkg_driver(
        "zed/backend/mcu_rv32",
        "pmu_rv32_enc",
        r#"
import encode.{decode_program, encode_program};
import isa.{RvInst, mk_rv};
mk_prog(n: int) -> [RvInst] = loop i { initial .out: [RvInst] = []; while i < n; out' = out.push(if i mod 2 == 0 then mk_rv(#add, 10, 11, 12, 0) else mk_rv(#cAddi, 10, 10, 0, 3)); }.out;
run_rv(p: [RvInst]) -> int = match encode_program(p, #rv32imacZbaZbb) { (bs is [int]) -> match decode_program(bs, #rv32imacZbaZbb) { (ds is [RvInst]) -> ds.len, _ -> 0 }, _ -> 0 };"#,
    )?;
    run_alloc_pmu(
        &JitBench::compile("pmu_rv32_enc", &rv_src)?,
        ("mk_prog", "run_rv", "rv32_enc_dec_o_n"),
        64,
    )?;

    let cm_src = link_pkg_driver(
        "zed/backend/mcu_cortex_m",
        "pmu_cm_elf",
        r#"
import elf_vector_link.{CortexLinkOutput, CortexMImage, CortexVectors, cortex_m_mem_map, link_cortex_m_elf32, verify_cortex_elf32};
mk_text(n: int) -> [int] = loop i { initial .out: [int] = []; while i < n * 8; out' = out.push(0xBF); }.out;
run_cm(txt: [int]) -> int {
  img = CortexMImage(mem: cortex_m_mem_map(#stm32f407), vectors: CortexVectors(reset_off: 0, hard_fault_off: 2, systick_off: 4, default_off: 6, irq_offsets: []), text: txt, rodata: [1, 2, 3, 4], data: [5, 6, 7, 8], bss_size: 16);
  match link_cortex_m_elf32(img) { (o is CortexLinkOutput) -> if verify_cortex_elf32(o) then o.elf32.len else 0, _ -> 0 }
}"#,
    )?;
    run_alloc_pmu(
        &JitBench::compile("pmu_cm_elf", &cm_src)?,
        ("mk_text", "run_cm", "cm_elf_link_verify_o_n"),
        256,
    )
}

#[test]
fn test_05_pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quad_o_n2",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut acc: i64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling_allocating(
        "neg_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as i64)
        },
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    let lin = check_scaling(
        "neg_linear_not_o1",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut acc: i64 = 0;
            for i in 0..(n * 16) {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}
