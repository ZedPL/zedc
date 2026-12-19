//! Idiomatic zero-magic audit for `zed/backend/link/**` (ELF64, Mach-O 64, PE32+/COFF):
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! zero live heap objects under `ZED_RT_ASSERT_UNIQUE=1`, and Core-0 hardware-PMU `1x -> 8x` scaling
//! with fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn link_backend_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed_idiom_link_{tag}_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let link_src = repo_root().join("zed/backend/link");
    for ent in fs::read_dir(&link_src)? {
        let ent = ent?;
        let p = ent.path();
        if p.is_file() {
            fs::copy(&p, dir.join(ent.file_name()))?;
        }
    }
    let entry = dir.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_driver(tag: &str, entry_src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let src = link_backend_driver(tag, entry_src)?;
        let unit =
            compile_source_with_mode(tag, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {tag}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let mut fids = Vec::with_capacity(names.len());
        for &nm in names {
            let sym = unit
                .interner
                .get(nm)
                .ok_or_else(|| format!("missing `{nm}`"))?;
            let fid = res
                .residual_module
                .funcs
                .iter_enumerated()
                .find_map(|(id, f)| (f.name == sym).then_some(id))
                .ok_or_else(|| format!("missing residual func `{nm}`"))?;
            fids.push((nm.to_string(), fid));
        }
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fids })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        self.fids
            .iter()
            .find_map(|(n, id)| (n == name).then_some(*id))
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn alloc_bytes(ctx: &mut RtContext, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(bs.len());
    for &b in bs {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn call_and_release(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn run_4way_driver(tag: &str, entry_src: &str, want: &str) -> TestRes {
    let src = link_backend_driver(tag, entry_src)?;
    let rep = verify_differential(tag, &src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, want);
    assert_eq!(rep.jit_pre_pe_canonical, want);
    assert_eq!(rep.jit_post_pe_canonical, want);
    assert_eq!(rep.aot_canonical, want);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: aot_size={} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert!(rep.max_check_executions <= 1);
    Ok(())
}

#[test]
fn audit_4way_idiom_elf64_and_ctor_audit() -> TestRes {
    run_4way_driver(
        "idiom_elf64_ctor_4way",
        r#"
import ctor_audit.{ctor_audit_self_test};
import elf64_link.{ELF_LAYOUT, elf64_link};
import elf_consts.{ELF_DT, ELF_IDENT, ELF_SIZE};
import link_bytes.{gb};
import link_demos.{demo_x64_linux};
import unit_image.{UI_RELOC, UI_SEC};
main() -> int {
  ok_elf = match elf64_link(demo_x64_linux()) {
    #linkError -> 0,
    bs -> if bs.len > ELF_SIZE[#ehdr]
      && gb(bs, 0) == ELF_IDENT[#mag0]
      && gb(bs, 1) == ELF_IDENT[#mag1]
      && gb(bs, 2) == ELF_IDENT[#mag2]
      && gb(bs, 3) == ELF_IDENT[#mag3] then 1 else 0,
  };
  ok_bimap = if ELF_DT[#dtInit] == 12
    && ELF_LAYOUT[#base] == 4194304
    && UI_SEC[#text] == 0
    && UI_RELOC[#x64Pc32] == 1 then 1 else 0;
  ok_ctor = if ctor_audit_self_test() then 1 else 0;
  ok_elf + ok_bimap * 2 + ok_ctor * 4
}
"#,
        "int:7",
    )
}

#[test]
fn audit_4way_idiom_macho64_and_pe_coff() -> TestRes {
    run_4way_driver(
        "idiom_macho64_4way",
        r#"
import link_bytes.{gb};
import link_demos.{demo_x64_macos};
import macho64_codesign.{CS_CFG};
import macho64_fixups.{MACHO_LAYOUT};
import macho64_link.{macho64_link};
import macho_consts.{MACHO_HDR, MACHO_SECT_TYPE};
main() -> int {
  ok_m = match macho64_link(demo_x64_macos(), "org.zedpl.audit") {
    #linkError -> 0,
    bs -> if bs.len >= MACHO_LAYOUT[#page]
      && gb(bs, 0) == MACHO_HDR[#mag64Le0]
      && gb(bs, 1) == MACHO_HDR[#mag64Le1]
      && gb(bs, 2) == MACHO_HDR[#mag64Le2]
      && gb(bs, 3) == MACHO_HDR[#mag64Le3] then 1 else 0,
  };
  ok_b = if CS_CFG[#page] == 4096 && MACHO_SECT_TYPE[#zerofill] == 1 then 1 else 0;
  ok_m + ok_b * 2
}
"#,
        "int:3",
    )?;

    run_4way_driver(
        "idiom_pe_coff_4way",
        r#"
import link_bytes.{gb};
import link_demos_win.{demo_x64_windows};
import pe_coff_link.{PE_LAYOUT, pe_coff_link};
import pe_coff_tables.{test_pe_checksum_carry_and_odd_pad};
import pe_consts.{PE_DATA_DIR_IDX, PE_HDR};
main() -> int {
  ok_pe = match pe_coff_link(demo_x64_windows()) {
    #linkError -> 0,
    bs -> if bs.len >= PE_LAYOUT[#headers]
      && gb(bs, 0) == PE_HDR[#dosMagicM]
      && gb(bs, 1) == PE_HDR[#dosMagicZ]
      && gb(bs, PE_HDR[#lfanew]) == PE_HDR[#sig0]
      && gb(bs, PE_HDR[#lfanew] + 1) == PE_HDR[#sig1] then 1 else 0,
  };
  ok_chk = if test_pe_checksum_carry_and_odd_pad() && PE_DATA_DIR_IDX[#iat] == 12 then 1 else 0;
  ok_pe + ok_chk * 2
}
"#,
        "int:3",
    )
}

#[test]
fn audit_idiom_backend_link_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(n) MustAllocate: elf64_link scaling with N text atoms (16 -> 128 atoms)
    let elf_mod = CompiledMod::compile_driver(
        "idiom_elf64_scale_driver",
        r#"
import elf64_link.{elf64_link};
import unit_image.{UI_SEC, ui_add_atom, ui_add_root, ui_set_entry, unit_image_new};
bench_elf_link(n: int) -> [int] {
  img0 = ui_add_atom(unit_image_new(#x86_64), "_start", UI_SEC[#text], [195], 16, 0);
  img = loop i {
    initial .cur = ui_set_entry(img0, 0);
    while i < n;
    nxt = ui_add_atom(cur, "fn", UI_SEC[#text], [144, 144, 144, 195], 16, 0);
    cur' = ui_add_root(nxt, i + 1);
  }.cur;
  match elf64_link(img) { #linkError -> [], bs -> bs }
}
main() -> int = 0;
"#,
        &["bench_elf_link"],
    )?;
    let fid_elf = elf_mod.fid("bench_elf_link")?;
    let rep_elf = check_scaling_fresh(
        "idiom_elf64_link_64_to_512_atoms",
        64,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let tag = call_and_release(&elf_mod.jit, fid_elf, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert!(matches!(rep_elf.metric, WorkMetric::RetiredInstructions));
    rep_elf.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    rep_elf.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_elf.work_ratio <= LINEAR_CAP,
        "elf64_link work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_elf.work_ratio
    );

    // 2. O(n) ExpectZero: pe_checksum over 1024 -> 8192 bytes (zero heap allocations)
    let pe_mod = CompiledMod::compile_driver(
        "idiom_pe_checksum_driver",
        r#"
import pe_coff_tables.{pe_checksum};
bench_pe_checksum(buf: [int]) -> int = pe_checksum(buf);
main() -> int = 0;
"#,
        &["bench_pe_checksum"],
    )?;
    let fid_chk = pe_mod.fid("bench_pe_checksum")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let b_sm = alloc_bytes(&mut ctx, &vec![0x5Au8; 1024])?;
    let b_lg = alloc_bytes(&mut ctx, &vec![0x5Au8; 8192])?;
    let rep_chk = check_scaling(
        "idiom_pe_checksum_1024_to_8192",
        1024,
        3,
        |n| n == 1024,
        |&is_sm| {
            let arg = if is_sm { &b_sm } else { &b_lg };
            call_and_release(&pe_mod.jit, fid_chk, &mut ctx, &[arg])
        },
    )?;
    ctx.heap.release(b_sm)?;
    ctx.heap.release(b_lg)?;
    assert!(matches!(rep_chk.metric, WorkMetric::RetiredInstructions));
    rep_chk.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_chk.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_chk.work_ratio <= LINEAR_CAP,
        "pe_checksum work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_chk.work_ratio
    );
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}

#[test]
fn audit_idiom_backend_link_o1_and_negative_controls() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 3. O(1) ExpectZero: constant-map / BiMap lookup in ELF/Mach-O/PE consts
    let o1_mod = CompiledMod::compile_driver(
        "idiom_link_consts_o1",
        r#"
import elf_consts.{ELF_DT, ELF_SIZE};
import macho_consts.{MACHO_SECT_TYPE};
import pe_consts.{PE_DATA_DIR_IDX};
import unit_image.{UI_RELOC};
bench_const_lookup(n: int) -> int {
  base = ELF_DT[#dtInit] + ELF_SIZE[#ehdr] + MACHO_SECT_TYPE[#zerofill] + PE_DATA_DIR_IDX[#iat];
  base + UI_RELOC[#a64Call26] + (n mod 2)
}
main() -> int = bench_const_lookup(1);
"#,
        &["bench_const_lookup"],
    )?;
    let fid_o1 = o1_mod.fid("bench_const_lookup")?;
    let rep_o1 = check_scaling(
        "idiom_link_consts_bimap_o1_zero_alloc",
        64,
        3,
        |n| n as i64,
        |&n| {
            let arg = OwnedWord::int(n);
            let mut acc = 0u64;
            for _ in 0..256 {
                acc ^= call_and_release(&o1_mod.jit, fid_o1, &mut ctx, &[&arg]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep_o1.metric, WorkMetric::RetiredInstructions));
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Fail-closed negative control 1: WorkLimitExceeded (deliberate O(n^2) LCG loop)
    let neg_quad = check_scaling(
        "idiom_link_neg_ctrl_quadratic_work_limit",
        100,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 5. Fail-closed negative control 2: UnexpectedAllocation under ExpectZero
    let neg_alloc = check_scaling(
        "idiom_link_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}
