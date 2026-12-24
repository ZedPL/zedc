//! Zero-trust Lean 4 (`--trust=0`) gate, executable conformance + negative controls,
//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `live_objects() == 0`), and
//! Core-0 hardware-PMU `1x -> 8x` scaling for `verify/lean/ZedVerify/BranchRelaxIcfSound.lean`.

#![forbid(unsafe_code)]

#[path = "../../xtask/src/lean_gate_lex.rs"]
mod lean_gate_lex;

use std::collections::HashMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 3;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn find_lean() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    [
        std::env::var_os("ELAN_HOME").map(|b| PathBuf::from(b).join("bin/lean")),
        std::env::var_os("HOME").map(|b| PathBuf::from(b).join(".elan/bin/lean")),
        Some(PathBuf::from("/working_dir/.elan/bin/lean")),
    ]
    .into_iter()
    .flatten()
    .find(|p| p.is_file())
}

#[test]
fn test_lean_branch_relax_icf_zero_trust_gate() -> TestRes {
    let path = repo_root().join("verify/lean/ZedVerify/BranchRelaxIcfSound.lean");
    let raw = fs::read_to_string(&path)?;
    assert!(raw.lines().count() <= 485, "proof exceeds 485 LOC");
    let stripped = lean_gate_lex::strip_lean_comments_and_strings(&raw)?;
    const BANNED: &str = "sorry|admit|axiom |unsafe |opaque |native_decide|sorryAx|\
        Lean.ofReduceBool|Lean.trustCompiler|debug.skipKernelTC|partial def|@[implemented_by|@[extern";
    for tok in BANNED.split('|') {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }
    let thms: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem ")?.split_whitespace().next())
        .collect();
    assert!(thms.len() >= 18);
    for t in &thms {
        assert!(stripped.contains(&format!("#print axioms ZedVerify.BranchRelaxIcfSound.{t}")));
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), thms.len());
    const REQ: &str = "relaxStep_mono|relaxStep_offsets_mono|relax_converges_le_N|\
        fixpoint_target_offset_preserved|safeIcf_cryptosafe_pinned|\
        safeIcf_no_merge_into_cryptosafe|safeIcf_semantic_equiv|\
        safeIcf_cryptosafe_noninterference|unsafeIcf_merge_cryptosafe_breaks_noninterference|\
        unsafeIcf_merge_cryptosafe_rejected_by_safeIcf";
    for req in REQ.split('|') {
        assert!(thms.contains(&req), "missing theorem `{req}`");
    }
    if let Some(lean) = find_lean() {
        let out = Command::new(&lean)
            .args(["--trust=0", "-DwarningAsError=true"])
            .arg(&path)
            .output()?;
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum BranchKind {
    X64Jmp,
    X64Jcc,
    A64BCond,
}

impl BranchKind {
    fn len(self, long: bool) -> usize {
        match (self, long) {
            (Self::X64Jmp | Self::X64Jcc, false) => 2,
            (Self::X64Jmp, true) => 5,
            (Self::X64Jcc, true) => 6,
            (Self::A64BCond, false) => 4,
            (Self::A64BCond, true) => 8,
        }
    }
    fn fits_short(self, d: i64) -> bool {
        match self {
            Self::X64Jmp | Self::X64Jcc => (-128..=127).contains(&d),
            Self::A64BCond => (-1_048_576..=1_048_572).contains(&d) && d % 4 == 0,
        }
    }
    fn pc_off(self, start: usize, long: bool) -> usize {
        match self {
            Self::X64Jmp | Self::X64Jcc => start + self.len(long),
            Self::A64BCond => start + usize::from(long) * 4,
        }
    }
    fn enc_dec(self, long: bool, d: i64) -> i64 {
        match (self, long) {
            (Self::X64Jmp | Self::X64Jcc, false) => i64::from(d as i8),
            (Self::X64Jmp | Self::X64Jcc, true) => i64::from(d as i32),
            (Self::A64BCond, false) => (((d / 4) << 45) >> 45) * 4,
            (Self::A64BCond, true) => (((d / 4) << 38) >> 38) * 4,
        }
    }
}

#[derive(Clone, Copy)]
enum MachItem {
    Fixed(usize),
    Label(usize),
    Branch(BranchKind, usize),
}

fn relax_mach_buffer(items: &[MachItem], n_lbl: usize) -> (Vec<bool>, Vec<usize>, usize) {
    let n = items.len();
    let (mut long, mut offs, mut lpos) = (vec![false; n], vec![0; n + 1], vec![0; n_lbl]);
    for (i, &it) in items.iter().enumerate() {
        if let MachItem::Label(l) = it {
            lpos[l] = i;
        }
    }
    let mut rounds = 0;
    loop {
        let mut cur = 0;
        for (i, &it) in items.iter().enumerate() {
            offs[i] = cur;
            cur += match it {
                MachItem::Fixed(len) => len,
                MachItem::Label(_) => 0,
                MachItem::Branch(k, _) => k.len(long[i]),
            };
        }
        offs[n] = cur;
        let mut changed = false;
        for (i, &it) in items.iter().enumerate() {
            if let MachItem::Branch(k, t) = it
                && !long[i]
                && !k.fits_short(offs[lpos[t]] as i64 - k.pc_off(offs[i], false) as i64)
            {
                long[i] = true;
                changed = true;
            }
        }
        rounds += 1;
        if !changed {
            return (long, offs, rounds);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum RelTgt {
    Atom(usize),
    SelfRef,
    Ext(u32),
}

// flags: bit 0 = @cryptosafe, bit 1 = addr_taken.
struct FnAtom(&'static [u8], &'static [RelTgt], u8);

fn run_safe_icf(atoms: &[FnAtom]) -> Vec<usize> {
    let mut canon: Vec<usize> = (0..atoms.len()).collect();
    let mut seen: HashMap<(&[u8], Vec<RelTgt>), usize> = HashMap::with_capacity(atoms.len());
    loop {
        seen.clear();
        let mut changed = false;
        for (i, a) in atoms.iter().enumerate() {
            if canon[i] != i || a.2 != 0 {
                continue;
            }
            let norm: Vec<RelTgt> =
                a.1.iter()
                    .map(|&r| match r {
                        RelTgt::Atom(t) if t == i => RelTgt::SelfRef,
                        RelTgt::Atom(t) => RelTgt::Atom(canon[t]),
                        other => other,
                    })
                    .collect();
            if let Some(&rep) = seen.get(&(a.0, norm.clone())) {
                canon[i] = rep;
                changed = true;
            } else {
                seen.insert((a.0, norm), i);
            }
        }
        if !changed {
            return canon;
        }
        for i in 0..canon.len() {
            canon[i] = canon[canon[i]];
        }
    }
}

fn valid_icf(atoms: &[FnAtom], canon: &[usize]) -> bool {
    atoms.iter().enumerate().all(|(i, a)| {
        let c = canon[i];
        canon[c] == c && (a.2 == 0 || c == i) && (c == i || atoms[c].2 == 0)
    })
}

fn eval_atom(atoms: &[FnAtom], canon: Option<&[usize]>, fuel: usize, a: usize, st: u64) -> u64 {
    if fuel == 0 {
        return st;
    }
    let init = atoms[a]
        .0
        .iter()
        .fold(st, |s, &b| s.wrapping_mul(131).wrapping_add(u64::from(b)));
    atoms[a].1.iter().fold(init, |acc, &r| {
        let sub = match r {
            RelTgt::Atom(t) => eval_atom(atoms, canon, fuel - 1, canon.map_or(t, |c| c[t]), acc),
            RelTgt::SelfRef => eval_atom(atoms, canon, fuel - 1, a, acc),
            RelTgt::Ext(s) => acc.wrapping_add(u64::from(s)),
        };
        acc.wrapping_add(sub)
    })
}

fn icf_obs(atoms: &[FnAtom], canon: &[usize], a: usize, pub_v: u64, sec: u64) -> u64 {
    pub_v.wrapping_add(if (atoms[canon[a]].2 & 1) != 0 { 0 } else { sec })
}

#[test]
fn test_mach_relax_and_safe_icf_conformance() -> TestRes {
    let items = [
        MachItem::Branch(BranchKind::X64Jcc, 1),
        MachItem::Branch(BranchKind::X64Jmp, 0),
        MachItem::Fixed(124),
        MachItem::Label(1),
        MachItem::Fixed(10),
        MachItem::Label(0),
    ];
    let (long, offs, rounds) = relax_mach_buffer(&items, 2);
    assert!(rounds <= items.len() && long[0] && long[1]);
    for (i, &it) in items.iter().enumerate() {
        if let MachItem::Branch(k, tgt) = it {
            let l = items
                .iter()
                .position(|x| matches!(x, MachItem::Label(id) if *id == tgt))
                .ok_or("lbl")?;
            let pc = k.pc_off(offs[i], long[i]) as i64;
            assert_eq!(pc + k.enc_dec(long[i], offs[l] as i64 - pc), offs[l] as i64);
        }
    }
    const BODY: &[u8] = &[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3];
    let atoms = [
        FnAtom(BODY, &[RelTgt::Ext(9)], 0),
        FnAtom(BODY, &[RelTgt::Ext(9)], 0),
        FnAtom(BODY, &[RelTgt::Ext(9)], 1),
        FnAtom(BODY, &[RelTgt::Atom(0)], 0),
        FnAtom(BODY, &[RelTgt::Atom(1)], 0),
    ];
    let canon = run_safe_icf(&atoms);
    assert!(valid_icf(&atoms, &canon) && canon == [0, 0, 2, 3, 3]);
    for a in 0..atoms.len() {
        let lhs = eval_atom(&atoms, Some(&canon), 4, canon[a], 17);
        assert_eq!(lhs, eval_atom(&atoms, None, 4, a, 17));
    }
    assert_eq!(
        icf_obs(&atoms, &canon, 2, 7, 0),
        icf_obs(&atoms, &canon, 2, 7, 99)
    );
    // Negative control: unsafe merge of @cryptosafe atom 2 into atom 0 breaks taint non-interference.
    assert!(!valid_icf(&atoms, &[0, 0, 0, 3, 3]));
    assert_ne!(
        icf_obs(&atoms, &[0, 0, 0, 3, 3], 2, 7, 0),
        icf_obs(&atoms, &[0, 0, 0, 3, 3], 2, 7, 1)
    );
    Ok(())
}

#[test]
fn test_four_way_stripped_aot_elf_parity_and_zero_leak() -> TestRes {
    let dir = std::env::temp_dir().join(format!("zed_lbi_4way_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    for entry in fs::read_dir(repo_root().join("zed/backend/link"))? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, dir.join(name))?;
        }
    }
    let drv = dir.join("_lbi_driver.zed");
    fs::write(
        &drv,
        "import icf_relax_tests.{test_a64_relax_bcond_cbz_b_exact_boundaries,\
         test_icf_cryptosafe_and_exported_addr_taken_isolation,test_icf_merge_functions_and_elf_shrinkage,\
         test_x64_relax_boundaries_cascade_and_elf};\n\
         main() -> int { a = if test_icf_merge_functions_and_elf_shrinkage() then 10 else 0;\
         b = if test_icf_cryptosafe_and_exported_addr_taken_isolation() then 11 else 0;\
         c = if test_x64_relax_boundaries_cascade_and_elf() then 10 else 0;\
         d = if test_a64_relax_bcond_cbz_b_exact_boundaries() then 11 else 0; a + b + c + d }\n",
    )?;
    let pcfg = PackageConfig {
        syntax_mode: DotAssign,
        ..Default::default()
    };
    let ws = load_workspace_from_file(&drv, &pcfg)?;
    if ws.has_errors() {
        let _ = fs::remove_dir_all(&dir);
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked = link_workspace_to_source(&ws);
    let rep = verify_differential_with_mode("4way", &linked, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, "int:42");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let cfg_c = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode("4way", &linked, cfg_c, DotAssign)?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jcfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        ..Default::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(unit.interner.get("main").ok_or("no main")?, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(42));
    ctx.heap.release(out)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );

    let mut cfg = BuildConfig::new(dir.join("lbi_4way.elf"));
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&elf), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_dir_all(&dir);
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == "int:42");
    Ok(())
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }
    Ok(())
}

#[test]
fn test_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let rep_relax = check_scaling(
        "mach_buffer_relax_1x_8x",
        256,
        RUNS,
        |n| {
            let mut v = Vec::with_capacity(n * 3);
            for i in 0..n {
                let k = [BranchKind::X64Jmp, BranchKind::A64BCond][i & 1];
                let fix = if i & 7 == 0 { 132 } else { 8 };
                v.extend([
                    MachItem::Branch(k, i),
                    MachItem::Fixed(fix),
                    MachItem::Label(i),
                ]);
            }
            (v, n)
        },
        |(v, nl)| {
            let (l, o, r) = relax_mach_buffer(v, *nl);
            assert!(r <= v.len());
            black_box((l.len(), o.last().copied().unwrap_or(0)))
        },
    )?;
    assert_pmu(&rep_relax, BytesExpectation::MustAllocate)?;

    const B0: &[u8] = &[0xB8, 0x01, 0x00, 0x00, 0x00, 0xC3];
    const B1: &[u8] = &[0xB8, 0x02, 0x00, 0x00, 0x00, 0xC3];
    const RELS: [&[RelTgt]; 4] = [
        &[RelTgt::Ext(0)],
        &[RelTgt::Ext(1)],
        &[RelTgt::Ext(2)],
        &[RelTgt::Ext(3)],
    ];
    let rep_icf = check_scaling(
        "safe_icf_cryptosafe_1x_8x",
        128,
        RUNS,
        |n| {
            (0..n)
                .map(|i| {
                    let bs = if i % 2 == 0 { B0 } else { B1 };
                    FnAtom(bs, RELS[i % 4], u8::from(i % 8 == 0))
                })
                .collect::<Vec<_>>()
        },
        |atoms| {
            let c = run_safe_icf(atoms);
            assert!(valid_icf(atoms, &c));
            black_box(c.len())
        },
    )?;
    assert_pmu(&rep_icf, BytesExpectation::MustAllocate)?;

    let rep_zero = check_scaling(
        "branch_disp_roundtrip_zero_alloc_1x_8x",
        2_048,
        RUNS,
        |n| (0..n as i64).map(|i| (i % 120) - 60).collect::<Vec<_>>(),
        |ds| {
            black_box(ds.iter().fold(0i64, |acc, &d| {
                let r = BranchKind::X64Jmp.enc_dec(false, d);
                assert_eq!(r, d);
                acc.wrapping_add(r)
            }))
        },
    )?;
    assert_pmu(&rep_zero, BytesExpectation::ExpectZero)?;

    let neg_a = check_scaling(
        "neg_alloc",
        128,
        RUNS,
        |n| n,
        |&n| black_box(vec![1u64; n].len()),
    )?;
    assert!(matches!(
        neg_a.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let neg_q = check_scaling(
        "neg_quad",
        160,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_q.and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })),
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
