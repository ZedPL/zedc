//! Audit & Differential Oracle for `verify/lean/ZedVerify/ZirTrmcRecordsSound.lean`
//! <-> `crates/zed-zir/src/reuse_loop_trmc.rs` (TRMC for record/struct constructors).

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "integration test includes shared xtask module")]
#[path = "../../xtask/src/lean_gate.rs"]
mod lean_gate;
#[path = "../../xtask/src/lean_gate_lex.rs"]
mod lean_gate_lex;
#[path = "../../xtask/src/lean_gate_sha256.rs"]
mod lean_gate_sha256;

use std::{
    error::Error,
    fs,
    hint::black_box,
    path::Path,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};
use zed_benchkit::*;
use zed_codegen::{ffi_call::extract_elf_rpaths, *};
use zed_driver::*;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::Span;
use zed_zir::*;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const PROOF_REL: &str = "verify/lean/ZedVerify/ZirTrmcRecordsSound.lean";
const PROOF_NS: &str = "ZedVerify.ZirTrmcRecordsSound";
const SP: Span = Span::synthetic();

fn make_nodes(xs: &[i64]) -> Vec<ValueHoleNode> {
    (0..xs.len())
        .map(|i| ValueHoleNode {
            head: xs[i],
            tail: (i + 1 < xs.len()).then_some(i + 1),
            rc: 1,
        })
        .collect()
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[lean_trmc_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio <= 10.5,
        "work {:.2}x > 10.5x",
        rep.work_ratio
    );
    Ok(())
}

// --- 1-to-1 Executable Rust Mirror of `ZirTrmcRecordsSound.lean` ---

#[derive(Clone, Debug, PartialEq, Eq)]
struct RecSpec(usize, Vec<i64>, Vec<i64>);

#[derive(Clone, Debug, PartialEq, Eq)]
enum RecVal {
    Leaf(i64),
    Node(usize, Vec<i64>, Box<RecVal>, Vec<i64>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlotVal {
    UnitHole,
    Scalar(i64),
    Ptr(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct HeapCell(usize, usize, bool, usize, Vec<SlotVal>);

fn direct_build(frames: &[RecSpec], base: i64) -> RecVal {
    match frames.split_first() {
        None => RecVal::Leaf(base),
        Some((f, fs)) => RecVal::Node(
            f.0,
            f.1.clone(),
            Box::new(direct_build(fs, base)),
            f.2.clone(),
        ),
    }
}

fn box_alloc_zeroed(heap: &mut Vec<HeapCell>, s: &RecSpec) -> usize {
    let mut slots = Vec::with_capacity(s.1.len() + 1 + s.2.len());
    slots.extend(s.1.iter().copied().map(SlotVal::Scalar));
    slots.push(SlotVal::UnitHole);
    slots.extend(s.2.iter().copied().map(SlotVal::Scalar));
    let addr = heap.len();
    heap.push(HeapCell(s.0, 1, false, s.1.len(), slots));
    addr
}

fn write_hole_slot(heap: &mut [HeapCell], a: usize, hi: usize, child: SlotVal) -> bool {
    let Some(c) = heap.get_mut(a) else {
        return false;
    };
    if c.1 != 1
        || c.2
        || hi >= c.4.len()
        || c.4[hi] != SlotVal::UnitHole
        || child == SlotVal::Ptr(a)
    {
        return false;
    }
    c.4[hi] = child;
    true
}

fn trmc_build_mirror(frames: &[RecSpec], base: i64) -> Option<(Vec<HeapCell>, SlotVal)> {
    let mut heap = Vec::with_capacity(frames.len());
    let (mut root, mut hole_cell) = (None, None);
    for s in frames {
        let addr = box_alloc_zeroed(&mut heap, s);
        if let Some((pa, pi)) = hole_cell {
            if !write_hole_slot(&mut heap, pa, pi, SlotVal::Ptr(addr)) {
                return None;
            }
        } else {
            root = Some(addr);
        }
        hole_cell = Some((addr, s.1.len()));
    }
    match (root, hole_cell) {
        (Some(r), Some((ha, hi))) => write_hole_slot(&mut heap, ha, hi, SlotVal::Scalar(base))
            .then_some((heap, SlotVal::Ptr(r))),
        (None, None) => Some((heap, SlotVal::Scalar(base))),
        _ => None,
    }
}

fn decode_scalars(xs: &[SlotVal]) -> Option<Vec<i64>> {
    xs.iter()
        .map(|s| match *s {
            SlotVal::Scalar(x) => Some(x),
            _ => None,
        })
        .collect()
}

fn read_val_mirror(heap: &[HeapCell], fuel: usize, v: SlotVal) -> Option<RecVal> {
    if fuel == 0 {
        return None;
    }
    match v {
        SlotVal::Scalar(x) => Some(RecVal::Leaf(x)),
        SlotVal::UnitHole => None,
        SlotVal::Ptr(addr) => {
            let c = heap.get(addr)?;
            let mid = *c.4.get(c.3)?;
            let child = read_val_mirror(heap, fuel - 1, mid)?;
            Some(RecVal::Node(
                c.0,
                decode_scalars(&c.4[..c.3])?,
                Box::new(child),
                decode_scalars(&c.4[c.3 + 1..])?,
            ))
        }
    }
}

fn build_zir_trmc_record_module(double_hole: bool) -> Result<ZirModule, Box<dyn Error>> {
    let (mut int, mut b) = (Interner::new(), ModuleBuilder::new());
    let (fi, fb, fu) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Unknown),
    );
    let (fid, body, ps) = b.begin_function(
        int.intern("build_rec"),
        &[ParamSpec::new(fi.clone())],
        true,
        SP,
    )?;
    b.set_entry(fid);
    let (_, z0) = b.emit_const(body, ConstVal::Int(Int::zero()), fi.clone(), SP)?;
    let (_, pred) = b.emit_prim(body, PrimOp::Le, &[ps[0], z0], fb, SP)?;
    let gs = [ParamSpec::new(fi.clone())];
    let (br_base, bp) = b.create_region(RegionKind::GammaBranch, &gs)?;
    b.set_region_results(br_base, &[bp[0]])?;

    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &gs)?;
    let (_, c1) = b.emit_const(br_rec, ConstVal::Int(Int::one()), fi.clone(), SP)?;
    let (_, c2) = b.emit_const(br_rec, ConstVal::Int(Int::from(2_i64)), fi.clone(), SP)?;
    let (_, nm) = b.emit_prim(br_rec, PrimOp::Sub, &[rp[0], c1], fi.clone(), SP)?;
    let (_, np1) = b.emit_prim(br_rec, PrimOp::Add, &[rp[0], c1], fi.clone(), SP)?;
    let (_, np2) = b.emit_prim(br_rec, PrimOp::Add, &[rp[0], c2], fi, SP)?;
    let (_, calls) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[nm],
        std::slice::from_ref(&fu),
        SP,
    )?;
    let args = if double_hole {
        vec![calls[0], calls[0]]
    } else {
        vec![rp[0], np1, calls[0], np2]
    };
    let (_, ctor) = b.emit_prim(br_rec, PrimOp::TupleMake, &args, fu.clone(), SP)?;
    b.set_region_results(br_rec, &[ctor])?;

    let (_, go) = b.emit_gamma(
        body,
        pred,
        &[ps[0]],
        &[br_rec, br_base],
        std::slice::from_ref(&fu),
        SP,
    )?;
    b.set_region_results(body, &[go[0]])?;
    Ok(b.finish())
}

#[test]
fn test_lean_proof_zero_trust_hygiene_and_anchors() -> TestRes {
    let raw = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(PROOF_REL),
    )?;
    let loc = raw.lines().count();
    assert!(loc <= 485, "{PROOF_REL} has {loc} LOC (> 485)");

    let stripped = lean_gate::strip_lean_comments_and_strings(&raw)?;
    let hits = lean_gate::scan_forbidden_constructs(&stripped);
    assert!(hits.is_empty(), "forbidden constructs: {hits:?}");

    let theorems: Vec<String> = stripped
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next().map(str::to_owned))
        .collect();
    assert!(theorems.len() >= 10);
    for thm in &theorems {
        assert!(raw.contains(&format!("#print axioms {PROOF_NS}.{thm}")));
    }
    for bad in ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"] {
        assert!(!raw.contains(bad), "forbidden axiom `{bad}`");
    }
    for anchor in [
        "theorem box_alloc_zeroed_unique_rc1",
        "theorem write_hole_preserves_rc1_and_non_hole_slots",
        "theorem trmc_dest_passing_equiv",
        "theorem trmc_abort_drop_safe_single",
        "theorem trmc_candidate_guard_iff",
        "theorem neg_shared_rc2_write_hole_rejected",
        "theorem neg_double_write_hole_rejected",
        "theorem neg_self_cycle_write_hole_rejected",
        "theorem neg_atomic_or_oob_write_hole_rejected",
        "theorem neg_double_hole_use_candidate_rejected",
    ] {
        assert!(raw.contains(anchor), "missing anchor `{anchor}`");
    }
    let tampered = format!("{stripped}\ntheorem fake : True := by sorry\n");
    assert!(!lean_gate::scan_forbidden_constructs(&tampered).is_empty());
    Ok(())
}

#[test]
fn test_lean_model_vs_zir_trmc_differential_parity() -> TestRes {
    let shapes = [
        vec![],
        vec![RecSpec(1, vec![10], vec![])],
        vec![
            RecSpec(2, vec![1, 2], vec![3, 4]),
            RecSpec(3, vec![], vec![5, 6, 7]),
            RecSpec(4, vec![8, 9, 10], vec![]),
        ],
    ];
    for frames in &shapes {
        let direct = direct_build(frames, 99);
        let (heap, root) = trmc_build_mirror(frames, 99).ok_or("trmc build failed")?;
        assert!(heap.iter().all(|c| c.1 == 1 && !c.2));
        assert_eq!(read_val_mirror(&heap, frames.len() + 1, root), Some(direct));
    }

    let good_mod = build_zir_trmc_record_module(false)?;
    let cands = detect_trmc_candidates(&good_mod);
    assert_eq!(cands.len(), 1);
    assert_eq!(cands[0].hole_field_index, 2);
    let (_, lowered) = lower_trmc_module(&good_mod)?;
    assert_eq!(lowered.len(), 1);
    assert_eq!(lowered[0].zero_init_op, TrmcHoleOp::BoxAllocZeroed);
    assert_eq!(lowered[0].write_hole_op, TrmcHoleOp::WriteHoleSlot);
    assert!(lowered[0].abort_drop_safe);
    assert!(detect_trmc_candidates(&build_zir_trmc_record_module(true)?).is_empty());

    let input: Vec<i64> = (1..=32).collect();
    for op in [
        ValueHoleOp::MapAffine { scale: 3, bias: 5 },
        ValueHoleOp::FilterAtLeast { threshold: 17 },
        ValueHoleOp::MapFallible {
            bias: 1,
            abort_on: 12,
            fail_atom_id: 77,
        },
    ] {
        let prog = ValueHoleProgram {
            op,
            input_unique: true,
            frame_callable_step: true,
        };
        let ref_res = eval_trmc_reference(&input, prog);
        let mut cells = make_nodes(&input);
        let vh = eval_trmc_value_hole(&mut cells, Some(0), prog);
        assert_eq!(vh.outcome, ref_res.outcome);
        assert_eq!(vh.stats.max_stack_depth, 1);
        assert_eq!(vh.stats.live_objects, 0);
        assert!(vh.stats.frame_sentinel_verified);
    }
    Ok(())
}

#[test]
fn test_four_way_stripped_aot_elf_parity_and_zero_leak() -> TestRes {
    let src = r#"type RecChain = #nil | (int, int, RecChain, int);
build_chain(n: int) -> RecChain =
  if n <= 0 then #nil else (n, n * 2, build_chain(n - 1), n + 3);
sum_chain(xs: RecChain, acc: int) -> int = match xs {
  #nil -> acc, (a, b, rest, c) -> sum_chain(rest, acc + a + b + c)
};
main() -> int { xs = build_chain(24); sum_chain(xs, 0) }"#;
    let mut unit = compile_source_with_mode(
        "lean_trmc_rec_4way.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);

    let expected = 1272_i64;
    let rep = verify_unit_differential("lean_trmc_rec_4way", &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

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
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);

    let elf_path = std::env::temp_dir().join(format!(
        "zed_lean_trmc_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success());
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

#[test]
fn test_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let rep_alloc = check_scaling(
        "trmc_record_dest_passing_alloc_1x_8x",
        512,
        3,
        |n| {
            (0..n as i64)
                .map(|i| RecSpec(1, vec![i, i + 1], vec![i + 2]))
                .collect::<Vec<_>>()
        },
        |frames| {
            let (heap, root) = trmc_build_mirror(frames, 0).expect("trmc build");
            assert_eq!(heap.len(), frames.len());
            black_box((heap.len(), root))
        },
    )?;
    assert_pmu_linear(&rep_alloc, BytesExpectation::MustAllocate)?;

    let rep_zero = check_scaling_fresh(
        "trmc_unique_rc1_in_place_zero_alloc_1x_8x",
        1_024,
        3,
        |n| make_nodes(&(0..n as i64).collect::<Vec<_>>()),
        |mut cells| {
            let prog = ValueHoleProgram {
                op: ValueHoleOp::MapAffine { scale: 3, bias: 1 },
                input_unique: true,
                frame_callable_step: true,
            };
            let (head, stats) =
                eval_trmc_value_hole_in_place(&mut cells, Some(0), prog).expect("ok");
            assert_eq!(stats.heap_cell_allocs, 0);
            assert_eq!(stats.max_stack_depth, 1);
            black_box((cells, head, stats.in_place_reuses))
        },
    )?;
    assert_pmu_linear(&rep_zero, BytesExpectation::ExpectZero)?;

    let neg_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| black_box((0..n as i64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        160,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    let quad_ok = match neg_quad {
        Err(BenchError::WorkLimitExceeded { .. }) => true,
        Ok(rep) => matches!(
            rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 }),
            Err(BenchError::WorkLimitExceeded { .. })
        ),
        _ => false,
    };
    assert!(quad_ok);

    let mut bad = vec![
        HeapCell(1, 2, false, 0, vec![SlotVal::UnitHole]),
        HeapCell(1, 1, false, 0, vec![SlotVal::Scalar(7)]),
        HeapCell(1, 1, false, 0, vec![SlotVal::UnitHole]),
        HeapCell(1, 1, true, 0, vec![SlotVal::UnitHole]),
    ];
    assert!(!write_hole_slot(&mut bad, 0, 0, SlotVal::Scalar(1)));
    assert!(!write_hole_slot(&mut bad, 1, 0, SlotVal::Scalar(2)));
    assert!(!write_hole_slot(&mut bad, 2, 0, SlotVal::Ptr(2)));
    assert!(!write_hole_slot(&mut bad, 3, 0, SlotVal::Scalar(3)));
    assert!(!write_hole_slot(&mut bad, 2, 1, SlotVal::Scalar(4)));
    Ok(())
}
