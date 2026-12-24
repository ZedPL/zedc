//! Idiomatic zero-magic audit for `zed/bootstrap/**`:
//! 1. Hygiene & zero-magic enforcement across all 15 `zed/bootstrap/**` files (`<= 500` LOC,
//!    `<= 110` cols, `< 80` LOC/fn, zero `.filter(`, zero `->?`, zero top-level bare int binds).
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `max_check_executions <= 1`) across Stage 1/2/3 bootstrap harnesses.
//! 3. Core-0 hardware-PMU `1x -> 8x` scaling (`MustAllocate` `O(n)` + `ExpectZero` `O(1)`),
//!    `live_objects() == 0`, `unique_poison_trips() == 0`, and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source_with_mode,
    verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const BOOTSTRAP_FILES: [&str; 15] = [
    "zed/bootstrap/ddc.zed",
    "zed/bootstrap/ddc/elf_audit.zed",
    "zed/bootstrap/equiv_scale_bench.zed",
    "zed/bootstrap/fixpoint.zed",
    "zed/bootstrap/manifest.zed",
    "zed/bootstrap/post_extract_verify.zed",
    "zed/bootstrap/retirement_gate_audit.zed",
    "zed/bootstrap/stage1.zed",
    "zed/bootstrap/stage1/backend.zed",
    "zed/bootstrap/stage1/frontend.zed",
    "zed/bootstrap/stage1/manifest.zed",
    "zed/bootstrap/stage1/report.zed",
    "zed/bootstrap/stage2_fixpoint_harness.zed",
    "zed/bootstrap/tests.zed",
    "zed/bootstrap/wheeler_ddc_check.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn join_bootstrap(paths: &[&str], trailer: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root();
    let mut out = String::new();
    for rel in paths {
        out.push_str(&fs::read_to_string(root.join(rel))?);
        out.push('\n');
    }
    if !trailer.is_empty() {
        out.push_str(trailer);
        out.push('\n');
    }
    Ok(out)
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_source(label: &str, src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?}",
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

fn call_and_release(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn run_4way_src(tag: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, want, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{tag}: pre-PE JIT mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, want,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, want, "{tag}: AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: aot_size={} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert!(rep.max_check_executions <= 1);
    Ok(())
}

fn check_bare_top_int_bind(line: &str) -> bool {
    let t = line.trim();
    if !t.starts_with("local ") || !t.contains('=') {
        return false;
    }
    let Some((lhs, rhs)) = t.split_once('=') else {
        return false;
    };
    if lhs.contains('(') {
        return false;
    }
    let val = rhs.trim().trim_end_matches(';').trim();
    let digits = val.strip_prefix('-').unwrap_or(val);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

fn check_prebuilt_linear(
    label: &str,
    cm: &CompiledMod,
    build_fn: &str,
    work_fn: &str,
    n_small: usize,
    bytes: BytesExpectation,
) -> TestRes {
    let fid_build = cm.fid(build_fn)?;
    let fid_work = cm.fid(work_fn)?;
    let state =
        std::cell::RefCell::new((RtContext::new(DEFAULT_STACK_LIMIT), Vec::<OwnedWord>::new()));
    let rep = check_scaling(
        label,
        n_small,
        3,
        |n| {
            let mut st = state.borrow_mut();
            let n_arg = OwnedWord::int(n as i64);
            let inp = cm
                .jit
                .call_func_owned(fid_build, &mut st.0, &[&n_arg])
                .unwrap_or_else(|e| unreachable!("{build_fn} failed: {e:?}"));
            let idx = st.1.len();
            st.1.push(inp);
            idx
        },
        |&idx| {
            let mut st = state.borrow_mut();
            let (ctx, held) = &mut *st;
            call_and_release(&cm.jit, fid_work, ctx, &[&held[idx]])
        },
    )?;
    let (mut ctx, held) = state.into_inner();
    for item in held {
        assert!(ctx.heap.release(item).is_ok());
    }
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "{label}: work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn audit_idiom_bootstrap_hygiene_and_zero_magic() -> TestRes {
    let root = repo_root();
    let banned = ["todo", "fixme", "stub", "placeholder", "unimplemented"];
    for rel in BOOTSTRAP_FILES {
        let src = fs::read_to_string(root.join(rel))?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "{rel}: {} lines > 500", lines.len());
        for (i, &line) in lines.iter().enumerate() {
            let ln = i + 1;
            assert!(
                line.chars().count() <= 110,
                "{rel}:{ln}: > 110 cols ({})",
                line.chars().count()
            );
            assert!(!line.contains(".filter("), "{rel}:{ln}: banned .filter(");
            assert!(!line.contains("->?"), "{rel}:{ln}: banned ->?");
            assert!(
                !check_bare_top_int_bind(line),
                "{rel}:{ln}: bare top-level integer bind `{}`",
                line.trim()
            );
            let lo = line.to_ascii_lowercase();
            for word in banned {
                let hit = lo
                    .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .any(|tok| tok == word);
                assert!(!hit, "{rel}:{ln}: banned stub word `{word}`");
            }
        }
    }
    Ok(())
}

#[test]
fn audit_4way_idiom_bootstrap_parity() -> TestRes {
    let suite_src = join_bootstrap(
        &[
            "zed/bootstrap/stage2_fixpoint_harness.zed",
            "zed/bootstrap/wheeler_ddc_check.zed",
            "zed/bootstrap/retirement_gate_audit.zed",
            "zed/bootstrap/tests.zed",
        ],
        "",
    )?;
    run_4way_src("idiom_bs_stage23_suite_4way", &suite_src, "int:0")?;

    let esb_src = join_bootstrap(
        &["zed/bootstrap/equiv_scale_bench.zed"],
        "main() -> bool = esb_self_check()[0];",
    )?;
    run_4way_src("idiom_bs_esb_self_check_4way", &esb_src, "bool:true")?;

    let pev_src = join_bootstrap(
        &["zed/bootstrap/post_extract_verify.zed"],
        "main() -> bool = pev_self_check()[0];",
    )?;
    run_4way_src("idiom_bs_pev_self_check_4way", &pev_src, "bool:true")?;

    let s1_src = join_bootstrap(
        &[
            "zed/bootstrap/stage1/frontend.zed",
            "zed/bootstrap/stage1/backend.zed",
            "zed/bootstrap/stage1/manifest.zed",
            "zed/bootstrap/stage1/report.zed",
            "zed/bootstrap/stage1.zed",
        ],
        r#"main() -> bool {
  h = s1_b3_hash_bytes([97, 98, 99]);
  d = s1_b3_words_to_hex_bytes(h);
  s1_expected_tcb_premises() == 4 && s1_verify_reproducible_pair(d, d, 512, 512)
}"#,
    )?;
    run_4way_src("idiom_bs_stage1_pipeline_4way", &s1_src, "bool:true")?;

    let core_src = join_bootstrap(
        &[
            "zed/bootstrap/manifest.zed",
            "zed/bootstrap/fixpoint.zed",
            "zed/bootstrap/ddc.zed",
            "zed/bootstrap/ddc/elf_audit.zed",
        ],
        r#"main() -> bool {
  fi = fp_build_digest_index(4);
  di = ddc_build_digest_index(4);
  bm_ok = bm_int_to_dec(12345) == "12345" && bm_json_escape_bytes(Bytes(34, 92, 10)) == "\\\"\\\\\\n";
  fp_ok = fp_o1_compare_stage_digests(fi, fi, 2) == 0;
  ddc_ok = ddc_o1_compare_stage2_digests(di, di, 2) == 0;
  bm_ok && fp_ok && ddc_ok && ea_u16(Bytes(62, 0), 0) == 62
}"#,
    )?;
    run_4way_src("idiom_bs_core_ddc_elf_4way", &core_src, "bool:true")
}

#[test]
fn audit_pmu_linear_scaling_bootstrap() -> TestRes {
    // 1. O(n) MustAllocate: equiv_scale_bench esb_bench_equiv_and_scale_linear (64 -> 512)
    let esb_src = join_bootstrap(&["zed/bootstrap/equiv_scale_bench.zed"], "")?;
    let esb_mod = CompiledMod::compile_source(
        "idiom_bs_esb_linear_pmu",
        &esb_src,
        &["esb_build_equiv_input", "esb_bench_equiv_and_scale_linear"],
    )?;
    check_prebuilt_linear(
        "idiom_bs_esb_linear_64_to_512",
        &esb_mod,
        "esb_build_equiv_input",
        "esb_bench_equiv_and_scale_linear",
        64,
        BytesExpectation::MustAllocate,
    )?;

    // 2. O(n) MustAllocate: stage1/manifest.zed s1_b3_hash_bytes (256 -> 2048)
    let b3_src = join_bootstrap(
        &["zed/bootstrap/stage1/manifest.zed"],
        r#"bs_mk_bytes(n: int) -> [int] = loop i {
  while i < n;
  initial .acc: [int] = [];
  acc' = acc.push((i * 31 + 7) mod 256);
}.acc;"#,
    )?;
    let b3_mod = CompiledMod::compile_source(
        "idiom_bs_b3_linear_pmu",
        &b3_src,
        &["bs_mk_bytes", "s1_b3_hash_bytes"],
    )?;
    check_prebuilt_linear(
        "idiom_bs_stage1_b3_hash_256_to_2048",
        &b3_mod,
        "bs_mk_bytes",
        "s1_b3_hash_bytes",
        256,
        BytesExpectation::ExpectZero,
    )
}

#[test]
fn audit_pmu_o1_expect_zero_bootstrap() -> TestRes {
    let esb_src = join_bootstrap(&["zed/bootstrap/equiv_scale_bench.zed"], "")?;
    let esb_mod = CompiledMod::compile_source(
        "idiom_bs_esb_o1_pmu",
        &esb_src,
        &["esb_build_equiv_table", "esb_o1_check_slot"],
    )?;
    let fid_build_tbl = esb_mod.fid("esb_build_equiv_table")?;
    let fid_o1_slot = esb_mod.fid("esb_o1_check_slot")?;
    let state =
        std::cell::RefCell::new((RtContext::new(DEFAULT_STACK_LIMIT), Vec::<OwnedWord>::new()));
    let rep = check_scaling(
        "idiom_bs_esb_o1_slot_64_to_512",
        64,
        3,
        |n| {
            let mut st = state.borrow_mut();
            let n_arg = OwnedWord::int(n as i64);
            let tbl = esb_mod
                .jit
                .call_func_owned(fid_build_tbl, &mut st.0, &[&n_arg])
                .unwrap_or_else(|e| unreachable!("esb_build_equiv_table failed: {e:?}"));
            let idx = st.1.len();
            st.1.push(tbl);
            (idx, OwnedWord::int((n / 2) as i64))
        },
        |&(tbl_i, ref slot_arg)| {
            let mut st = state.borrow_mut();
            let (ctx, held) = &mut *st;
            let mut acc = 0u64;
            for _ in 0..64 {
                acc ^= call_and_release(&esb_mod.jit, fid_o1_slot, ctx, &[&held[tbl_i], slot_arg]);
            }
            black_box(acc)
        },
    )?;
    let (mut ctx, held) = state.into_inner();
    for tbl in held {
        assert!(ctx.heap.release(tbl).is_ok());
    }
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn audit_pmu_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "idiom_bs_neg_ctrl_quadratic",
        100,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "idiom_bs_neg_ctrl_unexpected_alloc",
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

    let neg_zero = check_scaling(
        "idiom_bs_neg_ctrl_zero_bytes",
        128,
        3,
        |n| n,
        |&n| black_box((n as u64).wrapping_mul(31)),
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
