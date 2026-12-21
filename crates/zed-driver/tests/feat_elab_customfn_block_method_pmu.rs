//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//! < 1 MB`, `debug_bytes == 0`, `0` compiler symbols, `ZED_RT_ASSERT_UNIQUE=1`,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), fail-closed negative tests, and
//! Core-0 Hardware-PMU `1x -> 8x` scaling (`<= 9.0x` + negative controls) for:
//!
//! 1. `RemapReducerKind::CustomFn` on `as`/`into` remaps (named pure reducer, capturing closure,
//!    exact multi-key grouping, failure-atom propagation `#overflow`/`#empty`, Perceus RC=1).
//! 2. Block-local `Decl::Method` (zero-capture, lexical capture, multi-receiver dispatch,
//!    top-level and nested-block shadowing, forward reference, self/mutual recursion).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn verify_four_way_int(tag: &str, src: &str, expected: i64) -> TestRes {
    let canon = format!("int:{expected}");
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, canon, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, canon,
        "[{tag}] pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, canon,
        "[{tag}] post-PE JIT mismatch"
    );

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned = jit.call_entry_owned(&mut ctx)?;
    assert_eq!(owned.as_int(), Some(expected), "[{tag}] JIT value mismatch");
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "[{tag}] unique poison trips"
    );

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin = std::env::temp_dir().join(format!(
        "zed_feat_cfn_bm_{tag}_{}_{seq}",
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
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF too large: {}",
        audit.total_bytes
    );
    let run = Command::new(&built.binary.path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), canon);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn compile_jit_funcs(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<zed_zir::FuncId>), Box<dyn Error>> {
    let cu: CompiledUnit = compile_source_with_mode(
        "feat_elab_customfn_block_method_pmu.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let mut interner = cu.interner;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&cu.staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mixed residual")?;
    let (opt_mod, _) = zed_driver::middle_end::optimize_residual(
        &mixed.residual.residual_module,
        &interner,
        MiddleEndLevel::Release,
    )?;
    let (module, rc_plan) = opt_mod.unwrap_or_else(|| {
        (
            mixed.residual.residual_module.clone(),
            mixed.residual.residual_rc_plan.clone(),
        )
    });
    let mut fids = Vec::with_capacity(names.len());
    for &name in names {
        let fid = module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| interner.resolve(f.name) == Some(name))
            .map(|(id, _)| id)
            .ok_or_else(|| format!("missing func `{name}`"))?;
        fids.push(fid);
    }
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fids))
}

#[test]
fn custom_fn_remap_grouping_and_failure_atom_propagation_four_way() -> TestRes {
    let src = r#"
pure_comb(a: int, b: int) -> int = a * 10 + b;

capped_add(a: int, b: int) -> int | #overflow =
  if a + b > 50 then #overflow else a + b;

main() -> int {
  m = { 0 -> 1, 1 -> 2, 2 -> 3, 3 -> 4, 4 -> 5 };
  g = (m as k -> v into (k mod 2) -> v >< pure_comb) else #empty -> m;
  g0 = g[0] else #notFound -> -1;
  g1 = g[1] else #notFound -> -1;

  bias = 2;
  clos = (a: int, b: int) -> a * bias + b;
  gc = (m as k -> v into (k mod 2) -> v >< clos) else #empty -> m;
  c0 = gc[0] else #notFound -> -1;

  m_fall = { 0 -> 20, 1 -> 10, 2 -> 35, 3 -> 15, 4 -> 10, 5 -> 5 };
  gf = (m_fall as k -> v into (k mod 2) -> v >< capped_add) else #empty -> ({ 0 -> 0 });
  f0 = (gf[0] else #notFound -> -1) else #overflow -> 999;
  f1 = (gf[1] else #notFound -> -1) else #overflow -> 999;

  empty_m: Map(int, int) = Map();
  ge = (empty_m as k -> v into k -> v >< pure_comb) else #empty -> ({ 0 -> 7 });
  e0 = ge[0] else #notFound -> 7;

  nested = { 0 -> { 10 -> 1, 11 -> 2 }, 2 -> { 10 -> 3, 11 -> 4 } };
  gn = (nested as k1 -> k2 -> v into k2 -> (k1 mod 2) -> v >< pure_comb) else #empty -> nested;
  n10 = (gn[10] else #notFound -> ({ 0 -> -1 }))[0] else #notFound -> -1;

  g0 * 100000 + g1 * 1000 + c0 * 100 + f0 + f1 * 10 + e0 + n10
}
"#;
    // g0 = 135, g1 = 24, c0 = 15, f0 = 999 (#overflow short-circuit), f1 = 30, e0 = 7, n10 = 13
    verify_four_way_int("customfn_atoms_4way", src, 13_526_819)
}

#[test]
fn block_local_method_scoping_shadowing_dispatch_and_rec_four_way() -> TestRes {
    let src = r#"
struct Vec2 { x: int, y: int }

int.bump() -> int = this + 1;

eval_methods(seed: int, factor: int) -> int {
  top_val = seed.bump();
  inner_val = {
    int.scale_add(d: int) -> int = this * factor + d;
    int.shadow_param(factor: int) -> int = this * factor + 1;
    Vec2.bump() -> int = this.x * 10 + this.y;
    a = seed.bump();
    b = seed.scale_add(5);
    sp = seed.shadow_param(10);
    v = Vec2(x: 3, y: 4);
    c = v.bump();
    sib1 = {
      int.local_only() -> int = this + 100;
      seed.local_only()
    };
    sib2 = {
      int.local_only() -> int = this + 200;
      seed.local_only()
    };
    a + b + sp + c + sib1 + sib2
  };
  after_inner = seed.bump();
  int.fact_rec(n: int) -> int =
    if n <= 0 then this else (this * n).fact_rec(n - 1);
  f = 1.fact_rec(4);
  top_val * 100000 + inner_val * 10 + after_inner + f
}

main() -> int = eval_methods(2, 3);
"#;
    // top_val = 3
    // inner: a=3, b=2*3+5=11, sp=2*10+1=21, c=34, sib1=102, sib2=202 -> inner_val = 373
    // after_inner = 3
    // f = 24
    // total = 300000 + 3730 + 3 + 24 = 303757
    verify_four_way_int("block_method_shadow_4way", src, 303_757)
}

#[test]
fn custom_fn_remap_fail_closed_negative_tests() -> TestRes {
    // 1. Invalid reducer arity (1-arg function instead of binary `(T, T) -> T`).
    let bad_arity = r#"
unary(a: int) -> int = a + 1;
main() -> int {
  m = { 0 -> 1, 1 -> 2 };
  g = (m as k -> v into (k mod 2) -> v >< unary) else #empty -> m;
  g[0] else #notFound -> 0
}
"#;
    let cu_arity = compile_source_with_mode(
        "neg_bad_arity.zed",
        bad_arity,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        cu_arity.has_errors(),
        "expected type error for unary CustomFn reducer"
    );

    // 2. Invalid reducer parameter types `(Utf8String, Utf8String) -> Utf8String` on `int` values.
    let bad_param_ty = r#"
join_str(a: Utf8String, b: Utf8String) -> Utf8String = a ++ b;
main() -> int {
  m = { 0 -> 1, 1 -> 2 };
  g = (m as k -> v into (k mod 2) -> v >< join_str) else #empty -> m;
  g[0] else #notFound -> 0
}
"#;
    let cu_ty = compile_source_with_mode(
        "neg_bad_param_ty.zed",
        bad_param_ty,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        cu_ty.has_errors(),
        "expected type error for mismatched-type CustomFn reducer"
    );

    // 3. Unhandled `#empty` failure atom on `CustomFn` remap.
    let unhandled_empty = r#"
comb(a: int, b: int) -> int = a + b;
main() -> Map(int, int) {
  m = { 0 -> 1, 1 -> 2 };
  m as k -> v into (k mod 2) -> v >< comb
}
"#;
    let cu_empty = compile_source_with_mode(
        "neg_unhandled_empty.zed",
        unhandled_empty,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        cu_empty.has_errors(),
        "expected totality error for unhandled #empty atom"
    );

    // 4. Unhandled reducer failure atom `#overflow` on fallible `CustomFn` remap.
    let unhandled_overflow = r#"
capped(a: int, b: int) -> int | #overflow =
  if a + b > 10 then #overflow else a + b;
main() -> int {
  m = { 0 -> 6, 2 -> 7 };
  g = (m as k -> v into (k mod 2) -> v >< capped) else #empty -> ({ 0 -> 0 });
  g[0] else #notFound -> 0
}
"#;
    let cu_ovf = compile_source_with_mode(
        "neg_unhandled_overflow.zed",
        unhandled_overflow,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        cu_ovf.has_errors(),
        "expected totality error for unhandled #overflow atom from CustomFn reducer"
    );
    Ok(())
}

#[test]
fn custom_fn_remap_pmu_linear_scaling() -> TestRes {
    let src = r#"
comb(a: int, b: int) -> int = (a * 3 + b) mod 1000003;

build_map(i: int, n: int, acc: Map(int, int)) -> Map(int, int) =
  if i >= n then acc else build_map(i + 1, n, acc.set(i, i));

mk_map(n: int) -> Map(int, int) = build_map(1, n, { 0 -> 0 });

hot_remap(xs: Map(int, int)) -> int {
  m = (xs as k -> v into (k mod 16) -> v >< comb) else #empty -> xs;
  m[0] else #notFound -> 0
}

main(m: MainArgs) -> int = m.args.len;
"#;
    let (jit, fids) = compile_jit_funcs(src, &["mk_map", "hot_remap"])?;
    let (mk_fid, hot_fid) = (fids[0], fids[1]);
    let rep = check_scaling(
        "feat_customfn_remap_pmu",
        256,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_word = OwnedWord::int(n as i64);
            let map_word = jit
                .call_func_owned(mk_fid, &mut ctx, &[&n_word])
                .unwrap_or_else(|_| OwnedWord::int(0));
            RefCell::new((ctx, map_word))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (ctx, map_word) = &mut *guard;
            let out = jit
                .call_func_owned(hot_fid, ctx, &[map_word])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio <= 9.0,
        "custom_fn remap scaling exceeded 9.0x preferred cap: {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn block_local_method_pmu_linear_scaling() -> TestRes {
    let src = r#"
hot_local_method(n: int, stride: int) -> int {
  int.mix(k: int) -> int = (this * 3 + k + stride) mod 1000003;
  loop i {
    initial .acc = 1;
    while i < n;
    acc' = acc.mix(i);
  }.acc
}

main(m: MainArgs) -> int = m.args.len;
"#;
    let (jit, fids) = compile_jit_funcs(src, &["hot_local_method"])?;
    let hot_fid = fids[0];
    let rep = check_scaling(
        "feat_block_local_method_pmu",
        1024,
        3,
        |n| {
            let ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            RefCell::new((ctx, OwnedWord::int(n as i64), OwnedWord::int(7)))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (ctx, n_w, s_w) = &mut *guard;
            let out = jit
                .call_func_owned(hot_fid, ctx, &[n_w, s_w])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            black_box(v)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio <= 9.0,
        "block-local method scaling exceeded 9.0x preferred cap: {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not fail closed: {quad:?}"
    );

    let leak = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        leak.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_as_o1 = check_scaling(
        "neg_ctrl_sublinear_violation",
        1024,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_as_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
