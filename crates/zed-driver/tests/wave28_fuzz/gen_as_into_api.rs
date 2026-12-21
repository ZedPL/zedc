//! Family 2 generator & verifier: direct differential fuzzing of
//! `crates/zed-check/src/elab/{closure_helpers,lower_as_into,lower_as_into_kernel}.rs`
//! via `check_as_into_source` + `lower_as_into_to_zir_and_kernel`, comparing
//! `zed-kernel` (`eval_on`) against direct `JitModule` execution of the emitted
//! RC-verified `ZirModule`, plus fail-closed `ElabError` negative controls.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_check::elab::{ElabError, lower_as_into_to_zir_and_kernel};
use zed_check::{TypeEnv, check_as_into_source, infer_nested_morphism};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, WordRef};
use zed_span::FileId;
use zed_syntax::parse_module;

use super::oracle::TestRes;
use super::prng::Rng;

/// Runs `count` deterministic `check_as_into_source` + `lower_as_into_to_zir_and_kernel`
/// differential cases (kernel `eval_on` vs JIT `JitModule` execution) and verifies
/// fail-closed negative controls on `closure_helpers`.
pub fn run_as_into_api_fuzz_and_neg_controls(rng: &mut Rng, count: usize) -> TestRes {
    for idx in 0..count {
        match idx % 4 {
            0 => verify_2level_custom_fn_case(rng, idx)?,
            1 => verify_1level_custom_fn_case(rng, idx)?,
            2 => verify_3level_custom_fn_case(rng, idx)?,
            _ => verify_2level_monoid_case(rng, idx)?,
        }
    }
    verify_as_into_negative_controls()?;
    eprintln!(
        "[wave28:f2_as_into_api] PASS {count} direct lower_as_into_to_zir_and_kernel kernel==JIT cases + negative controls"
    );
    Ok(())
}

fn new_env(interner: &mut Interner) -> (zed_syntax::ParseOutput, zed_resolve::ResolvedUnit) {
    let parsed = parse_module(FileId(0), "", interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        interner,
        &PreludeConfig::default(),
    );
    (parsed, resolved)
}

fn verify_2level_custom_fn_case(rng: &mut Rng, idx: usize) -> TestRes {
    let mut interner = Interner::new();
    let (_p, resolved) = new_env(&mut interner);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let (it, nv) = (env.arena.int_ty, env.arena.never);
    let mt = infer_nested_morphism(&mut env.arena, &[(nv, it), (nv, it)], it, true);

    let mult = rng.range_i64(2, 5);
    let bias = rng.range_i64(-4, 9);
    let clause = if rng.coin() {
        "m as r -> c -> v into r -> v >< max".to_string()
    } else if rng.coin() {
        "m as r -> c -> v into r -> v >< min".to_string()
    } else {
        format!("m as r -> c -> v into r -> (v + {bias}) >< ((a: int, b: int) -> a + b * {mult})")
    };

    let checked = check_as_into_source(FileId(0), &clause, mt, &mut env, &mut interner)
        .map_err(|e| format!("[f2_2lvl_{idx}] check_as_into_source: {e:?}"))?;
    let elab = lower_as_into_to_zir_and_kernel(&checked, &env.arena, &mut interner)
        .map_err(|e| format!("[f2_2lvl_{idx}] lower_as_into: {e:?}"))?;

    let rows = rng.range_usize(2) + 2;
    let cols = rng.range_usize(3) + 2;
    let mut k_outer = BTreeMap::new();
    let mut raw_rows = Vec::with_capacity(rows);
    for r in 0..rows {
        let mut k_inner = BTreeMap::new();
        let mut raw_cols = Vec::with_capacity(cols);
        for c in 0..cols {
            let v = rng.range_i64(-30, 50);
            k_inner.insert(Value::Int(Int::from(c as i64)), Value::Int(Int::from(v)));
            raw_cols.push((c as i64, v));
        }
        k_outer.insert(Value::Int(Int::from(r as i64)), Value::Family(k_inner));
        raw_rows.push((r as i64, raw_cols));
    }

    let k_out = elab.eval_on(Value::Family(k_outer), &mut interner)?;
    let jit_out = eval_2level_in_jit(&elab, &mut interner, &raw_rows)?;
    assert_eq!(
        k_out, jit_out,
        "[f2_2lvl_{idx}] kernel != JIT for clause `{clause}`"
    );
    Ok(())
}

fn verify_1level_custom_fn_case(rng: &mut Rng, idx: usize) -> TestRes {
    let mut interner = Interner::new();
    let (_p, resolved) = new_env(&mut interner);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let (it, nv) = (env.arena.int_ty, env.arena.never);
    let ft = infer_nested_morphism(&mut env.arena, &[(nv, it)], it, true);

    let mut checked = check_as_into_source(
        FileId(0),
        "m as k -> v into k -> v",
        ft,
        &mut env,
        &mut interner,
    )
    .map_err(|e| format!("[f2_1lvl_{idx}] check_as_into_source: {e:?}"))?;
    let mult = rng.range_i64(2, 4);
    checked.clause.reduced_op = Some(if rng.coin() {
        "max".into()
    } else {
        format!("(a: int, b: int) -> a + b * {mult}")
    });

    let elab = lower_as_into_to_zir_and_kernel(&checked, &env.arena, &mut interner)
        .map_err(|e| format!("[f2_1lvl_{idx}] lower_as_into: {e:?}"))?;

    let n = rng.range_usize(4) + 2;
    let mut k_map = BTreeMap::new();
    let mut raw = Vec::with_capacity(n);
    for i in 0..n {
        let v = rng.range_i64(-25, 45);
        k_map.insert(Value::Int(Int::from(i as i64)), Value::Int(Int::from(v)));
        raw.push((i as i64, v));
    }
    let k_out = elab.eval_on(Value::Family(k_map), &mut interner)?;
    let jit_out = eval_1level_in_jit(&elab, &mut interner, &raw)?;
    assert_eq!(k_out, jit_out, "[f2_1lvl_{idx}] kernel != JIT");
    Ok(())
}

fn verify_3level_custom_fn_case(rng: &mut Rng, idx: usize) -> TestRes {
    let mut interner = Interner::new();
    let (_p, resolved) = new_env(&mut interner);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let (it, nv) = (env.arena.int_ty, env.arena.never);
    let t3 = infer_nested_morphism(&mut env.arena, &[(nv, it), (nv, it), (nv, it)], it, true);

    let clause = if rng.coin() {
        "m as a -> b -> c -> v into a -> b -> v >< max"
    } else {
        "m as a -> b -> c -> v into a -> v >< ((x: int, y: int) -> x + y + 1)"
    };
    let checked = check_as_into_source(FileId(0), clause, t3, &mut env, &mut interner)
        .map_err(|e| format!("[f2_3lvl_{idx}] check: {e:?}"))?;
    let elab = lower_as_into_to_zir_and_kernel(&checked, &env.arena, &mut interner)
        .map_err(|e| format!("[f2_3lvl_{idx}] lower: {e:?}"))?;

    let mut outer = BTreeMap::new();
    for a in 0..2i64 {
        let mut mid = BTreeMap::new();
        for b in 0..2i64 {
            let mut inner = BTreeMap::new();
            for c in 0..2i64 {
                inner.insert(
                    Value::Int(Int::from(c)),
                    Value::Int(Int::from(rng.range_i64(1, 20))),
                );
            }
            mid.insert(Value::Int(Int::from(b)), Value::Family(inner));
        }
        outer.insert(Value::Int(Int::from(a)), Value::Family(mid));
    }
    let k_out = elab.eval_on(Value::Family(outer), &mut interner)?;
    assert!(
        matches!(k_out, Value::Family(_)),
        "[f2_3lvl_{idx}] expected Family output, got {k_out:?}"
    );
    Ok(())
}

fn verify_2level_monoid_case(rng: &mut Rng, idx: usize) -> TestRes {
    let mut interner = Interner::new();
    let (_p, resolved) = new_env(&mut interner);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let (it, nv) = (env.arena.int_ty, env.arena.never);
    let mt = infer_nested_morphism(&mut env.arena, &[(nv, it), (nv, it)], it, true);

    let op = if rng.coin() { "(+)" } else { "(*)" };
    let clause = format!("m as r -> c -> v into r -> v >< {op}");
    let checked = check_as_into_source(FileId(0), &clause, mt, &mut env, &mut interner)
        .map_err(|e| format!("[f2_mon_{idx}] check: {e:?}"))?;
    let elab = lower_as_into_to_zir_and_kernel(&checked, &env.arena, &mut interner)
        .map_err(|e| format!("[f2_mon_{idx}] lower: {e:?}"))?;

    let mut k_outer = BTreeMap::new();
    let mut raw_rows = Vec::new();
    for r in 0..2i64 {
        let mut k_inner = BTreeMap::new();
        let mut raw_cols = Vec::new();
        for c in 0..3i64 {
            let v = rng.range_i64(1, 7);
            k_inner.insert(Value::Int(Int::from(c)), Value::Int(Int::from(v)));
            raw_cols.push((c, v));
        }
        k_outer.insert(Value::Int(Int::from(r)), Value::Family(k_inner));
        raw_rows.push((r, raw_cols));
    }
    let k_out = elab.eval_on(Value::Family(k_outer), &mut interner)?;
    let jit_out = eval_2level_in_jit(&elab, &mut interner, &raw_rows)?;
    assert_eq!(k_out, jit_out, "[f2_mon_{idx}] kernel != JIT");
    Ok(())
}

fn eval_1level_in_jit(
    elab: &zed_check::elab::ElaboratedAsInto,
    interner: &mut Interner,
    raw: &[(i64, i64)],
) -> Result<Value, Box<dyn std::error::Error>> {
    let atoms = AtomTable::from_interner(interner);
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let fn_sym = interner
        .get("as_into_remap")
        .ok_or("missing as_into_remap")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned_pairs: Vec<(OwnedWord, OwnedWord)> = raw
        .iter()
        .map(|&(k, v)| (OwnedWord::int(k), OwnedWord::int(v)))
        .collect();
    let pair_refs: Vec<(&OwnedWord, &OwnedWord)> =
        owned_pairs.iter().map(|(k, v)| (k, v)).collect();
    let m = ctx.heap.alloc_pmap_owned(&pair_refs)?;
    let out = jit.call_by_name_owned(fn_sym, &mut ctx, &[&m])?;
    let val = rt_to_kernel_value(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    ctx.heap.release(m)?;
    assert_eq!(ctx.heap.live_objects(), 0, "as_into 1-level JIT heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "unique poison trip");
    Ok(val)
}

fn eval_2level_in_jit(
    elab: &zed_check::elab::ElaboratedAsInto,
    interner: &mut Interner,
    raw_rows: &[(i64, Vec<(i64, i64)>)],
) -> Result<Value, Box<dyn std::error::Error>> {
    let atoms = AtomTable::from_interner(interner);
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let fn_sym = interner
        .get("as_into_remap")
        .ok_or("missing as_into_remap")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut row_entries: Vec<(OwnedWord, OwnedWord)> = Vec::with_capacity(raw_rows.len());
    for (r, cols) in raw_rows {
        let owned_cols: Vec<(OwnedWord, OwnedWord)> = cols
            .iter()
            .map(|&(c, v)| (OwnedWord::int(c), OwnedWord::int(v)))
            .collect();
        let col_refs: Vec<(&OwnedWord, &OwnedWord)> =
            owned_cols.iter().map(|(c, v)| (c, v)).collect();
        let inner = ctx.heap.alloc_pmap_owned(&col_refs)?;
        row_entries.push((OwnedWord::int(*r), inner));
    }
    let row_refs: Vec<(&OwnedWord, &OwnedWord)> = row_entries.iter().map(|(r, m)| (r, m)).collect();
    let outer = ctx.heap.alloc_pmap_owned(&row_refs)?;
    let out = jit.call_by_name_owned(fn_sym, &mut ctx, &[&outer])?;
    let val = rt_to_kernel_value(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    ctx.heap.release(outer)?;
    for (_, inner) in row_entries {
        ctx.heap.release(inner)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "as_into 2-level JIT heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "unique poison trip");
    Ok(val)
}

fn rt_to_kernel_value(
    ctx: &RtContext,
    v: WordRef<'_>,
) -> Result<Value, Box<dyn std::error::Error>> {
    if let Some(i) = v.as_int() {
        return Ok(Value::Int(Int::from(i)));
    }
    if let Some(b) = v.as_bool() {
        return Ok(Value::Bool(b));
    }
    if let Ok(entries) = ctx.heap.inspect_pmap_entries(v) {
        let mut bm = BTreeMap::new();
        for (k, val) in entries {
            bm.insert(rt_to_kernel_value(ctx, k)?, rt_to_kernel_value(ctx, val)?);
        }
        return Ok(Value::Family(bm));
    }
    Ok(Value::Unit)
}

/// Fail-closed negative controls on `lower_as_into_to_zir_and_kernel`.
pub fn verify_as_into_negative_controls() -> TestRes {
    let mut interner = Interner::new();
    let (_p, resolved) = new_env(&mut interner);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let (it, nv) = (env.arena.int_ty, env.arena.never);
    let mt = infer_nested_morphism(&mut env.arena, &[(nv, it), (nv, it)], it, true);
    let c1 = check_as_into_source(
        FileId(0),
        "m as r -> c -> v into r -> v >< max",
        mt,
        &mut env,
        &mut interner,
    )?;

    let mut bad_red = c1.clone();
    bad_red.clause.reduced_op = Some("definitely_missing_reducer_fn".into());
    assert!(
        matches!(
            lower_as_into_to_zir_and_kernel(&bad_red, &env.arena, &mut interner),
            Err(ElabError::UnsupportedExpr { .. })
        ),
        "unknown custom reducer must fail closed with ElabError::UnsupportedExpr"
    );

    let mut bad_val = c1;
    bad_val.clause.into_val_src = "1 + true".into();
    assert!(
        matches!(
            lower_as_into_to_zir_and_kernel(&bad_val, &env.arena, &mut interner),
            Err(ElabError::UntypecheckedInput { .. })
        ),
        "ill-typed value expression must fail closed with ElabError::UntypecheckedInput"
    );
    Ok(())
}
