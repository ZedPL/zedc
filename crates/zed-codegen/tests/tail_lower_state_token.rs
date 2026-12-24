//! Regression test for `tail_lower::define_top_function` result-representation validation.
//!
//! Verifies that stack-guarded functions returning boxed words (single or multi-word, with
//! optional trailing `UnboxedUnit` state token) compile cleanly, while stack-guarded unboxed
//! scalar returns fail closed.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AotConfig, AtomTable, CodegenError, JitConfig, JitModule, OptLevel, emit_module_object,
};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType,
    plan_module_rc,
};

type Res<T> = Result<T, Box<dyn Error>>;

enum PairKind {
    StateToken,
    MultiBoxed,
    UnitOnly,
}

fn build_recursive_pair_module(kind: PairKind) -> Res<ZirModule> {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let sp = Span::synthetic();
    let box_f = EdgeFact::unknown();
    let st_f = EdgeFact::typed(ZirType::State(interner.intern("io")));

    let has_state_param = matches!(kind, PairKind::StateToken);
    let params = if has_state_param {
        vec![ParamSpec::new(st_f.clone())]
    } else {
        vec![]
    };
    let (f_rec, r_rec, pvals) =
        mb.begin_function(interner.intern("rec_top"), &params, !has_state_param, sp)?;
    match kind {
        PairKind::StateToken => {
            let (_, c_res) = mb.emit_apply(
                r_rec,
                ApplyTarget::Direct(f_rec),
                &[pvals[0]],
                &[box_f.clone(), st_f],
                sp,
            )?;
            let (_, one) = mb.emit_const(r_rec, ConstVal::Int(1.into()), box_f.clone(), sp)?;
            let (_, sum) = mb.emit_prim(r_rec, PrimOp::Add, &[c_res[0], one], box_f, sp)?;
            mb.set_region_results(r_rec, &[sum, c_res[1]])?;
        }
        PairKind::MultiBoxed => {
            let (_, c_res) = mb.emit_apply(
                r_rec,
                ApplyTarget::Direct(f_rec),
                &[],
                &[box_f.clone(), box_f.clone()],
                sp,
            )?;
            let (_, one) = mb.emit_const(r_rec, ConstVal::Int(1.into()), box_f.clone(), sp)?;
            let (_, sum) = mb.emit_prim(r_rec, PrimOp::Add, &[c_res[0], one], box_f, sp)?;
            mb.set_region_results(r_rec, &[sum, one])?;
        }
        PairKind::UnitOnly => {
            let _ = mb.emit_apply(r_rec, ApplyTarget::Direct(f_rec), &[], &[], sp)?;
            let _ = mb.emit_apply(r_rec, ApplyTarget::Direct(f_rec), &[], &[], sp)?;
            mb.set_region_results(r_rec, &[])?;
        }
    }
    mb.set_entry(f_rec);
    Ok(mb.finish())
}

#[test]
fn stack_guarded_allows_boxed_and_trailing_unit_and_rejects_unboxed() -> Res<()> {
    let atoms = AtomTable::default();
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: true,
        ..AotConfig::default()
    };
    for (label, kind) in [
        ("trailing UnboxedUnit state token", PairKind::StateToken),
        ("multi-word boxed return", PairKind::MultiBoxed),
    ] {
        let m = build_recursive_pair_module(kind)?;
        let rc = plan_module_rc(&m)?;
        let ok_res = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: true,
                atoms,
            },
        );
        assert!(ok_res.is_ok(), "{label} must compile: {:?}", ok_res.err());
        assert!(emit_module_object(&m, &rc, None, None, &aot_cfg).is_ok());
    }

    let mod_bad = build_recursive_pair_module(PairKind::UnitOnly)?;
    let rc_bad = plan_module_rc(&mod_bad)?;
    let bad_res = JitModule::compile(
        &mod_bad,
        &rc_bad,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms,
        },
    );
    assert!(
        matches!(bad_res, Err(CodegenError::Backend(ref m)) if m.contains("boxed words")),
        "unboxed stack-guarded return must fail closed, got {:?}",
        bad_res.err()
    );
    let aot_bad = emit_module_object(&mod_bad, &rc_bad, None, None, &aot_cfg);
    assert!(matches!(
        aot_bad,
        Err(CodegenError::Backend(ref m)) if m.contains("boxed words")
    ));
    Ok(())
}
