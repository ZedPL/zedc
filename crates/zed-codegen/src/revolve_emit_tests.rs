//! Unit and coverage tests for [`crate::revolve_emit`].

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{FuncId, ModuleBuilder, ParamSpec, ZirAdKind, ZirAdSite, ZirModule, ZirType};

use crate::OptLevel;
use crate::revolve_emit::{
    MAX_REVOLVE_CODEGEN_STEPS, RevolveCodegenOp, RevolveCodegenPlan, RevolveEmitSpec,
    build_revolve_codegen_plan, detect_module_revolve_sites, dump_revolve_driver_clif,
    emit_revolve_driver_object, eval_revolve_plan_ref, revolve_beta, revolve_log_slots,
    revolve_min_reps, revolve_num_forward_steps,
};

fn empty_zir_with_sites(sites: Vec<ZirAdSite>) -> ZirModule {
    let mut interner = Interner::new();
    let sym = interner.intern("f");
    let mut mb = ModuleBuilder::new();
    let (fid, body, params) = mb
        .begin_function(
            sym,
            &[ParamSpec::typed(None, ZirType::F64)],
            true,
            Span::synthetic(),
        )
        .expect("begin fn");
    mb.set_region_results(body, &[params[0]]).expect("results");
    mb.set_entry(fid);
    for site in sites {
        mb.record_ad_site(site);
    }
    mb.finish()
}

fn ad_site(kind: ZirAdKind, checkpoints: Option<usize>, steps: Option<usize>) -> ZirAdSite {
    ZirAdSite {
        func: FuncId(0),
        primal_func: FuncId(0),
        kind,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints,
        steps,
        lowered: true,
    }
}

#[test]
fn binomial_math_and_log_slots_exact() {
    assert_eq!(revolve_beta(0, 5), 1);
    assert_eq!(revolve_beta(5, 0), 1);
    assert_eq!(revolve_beta(3, 4), 35);
    assert_eq!(revolve_min_reps(2000, 2), 62);
    assert_eq!(revolve_beta(4, 3), 35);
    assert_eq!(revolve_beta(1000, 1000), usize::MAX);
    assert_eq!(revolve_beta(usize::MAX, 2), usize::MAX);

    assert_eq!(revolve_min_reps(0, 4), 0);
    assert_eq!(revolve_min_reps(1, 4), 0);
    assert_eq!(revolve_min_reps(10, 0), usize::MAX);
    assert_eq!(revolve_min_reps(10, 1), 9);
    assert_eq!(revolve_min_reps(16, 4), 3);
    assert_eq!(
        revolve_min_reps(usize::MAX, 2),
        revolve_min_reps(usize::MAX, 2)
    );

    assert_eq!(revolve_num_forward_steps(0, 4), 0);
    assert_eq!(revolve_num_forward_steps(1, 4), 0);
    assert_eq!(revolve_num_forward_steps(10, 0), 0);
    assert_eq!(revolve_num_forward_steps(16, 4), 27);

    assert_eq!(revolve_log_slots(0), 1);
    assert_eq!(revolve_log_slots(1), 1);
    assert_eq!(revolve_log_slots(2), 1);
    assert_eq!(revolve_log_slots(3), 2);
    assert_eq!(revolve_log_slots(64), 6);
    assert_eq!(revolve_log_slots(512), 9);
}

#[test]
fn plan_validation_and_schedule_invariants() {
    assert!(build_revolve_codegen_plan(0, 4).is_err());
    assert!(build_revolve_codegen_plan(8, 0).is_err());
    assert!(build_revolve_codegen_plan(MAX_REVOLVE_CODEGEN_STEPS + 1, 4).is_err());

    let p1 = build_revolve_codegen_plan(1, 1).expect("T=1");
    assert_eq!(p1.peak_live_slots, 0);
    assert_eq!(p1.ops, vec![RevolveCodegenOp::FirstTurn(0)]);

    for &(steps, slots) in &[(5, 1), (8, 2), (16, 4), (64, 6), (512, 9)] {
        let plan = build_revolve_codegen_plan(steps, slots).expect("valid plan");
        assert!(plan.peak_live_slots <= slots);
        let turns: Vec<usize> = plan
            .ops
            .iter()
            .filter_map(|&op| match op {
                RevolveCodegenOp::FirstTurn(t) | RevolveCodegenOp::YouTurn(t) => Some(t),
                _ => None,
            })
            .collect();
        let expected: Vec<usize> = (0..steps).rev().collect();
        assert_eq!(turns, expected, "reverse order for ({steps}, {slots})");
        let fwd_total: usize = plan
            .ops
            .iter()
            .filter_map(|&op| match op {
                RevolveCodegenOp::Advance(a, b) => Some(b - a),
                _ => None,
            })
            .sum();
        assert_eq!(fwd_total, plan.total_forward_steps);
    }
}

#[test]
fn detect_module_revolve_sites_filters_and_validates() {
    let zir = empty_zir_with_sites(vec![
        ad_site(ZirAdKind::Jvp, Some(4), Some(16)),
        ad_site(ZirAdKind::Vjp, Some(4), None),
        ad_site(ZirAdKind::Vjp, Some(4), Some(16)),
        ad_site(ZirAdKind::Grad, None, Some(64)),
        ad_site(ZirAdKind::Hvp, Some(5), Some(32)),
    ]);
    let found = detect_module_revolve_sites(&zir).expect("detect sites");
    assert_eq!(found.len(), 3);
    assert_eq!(found[0].steps, 16);
    assert_eq!(found[0].max_slots, 4);
    assert_eq!(found[0].total_forward_steps, 27);
    assert_eq!(found[1].steps, 64);
    assert_eq!(found[1].max_slots, 6);
    assert_eq!(found[2].steps, 32);
    assert_eq!(found[2].max_slots, 5);

    let bad_zero_steps = empty_zir_with_sites(vec![ad_site(ZirAdKind::Vjp, Some(2), Some(0))]);
    assert!(detect_module_revolve_sites(&bad_zero_steps).is_err());

    let bad_zero_slots = empty_zir_with_sites(vec![ad_site(ZirAdKind::Grad, Some(0), Some(16))]);
    assert!(detect_module_revolve_sites(&bad_zero_slots).is_err());

    let bad_huge = empty_zir_with_sites(vec![ad_site(
        ZirAdKind::Hvp,
        Some(4),
        Some(MAX_REVOLVE_CODEGEN_STEPS + 1),
    )]);
    assert!(detect_module_revolve_sites(&bad_huge).is_err());
}

#[test]
fn clif_and_object_emission_and_log_stack_growth() {
    let p_small = build_revolve_codegen_plan(64, revolve_log_slots(64)).expect("64");
    let p_large = build_revolve_codegen_plan(512, revolve_log_slots(512)).expect("512");

    let spec_s = RevolveEmitSpec {
        name: "zed_revolve_64".to_owned(),
        state_words: 1,
        plan: p_small.clone(),
    };
    let spec_l = RevolveEmitSpec {
        name: "zed_revolve_512".to_owned(),
        state_words: 1,
        plan: p_large,
    };

    let (clif_s, st_s) = dump_revolve_driver_clif(&spec_s, OptLevel::Speed).expect("clif 64");
    let (clif_l, st_l) = dump_revolve_driver_clif(&spec_l, OptLevel::Speed).expect("clif 512");
    assert!(clif_s.contains("stack_addr"));
    assert!(clif_s.contains("store "));
    assert!(clif_s.contains("load."));
    assert!(st_s.checkpoint_stores > 0);
    assert!(st_s.checkpoint_loads > 0);
    assert!(clif_s.contains("call_indirect"));
    assert_eq!(st_s.reverse_turns, 64);
    assert_eq!(st_l.reverse_turns, 512);
    assert!(clif_l.contains("ss0"));
    // 1x -> 8x steps: stack bytes grow 48 -> 72 (1.5x <= 2.0x)!
    assert_eq!(st_s.stack_slot_bytes, 48);
    assert_eq!(st_l.stack_slot_bytes, 72);
    assert!((st_l.stack_slot_bytes as f64) / (st_s.stack_slot_bytes as f64) <= 2.0);

    let (obj_bytes, st_obj) =
        emit_revolve_driver_object(&spec_s, OptLevel::Speed).expect("elf object");
    assert_eq!(st_obj, st_s);
    assert!(obj_bytes.len() > 64);
    assert_eq!(&obj_bytes[..4], b"\x7fELF");

    // Edge cases: empty spec, zero state_words, overflow, and zero-length Advance(k, k)
    let mut bad_name = spec_s.clone();
    bad_name.name.clear();
    assert!(dump_revolve_driver_clif(&bad_name, OptLevel::Fast).is_err());

    let mut bad_words = spec_s.clone();
    bad_words.state_words = 0;
    assert!(dump_revolve_driver_clif(&bad_words, OptLevel::Fast).is_err());

    let mut bad_ovf = spec_s.clone();
    bad_ovf.state_words = usize::MAX;
    assert!(dump_revolve_driver_clif(&bad_ovf, OptLevel::Fast).is_err());

    let noop_adv = RevolveEmitSpec {
        name: "zed_revolve_noop".to_owned(),
        state_words: 1,
        plan: RevolveCodegenPlan {
            steps: 1,
            max_slots: 1,
            optimal_reps: 0,
            total_forward_steps: 0,
            peak_live_slots: 0,
            ops: vec![
                RevolveCodegenOp::Advance(0, 0),
                RevolveCodegenOp::FirstTurn(0),
            ],
        },
    };
    let (_, st_noop) = dump_revolve_driver_clif(&noop_adv, OptLevel::Fast).expect("noop adv");
    assert_eq!(st_noop.advance_ops, 0);
    assert_eq!(st_noop.reverse_turns, 1);
}

#[test]
fn eval_revolve_plan_ref_bit_exact_with_linear_tape() {
    let step_fwd = |y: f64| 0.7 * y + 0.1 * y.sin() + 0.25;
    let step_vjp = |y: f64, bar: f64| bar * (0.7 + 0.1 * y.cos());

    for &steps in &[1usize, 8, 32, 64] {
        let mut tape = Vec::with_capacity(steps);
        let mut y = 1.25f64;
        for _ in 0..steps {
            tape.push(y);
            y = step_fwd(y);
        }
        let mut lin_bar = 1.0f64;
        for &saved in tape.iter().rev() {
            lin_bar = step_vjp(saved, lin_bar);
        }

        let slots = revolve_log_slots(steps);
        let plan = build_revolve_codegen_plan(steps, slots).expect("plan");
        let (rev_bar, peak, fwd) = eval_revolve_plan_ref(&plan, 1.25, 1.0, step_fwd, step_vjp);
        assert_eq!(
            rev_bar.to_bits(),
            lin_bar.to_bits(),
            "bit-exact mismatch at T={steps}"
        );
        assert!(peak <= slots);
        assert_eq!(fwd, plan.total_forward_steps);
    }
}
