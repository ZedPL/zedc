//! Release middle-end optimization pass sequence with opt-in `ZED_PROFILE_PHASES`
//! per-pass timing.

#![forbid(unsafe_code)]

use zed_ds::PhaseProfiler;
use zed_intern::Interner;
use zed_opt::{Determinism, OptError, apply_fold_plans};
use zed_zir::{ModuleRcPlan, ZirModule};

use super::egraph_pass::{EGraphCertEntry, EGraphPassConfig, egraph_pass_with_config};
use super::guard::{
    lower_const_maps_with_ddg, reemit_ddg_and_replan_rc, run_contify_scc_pass,
    run_loop_nest_passes, run_reactive_and_stream_passes, run_rec_dp_pass,
};
use super::pass_cert::{MiddleEndPassKind, ModuleSnapshot, certify_and_verify_from_snapshot};
use super::{
    MiddleEndReport, StrategySchedule, cross_fn_fuse_pass, middle_end_defunc, reuse_fuse_pass,
    sm_fuse_pass, ump_interproc_sroa_pass, ump_rc_spec_pass, ump8_carrier_codec_pass,
};
use crate::DriverError;

pub(super) fn run_egraph_and_fusion_passes(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    schedule: &StrategySchedule,
    allow: bool,
    report: &mut MiddleEndReport,
) -> Result<Vec<EGraphCertEntry>, DriverError> {
    let prof = PhaseProfiler::from_env();
    let mut needs_rc = {
        let _g = prof.phase("me.cross_fn_fuse");
        cross_fn_fuse_pass::run_cross_fn_fuse_pass(opt, rc, interner, allow, report)?
    };
    needs_rc |= {
        let _g = prof.phase("me.sm_fuse");
        sm_fuse_pass::run_sm_fuse_pass(opt, rc, interner, allow)?
    };
    needs_rc |= {
        let _g = prof.phase("me.closure_defunc_and_inline");
        middle_end_defunc::run_closure_defunc_and_inline_phase(opt, interner, allow, report)?
    };
    needs_rc |= {
        let _g = prof.phase("me.lower_const_maps_1");
        lower_const_maps_with_ddg(opt, interner)?
    };
    {
        let _g = prof.phase("me.rec_dp");
        run_rec_dp_pass(opt, rc, interner, allow, report)?;
    }
    {
        let _g = prof.phase("me.contify_scc");
        run_contify_scc_pass(opt, rc, interner, allow, report)?;
    }
    if allow {
        let _g = prof.phase("me.assoc_tre");
        let at = zed_opt::assoc_tre_module_validated(opt, &zed_opt::AssocTreConfig::release())
            .map_err(OptError::from)?;
        if at.stats.funcs_lowered > 0 {
            (*opt, *rc, needs_rc) = (at.module, ModuleRcPlan::default(), true);
        }
    }
    let fp = {
        let _g = prof.phase("me.apply_fold_plans");
        apply_fold_plans(opt, Determinism::BitIdentical).map_err(DriverError::from)?
    };
    report.fold_plans = fp.total_plans;
    needs_rc |= fp.changed;
    if needs_rc && !opt.ddg_ranks.is_empty() {
        let _g = prof.phase("me.ddg_reemit_pre_egraph");
        crate::ddg_emit::emit_module_ddg_ranks(opt, interner)?;
    }
    let eg_cfg = EGraphPassConfig {
        skip_cryptosafe: true,
        run_newton_cost_check: schedule.run_newton_fix,
        ..EGraphPassConfig::default()
    };
    let eg = {
        let mut _g = prof.phase("me.egraph_pass");
        let res = egraph_pass_with_config(opt, interner, &eg_cfg)?;
        _g.set_detail(|| format!("funcs={} merges={}", res.funcs, res.merges));
        res
    };
    report.egraph_funcs = eg.funcs;
    report.egraph_merges = eg.merges;
    report.egraph_certs_verified = eg.certs.len();
    report.egraph_newton_sccs = eg.newton_sccs;
    if let Some(spliced) = eg.module {
        (*opt, *rc, needs_rc) = (spliced, ModuleRcPlan::default(), true);
    }
    let rf = {
        let _g = prof.phase("me.reuse_fuse_pass");
        reuse_fuse_pass::run_reuse_fuse_pass_opts(opt, interner, allow)?
    };
    reuse_fuse_pass::record_report(report, rf.stats);
    if let Some((rf_mod, rf_rc)) = rf.replaced {
        (*opt, *rc) = (rf_mod, rf_rc);
    }
    needs_rc |= {
        let _g = prof.phase("me.reactive_stream_vector_par");
        run_reactive_and_stream_passes(opt, rc, interner, report)?
    };
    needs_rc |= {
        let _g = prof.phase("me.inline_small_leaf_calls");
        allow && zed_opt::inline_small_leaf_calls(opt).calls_inlined > 0
    };
    needs_rc |= {
        let _g = prof.phase("me.lower_const_maps_2");
        lower_const_maps_with_ddg(opt, interner)?
    };
    let had_ddg = !opt.ddg_ranks.is_empty();
    run_wave_o8_fusion_and_loop_nests(opt, rc, interner, allow, had_ddg, needs_rc, report)?;
    {
        let _g = prof.phase("me.ump_interproc_sroa");
        ump_interproc_sroa_pass::run_pass(opt, rc, interner, allow, report)?;
    }
    {
        let _g = prof.phase("me.ump_rc_spec");
        ump_rc_spec_pass::run_ump_rc_spec_pass(opt, rc, interner, allow, report)?;
    }
    Ok(eg.certs)
}

pub(super) fn run_wave_o8_pre_fusion_passes(
    opt: &mut ZirModule,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    let prof = PhaseProfiler::from_env();
    let pc = {
        let _g = prof.phase("me.o8.canon_primops");
        zed_opt::canon_primops_validated(opt)
    };
    let p2 = {
        let _g = prof.phase("me.o8.primop_desugar_p2");
        zed_opt::primop_desugar_p2_validated(opt)
    };
    let gcf = {
        let _g = prof.phase("me.o8.fold_gamma_constants");
        zed_opt::fold_gamma_constants_validated(opt)
    };
    let uts = {
        let _g = prof.phase("me.o8.sroa_union_tags");
        zed_opt::sroa_union_tags_validated(opt)
    };
    let rs = {
        let _g = prof.phase("me.o8.sroa_loop_records");
        zed_opt::sroa_loop_records_validated(opt)
    };
    let sas = {
        let _g = prof.phase("me.o8.sroa_small_arrays");
        zed_opt::sroa_small_arrays_validated(opt)
    };
    let gs = {
        let _g = prof.phase("me.o8.split_gamma_tuples");
        zed_opt::split_gamma_tuples_validated(opt)
    };
    report.gamma_tuples_split = gs.gammas_split;
    let before_o8 = {
        let _g = prof.phase("me.o8.snapshot");
        ModuleSnapshot::capture(opt)
    };
    let (gr, tl) = {
        let _g = prof.phase("me.o8.gamma_refine_and_theta_licm");
        zed_opt::run_wave_o8_passes(opt)
    };
    let cse = {
        let _g = prof.phase("me.o8.cse_record_len");
        zed_opt::cse_record_len_validated(opt)
    };
    let fdc = {
        let _g = prof.phase("me.o8.fast_div_const");
        zed_opt::fast_div_const_validated(opt)
    };
    let mqf = {
        let _g = prof.phase("me.o8.fuse_map_queries");
        zed_opt::fuse_map_queries_validated(opt)
    };
    let sb = {
        let _g = prof.phase("me.o8.fuse_string_builders");
        zed_opt::fuse_string_builders_validated(opt)
    };
    let dae = {
        let _g = prof.phase("me.o8.eliminate_dead_args");
        zed_opt::eliminate_dead_args_validated(opt)
    };
    let ad = {
        let _g = prof.phase("me.o8.interproc_arr_domains");
        zed_opt::propagate_interproc_arr_domains_validated(opt)
    };
    report.gamma_facts_refined = gr.facts_refined;
    report.theta_licm_hoisted = tl.nodes_hoisted + cse.loads_hoisted;
    let o8_changes = gr.facts_refined
        + tl.nodes_hoisted
        + cse.total_rewrites()
        + p2.total_rewrites()
        + uts.total_rewrites()
        + fdc.total_rewrites()
        + mqf.total_rewrites()
        + sb.total_rewrites()
        + dae.total_rewrites();
    if o8_changes > 0 {
        let _g = prof.phase("me.o8.certify_snapshot");
        certify_and_verify_from_snapshot(MiddleEndPassKind::WaveO8, &before_o8, opt, o8_changes)?;
        report.cert_steps += 1;
    }
    let gh = {
        let _g = prof.phase("me.o8.hoist_sink_gamma");
        zed_opt::hoist_and_sink_gamma_validated(opt)
    };
    let db = {
        let _g = prof.phase("me.o8.demanded_bits");
        zed_opt::narrow_demanded_bits_validated(opt)
    };
    Ok(pc.changed()
        | gcf.changed()
        | rs.changed()
        | sas.changed()
        | ad.changed()
        | fdc.changed()
        | sb.changed()
        | (gs.gammas_split > 0)
        | (o8_changes > 0)
        | gh.changed()
        | db.changed())
}

pub(super) fn run_wave_o8_fusion_and_loop_nests(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow: bool,
    had_ddg: bool,
    mut needs_rc: bool,
    report: &mut MiddleEndReport,
) -> Result<(), DriverError> {
    let prof = PhaseProfiler::from_env();
    let saved_ddg = std::mem::take(&mut opt.ddg_ranks);
    let want_ddg = had_ddg || !saved_ddg.is_empty();
    needs_rc |= {
        let _g = prof.phase("me.theta_unpack_state");
        zed_opt::unpack_theta_aggregate_state_validated(opt).slots_unpacked > 0
    };
    let peeled = {
        let _g = prof.phase("me.peel_loops");
        zed_opt::peel_loops_validated(opt, allow).loops_peeled
    };
    report.loops_peeled += peeled;
    needs_rc |= peeled > 0;
    needs_rc |= run_wave_o8_pre_fusion_passes(opt, report)?;
    if needs_rc {
        let _g = prof.phase("me.reemit_ddg_and_replan_rc_1");
        reemit_ddg_and_replan_rc(opt, rc, interner, want_ddg)?;
        needs_rc = false;
    } else {
        opt.ddg_ranks = saved_ddg;
    }
    {
        let _g = prof.phase("me.ump8_carrier_codec");
        let _ = ump8_carrier_codec_pass::run_pass(opt, rc, interner, allow, report)?;
    }
    let saved_ddg2 = std::mem::take(&mut opt.ddg_ranks);
    let want_ddg2 = want_ddg || !saved_ddg2.is_empty();
    if allow {
        let _g = prof.phase("me.loop_nest_and_unroll");
        needs_rc |= run_loop_nest_passes(opt, report)?;
    }
    report.ml = {
        let _g = prof.phase("me.ml_pushdown");
        crate::ml_pass::run_ml_pushdown_planners(opt)
    };
    if needs_rc {
        let _g = prof.phase("me.reemit_ddg_and_replan_rc_2");
        reemit_ddg_and_replan_rc(opt, rc, interner, want_ddg2)?;
    } else {
        opt.ddg_ranks = saved_ddg2;
    }
    Ok(())
}
