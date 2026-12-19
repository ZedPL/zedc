//! Rust `zed-verify` differential oracle and fail-closed PMU negative-control helpers for
//! `port_verify_cert_replay_pmu`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, ScalingReport, WorkExpectation, black_box, check_scaling,
    check_scaling_allocating, keep,
};
use zed_hash::ContentAddress;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, BuilderKind, CombinedReplayContext, CombinedReplayError, DomainFactKind,
    FarkasCert, FarkasError, FarkasStep, FuseCheckContext, FuseCheckError, FusionCert,
    LawReplayContext, LawReplayError, LinearIneq, LinearProblem, LinearWitness, RewriteStep,
    StepJustification, VarDomain, VerifyCert, encode_verify_cert, replay_law_cert,
    verify_combined_cert, verify_farkas, verify_fusion_cert, verify_fusion_step,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, PrimOp, ZirModule, ZirType,
    alpha_hash_module, encode_binary,
};

/// Wire-encoded Rust oracle bundle verified by `zed-verify` and replayed by pure-Zed `zed/selfhost/verify`.
pub struct VerifyOracleBundle {
    pub before_prune: Vec<u8>,
    pub after_prune: Vec<u8>,
    pub valid_mixed_cert: Vec<u8>,
    pub forged_unique_mod: Vec<u8>,
    pub impure_port_mod: Vec<u8>,
    pub export_before_mod: Vec<u8>,
    pub export_after_mod: Vec<u8>,
}

fn build_prune_div_pair() -> Result<(Interner, ZirModule, ZirModule), Box<dyn Error>> {
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let mut it = Interner::new();
    let fn_sym = it.intern("f_prune_div");

    let mut mb = ModuleBuilder::new();
    let (fb, rb, pb) = mb.begin_function(fn_sym, &[ParamSpec::new(fi.clone())], true, sp)?;
    mb.emit_const(rb, ConstVal::Int(Int::from(99)), fi.clone(), sp)?;
    let (_, db) = mb.emit_const(rb, ConstVal::Int(Int::from(5)), fi.clone(), sp)?;
    let (_, qb) = mb.emit_prim(rb, PrimOp::Div, &[pb[0], db], fi.clone(), sp)?;
    mb.set_region_results(rb, &[qb])?;
    mb.set_entry(fb);
    let before = mb.finish();

    let mut ma = ModuleBuilder::new();
    let (fa, ra, pa) = ma.begin_function(fn_sym, &[ParamSpec::new(fi.clone())], true, sp)?;
    let (_, da) = ma.emit_const(ra, ConstVal::Int(Int::from(5)), fi.clone(), sp)?;
    let (_, qa) = ma.emit_prim(ra, PrimOp::Div, &[pa[0], da], fi, sp)?;
    ma.set_region_results(ra, &[qa])?;
    ma.set_entry(fa);
    let after = ma.finish();
    Ok((it, before, after))
}

fn build_unique_mod(multi_use: bool) -> Result<(Interner, ZirModule), Box<dyn Error>> {
    let sp = Span::synthetic();
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let mut uf = EdgeFact::typed(arr_t.clone());
    uf.alias = AliasClass::Unique;
    let af = EdgeFact::typed(arr_t);
    let fi = EdgeFact::typed(ZirType::Int);
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, rid, p) =
        mb.begin_function(it.intern("f_unique"), &[ParamSpec::new(uf)], true, sp)?;
    let (_, one) = mb.emit_const(rid, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, a1) = mb.emit_prim(rid, PrimOp::ArrayPush, &[p[0], one], af.clone(), sp)?;
    let out = if multi_use {
        let (_, a2) = mb.emit_prim(rid, PrimOp::ArrayPush, &[p[0], one], af, sp)?;
        let (_, l1) = mb.emit_prim(rid, PrimOp::ArrayLen, &[a1], fi.clone(), sp)?;
        let (_, l2) = mb.emit_prim(rid, PrimOp::ArrayLen, &[a2], fi.clone(), sp)?;
        mb.emit_prim(rid, PrimOp::Add, &[l1, l2], fi, sp)?.1
    } else {
        mb.emit_prim(rid, PrimOp::ArrayLen, &[a1], fi, sp)?.1
    };
    mb.set_region_results(rid, &[out])?;
    mb.set_entry(fid);
    Ok((it, mb.finish()))
}

fn build_impure_port_mod() -> Result<(Interner, ZirModule), Box<dyn Error>> {
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let mut it = Interner::new();
    let fn_sym = it.intern("f_impure");
    let port_sym = it.intern("io");
    let sf = EdgeFact::typed(ZirType::State(port_sym));
    let mut mb = ModuleBuilder::new();
    let (fid, rid, p) = mb.begin_function(
        fn_sym,
        &[ParamSpec::new(sf.clone()), ParamSpec::new(fi.clone())],
        true,
        sp,
    )?;
    let (_, outs) =
        mb.emit_port_call(rid, port_sym, PortOp::Read, &[p[0]], &[fi.clone(), sf], sp)?;
    let (_, sum) = mb.emit_prim(rid, PrimOp::Add, &[outs[0], p[1]], fi, sp)?;
    mb.set_region_results(rid, &[sum, outs[1]])?;
    mb.set_entry(fid);
    Ok((it, mb.finish()))
}

fn build_div_nonzero_witness(val: i64) -> LinearWitness {
    let problem = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![LinearIneq::from_pairs(&[(0, -1)], -val)],
        goal: Some(LinearIneq::from_pairs(&[(0, -1)], -1)),
    };
    let cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::NegatedGoal,
            FarkasStep::add_scaled(Int::from(1), 0, Int::from(1), 1),
        ],
    };
    LinearWitness { problem, cert }
}

/// Verifies every valid and tampered scenario on Rust `zed-verify` and returns binary fixtures for pure-Zed
/// differential replay.
pub fn build_and_verify_rust_oracle() -> Result<VerifyOracleBundle, Box<dyn Error>> {
    let (it_p, before_p, after_p) = build_prune_div_pair()?;
    let hb = alpha_hash_module(&before_p, &it_p)?;
    let ha = alpha_hash_module(&after_p, &it_p)?;
    let dw = build_div_nonzero_witness(5);
    assert!(verify_farkas(&dw.problem, &dw.cert).is_ok());

    let valid_cert = VerifyCert {
        initial: hb,
        final_addr: ha,
        steps: vec![
            RewriteStep {
                before: hb,
                after: ha,
                matched: vec![0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::DeadPruning,
                    side: None,
                },
            },
            RewriteStep {
                before: ha,
                after: ha,
                matched: vec![1],
                justification: StepJustification::DomainFact {
                    kind: DomainFactKind::DivByZeroCheck,
                    witness: dw.clone(),
                },
            },
        ],
    };
    let ctx = CombinedReplayContext::strict();
    let rep = verify_combined_cert(&before_p, &after_p, &valid_cert, &it_p, &ctx)?;
    assert_eq!((rep.law_steps, rep.domain_fact_steps), (1, 1));

    // 1. Corrupted BLAKE3 hash rejection.
    let bad_h = ContentAddress::from_bytes([0xAB; 32]);
    let bad_hash_cert = VerifyCert {
        initial: bad_h,
        final_addr: bad_h,
        steps: vec![],
    };
    assert!(matches!(
        verify_combined_cert(&after_p, &after_p, &bad_hash_cert, &it_p, &ctx),
        Err(CombinedReplayError::InitialHashMismatch)
    ));

    // 2. Forged `AliasClass::Unique` rejection.
    let (it_u, m_dup) = build_unique_mod(true)?;
    let hu_dup = alpha_hash_module(&m_dup, &it_u)?;
    let id_dup = VerifyCert {
        initial: hu_dup,
        final_addr: hu_dup,
        steps: vec![],
    };
    assert!(matches!(
        verify_combined_cert(&m_dup, &m_dup, &id_dup, &it_u, &ctx),
        Err(CombinedReplayError::RcOrSignature(
            FuseCheckError::ForgedUniqueAlias { .. }
        ))
    ));
    assert!(matches!(
        replay_law_cert(&m_dup, &m_dup, &id_dup, &it_u, &LawReplayContext::strict()),
        Err(LawReplayError::ForgedUniqueAlias { .. })
    ));

    // 3. Invalid Farkas witness rejection.
    let bad_dw = LinearWitness {
        problem: dw.problem,
        cert: FarkasCert { steps: vec![] },
    };
    let bad_df_cert = VerifyCert {
        initial: ha,
        final_addr: ha,
        steps: vec![RewriteStep {
            before: ha,
            after: ha,
            matched: vec![1],
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::DivByZeroCheck,
                witness: bad_dw,
            },
        }],
    };
    assert!(matches!(
        verify_combined_cert(&after_p, &after_p, &bad_df_cert, &it_p, &ctx),
        Err(CombinedReplayError::InvalidCert(
            zed_verify::CertError::Linear {
                source: FarkasError::EmptyCertificate,
                ..
            }
        )) | Err(CombinedReplayError::InvalidDomainFactWitness {
            source: FarkasError::EmptyCertificate,
            ..
        })
    ));

    // 4. Impure fusion barrier rejection.
    let (it_imp, m_imp) = build_impure_port_mod()?;
    let h_imp = alpha_hash_module(&m_imp, &it_imp)?;
    let imp_cert = VerifyCert {
        initial: h_imp,
        final_addr: h_imp,
        steps: vec![RewriteStep {
            before: h_imp,
            after: h_imp,
            matched: vec![0, 1],
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Appender,
                producers: vec![0],
                consumers: vec![1],
                fused: 0,
            }),
        }],
    };
    assert!(matches!(
        verify_combined_cert(&m_imp, &m_imp, &imp_cert, &it_imp, &ctx),
        Err(CombinedReplayError::Fusion {
            source: FuseCheckError::ImpureBarrier { .. },
            ..
        })
    ));

    // 5. Mismatched export binding rejection.
    let (it_ok, m_exp_b) = build_unique_mod(false)?;
    let mut m_exp_a = m_exp_b.clone();
    m_exp_a
        .funcs
        .iter_enumerated_mut()
        .next()
        .ok_or("missing func")?
        .1
        .exported = false;
    let h_eb = alpha_hash_module(&m_exp_b, &it_ok)?;
    let h_ea = alpha_hash_module(&m_exp_a, &it_ok)?;
    let exp_step = RewriteStep {
        before: h_eb,
        after: h_ea,
        matched: vec![0, 1],
        justification: StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Appender,
            producers: vec![0],
            consumers: vec![1],
            fused: 0,
        }),
    };
    assert!(matches!(
        verify_fusion_step(
            &m_exp_b,
            &m_exp_a,
            &exp_step,
            &it_ok,
            &FuseCheckContext::strict()
        ),
        Err(FuseCheckError::SignatureMismatch { .. })
    ));
    let id_ok = VerifyCert {
        initial: h_eb,
        final_addr: h_eb,
        steps: vec![],
    };
    assert!(
        verify_fusion_cert(
            &m_exp_b,
            &m_exp_b,
            &id_ok,
            &it_ok,
            &FuseCheckContext::strict()
        )
        .is_ok()
    );

    Ok(VerifyOracleBundle {
        before_prune: encode_binary(&before_p, &it_p)?,
        after_prune: encode_binary(&after_p, &it_p)?,
        valid_mixed_cert: encode_verify_cert(&valid_cert),
        forged_unique_mod: encode_binary(&m_dup, &it_u)?,
        impure_port_mod: encode_binary(&m_imp, &it_imp)?,
        export_before_mod: encode_binary(&m_exp_b, &it_ok)?,
        export_after_mod: encode_binary(&m_exp_a, &it_ok)?,
    })
}

/// Fail-closed PMU negative controls proving every scaling and allocation gate can fail.
pub fn run_pmu_negative_controls(rep_zlin: &ScalingReport) -> Result<(), Box<dyn Error>> {
    let quad = check_scaling(
        "neg_quadratic",
        64,
        5,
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let bad = check_scaling_allocating("neg_alloc", 128, 5, |n| n, |&n| keep(&vec![1_u64; n]))?;
    let e0 = bad.assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(e0, Err(BenchError::UnexpectedAllocation { .. })));
    let e1 = rep_zlin.assert_bytes(BytesExpectation::MustAllocate);
    assert!(matches!(e1, Err(BenchError::UnexpectedZeroBytes { .. })));

    let sub = check_scaling(
        "neg_sublinear_lcg",
        256,
        5,
        |n| n,
        |&n| {
            let mut s = 1_u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    let e2 = sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 });
    assert!(matches!(e2, Err(BenchError::SublinearLimitExceeded { .. })));
    Ok(())
}

/// Pure-Zed import header for the Rust-to-Zed differential oracle probe.
pub const ORACLE_PROBE_IMPORTS: &str = concat!(
    "import fixtures.{corrupt_digest, mk_div_by_zero_witness, mod_digest};\n",
    "import intern.interner.{interner_new};\n",
    "import verify.cert.{DomainFactJust, FusionCert, RewriteStep, VerifyCert};\n",
    "import verify.cert_codec.{decode_verify_cert};\n",
    "import verify.cert_replay.{combined_context_strict, verify_combined_cert};\n",
    "import verify.fuse_check.{verify_fusion_step};\n",
    "import verify.fuse_check.error.{fuse_check_context_strict};\n",
    "import verify.law_replay.{replay_law_cert};\n",
    "import verify.law_replay.error.{law_replay_context_strict};\n",
    "import verify.linear.{FarkasCert};\n",
    "import zir.codec_bin.{decode_binary};\n",
);

/// Pure-Zed body verifying differential parity on valid + all 5 tampered rejection classes.
pub const ORACLE_PROBE_BODY: &str = concat!(
    "  ctx = combined_context_strict();\n",
    "  ok_valid = match decode_binary(b_before, interner_new()) {\n",
    "    #err(_) -> false,\n",
    "    (it1, mb) -> match decode_binary(b_after, it1) {\n",
    "      #err(_) -> false,\n",
    "      (it2, ma) -> match decode_verify_cert(b_cert) {\n",
    "        #err(_) -> false,\n",
    "        #ok(c) -> match verify_combined_cert(mb, ma, c, it2, ctx) {\n",
    "          #ok(r) -> r.law_steps == 1 && r.domain_fact_steps == 1,\n",
    "          _ -> false,\n",
    "        },\n",
    "      },\n",
    "    },\n",
    "  };\n",
    "  ok_hash = match decode_binary(b_after, interner_new()) {\n",
    "    #err(_) -> false,\n",
    "    (it1, ma) -> {\n",
    "      bad = corrupt_digest(0xBEEF);\n",
    "      hc = VerifyCert(initial_addr: bad, final_addr: bad, steps: []);\n",
    "      match verify_combined_cert(ma, ma, hc, it1, ctx) {\n",
    "        #err(#initialHashMismatch) -> true,\n",
    "        _ -> false,\n",
    "      }\n",
    "    },\n",
    "  };\n",
    "  ok_uniq = match decode_binary(b_uniq, interner_new()) {\n",
    "    #err(_) -> false,\n",
    "    (it1, mu) -> {\n",
    "      hu = mod_digest(mu, it1);\n",
    "      idc = VerifyCert(initial_addr: hu, final_addr: hu, steps: []);\n",
    "      c1 = match verify_combined_cert(mu, mu, idc, it1, ctx) {\n",
    "        #err(#rcOrSignature(#forgedUniqueAlias(_))) -> true,\n",
    "        _ -> false,\n",
    "      };\n",
    "      c2 = match replay_law_cert(mu, mu, idc, it1, law_replay_context_strict()) {\n",
    "        #err(#forgedUniqueAlias(_, _)) -> true,\n",
    "        _ -> false,\n",
    "      };\n",
    "      c1 && c2\n",
    "    },\n",
    "  };\n",
    "  ok_farkas = match decode_binary(b_after, interner_new()) {\n",
    "    #err(_) -> false,\n",
    "    (it1, ma) -> {\n",
    "      ha = mod_digest(ma, it1);\n",
    "      bw = mk_div_by_zero_witness(5) with { cert = FarkasCert(steps: []) };\n",
    "      dj = #justDomainFact(DomainFactJust(kind: #divByZeroCheck, witness: bw));\n",
    "      st = RewriteStep(before: ha, after: ha, matched: [1], justification: dj);\n",
    "      fc = VerifyCert(initial_addr: ha, final_addr: ha, steps: [st]);\n",
    "      match verify_combined_cert(ma, ma, fc, it1, ctx) {\n",
    "        #err(#invalidCert(#linear(0, #emptyCertificate))) -> true,\n",
    "        #err(#invalidDomainFactWitness(0, #emptyCertificate)) -> true,\n",
    "        _ -> false,\n",
    "      }\n",
    "    },\n",
    "  };\n",
    "  ok_imp = match decode_binary(b_imp, interner_new()) {\n",
    "    #err(_) -> false,\n",
    "    (it1, mi) -> {\n",
    "      hi = mod_digest(mi, it1);\n",
    "      fj = #justFusion(FusionCert(builder: #appender, producers: [0], consumers: [1], fused: 0));\n",
    "      st = RewriteStep(before: hi, after: hi, matched: [0, 1], justification: fj);\n",
    "      ic = VerifyCert(initial_addr: hi, final_addr: hi, steps: [st]);\n",
    "      match verify_combined_cert(mi, mi, ic, it1, ctx) {\n",
    "        #err(#fusionStep(0, #impureBarrier(0))) -> true,\n",
    "        _ -> false,\n",
    "      }\n",
    "    },\n",
    "  };\n",
    "  ok_exp = match decode_binary(b_eb, interner_new()) {\n",
    "    #err(_) -> false,\n",
    "    (it1, meb) -> match decode_binary(b_ea, it1) {\n",
    "      #err(_) -> false,\n",
    "      (it2, mea) -> {\n",
    "        fj = #justFusion(FusionCert(builder: #appender, producers: [0], consumers: [1], fused: 0));\n",
    "        st = RewriteStep(\n",
    "          before: mod_digest(meb, it2),\n",
    "          after: mod_digest(mea, it2),\n",
    "          matched: [0, 1],\n",
    "          justification: fj,\n",
    "        );\n",
    "        match verify_fusion_step(meb, mea, st, it2, fuse_check_context_strict()) {\n",
    "          #err(#signatureMismatch(0, _)) -> true,\n",
    "          _ -> false,\n",
    "        }\n",
    "      },\n",
    "    },\n",
    "  };\n",
    "  if ok_valid && ok_hash && ok_uniq && ok_farkas && ok_imp && ok_exp { 42 } else { 0 }\n}\n",
);
