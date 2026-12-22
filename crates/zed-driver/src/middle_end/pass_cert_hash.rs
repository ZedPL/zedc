//! Direct binary structural BLAKE3 hashing for [`super::module_structural_hash`].
//!
//! Replaces `std::fmt::Debug` formatting into the hasher with compact binary
//! tags and an iterative reusable stack for nested [`ZirType`] trees.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Hasher};
use zed_zir::hash::{hash_int, hash_region_kind};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, CostHint, DomainSummary, EdgeFact, ForkMode, JoinMode,
    NodeKind, ParBoolOp, PortOp, PrimOp, Purity, ZirModule, ZirType,
};

fn hash_prim_structural(h: &mut Hasher, op: PrimOp) {
    match op {
        PrimOp::TupleGet(idx) => {
            h.write_tag(240);
            h.write_u32(idx);
        }
        PrimOp::AtomWrap(s) => {
            h.write_tag(241);
            h.write_u32(s.0);
        }
        PrimOp::AtomIs(s) => {
            h.write_tag(242);
            h.write_u32(s.0);
        }
        PrimOp::RecordGet(s) => {
            h.write_tag(243);
            h.write_u32(s.0);
        }
        PrimOp::RecordWith(s) => {
            h.write_tag(244);
            h.write_u32(s.0);
        }
        PrimOp::RangeMake { inclusive } => {
            h.write_tag(245);
            h.write_bool(inclusive);
        }
        PrimOp::TargetHasIntrinsic(id) => {
            h.write_tag(246);
            h.write_u32(u32::from(id.to_u16()));
        }
        other => {
            let mut hasher = zed_hash::DetHasher::new();
            std::hash::Hash::hash(&other, &mut hasher);
            h.write_tag(247);
            h.write_u64(std::hash::Hasher::finish(&hasher));
        }
    }
}

fn hash_node_kind_structural(h: &mut Hasher, kind: NodeKind) {
    match kind {
        NodeKind::Const(cid) => {
            h.write_tag(0);
            h.write_u32(cid.0);
        }
        NodeKind::Prim(op) => {
            h.write_tag(1);
            hash_prim_structural(h, op);
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            h.write_tag(2);
            h.write_u32(body.0);
            h.write_u32(param_count);
            h.write_u32(result_count);
        }
        NodeKind::Apply { target } => {
            h.write_tag(3);
            match target {
                ApplyTarget::Direct(fid) => {
                    h.write_tag(0);
                    h.write_u32(fid.0);
                }
                ApplyTarget::Indirect => h.write_tag(1),
            }
        }
        NodeKind::Gamma { branches } => {
            h.write_tag(4);
            h.write_u32(branches.start);
            h.write_u32(branches.len);
        }
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => {
            h.write_tag(5);
            h.write_tag(match op {
                ParBoolOp::And => 0,
                ParBoolOp::Or => 1,
            });
            h.write_bool(full_scan);
            h.write_u32(branches.start);
            h.write_u32(branches.len);
        }
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => {
            h.write_tag(6);
            h.write_tag(match join_mode {
                JoinMode::All => 0,
                JoinMode::CancelOnFalse => 1,
                JoinMode::CancelOnTrue => 2,
                JoinMode::SpeculativeSelect => 3,
            });
            h.write_tag(match fork_mode {
                ForkMode::Always => 0,
                ForkMode::Guarded => 1,
                ForkMode::Inline => 2,
            });
            h.write_u32(spec_arm_mask);
            h.write_u32(branches.start);
            h.write_u32(branches.len);
        }
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => {
            h.write_tag(7);
            h.write_tag(match fork_mode {
                ForkMode::Always => 0,
                ForkMode::Guarded => 1,
                ForkMode::Inline => 2,
            });
            h.write_u32(chunks.start);
            h.write_u32(chunks.len);
            h.write_u32(schedule_idx);
        }
        NodeKind::Theta { body } => {
            h.write_tag(8);
            h.write_u32(body.0);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            h.write_tag(9);
            h.write_u32(body.0);
            h.write_u32(arms.start);
            h.write_u32(arms.len);
            h.write_option(default_arm.as_ref(), |h, r| h.write_u32(r.0));
        }
        NodeKind::PortCall { port, op } => {
            h.write_tag(10);
            h.write_u32(port.0);
            h.write_tag(match op {
                PortOp::Read => 0,
                PortOp::Push => 1,
                PortOp::Sync => 2,
            });
        }
        NodeKind::LoadParam { index } => {
            h.write_tag(11);
            h.write_u32(index);
        }
        NodeKind::Return => h.write_tag(12),
    }
}

fn hash_const_structural(h: &mut Hasher, c: &ConstVal) {
    match c {
        ConstVal::Unit => h.write_tag(0),
        ConstVal::Bool(b) => h.write_variant(1, |h| h.write_bool(*b)),
        ConstVal::Int(i) => h.write_variant(2, |h| hash_int(h, i)),
        ConstVal::Rat(r) => h.write_variant(3, |h| {
            hash_int(h, r.num_ref());
            hash_int(h, r.den_ref());
        }),
        ConstVal::F64(f) => h.write_variant(4, |h| h.write_u64(f.to_bits())),
        ConstVal::F32(f) => h.write_variant(5, |h| h.write_u32(f.to_bits())),
        ConstVal::Str(s) => h.write_variant(6, |h| h.write_str(s)),
        ConstVal::Bytes(b) => h.write_variant(7, |h| h.write_bytes(b)),
        ConstVal::Atom(s) => h.write_variant(8, |h| h.write_u32(s.0)),
    }
}

fn try_hash_leaf_type_structural(h: &mut Hasher, ty: &ZirType) -> bool {
    match ty {
        ZirType::Unknown => h.write_tag(0),
        ZirType::Unit => h.write_tag(1),
        ZirType::Bool => h.write_tag(2),
        ZirType::Int => h.write_tag(3),
        ZirType::Rat => h.write_tag(4),
        ZirType::F64 => h.write_tag(5),
        ZirType::F32 => h.write_tag(6),
        ZirType::Str => h.write_tag(7),
        ZirType::Bytes => h.write_tag(8),
        ZirType::Atom(opt) => {
            h.write_variant(9, |h| h.write_option(opt.as_ref(), |h, s| h.write_u32(s.0)));
        }
        ZirType::State(s) => h.write_variant(10, |h| h.write_u32(s.0)),
        _ => return false,
    }
    true
}

fn hash_type_structural<'a>(h: &mut Hasher, root: &'a ZirType, stack: &mut Vec<&'a ZirType>) {
    if try_hash_leaf_type_structural(h, root) {
        return;
    }
    stack.clear();
    stack.push(root);
    while let Some(ty) = stack.pop() {
        if try_hash_leaf_type_structural(h, ty) {
            continue;
        }
        match ty {
            ZirType::Tuple(elems) => {
                h.write_tag(11);
                h.write_u64(elems.len() as u64);
                stack.extend(elems.iter().rev());
            }
            ZirType::Array(e) | ZirType::Set(e) | ZirType::Range(e) => {
                h.write_tag(match ty {
                    ZirType::Array(_) => 12,
                    ZirType::Set(_) => 17,
                    _ => 18,
                });
                stack.push(e);
            }
            ZirType::Function { params, results } => {
                h.write_tag(13);
                h.write_u64(params.len() as u64);
                h.write_u64(results.len() as u64);
                stack.extend(results.iter().rev());
                stack.extend(params.iter().rev());
            }
            ZirType::Union(alts) => {
                h.write_tag(14);
                h.write_u64(alts.len() as u64);
                stack.extend(alts.iter().rev());
            }
            ZirType::Record(fields) => {
                h.write_tag(15);
                h.write_u64(fields.len() as u64);
                for (sym, _) in fields {
                    h.write_u32(sym.0);
                }
                for (_, fty) in fields.iter().rev() {
                    stack.push(fty);
                }
            }
            ZirType::Map(k, v) => {
                h.write_tag(16);
                stack.push(v);
                stack.push(k);
            }
            _ => {}
        }
    }
}

fn hash_domain_structural(h: &mut Hasher, dom: &DomainSummary) {
    h.write_bool(dom.is_bottom);
    h.write_option(dom.interval.as_ref(), |h, iv| {
        h.write_option(iv.lo.as_ref(), hash_int);
        h.write_option(iv.hi.as_ref(), hash_int);
    });
    h.write_option(dom.congruence.as_ref(), |h, c| {
        hash_int(h, &c.rem);
        hash_int(h, &c.modulus);
    });
    h.write_option(dom.finite_set.as_ref(), |h, set| {
        h.write_slice(set, hash_int);
    });
}

fn hash_edge_fact_structural<'a>(h: &mut Hasher, ef: &'a EdgeFact, stack: &mut Vec<&'a ZirType>) {
    hash_type_structural(h, &ef.ty, stack);
    h.write_option(ef.domain.as_ref(), hash_domain_structural);
    match ef.alias {
        AliasClass::Unknown => h.write_tag(0),
        AliasClass::Unique => h.write_tag(1),
        AliasClass::Shared => h.write_tag(2),
        AliasClass::Borrowed => h.write_tag(3),
        AliasClass::Region(rid) => h.write_variant(4, |h| h.write_u32(rid.0)),
    }
    h.write_tag(match ef.purity {
        Purity::Pure => 0,
        Purity::ReadOnly => 1,
        Purity::Impure => 2,
    });
    match ef.cost {
        CostHint::Unknown => h.write_tag(0),
        CostHint::Constant(c) => h.write_variant(1, |h| h.write_u64(c)),
        CostHint::Linear => h.write_tag(2),
        CostHint::LinearLog => h.write_tag(3),
        CostHint::Bounded { work, alloc_bytes } => h.write_variant(4, |h| {
            h.write_u64(work);
            h.write_u64(alloc_bytes);
        }),
        CostHint::WorkSpan {
            work_lb,
            work_ub,
            depth_ub,
            alloc_bytes_ub,
            super_constant,
        } => h.write_variant(5, |h| {
            h.write_u64(work_lb);
            h.write_u64(work_ub);
            h.write_u64(depth_ub);
            h.write_u64(alloc_bytes_ub);
            h.write_bool(super_constant);
        }),
    }
    h.write_option(ef.fact_addr.as_ref(), |h, a| h.write_digest(a.0));
}

fn hash_edge_facts_parallel(h: &mut Hasher, facts: &[EdgeFact]) {
    let total = facts.len();
    let threads = std::env::var("ZED_CODEGEN_THREADS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .map_or_else(
            || {
                std::thread::available_parallelism()
                    .map(std::num::NonZeroUsize::get)
                    .unwrap_or(1)
                    .min(16)
            },
            |n| n.max(1),
        );
    if total < 8192 || threads <= 1 {
        let mut type_stack = Vec::new();
        for ef in facts {
            hash_edge_fact_structural(h, ef, &mut type_stack);
        }
        return;
    }
    let chunk_size = total.div_ceil(threads).max(4096);
    let chunks: Vec<&[EdgeFact]> = facts.chunks(chunk_size).collect();
    let digests: Vec<Digest> = std::thread::scope(|s| {
        let handles: Vec<_> = chunks
            .iter()
            .map(|&slice| {
                s.spawn(move || {
                    let mut ch = Hasher::with_domain("zed.middle_end.pass_cert.v3.ef_chunk");
                    let mut type_stack = Vec::new();
                    for ef in slice {
                        hash_edge_fact_structural(&mut ch, ef, &mut type_stack);
                    }
                    ch.finish()
                })
            })
            .collect();
        handles
            .into_iter()
            .filter_map(|jh| jh.join().ok())
            .collect()
    });
    h.write_tag(0xEE);
    h.write_u64(digests.len() as u64);
    for d in digests {
        h.write_digest(d);
    }
}

/// Computes an `O(|ZIR|)` deterministic binary structural BLAKE3 digest over `module`.
#[must_use]
pub(super) fn hash_module_binary(module: &ZirModule) -> Digest {
    let mut h = Hasher::with_domain("zed.middle_end.pass_cert.v3");
    h.write_u32(module.entry.map_or(u32::MAX, |f| f.0));
    h.write_u64(module.funcs.len() as u64);
    h.write_u64(module.regions.len() as u64);
    h.write_u64(module.nodes.len() as u64);
    h.write_u64(module.consts.len() as u64);
    h.write_u64(module.edge_facts.len() as u64);
    h.write_u64(module.ad_sites.len() as u64);
    h.write_u64(module.ddg_ranks.len() as u64);
    h.write_u64(module.cryptosafe_funcs.len() as u64);
    for fid in &module.cryptosafe_funcs {
        h.write_u32(fid.0);
    }
    for f in module.funcs.values() {
        h.write_u32(f.name.0);
        h.write_u32(f.body.0);
        h.write_bool(f.exported);
    }
    for r in module.regions.values() {
        hash_region_kind(&mut h, r.kind);
        h.write_u64(r.params.len() as u64);
        for v in &r.params {
            h.write_u32(v.0);
        }
        h.write_u64(r.nodes.len() as u64);
        for nid in &r.nodes {
            h.write_u32(nid.0);
        }
        h.write_u64(r.results.len() as u64);
        for v in &r.results {
            h.write_u32(v.0);
        }
    }
    for (nid, n) in module.nodes.iter_enumerated() {
        hash_node_kind_structural(&mut h, n.kind);
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let outputs = module.node_outputs(nid).unwrap_or(&[]);
        h.write_u32(u32::try_from(inputs.len()).unwrap_or(u32::MAX));
        for v in inputs {
            h.write_u32(v.0);
        }
        h.write_u32(u32::try_from(outputs.len()).unwrap_or(u32::MAX));
        for v in outputs {
            h.write_u32(v.0);
        }
    }
    for c in module.consts.values() {
        hash_const_structural(&mut h, c);
    }
    hash_edge_facts_parallel(&mut h, &module.edge_facts);
    h.finish()
}
