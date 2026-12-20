//! Dominator-scoped inductive interval propagation (`ssa_fast_loop_opt_cfg`
//! interval submodule, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, DataFlowGraph, Function, Inst, InstructionData, Opcode, Value, ValueDef, types,
};
use zed_hash::{FastHashMap, FastHashSet};

use super::{Interval, build_predecessors, reachable_blocks};
use crate::code_inspect::clif_opt::{resolve_i64_const, unwrap_bool_cond};

const MAX_SAFE_IV_HI: i64 = 1 << 31;

pub(super) type DomScope = (
    FastHashSet<Block>,
    FastHashSet<Value>,
    FastHashMap<Value, Interval>,
);

fn collect_conjunct_facts(
    dfg: &DataFlowGraph,
    cond: Value,
    true_set: &mut FastHashSet<Value>,
    iv_map: &mut FastHashMap<Value, Interval>,
) {
    let mut stack = vec![cond];
    while let Some(raw) = stack.pop() {
        let v = unwrap_bool_cond(dfg, raw);
        if !true_set.insert(v) {
            continue;
        }
        let ValueDef::Result(inst, 0) = dfg.value_def(v) else {
            continue;
        };
        match dfg.insts[inst] {
            InstructionData::Binary {
                opcode: Opcode::Band,
                args: [a, b],
            } => {
                stack.push(a);
                stack.push(b);
            }
            InstructionData::IntCompare {
                opcode: Opcode::Icmp,
                cond: cc,
                args: [lhs, rhs],
            } => {
                record_cmp_bound(dfg, cc, lhs, rhs, iv_map);
            }
            _ => {}
        }
    }
}

fn record_cmp_bound(
    dfg: &DataFlowGraph,
    cc: IntCC,
    lhs: Value,
    rhs: Value,
    iv_map: &mut FastHashMap<Value, Interval>,
) {
    let x = dfg.resolve_aliases(lhs);
    let Some(c) = resolve_i64_const(dfg, rhs) else {
        return;
    };
    let bound = match cc {
        IntCC::SignedGreaterThanOrEqual => Some(Interval {
            lo: c,
            hi: i64::MAX,
        }),
        IntCC::SignedGreaterThan if c < i64::MAX => Some(Interval {
            lo: c + 1,
            hi: i64::MAX,
        }),
        IntCC::SignedLessThanOrEqual => Some(Interval {
            lo: i64::MIN,
            hi: c,
        }),
        IntCC::SignedLessThan if c > i64::MIN => Some(Interval {
            lo: i64::MIN,
            hi: c - 1,
        }),
        IntCC::UnsignedLessThanOrEqual if c >= 0 => Some(Interval { lo: 0, hi: c }),
        IntCC::UnsignedLessThan if c > 0 => Some(Interval { lo: 0, hi: c - 1 }),
        _ => None,
    };
    if let Some(iv) = bound {
        let cur = iv_map.get(&x).copied().unwrap_or(Interval {
            lo: i64::MIN,
            hi: i64::MAX,
        });
        if let Some(next) = cur.intersect(iv) {
            iv_map.insert(x, next);
        }
    }
}

fn seed_const_intervals(func: &Function) -> FastHashMap<Value, Interval> {
    let mut iv_map = FastHashMap::default();
    for b in func.layout.blocks() {
        for inst in func.layout.block_insts(b) {
            if let Some(&res) = func.dfg.inst_results(inst).first()
                && let Some(c) = resolve_i64_const(&func.dfg, res)
            {
                iv_map.insert(res, Interval::exact(c));
            }
        }
    }
    iv_map
}

pub(super) fn collect_dominated_scopes(func: &Function) -> Vec<DomScope> {
    let mut scopes = Vec::new();
    let Some(entry) = func.layout.entry_block() else {
        return scopes;
    };
    let all_live = reachable_blocks(func, entry, None);
    let preds = build_predecessors(func);
    let base_consts = seed_const_intervals(func);

    let mut entry_iv = base_consts.clone();
    for _ in 0..3 {
        propagate_scope_intervals(func, entry, &all_live, &preds, &mut entry_iv);
    }
    scopes.push((all_live.clone(), FastHashSet::default(), entry_iv));

    for pred in func.layout.blocks() {
        let Some(term) = func.layout.last_inst(pred) else {
            continue;
        };
        let InstructionData::Brif {
            arg, blocks: dests, ..
        } = func.dfg.insts[term]
        else {
            continue;
        };
        let t_blk = dests[0].block(&func.dfg.value_lists);
        let f_blk = dests[1].block(&func.dfg.value_lists);
        if t_blk == f_blk || preds.get(&t_blk).map(Vec::as_slice) != Some(&[pred]) {
            continue;
        }
        let without_t = reachable_blocks(func, entry, Some(t_blk));
        let dom_set: FastHashSet<Block> = all_live
            .iter()
            .copied()
            .filter(|b| !without_t.contains(b))
            .collect();
        if dom_set.is_empty() {
            continue;
        }
        let mut facts = FastHashSet::default();
        let mut iv_map = base_consts.clone();
        collect_conjunct_facts(&func.dfg, arg, &mut facts, &mut iv_map);
        for _ in 0..4 {
            propagate_scope_intervals(func, entry, &dom_set, &preds, &mut iv_map);
        }
        scopes.push((dom_set, facts, iv_map));
    }
    scopes
}

/// Computes proven `[lo, hi]` intervals for `(hdr, param)` pairs across `func`.
pub(in crate::code_inspect::clif_opt) fn compute_proven_loop_ivs(
    func: &Function,
) -> FastHashMap<(Block, Value), Interval> {
    let mut out = FastHashMap::default();
    for (dom_set, _, iv_map) in collect_dominated_scopes(func) {
        for &b in &dom_set {
            for &p in func.dfg.block_params(b) {
                if let Some(&iv) = iv_map.get(&p) {
                    out.entry((b, p))
                        .and_modify(|cur: &mut Interval| {
                            if let Some(m) = cur.intersect(iv) {
                                *cur = m;
                            }
                        })
                        .or_insert(iv);
                }
            }
        }
    }
    out
}

fn propagate_scope_intervals(
    func: &Function,
    entry: Block,
    dom_set: &FastHashSet<Block>,
    preds: &FastHashMap<Block, Vec<Block>>,
    iv_map: &mut FastHashMap<Value, Interval>,
) {
    for b in func.layout.blocks() {
        if !dom_set.contains(&b) {
            continue;
        }
        if let Some(ps) = preds.get(&b) {
            if ps.len() == 1 {
                if let Some(args) = extract_edge_args(func, ps[0], b) {
                    for (&p, &a) in func.dfg.block_params(b).iter().zip(args.iter()) {
                        if let Some(&iv) = iv_map.get(&a) {
                            iv_map.insert(p, iv);
                        }
                    }
                }
            } else if ps.len() == 2 {
                propagate_two_pred_header(func, entry, b, ps, preds, iv_map);
            }
        }
        for inst in func.layout.block_insts(b) {
            propagate_inst_interval(&func.dfg, inst, iv_map);
        }
    }
}

fn extract_edge_args(func: &Function, pred: Block, target: Block) -> Option<Vec<Value>> {
    let term = func.layout.last_inst(pred)?;
    for bc in
        func.dfg.insts[term].branch_destination(&func.dfg.jump_tables, &func.dfg.exception_tables)
    {
        if bc.block(&func.dfg.value_lists) == target {
            let mut out = Vec::new();
            for a in bc.args(&func.dfg.value_lists) {
                out.push(func.dfg.resolve_aliases(a.as_value()?));
            }
            return Some(out);
        }
    }
    None
}

fn unwrap_one_pred_val(
    func: &Function,
    preds: &FastHashMap<Block, Vec<Block>>,
    mut v: Value,
) -> Value {
    for _ in 0..3 {
        v = func.dfg.resolve_aliases(v);
        let ValueDef::Param(blk, idx) = func.dfg.value_def(v) else {
            break;
        };
        let Some([pred]) = preds.get(&blk).map(Vec::as_slice) else {
            break;
        };
        let Some(args) = extract_edge_args(func, *pred, blk) else {
            break;
        };
        let Some(&arg) = args.get(idx) else {
            break;
        };
        v = arg;
    }
    v
}

fn is_plus_one_of(
    func: &Function,
    preds: &FastHashMap<Block, Vec<Block>>,
    cand: Value,
    base: Value,
) -> bool {
    let v = unwrap_one_pred_val(func, preds, cand);
    let ValueDef::Result(inst, 0) = func.dfg.value_def(v) else {
        return false;
    };
    let InstructionData::Binary {
        opcode: Opcode::Iadd | Opcode::SaddOverflow,
        args: [a, b],
    } = func.dfg.insts[inst]
    else {
        return false;
    };
    let (ra, rb) = (
        unwrap_one_pred_val(func, preds, a),
        unwrap_one_pred_val(func, preds, b),
    );
    (ra == base && resolve_i64_const(&func.dfg, rb) == Some(1))
        || (rb == base && resolve_i64_const(&func.dfg, ra) == Some(1))
}

fn propagate_two_pred_header(
    func: &Function,
    entry: Block,
    hdr: Block,
    ps: &[Block],
    preds: &FastHashMap<Block, Vec<Block>>,
    iv_map: &mut FastHashMap<Value, Interval>,
) {
    let without_hdr = reachable_blocks(func, entry, Some(hdr));
    let (entry_pred, back_pred) = match (without_hdr.contains(&ps[0]), without_hdr.contains(&ps[1]))
    {
        (true, false) => (ps[0], ps[1]),
        (false, true) => (ps[1], ps[0]),
        _ => {
            propagate_acyclic_two_pred(func, hdr, ps, iv_map);
            return;
        }
    };
    let (Some(init_args), Some(back_args), Some(term)) = (
        extract_edge_args(func, entry_pred, hdr),
        extract_edge_args(func, back_pred, hdr),
        func.layout.last_inst(back_pred),
    ) else {
        return;
    };
    let params = func.dfg.block_params(hdr);
    for (idx, &p) in params.iter().enumerate() {
        if back_args.get(idx) == Some(&p)
            && let Some(&ia) = init_args.get(idx)
            && let Some(&iv0) = iv_map.get(&ia)
        {
            iv_map.insert(p, iv0);
        }
    }
    let Some((cmp_l, bound_iv)) = extract_backedge_bound(func, preds, iv_map, hdr, term) else {
        return;
    };
    if bound_iv.hi > MAX_SAFE_IV_HI {
        return;
    }
    for (idx, &p) in params.iter().enumerate() {
        if let (Some(&ia), Some(&ba)) = (init_args.get(idx), back_args.get(idx))
            && ba != p
            && unwrap_one_pred_val(func, preds, ba) == unwrap_one_pred_val(func, preds, cmp_l)
            && is_plus_one_of(func, preds, ba, p)
            && let Some(&iv0) = iv_map.get(&ia)
            && iv0.lo >= 0
            && iv0.hi <= MAX_SAFE_IV_HI
        {
            iv_map.insert(
                p,
                Interval {
                    lo: iv0.lo,
                    hi: iv0.hi.max(bound_iv.hi),
                },
            );
        }
    }
}

fn propagate_acyclic_two_pred(
    func: &Function,
    blk: Block,
    ps: &[Block],
    iv_map: &mut FastHashMap<Value, Interval>,
) {
    let (Some(a0), Some(a1)) = (
        extract_edge_args(func, ps[0], blk),
        extract_edge_args(func, ps[1], blk),
    ) else {
        return;
    };
    for (idx, &p) in func.dfg.block_params(blk).iter().enumerate() {
        if let (Some(&v0), Some(&v1)) = (a0.get(idx), a1.get(idx))
            && let (Some(&i0), Some(&i1)) = (iv_map.get(&v0), iv_map.get(&v1))
        {
            iv_map.insert(
                p,
                Interval {
                    lo: i0.lo.min(i1.lo),
                    hi: i0.hi.max(i1.hi),
                },
            );
        }
    }
}

fn propagate_inst_interval(
    dfg: &DataFlowGraph,
    inst: Inst,
    iv_map: &mut FastHashMap<Value, Interval>,
) {
    if let Some((res, interval)) = eval_inst_interval(dfg, inst, iv_map) {
        iv_map.insert(res, interval);
    }
}

fn eval_inst_interval(
    dfg: &DataFlowGraph,
    inst: Inst,
    iv_map: &FastHashMap<Value, Interval>,
) -> Option<(Value, Interval)> {
    let &res = dfg.inst_results(inst).first()?;
    if dfg.value_type(res) != types::I64 {
        return None;
    }
    let iv = match dfg.insts[inst] {
        InstructionData::UnaryImm {
            opcode: Opcode::Iconst,
            imm,
        } => Some(Interval::exact(imm.bits())),
        InstructionData::Binary {
            opcode,
            args: [a, b],
        } => {
            let ia = iv_map.get(&dfg.resolve_aliases(a)).copied()?;
            let ib = iv_map.get(&dfg.resolve_aliases(b)).copied()?;
            match opcode {
                Opcode::Iadd | Opcode::SaddOverflow => ia.checked_add(ib),
                Opcode::Isub | Opcode::SsubOverflow => ia.checked_sub(ib),
                Opcode::Imul | Opcode::SmulOverflow => ia.checked_mul(ib),
                Opcode::Sshr if ib.lo == ib.hi && (0..64).contains(&ib.lo) => Some(Interval {
                    lo: ia.lo >> ib.lo,
                    hi: ia.hi >> ib.lo,
                }),
                _ => None,
            }
        }
        InstructionData::Ternary {
            opcode: Opcode::Select,
            args: [_, t, f],
        } => {
            let it = iv_map.get(&dfg.resolve_aliases(t)).copied()?;
            let jf = iv_map.get(&dfg.resolve_aliases(f)).copied()?;
            Some(Interval {
                lo: it.lo.min(jf.lo),
                hi: it.hi.max(jf.hi),
            })
        }
        _ => None,
    }?;
    Some((res, iv))
}

fn extract_backedge_bound(
    func: &Function,
    preds: &FastHashMap<Block, Vec<Block>>,
    iv_map: &FastHashMap<Value, Interval>,
    hdr: Block,
    term: cranelift_codegen::ir::Inst,
) -> Option<(Value, Interval)> {
    let InstructionData::Brif {
        arg: cond_raw,
        blocks: dests,
        ..
    } = func.dfg.insts[term]
    else {
        return None;
    };
    if dests[0].block(&func.dfg.value_lists) != hdr {
        return None;
    }
    let cond = unwrap_bool_cond(&func.dfg, unwrap_one_pred_val(func, preds, cond_raw));
    let ValueDef::Result(cinst, 0) = func.dfg.value_def(cond) else {
        return None;
    };
    let InstructionData::IntCompare {
        opcode: Opcode::Icmp,
        cond: IntCC::SignedLessThan | IntCC::SignedLessThanOrEqual,
        args: [cmp_l, cmp_r],
    } = func.dfg.insts[cinst]
    else {
        return None;
    };
    Some((
        cmp_l,
        *iv_map.get(&unwrap_one_pred_val(func, preds, cmp_r))?,
    ))
}
