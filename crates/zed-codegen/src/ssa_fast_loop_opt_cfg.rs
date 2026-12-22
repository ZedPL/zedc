//! Post-lowering CLIF control-flow simplification for fast `Theta` loops (`0` `unsafe`).
//!
//! 1. Constant-condition `Brif` folding (collapsing `ArrayLen` flat-tag guards).
//! 2. Dominator-scoped interval propagation and overflow elimination (`iv` submodule).
//! 3. Entry-reachability dead-block pruning (deleting unreachable cold runtime calls).
//! 4. Single-predecessor `Jump` block coalescing into single-block inner self-loops.

#![forbid(unsafe_code)]

#[path = "ssa_fast_loop_opt_cfg_iv.rs"]
pub(super) mod iv;

pub(super) use iv::compute_proven_loop_ivs;

use cranelift_codegen::cursor::{Cursor, FuncCursor};
use cranelift_codegen::dominator_tree::DominatorTree;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, BlockArg, DataFlowGraph, Function, Inst, InstBuilder, InstructionData, Opcode, Value,
    ValueDef,
};

pub(super) fn build_dom_children(
    func: &Function,
    domtree: &DominatorTree,
    layout_pos: &FastHashMap<Block, usize>,
) -> FastHashMap<Block, Vec<Block>> {
    let mut children: FastHashMap<Block, Vec<Block>> = FastHashMap::default();
    for b in func.layout.blocks() {
        if domtree.is_reachable(b)
            && let Some(parent) = domtree.idom(b)
            && parent != b
        {
            children.entry(parent).or_default().push(b);
        }
    }
    for kids in children.values_mut() {
        kids.sort_unstable_by_key(|b| layout_pos.get(b).copied().unwrap_or(usize::MAX));
    }
    children
}

pub(super) fn extract_edge_args(func: &Function, pred: Block, target: Block) -> Option<Vec<Value>> {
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

pub(super) fn collect_dom_subtree(
    root: Block,
    children: &FastHashMap<Block, Vec<Block>>,
    layout_pos: &FastHashMap<Block, usize>,
) -> Vec<Block> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(b) = stack.pop() {
        out.push(b);
        if let Some(kids) = children.get(&b) {
            stack.extend(kids.iter().copied());
        }
    }
    if out.len() > 1 {
        out.sort_unstable_by_key(|b| layout_pos.get(b).copied().unwrap_or(usize::MAX));
    }
    out
}
use zed_hash::{FastHashMap, FastHashSet};

use super::unwrap_bool_cond;

/// Proven closed signed 64-bit interval `[lo, hi]` (`lo <= hi`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Interval {
    pub(super) lo: i64,
    pub(super) hi: i64,
}

impl Interval {
    pub(super) const fn exact(c: i64) -> Self {
        Self { lo: c, hi: c }
    }

    pub(super) fn intersect(self, other: Self) -> Option<Self> {
        let (lo, hi) = (self.lo.max(other.lo), self.hi.min(other.hi));
        (lo <= hi).then_some(Self { lo, hi })
    }

    pub(super) fn checked_add(self, rhs: Self) -> Option<Self> {
        Some(Self {
            lo: self.lo.checked_add(rhs.lo)?,
            hi: self.hi.checked_add(rhs.hi)?,
        })
    }

    pub(super) fn checked_sub(self, rhs: Self) -> Option<Self> {
        Some(Self {
            lo: self.lo.checked_sub(rhs.hi)?,
            hi: self.hi.checked_sub(rhs.lo)?,
        })
    }

    pub(super) fn checked_mul(self, rhs: Self) -> Option<Self> {
        let p0 = self.lo.checked_mul(rhs.lo)?;
        let p1 = self.lo.checked_mul(rhs.hi)?;
        let p2 = self.hi.checked_mul(rhs.lo)?;
        let p3 = self.hi.checked_mul(rhs.hi)?;
        Some(Self {
            lo: p0.min(p1).min(p2).min(p3),
            hi: p0.max(p1).max(p2).max(p3),
        })
    }
}

pub(crate) fn build_predecessors(func: &Function) -> FastHashMap<Block, Vec<Block>> {
    let mut preds: FastHashMap<Block, Vec<Block>> = FastHashMap::default();
    for block in func.layout.blocks() {
        if let Some(term) = func.layout.last_inst(block) {
            for bc in func.dfg.insts[term]
                .branch_destination(&func.dfg.jump_tables, &func.dfg.exception_tables)
            {
                let dst = bc.block(&func.dfg.value_lists);
                let entry = preds.entry(dst).or_default();
                if !entry.contains(&block) {
                    entry.push(block);
                }
            }
        }
    }
    preds
}

/// Simplifies fast-loop CFG: folds constant/proven branches and bounded signed
/// overflow checks, prunes unreachable cold blocks, and coalesces `Jump` chains.
pub(super) fn simplify_fast_loop_cfg(func: &mut Function) {
    for _ in 0..3 {
        fold_constant_brifs(func);
        prune_unreachable_blocks(func);
        let folded_ovf = fold_proven_overflows_and_guards(func);
        fold_constant_brifs(func);
        prune_unreachable_blocks(func);
        let merged = coalesce_trivial_jumps(func);
        if !folded_ovf && !merged {
            break;
        }
    }
}

const fn eval_int_cc(cc: IntCC, a: i64, b: i64) -> bool {
    match cc {
        IntCC::Equal => a == b,
        IntCC::NotEqual => a != b,
        IntCC::SignedLessThan => a < b,
        IntCC::SignedGreaterThanOrEqual => a >= b,
        IntCC::SignedGreaterThan => a > b,
        IntCC::SignedLessThanOrEqual => a <= b,
        IntCC::UnsignedLessThan => (a as u64) < (b as u64),
        IntCC::UnsignedGreaterThanOrEqual => (a as u64) >= (b as u64),
        IntCC::UnsignedGreaterThan => (a as u64) > (b as u64),
        IntCC::UnsignedLessThanOrEqual => (a as u64) <= (b as u64),
    }
}

fn eval_const_i64(dfg: &DataFlowGraph, v: Value, depth: u8) -> Option<i64> {
    if depth == 0 {
        return None;
    }
    let v = dfg.resolve_aliases(v);
    let ValueDef::Result(inst, 0) = dfg.value_def(v) else {
        return None;
    };
    match dfg.insts[inst] {
        InstructionData::UnaryImm {
            opcode: Opcode::Iconst,
            imm,
        } => Some(imm.bits()),
        InstructionData::Unary {
            opcode: Opcode::Uextend,
            arg,
        } => {
            let c = eval_const_i64(dfg, arg, depth - 1)?;
            let bits = dfg.value_type(arg).bits().min(64);
            let mask = u64::MAX >> (64 - bits);
            Some(((c as u64) & mask) as i64)
        }
        InstructionData::Binary {
            opcode,
            args: [a, b],
        } => {
            let ca = eval_const_i64(dfg, a, depth - 1)?;
            let cb = eval_const_i64(dfg, b, depth - 1)?;
            match opcode {
                Opcode::Iadd => Some(ca.wrapping_add(cb)),
                Opcode::Isub => Some(ca.wrapping_sub(cb)),
                Opcode::Band => Some(ca & cb),
                Opcode::Bor => Some(ca | cb),
                Opcode::Bxor => Some(ca ^ cb),
                _ => None,
            }
        }
        InstructionData::IntCompare {
            opcode: Opcode::Icmp,
            cond,
            args: [a, b],
        } => {
            let ca = eval_const_i64(dfg, a, depth - 1)?;
            let cb = eval_const_i64(dfg, b, depth - 1)?;
            Some(i64::from(eval_int_cc(cond, ca, cb)))
        }
        _ => None,
    }
}

fn fold_constant_brifs(func: &mut Function) {
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for block in blocks {
        let Some(term) = func.layout.last_inst(block) else {
            continue;
        };
        let InstructionData::Brif {
            arg, blocks: dests, ..
        } = func.dfg.insts[term]
        else {
            continue;
        };
        let Some(c) = eval_const_i64(&func.dfg, arg, 6) else {
            continue;
        };
        let chosen = if c != 0 { dests[0] } else { dests[1] };
        let dst_blk = chosen.block(&func.dfg.value_lists);
        let dst_args: Vec<BlockArg> = chosen.args(&func.dfg.value_lists).collect();
        let mut cur = FuncCursor::new(func);
        cur.goto_inst(term);
        cur.ins().jump(dst_blk, &dst_args);
        cur.func.layout.remove_inst(term);
    }
}

pub(super) fn reachable_blocks(
    func: &Function,
    entry: Block,
    skip: Option<Block>,
) -> FastHashSet<Block> {
    let mut seen = FastHashSet::default();
    if Some(entry) == skip {
        return seen;
    }
    let mut stack = vec![entry];
    seen.insert(entry);
    while let Some(b) = stack.pop() {
        if let Some(term) = func.layout.last_inst(b) {
            for bc in func.dfg.insts[term]
                .branch_destination(&func.dfg.jump_tables, &func.dfg.exception_tables)
            {
                let dst = bc.block(&func.dfg.value_lists);
                if Some(dst) != skip && seen.insert(dst) {
                    stack.push(dst);
                }
            }
        }
    }
    seen
}

fn prune_unreachable_blocks(func: &mut Function) {
    let Some(entry) = func.layout.entry_block() else {
        return;
    };
    let live = reachable_blocks(func, entry, None);
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for b in blocks {
        if !live.contains(&b) {
            let insts: Vec<Inst> = func.layout.block_insts(b).collect();
            for inst in insts {
                func.layout.remove_inst(inst);
            }
            func.layout.remove_block(b);
        }
    }
}

fn coalesce_trivial_jumps(func: &mut Function) -> bool {
    let Some(entry) = func.layout.entry_block() else {
        return false;
    };
    let mut any_merged = false;
    for _ in 0..12 {
        let preds = build_predecessors(func);
        let blocks: Vec<Block> = func.layout.blocks().collect();
        let mut merged_pass = false;
        for b1 in blocks {
            if !func.layout.is_block_inserted(b1) {
                continue;
            }
            let Some(term) = func.layout.last_inst(b1) else {
                continue;
            };
            let InstructionData::Jump { destination, .. } = func.dfg.insts[term] else {
                continue;
            };
            let b2 = destination.block(&func.dfg.value_lists);
            if b2 == entry || b2 == b1 || preds.get(&b2).map(Vec::as_slice) != Some(&[b1]) {
                continue;
            }
            let raw_args: Vec<Option<Value>> = destination
                .args(&func.dfg.value_lists)
                .map(|a| a.as_value())
                .collect();
            let b2_params: Vec<Value> = func.dfg.block_params(b2).to_vec();
            if raw_args.len() != b2_params.len() || raw_args.iter().any(Option::is_none) {
                continue;
            }
            for (&p, arg_opt) in b2_params.iter().zip(raw_args.iter()).rev() {
                if let Some(arg) = *arg_opt {
                    let target = func.dfg.resolve_aliases(arg);
                    func.dfg.remove_block_param(p);
                    if p != target {
                        func.dfg.change_to_alias(p, target);
                    }
                }
            }
            func.layout.remove_inst(term);
            let b2_insts: Vec<Inst> = func.layout.block_insts(b2).collect();
            for inst in b2_insts {
                func.layout.remove_inst(inst);
                func.layout.append_inst(inst, b1);
            }
            func.layout.remove_block(b2);
            func.dfg.resolve_all_aliases();
            merged_pass = true;
            any_merged = true;
            break;
        }
        if !merged_pass {
            break;
        }
    }
    any_merged
}

fn fold_proven_overflows_and_guards(func: &mut Function) -> bool {
    let mut brif_count = 0usize;
    let mut has_ovf = false;
    for b in func.layout.blocks() {
        for inst in func.layout.block_insts(b) {
            match func.dfg.insts[inst] {
                InstructionData::Binary {
                    opcode: Opcode::SaddOverflow | Opcode::SsubOverflow | Opcode::SmulOverflow,
                    ..
                } => has_ovf = true,
                InstructionData::Brif { .. } => brif_count += 1,
                _ => {}
            }
        }
    }
    if !has_ovf && brif_count < 2 {
        return false;
    }
    let scopes = iv::collect_dominated_scopes(func);
    let mut changed = false;
    let base_iv = scopes.first().map(|(_, _, iv)| iv);
    for (idx, (dom_set, facts, iv_map)) in scopes.iter().enumerate() {
        if idx > 0 && facts.is_empty() && iv_map.is_empty() {
            continue;
        }
        for &block in dom_set {
            if !func.layout.is_block_inserted(block) {
                continue;
            }
            if !facts.is_empty()
                && let Some(term) = func.layout.last_inst(block)
                && let InstructionData::Brif {
                    arg, blocks: dests, ..
                } = func.dfg.insts[term]
                && facts.contains(&unwrap_bool_cond(&func.dfg, arg))
            {
                let dst = dests[0].block(&func.dfg.value_lists);
                let args: Vec<BlockArg> = dests[0].args(&func.dfg.value_lists).collect();
                let mut cur = FuncCursor::new(func);
                cur.goto_inst(term);
                cur.ins().jump(dst, &args);
                cur.func.layout.remove_inst(term);
                changed = true;
            }
            if has_ovf && !iv_map.is_empty() {
                changed |=
                    fold_block_overflows(func, block, iv_map, if idx > 0 { base_iv } else { None });
            }
        }
    }
    if changed {
        func.dfg.resolve_all_aliases();
    }
    changed
}

fn fold_block_overflows(
    func: &mut Function,
    block: Block,
    iv_map: &FastHashMap<Value, Interval>,
    fallback_iv: Option<&FastHashMap<Value, Interval>>,
) -> bool {
    let mut changed = false;
    let insts: Vec<Inst> = func.layout.block_insts(block).collect();
    for inst in insts {
        let InstructionData::Binary {
            opcode: op @ (Opcode::SaddOverflow | Opcode::SsubOverflow | Opcode::SmulOverflow),
            args: [a, b],
        } = func.dfg.insts[inst]
        else {
            continue;
        };
        let (ra, rb) = (func.dfg.resolve_aliases(a), func.dfg.resolve_aliases(b));
        let ia = iv_map
            .get(&ra)
            .or_else(|| fallback_iv.and_then(|m| m.get(&ra)))
            .copied();
        let ib = iv_map
            .get(&rb)
            .or_else(|| fallback_iv.and_then(|m| m.get(&rb)))
            .copied();
        let (Some(ia), Some(ib)) = (ia, ib) else {
            continue;
        };
        let safe = match op {
            Opcode::SaddOverflow => ia.checked_add(ib).is_some(),
            Opcode::SsubOverflow => ia.checked_sub(ib).is_some(),
            _ => ia.checked_mul(ib).is_some(),
        };
        if !safe || func.dfg.inst_results(inst).len() != 2 {
            continue;
        }
        let (r0, r1) = (
            func.dfg.inst_results(inst)[0],
            func.dfg.inst_results(inst)[1],
        );
        let ovf_ty = func.dfg.value_type(r1);
        let mut cur = FuncCursor::new(func);
        cur.goto_inst(inst);
        let plain = match op {
            Opcode::SaddOverflow => cur.ins().iadd(ra, rb),
            Opcode::SsubOverflow => cur.ins().isub(ra, rb),
            _ => cur.ins().imul(ra, rb),
        };
        let z_ovf = cur.ins().iconst(ovf_ty, 0);
        cur.func.dfg.detach_inst_results(inst);
        cur.func.dfg.change_to_alias(r0, plain);
        cur.func.dfg.change_to_alias(r1, z_ovf);
        cur.func.layout.remove_inst(inst);
        changed = true;
    }
    changed
}
