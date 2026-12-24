//! Compile-time specialization planner and word-batched literal helpers for
//! constant binary `ZUG1` user-grammar tables.

#![forbid(unsafe_code)]

use zed_rt::SMALL_INLINE_CAP;
use zed_rt::user_grammar_rt::{
    RtEndian, RtGExpr, RtGrammarProgram, RtRepeatKind, RtRuleKind, RtScalarType,
};

use super::StagedKind;

pub(super) const MAX_BIN_STRUCT_BYTES: usize = 4096;
pub(super) const STACK_FLAT_I64_CAP: usize = 64;
pub(super) const DYN_SER_BUF_CAP: usize = 512;
const MAX_BIN_DEPTH: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct BitFieldSpec {
    pub(super) capture_slot: Option<usize>,
    pub(super) scalar: RtScalarType,
    pub(super) start_bit: u8,
    pub(super) bits: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum TaggedArm {
    Scalar(RtScalarType, RtEndian),
    BytesLit(Vec<u8>),
}

impl TaggedArm {
    pub(super) const fn byte_len(&self) -> usize {
        match self {
            Self::Scalar(sc, _) => scalar_byte_len(*sc),
            Self::BytesLit(b) => b.len(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum BinStep {
    BytesLit(Vec<u8>, Option<usize>),
    Scalar(RtScalarType, RtEndian, Option<usize>),
    BitGroup(usize, bool, Vec<BitFieldSpec>),
    Tagged(usize, Vec<(i64, TaggedArm)>, Option<usize>),
    LengthScalar(usize, RtScalarType, RtEndian, Option<usize>),
    SubStruct(Box<BinaryStructPlan>, usize),
}

impl BinStep {
    pub(super) fn fixed_width(&self) -> Option<usize> {
        match self {
            Self::BytesLit(b, _) => Some(b.len()),
            Self::Scalar(sc, _, _) => Some(scalar_byte_len(*sc)),
            Self::BitGroup(w, _, _) => Some(*w),
            Self::Tagged(_, arms, _) => {
                let w0 = arms.first()?.1.byte_len();
                arms.iter().all(|(_, a)| a.byte_len() == w0).then_some(w0)
            }
            Self::LengthScalar(..) => None,
            Self::SubStruct(sub, _) => sub.fixed_bytes,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct BinaryStructPlan {
    pub(super) fixed_bytes: Option<usize>,
    pub(super) ser_buf_cap: usize,
    pub(super) num_slots: usize,
    pub(super) steps: Vec<BinStep>,
    pub(super) rem_guards: Vec<usize>,
    pub(super) sorted_fields: Vec<(u32, usize)>,
    pub(super) has_cap_lit: bool,
    pub(super) has_uncaptured_var: bool,
    pub(super) has_length_repeat: bool,
}

impl BinaryStructPlan {
    pub(super) fn collect_wolaz_fields(&self, out: &mut Vec<(u32, StagedKind)>) -> usize {
        let mut sym_by_slot = vec![0u32; self.num_slots];
        for &(sym, slot) in &self.sorted_fields {
            if let Some(dst) = sym_by_slot.get_mut(slot) {
                *dst = sym;
            }
        }
        let mut bytes = 24 + self.sorted_fields.len() * 24;
        for step in &self.steps {
            match step {
                BinStep::BytesLit(b, Some(s)) if b.len() > SMALL_INLINE_CAP => {
                    out.push((sym_by_slot[*s], StagedKind::Bytes));
                    bytes = bytes.saturating_add(56 + b.len());
                }
                BinStep::LengthScalar(_, _, _, Some(s)) => {
                    out.push((sym_by_slot[*s], StagedKind::FlatI64));
                    bytes = bytes.saturating_add(24 + STACK_FLAT_I64_CAP * 8);
                }
                BinStep::SubStruct(sub, s) => {
                    out.push((sym_by_slot[*s], StagedKind::Record));
                    bytes = bytes.saturating_add(sub.collect_wolaz_fields(out));
                }
                _ => {}
            }
        }
        bytes
    }
}

pub(super) const fn scalar_byte_len(sc: RtScalarType) -> usize {
    match sc {
        RtScalarType::U8 | RtScalarType::I8 | RtScalarType::Bool => 1,
        RtScalarType::U16 | RtScalarType::I16 => 2,
        RtScalarType::U32 | RtScalarType::I32 | RtScalarType::F32 => 4,
        RtScalarType::Int | RtScalarType::U64 | RtScalarType::I64 | RtScalarType::F64 => 8,
    }
}

pub(super) const fn is_int_scalar(sc: RtScalarType) -> bool {
    !matches!(
        sc,
        RtScalarType::Bool | RtScalarType::F32 | RtScalarType::F64
    )
}

#[derive(Default)]
struct BinPlanAcc {
    steps: Vec<BinStep>,
    capture_syms: Vec<u32>,
    prior_ints: Vec<(u32, usize)>,
    min_static_bytes: usize,
    fixed_total: Option<usize>,
    has_cap_lit: bool,
    has_uncaptured_var: bool,
    has_length_repeat: bool,
    bit_acc: u8,
    bit_lsb: bool,
    bit_fields: Vec<BitFieldSpec>,
}

impl BinPlanAcc {
    fn alloc_slot(&mut self, sym: u32, is_int: bool) -> usize {
        let slot = self.capture_syms.len();
        self.capture_syms.push(sym);
        if is_int {
            self.prior_ints.push((sym, slot));
        }
        slot
    }

    fn find_int_slot(&self, sym: u32) -> Option<usize> {
        self.prior_ints
            .iter()
            .rfind(|&&(s, _)| s == sym)
            .map(|&(_, slot)| slot)
    }

    fn add_static_bytes(&mut self, width: usize) -> Option<()> {
        self.min_static_bytes = self.min_static_bytes.checked_add(width)?;
        (self.min_static_bytes <= MAX_BIN_STRUCT_BYTES).then(|| {
            if let Some(cur) = self.fixed_total {
                self.fixed_total = Some(cur + width);
            }
        })
    }

    fn push_bitfield(
        &mut self,
        cap: Option<u32>,
        scalar: RtScalarType,
        bits: u8,
        lsb: bool,
    ) -> Option<()> {
        if matches!(scalar, RtScalarType::F32 | RtScalarType::F64)
            || bits == 0
            || bits > 64
            || (self.bit_acc > 0 && lsb != self.bit_lsb)
            || u16::from(self.bit_acc) + u16::from(bits) > 64
        {
            return None;
        }
        if self.bit_acc == 0 {
            self.bit_lsb = lsb;
        }
        self.has_uncaptured_var |= cap.is_none();
        let capture_slot = cap.map(|s| self.alloc_slot(s, is_int_scalar(scalar)));
        self.bit_fields.push(BitFieldSpec {
            capture_slot,
            scalar,
            start_bit: self.bit_acc,
            bits,
        });
        self.bit_acc += bits;
        if self.bit_acc.is_multiple_of(8) {
            let byte_width = usize::from(self.bit_acc / 8);
            self.add_static_bytes(byte_width)?;
            self.steps.push(BinStep::BitGroup(
                byte_width,
                self.bit_lsb,
                std::mem::take(&mut self.bit_fields),
            ));
            self.bit_acc = 0;
        }
        Some(())
    }
}

pub(super) fn plan_binary_struct(
    prog: &RtGrammarProgram,
    rule_idx: u32,
) -> Option<BinaryStructPlan> {
    plan_bin_rule_inner(prog, rule_idx, 0)
}

fn plan_bin_rule_inner(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    depth: usize,
) -> Option<BinaryStructPlan> {
    let rule = prog.rules.get(rule_idx as usize)?;
    if depth > MAX_BIN_DEPTH || rule.kind != RtRuleKind::StructBinary || rule.is_lr {
        return None;
    }
    let child_ids: Vec<u32> = match &prog.exprs[rule.root_expr as usize] {
        RtGExpr::Seq { start, len } => {
            prog.children[*start as usize..*start as usize + usize::from(*len)].to_vec()
        }
        _ => vec![rule.root_expr],
    };
    let mut acc = BinPlanAcc {
        fixed_total: Some(0),
        ..BinPlanAcc::default()
    };
    for eid in child_ids {
        plan_bin_item(prog, eid, depth, &mut acc)?;
    }
    if acc.bit_acc != 0 {
        return None;
    }
    let mut sorted_fields: Vec<(u32, usize)> = acc
        .capture_syms
        .iter()
        .enumerate()
        .map(|(slot, &sym)| (sym, slot))
        .collect();
    sorted_fields.sort_by_key(|&(sym, _)| sym);
    if sorted_fields.windows(2).any(|w| w[0].0 == w[1].0) {
        return None;
    }
    let mut rem_guards = vec![0usize; acc.steps.len()];
    if acc.fixed_total.is_none() {
        let mut run = 0usize;
        for i in (0..acc.steps.len()).rev() {
            if let Some(w) = acc.steps[i].fixed_width() {
                run += w;
                if i == 0 || acc.steps[i - 1].fixed_width().is_none() {
                    rem_guards[i] = run;
                }
            } else {
                run = 0;
            }
        }
    }
    Some(BinaryStructPlan {
        ser_buf_cap: acc.fixed_total.map_or(DYN_SER_BUF_CAP, |n| n.max(16)),
        fixed_bytes: acc.fixed_total,
        num_slots: acc.capture_syms.len(),
        steps: acc.steps,
        rem_guards,
        sorted_fields,
        has_cap_lit: acc.has_cap_lit,
        has_uncaptured_var: acc.has_uncaptured_var,
        has_length_repeat: acc.has_length_repeat,
    })
}

fn plan_bin_item(
    prog: &RtGrammarProgram,
    eid: u32,
    depth: usize,
    acc: &mut BinPlanAcc,
) -> Option<()> {
    if let RtGExpr::BitField {
        capture_sym,
        scalar,
        bits,
        lsb,
    } = prog.exprs[eid as usize]
    {
        return acc.push_bitfield(capture_sym, scalar, bits, lsb);
    }
    if acc.bit_acc != 0 {
        return None;
    }
    match &prog.exprs[eid as usize] {
        RtGExpr::BytesLit(bs) => {
            acc.add_static_bytes(bs.len())?;
            acc.steps.push(BinStep::BytesLit(bs.clone(), None));
            Some(())
        }
        RtGExpr::Scalar(sc) => {
            acc.add_static_bytes(scalar_byte_len(*sc))?;
            acc.has_uncaptured_var = true;
            acc.steps.push(BinStep::Scalar(*sc, RtEndian::None, None));
            Some(())
        }
        RtGExpr::Item {
            capture_sym,
            primary,
            repeat,
            sep: None,
            endian,
            length_field_sym,
            tagged_field_sym,
            tags_start,
            tags_len,
        } if !(length_field_sym.is_some() && tagged_field_sym.is_some()) => {
            if let Some(len_sym) = *length_field_sym {
                return plan_length_item(prog, (*capture_sym, *primary, *endian), len_sym, acc);
            }
            if let Some(tag_sym) = *tagged_field_sym {
                return (*repeat == RtRepeatKind::Once)
                    .then(|| {
                        plan_tagged_item(
                            prog,
                            (*capture_sym, *primary, *endian),
                            (tag_sym, *tags_start, *tags_len),
                            acc,
                        )
                    })
                    .flatten();
            }
            plan_once_item(prog, eid, depth, acc)
        }
        _ => None,
    }
}

fn plan_length_item(
    prog: &RtGrammarProgram,
    (capture_sym, primary, endian): (Option<u32>, u32, RtEndian),
    len_sym: u32,
    acc: &mut BinPlanAcc,
) -> Option<()> {
    let len_slot = acc.find_int_slot(len_sym)?;
    let (None, leaf, eff_end) = unwrap_item_chain(prog, primary, endian)? else {
        return None;
    };
    let RtGExpr::Scalar(sc) = prog.exprs[leaf as usize] else {
        return None;
    };
    if !is_int_scalar(sc) {
        return None;
    }
    acc.has_uncaptured_var |= capture_sym.is_none();
    acc.has_length_repeat |= capture_sym.is_some();
    let capture_slot = capture_sym.map(|s| acc.alloc_slot(s, false));
    acc.fixed_total = None;
    acc.steps
        .push(BinStep::LengthScalar(len_slot, sc, eff_end, capture_slot));
    Some(())
}

fn plan_tagged_item(
    prog: &RtGrammarProgram,
    (capture_sym, primary, endian): (Option<u32>, u32, RtEndian),
    (tag_sym, tags_start, tags_len): (u32, u32, u16),
    acc: &mut BinPlanAcc,
) -> Option<()> {
    let tag_slot = acc.find_int_slot(tag_sym)?;
    let (None, choice_eid, outer_end) = unwrap_item_chain(prog, primary, endian)? else {
        return None;
    };
    let RtGExpr::Choice { start, len } = prog.exprs[choice_eid as usize] else {
        return None;
    };
    if len == 0 || len != tags_len {
        return None;
    }
    let tags = &prog.tags[tags_start as usize..tags_start as usize + usize::from(tags_len)];
    let alts = &prog.children[start as usize..start as usize + usize::from(len)];
    let (mut arms, mut all_int) = (Vec::with_capacity(alts.len()), true);
    for (idx, (&tval, &alt_eid)) in tags.iter().zip(alts.iter()).enumerate() {
        let (None, leaf, eff_end) = unwrap_item_chain(prog, alt_eid, outer_end)? else {
            return None;
        };
        if tags[..idx].contains(&tval) {
            return None;
        }
        let arm = match &prog.exprs[leaf as usize] {
            RtGExpr::Scalar(sc) => {
                all_int &= is_int_scalar(*sc);
                TaggedArm::Scalar(*sc, eff_end)
            }
            RtGExpr::BytesLit(bs) if bs.len() <= SMALL_INLINE_CAP => {
                all_int = false;
                acc.has_cap_lit |= capture_sym.is_some();
                TaggedArm::BytesLit(bs.clone())
            }
            _ => return None,
        };
        arms.push((tval, arm));
    }
    acc.has_uncaptured_var |= capture_sym.is_none();
    let w0 = arms[0].1.byte_len();
    if arms.iter().all(|(_, a)| a.byte_len() == w0) {
        acc.add_static_bytes(w0)?;
    } else {
        acc.add_static_bytes(arms.iter().map(|(_, a)| a.byte_len()).min().unwrap_or(0))?;
        acc.fixed_total = None;
    }
    let capture_slot = capture_sym.map(|s| acc.alloc_slot(s, all_int));
    acc.steps
        .push(BinStep::Tagged(tag_slot, arms, capture_slot));
    Some(())
}

fn plan_once_item(
    prog: &RtGrammarProgram,
    eid: u32,
    depth: usize,
    acc: &mut BinPlanAcc,
) -> Option<()> {
    let (cap, leaf, endian) = unwrap_item_chain(prog, eid, RtEndian::None)?;
    match &prog.exprs[leaf as usize] {
        RtGExpr::Scalar(sc) => {
            acc.add_static_bytes(scalar_byte_len(*sc))?;
            acc.has_uncaptured_var |= cap.is_none();
            let slot = cap.map(|s| acc.alloc_slot(s, is_int_scalar(*sc)));
            acc.steps.push(BinStep::Scalar(*sc, endian, slot));
            Some(())
        }
        RtGExpr::BytesLit(bs) => {
            acc.add_static_bytes(bs.len())?;
            acc.has_cap_lit |= cap.is_some();
            let slot = cap.map(|s| acc.alloc_slot(s, false));
            acc.steps.push(BinStep::BytesLit(bs.clone(), slot));
            Some(())
        }
        RtGExpr::RuleRef(sub_ri) => {
            let (sym, sub) = (cap?, plan_bin_rule_inner(prog, *sub_ri, depth + 1)?);
            acc.has_cap_lit |= sub.has_cap_lit;
            acc.has_uncaptured_var |= sub.has_uncaptured_var;
            acc.has_length_repeat |= sub.has_length_repeat;
            if let Some(sf) = sub.fixed_bytes {
                acc.add_static_bytes(sf)?;
            } else {
                acc.fixed_total = None;
            }
            let slot = acc.alloc_slot(sym, false);
            acc.steps.push(BinStep::SubStruct(Box::new(sub), slot));
            Some(())
        }
        _ => None,
    }
}

fn unwrap_item_chain(
    prog: &RtGrammarProgram,
    mut eid: u32,
    mut endian: RtEndian,
) -> Option<(Option<u32>, u32, RtEndian)> {
    let mut cap = None;
    for _ in 0..=prog.exprs.len() {
        match &prog.exprs[eid as usize] {
            RtGExpr::Item {
                capture_sym,
                primary,
                repeat: RtRepeatKind::Once,
                sep: None,
                endian: ie,
                length_field_sym: None,
                tagged_field_sym: None,
                ..
            } => {
                if cap.is_none() {
                    cap = *capture_sym;
                } else if capture_sym.is_some() {
                    return None;
                }
                if *ie != RtEndian::None {
                    endian = *ie;
                }
                eid = *primary;
            }
            RtGExpr::Item { .. } => return None,
            _ => return Some((cap, eid, endian)),
        }
    }
    None
}
