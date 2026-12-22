//! Iterative reachability marker for [`crate::closure_gc::ClosurePool`] GC.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::eval_fold_trampoline::FoldFlatMode;
use crate::eval_frames::Frame;
use crate::family::{DiscardDecision, FamilyArena, GenEnd, LazyFamilyNode};
use crate::family_stream::{CursorNode, StreamCursor};
use crate::value::Value;
use crate::value_into::ClosureId;

/// Reusable scratch state for a single mark-and-sweep closure GC pass.
pub(crate) struct MarkState<'a> {
    pub(crate) marked: Vec<bool>,
    pub(crate) work: Vec<ClosureId>,
    pub(crate) stack: Vec<&'a Value>,
}

impl<'a> MarkState<'a> {
    pub(crate) fn new(slot_count: usize) -> Self {
        Self {
            marked: vec![false; slot_count],
            work: Vec::new(),
            stack: Vec::new(),
        }
    }

    pub(crate) fn mark_cid(&mut self, cid: ClosureId) {
        if let Some(slot) = self.marked.get_mut(cid.0 as usize)
            && !*slot
        {
            *slot = true;
            self.work.push(cid);
        }
    }

    pub(crate) fn mark_value(&mut self, root: &'a Value) {
        match root {
            Value::Unit
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Rat(_)
            | Value::F64(_)
            | Value::Str(_)
            | Value::Bytes(_)
            | Value::Range(_)
            | Value::IntervalSet(_)
            | Value::Lazy(_)
            | Value::UnboundKey => return,
            Value::ClosureRef(cid) => {
                self.mark_cid(*cid);
                return;
            }
            _ => {}
        }
        self.stack.push(root);
        while let Some(v) = self.stack.pop() {
            match v {
                Value::ClosureRef(cid) => self.mark_cid(*cid),
                Value::Atom { payload, .. } | Value::Tuple(payload) | Value::KeyPath(payload) => {
                    self.stack.extend(payload)
                }
                Value::Record(xs) => self.stack.extend(xs.values()),
                Value::Family(xs) => self.stack.extend(xs.iter().flat_map(|(k, v)| [k, v])),
                Value::Closure(cl) => self.stack.extend(cl.captures.values()),
                _ => {}
            }
        }
    }

    pub(crate) fn mark_map(&mut self, map: &'a BTreeMap<SymId, Value>) {
        for v in map.values() {
            self.mark_value(v);
        }
    }

    fn mark_cursor(&mut self, cursor: &'a StreamCursor) {
        for node in &cursor.nodes {
            match node {
                CursorNode::Concrete(st) | CursorNode::ReindexCached(st) => {
                    if let Some(k) = &st.last_key {
                        self.mark_value(k);
                    }
                    for (k, v) in &st.chunk {
                        self.mark_value(k);
                        self.mark_value(v);
                    }
                }
                CursorNode::OwnedMap { entries, .. } => {
                    for (k, v) in entries {
                        self.mark_value(k);
                        self.mark_value(v);
                    }
                }
                _ => {}
            }
        }
    }

    pub(crate) fn mark_frame(&mut self, frame: &'a Frame) {
        match frame {
            Frame::RestoreBind { prev: Some(v), .. }
            | Frame::Prim2Rhs(_, v)
            | Frame::RangeEnd { start: v, .. }
            | Frame::RefineWait(v)
            | Frame::FixAux { init_val: v, .. }
            | Frame::PortPushVal { key: Some(v), .. } => self.mark_value(v),
            Frame::RestoreEnv(saved, active_cid) => {
                self.mark_map(saved);
                if let Some(cid) = active_cid {
                    self.mark_cid(*cid);
                }
            }
            Frame::ParBool { first_atom, .. } => {
                if let Some(v) = first_atom {
                    self.mark_value(v);
                }
            }
            Frame::ParFork { results, .. } => {
                for v in results {
                    self.mark_value(v);
                }
            }
            Frame::SeqEval { callee, done, .. } => {
                if let Some(v) = callee {
                    self.mark_value(v);
                }
                for v in done {
                    self.mark_value(v);
                }
            }
            Frame::CursorPred(st) => {
                self.mark_cursor(&st.cursor);
                self.mark_value(&st.pred);
                self.mark_value(&st.cur_val);
            }
            Frame::GroupStep(st) => {
                self.mark_value(&st.key_fn);
                self.mark_value(&st.cur_k);
                self.mark_value(&st.cur_v);
                for (k, v) in st.iter.as_slice() {
                    self.mark_value(k);
                    self.mark_value(v);
                }
                for (gk, entries) in &st.groups {
                    self.mark_value(gk);
                    for (k, v) in entries {
                        self.mark_value(k);
                        self.mark_value(v);
                    }
                }
            }
            Frame::FoldFlat(st) => {
                self.mark_value(&st.func);
                for k in &st.folded_keys {
                    self.mark_value(k);
                }
                match &st.mode {
                    FoldFlatMode::Seq { iter } => {
                        for v in iter.as_slice() {
                            self.mark_value(v);
                        }
                    }
                    FoldFlatMode::Tree { blocks, iter, .. } => {
                        for (_, v) in blocks {
                            self.mark_value(v);
                        }
                        for v in iter.as_slice() {
                            self.mark_value(v);
                        }
                    }
                }
            }
            Frame::FoldNested(st) => {
                self.mark_value(&st.func);
                if let Some(v) = &st.identity {
                    self.mark_value(v);
                }
                for nf in &st.stack {
                    for (k, v) in nf.entries.as_slice() {
                        self.mark_value(k);
                        self.mark_value(v);
                    }
                    for (k, v) in &nf.out {
                        self.mark_value(k);
                        self.mark_value(v);
                    }
                    if let Some(k) = &nf.cur_key {
                        self.mark_value(k);
                    }
                }
            }
            Frame::LatticeStep(st) | Frame::LatticeJoin(st) => {
                self.mark_value(&st.current);
                self.mark_value(&st.join);
            }
            Frame::FoldOpVal { source, .. } => self.mark_value(source),
            Frame::FoldIdentity {
                source, op_kind, ..
            } => {
                self.mark_value(source);
                if let crate::eval::FoldOpEval::Closure { func, .. } = op_kind {
                    self.mark_value(func);
                }
            }
            Frame::RestoreBind { prev: None, .. }
            | Frame::FuelBoundary(_)
            | Frame::MemoStore { .. }
            | Frame::ExitLoopScope { .. }
            | Frame::PopPureCtx
            | Frame::LetValue { .. }
            | Frame::IfCond { .. }
            | Frame::DagSchedule { .. }
            | Frame::ElseExpr { .. }
            | Frame::MatchScrutinee { .. }
            | Frame::FieldAccess { .. }
            | Frame::VarIndex { .. }
            | Frame::Prim1(_)
            | Frame::Prim2Lhs(_, _)
            | Frame::RangeStart { .. }
            | Frame::AppCallee { .. }
            | Frame::FamDomain { .. }
            | Frame::ReindexSource { .. }
            | Frame::DiscardSource { .. }
            | Frame::FoldSource { .. }
            | Frame::FixInit { .. }
            | Frame::GenInit { .. }
            | Frame::PortRead { .. }
            | Frame::PortLookupKey { .. }
            | Frame::PortPushKey { .. }
            | Frame::PortPushVal { key: None, .. }
            | Frame::PortSyncArgs { .. } => {}
        }
    }

    pub(crate) fn mark_family_arena(&mut self, families: &'a FamilyArena) {
        for node in &families.nodes {
            match node {
                LazyFamilyNode::Concrete { entries, .. } => {
                    for (k, v) in entries {
                        self.mark_value(k);
                        self.mark_value(v);
                    }
                }
                LazyFamilyNode::Fam {
                    captures, cache, ..
                }
                | LazyFamilyNode::Map {
                    captures, cache, ..
                } => {
                    self.mark_map(captures);
                    for (k, v) in cache {
                        self.mark_value(k);
                        self.mark_value(v);
                    }
                }
                LazyFamilyNode::Reindex {
                    captures,
                    materialized,
                    ..
                } => {
                    self.mark_map(captures);
                    if let Some(m) = materialized {
                        for (k, v) in m {
                            self.mark_value(k);
                            self.mark_value(v);
                        }
                    }
                }
                LazyFamilyNode::Discard {
                    captures, decided, ..
                } => {
                    self.mark_map(captures);
                    for (k, d) in decided {
                        self.mark_value(k);
                        match d {
                            DiscardDecision::Drop => {}
                            DiscardDecision::Keep(v) | DiscardDecision::Boundary(v) => {
                                self.mark_value(v);
                            }
                        }
                    }
                }
                LazyFamilyNode::Gen {
                    captures,
                    frames,
                    finished,
                    ..
                } => {
                    self.mark_map(captures);
                    for v in frames {
                        self.mark_value(v);
                    }
                    if let Some(GenEnd::Atom(v)) = finished {
                        self.mark_value(v);
                    }
                }
                LazyFamilyNode::DefinednessFix {
                    captures, defined, ..
                } => {
                    self.mark_map(captures);
                    for (k, v) in defined {
                        self.mark_value(k);
                        self.mark_value(v);
                    }
                }
                LazyFamilyNode::Range(_)
                | LazyFamilyNode::Take { .. }
                | LazyFamilyNode::Drop { .. }
                | LazyFamilyNode::Slice { .. }
                | LazyFamilyNode::PMap { .. }
                | LazyFamilyNode::PVec { .. }
                | LazyFamilyNode::PBytes { .. } => {}
            }
        }
        families.pmaps.for_each_value(|v| self.mark_value(v));
        families.pvecs.for_each_leaf_item(|v| self.mark_value(v));
        for v in families.drop_first_kept.values().flatten() {
            self.mark_value(v);
        }
        for sc in families.slice_scan_cache.values() {
            if let Some(c) = &sc.cursor {
                self.mark_cursor(c);
            }
            if let Some(v) = &sc.first_kept {
                self.mark_value(v);
            }
            if let Some(v) = &sc.last_seen {
                self.mark_value(v);
            }
        }
        for path in families.origin_keypaths.values() {
            for v in path {
                self.mark_value(v);
            }
        }
    }
}
