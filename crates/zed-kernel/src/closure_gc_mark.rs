//! Iterative reachability marker for [`crate::closure_gc::ClosurePool`] GC.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::eval_fold_trampoline::FoldFlatMode;
use crate::eval_frames::Frame;
use crate::family::{DiscardDecision, FamilyArena, GenEnd, LazyFamilyNode};
use crate::family_stream::{CursorNode, StreamCursor};
use crate::value::{FamilyId, Value};
use crate::value_into::ClosureId;

/// Reusable scratch state for a single mark-and-sweep closure + `PMapArena` GC pass.
pub(crate) struct MarkState<'a> {
    pub(crate) marked: Vec<bool>,
    pub(crate) work: Vec<ClosureId>,
    pub(crate) marked_fams: Vec<bool>,
    pub(crate) fam_work: Vec<FamilyId>,
    pub(crate) pmap_nodes: Vec<bool>,
    pub(crate) pmap_entries: Vec<bool>,
    pub(crate) stack: Vec<&'a Value>,
}

impl<'a> MarkState<'a> {
    pub(crate) fn new(
        closure_slots: usize,
        fam_slots: usize,
        pmap_node_slots: usize,
        pmap_entry_slots: usize,
    ) -> Self {
        Self {
            marked: vec![false; closure_slots],
            work: Vec::new(),
            marked_fams: vec![false; fam_slots],
            fam_work: Vec::new(),
            pmap_nodes: vec![false; pmap_node_slots],
            pmap_entries: vec![false; pmap_entry_slots],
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

    pub(crate) fn mark_fid(&mut self, fid: FamilyId) {
        if let Some(slot) = self.marked_fams.get_mut(fid.0 as usize)
            && !*slot
        {
            *slot = true;
            self.fam_work.push(fid);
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
            | Value::UnboundKey => return,
            Value::ClosureRef(cid) => {
                self.mark_cid(*cid);
                return;
            }
            Value::Lazy(fid) => {
                self.mark_fid(*fid);
                return;
            }
            _ => {}
        }
        self.stack.push(root);
        while let Some(v) = self.stack.pop() {
            match v {
                Value::ClosureRef(cid) => self.mark_cid(*cid),
                Value::Lazy(fid) => self.mark_fid(*fid),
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
                    self.mark_fid(st.fid);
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
                CursorNode::Fam { fam_id, .. } => self.mark_fid(*fam_id),
                CursorNode::Map { map_id, .. } => self.mark_fid(*map_id),
                CursorNode::Discard { disc_id, .. } => self.mark_fid(*disc_id),
                CursorNode::Gen { gen_id, .. } => self.mark_fid(*gen_id),
                CursorNode::ActiveFix { fix_id, .. } => self.mark_fid(*fix_id),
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
                self.mark_fid(st.fid);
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

    pub(crate) fn mark_family_side_roots(&mut self, families: &'a FamilyArena) {
        families.pvecs.for_each_leaf_item(|v| self.mark_value(v));
        for (&fid, opt_v) in &families.drop_first_kept {
            self.mark_fid(fid);
            if let Some(v) = opt_v {
                self.mark_value(v);
            }
        }
        for (&fid, sc) in &families.slice_scan_cache {
            self.mark_fid(fid);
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
        for (&fid, path) in &families.origin_keypaths {
            self.mark_fid(fid);
            for v in path {
                self.mark_value(v);
            }
        }
    }

    pub(crate) fn mark_family_node(&mut self, families: &'a FamilyArena, fid: FamilyId) {
        let Some(node) = families.get(fid) else {
            return;
        };
        match node {
            LazyFamilyNode::PMap { root } => {
                let mut vals: Vec<&'a Value> = Vec::new();
                families.pmaps.mark_tree(
                    *root,
                    &mut self.pmap_nodes,
                    &mut self.pmap_entries,
                    |v| vals.push(v),
                );
                for v in vals {
                    self.mark_value(v);
                }
            }
            LazyFamilyNode::Concrete { entries, .. } => {
                for (k, v) in entries {
                    self.mark_value(k);
                    self.mark_value(v);
                }
            }
            LazyFamilyNode::Fam {
                domain,
                captures,
                cache,
                ..
            } => {
                self.mark_fid(*domain);
                self.mark_map(captures);
                for (k, v) in cache {
                    self.mark_value(k);
                    self.mark_value(v);
                }
            }
            LazyFamilyNode::Map {
                source,
                captures,
                cache,
                ..
            } => {
                self.mark_fid(*source);
                self.mark_map(captures);
                for (k, v) in cache {
                    self.mark_value(k);
                    self.mark_value(v);
                }
            }
            LazyFamilyNode::Reindex {
                source,
                captures,
                materialized,
                ..
            } => {
                self.mark_fid(*source);
                self.mark_map(captures);
                if let Some(m) = materialized {
                    for (k, v) in m {
                        self.mark_value(k);
                        self.mark_value(v);
                    }
                }
            }
            LazyFamilyNode::Discard {
                source,
                captures,
                decided,
                ..
            } => {
                self.mark_fid(*source);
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
            LazyFamilyNode::Take { source, .. }
            | LazyFamilyNode::Drop { source, .. }
            | LazyFamilyNode::Slice { source, .. } => self.mark_fid(*source),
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
                domain,
                captures,
                defined,
                ..
            } => {
                if let Some(d) = domain {
                    self.mark_fid(*d);
                }
                self.mark_map(captures);
                for (k, v) in defined {
                    self.mark_value(k);
                    self.mark_value(v);
                }
            }
            LazyFamilyNode::Range(_)
            | LazyFamilyNode::PVec { .. }
            | LazyFamilyNode::PBytes { .. } => {}
        }
    }
}
