//! Symbolic relational bounds, collection length equalities, map membership,
//! and divisor non-zero static totality prover for `zed-check`.
//!
//! Tracks direct difference-bound constraints (`lhs - rhs <= k`), constant
//! lower/upper bounds, non-zero facts, and symbolic map membership (`k in m`)
//! in `O(1)` per recorded fact with `O(edits)` undo-log rollback synchronized
//! with [`crate::tx::TrialTx`]. Queries use a strictly bounded BFS (max 32
//! edges) so every lookup and proof check runs in `O(1)` amortized time while
//! remaining fail-closed under mutation and reassignment.

#![forbid(unsafe_code)]

#[cfg(test)]
mod cov_tests;
mod extract;
mod loop_iv;
mod queries;
#[cfg(test)]
mod tests;
mod where_pre;

use std::collections::VecDeque;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;

pub use self::extract::record_rel_cond_split;
pub(crate) use self::extract::{record_bind_stmt, record_rel_cond};
pub(crate) use self::loop_iv::{record_for_gen_bounds, seed_loop_invariants};
pub(crate) use self::queries::{
    check_array_elem_method, env_lower_bound, env_upper_bound, proves_call_map_contains,
    proves_str_call_in_bounds, refine_div_result, try_prove_index_total, type_array_len_hi,
    type_array_len_lo,
};
pub(crate) use self::where_pre::{FnWherePrecond, check_call_where_preconds};
pub use self::where_pre::{
    assume_callable_where_clauses, lower_ret_type_with_params, record_callable_where_preconds,
};

const MAX_BFS_VISITS: usize = 32;

/// Canonical rooted place path (`x`, `bs.words`, `t.captures`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PlacePath {
    /// Root lexical definition handle.
    pub root: DefId,
    /// Ordered field projections from `root`.
    pub fields: Vec<SymId>,
}

impl PlacePath {
    /// Creates a plain variable place path with no field projections.
    #[must_use]
    pub const fn var(root: DefId) -> Self {
        Self {
            root,
            fields: Vec::new(),
        }
    }

    /// Creates a rooted field-projection place path.
    #[must_use]
    pub const fn with_fields(root: DefId, fields: Vec<SymId>) -> Self {
        Self { root, fields }
    }
}

/// Symbolic integer term tracked by [`RelBoundsEnv`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SymTerm {
    /// Integer-valued variable or field path (`i`, `end`, `s.n`).
    Var(PlacePath),
    /// Collection length (`xs.len`, `bs.words.len`).
    Len(PlacePath),
    /// UTF-8 string byte length (`s.byte_len`, `s.byte_len()`).
    ByteLen(PlacePath),
    /// Canonicalized sum of two integer place paths (`a + b`).
    Sum(PlacePath, PlacePath),
}

impl SymTerm {
    /// Builds a canonically ordered sum term so `a + b` and `b + a` normalize identically.
    #[must_use]
    pub fn sum(a: PlacePath, b: PlacePath) -> Self {
        if place_cmp(&a, &b).is_le() {
            Self::Sum(a, b)
        } else {
            Self::Sum(b, a)
        }
    }

    /// Returns the primary root [`DefId`] referenced by this symbolic term.
    #[must_use]
    pub const fn root_def(&self) -> DefId {
        match self {
            Self::Var(p) | Self::Len(p) | Self::ByteLen(p) | Self::Sum(p, _) => p.root,
        }
    }

    /// Returns `true` iff any place path in this term is rooted at `def`.
    #[must_use]
    pub const fn mentions_def(&self, def: DefId) -> bool {
        match self {
            Self::Var(p) | Self::Len(p) | Self::ByteLen(p) => p.root.0 == def.0,
            Self::Sum(a, b) => a.root.0 == def.0 || b.root.0 == def.0,
        }
    }

    /// Returns `true` iff any place path in this term is rooted in `defs`.
    #[must_use]
    pub(crate) fn mentions_any(&self, defs: &FastHashSet<DefId>) -> bool {
        match self {
            Self::Var(p) | Self::Len(p) | Self::ByteLen(p) => defs.contains(&p.root),
            Self::Sum(a, b) => defs.contains(&a.root) || defs.contains(&b.root),
        }
    }
}

fn place_cmp(a: &PlacePath, b: &PlacePath) -> std::cmp::Ordering {
    a.root.0.cmp(&b.root.0).then_with(|| {
        a.fields
            .iter()
            .map(|f| f.0)
            .cmp(b.fields.iter().map(|f| f.0))
    })
}

#[derive(Clone, Debug)]
enum RelUndo {
    Lower {
        term: SymTerm,
        prev: Option<i64>,
    },
    Upper {
        term: SymTerm,
        prev: Option<i64>,
    },
    Diff {
        lhs: SymTerm,
        rhs: SymTerm,
        prev: Option<i64>,
    },
    NonZero {
        term: SymTerm,
        was_present: bool,
    },
    MapContains {
        map: PlacePath,
        key: PlacePath,
        was_present: bool,
    },
    DenseSeq {
        path: PlacePath,
        was_present: bool,
    },
}

/// Undo-tracked relational bounds and membership fact store embedded in [`crate::env::TypeEnv`].
#[derive(Clone, Debug, Default)]
pub struct RelBoundsEnv {
    lower: FastHashMap<SymTerm, i64>,
    upper: FastHashMap<SymTerm, i64>,
    diff_le: FastHashMap<(SymTerm, SymTerm), i64>,
    adj: FastHashMap<SymTerm, Vec<SymTerm>>,
    nonzero: FastHashSet<SymTerm>,
    map_contains: FastHashSet<(PlacePath, PlacePath)>,
    dense_seq: FastHashSet<PlacePath>,
    undo: Vec<RelUndo>,
    pub(crate) fn_where_preconds: FastHashMap<DefId, Vec<FnWherePrecond>>,
    pub(crate) active_param_binder: Option<(SymId, Span)>,
}

impl RelBoundsEnv {
    /// Captures the current undo-log length for transactional rollback.
    #[must_use]
    pub fn mark(&self) -> usize {
        self.undo.len()
    }

    /// Reverts all relational mutations recorded after `mark` in `O(edits)`.
    pub fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let Some(entry) = self.undo.pop() else {
                break;
            };
            match entry {
                RelUndo::Lower { term, prev } => restore_opt(&mut self.lower, term, prev),
                RelUndo::Upper { term, prev } => restore_opt(&mut self.upper, term, prev),
                RelUndo::Diff { lhs, rhs, prev } => self.restore_diff(lhs, rhs, prev),
                RelUndo::NonZero { term, was_present } => {
                    restore_set(&mut self.nonzero, term, was_present);
                }
                RelUndo::MapContains {
                    map,
                    key,
                    was_present,
                } => restore_set(&mut self.map_contains, (map, key), was_present),
                RelUndo::DenseSeq { path, was_present } => {
                    restore_set(&mut self.dense_seq, path, was_present);
                }
            }
        }
    }

    fn restore_diff(&mut self, lhs: SymTerm, rhs: SymTerm, prev: Option<i64>) {
        let key = (lhs.clone(), rhs.clone());
        match prev {
            Some(v) => {
                if self.diff_le.insert(key, v).is_none() {
                    self.adj.entry(lhs).or_default().push(rhs);
                }
            }
            None => {
                self.diff_le.remove(&key);
                if let Some(nbrs) = self.adj.get_mut(&lhs) {
                    nbrs.retain(|n| n != &rhs);
                }
            }
        }
    }

    /// Records `term >= lo` (tightening any existing lower bound).
    pub fn add_lower(&mut self, term: SymTerm, lo: i64) {
        let prev = self.lower.get(&term).copied();
        if prev.is_some_and(|p| p >= lo) {
            return;
        }
        self.lower.insert(term.clone(), lo);
        self.undo.push(RelUndo::Lower { term, prev });
    }

    /// Records `term <= hi` (tightening any existing upper bound).
    pub fn add_upper(&mut self, term: SymTerm, hi: i64) {
        let prev = self.upper.get(&term).copied();
        if prev.is_some_and(|p| p <= hi) {
            return;
        }
        self.upper.insert(term.clone(), hi);
        self.undo.push(RelUndo::Upper { term, prev });
    }

    /// Records `lhs - rhs <= k` (i.e. `lhs <= rhs + k`), tightening any existing edge.
    pub fn add_diff_le(&mut self, lhs: SymTerm, rhs: SymTerm, k: i64) {
        if lhs == rhs {
            return;
        }
        let key = (lhs.clone(), rhs.clone());
        let prev = self.diff_le.get(&key).copied();
        if prev.is_some_and(|p| p <= k) {
            return;
        }
        self.diff_le.insert(key, k);
        if prev.is_none() {
            self.adj.entry(lhs.clone()).or_default().push(rhs.clone());
        }
        self.undo.push(RelUndo::Diff { lhs, rhs, prev });
    }

    /// Records `lhs == rhs + off` (both directions of `diff_le`).
    pub fn add_eq_offset(&mut self, lhs: SymTerm, rhs: SymTerm, off: i64) {
        self.add_diff_le(lhs.clone(), rhs.clone(), off);
        if let Some(neg) = off.checked_neg() {
            self.add_diff_le(rhs, lhs, neg);
        }
    }

    /// Records `term != 0`.
    pub fn add_nonzero(&mut self, term: SymTerm) {
        if self.nonzero.insert(term.clone()) {
            self.undo.push(RelUndo::NonZero {
                term,
                was_present: false,
            });
        }
    }

    /// Records symbolic map membership `key in map`.
    pub fn add_map_contains(&mut self, map: PlacePath, key: PlacePath) {
        if self.map_contains.insert((map.clone(), key.clone())) {
            self.undo.push(RelUndo::MapContains {
                map,
                key,
                was_present: false,
            });
        }
    }

    /// Marks a morphism binding as having a provably dense `0..<len` integer domain
    /// (e.g., produced by mapping an array or another dense sequence).
    pub fn mark_dense_seq(&mut self, path: PlacePath) {
        if self.dense_seq.insert(path.clone()) {
            self.undo.push(RelUndo::DenseSeq {
                path,
                was_present: false,
            });
        }
    }

    /// Invalidates all direct relational facts mentioning `def` (fail-closed).
    pub fn invalidate_def(&mut self, def: DefId) {
        for t in collect_matching_keys(self.lower.keys(), |t| t.mentions_def(def)) {
            let prev = self.lower.remove(&t);
            self.undo.push(RelUndo::Lower { term: t, prev });
        }
        for t in collect_matching_keys(self.upper.keys(), |t| t.mentions_def(def)) {
            let prev = self.upper.remove(&t);
            self.undo.push(RelUndo::Upper { term: t, prev });
        }
        for (lhs, rhs) in collect_matching_keys(self.diff_le.keys(), |(a, b)| {
            a.mentions_def(def) || b.mentions_def(def)
        }) {
            let prev = self.diff_le.remove(&(lhs.clone(), rhs.clone()));
            if let Some(nbrs) = self.adj.get_mut(&lhs) {
                nbrs.retain(|n| n != &rhs);
            }
            self.undo.push(RelUndo::Diff { lhs, rhs, prev });
        }
        for t in collect_matching_keys(self.nonzero.iter(), |t| t.mentions_def(def)) {
            self.nonzero.remove(&t);
            self.undo.push(RelUndo::NonZero {
                term: t,
                was_present: true,
            });
        }
        for (map, key) in collect_matching_keys(self.map_contains.iter(), |(m, k)| {
            m.root == def || k.root == def
        }) {
            self.map_contains.remove(&(map.clone(), key.clone()));
            self.undo.push(RelUndo::MapContains {
                map,
                key,
                was_present: true,
            });
        }
        for path in collect_matching_keys(self.dense_seq.iter(), |p| p.root == def) {
            self.dense_seq.remove(&path);
            self.undo.push(RelUndo::DenseSeq {
                path,
                was_present: true,
            });
        }
    }

    /// Returns the tightest proved constant `k` such that `lhs - rhs <= k`
    /// using bounded shortest-path BFS (at most `MAX_BFS_VISITS` edge relaxations).
    #[must_use]
    pub fn diff_le_bound(&self, lhs: &SymTerm, rhs: &SymTerm) -> Option<i64> {
        if lhs == rhs {
            return Some(0);
        }
        if let Some(&direct) = self.diff_le.get(&(lhs.clone(), rhs.clone())) {
            return Some(direct);
        }
        let mut best: FastHashMap<SymTerm, i64> = FastHashMap::default();
        let mut queue: VecDeque<(SymTerm, i64)> = VecDeque::new();
        best.insert(lhs.clone(), 0);
        queue.push_back((lhs.clone(), 0));
        let mut visits = 0usize;
        let mut found: Option<i64> = None;
        while let Some((cur, dist)) = queue.pop_front() {
            if visits >= MAX_BFS_VISITS {
                break;
            }
            let Some(nbrs) = self.adj.get(&cur) else {
                continue;
            };
            for next in nbrs {
                visits += 1;
                if visits > MAX_BFS_VISITS {
                    break;
                }
                let Some(&w) = self.diff_le.get(&(cur.clone(), next.clone())) else {
                    continue;
                };
                let Some(nd) = dist.checked_add(w) else {
                    continue;
                };
                if next == rhs {
                    found = Some(found.map_or(nd, |f| f.min(nd)));
                    continue;
                }
                if best.get(next).is_none_or(|&prev| nd < prev) {
                    best.insert(next.clone(), nd);
                    queue.push_back((next.clone(), nd));
                }
            }
        }
        found
    }

    /// Returns a proved constant lower bound for `term` (`term >= lo`).
    #[must_use]
    pub fn lower_bound(&self, term: &SymTerm) -> Option<i64> {
        let mut lo = self.lower.get(term).copied();
        if matches!(term, SymTerm::Len(_) | SymTerm::ByteLen(_)) {
            lo = Some(lo.map_or(0, |v| v.max(0)));
        }
        for (src, &src_lo) in &self.lower {
            if src != term
                && let Some(k) = self.diff_le_bound(src, term)
                && let Some(derived) = src_lo.checked_sub(k)
            {
                lo = Some(lo.map_or(derived, |v| v.max(derived)));
            }
        }
        lo
    }

    /// Returns a proved constant upper bound for `term` (`term <= hi`).
    #[must_use]
    pub fn upper_bound(&self, term: &SymTerm) -> Option<i64> {
        self.upper.get(term).copied()
    }

    /// Returns `true` iff `term != 0` is proved directly or by constant bounds.
    #[must_use]
    pub fn proves_nonzero(&self, term: &SymTerm) -> bool {
        self.nonzero.contains(term)
            || self.lower_bound(term).is_some_and(|lo| lo >= 1)
            || self.upper_bound(term).is_some_and(|hi| hi <= -1)
    }

    /// Returns `true` iff `term >= 1` is proved.
    #[must_use]
    pub fn proves_positive(&self, term: &SymTerm) -> bool {
        self.lower_bound(term).is_some_and(|lo| lo >= 1)
    }

    /// Returns `true` iff `key in map` is currently proved.
    #[must_use]
    pub fn proves_map_contains(&self, map: &PlacePath, key: &PlacePath) -> bool {
        self.map_contains.contains(&(map.clone(), key.clone()))
    }

    /// Returns `true` iff `path` is proved to be a dense `0..<len` indexed sequence.
    #[must_use]
    pub fn is_dense_seq(&self, path: &PlacePath) -> bool {
        self.dense_seq.contains(path)
    }
}

fn collect_matching_keys<'a, T: Clone + 'a>(
    iter: impl Iterator<Item = &'a T>,
    pred: impl Fn(&T) -> bool,
) -> Vec<T> {
    iter.filter(|item| pred(item)).cloned().collect()
}

fn restore_opt<K: Eq + std::hash::Hash, V>(map: &mut FastHashMap<K, V>, k: K, prev: Option<V>) {
    match prev {
        Some(v) => {
            map.insert(k, v);
        }
        None => {
            map.remove(&k);
        }
    }
}

fn restore_set<K: Eq + std::hash::Hash>(set: &mut FastHashSet<K>, k: K, was_present: bool) {
    if was_present {
        set.insert(k);
    } else {
        set.remove(&k);
    }
}
