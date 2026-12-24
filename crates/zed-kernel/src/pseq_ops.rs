//! Persistent sequence mutation, leaf-coalescing concatenation, splitting,
//! slicing, and flattening operations on [`PSeqArena`].

#![forbid(unsafe_code)]

use crate::pseq::{EMPTY_SEQ, PSeqArena, PSeqNode, STACK_SPINE_CAP, SmallSpine};

impl<T: Clone, const CHUNK: usize> PSeqArena<T, CHUNK> {
    /// Builds a balanced persistent sequence from `items` in `O(n)` time.
    pub(crate) fn build_from_vec(&mut self, items: Vec<T>) -> u32 {
        if items.is_empty() {
            return EMPTY_SEQ;
        }
        if items.len() <= CHUNK {
            return self.alloc_leaf(items);
        }
        let mut level: Vec<u32> = Vec::with_capacity(items.len().div_ceil(CHUNK));
        let mut it = items.into_iter();
        loop {
            let chunk: Vec<T> = it.by_ref().take(CHUNK).collect();
            if chunk.is_empty() {
                break;
            }
            level.push(self.alloc_leaf(chunk));
        }
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len().div_ceil(2));
            let mut idx = 0usize;
            while idx < level.len() {
                if idx + 1 < level.len() {
                    next.push(self.alloc_branch(level[idx], level[idx + 1]));
                } else {
                    next.push(level[idx]);
                }
                idx += 2;
            }
            level = next;
        }
        level.pop().unwrap_or(EMPTY_SEQ)
    }

    fn fold_spine(
        &mut self,
        spine: &mut SmallSpine<u32, STACK_SPINE_CAP>,
        mut acc: u32,
        is_left: bool,
        rebalance: bool,
    ) -> u32 {
        while let Some(sib) = spine.pop() {
            let (l, r) = if is_left { (sib, acc) } else { (acc, sib) };
            acc = if rebalance {
                self.balance(l, r)
            } else {
                self.alloc_branch(l, r)
            };
        }
        acc
    }

    fn try_merge_leaves(&mut self, left: u32, right: u32) -> Option<u32> {
        let (Some(PSeqNode::Leaf(a)), Some(PSeqNode::Leaf(b))) =
            (self.get_node(left), self.get_node(right))
        else {
            return None;
        };
        if a.len() + b.len() > CHUNK {
            return None;
        }
        let mut merged = Vec::with_capacity(a.len() + b.len());
        merged.extend_from_slice(a);
        merged.extend_from_slice(b);
        Some(self.alloc_leaf(merged))
    }

    fn concat_leaf_into_branch(&mut self, branch: u32, leaf: u32, append: bool) -> u32 {
        let mut spine = SmallSpine::<u32, STACK_SPINE_CAP>::new(0);
        let edge = self.walk_edge_spine(branch, append, &mut spine);
        let (l, r) = if append { (edge, leaf) } else { (leaf, edge) };
        let (acc, rebalance) = match self.try_merge_leaves(l, r) {
            Some(merged) => (merged, false),
            None => (self.alloc_branch(l, r), true),
        };
        self.fold_spine(&mut spine, acc, append, rebalance)
    }

    /// Appends `extra` onto `root` in `O(log n)` time, coalescing directly into the
    /// rightmost leaf when `extra.len() <= CHUNK` without allocating an orphan leaf.
    pub(crate) fn push_vec(&mut self, root: u32, extra: Vec<T>) -> u32 {
        if extra.is_empty() {
            return root;
        }
        if root == EMPTY_SEQ {
            return self.build_from_vec(extra);
        }
        if extra.len() > CHUNK {
            let rhs = self.build_from_vec(extra);
            return self.concat(root, rhs);
        }
        let mut spine = SmallSpine::<u32, STACK_SPINE_CAP>::new(0);
        let cur = self.walk_edge_spine(root, true, &mut spine);
        let (acc, rebalance) = match self.get_node(cur) {
            Some(PSeqNode::Leaf(a)) if a.len() + extra.len() <= CHUNK => {
                let mut merged = Vec::with_capacity(a.len() + extra.len());
                merged.extend_from_slice(a);
                merged.extend(extra);
                (self.alloc_leaf(merged), false)
            }
            _ => {
                let leaf = self.alloc_leaf(extra);
                (self.alloc_branch(cur, leaf), true)
            }
        };
        self.fold_spine(&mut spine, acc, true, rebalance)
    }

    /// Concatenates two persistent sequences in `O(|h_l - h_r| + 1) = O(log n)` time.
    pub(crate) fn concat(&mut self, left: u32, right: u32) -> u32 {
        if left == EMPTY_SEQ {
            return right;
        }
        if right == EMPTY_SEQ {
            return left;
        }
        if let Some(merged) = self.try_merge_leaves(left, right) {
            return merged;
        }
        match (self.get_node(left), self.get_node(right)) {
            (Some(PSeqNode::Branch { .. }), Some(PSeqNode::Leaf(b))) if b.len() < CHUNK => {
                return self.concat_leaf_into_branch(left, right, true);
            }
            (Some(PSeqNode::Leaf(a)), Some(PSeqNode::Branch { .. })) if a.len() < CHUNK => {
                return self.concat_leaf_into_branch(right, left, false);
            }
            _ => {}
        }
        let hl = self.height(left);
        let hr = self.height(right);
        if hl > hr + 1 || hr > hl + 1 {
            let left_deeper = hl > hr + 1;
            let limit_h = hl.min(hr) + 1;
            let mut spine = SmallSpine::<u32, STACK_SPINE_CAP>::new(0);
            let mut cur = if left_deeper { left } else { right };
            while self.height(cur) > limit_h
                && let Some((cl, cr)) = self.branch_parts(cur)
            {
                spine.push(if left_deeper { cl } else { cr });
                cur = if left_deeper { cr } else { cl };
            }
            let acc = if left_deeper {
                self.concat(cur, right)
            } else {
                self.concat(left, cur)
            };
            return self.fold_spine(&mut spine, acc, left_deeper, true);
        }
        self.balance(left, right)
    }

    /// Appends `val` to the end in `O(log n)` time.
    pub(crate) fn push(&mut self, root: u32, val: T) -> u32 {
        if root == EMPTY_SEQ {
            return self.alloc_leaf(vec![val]);
        }
        let mut spine = SmallSpine::<u32, STACK_SPINE_CAP>::new(0);
        let cur = self.walk_edge_spine(root, true, &mut spine);
        let (acc, rebalance) = match self.get_node(cur) {
            Some(PSeqNode::Leaf(xs)) if xs.len() < CHUNK => {
                let mut next = Vec::with_capacity(xs.len() + 1);
                next.extend_from_slice(xs);
                next.push(val);
                (self.alloc_leaf(next), false)
            }
            _ => {
                let leaf = self.alloc_leaf(vec![val]);
                (self.alloc_branch(cur, leaf), true)
            }
        };
        self.fold_spine(&mut spine, acc, true, rebalance)
    }

    /// Pops the last element in `O(log n)` time, returning `(new_root, last)`.
    pub(crate) fn pop(&mut self, root: u32) -> Option<(u32, T)> {
        if root == EMPTY_SEQ {
            return None;
        }
        let mut spine = SmallSpine::<u32, STACK_SPINE_CAP>::new(0);
        let cur = self.walk_edge_spine(root, true, &mut spine);
        let (last, mut acc) = match self.get_node(cur)? {
            PSeqNode::Leaf(xs) => {
                let last = xs.last()?.clone();
                let next_leaf = if xs.len() > 1 {
                    self.alloc_leaf(xs[..xs.len() - 1].to_vec())
                } else {
                    EMPTY_SEQ
                };
                (last, next_leaf)
            }
            PSeqNode::Branch { .. } => return None,
        };
        while let Some(sib_l) = spine.pop() {
            acc = self.concat(sib_l, acc);
        }
        Some((acc, last))
    }

    /// Replaces the element at `idx` in `O(log n)` time, or returns `None` if OOB.
    pub(crate) fn set(&mut self, root: u32, mut idx: usize, val: T) -> Option<u32> {
        if idx >= self.len(root) {
            return None;
        }
        let mut path = SmallSpine::<(bool, u32), STACK_SPINE_CAP>::new((false, 0));
        let mut cur = root;
        while let Some((l, r)) = self.branch_parts(cur) {
            let l_len = self.len(l);
            if idx < l_len {
                path.push((true, r));
                cur = l;
            } else {
                idx -= l_len;
                path.push((false, l));
                cur = r;
            }
        }
        let mut acc = match self.get_node(cur)? {
            PSeqNode::Leaf(xs) => {
                let mut next = xs.clone();
                *next.get_mut(idx)? = val;
                self.alloc_leaf_boxed(next)
            }
            PSeqNode::Branch { .. } => return None,
        };
        while let Some((went_left, sib)) = path.pop() {
            acc = if went_left {
                self.alloc_branch(acc, sib)
            } else {
                self.alloc_branch(sib, acc)
            };
        }
        Some(acc)
    }

    /// Splits `root` at `at` into `(prefix[0..at], suffix[at..])` in `O(log n)` time.
    fn split(&mut self, root: u32, mut at: usize) -> (u32, u32) {
        let total = self.len(root);
        if at == 0 {
            return (EMPTY_SEQ, root);
        }
        if at >= total {
            return (root, EMPTY_SEQ);
        }
        let mut lefts = SmallSpine::<u32, STACK_SPINE_CAP>::new(0);
        let mut rights = SmallSpine::<u32, STACK_SPINE_CAP>::new(0);
        let mut cur = root;
        while let Some((l, r)) = self.branch_parts(cur) {
            let l_len = self.len(l);
            if at < l_len {
                rights.push(r);
                cur = l;
            } else if at > l_len {
                lefts.push(l);
                at -= l_len;
                cur = r;
            } else {
                lefts.push(l);
                rights.push(r);
                cur = EMPTY_SEQ;
                break;
            }
        }
        let (mut l_acc, mut r_acc) = if let Some(PSeqNode::Leaf(xs)) = self.get_node(cur) {
            let lp = xs[..at].to_vec();
            let rp = xs[at..].to_vec();
            (self.alloc_leaf(lp), self.alloc_leaf(rp))
        } else {
            (EMPTY_SEQ, EMPTY_SEQ)
        };
        while let Some(l) = lefts.pop() {
            l_acc = self.concat(l, l_acc);
        }
        while let Some(r) = rights.pop() {
            r_acc = self.concat(r_acc, r);
        }
        (l_acc, r_acc)
    }

    /// Returns `root[lo..hi]` in `O(log n)` time.
    pub(crate) fn slice(&mut self, root: u32, lo: usize, hi: usize) -> u32 {
        if lo >= hi || root == EMPTY_SEQ {
            return EMPTY_SEQ;
        }
        let (_, tail) = self.split(root, lo);
        let (mid, _) = self.split(tail, hi - lo);
        mid
    }

    /// Flattens `root` into an owned `Vec<T>` iteratively in `O(n)` time.
    #[must_use]
    pub(crate) fn to_vec(&self, root: u32) -> Vec<T> {
        let total = self.len(root);
        let mut out = Vec::with_capacity(total);
        if root == EMPTY_SEQ {
            return out;
        }
        let mut stack = SmallSpine::<u32, STACK_SPINE_CAP>::new(0);
        stack.push(root);
        while let Some(id) = stack.pop() {
            match self.get_node(id) {
                Some(PSeqNode::Leaf(xs)) => out.extend_from_slice(xs),
                Some(PSeqNode::Branch { left, right, .. }) => {
                    stack.push(*right);
                    stack.push(*left);
                }
                None => {}
            }
        }
        out
    }
}
