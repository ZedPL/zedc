//! Arena-indexed persistent balanced AVL chunk-tree sequences.
//!
//! Zero `Rc`/`Arc`, zero `unsafe`, zero native recursion: `len` is `O(1)`,
//! `get`/`push`/`pop`/`set`/`concat`/`slice` are `O(log n)` worst-case, and
//! `from_vec`/`to_vec` are `O(n)`.

/// Empty persistent sequence handle.
pub(crate) const EMPTY_SEQ: u32 = u32::MAX;

/// Fixed page size for arena node storage (avoids `Vec` doubling copies & cliffs).
const PAGE_SHIFT: usize = 7;
const PAGE_SIZE: usize = 1 << PAGE_SHIFT;
const PAGE_MASK: usize = PAGE_SIZE - 1;

/// Stack spine capacity (`64` covers every `u32`-indexed AVL tree with zero heap allocs).
pub(super) const STACK_SPINE_CAP: usize = 64;

/// Stack-backed traversal spine spilling to `Vec` only on synthetic unbalanced trees.
pub(super) struct SmallSpine<T: Copy, const N: usize> {
    buf: [T; N],
    len: usize,
    spill: Vec<T>,
}

impl<T: Copy, const N: usize> SmallSpine<T, N> {
    pub(super) const fn new(default: T) -> Self {
        Self {
            buf: [default; N],
            len: 0,
            spill: Vec::new(),
        }
    }

    pub(super) fn push(&mut self, val: T) {
        if self.len < N {
            self.buf[self.len] = val;
            self.len += 1;
        } else {
            self.spill.push(val);
        }
    }

    pub(super) fn pop(&mut self) -> Option<T> {
        if let Some(v) = self.spill.pop() {
            return Some(v);
        }
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(self.buf[self.len])
    }
}

#[derive(Clone, Debug)]
pub(super) enum PSeqNode<T> {
    Leaf(Box<[T]>),
    Branch {
        left: u32,
        right: u32,
        len: usize,
        height: u8,
    },
}

/// Paged arena-backed persistent sequence pool with leaf chunk capacity `CHUNK`.
#[derive(Clone, Debug)]
pub(crate) struct PSeqArena<T, const CHUNK: usize> {
    pages: Vec<Vec<PSeqNode<T>>>,
    count: usize,
}

impl<T, const CHUNK: usize> Default for PSeqArena<T, CHUNK> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const CHUNK: usize> PSeqArena<T, CHUNK> {
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self {
            pages: Vec::new(),
            count: 0,
        }
    }

    pub(super) fn get_node(&self, id: u32) -> Option<&PSeqNode<T>> {
        let idx = id as usize;
        self.pages.get(idx >> PAGE_SHIFT)?.get(idx & PAGE_MASK)
    }

    fn push_node(&mut self, node: PSeqNode<T>) -> u32 {
        let id = u32::try_from(self.count).unwrap_or(u32::MAX - 1);
        let page_idx = self.count >> PAGE_SHIFT;
        if page_idx == self.pages.len() {
            self.pages.push(Vec::with_capacity(PAGE_SIZE));
        }
        self.pages[page_idx].push(node);
        self.count += 1;
        id
    }

    pub(crate) fn for_each_leaf_item<'a>(&'a self, mut f: impl FnMut(&'a T)) {
        for page in &self.pages {
            for n in page {
                if let PSeqNode::Leaf(xs) = n {
                    for x in xs {
                        f(x);
                    }
                }
            }
        }
    }

    #[must_use]
    pub(crate) fn len(&self, root: u32) -> usize {
        if root == EMPTY_SEQ {
            return 0;
        }
        match self.get_node(root) {
            Some(PSeqNode::Leaf(xs)) => xs.len(),
            Some(PSeqNode::Branch { len, .. }) => *len,
            None => 0,
        }
    }

    pub(super) fn height(&self, id: u32) -> u8 {
        if id == EMPTY_SEQ {
            return 0;
        }
        match self.get_node(id) {
            Some(PSeqNode::Leaf(_)) => 1,
            Some(PSeqNode::Branch { height, .. }) => *height,
            None => 0,
        }
    }

    pub(super) fn alloc_leaf_boxed(&mut self, items: Box<[T]>) -> u32 {
        if items.is_empty() {
            return EMPTY_SEQ;
        }
        self.push_node(PSeqNode::Leaf(items))
    }

    pub(super) fn alloc_leaf(&mut self, items: Vec<T>) -> u32 {
        self.alloc_leaf_boxed(items.into_boxed_slice())
    }

    pub(super) fn alloc_branch(&mut self, left: u32, right: u32) -> u32 {
        if left == EMPTY_SEQ {
            return right;
        }
        if right == EMPTY_SEQ {
            return left;
        }
        let len = self.len(left).saturating_add(self.len(right));
        let height = self.height(left).max(self.height(right)).saturating_add(1);
        self.push_node(PSeqNode::Branch {
            left,
            right,
            len,
            height,
        })
    }

    pub(super) fn branch_parts(&self, id: u32) -> Option<(u32, u32)> {
        match self.get_node(id) {
            Some(PSeqNode::Branch { left, right, .. }) => Some((*left, *right)),
            _ => None,
        }
    }

    /// Walks down the leftmost (`go_right = false`) or rightmost (`go_right = true`)
    /// spine of `cur`, pushing sibling subtrees onto `spine`, and returns the edge leaf.
    pub(super) fn walk_edge_spine(
        &self,
        mut cur: u32,
        go_right: bool,
        spine: &mut SmallSpine<u32, STACK_SPINE_CAP>,
    ) -> u32 {
        while let Some((l, r)) = self.branch_parts(cur) {
            if go_right {
                spine.push(l);
                cur = r;
            } else {
                spine.push(r);
                cur = l;
            }
        }
        cur
    }

    /// Balances `(left, right)` assuming `|height(left) - height(right)| <= 2`.
    pub(super) fn balance(&mut self, left: u32, right: u32) -> u32 {
        if left == EMPTY_SEQ {
            return right;
        }
        if right == EMPTY_SEQ {
            return left;
        }
        let hl = self.height(left);
        let hr = self.height(right);
        if hl > hr + 1
            && let Some((ll, lr)) = self.branch_parts(left)
        {
            if self.height(ll) >= self.height(lr) {
                let nr = self.alloc_branch(lr, right);
                return self.alloc_branch(ll, nr);
            }
            if let Some((lrl, lrr)) = self.branch_parts(lr) {
                let nl = self.alloc_branch(ll, lrl);
                let nr = self.alloc_branch(lrr, right);
                return self.alloc_branch(nl, nr);
            }
        }
        if hr > hl + 1
            && let Some((rl, rr)) = self.branch_parts(right)
        {
            if self.height(rr) >= self.height(rl) {
                let nl = self.alloc_branch(left, rl);
                return self.alloc_branch(nl, rr);
            }
            if let Some((rll, rlr)) = self.branch_parts(rl) {
                let nl = self.alloc_branch(left, rll);
                let nr = self.alloc_branch(rlr, rr);
                return self.alloc_branch(nl, nr);
            }
        }
        self.alloc_branch(left, right)
    }

    /// Returns a reference to the element at `idx` in `O(log n)` iterative time.
    #[must_use]
    pub(crate) fn get(&self, mut root: u32, mut idx: usize) -> Option<&T> {
        while root != EMPTY_SEQ {
            match self.get_node(root)? {
                PSeqNode::Leaf(xs) => return xs.get(idx),
                PSeqNode::Branch { left, right, .. } => {
                    let l_len = self.len(*left);
                    if idx < l_len {
                        root = *left;
                    } else {
                        idx -= l_len;
                        root = *right;
                    }
                }
            }
        }
        None
    }
}

#[cfg(test)]
#[path = "pseq_tests.rs"]
mod tests;
