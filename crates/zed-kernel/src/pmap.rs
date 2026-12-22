//! Arena-owned persistent balanced AVL map (`u32` handles, zero `Rc`/`Arc`,
//! zero native recursion) backing `O(log n)` persistent `MapSet`/`MapRemove`/
//! `SetInsert`/`SetRemove` chains inside [`crate::family::FamilyArena`].

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_num::Int;

use crate::value::Value;

/// Sentinel handle denoting an empty persistent map.
pub(crate) const PMAP_EMPTY: u32 = u32::MAX;
const INITIAL_PMAP_GC_THRESHOLD: usize = 2048;

#[derive(Clone, Copy, Debug)]
struct PMapNode {
    kv: u32,
    left: u32,
    right: u32,
    height: u8,
    size: u32,
}

/// Flat arena of immutable path-copied AVL nodes indexed by `u32`.
///
/// Key/value payloads live in `entries` indexed by `PMapNode::kv`, so AVL
/// path-copying and rotations are `Copy` (`20 B`/node) with zero `Value`
/// cloning, and unreachable nodes/entries are reclaimed on top-level GC.
#[derive(Clone, Debug, Default)]
pub(crate) struct PMapArena {
    nodes: Vec<PMapNode>,
    free_nodes: Vec<u32>,
    entries: Vec<Option<(Value, Value)>>,
    free_entries: Vec<u32>,
    allocs_since_gc: usize,
    gc_threshold: usize,
}

impl PMapArena {
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self {
            nodes: Vec::new(),
            free_nodes: Vec::new(),
            entries: Vec::new(),
            free_entries: Vec::new(),
            allocs_since_gc: 0,
            gc_threshold: INITIAL_PMAP_GC_THRESHOLD,
        }
    }

    pub(crate) const fn node_slot_count(&self) -> usize {
        self.nodes.len()
    }

    pub(crate) const fn entry_slot_count(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn needs_gc(&self) -> bool {
        self.allocs_since_gc >= self.gc_threshold.max(INITIAL_PMAP_GC_THRESHOLD)
    }

    pub(crate) fn mark_tree<'a>(
        &'a self,
        root: u32,
        marked_nodes: &mut [bool],
        marked_entries: &mut [bool],
        mut visit_val: impl FnMut(&'a Value),
    ) {
        if root == PMAP_EMPTY {
            return;
        }
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            if id == PMAP_EMPTY {
                continue;
            }
            let Some(slot) = marked_nodes.get_mut(id as usize) else {
                continue;
            };
            if *slot {
                continue;
            }
            *slot = true;
            let node = self.nodes[id as usize];
            if let Some(eslot) = marked_entries.get_mut(node.kv as usize)
                && !*eslot
            {
                *eslot = true;
                if let Some((k, v)) = self.entries.get(node.kv as usize).and_then(Option::as_ref) {
                    visit_val(k);
                    visit_val(v);
                }
            }
            if node.left != PMAP_EMPTY {
                stack.push(node.left);
            }
            if node.right != PMAP_EMPTY {
                stack.push(node.right);
            }
        }
    }

    pub(crate) fn sweep(&mut self, marked_nodes: &[bool], marked_entries: &[bool]) {
        let mut live_nodes = 0usize;
        for (i, &is_live) in marked_nodes.iter().enumerate() {
            if is_live {
                live_nodes += 1;
            } else if self.nodes[i].height != 0 {
                self.nodes[i].height = 0;
                self.free_nodes.push(u32::try_from(i).unwrap_or(u32::MAX));
            }
        }
        let mut live_entries = 0usize;
        for (i, &is_live) in marked_entries.iter().enumerate() {
            if is_live {
                live_entries += 1;
            } else if self.entries[i].is_some() {
                self.entries[i] = None;
                self.free_entries.push(u32::try_from(i).unwrap_or(u32::MAX));
            }
        }
        self.allocs_since_gc = 0;
        self.gc_threshold =
            (live_nodes.saturating_add(live_entries) * 2).max(INITIAL_PMAP_GC_THRESHOLD);
    }

    fn kv_ref(&self, kv: u32) -> Option<&(Value, Value)> {
        self.entries.get(kv as usize).and_then(Option::as_ref)
    }

    fn alloc_entry(&mut self, key: Value, val: Value) -> u32 {
        self.allocs_since_gc += 1;
        if let Some(idx) = self.free_entries.pop() {
            self.entries[idx as usize] = Some((key, val));
            return idx;
        }
        let id = u32::try_from(self.entries.len()).unwrap_or(u32::MAX - 1);
        self.entries.push(Some((key, val)));
        id
    }

    fn alloc_node(&mut self, kv: u32, left: u32, right: u32) -> u32 {
        self.allocs_since_gc += 1;
        let h = self.height(left).max(self.height(right)) + 1;
        let sz = (self.len(left) + self.len(right) + 1) as u32;
        let node = PMapNode {
            kv,
            left,
            right,
            height: u8::try_from(h).unwrap_or(u8::MAX),
            size: sz,
        };
        if let Some(idx) = self.free_nodes.pop() {
            self.nodes[idx as usize] = node;
            return idx;
        }
        let id = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX - 1);
        self.nodes.push(node);
        id
    }

    #[must_use]
    fn height(&self, id: u32) -> i32 {
        if id == PMAP_EMPTY {
            0
        } else {
            i32::from(self.nodes[id as usize].height)
        }
    }

    #[must_use]
    pub(crate) fn len(&self, id: u32) -> usize {
        if id == PMAP_EMPTY {
            0
        } else {
            self.nodes[id as usize].size as usize
        }
    }

    fn balance(&mut self, kv: u32, left: u32, right: u32) -> u32 {
        let bf = self.height(left) - self.height(right);
        if bf > 1 {
            let l = self.nodes[left as usize];
            if self.height(l.left) >= self.height(l.right) {
                let nr = self.alloc_node(kv, l.right, right);
                return self.alloc_node(l.kv, l.left, nr);
            }
            let lr = self.nodes[l.right as usize];
            let nl = self.alloc_node(l.kv, l.left, lr.left);
            let nr = self.alloc_node(kv, lr.right, right);
            return self.alloc_node(lr.kv, nl, nr);
        }
        if bf < -1 {
            let r = self.nodes[right as usize];
            if self.height(r.right) >= self.height(r.left) {
                let nl = self.alloc_node(kv, left, r.left);
                return self.alloc_node(r.kv, nl, r.right);
            }
            let rl = self.nodes[r.left as usize];
            let nl = self.alloc_node(kv, left, rl.left);
            let nr = self.alloc_node(r.kv, rl.right, r.right);
            return self.alloc_node(rl.kv, nl, nr);
        }
        self.alloc_node(kv, left, right)
    }

    fn rebuild_path(&mut self, mut cur: u32, mut path: Vec<(u32, bool)>) -> u32 {
        while let Some((pid, went_left)) = path.pop() {
            let p = self.nodes[pid as usize];
            cur = if went_left {
                self.balance(p.kv, cur, p.right)
            } else {
                self.balance(p.kv, p.left, cur)
            };
        }
        cur
    }

    /// Persistent `O(log n)` insert/update returning the new root handle.
    pub(crate) fn insert(&mut self, root: u32, key: Value, val: Value) -> u32 {
        let mut path: Vec<(u32, bool)> = Vec::new();
        let mut cur = root;
        while cur != PMAP_EMPTY {
            let node = self.nodes[cur as usize];
            let Some((nk, _)) = self.kv_ref(node.kv) else {
                break;
            };
            match key.cmp(nk) {
                Ordering::Less => {
                    path.push((cur, true));
                    cur = node.left;
                }
                Ordering::Greater => {
                    path.push((cur, false));
                    cur = node.right;
                }
                Ordering::Equal => {
                    let kv = self.alloc_entry(key, val);
                    let replaced = self.alloc_node(kv, node.left, node.right);
                    return self.rebuild_path(replaced, path);
                }
            }
        }
        let kv = self.alloc_entry(key, val);
        let leaf = self.alloc_node(kv, PMAP_EMPTY, PMAP_EMPTY);
        self.rebuild_path(leaf, path)
    }

    /// Persistent `O(log n)` removal returning the new root handle.
    pub(crate) fn remove(&mut self, root: u32, key: &Value) -> u32 {
        let mut path: Vec<(u32, bool)> = Vec::new();
        let mut cur = root;
        while cur != PMAP_EMPTY {
            let node = self.nodes[cur as usize];
            let Some((nk, _)) = self.kv_ref(node.kv) else {
                break;
            };
            match key.cmp(nk) {
                Ordering::Less => {
                    path.push((cur, true));
                    cur = node.left;
                }
                Ordering::Greater => {
                    path.push((cur, false));
                    cur = node.right;
                }
                Ordering::Equal => {
                    let (l, r) = (node.left, node.right);
                    let replacement = if l == PMAP_EMPTY {
                        r
                    } else if r == PMAP_EMPTY {
                        l
                    } else {
                        let (skv, new_r) = self.pop_min(r);
                        self.balance(skv, l, new_r)
                    };
                    return self.rebuild_path(replacement, path);
                }
            }
        }
        root
    }

    fn pop_min(&mut self, root: u32) -> (u32, u32) {
        let mut path: Vec<(u32, bool)> = Vec::new();
        let mut cur = root;
        while self.nodes[cur as usize].left != PMAP_EMPTY {
            path.push((cur, true));
            cur = self.nodes[cur as usize].left;
        }
        let min_node = self.nodes[cur as usize];
        let new_root = self.rebuild_path(min_node.right, path);
        (min_node.kv, new_root)
    }

    /// Iterative `O(log n)` lookup.
    #[must_use]
    pub(crate) fn get(&self, mut cur: u32, key: &Value) -> Option<&Value> {
        while cur != PMAP_EMPTY {
            let node = self.nodes[cur as usize];
            let (nk, nv) = self.kv_ref(node.kv)?;
            match key.cmp(nk) {
                Ordering::Less => cur = node.left,
                Ordering::Greater => cur = node.right,
                Ordering::Equal => return Some(nv),
            }
        }
        None
    }

    #[must_use]
    pub(crate) fn contains_key(&self, root: u32, key: &Value) -> bool {
        self.get(root, key).is_some()
    }

    /// Iterative `O(log n)` 0-based rank of `key` in sorted key order, if present.
    #[must_use]
    pub(crate) fn rank_of(&self, mut cur: u32, key: &Value) -> Option<usize> {
        let mut rank = 0usize;
        while cur != PMAP_EMPTY {
            let node = self.nodes[cur as usize];
            let (nk, _) = self.kv_ref(node.kv)?;
            match key.cmp(nk) {
                Ordering::Less => cur = node.left,
                Ordering::Greater => {
                    rank += self.len(node.left) + 1;
                    cur = node.right;
                }
                Ordering::Equal => return Some(rank + self.len(node.left)),
            }
        }
        None
    }

    /// Iterative `O(log n)` minimum entry.
    #[must_use]
    pub(crate) fn first(&self, mut cur: u32) -> Option<(&Value, &Value)> {
        if cur == PMAP_EMPTY {
            return None;
        }
        while self.nodes[cur as usize].left != PMAP_EMPTY {
            cur = self.nodes[cur as usize].left;
        }
        let (k, v) = self.kv_ref(self.nodes[cur as usize].kv)?;
        Some((k, v))
    }

    /// Iterative `O(log n)` maximum entry.
    #[must_use]
    pub(crate) fn last(&self, mut cur: u32) -> Option<(&Value, &Value)> {
        if cur == PMAP_EMPTY {
            return None;
        }
        while self.nodes[cur as usize].right != PMAP_EMPTY {
            cur = self.nodes[cur as usize].right;
        }
        let (k, v) = self.kv_ref(self.nodes[cur as usize].kv)?;
        Some((k, v))
    }

    /// Builds a balanced persistent tree from a sorted `BTreeMap` in `O(n)` time.
    pub(crate) fn build_from_btree(&mut self, map: &BTreeMap<Value, Value>) -> u32 {
        if map.is_empty() {
            return PMAP_EMPTY;
        }
        let items: Vec<(Value, Value)> = map.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        self.build_balanced(&items)
    }

    fn build_balanced(&mut self, items: &[(Value, Value)]) -> u32 {
        enum Task {
            Split(usize, usize),
            Join(usize),
        }
        let mut work = vec![Task::Split(0, items.len())];
        let mut built: Vec<u32> = Vec::new();
        while let Some(task) = work.pop() {
            match task {
                Task::Split(lo, hi) => {
                    if lo >= hi {
                        built.push(PMAP_EMPTY);
                    } else {
                        let mid = lo + (hi - lo) / 2;
                        work.push(Task::Join(mid));
                        work.push(Task::Split(mid + 1, hi));
                        work.push(Task::Split(lo, mid));
                    }
                }
                Task::Join(mid) => {
                    let right = built.pop().unwrap_or(PMAP_EMPTY);
                    let left = built.pop().unwrap_or(PMAP_EMPTY);
                    let (k, v) = &items[mid];
                    let kv = self.alloc_entry(k.clone(), v.clone());
                    built.push(self.alloc_node(kv, left, right));
                }
            }
        }
        built.pop().unwrap_or(PMAP_EMPTY)
    }

    /// Iterative in-order extraction into a sorted `Vec<(Value, Value)>`.
    #[must_use]
    pub(crate) fn to_entries(&self, root: u32) -> Vec<(Value, Value)> {
        let mut out = Vec::with_capacity(self.len(root));
        let mut stack = Vec::new();
        let mut cur = root;
        while cur != PMAP_EMPTY || !stack.is_empty() {
            while cur != PMAP_EMPTY {
                stack.push(cur);
                cur = self.nodes[cur as usize].left;
            }
            if let Some(id) = stack.pop() {
                let n = self.nodes[id as usize];
                if let Some((k, v)) = self.kv_ref(n.kv) {
                    out.push((k.clone(), v.clone()));
                }
                cur = n.right;
            }
        }
        out
    }

    /// Iterative in-order conversion to a `BTreeMap`.
    #[must_use]
    pub(crate) fn to_btree(&self, root: u32) -> BTreeMap<Value, Value> {
        self.to_entries(root).into_iter().collect()
    }

    /// Returns `true` when `root` is non-empty and its keys are a contiguous integer interval.
    #[must_use]
    pub(crate) fn is_contiguous_int_interval(&self, root: u32) -> bool {
        let mut prev: Option<&Int> = None;
        let mut stack = Vec::new();
        let mut cur = root;
        while cur != PMAP_EMPTY || !stack.is_empty() {
            while cur != PMAP_EMPTY {
                stack.push(cur);
                cur = self.nodes[cur as usize].left;
            }
            if let Some(id) = stack.pop() {
                let n = self.nodes[id as usize];
                let Some((Value::Int(k), _)) = self.kv_ref(n.kv) else {
                    return false;
                };
                if let Some(p) = prev
                    && k.sub(p) != Int::one()
                {
                    return false;
                }
                prev = Some(k);
                cur = n.right;
            }
        }
        prev.is_some()
    }
}
