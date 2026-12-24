//! Unit tests for `PSeqArena` AVL rotations, leaf coalescing, and edge cases.

#![forbid(unsafe_code)]

use super::*;

#[test]
fn pseq_avl_rotations_and_edge_cases() {
    let mut arena: PSeqArena<u32, 4> = PSeqArena::default();
    assert_eq!(arena.len(EMPTY_SEQ), 0);
    assert_eq!(arena.len(999), 0);
    assert_eq!(arena.height(EMPTY_SEQ), 0);
    assert_eq!(arena.height(999), 0);
    assert_eq!(arena.alloc_leaf(Vec::new()), EMPTY_SEQ);
    assert_eq!(arena.build_from_vec(Vec::new()), EMPTY_SEQ);
    assert!(arena.to_vec(EMPTY_SEQ).is_empty());
    assert_eq!(arena.get(EMPTY_SEQ, 0), None);
    assert_eq!(arena.pop(EMPTY_SEQ), None);
    assert_eq!(arena.slice(EMPTY_SEQ, 0, 1), EMPTY_SEQ);

    let one = arena.push(EMPTY_SEQ, 42);
    assert_eq!(arena.alloc_branch(EMPTY_SEQ, one), one);
    assert_eq!(arena.alloc_branch(one, EMPTY_SEQ), one);
    assert_eq!(arena.balance(EMPTY_SEQ, one), one);
    assert_eq!(arena.balance(one, EMPTY_SEQ), one);
    assert_eq!(arena.concat(EMPTY_SEQ, one), one);
    assert_eq!(arena.concat(one, EMPTY_SEQ), one);
    assert_eq!(arena.slice(one, 1, 0), EMPTY_SEQ);
    assert_eq!(arena.pop(one), Some((EMPTY_SEQ, 42)));

    // Build left-heavy & right-heavy trees to hit LL, LR, RR, RL rotations.
    let big = arena.build_from_vec((0..25).collect());
    let tail = arena.build_from_vec(vec![99]);
    let lr_joined = arena.concat(big, tail);
    let rl_joined = arena.concat(tail, big);
    assert_eq!(arena.len(lr_joined), 26);
    assert_eq!(arena.get(lr_joined, 25), Some(&99));
    assert_eq!(arena.get(lr_joined, 26), None);
    assert_eq!(arena.len(rl_joined), 26);
    assert_eq!(arena.get(rl_joined, 0), Some(&99));

    // Force LR and RL double rotations directly via balance().
    let a = arena.alloc_leaf(vec![1]);
    let b = arena.alloc_leaf(vec![2]);
    let c = arena.alloc_leaf(vec![3]);
    let d = arena.alloc_leaf(vec![4]);
    let deep_right = arena.alloc_branch(b, c);
    let lr_left = arena.alloc_branch(a, deep_right);
    let balanced_lr = arena.balance(lr_left, d);
    assert_eq!(arena.to_vec(balanced_lr), vec![1, 2, 3, 4]);
    let ll_left = arena.alloc_branch(deep_right, a);
    let balanced_ll = arena.balance(ll_left, d);
    assert_eq!(arena.to_vec(balanced_ll), vec![2, 3, 1, 4]);
    let rl_right = arena.alloc_branch(deep_right, d);
    let balanced_rl = arena.balance(a, rl_right);
    assert_eq!(arena.to_vec(balanced_rl), vec![1, 2, 3, 4]);

    // Test set on both left and right branches + exact-boundary split.
    let updated = arena.set(big, 20, 777);
    assert!(updated.is_some());
    if let Some(u) = updated {
        assert_eq!(arena.get(u, 20), Some(&777));
        assert_eq!(arena.get(u, 0), Some(&0));
    }
    assert_eq!(arena.set(big, 99, 0), None);
    let sliced = arena.slice(big, 8, 16);
    assert_eq!(arena.to_vec(sliced), (8..16).collect::<Vec<u32>>());
    let popped = arena.pop(big);
    assert!(popped.is_some());
    if let Some((r, last)) = popped {
        assert_eq!(last, 24);
        assert_eq!(arena.len(r), 24);
    }
}

#[test]
fn pseq_concat_and_push_vec_coalesce_small_leaves() {
    let mut arena: PSeqArena<u32, 4> = PSeqArena::default();
    let mut root = EMPTY_SEQ;
    for i in 0..40u32 {
        let leaf = arena.build_from_vec(vec![i]);
        root = arena.concat(root, leaf);
    }
    assert_eq!(arena.to_vec(root), (0..40u32).collect::<Vec<_>>());
    // 40 items with CHUNK=4 coalesces into 10 full leaves (height <= 5, not 40 singletons).
    assert!(arena.height(root) <= 5, "height={}", arena.height(root));

    // Prepending small leaves onto a tall tree also coalesces into its leftmost leaf.
    let mut pre = arena.build_from_vec((10..30u32).collect());
    for i in (0..10u32).rev() {
        let leaf = arena.build_from_vec(vec![i]);
        pre = arena.concat(leaf, pre);
    }
    assert_eq!(arena.to_vec(pre), (0..30u32).collect::<Vec<_>>());
    assert!(arena.height(pre) <= 5, "height={}", arena.height(pre));

    // `push_vec` handles empty, small coalesce, full-leaf split, and multi-chunk payloads.
    let mut pv = EMPTY_SEQ;
    pv = arena.push_vec(pv, Vec::new());
    assert_eq!(pv, EMPTY_SEQ);
    pv = arena.push_vec(pv, vec![0, 1]);
    pv = arena.push_vec(pv, vec![2, 3]);
    assert_eq!(arena.height(pv), 1);
    pv = arena.push_vec(pv, vec![4]);
    pv = arena.push_vec(pv, vec![5, 6, 7]);
    assert_eq!(arena.height(pv), 2);
    pv = arena.push_vec(pv, vec![8, 9, 10, 11, 12, 13]);
    assert_eq!(arena.to_vec(pv), (0..14u32).collect::<Vec<_>>());
}
