/-!
# Zero-Trust Lean 4.36.0 Formal Soundness Proof: Zed Runtime `S1MapNode` AVL Tree Lookup
Repository: ZedPL/zedc | Module: verify/lean/W101_MapRobinHoodLookup.lean
Models `struct S1MapNode { int32_t size, height; int64_t key, val; S1MapNode *left, *right; }`
from `zed/selfhost/stage1_driver/rt_shim.c` (`s1_m_balance_owned`, `s1_map_set_impl`,
`s1_map_find_node`, `s1_map_get`). Proves AVL rotations, `size`/`height` invariants, BST
preservation under `insert`, exact equivalence between tree `lookup` and specification lookup,
and the missing-key `#notFound` safety theorem.
-/
namespace ZedVerify.W101MapRobinHoodLookup
/-! ### Part 1: Runtime Result Encoding (`#notFound` vs. `0` and Payload Values) -/
inductive LookupRes where
  | found (v : Int)
  | notFound
  deriving DecidableEq, Repr
structure S1Word where
  tag : Nat
  payload : Int
  deriving DecidableEq, Repr
def mkHit (v : Int) : S1Word := { tag := 0, payload := v }
def mkNotFound (nfTag : Nat) : S1Word := { tag := nfTag, payload := 0 }
def encodeRes (nfTag : Nat) : LookupRes → S1Word
  | .found v => mkHit v
  | .notFound => mkNotFound nfTag
theorem notFound_ne_any_hit (nfTag : Nat) (hPos : 0 < nfTag) (v : Int) :
    encodeRes nfTag .notFound ≠ mkHit v := fun h => by
  have : nfTag = 0 := congrArg S1Word.tag h; omega
/-! ### Part 2: `S1MapNode` Persistent AVL Tree (`size`, `height`, `key`, `val`, `left`, `right`) -/
inductive MapTree where
  | empty : MapTree
  | node (size : Nat) (height : Nat) (key : Int) (val : Int) (left right : MapTree) : MapTree
  deriving DecidableEq, Repr
def MapTree.sz : MapTree → Nat
  | .empty => 0
  | .node s _ _ _ _ _ => s
def MapTree.ht : MapTree → Nat
  | .empty => 0
  | .node _ h _ _ _ _ => h
def MapTree.mkNode (k v : Int) (l r : MapTree) : MapTree :=
  .node (l.sz + r.sz + 1) (max l.ht r.ht + 1) k v l r
def MapTree.keyInTree (k : Int) : MapTree → Bool
  | .empty => false
  | .node _ _ nk _ l r => (k == nk) || l.keyInTree k || r.keyInTree k
def MapTree.lookupSpec (k : Int) : MapTree → LookupRes
  | .empty => .notFound
  | .node _ _ nk nv l r =>
      if k == nk then .found nv
      else match l.lookupSpec k with
        | .found v => .found v
        | .notFound => r.lookupSpec k
def MapTree.IsBST : MapTree → Prop
  | .empty => True
  | .node _ _ nk _ l r =>
      (∀ x, l.keyInTree x = true → x < nk) ∧
      (∀ x, r.keyInTree x = true → nk < x) ∧
      l.IsBST ∧ r.IsBST
def MapTree.MetaOk : MapTree → Prop
  | .empty => True
  | .node s h _ _ l r =>
      s = l.sz + r.sz + 1 ∧ h = max l.ht r.ht + 1 ∧ l.MetaOk ∧ r.MetaOk
/-- BST lookup matching `s1_map_find_node` / `s1_map_get` in `rt_shim.c`. -/
def MapTree.lookup (k : Int) : MapTree → LookupRes
  | .empty => .notFound
  | .node _ _ nk nv l r =>
      if k < nk then l.lookup k
      else if nk < k then r.lookup k
      else .found nv
theorem MapTree.lookupSpec_eq_notFound_iff (t : MapTree) (k : Int) :
    t.lookupSpec k = .notFound ↔ t.keyInTree k = false := by
  induction t with
  | empty => simp [lookupSpec, keyInTree]
  | node _ _ nk nv l r ihl ihr =>
      simp only [lookupSpec, keyInTree]
      by_cases hk : k = nk
      · subst hk; simp
      · have hbeq : (k == nk) = false := beq_false_of_ne hk
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        cases hl : l.lookupSpec k with
        | found v =>
            have hkl : l.keyInTree k = true := by
              cases h : l.keyInTree k with
              | true => rfl
              | false => rw [← ihl] at h; rw [h] at hl; cases hl
            simp [hkl]
        | notFound =>
            have hkl : l.keyInTree k = false := ihl.mp hl
            simp [hkl, ihr]
theorem MapTree.lookup_eq_lookupSpec {t : MapTree} (hbst : t.IsBST) (k : Int) :
    t.lookup k = t.lookupSpec k := by
  induction t with
  | empty => rfl
  | node _ _ nk nv l r ihl ihr =>
      rcases hbst with ⟨hl, hr, hbl, hbr⟩
      simp only [lookup, lookupSpec]
      by_cases hlt : k < nk
      · have hne : (k == nk) = false := beq_false_of_ne (by omega)
        have hnr : r.lookupSpec k = .notFound :=
          (lookupSpec_eq_notFound_iff r k).mpr (by
            cases h : r.keyInTree k with
            | false => rfl
            | true => have := hr k h; omega)
        simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true, ihl hbl]
        cases l.lookupSpec k <;> simp [hnr]
      · by_cases hgt : nk < k
        · have hne : (k == nk) = false := beq_false_of_ne (by omega)
          have hnl : l.lookupSpec k = .notFound :=
            (lookupSpec_eq_notFound_iff l k).mpr (by
              cases h : l.keyInTree k with
              | false => rfl
              | true => have := hl k h; omega)
          simp [hlt, hgt, hne, hnl, ihr hbr]
        · have heq : k = nk := by omega
          subst heq; simp
/-! ### Part 3: AVL Rotations (`rotR`, `rotL`), `balance`, and `insert` -/
def MapTree.rotR : MapTree → MapTree
  | .node _ _ k v (.node _ _ lk lv ll lr) r => mkNode lk lv ll (mkNode k v lr r)
  | t => t
def MapTree.rotL : MapTree → MapTree
  | .node _ _ k v l (.node _ _ rk rv rl rr) => mkNode rk rv (mkNode k v l rl) rr
  | t => t
def MapTree.balance (k v : Int) (l r : MapTree) : MapTree :=
  if l.ht > r.ht + 1 then
    match l with
    | .node _ _ _ _ ll lr =>
        if lr.ht > ll.ht then rotR (mkNode k v (rotL l) r) else rotR (mkNode k v l r)
    | .empty => mkNode k v l r
  else if r.ht > l.ht + 1 then
    match r with
    | .node _ _ _ _ rl rr =>
        if rl.ht > rr.ht then rotL (mkNode k v l (rotR r)) else rotL (mkNode k v l r)
    | .empty => mkNode k v l r
  else mkNode k v l r
def MapTree.insert (k v : Int) : MapTree → MapTree
  | .empty => mkNode k v .empty .empty
  | .node _ _ nk nv l r =>
      if k < nk then balance nk nv (l.insert k v) r
      else if nk < k then balance nk nv l (r.insert k v)
      else mkNode nk v l r
theorem MapTree.mkNode_metaOk {k v : Int} {l r : MapTree} (hl : l.MetaOk) (hr : r.MetaOk) :
    (mkNode k v l r).MetaOk := ⟨rfl, rfl, hl, hr⟩
theorem MapTree.rotR_metaOk {t : MapTree} (h : t.MetaOk) : (rotR t).MetaOk := by
  cases t with
  | empty => trivial
  | node _ _ k v l r =>
      cases l with
      | empty => exact h
      | node _ _ lk lv ll lr =>
          rcases h with ⟨_, _, ⟨_, _, hll, hlr⟩, hr⟩
          exact mkNode_metaOk hll (mkNode_metaOk hlr hr)
theorem MapTree.rotL_metaOk {t : MapTree} (h : t.MetaOk) : (rotL t).MetaOk := by
  cases t with
  | empty => trivial
  | node _ _ k v l r =>
      cases r with
      | empty => exact h
      | node _ _ rk rv rl rr =>
          rcases h with ⟨_, _, hl, ⟨_, _, hrl, hrr⟩⟩
          exact mkNode_metaOk (mkNode_metaOk hl hrl) hrr
theorem MapTree.balance_metaOk {k v : Int} {l r : MapTree} (hl : l.MetaOk) (hr : r.MetaOk) :
    (balance k v l r).MetaOk := by
  unfold balance; split
  · cases l with
    | empty => exact mkNode_metaOk hl hr
    | node _ _ _ _ ll lr =>
        dsimp only; split
        · exact rotR_metaOk (mkNode_metaOk (rotL_metaOk hl) hr)
        · exact rotR_metaOk (mkNode_metaOk hl hr)
  · split
    · cases r with
      | empty => exact mkNode_metaOk hl hr
      | node _ _ _ _ rl rr =>
          dsimp only; split
          · exact rotL_metaOk (mkNode_metaOk hl (rotR_metaOk hr))
          · exact rotL_metaOk (mkNode_metaOk hl hr)
    · exact mkNode_metaOk hl hr
theorem MapTree.insert_metaOk {t : MapTree} (h : t.MetaOk) (k v : Int) :
    (t.insert k v).MetaOk := by
  induction t with
  | empty => exact mkNode_metaOk trivial trivial
  | node _ _ nk nv l r ihl ihr =>
      rcases h with ⟨_, _, hl, hr⟩; simp only [insert]
      split
      · exact balance_metaOk (ihl hl) hr
      · split
        · exact balance_metaOk hl (ihr hr)
        · exact mkNode_metaOk hl hr
theorem MapTree.rotR_keyInTree (t : MapTree) (x : Int) :
    (rotR t).keyInTree x = t.keyInTree x := by
  cases t with
  | empty => rfl
  | node _ _ k v l r =>
      cases l with
      | empty => rfl
      | node _ _ lk lv ll lr =>
          simp only [rotR, mkNode, keyInTree]
          cases (x == lk) <;> cases (x == k) <;> cases ll.keyInTree x <;>
            cases lr.keyInTree x <;> cases r.keyInTree x <;> rfl
theorem MapTree.rotL_keyInTree (t : MapTree) (x : Int) :
    (rotL t).keyInTree x = t.keyInTree x := by
  cases t with
  | empty => rfl
  | node _ _ k v l r =>
      cases r with
      | empty => rfl
      | node _ _ rk rv rl rr =>
          simp only [rotL, mkNode, keyInTree]
          cases (x == rk) <;> cases (x == k) <;> cases l.keyInTree x <;>
            cases rl.keyInTree x <;> cases rr.keyInTree x <;> rfl
theorem MapTree.rotR_isBST {t : MapTree} (h : t.IsBST) : (rotR t).IsBST := by
  cases t with
  | empty => trivial
  | node _ _ k v l r =>
      cases l with
      | empty => exact h
      | node _ _ lk lv ll lr =>
          rcases h with ⟨hl, hr, ⟨hll, hlr, hbll, hblr⟩, hbr⟩
          have hlk : lk < k := hl lk (by simp [keyInTree])
          refine ⟨hll, ?_, hbll, ⟨fun x hx => hl x (by simp [keyInTree, hx]), hr, hblr, hbr⟩⟩
          intro x hx; simp only [mkNode, keyInTree, Bool.or_eq_true, beq_iff_eq] at hx
          rcases hx with (rfl | hlrx) | hrx
          · exact hlk
          · exact hlr x hlrx
          · have := hr x hrx; omega
theorem MapTree.rotL_isBST {t : MapTree} (h : t.IsBST) : (rotL t).IsBST := by
  cases t with
  | empty => trivial
  | node _ _ k v l r =>
      cases r with
      | empty => exact h
      | node _ _ rk rv rl rr =>
          rcases h with ⟨hl, hr, hbl, ⟨hrl, hrr, hbrl, hbrr⟩⟩
          have hk : k < rk := hr rk (by simp [keyInTree])
          refine ⟨?_, hrr, ⟨hl, fun x hx => hr x (by simp [keyInTree, hx]), hbl, hbrl⟩, hbrr⟩
          intro x hx; simp only [mkNode, keyInTree, Bool.or_eq_true, beq_iff_eq] at hx
          rcases hx with (rfl | hlx) | hrlx
          · exact hk
          · have := hl x hlx; omega
          · exact hrl x hrlx
theorem MapTree.rotR_lookup {t : MapTree} (h : t.IsBST) (x : Int) :
    (rotR t).lookup x = t.lookup x := by
  cases t with
  | empty => rfl
  | node _ _ k v l r =>
      cases l with
      | empty => rfl
      | node _ _ lk lv ll lr =>
          rcases h with ⟨hl, _, _, _⟩
          have hlk : lk < k := hl lk (by simp [keyInTree])
          simp only [rotR, mkNode, lookup]
          by_cases h1 : x < lk
          · have h2 : x < k := by omega
            simp [h1, h2]
          · by_cases h2 : lk < x
            · by_cases h3 : x < k
              · simp [h1, h2, h3]
              · by_cases h4 : k < x
                · simp [h1, h2, h3, h4]
                · have : x = k := by omega
                  subst this; simp [h1, h2]
            · have : x = lk := by omega
              subst this; simp [hlk]
theorem MapTree.rotL_lookup {t : MapTree} (h : t.IsBST) (x : Int) :
    (rotL t).lookup x = t.lookup x := by
  cases t with
  | empty => rfl
  | node _ _ k v l r =>
      cases r with
      | empty => rfl
      | node _ _ rk rv rl rr =>
          rcases h with ⟨_, hr, _, _⟩
          have hk : k < rk := hr rk (by simp [keyInTree])
          simp only [rotL, mkNode, lookup]
          by_cases h1 : x < k
          · have h2 : x < rk := by omega
            simp [h1, h2]
          · by_cases h2 : k < x
            · by_cases h3 : x < rk
              · simp [h1, h2, h3]
              · by_cases h4 : rk < x
                · simp [h1, h2, h3, h4]
                · have : x = rk := by omega
                  subst this; simp [h1, h2]
            · have : x = k := by omega
              subst this; simp [hk]
theorem MapTree.balance_keyInTree (k v : Int) (l r : MapTree) (x : Int) :
    (balance k v l r).keyInTree x = ((x == k) || l.keyInTree x || r.keyInTree x) := by
  unfold balance; split
  · cases l with
    | empty => rfl
    | node _ _ _ _ ll lr =>
        dsimp only; split
        · rw [rotR_keyInTree]; simp only [mkNode, keyInTree, rotL_keyInTree]
        · rw [rotR_keyInTree]; rfl
  · split
    · cases r with
      | empty => rfl
      | node _ _ _ _ rl rr =>
          dsimp only; split
          · rw [rotL_keyInTree]; simp only [mkNode, keyInTree, rotR_keyInTree]
          · rw [rotL_keyInTree]; rfl
    · rfl
theorem MapTree.balance_isBST {k v : Int} {l r : MapTree}
    (hl : ∀ x, l.keyInTree x = true → x < k) (hr : ∀ x, r.keyInTree x = true → k < x)
    (hbl : l.IsBST) (hbr : r.IsBST) : (balance k v l r).IsBST := by
  unfold balance; split
  · cases l with
    | empty => exact ⟨hl, hr, hbl, hbr⟩
    | node _ _ _ _ ll lr =>
        dsimp only; split
        · exact rotR_isBST ⟨fun x hx => hl x (by rwa [rotL_keyInTree] at hx), hr, rotL_isBST hbl, hbr⟩
        · exact rotR_isBST ⟨hl, hr, hbl, hbr⟩
  · split
    · cases r with
      | empty => exact ⟨hl, hr, hbl, hbr⟩
      | node _ _ _ _ rl rr =>
          dsimp only; split
          · exact rotL_isBST ⟨hl, fun x hx => hr x (by rwa [rotR_keyInTree] at hx), hbl, rotR_isBST hbr⟩
          · exact rotL_isBST ⟨hl, hr, hbl, hbr⟩
    · exact ⟨hl, hr, hbl, hbr⟩
theorem MapTree.balance_lookup {k v : Int} {l r : MapTree}
    (hl : ∀ x, l.keyInTree x = true → x < k) (hr : ∀ x, r.keyInTree x = true → k < x)
    (hbl : l.IsBST) (hbr : r.IsBST) (x : Int) :
    (balance k v l r).lookup x = (mkNode k v l r).lookup x := by
  have hmk : (mkNode k v l r).IsBST := ⟨hl, hr, hbl, hbr⟩
  unfold balance; split
  · cases l with
    | empty => rfl
    | node _ _ lk lv ll lr =>
        dsimp only; split
        · have hmk' : (mkNode k v (rotL (.node _ _ lk lv ll lr)) r).IsBST :=
            ⟨fun y hy => hl y (by rwa [rotL_keyInTree] at hy), hr, rotL_isBST hbl, hbr⟩
          rw [rotR_lookup hmk']; simp only [mkNode, lookup, rotL_lookup hbl]
        · exact rotR_lookup hmk x
  · split
    · cases r with
      | empty => rfl
      | node _ _ rk rv rl rr =>
          dsimp only; split
          · have hmk' : (mkNode k v l (rotR (.node _ _ rk rv rl rr))).IsBST :=
              ⟨hl, fun y hy => hr y (by rwa [rotR_keyInTree] at hy), hbl, rotR_isBST hbr⟩
            rw [rotL_lookup hmk']; simp only [mkNode, lookup, rotR_lookup hbr]
          · exact rotL_lookup hmk x
    · rfl
theorem MapTree.insert_keyInTree (t : MapTree) (k v x : Int) :
    (t.insert k v).keyInTree x = ((x == k) || t.keyInTree x) := by
  induction t with
  | empty => simp [insert, mkNode, keyInTree]
  | node _ _ nk nv l r ihl ihr =>
      simp only [insert]; split
      · rw [balance_keyInTree, ihl]; simp only [keyInTree]
        cases (x == k) <;> cases (x == nk) <;> cases l.keyInTree x <;> cases r.keyInTree x <;> rfl
      · split
        · rw [balance_keyInTree, ihr]; simp only [keyInTree]
          cases (x == k) <;> cases (x == nk) <;> cases l.keyInTree x <;> cases r.keyInTree x <;> rfl
        · rename_i hge hle; have hkn : k = nk := by omega
          subst hkn; simp only [mkNode, keyInTree]
          cases (x == k) <;> cases l.keyInTree x <;> cases r.keyInTree x <;> rfl
theorem MapTree.insert_isBST {t : MapTree} (hbst : t.IsBST) (k v : Int) :
    (t.insert k v).IsBST := by
  induction t with
  | empty => exact ⟨by simp [keyInTree], by simp [keyInTree], trivial, trivial⟩
  | node _ _ nk nv l r ihl ihr =>
      rcases hbst with ⟨hl, hr, hbl, hbr⟩; simp only [insert]; split
      · rename_i hlt; refine balance_isBST ?_ hr (ihl hbl) hbr
        intro y hy; rw [insert_keyInTree, Bool.or_eq_true, beq_iff_eq] at hy
        exact hy.elim (fun h => h ▸ hlt) (hl y)
      · split
        · rename_i _ hgt; refine balance_isBST hl ?_ hbl (ihr hbr)
          intro y hy; rw [insert_keyInTree, Bool.or_eq_true, beq_iff_eq] at hy
          exact hy.elim (fun h => h ▸ hgt) (hr y)
        · exact ⟨hl, hr, hbl, hbr⟩
/-! ### Part 4: Exact Map Axioms & Missing-Key `#notFound` Soundness Theorem -/
theorem MapTree.insert_lookup {t : MapTree} (hbst : t.IsBST) (k v x : Int) :
    (t.insert k v).lookup x = if x = k then .found v else t.lookup x := by
  induction t with
  | empty =>
      simp only [insert, mkNode, lookup]
      by_cases hxk : x = k
      · subst hxk; simp
      · by_cases hlt : x < k
        · simp [hxk, hlt]
        · have hgt : k < x := by omega
          simp [hxk, hlt, hgt]
  | node _ _ nk nv l r ihl ihr =>
      rcases hbst with ⟨hl, hr, hbl, hbr⟩; simp only [insert]
      by_cases hkn : k < nk
      · simp only [hkn, ↓reduceIte]
        have hl' : ∀ y, (l.insert k v).keyInTree y = true → y < nk := by
          intro y hy; rw [insert_keyInTree, Bool.or_eq_true, beq_iff_eq] at hy
          exact hy.elim (fun h => h ▸ hkn) (hl y)
        rw [balance_lookup hl' hr (insert_isBST hbl k v) hbr]
        simp only [mkNode, lookup]
        by_cases hxn : x < nk
        · simp [hxn, ihl hbl]
        · have hne : x ≠ k := by omega
          simp [hxn, hne]
      · by_cases hnk : nk < k
        · simp only [hkn, hnk, ↓reduceIte]
          have hr' : ∀ y, (r.insert k v).keyInTree y = true → nk < y := by
            intro y hy; rw [insert_keyInTree, Bool.or_eq_true, beq_iff_eq] at hy
            exact hy.elim (fun h => h ▸ hnk) (hr y)
          rw [balance_lookup hl hr' hbl (insert_isBST hbr k v)]
          simp only [mkNode, lookup]
          by_cases hxn : x < nk
          · have hne : x ≠ k := by omega
            simp [hxn, hne]
          · by_cases hnx : nk < x
            · simp [hxn, hnx, ihr hbr]
            · have hne : x ≠ k := by omega
              simp [hxn, hnx, hne]
        · have heq : k = nk := by omega
          subst heq; simp only [hkn, ↓reduceIte, mkNode, lookup]
          by_cases hxk : x < k
          · have hne : x ≠ k := by omega
            simp [hxk, hne]
          · by_cases hkx : k < x
            · have hne : x ≠ k := by omega
              simp [hxk, hkx, hne]
            · have : x = k := by omega
              subst this; simp
/-- Core Missing-Key Soundness Theorem for Zed's `S1MapNode` AVL tree:
    Looking up any key not present in a valid BST ALWAYS returns `.notFound`,
    whose `S1Word` encoding is strictly distinct from any hit (including `mkHit 0`). -/
theorem missing_key_returns_notFound {t : MapTree} (hbst : t.IsBST) {k : Int}
    (hmiss : t.keyInTree k = false) (nfTag : Nat) (hPos : 0 < nfTag) :
    t.lookup k = .notFound ∧ encodeRes nfTag (t.lookup k) = mkNotFound nfTag ∧
    encodeRes nfTag (t.lookup k) ≠ mkHit 0 := by
  have hnf : t.lookup k = .notFound := by
    rw [MapTree.lookup_eq_lookupSpec hbst, (MapTree.lookupSpec_eq_notFound_iff t k).mpr hmiss]
  exact ⟨hnf, by rw [hnf]; rfl, by rw [hnf]; exact notFound_ne_any_hit nfTag hPos 0⟩
/-! ### Part 5: Constructive Negative Controls & Axiom Audit -/
/-- Negative control: a misordered tree (violating `IsBST`) fails to find a present key. -/
theorem neg_misordered_tree_misses_present_key :
    let bad := MapTree.mkNode 5 100 (MapTree.mkNode 10 200 .empty .empty) .empty
    ¬ bad.IsBST ∧ bad.keyInTree 10 = true ∧ bad.lookup 10 = .notFound := by
  refine ⟨fun h => by have := h.1 10 (by decide); omega, by decide, by decide⟩
/-- Negative control: `nfTag = 0` collides `#notFound` with `mkHit 0`. -/
theorem neg_zero_nfTag_collides_with_zero_hit :
    encodeRes 0 .notFound = mkHit 0 := rfl
/--
info: 'ZedVerify.W101MapRobinHoodLookup.missing_key_returns_notFound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms missing_key_returns_notFound
/--
info: 'ZedVerify.W101MapRobinHoodLookup.MapTree.insert_lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MapTree.insert_lookup
/--
info: 'ZedVerify.W101MapRobinHoodLookup.MapTree.insert_metaOk' depends on axioms: [propext]
-/
#guard_msgs in #print axioms MapTree.insert_metaOk
end ZedVerify.W101MapRobinHoodLookup
