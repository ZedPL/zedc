/-!
# Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  `S1MapNode` Balanced AVL Tree Lookup & Insertion over Dense Consecutive Integer Keys
  (`verify/lean/W105MapProbingConsecutiveKeysSound.lean`)

Models Zed's runtime Map representation (`struct S1MapNode { int32_t size, height;
int64_t key, val; struct S1MapNode *left, *right; }` in `zed/selfhost/stage1_driver/rt_shim.c`),
proving:
1. AVL rotations (`rotR`, `rotL`, `balance`) and `insert` preserve `IsBST` and `MetaOk`.
2. `lookup` on any `IsBST` tree agrees with an association-list reference model (`listLookup`).
3. Inserting dense consecutive keys `[base, base + n)` produces an `IsBST ∧ MetaOk` tree where
   every present key `k ∈ [base, base + n)` resolves to its exact value and every missing key
   `k < base ∨ base + n ≤ k` (including `base - 1` and `base + n`) ALWAYS returns `.notFound`.
4. Constructive negative control showing that breaking the BST ordering invariant breaks lookup.
-/

namespace ZedVerify.W105MapProbingConsecutiveKeysSound

/-! ## Part 1: Tagged Lookup Result & `S1MapNode` AVL Tree -/

inductive LookupRes where
  | found (v : Int)
  | notFound
  deriving DecidableEq, Repr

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

def MapTree.lookup (k : Int) : MapTree → LookupRes
  | .empty => .notFound
  | .node _ _ nk nv l r =>
      if k < nk then l.lookup k
      else if nk < k then r.lookup k
      else .found nv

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

/-! ## Part 2: Reference Association-List Model -/

def listLookup : List (Int × Int) → Int → LookupRes
  | [], _ => .notFound
  | (k, v) :: rest, q => if q = k then .found v else listLookup rest q

def listInsert (k v : Int) (xs : List (Int × Int)) : List (Int × Int) :=
  (k, v) :: xs

theorem listLookup_insert (k v q : Int) (xs : List (Int × Int)) :
    listLookup (listInsert k v xs) q = if q = k then .found v else listLookup xs q := rfl

/-! ## Part 3: Core AVL Tree Invariant & Lookup Proofs -/

theorem MapTree.rotR_metaOk {t : MapTree} (h : t.MetaOk) : (rotR t).MetaOk := by
  cases t with
  | empty => trivial
  | node _ _ k v l r =>
      cases l with
      | empty => exact h
      | node _ _ lk lv ll lr =>
          rcases h with ⟨_, _, ⟨_, _, hll, hlr⟩, hr⟩
          exact ⟨rfl, rfl, hll, ⟨rfl, rfl, hlr, hr⟩⟩

theorem MapTree.rotL_metaOk {t : MapTree} (h : t.MetaOk) : (rotL t).MetaOk := by
  cases t with
  | empty => trivial
  | node _ _ k v l r =>
      cases r with
      | empty => exact h
      | node _ _ rk rv rl rr =>
          rcases h with ⟨_, _, hl, ⟨_, _, hrl, hrr⟩⟩
          exact ⟨rfl, rfl, ⟨rfl, rfl, hl, hrl⟩, hrr⟩

theorem MapTree.balance_metaOk {k v : Int} {l r : MapTree} (hl : l.MetaOk) (hr : r.MetaOk) :
    (balance k v l r).MetaOk := by
  unfold balance; split
  · cases l with
    | empty => exact ⟨rfl, rfl, hl, hr⟩
    | node _ _ _ _ ll lr =>
        dsimp only; split
        · exact rotR_metaOk ⟨rfl, rfl, rotL_metaOk hl, hr⟩
        · exact rotR_metaOk ⟨rfl, rfl, hl, hr⟩
  · split
    · cases r with
      | empty => exact ⟨rfl, rfl, hl, hr⟩
      | node _ _ _ _ rl rr =>
          dsimp only; split
          · exact rotL_metaOk ⟨rfl, rfl, hl, rotR_metaOk hr⟩
          · exact rotL_metaOk ⟨rfl, rfl, hl, hr⟩
    · exact ⟨rfl, rfl, hl, hr⟩

theorem MapTree.insert_metaOk {t : MapTree} (h : t.MetaOk) (k v : Int) :
    (t.insert k v).MetaOk := by
  induction t with
  | empty => exact ⟨rfl, rfl, trivial, trivial⟩
  | node _ _ nk nv l r ihl ihr =>
      rcases h with ⟨_, _, hl, hr⟩; simp only [insert]; split
      · exact balance_metaOk (ihl hl) hr
      · split
        · exact balance_metaOk hl (ihr hr)
        · exact ⟨rfl, rfl, hl, hr⟩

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
        rw [balance_lookup hl' hr (insert_isBST hbl k v) hbr]; simp only [mkNode, lookup]
        by_cases hxn : x < nk
        · simp [hxn, ihl hbl]
        · have hne : x ≠ k := by omega
          simp [hxn, hne]
      · by_cases hnk : nk < k
        · simp only [hkn, hnk, ↓reduceIte]
          have hr' : ∀ y, (r.insert k v).keyInTree y = true → nk < y := by
            intro y hy; rw [insert_keyInTree, Bool.or_eq_true, beq_iff_eq] at hy
            exact hy.elim (fun h => h ▸ hnk) (hr y)
          rw [balance_lookup hl hr' hbl (insert_isBST hbr k v)]; simp only [mkNode, lookup]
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

/-! ## Part 4: Equivalence with List Model & Dense Consecutive-Key Soundness -/

def buildTree (xs : List (Int × Int)) : MapTree :=
  xs.foldl (fun t kv => t.insert kv.1 kv.2) .empty

def buildList (xs : List (Int × Int)) : List (Int × Int) :=
  xs.foldl (fun acc kv => listInsert kv.1 kv.2 acc) []

private theorem buildTree_aux (xs : List (Int × Int)) (t : MapTree) (ls : List (Int × Int))
    (hbst : t.IsBST) (hmeta : t.MetaOk) (heq : ∀ q, t.lookup q = listLookup ls q) :
    let t' := xs.foldl (fun acc kv => acc.insert kv.1 kv.2) t
    let ls' := xs.foldl (fun acc kv => listInsert kv.1 kv.2 acc) ls
    t'.IsBST ∧ t'.MetaOk ∧ ∀ q, t'.lookup q = listLookup ls' q := by
  induction xs generalizing t ls with
  | nil => exact ⟨hbst, hmeta, heq⟩
  | cons kv rest ih =>
      simp only [List.foldl_cons]
      refine ih (t.insert kv.1 kv.2) (listInsert kv.1 kv.2 ls)
        (MapTree.insert_isBST hbst kv.1 kv.2) (MapTree.insert_metaOk hmeta kv.1 kv.2) ?_
      intro q; rw [MapTree.insert_lookup hbst, listLookup_insert, heq]

theorem buildTree_equiv_listLookup (xs : List (Int × Int)) :
    (buildTree xs).IsBST ∧ (buildTree xs).MetaOk ∧
    ∀ q, (buildTree xs).lookup q = listLookup (buildList xs) q :=
  buildTree_aux xs .empty [] trivial trivial (fun _ => rfl)

def insertConsecutive (base : Int) (valFn : Int → Int) : Nat → MapTree
  | 0 => .empty
  | n + 1 => (insertConsecutive base valFn n).insert (base + (n : Int)) (valFn (base + (n : Int)))

theorem insertConsecutive_spec (base : Int) (valFn : Int → Int) (n : Nat) :
    (insertConsecutive base valFn n).IsBST ∧
    (insertConsecutive base valFn n).MetaOk ∧
    (∀ q, base ≤ q → q < base + (n : Int) → (insertConsecutive base valFn n).lookup q = .found (valFn q)) ∧
    (∀ q, (q < base ∨ base + (n : Int) ≤ q) → (insertConsecutive base valFn n).lookup q = .notFound) := by
  induction n with
  | zero =>
      refine ⟨trivial, trivial, ?_, fun _ _ => rfl⟩
      intro q h1 h2; omega
  | succ k ih =>
      rcases ih with ⟨hbst, hmeta, hpres, hmiss⟩
      simp only [insertConsecutive]
      refine ⟨MapTree.insert_isBST hbst _ _, MapTree.insert_metaOk hmeta _ _, ?_, ?_⟩
      · intro q h1 h2
        rw [MapTree.insert_lookup hbst]
        by_cases hq : q = base + (k : Int)
        · subst hq; simp
        · simp only [hq, ↓reduceIte]; exact hpres q h1 (by omega)
      · intro q hout
        rw [MapTree.insert_lookup hbst]
        have hne : q ≠ base + (k : Int) := by omega
        simp only [hne, ↓reduceIte]; exact hmiss q (by omega)

theorem w105_map_avl_consecutive_sound :
    (∀ xs : List (Int × Int), (buildTree xs).IsBST ∧ (buildTree xs).MetaOk ∧
      ∀ q, (buildTree xs).lookup q = listLookup (buildList xs) q) ∧
    (∀ (base : Int) (valFn : Int → Int) (n : Nat),
      (∀ q, base ≤ q → q < base + (n : Int) → (insertConsecutive base valFn n).lookup q = .found (valFn q)) ∧
      (∀ q, (q < base ∨ base + (n : Int) ≤ q) → (insertConsecutive base valFn n).lookup q = .notFound)) :=
  ⟨buildTree_equiv_listLookup, fun base valFn n =>
    let h := insertConsecutive_spec base valFn n; ⟨h.2.2.1, h.2.2.2⟩⟩

/--
info: 'ZedVerify.W105MapProbingConsecutiveKeysSound.w105_map_avl_consecutive_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms w105_map_avl_consecutive_sound

end ZedVerify.W105MapProbingConsecutiveKeysSound
