/-!
# Perceus RC Persistent AVL `Set(int)` ↔ Dense 64-Bit Word Bitset Liveness Isomorphism
Standalone zero-trust Lean 4.36.0 formalization (`lean --trust=0 -DwarningAsError=true`,
zero `import`, zero `sorry`, zero `axiom`, zero `admit`, zero `native_decide`, zero `unsafe`,
zero `partial`) modeling `zed/selfhost/stage1_driver/rc_bitset.zed` and `rc_pass_live.zed`.
Proves: (1) persistent AVL `Set(Nat)` rotations/BST soundness; (2) 64-bit `WordBitset W`
hardware bit-test equivalence, `(a ||| b) ^^^ b = a &&& ~~~b`, and extensionality;
(3) exact `SetIso` homomorphism over `[0, W * 64)`; (4) `IR_BR_IF` edge-drop (`a & ~b`)
isomorphism, zero-UAF disjointness, and zero-leak partition; (5) in-place backward last-use
tracking isomorphism and dataflow monotonicity; (6) 3 constructive negative controls.
-/

namespace W106RcBitset

/-! ## Section 1: Persistent AVL `Set(Nat)` with Rotations & BST Invariant -/
inductive AvlSet where
  | empty : AvlSet
  | node (h : Nat) (k : Nat) (l r : AvlSet) : AvlSet
  deriving Repr, DecidableEq
def AvlSet.height : AvlSet → Nat | .empty => 0 | .node h _ _ _ => h
def AvlSet.mkNode (k : Nat) (l r : AvlSet) : AvlSet := .node (max l.height r.height + 1) k l r
def AvlSet.memSpec (x : Nat) : AvlSet → Bool
  | .empty => false | .node _ k l r => (x == k) || l.memSpec x || r.memSpec x
def AvlSet.IsBST : AvlSet → Prop
  | .empty => True
  | .node _ k l r =>
      (∀ x, l.memSpec x = true → x < k) ∧ (∀ x, r.memSpec x = true → k < x) ∧ l.IsBST ∧ r.IsBST
def AvlSet.mem (x : Nat) : AvlSet → Bool
  | .empty => false
  | .node _ k l r => if x < k then l.mem x else if k < x then r.mem x else true
theorem AvlSet.mem_eq_memSpec {s : AvlSet} (hbst : s.IsBST) (x : Nat) :
    s.mem x = s.memSpec x := by
  induction s with
  | empty => rfl
  | node _ k l r ihl ihr =>
      rcases hbst with ⟨hl, hr, hbl, hbr⟩; simp only [mem, memSpec]; split
      · rename_i hlt
        have hnr : r.memSpec x = false := by
          cases h : r.memSpec x with | false => rfl | true => have := hr x h; omega
        rw [ihl hbl, beq_false_of_ne (by omega : x ≠ k), hnr]; simp
      · split
        · rename_i _ hgt
          have hnl : l.memSpec x = false := by
            cases h : l.memSpec x with | false => rfl | true => have := hl x h; omega
          rw [ihr hbr, beq_false_of_ne (by omega : x ≠ k), hnl]; simp
        · rename_i hge hle; have heq : x = k := by omega
          subst heq; simp
def AvlSet.rotR : AvlSet → AvlSet
  | .node _ k (.node _ lk ll lr) r => mkNode lk ll (mkNode k lr r) | t => t
def AvlSet.rotL : AvlSet → AvlSet
  | .node _ k l (.node _ rk rl rr) => mkNode rk (mkNode k l rl) rr | t => t
def AvlSet.balance (k : Nat) (l r : AvlSet) : AvlSet :=
  if l.height > r.height + 1 then
    match l with
    | .node _ _ ll lr =>
        if lr.height > ll.height then rotR (mkNode k (rotL l) r) else rotR (mkNode k l r)
    | .empty => mkNode k l r
  else if r.height > l.height + 1 then
    match r with
    | .node _ _ rl rr =>
        if rl.height > rr.height then rotL (mkNode k l (rotR r)) else rotL (mkNode k l r)
    | .empty => mkNode k l r
  else mkNode k l r
theorem AvlSet.rotR_memSpec (t : AvlSet) (x : Nat) : (rotR t).memSpec x = t.memSpec x := by
  cases t with | empty => rfl | node _ k l r => cases l with | empty => rfl | node _ lk ll lr =>
    simp only [rotR, mkNode, memSpec]
    cases (x == lk) <;> cases (x == k) <;> cases ll.memSpec x <;>
      cases lr.memSpec x <;> cases r.memSpec x <;> rfl
theorem AvlSet.rotL_memSpec (t : AvlSet) (x : Nat) : (rotL t).memSpec x = t.memSpec x := by
  cases t with | empty => rfl | node _ k l r => cases r with | empty => rfl | node _ rk rl rr =>
    simp only [rotL, mkNode, memSpec]
    cases (x == rk) <;> cases (x == k) <;> cases l.memSpec x <;>
      cases rl.memSpec x <;> cases rr.memSpec x <;> rfl
theorem AvlSet.rotR_isBST {t : AvlSet} (h : t.IsBST) : (rotR t).IsBST := by
  cases t with | empty => trivial | node _ k l r => cases l with | empty => exact h | node _ lk ll lr =>
    rcases h with ⟨hl, hr, ⟨hll, hlr, hbll, hblr⟩, hbr⟩
    have hlk : lk < k := hl lk (by simp [memSpec])
    refine ⟨hll, ?_, hbll, ⟨fun x hx => hl x (by simp [memSpec, hx]), hr, hblr, hbr⟩⟩
    intro x hx; simp only [mkNode, memSpec, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with (rfl | hlrx) | hrx
    · exact hlk
    · exact hlr x hlrx
    · have := hr x hrx; omega
theorem AvlSet.rotL_isBST {t : AvlSet} (h : t.IsBST) : (rotL t).IsBST := by
  cases t with | empty => trivial | node _ k l r => cases r with | empty => exact h | node _ rk rl rr =>
    rcases h with ⟨hl, hr, hbl, ⟨hrl, hrr, hbrl, hbrr⟩⟩
    have hk : k < rk := hr rk (by simp [memSpec])
    refine ⟨?_, hrr, ⟨hl, fun x hx => hr x (by simp [memSpec, hx]), hbl, hbrl⟩, hbrr⟩
    intro x hx; simp only [mkNode, memSpec, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with (rfl | hlx) | hrlx
    · exact hk
    · have := hl x hlx; omega
    · exact hrl x hrlx
theorem AvlSet.balance_memSpec (k : Nat) (l r : AvlSet) (x : Nat) :
    (balance k l r).memSpec x = ((x == k) || l.memSpec x || r.memSpec x) := by
  unfold balance; split
  · cases l with
    | empty => rfl
    | node _ _ ll lr =>
        dsimp only; split
        · rw [rotR_memSpec]; simp only [mkNode, memSpec, rotL_memSpec]
        · rw [rotR_memSpec]; rfl
  · split
    · cases r with
      | empty => rfl
      | node _ _ rl rr =>
          dsimp only; split
          · rw [rotL_memSpec]; simp only [mkNode, memSpec, rotR_memSpec]
          · rw [rotL_memSpec]; rfl
    · rfl
theorem AvlSet.balance_isBST {k : Nat} {l r : AvlSet}
    (hl : ∀ x, l.memSpec x = true → x < k) (hr : ∀ x, r.memSpec x = true → k < x)
    (hbl : l.IsBST) (hbr : r.IsBST) : (balance k l r).IsBST := by
  unfold balance; split
  · cases l with
    | empty => exact ⟨hl, hr, hbl, hbr⟩
    | node _ _ ll lr =>
        dsimp only; split
        · exact rotR_isBST ⟨fun x hx => hl x (by rwa [rotL_memSpec] at hx), hr, rotL_isBST hbl, hbr⟩
        · exact rotR_isBST ⟨hl, hr, hbl, hbr⟩
  · split
    · cases r with
      | empty => exact ⟨hl, hr, hbl, hbr⟩
      | node _ _ rl rr =>
          dsimp only; split
          · exact rotL_isBST ⟨hl, fun x hx => hr x (by rwa [rotR_memSpec] at hx), hbl, rotR_isBST hbr⟩
          · exact rotL_isBST ⟨hl, hr, hbl, hbr⟩
    · exact ⟨hl, hr, hbl, hbr⟩
def AvlSet.insert (s : AvlSet) (x : Nat) : AvlSet :=
  match s with
  | .empty => mkNode x .empty .empty
  | .node _ k l r =>
      if x < k then balance k (l.insert x) r else if k < x then balance k l (r.insert x) else s
theorem AvlSet.insert_memSpec (s : AvlSet) (x y : Nat) :
    (s.insert x).memSpec y = ((y == x) || s.memSpec y) := by
  induction s with
  | empty => simp [insert, mkNode, memSpec]
  | node _ k l r ihl ihr =>
      simp only [insert]; split
      · rw [balance_memSpec, ihl]; simp only [memSpec]
        cases (y == x) <;> cases (y == k) <;> cases l.memSpec y <;> cases r.memSpec y <;> rfl
      · split
        · rw [balance_memSpec, ihr]; simp only [memSpec]
          cases (y == x) <;> cases (y == k) <;> cases l.memSpec y <;> cases r.memSpec y <;> rfl
        · rename_i hge hle; have hxk : x = k := by omega
          subst hxk; simp only [memSpec]
          cases (y == x) <;> cases l.memSpec y <;> cases r.memSpec y <;> rfl
theorem AvlSet.insert_isBST {s : AvlSet} (hbst : s.IsBST) (x : Nat) : (s.insert x).IsBST := by
  induction s with
  | empty => exact ⟨by simp [memSpec], by simp [memSpec], trivial, trivial⟩
  | node _ k l r ihl ihr =>
      rcases hbst with ⟨hl, hr, hbl, hbr⟩; simp only [insert]; split
      · rename_i hlt; refine balance_isBST ?_ hr (ihl hbl) hbr
        intro y hy; rw [insert_memSpec, Bool.or_eq_true, beq_iff_eq] at hy
        exact hy.elim (fun h => h ▸ hlt) (hl y)
      · split
        · rename_i _ hgt; refine balance_isBST hl ?_ hbl (ihr hbr)
          intro y hy; rw [insert_memSpec, Bool.or_eq_true, beq_iff_eq] at hy
          exact hy.elim (fun h => h ▸ hgt) (hr y)
        · exact ⟨hl, hr, hbl, hbr⟩
def AvlSet.fold {α : Type} (f : α → Nat → α) (acc : α) : AvlSet → α
  | .empty => acc | .node _ k l r => r.fold f (f (l.fold f acc) k)
def AvlSet.remove (s : AvlSet) (x : Nat) : AvlSet :=
  s.fold (fun acc k => if !(k == x) then acc.insert k else acc) .empty
def AvlSet.union (a b : AvlSet) : AvlSet :=
  b.fold (fun acc k => if true then acc.insert k else acc) a
def AvlSet.diff (a b : AvlSet) : AvlSet :=
  a.fold (fun acc k => if !b.mem k then acc.insert k else acc) .empty
private theorem AvlSet.fold_filter_memSpec (p : Nat → Bool) (s acc : AvlSet) (y : Nat) :
    (s.fold (fun a k => if p k then a.insert k else a) acc).memSpec y =
      (acc.memSpec y || (s.memSpec y && p y)) := by
  induction s generalizing acc with
  | empty => simp [fold, memSpec]
  | node _ k l r ihl ihr =>
      simp only [fold, ihr, memSpec]
      cases hpk : p k
      · simp only [Bool.false_eq_true, ↓reduceIte, ihl]
        by_cases hyk : y = k
        · subst hyk; simp [hpk]
        · rw [beq_false_of_ne hyk]
          cases acc.memSpec y <;> cases l.memSpec y <;> cases r.memSpec y <;> cases p y <;> rfl
      · simp only [↓reduceIte, insert_memSpec, ihl]
        by_cases hyk : y = k
        · subst hyk; simp [hpk]
        · rw [beq_false_of_ne hyk]
          cases acc.memSpec y <;> cases l.memSpec y <;> cases r.memSpec y <;> cases p y <;> rfl
private theorem AvlSet.fold_filter_isBST (p : Nat → Bool) (s acc : AvlSet)
    (hacc : acc.IsBST) : (s.fold (fun a k => if p k then a.insert k else a) acc).IsBST := by
  induction s generalizing acc with
  | empty => exact hacc
  | node _ k l r ihl ihr =>
      simp only [fold]; apply ihr; split
      · exact insert_isBST (ihl acc hacc) k
      · exact ihl acc hacc
theorem AvlSet.remove_isBST (s : AvlSet) (x : Nat) : (s.remove x).IsBST :=
  fold_filter_isBST (fun k => !(k == x)) s .empty trivial
theorem AvlSet.remove_memSpec (s : AvlSet) (x y : Nat) :
    (s.remove x).memSpec y = (s.memSpec y && !(y == x)) := by
  simpa [remove, memSpec] using fold_filter_memSpec (fun k => !(k == x)) s .empty y
theorem AvlSet.union_isBST {a : AvlSet} (ha : a.IsBST) (b : AvlSet) : (a.union b).IsBST :=
  fold_filter_isBST (fun _ => true) b a ha
theorem AvlSet.union_memSpec (a b : AvlSet) (y : Nat) :
    (a.union b).memSpec y = (a.memSpec y || b.memSpec y) := by
  simpa [union] using fold_filter_memSpec (fun _ => true) b a y
theorem AvlSet.diff_isBST (a b : AvlSet) : (a.diff b).IsBST :=
  fold_filter_isBST (fun k => !b.mem k) a .empty trivial
theorem AvlSet.diff_memSpec (a b : AvlSet) (y : Nat) :
    (a.diff b).memSpec y = (a.memSpec y && !b.mem y) := by
  simpa [diff, memSpec] using fold_filter_memSpec (fun k => !b.mem k) a .empty y

/-! ## Section 2: Dense 64-Bit Word Bitset & Exact Set-Theoretic Isomorphism -/
structure WordBitset (W : Nat) where words : Fin W → UInt64
theorem WordBitset.ext {W : Nat} {a b : WordBitset W}
    (h : ∀ w : Fin W, a.words w = b.words w) : a = b := by
  cases a; cases b; congr; funext w; exact h w
def bsEmpty (W : Nat) : WordBitset W := ⟨fun _ => 0⟩
def wordBitTest (w : UInt64) (bit : Nat) : Bool := ((w >>> UInt64.ofNat bit) &&& 1) == 1
def bsTest {W : Nat} (bs : WordBitset W) (v : Nat) : Bool :=
  if h : v / 64 < W then wordBitTest (bs.words ⟨v / 64, h⟩) (v % 64) else false
def bsSet {W : Nat} (bs : WordBitset W) (v : Nat) : WordBitset W :=
  ⟨fun w => if w.val = v / 64 then bs.words w ||| ((1 : UInt64) <<< UInt64.ofNat (v % 64))
    else bs.words w⟩
def bsClear {W : Nat} (bs : WordBitset W) (v : Nat) : WordBitset W :=
  ⟨fun w => if w.val = v / 64 then
      let m := (1 : UInt64) <<< UInt64.ofNat (v % 64); (bs.words w ||| m) ^^^ m
    else bs.words w⟩
def bsOr {W : Nat} (a b : WordBitset W) : WordBitset W := ⟨fun w => a.words w ||| b.words w⟩
def bsAndNot {W : Nat} (a b : WordBitset W) : WordBitset W := ⟨fun w => a.words w &&& ~~~(b.words w)⟩
/-- `rc_bitset.zed` non-negative word difference `(a | b) ^ b` equals `a & ~b`. -/
theorem uint64_xor_or_eq_and_not (a b : UInt64) : (a ||| b) ^^^ b = a &&& ~~~b := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
    BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl
/-- Hardware shift-and-mask bit test equals `BitVec.getLsbD` for all `bit < 64`. -/
theorem wordBitTest_eq_getLsbD (w : UInt64) (bit : Nat) (hb : bit < 64) :
    wordBitTest w bit = w.toBitVec.getLsbD bit := by
  unfold wordBitTest
  have hbit0 : ((w >>> UInt64.ofNat bit) &&& 1).toBitVec.getLsbD 0 = w.toBitVec.getLsbD bit := by
    simp [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, Nat.mod_eq_of_lt hb]
  cases hget : w.toBitVec.getLsbD bit with
  | true =>
      have heq : (w >>> UInt64.ofNat bit) &&& 1 = 1 := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
        cases j with
        | zero => rw [hbit0, hget]; rfl
        | succ k => simp [UInt64.toBitVec_and, BitVec.getLsbD_and]
      simp [heq]
  | false =>
      have hne : (w >>> UInt64.ofNat bit) &&& 1 ≠ 1 := fun heq => by
        have h0 := congrArg (fun u : UInt64 => u.toBitVec.getLsbD 0) heq
        rw [hbit0, hget] at h0; exact Bool.false_ne_true h0
      simp [beq_false_of_ne hne]
theorem bsTest_eq_getLsbD {W : Nat} (bs : WordBitset W) (v : Nat) :
    bsTest bs v =
      if h : v / 64 < W then (bs.words ⟨v / 64, h⟩).toBitVec.getLsbD (v % 64) else false := by
  unfold bsTest; split
  · exact wordBitTest_eq_getLsbD _ (v % 64) (Nat.mod_lt v (by decide))
  · rfl
private theorem shl_one_getLsbD {b i : Nat} (hb : b < 64) (hi : i < 64) :
    (((1 : UInt64) <<< UInt64.ofNat b).toBitVec.getLsbD i) = (i == b) := by
  by_cases h : i = b
  · subst h; simp [UInt64.toBitVec_shiftLeft, Nat.mod_eq_of_lt hb, hi]
  · simp [UInt64.toBitVec_shiftLeft, Nat.mod_eq_of_lt hb, hi, beq_false_of_ne h]; omega
private theorem mod64_beq_eq {x y : Nat} (hw : y / 64 = x / 64) : (y % 64 == x % 64) = (y == x) := by
  by_cases h : y = x
  · subst h; simp
  · simp [beq_false_of_ne h, beq_false_of_ne (by omega : y % 64 ≠ x % 64)]
theorem bsTest_empty {W : Nat} (v : Nat) : bsTest (bsEmpty W) v = false := by
  rw [bsTest_eq_getLsbD]; split <;> simp [bsEmpty]
theorem bsTest_set {W : Nat} (bs : WordBitset W) (x y : Nat) (hx : x < W * 64) :
    bsTest (bsSet bs x) y = ((y == x) || bsTest bs y) := by
  rw [bsTest_eq_getLsbD, bsTest_eq_getLsbD]
  by_cases hy : y / 64 < W
  · simp only [hy, ↓reduceDIte, bsSet]
    by_cases hw : y / 64 = x / 64
    · simp only [hw, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or,
        shl_one_getLsbD (Nat.mod_lt x (show 0 < 64 by decide)) (Nat.mod_lt y (show 0 < 64 by decide)),
        mod64_beq_eq hw, Bool.or_comm]
    · simp [hw, beq_false_of_ne (by intro h; subst h; exact hw rfl : y ≠ x)]
  · simp [hy, beq_false_of_ne (by intro h; subst h; omega : y ≠ x)]
theorem bsTest_clear {W : Nat} (bs : WordBitset W) (x y : Nat) :
    bsTest (bsClear bs x) y = (bsTest bs y && !(y == x)) := by
  rw [bsTest_eq_getLsbD, bsTest_eq_getLsbD]
  have hy64 : y % 64 < 64 := Nat.mod_lt y (by decide)
  by_cases hy : y / 64 < W
  · simp only [hy, ↓reduceDIte, bsClear]
    by_cases hw : y / 64 = x / 64
    · simp only [hw, ↓reduceIte, uint64_xor_or_eq_and_not, UInt64.toBitVec_and, UInt64.toBitVec_not,
        BitVec.getLsbD_and, BitVec.getLsbD_not, hy64, decide_true, Bool.true_and,
        shl_one_getLsbD (Nat.mod_lt x (show 0 < 64 by decide)) hy64, mod64_beq_eq hw]
    · simp [hw, beq_false_of_ne (by intro h; subst h; exact hw rfl : y ≠ x)]
  · simp [hy]
theorem bsTest_or {W : Nat} (a b : WordBitset W) (v : Nat) :
    bsTest (bsOr a b) v = (bsTest a v || bsTest b v) := by
  rw [bsTest_eq_getLsbD, bsTest_eq_getLsbD, bsTest_eq_getLsbD]
  split <;> simp [bsOr, UInt64.toBitVec_or, BitVec.getLsbD_or]
theorem bsTest_andNot {W : Nat} (a b : WordBitset W) (v : Nat) :
    bsTest (bsAndNot a b) v = (bsTest a v && !bsTest b v) := by
  rw [bsTest_eq_getLsbD, bsTest_eq_getLsbD, bsTest_eq_getLsbD]
  have hv64 : v % 64 < 64 := Nat.mod_lt v (by decide)
  split <;> simp [bsAndNot, UInt64.toBitVec_and, UInt64.toBitVec_not, hv64]
theorem bsExt {W : Nat} {a b : WordBitset W}
    (h : ∀ v, v < W * 64 → bsTest a v = bsTest b v) : a = b := by
  apply WordBitset.ext; intro w; apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have htest := h (w.val * 64 + i) (by omega)
  rw [bsTest_eq_getLsbD, bsTest_eq_getLsbD] at htest
  have hdiv : (w.val * 64 + i) / 64 = w.val := by omega
  have hlt : (w.val * 64 + i) / 64 < W := by omega
  simp only [hlt, ↓reduceDIte, show (w.val * 64 + i) % 64 = i by omega] at htest
  rwa [show (⟨(w.val * 64 + i) / 64, hlt⟩ : Fin W) = w from Fin.ext hdiv] at htest
/-- Exact set-theoretic isomorphism between persistent AVL `Set(Nat)` and `WordBitset W`. -/
def SetIso {W : Nat} (s : AvlSet) (bs : WordBitset W) : Prop :=
  s.IsBST ∧ (∀ v, s.mem v = true → v < W * 64) ∧ (∀ v, s.mem v = bsTest bs v)
private theorem setIso_of_memSpec {W : Nat} {s : AvlSet} {bs : WordBitset W} (hbst : s.IsBST)
    (heq : ∀ v, s.memSpec v = bsTest bs v) : SetIso s bs :=
  ⟨hbst,
   (fun v hv => by
      rw [AvlSet.mem_eq_memSpec hbst, heq v, bsTest_eq_getLsbD] at hv
      split at hv
      · rename_i hdiv; omega
      · cases hv),
   (fun v => by rw [AvlSet.mem_eq_memSpec hbst, heq v])⟩
theorem setIso_empty (W : Nat) : SetIso .empty (bsEmpty W) :=
  setIso_of_memSpec trivial (fun v => by simp [AvlSet.memSpec, bsTest_empty])
theorem setIso_insert {W : Nat} {s : AvlSet} {bs : WordBitset W} {x : Nat}
    (hx : x < W * 64) (hiso : SetIso s bs) : SetIso (s.insert x) (bsSet bs x) :=
  setIso_of_memSpec (AvlSet.insert_isBST hiso.1 x) (fun v => by
    rw [AvlSet.insert_memSpec, ← AvlSet.mem_eq_memSpec hiso.1, hiso.2.2 v, bsTest_set bs x v hx])
theorem setIso_remove {W : Nat} {s : AvlSet} {bs : WordBitset W} (x : Nat)
    (hiso : SetIso s bs) : SetIso (s.remove x) (bsClear bs x) :=
  setIso_of_memSpec (AvlSet.remove_isBST s x) (fun v => by
    rw [AvlSet.remove_memSpec, ← AvlSet.mem_eq_memSpec hiso.1, hiso.2.2 v, bsTest_clear bs x v])
theorem setIso_union {W : Nat} {a b : AvlSet} {bsa bsb : WordBitset W}
    (ha : SetIso a bsa) (hb : SetIso b bsb) : SetIso (a.union b) (bsOr bsa bsb) :=
  setIso_of_memSpec (AvlSet.union_isBST ha.1 b) (fun v => by
    rw [AvlSet.union_memSpec, ← AvlSet.mem_eq_memSpec ha.1, ← AvlSet.mem_eq_memSpec hb.1,
      ha.2.2 v, hb.2.2 v, bsTest_or])
theorem setIso_diff {W : Nat} {a b : AvlSet} {bsa bsb : WordBitset W}
    (ha : SetIso a bsa) (hb : SetIso b bsb) : SetIso (a.diff b) (bsAndNot bsa bsb) :=
  setIso_of_memSpec (AvlSet.diff_isBST a b) (fun v => by
    rw [AvlSet.diff_memSpec, ← AvlSet.mem_eq_memSpec ha.1, ha.2.2 v, hb.2.2 v, bsTest_andNot])

/-! ## Section 3: Perceus `BR_IF` Edge Drops (`a & ~b`) Isomorphism & Ownership Safety -/
def avlEdgeDrops (li1 li2 : AvlSet) : AvlSet × AvlSet × AvlSet :=
  (li1.union li2, li2.diff li1, li1.diff li2)
def bsEdgeDrops {W : Nat} (li1 li2 : WordBitset W) :
    WordBitset W × WordBitset W × WordBitset W :=
  (bsOr li1 li2, bsAndNot li2 li1, bsAndNot li1 li2)
theorem edgeDrops_iso {W : Nat} {a1 a2 : AvlSet} {b1 b2 : WordBitset W}
    (h1 : SetIso a1 b1) (h2 : SetIso a2 b2) :
    SetIso (avlEdgeDrops a1 a2).1 (bsEdgeDrops b1 b2).1 ∧
    SetIso (avlEdgeDrops a1 a2).2.1 (bsEdgeDrops b1 b2).2.1 ∧
    SetIso (avlEdgeDrops a1 a2).2.2 (bsEdgeDrops b1 b2).2.2 :=
  ⟨setIso_union h1 h2, setIso_diff h2 h1, setIso_diff h1 h2⟩
theorem edgeDrops_disjoint_live {W : Nat} (b1 b2 : WordBitset W) (v : Nat) :
    let (_, d1, d2) := bsEdgeDrops b1 b2
    (bsTest d1 v = true → bsTest b1 v = false) ∧ (bsTest d2 v = true → bsTest b2 v = false) ∧
    (bsTest d1 v = true → bsTest d2 v = false) := by
  simp only [bsEdgeDrops, bsTest_andNot]; cases bsTest b1 v <;> cases bsTest b2 v <;> simp
theorem edgeDrops_partition {W : Nat} (b1 b2 : WordBitset W) (v : Nat) :
    let (lu, d1, d2) := bsEdgeDrops b1 b2
    (bsTest lu v = (bsTest b1 v || bsTest d1 v)) ∧ (bsTest lu v = (bsTest b2 v || bsTest d2 v)) := by
  simp only [bsEdgeDrops, bsTest_or, bsTest_andNot]
  constructor <;> cases bsTest b1 v <;> cases bsTest b2 v <;> rfl

/-! ## Section 4: In-Place Backward Last-Use Tracking & Perceus Dup/Drop Isomorphism -/
structure RcInst where
  defVreg : Option Nat
  uses : List Nat
  deriving Repr, DecidableEq
def RcInst.InBounds (W : Nat) (inst : RcInst) : Prop :=
  (∀ d, inst.defVreg = some d → d < W * 64) ∧ (∀ u ∈ inst.uses, u < W * 64)
def markLastUses (isLive : Nat → Bool) (uses : List Nat) : List (Nat × Bool) :=
  uses.map (fun u => (u, !isLive u))
def avlStepBackward (inst : RcInst) (liveAfter : AvlSet) : AvlSet × List (Nat × Bool) :=
  let afterKill := match inst.defVreg with | some d => liveAfter.remove d | none => liveAfter
  (inst.uses.foldl AvlSet.insert afterKill, markLastUses (fun u => liveAfter.mem u) inst.uses)
def bsStepBackward {W : Nat} (inst : RcInst) (liveAfter : WordBitset W) :
    WordBitset W × List (Nat × Bool) :=
  let afterKill := match inst.defVreg with | some d => bsClear liveAfter d | none => liveAfter
  (inst.uses.foldl bsSet afterKill, markLastUses (bsTest liveAfter) inst.uses)
private theorem setIso_foldl_insert {W : Nat} (us : List Nat) (s : AvlSet) (bs : WordBitset W)
    (hb : ∀ u ∈ us, u < W * 64) (hiso : SetIso s bs) :
    SetIso (us.foldl AvlSet.insert s) (us.foldl bsSet bs) := by
  induction us generalizing s bs with
  | nil => exact hiso
  | cons u rest ih =>
      simp only [List.foldl_cons]
      exact ih (s.insert u) (bsSet bs u) (fun v hv => hb v (List.mem_cons_of_mem u hv))
        (setIso_insert (hb u (List.mem_cons_self ..)) hiso)
theorem stepBackward_iso {W : Nat} {inst : RcInst} {s : AvlSet} {bs : WordBitset W}
    (hb : inst.InBounds W) (hiso : SetIso s bs) :
    SetIso (avlStepBackward inst s).1 (bsStepBackward inst bs).1 ∧
    (avlStepBackward inst s).2 = (bsStepBackward inst bs).2 := by
  have hflags : markLastUses (fun u => s.mem u) inst.uses = markLastUses (bsTest bs) inst.uses := by
    unfold markLastUses; congr 1; funext u; exact congrArg (fun b => (u, !b)) (hiso.2.2 u)
  have hkill : SetIso
      (match inst.defVreg with | some d => s.remove d | none => s)
      (match inst.defVreg with | some d => bsClear bs d | none => bs) := by
    cases inst.defVreg with | none => exact hiso | some d => exact setIso_remove d hiso
  exact ⟨setIso_foldl_insert inst.uses _ _ hb.2 hkill, hflags⟩
def avlBackwardBlock (revInsts : List RcInst) (liveOut : AvlSet) :
    AvlSet × List (List (Nat × Bool)) :=
  revInsts.foldl (fun (c, a) i => let r := avlStepBackward i c; (r.1, r.2 :: a)) (liveOut, [])
def bsBackwardBlock {W : Nat} (revInsts : List RcInst) (liveOut : WordBitset W) :
    WordBitset W × List (List (Nat × Bool)) :=
  revInsts.foldl (fun (c, a) i => let r := bsStepBackward i c; (r.1, r.2 :: a)) (liveOut, [])
private theorem backwardBlock_iso_aux {W : Nat} (revInsts : List RcInst)
    (s : AvlSet) (bs : WordBitset W) (acc : List (List (Nat × Bool)))
    (hb : ∀ inst ∈ revInsts, inst.InBounds W) (hiso : SetIso s bs) :
    let r1 := revInsts.foldl (fun (c, a) i => let r := avlStepBackward i c; (r.1, r.2 :: a)) (s, acc)
    let r2 := revInsts.foldl (fun (c, a) i => let r := bsStepBackward i c; (r.1, r.2 :: a)) (bs, acc)
    SetIso r1.1 r2.1 ∧ r1.2 = r2.2 := by
  induction revInsts generalizing s bs acc with
  | nil => exact ⟨hiso, rfl⟩
  | cons inst rest ih =>
      simp only [List.foldl_cons]
      rcases stepBackward_iso (hb inst (List.mem_cons_self ..)) hiso with ⟨hiso', hfl⟩
      rw [hfl]; exact ih _ _ _ (fun x hx => hb x (List.mem_cons_of_mem inst hx)) hiso'
theorem backwardBlock_iso {W : Nat} {revInsts : List RcInst} {s : AvlSet} {bs : WordBitset W}
    (hb : ∀ inst ∈ revInsts, inst.InBounds W) (hiso : SetIso s bs) :
    SetIso (avlBackwardBlock revInsts s).1 (bsBackwardBlock revInsts bs).1 ∧
    (avlBackwardBlock revInsts s).2 = (bsBackwardBlock revInsts bs).2 :=
  backwardBlock_iso_aux revInsts s bs [] hb hiso
def bsSubset {W : Nat} (a b : WordBitset W) : Prop := ∀ v, bsTest a v = true → bsTest b v = true
theorem bsTransfer_monotone {W : Nat} (useSet defSet out1 out2 : WordBitset W)
    (hsub : bsSubset out1 out2) :
    bsSubset (bsOr useSet (bsAndNot out1 defSet)) (bsOr useSet (bsAndNot out2 defSet)) := by
  intro v hv; simp only [bsTest_or, bsTest_andNot, Bool.or_eq_true, Bool.and_eq_true] at hv ⊢
  exact hv.elim Or.inl (fun ⟨ho, hd⟩ => Or.inr ⟨hsub v ho, hd⟩)

/-! ## Section 5: Constructive Negative Controls (Fail-Closed Soundness) -/
theorem neg_broken_edge_drop_uaf :
    let b1 : WordBitset 1 := bsSet (bsEmpty 1) 0; let b2 : WordBitset 1 := bsSet (bsEmpty 1) 0
    let badDrop : WordBitset 1 := ⟨fun w => b2.words w &&& b1.words w⟩
    bsTest badDrop 0 = true ∧ bsTest b1 0 = true := by decide
theorem neg_oob_vreg_breaks_iso :
    let s := AvlSet.empty.insert 64; let bs : WordBitset 1 := bsSet (bsEmpty 1) 64
    s.mem 64 = true ∧ bsTest bs 64 = false := by decide
theorem neg_missing_def_kill :
    let liveAfter : WordBitset 1 := bsSet (bsEmpty 1) 3
    bsTest (bsClear liveAfter 3) 3 = false ∧ bsTest liveAfter 3 = true := by decide

/-! ## Section 6: Master Soundness Certificate & Zero-Trust Axiom Audit -/
theorem w106_rc_bitset_liveness_sound {W : Nat} :
    (∀ a b : UInt64, (a ||| b) ^^^ b = a &&& ~~~b) ∧
    (∀ (a1 a2 : AvlSet) (b1 b2 : WordBitset W),
      SetIso a1 b1 → SetIso a2 b2 →
      SetIso (avlEdgeDrops a1 a2).1 (bsEdgeDrops b1 b2).1 ∧
      SetIso (avlEdgeDrops a1 a2).2.1 (bsEdgeDrops b1 b2).2.1 ∧
      SetIso (avlEdgeDrops a1 a2).2.2 (bsEdgeDrops b1 b2).2.2) ∧
    (∀ (revInsts : List RcInst) (s : AvlSet) (bs : WordBitset W),
      (∀ inst ∈ revInsts, inst.InBounds W) → SetIso s bs →
      SetIso (avlBackwardBlock revInsts s).1 (bsBackwardBlock revInsts bs).1 ∧
      (avlBackwardBlock revInsts s).2 = (bsBackwardBlock revInsts bs).2) :=
  ⟨uint64_xor_or_eq_and_not, fun _ _ _ _ h1 h2 => edgeDrops_iso h1 h2,
   fun _ _ _ hb hiso => backwardBlock_iso hb hiso⟩
/--
info: 'W106RcBitset.w106_rc_bitset_liveness_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms w106_rc_bitset_liveness_sound
/--
info: 'W106RcBitset.neg_broken_edge_drop_uaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms neg_broken_edge_drop_uaf
/--
info: 'W106RcBitset.neg_oob_vreg_breaks_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms neg_oob_vreg_breaks_iso
/--
info: 'W106RcBitset.neg_missing_def_kill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms neg_missing_def_kill

end W106RcBitset
