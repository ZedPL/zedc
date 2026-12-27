/-!
# Perceus RC Persistent AVL `Set(int)` ↔ Parametric B-Bit Word Bitset (B = 62) Liveness Isomorphism
Standalone zero-trust Lean 4.36.0 formalization (`lean --trust=0 -DwarningAsError=true`,
zero `import`, zero `sorry`, zero `axiom`, zero `admit`, zero `native_decide`, zero `unsafe`,
zero `partial`) modeling `zed/selfhost/stage1_driver/rc_bitset.zed` (`BS_BITS = 62`) and
`rc_pass_live.zed` over unbounded `Nat` words parameterized by word bit-width `B > 0`.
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

/-! ## Section 2: Parametric B-Bit Unbounded-Nat Word Bitset (`BS_BITS = 62`) -/
def BS_BITS : Nat := 62
theorem bs_bits_pos : 0 < BS_BITS := by decide
structure WordBitset (B W : Nat) where words : Fin W → Nat
abbrev RcBitset (W : Nat) := WordBitset BS_BITS W
theorem WordBitset.ext {B W : Nat} {a b : WordBitset B W}
    (h : ∀ w : Fin W, a.words w = b.words w) : a = b := by
  cases a; cases b; congr; funext w; exact h w
def bsEmpty (B W : Nat) : WordBitset B W := ⟨fun _ => 0⟩
def wordBitTest (w : Nat) (bit : Nat) : Bool := ((w >>> bit) &&& 1) == 1
def bsTest {B W : Nat} (bs : WordBitset B W) (v : Nat) : Bool :=
  if 0 < B then if h : v / B < W then wordBitTest (bs.words ⟨v / B, h⟩) (v % B) else false else false
def bsSet {B W : Nat} (bs : WordBitset B W) (v : Nat) : WordBitset B W :=
  ⟨fun w => if w.val = v / B then bs.words w ||| (1 <<< (v % B)) else bs.words w⟩
def bsClear {B W : Nat} (bs : WordBitset B W) (v : Nat) : WordBitset B W :=
  ⟨fun w => if w.val = v / B then let m := 1 <<< (v % B); (bs.words w ||| m) ^^^ m else bs.words w⟩
def bsOr {B W : Nat} (a b : WordBitset B W) : WordBitset B W := ⟨fun w => a.words w ||| b.words w⟩
def bsAndNot {B W : Nat} (a b : WordBitset B W) : WordBitset B W :=
  ⟨fun w => (a.words w ||| b.words w) ^^^ b.words w⟩
/-- `rc_bitset.zed` non-negative word difference `(a | b) ^ b` has bit `i` equal to `a[i] && !b[i]`. -/
theorem nat_xor_or_testBit (a b i : Nat) :
    ((a ||| b) ^^^ b).testBit i = (a.testBit i && !b.testBit i) := by
  simp only [Nat.testBit_xor, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> rfl
/-- Hardware shift-and-mask bit test equals `Nat.testBit` for all unbounded `w, bit : Nat`. -/
theorem wordBitTest_eq_testBit (w bit : Nat) : wordBitTest w bit = w.testBit bit := by
  unfold wordBitTest
  have hland : (w >>> bit) &&& 1 = (w >>> bit) % 2 := Nat.and_one_is_mod (w >>> bit)
  rw [hland, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hmod : (w / 2 ^ bit) % 2 = 0 ∨ (w / 2 ^ bit) % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]
theorem bsTest_eq_testBit {B W : Nat} (hB : 0 < B) (bs : WordBitset B W) (v : Nat) :
    bsTest bs v = if h : v / B < W then (bs.words ⟨v / B, h⟩).testBit (v % B) else false := by
  unfold bsTest; simp only [hB, ↓reduceIte]; split
  · exact wordBitTest_eq_testBit _ _
  · rfl
private theorem shl_one_testBit (b i : Nat) : (1 <<< b).testBit i = (i == b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i = b
  · subst h; simp
  · by_cases hle : b ≤ i
    · have hpos : 0 < i - b := by omega
      have hgt : 1 < 2 ^ (i - b) := Nat.one_lt_two_pow (by omega)
      have htb : (1 : Nat).testBit (i - b) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hgt]; rfl
      simp [hle, htb, beq_false_of_ne h]
    · simp [hle, beq_false_of_ne h]
private theorem modB_beq_eq {B x y : Nat} (hw : y / B = x / B) :
    (y % B == x % B) = (y == x) := by
  have hdx := Nat.div_add_mod x B
  have hdy := Nat.div_add_mod y B
  by_cases h : y = x
  · subst h; simp
  · have hne : y % B ≠ x % B := fun hm => h (by rw [← hdy, ← hdx, hw, hm])
    simp [beq_false_of_ne h, beq_false_of_ne hne]
theorem bsTest_empty {B W : Nat} (hB : 0 < B) (v : Nat) : bsTest (bsEmpty B W) v = false := by
  rw [bsTest_eq_testBit hB]; split <;> simp [bsEmpty]
theorem bsTest_set {B W : Nat} (hB : 0 < B) (bs : WordBitset B W) (x y : Nat) (hx : x < W * B) :
    bsTest (bsSet bs x) y = ((y == x) || bsTest bs y) := by
  rw [bsTest_eq_testBit hB, bsTest_eq_testBit hB]
  by_cases hy : y / B < W
  · simp only [hy, ↓reduceDIte, bsSet]
    by_cases hw : y / B = x / B
    · simp only [hw, ↓reduceIte, Nat.testBit_or, shl_one_testBit, modB_beq_eq hw, Bool.or_comm]
    · simp [hw, beq_false_of_ne (by intro h; subst h; exact hw rfl : y ≠ x)]
  · have hne : y ≠ x := fun h => by
      subst h; exact hy (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx))
    simp [hy, beq_false_of_ne hne]
theorem bsTest_clear {B W : Nat} (hB : 0 < B) (bs : WordBitset B W) (x y : Nat) :
    bsTest (bsClear bs x) y = (bsTest bs y && !(y == x)) := by
  rw [bsTest_eq_testBit hB, bsTest_eq_testBit hB]
  by_cases hy : y / B < W
  · simp only [hy, ↓reduceDIte, bsClear]
    by_cases hw : y / B = x / B
    · simp only [hw, ↓reduceIte, nat_xor_or_testBit, shl_one_testBit, modB_beq_eq hw]
    · simp [hw, beq_false_of_ne (by intro h; subst h; exact hw rfl : y ≠ x)]
  · simp [hy]
theorem bsTest_or {B W : Nat} (hB : 0 < B) (a b : WordBitset B W) (v : Nat) :
    bsTest (bsOr a b) v = (bsTest a v || bsTest b v) := by
  rw [bsTest_eq_testBit hB, bsTest_eq_testBit hB, bsTest_eq_testBit hB]
  split <;> simp [bsOr, Nat.testBit_or]
theorem bsTest_andNot {B W : Nat} (hB : 0 < B) (a b : WordBitset B W) (v : Nat) :
    bsTest (bsAndNot a b) v = (bsTest a v && !bsTest b v) := by
  rw [bsTest_eq_testBit hB, bsTest_eq_testBit hB, bsTest_eq_testBit hB]
  split
  · exact nat_xor_or_testBit _ _ _
  · rfl
/-- Exact set-theoretic isomorphism between persistent AVL `Set(Nat)` and `WordBitset B W`. -/
def SetIso {B W : Nat} (s : AvlSet) (bs : WordBitset B W) : Prop :=
  s.IsBST ∧ (∀ v, s.mem v = true → v < W * B) ∧ (∀ v, s.mem v = bsTest bs v)
private theorem setIso_of_memSpec {B W : Nat} (hB : 0 < B) {s : AvlSet} {bs : WordBitset B W}
    (hbst : s.IsBST) (heq : ∀ v, s.memSpec v = bsTest bs v) : SetIso s bs :=
  ⟨hbst,
   (fun v hv => by
      rw [AvlSet.mem_eq_memSpec hbst, heq v, bsTest_eq_testBit hB] at hv
      split at hv
      · rename_i hdiv
        have hdm := Nat.div_add_mod v B
        have hml := Nat.mod_lt v hB
        have hle : (v / B + 1) * B ≤ W * B := Nat.mul_le_mul_right B hdiv
        rw [Nat.add_mul, Nat.one_mul] at hle
        rw [Nat.mul_comm] at hdm; omega
      · cases hv),
   (fun v => by rw [AvlSet.mem_eq_memSpec hbst, heq v])⟩
theorem setIso_empty {B : Nat} (hB : 0 < B) (W : Nat) : SetIso .empty (bsEmpty B W) :=
  setIso_of_memSpec hB trivial (fun v => by simp [AvlSet.memSpec, bsTest_empty hB])
theorem setIso_insert {B W : Nat} (hB : 0 < B) {s : AvlSet} {bs : WordBitset B W} {x : Nat}
    (hx : x < W * B) (hiso : SetIso s bs) : SetIso (s.insert x) (bsSet bs x) :=
  setIso_of_memSpec hB (AvlSet.insert_isBST hiso.1 x) (fun v => by
    rw [AvlSet.insert_memSpec, ← AvlSet.mem_eq_memSpec hiso.1, hiso.2.2 v, bsTest_set hB bs x v hx])
theorem setIso_remove {B W : Nat} (hB : 0 < B) {s : AvlSet} {bs : WordBitset B W} (x : Nat)
    (hiso : SetIso s bs) : SetIso (s.remove x) (bsClear bs x) :=
  setIso_of_memSpec hB (AvlSet.remove_isBST s x) (fun v => by
    rw [AvlSet.remove_memSpec, ← AvlSet.mem_eq_memSpec hiso.1, hiso.2.2 v, bsTest_clear hB bs x v])
theorem setIso_union {B W : Nat} (hB : 0 < B) {a b : AvlSet} {bsa bsb : WordBitset B W}
    (ha : SetIso a bsa) (hb : SetIso b bsb) : SetIso (a.union b) (bsOr bsa bsb) :=
  setIso_of_memSpec hB (AvlSet.union_isBST ha.1 b) (fun v => by
    rw [AvlSet.union_memSpec, ← AvlSet.mem_eq_memSpec ha.1, ← AvlSet.mem_eq_memSpec hb.1,
      ha.2.2 v, hb.2.2 v, bsTest_or hB])
theorem setIso_diff {B W : Nat} (hB : 0 < B) {a b : AvlSet} {bsa bsb : WordBitset B W}
    (ha : SetIso a bsa) (hb : SetIso b bsb) : SetIso (a.diff b) (bsAndNot bsa bsb) :=
  setIso_of_memSpec hB (AvlSet.diff_isBST a b) (fun v => by
    rw [AvlSet.diff_memSpec, ← AvlSet.mem_eq_memSpec ha.1, ha.2.2 v, hb.2.2 v, bsTest_andNot hB])

/-! ## Section 3: Perceus `BR_IF` Edge Drops (`a & ~b`) Isomorphism & Ownership Safety -/
def avlEdgeDrops (li1 li2 : AvlSet) : AvlSet × AvlSet × AvlSet :=
  (li1.union li2, li2.diff li1, li1.diff li2)
def bsEdgeDrops {B W : Nat} (li1 li2 : WordBitset B W) :
    WordBitset B W × WordBitset B W × WordBitset B W :=
  (bsOr li1 li2, bsAndNot li2 li1, bsAndNot li1 li2)
theorem edgeDrops_iso {B W : Nat} (hB : 0 < B) {a1 a2 : AvlSet} {b1 b2 : WordBitset B W}
    (h1 : SetIso a1 b1) (h2 : SetIso a2 b2) :
    SetIso (avlEdgeDrops a1 a2).1 (bsEdgeDrops b1 b2).1 ∧
    SetIso (avlEdgeDrops a1 a2).2.1 (bsEdgeDrops b1 b2).2.1 ∧
    SetIso (avlEdgeDrops a1 a2).2.2 (bsEdgeDrops b1 b2).2.2 :=
  ⟨setIso_union hB h1 h2, setIso_diff hB h2 h1, setIso_diff hB h1 h2⟩
theorem edgeDrops_disjoint_live {B W : Nat} (hB : 0 < B) (b1 b2 : WordBitset B W) (v : Nat) :
    let (_, d1, d2) := bsEdgeDrops b1 b2
    (bsTest d1 v = true → bsTest b1 v = false) ∧ (bsTest d2 v = true → bsTest b2 v = false) ∧
    (bsTest d1 v = true → bsTest d2 v = false) := by
  simp only [bsEdgeDrops, bsTest_andNot hB]; cases bsTest b1 v <;> cases bsTest b2 v <;> simp
theorem edgeDrops_partition {B W : Nat} (hB : 0 < B) (b1 b2 : WordBitset B W) (v : Nat) :
    let (lu, d1, d2) := bsEdgeDrops b1 b2
    (bsTest lu v = (bsTest b1 v || bsTest d1 v)) ∧ (bsTest lu v = (bsTest b2 v || bsTest d2 v)) := by
  simp only [bsEdgeDrops, bsTest_or hB, bsTest_andNot hB]
  constructor <;> cases bsTest b1 v <;> cases bsTest b2 v <;> rfl

/-! ## Section 4: In-Place Backward Last-Use Tracking & Perceus Dup/Drop Isomorphism -/
structure RcInst where
  defVreg : Option Nat
  uses : List Nat
  deriving Repr, DecidableEq
def RcInst.InBounds (B W : Nat) (inst : RcInst) : Prop :=
  (∀ d, inst.defVreg = some d → d < W * B) ∧ (∀ u ∈ inst.uses, u < W * B)
def markLastUses (isLive : Nat → Bool) (uses : List Nat) : List (Nat × Bool) :=
  uses.map (fun u => (u, !isLive u))
def avlStepBackward (inst : RcInst) (liveAfter : AvlSet) : AvlSet × List (Nat × Bool) :=
  let afterKill := match inst.defVreg with | some d => liveAfter.remove d | none => liveAfter
  (inst.uses.foldl AvlSet.insert afterKill, markLastUses (fun u => liveAfter.mem u) inst.uses)
def bsStepBackward {B W : Nat} (inst : RcInst) (liveAfter : WordBitset B W) :
    WordBitset B W × List (Nat × Bool) :=
  let afterKill := match inst.defVreg with | some d => bsClear liveAfter d | none => liveAfter
  (inst.uses.foldl bsSet afterKill, markLastUses (bsTest liveAfter) inst.uses)
private theorem setIso_foldl_insert {B W : Nat} (hB : 0 < B) (us : List Nat) (s : AvlSet)
    (bs : WordBitset B W) (hb : ∀ u ∈ us, u < W * B) (hiso : SetIso s bs) :
    SetIso (us.foldl AvlSet.insert s) (us.foldl bsSet bs) := by
  induction us generalizing s bs with
  | nil => exact hiso
  | cons u rest ih =>
      simp only [List.foldl_cons]
      exact ih (s.insert u) (bsSet bs u) (fun v hv => hb v (List.mem_cons_of_mem u hv))
        (setIso_insert hB (hb u (List.mem_cons_self ..)) hiso)
theorem stepBackward_iso {B W : Nat} (hB : 0 < B) {inst : RcInst} {s : AvlSet}
    {bs : WordBitset B W} (hb : inst.InBounds B W) (hiso : SetIso s bs) :
    SetIso (avlStepBackward inst s).1 (bsStepBackward inst bs).1 ∧
    (avlStepBackward inst s).2 = (bsStepBackward inst bs).2 := by
  have hflags : markLastUses (fun u => s.mem u) inst.uses = markLastUses (bsTest bs) inst.uses := by
    unfold markLastUses; congr 1; funext u; exact congrArg (fun b => (u, !b)) (hiso.2.2 u)
  have hkill : SetIso
      (match inst.defVreg with | some d => s.remove d | none => s)
      (match inst.defVreg with | some d => bsClear bs d | none => bs) := by
    cases inst.defVreg with | none => exact hiso | some d => exact setIso_remove hB d hiso
  exact ⟨setIso_foldl_insert hB inst.uses _ _ hb.2 hkill, hflags⟩
def avlBackwardBlock (revInsts : List RcInst) (liveOut : AvlSet) :
    AvlSet × List (List (Nat × Bool)) :=
  revInsts.foldl (fun (c, a) i => let r := avlStepBackward i c; (r.1, r.2 :: a)) (liveOut, [])
def bsBackwardBlock {B W : Nat} (revInsts : List RcInst) (liveOut : WordBitset B W) :
    WordBitset B W × List (List (Nat × Bool)) :=
  revInsts.foldl (fun (c, a) i => let r := bsStepBackward i c; (r.1, r.2 :: a)) (liveOut, [])
private theorem backwardBlock_iso_aux {B W : Nat} (hB : 0 < B) (revInsts : List RcInst)
    (s : AvlSet) (bs : WordBitset B W) (acc : List (List (Nat × Bool)))
    (hb : ∀ inst ∈ revInsts, inst.InBounds B W) (hiso : SetIso s bs) :
    let r1 := revInsts.foldl (fun (c, a) i => let r := avlStepBackward i c; (r.1, r.2 :: a)) (s, acc)
    let r2 := revInsts.foldl (fun (c, a) i => let r := bsStepBackward i c; (r.1, r.2 :: a)) (bs, acc)
    SetIso r1.1 r2.1 ∧ r1.2 = r2.2 := by
  induction revInsts generalizing s bs acc with
  | nil => exact ⟨hiso, rfl⟩
  | cons inst rest ih =>
      simp only [List.foldl_cons]
      rcases stepBackward_iso hB (hb inst (List.mem_cons_self ..)) hiso with ⟨hiso', hfl⟩
      rw [hfl]; exact ih _ _ _ (fun x hx => hb x (List.mem_cons_of_mem inst hx)) hiso'
theorem backwardBlock_iso {B W : Nat} (hB : 0 < B) {revInsts : List RcInst} {s : AvlSet}
    {bs : WordBitset B W} (hb : ∀ inst ∈ revInsts, inst.InBounds B W) (hiso : SetIso s bs) :
    SetIso (avlBackwardBlock revInsts s).1 (bsBackwardBlock revInsts bs).1 ∧
    (avlBackwardBlock revInsts s).2 = (bsBackwardBlock revInsts bs).2 :=
  backwardBlock_iso_aux hB revInsts s bs [] hb hiso
def bsSubset {B W : Nat} (a b : WordBitset B W) : Prop := ∀ v, bsTest a v = true → bsTest b v = true
theorem bsTransfer_monotone {B W : Nat} (hB : 0 < B) (useSet defSet out1 out2 : WordBitset B W)
    (hsub : bsSubset out1 out2) :
    bsSubset (bsOr useSet (bsAndNot out1 defSet)) (bsOr useSet (bsAndNot out2 defSet)) := by
  intro v hv; simp only [bsTest_or hB, bsTest_andNot hB, Bool.or_eq_true, Bool.and_eq_true] at hv ⊢
  exact hv.elim Or.inl (fun ⟨ho, hd⟩ => Or.inr ⟨hsub v ho, hd⟩)

/-! ## Section 5: Constructive Negative Controls & `BS_BITS = 62` Instantiation -/
theorem neg_broken_edge_drop_uaf :
    let b1 : RcBitset 1 := bsSet (bsEmpty BS_BITS 1) 0
    let b2 : RcBitset 1 := bsSet (bsEmpty BS_BITS 1) 0
    let badDrop : RcBitset 1 := ⟨fun w => b2.words w &&& b1.words w⟩
    bsTest badDrop 0 = true ∧ bsTest b1 0 = true := by decide
/-- L37 witness: with `BS_BITS = 62`, bit 62 is out-of-bounds for 1 word and lives in word 1 of 2 words. -/
theorem neg_oob_vreg_breaks_iso :
    let s := AvlSet.empty.insert 62
    let bs1 : RcBitset 1 := bsSet (bsEmpty BS_BITS 1) 62
    let bs2 : RcBitset 2 := bsSet (bsEmpty BS_BITS 2) 62
    s.mem 62 = true ∧ bsTest bs1 62 = false ∧ bsTest bs2 62 = true ∧
    bs2.words ⟨0, by decide⟩ = 0 ∧ bs2.words ⟨1, by decide⟩ = 1 := by decide
theorem neg_missing_def_kill :
    let liveAfter : RcBitset 1 := bsSet (bsEmpty BS_BITS 1) 3
    bsTest (bsClear liveAfter 3) 3 = false ∧ bsTest liveAfter 3 = true := by decide

/-! ## Section 6: Master Soundness Certificate (`BS_BITS = 62`) & Zero-Trust Axiom Audit -/
theorem w106_rc_bitset_liveness_sound {W : Nat} :
    (∀ a b i : Nat, ((a ||| b) ^^^ b).testBit i = (a.testBit i && !b.testBit i)) ∧
    (∀ (a1 a2 : AvlSet) (b1 b2 : RcBitset W),
      SetIso a1 b1 → SetIso a2 b2 →
      SetIso (avlEdgeDrops a1 a2).1 (bsEdgeDrops b1 b2).1 ∧
      SetIso (avlEdgeDrops a1 a2).2.1 (bsEdgeDrops b1 b2).2.1 ∧
      SetIso (avlEdgeDrops a1 a2).2.2 (bsEdgeDrops b1 b2).2.2) ∧
    (∀ (revInsts : List RcInst) (s : AvlSet) (bs : RcBitset W),
      (∀ inst ∈ revInsts, inst.InBounds BS_BITS W) → SetIso s bs →
      SetIso (avlBackwardBlock revInsts s).1 (bsBackwardBlock revInsts bs).1 ∧
      (avlBackwardBlock revInsts s).2 = (bsBackwardBlock revInsts bs).2) :=
  ⟨nat_xor_or_testBit, fun _ _ _ _ h1 h2 => edgeDrops_iso bs_bits_pos h1 h2,
   fun _ _ _ hb hiso => backwardBlock_iso bs_bits_pos hb hiso⟩
/--
info: 'W106RcBitset.w106_rc_bitset_liveness_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms w106_rc_bitset_liveness_sound
/--
info: 'W106RcBitset.neg_oob_vreg_breaks_iso' depends on axioms: [propext]
-/
#guard_msgs in #print axioms neg_oob_vreg_breaks_iso

end W106RcBitset
