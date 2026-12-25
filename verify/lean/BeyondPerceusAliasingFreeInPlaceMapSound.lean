/-
  Beyond-Perceus Zero-Aliasing In-Place HAMT / COW-Trie Update Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusAliasingFreeInPlaceMapSound.lean
  Check:  lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusAliasingFreeInPlaceMapSound.lean
-/
namespace ZedVerify.BeyondPerceusAliasingFreeInPlaceMapSound

/-! ## Section 1: Concrete Heap, Radix-2 HAMT/COW-Trie, and Map Semantics -/
abbrev Addr := Nat
abbrev Val  := Nat
abbrev Path := List Bool
structure TrieNode where
  rc    : Nat
  val   : Option Val
  child : Bool → Option Addr
structure Heap where
  cells    : Addr → Option TrieNode
  nextAddr : Nat
def emptyChild : Bool → Option Addr := fun _ => none
def TrieNode.setChild (n : TrieNode) (b : Bool) (c : Option Addr) : TrieNode :=
  { n with child := fun b' => if b' = b then c else n.child b' }
def Heap.write (h : Heap) (a : Addr) (n : TrieNode) : Heap :=
  { h with cells := fun x => if x = a then some n else h.cells x }
def Heap.free (h : Heap) (a : Addr) : Heap :=
  { h with cells := fun x => if x = a then none else h.cells x }
def Heap.alloc (h : Heap) (n : TrieNode) : Addr × Heap :=
  (h.nextAddr, { cells := fun x => if x = h.nextAddr then some n else h.cells x, nextAddr := h.nextAddr + 1 })
def lookup (h : Heap) : Option Addr → Path → Option Val
  | none, _ => none
  | some a, [] => match h.cells a with | none => none | some n => n.val
  | some a, b :: rest => match h.cells a with | none => none | some n => lookup h (n.child b) rest

/-! ## Section 2: Persistent vs. Beyond-Perceus COW-Trie Updates -/
def readBase (h : Heap) (root : Option Addr) : TrieNode :=
  match root with
  | none => { rc := 1, val := none, child := emptyChild }
  | some a => match h.cells a with
      | none => { rc := 1, val := none, child := emptyChild }
      | some n => { rc := 1, val := n.val, child := n.child }
def updatePersistent (h : Heap) (root : Option Addr) (k : Path) (v : Val) : Addr × Heap :=
  let base := readBase h root
  match k with
  | [] => h.alloc { base with val := some v }
  | b :: rest => let (newC, h1) := updatePersistent h (base.child b) rest v; h1.alloc (base.setChild b (some newC))
def updateCow (h : Heap) (unique : Bool) (root : Option Addr) (k : Path) (v : Val) : Addr × Heap :=
  match root with
  | none => updatePersistent h none k v
  | some a => match h.cells a with
      | none => updatePersistent h none k v
      | some n => if unique && n.rc == 1 then match k with
            | [] => (a, h.write a { n with val := some v })
            | b :: rest => let (newC, h1) := updateCow h true (n.child b) rest v; (a, h1.write a (n.setChild b (some newC)))
          else updatePersistent h (some a) k v

/-! ## Section 3: Memory-Safety, Acyclicity, and Alias-Isolation Invariants -/
def HeapBounded (h : Heap) : Prop := ∀ a n, h.cells a = some n → a < h.nextAddr
def ValidSubtree (h : Heap) : Nat → Option Addr → Prop
  | _, none => True
  | 0, some _ => False
  | d + 1, some a => ∃ n, h.cells a = some n ∧ n.rc ≥ 1 ∧ ∀ b, ValidSubtree h d (n.child b)
def InSubtree (h : Heap) : Nat → Option Addr → Addr → Prop
  | _, none, _ => False
  | 0, some _, _ => False
  | d + 1, some a, x => x = a ∨ ∃ n, h.cells a = some n ∧ ∃ b, InSubtree h d (n.child b) x
def UniquePathAddr (h : Heap) : Option Addr → Path → Addr → Prop
  | none, _, _ => False
  | some a, [], x => ∃ n, h.cells a = some n ∧ n.rc = 1 ∧ x = a
  | some a, b :: rest, x => ∃ n, h.cells a = some n ∧ n.rc = 1 ∧ (x = a ∨ UniquePathAddr h (n.child b) rest x)
def TreeAcyclicUnique (h : Heap) : Nat → Option Addr → Prop
  | _, none => True
  | 0, some _ => False
  | d + 1, some a => ∃ n, h.cells a = some n ∧ n.rc ≥ 1 ∧ (∀ b, ¬ InSubtree h d (n.child b) a) ∧
      (∀ b1 b2 x, b1 ≠ b2 → InSubtree h d (n.child b1) x → InSubtree h d (n.child b2) x →
        ∃ m, h.cells x = some m ∧ m.rc ≥ 2) ∧ (∀ b, TreeAcyclicUnique h d (n.child b))
def HeapModOnly (h h' : Heap) (P : Addr → Prop) : Prop :=
  h.nextAddr ≤ h'.nextAddr ∧ ∀ x, x < h.nextAddr → ¬ P x → h'.cells x = h.cells x
def HeapExtends (h h' : Heap) : Prop := HeapModOnly h h' (fun _ => False)
def UniquePathExists (h : Heap) : Option Addr → Path → Prop
  | none, _ => False
  | some a, [] => ∃ n, h.cells a = some n ∧ n.rc = 1
  | some a, b :: rest => ∃ n, h.cells a = some n ∧ n.rc = 1 ∧ UniquePathExists h (n.child b) rest

/-! ## Section 4: Frame, Monotonicity, and Structural Lemmas -/
private theorem validSubtree_mono {h : Heap} {d d' : Nat} {r : Option Addr}
    (hv : ValidSubtree h d r) (hle : d ≤ d') : ValidSubtree h d' r := by
  induction d generalizing d' r with
  | zero => cases r with | none => cases d' <;> trivial | some _ => exact False.elim hv
  | succ d ih => cases r with | none => cases d' <;> trivial | some a =>
      cases d' with | zero => omega | succ d' => rcases hv with ⟨n, hc, hrc, hch⟩; exact ⟨n, hc, hrc, fun b => ih (hch b) (by omega)⟩
private theorem inSubtree_shrink {h : Heap} {d d' : Nat} {r : Option Addr} {x : Addr}
    (hv : ValidSubtree h d r) (hi : InSubtree h d' r x) : InSubtree h d r x := by
  induction d generalizing d' r with
  | zero => cases r with | none => cases d' <;> exact False.elim hi | some _ => exact False.elim hv
  | succ d ih => cases r with | none => cases d' <;> exact False.elim hi | some a =>
      cases d' with | zero => exact False.elim hi | succ d' =>
        rcases hv with ⟨n, hc, _, hch⟩; rcases hi with rfl | ⟨n', hc', b, hb⟩
        · exact Or.inl rfl
        · rw [hc] at hc'; injection hc' with heq; subst heq; exact Or.inr ⟨n, hc, b, ih (hch b) hb⟩
private theorem treeAcyclicUnique_valid {h : Heap} {d : Nat} {r : Option Addr}
    (ht : TreeAcyclicUnique h d r) : ValidSubtree h d r := by
  induction d generalizing r with
  | zero => cases r <;> exact ht
  | succ d ih => cases r with | none => trivial | some a => rcases ht with ⟨n, hc, hrc, _, _, hch⟩; exact ⟨n, hc, hrc, fun b => ih (hch b)⟩
private theorem inSubtree_lt_next {h : Heap} (hb : HeapBounded h) {d : Nat} {r : Option Addr} {x : Addr}
    (hv : ValidSubtree h d r) (hi : InSubtree h d r x) : x < h.nextAddr := by
  induction d generalizing r with
  | zero => cases r <;> exact False.elim hi
  | succ d ih => cases r with | none => exact False.elim hi | some a =>
      rcases hv with ⟨n, hc, _, hch⟩; rcases hi with rfl | ⟨n', hc', b, hbx⟩
      · exact hb x n hc
      · rw [hc] at hc'; injection hc' with heq; subst heq; exact ih (hch b) hbx
private theorem uniquePathAddr_rc1 {h : Heap} {r : Option Addr} {k : Path} {x : Addr}
    (hu : UniquePathAddr h r k x) : ∃ m, h.cells x = some m ∧ m.rc = 1 := by
  induction k generalizing r with
  | nil => cases r with | none => exact False.elim hu | some a => rcases hu with ⟨n, hc, hrc, rfl⟩; exact ⟨n, hc, hrc⟩
  | cons b rest ih => cases r with | none => exact False.elim hu | some a =>
      rcases hu with ⟨n, hc, hrc, rfl | hrest⟩
      · exact ⟨n, hc, hrc⟩
      · exact ih hrest
private theorem uniquePathAddr_inSubtree {h : Heap} {d : Nat} {r : Option Addr} {k : Path} {x : Addr}
    (hv : ValidSubtree h d r) (hu : UniquePathAddr h r k x) : InSubtree h d r x := by
  induction k generalizing d r with
  | nil => cases r with | none => exact False.elim hu | some a =>
      cases d with | zero => exact False.elim hv | succ d => rcases hu with ⟨_, _, _, rfl⟩; exact Or.inl rfl
  | cons b rest ih => cases r with | none => exact False.elim hu | some a =>
      cases d with | zero => exact False.elim hv | succ d =>
        rcases hv with ⟨n, hc, _, hch⟩; rcases hu with ⟨n', hc', _, rfl | hrest⟩
        · exact Or.inl rfl
        · rw [hc] at hc'; injection hc' with heq; subst heq; exact Or.inr ⟨n, hc, b, ih (hch b) hrest⟩
private theorem validSubtree_frame {h h' : Heap} {d : Nat} {r : Option Addr}
    (hv : ValidSubtree h d r) (heq : ∀ x, InSubtree h d r x → h'.cells x = h.cells x) : ValidSubtree h' d r := by
  induction d generalizing r with
  | zero => cases r <;> exact hv
  | succ d ih => cases r with | none => trivial | some a =>
      rcases hv with ⟨n, hc, hrc, hch⟩
      exact ⟨n, by rw [heq a (Or.inl rfl), hc], hrc, fun b => ih (hch b) (fun x hx => heq x (Or.inr ⟨n, hc, b, hx⟩))⟩
private theorem inSubtree_frame {h h' : Heap} {d : Nat} {r : Option Addr}
    (heq : ∀ x, InSubtree h d r x → h'.cells x = h.cells x) : ∀ x, InSubtree h' d r x ↔ InSubtree h d r x := by
  induction d generalizing r with
  | zero => intro x; cases r <;> exact Iff.rfl
  | succ d ih => intro x; cases r with | none => exact Iff.rfl | some a =>
      have ha : h'.cells a = h.cells a := heq a (Or.inl rfl)
      constructor
      · rintro (rfl | ⟨n, hc', b, hb⟩)
        · exact Or.inl rfl
        · rw [ha] at hc'; exact Or.inr ⟨n, hc', b, (ih (fun y hy => heq y (Or.inr ⟨n, hc', b, hy⟩)) x).mp hb⟩
      · rintro (rfl | ⟨n, hc, b, hb⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨n, by rw [ha, hc], b, (ih (fun y hy => heq y (Or.inr ⟨n, hc, b, hy⟩)) x).mpr hb⟩
private theorem lookup_frame {h h' : Heap} {d : Nat} {r : Option Addr}
    (hv : ValidSubtree h d r) (heq : ∀ x, InSubtree h d r x → h'.cells x = h.cells x) :
    ∀ q, lookup h' r q = lookup h r q := by
  induction d generalizing r with
  | zero => intro q; cases r with | none => cases q <;> rfl | some _ => exact False.elim hv
  | succ d ih => intro q; cases r with | none => cases q <;> rfl | some a =>
      rcases hv with ⟨n, hc, _, hch⟩; have ha : h'.cells a = some n := by rw [heq a (Or.inl rfl), hc]
      cases q with
      | nil => simp [lookup, ha, hc]
      | cons b rest => simp [lookup, ha, hc]; exact ih (hch b) (fun x hx => heq x (Or.inr ⟨n, hc, b, hx⟩)) rest
private theorem alloc_bounded {h : Heap} (hb : HeapBounded h) (n : TrieNode) : HeapBounded (h.alloc n).2 := by
  intro a m hm; simp only [Heap.alloc] at hm ⊢; split at hm
  · rename_i heq; subst heq; exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hb a m hm)
private theorem write_bounded {h : Heap} (hb : HeapBounded h) {a : Addr} (ha : a < h.nextAddr) (n : TrieNode) :
    HeapBounded (h.write a n) := by
  intro x m hm; simp only [Heap.write] at hm ⊢; split at hm
  · rename_i heq; subst heq; exact ha
  · exact hb x m hm
private theorem alloc_extends (h : Heap) (n : TrieNode) : HeapExtends h (h.alloc n).2 :=
  ⟨Nat.le_succ _, fun x hx _ => by simp [Heap.alloc, Nat.ne_of_lt hx]⟩
private theorem readBase_props {h : Heap} {d : Nat} {root : Option Addr} (hv : ValidSubtree h d root) :
    (readBase h root).rc = 1 ∧ (∀ c, ValidSubtree h d ((readBase h root).child c)) ∧
    (∀ c x, InSubtree h d ((readBase h root).child c) x → InSubtree h d root x) ∧
    lookup h root [] = (readBase h root).val ∧ (∀ c r, lookup h root (c :: r) = lookup h ((readBase h root).child c) r) := by
  cases root with
  | none => exact ⟨rfl, fun _ => by cases d <;> trivial, fun _ _ hx => by cases d <;> exact False.elim hx, rfl, fun _ r => by cases r <;> rfl⟩
  | some a => cases d with | zero => exact False.elim hv | succ d =>
      rcases hv with ⟨n, hc, _, hch⟩
      exact ⟨by simp [readBase, hc], fun c => by simpa [readBase, hc] using validSubtree_mono (hch c) (by omega),
        fun c x hx => by simp only [readBase, hc] at hx; exact Or.inr ⟨n, hc, c, inSubtree_shrink (hch c) hx⟩,
        by simp [readBase, lookup, hc], fun c r => by simp [readBase, lookup, hc]⟩

/-! ## Section 5: Core Inductive Specifications (`updatePersistent` & `updateCow`) -/
private theorem updatePersistent_spec (h : Heap) (hb : HeapBounded h) (d : Nat) (root : Option Addr)
    (hv : ValidSubtree h d root) (k : Path) (v : Val) :
    let res := updatePersistent h root k v
    HeapBounded res.2 ∧ HeapExtends h res.2 ∧ ValidSubtree res.2 (d + k.length + 1) (some res.1) ∧
    (∀ x, InSubtree res.2 (d + k.length + 1) (some res.1) x → x < h.nextAddr → InSubtree h d root x) ∧
    (∀ q, lookup res.2 (some res.1) q = if q = k then some v else lookup h root q) := by
  induction k generalizing h d root with
  | nil =>
      rcases readBase_props hv with ⟨hrc1, hvCh, hinCh, _, hlCh⟩; simp only [updatePersistent, List.length_nil, Nat.add_zero]
      have hext := alloc_extends h { readBase h root with val := some v }
      have hvCh' := fun c => validSubtree_frame (hvCh c) (fun x hx => hext.2 x (inSubtree_lt_next hb (hvCh c) hx) id)
      refine ⟨alloc_bounded hb _, hext, ⟨{ readBase h root with val := some v }, by simp [Heap.alloc], by simp [hrc1], hvCh'⟩, ?_, ?_⟩
      · intro x hx hlt; rcases hx with rfl | ⟨m, hm, c, hcx⟩
        · simp [Heap.alloc] at hlt
        · simp [Heap.alloc] at hm; subst hm; exact hinCh c x ((inSubtree_frame (fun y hy => hext.2 y (inSubtree_lt_next hb (hvCh c) hy) id) x).mp hcx)
      · intro q; cases q with
        | nil => simp [lookup, Heap.alloc]
        | cons c r => simp [lookup, Heap.alloc, hlCh]; exact lookup_frame (hvCh c) (fun x hx => hext.2 x (inSubtree_lt_next hb (hvCh c) hx) id) r
  | cons b rest ih =>
      rcases readBase_props hv with ⟨hrc1, hvCh, hinCh, hl0, hlCh⟩
      rcases ih h hb d ((readBase h root).child b) (hvCh b) with ⟨hb1, hext1, hv1, hin1, hlk1⟩
      have hext2 := alloc_extends (updatePersistent h ((readBase h root).child b) rest v).2
        ((readBase h root).setChild b (some (updatePersistent h ((readBase h root).child b) rest v).1))
      have hext12 : HeapExtends h _ := ⟨Nat.le_trans hext1.1 hext2.1, fun x hx _ => by
        rw [hext2.2 x (Nat.lt_of_lt_of_le hx hext1.1) id, hext1.2 x hx id]⟩
      have hv1' := validSubtree_frame hv1 (fun x hx => hext2.2 x (inSubtree_lt_next hb1 hv1 hx) id)
      have hvCh' := fun c => validSubtree_frame (hvCh c) (fun x hx => hext12.2 x (inSubtree_lt_next hb (hvCh c) hx) id)
      simp only [updatePersistent, List.length_cons]
      refine ⟨alloc_bounded hb1 _, hext12, ⟨(readBase h root).setChild b (some (updatePersistent h ((readBase h root).child b) rest v).1),
        by simp [Heap.alloc], by simp [TrieNode.setChild, hrc1], ?_⟩, ?_, ?_⟩
      · intro c; by_cases hcb : c = b
        · subst hcb; simpa [TrieNode.setChild] using validSubtree_mono hv1' (by omega)
        · simpa [TrieNode.setChild, hcb] using validSubtree_mono (hvCh' c) (by omega)
      · intro x hx hlt; rcases hx with rfl | ⟨m, hm, c, hcx⟩
        · exact False.elim (Nat.not_lt.mpr hext1.1 hlt)
        · simp [Heap.alloc] at hm; subst hm; by_cases hcb : c = b
          · subst hcb; simp only [TrieNode.setChild, ↓reduceIte] at hcx
            exact hinCh c x (hin1 x ((inSubtree_frame (fun y hy => hext2.2 y (inSubtree_lt_next hb1 hv1 hy) id) x).mp hcx) hlt)
          · simp only [TrieNode.setChild, hcb, ↓reduceIte] at hcx
            exact hinCh c x ((inSubtree_frame (fun y hy => hext12.2 y (inSubtree_lt_next hb (hvCh c) hy) id) x).mp (inSubtree_shrink (hvCh' c) hcx))
      · intro q; cases q with
        | nil => simp [lookup, Heap.alloc, TrieNode.setChild, hl0]
        | cons c r =>
            have hall : ((updatePersistent h ((readBase h root).child b) rest v).2.alloc
                ((readBase h root).setChild b (some (updatePersistent h ((readBase h root).child b) rest v).1))).2.cells
                ((updatePersistent h ((readBase h root).child b) rest v).2.alloc
                ((readBase h root).setChild b (some (updatePersistent h ((readBase h root).child b) rest v).1))).1
                = some ((readBase h root).setChild b (some (updatePersistent h ((readBase h root).child b) rest v).1)) := by simp [Heap.alloc]
            rw [lookup, hall]; by_cases hcb : c = b
            · subst hcb; simp only [TrieNode.setChild, ↓reduceIte, List.cons.injEq, true_and, hlCh]
              exact (lookup_frame hv1 (fun x hx => hext2.2 x (inSubtree_lt_next hb1 hv1 hx) id) r).trans (hlk1 r)
            · simp only [TrieNode.setChild, hcb, ↓reduceIte, List.cons.injEq, false_and, hlCh]
              exact lookup_frame (hvCh c) (fun x hx => hext12.2 x (inSubtree_lt_next hb (hvCh c) hx) id) r
private theorem updateCow_spec (h : Heap) (hb : HeapBounded h) (d : Nat)
    (unique : Bool) (root : Option Addr) (ht : TreeAcyclicUnique h d root) (k : Path) (v : Val) :
    let res := updateCow h unique root k v
    HeapBounded res.2 ∧ HeapModOnly h res.2 (fun x => unique = true ∧ UniquePathAddr h root k x) ∧
    ValidSubtree res.2 (d + k.length + 1) (some res.1) ∧
    (∀ x, InSubtree res.2 (d + k.length + 1) (some res.1) x → x < h.nextAddr → InSubtree h d root x) ∧
    (∀ q, lookup res.2 (some res.1) q = if q = k then some v else lookup h root q) := by
  induction k generalizing h d unique root with
  | nil =>
      have hv := treeAcyclicUnique_valid ht
      cases root with
      | none => rcases updatePersistent_spec h hb d none hv [] v with ⟨hb', hext, hv', hin, hlk⟩; exact ⟨hb', ⟨hext.1, fun x hx _ => hext.2 x hx id⟩, hv', hin, hlk⟩
      | some a => cases d with | zero => exact False.elim ht | succ d =>
          rcases ht with ⟨n, hc, hrc, hna, _, hch⟩; have hvCh := fun c => treeAcyclicUnique_valid (hch c)
          by_cases hu : unique && n.rc == 1
          · have hun : unique = true := (Bool.and_eq_true _ _ |>.mp hu).1
            have hrc1 : n.rc = 1 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hu).2
            simp only [updateCow, hc, hu, ↓reduceIte, List.length_nil, Nat.add_zero]
            have hChNe : ∀ c x, InSubtree h d (n.child c) x → (h.write a { n with val := some v }).cells x = h.cells x :=
              fun c x hx => by simp [Heap.write, show x ≠ a from fun heq => hna c (heq ▸ hx)]
            have hvCh' := fun c => validSubtree_frame (hvCh c) (hChNe c)
            refine ⟨write_bounded hb (hb a n hc) _,
              ⟨Nat.le_refl _, fun x _ hnp => by simp [Heap.write, show x ≠ a from fun heq => hnp ⟨hun, ⟨n, hc, hrc1, heq⟩⟩]⟩,
              ⟨{ n with val := some v }, by simp [Heap.write], hrc, fun c => validSubtree_mono (hvCh' c) (by omega)⟩, ?_, ?_⟩
            · intro x hx _; rcases hx with rfl | ⟨m, hm, c, hcx⟩
              · exact Or.inl rfl
              · simp [Heap.write] at hm; subst hm; exact Or.inr ⟨n, hc, c, (inSubtree_frame (hChNe c) x).mp (inSubtree_shrink (hvCh' c) hcx)⟩
            · intro q; cases q with
              | nil => simp [lookup, Heap.write]
              | cons c rest => simp [lookup, Heap.write, hc]; exact lookup_frame (hvCh c) (hChNe c) rest
          · rcases updatePersistent_spec h hb (d + 1) (some a) hv [] v with ⟨hb', hext, hv', hin, hlk⟩
            simp only [updateCow, hc, hu, Bool.false_eq_true, ↓reduceIte]; exact ⟨hb', ⟨hext.1, fun x hx _ => hext.2 x hx id⟩, hv', hin, hlk⟩
  | cons b rest ih =>
      have hv := treeAcyclicUnique_valid ht
      cases root with
      | none => rcases updatePersistent_spec h hb d none hv (b :: rest) v with ⟨hb', hext, hv', hin, hlk⟩; exact ⟨hb', ⟨hext.1, fun x hx _ => hext.2 x hx id⟩, hv', hin, hlk⟩
      | some a => cases d with | zero => exact False.elim ht | succ d =>
          rcases ht with ⟨n, hc, hrc, hna, hdisj, hch⟩; have hvCh := fun c => treeAcyclicUnique_valid (hch c)
          by_cases hu : unique && n.rc == 1
          · have hun : unique = true := (Bool.and_eq_true _ _ |>.mp hu).1
            have hrc1 : n.rc = 1 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hu).2
            have haLt : a < h.nextAddr := hb a n hc
            rcases ih h hb d true (n.child b) (hch b) with ⟨hb1, hmod1, hv1, hin1, hlk1⟩
            have haNotIn1 := fun haIn => hna b (hin1 a haIn haLt)
            have hOthNe1 : ∀ c, c ≠ b → ∀ x, InSubtree h d (n.child c) x → (updateCow h true (n.child b) rest v).2.cells x = h.cells x := by
              intro c hcb x hx; refine hmod1.2 x (inSubtree_lt_next hb (hvCh c) hx) ?_
              rintro ⟨_, hux⟩; rcases uniquePathAddr_rc1 hux with ⟨m1, hm1, hrcm1⟩
              rcases hdisj b c x (Ne.symm hcb) (uniquePathAddr_inSubtree (hvCh b) hux) hx with ⟨m2, hm2, hrcm2⟩
              rw [hm1] at hm2; injection hm2 with heq; subst heq; omega
            have h1ne2 : ∀ x, InSubtree (updateCow h true (n.child b) rest v).2 (d + rest.length + 1) (some (updateCow h true (n.child b) rest v).1) x →
                ((updateCow h true (n.child b) rest v).2.write a (n.setChild b (some (updateCow h true (n.child b) rest v).1))).cells x = (updateCow h true (n.child b) rest v).2.cells x :=
              fun x hx => by simp [Heap.write, show x ≠ a from fun heq => haNotIn1 (heq ▸ hx)]
            have hOthNe2 : ∀ c, c ≠ b → ∀ x, InSubtree h d (n.child c) x →
                ((updateCow h true (n.child b) rest v).2.write a (n.setChild b (some (updateCow h true (n.child b) rest v).1))).cells x = h.cells x :=
              fun c hcb x hx => by simp [Heap.write, show x ≠ a from fun heq => hna c (heq ▸ hx), hOthNe1 c hcb x hx]
            have hv1' := validSubtree_frame hv1 h1ne2
            have hvOth' := fun c hcb => validSubtree_frame (hvCh c) (hOthNe2 c hcb)
            simp only [updateCow, hc, hu, ↓reduceIte, List.length_cons]
            refine ⟨write_bounded hb1 (Nat.lt_of_lt_of_le haLt hmod1.1) _,
              ⟨hmod1.1, fun x hx hnp => by
                have hne : x ≠ a := fun heq => hnp ⟨hun, ⟨n, hc, hrc1, Or.inl heq⟩⟩
                have hnp1 : ¬ (true = true ∧ UniquePathAddr h (n.child b) rest x) := fun ⟨_, hux⟩ => hnp ⟨hun, ⟨n, hc, hrc1, Or.inr hux⟩⟩
                simp [Heap.write, hne, hmod1.2 x hx hnp1]⟩,
              ⟨n.setChild b (some (updateCow h true (n.child b) rest v).1), by simp [Heap.write], hrc, ?_⟩, ?_, ?_⟩
            · intro c; by_cases hcb : c = b
              · subst hcb; simpa [TrieNode.setChild] using validSubtree_mono hv1' (by omega)
              · simpa [TrieNode.setChild, hcb] using validSubtree_mono (hvOth' c hcb) (by omega)
            · intro x hx hlt; rcases hx with rfl | ⟨m, hm, c, hcx⟩
              · exact Or.inl rfl
              · simp [Heap.write] at hm; subst hm; by_cases hcb : c = b
                · subst hcb; simp only [TrieNode.setChild, ↓reduceIte] at hcx
                  exact Or.inr ⟨n, hc, c, hin1 x ((inSubtree_frame h1ne2 x).mp (inSubtree_shrink hv1' hcx)) hlt⟩
                · simp only [TrieNode.setChild, hcb, ↓reduceIte] at hcx
                  exact Or.inr ⟨n, hc, c, (inSubtree_frame (hOthNe2 c hcb) x).mp (inSubtree_shrink (hvOth' c hcb) hcx)⟩
            · intro q; cases q with
              | nil => simp [lookup, Heap.write, TrieNode.setChild, hc]
              | cons c r =>
                  have hwr : ((updateCow h true (n.child b) rest v).2.write a (n.setChild b (some (updateCow h true (n.child b) rest v).1))).cells a =
                      some (n.setChild b (some (updateCow h true (n.child b) rest v).1)) := by simp [Heap.write]
                  rw [lookup, hwr]; by_cases hcb : c = b
                  · subst hcb; simp only [TrieNode.setChild, ↓reduceIte, List.cons.injEq, true_and, lookup, hc]; exact (lookup_frame hv1 h1ne2 r).trans (hlk1 r)
                  · simp only [TrieNode.setChild, hcb, ↓reduceIte, List.cons.injEq, false_and, lookup, hc]; exact lookup_frame (hvCh c) (hOthNe2 c hcb) r
          · rcases updatePersistent_spec h hb (d + 1) (some a) hv (b :: rest) v with ⟨hb', hext, hv', hin, hlk⟩
            simp only [updateCow, hc, hu, Bool.false_eq_true, ↓reduceIte]; exact ⟨hb', ⟨hext.1, fun x hx _ => hext.2 x hx id⟩, hv', hin, hlk⟩

/-! ## Section 6: Main Soundness, Observational Equivalence & Safety Theorems -/
/-- Theorem 1: Pure persistent path-copying implements exact functional map update. -/
theorem updatePersistent_lookup_sound (h : Heap) (hb : HeapBounded h) (d : Nat) (root : Option Addr)
    (hv : ValidSubtree h d root) (k : Path) (v : Val) (q : Path) :
    lookup (updatePersistent h root k v).2 (some (updatePersistent h root k v).1) q = if q = k then some v else lookup h root q :=
  (updatePersistent_spec h hb d root hv k v).2.2.2.2 q
/-- Theorem 2: Beyond-Perceus COW-trie in-place update implements exact map update. -/
theorem updateCow_lookup_sound (h : Heap) (hb : HeapBounded h) (d : Nat) (unique : Bool) (root : Option Addr)
    (ht : TreeAcyclicUnique h d root) (k : Path) (v : Val) (q : Path) :
    lookup (updateCow h unique root k v).2 (some (updateCow h unique root k v).1) q = if q = k then some v else lookup h root q :=
  (updateCow_spec h hb d unique root ht k v).2.2.2.2 q
/-- Theorem 3: Observational equivalence with pure persistent allocation on all queries. -/
theorem updateCow_obs_equiv_persistent (h : Heap) (hb : HeapBounded h) (d : Nat) (unique : Bool) (root : Option Addr)
    (ht : TreeAcyclicUnique h d root) (k : Path) (v : Val) (q : Path) :
    lookup (updateCow h unique root k v).2 (some (updateCow h unique root k v).1) q =
    lookup (updatePersistent h root k v).2 (some (updatePersistent h root k v).1) q := by
  rw [updateCow_lookup_sound h hb d unique root ht k v q, updatePersistent_lookup_sound h hb d root (treeAcyclicUnique_valid ht) k v q]
/-- Theorem 4: Alias isolation for any external live snapshot disjoint from `UniquePathAddr`. -/
theorem updateCow_preserves_external_alias (h : Heap) (hb : HeapBounded h) (d dO : Nat) (unique : Bool)
    (root other : Option Addr) (ht : TreeAcyclicUnique h d root) (hvO : ValidSubtree h dO other) (k : Path) (v : Val)
    (hdisj : ∀ x, InSubtree h dO other x → unique = true → ¬ UniquePathAddr h root k x) (q : Path) :
    lookup (updateCow h unique root k v).2 other q = lookup h other q :=
  lookup_frame hvO (fun x hx => (updateCow_spec h hb d unique root ht k v).2.1.2 x (inSubtree_lt_next hb hvO hx) (fun ⟨hu, hux⟩ => hdisj x hx hu hux)) q
/-- Theorem 5: Zero dangling pointers across updated trie and all surviving external aliases. -/
theorem updateCow_no_dangling_pointers (h : Heap) (hb : HeapBounded h) (d dO : Nat) (unique : Bool)
    (root other : Option Addr) (ht : TreeAcyclicUnique h d root) (hvO : ValidSubtree h dO other) (k : Path) (v : Val)
    (hdisj : ∀ x, InSubtree h dO other x → unique = true → ¬ UniquePathAddr h root k x) :
    let res := updateCow h unique root k v
    HeapBounded res.2 ∧ ValidSubtree res.2 (d + k.length + 1) (some res.1) ∧ ValidSubtree res.2 dO other := by
  rcases updateCow_spec h hb d unique root ht k v with ⟨hb', hmod, hv', _, _⟩
  exact ⟨hb', hv', validSubtree_frame hvO (fun x hx => hmod.2 x (inSubtree_lt_next hb hvO hx) (fun ⟨hu, hux⟩ => hdisj x hx hu hux))⟩
/-- Theorem 6: Zero-allocation optimality along an existing `rc == 1` path. -/
theorem updateCow_zero_alloc_on_unique_path (h : Heap) (a : Addr) (k : Path) (v : Val) (hex : UniquePathExists h (some a) k) :
    (updateCow h true (some a) k v).1 = a ∧ (updateCow h true (some a) k v).2.nextAddr = h.nextAddr := by
  induction k generalizing h a with
  | nil => rcases hex with ⟨n, hc, hrc⟩; simp [updateCow, hc, hrc, Heap.write]
  | cons b rest ih =>
      rcases hex with ⟨n, hc, hrc, hsub⟩; cases hC : n.child b with
      | none => rw [hC] at hsub; simp [UniquePathExists] at hsub
      | some c =>
          rw [hC] at hsub; rcases ih h c hsub with ⟨_, hnext⟩
          rw [updateCow]; simp only [hc, hrc, Bool.and_self, beq_self_eq_true, ↓reduceIte, hC, Heap.write]; exact ⟨trivial, hnext⟩

/-! ## Section 7: Negative-Control Counterexample Theorems (Buggy Variants) -/
def updateBuggyIgnoreRc (h : Heap) (root : Option Addr) (k : Path) (v : Val) : Addr × Heap :=
  match root with
  | none => updatePersistent h none k v
  | some a => match h.cells a with
      | none => updatePersistent h none k v
      | some n => match k with
          | [] => (a, h.write a { n with val := some v })
          | b :: rest => let (newC, h1) := updateBuggyIgnoreRc h (n.child b) rest v; (a, h1.write a (n.setChild b (some newC)))
def updateBuggyShallowRc (h : Heap) (root : Option Addr) (k : Path) (v : Val) : Addr × Heap :=
  match root with
  | none => updatePersistent h none k v
  | some a => match h.cells a with
      | none => updatePersistent h none k v
      | some n => if n.rc == 1 then match k with
            | [] => (a, h.write a { n with val := some v })
            | b :: rest => let (newC, h1) := updateBuggyShallowRc h (n.child b) rest v; (a, h1.write a (n.setChild b (some newC)))
          else match k with
            | [] => h.alloc { rc := 1, val := some v, child := n.child }
            | b :: rest => let (newC, h1) := updateBuggyShallowRc h (n.child b) rest v
                           h1.alloc (({ rc := 1, val := n.val, child := n.child } : TrieNode).setChild b (some newC))
def updateBuggyFreeShared (h : Heap) (root : Option Addr) (k : Path) (v : Val) : Addr × Heap :=
  let (r', h') := updatePersistent h root k v; match root with | none => (r', h') | some a => (r', h'.free a)
/-- Theorem 7 (Negative Control 1): Ignoring `rc > 1` corrupts an aliased snapshot. -/
theorem neg_buggy_ignore_rc_corrupts_alias :
    ∃ (h : Heap) (root other : Addr), HeapBounded h ∧ ValidSubtree h 2 (some other) ∧ lookup h (some other) [] = some 10 ∧
      lookup (updateBuggyIgnoreRc h (some root) [] 99).2 (some other) [] ≠ lookup (updatePersistent h (some root) [] 99).2 (some other) [] := by
  let nd : TrieNode := { rc := 2, val := some 10, child := emptyChild }
  let h0 : Heap := { cells := fun a => if a = 0 then some nd else none, nextAddr := 1 }
  refine ⟨h0, 0, 0, ?_, ⟨nd, rfl, Nat.le_succ 1, fun _ => trivial⟩, rfl, by decide⟩
  intro a n ha; dsimp [h0] at ha; split at ha
  · rename_i heq; subst heq; exact Nat.zero_lt_one
  · contradiction
/-- Theorem 8 (Negative Control 2): Local `child.rc == 1` check under shared parent (`rc == 2`) corrupts snapshot. -/
theorem neg_buggy_shallow_rc_corrupts_shared_parent :
    ∃ (h : Heap) (parent : Addr), HeapBounded h ∧ ValidSubtree h 3 (some parent) ∧ lookup h (some parent) [false] = some 42 ∧
      lookup (updateBuggyShallowRc h (some parent) [false] 777).2 (some parent) [false] = some 777 ∧
      lookup (updateCow h true (some parent) [false] 777).2 (some parent) [false] = some 42 := by
  let child  : TrieNode := { rc := 1, val := some 42, child := emptyChild }
  let parent : TrieNode := { rc := 2, val := none, child := fun b => if b = false then some 0 else none }
  let h0 : Heap := { cells := fun a => if a = 0 then some child else if a = 1 then some parent else none, nextAddr := 2 }
  refine ⟨h0, 1, ?_, ?_, rfl, rfl, rfl⟩
  · intro a n ha; dsimp [h0] at ha; split at ha
    · rename_i heq; subst heq; decide
    · split at ha
      · rename_i heq; subst heq; decide
      · contradiction
  · refine ⟨parent, rfl, Nat.le_succ 1, fun b => ?_⟩
    cases b
    · exact ⟨child, rfl, Nat.le_refl 1, fun _ => trivial⟩
    · trivial
/-- Theorem 9 (Negative Control 3): Eagerly freeing shared root (`rc == 2`) creates dangling pointer. -/
theorem neg_buggy_free_shared_root_dangles :
    ∃ (h : Heap) (shared : Addr), ValidSubtree h 2 (some shared) ∧ lookup h (some shared) [] = some 5 ∧
      ¬ ValidSubtree (updateBuggyFreeShared h (some shared) [] 88).2 2 (some shared) ∧
      lookup (updateBuggyFreeShared h (some shared) [] 88).2 (some shared) [] = none := by
  let nd : TrieNode := { rc := 2, val := some 5, child := emptyChild }
  let h0 : Heap := { cells := fun a => if a = 0 then some nd else none, nextAddr := 1 }
  refine ⟨h0, 0, ⟨nd, rfl, Nat.le_succ 1, fun _ => trivial⟩, rfl, ?_, rfl⟩
  rintro ⟨n, hc, _⟩; simp [updateBuggyFreeShared, Heap.free] at hc

end ZedVerify.BeyondPerceusAliasingFreeInPlaceMapSound

#print axioms ZedVerify.BeyondPerceusAliasingFreeInPlaceMapSound.updatePersistent_lookup_sound
#print axioms ZedVerify.BeyondPerceusAliasingFreeInPlaceMapSound.updateCow_lookup_sound
#print axioms ZedVerify.BeyondPerceusAliasingFreeInPlaceMapSound.updateCow_obs_equiv_persistent
#print axioms ZedVerify.BeyondPerceusAliasingFreeInPlaceMapSound.updateCow_preserves_external_alias
#print axioms ZedVerify.BeyondPerceusAliasingFreeInPlaceMapSound.updateCow_no_dangling_pointers
#print axioms ZedVerify.BeyondPerceusAliasingFreeInPlaceMapSound.updateCow_zero_alloc_on_unique_path
#print axioms ZedVerify.BeyondPerceusAliasingFreeInPlaceMapSound.neg_buggy_ignore_rc_corrupts_alias
#print axioms ZedVerify.BeyondPerceusAliasingFreeInPlaceMapSound.neg_buggy_shallow_rc_corrupts_shared_parent
#print axioms ZedVerify.BeyondPerceusAliasingFreeInPlaceMapSound.neg_buggy_free_shared_root_dangles
