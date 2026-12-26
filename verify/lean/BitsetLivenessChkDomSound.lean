/-
  Wave 83 (`w83_lean_06_bitset_liveness_dom`) — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BitsetLivenessChkDomSound.lean

  O(N) 64-Bit Word-Packed Bitset Liveness & Cooper-Harvey-Kennedy Dominator Fixpoint Soundness:
  Formalizes Zed's 64-bit word-packed bitset dataflow engine and Cooper-Harvey-Kennedy (CHK)
  iterative dominator tree intersection (matching `chk_intersect`, `chk_block_idom`, and
  `cfg_compute_idom_chk` in `zed/backend/x64_full/ir_dom.zed` and `zed/selfhost/opt/fast_bitset_liveness_dom.zed`).

  Proves with zero trust (`lean --trust=0 -DwarningAsError=true`) and zero custom axioms:
    1. **64-Bit Word-Packed Bitset Isomorphism**: Word-packed `UInt64` arrays of `W` words
       (representing `W * 64` bits in `W = (N + 63) / 64 = O(N)` word operations) match
       exact finite-set empty, full, singleton, union (`|||`), intersection (`&&&`),
       difference (`&&& ~~~`), and subset (`(a &&& b) = a`) semantics, including exact
       equivalence of hardware shift-and-mask bit test `((w >>> bit) &&& 1) == 1` to
       `BitVec.getLsbD`.
    2. **Finite-Lattice Monotone Fixpoint Convergence**: A general finite-height Kleene /
       Knaster-Tarski iteration theorem proving that any monotone operator `F` on a
       partially ordered state space with bounded strict rank `≤ M` converges monotonically
       within `M` steps to the exact least fixpoint above `bot`.
    3. **Backward Bitset Liveness Soundness**: Applying the general theorem to the backward
       dataflow equations `LiveOut(b) = ⋃_{s ∈ succs(b)} LiveIn(s)` and
       `LiveIn(b) = Use(b) ∪ (LiveOut(b) \ Def(b))` proves exact bit-level fidelity to
       finite-set liveness, monotonicity, and bounded convergence to the exact least fixpoint.
    4. **Iterative Dominator Intersection & Path-Dominance Soundness**: Applying the dual
       lattice (reverse inclusion `⊇`) to `Dom(entry) = {entry}` and
       `Dom(b) = {b} ∪ ⋂_{p ∈ preds(b)} Dom(p)` proves monotone convergence to the exact
       least fixpoint in `⊇` (greatest fixpoint in `⊆`), and proves graph-theoretic path
       soundness: every block remaining in `domFix(b)` appears on every CFG path from
       `entry` to `b`.
    5. **Cooper-Harvey-Kennedy (CHK) Two-Finger `idom` Intersection Soundness**: Proves that
       `chkIntersect` on any valid RPO `idom` tree (`idom(0) = 0`, `idom(b) < b` for `b > 0`)
       terminates in `≤ b1 + b2` steps and computes the exact lowest common ancestor `lca`
       whose ancestor chain equals `Anc(b1) ∩ Anc(b2)`.
    6. **Constructive Negative Controls**: Four `decide`-checked counterexamples prove that
       breaking bitset difference complementation, dominator initialization, RPO acyclicity,
       or iteration convergence breaks soundness.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/BitsetLivenessChkDomSound.lean
-/

namespace ZedVerify.BitsetLivenessChkDomSound

/-! ## Section 1: 64-Bit Word-Packed Bitset Semantics & Exact Finite-Set Isomorphism -/

/-- Number of bits per machine word (`UInt64`). -/
def WORD_BITS : Nat := 64

/-- Number of 64-bit words required to cover `N` elements (`O(N)` words). -/
def wordCount (N : Nat) : Nat := (N + 63) / 64

theorem wordCount_covers (N : Nat) : N ≤ wordCount N * 64 := by
  unfold wordCount
  omega

theorem wordCount_linear (N : Nat) : wordCount N ≤ N + 1 := by
  unfold wordCount
  omega

/-- A 64-bit word-packed bitset of `W` machine words (`W * 64` bit capacity). -/
structure WordBitset (W : Nat) where
  words : Fin W → UInt64

theorem WordBitset.ext {W : Nat} {a b : WordBitset W}
    (h : ∀ w : Fin W, a.words w = b.words w) : a = b := by
  cases a
  cases b
  congr
  funext w
  exact h w

/-- Exact bit membership of index `i` in a `W`-word 64-bit packed bitset. -/
def bsMem {W : Nat} (bs : WordBitset W) (i : Nat) : Bool :=
  if h : i / 64 < W then
    (bs.words ⟨i / 64, h⟩).toBitVec.getLsbD (i % 64)
  else
    false

/-- Concrete hardware shift-and-mask bit test `((w >>> bit) &&& 1) == 1`. -/
def wordBitTest (w : UInt64) (bit : Nat) : Bool :=
  ((w >>> UInt64.ofNat bit) &&& (1 : UInt64)) == (1 : UInt64)

private theorem uint64_ofNat_toBitVec_mod64 (bit : Nat) (hb : bit < 64) :
    ((UInt64.ofNat bit).toBitVec % 64).toNat = bit := by
  have h1 : (UInt64.ofNat bit).toBitVec.toNat = bit := by
    change bit % 2 ^ 64 = bit
    exact Nat.mod_eq_of_lt (by omega)
  change ((UInt64.ofNat bit).toBitVec.toNat % (64 : BitVec 64).toNat) = bit
  rw [h1]
  have h64 : (64 : BitVec 64).toNat = 64 := by decide
  rw [h64]
  exact Nat.mod_eq_of_lt hb

/-- Hardware shift-and-mask bit test equals `BitVec.getLsbD` for all `bit < 64`. -/
theorem wordBitTest_eq_getLsbD (w : UInt64) (bit : Nat) (hb : bit < 64) :
    wordBitTest w bit = w.toBitVec.getLsbD bit := by
  unfold wordBitTest
  have hmod : ((UInt64.ofNat bit).toBitVec % 64).toNat = bit :=
    uint64_ofNat_toBitVec_mod64 bit hb
  have hlsb0 : (((w >>> UInt64.ofNat bit) &&& (1 : UInt64)).toBitVec).getLsbD 0 =
      w.toBitVec.getLsbD bit := by
    rw [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_one]
    rw [BitVec.getLsbD_and, BitVec.getLsbD_one]
    simp only [Nat.zero_lt_succ, decide_true, Bool.and_true]
    change (w.toBitVec >>> ((UInt64.ofNat bit).toBitVec % 64).toNat).getLsbD 0 = _
    rw [hmod, BitVec.getLsbD_ushiftRight, Nat.add_zero]
  have hlsb_pos : ∀ j : Nat, j > 0 → j < 64 →
      (((w >>> UInt64.ofNat bit) &&& (1 : UInt64)).toBitVec).getLsbD j = false := by
    intro j hj _
    rw [UInt64.toBitVec_and, UInt64.toBitVec_one, BitVec.getLsbD_and, BitVec.getLsbD_one]
    have hne : j ≠ 0 := by omega
    simp [hne]
  cases hbit : w.toBitVec.getLsbD bit
  · rw [hbit] at hlsb0
    have hzero : ((w >>> UInt64.ofNat bit) &&& (1 : UInt64)) = (0 : UInt64) := by
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [UInt64.toBitVec_zero, BitVec.getLsbD_zero]
      by_cases hj0 : j = 0
      · subst hj0; exact hlsb0
      · exact hlsb_pos j (by omega) hj
    rw [hzero]
    decide
  · rw [hbit] at hlsb0
    have hone : ((w >>> UInt64.ofNat bit) &&& (1 : UInt64)) = (1 : UInt64) := by
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [UInt64.toBitVec_one, BitVec.getLsbD_one]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.zero_lt_succ, decide_true, Bool.and_true]
        exact hlsb0
      · simp only [hj0, decide_false, Bool.and_false]
        exact hlsb_pos j (by omega) hj
    rw [hone]
    decide

/-- Word-packed empty bitset (`0` in all words). -/
def bsEmpty (W : Nat) : WordBitset W := ⟨fun _ => 0⟩

/-- Word-packed full bitset (`~~~0` in all words). -/
def bsFull (W : Nat) : WordBitset W := ⟨fun _ => ~~~(0 : UInt64)⟩

/-- Word-packed singleton bitset setting bit `x % 64` in word `x / 64`. -/
def bsSingleton (W : Nat) (x : Nat) : WordBitset W :=
  ⟨fun w => if w.val = x / 64 then (1 : UInt64) <<< UInt64.ofNat (x % 64) else 0⟩

/-- Word-packed bitwise OR (set union) in `W` word operations. -/
def bsUnion {W : Nat} (a b : WordBitset W) : WordBitset W :=
  ⟨fun w => a.words w ||| b.words w⟩

/-- Word-packed bitwise AND (set intersection) in `W` word operations. -/
def bsInter {W : Nat} (a b : WordBitset W) : WordBitset W :=
  ⟨fun w => a.words w &&& b.words w⟩

/-- Word-packed bitwise AND-NOT (set difference `a \ b`) in `W` word operations. -/
def bsDiff {W : Nat} (a b : WordBitset W) : WordBitset W :=
  ⟨fun w => a.words w &&& (~~~(b.words w))⟩

/-- Word-packed subset relation `(a &&& b) = a` across all `W` words. -/
def bsSubset {W : Nat} (a b : WordBitset W) : Prop :=
  ∀ w : Fin W, (a.words w &&& b.words w) = a.words w

/-- Reference finite-set representation (characteristic function `Nat → Bool`). -/
abbrev FinSet := Nat → Bool

def fsEmpty : FinSet := fun _ => false
def fsFull (N : Nat) : FinSet := fun i => decide (i < N)
def fsSingleton (N x : Nat) : FinSet := fun i => decide (i < N ∧ i = x)
def fsUnion (s t : FinSet) : FinSet := fun i => s i || t i
def fsInter (s t : FinSet) : FinSet := fun i => s i && t i
def fsDiff (s t : FinSet) : FinSet := fun i => s i && !(t i)
def fsSubset (s t : FinSet) : Prop := ∀ i, s i = true → t i = true

theorem bsEmpty_mem (W i : Nat) : bsMem (bsEmpty W) i = fsEmpty i := by
  unfold bsMem bsEmpty fsEmpty
  split
  · rw [UInt64.toBitVec_zero, BitVec.getLsbD_zero]
  · rfl

theorem bsFull_mem (W i : Nat) : bsMem (bsFull W) i = fsFull (W * 64) i := by
  unfold bsMem bsFull fsFull
  split
  · rename_i h
    have hi : i < W * 64 := by omega
    have hmod : i % 64 < 64 := Nat.mod_lt i (by omega)
    rw [UInt64.toBitVec_not, UInt64.toBitVec_zero, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    simp [hi, hmod]
  · rename_i h
    have hi : ¬ (i < W * 64) := by omega
    simp [hi]

theorem bsSingleton_mem (W x i : Nat) :
    bsMem (bsSingleton W x) i = fsSingleton (W * 64) x i := by
  unfold bsMem bsSingleton fsSingleton
  split
  · rename_i h
    have hi : i < W * 64 := by omega
    simp only [hi, true_and]
    by_cases hdiv : i / 64 = x / 64
    · simp only [hdiv, ↓reduceIte]
      rw [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_one]
      have hmodx : x % 64 < 64 := Nat.mod_lt x (by omega)
      have hsh : ((UInt64.ofNat (x % 64)).toBitVec % 64).toNat = x % 64 :=
        uint64_ofNat_toBitVec_mod64 (x % 64) hmodx
      change ((1#64) <<< ((UInt64.ofNat (x % 64)).toBitVec % 64).toNat).getLsbD (i % 64) = _
      rw [hsh, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      by_cases hmod_eq : i % 64 = x % 64
      · have hix : i = x := by omega
        simp [hmodx, hix]
      · have hix : i ≠ x := by omega
        by_cases hlt : i % 64 < x % 64
        · simp [hlt, hix]
        · have hsub : i % 64 - x % 64 ≠ 0 := by omega
          simp [hlt, hsub, hix]
    · simp only [hdiv, ↓reduceIte]
      rw [UInt64.toBitVec_zero, BitVec.getLsbD_zero]
      have hix : i ≠ x := by omega
      simp [hix]
  · rename_i h
    have hi : ¬ (i < W * 64) := by omega
    simp [hi]

/-- Exact finite-set union homomorphism for 64-bit word-packed `bsUnion`. -/
theorem bsUnion_mem {W : Nat} (a b : WordBitset W) (i : Nat) :
    bsMem (bsUnion a b) i = fsUnion (bsMem a) (bsMem b) i := by
  unfold bsMem bsUnion fsUnion
  by_cases h : i / 64 < W
  · simp only [h, ↓reduceDIte, UInt64.toBitVec_or, BitVec.getLsbD_or]
  · simp [h]

/-- Exact finite-set intersection homomorphism for 64-bit word-packed `bsInter`. -/
theorem bsInter_mem {W : Nat} (a b : WordBitset W) (i : Nat) :
    bsMem (bsInter a b) i = fsInter (bsMem a) (bsMem b) i := by
  unfold bsMem bsInter fsInter
  by_cases h : i / 64 < W
  · simp only [h, ↓reduceDIte, UInt64.toBitVec_and, BitVec.getLsbD_and]
  · simp [h]

/-- Exact finite-set difference homomorphism for 64-bit word-packed `bsDiff`. -/
theorem bsDiff_mem {W : Nat} (a b : WordBitset W) (i : Nat) :
    bsMem (bsDiff a b) i = fsDiff (bsMem a) (bsMem b) i := by
  unfold bsMem bsDiff fsDiff
  by_cases h : i / 64 < W
  · have hmod : i % 64 < 64 := Nat.mod_lt i (by omega)
    simp only [h, ↓reduceDIte, UInt64.toBitVec_and, UInt64.toBitVec_not,
      BitVec.getLsbD_and, BitVec.getLsbD_not, hmod, decide_true, Bool.true_and]
  · simp [h]

/-- Extensionality: two `W`-word bitsets with identical membership on `0 ..< W * 64` are equal. -/
theorem bsExt_of_mem_eq {W : Nat} {a b : WordBitset W}
    (h : ∀ i : Nat, i < W * 64 → bsMem a i = bsMem b i) : a = b := by
  apply WordBitset.ext
  intro w
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have idx_lt : w.val * 64 + j < W * 64 := by omega
  have hmem := h (w.val * 64 + j) idx_lt
  unfold bsMem at hmem
  have hdiv : (w.val * 64 + j) / 64 = w.val := by omega
  have hmod : (w.val * 64 + j) % 64 = j := by omega
  have hltW : (w.val * 64 + j) / 64 < W := by omega
  simp only [hltW, ↓reduceDIte, hmod] at hmem
  have hfin : (⟨(w.val * 64 + j) / 64, hltW⟩ : Fin W) = w := Fin.ext hdiv
  rw [hfin] at hmem
  exact hmem

/-- Exact equivalence between word-packed `bsSubset` and finite-set inclusion `fsSubset`. -/
theorem bsSubset_iff_fsSubset {W : Nat} (a b : WordBitset W) :
    bsSubset a b ↔ fsSubset (bsMem a) (bsMem b) := by
  constructor
  · intro hsub i ha
    unfold bsMem at ha ⊢
    split at ha
    · rename_i hlt
      simp only [hlt, ↓reduceDIte]
      have hw := hsub ⟨i / 64, hlt⟩
      have hbv : (a.words ⟨i / 64, hlt⟩ &&& b.words ⟨i / 64, hlt⟩).toBitVec.getLsbD (i % 64) =
          (a.words ⟨i / 64, hlt⟩).toBitVec.getLsbD (i % 64) := by
        rw [hw]
      rw [UInt64.toBitVec_and, BitVec.getLsbD_and, ha] at hbv
      simpa using hbv
    · contradiction
  · intro hsub w
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
    cases ha : (a.words w).toBitVec.getLsbD j
    · rfl
    · have hmemA : bsMem a (w.val * 64 + j) = true := by
        unfold bsMem
        have hdiv : (w.val * 64 + j) / 64 = w.val := by omega
        have hmod : (w.val * 64 + j) % 64 = j := by omega
        have hltW : (w.val * 64 + j) / 64 < W := by omega
        simp only [hltW, ↓reduceDIte, hmod]
        have hfin : (⟨(w.val * 64 + j) / 64, hltW⟩ : Fin W) = w := Fin.ext hdiv
        rw [hfin]
        exact ha
      have hmemB := hsub (w.val * 64 + j) hmemA
      unfold bsMem at hmemB
      have hdiv : (w.val * 64 + j) / 64 = w.val := by omega
      have hmod : (w.val * 64 + j) % 64 = j := by omega
      have hltW : (w.val * 64 + j) / 64 < W := by omega
      simp only [hltW, ↓reduceDIte, hmod] at hmemB
      have hfin : (⟨(w.val * 64 + j) / 64, hltW⟩ : Fin W) = w := Fin.ext hdiv
      rw [hfin] at hmemB
      simp [hmemB]

theorem bsSubset_refl {W : Nat} (a : WordBitset W) : bsSubset a a := by
  rw [bsSubset_iff_fsSubset]
  intro _ h; exact h

theorem bsSubset_trans {W : Nat} {a b c : WordBitset W}
    (hab : bsSubset a b) (hbc : bsSubset b c) : bsSubset a c := by
  rw [bsSubset_iff_fsSubset] at hab hbc ⊢
  intro i ha; exact hbc i (hab i ha)

theorem bsSubset_antisymm {W : Nat} {a b : WordBitset W}
    (hab : bsSubset a b) (hba : bsSubset b a) : a = b := by
  rw [bsSubset_iff_fsSubset] at hab hba
  apply bsExt_of_mem_eq
  intro i _
  cases ha : bsMem a i <;> cases hb : bsMem b i
  · rfl
  · exact absurd (hba i hb) (by rw [ha]; decide)
  · exact absurd (hab i ha) (by rw [hb]; decide)
  · rfl

theorem bsEmpty_subset {W : Nat} (a : WordBitset W) : bsSubset (bsEmpty W) a := by
  rw [bsSubset_iff_fsSubset]
  intro i h
  rw [bsEmpty_mem] at h
  contradiction

theorem bsSubset_full {W : Nat} (a : WordBitset W) : bsSubset a (bsFull W) := by
  rw [bsSubset_iff_fsSubset]
  intro i h
  rw [bsFull_mem]
  unfold bsMem at h
  split at h
  · rename_i hlt
    unfold fsFull
    simp [show i < W * 64 by omega]
  · contradiction

theorem bsUnion_mono {W : Nat} {a₁ a₂ b₁ b₂ : WordBitset W}
    (ha : bsSubset a₁ a₂) (hb : bsSubset b₁ b₂) :
    bsSubset (bsUnion a₁ b₁) (bsUnion a₂ b₂) := by
  rw [bsSubset_iff_fsSubset] at ha hb ⊢
  intro i h
  rw [bsUnion_mem] at h ⊢
  unfold fsUnion at h ⊢
  cases Bool.or_eq_true_iff.mp h with
  | inl h1 => exact Bool.or_eq_true_iff.mpr (Or.inl (ha i h1))
  | inr h2 => exact Bool.or_eq_true_iff.mpr (Or.inr (hb i h2))

theorem bsInter_mono {W : Nat} {a₁ a₂ b₁ b₂ : WordBitset W}
    (ha : bsSubset a₁ a₂) (hb : bsSubset b₁ b₂) :
    bsSubset (bsInter a₁ b₁) (bsInter a₂ b₂) := by
  rw [bsSubset_iff_fsSubset] at ha hb ⊢
  intro i h
  rw [bsInter_mem] at h ⊢
  unfold fsInter at h ⊢
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨ha i h1, hb i h2⟩

theorem bsDiff_mono_left {W : Nat} {a₁ a₂ b : WordBitset W}
    (ha : bsSubset a₁ a₂) : bsSubset (bsDiff a₁ b) (bsDiff a₂ b) := by
  rw [bsSubset_iff_fsSubset] at ha ⊢
  intro i h
  rw [bsDiff_mem] at h ⊢
  unfold fsDiff at h ⊢
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨ha i h1, h2⟩

/-! ### Exact Popcount & Strict Monotonicity on Subset Chains -/

/-- Exact number of set bits in `w` among bit positions `0 ..< k`. -/
def wordPopcountAux (w : UInt64) : Nat → Nat
  | 0 => 0
  | k + 1 => wordPopcountAux w k + if w.toBitVec.getLsbD k then 1 else 0

/-- Exact popcount of a 64-bit word. -/
def wordPopcount (w : UInt64) : Nat := wordPopcountAux w 64

private theorem wordPopcountAux_le (w : UInt64) (k : Nat) : wordPopcountAux w k ≤ k := by
  induction k with
  | zero => simp [wordPopcountAux]
  | succ k ih =>
    simp only [wordPopcountAux]
    cases w.toBitVec.getLsbD k <;> simp <;> omega

theorem wordPopcount_le (w : UInt64) : wordPopcount w ≤ 64 :=
  wordPopcountAux_le w 64

private theorem wordPopcountAux_mono {w₁ w₂ : UInt64} (k : Nat)
    (h : ∀ j, j < k → w₁.toBitVec.getLsbD j = true → w₂.toBitVec.getLsbD j = true) :
    wordPopcountAux w₁ k ≤ wordPopcountAux w₂ k := by
  induction k with
  | zero => simp [wordPopcountAux]
  | succ k ih =>
    simp only [wordPopcountAux]
    have ih' := ih (fun j hj => h j (by omega))
    have hk := h k (by omega)
    cases h1 : w₁.toBitVec.getLsbD k
    · cases w₂.toBitVec.getLsbD k <;> simp <;> omega
    · have h2 := hk h1
      simp [h2]
      omega

private theorem wordPopcountAux_strict_lt {w₁ w₂ : UInt64} (k j₀ : Nat)
    (h : ∀ j, j < k → w₁.toBitVec.getLsbD j = true → w₂.toBitVec.getLsbD j = true)
    (hj₀ : j₀ < k)
    (h0 : w₁.toBitVec.getLsbD j₀ = false) (h1 : w₂.toBitVec.getLsbD j₀ = true) :
    wordPopcountAux w₁ k < wordPopcountAux w₂ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [wordPopcountAux]
    have hle := wordPopcountAux_mono k (fun j hj => h j (by omega))
    by_cases heq : j₀ = k
    · subst heq
      simp [h0, h1]
      omega
    · have hlt := ih (fun j hj => h j (by omega)) (by omega)
      have hk := h k (by omega)
      cases h1k : w₁.toBitVec.getLsbD k
      · cases w₂.toBitVec.getLsbD k <;> simp <;> omega
      · have h2k := hk h1k
        simp [h2k]
        omega

/-- Total popcount of words `0 ..< k` in a `W`-word bitset. -/
def bsPopcountAux {W : Nat} (bs : WordBitset W) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    bsPopcountAux bs k + if h : k < W then wordPopcount (bs.words ⟨k, h⟩) else 0

/-- Exact total bit cardinality of a `W`-word bitset. -/
def bsPopcount {W : Nat} (bs : WordBitset W) : Nat := bsPopcountAux bs W

private theorem bsPopcountAux_le {W : Nat} (bs : WordBitset W) (k : Nat) :
    bsPopcountAux bs k ≤ k * 64 := by
  induction k with
  | zero => simp [bsPopcountAux]
  | succ k ih =>
    simp only [bsPopcountAux]
    split
    · rename_i h
      have hw := wordPopcount_le (bs.words ⟨k, h⟩)
      omega
    · omega

theorem bsPopcount_le {W : Nat} (bs : WordBitset W) : bsPopcount bs ≤ W * 64 :=
  bsPopcountAux_le bs W

private theorem bsPopcountAux_mono {W : Nat} {a b : WordBitset W} (k : Nat)
    (hsub : bsSubset a b) : bsPopcountAux a k ≤ bsPopcountAux b k := by
  induction k with
  | zero => simp [bsPopcountAux]
  | succ k ih =>
    simp only [bsPopcountAux]
    split
    · rename_i hlt
      have hw : wordPopcount (a.words ⟨k, hlt⟩) ≤ wordPopcount (b.words ⟨k, hlt⟩) := by
        apply wordPopcountAux_mono
        intro j _ ha
        have hEq := hsub ⟨k, hlt⟩
        have hbv : (a.words ⟨k, hlt⟩ &&& b.words ⟨k, hlt⟩).toBitVec.getLsbD j =
            (a.words ⟨k, hlt⟩).toBitVec.getLsbD j := by rw [hEq]
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, ha] at hbv
        simpa using hbv
      omega
    · omega

theorem bsPopcount_mono {W : Nat} {a b : WordBitset W} (hsub : bsSubset a b) :
    bsPopcount a ≤ bsPopcount b :=
  bsPopcountAux_mono W hsub

private theorem bsPopcountAux_strict_lt {W : Nat} {a b : WordBitset W} (k : Nat)
    (hsub : bsSubset a b) (w₀ : Fin W) (hw₀ : w₀.val < k)
    (hne : a.words w₀ ≠ b.words w₀) :
    bsPopcountAux a k < bsPopcountAux b k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [bsPopcountAux]
    have hle := bsPopcountAux_mono k hsub
    by_cases heq : w₀.val = k
    · have hltW : k < W := by omega
      simp only [hltW, ↓reduceDIte]
      have hfin : (⟨k, hltW⟩ : Fin W) = w₀ := Fin.ext heq.symm
      rw [hfin]
      have hword_sub : ∀ j, j < 64 →
          (a.words w₀).toBitVec.getLsbD j = true → (b.words w₀).toBitVec.getLsbD j = true := by
        intro j _ ha
        have hEq := hsub w₀
        have hbv : (a.words w₀ &&& b.words w₀).toBitVec.getLsbD j =
            (a.words w₀).toBitVec.getLsbD j := by rw [hEq]
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, ha] at hbv
        simpa using hbv
      have hex : ∃ j < 64,
          (a.words w₀).toBitVec.getLsbD j = false ∧ (b.words w₀).toBitVec.getLsbD j = true := by
        apply Classical.byContradiction
        intro hnone
        apply hne
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        cases ha : (a.words w₀).toBitVec.getLsbD j
        · cases hb : (b.words w₀).toBitVec.getLsbD j
          · rfl
          · exact absurd ⟨j, hj, ha, hb⟩ hnone
        · exact (hword_sub j hj ha).symm
      obtain ⟨j₀, hj₀, ha0, hb1⟩ := hex
      have hstrict : wordPopcount (a.words w₀) < wordPopcount (b.words w₀) :=
        wordPopcountAux_strict_lt 64 j₀ hword_sub hj₀ ha0 hb1
      omega
    · have hlt := ih (by omega)
      split
      · rename_i hltW
        have hw : wordPopcount (a.words ⟨k, hltW⟩) ≤ wordPopcount (b.words ⟨k, hltW⟩) := by
          apply wordPopcountAux_mono
          intro j _ ha
          have hEq := hsub ⟨k, hltW⟩
          have hbv : (a.words ⟨k, hltW⟩ &&& b.words ⟨k, hltW⟩).toBitVec.getLsbD j =
              (a.words ⟨k, hltW⟩).toBitVec.getLsbD j := by rw [hEq]
          rw [UInt64.toBitVec_and, BitVec.getLsbD_and, ha] at hbv
          simpa using hbv
        omega
      · omega

/-- Strict subset of a 64-bit word-packed bitset strictly increases exact popcount. -/
theorem bsPopcount_strict_lt {W : Nat} {a b : WordBitset W}
    (hsub : bsSubset a b) (hne : a ≠ b) : bsPopcount a < bsPopcount b := by
  have hex : ∃ w : Fin W, a.words w ≠ b.words w := by
    apply Classical.byContradiction
    intro hall
    apply hne
    apply WordBitset.ext
    intro w
    apply Classical.byContradiction
    intro hnw
    exact hall ⟨w, hnw⟩
  obtain ⟨w₀, hnw₀⟩ := hex
  exact bsPopcountAux_strict_lt W hsub w₀ w₀.isLt hnw₀

/-! ## Section 2: General Finite-Lattice Monotone Fixpoint Convergence -/

/-- `k`-fold application of operator `F` starting from `bot`. -/
def iterF {α : Type} (F : α → α) (bot : α) : Nat → α
  | 0 => bot
  | k + 1 => F (iterF F bot k)

/-- Ascending chain lemma: if `F` is monotone and `bot ⊑ F bot`, then `iterF F bot` is monotone. -/
theorem iterF_mono_step {α : Type} (le : α → α → Prop) (F : α → α) (bot : α)
    (hMono : ∀ x y, le x y → le (F x) (F y))
    (hBot : le bot (F bot)) :
    ∀ k, le (iterF F bot k) (iterF F bot (k + 1)) := by
  intro k
  induction k with
  | zero => exact hBot
  | succ k ih => exact hMono _ _ ih

/-- Once `iterF` reaches a fixpoint at step `k`, all subsequent iterations stay identical. -/
theorem iterF_fixpoint_stays {α : Type} (F : α → α) (bot : α) {k : Nat}
    (hfix : iterF F bot k = iterF F bot (k + 1)) :
    ∀ m, iterF F bot (k + m) = iterF F bot k := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    calc
      iterF F bot (k + (m + 1)) = F (iterF F bot (k + m)) := rfl
      _ = F (iterF F bot k) := by rw [ih]
      _ = iterF F bot (k + 1) := rfl
      _ = iterF F bot k := hfix.symm

/-- Every iteration before convergence strictly increases rank, so `k + 1 ≤ rank (iterF F bot (k + 1))`. -/
private theorem iterF_rank_lower_bound {α : Type} (le : α → α → Prop) (F : α → α) (bot : α)
    (rank : α → Nat)
    (hMono : ∀ x y, le x y → le (F x) (F y))
    (hBot : le bot (F bot))
    (hStrict : ∀ x y, le x y → x ≠ y → rank x < rank y) :
    ∀ k, iterF F bot k ≠ iterF F bot (k + 1) → k + 1 ≤ rank (iterF F bot (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro hne
    have hlt : rank (iterF F bot 0) < rank (iterF F bot (0 + 1)) :=
      hStrict (iterF F bot 0) (iterF F bot (0 + 1)) hBot hne
    omega
  | succ k ih =>
    intro hne
    have hne_prev : iterF F bot k ≠ iterF F bot (k + 1) := by
      intro heq
      apply hne
      calc
        iterF F bot (k + 1) = F (iterF F bot k) := rfl
        _ = F (iterF F bot (k + 1)) := by rw [heq]
        _ = iterF F bot ((k + 1) + 1) := rfl
    have hprev := ih hne_prev
    have hstep := iterF_mono_step le F bot hMono hBot (k + 1)
    have hlt : rank (iterF F bot (k + 1)) < rank (iterF F bot ((k + 1) + 1)) :=
      hStrict (iterF F bot (k + 1)) (iterF F bot ((k + 1) + 1)) hstep hne
    omega

/-- Bounded convergence theorem: within `M` steps (where `rank ≤ M`), `iterF` reaches an exact fixpoint. -/
theorem iterF_converges {α : Type} (le : α → α → Prop) (F : α → α) (bot : α)
    (rank : α → Nat) (M : Nat)
    (hMono : ∀ x y, le x y → le (F x) (F y))
    (hBot : le bot (F bot))
    (hBound : ∀ x, rank x ≤ M)
    (hStrict : ∀ x y, le x y → x ≠ y → rank x < rank y) :
    F (iterF F bot M) = iterF F bot M := by
  apply Classical.byContradiction
  intro hne
  have hne' : iterF F bot M ≠ iterF F bot (M + 1) := fun h => hne h.symm
  have hlb := iterF_rank_lower_bound le F bot rank hMono hBot hStrict M hne'
  have hub := hBound (iterF F bot (M + 1))
  omega

/-- Exact least-fixpoint optimality: for any pre-fixpoint `S` above `bot` (`F S ⊑ S`), `iterF F bot k ⊑ S`. -/
theorem iterF_le_prefixpoint {α : Type} (le : α → α → Prop) (F : α → α) (bot : α)
    (hTrans : ∀ x y z, le x y → le y z → le x z)
    (hMono : ∀ x y, le x y → le (F x) (F y))
    (S : α) (hBotS : le bot S) (hPre : le (F S) S) :
    ∀ k, le (iterF F bot k) S := by
  intro k
  induction k with
  | zero => exact hBotS
  | succ k ih =>
    exact hTrans (F (iterF F bot k)) (F S) S (hMono _ _ ih) hPre

/-! ## Section 3: Per-Block Bitset State Lattice & Backward Liveness Soundness -/

/-- Per-block `W`-word bitset assignment across `B` basic blocks. -/
abbrev BlockBitsets (B W : Nat) := Fin B → WordBitset W

/-- Pointwise subset ordering on per-block bitset maps. -/
def stateLe {B W : Nat} (s₁ s₂ : BlockBitsets B W) : Prop :=
  ∀ b : Fin B, bsSubset (s₁ b) (s₂ b)

theorem stateLe_refl {B W : Nat} (s : BlockBitsets B W) : stateLe s s :=
  fun b => bsSubset_refl (s b)

theorem stateLe_trans {B W : Nat} {s₁ s₂ s₃ : BlockBitsets B W}
    (h12 : stateLe s₁ s₂) (h23 : stateLe s₂ s₃) : stateLe s₁ s₃ :=
  fun b => bsSubset_trans (h12 b) (h23 b)

theorem stateLe_antisymm {B W : Nat} {s₁ s₂ : BlockBitsets B W}
    (h12 : stateLe s₁ s₂) (h21 : stateLe s₂ s₁) : s₁ = s₂ := by
  funext b
  exact bsSubset_antisymm (h12 b) (h21 b)

/-- Total popcount across blocks `0 ..< k`. -/
def statePopcountAux {B W : Nat} (s : BlockBitsets B W) : Nat → Nat
  | 0 => 0
  | k + 1 => statePopcountAux s k + if h : k < B then bsPopcount (s ⟨k, h⟩) else 0

/-- Exact total bit cardinality of a `B`-block, `W`-word bitset state. -/
def statePopcount {B W : Nat} (s : BlockBitsets B W) : Nat := statePopcountAux s B

private theorem statePopcountAux_le {B W : Nat} (s : BlockBitsets B W) (k : Nat) :
    statePopcountAux s k ≤ k * (W * 64) := by
  induction k with
  | zero => simp [statePopcountAux]
  | succ k ih =>
    simp only [statePopcountAux]
    split
    · rename_i h
      have hb := bsPopcount_le (s ⟨k, h⟩)
      have hmul : (k + 1) * (W * 64) = k * (W * 64) + W * 64 := Nat.succ_mul k (W * 64)
      omega
    · have hmul : (k + 1) * (W * 64) = k * (W * 64) + W * 64 := Nat.succ_mul k (W * 64)
      omega

theorem statePopcount_le {B W : Nat} (s : BlockBitsets B W) :
    statePopcount s ≤ B * (W * 64) :=
  statePopcountAux_le s B

private theorem statePopcountAux_mono {B W : Nat} {s₁ s₂ : BlockBitsets B W} (k : Nat)
    (h : stateLe s₁ s₂) : statePopcountAux s₁ k ≤ statePopcountAux s₂ k := by
  induction k with
  | zero => simp [statePopcountAux]
  | succ k ih =>
    simp only [statePopcountAux]
    split
    · rename_i hlt
      have hb := bsPopcount_mono (h ⟨k, hlt⟩)
      omega
    · omega

private theorem statePopcountAux_strict_lt {B W : Nat} {s₁ s₂ : BlockBitsets B W} (k : Nat)
    (h : stateLe s₁ s₂) (b₀ : Fin B) (hb₀ : b₀.val < k) (hne : s₁ b₀ ≠ s₂ b₀) :
    statePopcountAux s₁ k < statePopcountAux s₂ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [statePopcountAux]
    have hle := statePopcountAux_mono k h
    by_cases heq : b₀.val = k
    · have hltB : k < B := by omega
      simp only [hltB, ↓reduceDIte]
      have hfin : (⟨k, hltB⟩ : Fin B) = b₀ := Fin.ext heq.symm
      rw [hfin]
      have hstrict := bsPopcount_strict_lt (h b₀) hne
      omega
    · have hlt := ih (by omega)
      split
      · rename_i hltB
        have hb := bsPopcount_mono (h ⟨k, hltB⟩)
        omega
      · omega

theorem statePopcount_strict_lt {B W : Nat} {s₁ s₂ : BlockBitsets B W}
    (h : stateLe s₁ s₂) (hne : s₁ ≠ s₂) : statePopcount s₁ < statePopcount s₂ := by
  have hex : ∃ b : Fin B, s₁ b ≠ s₂ b := by
    apply Classical.byContradiction
    intro hall
    apply hne
    funext b
    apply Classical.byContradiction
    intro hnb
    exact hall ⟨b, hnb⟩
  obtain ⟨b₀, hnb₀⟩ := hex
  exact statePopcountAux_strict_lt B h b₀ b₀.isLt hnb₀

/-- CFG liveness specification over `B` basic blocks and `W`-word (`W * 64` vreg) bitsets. -/
structure LiveCfg (B W : Nat) where
  succs : Fin B → List (Fin B)
  useSet : Fin B → WordBitset W
  defSet : Fin B → WordBitset W

/-- Bitset union folded over a list of successor blocks. -/
def foldUnion {B W : Nat} (s : BlockBitsets B W) : List (Fin B) → WordBitset W
  | [] => bsEmpty W
  | b :: bs => bsUnion (s b) (foldUnion s bs)

theorem foldUnion_mem {B W : Nat} (s : BlockBitsets B W) (bs : List (Fin B)) (v : Nat) :
    bsMem (foldUnion s bs) v = true ↔ ∃ b ∈ bs, bsMem (s b) v = true := by
  induction bs with
  | nil =>
    simp [foldUnion, bsEmpty_mem, fsEmpty]
  | cons b bs ih =>
    simp only [foldUnion, bsUnion_mem, fsUnion, Bool.or_eq_true_iff, ih]
    constructor
    · intro h
      cases h with
      | inl hb => exact ⟨b, List.mem_cons_self, hb⟩
      | inr hrest =>
        obtain ⟨b', hb', hm⟩ := hrest
        exact ⟨b', List.mem_cons_of_mem b hb', hm⟩
    · intro h
      obtain ⟨b', hb', hm⟩ := h
      cases List.mem_cons.mp hb' with
      | inl heq => subst heq; exact Or.inl hm
      | inr hrest => exact Or.inr ⟨b', hrest, hm⟩

theorem foldUnion_mono {B W : Nat} {s₁ s₂ : BlockBitsets B W}
    (h : stateLe s₁ s₂) (bs : List (Fin B)) :
    bsSubset (foldUnion s₁ bs) (foldUnion s₂ bs) := by
  induction bs with
  | nil => exact bsSubset_refl _
  | cons b bs ih => exact bsUnion_mono (h b) ih

/-- Live-out bitset of block `b`: `⋃_{s ∈ succs(b)} LiveIn(s)`. -/
def liveOut {B W : Nat} (cfg : LiveCfg B W) (s : BlockBitsets B W) (b : Fin B) : WordBitset W :=
  foldUnion s (cfg.succs b)

/-- Single backward liveness transfer step: `LiveIn'(b) = Use(b) ∪ (LiveOut(b) \ Def(b))`. -/
def liveStep {B W : Nat} (cfg : LiveCfg B W) (s : BlockBitsets B W) : BlockBitsets B W :=
  fun b => bsUnion (cfg.useSet b) (bsDiff (liveOut cfg s b) (cfg.defSet b))

/-- Bottom liveness state (`LiveIn(b) = ∅` for all `b`). -/
def liveBot (B W : Nat) : BlockBitsets B W := fun _ => bsEmpty W

/-- Exact set-theoretic characterization of one word-packed backward liveness transfer step. -/
theorem liveStep_mem_iff {B W : Nat} (cfg : LiveCfg B W) (s : BlockBitsets B W)
    (b : Fin B) (v : Nat) :
    bsMem (liveStep cfg s b) v = true ↔
      bsMem (cfg.useSet b) v = true ∨
      ((∃ succ ∈ cfg.succs b, bsMem (s succ) v = true) ∧ bsMem (cfg.defSet b) v = false) := by
  unfold liveStep liveOut
  rw [bsUnion_mem, fsUnion, Bool.or_eq_true_iff, bsDiff_mem, fsDiff, Bool.and_eq_true_iff]
  rw [foldUnion_mem]
  simp only [Bool.not_eq_true']

/-- Backward liveness transfer is monotone on the bitset state lattice. -/
theorem liveStep_mono {B W : Nat} (cfg : LiveCfg B W) {s₁ s₂ : BlockBitsets B W}
    (h : stateLe s₁ s₂) : stateLe (liveStep cfg s₁) (liveStep cfg s₂) := by
  intro b
  exact bsUnion_mono (bsSubset_refl _) (bsDiff_mono_left (foldUnion_mono h (cfg.succs b)))

/-- Converged liveness fixpoint computed in `B * (W * 64)` monotone iterations from `⊥`. -/
def liveFix {B W : Nat} (cfg : LiveCfg B W) : BlockBitsets B W :=
  iterF (liveStep cfg) (liveBot B W) (B * (W * 64))

/-- Liveness iteration ascends monotonically at every step. -/
theorem liveIter_monotone {B W : Nat} (cfg : LiveCfg B W) (k : Nat) :
    stateLe (iterF (liveStep cfg) (liveBot B W) k)
            (iterF (liveStep cfg) (liveBot B W) (k + 1)) :=
  iterF_mono_step stateLe (liveStep cfg) (liveBot B W)
    (fun _ _ h => liveStep_mono cfg h)
    (fun _ => bsEmpty_subset _) k

/-- Bounded convergence of word-packed bitset liveness to an exact fixpoint. -/
theorem liveFix_is_fixpoint {B W : Nat} (cfg : LiveCfg B W) :
    liveStep cfg (liveFix cfg) = liveFix cfg :=
  iterF_converges stateLe (liveStep cfg) (liveBot B W) statePopcount (B * (W * 64))
    (fun _ _ h => liveStep_mono cfg h)
    (fun _ => bsEmpty_subset _)
    statePopcount_le
    (fun _ _ h hne => statePopcount_strict_lt h hne)

/-- Optimality: `liveFix cfg` is the exact least fixpoint of the backward liveness equations. -/
theorem liveFix_is_least_fixpoint {B W : Nat} (cfg : LiveCfg B W)
    (S : BlockBitsets B W) (hPre : stateLe (liveStep cfg S) S) :
    stateLe (liveFix cfg) S :=
  iterF_le_prefixpoint stateLe (liveStep cfg) (liveBot B W)
    (fun _ _ _ => stateLe_trans)
    (fun _ _ h => liveStep_mono cfg h)
    S (fun b => bsEmpty_subset (S b)) hPre (B * (W * 64))

/-! ## Section 4: Iterative Dominator Intersection & Path-Dominance Soundness -/

/-- Control-flow graph specified by entry block and predecessor lists over `B` blocks. -/
structure DomCfg (B : Nat) where
  entry : Fin B
  preds : Fin B → List (Fin B)

/-- Dual (reverse-inclusion) lattice order for dominator iteration: `d₁ ⊑_dom d₂ ↔ ∀ b, d₂(b) ⊆ d₁(b)`. -/
def domLe {B W : Nat} (d₁ d₂ : BlockBitsets B W) : Prop :=
  stateLe d₂ d₁

theorem domLe_refl {B W : Nat} (d : BlockBitsets B W) : domLe d d := stateLe_refl d

theorem domLe_trans {B W : Nat} {d₁ d₂ d₃ : BlockBitsets B W}
    (h12 : domLe d₁ d₂) (h23 : domLe d₂ d₃) : domLe d₁ d₃ :=
  stateLe_trans h23 h12

/-- Complemented rank `B * (W * 64) - statePopcount d`, strictly increasing as dominator sets shrink. -/
def domRank {B W : Nat} (d : BlockBitsets B W) : Nat :=
  B * (W * 64) - statePopcount d

theorem domRank_le {B W : Nat} (d : BlockBitsets B W) : domRank d ≤ B * (W * 64) :=
  Nat.sub_le _ _

theorem domRank_strict_lt {B W : Nat} {d₁ d₂ : BlockBitsets B W}
    (h : domLe d₁ d₂) (hne : d₁ ≠ d₂) : domRank d₁ < domRank d₂ := by
  unfold domRank
  have hlt := statePopcount_strict_lt h (Ne.symm hne)
  have hle1 := statePopcount_le d₁
  omega

/-- Bitset intersection folded over a list of predecessor blocks (identity: `bsFull W`). -/
def foldInter {B W : Nat} (d : BlockBitsets B W) : List (Fin B) → WordBitset W
  | [] => bsFull W
  | p :: ps => bsInter (d p) (foldInter d ps)

theorem foldInter_mem {B W : Nat} (d : BlockBitsets B W) (ps : List (Fin B))
    (v : Nat) (hv : v < W * 64) :
    bsMem (foldInter d ps) v = true ↔ ∀ p ∈ ps, bsMem (d p) v = true := by
  induction ps with
  | nil =>
    simp [foldInter, bsFull_mem, fsFull, hv]
  | cons p ps ih =>
    simp only [foldInter, bsInter_mem, fsInter, Bool.and_eq_true_iff, ih]
    constructor
    · intro ⟨hp, hrest⟩ q hq
      cases List.mem_cons.mp hq with
      | inl heq => subst heq; exact hp
      | inr hq' => exact hrest q hq'
    · intro hall
      exact ⟨hall p List.mem_cons_self, fun q hq => hall q (List.mem_cons_of_mem p hq)⟩

theorem foldInter_mono {B W : Nat} {d₁ d₂ : BlockBitsets B W}
    (h : stateLe d₁ d₂) (ps : List (Fin B)) :
    bsSubset (foldInter d₁ ps) (foldInter d₂ ps) := by
  induction ps with
  | nil => exact bsSubset_refl _
  | cons p ps ih => exact bsInter_mono (h p) ih

/-- Standard dominator initialization: `Dom(entry) = {entry}`, `Dom(b) = All` for `b ≠ entry`. -/
def domInit {B : Nat} (W : Nat) (entry : Fin B) : BlockBitsets B W :=
  fun b => if b = entry then bsSingleton W entry.val else bsFull W

/-- Single iterative dominator intersection step:
    `Dom'(entry) = {entry}`, `Dom'(b) = {b} ∪ ⋂_{p ∈ preds(b)} Dom(p)` for `b ≠ entry`. -/
def domStep {B : Nat} (cfg : DomCfg B) (W : Nat) (d : BlockBitsets B W) : BlockBitsets B W :=
  fun b =>
    if b = cfg.entry then
      bsSingleton W cfg.entry.val
    else
      bsUnion (bsSingleton W b.val) (foldInter d (cfg.preds b))

/-- Exact set-theoretic characterization of one word-packed dominator intersection step. -/
theorem domStep_mem_iff {B : Nat} (cfg : DomCfg B) (W : Nat) (d : BlockBitsets B W)
    (b : Fin B) (hb : b ≠ cfg.entry) (v : Nat) (hv : v < W * 64) :
    bsMem (domStep cfg W d b) v = true ↔
      v = b.val ∨ ∀ p ∈ cfg.preds b, bsMem (d p) v = true := by
  unfold domStep
  simp only [hb, ↓reduceIte]
  rw [bsUnion_mem, fsUnion, Bool.or_eq_true_iff, bsSingleton_mem, fsSingleton, foldInter_mem d _ v hv]
  simp [hv]

/-- Dominator intersection transfer is monotone under reverse inclusion `domLe`. -/
theorem domStep_mono {B : Nat} (cfg : DomCfg B) (W : Nat) {d₁ d₂ : BlockBitsets B W}
    (h : domLe d₁ d₂) : domLe (domStep cfg W d₁) (domStep cfg W d₂) := by
  intro b
  unfold domStep
  split
  · exact bsSubset_refl _
  · exact bsUnion_mono (bsSubset_refl _) (foldInter_mono h (cfg.preds b))

/-- Initial state `domInit` is below `domStep cfg W domInit` in `domLe` (sets only shrink). -/
theorem domInit_le_step {B : Nat} (cfg : DomCfg B) (W : Nat) :
    domLe (domInit W cfg.entry) (domStep cfg W (domInit W cfg.entry)) := by
  intro b
  unfold domInit domStep
  split
  · exact bsSubset_refl _
  · exact bsSubset_full _

/-- Converged dominator fixpoint after `B * (W * 64)` monotone iterations from `domInit`. -/
def domFix {B : Nat} (cfg : DomCfg B) (W : Nat) : BlockBitsets B W :=
  iterF (domStep cfg W) (domInit W cfg.entry) (B * (W * 64))

/-- Iterative dominator sets shrink monotonically (ascend in `domLe`) at every pass. -/
theorem domIter_monotone {B : Nat} (cfg : DomCfg B) (W : Nat) (k : Nat) :
    domLe (iterF (domStep cfg W) (domInit W cfg.entry) k)
          (iterF (domStep cfg W) (domInit W cfg.entry) (k + 1)) :=
  iterF_mono_step domLe (domStep cfg W) (domInit W cfg.entry)
    (fun _ _ h => domStep_mono cfg W h)
    (domInit_le_step cfg W) k

/-- Bounded convergence of word-packed iterative dominator intersection to an exact fixpoint. -/
theorem domFix_is_fixpoint {B : Nat} (cfg : DomCfg B) (W : Nat) :
    domStep cfg W (domFix cfg W) = domFix cfg W :=
  iterF_converges domLe (domStep cfg W) (domInit W cfg.entry) domRank (B * (W * 64))
    (fun _ _ h => domStep_mono cfg W h)
    (domInit_le_step cfg W)
    domRank_le
    (fun _ _ h hne => domRank_strict_lt h hne)

/-- Optimality: `domFix cfg W` is the exact least fixpoint in `domLe` (greatest fixpoint in `⊆`). -/
theorem domFix_is_least_fixpoint {B : Nat} (cfg : DomCfg B) (W : Nat)
    (S : BlockBitsets B W)
    (hInit : domLe (domInit W cfg.entry) S)
    (hPre : domLe (domStep cfg W S) S) :
    domLe (domFix cfg W) S :=
  iterF_le_prefixpoint domLe (domStep cfg W) (domInit W cfg.entry)
    (fun _ _ _ => domLe_trans)
    (fun _ _ h => domStep_mono cfg W h)
    S hInit hPre (B * (W * 64))

/-! ### Graph-Theoretic Path-Dominance Soundness -/

/-- A valid CFG execution path from `cfg.entry` to block `b` (stored in reverse, head = `b`). -/
inductive CfgPath {B : Nat} (cfg : DomCfg B) : Fin B → List (Fin B) → Prop where
  | entry : CfgPath cfg cfg.entry [cfg.entry]
  | step {p b : Fin B} {path : List (Fin B)} :
      CfgPath cfg p path → p ∈ cfg.preds b → CfgPath cfg b (b :: path)

/-- Graph-theoretic soundness: every block `d` in `domFix cfg W b` lies on EVERY path from `entry` to `b`. -/
theorem domFix_sound_on_paths {B : Nat} (cfg : DomCfg B) (W : Nat)
    {b : Fin B} {path : List (Fin B)} (hpath : CfgPath cfg b path) :
    ∀ d : Fin B, d.val < W * 64 → bsMem (domFix cfg W b) d.val = true → d ∈ path := by
  induction hpath with
  | entry =>
    intro d hd hmem
    have hfix := domFix_is_fixpoint cfg W
    have hmem' : bsMem (domStep cfg W (domFix cfg W) cfg.entry) d.val = true := by
      rw [hfix]; exact hmem
    unfold domStep at hmem'
    simp only [↓reduceIte, bsSingleton_mem, fsSingleton, decide_eq_true_eq] at hmem'
    have heq : d = cfg.entry := Fin.ext hmem'.2
    subst heq
    exact List.mem_cons_self
  | @step p b path _ hp ih =>
    intro d hd hmem
    by_cases hbe : b = cfg.entry
    · subst hbe
      have hfix := domFix_is_fixpoint cfg W
      have hmem' : bsMem (domStep cfg W (domFix cfg W) cfg.entry) d.val = true := by
        rw [hfix]; exact hmem
      unfold domStep at hmem'
      simp only [↓reduceIte, bsSingleton_mem, fsSingleton, decide_eq_true_eq] at hmem'
      have heq : d = cfg.entry := Fin.ext hmem'.2
      subst heq
      exact List.mem_cons_self
    · have hfix := domFix_is_fixpoint cfg W
      have hmem' : bsMem (domStep cfg W (domFix cfg W) b) d.val = true := by
        rw [hfix]; exact hmem
      rw [domStep_mem_iff cfg W (domFix cfg W) b hbe d.val hd] at hmem'
      cases hmem' with
      | inl heq =>
        have hdb : d = b := Fin.ext heq
        subst hdb
        exact List.mem_cons_self
      | inr hall =>
        exact List.mem_cons_of_mem b (ih d hd (hall p hp))

/-! ## Section 5: Cooper-Harvey-Kennedy (CHK) `idom` Tree Intersection Soundness -/

/-- Valid RPO immediate-dominator tree matching `zed/backend/x64_full/ir_dom.zed`:
    root is `0` (`idom 0 = 0`) and every non-root `b > 0` has strictly smaller `idom b < b`. -/
structure RpoIdomTree (B : Nat) where
  idom : Fin B → Nat
  root_zero : ∀ h : 0 < B, idom ⟨0, h⟩ = 0
  strict_dec : ∀ b : Fin B, b.val > 0 → idom b < b.val

/-- Parent of node `b` inside an `RpoIdomTree B` (guaranteed `< B`). -/
def RpoIdomTree.parent {B : Nat} (T : RpoIdomTree B) (b : Fin B) : Fin B :=
  if h0 : b.val = 0 then b
  else ⟨T.idom b, Nat.lt_trans (T.strict_dec b (by omega)) b.isLt⟩

theorem RpoIdomTree.parent_val_lt {B : Nat} (T : RpoIdomTree B) (b : Fin B) (hb : b.val > 0) :
    (T.parent b).val < b.val := by
  unfold RpoIdomTree.parent
  have hne : b.val ≠ 0 := by omega
  simp only [hne, ↓reduceDIte]
  exact T.strict_dec b hb

theorem RpoIdomTree.parent_val_eq {B : Nat} (T : RpoIdomTree B) (b : Fin B) (hb : b.val > 0) :
    (T.parent b).val = T.idom b := by
  unfold RpoIdomTree.parent
  have hne : b.val ≠ 0 := by omega
  simp only [hne, ↓reduceDIte]

/-- Bounded Cooper-Harvey-Kennedy two-finger LCA walk matching `chk_intersect` in `ir_dom.zed`. -/
def chkIntersect (B : Nat) (idom : Fin B → Nat) (f1 f2 : Nat) : Nat → Option Nat
  | 0 => if f1 == f2 then some f1 else none
  | fuel + 1 =>
    if f1 == f2 then
      some f1
    else if f1 > f2 then
      if h : f1 < B then
        let nf := idom ⟨f1, h⟩
        if nf < f1 then chkIntersect B idom nf f2 fuel else none
      else none
    else
      if h : f2 < B then
        let nf := idom ⟨f2, h⟩
        if nf < f2 then chkIntersect B idom f1 nf fuel else none
      else none

/-- Ancestor relation in an RPO `idom` tree (reflexive-transitive closure of `T.parent`). -/
inductive IsAnc {B : Nat} (T : RpoIdomTree B) : Fin B → Fin B → Prop where
  | refl (b : Fin B) : IsAnc T b b
  | step {a b : Fin B} (hb : b.val > 0) (h : IsAnc T a (T.parent b)) : IsAnc T a b

theorem IsAnc.trans {B : Nat} {T : RpoIdomTree B} {a b c : Fin B}
    (hab : IsAnc T a b) (hbc : IsAnc T b c) : IsAnc T a c := by
  induction hbc with
  | refl => exact hab
  | step hb _ ih => exact IsAnc.step hb ih

/-- Every ancestor `a` of `b` has RPO index `a.val ≤ b.val`. -/
theorem IsAnc.le_val {B : Nat} {T : RpoIdomTree B} {a b : Fin B} (h : IsAnc T a b) :
    a.val ≤ b.val := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step b' hb _ ih =>
    have hlt := T.parent_val_lt b' hb
    omega

/-- Strict ancestor step: if `IsAnc T a b` and `a.val < b.val`, then `IsAnc T a (T.parent b)`. -/
theorem IsAnc.of_lt {B : Nat} {T : RpoIdomTree B} {a b : Fin B}
    (h : IsAnc T a b) (hlt : a.val < b.val) : IsAnc T a (T.parent b) := by
  cases h with
  | refl => omega
  | step _ hpar => exact hpar

/-- Termination & exact LCA correctness of `chkIntersect` within `b1.val + b2.val` steps. -/
theorem chkIntersect_sound_and_terminates {B : Nat} (T : RpoIdomTree B) :
    ∀ (fuel : Nat) (b1 b2 : Fin B), b1.val + b2.val ≤ fuel →
      ∃ lca : Fin B,
        chkIntersect B T.idom b1.val b2.val fuel = some lca.val ∧
        IsAnc T lca b1 ∧
        IsAnc T lca b2 ∧
        (∀ c : Fin B, IsAnc T c b1 → IsAnc T c b2 → IsAnc T c lca) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b1 b2 hle
    have h1 : b1.val = 0 := by omega
    have h2 : b2.val = 0 := by omega
    have heq : b1 = b2 := Fin.ext (by omega)
    subst heq
    refine ⟨b1, ?_, IsAnc.refl b1, IsAnc.refl b1, fun c hc _ => hc⟩
    simp [chkIntersect]
  | succ fuel ih =>
    intro b1 b2 hle
    by_cases heq : b1.val = b2.val
    · have hfin : b1 = b2 := Fin.ext heq
      subst hfin
      refine ⟨b1, ?_, IsAnc.refl b1, IsAnc.refl b1, fun c hc _ => hc⟩
      simp [chkIntersect]
    · by_cases hgt : b1.val > b2.val
      · have hb1_pos : b1.val > 0 := by omega
        have hdec : T.idom b1 < b1.val := T.strict_dec b1 hb1_pos
        let p1 := T.parent b1
        have hp1_val : p1.val = T.idom b1 := T.parent_val_eq b1 hb1_pos
        have hfuel' : p1.val + b2.val ≤ fuel := by omega
        obtain ⟨lca, hres, hanc1, hanc2, hlca⟩ := ih p1 b2 hfuel'
        refine ⟨lca, ?_, IsAnc.step hb1_pos hanc1, hanc2, ?_⟩
        · unfold chkIntersect
          have hbeq : (b1.val == b2.val) = false := beq_false_of_ne heq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hgt, b1.isLt, ↓reduceDIte]
          have hfin1 : (⟨b1.val, b1.isLt⟩ : Fin B) = b1 := rfl
          rw [hfin1]
          simp only [hdec, ↓reduceIte]
          rw [← hp1_val]
          exact hres
        · intro c hc1 hc2
          have hc_le : c.val ≤ b2.val := hc2.le_val
          have hc_lt : c.val < b1.val := by omega
          exact hlca c (hc1.of_lt hc_lt) hc2
      · have hgt2 : b2.val > b1.val := by omega
        have hb2_pos : b2.val > 0 := by omega
        have hdec : T.idom b2 < b2.val := T.strict_dec b2 hb2_pos
        let p2 := T.parent b2
        have hp2_val : p2.val = T.idom b2 := T.parent_val_eq b2 hb2_pos
        have hfuel' : b1.val + p2.val ≤ fuel := by omega
        obtain ⟨lca, hres, hanc1, hanc2, hlca⟩ := ih b1 p2 hfuel'
        refine ⟨lca, ?_, hanc1, IsAnc.step hb2_pos hanc2, ?_⟩
        · unfold chkIntersect
          have hbeq : (b1.val == b2.val) = false := beq_false_of_ne heq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hgt, b2.isLt, ↓reduceDIte]
          have hfin2 : (⟨b2.val, b2.isLt⟩ : Fin B) = b2 := rfl
          rw [hfin2]
          simp only [hdec, ↓reduceIte]
          rw [← hp2_val]
          exact hres
        · intro c hc1 hc2
          have hc_le : c.val ≤ b1.val := hc1.le_val
          have hc_lt : c.val < b2.val := by omega
          exact hlca c hc1 (hc2.of_lt hc_lt)

/-- Exact dominator-chain intersection equivalence: `Anc(lca) = Anc(b1) ∩ Anc(b2)`. -/
theorem chkIntersect_ancestors_eq_inter {B : Nat} (T : RpoIdomTree B)
    (b1 b2 : Fin B) :
    ∃ lca : Fin B,
      chkIntersect B T.idom b1.val b2.val (b1.val + b2.val) = some lca.val ∧
      ∀ c : Fin B, IsAnc T c lca ↔ (IsAnc T c b1 ∧ IsAnc T c b2) := by
  obtain ⟨lca, hres, h1, h2, hmax⟩ :=
    chkIntersect_sound_and_terminates T (b1.val + b2.val) b1 b2 (Nat.le_refl _)
  refine ⟨lca, hres, fun c => ⟨fun hc => ⟨hc.trans h1, hc.trans h2⟩, fun ⟨hc1, hc2⟩ => hmax c hc1 hc2⟩⟩

/-! ## Section 6: Constructive Negative-Control Counterexamples (`by decide`) -/

/-- Negative Control 1 (Missing Bitwise Complement in `bsDiff`):
    Using `a &&& b` instead of `a &&& (~~~b)` computes intersection instead of set difference
    and disagrees with `fsDiff` on concrete 64-bit words `a = 0b1101`, `b = 0b0100`. -/
def negWordA : WordBitset 1 := ⟨fun _ => (13 : UInt64)⟩
def negWordB : WordBitset 1 := ⟨fun _ => (4 : UInt64)⟩
def negBuggyDiff (a b : WordBitset 1) : WordBitset 1 := ⟨fun w => a.words w &&& b.words w⟩

theorem neg_control_1_buggy_diff_diverges :
    bsMem (bsDiff negWordA negWordB) 2 = false ∧
    bsMem (negBuggyDiff negWordA negWordB) 2 = true ∧
    bsMem (bsDiff negWordA negWordB) 2 ≠ bsMem (negBuggyDiff negWordA negWordB) 2 := by
  decide

/-- Negative Control 2 (Wrong Dominator Initialization with `bsEmpty`):
    On a 2-block chain `0 -> 1`, initializing `Dom(1) = ∅` instead of `bsFull` violates
    monotonicity (`domInit ⊑ domStep domInit`) because `0` is absent from `negEmptyDomInit(1)`
    even though `domStep` requires `0 ∈ Dom(1)`. -/
def chain2DomCfg : DomCfg 2 :=
  { entry := ⟨0, by decide⟩
    preds := fun b => if b.val = 0 then [] else [⟨0, by decide⟩] }

def negEmptyDomInit : BlockBitsets 2 1 :=
  fun b => if b.val = 0 then bsSingleton 1 0 else bsEmpty 1

theorem neg_control_2_wrong_dom_init_misses_entry :
    let badStep1 := domStep chain2DomCfg 1 negEmptyDomInit
    let goodStep1 := domStep chain2DomCfg 1 (domInit 1 chain2DomCfg.entry)
    bsMem (badStep1 ⟨1, by decide⟩) 0 = true ∧
    bsMem (negEmptyDomInit ⟨1, by decide⟩) 0 = false ∧
    bsMem (goodStep1 ⟨1, by decide⟩) 0 = true ∧
    bsMem (domInit 1 chain2DomCfg.entry ⟨1, by decide⟩) 0 = true := by
  decide

/-- Negative Control 3 (Non-RPO Cyclic `idom` Fails Closed in `chkIntersect`):
    If `idom` violates strict RPO decrease (`idom[1] = 2`, `idom[2] = 1`), walking from
    `(2, 0)` reaches `(1, 0)` where `idom[1] = 2 ≥ 1`, so `chkIntersect` immediately
    rejects the non-decreasing link and returns `none` (failing closed, matching `ir_dom.zed`
    falling back to Lengauer-Tarjan). -/
def cyclicIdom : Fin 3 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

theorem neg_control_3_cyclic_idom_fails_closed :
    chkIntersect 3 cyclicIdom 2 0 10 = none := by
  decide

/-- Negative Control 4 (Premature Iteration Stop Leaves Incomplete Liveness):
    On a 3-block linear chain `0 -> 1 -> 2` where vreg `5` is used in block `2` and
    redefined nowhere, stopping after 1 iteration leaves vreg `5` absent from `LiveIn(0)`,
    whereas 3 iterations propagate vreg `5` to `LiveIn(0)`. -/
def chain3LiveCfg : LiveCfg 3 1 :=
  { succs := fun b =>
      if b.val = 0 then [⟨1, by decide⟩]
      else if b.val = 1 then [⟨2, by decide⟩]
      else []
    useSet := fun b => if b.val = 2 then bsSingleton 1 5 else bsEmpty 1
    defSet := fun _ => bsEmpty 1 }

theorem neg_control_4_premature_stop_incomplete_liveness :
    let after1 := iterF (liveStep chain3LiveCfg) (liveBot 3 1) 1
    let after3 := iterF (liveStep chain3LiveCfg) (liveBot 3 1) 3
    bsMem (after1 ⟨0, by decide⟩) 5 = false ∧
    bsMem (after3 ⟨0, by decide⟩) 5 = true ∧
    bsMem (after1 ⟨0, by decide⟩) 5 ≠ bsMem (after3 ⟨0, by decide⟩) 5 := by
  decide

/-! ## Section 7: Master Soundness Theorem -/

/-- Master Soundness Theorem for Wave 83 (`w83_lean_06_bitset_liveness_dom`):
    Certifies end-to-end soundness of 64-bit word-packed bitset operations, backward
    bitset liveness least-fixpoint convergence, iterative dominator intersection
    least-fixpoint convergence (under reverse inclusion `⊇`) with graph-theoretic path
    soundness, and Cooper-Harvey-Kennedy two-finger `idom` tree intersection equivalence. -/
theorem bitset_liveness_chk_dom_master_sound :
    -- (1) Exact 64-bit word-packed union, intersection, difference & hardware bit test
    (∀ (W : Nat) (a b : WordBitset W) (i : Nat),
      bsMem (bsUnion a b) i = fsUnion (bsMem a) (bsMem b) i ∧
      bsMem (bsInter a b) i = fsInter (bsMem a) (bsMem b) i ∧
      bsMem (bsDiff a b) i = fsDiff (bsMem a) (bsMem b) i) ∧
    (∀ (w : UInt64) (bit : Nat), bit < 64 → wordBitTest w bit = w.toBitVec.getLsbD bit) ∧
    -- (2) Backward bitset liveness: monotone convergence to exact least fixpoint
    (∀ (B W : Nat) (cfg : LiveCfg B W),
      liveStep cfg (liveFix cfg) = liveFix cfg ∧
      ∀ S, stateLe (liveStep cfg S) S → stateLe (liveFix cfg) S) ∧
    -- (3) Iterative dominator intersection: monotone convergence to exact least fixpoint (in `⊇`)
    --     and graph-theoretic path dominance soundness
    (∀ (B W : Nat) (cfg : DomCfg B),
      domStep cfg W (domFix cfg W) = domFix cfg W ∧
      (∀ S, domLe (domInit W cfg.entry) S → domLe (domStep cfg W S) S → domLe (domFix cfg W) S) ∧
      (∀ {b : Fin B} {path : List (Fin B)}, CfgPath cfg b path →
        ∀ d : Fin B, d.val < W * 64 → bsMem (domFix cfg W b) d.val = true → d ∈ path)) ∧
    -- (4) Cooper-Harvey-Kennedy two-finger `idom` intersection computes exact LCA & chain intersection
    (∀ (B : Nat) (T : RpoIdomTree B) (b1 b2 : Fin B),
      ∃ lca : Fin B,
        chkIntersect B T.idom b1.val b2.val (b1.val + b2.val) = some lca.val ∧
        ∀ c : Fin B, IsAnc T c lca ↔ (IsAnc T c b1 ∧ IsAnc T c b2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W a b i
    exact ⟨bsUnion_mem a b i, bsInter_mem a b i, bsDiff_mem a b i⟩
  · intro w bit hb
    exact wordBitTest_eq_getLsbD w bit hb
  · intro B W cfg
    exact ⟨liveFix_is_fixpoint cfg, liveFix_is_least_fixpoint cfg⟩
  · intro B W cfg
    exact ⟨domFix_is_fixpoint cfg W, domFix_is_least_fixpoint cfg W,
      fun hpath => domFix_sound_on_paths cfg W hpath⟩
  · intro B T b1 b2
    exact chkIntersect_ancestors_eq_inter T b1 b2

end ZedVerify.BitsetLivenessChkDomSound

#print axioms ZedVerify.BitsetLivenessChkDomSound.bitset_liveness_chk_dom_master_sound
