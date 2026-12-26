/-
  Wave 94 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Kintex7BramEccSecDedSound.lean

  Xilinx Kintex-7 `RAMB36E1` (72, 64) Extended Hamming SEC/DED ECC Soundness:
  Formalizes and machine-proves the parity-check matrix construction, systematic
  encoder/decoder, error classification (`SBITERR` / `DBITERR`), minimum Hamming
  distance (`d_min = 4`), and 512×72 Simple Dual Port (SDP) `RAMB36E1` memory
  semantics for Kintex-7 Block RAM Error Correction Code (UG473):

    1. Generic GF(2) linear XOR-fold and syndrome algebra over `BitVec`:
       linearity (`syndromeOf_xor`), single-bit delta (`syndromeOf_singleBit`),
       1-bit and 2-bit flip syndrome identities (`syndromeOf_flipBit`,
       `syndromeOf_flipTwoBits`), and bit-flip involutivity/commutativity.
    2. General SEC/DED parity-check matrix theory (`SecDedMatrix n`):
       any 8-row parity-check matrix whose columns are pairwise distinct and have
       overall-parity bit 7 set (`H_7 = 1`) guarantees:
       - every 1-bit flip produces a non-zero, pairwise-unique syndrome with
         overall parity = 1 (`single_flip_syndrome_ne_zero`,
         `single_flip_syndrome_unique`, `single_flip_overall_parity_true`);
       - every 2-bit flip produces a non-zero syndrome with overall parity = 0,
         disjoint from every 1-bit syndrome (`double_flip_syndrome_ne_zero`,
         `double_flip_overall_parity_false`,
         `double_flip_syndrome_disjoint_from_single`);
       - minimum Hamming distance `d_min >= 4` (`nonZero_codeword_weight_ge_four`,
         `codewords_hammingDistance_ge_four`).
    3. Concrete Xilinx Kintex-7 `RAMB36E1` (72, 64) systematic extended Hamming
       construction (`colK7`, `ramb36Matrix`, `dataPos`, `hammingParityPos`,
       `overallParityPos`, `encodeK7`, `decodeK7`):
       - 64 data positions (`DI[63:0]`), 7 Hamming parity positions (`P0..P6` at
         `2^0..2^6`), and 1 overall parity position (`P7` at bit 0) form an exact
         disjoint partition of `Fin 72`;
       - algebraic encoding validity (`syndromeK7_encodeK7_eq_zero`) and exact
         data preservation (`extractData_encodeK7`) for all `2^64` data words;
       - exact 1-bit error recovery (`decodeK7_single_bit_exact_recovery`) across
         all 72 codeword bits (both data and parity bits);
       - guaranteed 2-bit error detection (`decodeK7_double_bit_detected`) across
         all `72 * 71 / 2 = 2556` distinct bit pairs;
       - tightness witness showing `d_min = 4` (`k7_min_hamming_distance_tight_4`).
    4. 512×72 SDP `RAMB36E1` memory array model with `SBITERR`, `DBITERR`,
       `ECCPARITY`, `RDADDRECC`, fault injection, frame isolation, and master
       end-to-end theorem (`master_ramb36e1_ecc_sec_ded_sound`).
    5. Concrete positive witnesses and 4 constructive negative-control
       counterexamples:
       - CE1: Omitting overall parity (`P7`, 7-bit Hamming only) aliases 2-bit
         flips onto 1-bit syndromes and miscorrects a third bit.
       - CE2: A 3-bit flip aliases onto a 1-bit syndrome (exact SEC/DED boundary).
       - CE3: Duplicate parity-matrix columns break 1-bit syndrome uniqueness and
         cause wrong-bit correction.
       - CE4: A zero column causes silent data corruption on a 1-bit flip.
    6. Zero-trust kernel axiom audits via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Kintex7BramEccSecDedSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Kintex7BramEccSecDedSound.lean
-/

namespace ZedVerify.Kintex7BramEccSecDedSound

/-! ## Section 1: Generic GF(2) XOR-Fold & Linear Syndrome Algebra -/

theorem bv_zero_xor {m : Nat} (x : BitVec m) : (0 : BitVec m) ^^^ x = x :=
  BitVec.zero_xor

theorem bv_xor_zero {m : Nat} (x : BitVec m) : x ^^^ (0 : BitVec m) = x :=
  BitVec.xor_zero

theorem bv_xor_self {m : Nat} (x : BitVec m) : x ^^^ x = (0 : BitVec m) :=
  BitVec.xor_self

theorem bv_getLsbD_zero {m : Nat} (i : Nat) : (0 : BitVec m).getLsbD i = false :=
  BitVec.getLsbD_zero

/-- XOR-fold a `BitVec m`-valued function over all indices `Fin n`. -/
def xorFold {n m : Nat} (f : Fin n → BitVec m) : BitVec m :=
  (List.finRange n).foldl (fun acc i => acc ^^^ f i) 0

theorem foldl_xor_shift {α : Type} {m : Nat} (f : α → BitVec m) (xs : List α) (init : BitVec m) :
    xs.foldl (fun acc x => acc ^^^ f x) init =
    init ^^^ xs.foldl (fun acc x => acc ^^^ f x) 0 := by
  induction xs generalizing init with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.foldl_cons, bv_zero_xor]
    rw [ih (init ^^^ f x), ih (f x), BitVec.xor_assoc]

theorem foldl_xor_zero {α : Type} {m : Nat} (f : α → BitVec m) (xs : List α)
    (h : ∀ x ∈ xs, f x = 0) :
    xs.foldl (fun acc x => acc ^^^ f x) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx : f x = 0 := h x (by simp)
    rw [hx, bv_zero_xor]
    exact ih (fun y hy => h y (by simp [hy]))

theorem foldl_xor_add {α : Type} {m : Nat} (f g : α → BitVec m) (xs : List α) :
    xs.foldl (fun acc x => acc ^^^ (f x ^^^ g x)) 0 =
    xs.foldl (fun acc x => acc ^^^ f x) 0 ^^^ xs.foldl (fun acc x => acc ^^^ g x) 0 := by
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.foldl_cons, bv_zero_xor]
    rw [foldl_xor_shift (fun y => f y ^^^ g y) xs (f x ^^^ g x)]
    rw [foldl_xor_shift f xs (f x), foldl_xor_shift g xs (g x)]
    rw [ih]
    have hswap : ∀ (a b c d : BitVec m), (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
      intro a b c d
      rw [BitVec.xor_assoc, ← BitVec.xor_assoc b c d, BitVec.xor_comm b c,
          BitVec.xor_assoc c b d, ← BitVec.xor_assoc]
    exact hswap (f x) (g x) _ _

theorem foldl_xor_single {α : Type} [DecidableEq α] {m : Nat}
    (xs : List α) (k : α) (v : BitVec m) (hnodup : xs.Nodup) (hmem : k ∈ xs) :
    xs.foldl (fun acc x => acc ^^^ if x = k then v else 0) 0 = v := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons, bv_zero_xor]
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hx_not_mem, hnodup_xs⟩
    by_cases hxk : x = k
    · subst hxk
      simp only [↓reduceIte]
      rw [foldl_xor_shift (fun y => if y = x then v else 0) xs v]
      have hrest : xs.foldl (fun acc y => acc ^^^ if y = x then v else 0) 0 = 0 := by
        apply foldl_xor_zero
        intro y hy
        have hne : y ≠ x := fun h => hx_not_mem (h ▸ hy)
        simp [hne]
      rw [hrest, bv_xor_zero]
    · simp only [hxk, ↓reduceIte]
      have hmem_xs : k ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hxk
        · exact h
      exact ih hnodup_xs hmem_xs

theorem xorFold_add {n m : Nat} (f g : Fin n → BitVec m) :
    xorFold (fun i => f i ^^^ g i) = xorFold f ^^^ xorFold g :=
  foldl_xor_add f g (List.finRange n)

theorem xorFold_zero {n m : Nat} (f : Fin n → BitVec m) (h : ∀ i, f i = 0) :
    xorFold f = 0 :=
  foldl_xor_zero f (List.finRange n) (fun i _ => h i)

theorem xorFold_single {n m : Nat} (k : Fin n) (v : BitVec m) :
    xorFold (fun i => if i = k then v else 0) = v :=
  foldl_xor_single (List.finRange n) k v (List.nodup_finRange n) (List.mem_finRange k)

theorem foldl_xor_getLsbD {α : Type} {m : Nat} (f : α → BitVec m) (xs : List α) (r : Nat) :
    (xs.foldl (fun acc x => acc ^^^ f x) 0).getLsbD r =
    xs.foldl (fun acc x => xor acc ((f x).getLsbD r)) false := by
  suffices ∀ (init : BitVec m),
      (xs.foldl (fun acc x => acc ^^^ f x) init).getLsbD r =
      xs.foldl (fun acc x => xor acc ((f x).getLsbD r)) (init.getLsbD r) by
    simpa [bv_getLsbD_zero] using this 0
  induction xs with
  | nil => intro init; rfl
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons]
    rw [ih (init ^^^ f x), BitVec.getLsbD_xor]

theorem xorFold_getLsbD {n m : Nat} (f : Fin n → BitVec m) (r : Nat) :
    (xorFold f).getLsbD r =
    (List.finRange n).foldl (fun acc i => xor acc ((f i).getLsbD r)) false :=
  foldl_xor_getLsbD f (List.finRange n) r

/-- Unit basis vector with a single `1` at bit position `i`. -/
def singleBit {n : Nat} (i : Fin n) : BitVec n :=
  BitVec.ofNat n (1 <<< i.val)

theorem nat_testBit_one_of_pos (k : Nat) (hk : k ≠ 0) : Nat.testBit 1 k = false := by
  cases k with
  | zero => exact absurd rfl hk
  | succ d =>
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (d + 1) ≥ 2 := by
      have : 2 ^ d ≥ 1 := Nat.one_le_pow d 2 (by decide)
      omega
    have hdiv : 1 / 2 ^ (d + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]

theorem singleBit_getLsbD {n : Nat} (i : Fin n) (j : Fin n) :
    (singleBit i).getLsbD j.val = decide (j = i) := by
  simp only [singleBit, BitVec.getLsbD_ofNat]
  have hj : j.val < n := j.isLt
  simp only [hj, decide_true, Bool.true_and]
  rw [Nat.testBit_shiftLeft]
  by_cases hji : j.val = i.val
  · have heq : j = i := Fin.ext hji
    subst heq
    simp
  · have hne : j ≠ i := fun h => hji (congrArg Fin.val h)
    simp only [hne, decide_false]
    by_cases hge : i.val ≤ j.val
    · have hpos : j.val - i.val ≠ 0 := by omega
      simp [hge, nat_testBit_one_of_pos (j.val - i.val) hpos]
    · simp [hge]

theorem singleBit_ne_zero {n : Nat} (i : Fin n) : singleBit i ≠ 0 := by
  intro h
  have hbit := congrArg (fun x => x.getLsbD i.val) h
  rw [singleBit_getLsbD, bv_getLsbD_zero] at hbit
  simp at hbit

/-- Flip a single bit at position `i` in codeword `w`. -/
def flipBit {n : Nat} (w : BitVec n) (i : Fin n) : BitVec n :=
  w ^^^ singleBit i

/-- Flip two bit positions `i` and `j` in codeword `w`. -/
def flipTwoBits {n : Nat} (w : BitVec n) (i j : Fin n) : BitVec n :=
  flipBit (flipBit w i) j

theorem flipBit_involutive {n : Nat} (w : BitVec n) (i : Fin n) :
    flipBit (flipBit w i) i = w := by
  simp [flipBit, BitVec.xor_assoc]

theorem flipBit_comm {n : Nat} (w : BitVec n) (i j : Fin n) :
    flipBit (flipBit w i) j = flipBit (flipBit w j) i := by
  simp only [flipBit]
  rw [BitVec.xor_assoc, BitVec.xor_comm (singleBit i) (singleBit j), ← BitVec.xor_assoc]

/-- Linear syndrome `H · w` over GF(2) for column-indexed parity-check matrix `H`. -/
def syndromeOf {n m : Nat} (H : Fin n → BitVec m) (w : BitVec n) : BitVec m :=
  xorFold (fun j => if w.getLsbD j.val then H j else 0)

theorem syndromeOf_zero {n m : Nat} (H : Fin n → BitVec m) :
    syndromeOf H 0 = 0 := by
  apply xorFold_zero
  intro j
  simp

theorem syndromeOf_xor {n m : Nat} (H : Fin n → BitVec m) (w1 w2 : BitVec n) :
    syndromeOf H (w1 ^^^ w2) = syndromeOf H w1 ^^^ syndromeOf H w2 := by
  unfold syndromeOf
  have hfun : (fun j : Fin n => if (w1 ^^^ w2).getLsbD j.val then H j else 0) =
      (fun j : Fin n => (if w1.getLsbD j.val then H j else 0) ^^^
                        (if w2.getLsbD j.val then H j else 0)) := by
    funext j
    rw [BitVec.getLsbD_xor]
    cases w1.getLsbD j.val <;> cases w2.getLsbD j.val <;> simp
  rw [hfun, xorFold_add]

theorem syndromeOf_singleBit {n m : Nat} (H : Fin n → BitVec m) (i : Fin n) :
    syndromeOf H (singleBit i) = H i := by
  unfold syndromeOf
  have hfun : (fun j : Fin n => if (singleBit i).getLsbD j.val then H j else 0) =
      (fun j : Fin n => if j = i then H i else 0) := by
    funext j
    rw [singleBit_getLsbD]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hfun, xorFold_single]

theorem syndromeOf_flipBit {n m : Nat} (H : Fin n → BitVec m) (w : BitVec n) (i : Fin n) :
    syndromeOf H (flipBit w i) = syndromeOf H w ^^^ H i := by
  rw [flipBit, syndromeOf_xor, syndromeOf_singleBit]

theorem syndromeOf_flipTwoBits {n m : Nat} (H : Fin n → BitVec m) (w : BitVec n) (i j : Fin n) :
    syndromeOf H (flipTwoBits w i j) = syndromeOf H w ^^^ H i ^^^ H j := by
  rw [flipTwoBits, syndromeOf_flipBit, syndromeOf_flipBit]

/-- Hamming weight (popcount) of an `n`-bit word. -/
def hammingWeight {n : Nat} (w : BitVec n) : Nat :=
  (List.finRange n).countP (fun j => w.getLsbD j.val)

/-- Hamming distance between two `n`-bit words. -/
def hammingDistance {n : Nat} (a b : BitVec n) : Nat :=
  hammingWeight (a ^^^ b)

theorem foldl_xor_bool_eq_countP_mod2 {α : Type} (p : α → Bool) (xs : List α) :
    xs.foldl (fun acc x => xor acc (p x)) false = decide (xs.countP p % 2 = 1) := by
  suffices ∀ (init : Bool),
      xs.foldl (fun acc x => xor acc (p x)) init =
      xor init (decide (xs.countP p % 2 = 1)) by
    simpa using this false
  induction xs with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, List.countP_cons]
    rw [ih (xor init (p x))]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Nat.add_zero]
    · simp only [↓reduceIte]
      have hmod : decide ((xs.countP p + 1) % 2 = 1) = !(decide (xs.countP p % 2 = 1)) := by
        by_cases h1 : xs.countP p % 2 = 1
        · have h2 : (xs.countP p + 1) % 2 = 0 := by omega
          simp [h1, h2]
        · have h2 : (xs.countP p + 1) % 2 = 1 := by omega
          simp [h1, h2]
      rw [hmod]
      cases init <;> cases decide (xs.countP p % 2 = 1) <;> rfl

theorem hammingWeight_eq_zero_iff {n : Nat} (w : BitVec n) :
    hammingWeight w = 0 ↔ w = 0 := by
  constructor
  · intro hw
    unfold hammingWeight at hw
    rw [List.countP_eq_zero] at hw
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hfalse := hw ⟨j, hj⟩ (List.mem_finRange ⟨j, hj⟩)
    simp only [Bool.not_eq_true] at hfalse
    rw [bv_getLsbD_zero]
    exact hfalse
  · intro hw
    subst hw
    unfold hammingWeight
    rw [List.countP_eq_zero]
    intro j _
    simp

theorem exists_unique_of_countP_eq_one {α : Type} (p : α → Bool) (xs : List α)
    (h1 : xs.countP p = 1) :
    ∃ b, b ∈ xs ∧ p b = true ∧ ∀ y ∈ xs, p y = true → y = b := by
  induction xs with
  | nil => simp at h1
  | cons y ys ih =>
    simp only [List.countP_cons] at h1
    cases hpy : p y
    · simp only [hpy, Bool.false_eq_true, ↓reduceIte] at h1
      rcases ih h1 with ⟨b, hb, hpb, hall⟩
      refine ⟨b, List.mem_cons_of_mem _ hb, hpb, ?_⟩
      intro z hz hpz
      rcases List.mem_cons.mp hz with rfl | hz'
      · rw [hpy] at hpz; cases hpz
      · exact hall z hz' hpz
    · simp only [hpy, ↓reduceIte] at h1
      have h0 : ys.countP p = 0 := by omega
      rw [List.countP_eq_zero] at h0
      refine ⟨y, List.mem_cons_self, hpy, ?_⟩
      intro z hz hpz
      rcases List.mem_cons.mp hz with rfl | hz'
      · rfl
      · exact absurd hpz (h0 z hz')

theorem exists_pair_of_countP_eq_two {α : Type} (p : α → Bool) (xs : List α)
    (hnodup : xs.Nodup) (h2 : xs.countP p = 2) :
    ∃ a b, a ∈ xs ∧ b ∈ xs ∧ a ≠ b ∧ p a = true ∧ p b = true ∧
      ∀ x ∈ xs, p x = true → x = a ∨ x = b := by
  induction xs with
  | nil => simp at h2
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hx_not_mem, hnodup_xs⟩
    simp only [List.countP_cons] at h2
    cases hpx : p x
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte] at h2
      rcases ih hnodup_xs h2 with ⟨a, b, ha, hb, hab, hpa, hpb, hall⟩
      refine ⟨a, b, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hab, hpa, hpb, ?_⟩
      intro y hy hpy
      rcases List.mem_cons.mp hy with rfl | hy'
      · rw [hpx] at hpy; cases hpy
      · exact hall y hy' hpy
    · simp only [hpx, ↓reduceIte] at h2
      have h1 : xs.countP p = 1 := by omega
      rcases exists_unique_of_countP_eq_one p xs h1 with ⟨b, hb, hpb, hall⟩
      have hxb : x ≠ b := fun h => hx_not_mem (h ▸ hb)
      refine ⟨x, b, List.mem_cons_self, List.mem_cons_of_mem _ hb, hxb, hpx, hpb, ?_⟩
      intro y hy hpy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl rfl
      · exact Or.inr (hall y hy' hpy)

theorem word_eq_xor_two_of_weight_two {n : Nat} (w : BitVec n) (hw : hammingWeight w = 2) :
    ∃ i j : Fin n, i ≠ j ∧ w = singleBit i ^^^ singleBit j := by
  unfold hammingWeight at hw
  rcases exists_pair_of_countP_eq_two (fun j : Fin n => w.getLsbD j.val)
      (List.finRange n) (List.nodup_finRange n) hw with
    ⟨i, j, _, _, hij, hwi, hwj, hall⟩
  refine ⟨i, j, hij, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let kf : Fin n := ⟨k, hk⟩
  change w.getLsbD kf.val = (singleBit i ^^^ singleBit j).getLsbD kf.val
  rw [BitVec.getLsbD_xor, singleBit_getLsbD i kf, singleBit_getLsbD j kf]
  by_cases hki : kf = i
  · subst hki
    simp only [hwi, hij, decide_true, decide_false, Bool.xor_false]
  · by_cases hkj : kf = j
    · subst hkj
      simp only [hwj, hki, decide_false, decide_true, Bool.false_xor]
    · have hwfalse : w.getLsbD kf.val = false := by
        cases hval : w.getLsbD kf.val with
        | false => rfl
        | true =>
          rcases hall kf (List.mem_finRange kf) hval with rfl | rfl
          · exact absurd rfl hki
          · exact absurd rfl hkj
      simp only [hwfalse, hki, hkj, decide_false, Bool.xor_false]

/-! ## Section 2: General SEC/DED Parity-Check Matrix Theory -/

/-- Abstract 8-bit SEC/DED parity-check matrix specification over `n` codeword bits:
    every column has overall-parity bit 7 set (`H_7 = 1`) and all columns are pairwise distinct. -/
structure SecDedMatrix (n : Nat) where
  col : Fin n → BitVec 8
  overall_parity : ∀ j : Fin n, (col j).getLsbD 7 = true
  col_injective : ∀ i j : Fin n, col i = col j → i = j

theorem SecDedMatrix.col_ne_zero {n : Nat} (M : SecDedMatrix n) (j : Fin n) :
    M.col j ≠ 0 := by
  intro h
  have h7 := congrArg (fun x => x.getLsbD 7) h
  rw [M.overall_parity j, bv_getLsbD_zero] at h7
  cases h7

theorem SecDedMatrix.single_flip_syndrome {n : Nat} (M : SecDedMatrix n)
    (c : BitVec n) (hc : syndromeOf M.col c = 0) (i : Fin n) :
    syndromeOf M.col (flipBit c i) = M.col i := by
  rw [syndromeOf_flipBit, hc, bv_zero_xor]

theorem SecDedMatrix.single_flip_syndrome_ne_zero {n : Nat} (M : SecDedMatrix n)
    (c : BitVec n) (hc : syndromeOf M.col c = 0) (i : Fin n) :
    syndromeOf M.col (flipBit c i) ≠ 0 := by
  rw [M.single_flip_syndrome c hc i]
  exact M.col_ne_zero i

theorem SecDedMatrix.single_flip_syndrome_unique {n : Nat} (M : SecDedMatrix n)
    (c : BitVec n) (hc : syndromeOf M.col c = 0) (i j : Fin n) (hij : i ≠ j) :
    syndromeOf M.col (flipBit c i) ≠ syndromeOf M.col (flipBit c j) := by
  rw [M.single_flip_syndrome c hc i, M.single_flip_syndrome c hc j]
  intro heq
  exact hij (M.col_injective i j heq)

theorem SecDedMatrix.single_flip_overall_parity_true {n : Nat} (M : SecDedMatrix n)
    (c : BitVec n) (hc : syndromeOf M.col c = 0) (i : Fin n) :
    (syndromeOf M.col (flipBit c i)).getLsbD 7 = true := by
  rw [M.single_flip_syndrome c hc i]
  exact M.overall_parity i

theorem SecDedMatrix.double_flip_syndrome {n : Nat} (M : SecDedMatrix n)
    (c : BitVec n) (hc : syndromeOf M.col c = 0) (i j : Fin n) :
    syndromeOf M.col (flipTwoBits c i j) = M.col i ^^^ M.col j := by
  rw [syndromeOf_flipTwoBits, hc, bv_zero_xor]

theorem SecDedMatrix.double_flip_syndrome_ne_zero {n : Nat} (M : SecDedMatrix n)
    (c : BitVec n) (hc : syndromeOf M.col c = 0) (i j : Fin n) (hij : i ≠ j) :
    syndromeOf M.col (flipTwoBits c i j) ≠ 0 := by
  rw [M.double_flip_syndrome c hc i j]
  intro h
  have heq : M.col i = M.col j := by
    have h1 := congrArg (fun x => x ^^^ M.col j) h
    simpa [BitVec.xor_assoc, bv_xor_self, bv_xor_zero, bv_zero_xor] using h1
  exact hij (M.col_injective i j heq)

theorem SecDedMatrix.double_flip_overall_parity_false {n : Nat} (M : SecDedMatrix n)
    (c : BitVec n) (hc : syndromeOf M.col c = 0) (i j : Fin n) :
    (syndromeOf M.col (flipTwoBits c i j)).getLsbD 7 = false := by
  rw [M.double_flip_syndrome c hc i j, BitVec.getLsbD_xor,
      M.overall_parity i, M.overall_parity j]
  rfl

theorem SecDedMatrix.double_flip_syndrome_disjoint_from_single {n : Nat} (M : SecDedMatrix n)
    (c : BitVec n) (hc : syndromeOf M.col c = 0) (i j k : Fin n) :
    syndromeOf M.col (flipTwoBits c i j) ≠ M.col k := by
  intro h
  have h7 := congrArg (fun x => x.getLsbD 7) h
  rw [M.double_flip_overall_parity_false c hc i j, M.overall_parity k] at h7
  cases h7

theorem SecDedMatrix.syndrome_bit7_eq_weight_parity {n : Nat} (M : SecDedMatrix n) (w : BitVec n) :
    (syndromeOf M.col w).getLsbD 7 = decide (hammingWeight w % 2 = 1) := by
  unfold syndromeOf hammingWeight
  rw [xorFold_getLsbD]
  have hfun : ∀ j : Fin n, (if w.getLsbD j.val then M.col j else 0).getLsbD 7 = w.getLsbD j.val := by
    intro j
    cases h : w.getLsbD j.val
    · simp
    · simp [M.overall_parity j]
  simp only [hfun]
  exact foldl_xor_bool_eq_countP_mod2 (fun j : Fin n => w.getLsbD j.val) (List.finRange n)

theorem SecDedMatrix.nonZero_codeword_weight_ge_four {n : Nat} (M : SecDedMatrix n)
    (w : BitVec n) (hc : syndromeOf M.col w = 0) (hne : w ≠ 0) :
    hammingWeight w ≥ 4 := by
  have hw_ne0 : hammingWeight w ≠ 0 := by
    intro h0
    exact hne ((hammingWeight_eq_zero_iff w).mp h0)
  have hw_even : hammingWeight w % 2 = 0 := by
    have h7 := M.syndrome_bit7_eq_weight_parity w
    rw [hc, bv_getLsbD_zero] at h7
    have hne1 : hammingWeight w % 2 ≠ 1 := by
      intro h1
      rw [h1] at h7
      cases h7
    omega
  have hw_ne2 : hammingWeight w ≠ 2 := by
    intro h2
    rcases word_eq_xor_two_of_weight_two w h2 with ⟨i, j, hij, rfl⟩
    rw [syndromeOf_xor, syndromeOf_singleBit, syndromeOf_singleBit] at hc
    have heq : M.col i = M.col j := by
      have h1 := congrArg (fun x => x ^^^ M.col j) hc
      simpa [BitVec.xor_assoc, bv_xor_self, bv_xor_zero, bv_zero_xor] using h1
    exact hij (M.col_injective i j heq)
  omega

theorem SecDedMatrix.codewords_hammingDistance_ge_four {n : Nat} (M : SecDedMatrix n)
    (c1 c2 : BitVec n) (h1 : syndromeOf M.col c1 = 0) (h2 : syndromeOf M.col c2 = 0)
    (hne : c1 ≠ c2) :
    hammingDistance c1 c2 ≥ 4 := by
  unfold hammingDistance
  apply M.nonZero_codeword_weight_ge_four (c1 ^^^ c2)
  · rw [syndromeOf_xor, h1, h2, bv_zero_xor]
  · intro hz
    apply hne
    have h := congrArg (fun x => x ^^^ c2) hz
    simpa [BitVec.xor_assoc, bv_xor_self, bv_xor_zero, bv_zero_xor] using h

/-! ## Section 3: Kintex-7 `RAMB36E1` (72, 64) Extended Hamming Parity Matrix & Systematic Codec -/

/-- Column `j` of the Kintex-7 `RAMB36E1` 8×72 extended Hamming parity-check matrix:
    lower 7 bits encode bit position `j ∈ {0..71}`, bit 7 is overall parity `1`. -/
def colK7 (j : Fin 72) : BitVec 8 :=
  BitVec.ofNat 8 (j.val ||| 128)

theorem colK7_toNat (j : Fin 72) : (colK7 j).toNat = j.val + 128 := by
  unfold colK7
  simp only [BitVec.toNat_ofNat]
  have hj : j.val < 72 := j.isLt
  have hor : (j.val ||| 128) = j.val + 128 := by
    have : ∀ x : Nat, x < 72 → (x ||| 128) = x + 128 := by decide
    exact this j.val hj
  rw [hor]
  omega

theorem colK7_bit7 (j : Fin 72) : (colK7 j).getLsbD 7 = true := by
  have : ∀ x : Fin 72, (colK7 x).getLsbD 7 = true := by decide
  exact this j

theorem colK7_injective (i j : Fin 72) (h : colK7 i = colK7 j) : i = j := by
  have hn := congrArg BitVec.toNat h
  rw [colK7_toNat, colK7_toNat] at hn
  exact Fin.ext (by omega)

/-- Certified `SecDedMatrix 72` instance for Xilinx Kintex-7 `RAMB36E1`. -/
def ramb36Matrix : SecDedMatrix 72 where
  col := colK7
  overall_parity := colK7_bit7
  col_injective := colK7_injective

/-- 8-bit ECC syndrome for a 72-bit `RAMB36E1` codeword. -/
def syndromeK7 (w : BitVec 72) : BitVec 8 :=
  syndromeOf colK7 w

/-- Overall parity bit (`ECCPARITY[7]`) position in the 72-bit codeword: index `0`. -/
def overallParityPos : Fin 72 := ⟨0, by decide⟩

/-- The 7 Hamming parity bit (`ECCPARITY[6:0]`) positions: powers of two `2^0..2^6`. -/
def hammingParityPos (k : Fin 7) : Fin 72 :=
  ⟨2 ^ k.val, by
    have : ∀ x : Fin 7, 2 ^ x.val < 72 := by decide
    exact this k⟩

/-- Closed-form O(1) mapping from data bit index `i ∈ {0..63}` to its non-power-of-two
    slot in `{3, 5..7, 9..15, 17..31, 33..63, 65..71}`. -/
def dataPosVal (i : Nat) : Nat :=
  if i < 1 then i + 3
  else if i < 4 then i + 4
  else if i < 11 then i + 5
  else if i < 26 then i + 6
  else if i < 57 then i + 7
  else i + 8

theorem dataPosVal_lt (i : Nat) (hi : i < 64) : dataPosVal i < 72 := by
  unfold dataPosVal
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> omega

/-- Bijection mapping data bit index `i : Fin 64` to its codeword slot `Fin 72`. -/
def dataPos (i : Fin 64) : Fin 72 :=
  ⟨dataPosVal i.val, dataPosVal_lt i.val i.isLt⟩

theorem dataPos_injective : ∀ i j : Fin 64, dataPos i = dataPos j → i = j := by
  decide

theorem dataPos_ne_overall : ∀ i : Fin 64, dataPos i ≠ overallParityPos := by
  decide

theorem dataPos_ne_hamming : ∀ (i : Fin 64) (k : Fin 7), dataPos i ≠ hammingParityPos k := by
  decide

theorem hammingParityPos_injective : ∀ k1 k2 : Fin 7,
    hammingParityPos k1 = hammingParityPos k2 → k1 = k2 := by
  decide

theorem hammingParityPos_ne_overall : ∀ k : Fin 7, hammingParityPos k ≠ overallParityPos := by
  decide

/-- Every bit position `j : Fin 72` is either a data bit, a Hamming parity bit,
    or the overall parity bit (exact partition of the 72-bit `RAMB36E1` word). -/
theorem ramb36_layout_complete :
    ∀ j : Fin 72,
      j = overallParityPos ∨
      (∃ k : Fin 7, j = hammingParityPos k) ∨
      (∃ i : Fin 64, j = dataPos i) := by
  decide

/-- Scatter 64-bit data word `DI[63:0]` into the 64 data positions of a 72-bit word. -/
def placeData (d : BitVec 64) : BitVec 72 :=
  xorFold (fun i : Fin 64 => if d.getLsbD i.val then singleBit (dataPos i) else 0)

/-- Extract the 64-bit data word `DO[63:0]` from a 72-bit codeword. -/
def extractData (w : BitVec 72) : BitVec 64 :=
  xorFold (fun i : Fin 64 => if w.getLsbD (dataPos i).val then singleBit i else 0)

/-- Place the 7 Hamming parity bits `s[6:0]` into positions `2^0..2^6`. -/
def placeHammingParity (s : BitVec 8) : BitVec 72 :=
  xorFold (fun k : Fin 7 => if s.getLsbD k.val then singleBit (hammingParityPos k) else 0)

/-- Extract the 8-bit `ECCPARITY[7:0]` bus from a 72-bit codeword. -/
def extractParity (w : BitVec 72) : BitVec 8 :=
  let low7 := xorFold (fun k : Fin 7 =>
    if w.getLsbD (hammingParityPos k).val then singleBit ⟨k.val, by omega⟩ else 0)
  if w.getLsbD overallParityPos.val then low7 ^^^ singleBit ⟨7, by decide⟩ else low7

/-- Systematic `RAMB36E1` (72, 64) extended Hamming SEC/DED encoder:
    1. Place `d` into the 64 data slots.
    2. Compute Hamming parity bits `P0..P6` as lower 7 bits of `syndromeK7 (placeData d)`.
    3. Compute overall parity bit `P7` as bit 7 of `syndromeK7 (wData ^^^ wHam)`. -/
def encodeK7 (d : BitVec 64) : BitVec 72 :=
  let wData := placeData d
  let sData := syndromeK7 wData
  let wHam := wData ^^^ placeHammingParity sData
  let p7 := (syndromeK7 wHam).getLsbD 7
  if p7 then wHam ^^^ singleBit overallParityPos else wHam

theorem syndromeOf_xorFold {n m k : Nat} (H : Fin n → BitVec m) (f : Fin k → BitVec n) :
    syndromeOf H (xorFold f) = xorFold (fun i => syndromeOf H (f i)) := by
  unfold xorFold
  suffices ∀ (xs : List (Fin k)),
      syndromeOf H (xs.foldl (fun acc i => acc ^^^ f i) 0) =
      xs.foldl (fun acc i => acc ^^^ syndromeOf H (f i)) 0 from this (List.finRange k)
  intro xs
  induction xs with
  | nil => exact syndromeOf_zero H
  | cons x xs ih =>
    simp only [List.foldl_cons, bv_zero_xor]
    rw [foldl_xor_shift f xs (f x), syndromeOf_xor, ih]
    rw [foldl_xor_shift (fun i => syndromeOf H (f i)) xs (syndromeOf H (f x))]

theorem colK7_hammingParityPos_getLsbD (k : Fin 7) (r : Fin 7) :
    (colK7 (hammingParityPos k)).getLsbD r.val = decide (r = k) := by
  have : ∀ (k r : Fin 7), (colK7 (hammingParityPos k)).getLsbD r.val = decide (r = k) := by
    decide
  exact this k r

theorem colK7_overallParityPos_eq : colK7 overallParityPos = BitVec.ofNat 8 128 := by
  decide

theorem foldl_bool_xor_single {α : Type} [DecidableEq α]
    (xs : List α) (r : α) (b : Bool) (hnodup : xs.Nodup) (hmem : r ∈ xs) :
    xs.foldl (fun acc k => xor acc (if k = r then b else false)) false = b := by
  have hshift : ∀ (ys : List α) (init : Bool) (g : α → Bool),
      ys.foldl (fun acc y => xor acc (g y)) init =
      xor init (ys.foldl (fun acc y => xor acc (g y)) false) := by
    intro ys init g
    induction ys generalizing init with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ihy (xor init (g y)), ihy (g y), Bool.xor_assoc]
  have hzero : ∀ (ys : List α) (g : α → Bool),
      (∀ y ∈ ys, g y = false) → ys.foldl (fun acc y => xor acc (g y)) false = false := by
    intro ys g hg
    induction ys with
    | nil => rfl
    | cons y ys ihy =>
      simp only [List.foldl_cons, hg y List.mem_cons_self, Bool.false_xor]
      exact ihy (fun z hz => hg z (List.mem_cons_of_mem _ hz))
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hx_not_mem, hnodup_xs⟩
    by_cases hxr : x = r
    · subst hxr
      simp only [↓reduceIte]
      rw [hshift xs b (fun k => if k = x then b else false)]
      rw [hzero xs (fun k => if k = x then b else false) (fun y hy => by
        have hne : y ≠ x := fun h => hx_not_mem (h ▸ hy)
        simp [hne])]
      simp
    · simp only [hxr, ↓reduceIte]
      have hmem_xs : r ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hxr
        · exact h
      exact ih hnodup_xs hmem_xs

theorem foldl_bool_xor_zero {α : Type} (xs : List α) (g : α → Bool)
    (hg : ∀ y ∈ xs, g y = false) :
    xs.foldl (fun acc y => xor acc (g y)) false = false := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons, hg y List.mem_cons_self, Bool.false_xor]
    exact ih (fun z hz => hg z (List.mem_cons_of_mem _ hz))

theorem syndromeK7_placeHammingParity_low7 (s : BitVec 8) (r : Fin 7) :
    (syndromeK7 (placeHammingParity s)).getLsbD r.val = s.getLsbD r.val := by
  unfold syndromeK7 placeHammingParity
  rw [syndromeOf_xorFold, xorFold_getLsbD]
  have hstep : ∀ k : Fin 7,
      (syndromeOf colK7 (if s.getLsbD k.val then singleBit (hammingParityPos k) else 0)).getLsbD r.val =
      (if k = r then s.getLsbD r.val else false) := by
    intro k
    by_cases hkr : k = r
    · subst hkr
      cases hs : s.getLsbD k.val
      · simp only [Bool.false_eq_true, ↓reduceIte, syndromeOf_zero, bv_getLsbD_zero]
      · simp only [↓reduceIte, syndromeOf_singleBit, colK7_hammingParityPos_getLsbD, decide_true]
    · simp only [hkr, ↓reduceIte]
      cases hs : s.getLsbD k.val
      · simp only [Bool.false_eq_true, ↓reduceIte, syndromeOf_zero, bv_getLsbD_zero]
      · have hrk : r ≠ k := fun h => hkr h.symm
        simp only [↓reduceIte, syndromeOf_singleBit, colK7_hammingParityPos_getLsbD,
                   hrk, decide_false]
  simp only [hstep]
  exact foldl_bool_xor_single (List.finRange 7) r (s.getLsbD r.val)
    (List.nodup_finRange 7) (List.mem_finRange r)

/-- **Encoding Validity Theorem**: For EVERY 64-bit data word `d`, the 72-bit `RAMB36E1`
    codeword `encodeK7 d` has identically zero 8-bit ECC syndrome. -/
theorem syndromeK7_encodeK7_eq_zero (d : BitVec 64) :
    syndromeK7 (encodeK7 d) = 0 := by
  unfold encodeK7
  dsimp only
  let wData := placeData d
  let sData := syndromeK7 wData
  let wHam := wData ^^^ placeHammingParity sData
  change syndromeK7 (if (syndromeK7 wHam).getLsbD 7 = true
    then wHam ^^^ singleBit overallParityPos else wHam) = 0
  have hHam_low7 : ∀ r : Fin 7, (syndromeK7 wHam).getLsbD r.val = false := by
    intro r
    have hlin : syndromeK7 wHam = sData ^^^ syndromeK7 (placeHammingParity sData) := by
      unfold wHam sData syndromeK7
      exact syndromeOf_xor colK7 wData (placeHammingParity sData)
    rw [hlin, BitVec.getLsbD_xor, syndromeK7_placeHammingParity_low7 sData r, Bool.xor_self]
  cases hp7 : (syndromeK7 wHam).getLsbD 7
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    rw [bv_getLsbD_zero]
    by_cases hr7 : r < 7
    · exact hHam_low7 ⟨r, hr7⟩
    · have : r = 7 := by omega
      subst this
      exact hp7
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    rw [bv_getLsbD_zero]
    have hlin : syndromeK7 (wHam ^^^ singleBit overallParityPos) =
        syndromeK7 wHam ^^^ colK7 overallParityPos := by
      unfold syndromeK7
      rw [syndromeOf_xor, syndromeOf_singleBit]
    rw [hlin, BitVec.getLsbD_xor, colK7_overallParityPos_eq]
    by_cases hr7 : r < 7
    · rw [hHam_low7 ⟨r, hr7⟩]
      have h128 : ∀ x : Nat, x < 7 → (BitVec.ofNat 8 128).getLsbD x = false := by decide
      rw [h128 r hr7]
      rfl
    · have : r = 7 := by omega
      subst this
      rw [hp7]
      decide

theorem placeData_getLsbD_dataPos (d : BitVec 64) (i : Fin 64) :
    (placeData d).getLsbD (dataPos i).val = d.getLsbD i.val := by
  unfold placeData
  rw [xorFold_getLsbD]
  have hstep : ∀ j : Fin 64,
      (if d.getLsbD j.val then singleBit (dataPos j) else 0).getLsbD (dataPos i).val =
      (if j = i then d.getLsbD i.val else false) := by
    intro j
    by_cases hji : j = i
    · subst hji
      cases hd : d.getLsbD j.val
      · simp only [Bool.false_eq_true, ↓reduceIte, bv_getLsbD_zero]
      · simp only [↓reduceIte]
        rw [singleBit_getLsbD]
        simp
    · simp only [hji, ↓reduceIte]
      cases hd : d.getLsbD j.val
      · simp only [Bool.false_eq_true, ↓reduceIte, bv_getLsbD_zero]
      · simp only [↓reduceIte]
        rw [singleBit_getLsbD]
        have hne : dataPos i ≠ dataPos j := fun h => hji (dataPos_injective i j h).symm
        simp [hne]
  simp only [hstep]
  exact foldl_bool_xor_single (List.finRange 64) i (d.getLsbD i.val)
    (List.nodup_finRange 64) (List.mem_finRange i)

theorem placeHammingParity_getLsbD_dataPos (s : BitVec 8) (i : Fin 64) :
    (placeHammingParity s).getLsbD (dataPos i).val = false := by
  unfold placeHammingParity
  rw [xorFold_getLsbD]
  apply foldl_bool_xor_zero
  intro k _
  cases hs : s.getLsbD k.val
  · simp only [Bool.false_eq_true, ↓reduceIte, bv_getLsbD_zero]
  · simp only [↓reduceIte]
    rw [singleBit_getLsbD]
    simp [dataPos_ne_hamming i k]

theorem encodeK7_getLsbD_dataPos (d : BitVec 64) (i : Fin 64) :
    (encodeK7 d).getLsbD (dataPos i).val = d.getLsbD i.val := by
  unfold encodeK7
  dsimp only
  cases (syndromeK7 (placeData d ^^^ placeHammingParity (syndromeK7 (placeData d)))).getLsbD 7
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor,
               placeData_getLsbD_dataPos, placeHammingParity_getLsbD_dataPos, Bool.xor_false]
  · simp only [↓reduceIte, BitVec.getLsbD_xor,
               placeData_getLsbD_dataPos, placeHammingParity_getLsbD_dataPos, Bool.xor_false]
    rw [singleBit_getLsbD]
    simp [dataPos_ne_overall i]

/-- **Systematic Data Preservation Theorem**: Extracting the 64 data bits from `encodeK7 d`
    recovers `d` identically for all `2^64` data words. -/
theorem extractData_encodeK7 (d : BitVec 64) :
    extractData (encodeK7 d) = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  let rf : Fin 64 := ⟨r, hr⟩
  change (extractData (encodeK7 d)).getLsbD rf.val = d.getLsbD rf.val
  unfold extractData
  rw [xorFold_getLsbD]
  have hstep : ∀ i : Fin 64,
      (if (encodeK7 d).getLsbD (dataPos i).val then singleBit i else 0).getLsbD rf.val =
      (if i = rf then d.getLsbD rf.val else false) := by
    intro i
    rw [encodeK7_getLsbD_dataPos]
    by_cases hir : i = rf
    · subst hir
      cases hd : d.getLsbD rf.val
      · simp only [Bool.false_eq_true, ↓reduceIte, bv_getLsbD_zero]
      · simp only [↓reduceIte]
        rw [singleBit_getLsbD]
        simp
    · simp only [hir, ↓reduceIte]
      cases hd : d.getLsbD i.val
      · simp only [Bool.false_eq_true, ↓reduceIte, bv_getLsbD_zero]
      · simp only [↓reduceIte]
        rw [singleBit_getLsbD]
        have hne : rf ≠ i := fun h => hir h.symm
        simp [hne]
  simp only [hstep]
  exact foldl_bool_xor_single (List.finRange 64) rf (d.getLsbD rf.val)
    (List.nodup_finRange 64) (List.mem_finRange rf)

theorem encodeK7_injective (d1 d2 : BitVec 64) (h : encodeK7 d1 = encodeK7 d2) :
    d1 = d2 := by
  have h1 := congrArg extractData h
  rw [extractData_encodeK7, extractData_encodeK7] at h1
  exact h1

theorem placeData_zero : placeData 0#64 = 0#72 := by
  unfold placeData
  apply xorFold_zero
  intro i
  simp

theorem placeHammingParity_zero : placeHammingParity 0#8 = 0#72 := by
  unfold placeHammingParity
  apply xorFold_zero
  intro k
  simp

theorem encodeK7_zero : encodeK7 0#64 = 0#72 := by
  unfold encodeK7
  dsimp only
  have h0 : placeData 0#64 = 0#72 := placeData_zero
  have hs0 : syndromeK7 0#72 = 0#8 := syndromeOf_zero colK7
  have hp0 : placeHammingParity 0#8 = 0#72 := placeHammingParity_zero
  rw [h0, hs0, hp0, BitVec.zero_xor, hs0, BitVec.getLsbD_zero]
  rfl

theorem placeData_one : placeData 1#64 = singleBit ⟨3, by decide⟩ := by
  unfold placeData
  have hfun : (fun i : Fin 64 => if (1#64).getLsbD i.val then singleBit (dataPos i) else 0) =
      (fun i : Fin 64 => if i = (0 : Fin 64) then singleBit ⟨3, by decide⟩ else 0) := by
    funext i
    have hbit : (1#64).getLsbD i.val = decide (i = (0 : Fin 64)) := by
      have : (1#64) = singleBit (0 : Fin 64) := by decide
      rw [this, singleBit_getLsbD]
    rw [hbit]
    by_cases h0 : i = (0 : Fin 64)
    · subst h0; rfl
    · simp [h0]
  rw [hfun, xorFold_single]

theorem encodeK7_one : encodeK7 1#64 = 15#72 := by
  unfold encodeK7
  dsimp only
  rw [placeData_one]
  have hs : syndromeK7 (singleBit ⟨3, by decide⟩) = colK7 ⟨3, by decide⟩ :=
    syndromeOf_singleBit colK7 ⟨3, by decide⟩
  rw [hs]
  have hham : placeHammingParity (colK7 ⟨3, by decide⟩) = 6#72 := by decide
  rw [hham]
  have hcomb : singleBit ⟨3, by decide⟩ ^^^ 6#72 = 14#72 := by decide
  rw [hcomb]
  have hp7 : (syndromeK7 14#72).getLsbD 7 = true := by decide
  rw [hp7]
  decide

/-! ## Section 4: Decoder, `SBITERR` / `DBITERR` Classification, SEC Recovery & DED Detection -/

/-- ECC decoder classification status matching Xilinx `RAMB36E1` hardware flags. -/
inductive EccStatus where
  | noError
  | singleBitError (pos : Fin 72)
  | doubleBitError
  | uncorrectableMultiBit
  deriving DecidableEq, Repr

/-- Complete output of the `RAMB36E1` ECC decoder. -/
structure DecodeResult where
  status : EccStatus
  correctedWord : BitVec 72
  data : BitVec 64
  sbiterr : Bool
  dbiterr : Bool
  syndrome : BitVec 8
  deriving DecidableEq, Repr

/-- Hardware-faithful `RAMB36E1` SEC/DED decoder:
    - `s = 0` → no error (`SBITERR = 0, DBITERR = 0`);
    - `s ≠ 0 ∧ s[7] = 1 ∧ (s % 128 < 72)` → single-bit error at `pos = s % 128`,
      corrected via `flipBit r pos` (`SBITERR = 1, DBITERR = 0`);
    - `s ≠ 0 ∧ s[7] = 1 ∧ (s % 128 ≥ 72)` → fail-closed uncorrectable odd multi-bit
      error (`SBITERR = 0, DBITERR = 1`);
    - `s ≠ 0 ∧ s[7] = 0` → double-bit error detected (`SBITERR = 0, DBITERR = 1`). -/
def decodeK7 (r : BitVec 72) : DecodeResult :=
  let s := syndromeK7 r
  if s = 0 then
    { status := .noError
      correctedWord := r
      data := extractData r
      sbiterr := false
      dbiterr := false
      syndrome := s }
  else if s.getLsbD 7 then
    let low7 := s.toNat % 128
    if h : low7 < 72 then
      let pos : Fin 72 := ⟨low7, h⟩
      let corr := flipBit r pos
      { status := .singleBitError pos
        correctedWord := corr
        data := extractData corr
        sbiterr := true
        dbiterr := false
        syndrome := s }
    else
      { status := .uncorrectableMultiBit
        correctedWord := r
        data := extractData r
        sbiterr := false
        dbiterr := true
        syndrome := s }
  else
    { status := .doubleBitError
      correctedWord := r
      data := extractData r
      sbiterr := false
      dbiterr := true
      syndrome := s }

/-- **Zero-Error Pass-Through**: Decoding an uncorrupted codeword returns `.noError`,
    clears `SBITERR` and `DBITERR`, and preserves both codeword and 64-bit data. -/
theorem decodeK7_no_error (d : BitVec 64) :
    let res := decodeK7 (encodeK7 d)
    res.syndrome = 0 ∧
    res.status = .noError ∧
    res.sbiterr = false ∧
    res.dbiterr = false ∧
    res.correctedWord = encodeK7 d ∧
    res.data = d := by
  simp [decodeK7, syndromeK7_encodeK7_eq_zero, extractData_encodeK7]

/-- **Single-Bit Syndrome Uniqueness (SEC)**: Every distinct 1-bit flip position
    in `Fin 72` produces a distinct non-zero syndrome. -/
theorem single_bit_syndrome_unique_k7 (d : BitVec 64) (i j : Fin 72) (hij : i ≠ j) :
    syndromeK7 (flipBit (encodeK7 d) i) ≠ syndromeK7 (flipBit (encodeK7 d) j) :=
  ramb36Matrix.single_flip_syndrome_unique (encodeK7 d) (syndromeK7_encodeK7_eq_zero d) i j hij

/-- **Single-Bit Error Correction (SEC) Exact Recovery**: For ANY 64-bit data word `d`
    and ANY 1-bit flip at position `pos : Fin 72` (whether in the 64 data bits, the 7
    Hamming parity bits, or the overall parity bit), `decodeK7` produces a non-zero
    syndrome, identifies `pos` uniquely, asserts `SBITERR = true` / `DBITERR = false`,
    and recovers the EXACT 72-bit codeword and 64-bit data word. -/
theorem decodeK7_single_bit_exact_recovery (d : BitVec 64) (pos : Fin 72) :
    let r := flipBit (encodeK7 d) pos
    let res := decodeK7 r
    res.syndrome ≠ 0 ∧
    res.syndrome = colK7 pos ∧
    res.status = .singleBitError pos ∧
    res.sbiterr = true ∧
    res.dbiterr = false ∧
    res.correctedWord = encodeK7 d ∧
    res.data = d := by
  have hsyn : syndromeK7 (flipBit (encodeK7 d) pos) = colK7 pos :=
    ramb36Matrix.single_flip_syndrome (encodeK7 d) (syndromeK7_encodeK7_eq_zero d) pos
  have hne0 : colK7 pos ≠ 0 := ramb36Matrix.col_ne_zero pos
  have hp7 : (colK7 pos).getLsbD 7 = true := colK7_bit7 pos
  have hlow7 : (colK7 pos).toNat % 128 = pos.val := by
    rw [colK7_toNat]
    have hlt := pos.isLt
    omega
  dsimp only
  unfold decodeK7
  simp only [hsyn, hne0, ↓reduceIte, hp7, hlow7, pos.isLt, ↓reduceDIte, Fin.eta,
             flipBit_involutive, extractData_encodeK7]
  exact ⟨hne0, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- **Double-Bit Error Detection (DED)**: For ANY 64-bit data word `d` and ANY two
    distinct flipped bit positions `i ≠ j : Fin 72` (data-data, data-parity, or
    parity-parity), `decodeK7` produces a non-zero syndrome with overall parity 0,
    disjoint from every 1-bit syndrome, asserts `DBITERR = true` and `SBITERR = false`,
    and never miscorrects a third bit. -/
theorem decodeK7_double_bit_detected (d : BitVec 64) (i j : Fin 72) (hij : i ≠ j) :
    let r := flipTwoBits (encodeK7 d) i j
    let res := decodeK7 r
    res.syndrome ≠ 0 ∧
    res.syndrome.getLsbD 7 = false ∧
    (∀ k : Fin 72, res.syndrome ≠ colK7 k) ∧
    res.status = .doubleBitError ∧
    res.sbiterr = false ∧
    res.dbiterr = true := by
  have hsyn_ne0 : syndromeK7 (flipTwoBits (encodeK7 d) i j) ≠ 0 :=
    ramb36Matrix.double_flip_syndrome_ne_zero (encodeK7 d) (syndromeK7_encodeK7_eq_zero d) i j hij
  have hp7 : (syndromeK7 (flipTwoBits (encodeK7 d) i j)).getLsbD 7 = false :=
    ramb36Matrix.double_flip_overall_parity_false (encodeK7 d) (syndromeK7_encodeK7_eq_zero d) i j
  have hdisj : ∀ k : Fin 72, syndromeK7 (flipTwoBits (encodeK7 d) i j) ≠ colK7 k :=
    ramb36Matrix.double_flip_syndrome_disjoint_from_single (encodeK7 d) (syndromeK7_encodeK7_eq_zero d) i j
  dsimp only
  unfold decodeK7
  simp only [hsyn_ne0, ↓reduceIte, hp7, Bool.false_eq_true]
  exact ⟨hsyn_ne0, trivial, hdisj, trivial, trivial, trivial⟩

/-- **Minimum Hamming Distance (`d_min >= 4`)**: Any two distinct 64-bit data words
    encode to 72-bit codewords at Hamming distance at least 4. -/
theorem k7_min_hamming_distance_ge_4 (d1 d2 : BitVec 64) (hne : d1 ≠ d2) :
    hammingDistance (encodeK7 d1) (encodeK7 d2) ≥ 4 := by
  apply ramb36Matrix.codewords_hammingDistance_ge_four
  · exact syndromeK7_encodeK7_eq_zero d1
  · exact syndromeK7_encodeK7_eq_zero d2
  · intro heq
    exact hne (encodeK7_injective d1 d2 heq)

/-- **Minimum Hamming Distance Tightness (`d_min = 4`)**: Data words `0` and `1`
    produce valid codewords (`0#72` and `15#72`) at exact Hamming distance 4
    (`pos 3` data bit + `P0`, `P1`, `P7` parity bits). -/
theorem k7_min_hamming_distance_tight_4 :
    hammingDistance (encodeK7 0#64) (encodeK7 1#64) = 4 := by
  rw [encodeK7_zero, encodeK7_one]
  decide

/-! ## Section 5: Kintex-7 `RAMB36E1` 512×72 SDP Memory Model & Master Theorem -/

/-- State of a 512×72 Simple Dual Port `RAMB36E1` block RAM with ECC enabled. -/
structure Bram36EccState where
  mem : Fin 512 → BitVec 72
  lastRdAddrEcc : Fin 512

/-- Read-port output bundle of `RAMB36E1` (`DO[63:0]`, `ECCPARITY[7:0]`,
    `SBITERR`, `DBITERR`, `RDADDRECC[8:0]`). -/
structure Bram36ReadOut where
  dout : BitVec 64
  eccParity : BitVec 8
  sbiterr : Bool
  dbiterr : Bool
  rdAddrEcc : Fin 512
  deriving DecidableEq, Repr

/-- Write 64-bit data `di` to address `wrAddr` with `EN_ECC_WRITE = TRUE`. -/
def bram36WriteEcc (st : Bram36EccState) (wrAddr : Fin 512) (di : BitVec 64) : Bram36EccState :=
  { st with mem := fun a => if a = wrAddr then encodeK7 di else st.mem a }

/-- Inject a single-bit upset (SEU / `INJECTSBITERR`) at address `addr`, bit `pos`. -/
def bram36InjectSbit (st : Bram36EccState) (addr : Fin 512) (pos : Fin 72) : Bram36EccState :=
  { st with mem := fun a => if a = addr then flipBit (st.mem a) pos else st.mem a }

/-- Inject a double-bit upset (MBU / `INJECTDBITERR`) at address `addr`, bits `i, j`. -/
def bram36InjectDbit (st : Bram36EccState) (addr : Fin 512) (i j : Fin 72) : Bram36EccState :=
  { st with mem := fun a => if a = addr then flipTwoBits (st.mem a) i j else st.mem a }

/-- Read from address `rdAddr` with `EN_ECC_READ = TRUE`. -/
def bram36ReadEcc (st : Bram36EccState) (rdAddr : Fin 512) : Bram36ReadOut × Bram36EccState :=
  let raw := st.mem rdAddr
  let dec := decodeK7 raw
  let out : Bram36ReadOut :=
    { dout := dec.data
      eccParity := extractParity dec.correctedWord
      sbiterr := dec.sbiterr
      dbiterr := dec.dbiterr
      rdAddrEcc := if dec.sbiterr || dec.dbiterr then rdAddr else st.lastRdAddrEcc }
  let st' : Bram36EccState :=
    { st with lastRdAddrEcc := out.rdAddrEcc }
  (out, st')

theorem bram36_write_read_no_fault (st : Bram36EccState) (addr : Fin 512) (di : BitVec 64) :
    let st1 := bram36WriteEcc st addr di
    let (out, _) := bram36ReadEcc st1 addr
    out.dout = di ∧ out.sbiterr = false ∧ out.dbiterr = false := by
  have hdec := decodeK7_no_error di
  dsimp only at hdec
  simp [bram36WriteEcc, bram36ReadEcc, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2.2]

theorem bram36_write_sbit_read_exact_recovery
    (st : Bram36EccState) (addr : Fin 512) (di : BitVec 64) (pos : Fin 72) :
    let st1 := bram36WriteEcc st addr di
    let st2 := bram36InjectSbit st1 addr pos
    let (out, st3) := bram36ReadEcc st2 addr
    out.dout = di ∧ out.sbiterr = true ∧ out.dbiterr = false ∧
    out.rdAddrEcc = addr ∧ st3.lastRdAddrEcc = addr := by
  have hdec := decodeK7_single_bit_exact_recovery di pos
  dsimp only at hdec
  simp [bram36WriteEcc, bram36InjectSbit, bram36ReadEcc,
        hdec.2.2.2.1, hdec.2.2.2.2.1, hdec.2.2.2.2.2.2]

theorem bram36_write_dbit_read_detected
    (st : Bram36EccState) (addr : Fin 512) (di : BitVec 64) (i j : Fin 72) (hij : i ≠ j) :
    let st1 := bram36WriteEcc st addr di
    let st2 := bram36InjectDbit st1 addr i j
    let (out, st3) := bram36ReadEcc st2 addr
    out.sbiterr = false ∧ out.dbiterr = true ∧
    out.rdAddrEcc = addr ∧ st3.lastRdAddrEcc = addr := by
  have hdec := decodeK7_double_bit_detected di i j hij
  dsimp only at hdec
  simp [bram36WriteEcc, bram36InjectDbit, bram36ReadEcc,
        hdec.2.2.2.2.1, hdec.2.2.2.2.2]

theorem bram36_fault_frame_isolation
    (st : Bram36EccState) (a1 a2 : Fin 512) (hne : a1 ≠ a2) (pos : Fin 72) :
    (bram36ReadEcc (bram36InjectSbit st a1 pos) a2).1 = (bram36ReadEcc st a2).1 := by
  have hne' : a2 ≠ a1 := hne.symm
  simp [bram36InjectSbit, bram36ReadEcc, hne']

/-- **Master End-to-End Kintex-7 `RAMB36E1` SEC/DED ECC Soundness Theorem**:
    Bundles parity-matrix encoding validity, systematic data preservation,
    unique non-zero 1-bit syndromes with exact 1-bit recovery across all 72 bits,
    guaranteed 2-bit error detection across all 2,556 distinct bit pairs,
    minimum Hamming distance `d_min >= 4`, and `RAMB36E1` SDP memory-array soundness. -/
theorem master_ramb36e1_ecc_sec_ded_sound :
    (∀ d : BitVec 64, syndromeK7 (encodeK7 d) = 0 ∧ extractData (encodeK7 d) = d) ∧
    (∀ (d : BitVec 64) (i j : Fin 72), i ≠ j →
      syndromeK7 (flipBit (encodeK7 d) i) ≠ syndromeK7 (flipBit (encodeK7 d) j)) ∧
    (∀ (d : BitVec 64) (pos : Fin 72),
      let res := decodeK7 (flipBit (encodeK7 d) pos)
      res.syndrome ≠ 0 ∧ res.status = .singleBitError pos ∧
      res.sbiterr = true ∧ res.dbiterr = false ∧
      res.correctedWord = encodeK7 d ∧ res.data = d) ∧
    (∀ (d : BitVec 64) (i j : Fin 72), i ≠ j →
      let res := decodeK7 (flipTwoBits (encodeK7 d) i j)
      res.syndrome ≠ 0 ∧ res.status = .doubleBitError ∧
      res.sbiterr = false ∧ res.dbiterr = true) ∧
    (∀ (d1 d2 : BitVec 64), d1 ≠ d2 → hammingDistance (encodeK7 d1) (encodeK7 d2) ≥ 4) ∧
    (∀ (st : Bram36EccState) (addr : Fin 512) (di : BitVec 64) (pos : Fin 72),
      let (out, _) := bram36ReadEcc (bram36InjectSbit (bram36WriteEcc st addr di) addr pos) addr
      out.dout = di ∧ out.sbiterr = true ∧ out.dbiterr = false ∧ out.rdAddrEcc = addr) ∧
    (∀ (st : Bram36EccState) (addr : Fin 512) (di : BitVec 64) (i j : Fin 72), i ≠ j →
      let (out, _) := bram36ReadEcc (bram36InjectDbit (bram36WriteEcc st addr di) addr i j) addr
      out.sbiterr = false ∧ out.dbiterr = true ∧ out.rdAddrEcc = addr) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d; exact ⟨syndromeK7_encodeK7_eq_zero d, extractData_encodeK7 d⟩
  · exact single_bit_syndrome_unique_k7
  · intro d pos
    have h := decodeK7_single_bit_exact_recovery d pos
    dsimp only at h ⊢
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · intro d i j hij
    have h := decodeK7_double_bit_detected d i j hij
    dsimp only at h ⊢
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · exact k7_min_hamming_distance_ge_4
  · intro st addr di pos
    have h := bram36_write_sbit_read_exact_recovery st addr di pos
    dsimp only at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro st addr di i j hij
    have h := bram36_write_dbit_read_detected st addr di i j hij
    dsimp only at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## Section 6: Concrete Positive Witnesses & Constructive Negative Controls -/

/-- Witness 1: Concrete 64-bit pattern `0xDEADBEEFCAFEBABE` survives a 1-bit flip
    in data bit 42 with exact recovery (`SBITERR = true, DBITERR = false`). -/
theorem witness_pos1_data_bit_flip_recovery :
    let d : BitVec 64 := 0xDEADBEEFCAFEBABE#64
    let res := decodeK7 (flipBit (encodeK7 d) (dataPos ⟨42, by decide⟩))
    res.sbiterr = true ∧ res.dbiterr = false ∧ res.data = d := by
  have h := decodeK7_single_bit_exact_recovery 0xDEADBEEFCAFEBABE#64 (dataPos ⟨42, by decide⟩)
  dsimp only at h ⊢
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Witness 2: Flipping the overall parity bit `P7` (bit 0) is cleanly classified
    as `SBITERR = true, DBITERR = false` and recovers the exact 64-bit data. -/
theorem witness_pos2_overall_parity_flip_recovery :
    let d : BitVec 64 := 0x0123456789ABCDEF#64
    let res := decodeK7 (flipBit (encodeK7 d) overallParityPos)
    res.status = .singleBitError overallParityPos ∧
    res.sbiterr = true ∧ res.dbiterr = false ∧ res.data = d := by
  have h := decodeK7_single_bit_exact_recovery 0x0123456789ABCDEF#64 overallParityPos
  dsimp only at h ⊢
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Witness 3: Double-bit flip spanning a data bit and a Hamming parity bit is
    reliably detected as `DBITERR = true, SBITERR = false`. -/
theorem witness_pos3_data_parity_double_flip_detected :
    let d : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64
    let res := decodeK7 (flipTwoBits (encodeK7 d) (dataPos ⟨7, by decide⟩) (hammingParityPos ⟨3, by decide⟩))
    res.status = .doubleBitError ∧ res.sbiterr = false ∧ res.dbiterr = true := by
  have h := decodeK7_double_bit_detected 0xFFFFFFFFFFFFFFFF#64
    (dataPos ⟨7, by decide⟩) (hammingParityPos ⟨3, by decide⟩) (by decide)
  dsimp only at h ⊢
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **CE1 (Dropping Overall Parity `P7` Breaks DED)**:
    In a 7-bit Hamming-only decoder (omitting row 7), flipping bits `1` and `2`
    produces 7-bit syndrome `1 ^^^ 2 = 3`, which aliases onto single-bit position `3`
    (`dataPos 0`) and silently corrupts data bit 0 instead of flagging `DBITERR`. -/
def decodeHamming7Buggy (r : BitVec 72) : BitVec 72 :=
  let s7 := (syndromeK7 r).toNat % 128
  if h : s7 ≠ 0 ∧ s7 < 72 then
    flipBit r ⟨s7, h.2⟩
  else
    r

theorem ce1_no_overall_parity_miscorrects_double_bit_flip :
    let d : BitVec 64 := 0#64
    let corrupted := flipTwoBits (encodeK7 d) ⟨1, by decide⟩ ⟨2, by decide⟩
    let buggyOut := decodeHamming7Buggy corrupted
    extractData buggyOut ≠ d ∧
    (decodeK7 corrupted).status = .doubleBitError := by
  dsimp only
  have hdet := decodeK7_double_bit_detected 0#64 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  dsimp only at hdet
  refine ⟨?_, hdet.2.2.2.1⟩
  rw [encodeK7_zero]
  have hcorr : flipTwoBits 0#72 ⟨1, by decide⟩ ⟨2, by decide⟩ = 6#72 := by decide
  rw [hcorr]
  have hbug : decodeHamming7Buggy 6#72 = 14#72 := by
    unfold decodeHamming7Buggy
    have hs : (syndromeK7 6#72).toNat % 128 = 3 := by decide
    have hcond : 3 ≠ 0 ∧ 3 < 72 := by decide
    simp only [hs, hcond]
    exact (by decide : flipBit 6#72 ⟨3, by decide⟩ = 14#72)
  rw [hbug]
  intro h0
  have hbit := congrArg (fun x => x.getLsbD 0) h0
  have h14 : (extractData 14#72).getLsbD 0 = true := by
    unfold extractData
    rw [xorFold_getLsbD]
    have hstep : ∀ i : Fin 64,
        (if (14#72).getLsbD (dataPos i).val then singleBit i else 0).getLsbD 0 =
        (if i = (0 : Fin 64) then true else false) := by
      intro i
      by_cases hi : i = (0 : Fin 64)
      · subst hi; decide
      · simp only [hi, ↓reduceIte]
        cases (14#72).getLsbD (dataPos i).val
        · simp
        · have hne : (0 : Fin 64) ≠ i := fun h => hi h.symm
          have hsb := singleBit_getLsbD i (0 : Fin 64)
          simp only [hne, decide_false] at hsb
          exact hsb
    simp only [hstep]
    exact foldl_bool_xor_single (List.finRange 64) (0 : Fin 64) true
      (List.nodup_finRange 64) (List.mem_finRange (0 : Fin 64))
  rw [h14, BitVec.getLsbD_zero] at hbit
  cases hbit

/-- **CE2 (Exact SEC/DED Boundary — 3-Bit Flip Aliases 1-Bit Syndrome)**:
    Flipping three bits (`1`, `2`, `3`) produces overall parity `1 ^^^ 1 ^^^ 1 = 1`
    and Hamming syndrome `1 ^^^ 2 ^^^ 3 = 0`, which equals `colK7 0` (overall parity
    bit 0), causing `decodeK7` to flip bit 0 and output `1#64 ≠ 0#64`. -/
theorem ce2_triple_bit_flip_aliases_single_bit_syndrome :
    let c := encodeK7 0#64
    let r3 := flipBit (flipTwoBits c ⟨1, by decide⟩ ⟨2, by decide⟩) ⟨3, by decide⟩
    syndromeK7 r3 = colK7 overallParityPos ∧
    (decodeK7 r3).data ≠ 0#64 := by
  dsimp only
  rw [encodeK7_zero]
  have hr3 : flipBit (flipTwoBits 0#72 ⟨1, by decide⟩ ⟨2, by decide⟩) ⟨3, by decide⟩ = 14#72 := by
    decide
  rw [hr3]
  have hsyn : syndromeK7 14#72 = colK7 overallParityPos := by decide
  refine ⟨hsyn, ?_⟩
  unfold decodeK7
  have hne0 : colK7 overallParityPos ≠ 0 := ramb36Matrix.col_ne_zero overallParityPos
  have hp7 : (colK7 overallParityPos).getLsbD 7 = true := colK7_bit7 overallParityPos
  have hlow : (colK7 overallParityPos).toNat % 128 = 0 := by decide
  have hlt : 0 < 72 := by decide
  simp only [hsyn, hne0, ↓reduceIte, hp7, hlow, hlt, ↓reduceDIte]
  have hfl : flipBit 14#72 overallParityPos = encodeK7 1#64 := by
    rw [encodeK7_one]; decide
  change extractData (flipBit 14#72 overallParityPos) ≠ 0#64
  rw [hfl, extractData_encodeK7]
  exact (by decide : (1#64 : BitVec 64) ≠ 0#64)

/-- **CE3 (Duplicate Parity-Matrix Column Breaks 1-Bit Uniqueness)**:
    If a buggy parity matrix assigns the same column (`colK7 3`) to both bit `3`
    and bit `5`, then 1-bit flips at positions `3` and `5` produce identical syndromes,
    making exact single-bit recovery impossible. -/
def colBuggyDup (j : Fin 72) : BitVec 8 :=
  if j.val = 5 then colK7 ⟨3, by decide⟩ else colK7 j

theorem ce3_duplicate_column_breaks_single_bit_uniqueness :
    syndromeOf colBuggyDup (flipBit 0#72 ⟨3, by decide⟩) =
    syndromeOf colBuggyDup (flipBit 0#72 ⟨5, by decide⟩) := by
  decide

/-- **CE4 (Zero Parity-Matrix Column Causes Silent Corruption)**:
    If a buggy parity matrix has a zero column at bit `3`, a 1-bit flip at bit `3`
    produces syndrome `0` and escapes detection completely. -/
def colBuggyZero (j : Fin 72) : BitVec 8 :=
  if j.val = 3 then 0#8 else colK7 j

theorem ce4_zero_column_silent_single_bit_corruption :
    syndromeOf colBuggyZero (flipBit 0#72 ⟨3, by decide⟩) = 0#8 := by
  decide

end ZedVerify.Kintex7BramEccSecDedSound

/-! ## Section 7: Zero-Trust Kernel Axiom Audits -/

/-- info: 'ZedVerify.Kintex7BramEccSecDedSound.syndromeK7_encodeK7_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Kintex7BramEccSecDedSound.syndromeK7_encodeK7_eq_zero

/-- info: 'ZedVerify.Kintex7BramEccSecDedSound.extractData_encodeK7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Kintex7BramEccSecDedSound.extractData_encodeK7

/-- info: 'ZedVerify.Kintex7BramEccSecDedSound.single_bit_syndrome_unique_k7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Kintex7BramEccSecDedSound.single_bit_syndrome_unique_k7

/-- info: 'ZedVerify.Kintex7BramEccSecDedSound.decodeK7_single_bit_exact_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Kintex7BramEccSecDedSound.decodeK7_single_bit_exact_recovery

/-- info: 'ZedVerify.Kintex7BramEccSecDedSound.decodeK7_double_bit_detected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Kintex7BramEccSecDedSound.decodeK7_double_bit_detected

/-- info: 'ZedVerify.Kintex7BramEccSecDedSound.k7_min_hamming_distance_ge_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Kintex7BramEccSecDedSound.k7_min_hamming_distance_ge_4

/-- info: 'ZedVerify.Kintex7BramEccSecDedSound.master_ramb36e1_ecc_sec_ded_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Kintex7BramEccSecDedSound.master_ramb36e1_ecc_sec_ded_sound
