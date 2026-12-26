/-!
# Kintex-7 LUT6 + MUXF7 + MUXF8 Decomposition Equivalence (`Bool^8 → Bool`)

Standalone zero-trust Lean 4 formalization (`Init` only, no Mathlib) of
Xilinx 7-Series (Kintex-7, UG474) CLB slice Boolean function synthesis:
- `LUT6` (`BitVec 64`) for `Bool^6 → Bool`.
- `2 × LUT6 + MUXF7` (`Muxf7Block`, `BitVec 128`) for `Bool^7 → Bool`.
- `4 × LUT6 + 2 × MUXF7 + MUXF8` (`SliceLut8`, `BitVec 256`) for `Bool^8 → Bool`.
-/

namespace W102Kintex7Lut6MuxfEquiv

/-! ## 1. Pin Vectors and Truth-Table Bit-Index Bijections -/

@[inline] def b2n (b : Bool) : Nat := if b then 1 else 0

/-- 6-input LUT6 pin bundle (`I0..I5`, LSB-first). -/
structure Input6 where
  i0 : Bool
  i1 : Bool
  i2 : Bool
  i3 : Bool
  i4 : Bool
  i5 : Bool
  deriving DecidableEq, Repr

/-- 7-input LUT6 + MUXF7 pin bundle (`I0..I5` shared, `I6` drives `MUXF7.S`). -/
structure Input7 where
  lo6 : Input6
  i6  : Bool
  deriving DecidableEq, Repr

/-- 8-input LUT6 + MUXF7 + MUXF8 pin bundle (`I7` drives `MUXF8.S`). -/
structure Input8 where
  lo7 : Input7
  i7  : Bool
  deriving DecidableEq, Repr

def idx6 (x : Input6) : Nat :=
  b2n x.i0 + 2 * b2n x.i1 + 4 * b2n x.i2 +
  8 * b2n x.i3 + 16 * b2n x.i4 + 32 * b2n x.i5

def idx7 (x : Input7) : Nat := idx6 x.lo6 + 64 * b2n x.i6
def idx8 (x : Input8) : Nat := idx7 x.lo7 + 128 * b2n x.i7

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

theorem idx6_lt_64 (x : Input6) : idx6 x < 64 := by
  cases x with | mk i0 i1 i2 i3 i4 i5 =>
  have := b2n_le_one i0; have := b2n_le_one i1; have := b2n_le_one i2
  have := b2n_le_one i3; have := b2n_le_one i4; have := b2n_le_one i5
  simp only [idx6]; omega

theorem idx7_lt_128 (x : Input7) : idx7 x < 128 := by
  have := idx6_lt_64 x.lo6; have := b2n_le_one x.i6; simp only [idx7]; omega

theorem idx8_lt_256 (x : Input8) : idx8 x < 256 := by
  have := idx7_lt_128 x.lo7; have := b2n_le_one x.i7; simp only [idx8]; omega

def decode6 (k : Nat) : Input6 :=
  { i0 := k.testBit 0, i1 := k.testBit 1, i2 := k.testBit 2
    i3 := k.testBit 3, i4 := k.testBit 4, i5 := k.testBit 5 }

def decode7 (k : Nat) : Input7 := { lo6 := decode6 k, i6 := k.testBit 6 }
def decode8 (k : Nat) : Input8 := { lo7 := decode7 k, i7 := k.testBit 7 }

private theorem testBit_eq_div_mod (k i : Nat) :
    k.testBit i = decide ((k / 2 ^ i) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases h : (k / 2 ^ i) % 2 with
  | zero => rfl
  | succ m => cases m with | zero => rfl | succ _ => omega

private theorem decide_eq_of_eq {a b : Nat} (h : a = b) :
    decide (a = 1) = decide (b = 1) := by rw [h]

private theorem b2n_testBit (k i : Nat) : b2n (k.testBit i) = (k / 2 ^ i) % 2 := by
  rw [testBit_eq_div_mod, b2n]
  have h : (k / 2 ^ i) % 2 = 0 ∨ (k / 2 ^ i) % 2 = 1 := by omega
  rcases h with h0 | h1
  · simp [h0]
  · simp [h1]

theorem idx6_decode6 (k : Nat) (hk : k < 64) : idx6 (decode6 k) = k := by
  simp only [idx6, decode6, b2n_testBit]; omega

theorem idx7_decode7 (k : Nat) (hk : k < 128) : idx7 (decode7 k) = k := by
  simp only [idx7, decode7, idx6, decode6, b2n_testBit]; omega

theorem idx8_decode8 (k : Nat) (hk : k < 256) : idx8 (decode8 k) = k := by
  simp only [idx8, decode8, idx7, decode7, idx6, decode6, b2n_testBit]; omega

theorem decode6_idx6 (x : Input6) : decode6 (idx6 x) = x := by
  cases x with | mk i0 i1 i2 i3 i4 i5 =>
  cases i0 <;> cases i1 <;> cases i2 <;> cases i3 <;> cases i4 <;> cases i5 <;> rfl

theorem decode7_idx7 (x : Input7) : decode7 (idx7 x) = x := by
  cases x with | mk lo6 i6 =>
  have h6 : idx6 lo6 < 64 := idx6_lt_64 lo6
  have hd6 : decode6 (idx6 lo6) = lo6 := decode6_idx6 lo6
  have hlo : decode6 (idx6 lo6 + 64 * b2n i6) = decode6 (idx6 lo6) := by
    cases i6
    · simp [b2n]
    · simp only [decode6, b2n, ↓reduceIte, testBit_eq_div_mod]
      congr 1 <;> (apply decide_eq_of_eq; omega)
  have hi6 : (idx6 lo6 + 64 * b2n i6).testBit 6 = i6 := by
    rw [testBit_eq_div_mod]; cases i6
    · dsimp [b2n]; apply decide_eq_false; omega
    · dsimp [b2n]; apply decide_eq_true; omega
  simp only [decode7, idx7, hlo, hd6, hi6]

theorem decode8_idx8 (x : Input8) : decode8 (idx8 x) = x := by
  cases x with | mk lo7 i7 =>
  have h7 : idx7 lo7 < 128 := idx7_lt_128 lo7
  have hd7 : decode7 (idx7 lo7) = lo7 := decode7_idx7 lo7
  have hlo : decode7 (idx7 lo7 + 128 * b2n i7) = decode7 (idx7 lo7) := by
    cases i7
    · simp [b2n]
    · simp only [decode7, decode6, b2n, ↓reduceIte, testBit_eq_div_mod]
      congr 1
      · congr 1 <;> (apply decide_eq_of_eq; omega)
      · apply decide_eq_of_eq; omega
  have hi7 : (idx7 lo7 + 128 * b2n i7).testBit 7 = i7 := by
    rw [testBit_eq_div_mod]; cases i7
    · dsimp [b2n]; apply decide_eq_false; omega
    · dsimp [b2n]; apply decide_eq_true; omega
  simp only [decode8, idx8, hlo, hd7, hi7]

theorem idx8_injective {x y : Input8} (h : idx8 x = idx8 y) : x = y := by
  simpa [decode8_idx8] using congrArg decode8 h

/-! ## 2. 64-, 128-, and 256-Bit Truth Tables -/

def bvOfFn : (n : Nat) → (Nat → Bool) → BitVec n
  | 0, _     => BitVec.nil
  | n + 1, g => BitVec.cons (g n) (bvOfFn n g)

theorem bvOfFn_getLsbD :
    ∀ (n : Nat) (g : Nat → Bool) (i : Nat), i < n → (bvOfFn n g).getLsbD i = g i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, g, i, hi => by
    simp only [bvOfFn, BitVec.getLsbD_cons]
    by_cases heq : i = n
    · subst heq; simp
    · have hlt : i < n := by omega
      simp [heq, bvOfFn_getLsbD n g i hlt]

def evalTT64 (tt : BitVec 64) (x : Input6) : Bool := tt.getLsbD (idx6 x)
def evalTT128 (tt : BitVec 128) (x : Input7) : Bool := tt.getLsbD (idx7 x)
def evalTT256 (tt : BitVec 256) (x : Input8) : Bool := tt.getLsbD (idx8 x)

def encodeTT64 (f : Input6 → Bool) : BitVec 64 := bvOfFn 64 (fun k => f (decode6 k))
def encodeTT128 (f : Input7 → Bool) : BitVec 128 := bvOfFn 128 (fun k => f (decode7 k))
def encodeTT256 (f : Input8 → Bool) : BitVec 256 := bvOfFn 256 (fun k => f (decode8 k))

theorem evalTT64_encodeTT64 (f : Input6 → Bool) (x : Input6) :
    evalTT64 (encodeTT64 f) x = f x := by
  simp only [evalTT64, encodeTT64, bvOfFn_getLsbD 64 _ _ (idx6_lt_64 x), decode6_idx6]

theorem evalTT128_encodeTT128 (f : Input7 → Bool) (x : Input7) :
    evalTT128 (encodeTT128 f) x = f x := by
  simp only [evalTT128, encodeTT128, bvOfFn_getLsbD 128 _ _ (idx7_lt_128 x), decode7_idx7]

theorem evalTT256_encodeTT256 (f : Input8 → Bool) (x : Input8) :
    evalTT256 (encodeTT256 f) x = f x := by
  simp only [evalTT256, encodeTT256, bvOfFn_getLsbD 256 _ _ (idx8_lt_256 x), decode8_idx8]

theorem encodeTT256_evalTT256 (tt : BitVec 256) :
    encodeTT256 (evalTT256 tt) = tt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeTT256, evalTT256, bvOfFn_getLsbD 256 _ i hi, idx8_decode8 i hi]

theorem tt256_ext_iff (tt1 tt2 : BitVec 256) :
    (∀ x : Input8, evalTT256 tt1 x = evalTT256 tt2 x) ↔ tt1 = tt2 := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simpa [evalTT256, idx8_decode8 i hi] using h (decode8 i)
  · intro h x; subst h; rfl

/-! ## 3. Xilinx 7-Series Primitives: `LUT6`, `MUXF7`, and `MUXF8` -/

@[inline] def mux2 (i0 i1 s : Bool) : Bool := if s then i1 else i0

structure Lut6 where
  init : BitVec 64
  deriving DecidableEq, Repr

def Lut6.eval (lut : Lut6) (x : Input6) : Bool := lut.init.getLsbD (idx6 x)

/-- Xilinx 7-Series `2 × LUT6 + MUXF7` 7-input cascade (half a CLB slice). -/
structure Muxf7Block where
  lutLo : Lut6  -- Drives `MUXF7.I0` (`I6 = false`)
  lutHi : Lut6  -- Drives `MUXF7.I1` (`I6 = true`)
  deriving DecidableEq, Repr

def Muxf7Block.eval (blk : Muxf7Block) (x : Input7) : Bool :=
  mux2 (blk.lutLo.eval x.lo6) (blk.lutHi.eval x.lo6) x.i6

/-- Xilinx 7-Series single-slice `4 × LUT6 + 2 × MUXF7 + MUXF8` 8-input tree. -/
structure SliceLut8 where
  muxLo : Muxf7Block  -- Drives `MUXF8.I0` (`I7 = false`)
  muxHi : Muxf7Block  -- Drives `MUXF8.I1` (`I7 = true`)
  deriving DecidableEq, Repr

def SliceLut8.eval (s : SliceLut8) (x : Input8) : Bool :=
  mux2 (s.muxLo.eval x.lo7) (s.muxHi.eval x.lo7) x.i7

/-! ## 4. Exact Decomposition, Reconstruction, and Main Equivalence Theorems -/

def decompose128 (tt : BitVec 128) : Muxf7Block :=
  { lutLo := ⟨tt.extractLsb' 0 64⟩, lutHi := ⟨tt.extractLsb' 64 64⟩ }

def reconstruct128 (blk : Muxf7Block) : BitVec 128 := blk.lutHi.init ++ blk.lutLo.init

def decompose256 (tt : BitVec 256) : SliceLut8 :=
  { muxLo := decompose128 (tt.extractLsb' 0 128)
    muxHi := decompose128 (tt.extractLsb' 128 128) }

def decompose256Direct (tt : BitVec 256) : SliceLut8 :=
  { muxLo := { lutLo := ⟨tt.extractLsb' 0 64⟩,   lutHi := ⟨tt.extractLsb' 64 64⟩ }
    muxHi := { lutLo := ⟨tt.extractLsb' 128 64⟩, lutHi := ⟨tt.extractLsb' 192 64⟩ } }

def reconstruct256 (s : SliceLut8) : BitVec 256 :=
  reconstruct128 s.muxHi ++ reconstruct128 s.muxLo

theorem decompose256_eq_direct (tt : BitVec 256) :
    decompose256 tt = decompose256Direct tt := by
  simp only [decompose256, decompose256Direct, decompose128]
  congr 1 <;> congr 1 <;> congr 1 <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi;
     have h1 : i < 128 := by omega
     have h2 : 64 + i < 128 := by omega
     simp only [BitVec.getLsbD_extractLsb', hi, h1, h2, decide_true, Bool.true_and, Nat.zero_add];
     try (congr 1; omega))

/-- **Theorem 1 (7-input `LUT6 + MUXF7` exact equivalence):** -/
theorem decompose128_equiv (tt : BitVec 128) (x : Input7) :
    (decompose128 tt).eval x = evalTT128 tt x := by
  have h6 : idx6 x.lo6 < 64 := idx6_lt_64 x.lo6
  cases hi6 : x.i6
  · simp [decompose128, Muxf7Block.eval, Lut6.eval, mux2, evalTT128, idx7, b2n, h6, hi6]
  · simp [decompose128, Muxf7Block.eval, Lut6.eval, mux2, evalTT128, idx7, b2n, h6, hi6,
          Nat.add_comm]

/-- **Theorem 2 (8-input `4×LUT6 + 2×MUXF7 + MUXF8` exact equivalence):** -/
theorem decompose256_equiv (tt : BitVec 256) (x : Input8) :
    (decompose256 tt).eval x = evalTT256 tt x := by
  have h7 : idx7 x.lo7 < 128 := idx7_lt_128 x.lo7
  cases hi7 : x.i7
  · simp [decompose256, SliceLut8.eval, mux2, decompose128_equiv, evalTT128,
          evalTT256, idx8, b2n, h7, hi7]
  · simp [decompose256, SliceLut8.eval, mux2, decompose128_equiv, evalTT128,
          evalTT256, idx8, b2n, h7, hi7, Nat.add_comm]

/-! ## 5. Arbitrary `Bool^8 → Bool` Synthesis & Shannon Cofactor Equivalence -/

def synthesize8 (f : Input8 → Bool) : SliceLut8 := decompose256 (encodeTT256 f)

def synthesize8Cofactors (f : Input8 → Bool) : SliceLut8 :=
  { muxLo :=
      { lutLo := ⟨encodeTT64 (fun x6 => f ⟨⟨x6, false⟩, false⟩)⟩
        lutHi := ⟨encodeTT64 (fun x6 => f ⟨⟨x6, true⟩,  false⟩)⟩ }
    muxHi :=
      { lutLo := ⟨encodeTT64 (fun x6 => f ⟨⟨x6, false⟩, true⟩)⟩
        lutHi := ⟨encodeTT64 (fun x6 => f ⟨⟨x6, true⟩,  true⟩)⟩ } }

/-- **Theorem 3a (Universal `Input8 → Bool` exact equivalence):** -/
theorem synthesize8_equiv (f : Input8 → Bool) (x : Input8) :
    (synthesize8 f).eval x = f x ∧
    (synthesize8 f).eval x = evalTT256 (encodeTT256 f) x := by
  have h1 := decompose256_equiv (encodeTT256 f) x
  exact ⟨h1.trans (evalTT256_encodeTT256 f x), h1⟩

def uncurry8 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) :
    Input8 → Bool :=
  fun x => f x.lo7.lo6.i0 x.lo7.lo6.i1 x.lo7.lo6.i2 x.lo7.lo6.i3
             x.lo7.lo6.i4 x.lo7.lo6.i5 x.lo7.i6 x.i7

/-- **Theorem 3b (Curried `Bool^8 → Bool` exact equivalence):** -/
theorem synthesize8_curried_equiv
    (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    let x : Input8 := ⟨⟨⟨b0, b1, b2, b3, b4, b5⟩, b6⟩, b7⟩
    (synthesize8 (uncurry8 f)).eval x = f b0 b1 b2 b3 b4 b5 b6 b7 ∧
    (synthesize8 (uncurry8 f)).eval x = evalTT256 (encodeTT256 (uncurry8 f)) x :=
  synthesize8_equiv (uncurry8 f) ⟨⟨⟨b0, b1, b2, b3, b4, b5⟩, b6⟩, b7⟩

def fromFin8 (f : (Fin 8 → Bool) → Bool) : Input8 → Bool :=
  fun x => f (fun i =>
    match i.val with
    | 0 => x.lo7.lo6.i0 | 1 => x.lo7.lo6.i1 | 2 => x.lo7.lo6.i2 | 3 => x.lo7.lo6.i3
    | 4 => x.lo7.lo6.i4 | 5 => x.lo7.lo6.i5 | 6 => x.lo7.i6     | _ => x.i7)

def toInput8 (v : Fin 8 → Bool) : Input8 :=
  ⟨⟨⟨v ⟨0, by decide⟩, v ⟨1, by decide⟩, v ⟨2, by decide⟩,
     v ⟨3, by decide⟩, v ⟨4, by decide⟩, v ⟨5, by decide⟩⟩,
    v ⟨6, by decide⟩⟩, v ⟨7, by decide⟩⟩

/-- **Theorem 3c (`(Fin 8 → Bool) → Bool` exact equivalence):** -/
theorem synthesize8_fin8_equiv (f : (Fin 8 → Bool) → Bool) (v : Fin 8 → Bool) :
    (synthesize8 (fromFin8 f)).eval (toInput8 v) = f v := by
  rw [(synthesize8_equiv (fromFin8 f) (toInput8 v)).1]
  simp only [fromFin8, toInput8]
  congr 1; funext i; rcases i with ⟨n, hn⟩
  match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | n + 8 => omega

/-! ## 6. Bijection (`reconstruct256 ↔ decompose256`) and Uniqueness -/

theorem reconstruct128_decompose128 (tt : BitVec 128) :
    reconstruct128 (decompose128 tt) = tt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [reconstruct128, decompose128, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h64 : i < 64
  · simp [h64]
  · have hsub : i - 64 < 64 := by omega
    have hadd : 64 + (i - 64) = i := by omega
    simp [h64, hsub, hadd]

theorem decompose128_reconstruct128 (blk : Muxf7Block) :
    decompose128 (reconstruct128 blk) = blk := by
  cases blk with | mk lo hi =>
  cases lo with | mk initLo =>
  cases hi with | mk initHi =>
  simp only [decompose128, reconstruct128]
  congr 1 <;> congr 1 <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi;
     rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and];
     rw [BitVec.getLsbD_append])
  · simp [hi]
  · have hnot : ¬ (64 + i < 64) := by omega
    have hsub : 64 + i - 64 = i := by omega
    simp [hnot, hsub]

/-- **Theorem 4a (Left inverse):** `reconstruct256 (decompose256 tt) = tt`. -/
theorem reconstruct256_decompose256 (tt : BitVec 256) :
    reconstruct256 (decompose256 tt) = tt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [reconstruct256, decompose256, reconstruct128_decompose128,
             BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h128 : i < 128
  · simp [h128]
  · have hsub : i - 128 < 128 := by omega
    have hadd : 128 + (i - 128) = i := by omega
    simp [h128, hsub, hadd]

/-- **Theorem 4b (Right inverse):** `decompose256 (reconstruct256 s) = s`. -/
theorem decompose256_reconstruct256 (s : SliceLut8) :
    decompose256 (reconstruct256 s) = s := by
  cases s with | mk lo hi =>
  simp only [decompose256, reconstruct256]
  have hlo : (reconstruct128 hi ++ reconstruct128 lo).extractLsb' 0 128 = reconstruct128 lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb']; simp only [hi', decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]; simp [hi']
  have hhi : (reconstruct128 hi ++ reconstruct128 lo).extractLsb' 128 128 = reconstruct128 hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb']; simp only [hi', decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    have hnot : ¬ (128 + i < 128) := by omega
    have hsub : 128 + i - 128 = i := by omega
    simp [hnot, hsub]
  simp [hlo, hhi, decompose128_reconstruct128]

/-- **Theorem 4c (Forward soundness of reconstruction):** -/
theorem evalTT256_reconstruct256 (s : SliceLut8) (x : Input8) :
    evalTT256 (reconstruct256 s) x = s.eval x := by
  have h := decompose256_equiv (reconstruct256 s) x
  rw [decompose256_reconstruct256] at h; exact h.symm

/-- **Theorem 5 (Uniqueness of Kintex-7 `LUT6` `INIT` words):** -/
theorem sliceLut8_unique {s1 s2 : SliceLut8}
    (h : ∀ x : Input8, s1.eval x = s2.eval x) : s1 = s2 := by
  have htt : reconstruct256 s1 = reconstruct256 s2 := by
    rw [← tt256_ext_iff]; intro x
    rw [evalTT256_reconstruct256, evalTT256_reconstruct256]; exact h x
  simpa [decompose256_reconstruct256] using congrArg decompose256 htt

/-- Shannon cofactor synthesis equals bit-slice truth-table synthesis. -/
theorem synthesize8_eq_cofactors (f : Input8 → Bool) :
    synthesize8 f = synthesize8Cofactors f := by
  apply sliceLut8_unique; intro x
  rw [(synthesize8_equiv f x).1]
  cases x with | mk lo7 i7 =>
  cases lo7 with | mk lo6 i6 =>
  cases i7 <;> cases i6 <;>
    simp only [synthesize8Cofactors, SliceLut8.eval, Muxf7Block.eval, Lut6.eval, mux2,
               Bool.false_eq_true, ↓reduceIte]
  · exact (evalTT64_encodeTT64 (fun x6 => f ⟨⟨x6, false⟩, false⟩) lo6).symm
  · exact (evalTT64_encodeTT64 (fun x6 => f ⟨⟨x6, true⟩, false⟩) lo6).symm
  · exact (evalTT64_encodeTT64 (fun x6 => f ⟨⟨x6, false⟩, true⟩) lo6).symm
  · exact (evalTT64_encodeTT64 (fun x6 => f ⟨⟨x6, true⟩, true⟩) lo6).symm

/-! ## 7. Degenerate-Input Collapse & Boolean Algebra Homomorphism -/

private theorem lut6_eq_of_fn_eq {f g : Input6 → Bool} (h : ∀ x, f x = g x) :
    Lut6.mk (encodeTT64 f) = Lut6.mk (encodeTT64 g) :=
  congrArg (fun fn => Lut6.mk (encodeTT64 fn)) (funext h)

theorem independent_i7_collapse (f : Input8 → Bool)
    (hind : ∀ lo7 : Input7, f ⟨lo7, false⟩ = f ⟨lo7, true⟩) :
    (synthesize8 f).muxLo = (synthesize8 f).muxHi := by
  rw [synthesize8_eq_cofactors]; simp only [synthesize8Cofactors]
  have h0 : Lut6.mk (encodeTT64 fun x6 => f ⟨⟨x6, false⟩, false⟩) =
            Lut6.mk (encodeTT64 fun x6 => f ⟨⟨x6, false⟩, true⟩) :=
    lut6_eq_of_fn_eq (fun x6 => hind ⟨x6, false⟩)
  have h1 : Lut6.mk (encodeTT64 fun x6 => f ⟨⟨x6, true⟩, false⟩) =
            Lut6.mk (encodeTT64 fun x6 => f ⟨⟨x6, true⟩, true⟩) :=
    lut6_eq_of_fn_eq (fun x6 => hind ⟨x6, true⟩)
  rw [h0, h1]

theorem independent_i6_i7_collapse (f : Input8 → Bool)
    (hind : ∀ (x6 : Input6) (b6 b7 : Bool), f ⟨⟨x6, b6⟩, b7⟩ = f ⟨⟨x6, false⟩, false⟩) :
    let s := synthesize8 f
    s.muxLo.lutLo = s.muxLo.lutHi ∧
    s.muxLo.lutLo = s.muxHi.lutLo ∧
    s.muxLo.lutLo = s.muxHi.lutHi := by
  simp only [synthesize8_eq_cofactors, synthesize8Cofactors]
  exact ⟨lut6_eq_of_fn_eq (fun x6 => (hind x6 true false).symm),
         lut6_eq_of_fn_eq (fun x6 => (hind x6 false true).symm),
         lut6_eq_of_fn_eq (fun x6 => (hind x6 true true).symm)⟩

theorem decompose256_not (tt : BitVec 256) (x : Input8) :
    (decompose256 (~~~tt)).eval x = !(decompose256 tt).eval x := by
  have hlt : idx8 x < 256 := idx8_lt_256 x
  simp [decompose256_equiv, evalTT256, hlt]

theorem decompose256_and (t1 t2 : BitVec 256) (x : Input8) :
    (decompose256 (t1 &&& t2)).eval x = ((decompose256 t1).eval x && (decompose256 t2).eval x) := by
  simp [decompose256_equiv, evalTT256]

theorem decompose256_or (t1 t2 : BitVec 256) (x : Input8) :
    (decompose256 (t1 ||| t2)).eval x = ((decompose256 t1).eval x || (decompose256 t2).eval x) := by
  simp [decompose256_equiv, evalTT256]

theorem decompose256_xor (t1 t2 : BitVec 256) (x : Input8) :
    (decompose256 (t1 ^^^ t2)).eval x = ((decompose256 t1).eval x ^^ (decompose256 t2).eval x) := by
  simp [decompose256_equiv, evalTT256]

/-! ## 8. Negative-Control Counterexamples -/

/-- **Negative Control 1:** Swapping `MUXF8.I0` and `MUXF8.I1` breaks equivalence. -/
theorem neg_control_swapped_muxf8 :
    ∃ (tt : BitVec 256) (x : Input8),
      (SliceLut8.mk (decompose256 tt).muxHi (decompose256 tt).muxLo).eval x ≠
        evalTT256 tt x := by
  refine ⟨BitVec.ofNat 256 1, decode8 0, ?_⟩; decide

/-- **Negative Control 2:** Inverting `MUXF7.S` (`I6`) polarity breaks equivalence. -/
theorem neg_control_inverted_muxf7_select :
    ∃ (tt : BitVec 256) (x : Input8),
      let s := decompose256 tt
      let badLo : Muxf7Block := ⟨s.muxLo.lutHi, s.muxLo.lutLo⟩
      let badHi : Muxf7Block := ⟨s.muxHi.lutHi, s.muxHi.lutLo⟩
      (SliceLut8.mk badLo badHi).eval x ≠ evalTT256 tt x := by
  refine ⟨BitVec.ofNat 256 1, decode8 0, ?_⟩; decide

/-- **Negative Control 3:** Flipping any single bit `k < 256` breaks equivalence at `decode8 k`. -/
theorem neg_control_single_bit_flip (tt : BitVec 256) (k : Nat) (hk : k < 256) :
    let corrupted := tt ^^^ (1#256 <<< k)
    (decompose256 corrupted).eval (decode8 k) ≠ evalTT256 tt (decode8 k) := by
  intro corrupted; rw [decompose256_equiv]
  simp only [corrupted, evalTT256, idx8_decode8 k hk, BitVec.getLsbD_xor,
             BitVec.getLsbD_shiftLeft, hk, decide_true, Nat.lt_irrefl,
             decide_false, Bool.not_false, Nat.sub_self, Bool.true_and]
  have hbit : (1#256).getLsbD 0 = true := by decide
  rw [hbit]; cases tt.getLsbD k <;> decide

end W102Kintex7Lut6MuxfEquiv
