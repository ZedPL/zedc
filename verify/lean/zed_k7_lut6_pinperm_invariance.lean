/-
  Wave 97 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w97_lean_03_k7_lut6_pinperm`)
  Repository: ZedPL/zedc  |  Module: verify/lean/zed_k7_lut6_pinperm_invariance.lean
  Invariance of Xilinx Series-7 64-bit `LUT6` / fracturable `LUT6_2` truth table evaluation
  under physical input pin permutations `A1..A5` (holding `A6` fixed):
    1. Exact `LUT6` / `LUT6_2` (`O5`, `O6`) Shannon-MUX operational semantics along `A6`.
    2. `S_5` group action of `A1..A5` pin permutations fixing `A6` on `BitVec 6` and `BitVec 64`.
    3. Master `LUT6` and dual-output `LUT6_2` (`O5` & `O6`) invariance and `lo32`/`hi32` separation.
    4. Exact equivalence of O(1) bit-parallel adjacent-pin swaps (`A1↔A2 .. A4↔A5`) and swap
       sequences to `permuteInit` for all `2^64` `INIT` words.
    5. Negative-control counterexamples proving necessity of `A6`-fixity, bijectivity, `INIT` update,
       and forward-vs-inverse permutation directionality.
  Standalone Lean 4 (`Init` only). Zero Mathlib, zero `sorry`/`admit`/`axiom`/warnings.
-/

namespace ZedK7Lut6PinPermInvariance

/-! === 1. Series-7 `LUT6` & Fracturable `LUT6_2` Operational Semantics === -/
def evalLut6 (init : BitVec 64) (x : BitVec 6) : Bool := init.getLsbD x.toNat
def evalLut5 (tt5 : BitVec 32) (x5 : BitVec 5) : Bool := tt5.getLsbD x5.toNat
def lo32 (init : BitVec 64) : BitVec 32 := init.setWidth 32
def hi32 (init : BitVec 64) : BitVec 32 := (init >>> 32).setWidth 32
def lo5 (x : BitVec 6) : BitVec 5 := x.setWidth 5
def pinA6 (x : BitVec 6) : Bool := x.getLsbD 5
def clearA6 (x : BitVec 6) : BitVec 6 := x &&& 0x1F#6
/-- Fracturable `LUT6_2` `O5` output: lower `LUT5` half on `A1..A5` (ignores `A6`). -/
def evalO5 (init : BitVec 64) (x : BitVec 6) : Bool := evalLut5 (lo32 init) (lo5 x)
/-- Fracturable `LUT6_2` `O6` output: `A6`-controlled 2:1 MUX of `lo32` and `hi32` `LUT5`s. -/
def evalO6 (init : BitVec 64) (x : BitVec 6) : Bool :=
  if pinA6 x then evalLut5 (hi32 init) (lo5 x) else evalLut5 (lo32 init) (lo5 x)

private theorem toNat_lo5 (x : BitVec 6) : (lo5 x).toNat = x.toNat % 32 := by simp [lo5]
private theorem getLsbD_ofNat_lt {w n i : Nat} (hi : i < w) :
    (BitVec.ofNat w n).getLsbD i = n.testBit i := by
  simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_mod_two_pow, hi]
private theorem pinA6_eq_decide (x : BitVec 6) : pinA6 x = decide (32 ≤ x.toNat) := by revert x; decide
private theorem toNat_clearA6 (x : BitVec 6) : (clearA6 x).toNat = (lo5 x).toNat := by revert x; decide

/-- Hardware Shannon decomposition: Series-7 `O6` (`LUT5_LO`/`LUT5_HI` + `A6` MUX) equals `evalLut6`. -/
theorem evalO6_eq_evalLut6 (init : BitVec 64) (x : BitVec 6) : evalO6 init x = evalLut6 init x := by
  unfold evalO6 evalLut5 evalLut6 lo32 hi32; have hx : x.toNat < 64 := x.isLt
  rw [pinA6_eq_decide, toNat_lo5]
  by_cases h : 32 ≤ x.toNat
  · have hlt : x.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
    have hadd : 32 + x.toNat % 32 = x.toNat := by omega
    simp [h, hlt, BitVec.getLsbD_ushiftRight, hadd]
  · have hlt' : x.toNat < 32 := by omega
    have hmod : x.toNat % 32 = x.toNat := by omega
    simp [h, hlt', hmod]

theorem evalO5_eq_evalLut6_clearA6 (init : BitVec 64) (x : BitVec 6) :
    evalO5 init x = evalLut6 init (clearA6 x) := by
  unfold evalO5 evalLut5 evalLut6 lo32; have hlt : (lo5 x).toNat < 32 := (lo5 x).isLt
  simp [toNat_clearA6, hlt]

/-- `O5` is strictly independent of `A6` (flipping `A6` leaves `evalO5` unchanged). -/
theorem evalO5_indep_A6 (init : BitVec 64) (x : BitVec 6) :
    evalO5 init (x ^^^ (1#6 <<< 5)) = evalO5 init x := by
  unfold evalO5 evalLut5
  have hlo : lo5 (x ^^^ (1#6 <<< 5)) = lo5 x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo5, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
               BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]; simp
  rw [hlo]

/-! === 2. Constructive BitVec Builder === -/
private def buildBvAux (w : Nat) (f : Nat → Bool) : Nat → BitVec w
  | 0 => 0#w
  | n + 1 => let r := buildBvAux w f n; if f n then r ||| (1#w <<< n) else r
private theorem getLsbD_buildBvAux (w : Nat) (f : Nat → Bool) (n i : Nat) (hi : i < w) :
    (buildBvAux w f n).getLsbD i = if i < n then f i else false := by
  induction n with
  | zero => simp [buildBvAux]
  | succ k ih =>
    unfold buildBvAux
    by_cases hfk : f k = true
    · simp only [hfk, ite_true, BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft, hi,
                 decide_true, Bool.true_and]
      by_cases hlt : i < k
      · have hlt' : i < k + 1 := by omega
        simp [hlt, hlt']
      · by_cases heq : i = k
        · subst heq; have hw : 0 < w := by omega
          simp [hfk, hw]
        · have hlt' : ¬(i < k + 1) := by omega
          have hsub : i - k ≠ 0 := by omega
          simp [hlt, hlt', BitVec.getLsbD_one, hsub]
    · simp only [hfk, Bool.false_eq_true, ite_false, ih]
      by_cases hlt : i < k
      · have hlt' : i < k + 1 := by omega
        simp [hlt, hlt']
      · by_cases heq : i = k
        · subst heq; simp [Bool.eq_false_iff.mpr hfk]
        · have hlt' : ¬(i < k + 1) := by omega
          simp [hlt, hlt']
def buildBv (w : Nat) (f : Nat → Bool) : BitVec w := buildBvAux w f w
theorem getLsbD_buildBv (w : Nat) (f : Nat → Bool) (i : Nat) (hi : i < w) :
    (buildBv w f).getLsbD i = f i := by
  unfold buildBv; rw [getLsbD_buildBvAux w f w i hi]; simp [hi]

/-! === 3. `A1..A5` Pin Permutations (`S_5` Group Fixing `A6`) === -/
/-- Bijection on physical pins `A1..A5` (`Fin 5`), holding `A6` (bit 5) fixed.
    Physical pin `k < 5` receives logical pin `fwd k`. -/
structure PinPerm5 where
  fwd : Fin 5 → Fin 5
  inv : Fin 5 → Fin 5
  left_inv  : ∀ i : Fin 5, inv (fwd i) = i
  right_inv : ∀ i : Fin 5, fwd (inv i) = i

def PinPerm5.id : PinPerm5 where
  fwd := fun i => i; inv := fun i => i; left_inv := fun _ => rfl; right_inv := fun _ => rfl
def PinPerm5.symm (p : PinPerm5) : PinPerm5 where
  fwd := p.inv; inv := p.fwd; left_inv := p.right_inv; right_inv := p.left_inv
def PinPerm5.comp (p q : PinPerm5) : PinPerm5 where
  fwd := fun i => p.fwd (q.fwd i); inv := fun i => q.inv (p.inv i)
  left_inv := fun i => by simp [p.left_inv, q.left_inv]
  right_inv := fun i => by simp [p.right_inv, q.right_inv]
private def swapFn (a b i : Fin 5) : Fin 5 := if i = a then b else if i = b then a else i
private theorem swapFn_invol (a b i : Fin 5) : swapFn a b (swapFn a b i) = i := by
  unfold swapFn
  by_cases ha : i = a
  · subst ha; by_cases hab : b = i <;> simp [hab]
  · by_cases hb : i = b
    · subst hb; simp [ha]
    · simp [ha, hb]
def PinPerm5.swap (a b : Fin 5) : PinPerm5 where
  fwd := swapFn a b; inv := swapFn a b; left_inv := swapFn_invol a b; right_inv := swapFn_invol a b
def PinPerm5.swapAdj (k : Fin 4) : PinPerm5 := PinPerm5.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩

/-- Permute 6-bit input `x` by `p` on `A1..A5`, holding `A6` (bit 5) fixed. -/
def permuteInput (p : PinPerm5) (x : BitVec 6) : BitVec 6 :=
  buildBv 6 fun i => if h : i < 5 then x.getLsbD (p.fwd ⟨i, h⟩).val else x.getLsbD i
def permuteInput5 (p : PinPerm5) (x5 : BitVec 5) : BitVec 5 :=
  buildBv 5 fun i => if h : i < 5 then x5.getLsbD (p.fwd ⟨i, h⟩).val else false

theorem getLsbD_permuteInput_lt5 (p : PinPerm5) (x : BitVec 6) (i : Nat) (hi : i < 5) :
    (permuteInput p x).getLsbD i = x.getLsbD (p.fwd ⟨i, hi⟩).val := by
  unfold permuteInput; rw [getLsbD_buildBv 6 _ i (by omega)]; simp [hi]
/-- `A6` (bit 5) is strictly fixed under every `PinPerm5`. -/
theorem permuteInput_a6_fixed (p : PinPerm5) (x : BitVec 6) : pinA6 (permuteInput p x) = pinA6 x := by
  unfold pinA6 permuteInput; rw [getLsbD_buildBv 6 _ 5 (by decide)]; simp
theorem lo5_permuteInput (p : PinPerm5) (x : BitVec 6) :
    lo5 (permuteInput p x) = permuteInput5 p (lo5 x) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lo5, permuteInput5, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [getLsbD_permuteInput_lt5 p x i hi, getLsbD_buildBv 5 _ i hi]; simp [hi, (p.fwd ⟨i, hi⟩).isLt]
theorem permuteInput_clearA6 (p : PinPerm5) (x : BitVec 6) :
    permuteInput p (clearA6 x) = clearA6 (permuteInput p x) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h5 : i < 5
  · rw [getLsbD_permuteInput_lt5 p _ i h5]
    simp only [clearA6, BitVec.getLsbD_and, getLsbD_permuteInput_lt5 p x i h5]
    have h1 : (0x1F#6).getLsbD (p.fwd ⟨i, h5⟩).val = true := by
      have hf := (p.fwd ⟨i, h5⟩).isLt; revert hf; generalize (p.fwd ⟨i, h5⟩).val = n
      intro hf; match n with | 0 | 1 | 2 | 3 | 4 => rfl
    have h2 : (0x1F#6).getLsbD i = true := by match i with | 0 | 1 | 2 | 3 | 4 => rfl
    rw [h1, h2]
  · have hi5 : i = 5 := by omega
    subst hi5; have ha6 := permuteInput_a6_fixed p (clearA6 x)
    unfold pinA6 at ha6; rw [ha6]; simp [clearA6]
theorem permuteInput_id (x : BitVec 6) : permuteInput PinPerm5.id x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold permuteInput; rw [getLsbD_buildBv 6 _ i hi]; by_cases h5 : i < 5 <;> simp [PinPerm5.id, h5]
theorem permuteInput_comp (p q : PinPerm5) (x : BitVec 6) :
    permuteInput (p.comp q) x = permuteInput q (permuteInput p x) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h5 : i < 5
  · rw [getLsbD_permuteInput_lt5 (p.comp q) x i h5,
        getLsbD_permuteInput_lt5 q (permuteInput p x) i h5,
        getLsbD_permuteInput_lt5 p x (q.fwd ⟨i, h5⟩).val (q.fwd ⟨i, h5⟩).isLt]; rfl
  · have hi5 : i = 5 := by omega
    subst hi5
    exact (permuteInput_a6_fixed (p.comp q) x).trans
      ((permuteInput_a6_fixed p x).symm.trans (permuteInput_a6_fixed q (permuteInput p x)).symm)
theorem permuteInput_symm_left (p : PinPerm5) (x : BitVec 6) :
    permuteInput p.symm (permuteInput p x) = x := by
  rw [← permuteInput_comp]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h5 : i < 5
  · rw [getLsbD_permuteInput_lt5 (p.comp p.symm) x i h5]; simp [PinPerm5.comp, PinPerm5.symm, p.right_inv]
  · have hi5 : i = 5 := by omega
    subst hi5; exact permuteInput_a6_fixed (p.comp p.symm) x
theorem permuteInput_symm_right (p : PinPerm5) (x : BitVec 6) :
    permuteInput p (permuteInput p.symm x) = x := permuteInput_symm_left p.symm x
theorem permuteInput_injective (p : PinPerm5) {x y : BitVec 6}
    (h : permuteInput p x = permuteInput p y) : x = y := by
  have h' := congrArg (permuteInput p.symm) h; rwa [permuteInput_symm_left, permuteInput_symm_left] at h'

/-! === 4. 64-Bit `INIT` Permutation & Master Invariance Theorems === -/
def permuteInit (p : PinPerm5) (init : BitVec 64) : BitVec 64 :=
  buildBv 64 fun idx => evalLut6 init (permuteInput p.symm (BitVec.ofNat 6 idx))
def permuteInit5 (p : PinPerm5) (tt5 : BitVec 32) : BitVec 32 :=
  buildBv 32 fun idx => evalLut5 tt5 (permuteInput5 p.symm (BitVec.ofNat 5 idx))
theorem evalLut6_permuteInit (p : PinPerm5) (init : BitVec 64) (x : BitVec 6) :
    evalLut6 (permuteInit p init) x = evalLut6 init (permuteInput p.symm x) := by
  unfold evalLut6 permuteInit; rw [getLsbD_buildBv 64 _ x.toNat x.isLt, BitVec.ofNat_toNat]; rfl

/-- **Master Theorem 1 (`LUT6` Pin-Permutation Invariance)**:
    For every `A1..A5` permutation `p` (fixing `A6`), every 64-bit `INIT`, and every 6-bit input `x`,
    `evalLut6 (permuteInit p init) (permuteInput p x) = evalLut6 init x`. -/
theorem lut6_pinperm_invariance (p : PinPerm5) (init : BitVec 64) (x : BitVec 6) :
    evalLut6 (permuteInit p init) (permuteInput p x) = evalLut6 init x := by
  rw [evalLut6_permuteInit, permuteInput_symm_left]

/-- **Master Theorem 2 (`LUT6_2` Dual-Output `O5` & `O6` Invariance)**:
    Holding `A6` fixed simultaneously preserves both `O5` and `O6` for all 64 inputs. -/
theorem lut6_2_dual_output_invariance (p : PinPerm5) (init : BitVec 64) (x : BitVec 6) :
    evalO5 (permuteInit p init) (permuteInput p x) = evalO5 init x ∧
    evalO6 (permuteInit p init) (permuteInput p x) = evalO6 init x := by
  refine ⟨?_, ?_⟩
  · rw [evalO5_eq_evalLut6_clearA6, evalO5_eq_evalLut6_clearA6,
        ← permuteInput_clearA6, lut6_pinperm_invariance]
  · rw [evalO6_eq_evalLut6, evalO6_eq_evalLut6, lut6_pinperm_invariance]

/-- Half separation: `permuteInit` commutes with `lo32` (no leakage across `A6 = 0` / `A6 = 1`). -/
theorem lo32_permuteInit (p : PinPerm5) (init : BitVec 64) :
    lo32 (permuteInit p init) = permuteInit5 p (lo32 init) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lo32, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  unfold permuteInit permuteInit5 evalLut6 evalLut5
  rw [getLsbD_buildBv 64 _ i (by omega), getLsbD_buildBv 32 _ i hi]
  have hlt32 := (permuteInput5 p.symm (BitVec.ofNat 5 i)).isLt
  simp only [BitVec.getLsbD_setWidth, hlt32, decide_true, Bool.true_and]; congr 1
  have hEq : permuteInput p.symm (BitVec.ofNat 6 i) =
             BitVec.ofNat 6 (permuteInput5 p.symm (BitVec.ofNat 5 i)).toNat := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    by_cases h5 : j < 5
    · rw [getLsbD_permuteInput_lt5 p.symm _ j h5, getLsbD_ofNat_lt hj]
      have hf := (p.symm.fwd ⟨j, h5⟩).isLt
      have hlsb : (permuteInput5 p.symm (BitVec.ofNat 5 i)).toNat.testBit j =
                  (permuteInput5 p.symm (BitVec.ofNat 5 i)).getLsbD j := by
        simp [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_getElem h5,
              BitVec.getElem_eq_testBit_toNat]
      rw [hlsb]; unfold permuteInput5; rw [getLsbD_buildBv 5 _ j h5]; simp only [h5, dite_true]
      rw [getLsbD_ofNat_lt (by omega : (p.symm.fwd ⟨j, h5⟩).val < 6), getLsbD_ofNat_lt hf]
    · have hj5 : j = 5 := by omega
      subst hj5; have ha6 := permuteInput_a6_fixed p.symm (BitVec.ofNat 6 i)
      unfold pinA6 at ha6; rw [ha6, getLsbD_ofNat_lt (by decide), getLsbD_ofNat_lt (by decide)]
      rw [Nat.testBit_lt_two_pow (by omega : i < 2 ^ 5),
          Nat.testBit_lt_two_pow (by omega : (permuteInput5 p.symm (BitVec.ofNat 5 i)).toNat < 2 ^ 5)]
  rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! === 5. Group Action, Boolean Automorphism & `A6`-Independence Laws === -/
theorem permuteInit_id (init : BitVec 64) : permuteInit PinPerm5.id init = init := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h := evalLut6_permuteInit PinPerm5.id init (BitVec.ofNat 6 i); unfold evalLut6 at h
  have hid : permuteInput PinPerm5.id.symm (BitVec.ofNat 6 i) = BitVec.ofNat 6 i :=
    permuteInput_id (BitVec.ofNat 6 i)
  simpa [hid, Nat.mod_eq_of_lt hi] using h
theorem permuteInit_comp (p q : PinPerm5) (init : BitVec 64) :
    permuteInit q (permuteInit p init) = permuteInit (p.comp q) init := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := evalLut6_permuteInit q (permuteInit p init) (BitVec.ofNat 6 i)
  have h2 := evalLut6_permuteInit p init (permuteInput q.symm (BitVec.ofNat 6 i))
  have h3 := evalLut6_permuteInit (p.comp q) init (BitVec.ofNat 6 i)
  unfold evalLut6 at h1 h2 h3; rw [h2] at h1
  have hcomp : permuteInput p.symm (permuteInput q.symm (BitVec.ofNat 6 i)) =
               permuteInput (p.comp q).symm (BitVec.ofNat 6 i) := by rw [← permuteInput_comp]; rfl
  rw [hcomp] at h1; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at h1 h3; exact h1.trans h3.symm
theorem permuteInit_symm_left (p : PinPerm5) (init : BitVec 64) :
    permuteInit p.symm (permuteInit p init) = init := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := evalLut6_permuteInit p.symm (permuteInit p init) (BitVec.ofNat 6 i)
  have h2 := evalLut6_permuteInit p init (permuteInput p (BitVec.ofNat 6 i))
  unfold evalLut6 at h1 h2
  change (permuteInit p.symm (permuteInit p init)).getLsbD (BitVec.ofNat 6 i).toNat =
         (permuteInit p init).getLsbD (permuteInput p (BitVec.ofNat 6 i)).toNat at h1
  rw [h2, permuteInput_symm_left] at h1; simpa [Nat.mod_eq_of_lt hi] using h1
theorem permuteInit_symm_right (p : PinPerm5) (init : BitVec 64) :
    permuteInit p (permuteInit p.symm init) = init := permuteInit_symm_left p.symm init
theorem permuteInit_injective (p : PinPerm5) {a b : BitVec 64}
    (h : permuteInit p a = permuteInit p b) : a = b := by
  have h' := congrArg (permuteInit p.symm) h; rwa [permuteInit_symm_left, permuteInit_symm_left] at h'
theorem permuteInit_not (p : PinPerm5) (init : BitVec 64) :
    permuteInit p (~~~init) = ~~~(permuteInit p init) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := evalLut6_permuteInit p (~~~init) (BitVec.ofNat 6 i)
  have h2 := evalLut6_permuteInit p init (BitVec.ofNat 6 i); unfold evalLut6 at h1 h2
  have hlt := (permuteInput p.symm (BitVec.ofNat 6 i)).isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, BitVec.getLsbD_not, hi, hlt,
             decide_true, Bool.true_and] at h1 h2 ⊢; rw [h1, h2]
theorem permuteInit_and (p : PinPerm5) (a b : BitVec 64) :
    permuteInit p (a &&& b) = permuteInit p a &&& permuteInit p b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := evalLut6_permuteInit p (a &&& b) (BitVec.ofNat 6 i)
  have h2 := evalLut6_permuteInit p a (BitVec.ofNat 6 i)
  have h3 := evalLut6_permuteInit p b (BitVec.ofNat 6 i); unfold evalLut6 at h1 h2 h3
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, BitVec.getLsbD_and] at h1 h2 h3 ⊢; rw [h1, h2, h3]
theorem permuteInit_xor (p : PinPerm5) (a b : BitVec 64) :
    permuteInit p (a ^^^ b) = permuteInit p a ^^^ permuteInit p b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := evalLut6_permuteInit p (a ^^^ b) (BitVec.ofNat 6 i)
  have h2 := evalLut6_permuteInit p a (BitVec.ofNat 6 i)
  have h3 := evalLut6_permuteInit p b (BitVec.ofNat 6 i); unfold evalLut6 at h1 h2 h3
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, BitVec.getLsbD_xor] at h1 h2 h3 ⊢; rw [h1, h2, h3]

def IndepOfA6 (init : BitVec 64) : Prop :=
  ∀ x : BitVec 6, evalLut6 init (x ^^^ (1#6 <<< 5)) = evalLut6 init x
private theorem permuteInput_flipA6 (p : PinPerm5) (x : BitVec 6) :
    permuteInput p (x ^^^ (1#6 <<< 5)) = permuteInput p x ^^^ (1#6 <<< 5) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h5 : i < 5
  · rw [getLsbD_permuteInput_lt5 p _ i h5, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        getLsbD_permuteInput_lt5 p x i h5, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    have hf := (p.fwd ⟨i, h5⟩).isLt; simp [h5, hf]
  · have hi5 : i = 5 := by omega
    subst hi5; have h1 := permuteInput_a6_fixed p (x ^^^ (1#6 <<< 5))
    have h2 := permuteInput_a6_fixed p x
    unfold pinA6 at h1 h2; rw [h1, BitVec.getLsbD_xor, BitVec.getLsbD_xor, h2]
theorem indepOfA6_permuteInit_iff (p : PinPerm5) (init : BitVec 64) :
    IndepOfA6 (permuteInit p init) ↔ IndepOfA6 init := by
  constructor
  · intro h x
    have h1 := lut6_pinperm_invariance p init (x ^^^ (1#6 <<< 5))
    have h2 := lut6_pinperm_invariance p init x
    rw [permuteInput_flipA6] at h1; rw [← h1, h (permuteInput p x), h2]
  · intro h x; rw [evalLut6_permuteInit, evalLut6_permuteInit, permuteInput_flipA6]
    exact h (permuteInput p.symm x)

/-! === 6. O(1) Bit-Parallel Adjacent-Pin Swaps (`A1↔A2 .. A4↔A5`) === -/
private def maskSame (k : Fin 4) : BitVec 64 := match k.val with
  | 0 => 0x9999999999999999#64 | 1 => 0xC3C3C3C3C3C3C3C3#64
  | 2 => 0xF00FF00FF00FF00F#64 | _ => 0xFF0000FFFF0000FF#64
private def mask10 (k : Fin 4) : BitVec 64 := match k.val with
  | 0 => 0x2222222222222222#64 | 1 => 0x0C0C0C0C0C0C0C0C#64
  | 2 => 0x00F000F000F000F0#64 | _ => 0x0000FF000000FF00#64
private def mask01 (k : Fin 4) : BitVec 64 := match k.val with
  | 0 => 0x4444444444444444#64 | 1 => 0x3030303030303030#64
  | 2 => 0x0F000F000F000F00#64 | _ => 0x00FF000000FF0000#64
private def shiftAmt (k : Fin 4) : Nat := 2 ^ k.val
/-- Standard Xilinx Series-7 O(1) bit-parallel adjacent-pin swap on 64-bit `INIT` (`k : Fin 4`). -/
def swapAdjInit (k : Fin 4) (init : BitVec 64) : BitVec 64 :=
  (init &&& maskSame k) ||| ((init &&& mask10 k) <<< shiftAmt k) ||| ((init &&& mask01 k) >>> shiftAmt k)

private theorem swapAdj_mask_spec :
    ∀ k : Fin 4, ∀ x : BitVec 6,
      ((maskSame k).getLsbD x.toNat = decide (x.getLsbD k.val = x.getLsbD (k.val + 1))) ∧
      ((!decide (x.toNat < shiftAmt k) && (mask10 k).getLsbD (x.toNat - shiftAmt k)) =
         decide (x.getLsbD k.val = false ∧ x.getLsbD (k.val + 1) = true)) ∧
      ((mask01 k).getLsbD (shiftAmt k + x.toNat) =
         decide (x.getLsbD k.val = true ∧ x.getLsbD (k.val + 1) = false)) := by decide
private theorem swapAdj_idx_spec :
    ∀ k : Fin 4, ∀ x : BitVec 6,
      (permuteInput (PinPerm5.swapAdj k).symm x).toNat =
        if x.getLsbD k.val = x.getLsbD (k.val + 1) then x.toNat
        else if x.getLsbD k.val = false then x.toNat - shiftAmt k
        else shiftAmt k + x.toNat := by decide

/-- **Bit-Parallel Equivalence**: O(1) masked shift `swapAdjInit k` equals
    `permuteInit (PinPerm5.swapAdj k)` for all `2^64` `INIT` words and all `k ∈ {0,1,2,3}`. -/
theorem swapAdjInit_eq_permuteInit (k : Fin 4) (init : BitVec 64) :
    swapAdjInit k init = permuteInit (PinPerm5.swapAdj k) init := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let x : BitVec 6 := BitVec.ofNat 6 i
  have hxi : x.toNat = i := by simp [x, Nat.mod_eq_of_lt hi]
  have ⟨hs, h10, h01⟩ := swapAdj_mask_spec k x; have hidx := swapAdj_idx_spec k x
  have h2 := evalLut6_permuteInit (PinPerm5.swapAdj k) init x
  unfold evalLut6 at h2; rw [hxi] at h2 hs h10 h01 hidx; rw [h2, hidx]; unfold swapAdjInit
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  rw [hs, h01]
  have h10' : (!decide (i < shiftAmt k) &&
               (init.getLsbD (i - shiftAmt k) && (mask10 k).getLsbD (i - shiftAmt k))) =
              (init.getLsbD (i - shiftAmt k) &&
               decide (x.getLsbD k.val = false ∧ x.getLsbD (k.val + 1) = true)) := by
    rw [← h10]
    cases decide (i < shiftAmt k) <;> cases init.getLsbD (i - shiftAmt k) <;>
      cases (mask10 k).getLsbD (i - shiftAmt k) <;> rfl
  rw [h10']; cases x.getLsbD k.val <;> cases x.getLsbD (k.val + 1) <;> simp

def swapAdjSeqInit : List (Fin 4) → BitVec 64 → BitVec 64
  | [], init => init
  | k :: ks, init => swapAdjSeqInit ks (swapAdjInit k init)
def swapAdjSeqPerm : List (Fin 4) → PinPerm5
  | [] => PinPerm5.id
  | k :: ks => (PinPerm5.swapAdj k).comp (swapAdjSeqPerm ks)
theorem swapAdjSeqInit_eq_permuteInit (ks : List (Fin 4)) (init : BitVec 64) :
    swapAdjSeqInit ks init = permuteInit (swapAdjSeqPerm ks) init := by
  induction ks generalizing init with
  | nil => exact (permuteInit_id init).symm
  | cons k ks ih =>
    unfold swapAdjSeqInit swapAdjSeqPerm; rw [ih, swapAdjInit_eq_permuteInit, permuteInit_comp]
/-- **End-to-End Router Pin-Swap Soundness**: Any sequence of adjacent `A1..A5` bit-parallel
    swaps preserves both `O5` and `O6` (`LUT6` / `LUT6_2`) for all `2^64` `INIT` values. -/
theorem swapAdjSeq_sound (ks : List (Fin 4)) (init : BitVec 64) (x : BitVec 6) :
    evalO5 (swapAdjSeqInit ks init) (permuteInput (swapAdjSeqPerm ks) x) = evalO5 init x ∧
    evalO6 (swapAdjSeqInit ks init) (permuteInput (swapAdjSeqPerm ks) x) = evalO6 init x := by
  rw [swapAdjSeqInit_eq_permuteInit]; exact lut6_2_dual_output_invariance (swapAdjSeqPerm ks) init x

/-! === 7. Negative-Control Counterexamples (Precondition Necessity) === -/
def swapA5A6Input (x : BitVec 6) : BitVec 6 :=
  buildBv 6 fun i => if i = 4 then x.getLsbD 5 else if i = 5 then x.getLsbD 4 else x.getLsbD i
def swapA5A6Init (init : BitVec 64) : BitVec 64 :=
  buildBv 64 fun idx => evalLut6 init (swapA5A6Input (BitVec.ofNat 6 idx))
/-- **Negative Control 1 (`A6`-fixity is necessary for `LUT6_2` `O5`)**. -/
theorem neg_ctrl_perm_a6_breaks_o5 :
    let init : BitVec 64 := 0x00000000FFFF0000#64
    ∃ x : BitVec 6,
      evalO6 (swapA5A6Init init) (swapA5A6Input x) = evalO6 init x ∧
      evalO5 (swapA5A6Init init) (swapA5A6Input x) ≠ evalO5 init x := by
  refine ⟨16#6, by decide, by decide⟩
/-- **Negative Control 2 (Bijectivity on `A1..A5` is necessary)**. -/
theorem neg_ctrl_nonbijective_map_fails :
    let collapseA2ToA1 : BitVec 6 → BitVec 6 := fun x =>
      buildBv 6 fun i => if i = 1 then x.getLsbD 0 else x.getLsbD i
    let initA2 : BitVec 64 := 0xCCCCCCCCCCCCCCCC#64
    ∀ init' : BitVec 64, ∃ x : BitVec 6, evalLut6 init' (collapseA2ToA1 x) ≠ evalLut6 initA2 x := by
  intro collapseA2ToA1 initA2 init'
  have hsame : collapseA2ToA1 0#6 = collapseA2ToA1 2#6 := by decide
  have hdiff : evalLut6 initA2 0#6 ≠ evalLut6 initA2 2#6 := by decide
  by_cases h0 : evalLut6 init' (collapseA2ToA1 0#6) = evalLut6 initA2 0#6
  · refine ⟨2#6, ?_⟩; rw [← hsame, h0]; exact hdiff
  · exact ⟨0#6, h0⟩
/-- **Negative Control 3 (Skipping `INIT` permutation breaks `LUT6` evaluation)**. -/
theorem neg_ctrl_unpermuted_init_fails :
    let p := PinPerm5.swapAdj ⟨0, by decide⟩
    let initA1 : BitVec 64 := 0xAAAAAAAAAAAAAAAA#64
    ∃ x : BitVec 6, evalLut6 initA1 (permuteInput p x) ≠ evalLut6 initA1 x := by
  exact ⟨1#6, by decide⟩
def cycle3Perm : PinPerm5 where
  fwd := fun i => match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | _ => i
  inv := fun i => match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨1, by decide⟩ | _ => i
  left_inv := by decide
  right_inv := by decide
/-- **Negative Control 4 (Inverse-vs-forward directionality matters for non-involutive permutations)**. -/
theorem neg_ctrl_wrong_direction_init_fails :
    let initA1 : BitVec 64 := 0xAAAAAAAAAAAAAAAA#64
    ∃ x : BitVec 6,
      evalLut6 (permuteInit cycle3Perm.symm initA1) (permuteInput cycle3Perm x) ≠ evalLut6 initA1 x := by
  exact ⟨1#6, by decide⟩

end ZedK7Lut6PinPermInvariance
