/-
  Wave 86 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/ZstdFseTansDecodeTableSound.lean

  Formalizes Zstandard Finite State Entropy (FSE / tANS, RFC 8878 §4.1) state-transition
  table construction, spread-permutation bijectivity, bounds safety, and bit-exact
  encode/decode roundtrip soundness:

    1. RFC 8878 normalized symbol frequency model (`RawFreq`, `effectiveFreq`, `ValidFreqs`)
       including `-1` ("less than 1") probability slots mapped to effective count `1`.
    2. RFC 8878 §4.1.1 spread permutation (`zstdStep`, `spreadPos`, `spreadPosInv`) via
       constructive Hensel-lifted odd modular inverse (`oddInvPow2`), proving an exact
       two-sided bijection on `[0, 2^L - 1]` for all `L ≥ 4` (covering RFC 8878 `tableLog ≥ 5`).
    3. Prefix-sum linear slot bijection (`linearSlot` / `fromLinearSlot`) between valid
       symbol sub-states `(sym, x)` with `f_sym ≤ x < 2 * f_sym` and `[0, 2^L - 1]`.
    4. tANS sub-state bit-width & baseline arithmetic (`fseNbBits`, `fseBaseline`,
       `fseSplitState`), proving that for every symbol with `1 ≤ f_sym ≤ 2^L`, the
       intervals `[baseline(x), baseline(x) + 2^{nbBits(x)} - 1]` for `x ∈ [f_sym, 2*f_sym - 1]`
       form an exact disjoint partition of `[0, 2^L - 1]`, guaranteeing zero out-of-bounds
       state transitions.
    5. Concrete materialized decode table (`buildDecodeTable`) and inverse encode lookup
       (`encodeStateOf`), explicit bit-vector packing (`encodeBits` / `decodeBits`), single-step
       encode/decode bijection (`fse_encode_decode_step_roundtrip`, `fse_decode_encode_step_roundtrip`),
       and multi-step stream roundtrip soundness (`zstd_fse_tans_master_soundness`).
    6. Five concrete negative-control counterexample/refutation theorems proving every
       precondition (`L ≥ 4`, `f_s > 0`, `freqs.sum = 2^L`, exact `nbBits`, non-truncated
       bitstream) is necessary.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/ZstdFseTansDecodeTableSound.lean
-/

namespace ZedVerify.ZstdFseTansDecodeTableSound

/-! ## Section 1: Normalized Symbol Frequencies & Power-of-Two Table Size -/

/-- Table size `R = 2 ^ L` for accuracy log `L`. -/
def tableSize (L : Nat) : Nat := 2 ^ L

theorem tableSize_pos (L : Nat) : 0 < tableSize L := by
  unfold tableSize
  exact Nat.two_pow_pos L

/-- RFC 8878 §4.1.1 normalized symbol probability entry:
    - `zero`: absent symbol (0 table slots)
    - `lessThanOne`: probability `-1` (occupies 1 table slot at high end, effective count 1)
    - `pos k`: positive normalized count `k + 1` -/
inductive RawFreq where
  | zero : RawFreq
  | lessThanOne : RawFreq
  | pos : Nat → RawFreq
  deriving Repr, DecidableEq

/-- Effective table slot count for an RFC 8878 normalized probability entry. -/
def effectiveFreq : RawFreq → Nat
  | .zero => 0
  | .lessThanOne => 1
  | .pos k => k + 1

/-- Convert a list of raw RFC 8878 probabilities to effective slot counts. -/
def effectiveFreqs (raw : List RawFreq) : List Nat :=
  raw.map effectiveFreq

/-- A normalized effective frequency table is valid for accuracy log `L` iff its counts
    sum to `2 ^ L`. -/
def ValidFreqs (L : Nat) (freqs : List Nat) : Prop :=
  freqs.sum = tableSize L

/-- A symbol index `sym` is active in `freqs` iff `sym < freqs.length` and `freqs[sym] > 0`. -/
def ActiveSymbol (freqs : List Nat) (sym : Nat) : Prop :=
  ∃ h : sym < freqs.length, 0 < freqs[sym]

theorem activeSymbol_le_sum {freqs : List Nat} {sym : Nat} (h : sym < freqs.length) :
    freqs[sym] ≤ freqs.sum := by
  induction freqs generalizing sym with
  | nil => simp at h
  | cons f rest ih =>
    cases sym with
    | zero =>
      simp [List.sum_cons]
    | succ s =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
      have hsub := ih h
      simp only [List.getElem_cons_succ, List.sum_cons]
      omega

/-! ## Section 2: RFC 8878 Spread Permutation & Constructive Hensel Inverse Bijection -/

/-- RFC 8878 §4.1.1 spread step `(tableSize >>> 1) + (tableSize >>> 3) + 3`. -/
def zstdStep (L : Nat) : Nat :=
  (tableSize L / 2) + (tableSize L / 8) + 3

theorem pow2_div_two_even {L : Nat} (hL : 2 ≤ L) : (2 ^ L / 2) % 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  have h1 : 2 ^ (k + 2) = 4 * 2 ^ k := by
    rw [Nat.pow_succ, Nat.pow_succ]
    omega
  rw [h1]
  have h2 : 4 * 2 ^ k / 2 = 2 * 2 ^ k := by omega
  rw [h2]
  omega

theorem pow2_div_eight_even {L : Nat} (hL : 4 ≤ L) : (2 ^ L / 8) % 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 4 := ⟨L - 4, by omega⟩
  have h1 : 2 ^ (k + 4) = 16 * 2 ^ k := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    omega
  rw [h1]
  have h2 : 16 * 2 ^ k / 8 = 2 * 2 ^ k := by omega
  rw [h2]
  omega

/-- For all `L ≥ 4` (including all RFC 8878 `tableLog ∈ [5, 15]`), `zstdStep L` is odd. -/
theorem zstdStep_odd {L : Nat} (hL : 4 ≤ L) : zstdStep L % 2 = 1 := by
  unfold zstdStep tableSize
  have h2 : (2 ^ L / 2) % 2 = 0 := pow2_div_two_even (by omega)
  have h8 : (2 ^ L / 8) % 2 = 0 := pow2_div_eight_even hL
  omega

/-- Constructive Hensel-lifted modular inverse of an odd `step` modulo `2 ^ k`. -/
def oddInvPow2 (step : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let x := oddInvPow2 step k
    if (step * x) % 2 ^ (k + 1) = 1 then x else x + 2 ^ k

theorem oddInvPow2_spec {step : Nat} (hodd : step % 2 = 1) (k : Nat) :
    (step * oddInvPow2 step k) % 2 ^ k = 1 % 2 ^ k := by
  induction k with
  | zero =>
    simp [oddInvPow2]
  | succ k ih =>
    cases k with
    | zero =>
      simp [oddInvPow2, hodd]
    | succ m =>
      have hpow_ge2 : 2 ≤ 2 ^ (m + 1) := by
        have hp : 1 ≤ 2 ^ m := Nat.two_pow_pos m
        rw [Nat.pow_succ]
        omega
      have h1mod : 1 % 2 ^ (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      have h1mod2 : 1 % 2 ^ (m + 2) = 1 := by
        have hp : 2 ≤ 2 ^ (m + 2) := by
          rw [Nat.pow_succ]
          omega
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1mod] at ih
      rw [h1mod2]
      have hunfold : oddInvPow2 step (m + 2) =
          let x := oddInvPow2 step (m + 1)
          if (step * x) % 2 ^ (m + 2) = 1 then x else x + 2 ^ (m + 1) := rfl
      rw [hunfold]
      dsimp only []
      generalize hx : oddInvPow2 step (m + 1) = x at ih ⊢
      by_cases hcond : (step * x) % 2 ^ (m + 2) = 1
      · simp [hcond]
      · simp only [hcond, ↓reduceIte]
        have hdiv : step * x = 2 ^ (m + 1) * (step * x / 2 ^ (m + 1)) + 1 := by
          have := Nat.div_add_mod (step * x) (2 ^ (m + 1))
          omega
        have hpow_step : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
          rw [Nat.pow_succ]
          omega
        generalize hq : step * x / 2 ^ (m + 1) = q at hdiv
        have hq_odd : q % 2 = 1 := by
          cases hqmod : q % 2 with
          | zero =>
            obtain ⟨q2, hq2⟩ : ∃ q2, q = 2 * q2 := ⟨q / 2, by omega⟩
            have hmul : step * x = 2 ^ (m + 2) * q2 + 1 := by
              calc step * x
                  = 2 ^ (m + 1) * q + 1 := hdiv
                _ = 2 ^ (m + 1) * (2 * q2) + 1 := by rw [hq2]
                _ = (2 * 2 ^ (m + 1)) * q2 + 1 := by
                    rw [Nat.mul_left_comm, Nat.mul_assoc]
                _ = 2 ^ (m + 2) * q2 + 1 := by rw [← hpow_step]
            have hmod1 : (step * x) % 2 ^ (m + 2) = 1 := by
              rw [hmul, Nat.mul_add_mod, h1mod2]
            exact absurd hmod1 hcond
          | succ r =>
            have : q % 2 < 2 := Nat.mod_lt q (by omega)
            omega
        obtain ⟨s2, hs2⟩ : ∃ s2, q + step = 2 * s2 := ⟨(q + step) / 2, by omega⟩
        have hmul2 : step * (x + 2 ^ (m + 1)) = 2 ^ (m + 2) * s2 + 1 := by
          calc step * (x + 2 ^ (m + 1))
              = step * x + step * 2 ^ (m + 1) := Nat.mul_add _ _ _
            _ = (2 ^ (m + 1) * q + 1) + 2 ^ (m + 1) * step := by
                rw [hdiv, Nat.mul_comm step (2 ^ (m + 1))]
            _ = 2 ^ (m + 1) * (q + step) + 1 := by
                rw [Nat.mul_add]
                omega
            _ = 2 ^ (m + 1) * (2 * s2) + 1 := by rw [hs2]
            _ = (2 * 2 ^ (m + 1)) * s2 + 1 := by
                rw [Nat.mul_left_comm, Nat.mul_assoc]
            _ = 2 ^ (m + 2) * s2 + 1 := by rw [← hpow_step]
        rw [hmul2, Nat.mul_add_mod, h1mod2]

/-- Forward spread map: linear slot `idx` -> decode table state `(idx * step) % 2^L`. -/
def spreadPos (L step idx : Nat) : Nat :=
  (idx * step) % tableSize L

/-- Inverse spread map: decode table state `st` -> linear slot `(st * oddInvPow2 step L) % 2^L`. -/
def spreadPosInv (L step st : Nat) : Nat :=
  (st * oddInvPow2 step L) % tableSize L

theorem spreadPos_lt (L step idx : Nat) : spreadPos L step idx < tableSize L :=
  Nat.mod_lt _ (tableSize_pos L)

theorem spreadPosInv_lt (L step st : Nat) : spreadPosInv L step st < tableSize L :=
  Nat.mod_lt _ (tableSize_pos L)

theorem spreadPosInv_spreadPos {L step idx : Nat}
    (hodd : step % 2 = 1) (hidx : idx < tableSize L) :
    spreadPosInv L step (spreadPos L step idx) = idx := by
  unfold spreadPosInv spreadPos tableSize at *
  have hinv := oddInvPow2_spec hodd L
  rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, hinv, ← Nat.mul_mod]
  cases L with
  | zero =>
    simp at hidx
    simp [hidx]
  | succ m =>
    rw [Nat.mul_one, Nat.mod_eq_of_lt hidx]

theorem spreadPos_spreadPosInv {L step st : Nat}
    (hodd : step % 2 = 1) (hst : st < tableSize L) :
    spreadPos L step (spreadPosInv L step st) = st := by
  unfold spreadPosInv spreadPos tableSize at *
  have hinv := oddInvPow2_spec hodd L
  rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm (oddInvPow2 step L) step,
      Nat.mul_mod, hinv, ← Nat.mul_mod]
  cases L with
  | zero =>
    simp at hst
    simp [hst]
  | succ m =>
    rw [Nat.mul_one, Nat.mod_eq_of_lt hst]

/-- RFC 8878 spread permutation is a two-sided bijection on `[0, 2^L - 1]` for all `L ≥ 4`. -/
theorem zstdSpread_bijection {L : Nat} (hL : 4 ≤ L) :
    (∀ idx < tableSize L, spreadPosInv L (zstdStep L) (spreadPos L (zstdStep L) idx) = idx) ∧
    (∀ st < tableSize L, spreadPos L (zstdStep L) (spreadPosInv L (zstdStep L) st) = st) := by
  have hodd := zstdStep_odd hL
  exact ⟨fun _ h => spreadPosInv_spreadPos hodd h, fun _ h => spreadPos_spreadPosInv hodd h⟩

/-! ## Section 3: Linear Slot Bijection for Symbol Sub-States `(sym, x)` -/

/-- Prefix sum of effective frequencies before symbol `sym`. -/
def prefixSum (freqs : List Nat) (sym : Nat) : Nat :=
  (freqs.take sym).sum

/-- Map a valid symbol sub-state `(sym, x)` (with `f_sym ≤ x < 2 * f_sym`) to its linear slot
    in `[0, freqs.sum - 1]`. -/
def linearSlot (freqs : List Nat) (sym x : Nat) : Nat :=
  prefixSum freqs sym + (x - freqs.getD sym 0)

/-- Inverse of `linearSlot`: decode linear slot `idx < freqs.sum` to `(sym, x)`. -/
def fromLinearSlotAux : List Nat → Nat → Nat → Nat × Nat
  | [], sym, idx => (sym, idx)
  | f :: rest, sym, idx =>
    if idx < f then (sym, f + idx)
    else fromLinearSlotAux rest (sym + 1) (idx - f)

def fromLinearSlot (freqs : List Nat) (idx : Nat) : Nat × Nat :=
  fromLinearSlotAux freqs 0 idx

theorem linearSlot_lt_sum {freqs : List Nat} {sym x : Nat}
    (hsym : sym < freqs.length) (hlo : freqs[sym] ≤ x) (hhi : x < 2 * freqs[sym]) :
    linearSlot freqs sym x < freqs.sum := by
  induction freqs generalizing sym with
  | nil => simp at hsym
  | cons f rest ih =>
    cases sym with
    | zero =>
      simp only [linearSlot, prefixSum, List.take_zero, List.sum_nil, Nat.zero_add,
                 List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
                 List.getElem_cons_zero, List.sum_cons] at hlo hhi ⊢
      omega
    | succ s =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hsym
      simp only [List.getElem_cons_succ] at hlo hhi
      have hsub := ih hsym hlo hhi
      simp only [linearSlot, prefixSum, List.take_succ_cons, List.sum_cons,
                 List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hsub ⊢
      omega

theorem fromLinearSlotAux_linearSlot (freqs : List Nat) (base sym x : Nat)
    (hsym : sym < freqs.length) (hlo : freqs[sym] ≤ x) (hhi : x < 2 * freqs[sym]) :
    fromLinearSlotAux freqs base (linearSlot freqs sym x) = (base + sym, x) := by
  induction freqs generalizing base sym with
  | nil => simp at hsym
  | cons f rest ih =>
    cases sym with
    | zero =>
      simp only [linearSlot, prefixSum, List.take_zero, List.sum_nil, Nat.zero_add,
                 List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
                 List.getElem_cons_zero] at hlo hhi ⊢
      have hlt : x - f < f := by omega
      simp [fromLinearSlotAux, hlt]
      omega
    | succ s =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hsym
      simp only [List.getElem_cons_succ] at hlo hhi
      have hslot : linearSlot (f :: rest) (s + 1) x = f + linearSlot rest s x := by
        simp only [linearSlot, prefixSum, List.take_succ_cons, List.sum_cons,
                   List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        omega
      rw [hslot]
      have hnotlt : ¬ (f + linearSlot rest s x < f) := by omega
      simp only [fromLinearSlotAux, hnotlt, ↓reduceIte, Nat.add_sub_cancel_left]
      have hrec := ih (base + 1) s hsym hlo hhi
      rw [hrec]
      have : base + 1 + s = base + (s + 1) := by omega
      rw [this]

theorem fromLinearSlot_linearSlot {freqs : List Nat} {sym x : Nat}
    (hsym : sym < freqs.length) (hlo : freqs[sym] ≤ x) (hhi : x < 2 * freqs[sym]) :
    fromLinearSlot freqs (linearSlot freqs sym x) = (sym, x) := by
  unfold fromLinearSlot
  have h := fromLinearSlotAux_linearSlot freqs 0 sym x hsym hlo hhi
  simpa using h

theorem fromLinearSlotAux_spec (freqs : List Nat) (base idx : Nat) (hidx : idx < freqs.sum) :
    let res := fromLinearSlotAux freqs base idx
    ∃ sym : Nat, res.1 = base + sym ∧
      ∃ hsym : sym < freqs.length,
        0 < freqs[sym] ∧
        freqs[sym] ≤ res.2 ∧
        res.2 < 2 * freqs[sym] ∧
        linearSlot freqs sym res.2 = idx := by
  induction freqs generalizing base idx with
  | nil => simp at hidx
  | cons f rest ih =>
    by_cases hlt : idx < f
    · refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [fromLinearSlotAux, hlt]
      · simp
      · simp; omega
      · simp [fromLinearSlotAux, hlt]
      · simp [fromLinearSlotAux, hlt]; omega
      · simp [fromLinearSlotAux, hlt, linearSlot, prefixSum, List.getD_eq_getElem?_getD]
    · simp only [List.sum_cons] at hidx
      have hidx' : idx - f < rest.sum := by omega
      obtain ⟨s, h1, hs, hpos, hlo, hhi, hlin⟩ := ih (base + 1) (idx - f) hidx'
      refine ⟨s + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [fromLinearSlotAux, hlt, ↓reduceIte]
        rw [h1]; omega
      · simp only [List.length_cons]; omega
      · simp only [List.getElem_cons_succ]; exact hpos
      · simp only [fromLinearSlotAux, hlt, ↓reduceIte, List.getElem_cons_succ]; exact hlo
      · simp only [fromLinearSlotAux, hlt, ↓reduceIte, List.getElem_cons_succ]; exact hhi
      · simp only [fromLinearSlotAux, hlt, ↓reduceIte]
        have hslot : linearSlot (f :: rest) (s + 1) (fromLinearSlotAux rest (base + 1) (idx - f)).2
            = f + linearSlot rest s (fromLinearSlotAux rest (base + 1) (idx - f)).2 := by
          simp only [linearSlot, prefixSum, List.take_succ_cons, List.sum_cons,
                     List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          omega
        rw [hslot, hlin]
        omega

theorem fromLinearSlot_spec {freqs : List Nat} {idx : Nat} (hidx : idx < freqs.sum) :
    let (sym, x) := fromLinearSlot freqs idx
    ∃ hsym : sym < freqs.length,
      0 < freqs[sym] ∧
      freqs[sym] ≤ x ∧
      x < 2 * freqs[sym] ∧
      linearSlot freqs sym x = idx := by
  unfold fromLinearSlot
  obtain ⟨sym, h1, hsym, hpos, hlo, hhi, hlin⟩ := fromLinearSlotAux_spec freqs 0 idx hidx
  simp only [Nat.zero_add] at h1
  have heq : fromLinearSlotAux freqs 0 idx = (sym, (fromLinearSlotAux freqs 0 idx).2) := by
    cases h : fromLinearSlotAux freqs 0 idx
    simp only [h] at h1
    subst h1
    rfl
  rw [heq]
  exact ⟨hsym, hpos, hlo, hhi, hlin⟩

/-! ## Section 4: tANS Bit-Width, Baseline, State-Splitting & Interval Partition Bijection -/

/-- Helper loop computing `nbBits` such that `2^L ≤ x * 2^nbBits < 2^(L+1)`. -/
def fseNbBitsLoop (R x k : Nat) : Nat → Nat
  | 0 => k
  | fuel + 1 =>
    if R ≤ x then k
    else fseNbBitsLoop R (2 * x) (k + 1) fuel

/-- RFC 8878 §4.1.1 `nbBits` for sub-state `x` at accuracy log `L`. -/
def fseNbBits (L x : Nat) : Nat :=
  fseNbBitsLoop (tableSize L) x 0 L

/-- RFC 8878 §4.1.1 `newState` / `baseline` for sub-state `x` at accuracy log `L`. -/
def fseBaseline (L x : Nat) : Nat :=
  x * 2 ^ fseNbBits L x - tableSize L

theorem fseNbBitsLoop_spec (L x k fuel : Nat)
    (hx_hi : x < 2 * tableSize L)
    (hx_lo : tableSize L ≤ x * 2 ^ fuel) :
    let res := fseNbBitsLoop (tableSize L) x k fuel
    k ≤ res ∧ res ≤ k + fuel ∧
      tableSize L ≤ x * 2 ^ (res - k) ∧
      x * 2 ^ (res - k) < 2 * tableSize L := by
  induction fuel generalizing x k with
  | zero =>
    dsimp only [fseNbBitsLoop]
    rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    rw [Nat.pow_zero, Nat.mul_one] at hx_lo
    exact ⟨Nat.le_refl k, Nat.le_refl k, hx_lo, hx_hi⟩
  | succ f ih =>
    dsimp only [fseNbBitsLoop]
    by_cases hge : tableSize L ≤ x
    · simp only [hge, ↓reduceIte]
      rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      exact ⟨Nat.le_refl k, by omega, hge, hx_hi⟩
    · simp only [hge, ↓reduceIte]
      have hx2_hi : 2 * x < 2 * tableSize L := by omega
      have hx2_lo : tableSize L ≤ (2 * x) * 2 ^ f := by
        have : (2 * x) * 2 ^ f = x * 2 ^ (f + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm 2 x, Nat.mul_assoc, Nat.mul_comm (2 ^ f) 2]
        omega
      obtain ⟨hge_k, hle_k, hlo, hhi⟩ := ih (2 * x) (k + 1) hx2_hi hx2_lo
      generalize hres : fseNbBitsLoop (tableSize L) (2 * x) (k + 1) f = res at hge_k hle_k hlo hhi ⊢
      have hpow_eq : (2 * x) * 2 ^ (res - (k + 1)) = x * 2 ^ (res - k) := by
        have hsub : res - k = (res - (k + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm 2 x, Nat.mul_assoc,
            Nat.mul_comm (2 ^ (res - (k + 1))) 2]
      rw [hpow_eq] at hlo hhi
      exact ⟨by omega, by omega, hlo, hhi⟩

theorem fseNbBits_spec {L x : Nat} (hx_pos : 0 < x) (hx_le : x < 2 * tableSize L) :
    fseNbBits L x ≤ L ∧
      tableSize L ≤ x * 2 ^ fseNbBits L x ∧
      x * 2 ^ fseNbBits L x < 2 * tableSize L := by
  unfold fseNbBits
  have hx_lo : tableSize L ≤ x * 2 ^ L := by
    unfold tableSize
    have : 1 * 2 ^ L ≤ x * 2 ^ L := Nat.mul_le_mul_right (2 ^ L) hx_pos
    simpa using this
  obtain ⟨_, hle, hlo, hhi⟩ := fseNbBitsLoop_spec L x 0 L hx_le hx_lo
  simp only [Nat.zero_add, Nat.sub_zero] at hle hlo hhi
  exact ⟨hle, hlo, hhi⟩

/-- Uniqueness of `nbBits`: at most one shift `k` places `x * 2^k` into `[2^L, 2^(L+1) - 1]`. -/
theorem fseNbBits_unique {L x k1 k2 : Nat}
    (h1_lo : tableSize L ≤ x * 2 ^ k1) (h1_hi : x * 2 ^ k1 < 2 * tableSize L)
    (h2_lo : tableSize L ≤ x * 2 ^ k2) (h2_hi : x * 2 ^ k2 < 2 * tableSize L) :
    k1 = k2 := by
  rcases Nat.lt_trichotomy k1 k2 with hlt | heq | hgt
  · have hle : k1 + 1 ≤ k2 := hlt
    have hpow : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by omega) hle
    have hmul : 2 * (x * 2 ^ k1) ≤ x * 2 ^ k2 := by
      calc 2 * (x * 2 ^ k1)
          = x * (2 ^ k1 * 2) := by rw [Nat.mul_comm 2 (x * 2 ^ k1), Nat.mul_assoc]
        _ = x * 2 ^ (k1 + 1) := by rw [Nat.pow_succ]
        _ ≤ x * 2 ^ k2 := Nat.mul_le_mul_left x hpow
    omega
  · exact heq
  · have hle : k2 + 1 ≤ k1 := hgt
    have hpow : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by omega) hle
    have hmul : 2 * (x * 2 ^ k2) ≤ x * 2 ^ k1 := by
      calc 2 * (x * 2 ^ k2)
          = x * (2 ^ k2 * 2) := by rw [Nat.mul_comm 2 (x * 2 ^ k2), Nat.mul_assoc]
        _ = x * 2 ^ (k2 + 1) := by rw [Nat.pow_succ]
        _ ≤ x * 2 ^ k1 := Nat.mul_le_mul_left x hpow
    omega

/-- Transition bounds safety: for any valid sub-state `x` and `bits < 2 ^ fseNbBits L x`,
    the next decode state `fseBaseline L x + bits` is strictly `< tableSize L`. -/
theorem fseBaseline_add_lt {L x bits : Nat}
    (hx_pos : 0 < x) (hx_le : x < 2 * tableSize L)
    (hbits : bits < 2 ^ fseNbBits L x) :
    fseBaseline L x + bits < tableSize L := by
  obtain ⟨hnb_le, hlo, hhi⟩ := fseNbBits_spec hx_pos hx_le
  unfold fseBaseline
  generalize hnb : fseNbBits L x = nb at hnb_le hlo hhi hbits ⊢
  have hpow_split : 2 * tableSize L = 2 ^ (L + 1 - nb) * 2 ^ nb := by
    unfold tableSize
    rw [← Nat.pow_add]
    have hexp : L + 1 - nb + nb = L + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.mul_comm]
  have hx_lt_quot : x < 2 ^ (L + 1 - nb) := by
    cases Nat.lt_or_ge x (2 ^ (L + 1 - nb)) with
    | inl h => exact h
    | inr hge =>
      have hmul := Nat.mul_le_mul_right (2 ^ nb) hge
      rw [← hpow_split] at hmul
      omega
  have hx_succ_le : (x + 1) * 2 ^ nb ≤ 2 * tableSize L := by
    rw [hpow_split]
    exact Nat.mul_le_mul_right (2 ^ nb) hx_lt_quot
  have : (x + 1) * 2 ^ nb = x * 2 ^ nb + 2 ^ nb := Nat.succ_mul x (2 ^ nb)
  omega

/-- Encoder state-splitting loop: shifts `Y = 2^L + stNext` right until `Y < 2 * freq`. -/
def fseSplitLoop (freq Y k : Nat) : Nat → Nat × Nat
  | 0 => (Y, k)
  | fuel + 1 =>
    if Y < 2 * freq then (Y, k)
    else fseSplitLoop freq (Y / 2) (k + 1) fuel

/-- Given accuracy log `L`, symbol count `freq`, and next state `stNext < 2^L`, computes
    `(x, nbBits, bitsVal)` such that `freq ≤ x < 2 * freq`, `bitsVal < 2^nbBits`,
    `nbBits = fseNbBits L x`, and `fseBaseline L x + bitsVal = stNext`. -/
def fseSplitState (L freq stNext : Nat) : Nat × Nat × Nat :=
  let Y := tableSize L + stNext
  let (x, k) := fseSplitLoop freq Y 0 L
  (x, k, Y % 2 ^ k)

theorem fseSplitLoop_spec (freq Y k fuel : Nat)
    (hlo : freq ≤ Y) (hhi : Y < freq * 2 ^ (fuel + 1)) :
    let res := fseSplitLoop freq Y k fuel
    k ≤ res.2 ∧ res.2 ≤ k + fuel ∧
      freq ≤ res.1 ∧ res.1 < 2 * freq ∧
      res.1 = Y / 2 ^ (res.2 - k) := by
  induction fuel generalizing Y k with
  | zero =>
    dsimp only [fseSplitLoop]
    rw [Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.add_zero]
    have hhi' : Y < 2 * freq := by
      have : freq * 2 ^ 1 = 2 * freq := by rw [Nat.pow_one, Nat.mul_comm]
      omega
    exact ⟨Nat.le_refl k, Nat.le_refl k, hlo, hhi', rfl⟩
  | succ f ih =>
    dsimp only [fseSplitLoop]
    by_cases hlt : Y < 2 * freq
    · simp only [hlt, ↓reduceIte]
      rw [Nat.sub_self, Nat.pow_zero, Nat.div_one]
      exact ⟨Nat.le_refl k, by omega, hlo, trivial, rfl⟩
    · simp only [hlt, ↓reduceIte]
      have hlo' : freq ≤ Y / 2 := by omega
      have hhi' : Y / 2 < freq * 2 ^ (f + 1) := by
        have hpow : freq * 2 ^ (f + 2) = (freq * 2 ^ (f + 1)) * 2 := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        rw [hpow] at hhi
        omega
      obtain ⟨hge_k, hle_k, hx_lo, hx_hi, hdiv⟩ := ih (Y / 2) (k + 1) hlo' hhi'
      generalize hres : fseSplitLoop freq (Y / 2) (k + 1) f = res at hge_k hle_k hx_lo hx_hi hdiv ⊢
      have hdiv_eq : (Y / 2) / 2 ^ (res.2 - (k + 1)) = Y / 2 ^ (res.2 - k) := by
        rw [Nat.div_div_eq_div_mul]
        have hexp : 2 * 2 ^ (res.2 - (k + 1)) = 2 ^ (res.2 - k) := by
          have hsub : res.2 - k = (res.2 - (k + 1)) + 1 := by omega
          rw [hsub, Nat.pow_succ, Nat.mul_comm]
        rw [hexp]
      rw [hdiv_eq] at hdiv
      exact ⟨by omega, by omega, hx_lo, hx_hi, hdiv⟩

/-- Master arithmetic specification of `fseSplitState`. -/
theorem fseSplitState_spec {L freq stNext : Nat}
    (hfreq_pos : 0 < freq) (hfreq_le : freq ≤ tableSize L)
    (hst : stNext < tableSize L) :
    let (x, k, bits) := fseSplitState L freq stNext
    freq ≤ x ∧ x < 2 * freq ∧
      k ≤ L ∧
      bits < 2 ^ k ∧
      k = fseNbBits L x ∧
      fseBaseline L x + bits = stNext := by
  unfold fseSplitState
  dsimp only []
  have hY_lo : freq ≤ tableSize L + stNext := by omega
  have hY_hi : tableSize L + stNext < freq * 2 ^ (L + 1) := by
    have h1 : tableSize L + stNext < 2 ^ (L + 1) := by
      unfold tableSize at *
      rw [Nat.pow_succ]
      omega
    have h2 : 1 * 2 ^ (L + 1) ≤ freq * 2 ^ (L + 1) := Nat.mul_le_mul_right _ hfreq_pos
    omega
  obtain ⟨_, hk_le, hx_lo, hx_hi, hdiv⟩ :=
    fseSplitLoop_spec freq (tableSize L + stNext) 0 L hY_lo hY_hi
  simp only [Nat.zero_add, Nat.sub_zero] at hk_le hdiv
  generalize hpair : fseSplitLoop freq (tableSize L + stNext) 0 L = p at hk_le hx_lo hx_hi hdiv ⊢
  obtain ⟨x, k⟩ := p
  dsimp only [] at hk_le hx_lo hx_hi hdiv ⊢
  have hbits_lt : (tableSize L + stNext) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hrecon : x * 2 ^ k + (tableSize L + stNext) % 2 ^ k = tableSize L + stNext := by
    rw [hdiv, Nat.mul_comm]
    exact Nat.div_add_mod (tableSize L + stNext) (2 ^ k)
  have hx_mul_hi : x * 2 ^ k < 2 * tableSize L := by omega
  have hx_mul_lo : tableSize L ≤ x * 2 ^ k := by
    have hpow_split : tableSize L = 2 ^ (L - k) * 2 ^ k := by
      unfold tableSize
      rw [← Nat.pow_add]
      have : L - k + k = L := by omega
      rw [this]
    have hquot_ge : 2 ^ (L - k) ≤ x := by
      rw [hdiv]
      have hge : 2 ^ (L - k) * 2 ^ k ≤ tableSize L + stNext := by omega
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).2 hge
    calc tableSize L
        = 2 ^ (L - k) * 2 ^ k := hpow_split
      _ ≤ x * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hquot_ge
  have hx_lt_2R : x < 2 * tableSize L := by omega
  obtain ⟨_, hnb_lo, hnb_hi⟩ := fseNbBits_spec (by omega : 0 < x) hx_lt_2R
  have hk_eq : k = fseNbBits L x := fseNbBits_unique hx_mul_lo hx_mul_hi hnb_lo hnb_hi
  have hbase : fseBaseline L x + (tableSize L + stNext) % 2 ^ k = stNext := by
    unfold fseBaseline
    rw [← hk_eq]
    omega
  exact ⟨hx_lo, hx_hi, hk_le, hbits_lt, hk_eq, hbase⟩

/-- Reverse uniqueness: `fseSplitState` recovers `(x, fseNbBits L x, bits)` exactly from
    `stNext = fseBaseline L x + bits`. -/
theorem fseSplitState_of_baseline {L freq x bits : Nat}
    (hfreq_pos : 0 < freq) (hfreq_le : freq ≤ tableSize L)
    (hx_lo : freq ≤ x) (hx_hi : x < 2 * freq)
    (hbits : bits < 2 ^ fseNbBits L x) :
    fseSplitState L freq (fseBaseline L x + bits) = (x, fseNbBits L x, bits) := by
  have hx_pos : 0 < x := by omega
  have hx_lt_2R : x < 2 * tableSize L := by omega
  have hst_lt : fseBaseline L x + bits < tableSize L := fseBaseline_add_lt hx_pos hx_lt_2R hbits
  obtain ⟨_, hnb_lo, _⟩ := fseNbBits_spec hx_pos hx_lt_2R
  have hspec := fseSplitState_spec hfreq_pos hfreq_le hst_lt
  cases hsp : fseSplitState L freq (fseBaseline L x + bits) with
  | mk x' rest =>
    cases rest with
    | mk k' b' =>
      rw [hsp] at hspec
      obtain ⟨hx'_lo, hx'_hi, _, hb'_lt, hk'_eq, hbase'⟩ := hspec
      have hY_eq : x' * 2 ^ k' + b' = x * 2 ^ fseNbBits L x + bits := by
        obtain ⟨_, hnb'_lo, _⟩ := fseNbBits_spec (by omega : 0 < x') (by omega : x' < 2 * tableSize L)
        unfold fseBaseline at hbase'
        rw [← hk'_eq] at hbase' hnb'_lo
        omega
      have hk_eq : k' = fseNbBits L x := by
        rcases Nat.lt_trichotomy k' (fseNbBits L x) with hlt | heq | hgt
        · have hle : k' + 1 ≤ fseNbBits L x := hlt
          have hpow : 2 ^ (k' + 1) ≤ 2 ^ fseNbBits L x := Nat.pow_le_pow_right (by omega) hle
          have hbound1 : x' * 2 ^ k' + b' < 2 * freq * 2 ^ k' := by
            have : (x' + 1) * 2 ^ k' ≤ 2 * freq * 2 ^ k' :=
              Nat.mul_le_mul_right (2 ^ k') hx'_hi
            have : (x' + 1) * 2 ^ k' = x' * 2 ^ k' + 2 ^ k' := Nat.succ_mul x' (2 ^ k')
            omega
          have hbound2 : 2 * freq * 2 ^ k' ≤ x * 2 ^ fseNbBits L x := by
            calc 2 * freq * 2 ^ k'
                = freq * (2 ^ k' * 2) := by
                    rw [Nat.mul_comm 2 freq, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k')]
              _ = freq * 2 ^ (k' + 1) := by rw [Nat.pow_succ]
              _ ≤ freq * 2 ^ fseNbBits L x := Nat.mul_le_mul_left freq hpow
              _ ≤ x * 2 ^ fseNbBits L x := Nat.mul_le_mul_right _ hx_lo
          omega
        · exact heq
        · have hle : fseNbBits L x + 1 ≤ k' := hgt
          have hpow : 2 ^ (fseNbBits L x + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by omega) hle
          have hbound1 : x * 2 ^ fseNbBits L x + bits < 2 * freq * 2 ^ fseNbBits L x := by
            have : (x + 1) * 2 ^ fseNbBits L x ≤ 2 * freq * 2 ^ fseNbBits L x :=
              Nat.mul_le_mul_right (2 ^ fseNbBits L x) hx_hi
            have : (x + 1) * 2 ^ fseNbBits L x = x * 2 ^ fseNbBits L x + 2 ^ fseNbBits L x :=
              Nat.succ_mul x (2 ^ fseNbBits L x)
            omega
          have hbound2 : 2 * freq * 2 ^ fseNbBits L x ≤ x' * 2 ^ k' := by
            calc 2 * freq * 2 ^ fseNbBits L x
                = freq * (2 ^ fseNbBits L x * 2) := by
                    rw [Nat.mul_comm 2 freq, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ fseNbBits L x)]
              _ = freq * 2 ^ (fseNbBits L x + 1) := by rw [Nat.pow_succ]
              _ ≤ freq * 2 ^ k' := Nat.mul_le_mul_left freq hpow
              _ ≤ x' * 2 ^ k' := Nat.mul_le_mul_right _ hx'_lo
          omega
      rw [hk_eq] at hY_eq hb'_lt
      have hx_eq : x' = x := by
        have h1 : (x' * 2 ^ fseNbBits L x + b') / 2 ^ fseNbBits L x = x' := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hb'_lt, Nat.add_zero]
        have h2 : (x * 2 ^ fseNbBits L x + bits) / 2 ^ fseNbBits L x = x := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hbits, Nat.add_zero]
        rw [← h1, hY_eq, h2]
      rw [hx_eq] at hY_eq
      have hb_eq : b' = bits := by omega
      simp [hx_eq, hk_eq, hb_eq]

/-! ## Section 5: Explicit Bitstream Packing & Exact Bit-Vector Roundtrip -/

/-- Pack the low `k` bits of `val` (LSB-first bit list of length `k`). -/
def encodeBits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, val => (val % 2 == 1) :: encodeBits k (val / 2)

/-- Unpack `k` bits from the front of `bs`, failing closed (`none`) if fewer than `k` bits remain. -/
def decodeBits : Nat → List Bool → Option (Nat × List Bool)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | k + 1, b :: rest =>
    match decodeBits k rest with
    | none => none
    | some (v, rem) => some ((if b then 1 else 0) + 2 * v, rem)

theorem encodeBits_length (k val : Nat) : (encodeBits k val).length = k := by
  induction k generalizing val with
  | zero => rfl
  | succ k ih => simp [encodeBits, ih]

theorem decodeBits_encodeBits (k val : Nat) (hval : val < 2 ^ k) (rest : List Bool) :
    decodeBits k (encodeBits k val ++ rest) = some (val, rest) := by
  induction k generalizing val with
  | zero =>
    simp only [Nat.pow_zero] at hval
    have : val = 0 := by omega
    subst this
    simp [encodeBits, decodeBits]
  | succ k ih =>
    have hdiv : val / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at hval
      omega
    simp only [encodeBits, List.cons_append, decodeBits]
    rw [ih (val / 2) hdiv]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    by_cases hodd : val % 2 = 1
    · simp [hodd]; omega
    · have : val % 2 = 0 := by omega
      simp [this]; omega

theorem decodeBits_spec (k : Nat) (bs : List Bool) (val : Nat) (rem : List Bool)
    (hdec : decodeBits k bs = some (val, rem)) :
    val < 2 ^ k ∧ bs = encodeBits k val ++ rem := by
  induction k generalizing bs val with
  | zero =>
    simp only [decodeBits, Option.some.injEq, Prod.mk.injEq] at hdec
    obtain ⟨rfl, rfl⟩ := hdec
    simp [encodeBits]
  | succ k ih =>
    cases bs with
    | nil => simp [decodeBits] at hdec
    | cons b tail =>
      simp only [decodeBits] at hdec
      cases hsub : decodeBits k tail with
      | none => simp [hsub] at hdec
      | some p =>
        obtain ⟨v, rem'⟩ := p
        simp only [hsub, Option.some.injEq, Prod.mk.injEq] at hdec
        obtain ⟨rfl, rfl⟩ := hdec
        obtain ⟨hv_lt, htail⟩ := ih tail v hsub
        constructor
        · rw [Nat.pow_succ]
          cases b <;> simp <;> omega
        · cases b with
          | false =>
            simp only [encodeBits, List.cons_append, Bool.false_eq_true, ↓reduceIte]
            have hmod : (0 + 2 * v) % 2 = 0 := by omega
            have hdiv : (0 + 2 * v) / 2 = v := by omega
            rw [hmod, hdiv]
            simp [htail]
          | true =>
            simp only [encodeBits, List.cons_append, ↓reduceIte]
            have hmod : (1 + 2 * v) % 2 = 1 := by omega
            have hdiv : (1 + 2 * v) / 2 = v := by omega
            rw [hmod, hdiv]
            simp [htail]

/-! ## Section 6: Concrete FSE Decode Table, Single-Step Bijection & Stream Roundtrip -/

/-- A single entry in a Zstandard FSE decode table (`symbol`, `nbBits`, `baseline`). -/
structure DecodeEntry where
  symbol : Nat
  nbBits : Nat
  baseline : Nat
  deriving Repr, DecidableEq

/-- Compute the decode table entry at state `st < 2^L` under the RFC 8878 spread permutation. -/
def decodeEntryAt (L : Nat) (freqs : List Nat) (st : Nat) : DecodeEntry :=
  let idx := spreadPosInv L (zstdStep L) st
  let (sym, x) := fromLinearSlot freqs idx
  { symbol := sym
    nbBits := fseNbBits L x
    baseline := fseBaseline L x }

/-- Concrete materialized RFC 8878 FSE decode table of length `2 ^ L`. -/
def buildDecodeTable (L : Nat) (freqs : List Nat) : List DecodeEntry :=
  (List.range (tableSize L)).map (decodeEntryAt L freqs)

/-- Inverse encode-state lookup mapping `(sym, x)` to its unique decode-table index `< 2^L`. -/
def encodeStateOf (L : Nat) (freqs : List Nat) (sym x : Nat) : Nat :=
  spreadPos L (zstdStep L) (linearSlot freqs sym x)

theorem buildDecodeTable_length (L : Nat) (freqs : List Nat) :
    (buildDecodeTable L freqs).length = tableSize L := by
  simp [buildDecodeTable]

theorem buildDecodeTable_getElem {L : Nat} {freqs : List Nat} {st : Nat}
    (hst : st < tableSize L) :
    (buildDecodeTable L freqs)[st]'(by rw [buildDecodeTable_length]; exact hst) =
      decodeEntryAt L freqs st := by
  simp [buildDecodeTable]

theorem encodeStateOf_lt (L : Nat) (freqs : List Nat) (sym x : Nat) :
    encodeStateOf L freqs sym x < tableSize L :=
  spreadPos_lt L (zstdStep L) _

/-- Table-lookup bijection (forward): decoding at `encodeStateOf L freqs sym x` recovers
    `(sym, fseNbBits L x, fseBaseline L x)`. -/
theorem decodeEntryAt_encodeStateOf {L : Nat} {freqs : List Nat} {sym x : Nat}
    (hL : 4 ≤ L) (hvf : ValidFreqs L freqs)
    (hsym : sym < freqs.length) (hlo : freqs[sym] ≤ x) (hhi : x < 2 * freqs[sym]) :
    decodeEntryAt L freqs (encodeStateOf L freqs sym x) =
      { symbol := sym, nbBits := fseNbBits L x, baseline := fseBaseline L x } := by
  unfold decodeEntryAt encodeStateOf
  have hslot_lt : linearSlot freqs sym x < tableSize L := by
    rw [← hvf]
    exact linearSlot_lt_sum hsym hlo hhi
  dsimp only []
  rw [spreadPosInv_spreadPos (zstdStep_odd hL) hslot_lt]
  rw [fromLinearSlot_linearSlot hsym hlo hhi]

/-- Single FSE decode step: looks up `table[st]`, reads `nbBits` from `bs`, returns
    `some (symbol, nextState, remainingBits)` or `none` on OOB state or truncated bitstream. -/
def fseDecodeStep (table : List DecodeEntry) (st : Nat) (bs : List Bool) :
    Option (Nat × Nat × List Bool) :=
  match table[st]? with
  | none => none
  | some entry =>
    match decodeBits entry.nbBits bs with
    | none => none
    | some (bitsVal, rem) => some (entry.symbol, entry.baseline + bitsVal, rem)

/-- Single FSE encode step: splits `(2^L + stNext)` for `sym`, looks up previous state
    `stPrev`, and prepends `nbBits` bits to `bs`. -/
def fseEncodeStep (L : Nat) (freqs : List Nat) (sym stNext : Nat) (bs : List Bool) :
    Nat × List Bool :=
  let freq := freqs.getD sym 0
  let (x, nb, bitsVal) := fseSplitState L freq stNext
  (encodeStateOf L freqs sym x, encodeBits nb bitsVal ++ bs)

/-- Single-step encode-then-decode bit-exact roundtrip soundness. -/
theorem fse_encode_decode_step_roundtrip {L : Nat} {freqs : List Nat} {sym stNext : Nat}
    (hL : 4 ≤ L) (hvf : ValidFreqs L freqs)
    (hact : ActiveSymbol freqs sym) (hst : stNext < tableSize L)
    (bs : List Bool) :
    let (stPrev, bsOut) := fseEncodeStep L freqs sym stNext bs
    stPrev < tableSize L ∧
      fseDecodeStep (buildDecodeTable L freqs) stPrev bsOut = some (sym, stNext, bs) := by
  obtain ⟨hsym, hpos⟩ := hact
  have hgetD : freqs.getD sym 0 = freqs[sym] := by
    simp [List.getD_eq_getElem?_getD, hsym]
  have hfreq_le : freqs[sym] ≤ tableSize L := by
    rw [← hvf]
    exact activeSymbol_le_sum hsym
  have hsp := fseSplitState_spec hpos hfreq_le hst
  dsimp only [fseEncodeStep]
  rw [hgetD]
  cases heq : fseSplitState L freqs[sym] stNext with
  | mk x rest =>
    cases rest with
    | mk nb bitsVal =>
      rw [heq] at hsp
      obtain ⟨hx_lo, hx_hi, _, hbits_lt, hnb_eq, hbase_eq⟩ := hsp
      have hstPrev_lt : encodeStateOf L freqs sym x < tableSize L :=
        encodeStateOf_lt L freqs sym x
      refine ⟨hstPrev_lt, ?_⟩
      unfold fseDecodeStep
      have hidx_lt : encodeStateOf L freqs sym x < (buildDecodeTable L freqs).length := by
        rw [buildDecodeTable_length]
        exact hstPrev_lt
      rw [List.getElem?_eq_getElem hidx_lt, buildDecodeTable_getElem hstPrev_lt,
          decodeEntryAt_encodeStateOf hL hvf hsym hx_lo hx_hi]
      simp only []
      rw [← hnb_eq]
      rw [decodeBits_encodeBits nb bitsVal hbits_lt bs]
      simp [hbase_eq]

/-- Single-step decode-then-encode bit-exact reverse roundtrip (full step bijection) +
    automatic next-state bounds safety. -/
theorem fse_decode_encode_step_roundtrip {L : Nat} {freqs : List Nat}
    {st sym stNext : Nat} {bs bsRem : List Bool}
    (hL : 4 ≤ L) (hvf : ValidFreqs L freqs) (hst : st < tableSize L)
    (hdec : fseDecodeStep (buildDecodeTable L freqs) st bs = some (sym, stNext, bsRem)) :
    ActiveSymbol freqs sym ∧
      stNext < tableSize L ∧
      fseEncodeStep L freqs sym stNext bsRem = (st, bs) := by
  unfold fseDecodeStep at hdec
  have hidx_lt : st < (buildDecodeTable L freqs).length := by
    rw [buildDecodeTable_length]
    exact hst
  rw [List.getElem?_eq_getElem hidx_lt, buildDecodeTable_getElem hst] at hdec
  unfold decodeEntryAt at hdec
  dsimp only [] at hdec
  have hidx_sum : spreadPosInv L (zstdStep L) st < freqs.sum := by
    rw [hvf]
    exact spreadPosInv_lt L (zstdStep L) st
  have hfl := fromLinearSlot_spec hidx_sum
  cases hpair : fromLinearSlot freqs (spreadPosInv L (zstdStep L) st) with
  | mk sym' x =>
    rw [hpair] at hfl hdec
    obtain ⟨hsym', hpos', hx_lo, hx_hi, hlin⟩ := hfl
    simp only [] at hdec
    cases hdb : decodeBits (fseNbBits L x) bs with
    | none => simp [hdb] at hdec
    | some p =>
      obtain ⟨bitsVal, rem'⟩ := p
      simp only [hdb, Option.some.injEq, Prod.mk.injEq] at hdec
      obtain ⟨rfl, rfl, rfl⟩ := hdec
      obtain ⟨hbits_lt, hbs_eq⟩ := decodeBits_spec (fseNbBits L x) bs bitsVal rem' hdb
      have hfreq_le : freqs[sym'] ≤ tableSize L := by
        rw [← hvf]
        exact activeSymbol_le_sum hsym'
      have hx_pos : 0 < x := by omega
      have hx_lt_2R : x < 2 * tableSize L := by omega
      have hstNext_lt : fseBaseline L x + bitsVal < tableSize L :=
        fseBaseline_add_lt hx_pos hx_lt_2R hbits_lt
      refine ⟨⟨hsym', hpos'⟩, hstNext_lt, ?_⟩
      unfold fseEncodeStep
      have hgetD : freqs.getD sym' 0 = freqs[sym'] := by
        simp [List.getD_eq_getElem?_getD, hsym']
      rw [hgetD]
      dsimp only []
      rw [fseSplitState_of_baseline hpos' hfreq_le hx_lo hx_hi hbits_lt]
      simp only [Prod.mk.injEq]
      constructor
      · unfold encodeStateOf
        rw [hlin]
        exact spreadPos_spreadPosInv (zstdStep_odd hL) hst
      · exact hbs_eq.symm

/-- Multi-symbol LIFO FSE encoder: encodes `syms` from back to front so the decoder recovers
    `syms` in exact forward order. -/
def fseEncodeStream (L : Nat) (freqs : List Nat) (syms : List Nat)
    (stFinal : Nat) (bsTail : List Bool) : Nat × List Bool :=
  match syms with
  | [] => (stFinal, bsTail)
  | s :: rest =>
    let (stMid, bsMid) := fseEncodeStream L freqs rest stFinal bsTail
    fseEncodeStep L freqs s stMid bsMid

/-- Multi-symbol FSE decoder: decodes exactly `n` symbols from initial state `st` and `bs`. -/
def fseDecodeStream (table : List DecodeEntry) :
    Nat → Nat → List Bool → Option (List Nat × Nat × List Bool)
  | 0, st, bs => some ([], st, bs)
  | n + 1, st, bs =>
    match fseDecodeStep table st bs with
    | none => none
    | some (sym, stNext, bsRem) =>
      match fseDecodeStream table n stNext bsRem with
      | none => none
      | some (rest, stEnd, bsEnd) => some (sym :: rest, stEnd, bsEnd)

/-- Multi-step encode-then-decode roundtrip soundness. -/
theorem fse_encode_decode_stream_roundtrip {L : Nat} {freqs : List Nat}
    (hL : 4 ≤ L) (hvf : ValidFreqs L freqs)
    (syms : List Nat) (hsyms : ∀ s ∈ syms, ActiveSymbol freqs s)
    (stFinal : Nat) (hstFinal : stFinal < tableSize L) (bsTail : List Bool) :
    let (stStart, bsOut) := fseEncodeStream L freqs syms stFinal bsTail
    stStart < tableSize L ∧
      fseDecodeStream (buildDecodeTable L freqs) syms.length stStart bsOut =
        some (syms, stFinal, bsTail) := by
  induction syms with
  | nil =>
    simp [fseEncodeStream, fseDecodeStream, hstFinal]
  | cons s rest ih =>
    have hs : ActiveSymbol freqs s := hsyms s (by simp)
    have hrest : ∀ x ∈ rest, ActiveSymbol freqs x := fun x hx => hsyms x (by simp [hx])
    have ih' := ih hrest
    cases hrec : fseEncodeStream L freqs rest stFinal bsTail with
    | mk stMid bsMid =>
      rw [hrec] at ih'
      obtain ⟨hstMid_lt, hdec_rest⟩ := ih'
      have hstep := fse_encode_decode_step_roundtrip hL hvf hs hstMid_lt bsMid
      simp only [fseEncodeStream, hrec]
      cases hst_enc : fseEncodeStep L freqs s stMid bsMid with
      | mk stStart bsOut =>
        rw [hst_enc] at hstep
        obtain ⟨hstStart_lt, hdec_step⟩ := hstep
        refine ⟨hstStart_lt, ?_⟩
        simp only [List.length_cons, fseDecodeStream, hdec_step, hdec_rest]

/-- Multi-step decode-then-encode reverse roundtrip soundness. -/
theorem fse_decode_encode_stream_roundtrip {L : Nat} {freqs : List Nat}
    (hL : 4 ≤ L) (hvf : ValidFreqs L freqs) :
    ∀ (n stStart : Nat) (bsIn : List Bool) (syms : List Nat) (stFinal : Nat) (bsTail : List Bool),
      stStart < tableSize L →
      fseDecodeStream (buildDecodeTable L freqs) n stStart bsIn = some (syms, stFinal, bsTail) →
      syms.length = n ∧
        (∀ s ∈ syms, ActiveSymbol freqs s) ∧
        stFinal < tableSize L ∧
        fseEncodeStream L freqs syms stFinal bsTail = (stStart, bsIn) := by
  intro n
  induction n with
  | zero =>
    intro stStart bsIn syms stFinal bsTail hst hdec
    simp only [fseDecodeStream, Option.some.injEq, Prod.mk.injEq] at hdec
    obtain ⟨rfl, rfl, rfl⟩ := hdec
    exact ⟨rfl, by simp, hst, rfl⟩
  | succ n ih =>
    intro stStart bsIn syms stFinal bsTail hst hdec
    simp only [fseDecodeStream] at hdec
    cases hstep : fseDecodeStep (buildDecodeTable L freqs) stStart bsIn with
    | none => simp [hstep] at hdec
    | some p =>
      obtain ⟨sym, stMid, bsMid⟩ := p
      simp only [hstep] at hdec
      cases hrest : fseDecodeStream (buildDecodeTable L freqs) n stMid bsMid with
      | none => simp [hrest] at hdec
      | some q =>
        obtain ⟨restSyms, stEnd, bsEnd⟩ := q
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hdec
        obtain ⟨rfl, rfl, rfl⟩ := hdec
        obtain ⟨hsym_act, hstMid_lt, henc_step⟩ :=
          fse_decode_encode_step_roundtrip hL hvf hst hstep
        obtain ⟨hlen, hrest_act, hstEnd_lt, henc_rest⟩ :=
          ih stMid bsMid restSyms stEnd bsEnd hstMid_lt hrest
        refine ⟨by simp [hlen], ?_, hstEnd_lt, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hsym_act
          · exact hrest_act x hx'
        · simp only [fseEncodeStream, henc_rest, henc_step]

/-- Master Soundness Theorem for Zstandard FSE (tANS) State-Transition Table Bijection
    & Bit-Exact Roundtrip Soundness. -/
theorem zstd_fse_tans_master_soundness {L : Nat} {freqs : List Nat}
    (hL : 4 ≤ L) (hvf : ValidFreqs L freqs) :
    -- (1) RFC 8878 spread permutation is a two-sided bijection on [0, 2^L - 1]
    ((∀ idx < tableSize L, spreadPosInv L (zstdStep L) (spreadPos L (zstdStep L) idx) = idx) ∧
     (∀ st < tableSize L, spreadPos L (zstdStep L) (spreadPosInv L (zstdStep L) st) = st)) ∧
    -- (2) Concrete decode table has exact length 2^L
    (buildDecodeTable L freqs).length = tableSize L ∧
    -- (3) Multi-symbol encode -> decode is bit-exact and state-bounds-safe
    (∀ (syms : List Nat), (∀ s ∈ syms, ActiveSymbol freqs s) →
      ∀ (stFinal : Nat), stFinal < tableSize L → ∀ (bsTail : List Bool),
        let (stStart, bsOut) := fseEncodeStream L freqs syms stFinal bsTail
        stStart < tableSize L ∧
          fseDecodeStream (buildDecodeTable L freqs) syms.length stStart bsOut =
            some (syms, stFinal, bsTail)) ∧
    -- (4) Multi-symbol decode -> encode is bit-exact (full stream bijection)
    (∀ (n stStart : Nat) (bsIn : List Bool) (syms : List Nat) (stFinal : Nat) (bsTail : List Bool),
      stStart < tableSize L →
      fseDecodeStream (buildDecodeTable L freqs) n stStart bsIn = some (syms, stFinal, bsTail) →
      syms.length = n ∧
        (∀ s ∈ syms, ActiveSymbol freqs s) ∧
        stFinal < tableSize L ∧
        fseEncodeStream L freqs syms stFinal bsTail = (stStart, bsIn)) := by
  exact ⟨zstdSpread_bijection hL,
         buildDecodeTable_length L freqs,
         fun syms hsyms stFinal hst bsTail =>
           fse_encode_decode_stream_roundtrip hL hvf syms hsyms stFinal hst bsTail,
         fse_decode_encode_stream_roundtrip hL hvf⟩

/-! ## Section 7: Concrete Executable Sanity Check (`L = 4`, Including `-1` Probability Symbols) -/

/-- Concrete RFC 8878 raw frequency table at `L = 4` (`tableSize = 16`):
    counts `[5, 4, 3, 2, -1, -1]` -> effective `[5, 4, 3, 2, 1, 1]`, sum = 16. -/
def sampleRawFreqs : List RawFreq :=
  [.pos 4, .pos 3, .pos 2, .pos 1, .lessThanOne, .lessThanOne]

theorem sampleRawFreqs_valid : ValidFreqs 4 (effectiveFreqs sampleRawFreqs) := by
  unfold ValidFreqs
  decide

theorem sample_fse_roundtrip_concrete :
    let freqs := effectiveFreqs sampleRawFreqs
    let syms := [0, 2, 5, 1, 3, 4, 0]
    let (stStart, bsOut) := fseEncodeStream 4 freqs syms 11 [true, false, true]
    fseDecodeStream (buildDecodeTable 4 freqs) syms.length stStart bsOut =
      some (syms, 11, [true, false, true]) := by
  decide

/-! ## Section 8: Negative-Control Counterexample & Refutation Theorems -/

/-- Negative Control 1: At `tableLog = 3` (`tableSize = 8`), violating `L ≥ 4` makes
    `zstdStep 3 = 8` even, causing `spreadPos 3 (zstdStep 3)` to collide (`0` and `1`
    both map to `0`), refuting bijectivity. -/
theorem neg_ctrl_spread_step_log3_not_bijective :
    zstdStep 3 = 8 ∧
      spreadPos 3 (zstdStep 3) 0 = spreadPos 3 (zstdStep 3) 1 ∧
      (0 : Nat) ≠ 1 := by
  decide

/-- Negative Control 2: A zero-frequency symbol (`f_sym = 0`) has no valid sub-state `x`
    satisfying `f_sym ≤ x < 2 * f_sym`, proving `ActiveSymbol` (`0 < freqs[sym]`) is
    mandatory. -/
theorem neg_ctrl_zero_freq_symbol_no_substate :
    let freqs : List Nat := [8, 0, 8]
    ¬ ActiveSymbol freqs 1 ∧
      ∀ x : Nat, ¬ (freqs.getD 1 0 ≤ x ∧ x < 2 * freqs.getD 1 0) := by
  constructor
  · intro ⟨_, hpos⟩
    simp at hpos
  · intro x ⟨hlo, hhi⟩
    simp at hlo hhi

/-- Negative Control 3: If `freqs.sum ≠ 2 ^ L` (e.g., `[5, 4, 3, 2]` summing to `14 ≠ 16`
    at `L = 4`), `ValidFreqs 4 freqs` is refuted. -/
theorem neg_ctrl_freq_sum_mismatch_refuted :
    ¬ ValidFreqs 4 [5, 4, 3, 2] := by
  unfold ValidFreqs
  decide

/-- Negative Control 4: Off-by-one `nbBits` corruption (`fseNbBits + 1`) causes an
    out-of-bounds state transition `≥ tableSize L` on the maximum bit pattern.
    At `L = 4` (`tableSize = 16`), `x = 3` has `fseNbBits 4 3 = 3`, `fseBaseline 4 3 = 8`;
    corrupting `nbBits` to `4` with `bitsVal = 15 < 2^4` jumps to state `8 + 15 = 23 ≥ 16`. -/
theorem neg_ctrl_corrupted_nbBits_oob_transition :
    fseNbBits 4 3 = 3 ∧
      fseBaseline 4 3 = 8 ∧
      fseBaseline 4 3 + (2 ^ (fseNbBits 4 3 + 1) - 1) ≥ tableSize 4 := by
  decide

/-- Negative Control 5: Truncated bitstream (fewer than `entry.nbBits` bits available)
    fails closed (`none`) in `fseDecodeStep` rather than silently zero-padding. -/
theorem neg_ctrl_truncated_bitstream_fails_closed :
    let freqs := effectiveFreqs sampleRawFreqs
    let table := buildDecodeTable 4 freqs
    -- State 0 corresponds to linear slot 0 -> symbol 0, x = 5, nbBits = 2; 1 bit is truncated
    fseDecodeStep table 0 [true] = none := by
  decide

end ZedVerify.ZstdFseTansDecodeTableSound

#print axioms ZedVerify.ZstdFseTansDecodeTableSound.zstd_fse_tans_master_soundness
