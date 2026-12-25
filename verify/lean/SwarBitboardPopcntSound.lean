/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Bitboard / SWAR `popcnt` / `tzcnt` / `lzcnt` / `blsr` Strength Reduction
  Soundness for Chess, SAT, and Bitset Inner Loops
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SwarBitboardPopcntSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  fully kernel-checked formal proofs with zero unproved obligations, zero custom
  assumptions, and zero compiler-trusted evaluation covering:

    Part 1 — Bit-Level Semantics on `BitVec 64` (`popcnt64`, `tzcnt64`, `lzcnt64`,
             `blsr64`, `blsi64`, `setBits64`)
      - `popcnt64_eq_setBits64_length`
      - `setBits64_mem_iff`, `setBits64_sorted`
      - `tzcnt64_zero`, `tzcnt64_lt_64`, `tzcnt64_getLsbD_true`, `tzcnt64_getLsbD_false`
      - `lzcnt64_zero`, `lzcnt64_lt_64`, `lzcnt64_getLsbD_true`, `lzcnt64_getLsbD_false`
      - `blsr64_getLsbD`, `blsi64_getLsbD`
      - `popcnt64_blsr_succ`, `setBits64_blsr_cons`
      - `single_bit_iff_nonzero_and_blsr_zero`
      - `single_bit_tzcnt_add_lzcnt`

    Part 2 — Exact 64-Bit SWAR Parallel `popcnt` Strength Reduction
      - General lane-algebra toolkit (`sumLanes`, carry-free add/sub, lane pairing,
        even/odd lane masking, zero-padding)
      - Stage 1 (2-bit parallel sum, `0x5555555555555555`),
        Stage 2 (4-bit nibble sum, `0x3333333333333333`),
        Stage 3 (8-bit byte sum, `0x0F0F0F0F0F0F0F0F`),
        Stage 4 (horizontal multiply-shift, `0x0101010101010101 >>> 56`)
      - `swarPopcnt64_eq_popcnt64` (universally quantified over all `x : BitVec 64`)

    Part 3 — Chess / SAT / Bitset Inner-Loop Strength Reduction & Mini-IR Pass
      - `naivePopcntLoop_eq_popcnt64`, `kernighanPopcntLoop_eq_popcnt64`
      - `popcnt_three_way_equiv` (`naive = kernighan = swar = spec`)
      - `blsrTzcntFold_eq_naiveBitboardFold` (arbitrary non-commutative fold state `α`)
      - `blsrTzcntSteps_eq_popcnt64` (exact iteration-count strength reduction)
      - `msbScan64_eq_lzcnt64` (highest-set-bit `63 - lzcnt64` strength reduction)
      - `multiWordBlsrFold_eq_naiveMultiWordFold` (multi-word SAT / bitset array scan)
      - `strengthReducePass_sound` (guarded compiler pass on `BitLoopIR`)

    Part 4 — Fail-Closed Negative Controls & Boundary Counterexamples
      - `neg_blsr_zero_breaks_popcnt_step`
      - `neg_tzcnt_zero_oob_index`
      - `neg_lzcnt_zero_sub_underflow_aliases_bit0`
      - `neg_single_bit_without_nonzero_guard_unsound`
      - `neg_swar_missing_byte_mask_unsound`
      - `neg_descending_lzcnt_fold_unsound_for_noncomm`
      - `neg_u32_truncation_loses_upper_bitboard`

    Part 5 — Kernel Axiom Footprint Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SwarBitboardPopcntSound.lean
-/

namespace ZedVerify.SwarBitboardPopcntSound

/-! ============================================================================
    Part 1: Bit-Level Semantics on `BitVec 64`
    ============================================================================ -/

/-- Extract bit `i` of a 64-bit word as `0` or `1`. -/
def bitNat (x : BitVec 64) (i : Nat) : Nat :=
  if x.getLsbD i then 1 else 0

theorem bitNat_le_one (x : BitVec 64) (i : Nat) : bitNat x i ≤ 1 := by
  unfold bitNat
  cases x.getLsbD i <;> decide

/-- Population count of bits in `[lo, lo + n)`. -/
def popcntRange (x : BitVec 64) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bitNat x lo + popcntRange x (lo + 1) n

/-- Canonical 64-bit population count (`popcnt`). -/
def popcnt64 (x : BitVec 64) : Nat :=
  popcntRange x 0 64

/-- Strictly ascending list of set bit indices in `[lo, lo + n)`. -/
def setBitsRange (x : BitVec 64) (lo : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    if x.getLsbD lo then lo :: setBitsRange x (lo + 1) n
    else setBitsRange x (lo + 1) n

/-- Canonical strictly ascending list of set bit indices in `[0, 64)`. -/
def setBits64 (x : BitVec 64) : List Nat :=
  setBitsRange x 0 64

/-- Trailing zero count starting from bit `lo` across `n` bits. -/
def tzcntRange (x : BitVec 64) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if x.getLsbD lo then 0 else 1 + tzcntRange x (lo + 1) n

/-- Canonical 64-bit trailing zero count (`tzcnt`, returns `64` for `0`). -/
def tzcnt64 (x : BitVec 64) : Nat :=
  tzcntRange x 0 64

/-- Leading zero count scanning downward from bit `hi` across `n` bits. -/
def lzcntRange (x : BitVec 64) (hi : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if x.getLsbD hi then 0 else 1 + lzcntRange x (hi - 1) n

/-- Canonical 64-bit leading zero count (`lzcnt`, returns `64` for `0`). -/
def lzcnt64 (x : BitVec 64) : Nat :=
  lzcntRange x 63 64

/-- BMI1 `blsr` (Reset Lowest Set Bit): `x &&& (x - 1#64)`. -/
def blsr64 (x : BitVec 64) : BitVec 64 :=
  x &&& (x - 1#64)

/-- BMI1 `blsi` (Extract Lowest Set Isolated Bit): `x &&& (-x)`. -/
def blsi64 (x : BitVec 64) : BitVec 64 :=
  x &&& (-x)

/-! ### 1.1 `popcntRange` & `setBitsRange` structural lemmas -/

theorem popcntRange_congr {x y : BitVec 64} {lo n : Nat}
    (h : ∀ i, lo ≤ i → i < lo + n → x.getLsbD i = y.getLsbD i) :
    popcntRange x lo n = popcntRange y lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [popcntRange, bitNat]
    have h0 : x.getLsbD lo = y.getLsbD lo := h lo (Nat.le_refl _) (by omega)
    rw [h0]
    have hrest : popcntRange x (lo + 1) n = popcntRange y (lo + 1) n :=
      ih (fun i h1 h2 => h i (by omega) (by omega))
    rw [hrest]

theorem popcntRange_add (x : BitVec 64) (lo a b : Nat) :
    popcntRange x lo (a + b) = popcntRange x lo a + popcntRange x (lo + a) b := by
  induction a generalizing lo with
  | zero => simp [popcntRange]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [popcntRange]
    rw [ih (lo + 1)]
    have h2 : lo + 1 + a = lo + (a + 1) := by omega
    rw [h2, Nat.add_assoc]

theorem popcntRange_le (x : BitVec 64) (lo n : Nat) :
    popcntRange x lo n ≤ n := by
  induction n generalizing lo with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [popcntRange]
    have h1 := bitNat_le_one x lo
    have h2 := ih (lo + 1)
    omega

theorem popcnt64_le_64 (x : BitVec 64) : popcnt64 x ≤ 64 :=
  popcntRange_le x 0 64

theorem popcntRange_eq_zero_iff (x : BitVec 64) (lo n : Nat) :
    popcntRange x lo n = 0 ↔ ∀ i, lo ≤ i → i < lo + n → x.getLsbD i = false := by
  induction n generalizing lo with
  | zero =>
    constructor
    · intro _ i h1 h2; omega
    · intro _; rfl
  | succ n ih =>
    simp only [popcntRange, bitNat]
    constructor
    · intro h i h1 h2
      by_cases hi : i = lo
      · subst hi
        cases hb : x.getLsbD i with
        | false => rfl
        | true => simp [hb] at h
      · have hrest : popcntRange x (lo + 1) n = 0 := by
          cases hb : x.getLsbD lo <;> simp [hb] at h <;> omega
        exact (ih (lo + 1)).mp hrest i (by omega) (by omega)
    · intro h
      have h0 : x.getLsbD lo = false := h lo (Nat.le_refl _) (by omega)
      have hrest : popcntRange x (lo + 1) n = 0 :=
        (ih (lo + 1)).mpr (fun i h1 h2 => h i (by omega) (by omega))
      simp [h0, hrest]

theorem popcnt64_eq_zero_iff (x : BitVec 64) : popcnt64 x = 0 ↔ x = 0#64 := by
  rw [popcnt64, popcntRange_eq_zero_iff]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa using h i (Nat.zero_le i) (by omega)
  · intro hx i _ _
    subst hx
    simp

theorem popcnt64_zero : popcnt64 0#64 = 0 :=
  (popcnt64_eq_zero_iff 0#64).mpr rfl

theorem popcntRange_eq_setBitsRange_length (x : BitVec 64) (lo n : Nat) :
    popcntRange x lo n = (setBitsRange x lo n).length := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [popcntRange, setBitsRange, bitNat]
    cases x.getLsbD lo <;> simp [ih (lo + 1)] <;> omega

theorem popcnt64_eq_setBits64_length (x : BitVec 64) :
    popcnt64 x = (setBits64 x).length :=
  popcntRange_eq_setBitsRange_length x 0 64

theorem setBitsRange_mem_iff (x : BitVec 64) (lo n i : Nat) :
    i ∈ setBitsRange x lo n ↔ lo ≤ i ∧ i < lo + n ∧ x.getLsbD i = true := by
  induction n generalizing lo with
  | zero =>
    simp only [setBitsRange, List.not_mem_nil, false_iff]
    omega
  | succ n ih =>
    simp only [setBitsRange]
    cases hb : x.getLsbD lo with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [ih (lo + 1)]
      constructor
      · intro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
      · intro ⟨h1, h2, h3⟩
        have hne : i ≠ lo := by intro heq; subst heq; rw [hb] at h3; cases h3
        exact ⟨by omega, by omega, h3⟩
    | true =>
      simp only [ite_true]
      rw [List.mem_cons, ih (lo + 1)]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨Nat.le_refl _, by omega, hb⟩
        · exact ⟨by omega, by omega, h3⟩
      · intro ⟨h1, h2, h3⟩
        by_cases hi : i = lo
        · exact Or.inl hi
        · exact Or.inr ⟨by omega, by omega, h3⟩

theorem setBits64_mem_iff (x : BitVec 64) (i : Nat) :
    i ∈ setBits64 x ↔ i < 64 ∧ x.getLsbD i = true := by
  rw [setBits64, setBitsRange_mem_iff]
  constructor
  · intro ⟨_, h2, h3⟩; exact ⟨h2, h3⟩
  · intro ⟨h1, h2⟩; exact ⟨Nat.zero_le _, h1, h2⟩

/-- Strictly ascending list predicate. -/
def StrictlyAscending : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlyAscending (b :: rest)

theorem setBitsRange_head_ge (x : BitVec 64) (lo n a : Nat) (rest : List Nat)
    (h : setBitsRange x lo n = a :: rest) : lo ≤ a := by
  have hmem : a ∈ setBitsRange x lo n := by rw [h]; exact List.mem_cons_self
  exact ((setBitsRange_mem_iff x lo n a).mp hmem).1

theorem setBitsRange_sorted (x : BitVec 64) (lo n : Nat) :
    StrictlyAscending (setBitsRange x lo n) := by
  induction n generalizing lo with
  | zero => trivial
  | succ n ih =>
    simp only [setBitsRange]
    cases x.getLsbD lo with
    | false => exact ih (lo + 1)
    | true =>
      simp only [ite_true]
      have hsub := ih (lo + 1)
      cases heq : setBitsRange x (lo + 1) n with
      | nil => trivial
      | cons b rest =>
        have hge := setBitsRange_head_ge x (lo + 1) n b rest heq
        rw [heq] at hsub
        exact ⟨by omega, hsub⟩

theorem setBits64_sorted (x : BitVec 64) : StrictlyAscending (setBits64 x) :=
  setBitsRange_sorted x 0 64

/-! ### 1.2 `tzcnt64` and `lzcnt64` specifications -/

theorem tzcntRange_le (x : BitVec 64) (lo n : Nat) :
    tzcntRange x lo n ≤ n := by
  induction n generalizing lo with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [tzcntRange]
    cases x.getLsbD lo <;> simp
    have := ih (lo + 1); omega

theorem tzcnt64_zero : tzcnt64 0#64 = 64 := by
  decide

theorem tzcntRange_eq_n_iff (x : BitVec 64) (lo n : Nat) :
    tzcntRange x lo n = n ↔ ∀ i, lo ≤ i → i < lo + n → x.getLsbD i = false := by
  induction n generalizing lo with
  | zero =>
    constructor
    · intro _ i h1 h2; omega
    · intro _; rfl
  | succ n ih =>
    simp only [tzcntRange]
    cases hb : x.getLsbD lo with
    | true =>
      simp only [ite_true]
      constructor
      · intro h; omega
      · intro h; have := h lo (Nat.le_refl _) (by omega); rw [hb] at this; cases this
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro h i h1 h2
        by_cases hi : i = lo
        · subst hi; exact hb
        · exact (ih (lo + 1)).mp (by omega) i (by omega) (by omega)
      · intro h
        have hrest := (ih (lo + 1)).mpr (fun i h1 h2 => h i (by omega) (by omega))
        omega

theorem tzcntRange_spec (x : BitVec 64) (lo n : Nat)
    (hlt : tzcntRange x lo n < n) :
    x.getLsbD (lo + tzcntRange x lo n) = true ∧
    ∀ i, lo ≤ i → i < lo + tzcntRange x lo n → x.getLsbD i = false := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [tzcntRange] at hlt ⊢
    cases hb : x.getLsbD lo with
    | true =>
      simp only [hb, ite_true] at hlt ⊢
      refine ⟨by simpa using hb, fun i h1 h2 => by omega⟩
    | false =>
      simp only [hb, Bool.false_eq_true, ite_false] at hlt ⊢
      have ⟨ht, hf⟩ := ih (lo + 1) (by omega)
      constructor
      · have heq : lo + 1 + tzcntRange x (lo + 1) n = lo + (1 + tzcntRange x (lo + 1) n) := by omega
        rwa [← heq]
      · intro i h1 h2
        by_cases hi : i = lo
        · subst hi; exact hb
        · exact hf i (by omega) (by omega)

theorem tzcnt64_lt_64 {x : BitVec 64} (hx : x ≠ 0#64) : tzcnt64 x < 64 := by
  have hle := tzcntRange_le x 0 64
  by_cases h : tzcnt64 x = 64
  · exfalso
    apply hx
    have hall := (tzcntRange_eq_n_iff x 0 64).mp h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa using hall i (Nat.zero_le i) (by omega)
  · unfold tzcnt64 at *; omega

theorem tzcnt64_getLsbD_true {x : BitVec 64} (hx : x ≠ 0#64) :
    x.getLsbD (tzcnt64 x) = true := by
  have hlt := tzcnt64_lt_64 hx
  have ⟨ht, _⟩ := tzcntRange_spec x 0 64 hlt
  simpa [tzcnt64] using ht

theorem tzcnt64_getLsbD_false {x : BitVec 64} (hx : x ≠ 0#64) {i : Nat}
    (hi : i < tzcnt64 x) : x.getLsbD i = false := by
  have hlt := tzcnt64_lt_64 hx
  have ⟨_, hf⟩ := tzcntRange_spec x 0 64 hlt
  exact hf i (Nat.zero_le i) (by simpa [tzcnt64] using hi)

theorem tzcnt64_unique {x : BitVec 64} {k : Nat}
    (ht : x.getLsbD k = true) (hf : ∀ i, i < k → x.getLsbD i = false) :
    tzcnt64 x = k := by
  have hx : x ≠ 0#64 := by
    intro h0; subst h0; simp at ht
  have ht' := tzcnt64_getLsbD_true hx
  have hf' : ∀ i, i < tzcnt64 x → x.getLsbD i = false :=
    fun i hi => tzcnt64_getLsbD_false hx hi
  by_cases hlt : tzcnt64 x < k
  · have := hf (tzcnt64 x) hlt; rw [ht'] at this; cases this
  · by_cases hgt : k < tzcnt64 x
    · have := hf' k hgt; rw [ht] at this; cases this
    · omega

theorem lzcntRange_le (x : BitVec 64) (hi n : Nat) :
    lzcntRange x hi n ≤ n := by
  induction n generalizing hi with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [lzcntRange]
    cases x.getLsbD hi <;> simp
    have := ih (hi - 1); omega

theorem lzcnt64_zero : lzcnt64 0#64 = 64 := by
  decide

theorem lzcntRange_eq_n_iff (x : BitVec 64) (hi n : Nat) (hle : n ≤ hi + 1) :
    lzcntRange x hi n = n ↔ ∀ i, hi + 1 - n ≤ i → i ≤ hi → x.getLsbD i = false := by
  induction n generalizing hi with
  | zero =>
    constructor
    · intro _ i h1 h2; omega
    · intro _; rfl
  | succ n ih =>
    simp only [lzcntRange]
    cases hb : x.getLsbD hi with
    | true =>
      simp only [ite_true]
      constructor
      · intro h; omega
      · intro h; have := h hi (by omega) (Nat.le_refl _); rw [hb] at this; cases this
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro h i h1 h2
        by_cases heq : i = hi
        · subst heq; exact hb
        · exact (ih (hi - 1) (by omega)).mp (by omega) i (by omega) (by omega)
      · intro h
        have hrest := (ih (hi - 1) (by omega)).mpr (fun i h1 h2 => h i (by omega) (by omega))
        omega

theorem lzcntRange_spec (x : BitVec 64) (hi n : Nat) (hle : n ≤ hi + 1)
    (hlt : lzcntRange x hi n < n) :
    x.getLsbD (hi - lzcntRange x hi n) = true ∧
    ∀ i, hi - lzcntRange x hi n < i → i ≤ hi → x.getLsbD i = false := by
  induction n generalizing hi with
  | zero => omega
  | succ n ih =>
    simp only [lzcntRange] at hlt ⊢
    cases hb : x.getLsbD hi with
    | true =>
      simp only [hb, ite_true] at hlt ⊢
      refine ⟨by simpa using hb, fun i h1 h2 => by omega⟩
    | false =>
      simp only [hb, Bool.false_eq_true, ite_false] at hlt ⊢
      have ⟨ht, hf⟩ := ih (hi - 1) (by omega) (by omega)
      constructor
      · have heq : hi - 1 - lzcntRange x (hi - 1) n = hi - (1 + lzcntRange x (hi - 1) n) := by omega
        rwa [← heq]
      · intro i h1 h2
        by_cases heq : i = hi
        · subst heq; exact hb
        · exact hf i (by omega) (by omega)

theorem lzcnt64_lt_64 {x : BitVec 64} (hx : x ≠ 0#64) : lzcnt64 x < 64 := by
  have hle := lzcntRange_le x 63 64
  by_cases h : lzcnt64 x = 64
  · exfalso
    apply hx
    have hall := (lzcntRange_eq_n_iff x 63 64 (by omega)).mp h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa using hall i (by omega) (by omega)
  · unfold lzcnt64 at *; omega

theorem lzcnt64_getLsbD_true {x : BitVec 64} (hx : x ≠ 0#64) :
    x.getLsbD (63 - lzcnt64 x) = true := by
  have hlt := lzcnt64_lt_64 hx
  exact (lzcntRange_spec x 63 64 (by omega) hlt).1

theorem lzcnt64_getLsbD_false {x : BitVec 64} (hx : x ≠ 0#64) {i : Nat}
    (h1 : 63 - lzcnt64 x < i) (h2 : i < 64) : x.getLsbD i = false := by
  have hlt := lzcnt64_lt_64 hx
  exact (lzcntRange_spec x 63 64 (by omega) hlt).2 i h1 (by omega)

/-! ### 1.3 `blsr64` (`x &&& (x - 1#64)`) & `blsi64` (`x &&& (-x)`) exact bit specs -/

/-- Helper: extracting bit `i` from a `Nat` via `Nat.testBit`. -/
theorem nat_testBit_eq_div_mod (n i : Nat) :
    n.testBit i = ((n / 2 ^ i) % 2 == 1) := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

/-- For `n > 0` whose lowest set bit is at `k`, `n - 1` flips bits `0..k` and preserves bits `> k`. -/
theorem nat_sub_one_testBit {n k : Nat}
    (ht : n.testBit k = true)
    (hf : ∀ i, i < k → n.testBit i = false) :
    ∀ i, (n - 1).testBit i = if i ≤ k then !n.testBit i else n.testBit i := by
  have hdiv : 2 ^ k ∣ n := by
    induction k generalizing n with
    | zero => exact Nat.one_dvd n
    | succ k ih =>
      have h0 : n % 2 = 0 := by
        have := hf 0 (by omega)
        rw [nat_testBit_eq_div_mod] at this
        simp at this; omega
      have hhalf : 2 ^ k ∣ (n / 2) := ih
        (by
          rw [nat_testBit_eq_div_mod] at ht ⊢
          rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ'])
        (fun i hi => by
          have := hf (i + 1) (by omega)
          rw [nat_testBit_eq_div_mod] at this ⊢
          rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ'])
      rcases hhalf with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have : n = 2 * (n / 2) := by omega
      rw [this, hq, Nat.pow_succ', Nat.mul_assoc]
  rcases hdiv with ⟨q, hq⟩
  have hq_odd : q % 2 = 1 := by
    rw [hq, nat_testBit_eq_div_mod, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)] at ht
    simp at ht; exact ht
  have hq_pos : 0 < q := by omega
  have hn_sub : n - 1 = 2 ^ k * (q - 1) + (2 ^ k - 1) := by
    have hpow : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have : 2 ^ k * q = 2 ^ k * (q - 1) + 2 ^ k := by
      have : q = (q - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  intro i
  by_cases hik : i < k
  · have hle_ik : i ≤ k := by omega
    simp only [hle_ik, ite_true, hf i hik, Bool.not_false]
    rw [hn_sub, nat_testBit_eq_div_mod]
    have hpow_div : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    rcases hpow_div with ⟨m, hm⟩
    have hm_even : m % 2 = 0 := by
      have h2 : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      rcases h2 with ⟨r, hr⟩
      rw [Nat.pow_succ] at hr
      have : m = 2 * r := by
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        have : 2 ^ i * m = 2 ^ i * (2 * r) := by rw [← hm, hr, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left hpos this
      omega
    have hm_pos : 0 < m := by
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [hm] at this
      exact Nat.pos_of_mul_pos_left this
    have hdiv_eq : (2 ^ k * (q - 1) + (2 ^ k - 1)) / 2 ^ i = m * (q - 1) + (m - 1) := by
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      have h1 : 2 ^ k * (q - 1) + (2 ^ k - 1) = 2 ^ i * (m * (q - 1) + (m - 1)) + (2 ^ i - 1) := by
        have : 2 ^ i * m = 2 ^ i * (m - 1) + 2 ^ i := by
          have hm1 : m = (m - 1) + 1 := by omega
          conv => lhs; rw [hm1]
          rw [Nat.mul_add, Nat.mul_one]
        rw [Nat.mul_add, ← Nat.mul_assoc, ← hm]
        omega
      rw [h1, Nat.mul_add_div hpos]
      have hlt : (2 ^ i - 1) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      omega
    rw [hdiv_eq]
    have : (m * (q - 1) + (m - 1)) % 2 = 1 := by
      have : (m * (q - 1)) % 2 = 0 := by rw [Nat.mul_mod, hm_even]; simp
      omega
    simp [this]
  · by_cases heq : i = k
    · subst heq
      simp only [Nat.le_refl, ite_true, ht, Bool.not_true]
      rw [hn_sub, nat_testBit_eq_div_mod]
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      rw [Nat.mul_add_div hpos]
      have hlt : (2 ^ i - 1) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [hlt, Nat.add_zero]
      have : (q - 1) % 2 = 0 := by omega
      simp [this]
    · have hnotle : ¬ (i ≤ k) := by omega
      simp only [hnotle, ite_false]
      have hki : k < i := by omega
      have hdiv2 : 2 ^ k ∣ 2 ^ i := Nat.pow_dvd_pow 2 (by omega)
      rcases hdiv2 with ⟨m, hm⟩
      have hm_even : m % 2 = 0 := by
        have h2 : 2 ^ (k + 1) ∣ 2 ^ i := Nat.pow_dvd_pow 2 (by omega)
        rcases h2 with ⟨r, hr⟩
        rw [Nat.pow_succ] at hr
        have : m = 2 * r := by
          have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have : 2 ^ k * m = 2 ^ k * (2 * r) := by rw [← hm, hr, Nat.mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left hpos this
        omega
      have hm_pos : 0 < m := by
        have : 0 < 2 ^ i := Nat.two_pow_pos i
        rw [hm] at this
        exact Nat.pos_of_mul_pos_left this
      have hq_div : (q - 1) / m = q / m := by
        have hqm_ne : q % m ≠ 0 := by
          intro h0
          have hdvd : m ∣ q := Nat.dvd_of_mod_eq_zero h0
          rcases hdvd with ⟨r, hr⟩
          have : q % 2 = 0 := by rw [hr, Nat.mul_mod, hm_even]; simp
          omega
        have hq_eq : q = m * (q / m) + q % m := (Nat.div_add_mod q m).symm
        have hmod_lt : q % m < m := Nat.mod_lt q hm_pos
        have hlt_sub : q % m - 1 < m := by omega
        have hq1_eq : q - 1 = m * (q / m) + (q % m - 1) := by
          conv => lhs; rw [hq_eq]
          omega
        rw [hq1_eq, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hlt_sub, Nat.add_zero]
      rw [nat_testBit_eq_div_mod, nat_testBit_eq_div_mod, hn_sub, hq]
      have h1 : (2 ^ k * (q - 1) + (2 ^ k - 1)) / 2 ^ i = (q - 1) / m := by
        rw [hm, ← Nat.div_div_eq_div_mul]
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hlt_pow : 2 ^ k - 1 < 2 ^ k := by omega
        rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt_pow, Nat.add_zero]
      have h2 : (2 ^ k * q) / 2 ^ i = q / m := by
        rw [hm, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
      rw [h1, h2, hq_div]

theorem blsr64_getLsbD {x : BitVec 64} (hx : x ≠ 0#64) (i : Nat) :
    (blsr64 x).getLsbD i = if i == tzcnt64 x then false else x.getLsbD i := by
  unfold blsr64
  rw [BitVec.getLsbD_and]
  by_cases hi : i < 64
  · have hpos : 0 < x.toNat := by
      cases h0 : x.toNat with
      | zero =>
        exfalso; apply hx
        apply BitVec.eq_of_toNat_eq; simpa using h0
      | succ _ => omega
    have hsub_toNat : (x - 1#64).toNat = x.toNat - 1 := by
      rw [BitVec.toNat_sub]
      have hlt : x.toNat < 2 ^ 64 := x.isLt
      simp only [BitVec.toNat_ofNat]
      have : (2 ^ 64 - 1 % 2 ^ 64 + x.toNat) = 2 ^ 64 + (x.toNat - 1) := by omega
      rw [this, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hsub_bit : (x - 1#64).getLsbD i = (x.toNat - 1).testBit i := by
      rw [BitVec.getLsbD, hsub_toNat]
    have hx_bit : x.getLsbD i = x.toNat.testBit i := rfl
    have ht : x.toNat.testBit (tzcnt64 x) = true := tzcnt64_getLsbD_true hx
    have hf : ∀ j, j < tzcnt64 x → x.toNat.testBit j = false :=
      fun j hj => tzcnt64_getLsbD_false hx hj
    have hflip := nat_sub_one_testBit ht hf i
    rw [hsub_bit, hflip, hx_bit]
    by_cases hlt : i < tzcnt64 x
    · have hfalse := hf i hlt
      have hne : (i == tzcnt64 x) = false := beq_false_of_ne (by omega)
      simp [hfalse, hne]
    · by_cases heq : i = tzcnt64 x
      · subst heq
        simp [ht]
      · have hgt : ¬ (i ≤ tzcnt64 x) := by omega
        have hne : (i == tzcnt64 x) = false := beq_false_of_ne heq
        simp [hgt, hne]
  · have hx_f : x.getLsbD i = false := BitVec.getLsbD_of_ge x i (by omega)
    have htz : tzcnt64 x < 64 := tzcnt64_lt_64 hx
    have hne : (i == tzcnt64 x) = false := beq_false_of_ne (by omega)
    simp [hx_f, hne]

theorem blsi64_getLsbD {x : BitVec 64} (hx : x ≠ 0#64) (i : Nat) :
    (blsi64 x).getLsbD i = (i == tzcnt64 x) := by
  unfold blsi64
  rw [BitVec.getLsbD_and]
  have hneg : -x = ~~~(x - 1#64) := by
    have h1 : x - 1#64 + 1#64 = x := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := x.isLt
      omega
    have h2 : ~~~(x - 1#64) + x = 0#64 := by
      have hc : ~~~(x - 1#64) + (x - 1#64) = BitVec.allOnes 64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        have hsum : (~~~(x - 1#64)).toNat + (x - 1#64).toNat = 2 ^ 64 - 1 := by
          rw [BitVec.toNat_not]; have := (x - 1#64).isLt; omega
        rw [BitVec.getLsbD, BitVec.toNat_add, hsum, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.getLsbD_allOnes, decide_eq_true hj]
        have : (2 ^ 64 - 1 : Nat).testBit j = true := by
          have : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
          rw [← this]
          exact (BitVec.getLsbD_allOnes (v := 64) (i := j)).trans (decide_eq_true hj)
        exact this
      calc ~~~(x - 1#64) + x
          = ~~~(x - 1#64) + ((x - 1#64) + 1#64) := by rw [h1]
        _ = (~~~(x - 1#64) + (x - 1#64)) + 1#64 := by rw [BitVec.add_assoc]
        _ = BitVec.allOnes 64 + 1#64 := by rw [hc]
        _ = 0#64 := by decide
    apply BitVec.eq_of_toNat_eq
    have h2n := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2n
    rw [BitVec.toNat_neg]
    have hlt1 := (~~~(x - 1#64)).isLt
    have hlt2 := x.isLt
    omega
  rw [hneg]
  by_cases hi : i < 64
  · rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
    have hpos : 0 < x.toNat := by
      cases h0 : x.toNat with
      | zero => exfalso; apply hx; apply BitVec.eq_of_toNat_eq; simpa using h0
      | succ _ => omega
    have hsub_toNat : (x - 1#64).toNat = x.toNat - 1 := by
      rw [BitVec.toNat_sub]
      have hlt : x.toNat < 2 ^ 64 := x.isLt
      simp only [BitVec.toNat_ofNat]
      have : (2 ^ 64 - 1 % 2 ^ 64 + x.toNat) = 2 ^ 64 + (x.toNat - 1) := by omega
      rw [this, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hsub_bit : (x - 1#64).getLsbD i = (x.toNat - 1).testBit i := by
      rw [BitVec.getLsbD, hsub_toNat]
    have ht : x.toNat.testBit (tzcnt64 x) = true := tzcnt64_getLsbD_true hx
    have hf : ∀ j, j < tzcnt64 x → x.toNat.testBit j = false :=
      fun j hj => tzcnt64_getLsbD_false hx hj
    rw [hsub_bit, nat_sub_one_testBit ht hf i]
    have hx_bit : x.getLsbD i = x.toNat.testBit i := rfl
    rw [hx_bit]
    by_cases hlt : i < tzcnt64 x
    · have hfalse := hf i hlt
      have hne : (i == tzcnt64 x) = false := beq_false_of_ne (by omega)
      simp [hfalse, hne]
    · by_cases heq : i = tzcnt64 x
      · subst heq; simp [ht]
      · have hgt : ¬ (i ≤ tzcnt64 x) := by omega
        have hne : (i == tzcnt64 x) = false := beq_false_of_ne heq
        simp [hgt, hne]
  · have hx_f : x.getLsbD i = false := BitVec.getLsbD_of_ge x i (by omega)
    have htz : tzcnt64 x < 64 := tzcnt64_lt_64 hx
    have hne : (i == tzcnt64 x) = false := beq_false_of_ne (by omega)
    simp [hx_f, hne]

/-! ### 1.4 `popcnt64_blsr_succ` & `setBits64_blsr_cons` -/

theorem popcntRange_clear_bit {x y : BitVec 64} {k lo n : Nat}
    (hk1 : lo ≤ k) (hk2 : k < lo + n)
    (ht : x.getLsbD k = true)
    (hspec : ∀ i, lo ≤ i → i < lo + n → y.getLsbD i = if i == k then false else x.getLsbD i) :
    popcntRange x lo n = popcntRange y lo n + 1 := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [popcntRange, bitNat]
    by_cases heq : lo = k
    · subst heq
      have hy0 : y.getLsbD lo = false := by
        simpa using hspec lo (Nat.le_refl _) (by omega)
      have hrest : popcntRange x (lo + 1) n = popcntRange y (lo + 1) n := by
        apply popcntRange_congr
        intro i h1 h2
        have hyi := hspec i (by omega) (by omega)
        have hne : (i == lo) = false := beq_false_of_ne (by omega)
        rw [hyi, hne]; rfl
      simp [ht, hy0, hrest]; omega
    · have hy0 : y.getLsbD lo = x.getLsbD lo := by
        have := hspec lo (Nat.le_refl _) (by omega)
        have hne : (lo == k) = false := beq_false_of_ne heq
        simpa [hne] using this
      have hrest := ih (lo := lo + 1) (by omega) (by omega)
        (fun i h1 h2 => hspec i (by omega) (by omega))
      rw [hy0, hrest]; omega

/-- Core termination & cardinality theorem for `blsr`: clearing the lowest set bit
    decrements `popcnt64` by exactly `1`. -/
theorem popcnt64_blsr_succ {x : BitVec 64} (hx : x ≠ 0#64) :
    popcnt64 x = popcnt64 (blsr64 x) + 1 := by
  apply popcntRange_clear_bit (k := tzcnt64 x) (Nat.zero_le _) (tzcnt64_lt_64 hx)
    (tzcnt64_getLsbD_true hx)
  intro i _ _
  exact blsr64_getLsbD hx i

theorem setBitsRange_congr {x y : BitVec 64} {lo n : Nat}
    (h : ∀ i, lo ≤ i → i < lo + n → x.getLsbD i = y.getLsbD i) :
    setBitsRange x lo n = setBitsRange y lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [setBitsRange]
    rw [h lo (Nat.le_refl _) (by omega)]
    rw [ih (fun i h1 h2 => h i (by omega) (by omega))]

theorem setBitsRange_clear_first {x y : BitVec 64} {k lo n : Nat}
    (hk1 : lo ≤ k) (hk2 : k < lo + n)
    (ht : x.getLsbD k = true)
    (hf : ∀ i, lo ≤ i → i < k → x.getLsbD i = false)
    (hspec : ∀ i, lo ≤ i → i < lo + n → y.getLsbD i = if i == k then false else x.getLsbD i) :
    setBitsRange x lo n = k :: setBitsRange y lo n := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [setBitsRange]
    by_cases heq : lo = k
    · subst heq
      have hy0 : y.getLsbD lo = false := by
        simpa using hspec lo (Nat.le_refl _) (by omega)
      have hrest : setBitsRange x (lo + 1) n = setBitsRange y (lo + 1) n := by
        apply setBitsRange_congr
        intro i h1 h2
        have hyi := hspec i (by omega) (by omega)
        have hne : (i == lo) = false := beq_false_of_ne (by omega)
        rw [hyi, hne]; rfl
      simp [ht, hy0, hrest]
    · have hx0 : x.getLsbD lo = false := hf lo (Nat.le_refl _) (by omega)
      have hy0 : y.getLsbD lo = false := by
        have := hspec lo (Nat.le_refl _) (by omega)
        have hne : (lo == k) = false := beq_false_of_ne heq
        simpa [hne, hx0] using this
      simp [hx0, hy0]
      exact ih (lo := lo + 1) (by omega) (by omega) (fun i h1 h2 => hf i (by omega) h2)
        (fun i h1 h2 => hspec i (by omega) (by omega))

/-- Core bitboard enumeration theorem: `setBits64 x` starts with `tzcnt64 x` followed
    by `setBits64 (blsr64 x)` in exact ascending order. -/
theorem setBits64_blsr_cons {x : BitVec 64} (hx : x ≠ 0#64) :
    setBits64 x = tzcnt64 x :: setBits64 (blsr64 x) := by
  apply setBitsRange_clear_first (k := tzcnt64 x) (Nat.zero_le _) (tzcnt64_lt_64 hx)
    (tzcnt64_getLsbD_true hx)
    (fun i _ hi => tzcnt64_getLsbD_false hx hi)
  intro i _ _
  exact blsr64_getLsbD hx i

/-- Single-bit (power-of-two / unit-clause) strength reduction:
    `popcnt64 x = 1` iff `x ≠ 0#64 ∧ blsr64 x = 0#64`. -/
theorem single_bit_iff_nonzero_and_blsr_zero (x : BitVec 64) :
    popcnt64 x = 1 ↔ x ≠ 0#64 ∧ blsr64 x = 0#64 := by
  constructor
  · intro h1
    have hx : x ≠ 0#64 := by
      intro h0; subst h0; simp [popcnt64_zero] at h1
    have hstep := popcnt64_blsr_succ hx
    have h0 : popcnt64 (blsr64 x) = 0 := by omega
    exact ⟨hx, (popcnt64_eq_zero_iff (blsr64 x)).mp h0⟩
  · intro ⟨hx, hblsr⟩
    have hstep := popcnt64_blsr_succ hx
    rw [hblsr, popcnt64_zero] at hstep
    exact hstep

/-- For any single-bit word (`popcnt64 x = 1`), `tzcnt64 x + lzcnt64 x = 63`. -/
theorem single_bit_tzcnt_add_lzcnt {x : BitVec 64} (h1 : popcnt64 x = 1) :
    tzcnt64 x + lzcnt64 x = 63 := by
  have ⟨hx, hblsr⟩ := (single_bit_iff_nonzero_and_blsr_zero x).mp h1
  have htz_lt := tzcnt64_lt_64 hx
  have hlz_lt := lzcnt64_lt_64 hx
  have hmsb_true := lzcnt64_getLsbD_true hx
  have hmsb_blsr : (blsr64 x).getLsbD (63 - lzcnt64 x) = false := by
    rw [hblsr]; simp
  rw [blsr64_getLsbD hx] at hmsb_blsr
  cases hcmp : (63 - lzcnt64 x == tzcnt64 x) with
  | true =>
    have heq : 63 - lzcnt64 x = tzcnt64 x := eq_of_beq hcmp
    omega
  | false =>
    rw [hcmp] at hmsb_blsr
    simp [hmsb_true] at hmsb_blsr

/-! ============================================================================
    Part 2: Exact 64-Bit SWAR Parallel `popcnt` Strength Reduction
    ============================================================================ -/

/-- Classic 64-bit SWAR (SIMD Within A Register) parallel `popcnt` sequence:
    1. Pairwise 2-bit horizontal sum via `x - ((x >>> 1) & 0x5555...)`
    2. 4-bit nibble sum via `(x1 & 0x3333...) + ((x1 >>> 2) & 0x3333...)`
    3. 8-bit byte sum via `(x2 + (x2 >>> 4)) & 0x0F0F...`
    4. Horizontal byte sum via multiply by `0x0101...` and right-shift by `56`. -/
def swarStage1 (x : BitVec 64) : BitVec 64 :=
  x - ((x >>> 1) &&& 0x5555555555555555#64)

def swarStage2 (x1 : BitVec 64) : BitVec 64 :=
  (x1 &&& 0x3333333333333333#64) + ((x1 >>> 2) &&& 0x3333333333333333#64)

def swarStage3 (x2 : BitVec 64) : BitVec 64 :=
  (x2 + (x2 >>> 4)) &&& 0x0F0F0F0F0F0F0F0F#64

def swarPopcnt64 (x : BitVec 64) : Nat :=
  let x1 := swarStage1 x
  let x2 := swarStage2 x1
  let x3 := swarStage3 x2
  ((x3 * 0x0101010101010101#64) >>> 56).toNat

/-- Base-`2^w` lane packing of `n` lanes `f 0, ..., f (n-1)` into a `Nat`. -/
def sumLanes (w : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumLanes w f n + f n * 2 ^ (w * n)

theorem sumLanes_congr {w n : Nat} {f g : Nat → Nat}
    (h : ∀ k, k < n → f k = g k) :
    sumLanes w f n = sumLanes w g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumLanes]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sumLanes_pad_zero (w n : Nat) (f : Nat → Nat) :
    sumLanes w f n = sumLanes w (fun k => if k < n then f k else 0) (n + 1) := by
  change sumLanes w f n =
    sumLanes w (fun k => if k < n then f k else 0) n +
      (if n < n then f n else 0) * 2 ^ (w * n)
  simp only [Nat.lt_irrefl, ite_false, Nat.zero_mul, Nat.add_zero]
  exact sumLanes_congr (fun k hk => by simp [hk])

theorem sumLanes_lt (w : Nat) (f : Nat → Nat) (n : Nat)
    (h : ∀ k, k < n → f k < 2 ^ w) :
    sumLanes w f n < 2 ^ (w * n) := by
  induction n with
  | zero => simp [sumLanes]
  | succ n ih =>
    simp only [sumLanes]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    have hpow : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have h3 : f n * 2 ^ (w * n) + 2 ^ (w * n) ≤ 2 ^ w * 2 ^ (w * n) := by
      have : f n * 2 ^ (w * n) + 2 ^ (w * n) = (f n + 1) * 2 ^ (w * n) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [this]
      exact Nat.mul_le_mul_right _ h2
    omega

theorem sumLanes_add (w : Nat) (f g : Nat → Nat) (n : Nat) :
    sumLanes w f n + sumLanes w g n = sumLanes w (fun k => f k + g k) n := by
  induction n with
  | zero => simp [sumLanes]
  | succ n ih =>
    simp only [sumLanes]
    rw [Nat.add_mul]
    omega

theorem sumLanes_sub (w : Nat) (f g : Nat → Nat) (n : Nat)
    (hle : ∀ k, k < n → g k ≤ f k) :
    sumLanes w f n - sumLanes w g n = sumLanes w (fun k => f k - g k) n := by
  have hadd : sumLanes w g n + sumLanes w (fun k => f k - g k) n = sumLanes w f n := by
    rw [sumLanes_add]
    apply sumLanes_congr
    intro k hk
    have := hle k hk
    omega
  omega

theorem sumLanes_pair (w : Nat) (f : Nat → Nat) (m : Nat) :
    sumLanes w f (2 * m) = sumLanes (2 * w) (fun k => f (2 * k) + f (2 * k + 1) * 2 ^ w) m := by
  induction m with
  | zero => simp [sumLanes]
  | succ m ih =>
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2m]
    simp only [sumLanes]
    rw [ih]
    have hp1 : w * (2 * m) = 2 * w * m := by
      rw [← Nat.mul_assoc, Nat.mul_comm w 2]
    have hp2 : w * (2 * m + 1) = w + 2 * w * m := by
      rw [Nat.mul_add, Nat.mul_one, hp1, Nat.add_comm]
    rw [hp1, hp2, Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_assoc]

/-- Right-shifting a packed lane word by `w` bits drops lane 0 and shifts every lane `k+1` to `k`. -/
theorem sumLanes_div_pow (w : Nat) (f : Nat → Nat) (n : Nat)
    (h0 : f 0 < 2 ^ w) :
    sumLanes w f (n + 1) / 2 ^ w = sumLanes w (fun k => f (k + 1)) n := by
  induction n with
  | zero =>
    simp only [sumLanes, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    exact Nat.div_eq_of_lt h0
  | succ n ih =>
    change (sumLanes w f (n + 1) + f (n + 1) * 2 ^ (w * (n + 1))) / 2 ^ w =
      sumLanes w (fun k => f (k + 1)) n + f (n + 1) * 2 ^ (w * n)
    have hp : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hp]
    have hmul : f (n + 1) * (2 ^ w * 2 ^ (w * n)) = 2 ^ w * (f (n + 1) * 2 ^ (w * n)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (f (n + 1)) (2 ^ w), Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), ih]

/-- Extracting bit `i` of `sumLanes w f n` when every lane fits in `w` bits. -/
theorem sumLanes_testBit (w : Nat) (hw : 0 < w) (f : Nat → Nat) (n : Nat)
    (hf : ∀ k, k < n → f k < 2 ^ w) (i : Nat) :
    (sumLanes w f n).testBit i =
      if i / w < n then (f (i / w)).testBit (i % w) else false := by
  induction n with
  | zero =>
    simp [sumLanes]
  | succ n ih =>
    simp only [sumLanes]
    have hlo : sumLanes w f n < 2 ^ (w * n) := sumLanes_lt w f n (fun k hk => hf k (by omega))
    rw [nat_testBit_eq_div_mod]
    by_cases hlt : i < w * n
    · have hdiv_lt : i / w < n := Nat.div_lt_of_lt_mul hlt
      have hdiv_lt1 : i / w < n + 1 := by omega
      simp only [hdiv_lt1, ite_true]
      have hdvd : 2 ^ i ∣ 2 ^ (w * n) := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨m, hm⟩
      have hm_even : m % 2 = 0 := by
        have h2 : 2 ^ (i + 1) ∣ 2 ^ (w * n) := Nat.pow_dvd_pow 2 (by omega)
        rcases h2 with ⟨r, hr⟩
        rw [Nat.pow_succ] at hr
        have : m = 2 * r := by
          have : 2 ^ i * m = 2 ^ i * (2 * r) := by rw [← hm, hr, Nat.mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) this
        omega
      have h1 : (sumLanes w f n + f n * 2 ^ (w * n)) / 2 ^ i =
                sumLanes w f n / 2 ^ i + f n * m := by
        rw [hm, ← Nat.mul_assoc, Nat.mul_comm (f n) (2 ^ i), Nat.mul_assoc,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      rw [h1]
      have hmod : (sumLanes w f n / 2 ^ i + f n * m) % 2 = (sumLanes w f n / 2 ^ i) % 2 := by
        have : (f n * m) % 2 = 0 := by rw [Nat.mul_mod, hm_even]; simp
        omega
      rw [hmod, ← nat_testBit_eq_div_mod, ih (fun k hk => hf k (by omega))]
      simp only [hdiv_lt, ite_true]
    · have hge : w * n ≤ i := by omega
      have hdvd : 2 ^ (w * n) ∣ 2 ^ i := Nat.pow_dvd_pow 2 hge
      rcases hdvd with ⟨m, hm⟩
      have hm_eq : m = 2 ^ (i - w * n) := by
        have : 2 ^ (w * n) * m = 2 ^ (w * n) * 2 ^ (i - w * n) := by
          rw [← hm, ← Nat.pow_add, Nat.add_sub_of_le hge]
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (w * n)) this
      have hdiv : (sumLanes w f n + f n * 2 ^ (w * n)) / 2 ^ i = f n / 2 ^ (i - w * n) := by
        rw [hm, hm_eq, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos (w * n)),
            Nat.div_eq_of_lt hlo, Nat.zero_add]
      rw [hdiv, ← nat_testBit_eq_div_mod]
      by_cases hlt2 : i < w * (n + 1)
      · have hdiv_eq : i / w = n := by
          have h1 : n ≤ i / w :=
            (Nat.le_div_iff_mul_le hw).mpr (by rw [Nat.mul_comm]; exact hge)
          have h2 : i / w < n + 1 := Nat.div_lt_of_lt_mul hlt2
          omega
        have hmod_eq : i % w = i - w * n := by
          have := Nat.div_add_mod i w
          rw [hdiv_eq] at this; omega
        rw [hdiv_eq, hmod_eq]
        simp
      · have hdiv_ge : ¬ (i / w < n + 1) := by
          intro hlt3
          have : i < w * (n + 1) := by
            have := Nat.div_add_mod i w
            have := Nat.mod_lt i hw
            have hle3 : i / w ≤ n := by omega
            have hmul3 : w * (i / w) ≤ w * n := Nat.mul_le_mul_left w hle3
            rw [Nat.mul_add, Nat.mul_one]; omega
          exact hlt2 this
        simp only [hdiv_ge, ite_false]
        have hsub_ge : w ≤ i - w * n := by rw [Nat.mul_add, Nat.mul_one] at hlt2; omega
        have hfn_lt : f n < 2 ^ (i - w * n) :=
          Nat.lt_of_lt_of_le (hf n (by omega)) (Nat.pow_le_pow_right (by omega) hsub_ge)
        rw [nat_testBit_eq_div_mod, Nat.div_eq_of_lt hfn_lt]
        rfl

/-- Masking a `w`-bit lane word with repeating `(2^w - 1)` in even `2w`-bit lanes
    extracts the even lanes `f (2 * k)` into `2w`-bit lanes. -/
theorem sumLanes_and_even_mask (w : Nat) (hw : 0 < w) (f : Nat → Nat) (m : Nat)
    (hf : ∀ k, k < 2 * m → f k < 2 ^ w) :
    sumLanes w f (2 * m) &&& sumLanes (2 * w) (fun _ => 2 ^ w - 1) m =
      sumLanes (2 * w) (fun k => f (2 * k)) m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have h1 := sumLanes_testBit w hw f (2 * m) hf i
  have h2 := sumLanes_testBit (2 * w) (by omega) (fun _ => 2 ^ w - 1) m
    (fun _ _ => by
      have hp : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [Nat.two_mul, Nat.pow_add]
      have hpos : 1 ≤ 2 ^ w := Nat.two_pow_pos w
      have h2w : 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.le_mul_of_pos_right _ hpos
      omega) i
  have h3 := sumLanes_testBit (2 * w) (by omega) (fun k => f (2 * k)) m
    (fun k hk => by
      have hp : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [Nat.two_mul, Nat.pow_add]
      have hfk := hf (2 * k) (by omega)
      have hpos : 1 ≤ 2 ^ w := Nat.two_pow_pos w
      have h2w : 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.le_mul_of_pos_right _ hpos
      omega) i
  rw [h1, h2, h3]
  by_cases hlt : i / (2 * w) < m
  · simp only [hlt, ite_true]
    by_cases hlow : i % (2 * w) < w
    · have hmask_true : (2 ^ w - 1).testBit (i % (2 * w)) = true := by
        rw [Nat.testBit_two_pow_sub_one]; simp [hlow]
      rw [hmask_true, Bool.and_true]
      have hdiv_eq : i / w = 2 * (i / (2 * w)) := by
        have hdm := Nat.div_add_mod i (2 * w)
        have hmul : i = w * (2 * (i / (2 * w))) + i % (2 * w) := by
          have : 2 * w * (i / (2 * w)) = w * (2 * (i / (2 * w))) := by
            rw [Nat.mul_comm 2 w, Nat.mul_assoc]
          omega
        conv => lhs; rw [hmul]
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hlow, Nat.add_zero]
      have hmod_eq : i % w = i % (2 * w) := by
        have hdm := Nat.div_add_mod i (2 * w)
        have hmul : i = w * (2 * (i / (2 * w))) + i % (2 * w) := by
          have : 2 * w * (i / (2 * w)) = w * (2 * (i / (2 * w))) := by
            rw [Nat.mul_comm 2 w, Nat.mul_assoc]
          omega
        conv => lhs; rw [hmul]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlow]
      have hlt2m : 2 * (i / (2 * w)) < 2 * m := by omega
      rw [hdiv_eq, hmod_eq]
      simp [hlt2m]
    · have hmask_false : (2 ^ w - 1).testBit (i % (2 * w)) = false := by
        rw [Nat.testBit_two_pow_sub_one]; simp [hlow]
      rw [hmask_false, Bool.and_false]
      have hfk_lt : f (2 * (i / (2 * w))) < 2 ^ (i % (2 * w)) :=
        Nat.lt_of_lt_of_le (hf (2 * (i / (2 * w))) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
      rw [nat_testBit_eq_div_mod, Nat.div_eq_of_lt hfk_lt]
      rfl
  · simp only [hlt, ite_false, Bool.and_false]

/-- Expressing `x.toNat` as `sumLanes 1 (bitNat x) 64`. -/
theorem bv64_toNat_eq_sumLanes1 (x : BitVec 64) :
    x.toNat = sumLanes 1 (bitNat x) 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [sumLanes_testBit 1 (by omega) (bitNat x) 64 (fun k _ => by
    have := bitNat_le_one x k; omega) i]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases hi : i < 64
  · simp only [hi, ite_true]
    have : x.toNat.testBit i = x.getLsbD i := rfl
    rw [this]
    unfold bitNat
    cases x.getLsbD i <;> rfl
  · simp only [hi, ite_false]
    exact BitVec.getLsbD_of_ge x i (by omega)

/-- Popcount of `2`-bit lane `k`. -/
def pop2 (x : BitVec 64) (k : Nat) : Nat :=
  bitNat x (2 * k) + bitNat x (2 * k + 1)

/-- Popcount of `4`-bit lane `k`. -/
def pop4 (x : BitVec 64) (k : Nat) : Nat :=
  pop2 x (2 * k) + pop2 x (2 * k + 1)

/-- Popcount of `8`-bit byte `k`. -/
def pop8 (x : BitVec 64) (k : Nat) : Nat :=
  pop4 x (2 * k) + pop4 x (2 * k + 1)

theorem pop2_le_2 (x : BitVec 64) (k : Nat) : pop2 x k ≤ 2 := by
  unfold pop2
  have := bitNat_le_one x (2 * k)
  have := bitNat_le_one x (2 * k + 1)
  omega

theorem pop4_le_4 (x : BitVec 64) (k : Nat) : pop4 x k ≤ 4 := by
  unfold pop4
  have := pop2_le_2 x (2 * k)
  have := pop2_le_2 x (2 * k + 1)
  omega

theorem pop8_le_8 (x : BitVec 64) (k : Nat) : pop8 x k ≤ 8 := by
  unfold pop8
  have := pop4_le_4 x (2 * k)
  have := pop4_le_4 x (2 * k + 1)
  omega

/-- Constant mask identities verified purely in the kernel (`decide`). -/
theorem mask55_eq : (0x5555555555555555#64).toNat = sumLanes 2 (fun _ => 1) 32 := by decide
theorem mask33_eq : (0x3333333333333333#64).toNat = sumLanes 4 (fun _ => 3) 16 := by decide
theorem mask0F_eq : (0x0F0F0F0F0F0F0F0F#64).toNat = sumLanes 8 (fun _ => 15) 8 := by decide

/-- Stage 1 invariant: every 2-bit lane `k < 32` of `swarStage1 x` holds `pop2 x k`. -/
theorem swarStage1_toNat (x : BitVec 64) :
    (swarStage1 x).toNat = sumLanes 2 (pop2 x) 32 := by
  unfold swarStage1
  have hx_lanes : x.toNat = sumLanes 2 (fun k => bitNat x (2 * k) + bitNat x (2 * k + 1) * 2) 32 := by
    rw [bv64_toNat_eq_sumLanes1 x]
    exact sumLanes_pair 1 (bitNat x) 32
  have hshift : (x >>> 1).toNat = sumLanes 1 (fun k => if k < 63 then bitNat x (k + 1) else 0) 64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
        bv64_toNat_eq_sumLanes1 x]
    have hdiv := sumLanes_div_pow 1 (bitNat x) 63 (by have := bitNat_le_one x 0; omega)
    exact hdiv.trans (sumLanes_pad_zero 1 63 (fun k => bitNat x (k + 1)))
  have hmasked : ((x >>> 1) &&& 0x5555555555555555#64).toNat =
      sumLanes 2 (fun k => bitNat x (2 * k + 1)) 32 := by
    rw [BitVec.toNat_and, hshift, mask55_eq]
    have h := sumLanes_and_even_mask 1 (by omega)
      (fun k => if k < 63 then bitNat x (k + 1) else 0) 32
      (fun k _ => by
        split
        · have := bitNat_le_one x (k + 1); omega
        · omega)
    exact h.trans (sumLanes_congr (fun k hk => by
      have hlt : 2 * k < 63 := by omega
      simp [hlt]))
  have hle : ((x >>> 1) &&& 0x5555555555555555#64).toNat ≤ x.toNat := by
    rw [hx_lanes, hmasked]
    have hadd : sumLanes 2 (fun k => bitNat x (2 * k + 1)) 32 +
                sumLanes 2 (fun k => bitNat x (2 * k) + bitNat x (2 * k + 1) * 2 - bitNat x (2 * k + 1)) 32 =
                sumLanes 2 (fun k => bitNat x (2 * k) + bitNat x (2 * k + 1) * 2) 32 := by
      rw [sumLanes_add]; apply sumLanes_congr; intro k _; omega
    omega
  rw [BitVec.toNat_sub]
  have hx_lt : x.toNat < 2 ^ 64 := x.isLt
  have hmod : (2 ^ 64 - ((x >>> 1) &&& 0x5555555555555555#64).toNat + x.toNat) % 2 ^ 64 =
      x.toNat - ((x >>> 1) &&& 0x5555555555555555#64).toNat := by
    have : 2 ^ 64 - ((x >>> 1) &&& 0x5555555555555555#64).toNat + x.toNat =
           2 ^ 64 + (x.toNat - ((x >>> 1) &&& 0x5555555555555555#64).toNat) := by omega
    rw [this, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod, hx_lanes, hmasked, sumLanes_sub 2 _ _ 32 (fun k _ => by omega)]
  apply sumLanes_congr
  intro k _
  unfold pop2; omega

/-- Stage 2 invariant: every 4-bit nibble `k < 16` of `swarStage2 (swarStage1 x)` holds `pop4 x k`. -/
theorem swarStage2_toNat (x : BitVec 64) :
    (swarStage2 (swarStage1 x)).toNat = sumLanes 4 (pop4 x) 16 := by
  unfold swarStage2
  have hs1 := swarStage1_toNat x
  have hlo : (swarStage1 x &&& 0x3333333333333333#64).toNat =
      sumLanes 4 (fun k => pop2 x (2 * k)) 16 := by
    rw [BitVec.toNat_and, hs1, mask33_eq]
    exact sumLanes_and_even_mask 2 (by omega) (pop2 x) 16
      (fun k _ => by have := pop2_le_2 x k; omega)
  have hshift : (swarStage1 x >>> 2).toNat =
      sumLanes 2 (fun k => if k < 31 then pop2 x (k + 1) else 0) 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs1]
    have hdiv := sumLanes_div_pow 2 (pop2 x) 31 (by have := pop2_le_2 x 0; omega)
    exact hdiv.trans (sumLanes_pad_zero 2 31 (fun k => pop2 x (k + 1)))
  have hhi : ((swarStage1 x >>> 2) &&& 0x3333333333333333#64).toNat =
      sumLanes 4 (fun k => pop2 x (2 * k + 1)) 16 := by
    rw [BitVec.toNat_and, hshift, mask33_eq]
    have h := sumLanes_and_even_mask 2 (by omega)
      (fun k => if k < 31 then pop2 x (k + 1) else 0) 16
      (fun k _ => by
        split
        · have := pop2_le_2 x (k + 1); omega
        · omega)
    exact h.trans (sumLanes_congr (fun k hk => by
      have hlt : 2 * k < 31 := by omega
      simp [hlt]))
  rw [BitVec.toNat_add, hlo, hhi, sumLanes_add]
  have hsum_eq : sumLanes 4 (fun k => pop2 x (2 * k) + pop2 x (2 * k + 1)) 16 =
      sumLanes 4 (pop4 x) 16 := rfl
  rw [hsum_eq]
  have hlt := sumLanes_lt 4 (pop4 x) 16 (fun k _ => by have := pop4_le_4 x k; omega)
  exact Nat.mod_eq_of_lt hlt

/-- Stage 3 invariant: every 8-bit byte `k < 8` of `swarStage3 (swarStage2 (swarStage1 x))`
    holds `pop8 x k`. -/
theorem swarStage3_toNat (x : BitVec 64) :
    (swarStage3 (swarStage2 (swarStage1 x))).toNat = sumLanes 8 (pop8 x) 8 := by
  unfold swarStage3
  have hs2 := swarStage2_toNat x
  have hshift : (swarStage2 (swarStage1 x) >>> 4).toNat =
      sumLanes 4 (fun k => if k < 15 then pop4 x (k + 1) else 0) 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs2]
    have hdiv := sumLanes_div_pow 4 (pop4 x) 15 (by have := pop4_le_4 x 0; omega)
    exact hdiv.trans (sumLanes_pad_zero 4 15 (fun k => pop4 x (k + 1)))
  have hadd_toNat : (swarStage2 (swarStage1 x) + (swarStage2 (swarStage1 x) >>> 4)).toNat =
      sumLanes 4 (fun k => pop4 x k + (if k < 15 then pop4 x (k + 1) else 0)) 16 := by
    rw [BitVec.toNat_add, hs2, hshift, sumLanes_add]
    have hlt := sumLanes_lt 4
      (fun k => pop4 x k + (if k < 15 then pop4 x (k + 1) else 0)) 16
      (fun k _ => by
        have := pop4_le_4 x k
        split
        · have := pop4_le_4 x (k + 1); omega
        · omega)
    exact Nat.mod_eq_of_lt hlt
  rw [BitVec.toNat_and, hadd_toNat, mask0F_eq]
  have h := sumLanes_and_even_mask 4 (by omega)
    (fun k => pop4 x k + (if k < 15 then pop4 x (k + 1) else 0)) 8
    (fun k _ => by
      have := pop4_le_4 x k
      split
      · have := pop4_le_4 x (k + 1); omega
      · omega)
  exact h.trans (sumLanes_congr (fun k hk => by
    have hlt : 2 * k < 15 := by omega
    simp [hlt, pop8]))

/-- Stage 4 horizontal byte-sum lemma: multiplying 8 packed bytes (each `≤ 8`) by
    `0x0101010101010101` modulo `2^64` and right-shifting by `56` yields their exact sum. -/
theorem swar_mul_shift56_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 ≤ 8) (h1 : b1 ≤ 8) (h2 : b2 ≤ 8) (h3 : b3 ≤ 8)
    (h4 : b4 ≤ 8) (h5 : b5 ≤ 8) (h6 : b6 ≤ 8) (h7 : b7 ≤ 8) :
    (( (b0 + b1 * 256 + b2 * 256 ^ 2 + b3 * 256 ^ 3 +
        b4 * 256 ^ 4 + b5 * 256 ^ 5 + b6 * 256 ^ 6 + b7 * 256 ^ 7) *
       0x0101010101010101 ) % 2 ^ 64) / 2 ^ 56 =
      b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 := by
  let lo : Nat :=
    b0 +
    (b0 + b1) * 256 +
    (b0 + b1 + b2) * 256 ^ 2 +
    (b0 + b1 + b2 + b3) * 256 ^ 3 +
    (b0 + b1 + b2 + b3 + b4) * 256 ^ 4 +
    (b0 + b1 + b2 + b3 + b4 + b5) * 256 ^ 5 +
    (b0 + b1 + b2 + b3 + b4 + b5 + b6) * 256 ^ 6
  let top : Nat := b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7
  let hi : Nat :=
    (b1 + b2 + b3 + b4 + b5 + b6 + b7) +
    (b2 + b3 + b4 + b5 + b6 + b7) * 256 +
    (b3 + b4 + b5 + b6 + b7) * 256 ^ 2 +
    (b4 + b5 + b6 + b7) * 256 ^ 3 +
    (b5 + b6 + b7) * 256 ^ 4 +
    (b6 + b7) * 256 ^ 5 +
    b7 * 256 ^ 6
  have hlo : lo < 2 ^ 56 := by omega
  have hrem : 2 ^ 56 * top + lo < 2 ^ 64 := by omega
  have hdecomp :
      (b0 + b1 * 256 + b2 * 256 ^ 2 + b3 * 256 ^ 3 +
       b4 * 256 ^ 4 + b5 * 256 ^ 5 + b6 * 256 ^ 6 + b7 * 256 ^ 7) *
      0x0101010101010101 =
      2 ^ 64 * hi + (2 ^ 56 * top + lo) := by omega
  rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlo, Nat.add_zero]

/-- Connecting `pop8` sum across 8 bytes to `popcnt64`. -/
theorem pop8_sum_eq_popcnt64 (x : BitVec 64) :
    pop8 x 0 + pop8 x 1 + pop8 x 2 + pop8 x 3 +
    pop8 x 4 + pop8 x 5 + pop8 x 6 + pop8 x 7 = popcnt64 x := by
  have hstep : ∀ k, pop8 x k = popcntRange x (8 * k) 8 := by
    intro k
    simp only [pop8, pop4, pop2, popcntRange]
    have e0 : 2 * (2 * (2 * k)) = 8 * k := by omega
    have e2 : 2 * (2 * (2 * k) + 1) = 8 * k + 1 + 1 := by omega
    have e4 : 2 * (2 * (2 * k + 1)) = 8 * k + 1 + 1 + 1 + 1 := by omega
    have e6 : 2 * (2 * (2 * k + 1) + 1) = 8 * k + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [e0, e2, e4, e6]
    omega
  rw [hstep 0, hstep 1, hstep 2, hstep 3, hstep 4, hstep 5, hstep 6, hstep 7]
  unfold popcnt64
  have h1 := popcntRange_add x 0 8 56
  have h2 := popcntRange_add x 8 8 48
  have h3 := popcntRange_add x 16 8 40
  have h4 := popcntRange_add x 24 8 32
  have h5 := popcntRange_add x 32 8 24
  have h6 := popcntRange_add x 40 8 16
  have h7 := popcntRange_add x 48 8 8
  dsimp at h1 h2 h3 h4 h5 h6 h7 ⊢
  omega

/-- **Main SWAR Theorem**: The 64-bit SWAR parallel `popcnt` strength reduction is
    bit-exact for EVERY 64-bit bitboard `x : BitVec 64`. -/
theorem swarPopcnt64_eq_popcnt64 (x : BitVec 64) :
    swarPopcnt64 x = popcnt64 x := by
  unfold swarPopcnt64
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, swarStage3_toNat x]
  simp only [sumLanes, Nat.zero_add, BitVec.toNat_ofNat]
  have h := swar_mul_shift56_bytes
    (pop8 x 0) (pop8 x 1) (pop8 x 2) (pop8 x 3)
    (pop8 x 4) (pop8 x 5) (pop8 x 6) (pop8 x 7)
    (pop8_le_8 x 0) (pop8_le_8 x 1) (pop8_le_8 x 2) (pop8_le_8 x 3)
    (pop8_le_8 x 4) (pop8_le_8 x 5) (pop8_le_8 x 6) (pop8_le_8 x 7)
  rw [← pop8_sum_eq_popcnt64 x]
  simpa using h

/-! ============================================================================
    Part 3: Chess / SAT / Bitset Inner-Loop Strength Reduction & Mini-IR Pass
    ============================================================================ -/

/-- Naive 64-iteration bit-scan popcnt loop:
    `for i in 0..64: if (x >> i) & 1 != 0 { acc += 1 }`. -/
def naivePopcntLoopGo (x : BitVec 64) (i : Nat) (acc : Nat) : Nat → Nat
  | 0 => acc
  | rem + 1 =>
    let acc' := if ((x >>> i) &&& 1#64) != 0#64 then acc + 1 else acc
    naivePopcntLoopGo x (i + 1) acc' rem

def naivePopcntLoop (x : BitVec 64) : Nat :=
  naivePopcntLoopGo x 0 0 64

/-- Brian Kernighan / BMI1 `blsr` popcnt loop:
    `while x != 0 { acc += 1; x = x & (x - 1) }`.
    Fuel-free well-founded recursion terminated by `popcnt64 x`. -/
def kernighanPopcntLoop (x : BitVec 64) : Nat :=
  if hx : x = 0#64 then 0
  else 1 + kernighanPopcntLoop (blsr64 x)
termination_by popcnt64 x
decreasing_by
  have := popcnt64_blsr_succ hx
  omega

theorem test_shift_and_one (x : BitVec 64) (i : Nat) :
    (((x >>> i) &&& 1#64) != 0#64) = x.getLsbD i := by
  by_cases hb : x.getLsbD i = true
  · have hne : ((x >>> i) &&& 1#64) ≠ 0#64 := by
      intro h0
      have hbit := congrArg (fun v => v.getLsbD 0) h0
      simp [hb] at hbit
    simp [hb, bne_iff_ne, hne]
  · have hf : x.getLsbD i = false := by cases h : x.getLsbD i <;> simp_all
    have heq : ((x >>> i) &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
      cases j with
      | zero => simp [hf]
      | succ j => simp
    simp [hf, heq]

theorem naivePopcntLoopGo_eq (x : BitVec 64) (i acc rem : Nat) :
    naivePopcntLoopGo x i acc rem = acc + popcntRange x i rem := by
  induction rem generalizing i acc with
  | zero => simp [naivePopcntLoopGo, popcntRange]
  | succ rem ih =>
    simp only [naivePopcntLoopGo, popcntRange, bitNat, test_shift_and_one]
    rw [ih]
    cases x.getLsbD i <;> simp <;> omega

theorem naivePopcntLoop_eq_popcnt64 (x : BitVec 64) :
    naivePopcntLoop x = popcnt64 x := by
  unfold naivePopcntLoop popcnt64
  rw [naivePopcntLoopGo_eq]
  simp

theorem kernighanPopcntLoop_eq_popcnt64 (x : BitVec 64) :
    kernighanPopcntLoop x = popcnt64 x := by
  unfold kernighanPopcntLoop
  split
  · rename_i hx; subst hx; exact popcnt64_zero.symm
  · rename_i hx
    have ih := kernighanPopcntLoop_eq_popcnt64 (blsr64 x)
    have hstep := popcnt64_blsr_succ hx
    omega
termination_by popcnt64 x
decreasing_by
  have := popcnt64_blsr_succ ‹_›
  omega

/-- **3-Way `popcnt` Strength-Reduction Equivalence**:
    Naive 64-step bit-scan, Kernighan `blsr` loop, SWAR parallel popcnt, and
    canonical `popcnt64` are all identical on every `x : BitVec 64`. -/
theorem popcnt_three_way_equiv (x : BitVec 64) :
    naivePopcntLoop x = kernighanPopcntLoop x ∧
    kernighanPopcntLoop x = swarPopcnt64 x ∧
    swarPopcnt64 x = popcnt64 x := by
  refine ⟨?_, ?_, swarPopcnt64_eq_popcnt64 x⟩
  · rw [naivePopcntLoop_eq_popcnt64, kernighanPopcntLoop_eq_popcnt64]
  · rw [kernighanPopcntLoop_eq_popcnt64, swarPopcnt64_eq_popcnt64]

/-! ### 3.2 Bitboard `tzcnt` + `blsr` Inner-Loop Strength Reduction -/

/-- Naive 64-iteration bitboard visitor (chess move-gen / SAT literal scan):
    iterates `i = 0..63`, updating `acc := f acc i` whenever bit `i` is set. -/
def naiveBitboardFoldGo {α : Type} (f : α → Nat → α) (x : BitVec 64)
    (i : Nat) (acc : α) : Nat → α
  | 0 => acc
  | rem + 1 =>
    let acc' := if ((x >>> i) &&& 1#64) != 0#64 then f acc i else acc
    naiveBitboardFoldGo f x (i + 1) acc' rem

def naiveBitboardFold {α : Type} (f : α → Nat → α) (init : α) (x : BitVec 64) : α :=
  naiveBitboardFoldGo f x 0 init 64

/-- Strength-reduced `tzcnt` + `blsr` bitboard inner loop:
    `while bb != 0 { sq := tzcnt64 bb; acc := f acc sq; bb := blsr64 bb }`. -/
def blsrTzcntFold {α : Type} (f : α → Nat → α) (acc : α) (bb : BitVec 64) : α :=
  if bb = 0#64 then acc
  else blsrTzcntFold f (f acc (tzcnt64 bb)) (blsr64 bb)
termination_by popcnt64 bb
decreasing_by
  have := popcnt64_blsr_succ ‹_›
  omega

/-- Exact iteration count of `blsrTzcntFold`. -/
def blsrTzcntSteps (bb : BitVec 64) : Nat :=
  if bb = 0#64 then 0
  else 1 + blsrTzcntSteps (blsr64 bb)
termination_by popcnt64 bb
decreasing_by
  have := popcnt64_blsr_succ ‹_›
  omega

theorem naiveBitboardFoldGo_eq_foldl {α : Type} (f : α → Nat → α) (x : BitVec 64)
    (i : Nat) (acc : α) (rem : Nat) :
    naiveBitboardFoldGo f x i acc rem = (setBitsRange x i rem).foldl f acc := by
  induction rem generalizing i acc with
  | zero => rfl
  | succ rem ih =>
    simp only [naiveBitboardFoldGo, setBitsRange, test_shift_and_one]
    cases x.getLsbD i <;> simp [ih]

theorem naiveBitboardFold_eq_foldl {α : Type} (f : α → Nat → α) (init : α) (x : BitVec 64) :
    naiveBitboardFold f init x = (setBits64 x).foldl f init :=
  naiveBitboardFoldGo_eq_foldl f x 0 init 64

theorem blsrTzcntFold_eq_foldl {α : Type} (f : α → Nat → α) (acc : α) (bb : BitVec 64) :
    blsrTzcntFold f acc bb = (setBits64 bb).foldl f acc := by
  unfold blsrTzcntFold
  split
  · rename_i h0
    subst h0
    have hnil : setBits64 0#64 = [] := by decide
    simp [hnil]
  · rename_i hne
    rw [setBits64_blsr_cons hne, List.foldl_cons]
    exact blsrTzcntFold_eq_foldl f (f acc (tzcnt64 bb)) (blsr64 bb)
termination_by popcnt64 bb
decreasing_by
  have := popcnt64_blsr_succ ‹_›
  omega

/-- **Main Bitboard Inner-Loop Strength-Reduction Theorem**:
    For ANY state type `α`, ANY (even non-commutative, non-associative) loop body
    `f : α → Nat → α`, ANY initial accumulator `init : α`, and ANY 64-bit bitboard `x`,
    the `tzcnt` + `blsr` loop produces the EXACT same final state as the 64-iteration
    bit-scan loop. -/
theorem blsrTzcntFold_eq_naiveBitboardFold {α : Type} (f : α → Nat → α)
    (init : α) (x : BitVec 64) :
    blsrTzcntFold f init x = naiveBitboardFold f init x := by
  rw [blsrTzcntFold_eq_foldl, naiveBitboardFold_eq_foldl]

/-- Exact iteration-count reduction: `blsrTzcntFold` runs in `popcnt64 bb` steps (≤ 64). -/
theorem blsrTzcntSteps_eq_popcnt64 (bb : BitVec 64) :
    blsrTzcntSteps bb = popcnt64 bb := by
  unfold blsrTzcntSteps
  split
  · rename_i h0; subst h0; exact popcnt64_zero.symm
  · rename_i hne
    have ih := blsrTzcntSteps_eq_popcnt64 (blsr64 bb)
    have hstep := popcnt64_blsr_succ hne
    omega
termination_by popcnt64 bb
decreasing_by
  have := popcnt64_blsr_succ ‹_›
  omega

/-! ### 3.3 Highest-Set-Bit `lzcnt` Strength Reduction -/

/-- Naive descending MSB scan from bit `hi` down across `n` bits. -/
def naiveMsbScanRange (x : BitVec 64) (hi : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if x.getLsbD hi then some hi else naiveMsbScanRange x (hi - 1) n

/-- Naive 64-bit highest-set-bit scan (`63` down to `0`). -/
def naiveMsbScan64 (x : BitVec 64) : Option Nat :=
  naiveMsbScanRange x 63 64

/-- Strength-reduced `lzcnt` highest-set-bit query (guarded by `x == 0#64`). -/
def lzcntMsb64 (x : BitVec 64) : Option Nat :=
  if x == 0#64 then none else some (63 - lzcnt64 x)

theorem naiveMsbScanRange_eq_lzcnt (x : BitVec 64) (hi n : Nat) (hle : n ≤ hi + 1) :
    naiveMsbScanRange x hi n =
      if lzcntRange x hi n = n then none else some (hi - lzcntRange x hi n) := by
  induction n generalizing hi with
  | zero => simp [naiveMsbScanRange, lzcntRange]
  | succ n ih =>
    simp only [naiveMsbScanRange, lzcntRange]
    by_cases hb : x.getLsbD hi = true
    · simp [hb]
    · simp only [hb]
      rw [ih (hi - 1) (by omega)]
      by_cases hfull : lzcntRange x (hi - 1) n = n
      · simp [hfull, Nat.add_comm]
      · have h1 : 1 + lzcntRange x (hi - 1) n ≠ n + 1 := by omega
        have hsub : hi - 1 - lzcntRange x (hi - 1) n = hi - (1 + lzcntRange x (hi - 1) n) := by omega
        simp [hfull, h1, hsub]

/-- **Main `lzcnt` MSB Strength-Reduction Theorem**:
    Guarded `63 - lzcnt64 x` is exact for all `x : BitVec 64`. -/
theorem msbScan64_eq_lzcnt64 (x : BitVec 64) :
    naiveMsbScan64 x = lzcntMsb64 x := by
  unfold naiveMsbScan64 lzcntMsb64
  rw [naiveMsbScanRange_eq_lzcnt x 63 64 (by omega)]
  by_cases hx : x = 0#64
  · subst hx
    have h0 : lzcntRange 0#64 63 64 = 64 := lzcnt64_zero
    simp [h0]
  · have hlt : lzcnt64 x < 64 := lzcnt64_lt_64 hx
    have hne : lzcntRange x 63 64 ≠ 64 := by unfold lzcnt64 at hlt; omega
    have hbeq : (x == 0#64) = false := beq_false_of_ne hx
    simp [hne, hbeq, lzcnt64]

/-! ### 3.4 Multi-Word Bitset Array Scan (SAT Clause / Dense BitSet) -/

/-- Naive multi-word bitset fold: scans every 64-bit word `w` with global bit index `64 * w + sq`. -/
def naiveMultiWordFoldGo {α : Type} (f : α → Nat → α) (wordIdx : Nat) (acc : α) :
    List (BitVec 64) → α
  | [] => acc
  | w :: ws =>
    let acc' := naiveBitboardFold (fun a sq => f a (64 * wordIdx + sq)) acc w
    naiveMultiWordFoldGo f (wordIdx + 1) acc' ws

/-- Strength-reduced multi-word bitset fold using `tzcnt` + `blsr` per word. -/
def blsrMultiWordFoldGo {α : Type} (f : α → Nat → α) (wordIdx : Nat) (acc : α) :
    List (BitVec 64) → α
  | [] => acc
  | w :: ws =>
    let acc' := blsrTzcntFold (fun a sq => f a (64 * wordIdx + sq)) acc w
    blsrMultiWordFoldGo f (wordIdx + 1) acc' ws

theorem multiWordBlsrFold_eq_naiveMultiWordFold {α : Type} (f : α → Nat → α)
    (init : α) (words : List (BitVec 64)) :
    blsrMultiWordFoldGo f 0 init words = naiveMultiWordFoldGo f 0 init words := by
  suffices h : ∀ (idx : Nat) (acc : α) (ws : List (BitVec 64)),
      blsrMultiWordFoldGo f idx acc ws = naiveMultiWordFoldGo f idx acc ws from
    h 0 init words
  intro idx acc ws
  induction ws generalizing idx acc with
  | nil => rfl
  | cons w ws ih =>
    simp only [blsrMultiWordFoldGo, naiveMultiWordFoldGo]
    rw [blsrTzcntFold_eq_naiveBitboardFold]
    exact ih (idx + 1) _

/-! ### 3.5 Guarded Mini-IR Compiler Strength-Reduction Pass -/

/-- Side-condition certificate checked by the ZedPL loop strength-reduction pass. -/
structure StrengthReduceGuard where
  widthIs64 : Bool
  nonZeroGuarded : Bool
  ascendingOrder : Bool
  deriving DecidableEq, Repr

/-- Small typed IR representing bitboard / bitset inner loops before and after lowering. -/
inductive BitLoopIR where
  | naivePopcnt
  | swarPopcnt
  | naiveBitScan (step : Nat → Nat → Nat) (init : Nat)
  | blsrTzcntLoop (step : Nat → Nat → Nat) (init : Nat)
  | naiveMsb
  | lzcntMsb
  | naiveSingleBit
  | blsrSingleBit

/-- Denotational semantics of `BitLoopIR` on a 64-bit bitboard input `x : BitVec 64`. -/
def evalBitLoopIR (x : BitVec 64) : BitLoopIR → Nat
  | .naivePopcnt => naivePopcntLoop x
  | .swarPopcnt => swarPopcnt64 x
  | .naiveBitScan step init => naiveBitboardFold step init x
  | .blsrTzcntLoop step init => blsrTzcntFold step init x
  | .naiveMsb => (naiveMsbScan64 x).getD 64
  | .lzcntMsb => (lzcntMsb64 x).getD 64
  | .naiveSingleBit => if naivePopcntLoop x == 1 then 1 else 0
  | .blsrSingleBit => if (x != 0#64) && (blsr64 x == 0#64) then 1 else 0

/-- Compiler strength-reduction pass, fail-closed unless all required guards hold. -/
def strengthReducePass (g : StrengthReduceGuard) (ir : BitLoopIR) : BitLoopIR :=
  if g.widthIs64 && g.nonZeroGuarded && g.ascendingOrder then
    match ir with
    | .naivePopcnt => .swarPopcnt
    | .naiveBitScan step init => .blsrTzcntLoop step init
    | .naiveMsb => .lzcntMsb
    | .naiveSingleBit => .blsrSingleBit
    | other => other
  else
    ir

/-- **End-to-End Compiler Pass Soundness Theorem**:
    `strengthReducePass` preserves exact semantics for every IR program, guard
    configuration, and 64-bit bitboard input `x`. -/
theorem strengthReducePass_sound (g : StrengthReduceGuard) (ir : BitLoopIR) (x : BitVec 64) :
    evalBitLoopIR x (strengthReducePass g ir) = evalBitLoopIR x ir := by
  unfold strengthReducePass
  split
  · cases ir with
    | naivePopcnt =>
      simp only [evalBitLoopIR, swarPopcnt64_eq_popcnt64, naivePopcntLoop_eq_popcnt64]
    | swarPopcnt => rfl
    | naiveBitScan step init =>
      simp only [evalBitLoopIR, blsrTzcntFold_eq_naiveBitboardFold]
    | blsrTzcntLoop step init => rfl
    | naiveMsb =>
      simp only [evalBitLoopIR, msbScan64_eq_lzcnt64]
    | lzcntMsb => rfl
    | naiveSingleBit =>
      simp only [evalBitLoopIR, naivePopcntLoop_eq_popcnt64]
      by_cases h1 : popcnt64 x = 1
      · have ⟨hx, hblsr⟩ := (single_bit_iff_nonzero_and_blsr_zero x).mp h1
        have hne : (x != 0#64) = true := bne_iff_ne.mpr hx
        have hbz : (blsr64 x == 0#64) = true := beq_iff_eq.mpr hblsr
        simp [h1, hne, hbz]
      · have hnot : ¬ (x ≠ 0#64 ∧ blsr64 x = 0#64) :=
          fun hc => h1 ((single_bit_iff_nonzero_and_blsr_zero x).mpr hc)
        have hbeq1 : (popcnt64 x == 1) = false := beq_false_of_ne h1
        have hcond : ((x != 0#64) && (blsr64 x == 0#64)) = false := by
          cases hne : (x != 0#64) with
          | false => rfl
          | true =>
            cases hbz : (blsr64 x == 0#64) with
            | false => rfl
            | true =>
              exfalso
              exact hnot ⟨bne_iff_ne.mp hne, beq_iff_eq.mp hbz⟩
        simp [hbeq1, hcond]
    | blsrSingleBit => rfl
  · rfl

/-! ============================================================================
    Part 4: Fail-Closed Negative Controls & Boundary Counterexamples
    ============================================================================ -/

/-- Negative Control 1: Without the `x ≠ 0#64` guard, `blsr64 0#64 = 0#64` does NOT
    decrement `popcnt64` (would cause non-termination or underflow). -/
theorem neg_blsr_zero_breaks_popcnt_step :
    blsr64 0#64 = 0#64 ∧ popcnt64 0#64 ≠ popcnt64 (blsr64 0#64) + 1 := by
  decide

/-- Negative Control 2: Without the `x ≠ 0#64` guard, `tzcnt64 0#64 = 64` is an
    out-of-bounds index for a 64-square chess board or 64-bit word. -/
theorem neg_tzcnt_zero_oob_index :
    tzcnt64 0#64 = 64 ∧ ¬ (tzcnt64 0#64 < 64) := by
  decide

/-- Negative Control 3: Without the `x ≠ 0#64` guard, `63 - lzcnt64 0#64` underflows
    to `0` in `Nat` and falsely aliases bit `0` even though bit `0` is clear. -/
theorem neg_lzcnt_zero_sub_underflow_aliases_bit0 :
    63 - lzcnt64 0#64 = 0 ∧ (0#64 : BitVec 64).getLsbD 0 = false := by
  decide

/-- Negative Control 4: Testing `(x & (x - 1)) == 0` WITHOUT the `x ≠ 0` guard is
    UNSOUND for single-bit / power-of-two detection (`0#64` is a false positive). -/
theorem neg_single_bit_without_nonzero_guard_unsound :
    blsr64 0#64 = 0#64 ∧ popcnt64 0#64 ≠ 1 := by
  decide

/-- Unsound SWAR variant that omits the Stage-3 `& 0x0F0F0F0F0F0F0F0F#64` mask. -/
def brokenSwarNoByteMask (x : BitVec 64) : Nat :=
  let x1 := swarStage1 x
  let x2 := swarStage2 x1
  let x3_unmasked := x2 + (x2 >>> 4)
  ((x3_unmasked * 0x0101010101010101#64) >>> 56).toNat

/-- Negative Control 5: Omitting the Stage-3 `0x0F0F0F0F0F0F0F0F` byte mask causes
    inter-nibble bleed into the horizontal multiplier on `0xFFFFFFFFFFFFFFFF#64`. -/
theorem neg_swar_missing_byte_mask_unsound :
    brokenSwarNoByteMask 0xFFFFFFFFFFFFFFFF#64 ≠ popcnt64 0xFFFFFFFFFFFFFFFF#64 := by
  decide

/-- Unsound descending `lzcnt` bitboard fold (visits bits from 63 down to 0). -/
def descendingBitboardFold {α : Type} (f : α → Nat → α) (acc : α) (bb : BitVec 64) : α :=
  if bb = 0#64 then acc
  else
    let msb := 63 - lzcnt64 bb
    let bb' := bb &&& ~~~(1#64 <<< msb)
    descendingBitboardFold f (f acc msb) bb'
termination_by popcnt64 bb
decreasing_by
  have hlt := lzcnt64_lt_64 ‹_›
  have ht := lzcnt64_getLsbD_true ‹_›
  have hspec : ∀ i, 0 ≤ i → i < 0 + 64 →
      (bb &&& ~~~(1#64 <<< (63 - lzcnt64 bb))).getLsbD i =
        if i == (63 - lzcnt64 bb) then false else bb.getLsbD i := by
    intro i _ hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and,
        BitVec.getLsbD_shiftLeft]
    by_cases heq : i = 63 - lzcnt64 bb
    · subst heq
      simp; omega
    · have hne : (i == 63 - lzcnt64 bb) = false := beq_false_of_ne heq
      by_cases hlti : i < 63 - lzcnt64 bb
      · simp [hne, hlti]
      · have hpos : i - (63 - lzcnt64 bb) ≠ 0 := by omega
        have h1f : (1#64 : BitVec 64).getLsbD (i - (63 - lzcnt64 bb)) = false := by
          cases hsub : i - (63 - lzcnt64 bb) with
          | zero => exact absurd hsub hpos
          | succ m => simp
        simp [hne, hlti, h1f]
  have hdec := popcntRange_clear_bit (k := 63 - lzcnt64 bb) (Nat.zero_le _) (by omega) ht hspec
  unfold popcnt64 at *
  omega

/-- Negative Control 6: Lowering an ascending `0..63` bitboard loop to a descending
    `lzcnt` loop is UNSOUND for non-commutative fold bodies (witnessed on `x = 3#64`). -/
theorem neg_descending_lzcnt_fold_unsound_for_noncomm :
    let step : Nat → Nat → Nat := fun acc sq => acc * 10 + sq
    descendingBitboardFold step 0 3#64 ≠ naiveBitboardFold step 0 3#64 := by
  intro step
  have hnaive : naiveBitboardFold step 0 3#64 = 1 := by decide
  have hlz3 : 63 - lzcnt64 3#64 = 1 := by decide
  have hclr3 : (3#64 : BitVec 64) &&& ~~~(1#64 <<< 1) = 1#64 := by decide
  have hlz1 : 63 - lzcnt64 1#64 = 0 := by decide
  have hclr1 : (1#64 : BitVec 64) &&& ~~~(1#64 <<< 0) = 0#64 := by decide
  have hdesc : descendingBitboardFold step 0 3#64 = 10 := by
    rw [descendingBitboardFold]
    have h3ne : (3#64 : BitVec 64) ≠ 0#64 := by decide
    simp only [h3ne, ite_false, hlz3, hclr3]
    rw [descendingBitboardFold]
    have h1ne : (1#64 : BitVec 64) ≠ 0#64 := by decide
    simp only [h1ne, ite_false, hlz1, hclr1]
    rw [descendingBitboardFold]
    simp [step]
  rw [hdesc, hnaive]
  decide

/-- Negative Control 7: Truncating a 64-bit bitboard to 32 bits before `popcnt`
    silently drops upper-half pieces (witnessed on `1#64 <<< 32`). -/
theorem neg_u32_truncation_loses_upper_bitboard :
    let x : BitVec 64 := 1#64 <<< 32
    let trunc32 : BitVec 64 := x &&& 0x00000000FFFFFFFF#64
    popcnt64 trunc32 ≠ popcnt64 x := by
  decide

/-! ============================================================================
    Part 5: Kernel Axiom Footprint Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.SwarBitboardPopcntSound.popcnt64_eq_setBits64_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.popcnt64_eq_setBits64_length

/--
info: 'ZedVerify.SwarBitboardPopcntSound.blsr64_getLsbD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.blsr64_getLsbD

/--
info: 'ZedVerify.SwarBitboardPopcntSound.blsi64_getLsbD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.blsi64_getLsbD

/--
info: 'ZedVerify.SwarBitboardPopcntSound.popcnt64_blsr_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.popcnt64_blsr_succ

/--
info: 'ZedVerify.SwarBitboardPopcntSound.setBits64_blsr_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.setBits64_blsr_cons

/--
info: 'ZedVerify.SwarBitboardPopcntSound.single_bit_iff_nonzero_and_blsr_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.single_bit_iff_nonzero_and_blsr_zero

/--
info: 'ZedVerify.SwarBitboardPopcntSound.single_bit_tzcnt_add_lzcnt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.single_bit_tzcnt_add_lzcnt

/--
info: 'ZedVerify.SwarBitboardPopcntSound.swarPopcnt64_eq_popcnt64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.swarPopcnt64_eq_popcnt64

/--
info: 'ZedVerify.SwarBitboardPopcntSound.popcnt_three_way_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.popcnt_three_way_equiv

/--
info: 'ZedVerify.SwarBitboardPopcntSound.blsrTzcntFold_eq_naiveBitboardFold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.blsrTzcntFold_eq_naiveBitboardFold

/--
info: 'ZedVerify.SwarBitboardPopcntSound.blsrTzcntSteps_eq_popcnt64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.blsrTzcntSteps_eq_popcnt64

/--
info: 'ZedVerify.SwarBitboardPopcntSound.msbScan64_eq_lzcnt64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.msbScan64_eq_lzcnt64

/--
info: 'ZedVerify.SwarBitboardPopcntSound.multiWordBlsrFold_eq_naiveMultiWordFold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.multiWordBlsrFold_eq_naiveMultiWordFold

/--
info: 'ZedVerify.SwarBitboardPopcntSound.strengthReducePass_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.strengthReducePass_sound

/--
info: 'ZedVerify.SwarBitboardPopcntSound.neg_blsr_zero_breaks_popcnt_step' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.neg_blsr_zero_breaks_popcnt_step

/--
info: 'ZedVerify.SwarBitboardPopcntSound.neg_tzcnt_zero_oob_index' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.neg_tzcnt_zero_oob_index

/--
info: 'ZedVerify.SwarBitboardPopcntSound.neg_lzcnt_zero_sub_underflow_aliases_bit0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.neg_lzcnt_zero_sub_underflow_aliases_bit0

/--
info: 'ZedVerify.SwarBitboardPopcntSound.neg_single_bit_without_nonzero_guard_unsound' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.neg_single_bit_without_nonzero_guard_unsound

/--
info: 'ZedVerify.SwarBitboardPopcntSound.neg_swar_missing_byte_mask_unsound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.neg_swar_missing_byte_mask_unsound

/--
info: 'ZedVerify.SwarBitboardPopcntSound.neg_descending_lzcnt_fold_unsound_for_noncomm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.neg_descending_lzcnt_fold_unsound_for_noncomm

/--
info: 'ZedVerify.SwarBitboardPopcntSound.neg_u32_truncation_loses_upper_bitboard' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarBitboardPopcntSound.neg_u32_truncation_loses_upper_bitboard

end ZedVerify.SwarBitboardPopcntSound
