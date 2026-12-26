/-
  Zero-Trust Lean 4 Formal Soundness Proof (`w91_lean_15_hdl_cdc_fifo`):
  Single-Bit Hamming-Distance Safety of Gray-Code Asynchronous FIFO Pointers
  Across Clock-Domain Crossings in OpenXC7 Kintex-7 RTL

  Repository: ZedPL/zedc
  Module: verify/lean/w91/OpenXc7GrayCodeCdcFifoSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) proving:

    Part 1 — Bitwise & Hamming-Distance Foundation (Parametric over Width `n : Nat`)
      - Bit extraction `bitAt`, `n`-bit Hamming distance `hammingDist`, and exact
        algebraic properties (zero iff equal mod `2^n`, symmetry, single-bit witness)
      - Exact bit-level characterization of binary increment `(x + 1)` via trailing
        one-bit count `trailingOnes`

    Part 2 — Reflected Binary Gray Code Bijection & Universal Hamming-1 Theorem
      - `grayEncode x = x ^^^ (x >>> 1)` and constructive inverse `grayDecode n g`
      - Universal round-trip proofs:
          `grayDecode n (grayEncode x) = x` and `grayEncode (grayDecode n g) = g`
        for all widths `n` and all `x, g < 2^n`, plus injectivity
      - Universal Single-Bit Hamming-Distance Theorem (both non-wrap and power-of-2
        wrap-around `(2^n - 1) -> 0`):
          `∀ n ≥ 1, ∀ x < 2^n, hammingDist n (grayEncode x) (grayEncode ((x + 1) % 2^n)) = 1`

    Part 3 — OpenXC7 Kintex-7 CDC Metastability & Bus-Skew Model
      - Bitwise metastability resolution relation `cdcSamplePossible n oldBus newBus sampled`
        modeling independent resolution of transitioning bits at an `FDCE` (`ASYNC_REG`)
        synchronizer aperture while stable bits remain undisturbed
      - Fundamental CDC Safety Theorem:
          `hammingDist n oldBus newBus ≤ 1 → cdcSamplePossible n oldBus newBus sampled →
           sampled = oldBus ∨ sampled = newBus`
      - Corollary: Any Gray-code single-step CDC crossing (including wrap-around) never
        produces a phantom/corrupt pointer value
      - OpenXC7 Kintex-7 `set_max_delay -datapath_only` skew contract: when bus skew
        `maxDelayPs < srcPeriodPs`, at most one source-clock pointer increment spans
        the sampling aperture, guaranteeing exact old-or-new pointer capture

    Part 4 — Cummings Asynchronous FIFO Gray-Domain Flag Equivalence & Trace Safety
      - Exact Cummings Gray-domain Empty (`rg == wq2_g`) and Full
        (`wg == (rq2_g ^^^ (3 <<< (aw - 1)))`, top-2-MSB inversion) equivalences
        proved universally for all address widths `aw ≥ 1` (FIFO depth `2^aw`,
        pointer width `aw + 1`)
      - Asynchronous dual-clock FIFO state machine (`AsyncFifoState`, `AsyncFifoStep`)
        with write push, read pop, and 2-FF `FDCE` synchronizer CDC transfers under
        arbitrary metastability resolution
      - Inductive well-formedness invariant `AsyncFifoWF` proving:
          * Conservative Full: true full (`wcount - rcount = 2^aw`) implies `isFullGray = true`
            (zero write overflow)
          * Conservative Empty: true empty (`wcount = rcount`) implies `isEmptyGray = true`
            (zero read underflow)
          * Universal preservation across arbitrary asynchronous interleaving traces

    Part 5 — Concrete Executable Witnesses (`decide` / `rfl`)
      - Exhaustive decidable verification for OpenXC7 Kintex-7 FIFO widths (`pw = 4, 5, 6`)
      - Multi-cycle asynchronous FIFO trace with metastability hits, full stall,
        drain, and wrap-around verified by `rfl` / `decide`

    Part 6 — Explicit Fail-Closed Negative Controls (Precondition Necessity)
      - Counterexample 1: Raw binary pointers (`7 -> 8`, Hamming distance 4) allow
        corrupt phantom CDC sample `15` (neither `7` nor `8`)
      - Counterexample 2: Non-power-of-two depth (mod 6 wrap `5 -> 0`) breaks Gray
        Hamming-1 (distance 3) and allows corrupt CDC sample `5`
      - Counterexample 3: Checking only 1 MSB inverted instead of Cummings' top-2-MSB
        inversion misses full state (`rbin = 0, wbin = 8`) and causes write overflow
      - Counterexample 4: Violating `set_max_delay` bus skew (2-step jump `0 -> 2`,
        Hamming distance 2) allows corrupt sample `grayEncode 3` jumping ahead of `2`
      - Counterexample 5: Bypassing `isFullGray` guard on write overflows capacity

    Part 7 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/w91/OpenXc7GrayCodeCdcFifoSound.lean
-/

namespace ZedVerify.OpenXc7GrayCodeCdcFifoSound

/-! ============================================================================
    Part 1: Bitwise & Hamming-Distance Foundation
    ============================================================================ -/

/-- Extract bit `k` (0-indexed from LSB) of natural number `x`. -/
def bitAt (x k : Nat) : Bool := x.testBit k

/-- `n`-bit Hamming distance between the low `n` bits of `a` and `b`. -/
def hammingDist : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => hammingDist n a b + if bitAt a n != bitAt b n then 1 else 0

theorem hammingDist_zero_left (a b : Nat) : hammingDist 0 a b = 0 := rfl

theorem hammingDist_succ (n a b : Nat) :
    hammingDist (n + 1) a b = hammingDist n a b + if bitAt a n != bitAt b n then 1 else 0 := rfl

theorem hammingDist_self (n a : Nat) : hammingDist n a a = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [hammingDist, ih]

theorem hammingDist_comm (n a b : Nat) : hammingDist n a b = hammingDist n b a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hammingDist, ih]
    cases bitAt a n <;> cases bitAt b n <;> rfl

/-- If all bits `< n` of `a` and `b` agree, their `n`-bit Hamming distance is 0. -/
theorem hammingDist_eq_zero_of_forall (n a b : Nat)
    (h : ∀ k, k < n → bitAt a k = bitAt b k) : hammingDist n a b = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : ∀ k, k < n → bitAt a k = bitAt b k := fun k hk => h k (Nat.lt_succ_of_lt hk)
    have hn : bitAt a n = bitAt b n := h n (Nat.lt_succ_self n)
    simp [hammingDist, ih hlt, hn]

/-- If `hammingDist n a b = 0`, then every bit `< n` of `a` and `b` agrees. -/
theorem forall_bitAt_eq_of_hammingDist_zero (n a b : Nat)
    (h : hammingDist n a b = 0) : ∀ k, k < n → bitAt a k = bitAt b k := by
  induction n with
  | zero =>
    intro k hk
    exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    simp only [hammingDist] at h
    have h1 : hammingDist n a b = 0 := by omega
    have h2 : (if bitAt a n != bitAt b n then 1 else 0) = 0 := by omega
    intro k hk
    by_cases hkn : k < n
    · exact ih h1 k hkn
    · have hkeq : k = n := by omega
      subst hkeq
      cases ha : bitAt a k <;> cases hb : bitAt b k <;> simp [ha, hb] at h2 ⊢

/-- If `a` and `b` agree on all bits `< n` except at a single index `j < n` where
    they differ, then `hammingDist n a b = 1`. -/
theorem hammingDist_eq_one_of_unique_diff (n a b j : Nat)
    (hj : j < n)
    (hdiff : bitAt a j ≠ bitAt b j)
    (hother : ∀ k, k < n → k ≠ j → bitAt a k = bitAt b k) :
    hammingDist n a b = 1 := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    simp only [hammingDist]
    by_cases hjn : j = n
    · subst hjn
      have h0 : hammingDist j a b = 0 :=
        hammingDist_eq_zero_of_forall j a b (fun k hk => hother k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk))
      have hbne : (bitAt a j != bitAt b j) = true := by
        cases ha : bitAt a j <;> cases hb : bitAt b j <;> simp_all
      simp [h0, hbne]
    · have hjlt : j < n := by omega
      have hrec : hammingDist n a b = 1 :=
        ih hjlt (fun k hk hkj => hother k (Nat.lt_succ_of_lt hk) hkj)
      have heqn : bitAt a n = bitAt b n :=
        hother n (Nat.lt_succ_self n) (Ne.symm hjn)
      simp [hrec, heqn]

/-- If `hammingDist n a b ≤ 1`, there is at most one bit position `< n` where
    `a` and `b` differ. -/
theorem hammingDist_le_one_unique_diff (n a b : Nat)
    (h : hammingDist n a b ≤ 1) :
    ∀ k₁ k₂, k₁ < n → k₂ < n → bitAt a k₁ ≠ bitAt b k₁ → bitAt a k₂ ≠ bitAt b k₂ → k₁ = k₂ := by
  induction n with
  | zero =>
    intro k₁ _ hk₁
    exact absurd hk₁ (Nat.not_lt_zero k₁)
  | succ n ih =>
    simp only [hammingDist] at h
    intro k₁ k₂ hk₁ hk₂ hd₁ hd₂
    by_cases h1n : k₁ = n
    · subst h1n
      have hbne : (bitAt a k₁ != bitAt b k₁) = true := by
        cases ha : bitAt a k₁ <;> cases hb : bitAt b k₁ <;> simp_all
      simp only [hbne, ↓reduceIte] at h
      have h0 : hammingDist k₁ a b = 0 := by omega
      by_cases h2n : k₂ = k₁
      · exact h2n.symm
      · have hk2lt : k₂ < k₁ := by omega
        exact absurd (forall_bitAt_eq_of_hammingDist_zero k₁ a b h0 k₂ hk2lt) hd₂
    · have hk1lt : k₁ < n := by omega
      by_cases h2n : k₂ = n
      · subst h2n
        have hbne : (bitAt a k₂ != bitAt b k₂) = true := by
          cases ha : bitAt a k₂ <;> cases hb : bitAt b k₂ <;> simp_all
        simp only [hbne, ↓reduceIte] at h
        have h0 : hammingDist k₂ a b = 0 := by omega
        exact absurd (forall_bitAt_eq_of_hammingDist_zero k₂ a b h0 k₁ hk1lt) hd₁
      · have hk2lt : k₂ < n := by omega
        have hle : hammingDist n a b ≤ 1 := by omega
        exact ih hle k₁ k₂ hk1lt hk2lt hd₁ hd₂

/-- Constructive search for a differing bit below `n` when `hammingDist n a b > 0`. -/
theorem exists_diff_bit_of_hammingDist_pos (n a b : Nat)
    (h : 0 < hammingDist n a b) : ∃ j, j < n ∧ bitAt a j ≠ bitAt b j := by
  induction n with
  | zero =>
    simp [hammingDist] at h
  | succ n ih =>
    simp only [hammingDist] at h
    by_cases hne : bitAt a n ≠ bitAt b n
    · exact ⟨n, Nat.lt_succ_self n, hne⟩
    · have heq : bitAt a n = bitAt b n := by
        cases ha : bitAt a n <;> cases hb : bitAt b n <;> simp_all
      simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      rcases ih h with ⟨j, hjlt, hjne⟩
      exact ⟨j, Nat.lt_succ_of_lt hjlt, hjne⟩

/-- Extensionality for numbers `< 2^n` via `bitAt`. -/
theorem eq_of_forall_bitAt_eq_lt_pow2 (n a b : Nat)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ k, k < n → bitAt a k = bitAt b k) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hkn : k < n
  · exact h k hkn
  · have ha0 : a.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have hb0 : b.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [ha0, hb0]

theorem bitAt_ge_of_lt_pow2 {n x k : Nat} (hx : x < 2 ^ n) (hk : n ≤ k) :
    bitAt x k = false := by
  unfold bitAt
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))

/-- Adding `2^m` to `a < 2^m` sets bit `m` to `true` and leaves all other bits unchanged. -/
theorem bitAt_add_two_pow_of_lt {a m k : Nat} (ha : a < 2 ^ m) :
    bitAt (a + 2 ^ m) k = if k = m then true else bitAt a k := by
  unfold bitAt
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  by_cases hkm : k = m
  · subst hkm
    have hdiv : (a + 2 ^ k) / 2 ^ k = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha]
    simp [hdiv]
  · simp only [hkm, ↓reduceIte]
    by_cases hklt : k < m
    · have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
        rw [← Nat.pow_add]
        have : m - k + k = m := by omega
        rw [this]
      have hdiv : (a + 2 ^ m) / 2 ^ k = a / 2 ^ k + 2 ^ (m - k) := by
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      have heven : 2 ^ (m - k) % 2 = 0 := by
        have h1 : m - k = (m - k - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]
        omega
      rw [hdiv]
      have hmod : (a / 2 ^ k + 2 ^ (m - k)) % 2 = (a / 2 ^ k) % 2 := by omega
      simp [hmod]
    · have hkgt : m + 1 ≤ k := by omega
      have hlt1 : a + 2 ^ m < 2 ^ k := by
        have h2 : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hkgt
        have h3 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
        omega
      have hlt2 : a < 2 ^ k := by omega
      rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

/-- Count of trailing 1-bits of `x` (equivalently, index of lowest 0-bit of `x`). -/
def trailingOnes (x : Nat) : Nat :=
  if _h : x % 2 = 1 then 1 + trailingOnes (x / 2) else 0
termination_by x
decreasing_by omega

theorem trailingOnes_bit_lt (x : Nat) :
    ∀ k, k < trailingOnes x → bitAt x k = true := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro k hk
    unfold trailingOnes at hk
    by_cases hodd : x % 2 = 1
    · simp only [hodd, ↓reduceDIte] at hk
      cases k with
      | zero =>
        unfold bitAt
        simp [Nat.testBit_zero, hodd]
      | succ k' =>
        have hlt : x / 2 < x := by omega
        have hk' : k' < trailingOnes (x / 2) := by omega
        have hrec := ih (x / 2) hlt k' hk'
        unfold bitAt at hrec ⊢
        rw [Nat.testBit_succ]
        exact hrec
    · simp only [hodd, ↓reduceDIte] at hk
      exact absurd hk (Nat.not_lt_zero k)

theorem trailingOnes_bit_self (x : Nat) :
    bitAt x (trailingOnes x) = false := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    unfold trailingOnes
    by_cases hodd : x % 2 = 1
    · simp only [hodd, ↓reduceDIte]
      have hlt : x / 2 < x := by omega
      have hrec := ih (x / 2) hlt
      unfold bitAt at hrec ⊢
      rw [Nat.add_comm 1, Nat.testBit_succ]
      exact hrec
    · simp only [hodd, ↓reduceDIte]
      unfold bitAt
      have heven : x % 2 = 0 := by omega
      simp [Nat.testBit_zero, heven]

/-- Exact bit-level behavior of `x + 1` relative to `x` and `t = trailingOnes x`. -/
theorem bitAt_succ_lt (x : Nat) :
    ∀ k, k < trailingOnes x → bitAt (x + 1) k = false := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro k hk
    unfold trailingOnes at hk
    by_cases hodd : x % 2 = 1
    · simp only [hodd, ↓reduceDIte] at hk
      cases k with
      | zero =>
        unfold bitAt
        have heven : (x + 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, heven]
      | succ k' =>
        have hlt : x / 2 < x := by omega
        have hk' : k' < trailingOnes (x / 2) := by omega
        have hdiv : (x + 1) / 2 = x / 2 + 1 := by omega
        have hrec := ih (x / 2) hlt k' hk'
        unfold bitAt at hrec ⊢
        rw [Nat.testBit_succ, hdiv]
        exact hrec
    · simp only [hodd, ↓reduceDIte] at hk
      exact absurd hk (Nat.not_lt_zero k)

theorem bitAt_succ_self (x : Nat) :
    bitAt (x + 1) (trailingOnes x) = true := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    unfold trailingOnes
    by_cases hodd : x % 2 = 1
    · simp only [hodd, ↓reduceDIte]
      have hlt : x / 2 < x := by omega
      have hdiv : (x + 1) / 2 = x / 2 + 1 := by omega
      have hrec := ih (x / 2) hlt
      unfold bitAt at hrec ⊢
      rw [Nat.add_comm 1, Nat.testBit_succ, hdiv]
      exact hrec
    · simp only [hodd, ↓reduceDIte]
      unfold bitAt
      have hodd1 : (x + 1) % 2 = 1 := by omega
      simp [Nat.testBit_zero, hodd1]

theorem bitAt_succ_gt (x : Nat) :
    ∀ k, trailingOnes x < k → bitAt (x + 1) k = bitAt x k := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro k hk
    unfold trailingOnes at hk
    by_cases hodd : x % 2 = 1
    · simp only [hodd, ↓reduceDIte] at hk
      cases k with
      | zero => omega
      | succ k' =>
        have hlt : x / 2 < x := by omega
        have hk' : trailingOnes (x / 2) < k' := by omega
        have hdiv : (x + 1) / 2 = x / 2 + 1 := by omega
        have hrec := ih (x / 2) hlt k' hk'
        unfold bitAt at hrec ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        exact hrec
    · simp only [hodd, ↓reduceDIte] at hk
      cases k with
      | zero => omega
      | succ k' =>
        have hdiv : (x + 1) / 2 = x / 2 := by omega
        unfold bitAt
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]

theorem trailingOnes_lt_of_succ_lt_pow2 {n x : Nat} (h : x + 1 < 2 ^ n) :
    trailingOnes x < n := by
  cases Nat.lt_or_ge (trailingOnes x) n with
  | inl hlt => exact hlt
  | inr hle =>
    have h1 : bitAt (x + 1) (trailingOnes x) = true := bitAt_succ_self x
    have h2 : bitAt (x + 1) (trailingOnes x) = false := bitAt_ge_of_lt_pow2 h hle
    rw [h1] at h2
    exact Bool.noConfusion h2

/-! ============================================================================
    Part 2: Reflected Binary Gray Code Bijection & Universal Hamming-1 Theorem
    ============================================================================ -/

/-- Standard reflected binary Gray code encoder: `G(x) = x ⊕ (x >> 1)`. -/
def grayEncode (x : Nat) : Nat := x ^^^ (x >>> 1)

/-- Bitwise formula for `grayEncode`: bit `k` is `bitAt x k ⊕ bitAt x (k + 1)`. -/
theorem bitAt_grayEncode (x k : Nat) :
    bitAt (grayEncode x) k = xor (bitAt x k) (bitAt x (k + 1)) := by
  unfold bitAt grayEncode
  rw [Nat.testBit_xor, Nat.testBit_shiftRight]
  have h1 : 1 + k = k + 1 := Nat.add_comm 1 k
  rw [h1]

/-- `grayEncode` preserves the `n`-bit range `< 2^n`. -/
theorem grayEncode_lt_pow2 {n x : Nat} (hx : x < 2 ^ n) : grayEncode x < 2 ^ n := by
  unfold grayEncode
  have hshr : x >>> 1 < 2 ^ n := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  exact Nat.xor_lt_two_pow hx hshr

/-- Structurally recursive suffix-XOR fold from bit `k` up to `k + fuel - 1`
    (reduces directly inside `decide` / `rfl` without well-founded wrappers). -/
def grayDecodeBitAux (g : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k => xor (bitAt g k) (grayDecodeBitAux g fuel (k + 1))

/-- Constructive `n`-bit Gray code decoder bit `k` (suffix-XOR of bits `k .. n - 1`). -/
def grayDecodeBit (n g k : Nat) : Bool := grayDecodeBitAux g (n - k) k

/-- Assemble the decoded `n`-bit binary natural number from `grayDecodeBit`. -/
def grayDecodeAux (n g : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let lo := grayDecodeAux n g k
    if grayDecodeBit n g k then lo + 2 ^ k else lo

/-- `n`-bit Gray-to-binary decoder. -/
def grayDecode (n g : Nat) : Nat := grayDecodeAux n g n

theorem grayDecodeBit_ge {n g k : Nat} (hk : n ≤ k) : grayDecodeBit n g k = false := by
  unfold grayDecodeBit
  have hsub : n - k = 0 := by omega
  rw [hsub]
  rfl

theorem grayDecodeBit_lt {n g k : Nat} (hk : k < n) :
    grayDecodeBit n g k = xor (bitAt g k) (grayDecodeBit n g (k + 1)) := by
  unfold grayDecodeBit
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  rw [hsub]
  rfl

theorem grayDecodeAux_lt_pow2 (n g m : Nat) : grayDecodeAux n g m < 2 ^ m := by
  induction m with
  | zero => simp [grayDecodeAux]
  | succ m ih =>
    simp only [grayDecodeAux]
    cases grayDecodeBit n g m <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))
    · have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      omega

theorem grayDecode_lt_pow2 (n g : Nat) : grayDecode n g < 2 ^ n :=
  grayDecodeAux_lt_pow2 n g n

theorem bitAt_grayDecodeAux (n g m k : Nat) (hk : k < m) :
    bitAt (grayDecodeAux n g m) k = grayDecodeBit n g k := by
  induction m with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [grayDecodeAux]
    have hlo := grayDecodeAux_lt_pow2 n g m
    by_cases hkm : k < m
    · cases hb : grayDecodeBit n g m <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ih hkm
      · rw [bitAt_add_two_pow_of_lt hlo]
        have hne : k ≠ m := Nat.ne_of_lt hkm
        simp only [hne, ↓reduceIte]
        exact ih hkm
    · have hkeq : k = m := by omega
      subst hkeq
      cases hb : grayDecodeBit n g k <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact bitAt_ge_of_lt_pow2 hlo (Nat.le_refl k)
      · rw [bitAt_add_two_pow_of_lt hlo]
        simp

theorem bitAt_grayDecode (n g k : Nat) (hk : k < n) :
    bitAt (grayDecode n g) k = grayDecodeBit n g k :=
  bitAt_grayDecodeAux n g n k hk

/-- Telescoping identity: `grayDecodeBit n (grayEncode x) k = bitAt x k` for `x < 2^n`. -/
theorem grayDecodeBit_grayEncode {n x : Nat} (hx : x < 2 ^ n) :
    ∀ d, d ≤ n → grayDecodeBit n (grayEncode x) (n - d) = bitAt x (n - d) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    rw [grayDecodeBit_ge (Nat.le_refl n), bitAt_ge_of_lt_pow2 hx (Nat.le_refl n)]
  | succ d ih =>
    intro hd
    have hlt : n - (d + 1) < n := by omega
    have hsucc : n - (d + 1) + 1 = n - d := by omega
    rw [grayDecodeBit_lt hlt, hsucc, ih (by omega), bitAt_grayEncode, hsucc]
    cases bitAt x (n - (d + 1)) <;> cases bitAt x (n - d) <;> rfl

/-- Universal left-inverse: `grayDecode n (grayEncode x) = x` for all `x < 2^n`. -/
theorem grayDecode_grayEncode (n x : Nat) (hx : x < 2 ^ n) :
    grayDecode n (grayEncode x) = x := by
  apply eq_of_forall_bitAt_eq_lt_pow2 n _ _ (grayDecode_lt_pow2 n _) hx
  intro k hk
  rw [bitAt_grayDecode n _ k hk]
  have heq : n - (n - k) = k := by omega
  have h := grayDecodeBit_grayEncode hx (n - k) (Nat.sub_le n k)
  rw [heq] at h
  exact h

/-- Universal right-inverse: `grayEncode (grayDecode n g) = g` for all `g < 2^n`. -/
theorem grayEncode_grayDecode (n g : Nat) (hg : g < 2 ^ n) :
    grayEncode (grayDecode n g) = g := by
  apply eq_of_forall_bitAt_eq_lt_pow2 n _ _ (grayEncode_lt_pow2 (grayDecode_lt_pow2 n g)) hg
  intro k hk
  rw [bitAt_grayEncode, bitAt_grayDecode n g k hk]
  by_cases hk1 : k + 1 < n
  · rw [bitAt_grayDecode n g (k + 1) hk1, grayDecodeBit_lt hk]
    cases bitAt g k <;> cases grayDecodeBit n g (k + 1) <;> rfl
  · have hge : n ≤ k + 1 := by omega
    rw [bitAt_ge_of_lt_pow2 (grayDecode_lt_pow2 n g) hge, grayDecodeBit_lt hk, grayDecodeBit_ge hge]
    cases bitAt g k <;> rfl

/-- Universal injectivity of `grayEncode` on `[0, 2^n)`. -/
theorem grayEncode_injective {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : grayEncode x = grayEncode y) : x = y := by
  have h1 := grayDecode_grayEncode n x hx
  have h2 := grayDecode_grayEncode n y hy
  rw [← h1, h, h2]

/-- Non-wrap single-bit Hamming distance: `grayEncode x` and `grayEncode (x + 1)`
    differ at the unique bit `t = trailingOnes x`. -/
theorem grayEncode_succ_hammingDist_eq_one (n x : Nat) (hx : x + 1 < 2 ^ n) :
    hammingDist n (grayEncode x) (grayEncode (x + 1)) = 1 := by
  let t := trailingOnes x
  have ht : t < n := trailingOnes_lt_of_succ_lt_pow2 hx
  apply hammingDist_eq_one_of_unique_diff n _ _ t ht
  · rw [bitAt_grayEncode, bitAt_grayEncode]
    have hx0 : bitAt x t = false := trailingOnes_bit_self x
    have hs0 : bitAt (x + 1) t = true := bitAt_succ_self x
    have hgt : bitAt (x + 1) (t + 1) = bitAt x (t + 1) := bitAt_succ_gt x (t + 1) (Nat.lt_succ_self t)
    rw [hx0, hs0, hgt]
    cases bitAt x (t + 1) <;> decide
  · intro k hk hkt
    rw [bitAt_grayEncode, bitAt_grayEncode]
    by_cases hklt : k < t
    · have hxk : bitAt x k = true := trailingOnes_bit_lt x k hklt
      have hsk : bitAt (x + 1) k = false := bitAt_succ_lt x k hklt
      by_cases hk1lt : k + 1 < t
      · rw [hxk, hsk, trailingOnes_bit_lt x (k + 1) hk1lt, bitAt_succ_lt x (k + 1) hk1lt]
        rfl
      · have hk1eq : k + 1 = t := by omega
        rw [hxk, hsk, hk1eq, trailingOnes_bit_self x, bitAt_succ_self x]
        rfl
    · have hkgt : t < k := by omega
      rw [bitAt_succ_gt x k hkgt, bitAt_succ_gt x (k + 1) (Nat.lt_succ_of_lt hkgt)]

/-- Wrap-around Gray code value of `2^n - 1` (for `n ≥ 1`): only bit `n - 1` is `1`. -/
theorem bitAt_pow2_pred {n k : Nat} (hk : k < n) : bitAt (2 ^ n - 1) k = true := by
  unfold bitAt
  rw [Nat.testBit_two_pow_sub_one n k]
  simp [hk]

theorem grayEncode_wrap_hammingDist_eq_one (n : Nat) (hn : 1 ≤ n) :
    hammingDist n (grayEncode (2 ^ n - 1)) (grayEncode 0) = 1 := by
  apply hammingDist_eq_one_of_unique_diff n _ _ (n - 1) (by omega)
  · rw [bitAt_grayEncode, bitAt_grayEncode]
    have hlt : n - 1 < n := by omega
    have hge : n ≤ n - 1 + 1 := by omega
    have hpow : 2 ^ n - 1 < 2 ^ n := by
      have : 0 < 2 ^ n := Nat.two_pow_pos n
      omega
    rw [bitAt_pow2_pred hlt, bitAt_ge_of_lt_pow2 hpow hge]
    unfold bitAt
    simp
  · intro k hk hkne
    rw [bitAt_grayEncode, bitAt_grayEncode]
    have hk1 : k + 1 < n := by omega
    rw [bitAt_pow2_pred hk, bitAt_pow2_pred hk1]
    unfold bitAt
    simp

/-- Modular increment on `n`-bit pointers: `(x + 1) % 2^n`. -/
def incMod (n x : Nat) : Nat := (x + 1) % 2 ^ n

/-- **MASTER THEOREM 1 (Universal Gray-Code Single-Bit Hamming Distance)**:
    For EVERY pointer width `n ≥ 1` and EVERY pointer value `x < 2^n` (including
    the full wrap-around transition `2^n - 1 → 0`), consecutive Gray-coded
    pointers have Hamming distance EXACTLY `1`. -/
theorem grayEncode_incMod_hammingDist_eq_one (n x : Nat) (hn : 1 ≤ n) (hx : x < 2 ^ n) :
    hammingDist n (grayEncode x) (grayEncode (incMod n x)) = 1 := by
  unfold incMod
  by_cases hlt : x + 1 < 2 ^ n
  · rw [Nat.mod_eq_of_lt hlt]
    exact grayEncode_succ_hammingDist_eq_one n x hlt
  · have hxeq : x = 2 ^ n - 1 := by omega
    have hwrap : (x + 1) % 2 ^ n = 0 := by
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      have hsum : x + 1 = 2 ^ n := by omega
      rw [hsum, Nat.mod_self]
    rw [hwrap, hxeq]
    exact grayEncode_wrap_hammingDist_eq_one n hn

/-! ============================================================================
    Part 3: OpenXC7 Kintex-7 CDC Metastability & Bus-Skew Model
    ============================================================================ -/

/-- Bitwise CDC metastability sampling relation at an OpenXC7 Kintex-7 `FDCE`
    (`ASYNC_REG = "TRUE"`) synchronizer input:
    when a multi-bit bus transitions from `oldBus` to `newBus`, every bit that
    is unchanged (`bitAt oldBus k = bitAt newBus k`) is captured cleanly, while
    every bit that changes may independently resolve to either `false` or `true`. -/
def cdcSamplePossible (n oldBus newBus sampled : Nat) : Prop :=
  sampled < 2 ^ n ∧
  ∀ k, k < n → bitAt oldBus k = bitAt newBus k → bitAt sampled k = bitAt oldBus k

theorem cdcSamplePossible_old {n oldBus newBus : Nat} (hold : oldBus < 2 ^ n) :
    cdcSamplePossible n oldBus newBus oldBus :=
  ⟨hold, fun _ _ _ => rfl⟩

theorem cdcSamplePossible_new {n oldBus newBus : Nat} (hnew : newBus < 2 ^ n) :
    cdcSamplePossible n oldBus newBus newBus :=
  ⟨hnew, fun _ _ heq => heq.symm⟩

/-- **MASTER THEOREM 2 (Fundamental Single-Bit CDC Safety)**:
    If an `n`-bit bus transition `oldBus → newBus` has `hammingDist n oldBus newBus ≤ 1`,
    then ANY metastability-resolved CDC sample `sampled` equals EITHER `oldBus` OR
    `newBus` — no third/phantom/corrupt bus value can ever be latched! -/
theorem cdc_hamming_le_one_no_corrupt_value (n oldBus newBus sampled : Nat)
    (hold : oldBus < 2 ^ n) (hnew : newBus < 2 ^ n)
    (hdist : hammingDist n oldBus newBus ≤ 1)
    (hsamp : cdcSamplePossible n oldBus newBus sampled) :
    sampled = oldBus ∨ sampled = newBus := by
  by_cases h0 : hammingDist n oldBus newBus = 0
  · left
    apply eq_of_forall_bitAt_eq_lt_pow2 n sampled oldBus hsamp.1 hold
    intro k hk
    exact hsamp.2 k hk (forall_bitAt_eq_of_hammingDist_zero n oldBus newBus h0 k hk)
  · have hpos : 0 < hammingDist n oldBus newBus := by omega
    rcases exists_diff_bit_of_hammingDist_pos n oldBus newBus hpos with ⟨j, hjlt, hjdiff⟩
    by_cases hsj : bitAt sampled j = bitAt oldBus j
    · left
      apply eq_of_forall_bitAt_eq_lt_pow2 n sampled oldBus hsamp.1 hold
      intro k hk
      by_cases hkj : k = j
      · subst hkj; exact hsj
      · have hsame : bitAt oldBus k = bitAt newBus k := by
          cases ho : bitAt oldBus k <;> cases hn : bitAt newBus k
          · rfl
          · exfalso
            have hdiff : bitAt oldBus k ≠ bitAt newBus k := by rw [ho, hn]; decide
            exact hkj (hammingDist_le_one_unique_diff n oldBus newBus hdist k j hk hjlt hdiff hjdiff)
          · exfalso
            have hdiff : bitAt oldBus k ≠ bitAt newBus k := by rw [ho, hn]; decide
            exact hkj (hammingDist_le_one_unique_diff n oldBus newBus hdist k j hk hjlt hdiff hjdiff)
          · rfl
        exact hsamp.2 k hk hsame
    · right
      have hsj_new : bitAt sampled j = bitAt newBus j := by
        cases ho : bitAt oldBus j <;> cases hn : bitAt newBus j <;> cases hs : bitAt sampled j <;> simp_all
      apply eq_of_forall_bitAt_eq_lt_pow2 n sampled newBus hsamp.1 hnew
      intro k hk
      by_cases hkj : k = j
      · subst hkj; exact hsj_new
      · have hsame : bitAt oldBus k = bitAt newBus k := by
          cases ho : bitAt oldBus k <;> cases hn : bitAt newBus k
          · rfl
          · exfalso
            have hdiff : bitAt oldBus k ≠ bitAt newBus k := by rw [ho, hn]; decide
            exact hkj (hammingDist_le_one_unique_diff n oldBus newBus hdist k j hk hjlt hdiff hjdiff)
          · exfalso
            have hdiff : bitAt oldBus k ≠ bitAt newBus k := by rw [ho, hn]; decide
            exact hkj (hammingDist_le_one_unique_diff n oldBus newBus hdist k j hk hjlt hdiff hjdiff)
          · rfl
        rw [hsamp.2 k hk hsame, hsame]

/-- **COROLLARY (Gray-Code Single-Step CDC Exactness)**:
    Across a single Gray-coded pointer increment `p → incMod n p` (including wrap-around),
    any metastability-resolved CDC sample equals `grayEncode p` or `grayEncode (incMod n p)`,
    and decodes to `p` or `incMod n p`. -/
theorem gray_cdc_sample_exact (n p sampled : Nat)
    (hn : 1 ≤ n) (hp : p < 2 ^ n)
    (hsamp : cdcSamplePossible n (grayEncode p) (grayEncode (incMod n p)) sampled) :
    (sampled = grayEncode p ∧ grayDecode n sampled = p) ∨
    (sampled = grayEncode (incMod n p) ∧ grayDecode n sampled = incMod n p) := by
  have hp' : incMod n p < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have hdist : hammingDist n (grayEncode p) (grayEncode (incMod n p)) ≤ 1 := by
    rw [grayEncode_incMod_hammingDist_eq_one n p hn hp]
    exact Nat.le_refl 1
  rcases cdc_hamming_le_one_no_corrupt_value n _ _ sampled
      (grayEncode_lt_pow2 hp) (grayEncode_lt_pow2 hp') hdist hsamp with h | h
  · left; exact ⟨h, by rw [h, grayDecode_grayEncode n p hp]⟩
  · right; exact ⟨h, by rw [h, grayDecode_grayEncode n _ hp']⟩

/-- OpenXC7 Kintex-7 CDC synchronizer structural & XDC timing constraint configuration. -/
structure Kintex7CdcSyncConfig where
  /-- FIFO address width `aw ≥ 1` (depth = `2^aw`, Gray pointer width = `aw + 1`). -/
  addrWidth   : Nat
  /-- Number of cascaded `FDCE` synchronizer flip-flops (`≥ 2`). -/
  syncStages  : Nat
  /-- `ASYNC_REG = "TRUE"` placement attribute keeping `FDCE` chain in one Kintex-7 SLICE. -/
  asyncReg    : Bool
  /-- XDC `set_max_delay -datapath_only` bound on the Gray bus (in picoseconds). -/
  maxDelayPs  : Nat
  /-- Source clock period `T_src` (in picoseconds). -/
  srcPeriodPs : Nat
  deriving DecidableEq, Repr

/-- Valid OpenXC7 Kintex-7 Gray-code CDC configuration predicate. -/
def Kintex7CdcSyncConfig.isValid (cfg : Kintex7CdcSyncConfig) : Bool :=
  (cfg.addrWidth ≥ 1) && (cfg.syncStages ≥ 2) && cfg.asyncReg &&
  (cfg.srcPeriodPs > 0) && (cfg.maxDelayPs < cfg.srcPeriodPs)

/-- Under a valid OpenXC7 Kintex-7 `set_max_delay -datapath_only` constraint
    (`maxDelayPs < srcPeriodPs`), the maximum number of source clock edges that
    can occur within the Gray bus skew window is strictly bounded by `1`. -/
theorem kintex7_max_delay_bounds_skew_increments (cfg : Kintex7CdcSyncConfig)
    (hv : cfg.isValid = true) :
    cfg.maxDelayPs / cfg.srcPeriodPs = 0 := by
  unfold Kintex7CdcSyncConfig.isValid at hv
  have hlt : cfg.maxDelayPs < cfg.srcPeriodPs := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  exact Nat.div_eq_of_lt hlt

/-! ============================================================================
    Part 4: Cummings Asynchronous FIFO Flag Equivalence & Dual-Clock Trace Safety
    ============================================================================ -/

/-- Cummings Gray-domain EMPTY flag: `rgray == rq2_wgray`. -/
def isEmptyGray (rgray rq2_wgray : Nat) : Bool := rgray == rq2_wgray

/-- Cummings Gray-domain FULL flag for address width `aw ≥ 1` (pointer width `aw + 1`):
    top two MSBs inverted (`3 <<< (aw - 1)`), lower `aw - 1` bits equal. -/
def isFullGray (aw wgray wq2_rgray : Nat) : Bool :=
  wgray == (wq2_rgray ^^^ (3 <<< (aw - 1)))

/-- Bitwise characterization of the Cummings top-2-MSB mask `3 <<< (aw - 1)`. -/
theorem bitAt_cummings_mask (aw k : Nat) (haw : 1 ≤ aw) :
    bitAt (3 <<< (aw - 1)) k = (decide (k = aw - 1) || decide (k = aw)) := by
  unfold bitAt
  rw [Nat.testBit_shiftLeft]
  by_cases h1 : k = aw - 1
  · subst h1
    have hsub : aw - 1 - (aw - 1) = 0 := Nat.sub_self _
    simp [hsub]
  · by_cases h2 : k = aw
    · subst h2
      have hsub : k - (k - 1) = 1 := by omega
      have hle : k - 1 ≤ k := Nat.sub_le k 1
      have h31 : Nat.testBit 3 1 = true := by decide
      simp [hle, hsub, h31]
    · by_cases hge : aw - 1 ≤ k
      · have hgt : 2 ≤ k - (aw - 1) := by omega
        have hlt3 : 3 < 2 ^ (k - (aw - 1)) := by
          have h4 : 2 ^ 2 ≤ 2 ^ (k - (aw - 1)) := Nat.pow_le_pow_right (by omega) hgt
          have h22 : 2 ^ 2 = 4 := rfl
          omega
        have hfalse : Nat.testBit 3 (k - (aw - 1)) = false := Nat.testBit_lt_two_pow hlt3
        simp [h1, h2, hge, hfalse]
      · simp [h1, h2, hge]

/-- Adding `2^aw` modulo `2^(aw+1)` flips ONLY bit `aw` of an `(aw + 1)`-bit number. -/
theorem bitAt_add_half_mod (aw r k : Nat) (hr : r < 2 ^ (aw + 1)) (hk : k < aw + 1) :
    bitAt ((r + 2 ^ aw) % 2 ^ (aw + 1)) k =
      if k = aw then !(bitAt r aw) else bitAt r k := by
  have hpow : 2 ^ (aw + 1) = 2 ^ aw + 2 ^ aw := by rw [Nat.pow_succ]; omega
  by_cases hlo : r < 2 ^ aw
  · have hlt : r + 2 ^ aw < 2 ^ (aw + 1) := by omega
    rw [Nat.mod_eq_of_lt hlt, bitAt_add_two_pow_of_lt hlo]
    by_cases hka : k = aw
    · subst hka
      have hr0 : bitAt r k = false := bitAt_ge_of_lt_pow2 hlo (Nat.le_refl k)
      simp [hr0]
    · simp [hka]
  · have hge : 2 ^ aw ≤ r := by omega
    have hsub_lt : r - 2 ^ aw < 2 ^ aw := by omega
    have hmod : (r + 2 ^ aw) % 2 ^ (aw + 1) = r - 2 ^ aw := by
      have heq : r + 2 ^ aw = (r - 2 ^ aw) + 2 ^ (aw + 1) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hdecomp : r = (r - 2 ^ aw) + 2 ^ aw := by omega
    have hr_bit : bitAt r k = if k = aw then true else bitAt (r - 2 ^ aw) k := by
      conv => lhs; rw [hdecomp]
      exact bitAt_add_two_pow_of_lt hsub_lt
    by_cases hka : k = aw
    · subst hka
      have hs0 : bitAt (r - 2 ^ k) k = false := bitAt_ge_of_lt_pow2 hsub_lt (Nat.le_refl k)
      simp [hr_bit, hs0]
    · simp [hr_bit, hka]

/-- **MASTER THEOREM 3 (Cummings Gray-Domain Full Flag Exact Equivalence)**:
    For EVERY address width `aw ≥ 1` and all `(aw + 1)`-bit binary pointers `w, r < 2^(aw+1)`,
    `isFullGray aw (grayEncode w) (grayEncode r) = true` IF AND ONLY IF
    `w = (r + 2^aw) % 2^(aw+1)` (i.e., `w` and `r` point to the same RAM slot with
    opposite wrap bits). -/
theorem cummings_gray_full_iff_binary_full (aw w r : Nat)
    (haw : 1 ≤ aw) (hw : w < 2 ^ (aw + 1)) (hr : r < 2 ^ (aw + 1)) :
    isFullGray aw (grayEncode w) (grayEncode r) = true ↔
      w = (r + 2 ^ aw) % 2 ^ (aw + 1) := by
  have hhalf_lt : (r + 2 ^ aw) % 2 ^ (aw + 1) < 2 ^ (aw + 1) :=
    Nat.mod_lt _ (Nat.two_pow_pos (aw + 1))
  have hmask_lt : 3 <<< (aw - 1) < 2 ^ (aw + 1) := by
    rw [Nat.shiftLeft_eq]
    have hpow : 2 ^ (aw + 1) = 4 * 2 ^ (aw - 1) := by
      have : aw + 1 = (aw - 1) + 2 := by omega
      rw [this, Nat.pow_add]
      omega
    omega
  have hxor_eq : grayEncode ((r + 2 ^ aw) % 2 ^ (aw + 1)) = grayEncode r ^^^ (3 <<< (aw - 1)) := by
    apply eq_of_forall_bitAt_eq_lt_pow2 (aw + 1) _ _
      (grayEncode_lt_pow2 hhalf_lt) (Nat.xor_lt_two_pow (grayEncode_lt_pow2 hr) hmask_lt)
    intro k hk
    rw [bitAt_grayEncode]
    unfold bitAt
    rw [Nat.testBit_xor]
    change xor (bitAt ((r + 2 ^ aw) % 2 ^ (aw + 1)) k) (bitAt ((r + 2 ^ aw) % 2 ^ (aw + 1)) (k + 1)) =
      xor (bitAt (grayEncode r) k) (bitAt (3 <<< (aw - 1)) k)
    rw [bitAt_grayEncode, bitAt_cummings_mask aw k haw, bitAt_add_half_mod aw r k hr hk]
    by_cases hk1 : k + 1 < aw + 1
    · rw [bitAt_add_half_mod aw r (k + 1) hr hk1]
      have hka : k ≠ aw := by omega
      by_cases hk1a : k + 1 = aw
      · have hkm1 : k = aw - 1 := by omega
        have hne_aw : aw - 1 ≠ aw := by omega
        have hsucc_aw : aw - 1 + 1 = aw := by omega
        rw [hkm1]
        simp only [hne_aw, hsucc_aw, ↓reduceIte, decide_true, Bool.true_or, Bool.xor_true]
        cases bitAt r (aw - 1) <;> cases bitAt r aw <;> rfl
      · have hkm1 : k ≠ aw - 1 := by omega
        simp [hka, hk1a, hkm1]
    · have hka : k = aw := by omega
      rw [hka]
      have hge : aw + 1 ≤ aw + 1 := Nat.le_refl _
      rw [bitAt_ge_of_lt_pow2 hhalf_lt hge, bitAt_ge_of_lt_pow2 hr hge]
      have hne : aw ≠ aw - 1 := by omega
      simp only [hne, ↓reduceIte, decide_false, decide_true, Bool.false_or, Bool.xor_false, Bool.xor_true]
  unfold isFullGray
  rw [beq_iff_eq, ← hxor_eq]
  constructor
  · intro h
    exact grayEncode_injective hw hhalf_lt h
  · intro h
    rw [h]

/-- **MASTER THEOREM 4 (Cummings Gray-Domain Empty Flag Exact Equivalence)**:
    For all `(aw + 1)`-bit binary pointers `w, r < 2^(aw+1)`,
    `isEmptyGray (grayEncode r) (grayEncode w) = true` IF AND ONLY IF `r = w`. -/
theorem cummings_gray_empty_iff_binary_empty (aw w r : Nat)
    (hw : w < 2 ^ (aw + 1)) (hr : r < 2 ^ (aw + 1)) :
    isEmptyGray (grayEncode r) (grayEncode w) = true ↔ r = w := by
  unfold isEmptyGray
  rw [beq_iff_eq]
  constructor
  · intro h; exact grayEncode_injective hr hw h
  · intro h; rw [h]

/-- Concrete dual-clock asynchronous FIFO state with both hardware Gray/binary
    registers and ghost monotonic event counters (proving exact FIFO occupancy
    and causal synchronizer lag). -/
structure AsyncFifoState (aw : Nat) where
  /-- Ghost monotonic total writes committed in write clock domain. -/
  wcount     : Nat
  /-- Ghost monotonic total reads committed in read clock domain. -/
  rcount     : Nat
  /-- Ghost monotonic read count captured in write-domain `FDCE` stage 1 (`wq1`). -/
  wq1_rcount : Nat
  /-- Ghost monotonic read count captured in write-domain `FDCE` stage 2 (`wq2`). -/
  wq2_rcount : Nat
  /-- Ghost monotonic write count captured in read-domain `FDCE` stage 1 (`rq1`). -/
  rq1_wcount : Nat
  /-- Ghost monotonic write count captured in read-domain `FDCE` stage 2 (`rq2`). -/
  rq2_wcount : Nat
  /-- Hardware `(aw + 1)`-bit write binary pointer (`wcount % 2^(aw+1)`). -/
  wbin       : Nat
  /-- Hardware `(aw + 1)`-bit read binary pointer (`rcount % 2^(aw+1)`). -/
  rbin       : Nat
  /-- Hardware `(aw + 1)`-bit write Gray pointer (`grayEncode wbin`). -/
  wgray      : Nat
  /-- Hardware `(aw + 1)`-bit read Gray pointer (`grayEncode rbin`). -/
  rgray      : Nat
  /-- Hardware 2-FF synchronizer registers in write clock domain (`rgray` → `wq1` → `wq2`). -/
  wq1_rgray  : Nat
  wq2_rgray  : Nat
  /-- Hardware 2-FF synchronizer registers in read clock domain (`wgray` → `rq1` → `rq2`). -/
  rq1_wgray  : Nat
  rq2_wgray  : Nat
  deriving DecidableEq, Repr

/-- Reset state of the OpenXC7 Kintex-7 asynchronous FIFO. -/
def AsyncFifoState.reset (aw : Nat) : AsyncFifoState aw where
  wcount     := 0
  rcount     := 0
  wq1_rcount := 0
  wq2_rcount := 0
  rq1_wcount := 0
  rq2_wcount := 0
  wbin       := 0
  rbin       := 0
  wgray      := 0
  rgray      := 0
  wq1_rgray  := 0
  wq2_rgray  := 0
  rq1_wgray  := 0
  rq2_wgray  := 0

/-- Asynchronous FIFO well-formedness & causal CDC invariant for address width `aw ≥ 1`. -/
structure AsyncFifoWF {aw : Nat} (s : AsyncFifoState aw) : Prop where
  haw          : 1 ≤ aw
  -- Causal monotonicity of write/read pointers & 2-FF synchronizer stages:
  wq2_le_wq1   : s.wq2_rcount ≤ s.wq1_rcount
  wq1_le_r     : s.wq1_rcount ≤ s.rcount
  r_le_rq2     : s.rcount ≤ s.rq2_wcount
  rq2_le_rq1   : s.rq2_wcount ≤ s.rq1_wcount
  rq1_le_w     : s.rq1_wcount ≤ s.wcount
  -- Capacity bound relative to the lagged write-domain view of read pointer:
  w_le_wq2_cap : s.wcount ≤ s.wq2_rcount + 2 ^ aw
  -- Exact hardware register correspondence:
  wbin_eq      : s.wbin = s.wcount % 2 ^ (aw + 1)
  rbin_eq      : s.rbin = s.rcount % 2 ^ (aw + 1)
  wgray_eq     : s.wgray = grayEncode s.wbin
  rgray_eq     : s.rgray = grayEncode s.rbin
  wq1_eq       : s.wq1_rgray = grayEncode (s.wq1_rcount % 2 ^ (aw + 1))
  wq2_eq       : s.wq2_rgray = grayEncode (s.wq2_rcount % 2 ^ (aw + 1))
  rq1_eq       : s.rq1_wgray = grayEncode (s.rq1_wcount % 2 ^ (aw + 1))
  rq2_eq       : s.rq2_wgray = grayEncode (s.rq2_wcount % 2 ^ (aw + 1))

theorem AsyncFifoState.reset_wf (aw : Nat) (haw : 1 ≤ aw) :
    AsyncFifoWF (AsyncFifoState.reset aw) where
  haw          := haw
  wq2_le_wq1   := Nat.le_refl 0
  wq1_le_r     := Nat.le_refl 0
  r_le_rq2     := Nat.le_refl 0
  rq2_le_rq1   := Nat.le_refl 0
  rq1_le_w     := Nat.le_refl 0
  w_le_wq2_cap := Nat.zero_le _
  wbin_eq      := by simp [reset]
  rbin_eq      := by simp [reset]
  wgray_eq     := by simp [reset, grayEncode]
  rgray_eq     := by simp [reset, grayEncode]
  wq1_eq       := by simp [reset, grayEncode]
  wq2_eq       := by simp [reset, grayEncode]
  rq1_eq       := by simp [reset, grayEncode]
  rq2_eq       := by simp [reset, grayEncode]

/-- **OCCUPANCY BOUND**: Under `AsyncFifoWF`, true occupancy `wcount - rcount` is
    always within `[0, 2^aw]` (zero underflow and zero overflow). -/
theorem AsyncFifoWF.occupancy_bounds {aw : Nat} {s : AsyncFifoState aw} (wf : AsyncFifoWF s) :
    s.rcount ≤ s.wcount ∧ s.wcount ≤ s.rcount + 2 ^ aw := by
  have h1 : s.rcount ≤ s.wcount :=
    Nat.le_trans wf.r_le_rq2 (Nat.le_trans wf.rq2_le_rq1 wf.rq1_le_w)
  have h2 : s.wq2_rcount ≤ s.rcount := Nat.le_trans wf.wq2_le_wq1 wf.wq1_le_r
  have h3 : s.wcount ≤ s.rcount + 2 ^ aw := by
    have := wf.w_le_wq2_cap
    omega
  exact ⟨h1, h3⟩

/-- **CONSERVATIVE FULL SAFETY**: When the FIFO is truly full (`wcount = rcount + 2^aw`),
    the write-domain Gray full flag `isFullGray` is GUARANTEED to be `true` (never
    reports false-not-full, preventing write overflow!). -/
theorem AsyncFifoWF.conservative_full_prevents_overflow {aw : Nat} {s : AsyncFifoState aw}
    (wf : AsyncFifoWF s) (hfull : s.wcount = s.rcount + 2 ^ aw) :
    isFullGray aw s.wgray s.wq2_rgray = true := by
  have hwq2_le_r : s.wq2_rcount ≤ s.rcount := Nat.le_trans wf.wq2_le_wq1 wf.wq1_le_r
  have hcap := wf.w_le_wq2_cap
  have hwq2_eq_r : s.wq2_rcount = s.rcount := by omega
  rw [wf.wgray_eq, wf.wq2_eq]
  have hwlt : s.wbin < 2 ^ (aw + 1) := by rw [wf.wbin_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrlt : s.wq2_rcount % 2 ^ (aw + 1) < 2 ^ (aw + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [cummings_gray_full_iff_binary_full aw s.wbin (s.wq2_rcount % 2 ^ (aw + 1)) wf.haw hwlt hrlt]
  rw [wf.wbin_eq, hfull, hwq2_eq_r, Nat.mod_add_mod]

/-- **CONSERVATIVE EMPTY SAFETY**: When the FIFO is truly empty (`wcount = rcount`),
    the read-domain Gray empty flag `isEmptyGray` is GUARANTEED to be `true` (never
    reports false-not-empty, preventing read underflow!). -/
theorem AsyncFifoWF.conservative_empty_prevents_underflow {aw : Nat} {s : AsyncFifoState aw}
    (wf : AsyncFifoWF s) (hempty : s.wcount = s.rcount) :
    isEmptyGray s.rgray s.rq2_wgray = true := by
  have hr_le_rq2 := wf.r_le_rq2
  have hrq2_le_w : s.rq2_wcount ≤ s.wcount := Nat.le_trans wf.rq2_le_rq1 wf.rq1_le_w
  have hrq2_eq_r : s.rq2_wcount = s.rcount := by omega
  rw [wf.rgray_eq, wf.rq2_eq, wf.rbin_eq, hrq2_eq_r]
  unfold isEmptyGray
  simp

/-- Helper: if `isFullGray = false` under `AsyncFifoWF`, then `wcount < wq2_rcount + 2^aw`. -/
theorem AsyncFifoWF.not_full_implies_strict_cap {aw : Nat} {s : AsyncFifoState aw}
    (wf : AsyncFifoWF s) (hnf : isFullGray aw s.wgray s.wq2_rgray = false) :
    s.wcount < s.wq2_rcount + 2 ^ aw := by
  have hle := wf.w_le_wq2_cap
  cases Nat.lt_or_eq_of_le hle with
  | inl hlt => exact hlt
  | inr heq =>
    have hwlt : s.wbin < 2 ^ (aw + 1) := by rw [wf.wbin_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hrlt : s.wq2_rcount % 2 ^ (aw + 1) < 2 ^ (aw + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hfull : isFullGray aw s.wgray s.wq2_rgray = true := by
      rw [wf.wgray_eq, wf.wq2_eq]
      rw [cummings_gray_full_iff_binary_full aw s.wbin (s.wq2_rcount % 2 ^ (aw + 1)) wf.haw hwlt hrlt]
      rw [wf.wbin_eq, heq, Nat.mod_add_mod]
    rw [hfull] at hnf
    exact Bool.noConfusion hnf

/-- Helper: if `isEmptyGray = false` under `AsyncFifoWF`, then `rcount < rq2_wcount`. -/
theorem AsyncFifoWF.not_empty_implies_strict_avail {aw : Nat} {s : AsyncFifoState aw}
    (wf : AsyncFifoWF s) (hne : isEmptyGray s.rgray s.rq2_wgray = false) :
    s.rcount < s.rq2_wcount := by
  have hle := wf.r_le_rq2
  cases Nat.lt_or_eq_of_le hle with
  | inl hlt => exact hlt
  | inr heq =>
    have hempty : isEmptyGray s.rgray s.rq2_wgray = true := by
      rw [wf.rgray_eq, wf.rq2_eq, wf.rbin_eq, heq]
      unfold isEmptyGray
      simp
    rw [hempty] at hne
    exact Bool.noConfusion hne

/-- Asynchronous dual-clock FIFO transition relation, explicitly modeling:
    1. `writePush`: guarded write-domain increment (`!isFullGray`),
    2. `readPop`: guarded read-domain increment (`!isEmptyGray`),
    3. `syncReadToWrite`: write-domain 2-FF `FDCE` synchronizer edge sampling the
       read Gray bus during a single-step (or idle) transition with arbitrary
       metastability resolution (`cdcSamplePossible`),
    4. `syncWriteToRead`: read-domain 2-FF `FDCE` synchronizer edge sampling the
       write Gray bus during a single-step (or idle) transition with arbitrary
       metastability resolution (`cdcSamplePossible`). -/
inductive AsyncFifoStep (aw : Nat) : AsyncFifoState aw → AsyncFifoState aw → Prop where
  | writePush (s : AsyncFifoState aw)
      (hnotfull : isFullGray aw s.wgray s.wq2_rgray = false) :
      AsyncFifoStep aw s { s with
        wcount := s.wcount + 1
        wbin   := incMod (aw + 1) s.wbin
        wgray  := grayEncode (incMod (aw + 1) s.wbin)
      }
  | readPop (s : AsyncFifoState aw)
      (hnotempty : isEmptyGray s.rgray s.rq2_wgray = false) :
      AsyncFifoStep aw s { s with
        rcount := s.rcount + 1
        rbin   := incMod (aw + 1) s.rbin
        rgray  := grayEncode (incMod (aw + 1) s.rbin)
      }
  | syncReadToWrite (s : AsyncFifoState aw) (rPrev sampled : Nat)
      (hrprev_ge : s.wq1_rcount ≤ rPrev)
      (hrprev_adj : rPrev = s.rcount ∨ rPrev + 1 = s.rcount)
      (hsamp : cdcSamplePossible (aw + 1)
                 (grayEncode (rPrev % 2 ^ (aw + 1))) s.rgray sampled)
      (wq1_next : Nat)
      (hwq1_match : (sampled = grayEncode (rPrev % 2 ^ (aw + 1)) ∧ wq1_next = rPrev) ∨
                    (sampled = s.rgray ∧ wq1_next = s.rcount)) :
      AsyncFifoStep aw s { s with
        wq2_rcount := s.wq1_rcount
        wq1_rcount := wq1_next
        wq2_rgray  := s.wq1_rgray
        wq1_rgray  := sampled
      }
  | syncWriteToRead (s : AsyncFifoState aw) (wPrev sampled : Nat)
      (hwprev_ge : s.rq1_wcount ≤ wPrev)
      (hwprev_adj : wPrev = s.wcount ∨ wPrev + 1 = s.wcount)
      (hsamp : cdcSamplePossible (aw + 1)
                 (grayEncode (wPrev % 2 ^ (aw + 1))) s.wgray sampled)
      (rq1_next : Nat)
      (hrq1_match : (sampled = grayEncode (wPrev % 2 ^ (aw + 1)) ∧ rq1_next = wPrev) ∨
                    (sampled = s.wgray ∧ rq1_next = s.wcount)) :
      AsyncFifoStep aw s { s with
        rq2_wcount := s.rq1_wcount
        rq1_wcount := rq1_next
        rq2_wgray  := s.rq1_wgray
        rq1_wgray  := sampled
      }

/-- Crucially, the `hwq1_match` witness in `syncReadToWrite` is NOT an assumption:
    it is AUTOMATICALLY GUARANTEED by our Master Gray-Code CDC Theorem! -/
theorem syncReadToWrite_cdc_always_valid {aw : Nat} (s : AsyncFifoState aw)
    (wf : AsyncFifoWF s) (rPrev sampled : Nat)
    (hrprev_adj : rPrev = s.rcount ∨ rPrev + 1 = s.rcount)
    (hsamp : cdcSamplePossible (aw + 1)
               (grayEncode (rPrev % 2 ^ (aw + 1))) s.rgray sampled) :
    ∃ wq1_next,
      (sampled = grayEncode (rPrev % 2 ^ (aw + 1)) ∧ wq1_next = rPrev) ∨
      (sampled = s.rgray ∧ wq1_next = s.rcount) := by
  have hmod_lt : rPrev % 2 ^ (aw + 1) < 2 ^ (aw + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rcases hrprev_adj with heq | hadj
  · have hrgray_eq : s.rgray = grayEncode (rPrev % 2 ^ (aw + 1)) := by
      rw [wf.rgray_eq, wf.rbin_eq, heq]
    rw [hrgray_eq] at hsamp
    have h0 : hammingDist (aw + 1) (grayEncode (rPrev % 2 ^ (aw + 1)))
                (grayEncode (rPrev % 2 ^ (aw + 1))) ≤ 1 := by
      rw [hammingDist_self]; exact Nat.zero_le 1
    rcases cdc_hamming_le_one_no_corrupt_value (aw + 1) _ _ sampled
        (grayEncode_lt_pow2 hmod_lt) (grayEncode_lt_pow2 hmod_lt) h0 hsamp with h | h
    · exact ⟨rPrev, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨rPrev, Or.inl ⟨h, rfl⟩⟩
  · have hrgray_eq : s.rgray = grayEncode (incMod (aw + 1) (rPrev % 2 ^ (aw + 1))) := by
      rw [wf.rgray_eq, wf.rbin_eq, ← hadj]
      unfold incMod
      rw [Nat.mod_add_mod]
    rw [hrgray_eq] at hsamp
    rcases gray_cdc_sample_exact (aw + 1) (rPrev % 2 ^ (aw + 1)) sampled
        (by omega) hmod_lt hsamp with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨rPrev, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨s.rcount, Or.inr ⟨by rw [h, hrgray_eq], rfl⟩⟩

/-- Symmetric guarantee for `syncWriteToRead`. -/
theorem syncWriteToRead_cdc_always_valid {aw : Nat} (s : AsyncFifoState aw)
    (wf : AsyncFifoWF s) (wPrev sampled : Nat)
    (hwprev_adj : wPrev = s.wcount ∨ wPrev + 1 = s.wcount)
    (hsamp : cdcSamplePossible (aw + 1)
               (grayEncode (wPrev % 2 ^ (aw + 1))) s.wgray sampled) :
    ∃ rq1_next,
      (sampled = grayEncode (wPrev % 2 ^ (aw + 1)) ∧ rq1_next = wPrev) ∨
      (sampled = s.wgray ∧ rq1_next = s.wcount) := by
  have hmod_lt : wPrev % 2 ^ (aw + 1) < 2 ^ (aw + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rcases hwprev_adj with heq | hadj
  · have hwgray_eq : s.wgray = grayEncode (wPrev % 2 ^ (aw + 1)) := by
      rw [wf.wgray_eq, wf.wbin_eq, heq]
    rw [hwgray_eq] at hsamp
    have h0 : hammingDist (aw + 1) (grayEncode (wPrev % 2 ^ (aw + 1)))
                (grayEncode (wPrev % 2 ^ (aw + 1))) ≤ 1 := by
      rw [hammingDist_self]; exact Nat.zero_le 1
    rcases cdc_hamming_le_one_no_corrupt_value (aw + 1) _ _ sampled
        (grayEncode_lt_pow2 hmod_lt) (grayEncode_lt_pow2 hmod_lt) h0 hsamp with h | h
    · exact ⟨wPrev, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨wPrev, Or.inl ⟨h, rfl⟩⟩
  · have hwgray_eq : s.wgray = grayEncode (incMod (aw + 1) (wPrev % 2 ^ (aw + 1))) := by
      rw [wf.wgray_eq, wf.wbin_eq, ← hadj]
      unfold incMod
      rw [Nat.mod_add_mod]
    rw [hwgray_eq] at hsamp
    rcases gray_cdc_sample_exact (aw + 1) (wPrev % 2 ^ (aw + 1)) sampled
        (by omega) hmod_lt hsamp with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨wPrev, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨s.wcount, Or.inr ⟨by rw [h, hwgray_eq], rfl⟩⟩

/-- **MASTER THEOREM 5 (Inductive Single-Step Preservation of `AsyncFifoWF`)**:
    Every asynchronous FIFO step preserves `AsyncFifoWF` (hence preserves zero
    overflow, zero underflow, and exact Gray-register invariants). -/
theorem async_fifo_step_preserves_wf {aw : Nat} {s s' : AsyncFifoState aw}
    (wf : AsyncFifoWF s) (hstep : AsyncFifoStep aw s s') :
    AsyncFifoWF s' := by
  cases hstep with
  | writePush hnotfull =>
    have hstrict := wf.not_full_implies_strict_cap hnotfull
    exact {
      haw          := wf.haw
      wq2_le_wq1   := wf.wq2_le_wq1
      wq1_le_r     := wf.wq1_le_r
      r_le_rq2     := wf.r_le_rq2
      rq2_le_rq1   := wf.rq2_le_rq1
      rq1_le_w     := Nat.le_trans wf.rq1_le_w (Nat.le_succ _)
      w_le_wq2_cap := by dsimp only; omega
      wbin_eq      := by
        dsimp only [incMod]
        rw [wf.wbin_eq, Nat.mod_add_mod]
      rbin_eq      := wf.rbin_eq
      wgray_eq     := rfl
      rgray_eq     := wf.rgray_eq
      wq1_eq       := wf.wq1_eq
      wq2_eq       := wf.wq2_eq
      rq1_eq       := wf.rq1_eq
      rq2_eq       := wf.rq2_eq
    }
  | readPop hnotempty =>
    have hstrict := wf.not_empty_implies_strict_avail hnotempty
    exact {
      haw          := wf.haw
      wq2_le_wq1   := wf.wq2_le_wq1
      wq1_le_r     := Nat.le_trans wf.wq1_le_r (Nat.le_succ _)
      r_le_rq2     := by dsimp only; omega
      rq2_le_rq1   := wf.rq2_le_rq1
      rq1_le_w     := wf.rq1_le_w
      w_le_wq2_cap := wf.w_le_wq2_cap
      wbin_eq      := wf.wbin_eq
      rbin_eq      := by
        dsimp only [incMod]
        rw [wf.rbin_eq, Nat.mod_add_mod]
      wgray_eq     := wf.wgray_eq
      rgray_eq     := rfl
      wq1_eq       := wf.wq1_eq
      wq2_eq       := wf.wq2_eq
      rq1_eq       := wf.rq1_eq
      rq2_eq       := wf.rq2_eq
    }
  | syncReadToWrite rPrev sampled hrprev_ge hrprev_adj _ wq1_next hwq1_match =>
    have hrprev_le_r : rPrev ≤ s.rcount := by
      rcases hrprev_adj with h | h <;> omega
    have hwq1_ge : s.wq1_rcount ≤ wq1_next := by
      rcases hwq1_match with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]; exact hrprev_ge
      · rw [h]; exact wf.wq1_le_r
    have hwq1_le : wq1_next ≤ s.rcount := by
      rcases hwq1_match with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]; exact hrprev_le_r
      · rw [h]; exact Nat.le_refl _
    have hsamp_eq : sampled = grayEncode (wq1_next % 2 ^ (aw + 1)) := by
      rcases hwq1_match with ⟨hs, h⟩ | ⟨hs, h⟩
      · rw [hs, h]
      · rw [hs, h, wf.rgray_eq, wf.rbin_eq]
    have hcap' : s.wcount ≤ s.wq1_rcount + 2 ^ aw := by
      have h1 := wf.wq2_le_wq1
      have h2 := wf.w_le_wq2_cap
      omega
    exact {
      haw          := wf.haw
      wq2_le_wq1   := hwq1_ge
      wq1_le_r     := hwq1_le
      r_le_rq2     := wf.r_le_rq2
      rq2_le_rq1   := wf.rq2_le_rq1
      rq1_le_w     := wf.rq1_le_w
      w_le_wq2_cap := hcap'
      wbin_eq      := wf.wbin_eq
      rbin_eq      := wf.rbin_eq
      wgray_eq     := wf.wgray_eq
      rgray_eq     := wf.rgray_eq
      wq1_eq       := hsamp_eq
      wq2_eq       := wf.wq1_eq
      rq1_eq       := wf.rq1_eq
      rq2_eq       := wf.rq2_eq
    }
  | syncWriteToRead wPrev sampled hwprev_ge hwprev_adj _ rq1_next hrq1_match =>
    have hwprev_le_w : wPrev ≤ s.wcount := by
      rcases hwprev_adj with h | h <;> omega
    have hrq1_ge : s.rq1_wcount ≤ rq1_next := by
      rcases hrq1_match with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]; exact hwprev_ge
      · rw [h]; exact wf.rq1_le_w
    have hrq1_le : rq1_next ≤ s.wcount := by
      rcases hrq1_match with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]; exact hwprev_le_w
      · rw [h]; exact Nat.le_refl _
    have hsamp_eq : sampled = grayEncode (rq1_next % 2 ^ (aw + 1)) := by
      rcases hrq1_match with ⟨hs, h⟩ | ⟨hs, h⟩
      · rw [hs, h]
      · rw [hs, h, wf.wgray_eq, wf.wbin_eq]
    exact {
      haw          := wf.haw
      wq2_le_wq1   := wf.wq2_le_wq1
      wq1_le_r     := wf.wq1_le_r
      r_le_rq2     := Nat.le_trans wf.r_le_rq2 wf.rq2_le_rq1
      rq2_le_rq1   := hrq1_ge
      rq1_le_w     := hrq1_le
      w_le_wq2_cap := wf.w_le_wq2_cap
      wbin_eq      := wf.wbin_eq
      rbin_eq      := wf.rbin_eq
      wgray_eq     := wf.wgray_eq
      rgray_eq     := wf.rgray_eq
      wq1_eq       := wf.wq1_eq
      wq2_eq       := wf.wq2_eq
      rq1_eq       := hsamp_eq
      rq2_eq       := wf.rq1_eq
    }

/-- Multi-step reflexive-transitive closure of asynchronous dual-clock FIFO steps. -/
inductive AsyncFifoReach (aw : Nat) : AsyncFifoState aw → AsyncFifoState aw → Prop where
  | refl (s : AsyncFifoState aw) : AsyncFifoReach aw s s
  | tail {s₁ s₂ s₃ : AsyncFifoState aw} :
      AsyncFifoReach aw s₁ s₂ → AsyncFifoStep aw s₂ s₃ → AsyncFifoReach aw s₁ s₃

/-- **MASTER THEOREM 6 (End-to-End Multi-Cycle Trace Safety from Reset)**:
    Every state reachable from reset under arbitrary asynchronous clock interleavings
    and arbitrary metastability resolutions satisfies `AsyncFifoWF`, hence has
    zero overflow, zero underflow, and conservative full/empty flags. -/
theorem async_fifo_trace_safe_from_reset {aw : Nat} (haw : 1 ≤ aw) {s : AsyncFifoState aw}
    (hreach : AsyncFifoReach aw (AsyncFifoState.reset aw) s) :
    AsyncFifoWF s ∧ s.rcount ≤ s.wcount ∧ s.wcount ≤ s.rcount + 2 ^ aw := by
  have hwf : AsyncFifoWF s := by
    induction hreach with
    | refl => exact AsyncFifoState.reset_wf aw haw
    | tail _ hstep ih => exact async_fifo_step_preserves_wf ih hstep
  exact ⟨hwf, hwf.occupancy_bounds⟩

/-! ============================================================================
    Part 5: Concrete Executable Witnesses (`decide` / `rfl`)
    ============================================================================ -/

/-- Decidable check that all `2^n` consecutive Gray transitions have Hamming distance 1. -/
def checkAllGrayHamming1 (n : Nat) : Bool :=
  (List.range (2 ^ n)).all fun x =>
    hammingDist n (grayEncode x) (grayEncode (incMod n x)) == 1

/-- Decidable check that `grayDecode n (grayEncode x) = x` for all `x < 2^n`. -/
def checkAllGrayRoundtrip (n : Nat) : Bool :=
  (List.range (2 ^ n)).all fun x => grayDecode n (grayEncode x) == x

/-- Decidable check of Cummings Gray-domain full equivalence across all `(w, r)` pairs. -/
def checkAllCummingsFull (aw : Nat) : Bool :=
  let m := 2 ^ (aw + 1)
  (List.range m).all fun w =>
    (List.range m).all fun r =>
      isFullGray aw (grayEncode w) (grayEncode r) == (w == (r + 2 ^ aw) % m)

theorem witness_gray_hamming1_pw4 : checkAllGrayHamming1 4 = true := by decide
theorem witness_gray_hamming1_pw5 : checkAllGrayHamming1 5 = true := by decide
theorem witness_gray_hamming1_pw6 : checkAllGrayHamming1 6 = true := by decide

theorem witness_gray_roundtrip_pw4 : checkAllGrayRoundtrip 4 = true := by decide
theorem witness_gray_roundtrip_pw5 : checkAllGrayRoundtrip 5 = true := by decide

theorem witness_cummings_full_aw2 : checkAllCummingsFull 2 = true := by decide
theorem witness_cummings_full_aw3 : checkAllCummingsFull 3 = true := by decide
theorem witness_cummings_full_aw4 : checkAllCummingsFull 4 = true := by decide

/-- Executable OpenXC7 Kintex-7 RAMB18E1 (depth 512, `aw = 9`, `pw = 10`) CDC config witness. -/
def kintex7Ramb18FifoCfg : Kintex7CdcSyncConfig where
  addrWidth   := 9
  syncStages  := 2
  asyncReg    := true
  maxDelayPs  := 4000   -- 4.0 ns XDC `set_max_delay -datapath_only`
  srcPeriodPs := 5000   -- 200 MHz write clock (5.0 ns period)

theorem witness_kintex7_ramb18_cfg_valid : kintex7Ramb18FifoCfg.isValid = true := by decide
theorem witness_kintex7_ramb18_skew_zero_extra_edges :
    kintex7Ramb18FifoCfg.maxDelayPs / kintex7Ramb18FifoCfg.srcPeriodPs = 0 :=
  kintex7_max_delay_bounds_skew_increments kintex7Ramb18FifoCfg witness_kintex7_ramb18_cfg_valid

/-- Executable deterministic simulator step for concrete trace witnesses
    (depth `2^aw`, e.g., `aw = 2`, depth 4, pointer width 3). -/
inductive FifoOp where
  | wPush
  | rPop
  | syncR2W (takeNew : Bool)
  | syncW2R (takeNew : Bool)
  deriving DecidableEq, Repr

def simStep (aw : Nat) (s : AsyncFifoState aw) (op : FifoOp) : AsyncFifoState aw :=
  match op with
  | .wPush =>
    if isFullGray aw s.wgray s.wq2_rgray then s
    else
      let wb := incMod (aw + 1) s.wbin
      { s with wcount := s.wcount + 1, wbin := wb, wgray := grayEncode wb }
  | .rPop =>
    if isEmptyGray s.rgray s.rq2_wgray then s
    else
      let rb := incMod (aw + 1) s.rbin
      { s with rcount := s.rcount + 1, rbin := rb, rgray := grayEncode rb }
  | .syncR2W takeNew =>
    let nextCount := if takeNew then s.rcount else s.wq1_rcount
    let nextGray  := if takeNew then s.rgray  else s.wq1_rgray
    { s with
      wq2_rcount := s.wq1_rcount, wq1_rcount := nextCount,
      wq2_rgray  := s.wq1_rgray,  wq1_rgray  := nextGray }
  | .syncW2R takeNew =>
    let nextCount := if takeNew then s.wcount else s.rq1_wcount
    let nextGray  := if takeNew then s.wgray  else s.rq1_wgray
    { s with
      rq2_wcount := s.rq1_wcount, rq1_wcount := nextCount,
      rq2_wgray  := s.rq1_wgray,  rq1_wgray  := nextGray }

def simTrace (aw : Nat) (s : AsyncFifoState aw) (ops : List FifoOp) : AsyncFifoState aw :=
  ops.foldl (simStep aw) s

/-- Concrete depth-4 (`aw = 2`, `pw = 3`) async FIFO trace exercising:
    5 write attempts (4 accepted + 5th stalled by `isFullGray`), 2-FF W->R sync,
    4 reads draining FIFO, 2-FF R->W sync with a metastability old-capture cycle,
    and 4 more writes wrapping the 3-bit Gray pointer past `7 -> 0`! -/
def concreteAsyncFifoTrace : List FifoOp :=
  [ .wPush, .wPush, .wPush, .wPush, .wPush,  -- 4 accepted, 5th blocked by full!
    .syncW2R true, .syncW2R true,            -- 2-FF sync wgray=4 into read domain
    .rPop, .rPop, .rPop, .rPop, .rPop,       -- 4 drained, 5th blocked by empty!
    .syncR2W false, .syncR2W true, .syncR2W true, -- metastability hold, then 2-FF sync
    .wPush, .wPush, .wPush, .wPush ]         -- 4 more writes: wcount = 8, wraps 3-bit ptr!

theorem witness_concrete_trace_wrap_and_bounds :
    let final := simTrace 2 (AsyncFifoState.reset 2) concreteAsyncFifoTrace
    final.wcount = 8 ∧ final.rcount = 4 ∧ final.wbin = 0 ∧ final.wgray = 0 ∧
    isFullGray 2 final.wgray final.wq2_rgray = true := by
  decide

/-! ============================================================================
    Part 6: Explicit Fail-Closed Negative Controls (Proving Precondition Necessity)
    ============================================================================ -/

/-- **NEGATIVE CONTROL 1 (Raw Binary Pointers Fail CDC Safety)**:
    Without Gray encoding, the binary increment `7 (0111) → 8 (1000)` in a 4-bit
    pointer has Hamming distance `4` (not `1`). Under bitwise metastability, the
    corrupt phantom value `15 (1111)` is a valid CDC sample that equals NEITHER
    `7` NOR `8`! -/
theorem neg_binary_pointer_cdc_multi_bit_glitch :
    hammingDist 4 7 8 = 4 ∧
    cdcSamplePossible 4 7 8 15 ∧
    (15 ≠ 7 ∧ 15 ≠ 8) := by
  refine ⟨by decide, ⟨by decide, ?_⟩, by decide⟩
  intro k hk heq
  have hcheck : (List.range 4).all (fun i =>
      !(bitAt 7 i == bitAt 8 i) || (bitAt 15 i == bitAt 7 i)) = true := by decide
  have hmem : k ∈ List.range 4 := List.mem_range.mpr hk
  have hk_true := List.all_eq_true.mp hcheck k hmem
  cases h7 : bitAt 7 k <;> cases h8 : bitAt 8 k <;> cases h15 : bitAt 15 k <;> simp_all

/-- **NEGATIVE CONTROL 2 (Non-Power-of-Two Depth Breaks Gray Wrap-Around Safety)**:
    If a FIFO uses a non-power-of-two modulus (e.g., depth 3 / pointer modulus 6,
    wrapping `5 → 0`), `grayEncode 5 = 7 (111)` and `grayEncode 0 = 0 (000)` have
    Hamming distance `3`. Metastability can latch `5 (101)`, which is NEITHER
    `grayEncode 5` NOR `grayEncode 0`! -/
theorem neg_odd_depth_gray_wrap_breaks_hamming :
    hammingDist 3 (grayEncode 5) (grayEncode 0) = 3 ∧
    cdcSamplePossible 3 (grayEncode 5) (grayEncode 0) 5 ∧
    (5 ≠ grayEncode 5 ∧ 5 ≠ grayEncode 0) := by
  refine ⟨by decide, ⟨by decide, ?_⟩, by decide⟩
  intro k hk heq
  have hcheck : (List.range 3).all (fun i =>
      !(bitAt (grayEncode 5) i == bitAt (grayEncode 0) i) ||
       (bitAt 5 i == bitAt (grayEncode 5) i)) = true := by decide
  have hmem : k ∈ List.range 3 := List.mem_range.mpr hk
  have hk_true := List.all_eq_true.mp hcheck k hmem
  cases ha : bitAt (grayEncode 5) k <;>
  cases hb : bitAt (grayEncode 0) k <;>
  cases hs : bitAt 5 k <;> simp_all

/-- **NEGATIVE CONTROL 3 (Single-MSB-Only Full Check Is Unsound in Gray Space)**:
    A naive binary-style full check that inverts only the single MSB (`1 <<< aw`)
    instead of Cummings' top-2-MSB inversion (`3 <<< (aw - 1)`) fails to detect
    a full FIFO! For `aw = 3` (depth 8, `pw = 4`), at `rbin = 0, wbin = 8` (truly
    full), `grayEncode 8 = 12 (1100)` whereas `grayEncode 0 ^^^ 8 = 8 (1000)`, so
    the buggy check returns `false` while Cummings' `isFullGray` returns `true`. -/
def buggySingleMsbFull (aw wgray wq2_rgray : Nat) : Bool :=
  wgray == (wq2_rgray ^^^ (1 <<< aw))

theorem neg_wrong_full_only_msb_inverted_unsound :
    let aw := 3
    let rbin := 0
    let wbin := 8   -- truly full: wbin = (rbin + 2^3) % 2^4
    isFullGray aw (grayEncode wbin) (grayEncode rbin) = true ∧
    buggySingleMsbFull aw (grayEncode wbin) (grayEncode rbin) = false := by
  decide

/-- **NEGATIVE CONTROL 4 (Violated `set_max_delay` Bus Skew Allows Corrupt Jump)**:
    If OpenXC7 XDC `set_max_delay -datapath_only` is omitted or exceeds `srcPeriodPs`
    so the Gray bus skew spans 2 source increments (`0 → 2`, `grayEncode 0 = 0000`
    to `grayEncode 2 = 0011`), `hammingDist 4 0 3 = 2`, allowing metastability to
    latch `2 = 0010 = grayEncode 3` — a phantom pointer AHEAD of the true pointer `2`! -/
theorem neg_unconstrained_skew_two_step_glitch :
    hammingDist 4 (grayEncode 0) (grayEncode 2) = 2 ∧
    cdcSamplePossible 4 (grayEncode 0) (grayEncode 2) (grayEncode 3) ∧
    (grayEncode 3 ≠ grayEncode 0 ∧ grayEncode 3 ≠ grayEncode 2) ∧
    grayDecode 4 (grayEncode 3) = 3 := by
  refine ⟨by decide, ⟨by decide, ?_⟩, by decide, by decide⟩
  intro k hk heq
  have hcheck : (List.range 4).all (fun i =>
      !(bitAt (grayEncode 0) i == bitAt (grayEncode 2) i) ||
       (bitAt (grayEncode 3) i == bitAt (grayEncode 0) i)) = true := by decide
  have hmem : k ∈ List.range 4 := List.mem_range.mpr hk
  have hk_true := List.all_eq_true.mp hcheck k hmem
  cases ha : bitAt (grayEncode 0) k <;>
  cases hb : bitAt (grayEncode 2) k <;>
  cases hs : bitAt (grayEncode 3) k <;> simp_all

/-- **NEGATIVE CONTROL 5 (Bypassing `isFullGray` Guard Overflows FIFO Capacity)**:
    An unguarded write push when `isFullGray = true` breaks the FIFO capacity
    invariant (`wcount > rcount + 2^aw`), overwriting unread slot 0. -/
theorem neg_unguarded_write_overflows_capacity :
    let fullState : AsyncFifoState 2 := {
      wcount := 4, rcount := 0,
      wq1_rcount := 0, wq2_rcount := 0,
      rq1_wcount := 0, rq2_wcount := 0,
      wbin := 4, rbin := 0,
      wgray := grayEncode 4, rgray := grayEncode 0,
      wq1_rgray := 0, wq2_rgray := 0,
      rq1_wgray := 0, rq2_wgray := 0
    }
    let overflowed : AsyncFifoState 2 := { fullState with
      wcount := fullState.wcount + 1,
      wbin   := incMod 3 fullState.wbin,
      wgray  := grayEncode (incMod 3 fullState.wbin)
    }
    isFullGray 2 fullState.wgray fullState.wq2_rgray = true ∧
    ¬ (overflowed.wcount ≤ overflowed.rcount + 2 ^ 2) := by
  decide

end ZedVerify.OpenXc7GrayCodeCdcFifoSound

/-! ============================================================================
    Part 7: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.grayDecode_grayEncode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.grayDecode_grayEncode

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.grayEncode_grayDecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.grayEncode_grayDecode

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.grayEncode_incMod_hammingDist_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.grayEncode_incMod_hammingDist_eq_one

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.cdc_hamming_le_one_no_corrupt_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.cdc_hamming_le_one_no_corrupt_value

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.gray_cdc_sample_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.gray_cdc_sample_exact

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.cummings_gray_full_iff_binary_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.cummings_gray_full_iff_binary_full

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.cummings_gray_empty_iff_binary_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.cummings_gray_empty_iff_binary_empty

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.async_fifo_step_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.async_fifo_step_preserves_wf

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.async_fifo_trace_safe_from_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.async_fifo_trace_safe_from_reset

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.neg_binary_pointer_cdc_multi_bit_glitch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.neg_binary_pointer_cdc_multi_bit_glitch

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.neg_odd_depth_gray_wrap_breaks_hamming' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.neg_odd_depth_gray_wrap_breaks_hamming

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.neg_wrong_full_only_msb_inverted_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.neg_wrong_full_only_msb_inverted_unsound

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.neg_unconstrained_skew_two_step_glitch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.neg_unconstrained_skew_two_step_glitch

/-- info: 'ZedVerify.OpenXc7GrayCodeCdcFifoSound.neg_unguarded_write_overflows_capacity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7GrayCodeCdcFifoSound.neg_unguarded_write_overflows_capacity
