/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  64-Bit Bitset Membership Collapse & Balanced Binary-Search / Dense Jump-Table
  Switch Dispatch Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SwitchBitsetJumptblSound.lean

  Mirrors:
    - `zed/selfhost/codegen/match_gen/interval_set.zed` (models former isp_build_bitmask64, is_eval_bitmask64_o1,
      isp_build_bsearch_flat; helpers refactored)
    - `zed/backend/x64/interval_set.zed` (`x64_emit_is_bitmask64_fn`, `x64i_tag_guard`,
      `x64i_epilogue`)
    - `zed/selfhost/codegen/match_gen.zed` (models former ms_plan_switch, ms_eval_jt_o1,
      ms_eval_bsearch_ologk; helpers refactored)
    - `zed/backend/x64/switch_lut.zed` (`x64_emit_rodata_lut_fn`, `x64_emit_jump_table_fn`,
      `x64_emit_bsearch_fn`)
    - `zed/backend/x64_full/x64_switch_opt.zed` & `x64_switch_tail_helpers.zed`

  Self-contained, zero-import (`Init` only), zero-trust Lean 4.36.0 formalization covering:

    Part 1 — 64-Bit Unsigned Arithmetic & Single-Branch Range-Check Algebra
    Part 2 — 64-Bit Bitset Membership Collapse (`(u64)(x-min) < 64 && ((M >> (x-min)) & 1)`)
    Part 3 — Sorted Distinct-Key Switch Specifications & Linear Dispatch Semantics
    Part 4 — Balanced Binary-Search Decision-Tree Dispatch (3-Way & 2-Way, `O(log K)` Height)
    Part 5 — Dense Offset-Indexed Jump-Table Dispatch & Zero-OOB Memory Safety
    Part 6 — Unified Multi-Strategy Switch Planner, Boxed Tag Guards & `@cryptosafe` CT Select
    Part 7 — Fail-Closed Negative Counterexample & Boundary Necessity Theorems
    Part 8 — Kernel-Checked Executable Positive & Boundary Witnesses

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/SwitchBitsetJumptblSound.lean
-/

namespace ZedVerify.SwitchBitsetJumptblSound

/-! ============================================================================
    Part 1: 64-Bit Unsigned Arithmetic & Single-Branch Range-Check Algebra
    ============================================================================ -/

/-- Exact 64-bit machine word (`uint64_t` / `int64_t` bit pattern). -/
abbrev Word64 := BitVec 64

/-- Signed 64-bit minimum value (`-2^63`). -/
abbrev I64_MIN : Int := -(2 ^ 63 : Int)

/-- Signed 64-bit maximum value (`2^63 - 1`). -/
abbrev I64_MAX : Int := (2 ^ 63 : Int) - 1

/-- Width of a single 64-bit bitset word (`64`). -/
abbrev BITSET64_WIDTH : Nat := 64

/-- Maximum dense jump-table span matching `X64S_K[#maxSpan]` (`4096`). -/
abbrev MAX_DENSE_SPAN : Nat := 4096

/-- Predicate stating that a mathematical integer fits in signed 64-bit two's complement. -/
def InI64Range (v : Int) : Prop :=
  I64_MIN ≤ v ∧ v ≤ I64_MAX

/-- Valid non-wrapping signed window `[kMin, kMin + span)` inside signed `int64_t`. -/
def ValidWindow64 (kMin : Int) (span : Nat) : Prop :=
  InI64Range kMin ∧ span ≤ 2 ^ 63 ∧ kMin + (span : Int) ≤ I64_MAX + 1

theorem word64_toInt_bounds (x : Word64) : I64_MIN ≤ x.toInt ∧ x.toInt ≤ I64_MAX := by
  have h1 : -(2 ^ 63 : Int) ≤ x.toInt := by
    simpa [BitVec.toInt] using x.le_toInt
  have h2 : x.toInt < (2 ^ 63 : Int) := by
    simpa [BitVec.toInt] using x.toInt_lt
  exact ⟨h1, by dsimp only [I64_MAX]; omega⟩

theorem word64_toInt_eq_toNat_or_sub (x : Word64) :
    (x.toNat < 2 ^ 63 ∧ x.toInt = (x.toNat : Int)) ∨
    (2 ^ 63 ≤ x.toNat ∧ x.toInt = (x.toNat : Int) - (2 ^ 64 : Int)) := by
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases h : 2 * x.toNat < 2 ^ 64
  · left
    refine ⟨by omega, by simp [h]⟩
  · right
    refine ⟨by omega, by simp [h]⟩

theorem ofInt64_toInt_eq {v : Int} (hv : InI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rcases hv with ⟨hlo, hhi⟩
  dsimp only [I64_MIN, I64_MAX] at hlo hhi
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  dsimp only
  split <;> omega

theorem word64_sub_toNat_mod (x y : Word64) :
    (x - y).toNat = ((x.toInt - y.toInt) % (2 ^ 64 : Int)).toNat := by
  have hsub : (x - y).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 := by
    simp [BitVec.toNat_sub]
  have hx := word64_toInt_eq_toNat_or_sub x
  have hy := word64_toInt_eq_toNat_or_sub y
  have hxlt : x.toNat < 2 ^ 64 := x.isLt
  have hylt : y.toNat < 2 ^ 64 := y.isLt
  rcases hx with ⟨_, hxi⟩ | ⟨_, hxi⟩ <;> rcases hy with ⟨_, hyi⟩ | ⟨_, hyi⟩ <;>
    rw [hsub, hxi, hyi] <;> omega

/-- Exact 64-bit unsigned subtraction offset equals `(x.toInt - kMin).toNat` when in range. -/
theorem u64_sub_toNat_eq_of_in_range {kMin : Int} {span : Nat}
    (hw : ValidWindow64 kMin span) {x : Word64}
    (hlo : kMin ≤ x.toInt) (hhi : x.toInt < kMin + (span : Int)) :
    (x - BitVec.ofInt 64 kMin).toNat = (x.toInt - kMin).toNat := by
  rcases hw with ⟨hkMin, hspan, _⟩
  have hki : (BitVec.ofInt 64 kMin).toInt = kMin := ofInt64_toInt_eq hkMin
  rw [word64_sub_toNat_mod, hki]
  have hdiff_ge : 0 ≤ x.toInt - kMin := by omega
  have hdiff_lt : x.toInt - kMin < (2 ^ 64 : Int) := by omega
  have hmod : (x.toInt - kMin) % (2 ^ 64 : Int) = x.toInt - kMin :=
    Int.emod_eq_of_lt hdiff_ge hdiff_lt
  rw [hmod]

/-- Fundamental 64-bit single-branch unsigned range check theorem:
    across ALL `2^64` machine words `x`, `(u64)(x - kMin) < span` holds if and only if
    `kMin ≤ x.toInt < kMin + span`, provided `[kMin, kMin + span)` does not wrap `int64_t`. -/
theorem u64_sub_lt_iff_signed_range {kMin : Int} {span : Nat}
    (hw : ValidWindow64 kMin span) (x : Word64) :
    (x - BitVec.ofInt 64 kMin).toNat < span ↔
      (kMin ≤ x.toInt ∧ x.toInt < kMin + (span : Int)) := by
  rcases hw with ⟨hkMin, hspan, htop⟩
  have hki : (BitVec.ofInt 64 kMin).toInt = kMin := ofInt64_toInt_eq hkMin
  have hxb := word64_toInt_bounds x
  rcases hkMin with ⟨hklo, hkhi⟩
  dsimp only [I64_MIN, I64_MAX] at hklo hkhi htop hxb
  constructor
  · intro hlt
    rw [word64_sub_toNat_mod, hki] at hlt
    by_cases hge : kMin ≤ x.toInt
    · have hdiff_ge : 0 ≤ x.toInt - kMin := by omega
      have hdiff_lt : x.toInt - kMin < (2 ^ 64 : Int) := by omega
      have hmod : (x.toInt - kMin) % (2 ^ 64 : Int) = x.toInt - kMin :=
        Int.emod_eq_of_lt hdiff_ge hdiff_lt
      rw [hmod] at hlt
      exact ⟨hge, by omega⟩
    · have hwrap_ge : 0 ≤ (x.toInt - kMin) + (2 ^ 64 : Int) := by omega
      have hwrap_lt : (x.toInt - kMin) + (2 ^ 64 : Int) < (2 ^ 64 : Int) := by omega
      have hmod : (x.toInt - kMin) % (2 ^ 64 : Int) = (x.toInt - kMin) + (2 ^ 64 : Int) := by
        have h1 : (x.toInt - kMin) % (2 ^ 64 : Int) =
            ((x.toInt - kMin) + (2 ^ 64 : Int)) % (2 ^ 64 : Int) := by
          omega
        rw [h1, Int.emod_eq_of_lt hwrap_ge hwrap_lt]
      rw [hmod] at hlt
      omega
  · rintro ⟨hlo, hhi⟩
    have heq := u64_sub_toNat_eq_of_in_range ⟨⟨hklo, hkhi⟩, hspan, htop⟩ hlo hhi
    rw [heq]
    omega

/-- Specialization of the unsigned range check to `BitVec.ult` for a 64-bit bitset window. -/
theorem u64_sub_ult64_iff_signed_range {kMin : Int}
    (hw : ValidWindow64 kMin BITSET64_WIDTH) (x : Word64) :
    ((x - BitVec.ofInt 64 kMin) < 64#64) ↔
      (kMin ≤ x.toInt ∧ x.toInt < kMin + 64) := by
  have hlt_iff : ((x - BitVec.ofInt 64 kMin) < 64#64) ↔
      (x - BitVec.ofInt 64 kMin).toNat < 64 := by
    simp [BitVec.lt_def]
  rw [hlt_iff]
  exact u64_sub_lt_iff_signed_range hw x

/-- Bridge from `BitVec.ult` to `.toNat < n`. -/
theorem u64_lt_nat_iff (a : Word64) {n : Nat} (hn : n < 2 ^ 64) :
    (a < BitVec.ofNat 64 n) ↔ a.toNat < n := by
  simp [BitVec.lt_def, Nat.mod_eq_of_lt hn]

/-! ============================================================================
    Part 2: 64-Bit Bitset Membership Collapse
            `(u64)(x - min) < 64 && ((M >>> (x - min)) &&& 1) == 1`
    ============================================================================ -/

/-- Hardware-faithful 64-bit bitset membership probe matching `x64_emit_is_bitmask64_fn`:
    `d = x - kMin; (u64)d < 64 && ((mask >>> d) & 1) == 1`. -/
def evalBitset64 (kMin : Word64) (mask : Word64) (x : Word64) : Bool :=
  let d := x - kMin
  decide (d < 64#64) && (((mask >>> d) &&& 1#64) == 1#64)

/-- Negated 64-bit bitset probe matching `x64i_epilogue(..., negated := true)` (`xor eax, 1`). -/
def evalBitset64Neg (kMin : Word64) (mask : Word64) (negated : Bool) (x : Word64) : Bool :=
  let hit := evalBitset64 kMin mask x
  if negated then !hit else hit

/-- Helper lemma: `(((mask >>> d) &&& 1#64) == 1#64)` equals `mask.getLsbD d.toNat`. -/
theorem shr_and_one_eq_getLsbD (mask d : Word64) :
    (((mask >>> d) &&& 1#64) == 1#64) = mask.getLsbD d.toNat := by
  have h1 : ((mask >>> d) &&& 1#64) = if mask.getLsbD d.toNat then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hshr : (mask >>> d).getLsbD i = mask.getLsbD (d.toNat + i) := by
      simp [BitVec.getLsbD_ushiftRight]
    rw [BitVec.getLsbD_and, hshr]
    cases i with
    | zero =>
      cases hbit : mask.getLsbD d.toNat <;> simp
    | succ k =>
      cases hbit : mask.getLsbD d.toNat <;> simp
  rw [h1]
  cases mask.getLsbD d.toNat <;> rfl

/-- Equivalent bit-indexing form of `evalBitset64`. -/
theorem evalBitset64_eq_getLsbD (kMin mask x : Word64) :
    evalBitset64 kMin mask x =
      (decide ((x - kMin).toNat < 64) && mask.getLsbD (x - kMin).toNat) := by
  unfold evalBitset64
  dsimp only
  rw [shr_and_one_eq_getLsbD]
  have hlt : decide (x - kMin < 64#64) = decide ((x - kMin).toNat < 64) := by
    by_cases h : (x - kMin).toNat < 64
    · have h' : x - kMin < 64#64 := by rw [BitVec.lt_def]; exact h
      rw [decide_eq_true h', decide_eq_true h]
    · have h' : ¬ (x - kMin < 64#64) := by rw [BitVec.lt_def]; exact h
      rw [decide_eq_false h', decide_eq_false h]
  rw [hlt]

/-- Builds the 64-bit membership bitmask for a list of signed integer keys relative to `kMin`. -/
def buildBitmask64 (kMin : Int) : List Int → Word64
  | [] => 0#64
  | k :: ks =>
    let rest := buildBitmask64 kMin ks
    if kMin ≤ k ∧ k < kMin + 64 then
      rest ||| (1#64 <<< (k - kMin).toNat)
    else
      rest

/-- Bit-level characterization of `(1#64 <<< s).getLsbD b`. -/
theorem one_shl_getLsbD {s b : Nat} (hb : b < 64) :
    (1#64 <<< s).getLsbD b = decide (b = s) := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [hb, decide_true, Bool.true_and]
  by_cases hlt : b < s
  · have hbs : b ≠ s := by omega
    simp [hlt, hbs]
  · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
    cases h : b - s with
    | zero =>
      have hbs : b = s := by omega
      rw [decide_eq_true hbs]
      decide
    | succ k =>
      have hbs : b ≠ s := by omega
      rw [decide_eq_false hbs]
      simp [BitVec.getLsbD_one]

/-- Exact bit-level soundness of `buildBitmask64`: bit `b < 64` is set iff `kMin + b ∈ keys`. -/
theorem buildBitmask64_getLsbD_iff (kMin : Int) (keys : List Int) {b : Nat} (hb : b < 64) :
    (buildBitmask64 kMin keys).getLsbD b = keys.any (fun k => k == kMin + (b : Int)) := by
  induction keys with
  | nil =>
    simp [buildBitmask64]
  | cons k ks ih =>
    unfold buildBitmask64
    simp only [List.any_cons]
    by_cases hr : kMin ≤ k ∧ k < kMin + 64
    · simp only [hr, and_self, ↓reduceIte, BitVec.getLsbD_or, ih, one_shl_getLsbD hb]
      have hbeq : decide (b = (k - kMin).toNat) = (k == kMin + (b : Int)) := by
        by_cases heq : k = kMin + (b : Int)
        · have hbn : b = (k - kMin).toNat := by omega
          rw [decide_eq_true hbn, beq_iff_eq.mpr heq]
        · have hbn : b ≠ (k - kMin).toNat := by omega
          rw [decide_eq_false hbn, beq_eq_false_iff_ne.mpr heq]
      rw [hbeq, Bool.or_comm]
    · simp only [hr, ↓reduceIte, ih]
      have hne : (k == kMin + (b : Int)) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        apply hr
        omega
      rw [hne, Bool.false_or]

/-- **Main Theorem 1 (64-Bit Bitset Membership Collapse Soundness)**:
    Whenever `[kMin, kMin + 64)` does not wrap `int64_t` and every key in `keys` lies in
    `[kMin, kMin + 64)`, the single-word hardware probe
    `(u64)(x - kMin) < 64 && ((M >>> (x - kMin)) & 1) == 1`
    is identically equal to `keys.any (· == x.toInt)` across ALL `2^64` machine words `x`. -/
theorem evalBitset64_build_eq_mem {kMin : Int} {keys : List Int}
    (hw : ValidWindow64 kMin BITSET64_WIDTH)
    (hkeys : ∀ k ∈ keys, kMin ≤ k ∧ k < kMin + 64)
    (x : Word64) :
    evalBitset64 (BitVec.ofInt 64 kMin) (buildBitmask64 kMin keys) x =
      keys.any (fun k => k == x.toInt) := by
  rw [evalBitset64_eq_getLsbD]
  by_cases hin : kMin ≤ x.toInt ∧ x.toInt < kMin + 64
  · have hlt : (x - BitVec.ofInt 64 kMin).toNat < 64 :=
      (u64_sub_lt_iff_signed_range hw x).mpr hin
    have hdiff : (x - BitVec.ofInt 64 kMin).toNat = (x.toInt - kMin).toNat :=
      u64_sub_toNat_eq_of_in_range hw hin.1 hin.2
    simp only [hlt, decide_true, Bool.true_and]
    rw [buildBitmask64_getLsbD_iff kMin keys hlt, hdiff]
    have hx_eq : kMin + ((x.toInt - kMin).toNat : Int) = x.toInt := by omega
    rw [hx_eq]
  · have hnlt : ¬ ((x - BitVec.ofInt 64 kMin).toNat < 64) := by
      intro hlt
      exact hin ((u64_sub_lt_iff_signed_range hw x).mp hlt)
    simp only [hnlt, decide_false, Bool.false_and]
    symm
    rw [List.any_eq_false]
    intro k hk hbeq
    have heq : k = x.toInt := beq_iff_eq.mp hbeq
    apply hin
    rw [← heq]
    exact hkeys k hk

/-- Negated 64-bit bitset soundness (`x64i_epilogue(..., negated := true)`). -/
theorem evalBitset64Neg_build_eq {kMin : Int} {keys : List Int}
    (hw : ValidWindow64 kMin BITSET64_WIDTH)
    (hkeys : ∀ k ∈ keys, kMin ≤ k ∧ k < kMin + 64)
    (negated : Bool) (x : Word64) :
    evalBitset64Neg (BitVec.ofInt 64 kMin) (buildBitmask64 kMin keys) negated x =
      (if negated then !keys.any (fun k => k == x.toInt) else keys.any (fun k => k == x.toInt)) := by
  unfold evalBitset64Neg
  rw [evalBitset64_build_eq_mem hw hkeys x]

/-! ### 32-Bit Half-Word Split (`isp_build_bitmask64` & `x64_emit_is_bitmask64_fn`) -/

/-- Reassembles `(mask_lo, mask_hi)` 32-bit halves into a 64-bit mask, matching
    `x64i_mov_rax_pair(b2, mask_lo, mask_hi)` in `zed/backend/x64/interval_set.zed`. -/
def reassembleMask64 (lo32 hi32 : BitVec 32) : Word64 :=
  (BitVec.zeroExtend 64 lo32) ||| ((BitVec.zeroExtend 64 hi32) <<< 32)

/-- Splits a 64-bit mask into `(mask_lo, mask_hi)` 32-bit halves. -/
def splitMask64 (m : Word64) : BitVec 32 × BitVec 32 :=
  (BitVec.truncate 32 m, BitVec.truncate 32 (m >>> 32))

theorem reassemble_splitMask64 (m : Word64) :
    reassembleMask64 (splitMask64 m).1 (splitMask64 m).2 = m := by
  unfold reassembleMask64 splitMask64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h32 : i < 32
  · simp [hi, h32]
  · have hge : 32 ≤ i := by omega
    have hsub32 : i - 32 < 32 := by omega
    have hsub64 : i - 32 < 64 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [hi, h32, hge, hsub32, hsub64, hadd]

theorem evalBitset64_split_reassemble (kMin m x : Word64) :
    evalBitset64 kMin (reassembleMask64 (splitMask64 m).1 (splitMask64 m).2) x =
      evalBitset64 kMin m x := by
  rw [reassemble_splitMask64]

/-! ### Closed-Interval List Bitset Collapse (`zed/selfhost/codegen/match_gen/interval_set.zed`) -/

/-- Closed integer interval `[lo, hi]` (`lo ≤ x ≤ hi`). -/
structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Reference membership predicate for a list of closed intervals. -/
def evalIntervals (ivs : List Interval) (x : Int) : Bool :=
  ivs.any (fun iv => decide (iv.lo ≤ x ∧ x ≤ iv.hi))

/-- Helper: sets bits `[s, s + len)` in a 64-bit mask. -/
def setBitRange64 (s : Nat) : Nat → Word64
  | 0 => 0#64
  | n + 1 => (setBitRange64 s n) ||| (1#64 <<< (s + n))

theorem setBitRange64_getLsbD {s len b : Nat} (hb : b < 64) :
    (setBitRange64 s len).getLsbD b = decide (s ≤ b ∧ b < s + len) := by
  induction len with
  | zero =>
    simp [setBitRange64]
  | succ n ih =>
    simp only [setBitRange64, BitVec.getLsbD_or, ih, one_shl_getLsbD hb]
    by_cases h : s ≤ b ∧ b < s + (n + 1)
    · by_cases hn : b < s + n
      · have h1 : s ≤ b ∧ b < s + n := ⟨h.1, hn⟩
        simp [h, h1]
      · have heq : b = s + n := by omega
        simp [heq]
    · have h1 : ¬ (s ≤ b ∧ b < s + n) := by omega
      have hne : b ≠ s + n := by omega
      simp [h, h1, hne]

/-- Builds a 64-bit bitmask from a list of closed intervals relative to `kMin`. -/
def buildIntervalMask64 (kMin : Int) : List Interval → Word64
  | [] => 0#64
  | iv :: rest =>
    let tail := buildIntervalMask64 kMin rest
    if kMin ≤ iv.lo ∧ iv.lo ≤ iv.hi ∧ iv.hi < kMin + 64 then
      let s := (iv.lo - kMin).toNat
      let len := (iv.hi - iv.lo).toNat + 1
      tail ||| setBitRange64 s len
    else
      tail

theorem buildIntervalMask64_getLsbD (kMin : Int) (ivs : List Interval) {b : Nat} (hb : b < 64)
    (hvalid : ∀ iv ∈ ivs, kMin ≤ iv.lo ∧ iv.lo ≤ iv.hi ∧ iv.hi < kMin + 64) :
    (buildIntervalMask64 kMin ivs).getLsbD b = evalIntervals ivs (kMin + (b : Int)) := by
  induction ivs with
  | nil =>
    simp [buildIntervalMask64, evalIntervals]
  | cons iv rest ih =>
    have hiv := hvalid iv (List.mem_cons_self ..)
    have hrest : ∀ j ∈ rest, kMin ≤ j.lo ∧ j.lo ≤ j.hi ∧ j.hi < kMin + 64 :=
      fun j hj => hvalid j (List.mem_cons_of_mem _ hj)
    simp only [buildIntervalMask64, hiv, and_self, ↓reduceIte, BitVec.getLsbD_or,
               ih hrest, setBitRange64_getLsbD hb, evalIntervals, List.any_cons]
    have hcond :
        decide ((iv.lo - kMin).toNat ≤ b ∧ b < (iv.lo - kMin).toNat + ((iv.hi - iv.lo).toNat + 1)) =
        decide (iv.lo ≤ kMin + (b : Int) ∧ kMin + (b : Int) ≤ iv.hi) := by
      by_cases h : iv.lo ≤ kMin + (b : Int) ∧ kMin + (b : Int) ≤ iv.hi
      · have h' : (iv.lo - kMin).toNat ≤ b ∧
            b < (iv.lo - kMin).toNat + ((iv.hi - iv.lo).toNat + 1) := by omega
        rw [decide_eq_true h, decide_eq_true h']
      · have h' : ¬ ((iv.lo - kMin).toNat ≤ b ∧
            b < (iv.lo - kMin).toNat + ((iv.hi - iv.lo).toNat + 1)) := by omega
        rw [decide_eq_false h, decide_eq_false h']
    rw [hcond, Bool.or_comm]

/-- **Main Theorem 2 (64-Bit Interval-Set Bitmask Collapse Soundness)**:
    `evalBitset64` on `buildIntervalMask64` matches `evalIntervals` across all `2^64` words. -/
theorem evalBitset64_intervals_eq {kMin : Int} {ivs : List Interval}
    (hw : ValidWindow64 kMin BITSET64_WIDTH)
    (hvalid : ∀ iv ∈ ivs, kMin ≤ iv.lo ∧ iv.lo ≤ iv.hi ∧ iv.hi < kMin + 64)
    (x : Word64) :
    evalBitset64 (BitVec.ofInt 64 kMin) (buildIntervalMask64 kMin ivs) x =
      evalIntervals ivs x.toInt := by
  rw [evalBitset64_eq_getLsbD]
  by_cases hin : kMin ≤ x.toInt ∧ x.toInt < kMin + 64
  · have hlt : (x - BitVec.ofInt 64 kMin).toNat < 64 :=
      (u64_sub_lt_iff_signed_range hw x).mpr hin
    have hdiff : (x - BitVec.ofInt 64 kMin).toNat = (x.toInt - kMin).toNat :=
      u64_sub_toNat_eq_of_in_range hw hin.1 hin.2
    simp only [hlt, decide_true, Bool.true_and]
    rw [buildIntervalMask64_getLsbD kMin ivs hlt hvalid, hdiff]
    have hx_eq : kMin + ((x.toInt - kMin).toNat : Int) = x.toInt := by omega
    rw [hx_eq]
  · have hnlt : ¬ ((x - BitVec.ofInt 64 kMin).toNat < 64) :=
      fun hlt => hin ((u64_sub_lt_iff_signed_range hw x).mp hlt)
    simp only [hnlt, decide_false, Bool.false_and]
    symm
    unfold evalIntervals
    rw [List.any_eq_false]
    intro iv hiv hdec
    have hbounds := hvalid iv hiv
    have hmem : iv.lo ≤ x.toInt ∧ x.toInt ≤ iv.hi := of_decide_eq_true hdec
    apply hin
    omega

/-! ============================================================================
    Part 3: Sorted Distinct-Key Switch Specifications & Linear Dispatch Semantics
    ============================================================================ -/

/-- A single switch arm pairing an integer key with a target label/payload of type `α`. -/
structure SwitchArm (α : Type) where
  key : Int
  tgt : α
  deriving DecidableEq, Repr

/-- Reference sequential linear compare-chain switch semantics (first match wins). -/
def evalLinear {α : Type} (arms : List (SwitchArm α)) (defTgt : α) (k : Int) : α :=
  match arms with
  | [] => defTgt
  | a :: rest => if k == a.key then a.tgt else evalLinear rest defTgt k

/-- All keys in the switch arm list are pairwise distinct. -/
def NoDupKeys {α : Type} (arms : List (SwitchArm α)) : Prop :=
  (arms.map SwitchArm.key).Nodup

/-- Keys in the switch arm list are strictly increasing (`a_0.key < a_1.key < ...`). -/
def StrictlyAsc {α : Type} : List (SwitchArm α) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.key < b.key ∧ StrictlyAsc (b :: rest)

/-- Decidable strict-ascending check. -/
def isStrictlyAsc {α : Type} : List (SwitchArm α) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.key < b.key) && isStrictlyAsc (b :: rest)

theorem isStrictlyAsc_iff {α : Type} (arms : List (SwitchArm α)) :
    isStrictlyAsc arms = true ↔ StrictlyAsc arms := by
  induction arms with
  | nil => simp [isStrictlyAsc, StrictlyAsc]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isStrictlyAsc, StrictlyAsc]
    | cons b tail =>
      simp only [isStrictlyAsc, StrictlyAsc, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

/-- Every element in the tail of a strictly ascending list has a key strictly greater than the head. -/
theorem strictlyAsc_head_lt_mem {α : Type} {a : SwitchArm α} {rest : List (SwitchArm α)}
    (hs : StrictlyAsc (a :: rest)) :
    ∀ b ∈ rest, a.key < b.key := by
  induction rest generalizing a with
  | nil => intro b hb; cases hb
  | cons c tail ih =>
    rcases hs with ⟨hlt, htail⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hlt
    · exact Int.lt_trans hlt (ih htail b hmem)

/-- Strictly ascending arm lists always have distinct keys. -/
theorem strictlyAsc_noDupKeys {α : Type} {arms : List (SwitchArm α)}
    (hs : StrictlyAsc arms) : NoDupKeys arms := by
  induction arms with
  | nil => simp [NoDupKeys]
  | cons a rest ih =>
    cases rest with
    | nil => simp [NoDupKeys]
    | cons b tail =>
      rcases hs with ⟨hlt, htail⟩
      have ih' : NoDupKeys (b :: tail) := ih htail
      unfold NoDupKeys at ih' ⊢
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨c, hc, hkeq⟩
      have hgt : a.key < c.key := strictlyAsc_head_lt_mem (a := a) (rest := b :: tail) ⟨hlt, htail⟩ c hc
      omega

/-- If `k` does not appear among any arm keys, `evalLinear` returns `defTgt`. -/
theorem evalLinear_not_mem {α : Type} {arms : List (SwitchArm α)} {defTgt : α} {k : Int}
    (hnot : ∀ a ∈ arms, a.key ≠ k) :
    evalLinear arms defTgt k = defTgt := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    have hne : a.key ≠ k := hnot a (List.mem_cons_self ..)
    have hbeq : (k == a.key) = false := by
      rw [beq_eq_false_iff_ne]
      exact Ne.symm hne
    simp only [evalLinear, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun b hb => hnot b (List.mem_cons_of_mem _ hb))

/-- Under `NoDupKeys`, looking up an arm's key returns that arm's target. -/
theorem evalLinear_mem_of_noDup {α : Type} {arms : List (SwitchArm α)} {defTgt : α}
    (hnd : NoDupKeys arms) {a : SwitchArm α} (ha : a ∈ arms) :
    evalLinear arms defTgt a.key = a.tgt := by
  induction arms with
  | nil => cases ha
  | cons b rest ih =>
    unfold NoDupKeys at hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hbnot, hndRest⟩
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp [evalLinear]
    · have hne : a.key ≠ b.key := by
        intro heq
        apply hbnot
        rw [List.mem_map]
        exact ⟨a, hmem, heq⟩
      have hbeq : (a.key == b.key) = false := by
        rw [beq_eq_false_iff_ne]
        exact hne
      simp only [evalLinear, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih hndRest hmem

/-- Decomposition of `evalLinear` across list concatenation `xs ++ ys` when `k` is absent from `ys`. -/
theorem evalLinear_append_left {α : Type} {xs ys : List (SwitchArm α)} {defTgt : α} {k : Int}
    (hnot : ∀ b ∈ ys, b.key ≠ k) :
    evalLinear (xs ++ ys) defTgt k = evalLinear xs defTgt k := by
  induction xs with
  | nil =>
    simp only [List.nil_append, evalLinear]
    exact evalLinear_not_mem hnot
  | cons a rest ih =>
    simp only [List.cons_append, evalLinear]
    by_cases heq : (k == a.key) = true
    · simp [heq]
    · simp [heq, ih]

/-- Decomposition of `evalLinear` across list concatenation `xs ++ ys` when `k` is absent from `xs`. -/
theorem evalLinear_append_right {α : Type} {xs ys : List (SwitchArm α)} {defTgt : α} {k : Int}
    (hnot : ∀ a ∈ xs, a.key ≠ k) :
    evalLinear (xs ++ ys) defTgt k = evalLinear ys defTgt k := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hne : a.key ≠ k := hnot a (List.mem_cons_self ..)
    have hbeq : (k == a.key) = false := by
      rw [beq_eq_false_iff_ne]
      exact Ne.symm hne
    simp only [List.cons_append, evalLinear, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun b hb => hnot b (List.mem_cons_of_mem _ hb))

/-- Strictly ascending split lemma: splitting `xs ++ [m] ++ ys` yields strictly ascending halves
    and strict key ordering `∀ a ∈ xs, a.key < m.key` and `∀ b ∈ ys, m.key < b.key`. -/
theorem strictlyAsc_split {α : Type} {xs ys : List (SwitchArm α)} {m : SwitchArm α}
    (hs : StrictlyAsc (xs ++ m :: ys)) :
    StrictlyAsc xs ∧ StrictlyAsc ys ∧
      (∀ a ∈ xs, a.key < m.key) ∧ (∀ b ∈ ys, m.key < b.key) := by
  induction xs with
  | nil =>
    simp only [List.nil_append] at hs
    refine ⟨trivial, ?_, fun _ h => False.elim (List.not_mem_nil h), strictlyAsc_head_lt_mem hs⟩
    cases ys with
    | nil => trivial
    | cons b tail => exact hs.2
  | cons a rest ih =>
    simp only [List.cons_append] at hs
    have hrest_asc : StrictlyAsc (rest ++ m :: ys) := by
      cases h : rest ++ m :: ys with
      | nil => trivial
      | cons c tail =>
        rw [h] at hs
        exact hs.2
    have hhead_lt : ∀ z ∈ rest ++ m :: ys, a.key < z.key :=
      strictlyAsc_head_lt_mem hs
    rcases ih hrest_asc with ⟨hxs, hys, hleft, hright⟩
    refine ⟨?_, hys, ?_, hright⟩
    · cases rest with
      | nil => trivial
      | cons r rtail =>
        exact ⟨hhead_lt r (by simp), hxs⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hhead_lt m (by simp)
      · exact hleft z hmem

/-- Order-independence of `evalLinear` under `NoDupKeys`: any two distinct-key arm lists with
    identical elements produce the same dispatch target for every key `k`. -/
theorem evalLinear_eq_of_same_elems {α : Type} {xs ys : List (SwitchArm α)} {defTgt : α}
    (hndx : NoDupKeys xs) (hndy : NoDupKeys ys)
    (hsame : ∀ a, a ∈ xs ↔ a ∈ ys) (k : Int) :
    evalLinear xs defTgt k = evalLinear ys defTgt k := by
  by_cases hex : ∃ a ∈ xs, a.key = k
  · rcases hex with ⟨a, hax, hkeq⟩
    have hay : a ∈ ys := (hsame a).mp hax
    rw [← hkeq, evalLinear_mem_of_noDup hndx hax, evalLinear_mem_of_noDup hndy hay]
  · have hnotx : ∀ a ∈ xs, a.key ≠ k := fun a hax heq => hex ⟨a, hax, heq⟩
    have hnoty : ∀ a ∈ ys, a.key ≠ k := fun a hay heq => hex ⟨a, (hsame a).mpr hay, heq⟩
    rw [evalLinear_not_mem hnotx, evalLinear_not_mem hnoty]

/-! ### Switch Bitset Collapse Theorem (Single-Target & Hot-Target Partition) -/

/-- Helper: when every arm targets `hitTgt`, `evalLinear` reduces to key-membership test. -/
theorem evalLinear_same_target_eq_any {α : Type}
    (arms : List (SwitchArm α)) (hitTgt defTgt : α) (k : Int)
    (hsame : ∀ a ∈ arms, a.tgt = hitTgt) :
    (if (arms.map SwitchArm.key).any (fun ak => ak == k) then hitTgt else defTgt) =
      evalLinear arms defTgt k := by
  induction arms with
  | nil => simp [evalLinear]
  | cons a rest ih =>
    have ha_tgt : a.tgt = hitTgt := hsame a (List.mem_cons_self ..)
    have hrest_tgt : ∀ b ∈ rest, b.tgt = hitTgt :=
      fun b hb => hsame b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.any_cons, evalLinear]
    by_cases heq : k = a.key
    · have h1 : (a.key == k) = true := by simp [heq]
      have h2 : (k == a.key) = true := by simp [heq]
      simp [h1, h2, ha_tgt]
    · have h1 : (a.key == k) = false := by rw [beq_eq_false_iff_ne]; exact Ne.symm heq
      have h2 : (k == a.key) = false := by rw [beq_eq_false_iff_ne]; exact heq
      simp only [h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest_tgt

/-- **Main Theorem 3 (Single-Target Switch Bitset Collapse)**:
    If every arm in `arms` branches to the same target `hitTgt` and all keys lie in
    `[kMin, kMin + 64)` (non-wrapping in `int64_t`), collapsing the entire switch into a single
    64-bit bitset test is identically equal to `evalLinear` across all `2^64` words. -/
theorem evalLinear_same_target_eq_bitset64 {α : Type}
    {arms : List (SwitchArm α)} {hitTgt defTgt : α} {kMin : Int}
    (hw : ValidWindow64 kMin BITSET64_WIDTH)
    (hsame : ∀ a ∈ arms, a.tgt = hitTgt)
    (hwin : ∀ a ∈ arms, kMin ≤ a.key ∧ a.key < kMin + 64)
    (x : Word64) :
    (if evalBitset64 (BitVec.ofInt 64 kMin) (buildBitmask64 kMin (arms.map SwitchArm.key)) x
     then hitTgt else defTgt) =
      evalLinear arms defTgt x.toInt := by
  have hkeys : ∀ k ∈ arms.map SwitchArm.key, kMin ≤ k ∧ k < kMin + 64 := by
    intro k hk
    rw [List.mem_map] at hk
    rcases hk with ⟨a, ha, rfl⟩
    exact hwin a ha
  rw [evalBitset64_build_eq_mem hw hkeys x]
  exact evalLinear_same_target_eq_any arms hitTgt defTgt x.toInt hsame

/-- **Main Theorem 4 (Multi-Arm Hot-Target Bitset Peeling)**:
    Given a distinct-key switch `arms`, peeling out a hot target `hitTgt` whose keys all lie in
    `[kMin, kMin + 64)` into a front-end 64-bit bitset test followed by linear dispatch on the
    remaining arms is identically equal to `evalLinear arms defTgt x.toInt` across all `2^64` words. -/
theorem evalLinear_peel_bitset64_sound {α : Type} [DecidableEq α]
    {arms : List (SwitchArm α)} {hitTgt defTgt : α} {kMin : Int}
    (hnd : NoDupKeys arms)
    (hw : ValidWindow64 kMin BITSET64_WIDTH)
    (hwin : ∀ a ∈ arms, a.tgt = hitTgt → kMin ≤ a.key ∧ a.key < kMin + 64)
    (x : Word64) :
    let hotArms := arms.filter (fun a => a.tgt == hitTgt)
    let coldArms := arms.filter (fun a => !(a.tgt == hitTgt))
    let mask := buildBitmask64 kMin (hotArms.map SwitchArm.key)
    (if evalBitset64 (BitVec.ofInt 64 kMin) mask x
     then hitTgt
     else evalLinear coldArms defTgt x.toInt) =
      evalLinear arms defTgt x.toInt := by
  intro hotArms coldArms mask
  have hhot_win : ∀ k ∈ hotArms.map SwitchArm.key, kMin ≤ k ∧ k < kMin + 64 := by
    intro k hk
    rw [List.mem_map] at hk
    rcases hk with ⟨a, ha, rfl⟩
    simp only [hotArms, List.mem_filter, beq_iff_eq] at ha
    exact hwin a ha.1 ha.2
  have hprobe : evalBitset64 (BitVec.ofInt 64 kMin) mask x =
      (hotArms.map SwitchArm.key).any (fun k => k == x.toInt) :=
    evalBitset64_build_eq_mem hw hhot_win x
  rw [hprobe]
  by_cases hhit : (hotArms.map SwitchArm.key).any (fun k => k == x.toInt) = true
  · simp only [hhit, ↓reduceIte]
    rw [List.any_eq_true] at hhit
    rcases hhit with ⟨k, hk, hkeq⟩
    rw [beq_iff_eq] at hkeq
    rw [List.mem_map] at hk
    rcases hk with ⟨a, ha, rfl⟩
    simp only [hotArms, List.mem_filter, beq_iff_eq] at ha
    rw [← hkeq, evalLinear_mem_of_noDup hnd ha.1, ha.2]
  · have hfalse : (hotArms.map SwitchArm.key).any (fun k => k == x.toInt) = false :=
      Bool.eq_false_iff.mpr hhit
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    by_cases hex : ∃ a ∈ arms, a.key = x.toInt
    · rcases hex with ⟨a, ha, hkeq⟩
      have hne_tgt : a.tgt ≠ hitTgt := by
        intro heq_tgt
        have hmem_hot : a ∈ hotArms := by
          simp [hotArms, List.mem_filter, ha, heq_tgt]
        have htrue : (hotArms.map SwitchArm.key).any (fun k => k == x.toInt) = true := by
          rw [List.any_eq_true]
          exact ⟨a.key, List.mem_map.mpr ⟨a, hmem_hot, rfl⟩, by simp [hkeq]⟩
        rw [hfalse] at htrue
        cases htrue
      have hmem_cold : a ∈ coldArms := by
        simp [coldArms, List.mem_filter, ha, hne_tgt]
      have hnd_cold : NoDupKeys coldArms := by
        unfold NoDupKeys at hnd ⊢
        have hsub : (coldArms.map SwitchArm.key).Sublist (arms.map SwitchArm.key) :=
          List.Sublist.map SwitchArm.key List.filter_sublist
        exact List.Sublist.nodup hsub hnd
      rw [← hkeq, evalLinear_mem_of_noDup hnd_cold hmem_cold, evalLinear_mem_of_noDup hnd ha]
    · have hnot_all : ∀ a ∈ arms, a.key ≠ x.toInt := fun a ha heq => hex ⟨a, ha, heq⟩
      have hnot_cold : ∀ a ∈ coldArms, a.key ≠ x.toInt := by
        intro a ha
        simp only [coldArms, List.mem_filter] at ha
        exact hnot_all a ha.1
      rw [evalLinear_not_mem hnot_cold, evalLinear_not_mem hnot_all]

/-! ### Verified Insertion Sort for Switch Arms -/

/-- Inserts a switch arm into a strictly ascending list by key. -/
def insertArm {α : Type} (a : SwitchArm α) : List (SwitchArm α) → List (SwitchArm α)
  | [] => [a]
  | b :: rest =>
    if a.key < b.key then a :: b :: rest
    else b :: insertArm a rest

/-- Insertion sort on switch arms by ascending key. -/
def sortArms {α : Type} : List (SwitchArm α) → List (SwitchArm α)
  | [] => []
  | a :: rest => insertArm a (sortArms rest)

theorem mem_insertArm {α : Type} (a x : SwitchArm α) (xs : List (SwitchArm α)) :
    x ∈ insertArm a xs ↔ x = a ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertArm]
  | cons b rest ih =>
    unfold insertArm
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_sortArms {α : Type} (x : SwitchArm α) (xs : List (SwitchArm α)) :
    x ∈ sortArms xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortArms]
  | cons a rest ih =>
    simp only [sortArms, mem_insertArm, List.mem_cons, ih]

theorem insertArm_strictlyAsc {α : Type} {a : SwitchArm α} {xs : List (SwitchArm α)}
    (hs : StrictlyAsc xs) (hfresh : ∀ b ∈ xs, b.key ≠ a.key) :
    StrictlyAsc (insertArm a xs) := by
  induction xs with
  | nil => trivial
  | cons b rest ih =>
    unfold insertArm
    split
    · rename_i hlt
      exact ⟨hlt, hs⟩
    · rename_i hge
      have hne : b.key ≠ a.key := hfresh b (List.mem_cons_self ..)
      have hblt : b.key < a.key := by omega
      cases rest with
      | nil =>
        simp only [insertArm]
        exact ⟨hblt, trivial⟩
      | cons c tail =>
        have htail_fresh : ∀ z ∈ c :: tail, z.key ≠ a.key :=
          fun z hz => hfresh z (List.mem_cons_of_mem _ hz)
        have hrec := ih hs.2 htail_fresh
        unfold insertArm at hrec ⊢
        by_cases hac : a.key < c.key
        · simp only [hac, ↓reduceIte] at hrec ⊢
          exact ⟨hblt, hrec⟩
        · simp only [hac, ↓reduceIte] at hrec ⊢
          exact ⟨hs.1, hrec⟩

theorem sortArms_strictlyAsc {α : Type} {xs : List (SwitchArm α)} (hnd : NoDupKeys xs) :
    StrictlyAsc (sortArms xs) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    unfold NoDupKeys at hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnot, hndRest⟩
    refine insertArm_strictlyAsc (ih hndRest) ?_
    intro b hb heq
    have hb' : b ∈ rest := (mem_sortArms b rest).mp hb
    apply hnot
    exact List.mem_map.mpr ⟨b, hb', heq⟩

/-- Sorting a distinct-key switch preserves `evalLinear` identically for every key `k`. -/
theorem evalLinear_sortArms_eq {α : Type} {xs : List (SwitchArm α)} {defTgt : α}
    (hnd : NoDupKeys xs) (k : Int) :
    evalLinear (sortArms xs) defTgt k = evalLinear xs defTgt k := by
  have hs : StrictlyAsc (sortArms xs) := sortArms_strictlyAsc hnd
  have hndS : NoDupKeys (sortArms xs) := strictlyAsc_noDupKeys hs
  exact evalLinear_eq_of_same_elems hndS hnd (fun a => mem_sortArms a xs) k

/-! ============================================================================
    Part 4: Balanced Binary-Search Decision-Tree Dispatch (3-Way & 2-Way)
    ============================================================================ -/

/-- Three-way balanced binary-search decision tree (`< / == / >`), matching
    `x64_emit_bsearch_fn`, `arm64_emit_bsearch_fn`, and `wasm_emit_bsearch_module`. -/
inductive BSearchTree (α : Type) where
  | leaf (tgt : α)
  | node (pivot : Int) (hitTgt : α) (ltBranch : BSearchTree α) (gtBranch : BSearchTree α)
  deriving DecidableEq, Repr

/-- Evaluates a 3-way binary-search decision tree on scrutinee `k`. -/
def evalBSearch {α : Type} : BSearchTree α → Int → α
  | .leaf tgt, _ => tgt
  | .node pivot hitTgt l r, k =>
    if k < pivot then evalBSearch l k
    else if k == pivot then hitTgt
    else evalBSearch r k

/-- Height (maximum number of key comparisons along any path) of a `BSearchTree`. -/
def treeHeight {α : Type} : BSearchTree α → Nat
  | .leaf _ => 0
  | .node _ _ l r => 1 + max (treeHeight l) (treeHeight r)

/-- Exact list-splitting lemma for `List.take` / `List.drop` at midpoint `mid < xs.length`. -/
theorem list_split_mid {α : Type} (xs : List α) {mid : Nat} (hmid : mid < xs.length) :
    xs = xs.take mid ++ xs[mid] :: xs.drop (mid + 1) := by
  induction xs generalizing mid with
  | nil => simp at hmid
  | cons a rest ih =>
    cases mid with
    | zero => simp
    | succ m =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
                 List.getElem_cons_succ]
      congr 1
      exact ih (by simp at hmid; omega)

/-- Structurally recursive fuel-bounded builder for 3-way balanced binary-search trees.
    Because it recurses structurally on `fuel : Nat`, it reduces directly inside kernel `decide`. -/
def buildBSearchFuel {α : Type} : Nat → List (SwitchArm α) → α → BSearchTree α
  | 0, _, defTgt => .leaf defTgt
  | fuel + 1, arms, defTgt =>
    if h : arms.length = 0 then
      .leaf defTgt
    else
      let mid := arms.length / 2
      have hmid : mid < arms.length := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
      let pivotArm := arms[mid]
      let left := arms.take mid
      let right := arms.drop (mid + 1)
      .node pivotArm.key pivotArm.tgt
        (buildBSearchFuel fuel left defTgt)
        (buildBSearchFuel fuel right defTgt)

/-- Builds a balanced 3-way binary-search decision tree from a sorted arm list. -/
def buildBSearch {α : Type} (arms : List (SwitchArm α)) (defTgt : α) : BSearchTree α :=
  buildBSearchFuel arms.length arms defTgt

theorem evalBSearch_buildFuel_eq_evalLinear {α : Type} :
    ∀ (fuel : Nat) (arms : List (SwitchArm α)) (defTgt : α),
      arms.length ≤ fuel → StrictlyAsc arms →
      ∀ k : Int, evalBSearch (buildBSearchFuel fuel arms defTgt) k = evalLinear arms defTgt k
  | 0, arms, defTgt, hle, _, k => by
    have h0 : arms.length = 0 := by omega
    have hnil : arms = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    rfl
  | fuel + 1, arms, defTgt, hle, hs, k => by
    unfold buildBSearchFuel
    by_cases h0 : arms.length = 0
    · simp only [h0, ↓reduceDIte, evalBSearch]
      have hnil : arms = [] := List.eq_nil_of_length_eq_zero h0
      subst hnil
      rfl
    · simp only [h0, ↓reduceDIte, evalBSearch]
      have hmid : arms.length / 2 < arms.length :=
        Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hsplit : arms = arms.take (arms.length / 2) ++
          arms[arms.length / 2] :: arms.drop (arms.length / 2 + 1) :=
        list_split_mid arms hmid
      rcases strictlyAsc_split (hsplit ▸ hs) with ⟨hl_asc, hr_asc, hl_lt, hr_gt⟩
      have hl_le : (arms.take (arms.length / 2)).length ≤ fuel := by
        simp; omega
      have hr_le : (arms.drop (arms.length / 2 + 1)).length ≤ fuel := by
        simp; omega
      by_cases hkl : k < arms[arms.length / 2].key
      · simp only [hkl, ↓reduceIte]
        rw [evalBSearch_buildFuel_eq_evalLinear fuel _ defTgt hl_le hl_asc k]
        have hlin : evalLinear (arms.take (arms.length / 2) ++
            arms[arms.length / 2] :: arms.drop (arms.length / 2 + 1)) defTgt k =
            evalLinear (arms.take (arms.length / 2)) defTgt k := by
          apply evalLinear_append_left
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hmem
          · omega
          · have := hr_gt b hmem; omega
        rw [← hsplit] at hlin
        exact hlin.symm
      · simp only [hkl, ↓reduceIte]
        by_cases hke : (k == arms[arms.length / 2].key) = true
        · simp only [hke, ↓reduceIte]
          have hkeq : k = arms[arms.length / 2].key := beq_iff_eq.mp hke
          have hlin : evalLinear (arms.take (arms.length / 2) ++
              arms[arms.length / 2] :: arms.drop (arms.length / 2 + 1)) defTgt k =
              arms[arms.length / 2].tgt := by
            rw [evalLinear_append_right (fun a ha => by have := hl_lt a ha; omega)]
            simp [evalLinear, hkeq]
          rw [← hsplit] at hlin
          exact hlin.symm
        · simp only [hke]
          have hne_k : k ≠ arms[arms.length / 2].key :=
            beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hke)
          rw [evalBSearch_buildFuel_eq_evalLinear fuel _ defTgt hr_le hr_asc k]
          have hlin : evalLinear (arms.take (arms.length / 2) ++
              arms[arms.length / 2] :: arms.drop (arms.length / 2 + 1)) defTgt k =
              evalLinear (arms.drop (arms.length / 2 + 1)) defTgt k := by
            rw [evalLinear_append_right (fun a ha => by have := hl_lt a ha; omega)]
            have hbeq_f : (k == arms[arms.length / 2].key) = false := by
              rw [beq_eq_false_iff_ne]; exact hne_k
            simp [evalLinear, hbeq_f]
          rw [← hsplit] at hlin
          exact hlin.symm

/-- **Main Theorem 5 (Balanced 3-Way Binary-Search Dispatch Soundness)**:
    For any strictly ascending arm list, `evalBSearch (buildBSearch arms defTgt) k` is
    identically equal to `evalLinear arms defTgt k` for every integer `k`. -/
theorem evalBSearch_build_eq_evalLinear {α : Type} (arms : List (SwitchArm α)) (defTgt : α)
    (hs : StrictlyAsc arms) (k : Int) :
    evalBSearch (buildBSearch arms defTgt) k = evalLinear arms defTgt k :=
  evalBSearch_buildFuel_eq_evalLinear arms.length arms defTgt (Nat.le_refl _) hs k

theorem treeHeight_buildFuel_le {α : Type} :
    ∀ (fuel : Nat) (arms : List (SwitchArm α)) (defTgt : α) (d : Nat),
      arms.length < 2 ^ d → treeHeight (buildBSearchFuel fuel arms defTgt) ≤ d
  | 0, _, _, _, _ => by
    simp [buildBSearchFuel, treeHeight]
  | fuel + 1, arms, defTgt, d, hd => by
    unfold buildBSearchFuel
    by_cases h0 : arms.length = 0
    · simp [h0, treeHeight]
    · simp only [h0, ↓reduceDIte, treeHeight]
      cases d with
      | zero =>
        have hlt1 : arms.length < 1 := by simpa using hd
        exact absurd (Nat.lt_one_iff.mp hlt1) h0
      | succ d' =>
        have hpow : 2 ^ (d' + 1) = 2 * 2 ^ d' := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hl_lt : (arms.take (arms.length / 2)).length < 2 ^ d' := by
          simp; omega
        have hr_lt : (arms.drop (arms.length / 2 + 1)).length < 2 ^ d' := by
          simp; omega
        have ihl := treeHeight_buildFuel_le fuel _ defTgt d' hl_lt
        have ihr := treeHeight_buildFuel_le fuel _ defTgt d' hr_lt
        have hmax : max (treeHeight (buildBSearchFuel fuel (arms.take (arms.length / 2)) defTgt))
            (treeHeight (buildBSearchFuel fuel (arms.drop (arms.length / 2 + 1)) defTgt)) ≤ d' :=
          Nat.max_le.mpr ⟨ihl, ihr⟩
        omega

/-- **Main Theorem 6 (Exact Logarithmic Depth Bound for `buildBSearch`)**:
    If `arms.length < 2 ^ d`, then `treeHeight (buildBSearch arms defTgt) ≤ d`. -/
theorem treeHeight_build_le {α : Type} (arms : List (SwitchArm α)) (defTgt : α)
    {d : Nat} (hd : arms.length < 2 ^ d) :
    treeHeight (buildBSearch arms defTgt) ≤ d :=
  treeHeight_buildFuel_le arms.length arms defTgt d hd

/-- Corollary: `evalBSearch` on a sorted list returns the exact target on any member key. -/
theorem evalBSearch_hit {α : Type} {arms : List (SwitchArm α)} {defTgt : α}
    (hs : StrictlyAsc arms) {a : SwitchArm α} (ha : a ∈ arms) :
    evalBSearch (buildBSearch arms defTgt) a.key = a.tgt := by
  rw [evalBSearch_build_eq_evalLinear arms defTgt hs a.key]
  exact evalLinear_mem_of_noDup (strictlyAsc_noDupKeys hs) ha

/-- Corollary: `evalBSearch` returns `defTgt` on any gap or out-of-range key. -/
theorem evalBSearch_miss {α : Type} {arms : List (SwitchArm α)} {defTgt : α}
    (hs : StrictlyAsc arms) {k : Int} (hnot : ∀ a ∈ arms, a.key ≠ k) :
    evalBSearch (buildBSearch arms defTgt) k = defTgt := by
  rw [evalBSearch_build_eq_evalLinear arms defTgt hs k]
  exact evalLinear_not_mem hnot

/-! ### Two-Way (`CC_L` / `CC_E`) Binary-Search Tree (`x64_switch_tail_helpers.zed`) -/

/-- Two-way binary-search decision tree (`CC_L` split at internal nodes, `CC_E` at leaves),
    matching `x64_switch_tail_helpers.zed`'s `build_sparse_tree` / `build_dense_inner`. -/
inductive BSearchTree2 (α : Type) where
  | empty (defTgt : α)
  | single (key : Int) (hitTgt : α) (defTgt : α)
  | split (pivot : Int) (ltBranch : BSearchTree2 α) (geBranch : BSearchTree2 α)
  deriving DecidableEq, Repr

/-- Evaluates a two-way binary-search decision tree. -/
def evalBSearch2 {α : Type} : BSearchTree2 α → Int → α
  | .empty defTgt, _ => defTgt
  | .single key hitTgt defTgt, k => if k == key then hitTgt else defTgt
  | .split pivot l r, k => if k < pivot then evalBSearch2 l k else evalBSearch2 r k

/-- Structurally recursive fuel-bounded builder for two-way binary-search trees. -/
def buildBSearch2Fuel {α : Type} : Nat → List (SwitchArm α) → α → BSearchTree2 α
  | 0, _, defTgt => .empty defTgt
  | fuel + 1, arms, defTgt =>
    match h : arms with
    | [] => .empty defTgt
    | [a] => .single a.key a.tgt defTgt
    | _ :: _ :: _ =>
      let mid := arms.length / 2
      have hmid_lt : mid < arms.length := by simp [mid, h]; omega
      let pivot := arms[mid].key
      let left := arms.take mid
      let right := arms.drop mid
      .split pivot (buildBSearch2Fuel fuel left defTgt) (buildBSearch2Fuel fuel right defTgt)

/-- Builds a balanced two-way binary-search tree from a sorted arm list. -/
def buildBSearch2 {α : Type} (arms : List (SwitchArm α)) (defTgt : α) : BSearchTree2 α :=
  buildBSearch2Fuel arms.length arms defTgt

/-- Helper: `arms.take mid ++ arms.drop mid = arms` and strict ordering across `mid`. -/
theorem strictlyAsc_take_drop {α : Type} {arms : List (SwitchArm α)} {mid : Nat}
    (hs : StrictlyAsc arms) (hmid : mid < arms.length) :
    StrictlyAsc (arms.take mid) ∧ StrictlyAsc (arms.drop mid) ∧
      (∀ a ∈ arms.take mid, a.key < arms[mid].key) ∧
      (∀ b ∈ arms.drop mid, arms[mid].key ≤ b.key) := by
  have hsplit := list_split_mid arms hmid
  have hdrop : arms.drop mid = arms[mid] :: arms.drop (mid + 1) := by
    have h1 : arms.take mid ++ arms.drop mid = arms.take mid ++ arms[mid] :: arms.drop (mid + 1) := by
      rw [List.take_append_drop]
      exact hsplit
    exact List.append_cancel_left h1
  have hsp := strictlyAsc_split (hsplit ▸ hs)
  rcases hsp with ⟨hl_asc, hr_asc, hl_lt, hr_gt⟩
  refine ⟨hl_asc, ?_, hl_lt, ?_⟩
  · rw [hdrop]
    cases hrest : arms.drop (mid + 1) with
    | nil => trivial
    | cons c tail =>
      refine ⟨hr_gt c (by rw [hrest]; exact List.mem_cons_self ..), ?_⟩
      rw [hrest] at hr_asc
      exact hr_asc
  · intro b hb
    rw [hdrop] at hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact Int.le_refl _
    · exact Int.le_of_lt (hr_gt b hmem)

theorem evalBSearch2_buildFuel_eq_evalLinear {α : Type} :
    ∀ (fuel : Nat) (arms : List (SwitchArm α)) (defTgt : α),
      arms.length ≤ fuel → StrictlyAsc arms →
      ∀ k : Int, evalBSearch2 (buildBSearch2Fuel fuel arms defTgt) k = evalLinear arms defTgt k
  | 0, arms, defTgt, hle, _, k => by
    have h0 : arms.length = 0 := by omega
    have hnil : arms = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    rfl
  | fuel + 1, [], defTgt, _, _, _ => rfl
  | fuel + 1, [a], defTgt, _, _, k => by
    simp [buildBSearch2Fuel, evalBSearch2, evalLinear]
  | fuel + 1, a :: b :: tail, defTgt, hle, hs, k => by
    let arms := a :: b :: tail
    have hmid_lt : arms.length / 2 < arms.length := by
      simp [arms]; omega
    have hl_le : (arms.take (arms.length / 2)).length ≤ fuel := by
      simp [arms] at hle ⊢; omega
    have hr_le : (arms.drop (arms.length / 2)).length ≤ fuel := by
      simp [arms] at hle ⊢; omega
    rcases strictlyAsc_take_drop (arms := arms) hs hmid_lt with ⟨hl_asc, hr_asc, hl_lt, hr_ge⟩
    have hcat : arms.take (arms.length / 2) ++ arms.drop (arms.length / 2) = arms :=
      List.take_append_drop (arms.length / 2) arms
    change evalBSearch2
      (.split arms[arms.length / 2].key
        (buildBSearch2Fuel fuel (arms.take (arms.length / 2)) defTgt)
        (buildBSearch2Fuel fuel (arms.drop (arms.length / 2)) defTgt)) k =
      evalLinear arms defTgt k
    simp only [evalBSearch2]
    by_cases hkl : k < arms[arms.length / 2].key
    · simp only [hkl, ↓reduceIte]
      rw [evalBSearch2_buildFuel_eq_evalLinear fuel _ defTgt hl_le hl_asc k]
      have hlin := evalLinear_append_left (xs := arms.take (arms.length / 2))
        (ys := arms.drop (arms.length / 2)) (defTgt := defTgt) (k := k)
        (fun z hz => by have := hr_ge z hz; omega)
      rw [hcat] at hlin
      exact hlin.symm
    · simp only [hkl, ↓reduceIte]
      rw [evalBSearch2_buildFuel_eq_evalLinear fuel _ defTgt hr_le hr_asc k]
      have hlin := evalLinear_append_right (xs := arms.take (arms.length / 2))
        (ys := arms.drop (arms.length / 2)) (defTgt := defTgt) (k := k)
        (fun z hz => by have := hl_lt z hz; omega)
      rw [hcat] at hlin
      exact hlin.symm

/-- **Main Theorem 7 (Two-Way `CC_L`/`CC_E` Binary-Search Tree Soundness)**:
    `evalBSearch2 (buildBSearch2 arms defTgt) k = evalLinear arms defTgt k` for all `k`. -/
theorem evalBSearch2_build_eq_evalLinear {α : Type} (arms : List (SwitchArm α)) (defTgt : α)
    (hs : StrictlyAsc arms) (k : Int) :
    evalBSearch2 (buildBSearch2 arms defTgt) k = evalLinear arms defTgt k :=
  evalBSearch2_buildFuel_eq_evalLinear arms.length arms defTgt (Nat.le_refl _) hs k

/-! ============================================================================
    Part 5: Dense Offset-Indexed Jump-Table Dispatch & Zero-OOB Memory Safety
    ============================================================================ -/

/-- Explicit memory-safety outcome for indirect jump-table lookup. -/
inductive MemDispatch (α : Type) where
  | ok (tgt : α)
  | oobFault
  deriving DecidableEq, Repr

/-- Dense offset-indexed jump table covering `[kMin, kMin + slots.size)`. -/
structure JumpTable (α : Type) where
  kMin : Int
  slots : Array α
  defTgt : α
  deriving DecidableEq, Repr

/-- Predicate stating that every arm key lies in `[kMin, kMin + span)`. -/
def InWindow {α : Type} (kMin : Int) (span : Nat) (arms : List (SwitchArm α)) : Prop :=
  ∀ a ∈ arms, kMin ≤ a.key ∧ a.key < kMin + (span : Int)

/-- Scatters switch arms into a dense slot array initialized to `defTgt`. -/
def scatterSlots {α : Type} (kMin : Int) (slots : Array α) : List (SwitchArm α) → Array α
  | [] => slots
  | a :: rest =>
    let restSlots := scatterSlots kMin slots rest
    if kMin ≤ a.key then
      let idx := (a.key - kMin).toNat
      if h : idx < restSlots.size then
        restSlots.set idx a.tgt h
      else
        restSlots
    else
      restSlots

/-- Builds a dense jump table of size `span` for `arms` over `[kMin, kMin + span)`. -/
def buildJumpTable {α : Type} (arms : List (SwitchArm α)) (kMin : Int) (span : Nat) (defTgt : α) :
    JumpTable α :=
  { kMin := kMin
    slots := scatterSlots kMin (Array.replicate span defTgt) arms
    defTgt := defTgt }

theorem scatterSlots_size {α : Type} (kMin : Int) (slots : Array α) (arms : List (SwitchArm α)) :
    (scatterSlots kMin slots arms).size = slots.size := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    unfold scatterSlots
    dsimp only
    by_cases hge : kMin ≤ a.key
    · simp only [hge, ↓reduceIte]
      split
      · simp [Array.size_set, ih]
      · exact ih
    · simp [hge, ih]

theorem buildJumpTable_size {α : Type} (arms : List (SwitchArm α)) (kMin : Int) (span : Nat)
    (defTgt : α) :
    (buildJumpTable arms kMin span defTgt).slots.size = span := by
  unfold buildJumpTable
  dsimp only
  rw [scatterSlots_size]
  simp

/-- Slot-lookup invariant: for any index `idx < slots.size`, `scatterSlots` places the first
    matching arm's target at `idx`, or retains `slots[idx]` if no arm has key `kMin + idx`. -/
theorem scatterSlots_getElem {α : Type} (kMin : Int) (slots : Array α) (arms : List (SwitchArm α))
    (idx : Nat) (hidx : idx < slots.size) :
    (scatterSlots kMin slots arms)[idx]'(by rw [scatterSlots_size]; exact hidx) =
      evalLinear arms (slots[idx]'hidx) (kMin + (idx : Int)) := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    unfold scatterSlots evalLinear
    dsimp only
    by_cases hge : kMin ≤ a.key
    · simp only [hge, ↓reduceIte]
      have hsz : (scatterSlots kMin slots rest).size = slots.size := scatterSlots_size kMin slots rest
      by_cases hlt : (a.key - kMin).toNat < (scatterSlots kMin slots rest).size
      · simp only [hlt, ↓reduceDIte]
        by_cases heq : (a.key - kMin).toNat = idx
        · have hkeq : kMin + (idx : Int) = a.key := by omega
          have hbeq : ((kMin + (idx : Int)) == a.key) = true := by simp [hkeq]
          simp only [hbeq, ↓reduceIte]
          rw [Array.getElem_set]
          simp [heq]
        · have hkne : kMin + (idx : Int) ≠ a.key := by omega
          have hbeq : ((kMin + (idx : Int)) == a.key) = false := by
            rw [beq_eq_false_iff_ne]; exact hkne
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [Array.getElem_set]
          simp [heq, ih]
      · simp only [hlt, ↓reduceDIte]
        have hkne : kMin + (idx : Int) ≠ a.key := by omega
        have hbeq : ((kMin + (idx : Int)) == a.key) = false := by
          rw [beq_eq_false_iff_ne]; exact hkne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih
    · simp only [hge, ↓reduceIte]
      have hkne : kMin + (idx : Int) ≠ a.key := by omega
      have hbeq : ((kMin + (idx : Int)) == a.key) = false := by
        rw [beq_eq_false_iff_ne]; exact hkne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Checked 64-bit unsigned-guarded jump-table dispatch (`(u64)(x - kMin) < slots.size`). -/
def evalJumpTableChecked {α : Type} (jt : JumpTable α) (x : Word64) : MemDispatch α :=
  let off := (x - BitVec.ofInt 64 jt.kMin).toNat
  if h : off < jt.slots.size then
    .ok (jt.slots[off]'h)
  else
    .ok jt.defTgt

/-- Unchecked jump-table dispatch (models missing range guard, returning `.oobFault` on OOB). -/
def evalJumpTableUnchecked {α : Type} (jt : JumpTable α) (x : Word64) : MemDispatch α :=
  let off := (x - BitVec.ofInt 64 jt.kMin).toNat
  if h : off < jt.slots.size then
    .ok (jt.slots[off]'h)
  else
    .oobFault

/-- **Main Theorem 8 (Zero Out-of-Bounds Memory Faults for Checked Jump Tables)**:
    Across ALL `2^64` machine words `x`, `evalJumpTableChecked` never faults. -/
theorem evalJumpTableChecked_never_oob {α : Type} (jt : JumpTable α) (x : Word64) :
    evalJumpTableChecked jt x ≠ .oobFault := by
  unfold evalJumpTableChecked
  dsimp only
  split <;> simp

/-- **Main Theorem 9 (Dense Jump-Table Soundness Across All `2^64` Machine Words)**:
    When `[kMin, kMin + span)` is a valid non-wrapping `int64_t` window containing all arm keys,
    `evalJumpTableChecked (buildJumpTable arms kMin span defTgt) x` returns
    `.ok (evalLinear arms defTgt x.toInt)` for EVERY `x : Word64` (even with arbitrary arm order!). -/
theorem evalJumpTableChecked_build_eq_evalLinear {α : Type}
    {arms : List (SwitchArm α)} {kMin : Int} {span : Nat} {defTgt : α}
    (hw : ValidWindow64 kMin span)
    (hwin : InWindow kMin span arms)
    (x : Word64) :
    evalJumpTableChecked (buildJumpTable arms kMin span defTgt) x =
      .ok (evalLinear arms defTgt x.toInt) := by
  unfold evalJumpTableChecked buildJumpTable
  dsimp only
  have hsz : (scatterSlots kMin (Array.replicate span defTgt) arms).size = span := by
    rw [scatterSlots_size]; simp
  by_cases hin : kMin ≤ x.toInt ∧ x.toInt < kMin + (span : Int)
  · have hlt_span : (x - BitVec.ofInt 64 kMin).toNat < span :=
      (u64_sub_lt_iff_signed_range hw x).mpr hin
    have hlt_sz : (x - BitVec.ofInt 64 kMin).toNat <
        (scatterSlots kMin (Array.replicate span defTgt) arms).size := by
      rw [hsz]; exact hlt_span
    split
    · have hidx_rep : (x - BitVec.ofInt 64 kMin).toNat < (Array.replicate span defTgt).size := by
        rw [Array.size_replicate]; exact hlt_span
      rw [scatterSlots_getElem kMin (Array.replicate span defTgt) arms _ hidx_rep]
      have hrep : (Array.replicate span defTgt)[(x - BitVec.ofInt 64 kMin).toNat]'hidx_rep = defTgt := by
        simp
      rw [hrep]
      have hdiff : (x - BitVec.ofInt 64 kMin).toNat = (x.toInt - kMin).toNat :=
        u64_sub_toNat_eq_of_in_range hw hin.1 hin.2
      rw [hdiff]
      have hx_eq : kMin + ((x.toInt - kMin).toNat : Int) = x.toInt := by omega
      rw [hx_eq]
    · rename_i hneg
      exact absurd hlt_sz hneg
  · have hnlt_span : ¬ ((x - BitVec.ofInt 64 kMin).toNat < span) :=
      fun hlt => hin ((u64_sub_lt_iff_signed_range hw x).mp hlt)
    have hnlt_sz : ¬ ((x - BitVec.ofInt 64 kMin).toNat <
        (scatterSlots kMin (Array.replicate span defTgt) arms).size) := by
      rw [hsz]; exact hnlt_span
    split
    · rename_i hpos
      exact absurd hpos hnlt_sz
    · congr 1
      symm
      apply evalLinear_not_mem
      intro a ha heq
      apply hin
      rw [← heq]
      exact hwin a ha

/-- Out-of-range below `kMin` always falls back to `defTgt`. -/
theorem evalJumpTableChecked_below_min {α : Type}
    {arms : List (SwitchArm α)} {kMin : Int} {span : Nat} {defTgt : α}
    (hw : ValidWindow64 kMin span) (hwin : InWindow kMin span arms)
    {x : Word64} (hlt : x.toInt < kMin) :
    evalJumpTableChecked (buildJumpTable arms kMin span defTgt) x = .ok defTgt := by
  rw [evalJumpTableChecked_build_eq_evalLinear hw hwin x]
  congr 1
  apply evalLinear_not_mem
  intro a ha heq
  have := hwin a ha
  omega

/-- Out-of-range at or above `kMin + span` always falls back to `defTgt`. -/
theorem evalJumpTableChecked_above_span {α : Type}
    {arms : List (SwitchArm α)} {kMin : Int} {span : Nat} {defTgt : α}
    (hw : ValidWindow64 kMin span) (hwin : InWindow kMin span arms)
    {x : Word64} (hge : kMin + (span : Int) ≤ x.toInt) :
    evalJumpTableChecked (buildJumpTable arms kMin span defTgt) x = .ok defTgt := by
  rw [evalJumpTableChecked_build_eq_evalLinear hw hwin x]
  congr 1
  apply evalLinear_not_mem
  intro a ha heq
  have := hwin a ha
  omega

/-- Gap slot inside `[kMin, kMin + span)` with no matching arm falls back to `defTgt`. -/
theorem evalJumpTableChecked_gap_slot {α : Type}
    {arms : List (SwitchArm α)} {kMin : Int} {span : Nat} {defTgt : α}
    (hw : ValidWindow64 kMin span) (hwin : InWindow kMin span arms)
    {x : Word64} (hgap : ∀ a ∈ arms, a.key ≠ x.toInt) :
    evalJumpTableChecked (buildJumpTable arms kMin span defTgt) x = .ok defTgt := by
  rw [evalJumpTableChecked_build_eq_evalLinear hw hwin x]
  congr 1
  exact evalLinear_not_mem hgap

/-! ============================================================================
    Part 6: Unified Multi-Strategy Switch Planner, Boxed Tag Guards & `@cryptosafe`
    ============================================================================ -/

/-- Branchless constant-time linear select (`cmove` / `csel` / `select`) for `@cryptosafe`.
    Evaluates every arm in reverse order so the first matching arm wins with zero
    secret-dependent control flow or table indexing. -/
def evalCryptosafeSelect {α : Type} (arms : List (SwitchArm α)) (defTgt : α) (k : Int) : α :=
  arms.foldr (fun a acc => if k == a.key then a.tgt else acc) defTgt

/-- Constant-time operation count of `evalCryptosafeSelect`: strictly `arms.length`,
    independent of the secret scrutinee `k`. -/
def cryptosafeSelectSteps {α : Type} (arms : List (SwitchArm α)) (_k : Int) : Nat :=
  arms.length

theorem evalCryptosafeSelect_eq_evalLinear {α : Type} (arms : List (SwitchArm α)) (defTgt : α)
    (k : Int) :
    evalCryptosafeSelect arms defTgt k = evalLinear arms defTgt k := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    simp only [evalCryptosafeSelect, List.foldr_cons, evalLinear] at ih ⊢
    rw [ih]

/-- `@cryptosafe` timing non-interference: step count is identical for any two secret inputs. -/
theorem cryptosafeSelect_constant_time {α : Type} (arms : List (SwitchArm α)) (k1 k2 : Int) :
    cryptosafeSelectSteps arms k1 = cryptosafeSelectSteps arms k2 :=
  rfl

/-- Compiled switch dispatch plan covering all 5 lowering strategies. -/
inductive DispatchPlan (α : Type) where
  | bitset64 (kMin : Word64) (mask : Word64) (hitTgt : α) (defTgt : α)
  | jumpTable (jt : JumpTable α)
  | bsearch (tree : BSearchTree α)
  | bsearch2 (tree : BSearchTree2 α)
  | cryptosafe (arms : List (SwitchArm α)) (defTgt : α)
  deriving DecidableEq, Repr

/-- Executes any compiled `DispatchPlan` on a 64-bit machine word `x`. -/
def evalDispatchPlan {α : Type} (plan : DispatchPlan α) (x : Word64) : MemDispatch α :=
  match plan with
  | .bitset64 kMin mask hitTgt defTgt =>
    .ok (if evalBitset64 kMin mask x then hitTgt else defTgt)
  | .jumpTable jt => evalJumpTableChecked jt x
  | .bsearch tree => .ok (evalBSearch tree x.toInt)
  | .bsearch2 tree => .ok (evalBSearch2 tree x.toInt)
  | .cryptosafe arms defTgt => .ok (evalCryptosafeSelect arms defTgt x.toInt)

/-- Helper: checks whether all arms in a list share the same target `tgt`. -/
def allSameTarget {α : Type} [DecidableEq α] (tgt : α) (arms : List (SwitchArm α)) : Bool :=
  arms.all (fun a => a.tgt == tgt)

theorem allSameTarget_iff {α : Type} [DecidableEq α] {tgt : α} {arms : List (SwitchArm α)} :
    allSameTarget tgt arms = true ↔ ∀ a ∈ arms, a.tgt = tgt := by
  unfold allSameTarget
  rw [List.all_eq_true]
  constructor
  · intro h a ha
    exact beq_iff_eq.mp (h a ha)
  · intro h a ha
    exact beq_iff_eq.mpr (h a ha)

/-- Helper: computes `(minKey, maxKey)` of a non-empty sorted arm list. -/
def sortedBounds {α : Type} : List (SwitchArm α) → Option (Int × Int)
  | [] => none
  | a :: rest =>
    match rest.getLast? with
    | none => some (a.key, a.key)
    | some z => some (a.key, z.key)

theorem strictlyAsc_getLast_ge {α : Type} {arms : List (SwitchArm α)}
    (hs : StrictlyAsc arms) {z : SwitchArm α} (hz : arms.getLast? = some z) :
    ∀ a ∈ arms, a.key ≤ z.key := by
  induction arms with
  | nil => simp at hz
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp at hz
      subst hz
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact Int.le_refl _
      · cases hmem
    | cons c tail =>
      have hz' : (c :: tail).getLast? = some z := by
        simpa [List.getLast?_cons_cons] using hz
      have hrec := ih hs.2 hz'
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hbc : a.key < c.key := hs.1
        have hcz : c.key ≤ z.key := hrec c (List.mem_cons_self ..)
        omega
      · exact hrec a hmem

theorem sortedBounds_spec {α : Type} {arms : List (SwitchArm α)} {lo hi : Int}
    (hs : StrictlyAsc arms) (hb : sortedBounds arms = some (lo, hi)) :
    ∀ a ∈ arms, lo ≤ a.key ∧ a.key ≤ hi := by
  cases arms with
  | nil => simp [sortedBounds] at hb
  | cons b rest =>
    simp only [sortedBounds] at hb
    cases hlast : rest.getLast? with
    | none =>
      rw [hlast] at hb
      injection hb with hpair
      have hlo : b.key = lo := congrArg Prod.fst hpair
      have hhi : b.key = hi := congrArg Prod.snd hpair
      have hnil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hlast
      subst hnil
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · omega
      · cases hmem
    | some z =>
      rw [hlast] at hb
      injection hb with hpair
      have hlo : b.key = lo := congrArg Prod.fst hpair
      have hhi : z.key = hi := congrArg Prod.snd hpair
      have hlast_full : (b :: rest).getLast? = some z := by
        cases rest with
        | nil => simp at hlast
        | cons _ _ => simpa [List.getLast?_cons_cons] using hlast
      intro a ha
      constructor
      · rcases List.mem_cons.mp ha with rfl | hmem
        · omega
        · have := strictlyAsc_head_lt_mem hs a hmem; omega
      · have := strictlyAsc_getLast_ge hs hlast_full a ha; omega

/-- Helper planner on an already-sorted arm list (cleanly structured for induction/case analysis). -/
def compileSortedPlan {α : Type} [DecidableEq α]
    (sorted : List (SwitchArm α)) (defTgt : α) : DispatchPlan α :=
  match sorted, sortedBounds sorted with
  | [], _ => .bsearch (.leaf defTgt)
  | a :: rest, some (kMin, kMax) =>
    let span := (kMax - kMin).toNat + 1
    if decide (I64_MIN ≤ kMin ∧ kMin ≤ I64_MAX ∧ kMin + 64 ≤ I64_MAX + 1) &&
       decide (span ≤ BITSET64_WIDTH) &&
       allSameTarget a.tgt (a :: rest) then
      .bitset64 (BitVec.ofInt 64 kMin) (buildBitmask64 kMin ((a :: rest).map SwitchArm.key)) a.tgt defTgt
    else if decide (I64_MIN ≤ kMin ∧ kMin ≤ I64_MAX ∧ kMin + (span : Int) ≤ I64_MAX + 1) &&
            decide (4 ≤ (a :: rest).length ∧ span ≤ MAX_DENSE_SPAN) then
      .jumpTable (buildJumpTable (a :: rest) kMin span defTgt)
    else
      .bsearch (buildBSearch (a :: rest) defTgt)
  | sorted, none => .bsearch (buildBSearch sorted defTgt)

/-- Unified switch planner selecting:
    1. `@cryptosafe` constant-time select when `isCryptosafe = true`;
    2. 64-bit bitset collapse when all arms share one target and `span ≤ 64` (non-wrapping);
    3. dense jump table when `4 ≤ arms.length` and `span ≤ MAX_DENSE_SPAN` (non-wrapping);
    4. balanced 3-way `O(log K)` binary search otherwise. -/
def compileSwitchPlan {α : Type} [DecidableEq α]
    (arms : List (SwitchArm α)) (defTgt : α) (isCryptosafe : Bool) : DispatchPlan α :=
  if isCryptosafe then
    .cryptosafe arms defTgt
  else
    compileSortedPlan (sortArms arms) defTgt

theorem compileSortedPlan_sound {α : Type} [DecidableEq α]
    {sorted : List (SwitchArm α)} (hs : StrictlyAsc sorted)
    (defTgt : α) (x : Word64) :
    evalDispatchPlan (compileSortedPlan sorted defTgt) x =
      .ok (evalLinear sorted defTgt x.toInt) := by
  unfold compileSortedPlan
  cases sorted with
  | nil => rfl
  | cons a rest =>
    cases hbounds : sortedBounds (a :: rest) with
    | none =>
      simp only [evalDispatchPlan]
      congr 1
      exact evalBSearch_build_eq_evalLinear (a :: rest) defTgt hs x.toInt
    | some p =>
      rcases p with ⟨kMin, kMax⟩
      dsimp only
      have hspec := sortedBounds_spec hs hbounds
      have hkMin_le_kMax : kMin ≤ kMax := by
        have := hspec a (List.mem_cons_self ..); omega
      split
      · rename_i hbm
        simp only [evalDispatchPlan]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbm
        rcases hbm with ⟨⟨⟨hlo, hhi, htop⟩, hsp64⟩, hsame⟩
        dsimp only [BITSET64_WIDTH] at hsp64
        have hw : ValidWindow64 kMin BITSET64_WIDTH :=
          ⟨⟨hlo, hhi⟩, by decide, htop⟩
        have hsame' : ∀ b ∈ a :: rest, b.tgt = a.tgt := allSameTarget_iff.mp hsame
        have hwin64 : ∀ b ∈ a :: rest, kMin ≤ b.key ∧ b.key < kMin + 64 := by
          intro b hb
          have hbk := hspec b hb
          omega
        congr 1
        exact evalLinear_same_target_eq_bitset64 hw hsame' hwin64 x
      · split
        · rename_i hjt
          simp only [evalDispatchPlan]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hjt
          rcases hjt with ⟨⟨hlo, hhi, htop⟩, ⟨_, hsp_max⟩⟩
          dsimp only [MAX_DENSE_SPAN] at hsp_max
          have hw : ValidWindow64 kMin ((kMax - kMin).toNat + 1) :=
            ⟨⟨hlo, hhi⟩, by omega, htop⟩
          have hwin : InWindow kMin ((kMax - kMin).toNat + 1) (a :: rest) := by
            intro b hb
            have hbk := hspec b hb
            omega
          exact evalJumpTableChecked_build_eq_evalLinear hw hwin x
        · simp only [evalDispatchPlan]
          congr 1
          exact evalBSearch_build_eq_evalLinear (a :: rest) defTgt hs x.toInt

/-- **Master Theorem 10 (End-to-End Unified Switch Planner Soundness & Memory Safety)**:
    For ANY distinct-key switch `arms`, default target `defTgt`, `@cryptosafe` flag, and ANY
    64-bit machine word `x`, `compileSwitchPlan` never faults and produces the exact same
    target as sequential linear dispatch `evalLinear arms defTgt x.toInt`. -/
theorem compileSwitchPlan_sound {α : Type} [DecidableEq α]
    {arms : List (SwitchArm α)} (hnd : NoDupKeys arms)
    (defTgt : α) (isCryptosafe : Bool) (x : Word64) :
    evalDispatchPlan (compileSwitchPlan arms defTgt isCryptosafe) x =
      .ok (evalLinear arms defTgt x.toInt) := by
  unfold compileSwitchPlan
  by_cases hcs : isCryptosafe = true
  · simp only [hcs, ↓reduceIte, evalDispatchPlan, evalCryptosafeSelect_eq_evalLinear]
  · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
    rw [compileSortedPlan_sound (sortArms_strictlyAsc hnd) defTgt x]
    rw [evalLinear_sortArms_eq hnd x.toInt]

/-! ### Boxed Value Tag Guard (`x64s_tag_guard` / `x64i_tag_guard`) -/

/-- Boxed runtime scrutinee carrying a runtime type tag and a 64-bit word payload. -/
structure BoxedVal where
  tag : Int
  payload : Word64
  deriving DecidableEq, Repr

/-- Evaluates a compiled dispatch plan guarded by `expectedTag` (when `expectedTag ≥ 0`). -/
def evalTagGuardedPlan {α : Type} (expectedTag : Int) (defTgt : α)
    (plan : DispatchPlan α) (v : BoxedVal) : MemDispatch α :=
  if expectedTag ≥ 0 ∧ v.tag ≠ expectedTag then
    .ok defTgt
  else
    evalDispatchPlan plan v.payload

theorem evalTagGuardedPlan_tag_mismatch {α : Type} {expectedTag : Int} {defTgt : α}
    (plan : DispatchPlan α) {v : BoxedVal} (hpos : expectedTag ≥ 0) (hne : v.tag ≠ expectedTag) :
    evalTagGuardedPlan expectedTag defTgt plan v = .ok defTgt := by
  unfold evalTagGuardedPlan
  simp [hpos, hne]

theorem evalTagGuardedPlan_tag_match_sound {α : Type} [DecidableEq α]
    {arms : List (SwitchArm α)} (hnd : NoDupKeys arms)
    (expectedTag : Int) (defTgt : α) (isCryptosafe : Bool)
    {v : BoxedVal} (hmatch : v.tag = expectedTag) :
    evalTagGuardedPlan expectedTag defTgt (compileSwitchPlan arms defTgt isCryptosafe) v =
      .ok (evalLinear arms defTgt v.payload.toInt) := by
  unfold evalTagGuardedPlan
  simp only [hmatch, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  exact compileSwitchPlan_sound hnd defTgt isCryptosafe v.payload

/-! ============================================================================
    Part 7: Fail-Closed Negative Counterexample & Boundary Necessity Theorems
    ============================================================================ -/

/-- Counterexample 1: Omitting `(u64)(x - kMin) < 64` allows x86-64 hardware shift masking
    (`(x - kMin) &&& 63`) to alias `x = kMin + 64` onto bit `0`, falsely returning `true`! -/
theorem neg_bitset64_without_range_guard_unsound :
    let kMin : Word64 := 0#64
    let mask : Word64 := buildBitmask64 0 [0]
    let x : Word64 := 64#64
    let unguarded := (((mask >>> (x.toNat &&& 63)) &&& 1#64) == 1#64)
    let reference := ([0] : List Int).any (fun k => k == x.toInt)
    unguarded = true ∧ reference = false ∧ evalBitset64 kMin mask x = false := by
  decide

/-- Counterexample 2: A 65-element span `[0, 64]` cannot fit in a single 64-bit bitset:
    key `64` is dropped by `buildBitmask64 0 [0, 64]` and misclassified as `false`. -/
theorem neg_bitset64_span_65_unsound :
    let keys : List Int := [0, 64]
    let mask := buildBitmask64 0 keys
    let x : Word64 := 64#64
    evalBitset64 0#64 mask x = false ∧ keys.any (fun k => k == x.toInt) = true := by
  decide

/-- Counterexample 3: Signed 64-bit wraparound (`kMin = I64_MAX - 10`, `span = 64`) violates
    `kMin + 64 ≤ I64_MAX + 1`: `x = I64_MIN` wraps to `(x - kMin).toNat = 11 < 64`, falsely
    passing the unsigned range check even though `x.toInt < kMin`! -/
theorem neg_u64_wraparound_int64_max_unsound :
    let kMin : Int := I64_MAX - 10
    let x : Word64 := BitVec.ofInt 64 I64_MIN
    (x - BitVec.ofInt 64 kMin).toNat < 64 ∧ ¬ (kMin ≤ x.toInt ∧ x.toInt < kMin + 64) := by
  decide

/-- Counterexample 4: Using signed `(x - kMin).toInt < 64` instead of unsigned `< 64` lets
    `x = kMin - 1` pass (since `-1 < 64`), causing a wrong bit/out-of-bounds offset! -/
theorem neg_signed_lt_without_unsigned_check_unsound :
    let kMin : Word64 := 10#64
    let x : Word64 := 9#64
    (x - kMin).toInt < 64 ∧ ¬ ((x - kMin).toNat < 64) := by
  decide

/-- Counterexample 5: Passing unsorted arms to `buildBSearch` violates `StrictlyAsc` and
    misdispatches `k = 20` (pivot is `10`, so `20 > 10` searches right `[30]`) to `defTgt` (`99`)
    instead of `1`. -/
theorem neg_unsorted_bsearch_unsound :
    let arms : List (SwitchArm Nat) := [⟨20, 1⟩, ⟨10, 2⟩, ⟨30, 3⟩]
    evalBSearch (buildBSearch arms 99) 20 = 99 ∧ evalLinear arms 99 20 = 1 := by
  decide

/-- Counterexample 6: Duplicate keys with conflicting targets violate `NoDupKeys` and break
    equivalence between `buildBSearch` and first-match `evalLinear`. -/
theorem neg_duplicate_keys_unsound :
    let arms : List (SwitchArm Nat) := [⟨5, 1⟩, ⟨5, 2⟩]
    evalBSearch (buildBSearch arms 99) 5 = 2 ∧ evalLinear arms 99 5 = 1 := by
  decide

/-- Counterexample 7: Building a jump table with `span` too small silently drops keys at or
    above `kMin + span`. -/
theorem neg_jumptable_span_too_small_unsound :
    let arms : List (SwitchArm Nat) := [⟨10, 1⟩, ⟨11, 2⟩, ⟨15, 3⟩]
    let jt := buildJumpTable arms 10 4 99
    evalJumpTableChecked jt 15#64 = .ok 99 ∧ evalLinear arms 99 15 = 3 := by
  decide

/-- Counterexample 8: Omitting the unsigned range guard on jump-table indexing causes an
    out-of-bounds memory fault on `x = kMin - 1`. -/
theorem neg_jumptable_unchecked_oob_fault :
    let arms : List (SwitchArm Nat) := [⟨10, 1⟩, ⟨11, 2⟩, ⟨12, 3⟩, ⟨13, 4⟩]
    let jt := buildJumpTable arms 10 4 99
    evalJumpTableUnchecked jt 9#64 = .oobFault ∧ evalJumpTableChecked jt 9#64 = .ok 99 := by
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive & Boundary Witnesses
    ============================================================================ -/

/-- Witness 1: 64-bit bitset collapse across a negative-to-positive window (`kMin = -32`),
    including `I64_MIN`, `I64_MAX`, boundary `-33`, `-32`, `0`, `31`, `32`. -/
theorem witness_bitset64_signed_window :
    let keys : List Int := [-32, -17, -1, 0, 1, 15, 31]
    let kMin : Int := -32
    let mask := buildBitmask64 kMin keys
    let probes : List Word64 :=
      [BitVec.ofInt 64 I64_MIN, BitVec.ofInt 64 (-33), BitVec.ofInt 64 (-32),
       BitVec.ofInt 64 (-17), BitVec.ofInt 64 (-16), BitVec.ofInt 64 (-1),
       0#64, 1#64, 15#64, 30#64, 31#64, 32#64, BitVec.ofInt 64 I64_MAX]
    probes.all (fun x =>
      evalBitset64 (BitVec.ofInt 64 kMin) mask x == keys.any (fun k => k == x.toInt)) = true := by
  decide

/-- Witness 2: 64-bit bitset at the exact top boundary of signed `int64_t` (`kMin = I64_MAX - 63`),
    verifying `I64_MAX` (bit 63) and `I64_MIN` (must NOT wrap). -/
theorem witness_bitset64_i64_max_boundary :
    let kMin : Int := I64_MAX - 63
    let keys : List Int := [I64_MAX - 63, I64_MAX - 1, I64_MAX]
    let mask := buildBitmask64 kMin keys
    let probes : List Word64 :=
      [BitVec.ofInt 64 I64_MIN, BitVec.ofInt 64 (I64_MAX - 64),
       BitVec.ofInt 64 (I64_MAX - 63), BitVec.ofInt 64 (I64_MAX - 2),
       BitVec.ofInt 64 (I64_MAX - 1), BitVec.ofInt 64 I64_MAX, 0#64]
    probes.all (fun x =>
      evalBitset64 (BitVec.ofInt 64 kMin) mask x == keys.any (fun k => k == x.toInt)) = true := by
  decide

/-- Witness 3: 32-bit `(lo32, hi32)` split/reassembly & closed-interval bitmask64 collapse
    matching `isp_build_bitmask64` (`[9, 13] ∪ [32, 32] ∪ [48, 57]` for whitespace + digits). -/
theorem witness_interval_bitset64_and_split32 :
    let ivs : List Interval := [⟨9, 13⟩, ⟨32, 32⟩, ⟨48, 57⟩]
    let kMin : Int := 9
    let m := buildIntervalMask64 kMin ivs
    let (lo32, hi32) := splitMask64 m
    let m2 := reassembleMask64 lo32 hi32
    let probes : List Word64 :=
      [0#64, 8#64, 9#64, 10#64, 13#64, 14#64, 31#64, 32#64, 33#64, 47#64, 48#64, 57#64, 58#64, 73#64]
    m2 == m &&
    probes.all (fun x =>
      evalBitset64 (BitVec.ofInt 64 kMin) m2 x == evalIntervals ivs x.toInt) = true := by
  decide

/-- Witness 4: Unified `compileSwitchPlan` selecting all 4 strategies:
    - single-target narrow span -> `.bitset64`
    - multi-target dense span -> `.jumpTable`
    - sparse wide span -> `.bsearch`
    - `@cryptosafe` -> `.cryptosafe`
    and agreeing identically with `evalLinear` across all probes! -/
theorem witness_unified_planner_all_strategies :
    let bmArms : List (SwitchArm Nat) := [⟨10, 7⟩, ⟨12, 7⟩, ⟨25, 7⟩, ⟨73, 7⟩]
    let jtArms : List (SwitchArm Nat) := [⟨-2, 1⟩, ⟨0, 2⟩, ⟨3, 3⟩, ⟨7, 4⟩]
    let bsArms : List (SwitchArm Nat) := [⟨-10000, 1⟩, ⟨0, 2⟩, ⟨50000, 3⟩, ⟨90000, 4⟩]
    let pBm := compileSwitchPlan bmArms 99 false
    let pJt := compileSwitchPlan jtArms 99 false
    let pBs := compileSwitchPlan bsArms 99 false
    let pCs := compileSwitchPlan jtArms 99 true
    let probes : List Word64 :=
      [BitVec.ofInt 64 I64_MIN, BitVec.ofInt 64 (-10000), BitVec.ofInt 64 (-3),
       BitVec.ofInt 64 (-2), 0#64, 3#64, 7#64, 10#64, 12#64, 25#64, 73#64, 74#64,
       50000#64, 90000#64, BitVec.ofInt 64 I64_MAX]
    let isBm := match pBm with | .bitset64 .. => true | _ => false
    let isJt := match pJt with | .jumpTable .. => true | _ => false
    let isBs := match pBs with | .bsearch .. => true | _ => false
    let isCs := match pCs with | .cryptosafe .. => true | _ => false
    isBm && isJt && isBs && isCs &&
    probes.all (fun x =>
      evalDispatchPlan pBm x == .ok (evalLinear bmArms 99 x.toInt) &&
      evalDispatchPlan pJt x == .ok (evalLinear jtArms 99 x.toInt) &&
      evalDispatchPlan pBs x == .ok (evalLinear bsArms 99 x.toInt) &&
      evalDispatchPlan pCs x == .ok (evalLinear jtArms 99 x.toInt)) = true := by
  decide

/-- Witness 5: Two-way `BSearchTree2`, 3-way `BSearchTree`, and logarithmic height bound
    on 7 unsorted arms (`7 < 2^3 → height ≤ 3`). -/
theorem witness_bsearch_2way_3way_and_height :
    let raw : List (SwitchArm Nat) :=
      [⟨50, 5⟩, ⟨-10, 1⟩, ⟨100, 7⟩, ⟨0, 2⟩, ⟨75, 6⟩, ⟨25, 4⟩, ⟨10, 3⟩]
    let sorted := sortArms raw
    let t3 := buildBSearch sorted 0
    let t2 := buildBSearch2 sorted 0
    let probes : List Int := [-11, -10, -1, 0, 10, 20, 25, 50, 75, 100, 101]
    isStrictlyAsc sorted &&
    decide (treeHeight t3 ≤ 3) &&
    probes.all (fun k =>
      evalBSearch t3 k == evalLinear raw 0 k &&
      evalBSearch2 t2 k == evalLinear raw 0 k) = true := by
  decide

end ZedVerify.SwitchBitsetJumptblSound
