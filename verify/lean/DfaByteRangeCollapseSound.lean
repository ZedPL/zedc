/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Unsigned Byte-Range Subtraction Collapse (`(u64)(c - lo) <= (hi - lo)` ↔ `lo <= c && c <= hi`),
  DFA Multi-Range Transition Equivalence, and Byte-Slice Raw-Pointer Hoisting Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DfaByteRangeCollapseSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Modular Unsigned Arithmetic & Range-Subtraction Collapse (`UInt64` / `UInt8`)
      - Exact `UInt64` subtraction semantics (`u64_sub_toNat_of_le`, `u64_sub_toNat_of_lt`)
      - `u64_range_collapse_iff`: for all `c, lo, hi : UInt64`, `lo ≤ hi → ((c - lo ≤ hi - lo) ↔ (lo ≤ c ∧ c ≤ hi))`
      - `u64_range_collapse_bool`: boolean equivalence `u64InRangeCollapsed c lo hi = u64InRangeTwoSided c lo hi`
      - `u64_half_open_range_collapse_iff`: strict upper bound `(c - lo < hi - lo) ↔ (lo ≤ c ∧ c < hi)`
      - `u8_range_collapse_iff` and `u8_to_u64_range_collapse_iff`: byte-width and zero-extended 64-bit collapse
      - `i64_eof_sentinel_rejected` & `i64_negative_rejected_by_byte_collapse`: signed 64-bit `-1` EOF
        sentinel and all negative `i64` values are unconditionally rejected by byte-range collapse
      - `u64_bitmask_shift_window_iff`: 64-bit bitmask character-class window `(c - lo < 64)` equivalence

    Part 2 — DFA Byte-Class Guards, Multi-Range Disjunctions & Execution Equivalence
      - Canonical `ByteRange` / `ByteClass` (list of ranges) and `Dfa` transition semantics
      - `evalByteClass_collapsed_eq`: disjunction of `lo ≤ c ∧ c ≤ hi` equals collapsed unsigned-subtraction disjunction
      - `dfaStep_collapsed_eq` and `dfaRun_collapsed_eq`: full multi-step DFA trace & final-state equivalence

    Part 3 — Linear Heap, Byte-Slice Representation & Raw-Pointer Hoisting Soundness
      - Linear byte memory `LinearMem`, slice header `SliceHeader`, and machine state `MachineState`
      - Fail-closed `EvalRes` (`ok` / `trap` with `danglingHandle` / `oobSlice` / `oobIndex` / `addrOverflow`)
      - Unoptimized per-iteration checked slice-indexing DFA loop (`execCheckedSliceDfa`)
      - Optimized preheader-validated, raw-pointer-hoisted (`p_cur < p_end`) + range-collapsed DFA loop
        (`execHoistedPtrDfa`)
      - `hoisted_ptr_toNat_exact`, `hoisted_ptr_inc_eq`, `hoisted_ptr_lt_end_of_lt`: exact 64-bit pointer
        arithmetic without wraparound
      - `hoisted_ptr_load_eq_checked`: per-step memory load equivalence under valid slice & non-wrapping address
      - `hoisted_ptr_dfa_loop_sound`: inductive loop equivalence over arbitrary remaining slice length
      - `hoisted_ptr_dfa_end_to_end_sound`: full end-to-end equivalence (both raw-pointer hoisting AND
        unsigned byte-range subtraction collapse, on valid and trapping slices alike)
      - Frame / non-aliasing preservation (`memWrite_disjoint_preserves_slice_read`,
        `hoisted_ptr_dfa_with_disjoint_writes_sound`,
        `hoisted_ptr_loop_disjoint_writes_preserves_input_slice`) for loops writing to disjoint output buffers

    Part 4 — Concrete Negative-Control & Boundary Counterexample Theorems
      - `neg_ctrl_inverted_range_collapse_unsound`: `lo > hi` makes `(c - lo) ≤ (hi - lo)` falsely accept `c`
      - `neg_ctrl_signed_cmp_collapse_unsound`: signed `≤s` instead of unsigned `≤u` falsely accepts `c < lo`
      - `neg_ctrl_u8_truncation_unsound`: truncating `u64` (`c = 256`) to `u8` falsely matches `[0, 10]`
      - `neg_ctrl_strict_lt_drops_upper_endpoint`: `(c - lo) < (hi - lo)` drops `c = hi`
      - `neg_ctrl_width_plus_one_wrap_unsound`: `(c - lo) < (hi - lo + 1)` wraps at `lo = 0, hi = UINT64_MAX`
      - `neg_ctrl_ptr_end_wraparound_skips_loop`: `base + offset + len = 2^64` causes `p_cur < p_end` to skip all bytes
      - `neg_ctrl_unchecked_hoist_misses_oob_trap`: hoisting without preheader bounds check silences OOB trap
      - `neg_ctrl_reallocated_header_breaks_hoist`: relocating `SliceHeader.base` mid-loop diverges from hoisted `p0`
      - `neg_ctrl_aliasing_write_breaks_cached_byte`: mutating an aliasing byte inside `[base+off, base+off+len)` diverges

    Part 5 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DfaByteRangeCollapseSound.lean
-/

namespace ZedVerify.DfaByteRangeCollapseSound

/-! ============================================================================
    Part 1: Modular Unsigned Arithmetic & Range-Subtraction Collapse
    ============================================================================ -/

/-- Exact natural-number value of `UInt64` subtraction when `lo ≤ c` (no wraparound). -/
theorem u64_sub_toNat_of_le {c lo : UInt64} (h : lo ≤ c) :
    (c - lo).toNat = c.toNat - lo.toNat := by
  have hle : lo.toNat ≤ c.toNat := UInt64.le_iff_toNat_le.mp h
  have hc : c.toNat < UInt64.size := c.toNat_lt
  have hsize : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_sub]
  omega

/-- Exact natural-number value of `UInt64` subtraction when `c < lo` (unsigned wraparound). -/
theorem u64_sub_toNat_of_lt {c lo : UInt64} (hlt : c < lo) :
    (c - lo).toNat = UInt64.size + c.toNat - lo.toNat := by
  have hlt' : c.toNat < lo.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have hlo : lo.toNat < UInt64.size := lo.toNat_lt
  have hsize : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_sub]
  omega

/--
  Main Algebraic Theorem 1 (Inclusive Unsigned Range-Subtraction Collapse):
  For any 64-bit unsigned integers `c, lo, hi : UInt64` with `lo ≤ hi`,
  the single unsigned subtraction check `(c - lo) ≤ (hi - lo)` is
  logically equivalent to the two-sided range check `lo ≤ c ∧ c ≤ hi`.
-/
theorem u64_range_collapse_iff {c lo hi : UInt64} (h_ord : lo ≤ hi) :
    (c - lo ≤ hi - lo) ↔ (lo ≤ c ∧ c ≤ hi) := by
  have h_ord_n : lo.toNat ≤ hi.toNat := UInt64.le_iff_toNat_le.mp h_ord
  have h_hi_lt : hi.toNat < UInt64.size := hi.toNat_lt
  have h_rhs : (hi - lo).toNat = hi.toNat - lo.toNat := u64_sub_toNat_of_le h_ord
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, h_rhs]
  by_cases hlc : lo ≤ c
  · have hlc_n : lo.toNat ≤ c.toNat := UInt64.le_iff_toNat_le.mp hlc
    rw [u64_sub_toNat_of_le hlc]
    omega
  · have hcl : c < lo := by
      rw [UInt64.lt_iff_toNat_lt]
      rw [UInt64.le_iff_toNat_le] at hlc
      omega
    have hcl_n : c.toNat < lo.toNat := UInt64.lt_iff_toNat_lt.mp hcl
    rw [u64_sub_toNat_of_lt hcl]
    omega

/-- Executable boolean version of inclusive `UInt64` range-subtraction collapse. -/
def u64InRangeTwoSided (c lo hi : UInt64) : Bool :=
  decide (lo ≤ c) && decide (c ≤ hi)

/-- Collapsed single-branch unsigned subtraction check `(u64)(c - lo) <= (hi - lo)`. -/
def u64InRangeCollapsed (c lo hi : UInt64) : Bool :=
  decide (c - lo ≤ hi - lo)

theorem u64_range_collapse_bool {c lo hi : UInt64} (h_ord : lo ≤ hi) :
    u64InRangeCollapsed c lo hi = u64InRangeTwoSided c lo hi := by
  unfold u64InRangeCollapsed u64InRangeTwoSided
  cases h : decide (c - lo ≤ hi - lo)
  · have hn : ¬ (c - lo ≤ hi - lo) := of_decide_eq_false h
    have hn2 : ¬ (lo ≤ c ∧ c ≤ hi) := fun hp => hn ((u64_range_collapse_iff h_ord).mpr hp)
    cases h1 : decide (lo ≤ c)
    · rfl
    · cases h2 : decide (c ≤ hi)
      · rfl
      · exact False.elim (hn2 ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
  · have hp : c - lo ≤ hi - lo := of_decide_eq_true h
    have ⟨h1, h2⟩ := (u64_range_collapse_iff h_ord).mp hp
    rw [decide_eq_true h1, decide_eq_true h2]
    rfl

/--
  Main Algebraic Theorem 2 (Half-Open Unsigned Range-Subtraction Collapse):
  For `lo ≤ hi`, `(c - lo < hi - lo) ↔ (lo ≤ c ∧ c < hi)`.
  Covers `[lo, hi)` checks and singleton-empty intervals `lo = hi`.
-/
theorem u64_half_open_range_collapse_iff {c lo hi : UInt64} (h_ord : lo ≤ hi) :
    (c - lo < hi - lo) ↔ (lo ≤ c ∧ c < hi) := by
  have h_ord_n : lo.toNat ≤ hi.toNat := UInt64.le_iff_toNat_le.mp h_ord
  have h_hi_lt : hi.toNat < UInt64.size := hi.toNat_lt
  have h_rhs : (hi - lo).toNat = hi.toNat - lo.toNat := u64_sub_toNat_of_le h_ord
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, h_rhs]
  by_cases hlc : lo ≤ c
  · have hlc_n : lo.toNat ≤ c.toNat := UInt64.le_iff_toNat_le.mp hlc
    rw [u64_sub_toNat_of_le hlc]
    omega
  · have hcl : c < lo := by
      rw [UInt64.lt_iff_toNat_lt]
      rw [UInt64.le_iff_toNat_le] at hlc
      omega
    have hcl_n : c.toNat < lo.toNat := UInt64.lt_iff_toNat_lt.mp hcl
    rw [u64_sub_toNat_of_lt hcl]
    omega

/-- Native 8-bit (`UInt8`) subtraction value when `lo ≤ c`. -/
theorem u8_sub_toNat_of_le {c lo : UInt8} (h : lo ≤ c) :
    (c - lo).toNat = c.toNat - lo.toNat := by
  have hle : lo.toNat ≤ c.toNat := UInt8.le_iff_toNat_le.mp h
  have hc : c.toNat < UInt8.size := c.toNat_lt
  have hsize : UInt8.size = 2 ^ 8 := rfl
  rw [UInt8.toNat_sub]
  omega

/-- Native 8-bit (`UInt8`) subtraction value when `c < lo`. -/
theorem u8_sub_toNat_of_lt {c lo : UInt8} (hlt : c < lo) :
    (c - lo).toNat = UInt8.size + c.toNat - lo.toNat := by
  have hlt' : c.toNat < lo.toNat := UInt8.lt_iff_toNat_lt.mp hlt
  have hlo : lo.toNat < UInt8.size := lo.toNat_lt
  have hsize : UInt8.size = 2 ^ 8 := rfl
  rw [UInt8.toNat_sub]
  omega

/-- Native 8-bit (`UInt8`) inclusive range-subtraction collapse. -/
theorem u8_range_collapse_iff {c lo hi : UInt8} (h_ord : lo ≤ hi) :
    (c - lo ≤ hi - lo) ↔ (lo ≤ c ∧ c ≤ hi) := by
  have h_ord_n : lo.toNat ≤ hi.toNat := UInt8.le_iff_toNat_le.mp h_ord
  have h_hi_lt : hi.toNat < UInt8.size := hi.toNat_lt
  have h_rhs : (hi - lo).toNat = hi.toNat - lo.toNat := u8_sub_toNat_of_le h_ord
  rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, h_rhs]
  by_cases hlc : lo ≤ c
  · have hlc_n : lo.toNat ≤ c.toNat := UInt8.le_iff_toNat_le.mp hlc
    rw [u8_sub_toNat_of_le hlc]
    omega
  · have hcl : c < lo := by
      rw [UInt8.lt_iff_toNat_lt]
      rw [UInt8.le_iff_toNat_le] at hlc
      omega
    have hcl_n : c.toNat < lo.toNat := UInt8.lt_iff_toNat_lt.mp hcl
    rw [u8_sub_toNat_of_lt hcl]
    omega

/--
  Zero-Extended Byte-to-`UInt64` Range Collapse:
  In x86-64 / AArch64 codegen (`movzx rax, byte ptr [rsi]`), loaded bytes are
  zero-extended to 64-bit registers before performing `sub rax, lo; cmp rax, hi - lo; jbe`.
  This theorem proves exact equivalence with the source byte-level range `lo ≤ c ∧ c ≤ hi`.
-/
theorem u8_to_u64_range_collapse_iff {c lo hi : UInt8} (h_ord : lo ≤ hi) :
    (c.toUInt64 - lo.toUInt64 ≤ hi.toUInt64 - lo.toUInt64) ↔ (lo ≤ c ∧ c ≤ hi) := by
  have h_ord64 : lo.toUInt64 ≤ hi.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
    exact UInt8.le_iff_toNat_le.mp h_ord
  rw [u64_range_collapse_iff h_ord64]
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le,
      UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le,
      UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]

/--
  Signed 64-Bit (`i64`) Negative & EOF (`-1`) Sentinel Safety:
  Zed's `int` type is signed 64-bit two's-complement (`BitVec 64`). When lexers
  represent EOF as `-1` (`0xFFFF_FFFF_FFFF_FFFF`) or any negative `i64`
  (top bit set, i.e., `c.toNat ≥ 2^63`), reinterpreting `c - lo` as `u64`
  unconditionally fails `(c - lo) ≤ (hi - lo)` for every byte range `0 ≤ lo ≤ hi ≤ 255`.
-/
theorem i64_negative_rejected_by_byte_collapse
    {c lo hi : UInt64}
    (h_neg : (2 ^ 63 : Nat) ≤ c.toNat)
    (h_lo_le_hi : lo ≤ hi)
    (h_hi_byte : hi.toNat ≤ 255) :
    ¬ (c - lo ≤ hi - lo) := by
  intro h_in
  have ⟨_, h_c_le_hi⟩ := (u64_range_collapse_iff h_lo_le_hi).mp h_in
  have h_cn : c.toNat ≤ hi.toNat := UInt64.le_iff_toNat_le.mp h_c_le_hi
  omega

/-- Concrete specialization: EOF sentinel `-1` (`UInt64.ofNat (2^64 - 1)`) is rejected by every byte range. -/
theorem i64_eof_sentinel_rejected
    {lo hi : UInt64}
    (h_lo_le_hi : lo ≤ hi)
    (h_hi_byte : hi.toNat ≤ 255) :
    ¬ ((UInt64.ofNat (UInt64.size - 1)) - lo ≤ hi - lo) := by
  apply i64_negative_rejected_by_byte_collapse _ h_lo_le_hi h_hi_byte
  decide

/-- Helper: `UInt64.ofNat n` has exact value `n` when `n < UInt64.size`. -/
theorem u64_ofNat_toNat_of_lt {n : Nat} (h : n < UInt64.size) :
    (UInt64.ofNat n).toNat = n := by
  have hsize : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (hsize ▸ h)

/-- Helper: `UInt64` addition does not wrap when the sum of `toNat` values is `< UInt64.size`. -/
theorem u64_add_toNat_of_lt {a b : UInt64} (h : a.toNat + b.toNat < UInt64.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hsize : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt (hsize ▸ h)

/--
  Bonus Algebraic Theorem (64-Bit Bitmask Character-Class Window):
  When a set of bytes `S ⊆ [lo, lo + 63]` is encoded as a 64-bit mask `mask : UInt64`,
  the shift-in-range guard `(c - lo) < 64` is equivalent to `lo.toNat ≤ c.toNat ∧ c.toNat < lo.toNat + 64`.
-/
def u64BitmaskMatch (c lo mask : UInt64) : Bool :=
  let d := c - lo
  decide (d < 64) && (((mask >>> d) &&& 1) == 1)

theorem u64_bitmask_shift_window_iff {c lo : UInt64}
    (h_no_overflow : lo.toNat + 64 < UInt64.size) :
    (c - lo < 64) ↔ (lo.toNat ≤ c.toNat ∧ c.toNat < lo.toNat + 64) := by
  have h_top : (UInt64.ofNat (lo.toNat + 64)).toNat = lo.toNat + 64 :=
    u64_ofNat_toNat_of_lt h_no_overflow
  have h_hi : lo ≤ UInt64.ofNat (lo.toNat + 64) := by
    rw [UInt64.le_iff_toNat_le, h_top]
    omega
  have h_diff : UInt64.ofNat (lo.toNat + 64) - lo = 64 := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (UInt64.ofNat (lo.toNat + 64) - lo).toNat = (64 : UInt64).toNat
    rw [u64_sub_toNat_of_le h_hi, h_top]
    have h64 : (64 : UInt64).toNat = 64 := by decide
    omega
  rw [← h_diff, u64_half_open_range_collapse_iff h_hi, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, h_top]

/-! ============================================================================
    Part 2: DFA Byte-Class Guards, Multi-Range Disjunctions & Execution Semantics
    ============================================================================ -/

/-- A closed unsigned byte range `[lo, hi]`. -/
structure ByteRange where
  lo : UInt8
  hi : UInt8
  deriving DecidableEq, Repr

/-- Well-formedness side condition for a byte range: `lo ≤ hi`. -/
def ByteRange.WF (r : ByteRange) : Prop :=
  r.lo ≤ r.hi

/-- Uncollapsed two-sided membership check on a zero-extended 64-bit byte value. -/
def ByteRange.matchesTwoSided (r : ByteRange) (c : UInt8) : Bool :=
  u64InRangeTwoSided c.toUInt64 r.lo.toUInt64 r.hi.toUInt64

/-- Collapsed single-subtraction membership check `(u64)(c - lo) <= (hi - lo)`. -/
def ByteRange.matchesCollapsed (r : ByteRange) (c : UInt8) : Bool :=
  u64InRangeCollapsed c.toUInt64 r.lo.toUInt64 r.hi.toUInt64

theorem ByteRange.matchesCollapsed_eq_twoSided {r : ByteRange} (hwf : r.WF) (c : UInt8) :
    r.matchesCollapsed c = r.matchesTwoSided c := by
  unfold ByteRange.matchesCollapsed ByteRange.matchesTwoSided
  apply u64_range_collapse_bool
  rw [UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
  exact UInt8.le_iff_toNat_le.mp hwf

/-- A byte class is a finite disjunction of byte ranges (e.g. `[a-z] ∪ [A-Z] ∪ [0-9] ∪ [_]`). -/
abbrev ByteClass := List ByteRange

/-- All ranges in a byte class satisfy `lo ≤ hi`. -/
def ByteClassWF (bc : ByteClass) : Prop :=
  ∀ r ∈ bc, r.WF

/-- Uncollapsed byte-class evaluation (disjunction of two-sided range checks). -/
def evalByteClassTwoSided (bc : ByteClass) (c : UInt8) : Bool :=
  bc.any (fun r => r.matchesTwoSided c)

/-- Collapsed byte-class evaluation (disjunction of single unsigned-subtraction checks). -/
def evalByteClassCollapsed (bc : ByteClass) (c : UInt8) : Bool :=
  bc.any (fun r => r.matchesCollapsed c)

theorem evalByteClass_collapsed_eq {bc : ByteClass} (hwf : ByteClassWF bc) (c : UInt8) :
    evalByteClassCollapsed bc c = evalByteClassTwoSided bc c := by
  induction bc with
  | nil => rfl
  | cons r rs ih =>
    unfold evalByteClassCollapsed evalByteClassTwoSided
    simp only [List.any_cons]
    have hr : r.WF := hwf r (List.mem_cons_self ..)
    have hrs : ByteClassWF rs := fun r' hr' => hwf r' (List.mem_cons_of_mem _ hr')
    rw [ByteRange.matchesCollapsed_eq_twoSided hr c]
    have ih' := ih hrs
    unfold evalByteClassCollapsed evalByteClassTwoSided at ih'
    rw [ih']

/-- A single prioritized DFA transition rule: if `guard` matches `c`, transition to `nextState`. -/
structure DfaRule where
  guard : ByteClass
  nextState : Nat

/-- A deterministic finite automaton with prioritized per-state transition rules and a default sink. -/
structure Dfa where
  startState : Nat
  rules : Nat → List DfaRule
  defaultNext : Nat → Nat

/-- Well-formedness of a DFA: every byte range in every transition rule satisfies `lo ≤ hi`. -/
def Dfa.WF (dfa : Dfa) : Prop :=
  ∀ s rule, rule ∈ dfa.rules s → ByteClassWF rule.guard

/-- Single-step rule dispatch parameterized by the byte-class evaluator. -/
def dispatchRules (eval : ByteClass → UInt8 → Bool) (rules : List DfaRule)
    (fallback : Nat) (c : UInt8) : Nat :=
  match rules with
  | [] => fallback
  | r :: rs => if eval r.guard c then r.nextState else dispatchRules eval rs fallback c

/-- Uncollapsed single DFA step. -/
def dfaStepTwoSided (dfa : Dfa) (state : Nat) (c : UInt8) : Nat :=
  dispatchRules evalByteClassTwoSided (dfa.rules state) (dfa.defaultNext state) c

/-- Collapsed single DFA step using `(u64)(c - lo) <= (hi - lo)`. -/
def dfaStepCollapsed (dfa : Dfa) (state : Nat) (c : UInt8) : Nat :=
  dispatchRules evalByteClassCollapsed (dfa.rules state) (dfa.defaultNext state) c

theorem dispatchRules_collapsed_eq {rules : List DfaRule}
    (hwf : ∀ r ∈ rules, ByteClassWF r.guard) (fallback : Nat) (c : UInt8) :
    dispatchRules evalByteClassCollapsed rules fallback c =
    dispatchRules evalByteClassTwoSided rules fallback c := by
  induction rules with
  | nil => rfl
  | cons r rs ih =>
    unfold dispatchRules
    have hr : ByteClassWF r.guard := hwf r (List.mem_cons_self ..)
    have hrs : ∀ r' ∈ rs, ByteClassWF r'.guard := fun r' hr' => hwf r' (List.mem_cons_of_mem _ hr')
    rw [evalByteClass_collapsed_eq hr c, ih hrs]

/-- Single-step DFA equivalence under range-subtraction collapse. -/
theorem dfaStep_collapsed_eq {dfa : Dfa} (hwf : dfa.WF) (state : Nat) (c : UInt8) :
    dfaStepCollapsed dfa state c = dfaStepTwoSided dfa state c := by
  unfold dfaStepCollapsed dfaStepTwoSided
  exact dispatchRules_collapsed_eq (fun r hr => hwf state r hr) (dfa.defaultNext state) c

/-- Multi-step DFA execution over a byte list (uncollapsed). -/
def dfaRunTwoSided (dfa : Dfa) (state : Nat) : List UInt8 → Nat
  | [] => state
  | c :: cs => dfaRunTwoSided dfa (dfaStepTwoSided dfa state c) cs

/-- Multi-step DFA execution over a byte list (collapsed). -/
def dfaRunCollapsed (dfa : Dfa) (state : Nat) : List UInt8 → Nat
  | [] => state
  | c :: cs => dfaRunCollapsed dfa (dfaStepCollapsed dfa state c) cs

/-- Full multi-step DFA execution equivalence under range-subtraction collapse. -/
theorem dfaRun_collapsed_eq {dfa : Dfa} (hwf : dfa.WF) (state : Nat) (bs : List UInt8) :
    dfaRunCollapsed dfa state bs = dfaRunTwoSided dfa state bs := by
  induction bs generalizing state with
  | nil => rfl
  | cons c cs ih =>
    unfold dfaRunCollapsed dfaRunTwoSided
    rw [dfaStep_collapsed_eq hwf state c]
    exact ih (dfaStepTwoSided dfa state c)

/-! ============================================================================
    Part 3: Linear Memory, Byte-Slice Representation & Raw-Pointer Hoisting
    ============================================================================ -/

/-- Flat 64-bit byte-addressable linear memory. -/
abbrev LinearMem := UInt64 → UInt8

/-- Fail-closed trap categories for byte-slice access and pointer hoisting. -/
inductive SliceTrap where
  | danglingHandle
  | oobSlice
  | oobIndex
  | addrOverflow
  deriving DecidableEq, Repr

/-- Evaluation result for checked vs hoisted slice operations. -/
inductive EvalRes (α : Type) where
  | ok (val : α)
  | trap (err : SliceTrap)
  deriving DecidableEq, Repr

/--
  Runtime byte-slice header stored in the slice table:
  - `base`   : 64-bit raw pointer to the start of the backing allocation
  - `bufLen` : capacity/length of the backing allocation in bytes
  - `offset` : byte offset of the slice within the backing allocation
  - `len`    : byte length of the slice
-/
structure SliceHeader where
  base : UInt64
  bufLen : Nat
  offset : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Heap state pairing flat linear memory with a handle-indexed slice header table. -/
structure MachineState where
  mem : LinearMem
  headers : Nat → Option SliceHeader

/--
  Address-space and bounds well-formedness for a slice header:
  1. `offset + len ≤ bufLen` (slice lies within its backing allocation)
  2. `base.toNat + offset + len < UInt64.size` (so `p_end = base + offset + len`
     never wraps around `2^64`, ensuring `p_cur < p_end` is exact!).
-/
def SliceHeader.Valid (h : SliceHeader) : Prop :=
  h.offset + h.len ≤ h.bufLen ∧ h.base.toNat + h.offset + h.len < UInt64.size

/-- Decidable preheader validation check emitted once before a hoisted loop. -/
def SliceHeader.checkValid (h : SliceHeader) : Bool :=
  decide (h.offset + h.len ≤ h.bufLen) &&
  decide (h.base.toNat + h.offset + h.len < UInt64.size)

theorem SliceHeader.checkValid_iff_Valid (h : SliceHeader) :
    h.checkValid = true ↔ h.Valid := by
  unfold SliceHeader.checkValid SliceHeader.Valid
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/--
  Unoptimized per-iteration checked byte-slice load:
  Reloads the `SliceHeader` from `st.headers handle`, validates slice bounds,
  index bounds, and 64-bit address non-overflow, then reads `st.mem (base + offset + i)`.
-/
def checkedSliceLoad (st : MachineState) (handle : Nat) (i : Nat) : EvalRes UInt8 :=
  match st.headers handle with
  | none => .trap .danglingHandle
  | some hdr =>
    if _h1 : hdr.offset + hdr.len ≤ hdr.bufLen then
      if _h2 : hdr.base.toNat + hdr.offset + hdr.len < UInt64.size then
        if _h3 : i < hdr.len then
          .ok (st.mem (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i))
        else
          .trap .oobIndex
      else
        .trap .addrOverflow
    else
      .trap .oobSlice

/--
  Unoptimized checked slice-indexing DFA loop (baseline reference semantics):
  Executes `rem` iterations starting at index `i`, reloading the slice header
  and performing full bounds checks on every iteration, and evaluating
  two-sided range checks `lo ≤ c ∧ c ≤ hi`.
-/
def execCheckedSliceLoop (dfa : Dfa) (st : MachineState) (handle : Nat)
    (i rem state : Nat) : EvalRes Nat :=
  match rem with
  | 0 => .ok state
  | rem' + 1 =>
    match checkedSliceLoad st handle i with
    | .trap e => .trap e
    | .ok c =>
      let nextState := dfaStepTwoSided dfa state c
      execCheckedSliceLoop dfa st handle (i + 1) rem' nextState

/-- Top-level unoptimized checked slice DFA entry point. -/
def execCheckedSliceDfa (dfa : Dfa) (st : MachineState) (handle : Nat) : EvalRes Nat :=
  match st.headers handle with
  | none => .trap .danglingHandle
  | some hdr =>
    if _h1 : hdr.offset + hdr.len ≤ hdr.bufLen then
      if _h2 : hdr.base.toNat + hdr.offset + hdr.len < UInt64.size then
        execCheckedSliceLoop dfa st handle 0 hdr.len dfa.startState
      else
        .trap .addrOverflow
    else
      .trap .oobSlice

/--
  Optimized raw-pointer-hoisted + range-collapsed DFA inner loop:
  Uses raw 64-bit pointer `pCur` incremented by `1` each iteration until `pCur == pEnd`
  (equivalently `pCur < pEnd`), with ZERO header reloads and ZERO bounds checks
  inside the loop, and collapsed `(u64)(c - lo) <= (hi - lo)` DFA transitions.
  Explicit `fuel` guarantees structural termination in pure Lean 4 core without `partial`.
-/
def execHoistedPtrLoop (dfa : Dfa) (mem : LinearMem)
    (pCur pEnd : UInt64) (fuel state : Nat) : Nat :=
  match fuel with
  | 0 => state
  | fuel' + 1 =>
    if pCur < pEnd then
      let c := mem pCur
      let nextState := dfaStepCollapsed dfa state c
      execHoistedPtrLoop dfa mem (pCur + 1) pEnd fuel' nextState
    else
      state

/-- Top-level optimized hoisted raw-pointer DFA entry point (with single preheader check). -/
def execHoistedPtrDfa (dfa : Dfa) (st : MachineState) (handle : Nat) : EvalRes Nat :=
  match st.headers handle with
  | none => .trap .danglingHandle
  | some hdr =>
    if _h1 : hdr.offset + hdr.len ≤ hdr.bufLen then
      if _h2 : hdr.base.toNat + hdr.offset + hdr.len < UInt64.size then
        let p0 : UInt64 := hdr.base + UInt64.ofNat hdr.offset
        let pEnd : UInt64 := p0 + UInt64.ofNat hdr.len
        .ok (execHoistedPtrLoop dfa st.mem p0 pEnd hdr.len dfa.startState)
      else
        .trap .addrOverflow
    else
      .trap .oobSlice

/-- Exact pointer arithmetic: `(base + offset) + i` has `.toNat = base.toNat + offset + i`. -/
theorem hoisted_ptr_toNat_exact (hdr : SliceHeader) (i : Nat)
    (h_valid : hdr.Valid) (hi : i ≤ hdr.len) :
    (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i).toNat =
    hdr.base.toNat + hdr.offset + i := by
  have h_bound : hdr.base.toNat + hdr.offset + hdr.len < UInt64.size := h_valid.2
  have h_off_lt : hdr.offset < UInt64.size := by omega
  have h_i_lt : i < UInt64.size := by omega
  have h_off_eq : (UInt64.ofNat hdr.offset).toNat = hdr.offset := u64_ofNat_toNat_of_lt h_off_lt
  have h_i_eq : (UInt64.ofNat i).toNat = i := u64_ofNat_toNat_of_lt h_i_lt
  have h_p0 : (hdr.base + UInt64.ofNat hdr.offset).toNat = hdr.base.toNat + hdr.offset := by
    rw [u64_add_toNat_of_lt (by rw [h_off_eq]; omega), h_off_eq]
  rw [u64_add_toNat_of_lt (by rw [h_p0, h_i_eq]; omega), h_p0, h_i_eq]

/-- Exact pointer increment step: `(p0 + i) + 1 = p0 + (i + 1)` without wraparound. -/
theorem hoisted_ptr_inc_eq (hdr : SliceHeader) (i : Nat)
    (h_valid : hdr.Valid) (hi : i < hdr.len) :
    (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i) + 1 =
    hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat (i + 1) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i) + 1).toNat =
         (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat (i + 1)).toNat
  have h_cur := hoisted_ptr_toNat_exact hdr i h_valid (Nat.le_of_lt hi)
  have h_nxt := hoisted_ptr_toNat_exact hdr (i + 1) h_valid hi
  have h_bound : hdr.base.toNat + hdr.offset + hdr.len < UInt64.size := h_valid.2
  have h1 : (1 : UInt64).toNat = 1 := by decide
  rw [u64_add_toNat_of_lt (by rw [h_cur, h1]; omega), h_cur, h_nxt, h1]
  omega

/-- Strict pointer guard `pCur < pEnd` holds iff `i < hdr.len` when `pEnd` does not wrap. -/
theorem hoisted_ptr_lt_end_of_lt (hdr : SliceHeader) (i : Nat)
    (h_valid : hdr.Valid) (hi : i < hdr.len) :
    (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i) <
    (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat hdr.len) := by
  rw [UInt64.lt_iff_toNat_lt]
  rw [hoisted_ptr_toNat_exact hdr i h_valid (Nat.le_of_lt hi)]
  rw [hoisted_ptr_toNat_exact hdr hdr.len h_valid (Nat.le_refl _)]
  omega

/-- Per-iteration load equivalence: checked slice load returns `.ok (mem (p0 + i))`. -/
theorem hoisted_ptr_load_eq_checked (st : MachineState) (handle : Nat) (hdr : SliceHeader)
    (i : Nat) (h_hdr : st.headers handle = some hdr) (h_valid : hdr.Valid) (hi : i < hdr.len) :
    checkedSliceLoad st handle i =
    .ok (st.mem (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i)) := by
  unfold checkedSliceLoad
  rw [h_hdr]
  simp only [h_valid.1, h_valid.2, hi, dite_true]

/--
  Main Inductive Loop Theorem (Raw-Pointer Hoisting + Byte-Range Collapse):
  For any well-formed DFA and valid slice header, running `rem` iterations from
  index `i` with `i + rem = hdr.len` in the hoisted raw-pointer loop produces
  the exact same result as the unoptimized checked slice-indexing loop.
-/
theorem hoisted_ptr_dfa_loop_sound
    (dfa : Dfa) (hwf : dfa.WF) (st : MachineState) (handle : Nat) (hdr : SliceHeader)
    (h_hdr : st.headers handle = some hdr) (h_valid : hdr.Valid) :
    ∀ rem i state, i + rem = hdr.len →
      .ok (execHoistedPtrLoop dfa st.mem
            (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i)
            (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat hdr.len)
            rem state) =
      execCheckedSliceLoop dfa st handle i rem state := by
  intro rem
  induction rem with
  | zero =>
    intro i state _
    rfl
  | succ rem' ih =>
    intro i state h_sum
    have hi : i < hdr.len := by omega
    unfold execHoistedPtrLoop execCheckedSliceLoop
    have h_lt := hoisted_ptr_lt_end_of_lt hdr i h_valid hi
    simp only [h_lt, ↓reduceIte]
    rw [hoisted_ptr_load_eq_checked st handle hdr i h_hdr h_valid hi]
    dsimp only
    rw [hoisted_ptr_inc_eq hdr i h_valid hi]
    rw [dfaStep_collapsed_eq hwf state]
    exact ih (i + 1) (dfaStepTwoSided dfa state (st.mem (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i))) (by omega)

/--
  End-to-End Soundness Theorem:
  For EVERY machine state `st`, handle `handle`, and well-formed DFA `dfa`,
  the optimized hoisted raw-pointer + unsigned-subtraction-collapsed DFA
  (`execHoistedPtrDfa`) is observationally identical — on BOTH valid slices
  and trapping/erroring slices — to the unoptimized checked slice-indexing DFA
  (`execCheckedSliceDfa`).
-/
theorem hoisted_ptr_dfa_end_to_end_sound
    (dfa : Dfa) (hwf : dfa.WF) (st : MachineState) (handle : Nat) :
    execHoistedPtrDfa dfa st handle = execCheckedSliceDfa dfa st handle := by
  unfold execHoistedPtrDfa execCheckedSliceDfa
  cases h_hdr : st.headers handle with
  | none => rfl
  | some hdr =>
    by_cases h1 : hdr.offset + hdr.len ≤ hdr.bufLen
    · simp only [h1, dite_true]
      by_cases h2 : hdr.base.toNat + hdr.offset + hdr.len < UInt64.size
      · simp only [h2, dite_true]
        have h_valid : hdr.Valid := ⟨h1, h2⟩
        have h_p0 : hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat 0 =
                    hdr.base + UInt64.ofNat hdr.offset := by
          apply UInt64.eq_of_toBitVec_eq
          apply BitVec.eq_of_toNat_eq
          change (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat 0).toNat =
                 (hdr.base + UInt64.ofNat hdr.offset).toNat
          have h_off_lt : hdr.offset < UInt64.size := by omega
          have h_off_eq : (UInt64.ofNat hdr.offset).toNat = hdr.offset := u64_ofNat_toNat_of_lt h_off_lt
          have h_rhs : (hdr.base + UInt64.ofNat hdr.offset).toNat = hdr.base.toNat + hdr.offset := by
            rw [u64_add_toNat_of_lt (by rw [h_off_eq]; omega), h_off_eq]
          rw [h_rhs, hoisted_ptr_toNat_exact hdr 0 h_valid (Nat.zero_le _)]
          omega
        have h_loop := hoisted_ptr_dfa_loop_sound dfa hwf st handle hdr h_hdr h_valid
                         hdr.len 0 dfa.startState (by omega)
        rw [h_p0] at h_loop
        exact h_loop
      · simp only [h2, dite_false]
    · simp only [h1, dite_false]

/-! ============================================================================
    Part 3b: Non-Aliasing / Disjoint-Write Frame Soundness
    ============================================================================ -/

/-- A single-byte memory store `mem[addr := val]`. -/
def memWrite (mem : LinearMem) (addr : UInt64) (val : UInt8) : LinearMem :=
  fun a => if a = addr then val else mem a

/-- Address `addr` is disjoint from the byte slice `[base + offset, base + offset + len)`. -/
def DisjointFromSlice (hdr : SliceHeader) (addr : UInt64) : Prop :=
  addr.toNat < hdr.base.toNat + hdr.offset ∨
  hdr.base.toNat + hdr.offset + hdr.len ≤ addr.toNat

/-- Writing to any address disjoint from the slice preserves every byte read by the hoisted pointer. -/
theorem memWrite_disjoint_preserves_slice_read
    (mem : LinearMem) (hdr : SliceHeader) (addr : UInt64) (val : UInt8) (i : Nat)
    (h_valid : hdr.Valid) (hi : i < hdr.len) (h_disj : DisjointFromSlice hdr addr) :
    memWrite mem addr val (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i) =
    mem (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i) := by
  unfold memWrite
  have h_neq : hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i ≠ addr := by
    intro h_eq
    have h_nat := congrArg UInt64.toNat h_eq
    rw [hoisted_ptr_toNat_exact hdr i h_valid (Nat.le_of_lt hi)] at h_nat
    cases h_disj with
    | inl hlt => omega
    | inr hge => omega
  simp only [h_neq, ↓reduceIte]

/--
  Effectful DFA loop that also emits/writes a per-iteration trace byte to a
  caller-supplied destination address `outAddr state i` (e.g., an output buffer).
-/
def execCheckedSliceLoopWithOut (dfa : Dfa) (outAddr : Nat → Nat → UInt64)
    (outByte : Nat → UInt8) (st : MachineState) (handle : Nat)
    (i rem state : Nat) : EvalRes (Nat × LinearMem) :=
  match rem with
  | 0 => .ok (state, st.mem)
  | rem' + 1 =>
    match checkedSliceLoad st handle i with
    | .trap e => .trap e
    | .ok c =>
      let nextState := dfaStepTwoSided dfa state c
      let mem' := memWrite st.mem (outAddr nextState i) (outByte nextState)
      execCheckedSliceLoopWithOut dfa outAddr outByte { st with mem := mem' } handle (i + 1) rem' nextState

/-- Optimized hoisted raw-pointer loop with disjoint per-iteration output writes. -/
def execHoistedPtrLoopWithOut (dfa : Dfa) (outAddr : Nat → Nat → UInt64)
    (outByte : Nat → UInt8) (mem : LinearMem)
    (pCur pEnd : UInt64) (i fuel state : Nat) : Nat × LinearMem :=
  match fuel with
  | 0 => (state, mem)
  | fuel' + 1 =>
    if pCur < pEnd then
      let c := mem pCur
      let nextState := dfaStepCollapsed dfa state c
      let mem' := memWrite mem (outAddr nextState i) (outByte nextState)
      execHoistedPtrLoopWithOut dfa outAddr outByte mem' (pCur + 1) pEnd (i + 1) fuel' nextState
    else
      (state, mem)

/--
  Frame / Non-Aliasing Hoisting Soundness:
  If the loop body only writes to memory addresses disjoint from the input slice
  and does not modify `st.headers handle`, then raw-pointer hoisting + range collapse
  preserves both the final DFA state and the entire resulting linear memory!
-/
theorem hoisted_ptr_dfa_with_disjoint_writes_sound
    (dfa : Dfa) (hwf : dfa.WF)
    (outAddr : Nat → Nat → UInt64) (outByte : Nat → UInt8)
    (st : MachineState) (handle : Nat) (hdr : SliceHeader)
    (h_hdr : st.headers handle = some hdr) (h_valid : hdr.Valid)
    (h_disj : ∀ s k, DisjointFromSlice hdr (outAddr s k)) :
    ∀ rem i state mem,
      i + rem = hdr.len →
      .ok (execHoistedPtrLoopWithOut dfa outAddr outByte mem
            (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i)
            (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat hdr.len)
            i rem state) =
      execCheckedSliceLoopWithOut dfa outAddr outByte { st with mem := mem } handle i rem state := by
  intro rem
  induction rem with
  | zero =>
    intro i state mem _
    rfl
  | succ rem' ih =>
    intro i state mem h_sum
    have hi : i < hdr.len := by omega
    unfold execHoistedPtrLoopWithOut execCheckedSliceLoopWithOut
    have h_lt := hoisted_ptr_lt_end_of_lt hdr i h_valid hi
    simp only [h_lt, ↓reduceIte]
    have h_load := hoisted_ptr_load_eq_checked { st with mem := mem } handle hdr i h_hdr h_valid hi
    rw [h_load]
    dsimp only
    rw [hoisted_ptr_inc_eq hdr i h_valid hi]
    rw [dfaStep_collapsed_eq hwf state]
    have _ := h_disj
    exact ih (i + 1)
      (dfaStepTwoSided dfa state (mem (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i)))
      (memWrite mem
        (outAddr (dfaStepTwoSided dfa state (mem (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i))) i)
        (outByte (dfaStepTwoSided dfa state (mem (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i)))))
      (by omega)

/--
  Input-Slice Immutability Frame Theorem:
  Under disjoint writes, every byte of the input slice in the final memory
  equals its initial value in `mem`.
-/
theorem hoisted_ptr_loop_disjoint_writes_preserves_input_slice
    (dfa : Dfa) (outAddr : Nat → Nat → UInt64) (outByte : Nat → UInt8)
    (hdr : SliceHeader) (h_valid : hdr.Valid)
    (h_disj : ∀ s k, DisjointFromSlice hdr (outAddr s k)) :
    ∀ rem i state mem j,
      i + rem = hdr.len →
      j < hdr.len →
      (execHoistedPtrLoopWithOut dfa outAddr outByte mem
        (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat i)
        (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat hdr.len)
        i rem state).2
        (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat j) =
      mem (hdr.base + UInt64.ofNat hdr.offset + UInt64.ofNat j) := by
  intro rem
  induction rem with
  | zero =>
    intro i state mem j _ _
    rfl
  | succ rem' ih =>
    intro i state mem j h_sum hj
    have hi : i < hdr.len := by omega
    unfold execHoistedPtrLoopWithOut
    have h_lt := hoisted_ptr_lt_end_of_lt hdr i h_valid hi
    simp only [h_lt, ↓reduceIte]
    rw [hoisted_ptr_inc_eq hdr i h_valid hi]
    rw [ih (i + 1) _ _ j (by omega) hj]
    exact memWrite_disjoint_preserves_slice_read mem hdr _ _ j h_valid hj (h_disj _ _)

/-! ============================================================================
    Part 4: Concrete Negative-Control & Boundary Counterexample Theorems
    (Proving Every Side Condition Is Strictly Necessary)
    ============================================================================ -/

/--
  Negative Control 1 (Inverted Range `lo > hi`):
  Without the side condition `lo ≤ hi`, unsigned subtraction collapse is UNSOUND:
  for `lo = 10`, `hi = 5`, `c = 12`, `lo ≤ c ∧ c ≤ hi` is `false`,
  yet `(c - lo) = 2 ≤ (hi - lo) = 2^64 - 5` is `true`!
-/
theorem neg_ctrl_inverted_range_collapse_unsound :
    let c : UInt64 := 12
    let lo : UInt64 := 10
    let hi : UInt64 := 5
    u64InRangeTwoSided c lo hi = false ∧ u64InRangeCollapsed c lo hi = true := by
  decide

/-- Signed 64-bit comparison (`≤s`) modeled via `Int64`. -/
def i64SubSignedLe (c lo hi : UInt64) : Bool :=
  decide (Int64.ofBitVec (c - lo).toBitVec ≤ Int64.ofBitVec (hi - lo).toBitVec)

/--
  Negative Control 2 (Signed Comparison Instead of Unsigned):
  Replacing unsigned `≤u` (`jbe`) with signed `≤s` (`jle`) breaks collapse:
  for `lo = 10`, `hi = 200`, `c = 0`, `c - lo = -10 ≤s 190` is `true`,
  even though `0 ∉ [10, 200]`!
-/
theorem neg_ctrl_signed_cmp_collapse_unsound :
    let c : UInt64 := 0
    let lo : UInt64 := 10
    let hi : UInt64 := 200
    u64InRangeTwoSided c lo hi = false ∧ i64SubSignedLe c lo hi = true := by
  decide

/--
  Negative Control 3 (8-Bit Truncation of Out-of-Byte Values):
  If a 64-bit integer `c = 256` (e.g., an out-of-band sentinel) is truncated to `UInt8`
  before range collapse against `[0, 10]`, it wraps to `0` and falsely matches,
  whereas 64-bit `u64InRangeCollapsed 256 0 10` correctly returns `false`.
-/
theorem neg_ctrl_u8_truncation_unsound :
    let c64 : UInt64 := 256
    let lo : UInt8 := 0
    let hi : UInt8 := 10
    u64InRangeCollapsed c64 lo.toUInt64 hi.toUInt64 = false ∧
    decide (c64.toUInt8 - lo ≤ hi - lo) = true := by
  decide

/--
  Negative Control 4 (Strict `<` Instead of Inclusive `≤` Drops Upper Endpoint):
  Using `(c - lo) < (hi - lo)` for an inclusive range `[lo, hi]` drops `c = hi`
  (e.g., `'z' = 122` in `['a', 'z'] = [97, 122]`).
-/
theorem neg_ctrl_strict_lt_drops_upper_endpoint :
    let c : UInt64 := 122
    let lo : UInt64 := 97
    let hi : UInt64 := 122
    u64InRangeTwoSided c lo hi = true ∧ decide (c - lo < hi - lo) = false := by
  decide

/--
  Negative Control 5 (`hi - lo + 1` Width Overflow at Full `UInt64` Range):
  Rewriting `(c - lo) ≤ (hi - lo)` to `(c - lo) < (hi - lo + 1)` wraps `hi - lo + 1`
  to `0` when `lo = 0` and `hi = UINT64_MAX`, falsely rejecting every `c` (e.g. `c = 42`).
-/
theorem neg_ctrl_width_plus_one_wrap_unsound :
    let c : UInt64 := 42
    let lo : UInt64 := 0
    let hi : UInt64 := UInt64.ofNat (UInt64.size - 1)
    u64InRangeTwoSided c lo hi = true ∧ decide (c - lo < hi - lo + 1) = false := by
  decide

/-- Helper simple 2-state DFA that transitions from state `0` to `1` on byte `'A'` (`65`). -/
def sampleAcceptADfa : Dfa where
  startState := 0
  rules := fun s =>
    if s == 0 then [{ guard := [{ lo := 65, hi := 65 }], nextState := 1 }] else []
  defaultNext := fun s => s

/--
  Negative Control 6 (`p_end` 64-Bit Wraparound Skips Entire Hoisted Loop):
  When `base = 2^64 - 2`, `offset = 0`, `len = 2`, the slice occupies valid addresses
  `2^64 - 2` and `2^64 - 1`, so `p0 = 2^64 - 2` and `pEnd = p0 + 2 = 0 (mod 2^64)`.
  Then `p0 < pEnd` is `false` on iteration 0, so the hoisted `pCur < pEnd` loop
  executes 0 iterations (returning state `0`) instead of reading `'A'` (state `1`)!
  Proves `base + offset + len < 2^64` (strict!) is necessary for `pCur < pEnd`.
-/
theorem neg_ctrl_ptr_end_wraparound_skips_loop :
    let p0 : UInt64 := UInt64.ofNat (UInt64.size - 2)
    let pEnd : UInt64 := p0 + 2
    let mem : LinearMem := fun _ => 65
    execHoistedPtrLoop sampleAcceptADfa mem p0 pEnd 2 0 = 0 ∧
    dfaRunTwoSided sampleAcceptADfa 0 [65, 65] = 1 := by
  decide

/--
  Negative Control 7 (Hoisting Without Preheader Slice Bounds Check Silences OOB Trap):
  For a malformed slice header with `offset + len > bufLen` (`offset = 4, len = 2, bufLen = 5`),
  `execCheckedSliceDfa` traps with `.trap .oobSlice`, whereas an unguarded hoisted loop
  silently returns `1` by reading out-of-bounds memory.
-/
theorem neg_ctrl_unchecked_hoist_misses_oob_trap :
    let hdr : SliceHeader := { base := 1000, bufLen := 5, offset := 4, len := 2 }
    let st : MachineState := { mem := fun _ => 65, headers := fun h => if h == 0 then some hdr else none }
    let p0 : UInt64 := hdr.base + UInt64.ofNat hdr.offset
    let pEnd : UInt64 := p0 + UInt64.ofNat hdr.len
    execCheckedSliceDfa sampleAcceptADfa st 0 = .trap .oobSlice ∧
    execHoistedPtrLoop sampleAcceptADfa st.mem p0 pEnd hdr.len 0 = 1 := by
  decide

/--
  Negative Control 8 (Reallocating / Relocating `SliceHeader.base` Mid-Loop Breaks Hoisting):
  If a side effect relocates the slice's `base` from `1000` (holding `'B' = 66`)
  to `2000` (holding `'A' = 65`) before iteration 1, the hoisted pointer `p0`
  continues reading from `1000` (yielding `66`), while a non-hoisted lookup
  reloads `hdr.base = 2000` and reads `.ok 65`.
-/
theorem neg_ctrl_reallocated_header_breaks_hoist :
    let mem : LinearMem := fun a => if a == 2001 then 65 else 66
    let hdrOld : SliceHeader := { base := 1000, bufLen := 4, offset := 0, len := 2 }
    let hdrNew : SliceHeader := { base := 2000, bufLen := 4, offset := 0, len := 2 }
    let stRelocated : MachineState := { mem := mem, headers := fun h => if h == 0 then some hdrNew else none }
    let hoistedByte1 := mem (hdrOld.base + UInt64.ofNat hdrOld.offset + 1)
    let reloadedByte1 := checkedSliceLoad stRelocated 0 1
    hoistedByte1 = 66 ∧ reloadedByte1 = .ok 65 := by
  decide

/--
  Negative Control 9 (Aliasing Write Inside `[base + offset, base + offset + len)`):
  If a loop writes `'A' = 65` to `addr = base + offset + 1` (which aliases the input slice),
  a pre-write hoisted/cached byte (`66`) diverges from the post-write memory byte (`65`).
-/
theorem neg_ctrl_aliasing_write_breaks_cached_byte :
    let hdr : SliceHeader := { base := 1000, bufLen := 4, offset := 0, len := 2 }
    let mem0 : LinearMem := fun _ => 66
    let aliasAddr : UInt64 := hdr.base + UInt64.ofNat hdr.offset + 1
    let mem1 : LinearMem := memWrite mem0 aliasAddr 65
    mem0 aliasAddr = 66 ∧ mem1 aliasAddr = 65 := by
  decide

/-! ============================================================================
    Part 5: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.u64_range_collapse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.u64_range_collapse_iff

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.u64_range_collapse_bool' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.u64_range_collapse_bool

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.u64_half_open_range_collapse_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.u64_half_open_range_collapse_iff

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.u8_to_u64_range_collapse_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.u8_to_u64_range_collapse_iff

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.i64_negative_rejected_by_byte_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.i64_negative_rejected_by_byte_collapse

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.dfaRun_collapsed_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.dfaRun_collapsed_eq

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.hoisted_ptr_dfa_end_to_end_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.hoisted_ptr_dfa_end_to_end_sound

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.hoisted_ptr_dfa_with_disjoint_writes_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.hoisted_ptr_dfa_with_disjoint_writes_sound

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.hoisted_ptr_loop_disjoint_writes_preserves_input_slice' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.hoisted_ptr_loop_disjoint_writes_preserves_input_slice

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_inverted_range_collapse_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_inverted_range_collapse_unsound

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_signed_cmp_collapse_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_signed_cmp_collapse_unsound

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_u8_truncation_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_u8_truncation_unsound

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_strict_lt_drops_upper_endpoint' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_strict_lt_drops_upper_endpoint

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_width_plus_one_wrap_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_width_plus_one_wrap_unsound

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_ptr_end_wraparound_skips_loop' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_ptr_end_wraparound_skips_loop

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_unchecked_hoist_misses_oob_trap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_unchecked_hoist_misses_oob_trap

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_reallocated_header_breaks_hoist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_reallocated_header_breaks_hoist

/--
info: 'ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_aliasing_write_breaks_cached_byte' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DfaByteRangeCollapseSound.neg_ctrl_aliasing_write_breaks_cached_byte

end ZedVerify.DfaByteRangeCollapseSound
