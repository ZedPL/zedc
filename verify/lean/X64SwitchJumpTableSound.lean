/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Multi-Way `cmp + br_if` Switch Lowering to Balanced Binary-Search Trees,
  Dense Jump Tables, and Branchless `@cryptosafe` `cmov` Dispatch
  (`zed/backend/x64/switch_lut.zed`, `zed/selfhost/codegen/match_plan.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64SwitchJumpTableSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — 64-Bit Machine Words, Two's-Complement Wraparound & Unsigned Range Checks
      - `Word64 := BitVec 64`, `MAX_JT_SPAN = 4096`
      - Exact signed/unsigned comparison bridges (`word64_slt_iff`, `word64_ult_iff`)
      - Exact 64-bit unsigned subtraction range check (`word64_sub_ult_iff_signed_range`):
        proving `(x - lo) <_u span ↔ lo ≤_s x ∧ x <_s lo + span` for all `x : Word64`
        whenever `lo.toInt + span ≤ 2^63` (including negative `x` and `INT64_MIN` wraparound)

    Part 2 — Source Multi-Way `cmp + br_if` Switch IR & First-Arm-Wins Canonicalization
      - `SwitchCase`, `SwitchSpec`, `evalLinearChain`, `evalSwitchSpec`
      - `KeysSorted`, `StrictlyAsc`, `dedupSorted` (mirroring `mp_dedup_sorted`)
      - `dedupSorted_strictlyAsc` and `dedupSorted_preserves_eval`
      - Divide-and-conquer split lemma `evalLinearChain_append_split`

    Part 3 — Balanced Binary-Search Tree Lowering, Exact Equivalence & O(log K) Depth
      - `BstTree`, `evalBst`, constructive balanced `buildBst` (`mid = len / 2`)
      - `buildBst_sound`: exact target equivalence for all 64-bit scrutinees `x : Word64`
      - `buildBst_default_preserved`: default fallback preservation on all misses
      - `bstDepth_buildBst_le`: exact logarithmic depth bound (`≤ ceilLog2 n + 1`, `≤ 13` for `n ≤ 4096`)

    Part 4 — Dense Jump Table Lowering, Zero Out-of-Bounds Loads & Default Preservation
      - `JumpTable`, `MemFault`, `evalJumpTableChecked`, `buildJumpTable`, `DenseRangeValid`
      - `jt_never_oob`: zero out-of-bounds table loads across all `2^64` scrutinees
      - `buildJumpTable_sound`: exact target equivalence for all `x : Word64`
      - `buildJumpTable_default_preserved`: out-of-range and sparse-hole default preservation

    Part 5 — Branchless `@cryptosafe` Reverse-Scan `cmov` Lowering
      - `evalBranchlessCmov` (reverse-order scan mirroring `x64_emit_cryptosafe_ct_fn`)
      - `branchlessCmov_eq_linearChain`: exact first-arm-wins equivalence even with duplicates
      - `branchlessCmov_trace_len_const`: secret-independent constant-length execution trace

    Part 6 — Small-Step x86-64/IR CFG Operational Semantics & Perceus RC-Balance Conservation
      - `RcHeap`, `MachineState`, `CfgInstr`, `CfgProgram`, inductive `Step` & `Steps`
      - `step_deterministic`, `dispatch_preserves_rc_balance` (Perceus RC conservation)
      - Verified CFG compilers: `compileLinearCfg`, `compileBstCfg`, `compileJumpTableCfg`
      - Operational simulation theorems: `linearCfg_reaches_spec`, `bstCfg_reaches_spec`,
        `jumpTableCfg_reaches_spec`, and unified `lowerSwitch_end_to_end_sound`

    Part 7 — Counterexample / Negative-Control Theorems (`¬ ...`)
      - Signed bounds check (`jge`) instead of unsigned (`jae`) causes OOB fault
      - Unsorted BST misses present keys
      - Last-arm-wins deduplication diverges from `cmp + br_if` chain
      - 64-bit signed span overflow aliases `INT64_MIN` into an in-bounds table slot
      - Forward `cmov` scan violates first-arm-wins semantics on duplicate keys
      - Missing boxed `expected_tag` guard misdispatches wrong-tag scrutinees
      - Unguarded `rc_dec` along a dispatch edge breaks Perceus RC-balance conservation

    Part 8 — Executable Kernel-Checked Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64SwitchJumpTableSound.lean
-/

namespace ZedVerify.X64SwitchJumpTableSound

/-! ============================================================================
    Part 1: 64-Bit Machine Words, Two's-Complement Wraparound & Range Checks
    ============================================================================ -/

/-- Exact 64-bit two's-complement machine word representing x86-64 GPR values (`rdi`, `rax`). -/
abbrev Word64 := BitVec 64

/-- Basic-block / target label identifier in CFG operational semantics. -/
abbrev BlockId := Nat

/-- Maximum dense jump-table / `.rodata` LUT span matching `X64S_K[#maxSpan]` in
    `zed/backend/x64/switch_lut.zed`. -/
def MAX_JT_SPAN : Nat := 4096

/-- Exact `2^63` signed 64-bit upper bound (`INT64_MAX + 1`). -/
def INT64_LIMIT : Int := 2 ^ 63

/-- Exact `2^64` unsigned 64-bit modulus. -/
def UINT64_MOD : Nat := 2 ^ 64

/-- Signed less-than on `Word64` (`cmp + jl`) agrees with mathematical integer `<`. -/
theorem word64_slt_iff (x y : Word64) :
    x.slt y = true ↔ x.toInt < y.toInt :=
  BitVec.slt_iff_toInt_lt

/-- Negated signed less-than (`cmp + jge`) agrees with mathematical integer `≥`. -/
theorem word64_slt_false_iff (x y : Word64) :
    x.slt y = false ↔ y.toInt ≤ x.toInt := by
  constructor
  · intro h
    if hlt : x.toInt < y.toInt then
      have h2 : x.slt y = true := (word64_slt_iff x y).2 hlt
      rw [h] at h2
      cases h2
    else
      omega
  · intro h
    cases hcmp : x.slt y
    · rfl
    · have h1 : x.toInt < y.toInt := (word64_slt_iff x y).1 hcmp
      omega

/-- Unsigned less-than on `Word64` (`cmp + jb` / fallthrough of `jae`) agrees with `Nat` `<`. -/
theorem word64_ult_iff (x y : Word64) :
    x.ult y = true ↔ x.toNat < y.toNat :=
  BitVec.ult_iff_toNat_lt

/-- Unsigned greater-or-equal (`cmp + jae` taken) agrees with `Nat` `≥`. -/
theorem word64_ult_false_iff (x y : Word64) :
    x.ult y = false ↔ y.toNat ≤ x.toNat := by
  constructor
  · intro h
    if hlt : x.toNat < y.toNat then
      have h2 : x.ult y = true := (word64_ult_iff x y).2 hlt
      rw [h] at h2
      cases h2
    else
      omega
  · intro h
    cases hcmp : x.ult y
    · rfl
    · have h1 : x.toNat < y.toNat := (word64_ult_iff x y).1 hcmp
      omega

/-- Equality on `Word64` is equivalent to equality of signed `Int` interpretations. -/
theorem word64_eq_iff_toInt_eq (x y : Word64) :
    x = y ↔ x.toInt = y.toInt := by
  constructor
  · intro h; subst h; rfl
  · exact BitVec.eq_of_toInt_eq

/-- `Word64` `BEq` reflects propositional equality. -/
theorem word64_beq_iff (x y : Word64) :
    (x == y) = true ↔ x = y := by
  simp

/-- Exact 64-bit unsigned subtraction value `(x - lo).toNat` equals `x.toInt - lo.toInt`
    whenever `lo.toInt ≤ x.toInt` and `x.toInt < lo.toInt + span` with `span < 2^64`. -/
theorem word64_sub_toNat_eq_signed_diff (x lo : Word64) (span : Nat)
    (hspan : span < UINT64_MOD)
    (hle : lo.toInt ≤ x.toInt)
    (hlt : x.toInt < lo.toInt + (span : Int)) :
    ((x - lo).toNat : Int) = x.toInt - lo.toInt ∧ (x - lo).toNat < span := by
  have hxlt : x.toNat < 2 ^ 64 := x.isLt
  have hllt : lo.toNat < 2 ^ 64 := lo.isLt
  have hx := BitVec.toInt_eq_toNat_cond x
  have hl := BitVec.toInt_eq_toNat_cond lo
  have hsub : (x - lo).toNat = (2 ^ 64 - lo.toNat + x.toNat) % 2 ^ 64 := BitVec.toNat_sub x lo
  unfold UINT64_MOD at hspan
  constructor <;> omega

/-- **Fundamental x86-64 Unsigned Range-Check Theorem (`sub rdi, lo; cmp rdi, span; jae def`)**:
    When the signed interval `[lo, lo + span)` does not overflow `INT64_MAX`
    (`lo.toInt + span ≤ 2^63`) and `span < 2^64`, the single unsigned 64-bit comparison
    `(x - lo) <_u span` holds **if and only if** `lo.toInt ≤ x.toInt < lo.toInt + span`
    for **every** 64-bit scrutinee `x` (including `INT64_MIN` and negative wraparound). -/
theorem word64_sub_ult_iff_signed_range (x lo : Word64) (span : Nat)
    (hspan : span < UINT64_MOD)
    (hnoovf : lo.toInt + (span : Int) ≤ INT64_LIMIT) :
    (x - lo).ult (BitVec.ofNat 64 span) = true ↔
      (lo.toInt ≤ x.toInt ∧ x.toInt < lo.toInt + (span : Int)) := by
  rw [word64_ult_iff]
  have hof : (BitVec.ofNat 64 span).toNat = span := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hspan
  rw [hof]
  have hxlt : x.toNat < 2 ^ 64 := x.isLt
  have hllt : lo.toNat < 2 ^ 64 := lo.isLt
  have hx := BitVec.toInt_eq_toNat_cond x
  have hl := BitVec.toInt_eq_toNat_cond lo
  have hsub : (x - lo).toNat = (2 ^ 64 - lo.toNat + x.toNat) % 2 ^ 64 := BitVec.toNat_sub x lo
  unfold UINT64_MOD at hspan
  unfold INT64_LIMIT at hnoovf
  omega

/-- Adding an in-range offset `idx < span` to `lo` produces exact signed value `lo.toInt + idx`
    when `lo.toInt + span ≤ 2^63`. -/
theorem word64_add_ofNat_toInt (lo : Word64) (span idx : Nat)
    (hidx : idx < span)
    (hspan : span < UINT64_MOD)
    (hnoovf : lo.toInt + (span : Int) ≤ INT64_LIMIT) :
    (lo + BitVec.ofNat 64 idx).toInt = lo.toInt + (idx : Int) := by
  have hllt : lo.toNat < 2 ^ 64 := lo.isLt
  have hl := BitVec.toInt_eq_toNat_cond lo
  have hadd_int := BitVec.toInt_eq_toNat_cond (lo + BitVec.ofNat 64 idx)
  have hadd_nat : (lo + BitVec.ofNat 64 idx).toNat = (lo.toNat + (BitVec.ofNat 64 idx).toNat) % 2 ^ 64 :=
    BitVec.toNat_add lo (BitVec.ofNat 64 idx)
  have hof : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat]
    unfold UINT64_MOD at hspan
    exact Nat.mod_eq_of_lt (Nat.lt_trans hidx hspan)
  rw [hof] at hadd_nat
  unfold UINT64_MOD at hspan
  unfold INT64_LIMIT at hnoovf
  omega

/-- Round-trip offset recovery: `((lo + idx) - lo).toNat = idx` for `idx < span`. -/
theorem word64_add_sub_cancel_toNat (lo : Word64) (span idx : Nat)
    (hidx : idx < span)
    (hspan : span < UINT64_MOD)
    (hnoovf : lo.toInt + (span : Int) ≤ INT64_LIMIT) :
    ((lo + BitVec.ofNat 64 idx) - lo).toNat = idx := by
  have hti := word64_add_ofNat_toInt lo span idx hidx hspan hnoovf
  have hdiff := word64_sub_toNat_eq_signed_diff (lo + BitVec.ofNat 64 idx) lo span hspan
    (by omega) (by omega)
  omega

/-- Inverse round-trip: if `lo.toInt ≤ x.toInt < lo.toInt + span`, then
    `lo + BitVec.ofNat 64 (x - lo).toNat = x`. -/
theorem word64_lo_add_sub_eq (x lo : Word64) (span : Nat)
    (hspan : span < UINT64_MOD)
    (hnoovf : lo.toInt + (span : Int) ≤ INT64_LIMIT)
    (hle : lo.toInt ≤ x.toInt)
    (hlt : x.toInt < lo.toInt + (span : Int)) :
    lo + BitVec.ofNat 64 (x - lo).toNat = x := by
  have ⟨hdiff, hlt_span⟩ := word64_sub_toNat_eq_signed_diff x lo span hspan hle hlt
  have hti := word64_add_ofNat_toInt lo span (x - lo).toNat hlt_span hspan hnoovf
  apply BitVec.eq_of_toInt_eq
  omega

/-- Any scrutinee `x` with `x.toInt < lo.toInt` fails the unsigned range check (`jae` taken),
    preventing negative wraparound from ever reaching the table load. -/
theorem word64_below_lo_fails_ult (x lo : Word64) (span : Nat)
    (hspan : span < UINT64_MOD)
    (hnoovf : lo.toInt + (span : Int) ≤ INT64_LIMIT)
    (hbelow : x.toInt < lo.toInt) :
    (x - lo).ult (BitVec.ofNat 64 span) = false := by
  cases h : (x - lo).ult (BitVec.ofNat 64 span)
  · rfl
  · have ⟨hle, _⟩ := (word64_sub_ult_iff_signed_range x lo span hspan hnoovf).1 h
    omega

/-! ============================================================================
    Part 2: Source Multi-Way `cmp + br_if` Switch IR & First-Arm-Wins Semantics
    ============================================================================ -/

/-- A single case arm `(key, target)` in a multi-way `cmp + br_if` dispatch chain. -/
structure SwitchCase where
  key : Word64
  target : BlockId
  deriving DecidableEq, Repr

/-- Complete source switch specification with optional boxed-`Unknown` runtime tag guard
    (`expectedTag = some t` mirrors `expected_tag >= 0` in `switch_lut.zed`). -/
structure SwitchSpec where
  cases : List SwitchCase
  defaultTarget : BlockId
  expectedTag : Option Word64
  deriving DecidableEq, Repr

/-- Reference semantics of a multi-way `cmp + br_if` linear dispatch chain:
    tests each case in order; first matching key wins, otherwise falls through to `defTgt`. -/
def evalLinearChain : List SwitchCase → BlockId → Word64 → BlockId
  | [], defTgt, _ => defTgt
  | c :: rest, defTgt, x =>
    if x == c.key then c.target else evalLinearChain rest defTgt x

/-- Complete source semantics of `SwitchSpec`, including optional boxed runtime tag guard. -/
def evalSwitchSpec (spec : SwitchSpec) (tag scrut : Word64) : BlockId :=
  match spec.expectedTag with
  | some exp =>
    if tag == exp then evalLinearChain spec.cases spec.defaultTarget scrut
    else spec.defaultTarget
  | none =>
    evalLinearChain spec.cases spec.defaultTarget scrut

/-- Weakly ascending signed key order (`k_i ≤_s k_{i+1}`). -/
def KeysSorted : List SwitchCase → Prop
  | [] => True
  | [_] => True
  | c1 :: c2 :: rest => c1.key.toInt ≤ c2.key.toInt ∧ KeysSorted (c2 :: rest)

/-- Strictly ascending signed key order (`k_i <_s k_{i+1}`), matching `x64s_keys_strict_asc`. -/
def StrictlyAsc : List SwitchCase → Prop
  | [] => True
  | [_] => True
  | c1 :: c2 :: rest => c1.key.toInt < c2.key.toInt ∧ StrictlyAsc (c2 :: rest)

/-- Every strictly ascending case list is weakly sorted. -/
theorem strictlyAsc_imp_sorted : ∀ {cs : List SwitchCase}, StrictlyAsc cs → KeysSorted cs
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨hlt, hrest⟩ => ⟨Int.le_of_lt hlt, strictlyAsc_imp_sorted hrest⟩

/-- Tail of a strictly ascending list is strictly ascending. -/
theorem strictlyAsc_tail {c : SwitchCase} {rest : List SwitchCase}
    (h : StrictlyAsc (c :: rest)) : StrictlyAsc rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h.2

/-- Every element in the tail of a strictly ascending list has strictly greater signed key. -/
theorem strictlyAsc_head_lt_mem : ∀ {c : SwitchCase} {rest : List SwitchCase},
    StrictlyAsc (c :: rest) → ∀ d ∈ rest, c.key.toInt < d.key.toInt
  | _, [], _, _, hmem => by cases hmem
  | c, c2 :: rest, ⟨hlt, hrest⟩, d, hmem => by
    cases hmem with
    | head => exact hlt
    | tail _ htail =>
      have h2 := strictlyAsc_head_lt_mem hrest d htail
      omega

/-- Every element in the tail of a weakly sorted list has `≥` signed key. -/
theorem keysSorted_head_le_mem : ∀ {c : SwitchCase} {rest : List SwitchCase},
    KeysSorted (c :: rest) → ∀ d ∈ rest, c.key.toInt ≤ d.key.toInt
  | _, [], _, _, hmem => by cases hmem
  | c, c2 :: rest, ⟨hle, hrest⟩, d, hmem => by
    cases hmem with
    | head => exact hle
    | tail _ htail =>
      have h2 := keysSorted_head_le_mem hrest d htail
      omega

/-- If no case in `cs` has key `x`, `evalLinearChain` returns `defTgt`. -/
theorem evalLinearChain_default_of_not_mem (cs : List SwitchCase) (defTgt : BlockId) (x : Word64)
    (hno : ∀ c ∈ cs, c.key ≠ x) :
    evalLinearChain cs defTgt x = defTgt := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold evalLinearChain
    have hne : c.key ≠ x := hno c (List.mem_cons_self ..)
    have hbeq : (x == c.key) = false := by
      cases hb : (x == c.key)
      · rfl
      · exfalso; exact hne ((word64_beq_iff x c.key).1 hb).symm
    rw [hbeq]
    exact ih (fun d hd => hno d (List.mem_cons_of_mem c hd))

/-- For a strictly ascending list, any case `c ∈ cs` with `c.key = x` is uniquely hit. -/
theorem evalLinearChain_strictlyAsc_hit (cs : List SwitchCase) (defTgt : BlockId) (c : SwitchCase)
    (hasc : StrictlyAsc cs) (hmem : c ∈ cs) :
    evalLinearChain cs defTgt c.key = c.target := by
  induction cs with
  | nil => cases hmem
  | cons a rest ih =>
    unfold evalLinearChain
    cases hmem with
    | head =>
      simp
    | tail _ htail =>
      have hlt : a.key.toInt < c.key.toInt := strictlyAsc_head_lt_mem hasc c htail
      have hne : (c.key == a.key) = false := by
        cases hb : (c.key == a.key)
        · rfl
        · have heq := (word64_beq_iff c.key a.key).1 hb
          rw [heq] at hlt; omega
      rw [hne]
      exact ih (strictlyAsc_tail hasc) htail

/-- First-arm-wins deduplication over a weakly sorted case list, mirroring former helper mp_dedup_sorted (refactored/removed from `zed/selfhost/codegen/match_plan.zed`): skips any subsequent entry whose key equals the
    immediately kept predecessor's key. -/
def dedupSortedAux (prev : Word64) : List SwitchCase → List SwitchCase
  | [] => []
  | c :: rest =>
    if c.key == prev then dedupSortedAux prev rest
    else c :: dedupSortedAux c.key rest

/-- Top-level first-arm-wins deduplicator for sorted case lists. -/
def dedupSorted : List SwitchCase → List SwitchCase
  | [] => []
  | c :: rest => c :: dedupSortedAux c.key rest

/-- Invariant: `dedupSortedAux` on a sorted tail `rest` with `prev ≤ rest` yields a
    `StrictlyAsc` list whose elements all satisfy `prev < d.key`. -/
theorem dedupSortedAux_strictlyAsc (prev : Word64) (rest : List SwitchCase)
    (hsort : KeysSorted rest)
    (hge : ∀ d ∈ rest, prev.toInt ≤ d.key.toInt) :
    StrictlyAsc (dedupSortedAux prev rest) ∧
      ∀ d ∈ dedupSortedAux prev rest, prev.toInt < d.key.toInt := by
  induction rest generalizing prev with
  | nil => exact ⟨trivial, fun _ h => by cases h⟩
  | cons c tl ih =>
    unfold dedupSortedAux
    cases hb : (c.key == prev)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsort_tl : KeysSorted tl := by
        cases tl with
        | nil => trivial
        | cons _ _ => exact hsort.2
      have hge_c : ∀ d ∈ tl, c.key.toInt ≤ d.key.toInt := keysSorted_head_le_mem hsort
      have ⟨hasc_tl, hgt_c⟩ := ih c.key hsort_tl hge_c
      have hle_p : prev.toInt ≤ c.key.toInt := hge c (List.mem_cons_self ..)
      have hne : c.key ≠ prev := fun heq => by
        have : (c.key == prev) = true := (word64_beq_iff _ _).2 heq
        rw [hb] at this; cases this
      have hlt_pc : prev.toInt < c.key.toInt := by
        have hti : c.key.toInt ≠ prev.toInt := fun h => hne ((word64_eq_iff_toInt_eq _ _).2 h)
        omega
      constructor
      · cases hres : dedupSortedAux c.key tl with
        | nil => trivial
        | cons d ds =>
          have hmem_d : d ∈ dedupSortedAux c.key tl := by rw [hres]; exact List.mem_cons_self ..
          have hlt_cd := hgt_c d hmem_d
          rw [hres] at hasc_tl
          exact ⟨hlt_cd, hasc_tl⟩
      · intro d hd
        cases hd with
        | head => exact hlt_pc
        | tail _ hmem =>
          have hcd := hgt_c d hmem
          omega
    · simp only [↓reduceIte]
      have hsort_tl : KeysSorted tl := by
        cases tl with
        | nil => trivial
        | cons _ _ => exact hsort.2
      exact ih prev hsort_tl (fun d hd => hge d (List.mem_cons_of_mem c hd))

/-- First-arm-wins deduplication turns any weakly sorted list into a strictly ascending list. -/
theorem dedupSorted_strictlyAsc (cs : List SwitchCase) (hsort : KeysSorted cs) :
    StrictlyAsc (dedupSorted cs) := by
  cases cs with
  | nil => trivial
  | cons c rest =>
    dsimp only [dedupSorted]
    have hsort_rest : KeysSorted rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hsort.2
    have hge : ∀ d ∈ rest, c.key.toInt ≤ d.key.toInt := keysSorted_head_le_mem hsort
    have ⟨hasc, hgt⟩ := dedupSortedAux_strictlyAsc c.key rest hsort_rest hge
    cases hres : dedupSortedAux c.key rest with
    | nil => trivial
    | cons d ds =>
      have hmem_d : d ∈ dedupSortedAux c.key rest := by rw [hres]; exact List.mem_cons_self ..
      rw [hres] at hasc
      exact ⟨hgt d hmem_d, hasc⟩

/-- Helper: skipping duplicates of `prev` does not change `evalLinearChain` when `x ≠ prev`. -/
theorem evalLinearChain_dedupSortedAux (prev : Word64) (rest : List SwitchCase)
    (defTgt : BlockId) (x : Word64)
    (hsort : KeysSorted rest)
    (hge : ∀ d ∈ rest, prev.toInt ≤ d.key.toInt)
    (hne : x ≠ prev) :
    evalLinearChain (dedupSortedAux prev rest) defTgt x = evalLinearChain rest defTgt x := by
  induction rest generalizing prev with
  | nil => rfl
  | cons c tl ih =>
    dsimp only [dedupSortedAux]
    have hsort_tl : KeysSorted tl := by
      cases tl with
      | nil => trivial
      | cons _ _ => exact hsort.2
    cases hb : (c.key == prev)
    · simp only [Bool.false_eq_true, ↓reduceIte, evalLinearChain]
      cases hxc : (x == c.key)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne_c : x ≠ c.key := fun h => by
          have : (x == c.key) = true := (word64_beq_iff _ _).2 h
          rw [hxc] at this; cases this
        exact ih c.key hsort_tl (keysSorted_head_le_mem hsort) hne_c
      · simp only [↓reduceIte]
    · simp only [↓reduceIte]
      have hcp : c.key = prev := (word64_beq_iff _ _).1 hb
      conv => rhs; unfold evalLinearChain
      have hxc : (x == c.key) = false := by
        cases h : (x == c.key)
        · rfl
        · exfalso; exact hne (hcp ▸ (word64_beq_iff _ _).1 h)
      rw [hxc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih prev hsort_tl (fun d hd => hge d (List.mem_cons_of_mem c hd)) hne

/-- **First-Arm-Wins Canonicalization Soundness**:
    Deduplicating a sorted case list preserves exact `cmp + br_if` dispatch semantics
    for **every** 64-bit scrutinee `x : Word64`. -/
theorem dedupSorted_preserves_eval (cs : List SwitchCase) (defTgt : BlockId) (x : Word64)
    (hsort : KeysSorted cs) :
    evalLinearChain (dedupSorted cs) defTgt x = evalLinearChain cs defTgt x := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    dsimp only [dedupSorted, evalLinearChain]
    cases hxc : (x == c.key)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsort_rest : KeysSorted rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hsort.2
      have hne : x ≠ c.key := fun h => by
        have : (x == c.key) = true := (word64_beq_iff _ _).2 h
        rw [hxc] at this; cases this
      exact evalLinearChain_dedupSortedAux c.key rest defTgt x hsort_rest
        (keysSorted_head_le_mem hsort) hne
    · simp only [↓reduceIte]

/-- `StrictlyAsc` is preserved on both halves of an `append` decomposition. -/
theorem strictlyAsc_append_left : ∀ {l r : List SwitchCase},
    StrictlyAsc (l ++ r) → StrictlyAsc l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, _, ⟨hlt, hrest⟩ => ⟨hlt, strictlyAsc_append_left hrest⟩

theorem strictlyAsc_append_right : ∀ {l r : List SwitchCase},
    StrictlyAsc (l ++ r) → StrictlyAsc r
  | [], _, h => h
  | _ :: _, _, h => strictlyAsc_append_right (strictlyAsc_tail h)

/-- Every key in `l` is strictly less than every key in `r` when `StrictlyAsc (l ++ r)`. -/
theorem strictlyAsc_append_lt : ∀ {l r : List SwitchCase},
    StrictlyAsc (l ++ r) → ∀ a ∈ l, ∀ b ∈ r, a.key.toInt < b.key.toInt
  | [], _, _, _, ha, _, _ => by cases ha
  | _ :: tl, r, hasc, a, ha, b, hb => by
    cases ha with
    | head =>
      exact strictlyAsc_head_lt_mem hasc b (List.mem_append_right tl hb)
    | tail _ hmem =>
      exact strictlyAsc_append_lt (strictlyAsc_tail hasc) a hmem b hb

/-- Divide-and-conquer evaluation lemma for `evalLinearChain` across a pivot split `l ++ r`:
    if every key in `l` is `< pivot` and every key in `r` is `≥ pivot`, then `evalLinearChain`
    on `l ++ r` routes `x <_s pivot` to `l` and `x ≥_s pivot` to `r`. -/
theorem evalLinearChain_append_split (l r : List SwitchCase) (pivot : Word64)
    (defTgt : BlockId) (x : Word64)
    (hl : ∀ a ∈ l, a.key.toInt < pivot.toInt)
    (hr : ∀ b ∈ r, pivot.toInt ≤ b.key.toInt) :
    evalLinearChain (l ++ r) defTgt x =
      if x.slt pivot then evalLinearChain l defTgt x else evalLinearChain r defTgt x := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    cases hcmp : x.slt pivot
    · simp
    · simp only [↓reduceIte, evalLinearChain]
      have hlt : x.toInt < pivot.toInt := (word64_slt_iff x pivot).1 hcmp
      exact evalLinearChain_default_of_not_mem r defTgt x (fun b hb heq => by
        have hge := hr b hb
        rw [heq] at hge; omega)
  | cons a tl ih =>
    simp only [List.cons_append, evalLinearChain]
    have ha_lt : a.key.toInt < pivot.toInt := hl a (List.mem_cons_self ..)
    cases hcmp : x.slt pivot
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hge_p : pivot.toInt ≤ x.toInt := (word64_slt_false_iff x pivot).1 hcmp
      have hne : (x == a.key) = false := by
        cases hb : (x == a.key)
        · rfl
        · have heq := (word64_beq_iff x a.key).1 hb
          rw [heq] at hge_p; omega
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (fun c hc => hl c (List.mem_cons_of_mem a hc))
      rw [hcmp] at hrec
      simpa using hrec
    · simp only [↓reduceIte]
      cases hxa : (x == a.key)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih (fun c hc => hl c (List.mem_cons_of_mem a hc))
        rw [hcmp] at hrec
        simpa using hrec
      · simp

/-! ============================================================================
    Part 3: Balanced Binary-Search Tree Lowering & O(log K) Depth Bound
    ============================================================================ -/

/-- Binary-search dispatch tree lowered from a sorted `cmp + br_if` switch chain,
    matching `x64_emit_bsearch_fn` (`cmp + jl + jmp` internal nodes, `cmp + jne` leaves). -/
inductive BstTree where
  | empty
  | leaf (key : Word64) (target : BlockId)
  | branch (pivot : Word64) (left right : BstTree)
  deriving DecidableEq, Repr

/-- Evaluates a `BstTree` on 64-bit scrutinee `x` with default fallback `defTgt`. -/
def evalBst : BstTree → BlockId → Word64 → BlockId
  | .empty, defTgt, _ => defTgt
  | .leaf k tgt, defTgt, x => if x == k then tgt else defTgt
  | .branch pv l r, defTgt, x =>
    if x.slt pv then evalBst l defTgt x else evalBst r defTgt x

/-- Depth (maximum comparison chain length) of a `BstTree`. -/
def bstDepth : BstTree → Nat
  | .empty => 0
  | .leaf _ _ => 1
  | .branch _ l r => 1 + Nat.max (bstDepth l) (bstDepth r)

/-- Total number of nodes (leaves + internal branches) in a `BstTree`. -/
def bstSize : BstTree → Nat
  | .empty => 0
  | .leaf _ _ => 1
  | .branch _ l r => 1 + bstSize l + bstSize r

/-- Constructive balanced binary-search tree builder splitting at `mid = cs.length / 2`,
    matching `mid = lo + cnt div 2` in `x64_emit_bsearch_fn` and `mp_build_bsearch_tree`. -/
def buildBst (cs : List SwitchCase) : BstTree :=
  match cs with
  | [] => .empty
  | [c] => .leaf c.key c.target
  | c1 :: c2 :: rest =>
    let cs' := c1 :: c2 :: rest
    let mid := cs'.length / 2
    let left := cs'.take mid
    let right := cs'.drop mid
    match right with
    | [] => .empty
    | pv :: _ => .branch pv.key (buildBst left) (buildBst right)
termination_by cs.length
decreasing_by
  · simp; omega
  · simp; omega

/-- Helper: `cs.drop (cs.length / 2)` is non-empty whenever `cs.length ≥ 2`. -/
theorem drop_half_nonempty (cs : List SwitchCase) (hlen : cs.length ≥ 2) :
    (cs.drop (cs.length / 2)) ≠ [] := by
  intro heq
  have hlen_drop : (cs.drop (cs.length / 2)).length = cs.length - cs.length / 2 :=
    List.length_drop
  rw [heq] at hlen_drop
  simp at hlen_drop
  omega

/-- Unfolding lemma for `buildBst` on lists of length `≥ 2`. -/
theorem buildBst_branch_eq (c1 c2 : SwitchCase) (rest : List SwitchCase)
    (pv : SwitchCase) (rtail : List SwitchCase)
    (hr : (c1 :: c2 :: rest).drop ((c1 :: c2 :: rest).length / 2) = pv :: rtail) :
    buildBst (c1 :: c2 :: rest) =
      .branch pv.key
        (buildBst ((c1 :: c2 :: rest).take ((c1 :: c2 :: rest).length / 2)))
        (buildBst (pv :: rtail)) := by
  conv => lhs; unfold buildBst
  dsimp only
  rw [hr]

/-- Unfolding lemma for `buildBst` on a singleton list. -/
theorem buildBst_singleton (c : SwitchCase) :
    buildBst [c] = .leaf c.key c.target := by
  unfold buildBst; rfl

/-- **Balanced BST Lowering Soundness**:
    For any strictly ascending case list `cs` and **every** 64-bit scrutinee `x : Word64`,
    `evalBst (buildBst cs) defTgt x` equals `evalLinearChain cs defTgt x`. -/
theorem buildBst_sound (cs : List SwitchCase) (defTgt : BlockId) (x : Word64)
    (hasc : StrictlyAsc cs) :
    evalBst (buildBst cs) defTgt x = evalLinearChain cs defTgt x := by
  induction hn : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    match cs with
    | [] =>
      unfold buildBst evalBst evalLinearChain
      rfl
    | [c] =>
      unfold buildBst evalBst evalLinearChain
      rfl
    | c1 :: c2 :: rest =>
      let cs' := c1 :: c2 :: rest
      let mid := cs'.length / 2
      let left := cs'.take mid
      let right := cs'.drop mid
      have hlen : cs'.length ≥ 2 := by simp [cs']
      have hne_r : right ≠ [] := drop_half_nonempty cs' hlen
      cases hr : right with
      | nil => exact absurd hr hne_r
      | cons pv rtail =>
        have hsplit : left ++ (pv :: rtail) = cs' := by
          rw [← hr]
          exact List.take_append_drop mid cs'
        have hasc_app : StrictlyAsc (left ++ (pv :: rtail)) := by
          rw [hsplit]; exact hasc
        have hasc_l : StrictlyAsc left := strictlyAsc_append_left hasc_app
        have hasc_r : StrictlyAsc (pv :: rtail) := strictlyAsc_append_right hasc_app
        have hl_lt : ∀ a ∈ left, a.key.toInt < pv.key.toInt := fun a ha =>
          strictlyAsc_append_lt hasc_app a ha pv (List.mem_cons_self ..)
        have hr_ge : ∀ b ∈ (pv :: rtail), pv.key.toInt ≤ b.key.toInt := by
          intro b hb
          cases hb with
          | head => exact Int.le_refl _
          | tail _ hmem =>
            exact Int.le_of_lt (strictlyAsc_head_lt_mem hasc_r b hmem)
        have hcs_len : cs'.length = n := hn
        have hlen_l_eq : left.length = mid := by
          have h1 : left.length = min mid cs'.length := List.length_take
          rw [h1]
          exact Nat.min_eq_left (Nat.div_le_self cs'.length 2)
        have hlen_l : left.length < n := by omega
        have hlen_r : (pv :: rtail).length < n := by
          have : right.length = cs'.length - mid := List.length_drop
          rw [hr] at this
          omega
        have hrec_l := ih left.length hlen_l left hasc_l rfl
        have hrec_r := ih (pv :: rtail).length hlen_r (pv :: rtail) hasc_r rfl
        have hbuild := buildBst_branch_eq c1 c2 rest pv rtail hr
        rw [hbuild]
        unfold evalBst
        rw [hrec_l, hrec_r]
        have hlin := evalLinearChain_append_split left (pv :: rtail) pv.key defTgt x hl_lt hr_ge
        rw [hsplit] at hlin
        exact hlin.symm

/-- Balanced BST preserves `defaultTarget` whenever `x` is not in `cs`. -/
theorem buildBst_default_preserved (cs : List SwitchCase) (defTgt : BlockId) (x : Word64)
    (hasc : StrictlyAsc cs) (hno : ∀ c ∈ cs, c.key ≠ x) :
    evalBst (buildBst cs) defTgt x = defTgt := by
  rw [buildBst_sound cs defTgt x hasc]
  exact evalLinearChain_default_of_not_mem cs defTgt x hno

/-- Exact integer ceiling-log2 upper bound (`2^(ceilLog2 n) ≥ n`). -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + ceilLog2 ((n + 1) / 2)
termination_by n
decreasing_by omega

theorem ceilLog2_le_one {n : Nat} (h : n ≤ 1) : ceilLog2 n = 0 := by
  unfold ceilLog2
  simp [h]

theorem ceilLog2_gt_one {n : Nat} (h : n > 1) :
    ceilLog2 n = 1 + ceilLog2 ((n + 1) / 2) := by
  conv => lhs; unfold ceilLog2
  have hnot : ¬(n ≤ 1) := by omega
  simp [hnot]

/-- Monotonicity of `ceilLog2`. -/
theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind m ih =>
    by_cases ha : a ≤ 1
    · rw [ceilLog2_le_one ha]; exact Nat.zero_le _
    · have hm : m > 1 := by omega
      rw [ceilLog2_gt_one (by omega), ceilLog2_gt_one hm]
      have hsub : (a + 1) / 2 ≤ (m + 1) / 2 := by omega
      have hlt : (m + 1) / 2 < m := by omega
      have hrec := ih ((m + 1) / 2) hlt hsub
      omega

/-- **Logarithmic Depth Bound for `buildBst`**:
    For every case list `cs`, `bstDepth (buildBst cs) ≤ ceilLog2 cs.length + 1`. -/
theorem bstDepth_buildBst_le (cs : List SwitchCase) :
    bstDepth (buildBst cs) ≤ ceilLog2 cs.length + 1 := by
  induction hn : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    match cs with
    | [] =>
      unfold buildBst bstDepth
      omega
    | [_] =>
      unfold buildBst bstDepth
      have hn1 : n ≤ 1 := by simp at hn; omega
      rw [ceilLog2_le_one hn1]
      omega
    | c1 :: c2 :: rest =>
      let cs' := c1 :: c2 :: rest
      let mid := cs'.length / 2
      let left := cs'.take mid
      let right := cs'.drop mid
      have hcs_len : cs'.length = n := hn
      have hlen : cs'.length ≥ 2 := by simp [cs']
      have hne_r : right ≠ [] := drop_half_nonempty cs' hlen
      cases hr : right with
      | nil => exact absurd hr hne_r
      | cons pv rtail =>
        have hbuild := buildBst_branch_eq c1 c2 rest pv rtail hr
        rw [hbuild]
        unfold bstDepth
        have hlen_l_eq : left.length = mid := by
          have h1 : left.length = min mid cs'.length := List.length_take
          rw [h1]
          exact Nat.min_eq_left (Nat.div_le_self cs'.length 2)
        have hlen_r_eq : (pv :: rtail).length = cs'.length - mid := by
          have : right.length = cs'.length - mid := List.length_drop
          rw [hr] at this
          exact this
        have hlen_l_lt : left.length < n := by omega
        have hlen_r_lt : (pv :: rtail).length < n := by omega
        have hl_bound := ih left.length hlen_l_lt left rfl
        have hr_bound := ih (pv :: rtail).length hlen_r_lt (pv :: rtail) rfl
        have hl_le : left.length ≤ (n + 1) / 2 := by omega
        have hr_le : (pv :: rtail).length ≤ (n + 1) / 2 := by omega
        have hlog_l : ceilLog2 left.length ≤ ceilLog2 ((n + 1) / 2) := ceilLog2_mono hl_le
        have hlog_r : ceilLog2 (pv :: rtail).length ≤ ceilLog2 ((n + 1) / 2) := ceilLog2_mono hr_le
        have hlog_n : ceilLog2 n = 1 + ceilLog2 ((n + 1) / 2) := ceilLog2_gt_one (by omega)
        change 1 + Nat.max (bstDepth (buildBst left)) (bstDepth (buildBst (pv :: rtail))) ≤ ceilLog2 n + 1
        have hmax : Nat.max (bstDepth (buildBst left)) (bstDepth (buildBst (pv :: rtail))) ≤
            ceilLog2 ((n + 1) / 2) + 1 := Nat.max_le.2 ⟨by omega, by omega⟩
        rw [hlog_n]
        omega

/-- Exact value `ceilLog2 4096 = 12`. -/
theorem ceilLog2_4096 : ceilLog2 MAX_JT_SPAN = 12 := by
  unfold MAX_JT_SPAN
  rw [ceilLog2_gt_one (by omega)]
  rw [show (4096 + 1) / 2 = 2048 by omega, ceilLog2_gt_one (by omega)]
  rw [show (2048 + 1) / 2 = 1024 by omega, ceilLog2_gt_one (by omega)]
  rw [show (1024 + 1) / 2 = 512 by omega, ceilLog2_gt_one (by omega)]
  rw [show (512 + 1) / 2 = 256 by omega, ceilLog2_gt_one (by omega)]
  rw [show (256 + 1) / 2 = 128 by omega, ceilLog2_gt_one (by omega)]
  rw [show (128 + 1) / 2 = 64 by omega, ceilLog2_gt_one (by omega)]
  rw [show (64 + 1) / 2 = 32 by omega, ceilLog2_gt_one (by omega)]
  rw [show (32 + 1) / 2 = 16 by omega, ceilLog2_gt_one (by omega)]
  rw [show (16 + 1) / 2 = 8 by omega, ceilLog2_gt_one (by omega)]
  rw [show (8 + 1) / 2 = 4 by omega, ceilLog2_gt_one (by omega)]
  rw [show (4 + 1) / 2 = 2 by omega, ceilLog2_gt_one (by omega)]
  rw [show (2 + 1) / 2 = 1 by omega, ceilLog2_le_one (by omega)]

/-- Corollary matching `plan.zed`: for up to `MAX_JT_SPAN = 4096` keys, `buildBst` has depth
    at most `13` (strictly fitting inside the 16-level unrolled evaluator `ms_eval_bsearch_ologk`). -/
theorem bstDepth_le_13_of_max_span (cs : List SwitchCase) (hle : cs.length ≤ MAX_JT_SPAN) :
    bstDepth (buildBst cs) ≤ 13 := by
  have h1 := bstDepth_buildBst_le cs
  have h2 : ceilLog2 cs.length ≤ ceilLog2 MAX_JT_SPAN := ceilLog2_mono hle
  rw [ceilLog2_4096] at h2
  omega

/-! ============================================================================
    Part 4: Dense Jump Table Lowering & Zero Out-of-Bounds Table Loads
    ============================================================================ -/

/-- Memory / dispatch fault kind in checked operational semantics. -/
inductive MemFault where
  | outOfBounds (idx len : Nat)
  | missingBlock (pc : BlockId)
  deriving DecidableEq, Repr

/-- Dense x86-64 jump table (`sub rdi, lo; cmp rdi, span; jae def; jmp [tbl + rdi*4]`). -/
structure JumpTable where
  lo : Word64
  table : List BlockId
  defaultTarget : BlockId
  deriving DecidableEq, Repr

/-- Checked table load: returns `.error (.outOfBounds idx len)` if `idx ≥ tbl.length`. -/
def loadTableChecked (tbl : List BlockId) (idx : Nat) : Except MemFault BlockId :=
  if h : idx < tbl.length then .ok tbl[idx]
  else .error (.outOfBounds idx tbl.length)

/-- Checked evaluation of an x86-64 dense jump table using the exact unsigned range guard
    `(x - lo) <_u table.length` (`sub rdi, lo; cmp rdi, span; jae default`). -/
def evalJumpTableChecked (jt : JumpTable) (x : Word64) : Except MemFault BlockId :=
  let offset := x - jt.lo
  if offset.ult (BitVec.ofNat 64 jt.table.length) then
    loadTableChecked jt.table offset.toNat
  else
    .ok jt.defaultTarget

/-- **Zero Out-of-Bounds Table Loads Theorem**:
    Whenever `jt.table.length < 2^64`, `evalJumpTableChecked jt x` **never** triggers an
    out-of-bounds memory load for **any** 64-bit scrutinee `x : Word64` (even without any
    assumption on `lo`, `x`, or `jt.table` contents!). -/
theorem jt_never_oob (jt : JumpTable) (x : Word64)
    (hlen : jt.table.length < UINT64_MOD) :
    ∃ tgt, evalJumpTableChecked jt x = .ok tgt := by
  unfold evalJumpTableChecked
  dsimp only
  cases hult : (x - jt.lo).ult (BitVec.ofNat 64 jt.table.length)
  · exact ⟨jt.defaultTarget, by simp⟩
  · simp only [↓reduceIte]
    have hlt_nat : (x - jt.lo).toNat < (BitVec.ofNat 64 jt.table.length).toNat :=
      (word64_ult_iff _ _).1 hult
    have hof : (BitVec.ofNat 64 jt.table.length).toNat = jt.table.length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlen
    rw [hof] at hlt_nat
    unfold loadTableChecked
    exact ⟨jt.table[(x - jt.lo).toNat], by simp only [hlt_nat, ↓reduceDIte]⟩

/-- Dense jump-table validity precondition matching `ms_dense_span` / `x64_emit_jump_table_fn`. -/
structure DenseRangeValid (lo : Word64) (span : Nat) (cs : List SwitchCase) : Prop where
  spanPos : 1 ≤ span
  spanMax : span ≤ MAX_JT_SPAN
  noSignedOverflow : lo.toInt + (span : Int) ≤ INT64_LIMIT
  strictlyAsc : StrictlyAsc cs
  keysInRange : ∀ c ∈ cs, lo.toInt ≤ c.key.toInt ∧ c.key.toInt < lo.toInt + (span : Int)

/-- Pure functional jump-table slot lookup: for slot `idx ∈ [0, span)`, evaluates
    `evalLinearChain cs defTgt (lo + idx)` — populating holes with `defTgt` and matching
    entries with their target block. -/
def buildJumpTableSlots (lo : Word64) (cs : List SwitchCase) (defTgt : BlockId) (span : Nat) :
    List BlockId :=
  (List.range span).map (fun idx => evalLinearChain cs defTgt (lo + BitVec.ofNat 64 idx))

/-- Constructive dense jump-table builder over `[lo, lo + span)`. -/
def buildJumpTable (lo : Word64) (span : Nat) (cs : List SwitchCase) (defTgt : BlockId) :
    JumpTable :=
  { lo := lo
    table := buildJumpTableSlots lo cs defTgt span
    defaultTarget := defTgt }

/-- Length of the constructed dense jump table is exactly `span`. -/
theorem buildJumpTable_length (lo : Word64) (span : Nat) (cs : List SwitchCase) (defTgt : BlockId) :
    (buildJumpTable lo span cs defTgt).table.length = span := by
  simp [buildJumpTable, buildJumpTableSlots]

/-- Indexing slot `idx < span` of `buildJumpTable` returns `evalLinearChain cs defTgt (lo + idx)`. -/
theorem buildJumpTable_getElem (lo : Word64) (span idx : Nat) (cs : List SwitchCase)
    (defTgt : BlockId) (hidx : idx < span) :
    (buildJumpTable lo span cs defTgt).table[idx]'(by rw [buildJumpTable_length]; exact hidx) =
      evalLinearChain cs defTgt (lo + BitVec.ofNat 64 idx) := by
  simp [buildJumpTable, buildJumpTableSlots]

/-- **Dense Jump Table Soundness Theorem**:
    Under `DenseRangeValid lo span cs`, for **every** 64-bit scrutinee `x : Word64`,
    `evalJumpTableChecked (buildJumpTable lo span cs defTgt) x` succeeds with zero OOB faults
    and returns the **exact** target block of `evalLinearChain cs defTgt x`. -/
theorem buildJumpTable_sound (lo : Word64) (span : Nat) (cs : List SwitchCase) (defTgt : BlockId)
    (x : Word64) (hvalid : DenseRangeValid lo span cs) :
    evalJumpTableChecked (buildJumpTable lo span cs defTgt) x =
      .ok (evalLinearChain cs defTgt x) := by
  have hspan_mod : span < UINT64_MOD := by
    have := hvalid.spanMax
    unfold MAX_JT_SPAN at this
    unfold UINT64_MOD
    omega
  unfold evalJumpTableChecked
  dsimp only
  have hlen : (buildJumpTable lo span cs defTgt).table.length = span :=
    buildJumpTable_length lo span cs defTgt
  have hlo_eq : (buildJumpTable lo span cs defTgt).lo = lo := rfl
  have hdef_eq : (buildJumpTable lo span cs defTgt).defaultTarget = defTgt := rfl
  rw [hlen, hlo_eq, hdef_eq]
  cases hult : (x - lo).ult (BitVec.ofNat 64 span)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬(lo.toInt ≤ x.toInt ∧ x.toInt < lo.toInt + (span : Int)) := by
      intro hin
      have htrue := (word64_sub_ult_iff_signed_range x lo span hspan_mod hvalid.noSignedOverflow).2 hin
      rw [hult] at htrue
      cases htrue
    have hmiss : ∀ c ∈ cs, c.key ≠ x := by
      intro c hc heq
      have hcr := hvalid.keysInRange c hc
      rw [heq] at hcr
      exact hnot hcr
    rw [evalLinearChain_default_of_not_mem cs defTgt x hmiss]
  · simp only [↓reduceIte]
    have ⟨hle, hlt⟩ :=
      (word64_sub_ult_iff_signed_range x lo span hspan_mod hvalid.noSignedOverflow).1 hult
    have ⟨_, hidx_lt⟩ := word64_sub_toNat_eq_signed_diff x lo span hspan_mod hle hlt
    unfold loadTableChecked
    have hidx_tbl : (x - lo).toNat < (buildJumpTable lo span cs defTgt).table.length := by
      rw [hlen]; exact hidx_lt
    simp only [hidx_tbl, ↓reduceDIte]
    rw [buildJumpTable_getElem lo span (x - lo).toNat cs defTgt hidx_lt]
    rw [word64_lo_add_sub_eq x lo span hspan_mod hvalid.noSignedOverflow hle hlt]

/-- Dense jump table preserves `defaultTarget` for both out-of-range keys and sparse holes. -/
theorem buildJumpTable_default_preserved (lo : Word64) (span : Nat) (cs : List SwitchCase)
    (defTgt : BlockId) (x : Word64) (hvalid : DenseRangeValid lo span cs)
    (hno : ∀ c ∈ cs, c.key ≠ x) :
    evalJumpTableChecked (buildJumpTable lo span cs defTgt) x = .ok defTgt := by
  rw [buildJumpTable_sound lo span cs defTgt x hvalid]
  rw [evalLinearChain_default_of_not_mem cs defTgt x hno]

/-! ============================================================================
    Part 5: Branchless `@cryptosafe` Reverse-Scan `cmov` Lowering
    ============================================================================ -/

/-- Forward `cmove` accumulator fold over a list of cases: updates `acc` to `c.target`
    whenever `x == c.key`, executing zero branches. -/
def evalCmovFold (acc : BlockId) (x : Word64) : List SwitchCase → BlockId
  | [] => acc
  | c :: rest => evalCmovFold (if x == c.key then c.target else acc) x rest

/-- Reverse-scan branchless `@cryptosafe` `cmov` dispatch matching `x64_emit_cryptosafe_ct_fn`
    in `zed/backend/x64/switch_lut.zed`: scans cases in reverse so earlier duplicate arms win. -/
def evalBranchlessCmov (cs : List SwitchCase) (defTgt : BlockId) (x : Word64) : BlockId :=
  evalCmovFold defTgt x cs.reverse

/-- `evalCmovFold` distributes over list concatenation `l ++ r`. -/
theorem evalCmovFold_append (acc : BlockId) (x : Word64) (l r : List SwitchCase) :
    evalCmovFold acc x (l ++ r) = evalCmovFold (evalCmovFold acc x l) x r := by
  induction l generalizing acc with
  | nil => rfl
  | cons c tl ih =>
    simp only [List.cons_append, evalCmovFold]
    exact ih (if x == c.key then c.target else acc)

/-- **Branchless `@cryptosafe` `cmov` Soundness**:
    Scanning `cs` in reverse with unconditional `cmove` produces the **exact** same target
    as `evalLinearChain cs defTgt x` for **every** 64-bit scrutinee `x : Word64` — even on
    unsorted lists with duplicate keys! -/
theorem branchlessCmov_eq_linearChain (cs : List SwitchCase) (defTgt : BlockId) (x : Word64) :
    evalBranchlessCmov cs defTgt x = evalLinearChain cs defTgt x := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold evalBranchlessCmov
    rw [List.reverse_cons, evalCmovFold_append]
    unfold evalCmovFold evalLinearChain
    change (if x == c.key then c.target else evalBranchlessCmov rest defTgt x) =
      if x == c.key then c.target else evalLinearChain rest defTgt x
    rw [ih]

/-- Step-by-step execution trace of `evalBranchlessCmov` (one predicate bit per case). -/
def branchlessCmovTrace (cs : List SwitchCase) (x : Word64) : List Bool :=
  cs.reverse.map (fun c => x == c.key)

/-- Constant-time control-flow trace length: independent of the secret scrutinee `x`. -/
theorem branchlessCmov_trace_len_const (cs : List SwitchCase) (x1 x2 : Word64) :
    (branchlessCmovTrace cs x1).length = cs.length ∧
      (branchlessCmovTrace cs x1).length = (branchlessCmovTrace cs x2).length := by
  simp [branchlessCmovTrace]

/-! ============================================================================
    Part 6: Small-Step x86-64/IR CFG Operational Semantics & RC-Balance Conservation
    ============================================================================ -/

/-- Perceus reference-counted heap model tracking live reference counts per object ID. -/
structure RcHeap where
  rc : Nat → Nat

/-- Decrements the reference count of object `obj` by 1 (used to model buggy RC mutations
    in negative-control proofs). -/
def RcHeap.dec (h : RcHeap) (obj : Nat) : RcHeap :=
  { rc := fun i => if i == obj then h.rc i - 1 else h.rc i }

/-- Small-step x86-64 / ZIR CFG machine state. -/
structure MachineState where
  pc : BlockId
  scrut : Word64
  tag : Word64
  scratch : Word64
  heap : RcHeap
  fault : Option MemFault

/-- CFG instruction set covering source `cmp + br_if` chains, boxed tag guards,
    BST `cmp + jl`, safe dense jump tables, and buggy variants for negative controls. -/
inductive CfgInstr where
  | cmpBrEq (key : Word64) (onEq onNe : BlockId)
  | cmpBrSlt (pivot : Word64) (onLt onGe : BlockId)
  | tagGuard (expected : Word64) (onOk onFail : BlockId)
  | subBoundsJmpTable (lo : Word64) (table : List BlockId) (onOob : BlockId)
  | unsafeSignedJmpTable (lo : Word64) (table : List BlockId) (onOob : BlockId)
  | rcDecThenBr (obj : Nat) (next : BlockId)
  | enterArm (arm : BlockId)
  deriving DecidableEq, Repr

/-- A CFG program maps basic-block IDs to optional instructions. -/
abbrev CfgProgram := BlockId → Option CfgInstr

/-- Single-step operational semantics of `CfgProgram` on `MachineState`. -/
inductive Step (prog : CfgProgram) : MachineState → MachineState → Prop where
  | cmpBrEq_true {s : MachineState} {key : Word64} {onEq onNe : BlockId} :
      s.fault = none →
      prog s.pc = some (.cmpBrEq key onEq onNe) →
      (s.scrut == key) = true →
      Step prog s { s with pc := onEq }
  | cmpBrEq_false {s : MachineState} {key : Word64} {onEq onNe : BlockId} :
      s.fault = none →
      prog s.pc = some (.cmpBrEq key onEq onNe) →
      (s.scrut == key) = false →
      Step prog s { s with pc := onNe }
  | cmpBrSlt_true {s : MachineState} {pv : Word64} {onLt onGe : BlockId} :
      s.fault = none →
      prog s.pc = some (.cmpBrSlt pv onLt onGe) →
      s.scrut.slt pv = true →
      Step prog s { s with pc := onLt }
  | cmpBrSlt_false {s : MachineState} {pv : Word64} {onLt onGe : BlockId} :
      s.fault = none →
      prog s.pc = some (.cmpBrSlt pv onLt onGe) →
      s.scrut.slt pv = false →
      Step prog s { s with pc := onGe }
  | tagGuard_ok {s : MachineState} {exp : Word64} {onOk onFail : BlockId} :
      s.fault = none →
      prog s.pc = some (.tagGuard exp onOk onFail) →
      (s.tag == exp) = true →
      Step prog s { s with pc := onOk }
  | tagGuard_fail {s : MachineState} {exp : Word64} {onOk onFail : BlockId} :
      s.fault = none →
      prog s.pc = some (.tagGuard exp onOk onFail) →
      (s.tag == exp) = false →
      Step prog s { s with pc := onFail }
  | subBoundsJmpTable_hit {s : MachineState} {lo : Word64} {tbl : List BlockId}
      {onOob : BlockId} (hidx : (s.scrut - lo).toNat < tbl.length) :
      s.fault = none →
      prog s.pc = some (.subBoundsJmpTable lo tbl onOob) →
      (s.scrut - lo).ult (BitVec.ofNat 64 tbl.length) = true →
      Step prog s { s with pc := tbl[(s.scrut - lo).toNat], scratch := s.scrut - lo }
  | subBoundsJmpTable_oob_fault {s : MachineState} {lo : Word64} {tbl : List BlockId}
      {onOob : BlockId} :
      s.fault = none →
      prog s.pc = some (.subBoundsJmpTable lo tbl onOob) →
      (s.scrut - lo).ult (BitVec.ofNat 64 tbl.length) = true →
      ¬((s.scrut - lo).toNat < tbl.length) →
      Step prog s { s with scratch := s.scrut - lo, fault := some (.outOfBounds (s.scrut - lo).toNat tbl.length) }
  | subBoundsJmpTable_default {s : MachineState} {lo : Word64} {tbl : List BlockId}
      {onOob : BlockId} :
      s.fault = none →
      prog s.pc = some (.subBoundsJmpTable lo tbl onOob) →
      (s.scrut - lo).ult (BitVec.ofNat 64 tbl.length) = false →
      Step prog s { s with pc := onOob, scratch := s.scrut - lo }
  | unsafeSignedJmpTable_hit {s : MachineState} {lo : Word64} {tbl : List BlockId}
      {onOob : BlockId} (hidx : (s.scrut - lo).toNat < tbl.length) :
      s.fault = none →
      prog s.pc = some (.unsafeSignedJmpTable lo tbl onOob) →
      (s.scrut - lo).slt (BitVec.ofNat 64 tbl.length) = true →
      Step prog s { s with pc := tbl[(s.scrut - lo).toNat], scratch := s.scrut - lo }
  | unsafeSignedJmpTable_oob_fault {s : MachineState} {lo : Word64} {tbl : List BlockId}
      {onOob : BlockId} :
      s.fault = none →
      prog s.pc = some (.unsafeSignedJmpTable lo tbl onOob) →
      (s.scrut - lo).slt (BitVec.ofNat 64 tbl.length) = true →
      ¬((s.scrut - lo).toNat < tbl.length) →
      Step prog s { s with scratch := s.scrut - lo, fault := some (.outOfBounds (s.scrut - lo).toNat tbl.length) }
  | unsafeSignedJmpTable_default {s : MachineState} {lo : Word64} {tbl : List BlockId}
      {onOob : BlockId} :
      s.fault = none →
      prog s.pc = some (.unsafeSignedJmpTable lo tbl onOob) →
      (s.scrut - lo).slt (BitVec.ofNat 64 tbl.length) = false →
      Step prog s { s with pc := onOob, scratch := s.scrut - lo }
  | rcDecThenBr_step {s : MachineState} {obj : Nat} {next : BlockId} :
      s.fault = none →
      prog s.pc = some (.rcDecThenBr obj next) →
      Step prog s { s with pc := next, heap := s.heap.dec obj }

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps (prog : CfgProgram) : MachineState → MachineState → Prop where
  | refl (s : MachineState) : Steps prog s s
  | tail {s1 s2 s3 : MachineState} : Step prog s1 s2 → Steps prog s2 s3 → Steps prog s1 s3

/-- Transitivity of `Steps`. -/
theorem steps_trans {prog : CfgProgram} {s1 s2 s3 : MachineState}
    (h1 : Steps prog s1 s2) (h2 : Steps prog s2 s3) : Steps prog s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | tail hs _ ih => exact .tail hs (ih h2)

/-- Single-step operational semantics is strictly deterministic. -/
theorem step_deterministic {prog : CfgProgram} {s s1 s2 : MachineState}
    (h1 : Step prog s s1) (h2 : Step prog s s2) : s1 = s2 := by
  cases h1 <;> cases h2 <;> simp_all [-BitVec.toNat_sub] <;>
    (rename_i h_eq _ _ _ _; rcases h_eq with ⟨rfl, rfl, rfl⟩; omega)

/-- A CFG program is RC-free during dispatch if no block performs an `rcDecThenBr`. -/
def RcFreeProg (prog : CfgProgram) : Prop :=
  ∀ pc obj next, prog pc ≠ some (.rcDecThenBr obj next)

/-- **Perceus RC-Balance Conservation Theorem**:
    Every multi-step execution of an `RcFreeProg` dispatch CFG strictly preserves the
    entire reference-counted heap `s'.heap = s.heap` (zero leaked or prematurely dropped refs). -/
theorem dispatch_preserves_rc_balance {prog : CfgProgram} {s s' : MachineState}
    (hrc : RcFreeProg prog) (hsteps : Steps prog s s') : s'.heap = s.heap := by
  induction hsteps with
  | refl _ => rfl
  | @tail s1 s2 s3 hs _ ih =>
    have h1 : s2.heap = s1.heap := by
      cases hs with
      | rcDecThenBr_step _ hprog => exact absurd hprog (hrc _ _ _)
      | _ => rfl
    exact ih.trans h1

/-- Disjoint block-ID namespaces:
    - Odd IDs `armBlock a = 2 * a + 1` hold terminal `enterArm a` blocks.
    - Even IDs `dispatchBlock k = 2 * k` hold internal dispatch instructions. -/
def armBlock (arm : BlockId) : BlockId := 2 * arm + 1
def dispatchBlock (k : Nat) : BlockId := 2 * k

theorem armBlock_ne_dispatchBlock (arm k : Nat) : armBlock arm ≠ dispatchBlock k := by
  change 2 * arm + 1 ≠ 2 * k
  omega

/-- Terminal arrival predicate: machine reached `armBlock target` with `enterArm target`,
    zero faults, and exact Perceus RC heap preservation `s'.heap = s0.heap`. -/
def ReachesArmClean (prog : CfgProgram) (s0 : MachineState) (target : BlockId) : Prop :=
  ∃ s', Steps prog s0 s' ∧
    s'.pc = armBlock target ∧
    prog s'.pc = some (.enterArm target) ∧
    s'.fault = none ∧
    s'.heap = s0.heap

/-- Base terminal-block layer: every odd `armBlock a` contains `enterArm a`. -/
def armLayerProg : CfgProgram := fun pc =>
  if pc % 2 == 1 then some (.enterArm (pc / 2)) else none

theorem armLayerProg_at_armBlock (arm : BlockId) :
    armLayerProg (armBlock arm) = some (.enterArm arm) := by
  unfold armLayerProg armBlock
  have hmod : (2 * arm + 1) % 2 = 1 := by
    rw [Nat.mul_add_mod]
  have hdiv : (2 * arm + 1) / 2 = arm := by
    rw [Nat.mul_add_div (by decide : 0 < 2)]; simp
  simp [hmod, hdiv]

theorem armLayerProg_at_dispatchBlock (k : Nat) :
    armLayerProg (dispatchBlock k) = none := by
  unfold armLayerProg dispatchBlock
  have hmod : (2 * k) % 2 = 0 := by omega
  simp [hmod]

/-- Overlay dispatch program `disp` (defined only on even `dispatchBlock`s) onto `armLayerProg`. -/
def withArmLayer (disp : CfgProgram) : CfgProgram := fun pc =>
  if pc % 2 == 1 then some (.enterArm (pc / 2)) else disp pc

theorem withArmLayer_arm (disp : CfgProgram) (arm : BlockId) :
    withArmLayer disp (armBlock arm) = some (.enterArm arm) := by
  unfold withArmLayer armBlock
  have hmod : (2 * arm + 1) % 2 = 1 := by
    rw [Nat.mul_add_mod]
  have hdiv : (2 * arm + 1) / 2 = arm := by
    rw [Nat.mul_add_div (by decide : 0 < 2)]; simp
  simp [hmod, hdiv]

theorem withArmLayer_dispatch (disp : CfgProgram) (k : Nat) :
    withArmLayer disp (dispatchBlock k) = disp (dispatchBlock k) := by
  unfold withArmLayer dispatchBlock
  have hmod : (2 * k) % 2 = 0 := by omega
  simp [hmod]

/-- Optional boxed-`Unknown` tag-guard wrapper at `dispatchBlock 0`, jumping to `dispatchBlock 1`
    on matching tag or `armBlock defTgt` on mismatch. -/
def wrapTagGuard (expTag : Option Word64) (defTgt : BlockId) (inner : CfgProgram) : CfgProgram :=
  withArmLayer (fun pc =>
    match expTag with
    | some exp =>
      if pc == dispatchBlock 0 then some (.tagGuard exp (dispatchBlock 1) (armBlock defTgt))
      else inner pc
    | none => inner pc)

/-- Entry PC for a compiled switch CFG: `dispatchBlock 0` when tag-guarded, else `dispatchBlock 1`. -/
def entryPc (expTag : Option Word64) : BlockId :=
  match expTag with
  | some _ => dispatchBlock 0
  | none => dispatchBlock 1

/-! ### 6.1 Linear `cmp + br_if` Chain CFG Compiler & Soundness -/

/-- Compiles a `List SwitchCase` into a linear `cmp + br_if` chain starting at `dispatchBlock idx`. -/
def linearDispProg (cs : List SwitchCase) (defTgt : BlockId) (idx : Nat) : CfgProgram :=
  match cs with
  | [] => fun _ => none
  | c :: rest =>
    let nextPc := match rest with
      | [] => armBlock defTgt
      | _ :: _ => dispatchBlock (idx + 1)
    fun pc =>
      if pc == dispatchBlock idx then some (.cmpBrEq c.key (armBlock c.target) nextPc)
      else linearDispProg rest defTgt (idx + 1) pc

/-- Full linear-chain CFG program for `SwitchSpec`. -/
def compileLinearCfg (spec : SwitchSpec) : CfgProgram :=
  match spec.cases with
  | [] =>
    wrapTagGuard spec.expectedTag spec.defaultTarget (fun pc =>
      if pc == dispatchBlock 1 then
        some (.cmpBrEq 0 (armBlock spec.defaultTarget) (armBlock spec.defaultTarget))
      else none)
  | _ :: _ =>
    wrapTagGuard spec.expectedTag spec.defaultTarget (linearDispProg spec.cases spec.defaultTarget 1)

theorem linearDispProg_above (cs : List SwitchCase) (defTgt : BlockId) (idx k : Nat)
    (hlt : k < idx) :
    linearDispProg cs defTgt idx (dispatchBlock k) = none := by
  induction cs generalizing idx with
  | nil => rfl
  | cons c rest ih =>
    unfold linearDispProg
    have hne : (dispatchBlock k == dispatchBlock idx) = false := by
      unfold dispatchBlock
      have : 2 * k ≠ 2 * idx := by omega
      simp [this]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (idx + 1) (by omega)

/-- Linear `cmp + br_if` CFG chain simulates `evalLinearChain` with zero faults and exact RC heap. -/
theorem linearDispProg_reaches (cs : List SwitchCase) (defTgt : BlockId) (idx : Nat)
    (prog : CfgProgram) (s0 : MachineState)
    (hnonempty : cs ≠ [])
    (hidx : idx ≥ 1)
    (hfault : s0.fault = none)
    (hpc : s0.pc = dispatchBlock idx)
    (hprog_arm : ∀ a, prog (armBlock a) = some (.enterArm a))
    (hprog_sub : ∀ k, k ≥ idx → prog (dispatchBlock k) = linearDispProg cs defTgt idx (dispatchBlock k)) :
    ReachesArmClean prog s0 (evalLinearChain cs defTgt s0.scrut) := by
  induction cs generalizing idx s0 with
  | nil => exact absurd rfl hnonempty
  | cons c rest ih =>
    cases rest with
    | nil =>
      have hcur : prog s0.pc = some (.cmpBrEq c.key (armBlock c.target) (armBlock defTgt)) := by
        rw [hpc, hprog_sub idx (Nat.le_refl _)]
        conv => lhs; unfold linearDispProg
        simp
      unfold evalLinearChain
      cases heq : (s0.scrut == c.key)
      · simp only [Bool.false_eq_true, ↓reduceIte, evalLinearChain]
        have hstep : Step prog s0 { s0 with pc := armBlock defTgt } :=
          .cmpBrEq_false hfault hcur heq
        exact ⟨{ s0 with pc := armBlock defTgt }, .tail hstep (.refl _), rfl, hprog_arm defTgt, hfault, rfl⟩
      · simp only [↓reduceIte]
        have hstep : Step prog s0 { s0 with pc := armBlock c.target } :=
          .cmpBrEq_true hfault hcur heq
        exact ⟨{ s0 with pc := armBlock c.target }, .tail hstep (.refl _), rfl, hprog_arm c.target, hfault, rfl⟩
    | cons c2 rest2 =>
      have hcur : prog s0.pc = some (.cmpBrEq c.key (armBlock c.target) (dispatchBlock (idx + 1))) := by
        rw [hpc, hprog_sub idx (Nat.le_refl _)]
        conv => lhs; unfold linearDispProg
        simp
      unfold evalLinearChain
      cases heq : (s0.scrut == c.key)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep : Step prog s0 { s0 with pc := dispatchBlock (idx + 1) } :=
          .cmpBrEq_false hfault hcur heq
        have hsub' : ∀ k, k ≥ idx + 1 →
            prog (dispatchBlock k) = linearDispProg (c2 :: rest2) defTgt (idx + 1) (dispatchBlock k) := by
          intro k hk
          rw [hprog_sub k (by omega)]
          conv => lhs; unfold linearDispProg
          dsimp only
          have hne : (dispatchBlock k == dispatchBlock idx) = false := by
            unfold dispatchBlock
            have : 2 * k ≠ 2 * idx := by omega
            simp [this]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have ⟨s', hsteps', hpc', harm', hflt', hheap'⟩ :=
          ih (idx + 1) { s0 with pc := dispatchBlock (idx + 1) } (by simp) (by omega) hfault rfl hsub'
        exact ⟨s', .tail hstep hsteps', hpc', harm', hflt', hheap'⟩
      · simp only [↓reduceIte]
        have hstep : Step prog s0 { s0 with pc := armBlock c.target } :=
          .cmpBrEq_true hfault hcur heq
        exact ⟨{ s0 with pc := armBlock c.target }, .tail hstep (.refl _), rfl, hprog_arm c.target, hfault, rfl⟩

/-- **Source `cmp + br_if` CFG Operational Soundness**:
    `compileLinearCfg spec` reaches `evalSwitchSpec spec tag scrut` fault-free with exact RC heap. -/
theorem linearCfg_reaches_spec (spec : SwitchSpec) (tag scrut scratch : Word64) (heap : RcHeap) :
    ReachesArmClean (compileLinearCfg spec)
      { pc := entryPc spec.expectedTag, scrut := scrut, tag := tag,
        scratch := scratch, heap := heap, fault := none }
      (evalSwitchSpec spec tag scrut) := by
  let s_inner : MachineState :=
    { pc := dispatchBlock 1, scrut := scrut, tag := tag,
      scratch := scratch, heap := heap, fault := none }
  have hinner : ReachesArmClean (compileLinearCfg spec) s_inner
      (evalLinearChain spec.cases spec.defaultTarget scrut) := by
    cases hcs : spec.cases with
    | nil =>
      unfold evalLinearChain
      have hpc1 : compileLinearCfg spec (dispatchBlock 1) =
          some (.cmpBrEq 0 (armBlock spec.defaultTarget) (armBlock spec.defaultTarget)) := by
        unfold compileLinearCfg wrapTagGuard
        rw [hcs]; dsimp only
        rw [withArmLayer_dispatch]
        cases spec.expectedTag <;> simp [dispatchBlock]
      have harm : compileLinearCfg spec (armBlock spec.defaultTarget) =
          some (.enterArm spec.defaultTarget) := by
        unfold compileLinearCfg wrapTagGuard
        rw [hcs]; dsimp only
        exact withArmLayer_arm _ _
      cases hb : (scrut == 0)
      · have hstep : Step (compileLinearCfg spec) s_inner { s_inner with pc := armBlock spec.defaultTarget } :=
          .cmpBrEq_false rfl hpc1 hb
        exact ⟨{ s_inner with pc := armBlock spec.defaultTarget }, .tail hstep (.refl _), rfl, harm, rfl, rfl⟩
      · have hstep : Step (compileLinearCfg spec) s_inner { s_inner with pc := armBlock spec.defaultTarget } :=
          .cmpBrEq_true rfl hpc1 hb
        exact ⟨{ s_inner with pc := armBlock spec.defaultTarget }, .tail hstep (.refl _), rfl, harm, rfl, rfl⟩
    | cons c rest =>
      apply linearDispProg_reaches (c :: rest) spec.defaultTarget 1 (compileLinearCfg spec) s_inner
        (by simp) (by omega) rfl rfl
      · intro a
        unfold compileLinearCfg wrapTagGuard
        rw [hcs]; dsimp only
        exact withArmLayer_arm _ _
      · intro k hk
        unfold compileLinearCfg wrapTagGuard
        rw [hcs]; dsimp only
        rw [withArmLayer_dispatch]
        cases spec.expectedTag with
        | none => rfl
        | some exp =>
          have hne : (dispatchBlock k == dispatchBlock 0) = false := by
            unfold dispatchBlock
            have : 2 * k ≠ 2 * 0 := by omega
            simp [this]
          simp [hne]
  unfold evalSwitchSpec entryPc
  cases hexp : spec.expectedTag with
  | none =>
    simpa [s_inner] using hinner
  | some exp =>
    have hguard : compileLinearCfg spec (dispatchBlock 0) =
        some (.tagGuard exp (dispatchBlock 1) (armBlock spec.defaultTarget)) := by
      unfold compileLinearCfg wrapTagGuard
      cases spec.cases <;> (dsimp only; rw [withArmLayer_dispatch]; simp [hexp])
    have harm_def : compileLinearCfg spec (armBlock spec.defaultTarget) =
        some (.enterArm spec.defaultTarget) := by
      unfold compileLinearCfg wrapTagGuard
      cases spec.cases <;> exact withArmLayer_arm _ _
    cases htag : (tag == exp)
    · have hstep : Step (compileLinearCfg spec)
          { pc := dispatchBlock 0, scrut := scrut, tag := tag,
            scratch := scratch, heap := heap, fault := none }
          { pc := armBlock spec.defaultTarget, scrut := scrut, tag := tag,
            scratch := scratch, heap := heap, fault := none } :=
        .tagGuard_fail rfl hguard htag
      simp only [htag, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .tail hstep (.refl _), rfl, harm_def, rfl, rfl⟩
    · have hstep : Step (compileLinearCfg spec)
          { pc := dispatchBlock 0, scrut := scrut, tag := tag,
            scratch := scratch, heap := heap, fault := none }
          s_inner :=
        .tagGuard_ok rfl hguard htag
      simp only [htag, ↓reduceIte]
      rcases hinner with ⟨s', hsteps', hpc', harm', hflt', hheap'⟩
      exact ⟨s', .tail hstep hsteps', hpc', harm', hflt', hheap'⟩

/-! ### 6.2 Balanced BST CFG Compiler & Operational Soundness -/

/-- Interval-allocated CFG compiler for `BstTree`: allocates nodes of `t` into
    `dispatchBlock base .. dispatchBlock (base + bstSize t - 1)`. -/
def bstDispProg (t : BstTree) (defTgt : BlockId) (base : Nat) : CfgProgram :=
  match t with
  | .empty => fun _ => none
  | .leaf k tgt => fun pc =>
    if pc == dispatchBlock base then some (.cmpBrEq k (armBlock tgt) (armBlock defTgt))
    else none
  | .branch pv l r =>
    let lBase := base + 1
    let rBase := base + 1 + bstSize l
    let lEntry := match l with | .empty => armBlock defTgt | _ => dispatchBlock lBase
    let rEntry := match r with | .empty => armBlock defTgt | _ => dispatchBlock rBase
    fun pc =>
      if pc == dispatchBlock base then some (.cmpBrSlt pv lEntry rEntry)
      else match bstDispProg l defTgt lBase pc with
           | some instr => some instr
           | none => bstDispProg r defTgt rBase pc

/-- `bstDispProg` only populates `dispatchBlock k` for `base ≤ k < base + bstSize t`. -/
theorem bstDispProg_none_outside (t : BstTree) (defTgt : BlockId) (base k : Nat)
    (hout : k < base ∨ base + bstSize t ≤ k) :
    bstDispProg t defTgt base (dispatchBlock k) = none := by
  induction t generalizing base with
  | empty => rfl
  | leaf key tgt =>
    dsimp only [bstSize] at hout
    conv => lhs; unfold bstDispProg
    have hne : (dispatchBlock k == dispatchBlock base) = false := by
      unfold dispatchBlock
      have : 2 * k ≠ 2 * base := by omega
      simp [this]
    simp [hne]
  | branch pv l r ihl ihr =>
    dsimp only [bstSize] at hout
    conv => lhs; unfold bstDispProg
    dsimp only
    have hne : (dispatchBlock k == dispatchBlock base) = false := by
      unfold dispatchBlock
      have : 2 * k ≠ 2 * base := by omega
      simp [this]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hl_none : bstDispProg l defTgt (base + 1) (dispatchBlock k) = none :=
      ihl (base + 1) (by omega)
    have hr_none : bstDispProg r defTgt (base + 1 + bstSize l) (dispatchBlock k) = none :=
      ihr (base + 1 + bstSize l) (by omega)
    rw [hl_none, hr_none]

/-- Operational simulation of `bstDispProg`: executing from `dispatchBlock base` reaches
    `armBlock (evalBst t defTgt s0.scrut)` fault-free with exact RC heap preservation. -/
theorem bstDispProg_reaches (t : BstTree) (defTgt : BlockId) (base : Nat)
    (prog : CfgProgram) (s0 : MachineState)
    (hne : t ≠ .empty)
    (hfault : s0.fault = none)
    (hpc : s0.pc = dispatchBlock base)
    (hprog_arm : ∀ a, prog (armBlock a) = some (.enterArm a))
    (hprog_sub : ∀ k, base ≤ k → k < base + bstSize t →
      prog (dispatchBlock k) = bstDispProg t defTgt base (dispatchBlock k)) :
    ReachesArmClean prog s0 (evalBst t defTgt s0.scrut) := by
  induction t generalizing base s0 with
  | empty => exact absurd rfl hne
  | leaf k tgt =>
    have hcur : prog s0.pc = some (.cmpBrEq k (armBlock tgt) (armBlock defTgt)) := by
      rw [hpc, hprog_sub base (Nat.le_refl _) (by unfold bstSize; omega)]
      unfold bstDispProg; simp
    unfold evalBst
    cases heq : (s0.scrut == k)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hstep : Step prog s0 { s0 with pc := armBlock defTgt } := .cmpBrEq_false hfault hcur heq
      exact ⟨_, .tail hstep (.refl _), rfl, hprog_arm defTgt, hfault, rfl⟩
    · simp only [↓reduceIte]
      have hstep : Step prog s0 { s0 with pc := armBlock tgt } := .cmpBrEq_true hfault hcur heq
      exact ⟨_, .tail hstep (.refl _), rfl, hprog_arm tgt, hfault, rfl⟩
  | branch pv l r ihl ihr =>
    let lBase := base + 1
    let rBase := base + 1 + bstSize l
    let lEntry := match l with | .empty => armBlock defTgt | _ => dispatchBlock lBase
    let rEntry := match r with | .empty => armBlock defTgt | _ => dispatchBlock rBase
    have hcur : prog s0.pc = some (.cmpBrSlt pv lEntry rEntry) := by
      rw [hpc, hprog_sub base (Nat.le_refl _) (by unfold bstSize; omega)]
      unfold bstDispProg; simp [lEntry, rEntry, lBase, rBase]
    unfold evalBst
    cases hcmp : s0.scrut.slt pv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hstep : Step prog s0 { s0 with pc := rEntry } := .cmpBrSlt_false hfault hcur hcmp
      cases hr_eq : r with
      | empty =>
        unfold evalBst
        have hre : rEntry = armBlock defTgt := by simp [rEntry, hr_eq]
        rw [hre] at hstep
        exact ⟨_, .tail hstep (.refl _), rfl, hprog_arm defTgt, hfault, rfl⟩
      | leaf _ _ | branch _ _ _ =>
        have hre : rEntry = dispatchBlock rBase := by simp [rEntry, hr_eq]
        rw [hre] at hstep
        have hsub_r : ∀ k, rBase ≤ k → k < rBase + bstSize r →
            prog (dispatchBlock k) = bstDispProg r defTgt rBase (dispatchBlock k) := by
          intro k hlo hhi
          rw [hprog_sub k (by omega) (by dsimp only [bstSize]; omega)]
          conv => lhs; unfold bstDispProg
          dsimp only
          have hne_b : (dispatchBlock k == dispatchBlock base) = false := by
            unfold dispatchBlock
            have : 2 * k ≠ 2 * base := by omega
            simp [this]
          simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
          have hl_none : bstDispProg l defTgt (base + 1) (dispatchBlock k) = none :=
            bstDispProg_none_outside l defTgt (base + 1) k (Or.inr (by omega))
          rw [hl_none]
        rw [← hr_eq]
        have ⟨s', hsteps', hpc', harm', hflt', hheap'⟩ :=
          ihr rBase { s0 with pc := dispatchBlock rBase } (by rw [hr_eq]; simp) hfault rfl hsub_r
        exact ⟨s', .tail hstep hsteps', hpc', harm', hflt', hheap'⟩
    · simp only [↓reduceIte]
      have hstep : Step prog s0 { s0 with pc := lEntry } := .cmpBrSlt_true hfault hcur hcmp
      cases hl_eq : l with
      | empty =>
        unfold evalBst
        have hle : lEntry = armBlock defTgt := by simp [lEntry, hl_eq]
        rw [hle] at hstep
        exact ⟨_, .tail hstep (.refl _), rfl, hprog_arm defTgt, hfault, rfl⟩
      | leaf _ _ | branch _ _ _ =>
        have hle : lEntry = dispatchBlock lBase := by simp [lEntry, hl_eq]
        rw [hle] at hstep
        have hsub_l : ∀ k, lBase ≤ k → k < lBase + bstSize l →
            prog (dispatchBlock k) = bstDispProg l defTgt lBase (dispatchBlock k) := by
          intro k hlo hhi
          rw [hprog_sub k (by omega) (by dsimp only [bstSize]; omega)]
          conv => lhs; unfold bstDispProg
          dsimp only
          have hne_b : (dispatchBlock k == dispatchBlock base) = false := by
            unfold dispatchBlock
            have : 2 * k ≠ 2 * base := by omega
            simp [this]
          simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
          cases hopt : bstDispProg l defTgt (base + 1) (dispatchBlock k) with
          | some instr => rfl
          | none =>
            have hr_none : bstDispProg r defTgt (base + 1 + bstSize l) (dispatchBlock k) = none :=
              bstDispProg_none_outside r defTgt (base + 1 + bstSize l) k (Or.inl (by omega))
            rw [hr_none]
        rw [← hl_eq]
        have ⟨s', hsteps', hpc', harm', hflt', hheap'⟩ :=
          ihl lBase { s0 with pc := dispatchBlock lBase } (by rw [hl_eq]; simp) hfault rfl hsub_l
        exact ⟨s', .tail hstep hsteps', hpc', harm', hflt', hheap'⟩

/-- Full balanced-BST CFG program for `SwitchSpec`. -/
def compileBstCfg (spec : SwitchSpec) : CfgProgram :=
  let t := buildBst spec.cases
  match t with
  | .empty =>
    wrapTagGuard spec.expectedTag spec.defaultTarget (fun pc =>
      if pc == dispatchBlock 1 then
        some (.cmpBrEq 0 (armBlock spec.defaultTarget) (armBlock spec.defaultTarget))
      else none)
  | _ =>
    wrapTagGuard spec.expectedTag spec.defaultTarget (bstDispProg t spec.defaultTarget 1)

/-- **Balanced BST CFG Operational Soundness**:
    Under `StrictlyAsc spec.cases`, `compileBstCfg spec` reaches the exact same target arm
    `evalSwitchSpec spec tag scrut` fault-free with exact Perceus RC-balance conservation. -/
theorem bstCfg_reaches_spec (spec : SwitchSpec) (tag scrut scratch : Word64) (heap : RcHeap)
    (hasc : StrictlyAsc spec.cases) :
    ReachesArmClean (compileBstCfg spec)
      { pc := entryPc spec.expectedTag, scrut := scrut, tag := tag,
        scratch := scratch, heap := heap, fault := none }
      (evalSwitchSpec spec tag scrut) := by
  let s_inner : MachineState :=
    { pc := dispatchBlock 1, scrut := scrut, tag := tag,
      scratch := scratch, heap := heap, fault := none }
  have hinner : ReachesArmClean (compileBstCfg spec) s_inner
      (evalLinearChain spec.cases spec.defaultTarget scrut) := by
    rw [← buildBst_sound spec.cases spec.defaultTarget scrut hasc]
    cases ht : buildBst spec.cases with
    | empty =>
      unfold evalBst
      have hpc1 : compileBstCfg spec (dispatchBlock 1) =
          some (.cmpBrEq 0 (armBlock spec.defaultTarget) (armBlock spec.defaultTarget)) := by
        unfold compileBstCfg wrapTagGuard
        dsimp only; rw [ht]; dsimp only
        rw [withArmLayer_dispatch]
        cases spec.expectedTag <;> simp [dispatchBlock]
      have harm : compileBstCfg spec (armBlock spec.defaultTarget) =
          some (.enterArm spec.defaultTarget) := by
        unfold compileBstCfg wrapTagGuard
        dsimp only; rw [ht]; dsimp only
        exact withArmLayer_arm _ _
      cases hb : (scrut == 0)
      · exact ⟨_, .tail (.cmpBrEq_false rfl hpc1 hb) (.refl _), rfl, harm, rfl, rfl⟩
      · exact ⟨_, .tail (.cmpBrEq_true rfl hpc1 hb) (.refl _), rfl, harm, rfl, rfl⟩
    | leaf k tgt | branch pv l r =>
      rw [← ht]
      apply bstDispProg_reaches (buildBst spec.cases) spec.defaultTarget 1 (compileBstCfg spec) s_inner
        (by rw [ht]; simp) rfl rfl
      · intro a
        unfold compileBstCfg wrapTagGuard
        dsimp only; rw [ht]; dsimp only
        exact withArmLayer_arm _ _
      · intro k hk _
        unfold compileBstCfg wrapTagGuard
        dsimp only; rw [ht]; dsimp only
        rw [withArmLayer_dispatch]
        cases spec.expectedTag with
        | none => rfl
        | some exp =>
          have hne : (dispatchBlock k == dispatchBlock 0) = false := by
            unfold dispatchBlock
            have : 2 * k ≠ 2 * 0 := by omega
            simp [this]
          simp [hne]
  unfold evalSwitchSpec entryPc
  cases hexp : spec.expectedTag with
  | none =>
    simpa [s_inner] using hinner
  | some exp =>
    have hguard : compileBstCfg spec (dispatchBlock 0) =
        some (.tagGuard exp (dispatchBlock 1) (armBlock spec.defaultTarget)) := by
      unfold compileBstCfg wrapTagGuard
      dsimp only
      cases buildBst spec.cases <;> (dsimp only; rw [withArmLayer_dispatch]; simp [hexp])
    have harm_def : compileBstCfg spec (armBlock spec.defaultTarget) =
        some (.enterArm spec.defaultTarget) := by
      unfold compileBstCfg wrapTagGuard
      dsimp only
      cases buildBst spec.cases <;> exact withArmLayer_arm _ _
    cases htag : (tag == exp)
    · have hstep : Step (compileBstCfg spec)
          { pc := dispatchBlock 0, scrut := scrut, tag := tag,
            scratch := scratch, heap := heap, fault := none }
          { pc := armBlock spec.defaultTarget, scrut := scrut, tag := tag,
            scratch := scratch, heap := heap, fault := none } :=
        .tagGuard_fail rfl hguard htag
      simp only [htag, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .tail hstep (.refl _), rfl, harm_def, rfl, rfl⟩
    · have hstep : Step (compileBstCfg spec)
          { pc := dispatchBlock 0, scrut := scrut, tag := tag,
            scratch := scratch, heap := heap, fault := none }
          s_inner :=
        .tagGuard_ok rfl hguard htag
      simp only [htag, ↓reduceIte]
      rcases hinner with ⟨s', hsteps', hpc', harm', hflt', hheap'⟩
      exact ⟨s', .tail hstep hsteps', hpc', harm', hflt', hheap'⟩

/-! ### 6.3 Dense Jump Table CFG Compiler & Operational Soundness -/

/-- Full dense jump-table CFG program for `SwitchSpec` over `[lo, lo + span)`. -/
def compileJumpTableCfg (spec : SwitchSpec) (lo : Word64) (span : Nat) : CfgProgram :=
  let jt := buildJumpTable lo span spec.cases spec.defaultTarget
  wrapTagGuard spec.expectedTag spec.defaultTarget (fun pc =>
    if pc == dispatchBlock 1 then
      some (.subBoundsJmpTable jt.lo (jt.table.map armBlock) (armBlock jt.defaultTarget))
    else none)

/-- **Dense Jump Table CFG Operational Soundness**:
    Under `DenseRangeValid lo span spec.cases`, `compileJumpTableCfg spec lo span` reaches
    `evalSwitchSpec spec tag scrut` in `O(1)` steps with **zero out-of-bounds table loads**
    and **exact Perceus RC-balance conservation** for all 64-bit `(tag, scrut)`. -/
theorem jumpTableCfg_reaches_spec (spec : SwitchSpec) (lo : Word64) (span : Nat)
    (tag scrut scratch : Word64) (heap : RcHeap)
    (hvalid : DenseRangeValid lo span spec.cases) :
    ReachesArmClean (compileJumpTableCfg spec lo span)
      { pc := entryPc spec.expectedTag, scrut := scrut, tag := tag,
        scratch := scratch, heap := heap, fault := none }
      (evalSwitchSpec spec tag scrut) := by
  have hspan_mod : span < UINT64_MOD := by
    have := hvalid.spanMax
    unfold MAX_JT_SPAN at this
    unfold UINT64_MOD
    omega
  let jt := buildJumpTable lo span spec.cases spec.defaultTarget
  let s_inner : MachineState :=
    { pc := dispatchBlock 1, scrut := scrut, tag := tag,
      scratch := scratch, heap := heap, fault := none }
  have harm : ∀ a, compileJumpTableCfg spec lo span (armBlock a) = some (.enterArm a) := by
    intro a
    unfold compileJumpTableCfg wrapTagGuard
    exact withArmLayer_arm _ a
  have hjt_instr : compileJumpTableCfg spec lo span (dispatchBlock 1) =
      some (.subBoundsJmpTable jt.lo (jt.table.map armBlock) (armBlock jt.defaultTarget)) := by
    unfold compileJumpTableCfg wrapTagGuard
    rw [withArmLayer_dispatch]
    cases spec.expectedTag <;> simp [jt, dispatchBlock]
  have hinner : ReachesArmClean (compileJumpTableCfg spec lo span) s_inner
      (evalLinearChain spec.cases spec.defaultTarget scrut) := by
    have hmap_len : (jt.table.map armBlock).length = span := by
      rw [List.length_map]
      exact buildJumpTable_length lo span spec.cases spec.defaultTarget
    have hlo_eq : jt.lo = lo := rfl
    have hdef_eq : jt.defaultTarget = spec.defaultTarget := rfl
    cases hult : (scrut - jt.lo).ult (BitVec.ofNat 64 (jt.table.map armBlock).length)
    · have hstep : Step (compileJumpTableCfg spec lo span) s_inner
          { s_inner with pc := armBlock jt.defaultTarget, scratch := scrut - jt.lo } :=
        .subBoundsJmpTable_default rfl hjt_instr hult
      rw [hmap_len, hlo_eq] at hult
      have hnot : ¬(lo.toInt ≤ scrut.toInt ∧ scrut.toInt < lo.toInt + (span : Int)) := by
        intro hin
        have htrue :=
          (word64_sub_ult_iff_signed_range scrut lo span hspan_mod hvalid.noSignedOverflow).2 hin
        rw [hult] at htrue
        cases htrue
      have hmiss : ∀ c ∈ spec.cases, c.key ≠ scrut := by
        intro c hc heq
        have hcr := hvalid.keysInRange c hc
        rw [heq] at hcr
        exact hnot hcr
      rw [evalLinearChain_default_of_not_mem spec.cases spec.defaultTarget scrut hmiss]
      exact ⟨_, .tail hstep (.refl _), by rw [hdef_eq], harm spec.defaultTarget, rfl, rfl⟩
    · have hult' : (scrut - lo).ult (BitVec.ofNat 64 span) = true := by
        rw [hmap_len, hlo_eq] at hult; exact hult
      have ⟨hle, hlt⟩ :=
        (word64_sub_ult_iff_signed_range scrut lo span hspan_mod hvalid.noSignedOverflow).1 hult'
      have ⟨_, hidx_lt⟩ := word64_sub_toNat_eq_signed_diff scrut lo span hspan_mod hle hlt
      have hidx_map : (scrut - jt.lo).toNat < (jt.table.map armBlock).length := by
        rw [hmap_len, hlo_eq]; exact hidx_lt
      have hstep : Step (compileJumpTableCfg spec lo span) s_inner
          { s_inner with pc := (jt.table.map armBlock)[(scrut - jt.lo).toNat],
                         scratch := scrut - jt.lo } :=
        .subBoundsJmpTable_hit hidx_map rfl hjt_instr hult
      have hslot : (jt.table.map armBlock)[(scrut - jt.lo).toNat]'hidx_map =
          armBlock (evalLinearChain spec.cases spec.defaultTarget scrut) := by
        rw [List.getElem_map]
        have hget := buildJumpTable_getElem lo span (scrut - lo).toNat spec.cases spec.defaultTarget hidx_lt
        have hlo_add := word64_lo_add_sub_eq scrut lo span hspan_mod hvalid.noSignedOverflow hle hlt
        rw [hlo_add] at hget
        exact congrArg armBlock hget
      refine ⟨_, .tail hstep (.refl _), hslot, ?_, rfl, rfl⟩
      rw [hslot]
      exact harm _
  unfold evalSwitchSpec entryPc
  cases hexp : spec.expectedTag with
  | none =>
    simpa [s_inner] using hinner
  | some exp =>
    have hguard : compileJumpTableCfg spec lo span (dispatchBlock 0) =
        some (.tagGuard exp (dispatchBlock 1) (armBlock spec.defaultTarget)) := by
      unfold compileJumpTableCfg wrapTagGuard
      rw [withArmLayer_dispatch]
      simp [hexp]
    cases htag : (tag == exp)
    · have hstep : Step (compileJumpTableCfg spec lo span)
          { pc := dispatchBlock 0, scrut := scrut, tag := tag,
            scratch := scratch, heap := heap, fault := none }
          { pc := armBlock spec.defaultTarget, scrut := scrut, tag := tag,
            scratch := scratch, heap := heap, fault := none } :=
        .tagGuard_fail rfl hguard htag
      simp only [htag, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .tail hstep (.refl _), rfl, harm spec.defaultTarget, rfl, rfl⟩
    · have hstep : Step (compileJumpTableCfg spec lo span)
          { pc := dispatchBlock 0, scrut := scrut, tag := tag,
            scratch := scratch, heap := heap, fault := none }
          s_inner :=
        .tagGuard_ok rfl hguard htag
      simp only [htag, ↓reduceIte]
      rcases hinner with ⟨s', hsteps', hpc', harm', hflt', hheap'⟩
      exact ⟨s', .tail hstep hsteps', hpc', harm', hflt', hheap'⟩

/-! ### 6.4 Unified End-to-End Planner Lowering Soundness -/

/-- Lowering strategy selected by the x86-64 switch planner. -/
inductive LowerStrategy where
  | linearChain
  | binarySearch
  | jumpTable (lo : Word64) (span : Nat)
  deriving DecidableEq, Repr

/-- Strategy-validity witness guaranteeing the chosen lowering preconditions hold. -/
inductive StrategyValid (spec : SwitchSpec) : LowerStrategy → Prop where
  | linear : StrategyValid spec .linearChain
  | bsearch (hasc : StrictlyAsc spec.cases) : StrategyValid spec .binarySearch
  | jtable {lo : Word64} {span : Nat} (hdense : DenseRangeValid lo span spec.cases) :
      StrategyValid spec (.jumpTable lo span)

/-- Unified CFG compiler parameterized by the chosen lowering strategy. -/
def compileLoweredCfg (spec : SwitchSpec) : LowerStrategy → CfgProgram
  | .linearChain => compileLinearCfg spec
  | .binarySearch => compileBstCfg spec
  | .jumpTable lo span => compileJumpTableCfg spec lo span

/-- **Unified End-to-End Switch Lowering Soundness Theorem**:
    For **every** valid lowering strategy (`linearChain`, `binarySearch`, or `jumpTable`),
    **every** 64-bit `(tag, scrut)`, and **every** initial Perceus `RcHeap`:
    the lowered x86-64 CFG reaches the **exact** target arm of the source `cmp + br_if`
    dispatch chain (`evalSwitchSpec spec tag scrut`), with **zero out-of-bounds faults**,
    **default fallback preservation**, and **exact RC-balance conservation** (`s'.heap = heap`). -/
theorem lowerSwitch_end_to_end_sound (spec : SwitchSpec) (strat : LowerStrategy)
    (hvalid : StrategyValid spec strat)
    (tag scrut scratch : Word64) (heap : RcHeap) :
    ReachesArmClean (compileLoweredCfg spec strat)
      { pc := entryPc spec.expectedTag, scrut := scrut, tag := tag,
        scratch := scratch, heap := heap, fault := none }
      (evalSwitchSpec spec tag scrut) := by
  cases hvalid with
  | linear => exact linearCfg_reaches_spec spec tag scrut scratch heap
  | bsearch hasc => exact bstCfg_reaches_spec spec tag scrut scratch heap hasc
  | jtable hdense => exact jumpTableCfg_reaches_spec spec _ _ tag scrut scratch heap hdense

/-! ============================================================================
    Part 7: Counterexample / Negative-Control Theorems (`¬ ...`)
    ============================================================================ -/

/-- **Negative Control 1 — Signed Bounds Check (`jge`) Causes Out-of-Bounds Table Load**:
    Replacing the unsigned `jae` (`ult`) check with a signed `jge` (`slt`) check after
    `sub rdi, lo` lets `x = lo - 1` (`x - lo = -1 <_s span`) pass the bounds check and
    index `2^64 - 1 ≥ table.length`, triggering an out-of-bounds memory fault! -/
theorem neg_signed_bounds_check_causes_oob_fault :
    ∃ (prog : CfgProgram) (s0 s1 : MachineState),
      s0.fault = none ∧
      Step prog s0 s1 ∧
      s1.fault = some (.outOfBounds (2 ^ 64 - 1) 4) := by
  let lo : Word64 := BitVec.ofNat 64 10
  let tbl : List BlockId := [armBlock 1, armBlock 2, armBlock 3, armBlock 4]
  let prog : CfgProgram := withArmLayer (fun pc =>
    if pc == dispatchBlock 1 then some (.unsafeSignedJmpTable lo tbl (armBlock 99))
    else none)
  let s0 : MachineState :=
    { pc := dispatchBlock 1
      scrut := BitVec.ofNat 64 9
      tag := 0
      scratch := 0
      heap := { rc := fun _ => 1 }
      fault := none }
  have hprog : prog s0.pc = some (.unsafeSignedJmpTable lo tbl (armBlock 99)) := by
    simp [prog, s0, withArmLayer_dispatch]
  have hslt : (s0.scrut - lo).slt (BitVec.ofNat 64 tbl.length) = true := by
    decide
  have hoob : ¬((s0.scrut - lo).toNat < tbl.length) := by
    decide
  have hstep : Step prog s0
      { s0 with scratch := s0.scrut - lo,
                fault := some (.outOfBounds (s0.scrut - lo).toNat tbl.length) } :=
    .unsafeSignedJmpTable_oob_fault rfl hprog hslt hoob
  have hval : (s0.scrut - lo).toNat = 2 ^ 64 - 1 := by decide
  have hlen : tbl.length = 4 := rfl
  refine ⟨prog, s0, _, rfl, hstep, ?_⟩
  simp [hval, hlen]

/-- **Negative Control 2 — Unsorted BST Misses a Present Key**:
    Dropping the `StrictlyAsc` precondition causes `evalBst (buildBst cs)` to return `default`
    (`99`) on a key (`10`) that is present in `cs` (`target = 2`). -/
theorem neg_unsorted_bst_misses_present_key :
    ∃ (cs : List SwitchCase) (defTgt : BlockId) (x : Word64),
      evalBst (buildBst cs) defTgt x ≠ evalLinearChain cs defTgt x := by
  let cs : List SwitchCase :=
    [{ key := 20, target := 1 }, { key := 10, target := 2 }, { key := 30, target := 3 }]
  refine ⟨cs, 99, 20, ?_⟩
  have h1 : buildBst cs = .branch 10 (.leaf 20 1) (.branch 30 (.leaf 10 2) (.leaf 30 3)) := by
    rw [show cs = { key := 20, target := 1 } :: { key := 10, target := 2 } :: [{ key := 30, target := 3 }] from rfl]
    rw [buildBst_branch_eq _ _ _ { key := 10, target := 2 } [{ key := 30, target := 3 }] rfl]
    rw [buildBst_branch_eq _ _ _ { key := 30, target := 3 } [] rfl]
    simp only [List.length, List.take, buildBst_singleton]
  rw [h1]
  decide

/-- **Negative Control 3 — Last-Arm-Wins Deduplication Violates `cmp + br_if` Semantics**:
    Keeping the last arm instead of the first arm on duplicate keys diverges from the
    source `cmp + br_if` chain. -/
def buggyDedupLastWins : List SwitchCase → List SwitchCase
  | [] => []
  | [c] => [c]
  | c1 :: c2 :: rest =>
    if c1.key == c2.key then buggyDedupLastWins (c2 :: rest)
    else c1 :: buggyDedupLastWins (c2 :: rest)

theorem neg_last_arm_wins_dedup_diverges :
    ∃ (cs : List SwitchCase) (defTgt : BlockId) (x : Word64),
      KeysSorted cs ∧
      evalLinearChain (buggyDedupLastWins cs) defTgt x ≠ evalLinearChain cs defTgt x := by
  let cs : List SwitchCase := [{ key := 5, target := 1 }, { key := 5, target := 2 }]
  refine ⟨cs, 99, 5, ?_, ?_⟩
  · exact ⟨by decide, trivial⟩
  · decide

/-- **Negative Control 4 — 64-Bit Signed Span Overflow Aliases `INT64_MIN` into Table Slot**:
    Dropping `lo.toInt + span ≤ 2^63` allows `x = INT64_MIN` (`-2^63`) to satisfy
    `(x - lo) <_u span` and alias onto slot 2 even though `x.toInt < lo.toInt`! -/
theorem neg_span_overflow_64bit_aliasing :
    ∃ (lo x : Word64) (span : Nat),
      x.toInt < lo.toInt ∧
      (x - lo).ult (BitVec.ofNat 64 span) = true ∧
      (x - lo).toNat = 2 := by
  let lo : Word64 := BitVec.ofInt 64 (2 ^ 63 - 2)
  let x : Word64 := BitVec.ofInt 64 (-(2 ^ 63))
  refine ⟨lo, x, 4, ?_, ?_, ?_⟩ <;> decide

/-- **Negative Control 5 — Forward `cmov` Scan Violates First-Arm-Wins on Duplicates**:
    Scanning `cs` forward instead of in reverse with `cmove` lets a later duplicate arm
    overwrite the earlier arm. -/
theorem neg_forward_cmov_violates_first_arm_wins :
    ∃ (cs : List SwitchCase) (defTgt : BlockId) (x : Word64),
      evalCmovFold defTgt x cs ≠ evalLinearChain cs defTgt x := by
  let cs : List SwitchCase := [{ key := 7, target := 1 }, { key := 7, target := 2 }]
  refine ⟨cs, 99, 7, ?_⟩
  decide

/-- **Negative Control 6 — Missing Boxed Tag Guard Misdispatches Wrong-Tag Scrutinee**:
    Omitting `expectedTag` on a boxed `Unknown` scrutinee dispatches a non-matching tag
    whose payload collides with a case key (`42`) to arm `10` instead of `defaultTarget = 99`. -/
theorem neg_missing_tag_guard_misdispatches_boxed :
    ∃ (cs : List SwitchCase) (defTgt : BlockId) (expTag wrongTag scrut : Word64),
      wrongTag ≠ expTag ∧
      evalSwitchSpec { cases := cs, defaultTarget := defTgt, expectedTag := none } wrongTag scrut ≠
        evalSwitchSpec { cases := cs, defaultTarget := defTgt, expectedTag := some expTag } wrongTag scrut := by
  let cs : List SwitchCase := [{ key := 42, target := 10 }]
  refine ⟨cs, 99, 1, 2, 42, by decide, by decide⟩

/-- **Negative Control 7 — Unguarded `rc_dec` During Dispatch Breaks RC-Balance Conservation**:
    Inserting an `rcDecThenBr` instruction on a dispatch edge decrements a live heap
    reference count from `1` to `0` before reaching the target arm, breaking `s'.heap = s0.heap`. -/
theorem neg_rc_drop_on_dispatch_breaks_balance :
    ∃ (prog : CfgProgram) (s0 s1 : MachineState),
      Steps prog s0 s1 ∧
      s1.heap.rc 0 ≠ s0.heap.rc 0 := by
  let prog : CfgProgram := withArmLayer (fun pc =>
    if pc == dispatchBlock 1 then some (.rcDecThenBr 0 (armBlock 5))
    else none)
  let s0 : MachineState :=
    { pc := dispatchBlock 1
      scrut := 0
      tag := 0
      scratch := 0
      heap := { rc := fun _ => 1 }
      fault := none }
  have hprog : prog s0.pc = some (.rcDecThenBr 0 (armBlock 5)) := by
    simp [prog, s0, withArmLayer_dispatch]
  have hstep : Step prog s0 { s0 with pc := armBlock 5, heap := s0.heap.dec 0 } :=
    .rcDecThenBr_step rfl hprog
  refine ⟨prog, s0, _, .tail hstep (.refl _), ?_⟩
  decide

/-! ============================================================================
    Part 8: Executable Kernel-Checked Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Witness: sparse jump table over `[-2, 2)` (`lo = -2`, `span = 4`, hole at `0`)
    handles `INT64_MIN`, `-3`, `-2`, `-1`, `0` (hole), `1`, `2`, `INT64_MAX` identically
    to the source `cmp + br_if` chain. -/
theorem witness_sparse_signed_jt_exact :
    let lo : Word64 := BitVec.ofInt 64 (-2)
    let cs : List SwitchCase :=
      [{ key := BitVec.ofInt 64 (-2), target := 10 },
       { key := BitVec.ofInt 64 (-1), target := 20 },
       { key := BitVec.ofInt 64 1, target := 30 }]
    let jt := buildJumpTable lo 4 cs 99
    let samples : List Word64 :=
      [BitVec.ofInt 64 (-(2 ^ 63)), BitVec.ofInt 64 (-3), BitVec.ofInt 64 (-2),
       BitVec.ofInt 64 (-1), 0, 1, 2, BitVec.ofInt 64 (2 ^ 63 - 1)]
    samples.all (fun x =>
      match evalJumpTableChecked jt x with
      | .ok tgt => tgt == evalLinearChain cs 99 x
      | .error _ => false) = true := by
  decide

/-- Witness: balanced BST over 4 extreme 64-bit keys spanning `[INT64_MIN, INT64_MAX]`
    agrees with `evalLinearChain` on all hits and misses and has exact depth `3`. -/
theorem witness_bst_extreme_64bit_keys :
    let cs : List SwitchCase :=
      [{ key := BitVec.ofInt 64 (-(2 ^ 63)), target := 1 },
       { key := BitVec.ofInt 64 (-1), target := 2 },
       { key := 0, target := 3 },
       { key := BitVec.ofInt 64 (2 ^ 63 - 1), target := 4 }]
    let t := buildBst cs
    let samples : List Word64 :=
      [BitVec.ofInt 64 (-(2 ^ 63)), BitVec.ofInt 64 (-(2 ^ 63) + 1), BitVec.ofInt 64 (-1),
       0, 1, 42, BitVec.ofInt 64 (2 ^ 63 - 2), BitVec.ofInt 64 (2 ^ 63 - 1)]
    bstDepth t = 3 ∧
      samples.all (fun x => evalBst t 99 x == evalLinearChain cs 99 x) = true := by
  dsimp only
  have ht : buildBst
      [{ key := BitVec.ofInt 64 (-(2 ^ 63)), target := 1 },
       { key := BitVec.ofInt 64 (-1), target := 2 },
       { key := 0, target := 3 },
       { key := BitVec.ofInt 64 (2 ^ 63 - 1), target := 4 }] =
      .branch 0
        (.branch (BitVec.ofInt 64 (-1))
          (.leaf (BitVec.ofInt 64 (-(2 ^ 63))) 1)
          (.leaf (BitVec.ofInt 64 (-1)) 2))
        (.branch (BitVec.ofInt 64 (2 ^ 63 - 1))
          (.leaf 0 3)
          (.leaf (BitVec.ofInt 64 (2 ^ 63 - 1)) 4)) := by
    rw [buildBst_branch_eq _ _ _ { key := 0, target := 3 }
      [{ key := BitVec.ofInt 64 (2 ^ 63 - 1), target := 4 }] rfl]
    simp only [List.length, List.take]
    rw [buildBst_branch_eq _ _ _ { key := BitVec.ofInt 64 (-1), target := 2 } [] rfl]
    rw [buildBst_branch_eq _ _ _ { key := BitVec.ofInt 64 (2 ^ 63 - 1), target := 4 } [] rfl]
    simp only [List.length, List.take, buildBst_singleton]
  rw [ht]
  decide

end ZedVerify.X64SwitchJumpTableSound

/-! ### Zero-Trust Axiom Audit (`#guard_msgs`) -/

/--
info: 'ZedVerify.X64SwitchJumpTableSound.word64_sub_ult_iff_signed_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.word64_sub_ult_iff_signed_range

/--
info: 'ZedVerify.X64SwitchJumpTableSound.dedupSorted_preserves_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.dedupSorted_preserves_eval

/--
info: 'ZedVerify.X64SwitchJumpTableSound.buildBst_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.buildBst_sound

/--
info: 'ZedVerify.X64SwitchJumpTableSound.bstDepth_le_13_of_max_span' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.bstDepth_le_13_of_max_span

/--
info: 'ZedVerify.X64SwitchJumpTableSound.jt_never_oob' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.jt_never_oob

/--
info: 'ZedVerify.X64SwitchJumpTableSound.buildJumpTable_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.buildJumpTable_sound

/--
info: 'ZedVerify.X64SwitchJumpTableSound.branchlessCmov_eq_linearChain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.branchlessCmov_eq_linearChain

/--
info: 'ZedVerify.X64SwitchJumpTableSound.dispatch_preserves_rc_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.dispatch_preserves_rc_balance

/--
info: 'ZedVerify.X64SwitchJumpTableSound.lowerSwitch_end_to_end_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.lowerSwitch_end_to_end_sound

/--
info: 'ZedVerify.X64SwitchJumpTableSound.neg_signed_bounds_check_causes_oob_fault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.neg_signed_bounds_check_causes_oob_fault

/--
info: 'ZedVerify.X64SwitchJumpTableSound.neg_span_overflow_64bit_aliasing' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.neg_span_overflow_64bit_aliasing

/--
info: 'ZedVerify.X64SwitchJumpTableSound.neg_rc_drop_on_dispatch_breaks_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SwitchJumpTableSound.neg_rc_drop_on_dispatch_breaks_balance
