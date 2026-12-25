/-
  X64L8SysVAbiSeparateGprXmmSecretSound.lean — Zero-trust Lean 4.36.0 soundness proof
  for CLAUDE_AUDIT L8: SysV AMD64 ABI Separate GPR (`rdi..r9`, `0..5`) and XMM
  (`xmm0..xmm7`, `0..7`) Parameter Register Class Indexing for `@cryptosafe`
  Constant-Time Machine-Code Verification.

  Models and proves:
  1. Exact x86-64 architectural register encodings (`zed/backend/x64_full/inst.zed`),
     SysV AMD64 integer argument table `SYSV_GPR_ARG = [rdi, rsi, rdx, rcx, r8, r9]`
     (`zed/backend/x64_full/ir.zed:ra_sysv_gpr_arg`), XMM argument range `0..7`
     (`ABI[#sysv_xmm_arg_max] = 8`), and 16-bit mask operations (`mop_checks.zed:bit_is_set`).
  2. Parameter class indexing (`ParamClass`: `f64`, `scalarGpr`, `taggedPair`) with
     independent GPR (`gIdx`) and XMM (`xIdx`) prefix counters, proving strict
     monotonicity, within-class injectivity, cross-class disjointness, and absence of
     register aliasing across distinct parameter positions.
  3. Exact imperative loop model of `compute_secret_arg_masks`
     (`zed/selfhost/stage1_driver/check_ext.zed:388-419`), proving exact if-and-only-if
     characterization of every GPR and XMM taint bit (zero false negatives and zero
     false positives), plus invariance of GPR taint under `f64` insertion and invariance
     of XMM taint under GPR/tagged insertion.
  4. Frontend-backend ABI equivalence with `zed/backend/x64_full/lower_abi.zed`
     (`emit_prologue_lean`), proving the initial `(gpr_sec, xmm_sec)` masks seeded into
     `mk_init_verify_st` match the exact hardware registers read by the emitted prologue.
  5. Abstract `@cryptosafe` constant-time machine-code verifier (`mop_verify` /
     `mop_verify_ct`) soundness for GPR/XMM secret branches, `movq gpr, xmm` transfers,
     memory address checks, and register scrubbing.
  6. Concrete theorems for mixed `(f64, secret int, public int)` and `(int, secret f64, int)`
     signatures, tagged-union 2-GPR slot consumption, ABI overflow boundaries, and formal
     refutation of the buggy pre-L8 unified parameter-index counter.

  Standalone zero-trust Lean 4.36.0 proof (zero imports, zero extra axioms).
-/

namespace ZedVerify.X64L8SysVAbiSeparateGprXmmSecretSound

/-! ============================================================================
    PART 1: ARCHITECTURAL X86-64 REGISTER ENCODINGS & BITMASK ALGEBRA
    ============================================================================ -/

/-- Architectural 64-bit x86-64 GPR encodings mirroring `zed/backend/x64_full/inst.zed:REG`. -/
def REG_RAX : Nat := 0
def REG_RCX : Nat := 1
def REG_RDX : Nat := 2
def REG_RBX : Nat := 3
def REG_RSP : Nat := 4
def REG_RBP : Nat := 5
def REG_RSI : Nat := 6
def REG_RDI : Nat := 7
def REG_R8  : Nat := 8
def REG_R9  : Nat := 9
def REG_R10 : Nat := 10
def REG_R11 : Nat := 11
def REG_R12 : Nat := 12
def REG_R13 : Nat := 13
def REG_R14 : Nat := 14
def REG_R15 : Nat := 15

/-- Maximum valid x86-64 GPR/XMM register index (`ABI[#reg_max] = 15`). -/
def REG_MAX : Nat := 15

/-- SysV AMD64 maximum integer/pointer register arguments (`ABI[#sysv_gpr_arg_max] = 6`). -/
def SYSV_GPR_ARG_MAX : Nat := 6

/-- SysV AMD64 maximum floating-point/XMM register arguments (`ABI[#sysv_xmm_arg_max] = 8`). -/
def SYSV_XMM_ARG_MAX : Nat := 8

/-- SysV AMD64 integer argument register map mirroring `ir.zed:ra_sysv_gpr_arg`:
    `0 ↦ rdi (7)`, `1 ↦ rsi (6)`, `2 ↦ rdx (2)`, `3 ↦ rcx (1)`, `4 ↦ r8 (8)`, `5 ↦ r9 (9)`,
    and `none` (`-1` sentinel in Zed) for stack-passed arguments `idx ≥ 6`. -/
def raSysvGprArg : Nat → Option Nat
  | 0 => some REG_RDI
  | 1 => some REG_RSI
  | 2 => some REG_RDX
  | 3 => some REG_RCX
  | 4 => some REG_R8
  | 5 => some REG_R9
  | _ => none

/-- SysV AMD64 floating-point argument register map (`xmm0..xmm7` for `0..7`, `none` for `≥ 8`). -/
def sysvXmmArg (idx : Nat) : Option Nat :=
  if idx < SYSV_XMM_ARG_MAX then some idx else none

/-- Tests whether register bit `r` (`0..15`) is set in `mask`, mirroring `mop_checks.zed:bit_is_set`. -/
def bitIsSet (mask r : Nat) : Bool :=
  decide (r ≤ REG_MAX) && decide (((mask >>> r) &&& 1) != 0)

/-- Sets register bit `r` in `mask`, mirroring `bitOr(mask, shl(1, r))`. -/
def bitSet (mask r : Nat) : Nat :=
  mask ||| (1 <<< r)

/-- For any register `r ≤ 15`, `bitIsSet mask r = true` iff `mask.testBit r = true`. -/
theorem bitIsSet_eq_testBit (mask r : Nat) (hr : r ≤ REG_MAX) :
    bitIsSet mask r = mask.testBit r := by
  unfold bitIsSet
  have hd : decide (r ≤ REG_MAX) = true := decide_eq_true hr
  rw [hd, Bool.true_and]
  rw [Nat.and_comm]
  change decide (mask.testBit r = true) = mask.testBit r
  cases mask.testBit r <;> rfl

/-- Zero mask has no register bit set. -/
theorem bitIsSet_zero (r : Nat) : bitIsSet 0 r = false := by
  by_cases hr : r ≤ REG_MAX
  · rw [bitIsSet_eq_testBit 0 r hr]
    exact Nat.zero_testBit r
  · unfold bitIsSet
    have hd : decide (r ≤ REG_MAX) = false := decide_eq_false hr
    rw [hd, Bool.false_and]

/-- Any out-of-range register index (`r > 15`) always tests `false` in `bitIsSet`. -/
theorem bitIsSet_gt_max (mask r : Nat) (hr : REG_MAX < r) :
    bitIsSet mask r = false := by
  unfold bitIsSet
  have hle : ¬ (r ≤ REG_MAX) := Nat.not_le.mpr hr
  rw [decide_eq_false hle, Bool.false_and]

/-- `testBit` of `1 <<< r'` at position `r` is `decide (r' = r)`. -/
theorem testBit_one_shiftLeft (r' r : Nat) :
    (1 <<< r').testBit r = decide (r' = r) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hge : r' ≤ r
  · rw [decide_eq_true hge, Bool.true_and]
    by_cases heq : r' = r
    · subst heq
      rw [Nat.sub_self, decide_eq_true rfl]
      rfl
    · have hne : r - r' ≠ 0 := by omega
      have hpos : 0 < r - r' := Nat.pos_of_ne_zero hne
      rw [decide_eq_false heq]
      cases hsub : r - r' with
      | zero => omega
      | succ k =>
        have hshr : 1 >>> (k + 1) = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          have h2 : 1 < 2 ^ (k + 1) := by
            have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            rw [Nat.pow_succ]
            omega
          exact Nat.div_eq_of_lt h2
        rw [Nat.testBit, hshr]
        rfl
  · rw [decide_eq_false hge, Bool.false_and]
    have hne : r' ≠ r := by omega
    rw [decide_eq_false hne]

/-- Exact characterization of `bitIsSet (bitSet mask r') r` for `r ≤ 15`. -/
theorem bitIsSet_bitSet_eq (mask r' r : Nat) (hr : r ≤ REG_MAX) :
    bitIsSet (bitSet mask r') r = (mask.testBit r || decide (r' = r)) := by
  rw [bitIsSet_eq_testBit (bitSet mask r') r hr]
  unfold bitSet
  rw [Nat.testBit_or, testBit_one_shiftLeft]

/-- Setting bit `r` guarantees `bitIsSet (bitSet mask r) r = true` for `r ≤ 15`. -/
theorem bitIsSet_bitSet_self (mask r : Nat) (hr : r ≤ REG_MAX) :
    bitIsSet (bitSet mask r) r = true := by
  rw [bitIsSet_bitSet_eq mask r r hr, decide_eq_true rfl, Bool.or_true]

/-- Setting bit `r'` leaves `bitIsSet` at any distinct register `r ≠ r'` unchanged. -/
theorem bitIsSet_bitSet_other (mask r' r : Nat) (hr : r ≤ REG_MAX) (hne : r' ≠ r) :
    bitIsSet (bitSet mask r') r = bitIsSet mask r := by
  rw [bitIsSet_bitSet_eq mask r' r hr, decide_eq_false hne, Bool.or_false,
      bitIsSet_eq_testBit mask r hr]

/-- Biconditional characterization of `bitIsSet (bitSet mask r') r = true`. -/
theorem bitIsSet_bitSet_iff (mask r' r : Nat) (hr : r ≤ REG_MAX) :
    bitIsSet (bitSet mask r') r = true ↔ bitIsSet mask r = true ∨ r' = r := by
  rw [bitIsSet_bitSet_eq mask r' r hr, bitIsSet_eq_testBit mask r hr,
      Bool.or_eq_true, decide_eq_true_eq]

/-- `raSysvGprArg` is injective: distinct integer argument indices map to distinct GPRs. -/
theorem raSysvGprArg_injective {i j r : Nat}
    (hi : raSysvGprArg i = some r) (hj : raSysvGprArg j = some r) : i = j := by
  match i, j with
  | 0, 0 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 => simp [raSysvGprArg, REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9] at hi hj; omega
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 => simp [raSysvGprArg, REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9] at hi hj; omega
  | 1, 1 => rfl
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 => simp [raSysvGprArg, REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9] at hi hj; omega
  | 2, 2 => rfl
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 => simp [raSysvGprArg, REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9] at hi hj; omega
  | 3, 3 => rfl
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 => simp [raSysvGprArg, REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9] at hi hj; omega
  | 4, 4 => rfl
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 => simp [raSysvGprArg, REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9] at hi hj; omega
  | 5, 5 => rfl
  | i + 6, _ => simp [raSysvGprArg] at hi
  | _, j + 6 => simp [raSysvGprArg] at hj

/-- Every `some r` returned by `raSysvGprArg i` satisfies `i < 6` and `r ≤ 15`. -/
theorem raSysvGprArg_bounds {i r : Nat} (h : raSysvGprArg i = some r) :
    i < SYSV_GPR_ARG_MAX ∧ r ≤ REG_MAX := by
  match i with
  | 0 => simp [raSysvGprArg, REG_RDI] at h; subst h; decide
  | 1 => simp [raSysvGprArg, REG_RSI] at h; subst h; decide
  | 2 => simp [raSysvGprArg, REG_RDX] at h; subst h; decide
  | 3 => simp [raSysvGprArg, REG_RCX] at h; subst h; decide
  | 4 => simp [raSysvGprArg, REG_R8] at h; subst h; decide
  | 5 => simp [raSysvGprArg, REG_R9] at h; subst h; decide
  | i + 6 => simp [raSysvGprArg] at h

/-- `raSysvGprArg` returns `none` iff `i ≥ 6`. -/
theorem raSysvGprArg_none_iff (i : Nat) :
    raSysvGprArg i = none ↔ SYSV_GPR_ARG_MAX ≤ i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [raSysvGprArg, SYSV_GPR_ARG_MAX]
  | i + 6 =>
    simp [raSysvGprArg, SYSV_GPR_ARG_MAX]

/-- Predicate identifying the 6 SysV AMD64 integer argument GPRs `{rdi, rsi, rdx, rcx, r8, r9}`. -/
def isSysvArgGpr (r : Nat) : Prop :=
  r = REG_RDI ∨ r = REG_RSI ∨ r = REG_RDX ∨ r = REG_RCX ∨ r = REG_R8 ∨ r = REG_R9

/-- Every register returned by `raSysvGprArg` is one of `{rdi, rsi, rdx, rcx, r8, r9}`. -/
theorem raSysvGprArg_isSysvArgGpr {i r : Nat} (h : raSysvGprArg i = some r) :
    isSysvArgGpr r := by
  match i with
  | 0 => simp [raSysvGprArg] at h; subst h; exact Or.inl rfl
  | 1 => simp [raSysvGprArg] at h; subst h; exact Or.inr (Or.inl rfl)
  | 2 => simp [raSysvGprArg] at h; subst h; exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => simp [raSysvGprArg] at h; subst h; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => simp [raSysvGprArg] at h; subst h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => simp [raSysvGprArg] at h; subst h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | i + 6 => simp [raSysvGprArg] at h

/-- `sysvXmmArg i = some r` iff `i < 8 ∧ r = i`. -/
theorem sysvXmmArg_some_iff (i r : Nat) :
    sysvXmmArg i = some r ↔ i < SYSV_XMM_ARG_MAX ∧ r = i := by
  unfold sysvXmmArg
  split
  · rename_i hlt
    constructor
    · intro h
      injection h with hEq
      exact ⟨hlt, hEq.symm⟩
    · intro ⟨_, hEq⟩
      rw [hEq]
  · rename_i hnlt
    constructor
    · intro h; contradiction
    · intro ⟨hlt, _⟩; exact False.elim (hnlt hlt)

/-- `sysvXmmArg` is injective on `0..7`. -/
theorem sysvXmmArg_injective {i j r : Nat}
    (hi : sysvXmmArg i = some r) (hj : sysvXmmArg j = some r) : i = j := by
  have hi' := (sysvXmmArg_some_iff i r).mp hi
  have hj' := (sysvXmmArg_some_iff j r).mp hj
  omega

/-- Every `some r` returned by `sysvXmmArg i` satisfies `r < 8` and `r ≤ 15`. -/
theorem sysvXmmArg_bounds {i r : Nat} (h : sysvXmmArg i = some r) :
    r < SYSV_XMM_ARG_MAX ∧ r ≤ REG_MAX := by
  have ⟨hlt, hEq⟩ := (sysvXmmArg_some_iff i r).mp h
  subst hEq
  exact ⟨hlt, by unfold SYSV_XMM_ARG_MAX REG_MAX at *; omega⟩

/-! ============================================================================
    PART 2: PARAMETER CLASSIFICATION, PREFIX OFFSETS & DISJOINT HARDWARE SLOTS
    ============================================================================ -/

/-- SysV AMD64 parameter ABI register class mirroring `check_ext.zed:compute_secret_arg_masks`:
    - `f64`: consumes 1 XMM register slot (`xmm0..xmm7`, then stack)
    - `scalarGpr`: consumes 1 GPR register slot (`rdi..r9`, then stack)
    - `taggedPair`: tagged union `s1_type_is_tagged(pty)` consuming 2 GPR register slots. -/
inductive ParamClass where
  | f64
  | scalarGpr
  | taggedPair
  deriving DecidableEq, Repr

/-- One validated function parameter specification: ABI class plus `#secret` taint facet. -/
structure ParamSpec where
  cls : ParamClass
  isSecret : Bool
  deriving DecidableEq, Repr

/-- Number of SysV GPR argument slots consumed by a parameter class. -/
def gprWidth : ParamClass → Nat
  | .f64 => 0
  | .scalarGpr => 1
  | .taggedPair => 2

/-- Number of SysV XMM argument slots consumed by a parameter class. -/
def xmmWidth : ParamClass → Nat
  | .f64 => 1
  | .scalarGpr => 0
  | .taggedPair => 0

/-- Total GPR slots consumed by a list of parameters. -/
def gprCount : List ParamSpec → Nat
  | [] => 0
  | p :: rest => gprWidth p.cls + gprCount rest

/-- Total XMM slots consumed by a list of parameters. -/
def xmmCount : List ParamSpec → Nat
  | [] => 0
  | p :: rest => xmmWidth p.cls + xmmCount rest

/-- `gprCount` is additive across list append. -/
theorem gprCount_append (xs ys : List ParamSpec) :
    gprCount (xs ++ ys) = gprCount xs + gprCount ys := by
  induction xs with
  | nil => simp [gprCount]
  | cons p rest ih => simp [gprCount, ih, Nat.add_assoc]

/-- `xmmCount` is additive across list append. -/
theorem xmmCount_append (xs ys : List ParamSpec) :
    xmmCount (xs ++ ys) = xmmCount xs + xmmCount ys := by
  induction xs with
  | nil => simp [xmmCount]
  | cons p rest ih => simp [xmmCount, ih, Nat.add_assoc]

/-- Starting GPR class index for parameter `idx` in signature `ps`. -/
def gprOffsetAt (ps : List ParamSpec) (idx : Nat) : Nat :=
  gprCount (ps.take idx)

/-- Starting XMM class index for parameter `idx` in signature `ps`. -/
def xmmOffsetAt (ps : List ParamSpec) (idx : Nat) : Nat :=
  xmmCount (ps.take idx)

/-- GPR registers assigned by SysV AMD64 ABI to a single parameter `p` starting at GPR slot `g`. -/
def paramGprRegsFrom (p : ParamSpec) (g : Nat) : List Nat :=
  match p.cls with
  | .f64 => []
  | .scalarGpr =>
    match raSysvGprArg g with
    | some r => [r]
    | none => []
  | .taggedPair =>
    (match raSysvGprArg g with | some r => [r] | none => []) ++
    (match raSysvGprArg (g + 1) with | some r => [r] | none => [])

/-- XMM registers assigned by SysV AMD64 ABI to a single parameter `p` starting at XMM slot `x`. -/
def paramXmmRegsFrom (p : ParamSpec) (x : Nat) : List Nat :=
  match p.cls with
  | .f64 =>
    match sysvXmmArg x with
    | some r => [r]
    | none => []
  | .scalarGpr => []
  | .taggedPair => []

/-- Declarative SysV AMD64 hardware GPRs assigned to parameter `idx` in signature `ps`. -/
def paramGprRegsAt (ps : List ParamSpec) (idx : Nat) : List Nat :=
  match ps[idx]? with
  | none => []
  | some p => paramGprRegsFrom p (gprOffsetAt ps idx)

/-- Declarative SysV AMD64 hardware XMMs assigned to parameter `idx` in signature `ps`. -/
def paramXmmRegsAt (ps : List ParamSpec) (idx : Nat) : List Nat :=
  match ps[idx]? with
  | none => []
  | some p => paramXmmRegsFrom p (xmmOffsetAt ps idx)

/-- Membership in `paramGprRegsFrom p g` iff `r` comes from a slot `k ∈ [g, g + gprWidth p.cls)`. -/
theorem mem_paramGprRegsFrom_iff (p : ParamSpec) (g r : Nat) :
    r ∈ paramGprRegsFrom p g ↔
      ∃ k, g ≤ k ∧ k < g + gprWidth p.cls ∧ raSysvGprArg k = some r := by
  cases hc : p.cls with
  | f64 =>
    simp [paramGprRegsFrom, gprWidth, hc]
    intro x hx1 hx2; omega
  | scalarGpr =>
    simp [paramGprRegsFrom, gprWidth, hc]
    cases harg : raSysvGprArg g with
    | none =>
      constructor
      · intro h; simp at h
      · intro ⟨k, hk1, hk2, hka⟩
        have hEq : k = g := by omega
        subst hEq; rw [harg] at hka; contradiction
    | some r0 =>
      constructor
      · intro h
        simp at h
        subst h
        exact ⟨g, Nat.le_refl g, by omega, harg⟩
      · intro ⟨k, hk1, hk2, hka⟩
        have hEq : k = g := by omega
        subst hEq
        rw [harg] at hka
        injection hka with hr0
        simp [hr0]
  | taggedPair =>
    simp [paramGprRegsFrom, gprWidth, hc]
    constructor
    · intro h
      cases h0 : raSysvGprArg g <;> cases h1 : raSysvGprArg (g + 1) <;>
        simp [h0, h1] at h
      · subst h; exact ⟨g + 1, by omega, by omega, h1⟩
      · subst h; exact ⟨g, by omega, by omega, h0⟩
      · cases h with
        | inl heq => subst heq; exact ⟨g, by omega, by omega, h0⟩
        | inr heq => subst heq; exact ⟨g + 1, by omega, by omega, h1⟩
    · intro ⟨k, hk1, hk2, hka⟩
      have hcases : k = g ∨ k = g + 1 := by omega
      rcases hcases with rfl | rfl
      · cases raSysvGprArg (k + 1) <;> simp [hka]
      · cases raSysvGprArg g <;> simp [hka]

/-- Membership in `paramXmmRegsFrom p x` iff `p.cls = .f64` and `sysvXmmArg x = some r`. -/
theorem mem_paramXmmRegsFrom_iff (p : ParamSpec) (x r : Nat) :
    r ∈ paramXmmRegsFrom p x ↔
      ∃ k, x ≤ k ∧ k < x + xmmWidth p.cls ∧ sysvXmmArg k = some r := by
  cases hc : p.cls with
  | f64 =>
    simp [paramXmmRegsFrom, xmmWidth, hc]
    cases harg : sysvXmmArg x with
    | none =>
      constructor
      · intro h; simp at h
      · intro ⟨k, hk1, hk2, hka⟩
        have hEq : k = x := by omega
        subst hEq; rw [harg] at hka; contradiction
    | some r0 =>
      constructor
      · intro h
        simp at h
        subst h
        exact ⟨x, Nat.le_refl x, by omega, harg⟩
      · intro ⟨k, hk1, hk2, hka⟩
        have hEq : k = x := by omega
        subst hEq
        rw [harg] at hka
        injection hka with hr0
        simp [hr0]
  | scalarGpr =>
    simp [paramXmmRegsFrom, xmmWidth, hc]
    intro x1 hx1 hx2; omega
  | taggedPair =>
    simp [paramXmmRegsFrom, xmmWidth, hc]
    intro x1 hx1 hx2; omega

/-- Helper: `take (i + 1)` splits into `take i ++ [p]` when `ps[i]? = some p`. -/
theorem list_take_succ_eq_append {α : Type} (xs : List α) (i : Nat) (x : α)
    (h : xs[i]? = some x) :
    xs.take (i + 1) = xs.take i ++ [x] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero =>
      simp at h
      subst h
      rfl
    | succ k =>
      simp at h
      simp [List.take, ih k h]

/-- Helper: `take j` extends `take i` for `i ≤ j`. -/
theorem gprCount_take_mono (ps : List ParamSpec) {i j : Nat} (hij : i ≤ j) :
    gprCount (ps.take i) ≤ gprCount (ps.take j) := by
  induction ps generalizing i j with
  | nil => simp [gprCount]
  | cons a rest ih =>
    cases i with
    | zero => simp [gprCount]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp [List.take, gprCount]
        exact ih (by omega)

/-- Helper: `xmmCount (ps.take i) ≤ xmmCount (ps.take j)` for `i ≤ j`. -/
theorem xmmCount_take_mono (ps : List ParamSpec) {i j : Nat} (hij : i ≤ j) :
    xmmCount (ps.take i) ≤ xmmCount (ps.take j) := by
  induction ps generalizing i j with
  | nil => simp [xmmCount]
  | cons a rest ih =>
    cases i with
    | zero => simp [xmmCount]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp [List.take, xmmCount]
        exact ih (by omega)

/-- Strict GPR slot separation: if `i < j` and `ps[i]? = some p`, then parameter `j`'s
    GPR slots start at or after `gprOffsetAt ps i + gprWidth p.cls`. -/
theorem gprOffsetAt_step_le (ps : List ParamSpec) {i j : Nat} {p : ParamSpec}
    (hij : i < j) (hi : ps[i]? = some p) :
    gprOffsetAt ps i + gprWidth p.cls ≤ gprOffsetAt ps j := by
  unfold gprOffsetAt
  have htake : ps.take (i + 1) = ps.take i ++ [p] := list_take_succ_eq_append ps i p hi
  have hmono : gprCount (ps.take (i + 1)) ≤ gprCount (ps.take j) :=
    gprCount_take_mono ps (by omega)
  rw [htake, gprCount_append] at hmono
  simp [gprCount] at hmono
  exact hmono

/-- Strict XMM slot separation: if `i < j` and `ps[i]? = some p`, then parameter `j`'s
    XMM slots start at or after `xmmOffsetAt ps i + xmmWidth p.cls`. -/
theorem xmmOffsetAt_step_le (ps : List ParamSpec) {i j : Nat} {p : ParamSpec}
    (hij : i < j) (hi : ps[i]? = some p) :
    xmmOffsetAt ps i + xmmWidth p.cls ≤ xmmOffsetAt ps j := by
  unfold xmmOffsetAt
  have htake : ps.take (i + 1) = ps.take i ++ [p] := list_take_succ_eq_append ps i p hi
  have hmono : xmmCount (ps.take (i + 1)) ≤ xmmCount (ps.take j) :=
    xmmCount_take_mono ps (by omega)
  rw [htake, xmmCount_append] at hmono
  simp [xmmCount] at hmono
  exact hmono

/-- **Theorem (GPR Parameter Disjointness / Zero Aliasing)**:
    No two distinct parameter positions `i ≠ j` in any signature `ps` can ever map to
    the same hardware GPR register `r`. -/
theorem paramGprRegsAt_disjoint (ps : List ParamSpec) {i j r : Nat}
    (hij : i ≠ j) (hi : r ∈ paramGprRegsAt ps i) (hj : r ∈ paramGprRegsAt ps j) :
    False := by
  unfold paramGprRegsAt at hi hj
  cases hpi : ps[i]? with
  | none => rw [hpi] at hi; simp at hi
  | some pi =>
    cases hpj : ps[j]? with
    | none => rw [hpj] at hj; simp at hj
    | some pj =>
      rw [hpi] at hi
      rw [hpj] at hj
      have ⟨ki, hki1, hki2, hria⟩ := (mem_paramGprRegsFrom_iff pi (gprOffsetAt ps i) r).mp hi
      have ⟨kj, hkj1, hkj2, hrja⟩ := (mem_paramGprRegsFrom_iff pj (gprOffsetAt ps j) r).mp hj
      have hkEq : ki = kj := raSysvGprArg_injective hria hrja
      have hlt : i < j ∨ j < i := Nat.lt_or_gt_of_ne hij
      cases hlt with
      | inl hiltj =>
        have hsep := gprOffsetAt_step_le ps hiltj hpi
        omega
      | inr hjlti =>
        have hsep := gprOffsetAt_step_le ps hjlti hpj
        omega

/-- **Theorem (XMM Parameter Disjointness / Zero Aliasing)**:
    No two distinct parameter positions `i ≠ j` in any signature `ps` can ever map to
    the same hardware XMM register `r`. -/
theorem paramXmmRegsAt_disjoint (ps : List ParamSpec) {i j r : Nat}
    (hij : i ≠ j) (hi : r ∈ paramXmmRegsAt ps i) (hj : r ∈ paramXmmRegsAt ps j) :
    False := by
  unfold paramXmmRegsAt at hi hj
  cases hpi : ps[i]? with
  | none => rw [hpi] at hi; simp at hi
  | some pi =>
    cases hpj : ps[j]? with
    | none => rw [hpj] at hj; simp at hj
    | some pj =>
      rw [hpi] at hi
      rw [hpj] at hj
      have ⟨ki, hki1, hki2, hria⟩ := (mem_paramXmmRegsFrom_iff pi (xmmOffsetAt ps i) r).mp hi
      have ⟨kj, hkj1, hkj2, hrja⟩ := (mem_paramXmmRegsFrom_iff pj (xmmOffsetAt ps j) r).mp hj
      have hkEq : ki = kj := sysvXmmArg_injective hria hrja
      have hlt : i < j ∨ j < i := Nat.lt_or_gt_of_ne hij
      cases hlt with
      | inl hiltj =>
        have hsep := xmmOffsetAt_step_le ps hiltj hpi
        omega
      | inr hjlti =>
        have hsep := xmmOffsetAt_step_le ps hjlti hpj
        omega

/-- **Theorem (Cross-Class Register File Disjointness)**:
    No single parameter position `idx` can occupy both a GPR and an XMM register. -/
theorem param_cross_class_disjoint (ps : List ParamSpec) (idx rg rx : Nat) :
    ¬ (rg ∈ paramGprRegsAt ps idx ∧ rx ∈ paramXmmRegsAt ps idx) := by
  intro ⟨hg, hx⟩
  unfold paramGprRegsAt at hg
  unfold paramXmmRegsAt at hx
  cases hp : ps[idx]? with
  | none => rw [hp] at hg; simp at hg
  | some p =>
    rw [hp] at hg hx
    cases hc : p.cls <;> simp [paramGprRegsFrom, paramXmmRegsFrom, hc] at hg hx

/-! ============================================================================
    PART 3: IMPERATIVE LOOP MODEL OF `compute_secret_arg_masks` (`check_ext.zed`)
    ============================================================================ -/

/-- Loop accumulator mirroring `check_ext.zed:compute_secret_arg_masks` lines 390-394. -/
structure MaskAcc where
  gmask : Nat
  xmask : Nat
  gIdx  : Nat
  xIdx  : Nat
  deriving DecidableEq, Repr

/-- Single loop iteration mirroring `check_ext.zed:compute_secret_arg_masks` lines 399-416. -/
def stepMaskAcc (acc : MaskAcc) (p : ParamSpec) : MaskAcc :=
  match p.cls with
  | .f64 =>
    let xmask' :=
      match sysvXmmArg acc.xIdx with
      | some xr => if p.isSecret then bitSet acc.xmask xr else acc.xmask
      | none => acc.xmask
    { gmask := acc.gmask, xmask := xmask', gIdx := acc.gIdx, xIdx := acc.xIdx + 1 }
  | .scalarGpr =>
    let gmask' :=
      match raSysvGprArg acc.gIdx with
      | some gr => if p.isSecret then bitSet acc.gmask gr else acc.gmask
      | none => acc.gmask
    { gmask := gmask', xmask := acc.xmask, gIdx := acc.gIdx + 1, xIdx := acc.xIdx }
  | .taggedPair =>
    let m1 :=
      match raSysvGprArg acc.gIdx with
      | some g0 => if p.isSecret then bitSet acc.gmask g0 else acc.gmask
      | none => acc.gmask
    let gmask' :=
      match raSysvGprArg (acc.gIdx + 1) with
      | some g1 => if p.isSecret then bitSet m1 g1 else m1
      | none => m1
    { gmask := gmask', xmask := acc.xmask, gIdx := acc.gIdx + 2, xIdx := acc.xIdx }

/-- Loop fold of `stepMaskAcc` across the parameter list. -/
def computeSecretArgMasksAux (acc : MaskAcc) : List ParamSpec → MaskAcc
  | [] => acc
  | p :: rest => computeSecretArgMasksAux (stepMaskAcc acc p) rest

/-- Entrypoint returning `(gmask, xmask)` mirroring `check_ext.zed:compute_secret_arg_masks`. -/
def computeSecretArgMasks (ps : List ParamSpec) : Nat × Nat :=
  let fin := computeSecretArgMasksAux { gmask := 0, xmask := 0, gIdx := 0, xIdx := 0 } ps
  (fin.gmask, fin.xmask)

/-- One step advances `gIdx` by `gprWidth p.cls` and `xIdx` by `xmmWidth p.cls`. -/
theorem stepMaskAcc_indices (acc : MaskAcc) (p : ParamSpec) :
    (stepMaskAcc acc p).gIdx = acc.gIdx + gprWidth p.cls ∧
    (stepMaskAcc acc p).xIdx = acc.xIdx + xmmWidth p.cls := by
  cases hc : p.cls <;> simp [stepMaskAcc, gprWidth, xmmWidth, hc]

/-- Loop fold advances `gIdx` by `gprCount ps` and `xIdx` by `xmmCount ps`. -/
theorem computeSecretArgMasksAux_indices (acc : MaskAcc) (ps : List ParamSpec) :
    (computeSecretArgMasksAux acc ps).gIdx = acc.gIdx + gprCount ps ∧
    (computeSecretArgMasksAux acc ps).xIdx = acc.xIdx + xmmCount ps := by
  induction ps generalizing acc with
  | nil => simp [computeSecretArgMasksAux, gprCount, xmmCount]
  | cons p rest ih =>
    simp only [computeSecretArgMasksAux, gprCount, xmmCount]
    have ⟨hg, hx⟩ := stepMaskAcc_indices acc p
    have ⟨ihg, ihx⟩ := ih (stepMaskAcc acc p)
    rw [hg] at ihg
    rw [hx] at ihx
    exact ⟨by omega, by omega⟩

/-- Exact single-step GPR bitmask transition for `r ≤ 15`. -/
theorem stepMaskAcc_gpr_bit (acc : MaskAcc) (p : ParamSpec) (r : Nat) (hr : r ≤ REG_MAX) :
    bitIsSet (stepMaskAcc acc p).gmask r = true ↔
      bitIsSet acc.gmask r = true ∨ (p.isSecret = true ∧ r ∈ paramGprRegsFrom p acc.gIdx) := by
  cases hc : p.cls with
  | f64 =>
    simp [stepMaskAcc, paramGprRegsFrom, hc]
  | scalarGpr =>
    simp only [stepMaskAcc, paramGprRegsFrom, hc]
    cases harg : raSysvGprArg acc.gIdx with
    | none =>
      simp
    | some gr =>
      cases hsec : p.isSecret with
      | false =>
        simp
      | true =>
        simp only [ite_true, List.mem_singleton, true_and]
        rw [bitIsSet_bitSet_iff acc.gmask gr r hr]
        constructor
        · intro h
          cases h with
          | inl h1 => exact Or.inl h1
          | inr h2 => exact Or.inr h2.symm
        · intro h
          cases h with
          | inl h1 => exact Or.inl h1
          | inr h2 => exact Or.inr h2.symm
  | taggedPair =>
    simp only [stepMaskAcc, paramGprRegsFrom, hc]
    cases hsec : p.isSecret with
    | false =>
      cases h0 : raSysvGprArg acc.gIdx <;> cases h1 : raSysvGprArg (acc.gIdx + 1) <;> simp
    | true =>
      cases h0 : raSysvGprArg acc.gIdx with
      | none =>
        cases h1 : raSysvGprArg (acc.gIdx + 1) with
        | none => simp
        | some g1 =>
          simp only [ite_true, List.nil_append, List.mem_singleton, true_and]
          rw [bitIsSet_bitSet_iff acc.gmask g1 r hr]
          exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
      | some g0 =>
        cases h1 : raSysvGprArg (acc.gIdx + 1) with
        | none =>
          simp only [ite_true, List.append_nil, List.mem_singleton, true_and]
          rw [bitIsSet_bitSet_iff acc.gmask g0 r hr]
          exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
        | some g1 =>
          simp only [ite_true, List.cons_append, List.nil_append, List.mem_cons,
                     List.not_mem_nil, or_false, true_and]
          rw [bitIsSet_bitSet_iff (bitSet acc.gmask g0) g1 r hr,
              bitIsSet_bitSet_iff acc.gmask g0 r hr]
          constructor
          · intro h
            rcases h with (h1 | h2) | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2.symm)
            · exact Or.inr (Or.inr h3.symm)
          · intro h
            rcases h with h1 | (h2 | h3)
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2.symm)
            · exact Or.inr h3.symm

/-- Exact single-step XMM bitmask transition for `r ≤ 15`. -/
theorem stepMaskAcc_xmm_bit (acc : MaskAcc) (p : ParamSpec) (r : Nat) (hr : r ≤ REG_MAX) :
    bitIsSet (stepMaskAcc acc p).xmask r = true ↔
      bitIsSet acc.xmask r = true ∨ (p.isSecret = true ∧ r ∈ paramXmmRegsFrom p acc.xIdx) := by
  cases hc : p.cls with
  | f64 =>
    simp only [stepMaskAcc, paramXmmRegsFrom, hc]
    cases harg : sysvXmmArg acc.xIdx with
    | none => simp
    | some xr =>
      cases hsec : p.isSecret with
      | false => simp
      | true =>
        simp only [ite_true, List.mem_singleton, true_and]
        rw [bitIsSet_bitSet_iff acc.xmask xr r hr]
        exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
  | scalarGpr =>
    simp [stepMaskAcc, paramXmmRegsFrom, hc]
  | taggedPair =>
    simp [stepMaskAcc, paramXmmRegsFrom, hc]

/-- Inductive GPR bit characterization for `computeSecretArgMasksAux` from arbitrary accumulator `acc`. -/
theorem computeSecretArgMasksAux_gpr_bit (acc : MaskAcc) (ps : List ParamSpec)
    (r : Nat) (hr : r ≤ REG_MAX) :
    bitIsSet (computeSecretArgMasksAux acc ps).gmask r = true ↔
      bitIsSet acc.gmask r = true ∨
      ∃ idx p, ps[idx]? = some p ∧ p.isSecret = true ∧
        r ∈ paramGprRegsFrom p (acc.gIdx + gprOffsetAt ps idx) := by
  induction ps generalizing acc with
  | nil =>
    simp [computeSecretArgMasksAux]
  | cons p0 rest ih =>
    simp only [computeSecretArgMasksAux]
    rw [ih (stepMaskAcc acc p0), stepMaskAcc_gpr_bit acc p0 r hr]
    have hidx : (stepMaskAcc acc p0).gIdx = acc.gIdx + gprWidth p0.cls :=
      (stepMaskAcc_indices acc p0).1
    rw [hidx]
    constructor
    · intro h
      rcases h with (h0 | ⟨hsec, hmem⟩) | ⟨idx, p, hp, hsec, hmem⟩
      · exact Or.inl h0
      · exact Or.inr ⟨0, p0, rfl, hsec, by simpa [gprOffsetAt, gprCount] using hmem⟩
      · refine Or.inr ⟨idx + 1, p, by simpa using hp, hsec, ?_⟩
        have hoff : gprOffsetAt (p0 :: rest) (idx + 1) = gprWidth p0.cls + gprOffsetAt rest idx := by
          simp [gprOffsetAt, gprCount]
        rw [hoff, ← Nat.add_assoc]
        exact hmem
    · intro h
      rcases h with h0 | ⟨idx, p, hp, hsec, hmem⟩
      · exact Or.inl (Or.inl h0)
      · cases idx with
        | zero =>
          simp at hp
          subst hp
          exact Or.inl (Or.inr ⟨hsec, by simpa [gprOffsetAt, gprCount] using hmem⟩)
        | succ k =>
          simp at hp
          refine Or.inr ⟨k, p, hp, hsec, ?_⟩
          have hoff : gprOffsetAt (p0 :: rest) (k + 1) = gprWidth p0.cls + gprOffsetAt rest k := by
            simp [gprOffsetAt, gprCount]
          rw [hoff, ← Nat.add_assoc] at hmem
          exact hmem

/-- Inductive XMM bit characterization for `computeSecretArgMasksAux` from arbitrary accumulator `acc`. -/
theorem computeSecretArgMasksAux_xmm_bit (acc : MaskAcc) (ps : List ParamSpec)
    (r : Nat) (hr : r ≤ REG_MAX) :
    bitIsSet (computeSecretArgMasksAux acc ps).xmask r = true ↔
      bitIsSet acc.xmask r = true ∨
      ∃ idx p, ps[idx]? = some p ∧ p.isSecret = true ∧
        r ∈ paramXmmRegsFrom p (acc.xIdx + xmmOffsetAt ps idx) := by
  induction ps generalizing acc with
  | nil =>
    simp [computeSecretArgMasksAux]
  | cons p0 rest ih =>
    simp only [computeSecretArgMasksAux]
    rw [ih (stepMaskAcc acc p0), stepMaskAcc_xmm_bit acc p0 r hr]
    have hidx : (stepMaskAcc acc p0).xIdx = acc.xIdx + xmmWidth p0.cls :=
      (stepMaskAcc_indices acc p0).2
    rw [hidx]
    constructor
    · intro h
      rcases h with (h0 | ⟨hsec, hmem⟩) | ⟨idx, p, hp, hsec, hmem⟩
      · exact Or.inl h0
      · exact Or.inr ⟨0, p0, rfl, hsec, by simpa [xmmOffsetAt, xmmCount] using hmem⟩
      · refine Or.inr ⟨idx + 1, p, by simpa using hp, hsec, ?_⟩
        have hoff : xmmOffsetAt (p0 :: rest) (idx + 1) = xmmWidth p0.cls + xmmOffsetAt rest idx := by
          simp [xmmOffsetAt, xmmCount]
        rw [hoff, ← Nat.add_assoc]
        exact hmem
    · intro h
      rcases h with h0 | ⟨idx, p, hp, hsec, hmem⟩
      · exact Or.inl (Or.inl h0)
      · cases idx with
        | zero =>
          simp at hp
          subst hp
          exact Or.inl (Or.inr ⟨hsec, by simpa [xmmOffsetAt, xmmCount] using hmem⟩)
        | succ k =>
          simp at hp
          refine Or.inr ⟨k, p, hp, hsec, ?_⟩
          have hoff : xmmOffsetAt (p0 :: rest) (k + 1) = xmmWidth p0.cls + xmmOffsetAt rest k := by
            simp [xmmOffsetAt, xmmCount]
          rw [hoff, ← Nat.add_assoc] at hmem
          exact hmem

/-- **Main Theorem 1 (Exact GPR Secret Mask Soundness & Completeness)**:
    For every signature `ps` and hardware GPR `r ≤ 15`, bit `r` is set in `gmask`
    if and only if `r` is an ABI GPR assigned to some `#secret` parameter in `ps`. -/
theorem computeSecretArgMasks_gpr_iff (ps : List ParamSpec) (r : Nat) (hr : r ≤ REG_MAX) :
    bitIsSet (computeSecretArgMasks ps).1 r = true ↔
      ∃ idx p, ps[idx]? = some p ∧ p.isSecret = true ∧ r ∈ paramGprRegsAt ps idx := by
  unfold computeSecretArgMasks
  rw [computeSecretArgMasksAux_gpr_bit { gmask := 0, xmask := 0, gIdx := 0, xIdx := 0 } ps r hr]
  simp only [bitIsSet_zero, Bool.false_eq_true, false_or, Nat.zero_add]
  constructor
  · intro ⟨idx, p, hp, hsec, hmem⟩
    exact ⟨idx, p, hp, hsec, by unfold paramGprRegsAt; rw [hp]; exact hmem⟩
  · intro ⟨idx, p, hp, hsec, hmem⟩
    unfold paramGprRegsAt at hmem
    rw [hp] at hmem
    exact ⟨idx, p, hp, hsec, hmem⟩

/-- **Main Theorem 2 (Exact XMM Secret Mask Soundness & Completeness)**:
    For every signature `ps` and hardware XMM register `r ≤ 15`, bit `r` is set in `xmask`
    if and only if `r` is an ABI XMM register assigned to some `#secret` `f64` parameter in `ps`. -/
theorem computeSecretArgMasks_xmm_iff (ps : List ParamSpec) (r : Nat) (hr : r ≤ REG_MAX) :
    bitIsSet (computeSecretArgMasks ps).2 r = true ↔
      ∃ idx p, ps[idx]? = some p ∧ p.isSecret = true ∧ r ∈ paramXmmRegsAt ps idx := by
  unfold computeSecretArgMasks
  rw [computeSecretArgMasksAux_xmm_bit { gmask := 0, xmask := 0, gIdx := 0, xIdx := 0 } ps r hr]
  simp only [bitIsSet_zero, Bool.false_eq_true, false_or, Nat.zero_add]
  constructor
  · intro ⟨idx, p, hp, hsec, hmem⟩
    exact ⟨idx, p, hp, hsec, by unfold paramXmmRegsAt; rw [hp]; exact hmem⟩
  · intro ⟨idx, p, hp, hsec, hmem⟩
    unfold paramXmmRegsAt at hmem
    rw [hp] at hmem
    exact ⟨idx, p, hp, hsec, hmem⟩

/-- **Theorem (Zero False Negatives — GPR)**:
    Every `#secret` GPR/tagged parameter's SysV hardware register `r` has its bit set in `gmask`. -/
theorem gpr_secret_zero_false_negatives (ps : List ParamSpec) {idx r : Nat} {p : ParamSpec}
    (hp : ps[idx]? = some p) (hsec : p.isSecret = true) (hmem : r ∈ paramGprRegsAt ps idx) :
    bitIsSet (computeSecretArgMasks ps).1 r = true := by
  have hr : r ≤ REG_MAX := by
    unfold paramGprRegsAt at hmem
    rw [hp] at hmem
    have ⟨_, _, _, harg⟩ := (mem_paramGprRegsFrom_iff p (gprOffsetAt ps idx) r).mp hmem
    exact (raSysvGprArg_bounds harg).2
  exact (computeSecretArgMasks_gpr_iff ps r hr).mpr ⟨idx, p, hp, hsec, hmem⟩

/-- **Theorem (Zero False Positives — GPR)**:
    No public (`isSecret = false`) parameter's SysV hardware GPR `r` can ever be tainted in `gmask`. -/
theorem gpr_public_zero_false_positives (ps : List ParamSpec) {idx r : Nat} {p : ParamSpec}
    (hp : ps[idx]? = some p) (hpub : p.isSecret = false) (hmem : r ∈ paramGprRegsAt ps idx) :
    bitIsSet (computeSecretArgMasks ps).1 r = false := by
  have hr : r ≤ REG_MAX := by
    unfold paramGprRegsAt at hmem
    rw [hp] at hmem
    have ⟨_, _, _, harg⟩ := (mem_paramGprRegsFrom_iff p (gprOffsetAt ps idx) r).mp hmem
    exact (raSysvGprArg_bounds harg).2
  cases hb : bitIsSet (computeSecretArgMasks ps).1 r with
  | false => rfl
  | true =>
    have ⟨j, pj, hpj, hsecj, hmemj⟩ := (computeSecretArgMasks_gpr_iff ps r hr).mp hb
    by_cases heq : idx = j
    · subst heq
      rw [hp] at hpj
      injection hpj with hpeq
      subst hpeq
      rw [hpub] at hsecj
      contradiction
    · exact False.elim (paramGprRegsAt_disjoint ps heq hmem hmemj)

/-- **Theorem (Zero False Negatives — XMM)**:
    Every `#secret` `f64` parameter's SysV hardware XMM register `r` has its bit set in `xmask`. -/
theorem xmm_secret_zero_false_negatives (ps : List ParamSpec) {idx r : Nat} {p : ParamSpec}
    (hp : ps[idx]? = some p) (hsec : p.isSecret = true) (hmem : r ∈ paramXmmRegsAt ps idx) :
    bitIsSet (computeSecretArgMasks ps).2 r = true := by
  have hr : r ≤ REG_MAX := by
    unfold paramXmmRegsAt at hmem
    rw [hp] at hmem
    have ⟨_, _, _, harg⟩ := (mem_paramXmmRegsFrom_iff p (xmmOffsetAt ps idx) r).mp hmem
    exact (sysvXmmArg_bounds harg).2
  exact (computeSecretArgMasks_xmm_iff ps r hr).mpr ⟨idx, p, hp, hsec, hmem⟩

/-- **Theorem (Zero False Positives — XMM)**:
    No public (`isSecret = false`) `f64` parameter's SysV hardware XMM register `r` can ever be
    tainted in `xmask`. -/
theorem xmm_public_zero_false_positives (ps : List ParamSpec) {idx r : Nat} {p : ParamSpec}
    (hp : ps[idx]? = some p) (hpub : p.isSecret = false) (hmem : r ∈ paramXmmRegsAt ps idx) :
    bitIsSet (computeSecretArgMasks ps).2 r = false := by
  have hr : r ≤ REG_MAX := by
    unfold paramXmmRegsAt at hmem
    rw [hp] at hmem
    have ⟨_, _, _, harg⟩ := (mem_paramXmmRegsFrom_iff p (xmmOffsetAt ps idx) r).mp hmem
    exact (sysvXmmArg_bounds harg).2
  cases hb : bitIsSet (computeSecretArgMasks ps).2 r with
  | false => rfl
  | true =>
    have ⟨j, pj, hpj, hsecj, hmemj⟩ := (computeSecretArgMasks_xmm_iff ps r hr).mp hb
    by_cases heq : idx = j
    · subst heq
      rw [hp] at hpj
      injection hpj with hpeq
      subst hpeq
      rw [hpub] at hsecj
      contradiction
    · exact False.elim (paramXmmRegsAt_disjoint ps heq hmem hmemj)

/-- **Theorem (Non-Argument GPRs Never Tainted)**:
    Non-argument GPRs (`rax`, `rbx`, `rsp`, `rbp`, `r10..r15`) are NEVER tainted in `gmask`
    for any parameter signature `ps`. -/
theorem non_arg_gpr_never_tainted (ps : List ParamSpec) (r : Nat) (hnot : ¬ isSysvArgGpr r) :
    bitIsSet (computeSecretArgMasks ps).1 r = false := by
  by_cases hr : r ≤ REG_MAX
  · cases hb : bitIsSet (computeSecretArgMasks ps).1 r with
    | false => rfl
    | true =>
      have ⟨idx, p, hp, _, hmem⟩ := (computeSecretArgMasks_gpr_iff ps r hr).mp hb
      unfold paramGprRegsAt at hmem
      rw [hp] at hmem
      have ⟨_, _, _, harg⟩ := (mem_paramGprRegsFrom_iff p (gprOffsetAt ps idx) r).mp hmem
      exact False.elim (hnot (raSysvGprArg_isSysvArgGpr harg))
  · exact bitIsSet_gt_max (computeSecretArgMasks ps).1 r (Nat.lt_of_not_le hr)

/-- **Theorem (High XMM Registers `xmm8..xmm15` Never Tainted)**:
    Registers `r ≥ 8` are NEVER tainted in `xmask` for any parameter signature `ps`. -/
theorem high_xmm_never_tainted (ps : List ParamSpec) (r : Nat) (hge : SYSV_XMM_ARG_MAX ≤ r) :
    bitIsSet (computeSecretArgMasks ps).2 r = false := by
  by_cases hr : r ≤ REG_MAX
  · cases hb : bitIsSet (computeSecretArgMasks ps).2 r with
    | false => rfl
    | true =>
      have ⟨idx, p, hp, _, hmem⟩ := (computeSecretArgMasks_xmm_iff ps r hr).mp hb
      unfold paramXmmRegsAt at hmem
      rw [hp] at hmem
      have ⟨_, _, _, harg⟩ := (mem_paramXmmRegsFrom_iff p (xmmOffsetAt ps idx) r).mp hmem
      have hlt := (sysvXmmArg_bounds harg).1
      omega
  · exact bitIsSet_gt_max (computeSecretArgMasks ps).2 r (Nat.lt_of_not_le hr)

/-- **Theorem (All-Public Signature Produces Zero Masks)**:
    If every parameter in `ps` is public (`isSecret = false`), then `computeSecretArgMasks ps = (0, 0)`. -/
theorem computeSecretArgMasksAux_all_public (acc : MaskAcc) (ps : List ParamSpec)
    (hpub : ∀ p ∈ ps, p.isSecret = false) :
    (computeSecretArgMasksAux acc ps).gmask = acc.gmask ∧
    (computeSecretArgMasksAux acc ps).xmask = acc.xmask := by
  induction ps generalizing acc with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    have hp : p.isSecret = false := hpub p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.isSecret = false := fun q hq => hpub q (List.mem_cons_of_mem p hq)
    have hstep : (stepMaskAcc acc p).gmask = acc.gmask ∧ (stepMaskAcc acc p).xmask = acc.xmask := by
      cases hc : p.cls with
      | f64 =>
        cases harg : sysvXmmArg acc.xIdx <;> simp [stepMaskAcc, hc, hp, harg]
      | scalarGpr =>
        cases harg : raSysvGprArg acc.gIdx <;> simp [stepMaskAcc, hc, hp, harg]
      | taggedPair =>
        cases h0 : raSysvGprArg acc.gIdx <;> cases h1 : raSysvGprArg (acc.gIdx + 1) <;>
          simp [stepMaskAcc, hc, hp, h0, h1]
    have ⟨ihg, ihx⟩ := ih (stepMaskAcc acc p) hrest
    exact ⟨ihg.trans hstep.1, ihx.trans hstep.2⟩

theorem computeSecretArgMasks_all_public (ps : List ParamSpec)
    (hpub : ∀ p ∈ ps, p.isSecret = false) :
    computeSecretArgMasks ps = (0, 0) := by
  unfold computeSecretArgMasks
  have ⟨hg, hx⟩ := computeSecretArgMasksAux_all_public { gmask := 0, xmask := 0, gIdx := 0, xIdx := 0 } ps hpub
  exact Prod.ext hg hx

/-! ============================================================================
    PART 4: CLASS-INDEPENDENCE INVARIANCE THEOREMS
    ============================================================================ -/

/-- Helper: `computeSecretArgMasksAux` GPR state `(gmask, gIdx)` depends only on `(acc.gmask, acc.gIdx)`
    and is completely unaffected by `acc.xmask` or `acc.xIdx`. -/
theorem computeSecretArgMasksAux_gpr_indep_x (acc1 acc2 : MaskAcc) (ps : List ParamSpec)
    (hg : acc1.gmask = acc2.gmask) (hgi : acc1.gIdx = acc2.gIdx) :
    (computeSecretArgMasksAux acc1 ps).gmask = (computeSecretArgMasksAux acc2 ps).gmask ∧
    (computeSecretArgMasksAux acc1 ps).gIdx = (computeSecretArgMasksAux acc2 ps).gIdx := by
  induction ps generalizing acc1 acc2 with
  | nil => exact ⟨hg, hgi⟩
  | cons p rest ih =>
    simp only [computeSecretArgMasksAux]
    apply ih
    · cases hc : p.cls <;> simp [stepMaskAcc, hc, hg, hgi]
    · cases hc : p.cls <;> simp [stepMaskAcc, hc, hgi]

/-- Helper: `computeSecretArgMasksAux` XMM state `(xmask, xIdx)` depends only on `(acc.xmask, acc.xIdx)`
    and is completely unaffected by `acc.gmask` or `acc.gIdx`. -/
theorem computeSecretArgMasksAux_xmm_indep_g (acc1 acc2 : MaskAcc) (ps : List ParamSpec)
    (hx : acc1.xmask = acc2.xmask) (hxi : acc1.xIdx = acc2.xIdx) :
    (computeSecretArgMasksAux acc1 ps).xmask = (computeSecretArgMasksAux acc2 ps).xmask ∧
    (computeSecretArgMasksAux acc1 ps).xIdx = (computeSecretArgMasksAux acc2 ps).xIdx := by
  induction ps generalizing acc1 acc2 with
  | nil => exact ⟨hx, hxi⟩
  | cons p rest ih =>
    simp only [computeSecretArgMasksAux]
    apply ih
    · cases hc : p.cls <;> simp [stepMaskAcc, hc, hx, hxi]
    · cases hc : p.cls <;> simp [stepMaskAcc, hc, hxi]

/-- Helper: folding across `xs ++ ys` equals folding `xs` then `ys`. -/
theorem computeSecretArgMasksAux_append (acc : MaskAcc) (xs ys : List ParamSpec) :
    computeSecretArgMasksAux acc (xs ++ ys) =
      computeSecretArgMasksAux (computeSecretArgMasksAux acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p rest ih => exact ih (stepMaskAcc acc p)

/-- **Theorem (GPR Taint Invariance Under Arbitrary `f64` Parameter Insertion)**:
    Inserting any `f64` parameter (public or secret) at any position in a signature `xs ++ ys`
    leaves `gmask` completely invariant! -/
theorem gpr_mask_invariant_under_f64_insertion (xs ys : List ParamSpec) (sec : Bool) :
    (computeSecretArgMasks (xs ++ ⟨.f64, sec⟩ :: ys)).1 =
      (computeSecretArgMasks (xs ++ ys)).1 := by
  unfold computeSecretArgMasks
  simp only [computeSecretArgMasksAux_append, computeSecretArgMasksAux]
  let acc := computeSecretArgMasksAux { gmask := 0, xmask := 0, gIdx := 0, xIdx := 0 } xs
  have hstep : (stepMaskAcc acc ⟨.f64, sec⟩).gmask = acc.gmask ∧
               (stepMaskAcc acc ⟨.f64, sec⟩).gIdx = acc.gIdx := by
    simp [stepMaskAcc]
  exact (computeSecretArgMasksAux_gpr_indep_x (stepMaskAcc acc ⟨.f64, sec⟩) acc ys hstep.1 hstep.2).1

/-- **Theorem (XMM Taint Invariance Under Arbitrary GPR/Tagged Parameter Insertion)**:
    Inserting any `scalarGpr` or `taggedPair` parameter (public or secret) at any position
    in a signature `xs ++ ys` leaves `xmask` completely invariant! -/
theorem xmm_mask_invariant_under_gpr_insertion (xs ys : List ParamSpec) (p : ParamSpec)
    (hnotf : p.cls ≠ .f64) :
    (computeSecretArgMasks (xs ++ p :: ys)).2 =
      (computeSecretArgMasks (xs ++ ys)).2 := by
  unfold computeSecretArgMasks
  simp only [computeSecretArgMasksAux_append, computeSecretArgMasksAux]
  let acc := computeSecretArgMasksAux { gmask := 0, xmask := 0, gIdx := 0, xIdx := 0 } xs
  have hstep : (stepMaskAcc acc p).xmask = acc.xmask ∧
               (stepMaskAcc acc p).xIdx = acc.xIdx := by
    cases hc : p.cls with
    | f64 => exact False.elim (hnotf hc)
    | scalarGpr => simp [stepMaskAcc, hc]
    | taggedPair => simp [stepMaskAcc, hc]
  exact (computeSecretArgMasksAux_xmm_indep_g (stepMaskAcc acc p) acc ys hstep.1 hstep.2).1

/-! ============================================================================
    PART 5: FRONTEND-BACKEND ABI AGREEMENT WITH `lower_abi.zed`
    ============================================================================ -/

/-- Incoming Low-ZIR `IR[#param]` descriptor after lowering `S1Type` parameters
    (a `taggedPair` lowers to 2 scalar GPR `IR[#param]` entries). -/
inductive IrParamKind where
  | irGpr
  | irF64
  deriving DecidableEq, Repr

/-- Tagged Low-ZIR parameter with taint flag carried from Stage-1. -/
structure IrParam where
  kind : IrParamKind
  isSecret : Bool
  deriving DecidableEq, Repr

/-- Expands one `ParamSpec` into its Low-ZIR `IR[#param]` entries. -/
def expandParamToIr (p : ParamSpec) : List IrParam :=
  match p.cls with
  | .f64 => [⟨.irF64, p.isSecret⟩]
  | .scalarGpr => [⟨.irGpr, p.isSecret⟩]
  | .taggedPair => [⟨.irGpr, p.isSecret⟩, ⟨.irGpr, p.isSecret⟩]

/-- Expands a full parameter signature into Low-ZIR `IR[#param]` entries. -/
def expandSigToIr : List ParamSpec → List IrParam
  | [] => []
  | p :: rest => expandParamToIr p ++ expandSigToIr rest

/-- Incoming hardware register source assigned by `lower_abi.zed:emit_prologue_lean` (lines 69-98),
    tracking `(gIdx, xIdx)` separately. Returns `(secretGprs, secretXmms)` collected from incoming
    register-passed `#secret` `IR[#param]` entries. -/
def lowerPrologueSecretRegsAux (gIdx xIdx : Nat) : List IrParam → List Nat × List Nat
  | [] => ([], [])
  | ip :: rest =>
    match ip.kind with
    | .irF64 =>
      let (gs, xs) := lowerPrologueSecretRegsAux gIdx (xIdx + 1) rest
      match sysvXmmArg xIdx with
      | some xr => if ip.isSecret then (gs, xr :: xs) else (gs, xs)
      | none => (gs, xs)
    | .irGpr =>
      let (gs, xs) := lowerPrologueSecretRegsAux (gIdx + 1) xIdx rest
      match raSysvGprArg gIdx with
      | some gr => if ip.isSecret then (gr :: gs, xs) else (gs, xs)
      | none => (gs, xs)

/-- Backend prologue secret register lists for a Stage-1 signature `ps`. -/
def lowerPrologueSecretRegs (ps : List ParamSpec) : List Nat × List Nat :=
  lowerPrologueSecretRegsAux 0 0 (expandSigToIr ps)

/-- Helper relating `computeSecretArgMasksAux` and `lowerPrologueSecretRegsAux` on any suffix. -/
theorem frontend_backend_abi_agree_aux (acc : MaskAcc) (ps : List ParamSpec)
    (r : Nat) (hr : r ≤ REG_MAX) :
    (bitIsSet (computeSecretArgMasksAux acc ps).gmask r = true ↔
      bitIsSet acc.gmask r = true ∨ r ∈ (lowerPrologueSecretRegsAux acc.gIdx acc.xIdx (expandSigToIr ps)).1) ∧
    (bitIsSet (computeSecretArgMasksAux acc ps).xmask r = true ↔
      bitIsSet acc.xmask r = true ∨ r ∈ (lowerPrologueSecretRegsAux acc.gIdx acc.xIdx (expandSigToIr ps)).2) := by
  induction ps generalizing acc with
  | nil =>
    simp [computeSecretArgMasksAux, expandSigToIr, lowerPrologueSecretRegsAux]
  | cons p rest ih =>
    simp only [computeSecretArgMasksAux, expandSigToIr]
    have ⟨ihg, ihx⟩ := ih (stepMaskAcc acc p)
    cases hc : p.cls with
    | f64 =>
      simp only [expandParamToIr, hc, List.singleton_append, lowerPrologueSecretRegsAux]
      have hidx : (stepMaskAcc acc p).gIdx = acc.gIdx ∧ (stepMaskAcc acc p).xIdx = acc.xIdx + 1 := by
        simp [stepMaskAcc, hc]
      rw [hidx.1, hidx.2] at ihg ihx
      constructor
      · rw [ihg, stepMaskAcc_gpr_bit acc p r hr]
        simp only [paramGprRegsFrom, hc, List.not_mem_nil, and_false, or_false]
        cases harg : sysvXmmArg acc.xIdx <;> cases hsec : p.isSecret <;> simp
      · rw [ihx, stepMaskAcc_xmm_bit acc p r hr]
        simp only [paramXmmRegsFrom, hc]
        cases harg : sysvXmmArg acc.xIdx with
        | none => simp
        | some xr =>
          cases hsec : p.isSecret with
          | false => simp
          | true =>
            simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false, true_and]
            exact ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3),
                   fun h => by rcases h with h1 | (h2 | h3); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩
    | scalarGpr =>
      simp only [expandParamToIr, hc, List.singleton_append, lowerPrologueSecretRegsAux]
      have hidx : (stepMaskAcc acc p).gIdx = acc.gIdx + 1 ∧ (stepMaskAcc acc p).xIdx = acc.xIdx := by
        simp [stepMaskAcc, hc]
      rw [hidx.1, hidx.2] at ihg ihx
      constructor
      · rw [ihg, stepMaskAcc_gpr_bit acc p r hr]
        simp only [paramGprRegsFrom, hc]
        cases harg : raSysvGprArg acc.gIdx with
        | none => simp
        | some gr =>
          cases hsec : p.isSecret with
          | false => simp
          | true =>
            simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false, true_and]
            exact ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3),
                   fun h => by rcases h with h1 | (h2 | h3); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩
      · rw [ihx, stepMaskAcc_xmm_bit acc p r hr]
        simp only [paramXmmRegsFrom, hc, List.not_mem_nil, and_false, or_false]
        cases harg : raSysvGprArg acc.gIdx <;> cases hsec : p.isSecret <;> simp
    | taggedPair =>
      simp only [expandParamToIr, hc, List.cons_append, List.nil_append, lowerPrologueSecretRegsAux]
      have hidx : (stepMaskAcc acc p).gIdx = acc.gIdx + 2 ∧ (stepMaskAcc acc p).xIdx = acc.xIdx := by
        simp [stepMaskAcc, hc]
      rw [hidx.1, hidx.2] at ihg ihx
      have h2 : acc.gIdx + 1 + 1 = acc.gIdx + 2 := by omega
      rw [h2]
      constructor
      · rw [ihg, stepMaskAcc_gpr_bit acc p r hr]
        simp only [paramGprRegsFrom, hc]
        cases h0 : raSysvGprArg acc.gIdx <;> cases h1 : raSysvGprArg (acc.gIdx + 1) <;>
          cases hsec : p.isSecret <;> simp [or_assoc]
      · rw [ihx, stepMaskAcc_xmm_bit acc p r hr]
        simp only [paramXmmRegsFrom, hc, List.not_mem_nil, and_false, or_false]
        cases h0 : raSysvGprArg acc.gIdx <;> cases h1 : raSysvGprArg (acc.gIdx + 1) <;>
          cases hsec : p.isSecret <;> simp

/-- **Main Theorem 3 (Frontend-Backend SysV ABI Agreement)**:
    The `(gmask, xmask)` computed by `check_ext.zed:compute_secret_arg_masks` sets bit `r`
    if and only if `lower_abi.zed:emit_prologue_lean` reads `#secret` parameter data from
    hardware register `r`! -/
theorem frontend_backend_abi_agree (ps : List ParamSpec) (r : Nat) (hr : r ≤ REG_MAX) :
    (bitIsSet (computeSecretArgMasks ps).1 r = true ↔ r ∈ (lowerPrologueSecretRegs ps).1) ∧
    (bitIsSet (computeSecretArgMasks ps).2 r = true ↔ r ∈ (lowerPrologueSecretRegs ps).2) := by
  unfold computeSecretArgMasks lowerPrologueSecretRegs
  have ⟨hg, hx⟩ :=
    frontend_backend_abi_agree_aux { gmask := 0, xmask := 0, gIdx := 0, xIdx := 0 } ps r hr
  simp only [bitIsSet_zero, Bool.false_eq_true, false_or] at hg hx
  exact ⟨hg, hx⟩

/-! ============================================================================
    PART 6: ABSTRACT `@cryptosafe` MACHINE-CODE CT VERIFIER SOUNDNESS
    ============================================================================ -/

/-- Entry taint state constructed by `mop_verify_types.zed:mk_init_verify_st`. -/
structure CtVerifyEntry where
  gprSec : Nat
  xmmSec : Nat
  deriving DecidableEq, Repr

/-- Constructs `CtVerifyEntry` from `computeSecretArgMasks ps`. -/
def mkCtVerifyEntry (ps : List ParamSpec) : CtVerifyEntry :=
  let (gm, xm) := computeSecretArgMasks ps
  { gprSec := gm, xmmSec := xm }

/-- Constant-time check for a conditional branch depending on GPR `r` (e.g. `cmp r, imm; jcc`).
    Mirrors `mop_verify_ct.zed` rejecting `flags_sec = true` when `bit_is_set(gpr_sec, r)`. -/
def ctCheckGprBranch (st : CtVerifyEntry) (r : Nat) : Bool :=
  !bitIsSet st.gprSec r

/-- Constant-time check for a memory address using base/index GPR `r`.
    Mirrors `mop_verify_ct.zed:37` (`bad_addr = bit_is_set(st.gpr_sec, m.src1)`). -/
def ctCheckGprMemAddr (st : CtVerifyEntry) (r : Nat) : Bool :=
  !bitIsSet st.gprSec r

/-- Constant-time check for a floating-point comparison branch on XMM `x` (`ucomisd xmm, ...; jcc`).
    Mirrors `mop_verify_ct.zed` propagating `bit_is_set(xmm_sec, x)` into `flags_sec`. -/
def ctCheckXmmBranch (st : CtVerifyEntry) (x : Nat) : Bool :=
  !bitIsSet st.xmmSec x

/-- Taint transfer for `movq gpr_dst, xmm_src` (`MOP_FLAG[#xmm_to_gpr]` in `mop_verify_ct.zed:109`). -/
def ctStepMovqXmmToGpr (st : CtVerifyEntry) (dstGpr srcXmm : Nat) : CtVerifyEntry :=
  if bitIsSet st.xmmSec srcXmm then
    { st with gprSec := bitSet st.gprSec dstGpr }
  else
    st

/-- **Theorem (CT Verifier Rejects Every Secret GPR Branch — Zero False Negatives)**: -/
theorem ct_rejects_secret_gpr_branch (ps : List ParamSpec) {idx r : Nat} {p : ParamSpec}
    (hp : ps[idx]? = some p) (hsec : p.isSecret = true) (hmem : r ∈ paramGprRegsAt ps idx) :
    ctCheckGprBranch (mkCtVerifyEntry ps) r = false := by
  unfold ctCheckGprBranch mkCtVerifyEntry
  have hbit := gpr_secret_zero_false_negatives ps hp hsec hmem
  simp [hbit]

/-- **Theorem (CT Verifier Rejects Every Secret GPR Memory Address — Zero False Negatives)**: -/
theorem ct_rejects_secret_gpr_mem_addr (ps : List ParamSpec) {idx r : Nat} {p : ParamSpec}
    (hp : ps[idx]? = some p) (hsec : p.isSecret = true) (hmem : r ∈ paramGprRegsAt ps idx) :
    ctCheckGprMemAddr (mkCtVerifyEntry ps) r = false := by
  unfold ctCheckGprMemAddr mkCtVerifyEntry
  have hbit := gpr_secret_zero_false_negatives ps hp hsec hmem
  simp [hbit]

/-- **Theorem (CT Verifier Accepts Every Public GPR Branch — Zero False Positives)**: -/
theorem ct_accepts_public_gpr_branch (ps : List ParamSpec) {idx r : Nat} {p : ParamSpec}
    (hp : ps[idx]? = some p) (hpub : p.isSecret = false) (hmem : r ∈ paramGprRegsAt ps idx) :
    ctCheckGprBranch (mkCtVerifyEntry ps) r = true := by
  unfold ctCheckGprBranch mkCtVerifyEntry
  have hbit := gpr_public_zero_false_positives ps hp hpub hmem
  simp [hbit]

/-- **Theorem (CT Verifier Rejects Every Secret XMM Branch — Zero False Negatives)**: -/
theorem ct_rejects_secret_xmm_branch (ps : List ParamSpec) {idx x : Nat} {p : ParamSpec}
    (hp : ps[idx]? = some p) (hsec : p.isSecret = true) (hmem : x ∈ paramXmmRegsAt ps idx) :
    ctCheckXmmBranch (mkCtVerifyEntry ps) x = false := by
  unfold ctCheckXmmBranch mkCtVerifyEntry
  have hbit := xmm_secret_zero_false_negatives ps hp hsec hmem
  simp [hbit]

/-- **Theorem (CT Verifier Rejects Secret XMM -> GPR Transfer Followed by Branch)**:
    Models `movq r8, xmm_src; cmp r8, 3; jg exit` (test `mode == 2` in
    `audit_l8_l9_mop_verify_f64_xmm_16b_rtg_tests.zed`). -/
theorem ct_rejects_secret_xmm_to_gpr_branch (ps : List ParamSpec) {idx x dstGpr : Nat} {p : ParamSpec}
    (hp : ps[idx]? = some p) (hsec : p.isSecret = true) (hmem : x ∈ paramXmmRegsAt ps idx)
    (hdst : dstGpr ≤ REG_MAX) :
    ctCheckGprBranch (ctStepMovqXmmToGpr (mkCtVerifyEntry ps) dstGpr x) dstGpr = false := by
  unfold ctCheckGprBranch ctStepMovqXmmToGpr mkCtVerifyEntry
  have hbit := xmm_secret_zero_false_negatives ps hp hsec hmem
  simp only [hbit, ite_true]
  rw [bitIsSet_bitSet_self _ dstGpr hdst]
  rfl

/-- **Theorem (CT Verifier Accepts Every Public XMM Branch — Zero False Positives)**: -/
theorem ct_accepts_public_xmm_branch (ps : List ParamSpec) {idx x : Nat} {p : ParamSpec}
    (hp : ps[idx]? = some p) (hpub : p.isSecret = false) (hmem : x ∈ paramXmmRegsAt ps idx) :
    ctCheckXmmBranch (mkCtVerifyEntry ps) x = true := by
  unfold ctCheckXmmBranch mkCtVerifyEntry
  have hbit := xmm_public_zero_false_positives ps hp hpub hmem
  simp [hbit]

/-! ============================================================================
    PART 7: CONCRETE SIGNATURES & BUGGY PRE-L8 UNIFIED COUNTER REFUTATION
    ============================================================================ -/

/-- Exact mixed signature `f(x: f64, k: secret int, p: public int)` from CLAUDE_AUDIT L8. -/
def sigF64SecIntPubInt : List ParamSpec :=
  [⟨.f64, false⟩, ⟨.scalarGpr, true⟩, ⟨.scalarGpr, false⟩]

/-- Exact mixed signature `g(a: public int, s: secret f64, b: public int)` from CLAUDE_AUDIT L8. -/
def sigIntSecF64Int : List ParamSpec :=
  [⟨.scalarGpr, false⟩, ⟨.f64, true⟩, ⟨.scalarGpr, false⟩]

/-- Exact 4-param mixed signature `h(a: f64, s: secret f64, k: secret int, p: public int)` from RTG test. -/
def sigF64SecF64SecIntPubInt : List ParamSpec :=
  [⟨.f64, false⟩, ⟨.f64, true⟩, ⟨.scalarGpr, true⟩, ⟨.scalarGpr, false⟩]

/-- Exact tagged-union signature `tg(u: int | #none, k: secret int)` from RTG test. -/
def sigTaggedSecInt : List ParamSpec :=
  [⟨.taggedPair, false⟩, ⟨.scalarGpr, true⟩]

/-- Boundary signature: 5 public scalar GPRs followed by a `#secret` tagged pair (`r9` + stack). -/
def sigTaggedSecretBoundary : List ParamSpec :=
  [⟨.scalarGpr, false⟩, ⟨.scalarGpr, false⟩, ⟨.scalarGpr, false⟩,
   ⟨.scalarGpr, false⟩, ⟨.scalarGpr, false⟩, ⟨.taggedPair, true⟩]

/-- Overflow signature `ov`: 8 public `f64`s followed by a 9th `#secret` `f64` (stack-passed). -/
def sigXmmOverflow : List ParamSpec :=
  [⟨.f64, false⟩, ⟨.f64, false⟩, ⟨.f64, false⟩, ⟨.f64, false⟩,
   ⟨.f64, false⟩, ⟨.f64, false⟩, ⟨.f64, false⟩, ⟨.f64, false⟩, ⟨.f64, true⟩]

/-- Overflow signature: 6 public `int`s followed by a 7th `#secret` `int` (stack-passed). -/
def sigGprOverflow : List ParamSpec :=
  [⟨.scalarGpr, false⟩, ⟨.scalarGpr, false⟩, ⟨.scalarGpr, false⟩,
   ⟨.scalarGpr, false⟩, ⟨.scalarGpr, false⟩, ⟨.scalarGpr, false⟩, ⟨.scalarGpr, true⟩]

/-- **Concrete Theorem 1 (`(f64, secret int, public int)` exact mask `(128, 0)`)**:
    `x: f64 -> xmm0`, `k: secret int -> rdi (bit 7 = 128)`, `p: public int -> rsi (bit 6 = 64)`. -/
theorem concrete_f64_secInt_pubInt_exact :
    computeSecretArgMasks sigF64SecIntPubInt = (128, 0) ∧
    paramXmmRegsAt sigF64SecIntPubInt 0 = [0] ∧
    paramGprRegsAt sigF64SecIntPubInt 1 = [REG_RDI] ∧
    paramGprRegsAt sigF64SecIntPubInt 2 = [REG_RSI] ∧
    bitIsSet (computeSecretArgMasks sigF64SecIntPubInt).1 REG_RDI = true ∧
    bitIsSet (computeSecretArgMasks sigF64SecIntPubInt).1 REG_RSI = false ∧
    ctCheckGprBranch (mkCtVerifyEntry sigF64SecIntPubInt) REG_RDI = false ∧
    ctCheckGprBranch (mkCtVerifyEntry sigF64SecIntPubInt) REG_RSI = true := by
  decide

/-- **Concrete Theorem 2 (`(f64, secret int, public int)` zero false positives across ALL 32 regs)**: -/
theorem concrete_f64_secInt_pubInt_all_bits (r : Nat) (hr : r ≤ REG_MAX) :
    (bitIsSet (computeSecretArgMasks sigF64SecIntPubInt).1 r = true ↔ r = REG_RDI) ∧
    bitIsSet (computeSecretArgMasks sigF64SecIntPubInt).2 r = false := by
  have hmask : computeSecretArgMasks sigF64SecIntPubInt = (128, 0) := by decide
  rw [hmask]
  constructor
  · have h128 : (128 : Nat) = bitSet 0 REG_RDI := by decide
    rw [h128, bitIsSet_bitSet_iff 0 REG_RDI r hr, bitIsSet_zero]
    simp [eq_comm]
  · exact bitIsSet_zero r

/-- **Concrete Theorem 3 (`(int, secret f64, int)` exact mask `(0, 1)`)**:
    `a: int -> rdi`, `s: secret f64 -> xmm0 (bit 0 = 1)`, `b: int -> rsi`. -/
theorem concrete_int_secF64_int_exact :
    computeSecretArgMasks sigIntSecF64Int = (0, 1) ∧
    paramGprRegsAt sigIntSecF64Int 0 = [REG_RDI] ∧
    paramXmmRegsAt sigIntSecF64Int 1 = [0] ∧
    paramGprRegsAt sigIntSecF64Int 2 = [REG_RSI] ∧
    bitIsSet (computeSecretArgMasks sigIntSecF64Int).2 0 = true ∧
    bitIsSet (computeSecretArgMasks sigIntSecF64Int).1 REG_RDI = false ∧
    bitIsSet (computeSecretArgMasks sigIntSecF64Int).1 REG_RSI = false ∧
    ctCheckXmmBranch (mkCtVerifyEntry sigIntSecF64Int) 0 = false ∧
    ctCheckGprBranch (ctStepMovqXmmToGpr (mkCtVerifyEntry sigIntSecF64Int) REG_R8 0) REG_R8 = false ∧
    ctCheckGprBranch (mkCtVerifyEntry sigIntSecF64Int) REG_RDI = true ∧
    ctCheckGprBranch (mkCtVerifyEntry sigIntSecF64Int) REG_RSI = true := by
  decide

/-- **Concrete Theorem 4 (`(int, secret f64, int)` zero false positives across ALL 32 regs)**: -/
theorem concrete_int_secF64_int_all_bits (r : Nat) (hr : r ≤ REG_MAX) :
    bitIsSet (computeSecretArgMasks sigIntSecF64Int).1 r = false ∧
    (bitIsSet (computeSecretArgMasks sigIntSecF64Int).2 r = true ↔ r = 0) := by
  have hmask : computeSecretArgMasks sigIntSecF64Int = (0, 1) := by decide
  rw [hmask]
  constructor
  · exact bitIsSet_zero r
  · have h1 : (1 : Nat) = bitSet 0 0 := by decide
    rw [h1, bitIsSet_bitSet_iff 0 0 r hr, bitIsSet_zero]
    simp [eq_comm]

/-- **Concrete Theorem 5 (`h(a: f64, s: secret f64, k: secret int, p: public int)` -> `(128, 2)`)**: -/
theorem concrete_h_dual_secret_exact :
    computeSecretArgMasks sigF64SecF64SecIntPubInt = (128, 2) ∧
    bitIsSet (computeSecretArgMasks sigF64SecF64SecIntPubInt).1 REG_RDI = true ∧
    bitIsSet (computeSecretArgMasks sigF64SecF64SecIntPubInt).1 REG_RSI = false ∧
    bitIsSet (computeSecretArgMasks sigF64SecF64SecIntPubInt).2 0 = false ∧
    bitIsSet (computeSecretArgMasks sigF64SecF64SecIntPubInt).2 1 = true := by
  decide

/-- **Concrete Theorem 6 (Tagged Union `tg(u: int | #none, k: secret int)` -> `(4, 0)`, `rdx`)**: -/
theorem concrete_tagged_secInt_exact :
    computeSecretArgMasks sigTaggedSecInt = (4, 0) ∧
    paramGprRegsAt sigTaggedSecInt 0 = [REG_RDI, REG_RSI] ∧
    paramGprRegsAt sigTaggedSecInt 1 = [REG_RDX] ∧
    bitIsSet (computeSecretArgMasks sigTaggedSecInt).1 REG_RDX = true ∧
    bitIsSet (computeSecretArgMasks sigTaggedSecInt).1 REG_RDI = false ∧
    bitIsSet (computeSecretArgMasks sigTaggedSecInt).1 REG_RSI = false := by
  decide

/-- **Concrete Theorem 7 (Tagged Pair Boundary at `gIdx = 5` -> only `r9` bit 9 = 512 tainted)**: -/
theorem concrete_tagged_boundary_exact :
    computeSecretArgMasks sigTaggedSecretBoundary = (512, 0) ∧
    paramGprRegsAt sigTaggedSecretBoundary 5 = [REG_R9] ∧
    bitIsSet (computeSecretArgMasks sigTaggedSecretBoundary).1 REG_R9 = true := by
  decide

/-- **Concrete Theorem 8 (ABI Register Overflow Boundaries: 9th `f64` and 7th `int` -> `(0, 0)`)**: -/
theorem concrete_abi_overflow_boundaries :
    computeSecretArgMasks sigXmmOverflow = (0, 0) ∧
    computeSecretArgMasks sigGprOverflow = (0, 0) := by
  decide

/-- Model of the **buggy pre-L8 unified-index counter** that mapped parameter `i` directly via
    `raSysvGprArg i` without separating GPR and XMM counters and without populating `xmask`. -/
def computeSecretArgMasksBuggyAux (idx gmask : Nat) : List ParamSpec → Nat × Nat
  | [] => (gmask, 0)
  | p :: rest =>
    let gmask' :=
      match raSysvGprArg idx with
      | some gr => if p.isSecret then bitSet gmask gr else gmask
      | none => gmask
    computeSecretArgMasksBuggyAux (idx + 1) gmask' rest

def computeSecretArgMasksBuggy (ps : List ParamSpec) : Nat × Nat :=
  computeSecretArgMasksBuggyAux 0 0 ps

/-- **Refutation Theorem 1 (Pre-L8 Bug on `(f64, secret int, public int)`)**:
    Proves the buggy unified-index implementation produces `(64, 0)`, causing BOTH:
    - a **false negative** on secret `k` in `rdi` (`bitIsSet 64 REG_RDI = false`), and
    - a **false positive** on public `p` in `rsi` (`bitIsSet 64 REG_RSI = true`). -/
theorem buggy_pre_l8_fails_on_f64_secInt_pubInt :
    computeSecretArgMasksBuggy sigF64SecIntPubInt = (64, 0) ∧
    bitIsSet (computeSecretArgMasksBuggy sigF64SecIntPubInt).1 REG_RDI = false ∧
    bitIsSet (computeSecretArgMasksBuggy sigF64SecIntPubInt).1 REG_RSI = true ∧
    computeSecretArgMasksBuggy sigF64SecIntPubInt ≠ computeSecretArgMasks sigF64SecIntPubInt := by
  decide

/-- **Refutation Theorem 2 (Pre-L8 Bug on `(int, secret f64, int)`)**:
    Proves the buggy unified-index implementation produces `(64, 0)`, causing BOTH:
    - a **false negative** on secret `s` in `xmm0` (`bitIsSet 0 0 = false`), and
    - a **false positive** on public `b` in `rsi` (`bitIsSet 64 REG_RSI = true`). -/
theorem buggy_pre_l8_fails_on_int_secF64_int :
    computeSecretArgMasksBuggy sigIntSecF64Int = (64, 0) ∧
    bitIsSet (computeSecretArgMasksBuggy sigIntSecF64Int).2 0 = false ∧
    bitIsSet (computeSecretArgMasksBuggy sigIntSecF64Int).1 REG_RSI = true ∧
    computeSecretArgMasksBuggy sigIntSecF64Int ≠ computeSecretArgMasks sigIntSecF64Int := by
  decide

/-! ============================================================================
    PART 8: MASTER END-TO-END CLAUDE_AUDIT L8 SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Master Theorem (`x64_l8_sysv_abi_separate_gpr_xmm_secret_sound`)**:
    Collects the complete soundness guarantees for CLAUDE_AUDIT L8:
    1. Exact GPR secret bitmask iff-characterization (zero false negatives, zero false positives).
    2. Exact XMM secret bitmask iff-characterization (zero false negatives, zero false positives).
    3. Frontend-backend agreement between `check_ext.zed:compute_secret_arg_masks` and
       `lower_abi.zed:emit_prologue_lean`.
    4. Exact verification of mixed `(f64, secret int, public int)` -> `(128, 0)` and
       `(int, secret f64, int)` -> `(0, 1)`.
    5. Class-independence: `f64` insertion preserves `gmask`; GPR/tagged insertion preserves `xmask`. -/
theorem x64_l8_sysv_abi_separate_gpr_xmm_secret_sound :
    (∀ ps r, r ≤ REG_MAX →
      (bitIsSet (computeSecretArgMasks ps).1 r = true ↔
        ∃ idx p, ps[idx]? = some p ∧ p.isSecret = true ∧ r ∈ paramGprRegsAt ps idx)) ∧
    (∀ ps r, r ≤ REG_MAX →
      (bitIsSet (computeSecretArgMasks ps).2 r = true ↔
        ∃ idx p, ps[idx]? = some p ∧ p.isSecret = true ∧ r ∈ paramXmmRegsAt ps idx)) ∧
    (∀ ps r, r ≤ REG_MAX →
      (bitIsSet (computeSecretArgMasks ps).1 r = true ↔ r ∈ (lowerPrologueSecretRegs ps).1) ∧
      (bitIsSet (computeSecretArgMasks ps).2 r = true ↔ r ∈ (lowerPrologueSecretRegs ps).2)) ∧
    (computeSecretArgMasks sigF64SecIntPubInt = (128, 0) ∧
     computeSecretArgMasks sigIntSecF64Int = (0, 1)) ∧
    (∀ xs ys sec,
      (computeSecretArgMasks (xs ++ ⟨.f64, sec⟩ :: ys)).1 = (computeSecretArgMasks (xs ++ ys)).1) ∧
    (∀ xs ys p, p.cls ≠ .f64 →
      (computeSecretArgMasks (xs ++ p :: ys)).2 = (computeSecretArgMasks (xs ++ ys)).2) := by
  exact ⟨
    computeSecretArgMasks_gpr_iff,
    computeSecretArgMasks_xmm_iff,
    frontend_backend_abi_agree,
    ⟨concrete_f64_secInt_pubInt_exact.1, concrete_int_secF64_int_exact.1⟩,
    gpr_mask_invariant_under_f64_insertion,
    xmm_mask_invariant_under_gpr_insertion
  ⟩

end ZedVerify.X64L8SysVAbiSeparateGprXmmSecretSound
