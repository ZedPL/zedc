/-
  Zero-Trust Lean 4.36.0 Formal Verification (Wave 95 — w95_lean_11_secret_struct_eq)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CryptoSecretStructEqConstTimeSound.lean

  Formalizes `@cryptosafe` constant-time structural equality over records, tuples,
  and arrays, proving functional correctness, zero secret-dependent control flow,
  zero early exit, and exact shape-only trace determinism:

    Part 1 — Constant-Time Scalar Primitives (`UInt64`, `Bool`) & Bitwise Algebraic Soundness
      - Branchless XOR difference (`ctDiffWord`, `ctDiffBool`), OR accumulator (`ctCombineDiff`),
        and branchless zero-test bit (`ctIsZeroBit`)
      - Algebraic soundness (`ctDiffWord_eq_zero_iff`, `ctCombineDiff_eq_zero_iff`,
        `ctIsZeroBit_eq_one_iff`, `ctIsZeroBit_eq_zero_iff`, `ctDiffBool_eq_zero_iff`)

    Part 2 — Security Lattice, Compound Shapes (`Shape`), Values (`Val`),
             Well-Shapedness (`HasShape`), and Low-Equivalence (`LowEq`)
      - Arbitrarily nested records (named fields), tuples, and fixed-length arrays
      - Public structural shape vs. per-leaf `.pub`/`.sec` confidentiality labels

    Part 3 — Microarchitectural Trace Model & Constant-Time Structural Equality (`ctStructEq`)
      - Explicit observable trace (`TraceEvent`) tracking leaf comparisons, container entry,
        deterministic index loads, diff accumulation, early exits, and secret branches
      - Purely static `shapeTrace : List Nat → Shape → Trace` depending ONLY on public `Shape`
      - Branchless `ctDiffEval`, `ctStructEq`, and `ctStructEqBit` traversing every field,
        tuple slot, and array element unconditionally

    Part 4 — End-to-End Correctness, Constant-Time Non-Interference & Zero Early-Exit Proofs
      - Exact functional correctness (`ctDiffEval_eq_zero_iff`, `ctStructEq_eq_true_iff`,
        `ctStructEqBit_eq_one_iff`, `ctStructEqBit_eq_zero_iff`)
      - Shape-only trace determinism (`ctDiffEval_trace_eq_shapeTrace`,
        `ctStructEq_trace_eq_shapeTrace`)
      - Constant-time non-interference (`ctStructEq_trace_noninterference`,
        `ctStructEq_lowEq_trace_eq`, `ctStructEq_timing_eq`)
      - Zero early exit and zero secret-dependent branching (`ctStructEq_no_early_exit`,
        `ctStructEq_no_secret_branch`, `ctStructEq_constant_time`)
      - Full-tree leaf visit completeness (`ctStructEq_visits_all_leaves`)

    Part 5 — `@cryptosafe` Straight-Line IR Lowering & Secret-Length Array Rejection Gate
      - Straight-line IR (`EqIrInst`), lowering (`lowerShapeToEqIr`), and static gate
        (`verifyCryptoSafeEqIr`) proved to accept all lowered shapes with zero branch/exit ops
      - `TaintedShape` & `checkShapeCryptoSafe` rejecting secret-tainted array lengths fail-closed

    Part 6 — Fail-Closed Negative Controls (Concrete Counterexamples)
      - 6 concrete counterexample proofs showing that short-circuiting array/record/tuple
        equality, branching scalar equality, secret-length arrays, and non-straight-line IR
        all violate constant-time non-interference, zero-early-exit, or the static gate

    Part 7 — Executable `rfl` / `decide` Witnesses

  Pure Lean 4 core + `Init` (zero external imports, zero `sorry`, zero `admit`,
  zero custom axioms, zero `native_decide`, zero `partial`, zero `unsafe`,
  zero `opaque`, zero `implemented_by`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CryptoSecretStructEqConstTimeSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/CryptoSecretStructEqConstTimeSound.lean
-/

namespace ZedVerify.CryptoSecretStructEqConstTimeSound

/-! ============================================================================
    Part 1: Constant-Time Scalar Primitives & Bitwise Algebraic Soundness
    ============================================================================ -/

/-- Constant-time 64-bit word difference: `0` iff `a = b`, nonzero otherwise. -/
def ctDiffWord (a b : UInt64) : UInt64 := a ^^^ b

/-- Constant-time branchless difference accumulator: `0` iff both inputs are `0`. -/
def ctCombineDiff (d1 d2 : UInt64) : UInt64 := d1 ||| d2

/-- Canonical 64-bit word encoding of a Boolean (`false ↦ 0`, `true ↦ 1`). -/
def ctBoolWord (b : Bool) : UInt64 := if b then 1 else 0

/-- Constant-time Boolean difference via canonical word XOR. -/
def ctDiffBool (a b : Bool) : UInt64 := ctBoolWord a ^^^ ctBoolWord b

/-- Branchless constant-time zero test on a 64-bit word:
    returns `1` iff `d = 0`, and `0` iff `d ≠ 0`.
    Uses the standard two's-complement sign-bit collapse `((d | -d) >>> 63) ^ 1`. -/
def ctIsZeroBit (d : UInt64) : UInt64 :=
  (((d ||| ((0 : UInt64) - d)) >>> 63) ^^^ (1 : UInt64))

/-- Bitwise equality predicate on `UInt64`: `a ^^^ b = 0 ↔ a = b`. -/
theorem ctDiffWord_eq_zero_iff (a b : UInt64) : ctDiffWord a b = 0 ↔ a = b := by
  constructor
  · intro h
    have hbv : a.toBitVec ^^^ b.toBitVec = 0#64 := by
      have := congrArg UInt64.toBitVec h
      simpa [ctDiffWord] using this
    apply UInt64.eq_of_toBitVec_eq
    have h1 : (a.toBitVec ^^^ b.toBitVec) ^^^ b.toBitVec = 0#64 ^^^ b.toBitVec := by
      rw [hbv]
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h1
    exact h1
  · intro h
    subst h
    apply UInt64.eq_of_toBitVec_eq
    simp [ctDiffWord]

theorem ctDiffWord_self (a : UInt64) : ctDiffWord a a = 0 :=
  (ctDiffWord_eq_zero_iff a a).2 rfl

theorem ctDiffWord_comm (a b : UInt64) : ctDiffWord a b = ctDiffWord b a := by
  apply UInt64.eq_of_toBitVec_eq
  simpa [ctDiffWord] using BitVec.xor_comm a.toBitVec b.toBitVec

/-- Bitwise OR of two 64-bit words is zero iff both words are zero. -/
theorem ctCombineDiff_eq_zero_iff (d1 d2 : UInt64) :
    ctCombineDiff d1 d2 = 0 ↔ d1 = 0 ∧ d2 = 0 := by
  constructor
  · intro h
    have hbv : d1.toBitVec ||| d2.toBitVec = 0#64 := by
      have := congrArg UInt64.toBitVec h
      simpa [ctCombineDiff] using this
    constructor
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun x => x.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbit
      simp [hbit.1]
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun x => x.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbit
      simp [hbit.2]
  · rintro ⟨rfl, rfl⟩
    apply UInt64.eq_of_toBitVec_eq
    simp [ctCombineDiff]

theorem ctCombineDiff_zero_left (d : UInt64) : ctCombineDiff 0 d = d := by
  apply UInt64.eq_of_toBitVec_eq
  simp [ctCombineDiff]

theorem ctCombineDiff_zero_right (d : UInt64) : ctCombineDiff d 0 = d := by
  apply UInt64.eq_of_toBitVec_eq
  simp [ctCombineDiff]

theorem ctCombineDiff_comm (d1 d2 : UInt64) : ctCombineDiff d1 d2 = ctCombineDiff d2 d1 := by
  apply UInt64.eq_of_toBitVec_eq
  simpa [ctCombineDiff] using BitVec.or_comm d1.toBitVec d2.toBitVec

theorem ctCombineDiff_assoc (d1 d2 d3 : UInt64) :
    ctCombineDiff (ctCombineDiff d1 d2) d3 = ctCombineDiff d1 (ctCombineDiff d2 d3) := by
  apply UInt64.eq_of_toBitVec_eq
  simpa [ctCombineDiff] using BitVec.or_assoc d1.toBitVec d2.toBitVec d3.toBitVec

theorem ctDiffBool_eq_zero_iff (a b : Bool) : ctDiffBool a b = 0 ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem bitvec64_or_neg_msb (x : BitVec 64) :
    (x ||| (0#64 - x)).msb = decide (x ≠ 0#64) := by
  by_cases hx : x = 0#64
  · subst hx
    decide
  · simp only [hx, ne_eq, not_false_eq_true, decide_true]
    rw [BitVec.msb_or]
    by_cases hmsb : x.msb = true
    · simp [hmsb]
    · simp only [hmsb, Bool.false_or]
      have hlt : x.toNat < 2 ^ 63 := by
        have hmsb_false : x.msb = false := Bool.eq_false_iff.mpr hmsb
        rw [BitVec.msb_eq_decide] at hmsb_false
        simp only [decide_eq_false_iff_not, Nat.not_le] at hmsb_false
        exact hmsb_false
      have hpos : 0 < x.toNat := by
        cases hx0 : x.toNat with
        | zero =>
          exfalso
          apply hx
          apply BitVec.eq_of_toNat_eq
          simpa using hx0
        | succ _ => omega
      have hneg_toNat : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by
        rw [BitVec.toNat_sub]
        have hmod : (2 ^ 64 - x.toNat + 0) % 2 ^ 64 = 2 ^ 64 - x.toNat := by
          apply Nat.mod_eq_of_lt
          omega
        simpa using hmod
      rw [BitVec.msb_eq_decide, hneg_toNat]
      simp only [decide_eq_true_eq]
      omega

private theorem bitvec64_ushiftRight_63 (y : BitVec 64) :
    y >>> (63 : Nat) = if y.msb then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.msb_eq_decide]
  have hlt : y.toNat < 2 ^ 64 := y.isLt
  by_cases h : 2 ^ 63 ≤ y.toNat
  · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    omega

/-- Exact characterization of `ctIsZeroBit`: returns `1` when `d = 0` and `0` when `d ≠ 0`. -/
theorem ctIsZeroBit_spec (d : UInt64) :
    ctIsZeroBit d = if d = 0 then 1 else 0 := by
  apply UInt64.eq_of_toBitVec_eq
  have hshift : ((d ||| ((0 : UInt64) - d)) >>> 63).toBitVec =
      (d.toBitVec ||| (0#64 - d.toBitVec)) >>> (63 : Nat) := by
    simp [UInt64.toBitVec_shiftRight, UInt64.toBitVec_or]
  have hmsb := bitvec64_or_neg_msb d.toBitVec
  have hsr := bitvec64_ushiftRight_63 (d.toBitVec ||| (0#64 - d.toBitVec))
  by_cases hd : d = 0
  · subst hd
    decide
  · have hdbv : d.toBitVec ≠ 0#64 := by
      intro h
      apply hd
      exact UInt64.eq_of_toBitVec_eq h
    simp only [hd, ↓reduceIte, ctIsZeroBit, UInt64.toBitVec_xor, hshift, hsr, hmsb,
      hdbv, ne_eq, not_false_eq_true, decide_true]
    decide

theorem ctIsZeroBit_eq_one_iff (d : UInt64) : ctIsZeroBit d = 1 ↔ d = 0 := by
  rw [ctIsZeroBit_spec]
  by_cases h : d = 0 <;> simp [h]

theorem ctIsZeroBit_eq_zero_iff (d : UInt64) : ctIsZeroBit d = 0 ↔ d ≠ 0 := by
  rw [ctIsZeroBit_spec]
  by_cases h : d = 0 <;> simp [h]

theorem ctIsZeroBit_is_bit (d : UInt64) : ctIsZeroBit d = 0 ∨ ctIsZeroBit d = 1 := by
  rw [ctIsZeroBit_spec]
  by_cases h : d = 0 <;> simp [h]

/-! ============================================================================
    Part 2: Security Lattice, Compound Shapes (`Shape`), Values (`Val`),
            Well-Shapedness (`HasShape`), and Low-Equivalence (`LowEq`)
    ============================================================================ -/

/-- Two-point confidentiality lattice: `.pub` (public / low) ⊑ `.sec` (`#secret` / high). -/
inductive Label where
  | pub
  | sec
  deriving DecidableEq, Repr

/-- Lattice join: `.sec` iff either operand is `.sec`. -/
def Label.join : Label → Label → Label
  | .pub, l => l
  | .sec, _ => .sec

/-- Structural shape of a Zed value over scalars, tuples, named records, and fixed-length arrays.
    All structural metadata (tuple arity, record field names/order, array length) is public;
    individual scalar leaves carry `.pub` or `.sec` confidentiality labels. -/
inductive Shape where
  | word   (lbl : Label)
  | bool   (lbl : Label)
  | tuple  (elems : List Shape)
  | record (fields : List (String × Shape))
  | array  (len : Nat) (elem : Shape)

/-- Concrete runtime value for Zed scalars, tuples, records, and arrays. -/
inductive Val where
  | word   (w : UInt64)
  | bool   (b : Bool)
  | tuple  (elems : List Val)
  | record (fields : List (String × Val))
  | array  (elems : List Val)

private theorem sizeOf_snd_lt_prod {α β : Type} [SizeOf α] [SizeOf β]
    (p : α × β) : sizeOf p.2 < sizeOf p := by
  cases p; simp; omega

-- Structural well-shapedness predicate: `v` conforms to public schema `s`.
mutual
  def HasShape : Val → Shape → Prop
    | .word _, .word _ => True
    | .bool _, .bool _ => True
    | .tuple vs, .tuple ss => HasShapeList vs ss
    | .record fs, .record fss => HasShapeFields fs fss
    | .array vs, .array n s => vs.length = n ∧ HasShapeUniform vs s
    | _, _ => False

  def HasShapeList : List Val → List Shape → Prop
    | [], [] => True
    | v :: vs, s :: ss => HasShape v s ∧ HasShapeList vs ss
    | _, _ => False

  def HasShapeFields : List (String × Val) → List (String × Shape) → Prop
    | [], [] => True
    | kv :: fs, ks :: fss => kv.1 = ks.1 ∧ HasShape kv.2 ks.2 ∧ HasShapeFields fs fss
    | _, _ => False

  def HasShapeUniform : List Val → Shape → Prop
    | [], _ => True
    | v :: vs, s => HasShape v s ∧ HasShapeUniform vs s
end

-- Per-leaf low-equivalence: two values of shape `s` agree on all `.pub` leaves while
-- `.sec` leaves may hold arbitrary distinct secrets.
mutual
  def LowEq : Shape → Val → Val → Prop
    | .word .pub, .word w1, .word w2 => w1 = w2
    | .word .sec, .word _, .word _ => True
    | .bool .pub, .bool b1, .bool b2 => b1 = b2
    | .bool .sec, .bool _, .bool _ => True
    | .tuple ss, .tuple vs1, .tuple vs2 => LowEqList ss vs1 vs2
    | .record fss, .record fs1, .record fs2 => LowEqFields fss fs1 fs2
    | .array n s, .array vs1, .array vs2 =>
        vs1.length = n ∧ vs2.length = n ∧ LowEqUniform s vs1 vs2
    | _, _, _ => False
  termination_by _ v1 _ => sizeOf v1

  def LowEqList : List Shape → List Val → List Val → Prop
    | [], [], [] => True
    | s :: ss, v1 :: vs1, v2 :: vs2 => LowEq s v1 v2 ∧ LowEqList ss vs1 vs2
    | _, _, _ => False
  termination_by _ vs1 _ => sizeOf vs1

  def LowEqFields : List (String × Shape) → List (String × Val) → List (String × Val) → Prop
    | [], [], [] => True
    | ks :: fss, kv1 :: fs1, kv2 :: fs2 =>
        kv1.1 = ks.1 ∧ kv2.1 = ks.1 ∧ LowEq ks.2 kv1.2 kv2.2 ∧ LowEqFields fss fs1 fs2
    | _, _, _ => False
  termination_by _ fs1 _ => sizeOf fs1
  decreasing_by all_goals (try subst_vars; simp_wf; first | omega | (have := sizeOf_snd_lt_prod kv1; omega))

  def LowEqUniform : Shape → List Val → List Val → Prop
    | _, [], [] => True
    | s, v1 :: vs1, v2 :: vs2 => LowEq s v1 v2 ∧ LowEqUniform s vs1 vs2
    | _, _, _ => False
  termination_by _ vs1 _ => sizeOf vs1
end

-- `LowEq` implies both values satisfy `HasShape`.
mutual
  theorem lowEq_hasShape_left (s : Shape) (v1 v2 : Val) (h : LowEq s v1 v2) : HasShape v1 s := by
    cases s with
    | word lbl =>
      cases lbl <;> cases v1 <;> cases v2 <;> simp [LowEq, HasShape] at h ⊢
    | bool lbl =>
      cases lbl <;> cases v1 <;> cases v2 <;> simp [LowEq, HasShape] at h ⊢
    | tuple ss =>
      cases v1 <;> cases v2 <;> simp [LowEq, HasShape] at h ⊢
      exact lowEqList_hasShape_left ss _ _ h
    | record fss =>
      cases v1 <;> cases v2 <;> simp [LowEq, HasShape] at h ⊢
      exact lowEqFields_hasShape_left fss _ _ h
    | array n elem =>
      cases v1 <;> cases v2 <;> simp [LowEq, HasShape] at h ⊢
      exact ⟨h.1, lowEqUniform_hasShape_left elem _ _ h.2.2⟩
  termination_by sizeOf v1

  theorem lowEqList_hasShape_left (ss : List Shape) (vs1 vs2 : List Val)
      (h : LowEqList ss vs1 vs2) : HasShapeList vs1 ss := by
    cases ss with
    | nil =>
      cases vs1 <;> cases vs2 <;> simp [LowEqList, HasShapeList] at h ⊢
    | cons s ss =>
      cases vs1 with
      | nil => cases vs2 <;> simp [LowEqList] at h
      | cons v1 vs1 =>
        cases vs2 with
        | nil => simp [LowEqList] at h
        | cons v2 vs2 =>
          simp only [LowEqList] at h
          exact ⟨lowEq_hasShape_left s v1 v2 h.1, lowEqList_hasShape_left ss vs1 vs2 h.2⟩
  termination_by sizeOf vs1

  theorem lowEqFields_hasShape_left (fss : List (String × Shape))
      (fs1 fs2 : List (String × Val))
      (h : LowEqFields fss fs1 fs2) : HasShapeFields fs1 fss := by
    cases fss with
    | nil =>
      cases fs1 <;> cases fs2 <;> simp [LowEqFields, HasShapeFields] at h ⊢
    | cons ks fss =>
      rcases ks with ⟨k, s⟩
      cases fs1 with
      | nil => cases fs2 <;> simp [LowEqFields] at h
      | cons kv1 fs1 =>
        cases fs2 with
        | nil => simp [LowEqFields] at h
        | cons kv2 fs2 =>
          simp only [LowEqFields] at h
          exact ⟨h.1, lowEq_hasShape_left s kv1.2 kv2.2 h.2.2.1,
            lowEqFields_hasShape_left fss fs1 fs2 h.2.2.2⟩
  termination_by sizeOf fs1
  decreasing_by all_goals (try subst_vars; simp_wf; first | omega | (have := sizeOf_snd_lt_prod kv1; omega))

  theorem lowEqUniform_hasShape_left (s : Shape) (vs1 vs2 : List Val)
      (h : LowEqUniform s vs1 vs2) : HasShapeUniform vs1 s := by
    cases vs1 with
    | nil =>
      cases vs2 <;> simp [LowEqUniform, HasShapeUniform] at h ⊢
    | cons v1 vs1 =>
      cases vs2 with
      | nil => simp [LowEqUniform] at h
      | cons v2 vs2 =>
        simp only [LowEqUniform] at h
        exact ⟨lowEq_hasShape_left s v1 v2 h.1, lowEqUniform_hasShape_left s vs1 vs2 h.2⟩
  termination_by sizeOf vs1
end

-- Symmetry of `LowEq`.
mutual
  theorem lowEq_symm (s : Shape) (v1 v2 : Val) (h : LowEq s v1 v2) : LowEq s v2 v1 := by
    cases s with
    | word lbl =>
      cases lbl <;> cases v1 <;> cases v2 <;> simp [LowEq] at h ⊢
      exact h.symm
    | bool lbl =>
      cases lbl <;> cases v1 <;> cases v2 <;> simp [LowEq] at h ⊢
      exact h.symm
    | tuple ss =>
      cases v1 <;> cases v2 <;> simp [LowEq] at h ⊢
      exact lowEqList_symm ss _ _ h
    | record fss =>
      cases v1 <;> cases v2 <;> simp [LowEq] at h ⊢
      exact lowEqFields_symm fss _ _ h
    | array n elem =>
      cases v1 <;> cases v2 <;> simp [LowEq] at h ⊢
      exact ⟨h.2.1, h.1, lowEqUniform_symm elem _ _ h.2.2⟩
  termination_by sizeOf v1

  theorem lowEqList_symm (ss : List Shape) (vs1 vs2 : List Val)
      (h : LowEqList ss vs1 vs2) : LowEqList ss vs2 vs1 := by
    cases ss with
    | nil =>
      cases vs1 <;> cases vs2 <;> simp [LowEqList] at h ⊢
    | cons s ss =>
      cases vs1 with
      | nil => cases vs2 <;> simp [LowEqList] at h
      | cons v1 vs1 =>
        cases vs2 with
        | nil => simp [LowEqList] at h
        | cons v2 vs2 =>
          simp only [LowEqList] at h ⊢
          exact ⟨lowEq_symm s v1 v2 h.1, lowEqList_symm ss vs1 vs2 h.2⟩
  termination_by sizeOf vs1

  theorem lowEqFields_symm (fss : List (String × Shape))
      (fs1 fs2 : List (String × Val))
      (h : LowEqFields fss fs1 fs2) : LowEqFields fss fs2 fs1 := by
    cases fss with
    | nil =>
      cases fs1 <;> cases fs2 <;> simp [LowEqFields] at h ⊢
    | cons ks fss =>
      rcases ks with ⟨k, s⟩
      cases fs1 with
      | nil => cases fs2 <;> simp [LowEqFields] at h
      | cons kv1 fs1 =>
        cases fs2 with
        | nil => simp [LowEqFields] at h
        | cons kv2 fs2 =>
          simp only [LowEqFields] at h ⊢
          exact ⟨h.2.1, h.1, lowEq_symm s kv1.2 kv2.2 h.2.2.1,
            lowEqFields_symm fss fs1 fs2 h.2.2.2⟩
  termination_by sizeOf fs1
  decreasing_by all_goals (try subst_vars; simp_wf; first | omega | (have := sizeOf_snd_lt_prod kv1; omega))

  theorem lowEqUniform_symm (s : Shape) (vs1 vs2 : List Val)
      (h : LowEqUniform s vs1 vs2) : LowEqUniform s vs2 vs1 := by
    cases vs1 with
    | nil =>
      cases vs2 <;> simp [LowEqUniform] at h ⊢
    | cons v1 vs1 =>
      cases vs2 with
      | nil => simp [LowEqUniform] at h
      | cons v2 vs2 =>
        simp only [LowEqUniform] at h ⊢
        exact ⟨lowEq_symm s v1 v2 h.1, lowEqUniform_symm s vs1 vs2 h.2⟩
  termination_by sizeOf vs1
end

theorem lowEq_hasShape_right {s : Shape} {v1 v2 : Val} (h : LowEq s v1 v2) : HasShape v2 s :=
  lowEq_hasShape_left s v2 v1 (lowEq_symm s v1 v2 h)

-- Static count of scalar leaves in a compound shape.
mutual
  def leafCount : Shape → Nat
    | .word _ => 1
    | .bool _ => 1
    | .tuple ss => leafCountList ss
    | .record fss => leafCountFields fss
    | .array n s => n * leafCount s

  def leafCountList : List Shape → Nat
    | [] => 0
    | s :: ss => leafCount s + leafCountList ss

  def leafCountFields : List (String × Shape) → Nat
    | [] => 0
    | (_, s) :: fss => leafCount s + leafCountFields fss
end

/-! ============================================================================
    Part 3: Microarchitectural Trace Model & Constant-Time Structural Equality
    ============================================================================ -/

/-- Observable microarchitectural leakage events during structural equality execution. -/
inductive TraceEvent where
  | cmpWord      (path : List Nat)
  | cmpBool      (path : List Nat)
  | enterTuple   (path : List Nat) (arity : Nat)
  | enterRecord  (path : List Nat) (fieldCount : Nat)
  | enterArray   (path : List Nat) (len : Nat)
  | loadElem     (path : List Nat) (idx : Nat)
  | combineDiff  (path : List Nat)
  | earlyExit    (path : List Nat) (idx : Nat)
  | secretBranch (path : List Nat) (taken : Bool)
  deriving DecidableEq, Repr

abbrev Trace := List TraceEvent

/-- Predicate: trace contains zero early-exit short-circuit events. -/
def Trace.noEarlyExit (t : Trace) : Prop :=
  ∀ e ∈ t, ∀ p i, e ≠ .earlyExit p i

/-- Predicate: trace contains zero secret-dependent control-flow branch events. -/
def Trace.noSecretBranch (t : Trace) : Prop :=
  ∀ e ∈ t, ∀ p b, e ≠ .secretBranch p b

/-- Combined constant-time trace predicate: neither early exits nor secret branches. -/
def Trace.isConstantTime (t : Trace) : Prop :=
  t.noEarlyExit ∧ t.noSecretBranch

/-- Number of scalar leaf comparisons recorded in a trace. -/
def Trace.leafCompareCount : Trace → Nat
  | [] => 0
  | .cmpWord _ :: rest => 1 + Trace.leafCompareCount rest
  | .cmpBool _ :: rest => 1 + Trace.leafCompareCount rest
  | _ :: rest => Trace.leafCompareCount rest

theorem trace_leafCompareCount_append (t1 t2 : Trace) :
    (t1 ++ t2).leafCompareCount = t1.leafCompareCount + t2.leafCompareCount := by
  induction t1 with
  | nil => simp [Trace.leafCompareCount]
  | cons e rest ih =>
    cases e <;> simp [Trace.leafCompareCount, ih, Nat.add_assoc]

theorem trace_noEarlyExit_append {t1 t2 : Trace}
    (h1 : t1.noEarlyExit) (h2 : t2.noEarlyExit) : (t1 ++ t2).noEarlyExit := by
  intro e he p i
  rw [List.mem_append] at he
  rcases he with he1 | he2
  · exact h1 e he1 p i
  · exact h2 e he2 p i

theorem trace_noSecretBranch_append {t1 t2 : Trace}
    (h1 : t1.noSecretBranch) (h2 : t2.noSecretBranch) : (t1 ++ t2).noSecretBranch := by
  intro e he p b
  rw [List.mem_append] at he
  rcases he with he1 | he2
  · exact h1 e he1 p b
  · exact h2 e he2 p b

/-- Unrolled deterministic array trace helper parameterized by the element trace generator. -/
def repeatArrayTrace (path : List Nat) (elemTrace : List Nat → Trace) (idx : Nat) : Nat → Trace
  | 0 => []
  | n + 1 =>
      [.loadElem path idx] ++
        elemTrace (path ++ [idx]) ++
        [.combineDiff (path ++ [idx])] ++
        repeatArrayTrace path elemTrace (idx + 1) n

theorem repeatArrayTrace_noEarlyExit (path : List Nat) (elemTrace : List Nat → Trace)
    (helem : ∀ p, (elemTrace p).noEarlyExit) (idx n : Nat) :
    (repeatArrayTrace path elemTrace idx n).noEarlyExit := by
  induction n generalizing idx with
  | zero =>
    intro e he; simp [repeatArrayTrace] at he
  | succ n ih =>
    simp only [repeatArrayTrace]
    apply trace_noEarlyExit_append
    · apply trace_noEarlyExit_append
      · apply trace_noEarlyExit_append
        · intro e he p i
          simp only [List.mem_singleton] at he
          subst he; exact TraceEvent.noConfusion
        · exact helem (path ++ [idx])
      · intro e he p i
        simp only [List.mem_singleton] at he
        subst he; exact TraceEvent.noConfusion
    · exact ih (idx + 1)

theorem repeatArrayTrace_noSecretBranch (path : List Nat) (elemTrace : List Nat → Trace)
    (helem : ∀ p, (elemTrace p).noSecretBranch) (idx n : Nat) :
    (repeatArrayTrace path elemTrace idx n).noSecretBranch := by
  induction n generalizing idx with
  | zero =>
    intro e he; simp [repeatArrayTrace] at he
  | succ n ih =>
    simp only [repeatArrayTrace]
    apply trace_noSecretBranch_append
    · apply trace_noSecretBranch_append
      · apply trace_noSecretBranch_append
        · intro e he p b
          simp only [List.mem_singleton] at he
          subst he; exact TraceEvent.noConfusion
        · exact helem (path ++ [idx])
      · intro e he p b
        simp only [List.mem_singleton] at he
        subst he; exact TraceEvent.noConfusion
    · exact ih (idx + 1)

theorem repeatArrayTrace_leafCompareCount (path : List Nat) (elemTrace : List Nat → Trace)
    (k : Nat) (helem : ∀ p, (elemTrace p).leafCompareCount = k) (idx n : Nat) :
    (repeatArrayTrace path elemTrace idx n).leafCompareCount = n * k := by
  induction n generalizing idx with
  | zero => simp [repeatArrayTrace, Trace.leafCompareCount]
  | succ n ih =>
    simp only [repeatArrayTrace, trace_leafCompareCount_append, Trace.leafCompareCount,
      Nat.add_zero, helem, ih (idx + 1), Nat.succ_mul, Nat.add_comm]

-- Purely static observable trace determined SOLELY by the public `Shape` `s`
-- and structural path `path` — completely independent of all runtime values.
mutual
  def shapeTrace (path : List Nat) : Shape → Trace
    | .word _ => [.cmpWord path]
    | .bool _ => [.cmpBool path]
    | .tuple ss => .enterTuple path ss.length :: shapeTraceList path 0 ss
    | .record fss => .enterRecord path fss.length :: shapeTraceFields path 0 fss
    | .array n s => .enterArray path n :: repeatArrayTrace path (fun p => shapeTrace p s) 0 n

  def shapeTraceList (path : List Nat) (idx : Nat) : List Shape → Trace
    | [] => []
    | s :: ss =>
        shapeTrace (path ++ [idx]) s ++
          [.combineDiff (path ++ [idx])] ++
          shapeTraceList path (idx + 1) ss

  def shapeTraceFields (path : List Nat) (idx : Nat) : List (String × Shape) → Trace
    | [] => []
    | (_, s) :: fss =>
        shapeTrace (path ++ [idx]) s ++
          [.combineDiff (path ++ [idx])] ++
          shapeTraceFields path (idx + 1) fss
end

-- `@cryptosafe` branchless constant-time structural difference evaluator.
-- Traverses every tuple slot, record field, and array element unconditionally,
-- folding bitwise XOR differences with `ctCombineDiff` (bitwise OR) and never
-- short-circuiting or branching on secret values.
mutual
  def ctDiffEval (path : List Nat) : Val → Val → UInt64 × Trace
    | .word w1, .word w2 =>
        (ctDiffWord w1 w2, [.cmpWord path])
    | .bool b1, .bool b2 =>
        (ctDiffBool b1 b2, [.cmpBool path])
    | .tuple vs1, .tuple vs2 =>
        let (d, tr) := ctDiffEvalList path 0 vs1 vs2
        (d, .enterTuple path vs1.length :: tr)
    | .record fs1, .record fs2 =>
        let (d, tr) := ctDiffEvalFields path 0 fs1 fs2
        (d, .enterRecord path fs1.length :: tr)
    | .array vs1, .array vs2 =>
        let (d, tr) := ctDiffEvalArray path 0 vs1 vs2
        (d, .enterArray path vs1.length :: tr)
    | _, _ =>
        (1, [.earlyExit path 0])
  termination_by v1 _ => sizeOf v1

  def ctDiffEvalList (path : List Nat) (idx : Nat) : List Val → List Val → UInt64 × Trace
    | [], [] => (0, [])
    | v1 :: vs1, v2 :: vs2 =>
        let (dHead, trHead) := ctDiffEval (path ++ [idx]) v1 v2
        let (dTail, trTail) := ctDiffEvalList path (idx + 1) vs1 vs2
        (ctCombineDiff dHead dTail, trHead ++ [.combineDiff (path ++ [idx])] ++ trTail)
    | _, _ => (1, [.earlyExit path idx])
  termination_by vs1 _ => sizeOf vs1

  def ctDiffEvalFields (path : List Nat) (idx : Nat) :
      List (String × Val) → List (String × Val) → UInt64 × Trace
    | [], [] => (0, [])
    | kv1 :: fs1, kv2 :: fs2 =>
        let (dHead, trHead) := ctDiffEval (path ++ [idx]) kv1.2 kv2.2
        let (dTail, trTail) := ctDiffEvalFields path (idx + 1) fs1 fs2
        (ctCombineDiff dHead dTail, trHead ++ [.combineDiff (path ++ [idx])] ++ trTail)
    | _, _ => (1, [.earlyExit path idx])
  termination_by fs1 _ => sizeOf fs1
  decreasing_by all_goals (try subst_vars; simp_wf; first | omega | (have := sizeOf_snd_lt_prod kv1; omega))

  def ctDiffEvalArray (path : List Nat) (idx : Nat) : List Val → List Val → UInt64 × Trace
    | [], [] => (0, [])
    | v1 :: vs1, v2 :: vs2 =>
        let (dHead, trHead) := ctDiffEval (path ++ [idx]) v1 v2
        let (dTail, trTail) := ctDiffEvalArray path (idx + 1) vs1 vs2
        (ctCombineDiff dHead dTail,
          [.loadElem path idx] ++ trHead ++ [.combineDiff (path ++ [idx])] ++ trTail)
    | _, _ => (1, [.earlyExit path idx])
  termination_by vs1 _ => sizeOf vs1
end

/-- Top-level `@cryptosafe` constant-time structural equality returning `(Bool, Trace)`. -/
def ctStructEq (v1 v2 : Val) : Bool × Trace :=
  let (acc, tr) := ctDiffEval [] v1 v2
  (acc == 0, tr)

/-- Top-level `@cryptosafe` branchless structural equality returning a 64-bit `0`/`1` bit
    via `ctIsZeroBit` (zero conditional branches even at the final conversion). -/
def ctStructEqBit (v1 v2 : Val) : UInt64 × Trace :=
  let (acc, tr) := ctDiffEval [] v1 v2
  (ctIsZeroBit acc, tr)

/-! ============================================================================
    Part 4: Functional Correctness, Trace Determinism, Non-Interference &
            Zero Early-Exit / Zero Secret-Branch Soundness Theorems
    ============================================================================ -/

-- Exact functional correctness of `ctDiffEval`: accumulated diff is `0` iff `v1 = v2`.
mutual
  theorem ctDiffEval_eq_zero_iff (s : Shape) (v1 v2 : Val) (path : List Nat)
      (h1 : HasShape v1 s) (h2 : HasShape v2 s) :
      (ctDiffEval path v1 v2).1 = 0 ↔ v1 = v2 := by
    cases s with
    | word _ =>
      cases v1 <;> cases v2 <;> simp [HasShape] at h1 h2
      simp only [ctDiffEval, ctDiffWord_eq_zero_iff, Val.word.injEq]
    | bool _ =>
      cases v1 <;> cases v2 <;> simp [HasShape] at h1 h2
      simp only [ctDiffEval, ctDiffBool_eq_zero_iff, Val.bool.injEq]
    | tuple ss =>
      cases v1 <;> cases v2 <;> simp [HasShape] at h1 h2
      simp only [ctDiffEval, Val.tuple.injEq]
      exact ctDiffEvalList_eq_zero_iff ss _ _ path 0 h1 h2
    | record fss =>
      cases v1 <;> cases v2 <;> simp [HasShape] at h1 h2
      simp only [ctDiffEval, Val.record.injEq]
      exact ctDiffEvalFields_eq_zero_iff fss _ _ path 0 h1 h2
    | array n elem =>
      cases v1 <;> cases v2 <;> simp [HasShape] at h1 h2
      simp only [ctDiffEval, Val.array.injEq]
      exact ctDiffEvalArray_eq_zero_iff elem _ _ path 0 (h1.1.trans h2.1.symm) h1.2 h2.2
  termination_by sizeOf v1

  theorem ctDiffEvalList_eq_zero_iff (ss : List Shape) (vs1 vs2 : List Val)
      (path : List Nat) (idx : Nat)
      (h1 : HasShapeList vs1 ss) (h2 : HasShapeList vs2 ss) :
      (ctDiffEvalList path idx vs1 vs2).1 = 0 ↔ vs1 = vs2 := by
    cases ss with
    | nil =>
      cases vs1 <;> cases vs2 <;> simp [HasShapeList] at h1 h2
      simp [ctDiffEvalList]
    | cons s ss =>
      cases vs1 with
      | nil => simp [HasShapeList] at h1
      | cons v1 vs1 =>
        cases vs2 with
        | nil => simp [HasShapeList] at h2
        | cons v2 vs2 =>
          simp only [HasShapeList] at h1 h2
          simp only [ctDiffEvalList, ctCombineDiff_eq_zero_iff, List.cons.injEq]
          rw [ctDiffEval_eq_zero_iff s v1 v2 (path ++ [idx]) h1.1 h2.1,
              ctDiffEvalList_eq_zero_iff ss vs1 vs2 path (idx + 1) h1.2 h2.2]
  termination_by sizeOf vs1

  theorem ctDiffEvalFields_eq_zero_iff (fss : List (String × Shape))
      (fs1 fs2 : List (String × Val)) (path : List Nat) (idx : Nat)
      (h1 : HasShapeFields fs1 fss) (h2 : HasShapeFields fs2 fss) :
      (ctDiffEvalFields path idx fs1 fs2).1 = 0 ↔ fs1 = fs2 := by
    cases fss with
    | nil =>
      cases fs1 <;> cases fs2 <;> simp [HasShapeFields] at h1 h2
      simp [ctDiffEvalFields]
    | cons ks fss =>
      rcases ks with ⟨k, s⟩
      cases fs1 with
      | nil => simp [HasShapeFields] at h1
      | cons kv1 fs1 =>
        cases fs2 with
        | nil => simp [HasShapeFields] at h2
        | cons kv2 fs2 =>
          simp only [HasShapeFields] at h1 h2
          rcases h1 with ⟨hk1, hv1, hfs1⟩
          rcases h2 with ⟨hk2, hv2, hfs2⟩
          have hk12 : kv1.1 = kv2.1 := hk1.trans hk2.symm
          simp only [ctDiffEvalFields, ctCombineDiff_eq_zero_iff, List.cons.injEq,
            Prod.ext_iff, hk12, true_and]
          rw [ctDiffEval_eq_zero_iff s kv1.2 kv2.2 (path ++ [idx]) hv1 hv2,
              ctDiffEvalFields_eq_zero_iff fss fs1 fs2 path (idx + 1) hfs1 hfs2]
  termination_by sizeOf fs1
  decreasing_by all_goals (try subst_vars; simp_wf; first | omega | (have := sizeOf_snd_lt_prod kv1; omega))

  theorem ctDiffEvalArray_eq_zero_iff (s : Shape) (vs1 vs2 : List Val)
      (path : List Nat) (idx : Nat)
      (hlen : vs1.length = vs2.length)
      (h1 : HasShapeUniform vs1 s) (h2 : HasShapeUniform vs2 s) :
      (ctDiffEvalArray path idx vs1 vs2).1 = 0 ↔ vs1 = vs2 := by
    cases vs1 with
    | nil =>
      cases vs2 with
      | nil => simp [ctDiffEvalArray]
      | cons _ _ => simp at hlen
    | cons v1 vs1 =>
      cases vs2 with
      | nil => simp at hlen
      | cons v2 vs2 =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [HasShapeUniform] at h1 h2
        simp only [ctDiffEvalArray, ctCombineDiff_eq_zero_iff, List.cons.injEq]
        rw [ctDiffEval_eq_zero_iff s v1 v2 (path ++ [idx]) h1.1 h2.1,
            ctDiffEvalArray_eq_zero_iff s vs1 vs2 path (idx + 1) hlen h1.2 h2.2]
  termination_by sizeOf vs1
end

/-- Top-level functional correctness of `ctStructEq`: returns `true` iff `v1 = v2`. -/
theorem ctStructEq_eq_true_iff {s : Shape} {v1 v2 : Val}
    (h1 : HasShape v1 s) (h2 : HasShape v2 s) :
    (ctStructEq v1 v2).1 = true ↔ v1 = v2 := by
  simp only [ctStructEq, beq_iff_eq]
  exact ctDiffEval_eq_zero_iff s v1 v2 [] h1 h2

/-- Top-level branchless bit correctness: returns `1` iff `v1 = v2`. -/
theorem ctStructEqBit_eq_one_iff {s : Shape} {v1 v2 : Val}
    (h1 : HasShape v1 s) (h2 : HasShape v2 s) :
    (ctStructEqBit v1 v2).1 = 1 ↔ v1 = v2 := by
  simp only [ctStructEqBit, ctIsZeroBit_eq_one_iff]
  exact ctDiffEval_eq_zero_iff s v1 v2 [] h1 h2

/-- Top-level branchless bit correctness: returns `0` iff `v1 ≠ v2`. -/
theorem ctStructEqBit_eq_zero_iff {s : Shape} {v1 v2 : Val}
    (h1 : HasShape v1 s) (h2 : HasShape v2 s) :
    (ctStructEqBit v1 v2).1 = 0 ↔ v1 ≠ v2 := by
  simp only [ctStructEqBit, ctIsZeroBit_eq_zero_iff, ne_eq]
  exact not_congr (ctDiffEval_eq_zero_iff s v1 v2 [] h1 h2)

/-- Helper: `HasShapeList` forces exact length equality with the shape list. -/
theorem hasShapeList_length {vs : List Val} {ss : List Shape}
    (h : HasShapeList vs ss) : vs.length = ss.length := by
  induction vs generalizing ss with
  | nil =>
    cases ss with
    | nil => rfl
    | cons _ _ => exact False.elim h
  | cons v vs ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s ss =>
      simp only [List.length_cons, ih h.2]

/-- Helper: `HasShapeFields` forces exact field-count equality with the record schema. -/
theorem hasShapeFields_length {fs : List (String × Val)} {fss : List (String × Shape)}
    (h : HasShapeFields fs fss) : fs.length = fss.length := by
  induction fs generalizing fss with
  | nil =>
    cases fss with
    | nil => rfl
    | cons _ _ => exact False.elim h
  | cons f fs ih =>
    cases fss with
    | nil => exact False.elim h
    | cons fs0 fss =>
      simp only [List.length_cons, ih h.2.2]

-- Shape-only trace determinism: for ANY two well-shaped values `v1, v2` of shape `s`,
-- the observable trace emitted by `ctDiffEval` equals the static `shapeTrace path s`,
-- with ZERO dependence on runtime secret or public leaf values.
mutual
  theorem ctDiffEval_trace_eq_shapeTrace (s : Shape) (v1 v2 : Val) (path : List Nat)
      (h1 : HasShape v1 s) (h2 : HasShape v2 s) :
      (ctDiffEval path v1 v2).2 = shapeTrace path s := by
    cases s with
    | word _ =>
      cases v1 <;> cases v2 <;> simp [HasShape] at h1 h2
      simp [ctDiffEval, shapeTrace]
    | bool _ =>
      cases v1 <;> cases v2 <;> simp [HasShape] at h1 h2
      simp [ctDiffEval, shapeTrace]
    | tuple ss =>
      cases v1 <;> cases v2 <;> simp [HasShape] at h1 h2
      simp only [ctDiffEval, shapeTrace, hasShapeList_length h1]
      rw [ctDiffEvalList_trace_eq_shapeTrace ss _ _ path 0 h1 h2]
    | record fss =>
      cases v1 <;> cases v2 <;> simp [HasShape] at h1 h2
      simp only [ctDiffEval, shapeTrace, hasShapeFields_length h1]
      rw [ctDiffEvalFields_trace_eq_shapeTrace fss _ _ path 0 h1 h2]
    | array n elem =>
      cases v1 <;> cases v2 <;> simp [HasShape] at h1 h2
      simp only [ctDiffEval, shapeTrace, h1.1]
      rw [ctDiffEvalArray_trace_eq_shapeTrace elem n _ _ path 0 h1.1 h2.1 h1.2 h2.2]
  termination_by sizeOf v1

  theorem ctDiffEvalList_trace_eq_shapeTrace (ss : List Shape) (vs1 vs2 : List Val)
      (path : List Nat) (idx : Nat)
      (h1 : HasShapeList vs1 ss) (h2 : HasShapeList vs2 ss) :
      (ctDiffEvalList path idx vs1 vs2).2 = shapeTraceList path idx ss := by
    cases ss with
    | nil =>
      cases vs1 <;> cases vs2 <;> simp [HasShapeList] at h1 h2
      simp [ctDiffEvalList, shapeTraceList]
    | cons s ss =>
      cases vs1 with
      | nil => simp [HasShapeList] at h1
      | cons v1 vs1 =>
        cases vs2 with
        | nil => simp [HasShapeList] at h2
        | cons v2 vs2 =>
          simp only [HasShapeList] at h1 h2
          simp only [ctDiffEvalList, shapeTraceList]
          rw [ctDiffEval_trace_eq_shapeTrace s v1 v2 (path ++ [idx]) h1.1 h2.1,
              ctDiffEvalList_trace_eq_shapeTrace ss vs1 vs2 path (idx + 1) h1.2 h2.2]
  termination_by sizeOf vs1

  theorem ctDiffEvalFields_trace_eq_shapeTrace (fss : List (String × Shape))
      (fs1 fs2 : List (String × Val)) (path : List Nat) (idx : Nat)
      (h1 : HasShapeFields fs1 fss) (h2 : HasShapeFields fs2 fss) :
      (ctDiffEvalFields path idx fs1 fs2).2 = shapeTraceFields path idx fss := by
    cases fss with
    | nil =>
      cases fs1 <;> cases fs2 <;> simp [HasShapeFields] at h1 h2
      simp [ctDiffEvalFields, shapeTraceFields]
    | cons ks fss =>
      rcases ks with ⟨k, s⟩
      cases fs1 with
      | nil => simp [HasShapeFields] at h1
      | cons kv1 fs1 =>
        cases fs2 with
        | nil => simp [HasShapeFields] at h2
        | cons kv2 fs2 =>
          simp only [HasShapeFields] at h1 h2
          simp only [ctDiffEvalFields, shapeTraceFields]
          rw [ctDiffEval_trace_eq_shapeTrace s kv1.2 kv2.2 (path ++ [idx]) h1.2.1 h2.2.1,
              ctDiffEvalFields_trace_eq_shapeTrace fss fs1 fs2 path (idx + 1) h1.2.2 h2.2.2]
  termination_by sizeOf fs1
  decreasing_by all_goals (try subst_vars; simp_wf; first | omega | (have := sizeOf_snd_lt_prod kv1; omega))

  theorem ctDiffEvalArray_trace_eq_shapeTrace (s : Shape) (n : Nat) (vs1 vs2 : List Val)
      (path : List Nat) (idx : Nat)
      (hl1 : vs1.length = n) (hl2 : vs2.length = n)
      (h1 : HasShapeUniform vs1 s) (h2 : HasShapeUniform vs2 s) :
      (ctDiffEvalArray path idx vs1 vs2).2 =
        repeatArrayTrace path (fun p => shapeTrace p s) idx n := by
    cases n with
    | zero =>
      cases vs1 with
      | nil =>
        cases vs2 with
        | nil => simp [ctDiffEvalArray, repeatArrayTrace]
        | cons _ _ => simp at hl2
      | cons _ _ => simp at hl1
    | succ n =>
      cases vs1 with
      | nil => simp at hl1
      | cons v1 vs1 =>
        cases vs2 with
        | nil => simp at hl2
        | cons v2 vs2 =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl1 hl2
          simp only [HasShapeUniform] at h1 h2
          simp only [ctDiffEvalArray, repeatArrayTrace]
          rw [ctDiffEval_trace_eq_shapeTrace s v1 v2 (path ++ [idx]) h1.1 h2.1,
              ctDiffEvalArray_trace_eq_shapeTrace s n vs1 vs2 path (idx + 1) hl1 hl2 h1.2 h2.2]
  termination_by sizeOf vs1
end

/-- Top-level shape-only trace determinism for `ctStructEq`. -/
theorem ctStructEq_trace_eq_shapeTrace {s : Shape} {v1 v2 : Val}
    (h1 : HasShape v1 s) (h2 : HasShape v2 s) :
    (ctStructEq v1 v2).2 = shapeTrace [] s :=
  ctDiffEval_trace_eq_shapeTrace s v1 v2 [] h1 h2

/-- Constant-time trace non-interference: ANY two pairs of values `(v1, v2)` and `(v1', v2')`
    of the same shape `s` produce bit-for-bit identical observable traces. -/
theorem ctStructEq_trace_noninterference {s : Shape} {v1 v2 v1' v2' : Val}
    (h1 : HasShape v1 s) (h2 : HasShape v2 s)
    (h1' : HasShape v1' s) (h2' : HasShape v2' s) :
    (ctStructEq v1 v2).2 = (ctStructEq v1' v2').2 := by
  rw [ctStructEq_trace_eq_shapeTrace h1 h2, ctStructEq_trace_eq_shapeTrace h1' h2']

/-- Low-equivalence non-interference corollary: if `v1 ≈_L v1'` and `v2 ≈_L v2'` at shape `s`,
    their observable traces are identical (secrets never leak into control flow or memory access). -/
theorem ctStructEq_lowEq_trace_eq {s : Shape} {v1 v2 v1' v2' : Val}
    (h1 : LowEq s v1 v1') (h2 : LowEq s v2 v2') :
    (ctStructEq v1 v2).2 = (ctStructEq v1' v2').2 :=
  ctStructEq_trace_noninterference
    (lowEq_hasShape_left s v1 v1' h1) (lowEq_hasShape_left s v2 v2' h2)
    (lowEq_hasShape_right h1) (lowEq_hasShape_right h2)

/-- Exact timing / step-count equality across arbitrary secret inputs of the same shape. -/
theorem ctStructEq_timing_eq {s : Shape} {v1 v2 v1' v2' : Val}
    (h1 : HasShape v1 s) (h2 : HasShape v2 s)
    (h1' : HasShape v1' s) (h2' : HasShape v2' s) :
    (ctStructEq v1 v2).2.length = (ctStructEq v1' v2').2.length :=
  congrArg List.length (ctStructEq_trace_noninterference h1 h2 h1' h2')

-- Static `shapeTrace` contains ZERO `earlyExit` events.
mutual
  theorem shapeTrace_noEarlyExit (path : List Nat) (s : Shape) :
      (shapeTrace path s).noEarlyExit := by
    cases s with
    | word _ =>
      intro e he p i
      simp only [shapeTrace, List.mem_singleton] at he
      subst he; exact TraceEvent.noConfusion
    | bool _ =>
      intro e he p i
      simp only [shapeTrace, List.mem_singleton] at he
      subst he; exact TraceEvent.noConfusion
    | tuple ss =>
      intro e he p i
      simp only [shapeTrace, List.mem_cons] at he
      rcases he with rfl | he'
      · exact TraceEvent.noConfusion
      · exact shapeTraceList_noEarlyExit path 0 ss e he' p i
    | record fss =>
      intro e he p i
      simp only [shapeTrace, List.mem_cons] at he
      rcases he with rfl | he'
      · exact TraceEvent.noConfusion
      · exact shapeTraceFields_noEarlyExit path 0 fss e he' p i
    | array n elem =>
      intro e he p i
      simp only [shapeTrace, List.mem_cons] at he
      rcases he with rfl | he'
      · exact TraceEvent.noConfusion
      · exact repeatArrayTrace_noEarlyExit path (fun q => shapeTrace q elem)
          (fun q => shapeTrace_noEarlyExit q elem) 0 n e he' p i
  termination_by sizeOf s

  theorem shapeTraceList_noEarlyExit (path : List Nat) (idx : Nat) (ss : List Shape) :
      (shapeTraceList path idx ss).noEarlyExit := by
    cases ss with
    | nil =>
      intro e he; simp [shapeTraceList] at he
    | cons s ss =>
      simp only [shapeTraceList]
      apply trace_noEarlyExit_append
      · apply trace_noEarlyExit_append
        · exact shapeTrace_noEarlyExit (path ++ [idx]) s
        · intro e he p i
          simp only [List.mem_singleton] at he
          subst he; exact TraceEvent.noConfusion
      · exact shapeTraceList_noEarlyExit path (idx + 1) ss
  termination_by sizeOf ss

  theorem shapeTraceFields_noEarlyExit (path : List Nat) (idx : Nat)
      (fss : List (String × Shape)) :
      (shapeTraceFields path idx fss).noEarlyExit := by
    cases fss with
    | nil =>
      intro e he; simp [shapeTraceFields] at he
    | cons ks fss =>
      rcases ks with ⟨_, s⟩
      simp only [shapeTraceFields]
      apply trace_noEarlyExit_append
      · apply trace_noEarlyExit_append
        · exact shapeTrace_noEarlyExit (path ++ [idx]) s
        · intro e he p i
          simp only [List.mem_singleton] at he
          subst he; exact TraceEvent.noConfusion
      · exact shapeTraceFields_noEarlyExit path (idx + 1) fss
  termination_by sizeOf fss
end

-- Static `shapeTrace` contains ZERO `secretBranch` events.
mutual
  theorem shapeTrace_noSecretBranch (path : List Nat) (s : Shape) :
      (shapeTrace path s).noSecretBranch := by
    cases s with
    | word _ =>
      intro e he p b
      simp only [shapeTrace, List.mem_singleton] at he
      subst he; exact TraceEvent.noConfusion
    | bool _ =>
      intro e he p b
      simp only [shapeTrace, List.mem_singleton] at he
      subst he; exact TraceEvent.noConfusion
    | tuple ss =>
      intro e he p b
      simp only [shapeTrace, List.mem_cons] at he
      rcases he with rfl | he'
      · exact TraceEvent.noConfusion
      · exact shapeTraceList_noSecretBranch path 0 ss e he' p b
    | record fss =>
      intro e he p b
      simp only [shapeTrace, List.mem_cons] at he
      rcases he with rfl | he'
      · exact TraceEvent.noConfusion
      · exact shapeTraceFields_noSecretBranch path 0 fss e he' p b
    | array n elem =>
      intro e he p b
      simp only [shapeTrace, List.mem_cons] at he
      rcases he with rfl | he'
      · exact TraceEvent.noConfusion
      · exact repeatArrayTrace_noSecretBranch path (fun q => shapeTrace q elem)
          (fun q => shapeTrace_noSecretBranch q elem) 0 n e he' p b
  termination_by sizeOf s

  theorem shapeTraceList_noSecretBranch (path : List Nat) (idx : Nat) (ss : List Shape) :
      (shapeTraceList path idx ss).noSecretBranch := by
    cases ss with
    | nil =>
      intro e he; simp [shapeTraceList] at he
    | cons s ss =>
      simp only [shapeTraceList]
      apply trace_noSecretBranch_append
      · apply trace_noSecretBranch_append
        · exact shapeTrace_noSecretBranch (path ++ [idx]) s
        · intro e he p b
          simp only [List.mem_singleton] at he
          subst he; exact TraceEvent.noConfusion
      · exact shapeTraceList_noSecretBranch path (idx + 1) ss
  termination_by sizeOf ss

  theorem shapeTraceFields_noSecretBranch (path : List Nat) (idx : Nat)
      (fss : List (String × Shape)) :
      (shapeTraceFields path idx fss).noSecretBranch := by
    cases fss with
    | nil =>
      intro e he; simp [shapeTraceFields] at he
    | cons ks fss =>
      rcases ks with ⟨_, s⟩
      simp only [shapeTraceFields]
      apply trace_noSecretBranch_append
      · apply trace_noSecretBranch_append
        · exact shapeTrace_noSecretBranch (path ++ [idx]) s
        · intro e he p b
          simp only [List.mem_singleton] at he
          subst he; exact TraceEvent.noConfusion
      · exact shapeTraceFields_noSecretBranch path (idx + 1) fss
  termination_by sizeOf fss
end

/-- Zero early exit: `ctStructEq` never emits an early-exit event for any well-shaped inputs. -/
theorem ctStructEq_no_early_exit {s : Shape} {v1 v2 : Val}
    (h1 : HasShape v1 s) (h2 : HasShape v2 s) :
    (ctStructEq v1 v2).2.noEarlyExit := by
  rw [ctStructEq_trace_eq_shapeTrace h1 h2]
  exact shapeTrace_noEarlyExit [] s

/-- Zero secret-dependent control flow: `ctStructEq` never emits a secret branch. -/
theorem ctStructEq_no_secret_branch {s : Shape} {v1 v2 : Val}
    (h1 : HasShape v1 s) (h2 : HasShape v2 s) :
    (ctStructEq v1 v2).2.noSecretBranch := by
  rw [ctStructEq_trace_eq_shapeTrace h1 h2]
  exact shapeTrace_noSecretBranch [] s

/-- Combined constant-time theorem for `@cryptosafe` structural equality. -/
theorem ctStructEq_constant_time {s : Shape} {v1 v2 : Val}
    (h1 : HasShape v1 s) (h2 : HasShape v2 s) :
    (ctStructEq v1 v2).2.isConstantTime :=
  ⟨ctStructEq_no_early_exit h1 h2, ctStructEq_no_secret_branch h1 h2⟩

-- Full-tree leaf coverage: `shapeTrace` compares EVERY leaf in `Shape` (no short-circuiting).
mutual
  theorem shapeTrace_leafCompareCount (path : List Nat) (s : Shape) :
      (shapeTrace path s).leafCompareCount = leafCount s := by
    cases s with
    | word _ => rfl
    | bool _ => rfl
    | tuple ss =>
      simp only [shapeTrace, Trace.leafCompareCount, leafCount]
      exact shapeTraceList_leafCompareCount path 0 ss
    | record fss =>
      simp only [shapeTrace, Trace.leafCompareCount, leafCount]
      exact shapeTraceFields_leafCompareCount path 0 fss
    | array n elem =>
      simp only [shapeTrace, Trace.leafCompareCount, leafCount]
      exact repeatArrayTrace_leafCompareCount path (fun q => shapeTrace q elem)
        (leafCount elem) (fun q => shapeTrace_leafCompareCount q elem) 0 n
  termination_by sizeOf s

  theorem shapeTraceList_leafCompareCount (path : List Nat) (idx : Nat) (ss : List Shape) :
      (shapeTraceList path idx ss).leafCompareCount = leafCountList ss := by
    cases ss with
    | nil => rfl
    | cons s ss =>
      simp only [shapeTraceList, leafCountList, trace_leafCompareCount_append,
        Trace.leafCompareCount, Nat.add_zero]
      rw [shapeTrace_leafCompareCount (path ++ [idx]) s,
          shapeTraceList_leafCompareCount path (idx + 1) ss]
  termination_by sizeOf ss

  theorem shapeTraceFields_leafCompareCount (path : List Nat) (idx : Nat)
      (fss : List (String × Shape)) :
      (shapeTraceFields path idx fss).leafCompareCount = leafCountFields fss := by
    cases fss with
    | nil => rfl
    | cons ks fss =>
      rcases ks with ⟨_, s⟩
      simp only [shapeTraceFields, leafCountFields, trace_leafCompareCount_append,
        Trace.leafCompareCount, Nat.add_zero]
      rw [shapeTrace_leafCompareCount (path ++ [idx]) s,
          shapeTraceFields_leafCompareCount path (idx + 1) fss]
  termination_by sizeOf fss
end

/-- Every execution of `ctStructEq` visits and compares every single leaf of `s`,
    proving mathematically that no early exit occurs at any nesting depth. -/
theorem ctStructEq_visits_all_leaves {s : Shape} {v1 v2 : Val}
    (h1 : HasShape v1 s) (h2 : HasShape v2 s) :
    (ctStructEq v1 v2).2.leafCompareCount = leafCount s := by
  rw [ctStructEq_trace_eq_shapeTrace h1 h2]
  exact shapeTrace_leafCompareCount [] s

/-! ============================================================================
    Part 5: `@cryptosafe` Straight-Line IR Lowering & Secret-Length Array Gate
    ============================================================================ -/

/-- Low-level IR instruction set for lowered structural equality inside `@cryptosafe`. -/
inductive EqIrInst where
  | initAccZero
  | xorLeafWord     (path : List Nat)
  | xorLeafBool     (path : List Nat)
  | orIntoAcc       (path : List Nat)
  | finalizeIsZero
  | brNeqEarlyExit  (path : List Nat) (target : Nat)
  | brSecretCond    (path : List Nat) (target : Nat)
  deriving DecidableEq, Repr

/-- Predicate: a single IR instruction is permitted inside `@cryptosafe`. -/
def EqIrInst.isCryptoSafe : EqIrInst → Bool
  | .brNeqEarlyExit _ _ => false
  | .brSecretCond _ _ => false
  | _ => true

/-- Static `@cryptosafe` IR gate: rejects any program containing early-exit or secret branches. -/
def verifyCryptoSafeEqIr (prog : List EqIrInst) : Bool :=
  prog.all EqIrInst.isCryptoSafe

theorem verifyCryptoSafeEqIr_append (p1 p2 : List EqIrInst) :
    verifyCryptoSafeEqIr (p1 ++ p2) = (verifyCryptoSafeEqIr p1 && verifyCryptoSafeEqIr p2) := by
  simp [verifyCryptoSafeEqIr, List.all_append]

/-- Unrolled deterministic array IR helper parameterized by the element IR generator. -/
def repeatArrayIr (path : List Nat) (elemIr : List Nat → List EqIrInst) (idx : Nat) :
    Nat → List EqIrInst
  | 0 => []
  | n + 1 => elemIr (path ++ [idx]) ++ repeatArrayIr path elemIr (idx + 1) n

theorem repeatArrayIr_passes_gate (path : List Nat) (elemIr : List Nat → List EqIrInst)
    (helem : ∀ p, verifyCryptoSafeEqIr (elemIr p) = true) (idx n : Nat) :
    verifyCryptoSafeEqIr (repeatArrayIr path elemIr idx n) = true := by
  induction n generalizing idx with
  | zero => rfl
  | succ n ih =>
    simp only [repeatArrayIr, verifyCryptoSafeEqIr_append, helem, ih (idx + 1), Bool.and_self]

theorem repeatArrayIr_length (path : List Nat) (elemIr : List Nat → List EqIrInst)
    (k : Nat) (helem : ∀ p, (elemIr p).length = k) (idx n : Nat) :
    (repeatArrayIr path elemIr idx n).length = n * k := by
  induction n generalizing idx with
  | zero => simp [repeatArrayIr]
  | succ n ih =>
    simp only [repeatArrayIr, List.length_append, helem, ih (idx + 1), Nat.succ_mul, Nat.add_comm]

-- Straight-line compiler lowering of structural equality for `Shape` into `EqIrInst`.
mutual
  def lowerShapeBody (path : List Nat) : Shape → List EqIrInst
    | .word _ => [.xorLeafWord path, .orIntoAcc path]
    | .bool _ => [.xorLeafBool path, .orIntoAcc path]
    | .tuple ss => lowerShapeList path 0 ss
    | .record fss => lowerShapeFields path 0 fss
    | .array n s => repeatArrayIr path (fun p => lowerShapeBody p s) 0 n

  def lowerShapeList (path : List Nat) (idx : Nat) : List Shape → List EqIrInst
    | [] => []
    | s :: ss => lowerShapeBody (path ++ [idx]) s ++ lowerShapeList path (idx + 1) ss

  def lowerShapeFields (path : List Nat) (idx : Nat) : List (String × Shape) → List EqIrInst
    | [] => []
    | (_, s) :: fss => lowerShapeBody (path ++ [idx]) s ++ lowerShapeFields path (idx + 1) fss
end

/-- Complete lowered `@cryptosafe` equality sequence: `initAccZero`, body, `finalizeIsZero`. -/
def lowerShapeToEqIr (s : Shape) : List EqIrInst :=
  [.initAccZero] ++ lowerShapeBody [] s ++ [.finalizeIsZero]

mutual
  theorem lowerShapeBody_passes_gate (path : List Nat) (s : Shape) :
      verifyCryptoSafeEqIr (lowerShapeBody path s) = true := by
    cases s with
    | word _ => rfl
    | bool _ => rfl
    | tuple ss => exact lowerShapeList_passes_gate path 0 ss
    | record fss => exact lowerShapeFields_passes_gate path 0 fss
    | array n elem =>
      exact repeatArrayIr_passes_gate path (fun q => lowerShapeBody q elem)
        (fun q => lowerShapeBody_passes_gate q elem) 0 n
  termination_by sizeOf s

  theorem lowerShapeList_passes_gate (path : List Nat) (idx : Nat) (ss : List Shape) :
      verifyCryptoSafeEqIr (lowerShapeList path idx ss) = true := by
    cases ss with
    | nil => rfl
    | cons s ss =>
      simp only [lowerShapeList, verifyCryptoSafeEqIr_append,
        lowerShapeBody_passes_gate (path ++ [idx]) s,
        lowerShapeList_passes_gate path (idx + 1) ss, Bool.and_self]
  termination_by sizeOf ss

  theorem lowerShapeFields_passes_gate (path : List Nat) (idx : Nat)
      (fss : List (String × Shape)) :
      verifyCryptoSafeEqIr (lowerShapeFields path idx fss) = true := by
    cases fss with
    | nil => rfl
    | cons ks fss =>
      rcases ks with ⟨_, s⟩
      simp only [lowerShapeFields, verifyCryptoSafeEqIr_append,
        lowerShapeBody_passes_gate (path ++ [idx]) s,
        lowerShapeFields_passes_gate path (idx + 1) fss, Bool.and_self]
  termination_by sizeOf fss
end

/-- Every lowered `@cryptosafe` structural equality program passes the static IR gate. -/
theorem lowerShapeToEqIr_passes_gate (s : Shape) :
    verifyCryptoSafeEqIr (lowerShapeToEqIr s) = true := by
  simp only [lowerShapeToEqIr, verifyCryptoSafeEqIr_append, lowerShapeBody_passes_gate]
  rfl

-- Exact instruction count of lowered `@cryptosafe` equality body: `2 * leafCount s`.
mutual
  theorem lowerShapeBody_length (path : List Nat) (s : Shape) :
      (lowerShapeBody path s).length = 2 * leafCount s := by
    cases s with
    | word _ => rfl
    | bool _ => rfl
    | tuple ss => exact lowerShapeList_length path 0 ss
    | record fss => exact lowerShapeFields_length path 0 fss
    | array n elem =>
      simp only [lowerShapeBody, leafCount]
      rw [repeatArrayIr_length path (fun q => lowerShapeBody q elem) (2 * leafCount elem)
            (fun q => lowerShapeBody_length q elem) 0 n]
      rw [Nat.mul_left_comm]
  termination_by sizeOf s

  theorem lowerShapeList_length (path : List Nat) (idx : Nat) (ss : List Shape) :
      (lowerShapeList path idx ss).length = 2 * leafCountList ss := by
    cases ss with
    | nil => rfl
    | cons s ss =>
      simp only [lowerShapeList, leafCountList, List.length_append,
        lowerShapeBody_length (path ++ [idx]) s,
        lowerShapeList_length path (idx + 1) ss, Nat.mul_add]
  termination_by sizeOf ss

  theorem lowerShapeFields_length (path : List Nat) (idx : Nat)
      (fss : List (String × Shape)) :
      (lowerShapeFields path idx fss).length = 2 * leafCountFields fss := by
    cases fss with
    | nil => rfl
    | cons ks fss =>
      rcases ks with ⟨_, s⟩
      simp only [lowerShapeFields, leafCountFields, List.length_append,
        lowerShapeBody_length (path ++ [idx]) s,
        lowerShapeFields_length path (idx + 1) fss, Nat.mul_add]
  termination_by sizeOf fss
end

/-- Closed-form static instruction count for `lowerShapeToEqIr`: `2 * leafCount s + 2`. -/
theorem lowerShapeToEqIr_length (s : Shape) :
    (lowerShapeToEqIr s).length = 2 * leafCount s + 2 := by
  simp only [lowerShapeToEqIr, List.length_append, List.length_singleton,
    lowerShapeBody_length [] s]
  omega

/-- Static type-checker representation where array lengths carry a taint label (`lenLbl`).
    `@cryptosafe` structural equality requires every array length to be `.pub` (public),
    because secret-tainted array lengths leak through loop trip count. -/
inductive TaintedShape where
  | word   (lbl : Label)
  | bool   (lbl : Label)
  | tuple  (elems : List TaintedShape)
  | record (fields : List (String × TaintedShape))
  | array  (lenLbl : Label) (len : Nat) (elem : TaintedShape)

-- `@cryptosafe` schema gate: rejects any compound type containing a secret-length array.
mutual
  def checkShapeCryptoSafe : TaintedShape → Bool
    | .word _ => true
    | .bool _ => true
    | .tuple ss => checkShapeListCryptoSafe ss
    | .record fss => checkShapeFieldsCryptoSafe fss
    | .array .pub _ elem => checkShapeCryptoSafe elem
    | .array .sec _ _ => false

  def checkShapeListCryptoSafe : List TaintedShape → Bool
    | [] => true
    | s :: ss => checkShapeCryptoSafe s && checkShapeListCryptoSafe ss

  def checkShapeFieldsCryptoSafe : List (String × TaintedShape) → Bool
    | [] => true
    | (_, s) :: fss => checkShapeCryptoSafe s && checkShapeFieldsCryptoSafe fss
end

-- Erase verified-public length labels into a lowering `Shape`.
mutual
  def eraseTaintedShape : TaintedShape → Shape
    | .word lbl => .word lbl
    | .bool lbl => .bool lbl
    | .tuple ss => .tuple (eraseTaintedShapeList ss)
    | .record fss => .record (eraseTaintedShapeFields fss)
    | .array _ n elem => .array n (eraseTaintedShape elem)

  def eraseTaintedShapeList : List TaintedShape → List Shape
    | [] => []
    | s :: ss => eraseTaintedShape s :: eraseTaintedShapeList ss

  def eraseTaintedShapeFields : List (String × TaintedShape) → List (String × Shape)
    | [] => []
    | (k, s) :: fss => (k, eraseTaintedShape s) :: eraseTaintedShapeFields fss
end

/-- Soundness of the `@cryptosafe` schema gate: any accepted `TaintedShape` lowers to
    branch-free, early-exit-free constant-time structural equality. -/
theorem checkShapeCryptoSafe_sound {ts : TaintedShape}
    (_hgate : checkShapeCryptoSafe ts = true)
    {v1 v2 v1' v2' : Val}
    (h1 : HasShape v1 (eraseTaintedShape ts))
    (h2 : HasShape v2 (eraseTaintedShape ts))
    (h1' : HasShape v1' (eraseTaintedShape ts))
    (h2' : HasShape v2' (eraseTaintedShape ts)) :
    (ctStructEq v1 v2).2 = (ctStructEq v1' v2').2 ∧
    (ctStructEq v1 v2).2.isConstantTime ∧
    verifyCryptoSafeEqIr (lowerShapeToEqIr (eraseTaintedShape ts)) = true :=
  ⟨ctStructEq_trace_noninterference h1 h2 h1' h2',
   ctStructEq_constant_time h1 h2,
   lowerShapeToEqIr_passes_gate (eraseTaintedShape ts)⟩

/-! ============================================================================
    Part 6: Fail-Closed Negative Controls (Concrete Counterexamples)
    ============================================================================ -/

-- Buggy short-circuiting structural equality (stops on first mismatching element/field).
mutual
  def naiveStructEq (path : List Nat) : Val → Val → Bool × Trace
    | .word w1, .word w2 =>
        (w1 == w2, [.cmpWord path])
    | .bool b1, .bool b2 =>
        (b1 == b2, [.cmpBool path])
    | .tuple vs1, .tuple vs2 =>
        let (ok, tr) := naiveStructEqList path 0 vs1 vs2
        (ok, .enterTuple path vs1.length :: tr)
    | .record fs1, .record fs2 =>
        let (ok, tr) := naiveStructEqFields path 0 fs1 fs2
        (ok, .enterRecord path fs1.length :: tr)
    | .array vs1, .array vs2 =>
        let (ok, tr) := naiveStructEqArray path 0 vs1 vs2
        (ok, .enterArray path vs1.length :: tr)
    | _, _ =>
        (false, [.earlyExit path 0])
  termination_by v1 _ => sizeOf v1

  def naiveStructEqList (path : List Nat) (idx : Nat) : List Val → List Val → Bool × Trace
    | [], [] => (true, [])
    | v1 :: vs1, v2 :: vs2 =>
        let (okHead, trHead) := naiveStructEq (path ++ [idx]) v1 v2
        if okHead then
          let (okTail, trTail) := naiveStructEqList path (idx + 1) vs1 vs2
          (okTail, trHead ++ trTail)
        else
          (false, trHead ++ [.earlyExit path idx])
    | _, _ => (false, [.earlyExit path idx])
  termination_by vs1 _ => sizeOf vs1

  def naiveStructEqFields (path : List Nat) (idx : Nat) :
      List (String × Val) → List (String × Val) → Bool × Trace
    | [], [] => (true, [])
    | (_, v1) :: fs1, (_, v2) :: fs2 =>
        let (okHead, trHead) := naiveStructEq (path ++ [idx]) v1 v2
        if okHead then
          let (okTail, trTail) := naiveStructEqFields path (idx + 1) fs1 fs2
          (okTail, trHead ++ trTail)
        else
          (false, trHead ++ [.earlyExit path idx])
    | _, _ => (false, [.earlyExit path idx])
  termination_by fs1 _ => sizeOf fs1
  decreasing_by all_goals (try subst_vars; simp_wf; first | omega | (have := sizeOf_snd_lt_prod kv1; omega))

  def naiveStructEqArray (path : List Nat) (idx : Nat) : List Val → List Val → Bool × Trace
    | [], [] => (true, [])
    | v1 :: vs1, v2 :: vs2 =>
        let (okHead, trHead) := naiveStructEq (path ++ [idx]) v1 v2
        if okHead then
          let (okTail, trTail) := naiveStructEqArray path (idx + 1) vs1 vs2
          (okTail, [.loadElem path idx] ++ trHead ++ trTail)
        else
          (false, [.loadElem path idx] ++ trHead ++ [.earlyExit path idx])
    | _, _ => (false, [.earlyExit path idx])
  termination_by vs1 _ => sizeOf vs1
end

/-- Buggy branching scalar word equality that branches on the secret comparison outcome. -/
def naiveBranchWordEq (path : List Nat) (w1 w2 : UInt64) : Bool × Trace :=
  if w1 == w2 then
    (true, [.cmpWord path, .secretBranch path true])
  else
    (false, [.cmpWord path, .secretBranch path false])

/-- Negative Control 1: Short-circuiting array equality leaks secret mismatch position
    via trace divergence, shorter execution trace length, and an `.earlyExit` event. -/
theorem neg_control_1_short_circuit_array_leaks :
    ∃ (s : Shape) (a1 a2 b1 b2 : Val),
      HasShape a1 s ∧ HasShape a2 s ∧ HasShape b1 s ∧ HasShape b2 s ∧
      (naiveStructEq [] a1 a2).2 ≠ (naiveStructEq [] b1 b2).2 ∧
      (naiveStructEq [] a1 a2).2.length < (naiveStructEq [] b1 b2).2.length ∧
      ¬ (naiveStructEq [] a1 a2).2.noEarlyExit := by
  refine ⟨.array 2 (.word .sec),
    .array [.word 1, .word 2], .array [.word 9, .word 2],
    .array [.word 1, .word 2], .array [.word 1, .word 2],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, trivial, trivial, trivial⟩
  · exact ⟨rfl, trivial, trivial, trivial⟩
  · exact ⟨rfl, trivial, trivial, trivial⟩
  · exact ⟨rfl, trivial, trivial, trivial⟩
  · simp [naiveStructEq, naiveStructEqArray]
  · simp [naiveStructEq, naiveStructEqArray]
  · intro hno
    exact hno (.earlyExit [] 0) (by simp [naiveStructEq, naiveStructEqArray]) [] 0 rfl

/-- Negative Control 2: Short-circuiting record equality leaks secret field mismatch
    (e.g., 128-bit MAC split into `{ hi, lo }`) via early exit and trace-length timing leak. -/
theorem neg_control_2_short_circuit_record_leaks :
    ∃ (s : Shape) (r1 r2 r1' r2' : Val),
      HasShape r1 s ∧ HasShape r2 s ∧ HasShape r1' s ∧ HasShape r2' s ∧
      (naiveStructEq [] r1 r2).2 ≠ (naiveStructEq [] r1' r2').2 ∧
      (naiveStructEq [] r1 r2).2.length < (naiveStructEq [] r1' r2').2.length ∧
      ¬ (naiveStructEq [] r1 r2).2.noEarlyExit := by
  refine ⟨.record [("hi", .word .sec), ("mid", .word .sec), ("lo", .word .sec)],
    .record [("hi", .word 10), ("mid", .word 20), ("lo", .word 30)],
    .record [("hi", .word 99), ("mid", .word 20), ("lo", .word 30)],
    .record [("hi", .word 10), ("mid", .word 20), ("lo", .word 30)],
    .record [("hi", .word 10), ("mid", .word 20), ("lo", .word 30)],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩
  · exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩
  · exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩
  · exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩
  · simp [naiveStructEq, naiveStructEqFields]
  · simp [naiveStructEq, naiveStructEqFields]
  · intro hno
    exact hno (.earlyExit [] 0) (by simp [naiveStructEq, naiveStructEqFields]) [] 0 rfl

/-- Negative Control 3: Short-circuiting tuple equality leaks secret slot mismatch
    via early exit and trace divergence. -/
theorem neg_control_3_short_circuit_tuple_leaks :
    ∃ (s : Shape) (t1 t2 t1' t2' : Val),
      HasShape t1 s ∧ HasShape t2 s ∧ HasShape t1' s ∧ HasShape t2' s ∧
      (naiveStructEq [] t1 t2).2 ≠ (naiveStructEq [] t1' t2').2 ∧
      ¬ (naiveStructEq [] t1 t2).2.noEarlyExit := by
  refine ⟨.tuple [.word .sec, .bool .sec],
    .tuple [.word 7, .bool true],
    .tuple [.word 8, .bool true],
    .tuple [.word 7, .bool true],
    .tuple [.word 7, .bool true],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨trivial, trivial, trivial⟩
  · exact ⟨trivial, trivial, trivial⟩
  · exact ⟨trivial, trivial, trivial⟩
  · exact ⟨trivial, trivial, trivial⟩
  · simp [naiveStructEq, naiveStructEqList]
  · intro hno
    exact hno (.earlyExit [] 0) (by simp [naiveStructEq, naiveStructEqList]) [] 0 rfl

/-- Negative Control 4: Branching scalar word equality leaks equality outcome via
    `.secretBranch` control-flow divergence. -/
theorem neg_control_4_branching_scalar_leaks :
    ∃ (w1 w2 w1' w2' : UInt64),
      (naiveBranchWordEq [] w1 w2).2 ≠ (naiveBranchWordEq [] w1' w2').2 ∧
      ¬ (naiveBranchWordEq [] w1 w2).2.noSecretBranch := by
  refine ⟨42, 42, 42, 43, by decide, ?_⟩
  intro hno
  exact hno (.secretBranch [] true) (by decide) [] true rfl

/-- Negative Control 5: Secret-length arrays are rejected fail-closed by `checkShapeCryptoSafe`
    and would leak length via trace-length divergence if permitted. -/
theorem neg_control_5_secret_length_array_rejected_and_leaks :
    checkShapeCryptoSafe (.array .sec 2 (.word .sec)) = false ∧
    (shapeTrace [] (.array 1 (.word .sec))).length ≠
      (shapeTrace [] (.array 2 (.word .sec))).length := by
  decide

/-- Negative Control 6: Lowered IR containing an early-exit branch or secret branch is
    rejected fail-closed by `verifyCryptoSafeEqIr`. -/
theorem neg_control_6_ir_gate_rejects_early_exit_and_secret_branch :
    verifyCryptoSafeEqIr [.initAccZero, .xorLeafWord [0], .brNeqEarlyExit [0] 99] = false ∧
    verifyCryptoSafeEqIr [.initAccZero, .xorLeafWord [0], .brSecretCond [0] 99] = false := by
  decide

/-! ============================================================================
    Part 7: Executable `rfl` / `decide` Witnesses (Nested Record / Tuple / Array)
    ============================================================================ -/

/-- Nested cryptographic authentication envelope schema:
    `{ tag: [u64; 2], meta: (u64, bool) }` where tag words and metadata key are `#secret`. -/
def authEnvelopeShape : Shape :=
  .record [
    ("tag", .array 2 (.word .sec)),
    ("meta", .tuple [.word .sec, .bool .pub])
  ]

def envA : Val :=
  .record [
    ("tag", .array [.word 0xDEADBEEF, .word 0xCAFEBABE]),
    ("meta", .tuple [.word 0x12345678, .bool true])
  ]

def envB_mismatchFirst : Val :=
  .record [
    ("tag", .array [.word 0x00000000, .word 0xCAFEBABE]),
    ("meta", .tuple [.word 0x12345678, .bool true])
  ]

def envC_mismatchLast : Val :=
  .record [
    ("tag", .array [.word 0xDEADBEEF, .word 0xCAFEBABE]),
    ("meta", .tuple [.word 0x12345678, .bool false])
  ]

theorem witness_equal_returns_true : (ctStructEq envA envA).1 = true := by
  simp [ctStructEq, ctDiffEval, ctDiffEvalFields, ctDiffEvalArray, ctDiffEvalList,
    ctDiffWord, ctDiffBool, ctBoolWord, ctCombineDiff, envA]

theorem witness_mismatch_first_returns_false : (ctStructEq envA envB_mismatchFirst).1 = false := by
  simp [ctStructEq, ctDiffEval, ctDiffEvalFields, ctDiffEvalArray, ctDiffEvalList,
    ctDiffWord, ctDiffBool, ctBoolWord, ctCombineDiff, envA, envB_mismatchFirst]

theorem witness_mismatch_last_returns_false : (ctStructEq envA envC_mismatchLast).1 = false := by
  simp [ctStructEq, ctDiffEval, ctDiffEvalFields, ctDiffEvalArray, ctDiffEvalList,
    ctDiffWord, ctDiffBool, ctBoolWord, ctCombineDiff, envA, envC_mismatchLast]

theorem witness_bit_equal_returns_one : (ctStructEqBit envA envA).1 = 1 := by
  simp [ctStructEqBit, ctDiffEval, ctDiffEvalFields, ctDiffEvalArray, ctDiffEvalList,
    ctDiffWord, ctDiffBool, ctBoolWord, ctCombineDiff, ctIsZeroBit, envA]

theorem witness_bit_mismatch_returns_zero : (ctStructEqBit envA envB_mismatchFirst).1 = 0 := by
  simp [ctStructEqBit, ctDiffEval, ctDiffEvalFields, ctDiffEvalArray, ctDiffEvalList,
    ctDiffWord, ctDiffBool, ctBoolWord, ctCombineDiff, ctIsZeroBit, envA, envB_mismatchFirst]
  decide

/-- Executable trace-equality witness: equal, first-leaf mismatch, and last-leaf mismatch
    all produce the EXACT same microarchitectural trace and leaf comparison count (`4`). -/
theorem witness_nested_traces_identical :
    (ctStructEq envA envA).2 = (ctStructEq envA envB_mismatchFirst).2 ∧
    (ctStructEq envA envA).2 = (ctStructEq envA envC_mismatchLast).2 ∧
    (ctStructEq envA envA).2.leafCompareCount = 4 := by
  simp [ctStructEq, ctDiffEval, ctDiffEvalFields, ctDiffEvalArray, ctDiffEvalList,
    Trace.leafCompareCount, envA, envB_mismatchFirst, envC_mismatchLast]

/-- Executable IR gate witness on the nested authentication envelope schema. -/
theorem witness_nested_ir_gate :
    verifyCryptoSafeEqIr (lowerShapeToEqIr authEnvelopeShape) = true ∧
    (lowerShapeToEqIr authEnvelopeShape).length = 10 := by
  decide

end ZedVerify.CryptoSecretStructEqConstTimeSound
