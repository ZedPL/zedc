/-
  ZedPL v0.9.1 — `@cryptosafe` Structural Equality Taint Soundness (S80 Prevention)
  Zero-trust Lean 4 formal proof (`--trust=0 -DwarningAsError=true`).

  Models ZedPL's v0.9.1 `@cryptosafe` structural equality lowering and recursive
  per-field `#secret` taint propagation for arbitrary-arity and arbitrarily nested
  structs, proving that comparing any struct containing a secret field executes in
  strict constant-time without secret-dependent early exit (preventing audit S80).

  Core safety guarantees proved with pure constructive kernel checking:
    1. Security lattice (`SecLabel`: `pub ⊑ sec`) with join-semilattice laws.
    2. Arbitrary-arity, arbitrarily nested struct schemas (`FieldTy`), concrete
       values (`FieldVal`), and well-typedness (`HasType`).
    3. Exact equivalence between recursive taint computation (`taintOf ty = .sec`)
       and inductive secret containment (`ContainsSecret ty`), including propagation
       from any field position or nested sub-struct.
    4. Exact functional correctness of branchless XOR-OR constant-time equality
       (`ctStructEq`): `diffAcc = 0 ↔ v1 = v2` for all well-typed values.
    5. Trace non-interference & constant-time execution: for any well-typed pairs
       `(v1, v2)` and `(w1, w2)` of schema `ty`, `ctStructEq` emits the exact
       value-independent trace `List.replicate (leafCount ty) .cmpWord`, with zero
       branch events and constant step count `leafCount ty`.
    6. End-to-end S80 prevention (`lowerStructEq_secret_no_early_exit`): comparing
       any struct containing a secret field always lowers to constant-time execution
       (no early exit), preserves exact equality semantics, and taints the boolean
       result as `.sec` so `@cryptosafe` statically rejects branching on it.
    7. Low-equivalence non-interference (`LowEq`) and negative-control counterexamples
       proving both that short-circuiting equality leaks secrets via early exit and
       that non-recursive taint checks miss nested secret fields.

  Zero external dependencies (pure Lean 4 `Init` only; total constructive proofs).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/cryptosafe_struct_eq_s80_proof.lean
-/

namespace ZedVerify.CryptosafeStructEqS80

/-! ## Section 1: Security Lattice (`pub ⊑ sec`) -/

/-- Two-point information-flow security label for `@cryptosafe` taint analysis. -/
inductive SecLabel where
  | pub
  | sec
  deriving DecidableEq, Repr

/-- Lattice join (least upper bound): secret dominates public. -/
def SecLabel.join : SecLabel → SecLabel → SecLabel
  | .pub, l => l
  | .sec, _ => .sec

/-- Lattice partial order (`pub ⊑ sec`). -/
def SecLabel.le : SecLabel → SecLabel → Prop
  | .pub, _    => True
  | .sec, .sec => True
  | .sec, .pub => False

instance : LE SecLabel := ⟨SecLabel.le⟩

theorem secLabel_join_comm (a b : SecLabel) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem secLabel_join_assoc (a b c : SecLabel) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem secLabel_join_idem (a : SecLabel) : a.join a = a := by
  cases a <;> rfl

theorem secLabel_join_eq_pub_iff (a b : SecLabel) :
    a.join b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [SecLabel.join]

theorem secLabel_join_eq_sec_iff (a b : SecLabel) :
    a.join b = .sec ↔ a = .sec ∨ b = .sec := by
  cases a <;> cases b <;> simp [SecLabel.join]

theorem secLabel_le_refl (a : SecLabel) : a ≤ a := by
  cases a <;> trivial

theorem secLabel_le_trans {a b c : SecLabel} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all [LE.le, SecLabel.le]

/-! ## Section 2: Arbitrary-Arity & Nested Struct Types, Values, and Typing -/

/-- Structural field type supporting scalars, pairs, and arbitrary-arity nested records. -/
inductive FieldTy where
  | scalar (lbl : SecLabel)
  | pair   (fst snd : FieldTy)
  | record (fields : List FieldTy)
  deriving Repr

/-- Concrete runtime value matching a `FieldTy` schema. -/
inductive FieldVal where
  | scalar (w : UInt64)
  | pair   (fst snd : FieldVal)
  | record (fields : List FieldVal)
  deriving Repr

mutual
  /-- Well-typedness relation `HasType v ty` ensuring `v` conforms to schema `ty`. -/
  inductive HasType : FieldVal → FieldTy → Prop where
    | scalar {w : UInt64} {lbl : SecLabel} :
        HasType (.scalar w) (.scalar lbl)
    | pair {v1 v2 : FieldVal} {t1 t2 : FieldTy} :
        HasType v1 t1 → HasType v2 t2 → HasType (.pair v1 v2) (.pair t1 t2)
    | record {vs : List FieldVal} {ts : List FieldTy} :
        HasTypeList vs ts → HasType (.record vs) (.record ts)

  /-- Element-wise well-typedness for record field lists. -/
  inductive HasTypeList : List FieldVal → List FieldTy → Prop where
    | nil : HasTypeList [] []
    | cons {v : FieldVal} {t : FieldTy} {vs : List FieldVal} {ts : List FieldTy} :
        HasType v t → HasTypeList vs ts → HasTypeList (v :: vs) (t :: ts)
end

/-! ## Section 3: Recursive Taint Propagation & Secret-Containment Equivalence -/

mutual
  /-- Recursive structural taint summary: `.sec` iff any leaf scalar is `.sec`. -/
  def taintOf : FieldTy → SecLabel
    | .scalar lbl  => lbl
    | .pair t1 t2  => (taintOf t1).join (taintOf t2)
    | .record ts   => taintOfList ts

  /-- Recursive taint join across a list of struct field types. -/
  def taintOfList : List FieldTy → SecLabel
    | []      => .pub
    | t :: ts => (taintOf t).join (taintOfList ts)
end

mutual
  /-- Inductive specification of whether a type contains a `#secret` field at any depth. -/
  inductive ContainsSecret : FieldTy → Prop where
    | scalarSec : ContainsSecret (.scalar .sec)
    | pairLeft  {t1 t2 : FieldTy} : ContainsSecret t1 → ContainsSecret (.pair t1 t2)
    | pairRight {t1 t2 : FieldTy} : ContainsSecret t2 → ContainsSecret (.pair t1 t2)
    | record    {ts : List FieldTy} : ListContainsSecret ts → ContainsSecret (.record ts)

  /-- Inductive specification of whether a list of field types contains a `#secret` field. -/
  inductive ListContainsSecret : List FieldTy → Prop where
    | head {t : FieldTy} {ts : List FieldTy} :
        ContainsSecret t → ListContainsSecret (t :: ts)
    | tail {t : FieldTy} {ts : List FieldTy} :
        ListContainsSecret ts → ListContainsSecret (t :: ts)
end

mutual
  /-- Exact soundness and completeness of `taintOf` relative to `ContainsSecret`. -/
  theorem taintOf_eq_sec_iff_containsSecret :
      ∀ (ty : FieldTy), taintOf ty = .sec ↔ ContainsSecret ty
    | .scalar .pub => by
        constructor
        · intro h; cases h
        · intro h; cases h
    | .scalar .sec => by
        constructor
        · intro _; exact .scalarSec
        · intro _; rfl
    | .pair t1 t2 => by
        have ih1 := taintOf_eq_sec_iff_containsSecret t1
        have ih2 := taintOf_eq_sec_iff_containsSecret t2
        constructor
        · intro h
          rw [taintOf, secLabel_join_eq_sec_iff] at h
          cases h with
          | inl h1 => exact .pairLeft (ih1.mp h1)
          | inr h2 => exact .pairRight (ih2.mp h2)
        · intro h
          cases h with
          | pairLeft h1 =>
              rw [taintOf, secLabel_join_eq_sec_iff]
              exact Or.inl (ih1.mpr h1)
          | pairRight h2 =>
              rw [taintOf, secLabel_join_eq_sec_iff]
              exact Or.inr (ih2.mpr h2)
    | .record ts => by
        have ih := taintOfList_eq_sec_iff_listContainsSecret ts
        constructor
        · intro h
          exact .record (ih.mp h)
        · intro h
          cases h with
          | record hts => exact ih.mpr hts

  /-- List-level equivalence between `taintOfList` and `ListContainsSecret`. -/
  theorem taintOfList_eq_sec_iff_listContainsSecret :
      ∀ (ts : List FieldTy), taintOfList ts = .sec ↔ ListContainsSecret ts
    | [] => by
        constructor
        · intro h; cases h
        · intro h; cases h
    | t :: ts => by
        have ihHead := taintOf_eq_sec_iff_containsSecret t
        have ihTail := taintOfList_eq_sec_iff_listContainsSecret ts
        constructor
        · intro h
          rw [taintOfList, secLabel_join_eq_sec_iff] at h
          cases h with
          | inl h1 => exact .head (ihHead.mp h1)
          | inr h2 => exact .tail (ihTail.mp h2)
        · intro h
          cases h with
          | head h1 =>
              rw [taintOfList, secLabel_join_eq_sec_iff]
              exact Or.inl (ihHead.mpr h1)
          | tail h2 =>
              rw [taintOfList, secLabel_join_eq_sec_iff]
              exact Or.inr (ihTail.mpr h2)
end

/-- Complementary characterization: `taintOf ty = .pub` iff `ty` contains no secret field. -/
theorem taintOf_eq_pub_iff_not_containsSecret (ty : FieldTy) :
    taintOf ty = .pub ↔ ¬ ContainsSecret ty := by
  have h := taintOf_eq_sec_iff_containsSecret ty
  cases ht : taintOf ty with
  | pub =>
      constructor
      · intro _ hc
        have hsec := h.mpr hc
        rw [ht] at hsec
        cases hsec
      · intro _; rfl
  | sec =>
      constructor
      · intro hcontra; cases hcontra
      · intro hnot
        exact False.elim (hnot (h.mp ht))

/-- Membership helper: any secret field anywhere in a record list witnesses `ListContainsSecret`. -/
theorem mem_containsSecret_implies_listContainsSecret {f : FieldTy} {fs : List FieldTy}
    (hmem : f ∈ fs) (hsec : ContainsSecret f) : ListContainsSecret fs := by
  induction fs with
  | nil => cases hmem
  | cons hd tl ih =>
      cases hmem with
      | head => exact .head hsec
      | tail _ htl => exact .tail (ih htl)

/-- Theorem: Any struct containing a secret field at any position is tainted `.sec`. -/
theorem record_secret_field_taints_struct {f : FieldTy} {fs : List FieldTy}
    (hmem : f ∈ fs) (hsec : ContainsSecret f) :
    taintOf (.record fs) = .sec :=
  (taintOf_eq_sec_iff_containsSecret (.record fs)).mpr
    (.record (mem_containsSecret_implies_listContainsSecret hmem hsec))

mutual
  /-- Number of scalar leaf comparisons required by schema `ty`. -/
  def leafCount : FieldTy → Nat
    | .scalar _   => 1
    | .pair t1 t2 => leafCount t1 + leafCount t2
    | .record ts  => leafCountList ts

  /-- Total scalar leaf comparisons across a list of struct field schemas. -/
  def leafCountList : List FieldTy → Nat
    | []      => 0
    | t :: ts => leafCount t + leafCountList ts
end

/-! ## Section 4: Execution Trace Model (Constant-Time vs. Short-Circuiting) -/

/-- Observable microarchitectural execution events relevant to timing side-channels. -/
inductive TraceEvent where
  | cmpWord                     -- Constant-time XOR + OR-accumulate of one 64-bit word
  | branchEq (taken : Bool)     -- Conditional branch on field equality (early-exit leak!)
  deriving DecidableEq, Repr

/-- Execution trace of a structural equality evaluation. -/
abbrev Trace := List TraceEvent

/-- Predicate asserting that a trace contains zero conditional branch events. -/
def isConstantTimeTrace : Trace → Bool
  | [] => true
  | .cmpWord :: rest => isConstantTimeTrace rest
  | .branchEq _ :: _ => false

theorem isConstantTimeTrace_append (t1 t2 : Trace) :
    isConstantTimeTrace (t1 ++ t2) = (isConstantTimeTrace t1 && isConstantTimeTrace t2) := by
  induction t1 with
  | nil => simp [isConstantTimeTrace]
  | cons e rest ih =>
      cases e with
      | cmpWord => simp [isConstantTimeTrace, ih]
      | branchEq b => simp [isConstantTimeTrace]

theorem isConstantTimeTrace_replicate_cmpWord (n : Nat) :
    isConstantTimeTrace (List.replicate n .cmpWord) = true := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate, isConstantTimeTrace, ih]

theorem replicate_append {α : Type} (m n : Nat) (x : α) :
    List.replicate m x ++ List.replicate n x = List.replicate (m + n) x := by
  induction m with
  | zero => simp [List.replicate]
  | succ k ih =>
      rw [Nat.succ_add]
      simp [List.replicate, ih]

/-! ## Section 5: Bitwise Word Algebra for Branchless XOR-OR Accumulation -/

/-- Bitwise XOR of two `UInt64` words is zero iff the words are identical. -/
theorem uint64_xor_eq_zero_iff (a b : UInt64) : (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    have hbv : a.toBitVec ^^^ b.toBitVec = 0 := congrArg UInt64.toBitVec h
    have heq : a.toBitVec = b.toBitVec := BitVec.xor_eq_zero_iff.mp hbv
    exact UInt64.toBitVec_inj.mp heq
  · intro h
    subst h
    apply UInt64.toBitVec_inj.mp
    exact BitVec.xor_self

/-- Bitwise OR of two `UInt64` words is zero iff both words are zero. -/
theorem uint64_or_eq_zero_iff (a b : UInt64) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hbv : a.toBitVec ||| b.toBitVec = 0 := congrArg UInt64.toBitVec h
    have hpair : a.toBitVec = 0 ∧ b.toBitVec = 0 := BitVec.or_eq_zero_iff.mp hbv
    exact ⟨UInt64.toBitVec_inj.mp hpair.1, UInt64.toBitVec_inj.mp hpair.2⟩
  · rintro ⟨ha, hb⟩
    subst ha
    subst hb
    rfl

/-! ## Section 6: Constant-Time Structural Equality (`ctStructEq`) -/

mutual
  /-- Branchless constant-time structural equality returning `(diffMask, trace)`.
      Visits every scalar leaf in deterministic schema order with zero early exits. -/
  def ctStructEq : FieldVal → FieldVal → UInt64 × Trace
    | .scalar a, .scalar b =>
        (a ^^^ b, [.cmpWord])
    | .pair a1 a2, .pair b1 b2 =>
        let (d1, tr1) := ctStructEq a1 b1
        let (d2, tr2) := ctStructEq a2 b2
        (d1 ||| d2, tr1 ++ tr2)
    | .record xs, .record ys =>
        ctStructEqList xs ys
    | _, _ =>
        -- Unreachable for well-typed pairs of identical schema; fail-closed non-zero diff.
        (1, [])

  /-- Branchless constant-time field-list equality accumulating all field diffs via OR. -/
  def ctStructEqList : List FieldVal → List FieldVal → UInt64 × Trace
    | [], [] => (0, [])
    | x :: xs, y :: ys =>
        let (dHead, trHead) := ctStructEq x y
        let (dTail, trTail) := ctStructEqList xs ys
        (dHead ||| dTail, trHead ++ trTail)
    | _, _ => (1, [])
end

/-- Boolean result extracted from the final accumulated XOR-OR diff mask. -/
def ctStructEqBool (v1 v2 : FieldVal) : Bool :=
  (ctStructEq v1 v2).1 == 0

mutual
  /-- Exact functional correctness: `ctStructEq` diff mask is `0` iff `v1 = v2`. -/
  theorem ctStructEq_diff_zero_iff_eq {v1 v2 : FieldVal} {ty : FieldTy}
      (h1 : HasType v1 ty) (h2 : HasType v2 ty) :
      (ctStructEq v1 v2).1 = 0 ↔ v1 = v2 := by
    cases h1 with
    | scalar =>
        cases h2 with
        | scalar =>
            simp only [ctStructEq]
            rw [uint64_xor_eq_zero_iff]
            constructor
            · intro hw; rw [hw]
            · intro hv; cases hv; rfl
    | pair h1a h1b =>
        cases h2 with
        | pair h2a h2b =>
            simp only [ctStructEq]
            rw [uint64_or_eq_zero_iff]
            rw [ctStructEq_diff_zero_iff_eq h1a h2a, ctStructEq_diff_zero_iff_eq h1b h2b]
            constructor
            · rintro ⟨ha, hb⟩; rw [ha, hb]
            · intro hp; cases hp; exact ⟨rfl, rfl⟩
    | record h1l =>
        cases h2 with
        | record h2l =>
            simp only [ctStructEq]
            rw [ctStructEqList_diff_zero_iff_eq h1l h2l]
            constructor
            · intro hl; rw [hl]
            · intro hr; cases hr; rfl

  /-- List-level functional correctness for `ctStructEqList`. -/
  theorem ctStructEqList_diff_zero_iff_eq {vs1 vs2 : List FieldVal} {ts : List FieldTy}
      (h1 : HasTypeList vs1 ts) (h2 : HasTypeList vs2 ts) :
      (ctStructEqList vs1 vs2).1 = 0 ↔ vs1 = vs2 := by
    cases h1 with
    | nil =>
        cases h2 with
        | nil => simp [ctStructEqList]
    | cons h1h h1t =>
        cases h2 with
        | cons h2h h2t =>
            simp only [ctStructEqList]
            rw [uint64_or_eq_zero_iff]
            rw [ctStructEq_diff_zero_iff_eq h1h h2h, ctStructEqList_diff_zero_iff_eq h1t h2t]
            constructor
            · rintro ⟨hh, ht⟩; rw [hh, ht]
            · intro hc; cases hc; exact ⟨rfl, rfl⟩
end

/-- Boolean functional correctness corollary for `ctStructEqBool`. -/
theorem ctStructEqBool_true_iff_eq {v1 v2 : FieldVal} {ty : FieldTy}
    (h1 : HasType v1 ty) (h2 : HasType v2 ty) :
    ctStructEqBool v1 v2 = true ↔ v1 = v2 := by
  unfold ctStructEqBool
  rw [beq_iff_eq]
  exact ctStructEq_diff_zero_iff_eq h1 h2

mutual
  /-- Exact schema-determined trace theorem: `ctStructEq` ALWAYS produces
      `List.replicate (leafCount ty) .cmpWord`, independent of runtime values. -/
  theorem ctStructEq_trace_eq_replicate {v1 v2 : FieldVal} {ty : FieldTy}
      (h1 : HasType v1 ty) (h2 : HasType v2 ty) :
      (ctStructEq v1 v2).2 = List.replicate (leafCount ty) .cmpWord := by
    cases h1 with
    | scalar =>
        cases h2 with
        | scalar => rfl
    | pair h1a h1b =>
        cases h2 with
        | pair h2a h2b =>
            simp only [ctStructEq, leafCount]
            rw [ctStructEq_trace_eq_replicate h1a h2a, ctStructEq_trace_eq_replicate h1b h2b]
            exact replicate_append (leafCount _) (leafCount _) TraceEvent.cmpWord
    | record h1l =>
        cases h2 with
        | record h2l =>
            simp only [ctStructEq, leafCount]
            exact ctStructEqList_trace_eq_replicate h1l h2l

  /-- List-level schema-determined trace theorem for `ctStructEqList`. -/
  theorem ctStructEqList_trace_eq_replicate {vs1 vs2 : List FieldVal} {ts : List FieldTy}
      (h1 : HasTypeList vs1 ts) (h2 : HasTypeList vs2 ts) :
      (ctStructEqList vs1 vs2).2 = List.replicate (leafCountList ts) .cmpWord := by
    cases h1 with
    | nil =>
        cases h2 with
        | nil => rfl
    | cons h1h h1t =>
        cases h2 with
        | cons h2h h2t =>
            simp only [ctStructEqList, leafCountList]
            rw [ctStructEq_trace_eq_replicate h1h h2h, ctStructEqList_trace_eq_replicate h1t h2t]
            exact replicate_append (leafCount _) (leafCountList _) TraceEvent.cmpWord
end

/-- Constant-time trace property: `ctStructEq` emits zero conditional branches. -/
theorem ctStructEq_trace_is_constant_time {v1 v2 : FieldVal} {ty : FieldTy}
    (h1 : HasType v1 ty) (h2 : HasType v2 ty) :
    isConstantTimeTrace (ctStructEq v1 v2).2 = true := by
  rw [ctStructEq_trace_eq_replicate h1 h2]
  exact isConstantTimeTrace_replicate_cmpWord (leafCount ty)

/-- Constant step count: `ctStructEq` always executes exactly `leafCount ty` word comparisons. -/
theorem ctStructEq_steps_constant {v1 v2 : FieldVal} {ty : FieldTy}
    (h1 : HasType v1 ty) (h2 : HasType v2 ty) :
    (ctStructEq v1 v2).2.length = leafCount ty := by
  rw [ctStructEq_trace_eq_replicate h1 h2, List.length_replicate]

/-- Full trace non-interference: any two pairs of well-typed values of schema `ty`
    produce bit-for-bit identical execution traces under `ctStructEq`. -/
theorem ctStructEq_trace_noninterference {v1 v2 w1 w2 : FieldVal} {ty : FieldTy}
    (hv1 : HasType v1 ty) (hv2 : HasType v2 ty)
    (hw1 : HasType w1 ty) (hw2 : HasType w2 ty) :
    (ctStructEq v1 v2).2 = (ctStructEq w1 w2).2 := by
  rw [ctStructEq_trace_eq_replicate hv1 hv2, ctStructEq_trace_eq_replicate hw1 hw2]

/-! ## Section 7: Short-Circuiting Structural Equality & ZedPL v0.9.1 Lowering -/

mutual
  /-- Vulnerable short-circuiting structural equality (pre-S80 lowering for non-secret structs):
      emits `.branchEq` and exits immediately on the first mismatching field. -/
  def shortCircuitEq : FieldVal → FieldVal → Bool × Trace
    | .scalar a, .scalar b =>
        let eq := a == b
        (eq, [.cmpWord, .branchEq eq])
    | .pair a1 a2, .pair b1 b2 =>
        let (eq1, tr1) := shortCircuitEq a1 b1
        if eq1 then
          let (eq2, tr2) := shortCircuitEq a2 b2
          (eq2, tr1 ++ tr2)
        else
          (false, tr1)
    | .record xs, .record ys =>
        shortCircuitEqList xs ys
    | _, _ =>
        (false, [])

  /-- Short-circuiting field-list comparison that exits early on the first mismatch. -/
  def shortCircuitEqList : List FieldVal → List FieldVal → Bool × Trace
    | [], [] => (true, [])
    | x :: xs, y :: ys =>
        let (eqH, trH) := shortCircuitEq x y
        if eqH then
          let (eqT, trT) := shortCircuitEqList xs ys
          (eqT, trH ++ trT)
        else
          (false, trH)
    | _, _ => (false, [])
end

/-- Outcome of ZedPL's v0.9.1 structural equality lowering, carrying the boolean value,
    its propagated security label, and its observable execution trace. -/
structure StructEqOutcome where
  result   : Bool
  resLabel : SecLabel
  trace    : Trace
  deriving DecidableEq, Repr

/-- ZedPL v0.9.1 structural equality dispatcher (S80-hardened):
    - Inside `@cryptosafe` OR whenever `taintOf ty = .sec`, MUST lower to branchless
      constant-time `ctStructEq` with zero early exits.
    - Propagates `taintOf ty` onto the resulting boolean so callers cannot branch on
      a secret-tainted comparison result inside `@cryptosafe`. -/
def lowerStructEq (inCryptosafe : Bool) (ty : FieldTy) (lhs rhs : FieldVal) : StructEqOutcome :=
  let lbl := taintOf ty
  if inCryptosafe || (lbl == .sec) then
    let (diff, tr) := ctStructEq lhs rhs
    { result := diff == 0, resLabel := lbl, trace := tr }
  else
    let (eq, tr) := shortCircuitEq lhs rhs
    { result := eq, resLabel := lbl, trace := tr }

/-- Static `@cryptosafe` branch guard: rejects branching on any `.sec`-labeled condition. -/
def checkCryptosafeBranch (condLabel : SecLabel) : Bool :=
  match condLabel with
  | .pub => true
  | .sec => false

/-! ## Section 8: Main S80 Prevention & `@cryptosafe` Soundness Theorems -/

/-- Main S80 Prevention Theorem: comparing ANY struct containing a secret field
    (at any nesting depth or field position, regardless of `inCryptosafe`) executes
    in strict constant-time without secret-dependent early exit, preserves exact
    equality semantics, and marks the comparison result `.sec`. -/
theorem lowerStructEq_secret_no_early_exit
    (inCryptosafe : Bool) {ty : FieldTy} (hsec : ContainsSecret ty)
    {v1 v2 w1 w2 : FieldVal}
    (hv1 : HasType v1 ty) (hv2 : HasType v2 ty)
    (hw1 : HasType w1 ty) (hw2 : HasType w2 ty) :
    let o1 := lowerStructEq inCryptosafe ty v1 v2
    let o2 := lowerStructEq inCryptosafe ty w1 w2
    o1.trace = o2.trace ∧
    isConstantTimeTrace o1.trace = true ∧
    o1.trace.length = leafCount ty ∧
    (o1.result = true ↔ v1 = v2) ∧
    o1.resLabel = .sec := by
  have ht : taintOf ty = .sec := (taintOf_eq_sec_iff_containsSecret ty).mpr hsec
  simp only [lowerStructEq, ht, beq_self_eq_true, Bool.or_true, ite_true]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · exact ctStructEq_trace_noninterference hv1 hv2 hw1 hw2
  · exact ctStructEq_trace_is_constant_time hv1 hv2
  · exact ctStructEq_steps_constant hv1 hv2
  · rw [beq_iff_eq]
    exact ctStructEq_diff_zero_iff_eq hv1 hv2

/-- Inside `@cryptosafe`, structural equality on ANY well-typed schema `ty` (even all-public)
    executes in constant time with trace `List.replicate (leafCount ty) .cmpWord`. -/
theorem cryptosafe_always_constant_time {ty : FieldTy} {v1 v2 : FieldVal}
    (h1 : HasType v1 ty) (h2 : HasType v2 ty) :
    let o := lowerStructEq true ty v1 v2
    o.trace = List.replicate (leafCount ty) .cmpWord ∧
    isConstantTimeTrace o.trace = true ∧
    (o.result = true ↔ v1 = v2) := by
  simp only [lowerStructEq, Bool.true_or, ite_true]
  refine ⟨?_, ?_, ?_⟩
  · exact ctStructEq_trace_eq_replicate h1 h2
  · exact ctStructEq_trace_is_constant_time h1 h2
  · rw [beq_iff_eq]
    exact ctStructEq_diff_zero_iff_eq h1 h2

/-- Downstream S80 Closure: `@cryptosafe` statically rejects branching on the boolean
    result of comparing any struct containing a secret field. -/
theorem cryptosafe_rejects_branch_on_secret_struct_eq
    (inCryptosafe : Bool) {ty : FieldTy} (hsec : ContainsSecret ty) (lhs rhs : FieldVal) :
    checkCryptosafeBranch (lowerStructEq inCryptosafe ty lhs rhs).resLabel = false := by
  have ht : taintOf ty = .sec := (taintOf_eq_sec_iff_containsSecret ty).mpr hsec
  simp [lowerStructEq, ht, checkCryptosafeBranch]

/-! ## Section 9: Per-Field Low-Equivalence (`LowEq`) & Timing Non-Interference -/

mutual
  /-- Two values are low-equivalent at schema `ty` iff they agree on every `.pub` leaf
      while `.sec` leaves may hold arbitrary values. -/
  inductive LowEq : FieldTy → FieldVal → FieldVal → Prop where
    | scalarPub {w : UInt64} :
        LowEq (.scalar .pub) (.scalar w) (.scalar w)
    | scalarSec {w1 w2 : UInt64} :
        LowEq (.scalar .sec) (.scalar w1) (.scalar w2)
    | pair {t1 t2 : FieldTy} {a1 a2 b1 b2 : FieldVal} :
        LowEq t1 a1 b1 → LowEq t2 a2 b2 → LowEq (.pair t1 t2) (.pair a1 a2) (.pair b1 b2)
    | record {ts : List FieldTy} {xs ys : List FieldVal} :
        LowEqList ts xs ys → LowEq (.record ts) (.record xs) (.record ys)

  /-- Element-wise low-equivalence for record field lists. -/
  inductive LowEqList : List FieldTy → List FieldVal → List FieldVal → Prop where
    | nil : LowEqList [] [] []
    | cons {t : FieldTy} {ts : List FieldTy} {x y : FieldVal} {xs ys : List FieldVal} :
        LowEq t x y → LowEqList ts xs ys → LowEqList (t :: ts) (x :: xs) (y :: ys)
end

mutual
  /-- Low-equivalence implies well-typedness of both values. -/
  theorem lowEq_hasType {ty : FieldTy} {v1 v2 : FieldVal} (h : LowEq ty v1 v2) :
      HasType v1 ty ∧ HasType v2 ty := by
    cases h with
    | scalarPub => exact ⟨.scalar, .scalar⟩
    | scalarSec => exact ⟨.scalar, .scalar⟩
    | pair h1 h2 =>
        let ⟨h1l, h1r⟩ := lowEq_hasType h1
        let ⟨h2l, h2r⟩ := lowEq_hasType h2
        exact ⟨.pair h1l h2l, .pair h1r h2r⟩
    | record hl =>
        let ⟨hll, hlr⟩ := lowEqList_hasType hl
        exact ⟨.record hll, .record hlr⟩

  /-- List-level `LowEqList` implies `HasTypeList` on both lists. -/
  theorem lowEqList_hasType {ts : List FieldTy} {xs ys : List FieldVal} (h : LowEqList ts xs ys) :
      HasTypeList xs ts ∧ HasTypeList ys ts := by
    cases h with
    | nil => exact ⟨.nil, .nil⟩
    | cons hh ht =>
        let ⟨hhl, hhr⟩ := lowEq_hasType hh
        let ⟨htl, htr⟩ := lowEqList_hasType ht
        exact ⟨.cons hhl htl, .cons hhr htr⟩
end

mutual
  /-- When a struct schema is completely public (`taintOf ty = .pub`),
      low-equivalence collapses to exact concrete value equality. -/
  theorem lowEq_pub_implies_eq {ty : FieldTy} {v1 v2 : FieldVal}
      (hpub : taintOf ty = .pub) (h : LowEq ty v1 v2) : v1 = v2 := by
    cases h with
    | scalarPub => rfl
    | scalarSec => cases hpub
    | pair h1 h2 =>
        rw [taintOf, secLabel_join_eq_pub_iff] at hpub
        rw [lowEq_pub_implies_eq hpub.1 h1, lowEq_pub_implies_eq hpub.2 h2]
    | record hl =>
        rw [lowEqList_pub_implies_eq hpub hl]

  /-- List-level public low-equivalence implies list equality. -/
  theorem lowEqList_pub_implies_eq {ts : List FieldTy} {xs ys : List FieldVal}
      (hpub : taintOfList ts = .pub) (h : LowEqList ts xs ys) : xs = ys := by
    cases h with
    | nil => rfl
    | cons hh ht =>
        rw [taintOfList, secLabel_join_eq_pub_iff] at hpub
        rw [lowEq_pub_implies_eq hpub.1 hh, lowEqList_pub_implies_eq hpub.2 ht]
end

/-- End-to-end Low-Equivalence Timing Non-Interference:
    for any schema `ty` and any low-equivalent pairs `(lhs1, lhs2)` and `(rhs1, rhs2)`,
    `lowerStructEq` produces bit-for-bit identical execution traces (even when
    `inCryptosafe = false`, because either `ty` is all-public so the inputs are identical,
    or `ty` contains a secret field so `lowerStructEq` enforces `ctStructEq`). -/
theorem lowerStructEq_lowEq_trace_noninterference
    (inCryptosafe : Bool) {ty : FieldTy} {lhs1 lhs2 rhs1 rhs2 : FieldVal}
    (hl : LowEq ty lhs1 lhs2) (hr : LowEq ty rhs1 rhs2) :
    (lowerStructEq inCryptosafe ty lhs1 rhs1).trace =
    (lowerStructEq inCryptosafe ty lhs2 rhs2).trace := by
  cases ht : taintOf ty with
  | pub =>
      have hlEq : lhs1 = lhs2 := lowEq_pub_implies_eq ht hl
      have hrEq : rhs1 = rhs2 := lowEq_pub_implies_eq ht hr
      rw [hlEq, hrEq]
  | sec =>
      have hsec : ContainsSecret ty := (taintOf_eq_sec_iff_containsSecret ty).mp ht
      have ⟨hl1, hl2⟩ := lowEq_hasType hl
      have ⟨hr1, hr2⟩ := lowEq_hasType hr
      exact (lowerStructEq_secret_no_early_exit inCryptosafe hsec hl1 hr1 hl2 hr2).1

/-! ## Section 10: Negative-Control Counterexamples (Why S80 Hardening Is Necessary) -/

/-- Two-field struct schema `{ key : sec, tag : pub }` modeling a MAC/token struct. -/
def tokenStructTy : FieldTy :=
  .record [.scalar .sec, .scalar .pub]

/-- Three concrete token values sharing `tag` or differing in secret `key`. -/
def tokA : FieldVal := .record [.scalar 0x1111, .scalar 0xAAAA]
def tokB : FieldVal := .record [.scalar 0x2222, .scalar 0xAAAA]
def tokC : FieldVal := .record [.scalar 0x1111, .scalar 0xBBBB]

/-- Negative Control 1 (S80 Leak Witness):
    Unpatched short-circuiting equality leaks whether the secret `key` matched via
    early-exit trace length (`2` events vs. `4` events) and emits `.branchEq` events,
    whereas `lowerStructEq` eliminates the leak completely with identical 2-step traces. -/
theorem neg_control_s80_short_circuit_leaks_secret :
    (shortCircuitEq tokA tokB).2.length = 2 ∧
    (shortCircuitEq tokA tokC).2.length = 4 ∧
    (shortCircuitEq tokA tokB).2 ≠ (shortCircuitEq tokA tokC).2 ∧
    isConstantTimeTrace (shortCircuitEq tokA tokB).2 = false ∧
    (lowerStructEq false tokenStructTy tokA tokB).trace =
      (lowerStructEq false tokenStructTy tokA tokC).trace ∧
    isConstantTimeTrace (lowerStructEq false tokenStructTy tokA tokB).trace = true := by
  decide

/-- Nested struct schema `Outer { header : pub, inner : Inner { nonce : pub, key : sec } }`. -/
def nestedSecretStructTy : FieldTy :=
  .record [.scalar .pub, .record [.scalar .pub, .scalar .sec]]

/-- Broken shallow (non-recursive) taint check that only inspects immediate scalar fields. -/
def shallowTaintOf : FieldTy → SecLabel
  | .scalar lbl => lbl
  | .pair _ _   => .pub
  | .record fs  =>
      fs.foldl (fun acc f => match f with | .scalar l => acc.join l | _ => acc) .pub

def nestedVal1 : FieldVal := .record [.scalar 1, .record [.scalar 2, .scalar 0xDEAD]]
def nestedVal2 : FieldVal := .record [.scalar 1, .record [.scalar 2, .scalar 0xBEEF]]
def nestedVal3 : FieldVal := .record [.scalar 9, .record [.scalar 2, .scalar 0xDEAD]]

/-- Negative Control 2 (Nested Struct Taint Blindness):
    A naive shallow taint check misclassifies `nestedSecretStructTy` as `.pub`,
    whereas recursive `taintOf` accurately classifies it as `.sec` and forces
    constant-time 3-word comparison across all leaves with zero branches. -/
theorem neg_control_nested_secret_struct_requires_recursive_taint :
    shallowTaintOf nestedSecretStructTy = .pub ∧
    taintOf nestedSecretStructTy = .sec ∧
    (lowerStructEq false nestedSecretStructTy nestedVal1 nestedVal2).trace =
      [.cmpWord, .cmpWord, .cmpWord] ∧
    (lowerStructEq false nestedSecretStructTy nestedVal1 nestedVal2).trace =
      (lowerStructEq false nestedSecretStructTy nestedVal1 nestedVal3).trace ∧
    checkCryptosafeBranch (lowerStructEq false nestedSecretStructTy nestedVal1 nestedVal2).resLabel = false := by
  decide

end ZedVerify.CryptosafeStructEqS80
