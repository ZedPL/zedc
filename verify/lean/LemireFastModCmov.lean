/-
  Abstract Nat quotient/remainder identities, signed-Int interval facts, and a Bool/Option branch-selection model.

  These theorems do not refine `ssa_fast_div`'s guarded `imul`/`umulhi` Lemire emitter, production overflow-check
  elimination, or ZIR/target select lowering. Their assumptions and model operations are local to this file.
-/

namespace ZedVerify.LemireFastModCmov

/-- Local Nat quotient expression `(x * m) / B`; no production multiplier or word width is encoded. -/
def barrettQuot (x m B : Nat) : Nat :=
  (x * m) / B

/-- Local Nat expression `x - barrettQuot(x, m, B) * d`; not the emitted `umulhi` operation. -/
def barrettRem (x m B d : Nat) : Nat :=
  x - barrettQuot x m B * d

/-- Mathematical signed-i64 interval endpoints used by this model. -/
def MIN_I64 : Int := -9223372036854775808
def MAX_I64 : Int := 9223372036854775807

/-- Local `Int` range predicate; no tagged-word or machine-bitvector representation is modeled. -/
def fitsI64 (x : Int) : Prop :=
  MIN_I64 ≤ x ∧ x ≤ MAX_I64

/-- Two-case model of a pure integer result or a trap; production effects and IR are not represented. -/
inductive ArmEffect where
  | pureVal (v : Int)
  | traps
  deriving DecidableEq, Repr

/-- Local Boolean classification of the two `ArmEffect` constructors. -/
def armIsPure : ArmEffect → Bool
  | .pureVal _ => true
  | .traps     => false

/-- Toy eligibility predicate: both modeled arms must be `.pureVal`; this is not the production select planner. -/
def canCmov (a b : ArmEffect) : Bool :=
  armIsPure a && armIsPure b

/-- Local selected-arm `Option` semantics for the abstract branch model. -/
def evalBranch (c : Bool) (a b : ArmEffect) : Option Int :=
  match (if c then a else b) with
  | .pureVal v => some v
  | .traps     => none

/-- Local eager `Option` semantics for two abstract arms, not machine CMOV execution. -/
def evalCmov (c : Bool) (a b : ArmEffect) : Option Int :=
  match a, b with
  | .pureVal va, .pureVal vb => some (if c then va else vb)
  | _, _ => none

/-- Theorem 1: the local Nat quotient equals `x / d` under the explicit Nat hypotheses below. -/
theorem barrett_quot_exact (x m B d : Nat) (hB : 0 < B) (hd : 0 < d)
    (hge : B ≤ m * d) (herr : x * (m * d - B) < B) :
    barrettQuot x m B = x / d := by
  unfold barrettQuot
  have hmul : x * m * d = x * B + x * (m * d - B) := by
    have h1 : m * d = B + (m * d - B) := (Nat.add_sub_of_le hge).symm
    calc x * m * d = x * (m * d) := Nat.mul_assoc x m d
      _ = x * (B + (m * d - B)) := congrArg (x * ·) h1
      _ = x * B + x * (m * d - B) := Nat.mul_add x B (m * d - B)
  have hlo : (x / d) * B ≤ x * m := by
    have h1 : (x / d) * d ≤ x := Nat.div_mul_le_self x d
    have h2 : (x / d) * d * m ≤ x * m := Nat.mul_le_mul_right m h1
    have h3 : (x / d) * B ≤ (x / d) * (m * d) := Nat.mul_le_mul_left (x / d) hge
    have h4 : (x / d) * (m * d) = (x / d) * d * m := by
      rw [Nat.mul_comm m d, ← Nat.mul_assoc]
    exact Nat.le_trans h3 (h4 ▸ h2)
  have hhi : x * m < (x / d + 1) * B := by
    have hlt : x < (x / d + 1) * d := by
      have := Nat.div_add_mod x d
      have := Nat.mod_lt x hd
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / d) d]
      omega
    have h1 : x * m * d < (x / d + 1) * B * d := by
      rw [hmul]
      have h2 : x * B + x * (m * d - B) < (x + 1) * B := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left herr (x * B)
      have h3 : x + 1 ≤ (x / d + 1) * d := hlt
      have h4 : (x + 1) * B ≤ (x / d + 1) * d * B := Nat.mul_le_mul_right B h3
      have h5 : (x / d + 1) * d * B = (x / d + 1) * B * d := by
        rw [Nat.mul_assoc, Nat.mul_comm d B, ← Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le h2 (h5 ▸ h4)
    exact Nat.lt_of_mul_lt_mul_right h1
  have hge_div : x / d ≤ (x * m) / B := (Nat.le_div_iff_mul_le hB).mpr hlo
  have hlt_div : (x * m) / B < x / d + 1 := (Nat.div_lt_iff_lt_mul hB).mpr hhi
  omega

/-- info: 'ZedVerify.LemireFastModCmov.barrett_quot_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.barrett_quot_exact

/-- Theorem 2: the local Nat remainder expression equals `x % d` under the same hypotheses. -/
theorem barrett_rem_exact (x m B d : Nat) (hB : 0 < B) (hd : 0 < d)
    (hge : B ≤ m * d) (herr : x * (m * d - B) < B) :
    barrettRem x m B d = x % d := by
  unfold barrettRem
  rw [barrett_quot_exact x m B d hB hd hge herr]
  have h := Nat.div_add_mod x d
  rw [Nat.mul_comm] at h
  omega

/-- info: 'ZedVerify.LemireFastModCmov.barrett_rem_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.barrett_rem_exact

/-- Theorem 3: the local remainder expression is below positive `d` under those hypotheses. -/
theorem fastmod_rem_lt_divisor (x m B d : Nat) (hB : 0 < B) (hd : 0 < d)
    (hge : B ≤ m * d) (herr : x * (m * d - B) < B) :
    barrettRem x m B d < d := by
  rw [barrett_rem_exact x m B d hB hd hge herr]
  exact Nat.mod_lt x hd

/-- info: 'ZedVerify.LemireFastModCmov.fastmod_rem_lt_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.fastmod_rem_lt_divisor

/-- Theorem 4: local quotient/remainder expressions satisfy the arithmetic reconstruction identity. -/
theorem fastmod_div_mul_add_rem (x m B d : Nat) (hB : 0 < B) (hd : 0 < d)
    (hge : B ≤ m * d) (herr : x * (m * d - B) < B) :
    barrettQuot x m B * d + barrettRem x m B d = x := by
  rw [barrett_quot_exact x m B d hB hd hge herr, barrett_rem_exact x m B d hB hd hge herr]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x d

/-- info: 'ZedVerify.LemireFastModCmov.fastmod_div_mul_add_rem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.fastmod_div_mul_add_rem

/-- Theorem 5: adding two `Int`s in the stated local interval remains within signed-i64 bounds. -/
theorem small_int_add_no_overflow (a b : Int)
    (ha : -4611686018427387903 ≤ a ∧ a ≤ 4611686018427387903)
    (hb : -4611686018427387903 ≤ b ∧ b ≤ 4611686018427387903) :
    fitsI64 (a + b) := by
  unfold fitsI64 MIN_I64 MAX_I64
  omega

/-- info: 'ZedVerify.LemireFastModCmov.small_int_add_no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.small_int_add_no_overflow

/-- Theorem 6: subtracting two `Int`s in the stated local interval remains within signed-i64 bounds. -/
theorem small_int_sub_no_overflow (a b : Int)
    (ha : -4611686018427387903 ≤ a ∧ a ≤ 4611686018427387903)
    (hb : -4611686018427387903 ≤ b ∧ b ≤ 4611686018427387903) :
    fitsI64 (a - b) := by
  unfold fitsI64 MIN_I64 MAX_I64
  omega

/-- info: 'ZedVerify.LemireFastModCmov.small_int_sub_no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.small_int_sub_no_overflow

/-- Theorem 7: multiplying two `Nat`s bounded by `2^30` yields an `Int` within signed-i64 bounds. -/
theorem small_int_mul_no_overflow (a b : Nat) (ha : a ≤ 1073741824) (hb : b ≤ 1073741824) :
    fitsI64 (Int.ofNat (a * b)) := by
  unfold fitsI64 MIN_I64 MAX_I64
  have h1 : a * b ≤ 1073741824 * 1073741824 := Nat.mul_le_mul ha hb
  exact ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), Int.ofNat_le.mpr (Nat.le_trans h1 (by decide))⟩

/-- info: 'ZedVerify.LemireFastModCmov.small_int_mul_no_overflow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.small_int_mul_no_overflow

/-- Theorem 8: the toy eager and selected-arm evaluators agree when the local Bool gate accepts. -/
theorem cmov_select_eq_branch (c : Bool) (a b : ArmEffect) (h : canCmov a b = true) :
    evalCmov c a b = evalBranch c a b := by
  cases a <;> cases b <;> cases c <;> simp [canCmov, armIsPure, evalCmov, evalBranch] at h ⊢

/-- info: 'ZedVerify.LemireFastModCmov.cmov_select_eq_branch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.cmov_select_eq_branch

/-- Theorem 9: accepted local `ArmEffect` pairs yield `some` in this evaluator model. -/
theorem cmov_select_preserves_purity (c : Bool) (a b : ArmEffect) (h : canCmov a b = true) :
    (evalCmov c a b).isSome = true := by
  cases a <;> cases b <;> cases c <;> simp [canCmov, armIsPure, evalCmov] at h ⊢

/-- info: 'ZedVerify.LemireFastModCmov.cmov_select_preserves_purity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.cmov_select_preserves_purity

/-- Theorem 10: a local nested conditional over pure values agrees in the two abstract evaluators. -/
theorem cmov_widening_chain_eq (c1 c2 : Bool) (v1 v2 v3 : Int) :
    evalCmov c1 (.pureVal v1) (.pureVal (if c2 then v2 else v3)) =
    evalBranch c1 (.pureVal v1) (if c2 then .pureVal v2 else .pureVal v3) := by
  cases c1 <;> cases c2 <;> simp [evalCmov, evalBranch]

/-- info: 'ZedVerify.LemireFastModCmov.cmov_widening_chain_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.cmov_widening_chain_eq

/-- Local negative control: the toy gate rejects `.traps`, and its evaluator differs from selected-arm evaluation. -/
theorem neg_ctrl_trapping_arm_blocks_cmov (v : Int) :
    canCmov (.pureVal v) .traps = false ∧
    evalCmov true (.pureVal v) .traps ≠ evalBranch true (.pureVal v) .traps := by
  simp [canCmov, armIsPure, evalCmov, evalBranch]

/-- info: 'ZedVerify.LemireFastModCmov.neg_ctrl_trapping_arm_blocks_cmov' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.neg_ctrl_trapping_arm_blocks_cmov

/-- Local interval negative control: `MAX_I64 + 1` lies outside this model's signed-i64 predicate. -/
theorem neg_ctrl_unbounded_add_can_overflow :
    ¬ fitsI64 (MAX_I64 + 1) := by
  unfold fitsI64 MIN_I64 MAX_I64
  omega

/-- info: 'ZedVerify.LemireFastModCmov.neg_ctrl_unbounded_add_can_overflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.neg_ctrl_unbounded_add_can_overflow

end ZedVerify.LemireFastModCmov
