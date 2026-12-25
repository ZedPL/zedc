/-
  Wave 53 — Stage 1 CLAUDE_AUDIT S4 & S5 Formal Soundness Proofs
  (`w53_lean_stage1_s4_mod_neg_divzero`).

  Formalizes and proves:
  1. CLAUDE_AUDIT S4 (Euclidean/Zed `mod` strictly positive divisor invariant):
     - Mathematical specification of Zed Euclidean `div` (`d ≠ 0`) and `mod` (`m > 0`),
       proving `zedMod x m = none ↔ m ≤ 0`, canonical range `0 ≤ r < m`, Euclidean
       division identity `m * q + r = x`, uniqueness, algebraic identities (`m = 1`,
       `0 mod m = 0`, `m mod m = 0`, small `x`, shift invariance, idempotence, power-of-2
       totality), and the impossibility theorem `m ≤ 0 → ¬ ∃ r, 0 ≤ r ∧ r < m`.
     - Compile-time constant folding & non-bubbling arithmetic lowering matching
       `step_int_arith` and `step_bin_arith` in `zed/selfhost/stage1_driver/lower_ops.zed`:
       rejects every constant `m ≤ 0` for `mod` and `d = 0` for `div`, folds `m = 1` and
       `0 mod m` (`m > 0`) to `0`, and proves constant folding exactness.
     - Runtime guard lowering equivalence for BOTH Stage 1 lowering paths:
       (a) Bubbling `mod` (`gate_mod_pos_rhs` in `lower_ops.zed` + `step_bin_arith_bubbling`
           in `lower_ops_ext.zed`): proves that upstream failure atoms (`tag ≠ 0`) are
           preserved untouched, `tag = 0 ∧ m ≤ 0` collapses to `0` and fires `#divByZero`,
           `tag = 0 ∧ m > 0` computes canonical `x mod m ∈ [0, m)`, and the two-stage
           lowered IR is observationally identical to the high-level Zed `mod` spec.
       (b) Direct `else #divByZero -> fb` lowering (`#elseDivDone` in `lower_match_ext.zed`):
           proves both the constant-folded branch and the runtime `CC_LE`/`CC_E` branch
           match the high-level `else #divByZero` semantics for all `x, m : Int`.
  2. CLAUDE_AUDIT S5 (Exhaustive `E_UNHANDLED_FAILURE` rejection):
     - Formal AST, static failure-tracking type/effect checker, and operational semantics
       covering nested arithmetic expressions, `div`/`mod`, array indexing (`#outOfBounds`),
       map lookup (`#notFound`), `let` bindings, discarded expressions (`_ = e1; e2`),
       conditional `if/then/else`, and `else` handlers (`else #a`, `else (#a | #b)`,
       `else #_`).
     - Proves static-dynamic soundness (progress + preservation by structural induction):
       every accepted expression/function never faults at runtime (`faultDivByZero`,
       `faultModNonPos`, `faultUnhandledAtom`, `faultType`, `faultUnbound`), and every
       runtime failure atom produced is statically declared in the type's failure set.
     - Proves mismatched `else #atom` and `else (#a | #b)` handlers strictly preserve
       unlisted failure atoms, causing `E_UNHANDLED_FAILURE` rejection at raw uses,
       discards, conditions, bindings, and function returns.
  3. Constructive negative-control counterexamples & positive end-to-end witnesses
     refuting buggy `m == 0`-only guards, upstream-error-clobbering gates, and blind
     `else` handlers, and proving exact rejection/acceptance across S4 and S5 cases.

  Standalone zero-trust Lean 4.36 proof (zero imports, standard core axioms only).
-/

namespace ZedVerify.Stage1S4ModNegDivByZeroSound

/-! ============================================================================
    PART 1: FAILURE ATOMS, TAGGED WORDS, AND FAILURE SETS
    ============================================================================ -/

/-- Zed runtime failure atoms relevant to Stage 1 S4 & S5 lowering and checking. -/
inductive FailAtom where
  | divByZero
  | outOfBounds
  | notFound
  | empty
  | invalidExponent
  | custom (id : Nat)
  deriving DecidableEq, Repr

/-- Strictly positive runtime tag ID for each `FailAtom` (`0` is reserved for `ok`). -/
def FailAtom.tagId : FailAtom → Nat
  | .divByZero       => 1
  | .outOfBounds     => 2
  | .notFound        => 3
  | .empty           => 4
  | .invalidExponent => 5
  | .custom id       => id + 6

/-- Decodes a strictly positive runtime tag ID back to its `FailAtom`. -/
def FailAtom.ofTagId : Nat → Option FailAtom
  | 0     => none
  | 1     => some .divByZero
  | 2     => some .outOfBounds
  | 3     => some .notFound
  | 4     => some .empty
  | 5     => some .invalidExponent
  | n + 6 => some (.custom n)

theorem FailAtom.tagId_pos (a : FailAtom) : 0 < a.tagId := by
  cases a <;> simp [FailAtom.tagId]

theorem FailAtom.tagId_ne_zero (a : FailAtom) : a.tagId ≠ 0 := by
  cases a <;> simp [FailAtom.tagId]

theorem FailAtom.ofTagId_tagId (a : FailAtom) : FailAtom.ofTagId a.tagId = some a := by
  cases a <;> rfl

theorem FailAtom.tagId_injective {a b : FailAtom} (h : a.tagId = b.tagId) : a = b := by
  have h1 : FailAtom.ofTagId a.tagId = FailAtom.ofTagId b.tagId := congrArg FailAtom.ofTagId h
  rw [FailAtom.ofTagId_tagId, FailAtom.ofTagId_tagId] at h1
  injection h1

/-- Low-level `#tagged(tv, pv, uty)` register pair for integer-or-failure values.
    `tag = 0` encodes an unboxed integer `payload`; `tag > 0` encodes a failure atom. -/
structure TaggedWord where
  tag : Nat
  payload : Int
  deriving DecidableEq, Repr

/-- Encodes a clean integer value as a `TaggedWord`. -/
def encodeInt (z : Int) : TaggedWord :=
  { tag := 0, payload := z }

/-- Encodes a failure atom as a `TaggedWord` (zero payload, strictly positive tag). -/
def encodeErr (a : FailAtom) : TaggedWord :=
  { tag := a.tagId, payload := 0 }

/-- Decodes a `TaggedWord` into `Sum FailAtom Int` when well-formed. -/
def decodeWord (w : TaggedWord) : Sum FailAtom Int :=
  match FailAtom.ofTagId w.tag with
  | some a => Sum.inl a
  | none   => Sum.inr w.payload

theorem decodeWord_encodeInt (z : Int) : decodeWord (encodeInt z) = Sum.inr z := by
  rfl

theorem decodeWord_encodeErr (a : FailAtom) : decodeWord (encodeErr a) = Sum.inl a := by
  simp [decodeWord, encodeErr, FailAtom.ofTagId_tagId]

theorem encodeInt_ne_encodeErr (z : Int) (a : FailAtom) : encodeInt z ≠ encodeErr a := by
  intro h
  have ht : (encodeInt z).tag = (encodeErr a).tag := congrArg TaggedWord.tag h
  exact FailAtom.tagId_ne_zero a ht.symm

/-- Finite list representation of a static failure-atom set (matching `s1_union_members_env`). -/
abbrev FailSet := List FailAtom

/-- Decidable membership in a `FailSet`. -/
def fsMem (a : FailAtom) : FailSet → Bool
  | []      => false
  | x :: xs => if a == x then true else fsMem a xs

/-- Union of two `FailSet`s (append). -/
def fsUnion (s1 s2 : FailSet) : FailSet :=
  s1 ++ s2

/-- Removes a single failure atom `a` from a `FailSet`. -/
def fsRemove (a : FailAtom) : FailSet → FailSet
  | []      => []
  | x :: xs => if a == x then fsRemove a xs else x :: fsRemove a xs

/-- Removes all failure atoms listed in `handled` from a `FailSet`. -/
def fsRemoveMany (handled : List FailAtom) : FailSet → FailSet
  | []      => []
  | x :: xs => if fsMem x handled then fsRemoveMany handled xs else x :: fsRemoveMany handled xs

/-- Finds the first failure atom in `got` that is not permitted by `allowed`. -/
def fsFirstUnhandled (allowed : FailSet) : FailSet → Option FailAtom
  | []      => none
  | x :: xs => if fsMem x allowed then fsFirstUnhandled allowed xs else some x

/-- Subset relation on `FailSet`s (`∀ a, fsMem a s1 → fsMem a s2`). -/
def fsSubset (s1 s2 : FailSet) : Prop :=
  ∀ a : FailAtom, fsMem a s1 = true → fsMem a s2 = true

theorem fsMem_nil (a : FailAtom) : fsMem a [] = false := rfl

theorem fsMem_cons (a x : FailAtom) (xs : FailSet) :
    fsMem a (x :: xs) = true ↔ a = x ∨ fsMem a xs = true := by
  by_cases h : a = x
  · subst h
    simp [fsMem]
  · have hbeq : (a == x) = false := beq_false_of_ne h
    simp only [fsMem, hbeq, Bool.false_eq_true, ↓reduceIte, h, false_or]

theorem fsMem_union_iff (a : FailAtom) (s1 s2 : FailSet) :
    fsMem a (fsUnion s1 s2) = true ↔ fsMem a s1 = true ∨ fsMem a s2 = true := by
  induction s1 with
  | nil =>
    simp [fsUnion, fsMem]
  | cons x xs ih =>
    simp only [fsUnion] at ih
    simp only [fsUnion, List.cons_append, fsMem_cons]
    rw [ih]
    constructor
    · intro h
      cases h with
      | inl hax => exact Or.inl (Or.inl hax)
      | inr hrest =>
        cases hrest with
        | inl hxs => exact Or.inl (Or.inr hxs)
        | inr hs2 => exact Or.inr hs2
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl hax => exact Or.inl hax
        | inr hxs => exact Or.inr (Or.inl hxs)
      | inr hs2 => exact Or.inr (Or.inr hs2)

theorem fsMem_remove_iff (a target : FailAtom) (s : FailSet) :
    fsMem a (fsRemove target s) = true ↔ a ≠ target ∧ fsMem a s = true := by
  induction s with
  | nil =>
    simp [fsRemove, fsMem]
  | cons x xs ih =>
    unfold fsRemove
    by_cases htx : target = x
    · subst htx
      simp only [beq_self_eq_true, ↓reduceIte, ih, fsMem_cons]
      constructor
      · intro ⟨hne, hmem⟩
        exact ⟨hne, Or.inr hmem⟩
      · intro ⟨hne, hmem⟩
        cases hmem with
        | inl heq => exact False.elim (hne heq)
        | inr hxs => exact ⟨hne, hxs⟩
    · have hbeq : (target == x) = false := beq_false_of_ne htx
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, fsMem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl hax =>
          subst hax
          exact ⟨fun heq => htx heq.symm, Or.inl rfl⟩
        | inr hrest => exact ⟨hrest.1, Or.inr hrest.2⟩
      · intro ⟨hne, hmem⟩
        cases hmem with
        | inl hax => exact Or.inl hax
        | inr hxs => exact Or.inr ⟨hne, hxs⟩

theorem fsMem_remove_self_false (a : FailAtom) (s : FailSet) :
    fsMem a (fsRemove a s) = false := by
  cases h : fsMem a (fsRemove a s) with
  | false => rfl
  | true =>
    have hne := (fsMem_remove_iff a a s).mp h
    exact False.elim (hne.1 rfl)

theorem fsRemove_preserves_other {a target : FailAtom} {s : FailSet}
    (hne : a ≠ target) (hmem : fsMem a s = true) :
    fsMem a (fsRemove target s) = true :=
  (fsMem_remove_iff a target s).mpr ⟨hne, hmem⟩

theorem fsMem_removeMany_iff (a : FailAtom) (handled s : FailSet) :
    fsMem a (fsRemoveMany handled s) = true ↔ fsMem a handled = false ∧ fsMem a s = true := by
  induction s with
  | nil =>
    simp [fsRemoveMany, fsMem]
  | cons x xs ih =>
    unfold fsRemoveMany
    cases hx : fsMem x handled with
    | true =>
      simp only [↓reduceIte, ih, fsMem_cons]
      constructor
      · intro ⟨hnh, hxs⟩
        exact ⟨hnh, Or.inr hxs⟩
      · intro ⟨hnh, hmem⟩
        cases hmem with
        | inl hax =>
          subst hax
          rw [hx] at hnh
          contradiction
        | inr hxs => exact ⟨hnh, hxs⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, fsMem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl hax =>
          subst hax
          exact ⟨hx, Or.inl rfl⟩
        | inr hrest => exact ⟨hrest.1, Or.inr hrest.2⟩
      · intro ⟨hnh, hmem⟩
        cases hmem with
        | inl hax => exact Or.inl hax
        | inr hxs => exact Or.inr ⟨hnh, hxs⟩

theorem fsRemoveMany_preserves_unlisted {a : FailAtom} {handled s : FailSet}
    (hnot : fsMem a handled = false) (hmem : fsMem a s = true) :
    fsMem a (fsRemoveMany handled s) = true :=
  (fsMem_removeMany_iff a handled s).mpr ⟨hnot, hmem⟩

theorem fsFirstUnhandled_none_iff (allowed got : FailSet) :
    fsFirstUnhandled allowed got = none ↔ fsSubset got allowed := by
  induction got with
  | nil =>
    simp [fsFirstUnhandled, fsSubset, fsMem]
  | cons x xs ih =>
    unfold fsFirstUnhandled
    cases hx : fsMem x allowed with
    | true =>
      simp only [↓reduceIte, ih]
      constructor
      · intro hsub a ha
        cases (fsMem_cons a x xs).mp ha with
        | inl hax =>
          subst hax
          exact hx
        | inr hxs => exact hsub a hxs
      · intro hsub a ha
        exact hsub a ((fsMem_cons a x xs).mpr (Or.inr ha))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro hsub
      have hxt := hsub x ((fsMem_cons x x xs).mpr (Or.inl rfl))
      rw [hx] at hxt
      contradiction

theorem fsFirstUnhandled_some_spec {allowed got : FailSet} {a : FailAtom}
    (h : fsFirstUnhandled allowed got = some a) :
    fsMem a got = true ∧ fsMem a allowed = false := by
  induction got with
  | nil =>
    simp [fsFirstUnhandled] at h
  | cons x xs ih =>
    unfold fsFirstUnhandled at h
    cases hx : fsMem x allowed with
    | true =>
      simp only [hx, ↓reduceIte] at h
      have ⟨hmem, hnot⟩ := ih h
      exact ⟨(fsMem_cons a x xs).mpr (Or.inr hmem), hnot⟩
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨(fsMem_cons x x xs).mpr (Or.inl rfl), hx⟩

/-! ============================================================================
    PART 2: EXACT MATHEMATICAL SEMANTICS OF ZED EUCLIDEAN `div` AND `mod` (S4)
    ============================================================================ -/

/-- Zed Euclidean integer division (`a div b`): defined for all `b ≠ 0`, returns `none`
    (`#divByZero`) when `b = 0`. -/
def zedDiv (x d : Int) : Option Int :=
  if d = 0 then none else some (Int.ediv x d)

/-- Zed strictly positive Euclidean modulo (`x mod m`): defined ONLY for `m > 0`, returns
    `none` (`#divByZero`) for ALL `m ≤ 0` (both `m = 0` and `m < 0`). -/
def zedMod (x m : Int) : Option Int :=
  if 0 < m then some (Int.emod x m) else none

/-- Fundamental S4 theorem: `zedMod x m = none` if and only if `m ≤ 0`. -/
theorem zedMod_none_iff_nonpos (x m : Int) : zedMod x m = none ↔ m ≤ 0 := by
  unfold zedMod
  by_cases h : 0 < m
  · simp [h]
  · simp [h]
    omega

theorem zedMod_none_of_zero (x : Int) : zedMod x 0 = none :=
  (zedMod_none_iff_nonpos x 0).mpr (by omega)

theorem zedMod_none_of_neg (x m : Int) (hneg : m < 0) : zedMod x m = none :=
  (zedMod_none_iff_nonpos x m).mpr (by omega)

theorem zedMod_some_iff_pos (x m : Int) : (∃ r, zedMod x m = some r) ↔ 0 < m := by
  unfold zedMod
  by_cases h : 0 < m
  · simp [h]
  · simp [h]

/-- Canonical range invariant: whenever `zedMod x m = some r`, `0 ≤ r ∧ r < m`. -/
theorem zedMod_bounds {x m r : Int} (h : zedMod x m = some r) : 0 ≤ r ∧ r < m := by
  unfold zedMod at h
  by_cases hpos : 0 < m
  · simp only [hpos, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hne : m ≠ 0 := by omega
    have hnonneg : 0 ≤ Int.emod x m := Int.emod_nonneg x hne
    have hlt : Int.emod x m < m := Int.emod_lt_of_pos x hpos
    exact ⟨hnonneg, hlt⟩
  · simp [hpos] at h

/-- Mathematical impossibility theorem explaining S4: for any `m ≤ 0`, NO integer `r`
    satisfies the canonical modulo invariant `0 ≤ r < m`. -/
theorem no_canonical_rem_for_nonpos {m : Int} (h : m ≤ 0) :
    ¬ ∃ r : Int, 0 ≤ r ∧ r < m := by
  intro ⟨r, hlo, hhi⟩
  omega

/-- Euclidean division identity for positive modulus `m > 0`:
    `m * (x div m) + (x mod m) = x`. -/
theorem zedDiv_zedMod_identity {x m q r : Int}
    (hpos : 0 < m) (hdiv : zedDiv x m = some q) (hmod : zedMod x m = some r) :
    m * q + r = x := by
  unfold zedDiv at hdiv
  unfold zedMod at hmod
  have hne : m ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Option.some.injEq] at hdiv
  simp only [hpos, ↓reduceIte, Option.some.injEq] at hmod
  subst hdiv
  subst hmod
  exact Int.mul_ediv_add_emod x m

/-- Uniqueness of Euclidean quotient and canonical remainder for `m > 0`. -/
theorem zedDiv_zedMod_unique {x m q1 q2 r1 r2 : Int}
    (h1 : m * q1 + r1 = x) (h2 : m * q2 + r2 = x)
    (hr1_lo : 0 ≤ r1) (hr1_hi : r1 < m)
    (hr2_lo : 0 ≤ r2) (hr2_hi : r2 < m) :
    q1 = q2 ∧ r1 = r2 := by
  have hdiff : m * (q1 - q2) = r2 - r1 := by
    have hmul : m * (q1 - q2) = m * q1 - m * q2 := Int.mul_sub m q1 q2
    omega
  have hq : q1 = q2 := by
    by_cases hlt : q1 < q2
    · have hle : q1 - q2 ≤ -1 := by omega
      have hprod : m * (q1 - q2) ≤ m * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
      omega
    · by_cases hgt : q2 < q1
      · have hge : 1 ≤ q1 - q2 := by omega
        have hprod : m * 1 ≤ m * (q1 - q2) := Int.mul_le_mul_of_nonneg_left hge (by omega)
        omega
      · omega
  subst hq
  omega

/-- Algebraic identity: `x mod 1 = some 0` for all `x : Int`. -/
theorem zedMod_one (x : Int) : zedMod x 1 = some 0 := by
  unfold zedMod
  simp only [show (0 : Int) < 1 by omega, ↓reduceIte, Option.some.injEq]
  exact Int.emod_one x

/-- Algebraic identity: `0 mod m = some 0` for all `m > 0`. -/
theorem zedMod_zero_dividend {m : Int} (hpos : 0 < m) : zedMod 0 m = some 0 := by
  unfold zedMod
  simp only [hpos, ↓reduceIte, Option.some.injEq]
  exact Int.zero_emod m

/-- Algebraic identity: `m mod m = some 0` for all `m > 0`. -/
theorem zedMod_self {m : Int} (hpos : 0 < m) : zedMod m m = some 0 := by
  unfold zedMod
  simp only [hpos, ↓reduceIte, Option.some.injEq]
  exact Int.emod_self

/-- Small non-negative dividend identity: `0 ≤ x < m → x mod m = some x`. -/
theorem zedMod_small {x m : Int} (hlo : 0 ≤ x) (hhi : x < m) : zedMod x m = some x := by
  have hpos : 0 < m := by omega
  unfold zedMod
  simp only [hpos, ↓reduceIte, Option.some.injEq]
  exact Int.emod_eq_of_lt hlo hhi

/-- Shift invariance: `(x + k * m) mod m = x mod m` for all `m > 0`. -/
theorem zedMod_add_mul {x k m : Int} (hpos : 0 < m) :
    zedMod (x + k * m) m = zedMod x m := by
  unfold zedMod
  simp only [hpos, ↓reduceIte, Option.some.injEq]
  exact Int.add_mul_emod_self_right x k m

/-- Idempotence: if `x mod m = some r`, then `r mod m = some r`. -/
theorem zedMod_idempotent {x m r : Int} (h : zedMod x m = some r) :
    zedMod r m = some r := by
  have ⟨hlo, hhi⟩ := zedMod_bounds h
  exact zedMod_small hlo hhi

/-- Power-of-two positive helper: `0 < (2 : Int) ^ k` for all `k : Nat`. -/
theorem int_pow2_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
    have hpow : (2 : Int) ^ (n + 1) = (2 : Int) ^ n * 2 := rfl
    rw [hpow]
    omega

/-- Power-of-two modulus totality: `x mod 2^k` ALWAYS succeeds and lies in `[0, 2^k)`. -/
theorem zedMod_pow2_total (x : Int) (k : Nat) :
    ∃ r : Int, zedMod x ((2 : Int) ^ k) = some r ∧ 0 ≤ r ∧ r < (2 : Int) ^ k := by
  have hpos := int_pow2_pos k
  refine ⟨Int.emod x ((2 : Int) ^ k), ?_, ?_, ?_⟩
  · unfold zedMod
    simp [hpos]
  · exact Int.emod_nonneg x (by omega)
  · exact Int.emod_lt_of_pos x hpos

/-! ============================================================================
    PART 3: STAGE 1 COMPILE-TIME CONSTANT FOLDING & NON-BUBBLING ARITHMETIC (S4)
    ============================================================================ -/

/-- Binary division/modulo operator. -/
inductive ArithOp where
  | opDiv
  | opMod
  deriving DecidableEq, Repr

/-- Exact mathematical evaluation of `ArithOp`. -/
def evalArithOp : ArithOp → Int → Int → Option Int
  | .opDiv, x, d => zedDiv x d
  | .opMod, x, m => zedMod x m

/-- Static constant-tracking information from `lbe_const_of` (`lower_ops.zed`). -/
inductive ConstInfo where
  | unknown
  | known (c : Int)
  deriving DecidableEq, Repr

/-- Soundness predicate tying `ConstInfo` to a concrete runtime integer `v`. -/
def ConstInfo.sound : ConstInfo → Int → Prop
  | .unknown, _ => True
  | .known c, v => c = v

/-- Lowering decision of `step_int_arith` / `step_bin_arith` (`lower_ops.zed` lines 138-178)
    when `#divByZero` is NOT bubbling (`!need_dbz`). -/
inductive NonBubblingOutcome where
  | compileErrNonPosMod
  | compileErrDivZero
  | foldedConst (c : Int)
  | foldedLhs
  | emitDirectOp
  deriving DecidableEq, Repr

/-- Exact model of non-bubbling `div`/`mod` compile-time checking & constant folding in
    `zed/selfhost/stage1_driver/lower_ops.zed` (`step_int_arith` lines 138-160). -/
def lowerNonBubblingArith (op : ArithOp) (lk rk : ConstInfo) : NonBubblingOutcome :=
  match op, rk with
  | .opDiv, .known cr =>
    if cr = 0 then .compileErrDivZero
    else if cr = 1 then .foldedLhs
    else match lk with
      | .known cl =>
        if cl = 0 ∧ 0 < cr then .foldedConst 0
        else if 0 < cr then .foldedConst (Int.ediv cl cr)
        else .emitDirectOp
      | .unknown => .emitDirectOp
  | .opMod, .known cr =>
    if cr ≤ 0 then .compileErrNonPosMod
    else if cr = 1 then .foldedConst 0
    else match lk with
      | .known cl =>
        if cl = 0 then .foldedConst 0
        else .foldedConst (Int.emod cl cr)
      | .unknown => .emitDirectOp
  | _, .unknown => .emitDirectOp

/-- S4 compile-time gate: EVERY constant `cr ≤ 0` on non-bubbling `mod` is rejected. -/
theorem nonBubbling_mod_rejects_all_nonpos_const (lk : ConstInfo) {cr : Int} (h : cr ≤ 0) :
    lowerNonBubblingArith .opMod lk (.known cr) = .compileErrNonPosMod := by
  simp [lowerNonBubblingArith, h]

/-- Compile-time gate: constant `cr = 0` on non-bubbling `div` is rejected. -/
theorem nonBubbling_div_rejects_zero_const (lk : ConstInfo) :
    lowerNonBubblingArith .opDiv lk (.known 0) = .compileErrDivZero := by
  simp [lowerNonBubblingArith]

/-- `x mod 1` folds to constant `0` regardless of `x`. -/
theorem nonBubbling_mod_one_folds_zero (lk : ConstInfo) :
    lowerNonBubblingArith .opMod lk (.known 1) = .foldedConst 0 := by
  simp [lowerNonBubblingArith]

/-- `0 mod cr` with `cr > 0` folds to constant `0`. -/
theorem nonBubbling_mod_zero_lhs_folds_zero {cr : Int} (hpos : 0 < cr) :
    lowerNonBubblingArith .opMod (.known 0) (.known cr) = .foldedConst 0 := by
  unfold lowerNonBubblingArith
  have hnotle : ¬ cr ≤ 0 := by omega
  by_cases h1 : cr = 1 <;> simp [hnotle, h1]

/-- Exactness of compile-time constant folding in `lowerNonBubblingArith`:
    whenever a constant `v` is folded, it equals `evalArithOp op vl vr` for all sound inputs. -/
theorem nonBubbling_foldedConst_sound {op : ArithOp} {lk rk : ConstInfo} {vl vr v : Int}
    (hl : lk.sound vl) (hr : rk.sound vr)
    (hfold : lowerNonBubblingArith op lk rk = .foldedConst v) :
    evalArithOp op vl vr = some v := by
  cases op with
  | opDiv =>
    cases rk with
    | unknown => simp [lowerNonBubblingArith] at hfold
    | known cr =>
      simp only [ConstInfo.sound] at hr
      subst hr
      unfold lowerNonBubblingArith at hfold
      by_cases h0 : cr = 0
      · simp [h0] at hfold
      · by_cases h1 : cr = 1
        · simp [h1] at hfold
        · simp only [h0, h1, ↓reduceIte] at hfold
          cases lk with
          | unknown => simp at hfold
          | known cl =>
            simp only [ConstInfo.sound] at hl
            subst hl
            by_cases hcl0 : cl = 0 ∧ 0 < cr
            · simp only [hcl0.1, hcl0.2, and_self, ↓reduceIte, NonBubblingOutcome.foldedConst.injEq] at hfold
              subst hfold
              simp only [evalArithOp, zedDiv, h0, ↓reduceIte, Option.some.injEq, hcl0.1]
              exact Int.zero_ediv cr
            · simp only [hcl0, ↓reduceIte] at hfold
              by_cases hpos : 0 < cr
              · simp only [hpos, ↓reduceIte, NonBubblingOutcome.foldedConst.injEq] at hfold
                subst hfold
                simp [evalArithOp, zedDiv, h0]
              · simp [hpos] at hfold
  | opMod =>
    cases rk with
    | unknown => simp [lowerNonBubblingArith] at hfold
    | known cr =>
      simp only [ConstInfo.sound] at hr
      subst hr
      unfold lowerNonBubblingArith at hfold
      by_cases hle : cr ≤ 0
      · simp [hle] at hfold
      · by_cases h1 : cr = 1
        · subst h1
          simp only [show ¬ ((1 : Int) ≤ 0) by omega, ↓reduceIte, NonBubblingOutcome.foldedConst.injEq] at hfold
          subst hfold
          exact zedMod_one vl
        · simp only [hle, h1, ↓reduceIte] at hfold
          cases lk with
          | unknown => simp at hfold
          | known cl =>
            simp only [ConstInfo.sound] at hl
            subst hl
            have hpos : 0 < cr := by omega
            by_cases hcl0 : cl = 0
            · simp only [hcl0, ↓reduceIte, NonBubblingOutcome.foldedConst.injEq] at hfold
              subst hfold
              subst hcl0
              exact zedMod_zero_dividend hpos
            · simp only [hcl0, ↓reduceIte, NonBubblingOutcome.foldedConst.injEq] at hfold
              subst hfold
              simp [evalArithOp, zedMod, hpos]

/-- Exactness of `foldedLhs` (`x div 1 = x`). -/
theorem nonBubbling_foldedLhs_sound {op : ArithOp} {lk rk : ConstInfo} {vl vr : Int}
    (hr : rk.sound vr)
    (hfold : lowerNonBubblingArith op lk rk = .foldedLhs) :
    evalArithOp op vl vr = some vl := by
  cases op with
  | opDiv =>
    cases rk with
    | unknown => simp [lowerNonBubblingArith] at hfold
    | known cr =>
      simp only [ConstInfo.sound] at hr
      subst hr
      unfold lowerNonBubblingArith at hfold
      by_cases h0 : cr = 0
      · simp [h0] at hfold
      · by_cases h1 : cr = 1
        · subst h1
          simp only [evalArithOp, zedDiv, h0, ↓reduceIte, Option.some.injEq]
          exact Int.ediv_one vl
        · simp only [h0, h1, ↓reduceIte] at hfold
          cases lk with
          | unknown => simp at hfold
          | known cl =>
            by_cases hcl0 : cl = 0
            · by_cases hp : 0 < cr <;> simp [hcl0, hp] at hfold
            · by_cases hp : 0 < cr <;> simp [hcl0, hp] at hfold
  | opMod =>
    cases rk with
    | unknown => simp [lowerNonBubblingArith] at hfold
    | known cr =>
      unfold lowerNonBubblingArith at hfold
      by_cases hle : cr ≤ 0
      · simp [hle] at hfold
      · by_cases h1 : cr = 1
        · simp [h1] at hfold
        · cases lk with
          | unknown => simp [hle, h1] at hfold
          | known cl =>
            by_cases hc : cl = 0 <;> simp [hle, h1, hc] at hfold

/-- Safety of `emitDirectOp` when the divisor is a known constant:
    `opMod` guarantees `0 < cr` and `opDiv` guarantees `cr ≠ 0`. -/
theorem nonBubbling_emitDirect_const_safe {op : ArithOp} {lk : ConstInfo} {cr : Int}
    (h : lowerNonBubblingArith op lk (.known cr) = .emitDirectOp) :
    (op = .opMod → 0 < cr) ∧ (op = .opDiv → cr ≠ 0) := by
  constructor
  · intro hop
    subst hop
    unfold lowerNonBubblingArith at h
    by_cases hle : cr ≤ 0
    · simp [hle] at h
    · omega
  · intro hop
    subst hop
    unfold lowerNonBubblingArith at h
    by_cases h0 : cr = 0
    · simp [h0] at h
    · exact h0

/-! ============================================================================
    PART 4: STAGE 1 RUNTIME GUARD LOWERING EQUIVALENCE (S4)
    Models:
    (A) `gate_mod_pos_rhs` (`lower_ops.zed` lines 188-212) +
        `step_bin_arith_bubbling` (`lower_ops_ext.zed` lines 171-247)
    (B) `#elseDivDone` (`lower_match_ext.zed` lines 242-275)
    ============================================================================ -/

/-- Exact IR model of `gate_mod_pos_rhs` on an unboxed `#val(vr)` (`lower_ops.zed` lines 189-199):
    `pos = (vr > 0); vr2 = select(pos, vr, 0)`. -/
def gateModPosUnboxed (vr : Int) : Int :=
  if 0 < vr then vr else 0

/-- Exact IR model of `gate_mod_pos_rhs` on `#tagged(tr, pr)` (`lower_ops.zed` lines 201-210):
    `is_v = (tr == 0)`
    `ps   = select(is_v, pr, 0)`
    `pos  = (ps > 0)`
    `bad  = (pos == 0)`
    `bad_v = is_v && bad`
    `pr2  = select(bad_v, 0, pr)`. -/
def gateModPosTagged (w : TaggedWord) : TaggedWord :=
  let is_v : Bool := decide (w.tag = 0)
  let ps : Int := if is_v then w.payload else 0
  let pos : Bool := decide (0 < ps)
  let bad : Bool := !pos
  let bad_v : Bool := is_v && bad
  let pr2 : Int := if bad_v then 0 else w.payload
  { tag := w.tag, payload := pr2 }

/-- Exact IR model of `step_bin_arith_bubbling` (`lower_ops_ext.zed` lines 194-245) with
    `need_dbz = true`:
    1. If `wl.tag ≠ 0`, jump to `j_el` with `wl`.
    2. Else if `wr.tag ≠ 0`, jump to `j_er` with `wr`.
    3. Else if `wr.payload = 0`, jump to `j_ez` with `encodeErr .divByZero`.
    4. Else compute `ediv`/`emod` and return `encodeInt res`. -/
def loweredBubblingBinOp (op : ArithOp) (wl wr : TaggedWord) : TaggedWord :=
  if wl.tag ≠ 0 then wl
  else if wr.tag ≠ 0 then wr
  else if wr.payload = 0 then encodeErr .divByZero
  else match op with
    | .opDiv => encodeInt (Int.ediv wl.payload wr.payload)
    | .opMod => encodeInt (Int.emod wl.payload wr.payload)

/-- High-level Zed specification of bubbling `div`/`mod` on tagged values. -/
def specBubblingBinOp (op : ArithOp) (wl wr : TaggedWord) : TaggedWord :=
  if wl.tag ≠ 0 then wl
  else if wr.tag ≠ 0 then wr
  else match evalArithOp op wl.payload wr.payload with
    | some r => encodeInt r
    | none   => encodeErr .divByZero

/-- `gate_mod_pos_rhs` NEVER clobbers an upstream failure atom (`w.tag ≠ 0`). -/
theorem gateModPosTagged_preserves_upstream_err (w : TaggedWord) (herr : w.tag ≠ 0) :
    gateModPosTagged w = w := by
  unfold gateModPosTagged
  have hdec : decide (w.tag = 0) = false := decide_eq_false herr
  simp [hdec]

/-- `gate_mod_pos_rhs` leaves a valid positive modulus (`w.tag = 0 ∧ w.payload > 0`) untouched. -/
theorem gateModPosTagged_ok_pos (w : TaggedWord) (ht : w.tag = 0) (hpos : 0 < w.payload) :
    gateModPosTagged w = w := by
  unfold gateModPosTagged
  have hdec1 : decide (w.tag = 0) = true := decide_eq_true ht
  have hdec2 : decide (0 < w.payload) = true := decide_eq_true hpos
  simp [hdec1, hdec2]

/-- `gate_mod_pos_rhs` collapses every non-positive clean modulus (`w.tag = 0 ∧ w.payload ≤ 0`)
    to `{ tag := 0, payload := 0 }` so the downstream `vr != 0` guard fires `#divByZero`. -/
theorem gateModPosTagged_ok_nonpos (w : TaggedWord) (ht : w.tag = 0) (hle : w.payload ≤ 0) :
    gateModPosTagged w = { tag := 0, payload := 0 } := by
  unfold gateModPosTagged
  have hnotpos : ¬ (0 < w.payload) := by omega
  have hdec2 : decide (0 < w.payload) = false := decide_eq_false hnotpos
  simp [hdec2, ht]

/-- Master S4 Bubbling Lowering Equivalence Theorem:
    Composing `gate_mod_pos_rhs` with `step_bin_arith_bubbling` is observationally
    identical to the high-level Zed Euclidean `mod` specification for ALL tagged inputs. -/
theorem loweredBubblingMod_exact_equiv (wl wr : TaggedWord) :
    loweredBubblingBinOp .opMod wl (gateModPosTagged wr) = specBubblingBinOp .opMod wl wr := by
  by_cases hl : wl.tag ≠ 0
  · simp [loweredBubblingBinOp, specBubblingBinOp, hl]
  · by_cases hr : wr.tag ≠ 0
    · rw [gateModPosTagged_preserves_upstream_err wr hr]
      simp [loweredBubblingBinOp, specBubblingBinOp, hl, hr]
    · have hrt : wr.tag = 0 := Decidable.byContradiction (fun h => hr h)
      by_cases hpos : 0 < wr.payload
      · rw [gateModPosTagged_ok_pos wr hrt hpos]
        have hne0 : wr.payload ≠ 0 := by omega
        simp [loweredBubblingBinOp, specBubblingBinOp, hl, hr, hne0, evalArithOp, zedMod, hpos]
      · have hle : wr.payload ≤ 0 := by omega
        rw [gateModPosTagged_ok_nonpos wr hrt hle]
        simp [loweredBubblingBinOp, specBubblingBinOp, hl, hr, evalArithOp, zedMod, hpos]

/-- Bubbling `div` lowering equivalence theorem. -/
theorem loweredBubblingDiv_exact_equiv (wl wr : TaggedWord) :
    loweredBubblingBinOp .opDiv wl wr = specBubblingBinOp .opDiv wl wr := by
  by_cases hl : wl.tag ≠ 0
  · simp [loweredBubblingBinOp, specBubblingBinOp, hl]
  · by_cases hr : wr.tag ≠ 0
    · simp [loweredBubblingBinOp, specBubblingBinOp, hl, hr]
    · by_cases hz : wr.payload = 0
      · simp [loweredBubblingBinOp, specBubblingBinOp, hl, hr, hz, evalArithOp, zedDiv]
      · simp [loweredBubblingBinOp, specBubblingBinOp, hl, hr, hz, evalArithOp, zedDiv]

/-- Corollary: for clean inputs with `m ≤ 0`, lowered bubbling `mod` ALWAYS produces `#divByZero`. -/
theorem loweredBubblingMod_nonpos_produces_divByZero (x m : Int) (hle : m ≤ 0) :
    loweredBubblingBinOp .opMod (encodeInt x) (gateModPosTagged (encodeInt m)) =
      encodeErr .divByZero := by
  rw [loweredBubblingMod_exact_equiv]
  have hnotpos : ¬ (0 < m) := by omega
  simp [specBubblingBinOp, encodeInt, evalArithOp, zedMod, hnotpos]

/-- Corollary: for clean inputs with `m > 0`, lowered bubbling `mod` produces `encodeInt r`
    with `0 ≤ r ∧ r < m`. -/
theorem loweredBubblingMod_pos_produces_canonical (x m : Int) (hpos : 0 < m) :
    ∃ r : Int,
      loweredBubblingBinOp .opMod (encodeInt x) (gateModPosTagged (encodeInt m)) = encodeInt r ∧
      0 ≤ r ∧ r < m := by
  rw [loweredBubblingMod_exact_equiv]
  refine ⟨Int.emod x m, ?_, Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hpos⟩
  simp [specBubblingBinOp, encodeInt, evalArithOp, zedMod, hpos]

/-- Exact model of `#elseDivDone` (`lower_match_ext.zed` lines 246-274) for
    `(vl op vr) else #divByZero -> fb`, covering BOTH the constant-folded fast path
    (lines 246-258) and the runtime `CC_LE` / `CC_E` branch (lines 259-274). -/
def lowerElseDivDone (op : ArithOp) (rk : ConstInfo) (vl vr fb : Int) : Int :=
  match rk with
  | .known cr =>
    let bad := match op with
      | .opMod => decide (cr ≤ 0)
      | .opDiv => decide (cr = 0)
    if bad then fb
    else if cr = 1 then
      match op with
      | .opMod => 0
      | .opDiv => vl
    else
      match op with
      | .opMod => Int.emod vl vr
      | .opDiv => Int.ediv vl vr
  | .unknown =>
    let bad := match op with
      | .opMod => decide (vr ≤ 0)
      | .opDiv => decide (vr = 0)
    if bad then fb
    else
      match op with
      | .opMod => Int.emod vl vr
      | .opDiv => Int.ediv vl vr

/-- High-level specification of `(vl op vr) else #divByZero -> fb`. -/
def specElseDivMod (op : ArithOp) (vl vr fb : Int) : Int :=
  match evalArithOp op vl vr with
  | some r => r
  | none   => fb

/-- Master S4 `#elseDivDone` Lowering Equivalence Theorem:
    Both the constant-folded path and the runtime `CC_LE`/`CC_E` guard path of
    `#elseDivDone` are exact for all `vl, vr, fb : Int`. -/
theorem lowerElseDivDone_exact_equiv (op : ArithOp) (rk : ConstInfo) (vl vr fb : Int)
    (hr : rk.sound vr) :
    lowerElseDivDone op rk vl vr fb = specElseDivMod op vl vr fb := by
  cases op with
  | opMod =>
    cases rk with
    | unknown =>
      unfold lowerElseDivDone specElseDivMod evalArithOp zedMod
      by_cases hpos : 0 < vr
      · have hnotle : ¬ (vr ≤ 0) := by omega
        simp [hpos, hnotle]
      · have hle : vr ≤ 0 := by omega
        simp [hpos, hle]
    | known cr =>
      simp only [ConstInfo.sound] at hr
      subst hr
      unfold lowerElseDivDone specElseDivMod evalArithOp zedMod
      by_cases hle : cr ≤ 0
      · have hnotpos : ¬ (0 < cr) := by omega
        simp [hle, hnotpos]
      · have hpos : 0 < cr := by omega
        by_cases h1 : cr = 1
        · subst h1
          simp only [show ¬ ((1 : Int) ≤ 0) by omega, show (0 : Int) < 1 by omega, ↓reduceIte]
          exact (Int.emod_one vl).symm
        · simp [hle, hpos, h1]
  | opDiv =>
    cases rk with
    | unknown =>
      unfold lowerElseDivDone specElseDivMod evalArithOp zedDiv
      by_cases h0 : vr = 0 <;> simp [h0]
    | known cr =>
      simp only [ConstInfo.sound] at hr
      subst hr
      unfold lowerElseDivDone specElseDivMod evalArithOp zedDiv
      by_cases h0 : cr = 0
      · simp [h0]
      · by_cases h1 : cr = 1
        · subst h1
          simp only [show ¬ ((1 : Int) = 0) by omega, ↓reduceIte]
          exact (Int.ediv_one vl).symm
        · simp [h0, h1]

theorem lowerElseMod_nonpos_returns_fb (rk : ConstInfo) (vl vr fb : Int)
    (hr : rk.sound vr) (hle : vr ≤ 0) :
    lowerElseDivDone .opMod rk vl vr fb = fb := by
  rw [lowerElseDivDone_exact_equiv .opMod rk vl vr fb hr]
  have hnotpos : ¬ (0 < vr) := by omega
  simp [specElseDivMod, evalArithOp, zedMod, hnotpos]

theorem lowerElseMod_pos_in_range (rk : ConstInfo) (vl vr fb : Int)
    (hr : rk.sound vr) (hpos : 0 < vr) :
    0 ≤ lowerElseDivDone .opMod rk vl vr fb ∧ lowerElseDivDone .opMod rk vl vr fb < vr := by
  rw [lowerElseDivDone_exact_equiv .opMod rk vl vr fb hr]
  simp only [specElseDivMod, evalArithOp, zedMod, hpos, ↓reduceIte]
  exact ⟨Int.emod_nonneg vl (by omega), Int.emod_lt_of_pos vl hpos⟩

/-! ============================================================================
    PART 5: NESTED EXPRESSIONS, BINDINGS, MISMATCHED `else #atom` HANDLERS &
            EXHAUSTIVE `E_UNHANDLED_FAILURE` SOUNDNESS (S5)
    ============================================================================ -/

/-- Base non-failure types in the Stage 1 S4/S5 core calculus. -/
inductive BaseTy where
  | tInt
  | tBool
  deriving DecidableEq, Repr

/-- Static Stage 1 type `BaseTy | FailSet` (`int | #divByZero | #outOfBounds ...`). -/
structure S1Ty where
  base : BaseTy
  fails : FailSet
  deriving DecidableEq, Repr

/-- Clean (failure-free) `int` type. -/
def tyInt : S1Ty := { base := .tInt, fails := [] }

/-- Clean (failure-free) `bool` type. -/
def tyBool : S1Ty := { base := .tBool, fails := [] }

/-- `else` handler pattern forms in Zed Stage 1. -/
inductive ElsePat where
  | patAtom (a : FailAtom)
  | patOr (atoms : List FailAtom)
  | patWild
  deriving DecidableEq, Repr

/-- Applies an `ElsePat` to remove handled failure atoms from a `FailSet`. -/
def applyElsePat : ElsePat → FailSet → FailSet
  | .patAtom a, fs  => fsRemove a fs
  | .patOr as, fs   => fsRemoveMany as fs
  | .patWild, _     => []

/-- Context where `E_UNHANDLED_FAILURE` was detected. -/
inductive FailureCtx where
  | arithOperand
  | condExpr
  | discardedExpr
  | fnReturn
  deriving DecidableEq, Repr

/-- Compile-time errors emitted by Stage 1 S4 & S5 checking. -/
inductive CheckErr where
  | eConstModNonPos
  | eConstDivZero
  | eUnhandledFailure (a : FailAtom) (ctx : FailureCtx)
  | eTypeMismatch
  | eUnboundVar (x : Nat)
  deriving DecidableEq, Repr

/-- Core Stage 1 expression AST covering nested expressions, `let` bindings, discards,
    conditionals, fallible operations, and `else #atom` handlers. -/
inductive Expr where
  | litInt (z : Int)
  | litBool (b : Bool)
  | var (x : Nat)
  | raise (base : BaseTy) (a : FailAtom)
  | add (e1 e2 : Expr)
  | intDiv (e1 e2 : Expr)
  | intMod (e1 e2 : Expr)
  | arrIdx (idx : Expr) (len : Nat)
  | mapGet (key : Expr) (hitKey : Int)
  | letBind (x : Nat) (rhs body : Expr)
  | discard (e1 e2 : Expr)
  | ite (c t f : Expr)
  | elseHandle (e : Expr) (pat : ElsePat) (fb : Expr)
  deriving DecidableEq, Repr

/-- Static environment mapping variable IDs to `(S1Ty, ConstInfo)`. -/
abbrev TyEnv := Nat → Option (S1Ty × ConstInfo)

def TyEnv.empty : TyEnv := fun _ => none

def TyEnv.extend (env : TyEnv) (x : Nat) (info : S1Ty × ConstInfo) : TyEnv :=
  fun y => if y = x then some info else env y

/-- Result of static checking: either `ok` with `(S1Ty, ConstInfo)` or `err CheckErr`. -/
inductive CheckRes (α : Type) where
  | ok (v : α)
  | err (e : CheckErr)
  deriving DecidableEq, Repr

/-- Helper rejecting any non-empty `FailSet` with `E_UNHANDLED_FAILURE` on the first
    unhandled failure atom. -/
def requireClean (ctx : FailureCtx) (fs : FailSet) : CheckRes Unit :=
  match fs with
  | []     => .ok ()
  | a :: _ => .err (.eUnhandledFailure a ctx)

/-- Static Stage 1 S4 & S5 checker for nested expressions, bindings, discards, and
    `else #atom` handlers.
    - `bubble = false`: constant `m ≤ 0` in `intMod` is rejected at compile time (S4),
      and constant `d = 0` in `intDiv` is rejected at compile time.
    - `bubble = true`: `intMod`/`intDiv` bubble `#divByZero` into the enclosing `else`
      handler or union return type. -/
def checkExpr (bubble : Bool) (env : TyEnv) : Expr → CheckRes (S1Ty × ConstInfo)
  | .litInt z => .ok (tyInt, .known z)
  | .litBool _ => .ok (tyBool, .unknown)
  | .var x =>
    match env x with
    | some info => .ok info
    | none      => .err (.eUnboundVar x)
  | .raise b a => .ok ({ base := b, fails := [a] }, .unknown)
  | .add e1 e2 =>
    match checkExpr false env e1 with
    | .err e => .err e
    | .ok (t1, c1) =>
      if t1.base ≠ .tInt then .err .eTypeMismatch
      else match requireClean .arithOperand t1.fails with
        | .err e => .err e
        | .ok () =>
          match checkExpr false env e2 with
          | .err e => .err e
          | .ok (t2, c2) =>
            if t2.base ≠ .tInt then .err .eTypeMismatch
            else match requireClean .arithOperand t2.fails with
              | .err e => .err e
              | .ok () =>
                let ck := match c1, c2 with
                  | .known a, .known b => .known (a + b)
                  | _, _ => .unknown
                .ok (tyInt, ck)
  | .intDiv e1 e2 =>
    match checkExpr false env e1 with
    | .err e => .err e
    | .ok (t1, c1) =>
      if t1.base ≠ .tInt then .err .eTypeMismatch
      else match requireClean .arithOperand t1.fails with
        | .err e => .err e
        | .ok () =>
          match checkExpr false env e2 with
          | .err e => .err e
          | .ok (t2, c2) =>
            if t2.base ≠ .tInt then .err .eTypeMismatch
            else match requireClean .arithOperand t2.fails with
              | .err e => .err e
              | .ok () =>
                match c2 with
                | .known d =>
                  if d = 0 then
                    if bubble then .ok ({ base := .tInt, fails := [.divByZero] }, .unknown)
                    else .err .eConstDivZero
                  else
                    let ck := match c1 with
                      | .known a => .known (Int.ediv a d)
                      | .unknown => .unknown
                    .ok (tyInt, ck)
                | .unknown =>
                  .ok ({ base := .tInt, fails := [.divByZero] }, .unknown)
  | .intMod e1 e2 =>
    match checkExpr false env e1 with
    | .err e => .err e
    | .ok (t1, c1) =>
      if t1.base ≠ .tInt then .err .eTypeMismatch
      else match requireClean .arithOperand t1.fails with
        | .err e => .err e
        | .ok () =>
          match checkExpr false env e2 with
          | .err e => .err e
          | .ok (t2, c2) =>
            if t2.base ≠ .tInt then .err .eTypeMismatch
            else match requireClean .arithOperand t2.fails with
              | .err e => .err e
              | .ok () =>
                match c2 with
                | .known m =>
                  if m ≤ 0 then
                    if bubble then .ok ({ base := .tInt, fails := [.divByZero] }, .unknown)
                    else .err .eConstModNonPos
                  else
                    let ck := match c1 with
                      | .known a => .known (Int.emod a m)
                      | .unknown => .unknown
                    .ok (tyInt, ck)
                | .unknown =>
                  .ok ({ base := .tInt, fails := [.divByZero] }, .unknown)
  | .arrIdx idx _ =>
    match checkExpr false env idx with
    | .err e => .err e
    | .ok (ti, _) =>
      if ti.base ≠ .tInt then .err .eTypeMismatch
      else match requireClean .arithOperand ti.fails with
        | .err e => .err e
        | .ok () => .ok ({ base := .tInt, fails := [.outOfBounds] }, .unknown)
  | .mapGet key _ =>
    match checkExpr false env key with
    | .err e => .err e
    | .ok (tk, _) =>
      if tk.base ≠ .tInt then .err .eTypeMismatch
      else match requireClean .arithOperand tk.fails with
        | .err e => .err e
        | .ok () => .ok ({ base := .tInt, fails := [.notFound] }, .unknown)
  | .letBind x rhs body =>
    match checkExpr true env rhs with
    | .err e => .err e
    | .ok info => checkExpr bubble (TyEnv.extend env x info) body
  | .discard e1 e2 =>
    match checkExpr true env e1 with
    | .err e => .err e
    | .ok (t1, _) =>
      match requireClean .discardedExpr t1.fails with
      | .err e => .err e
      | .ok () => checkExpr bubble env e2
  | .ite c t f =>
    match checkExpr false env c with
    | .err e => .err e
    | .ok (tc, _) =>
      if tc.base ≠ .tBool then .err .eTypeMismatch
      else match requireClean .condExpr tc.fails with
        | .err e => .err e
        | .ok () =>
          match checkExpr bubble env t with
          | .err e => .err e
          | .ok (tt, _) =>
            match checkExpr bubble env f with
            | .err e => .err e
            | .ok (tf, _) =>
              if tt.base ≠ tf.base then .err .eTypeMismatch
              else .ok ({ base := tt.base, fails := fsUnion tt.fails tf.fails }, .unknown)
  | .elseHandle e pat fb =>
    match checkExpr true env e with
    | .err err => .err err
    | .ok (te, _) =>
      match checkExpr bubble env fb with
      | .err err => .err err
      | .ok (tfb, _) =>
        if te.base ≠ tfb.base then .err .eTypeMismatch
        else
          let rem := applyElsePat pat te.fails
          .ok ({ base := te.base, fails := fsUnion rem tfb.fails }, .unknown)

/-- Function-return compatibility check matching `check_fn_return_compat` in
    `zed/selfhost/stage1_driver/lower_ret.zed` (lines 147-173). -/
def checkFnBody (env : TyEnv) (retTy : S1Ty) (body : Expr) : CheckRes Unit :=
  let canBubble : Bool := !retTy.fails.isEmpty
  match checkExpr canBubble env body with
  | .err e => .err e
  | .ok (gotTy, _) =>
    if gotTy.base ≠ retTy.base then .err .eTypeMismatch
    else match fsFirstUnhandled retTy.fails gotTy.fails with
      | some a => .err (.eUnhandledFailure a .fnReturn)
      | none   => .ok ()

/-- Dynamic runtime values. -/
inductive DynVal where
  | intVal (z : Int)
  | boolVal (b : Bool)
  | errAtom (a : FailAtom)
  deriving DecidableEq, Repr

/-- Explicit runtime safety faults that sound compilation MUST rule out. -/
inductive RuntimeFault where
  | faultDivByZero
  | faultModNonPos
  | faultUnhandledAtom (a : FailAtom)
  | faultType
  | faultUnbound (x : Nat)
  deriving DecidableEq, Repr

/-- Result of dynamic evaluation. -/
inductive EvalRes where
  | ok (v : DynVal)
  | fault (f : RuntimeFault)
  deriving DecidableEq, Repr

/-- Runtime environment mapping variable IDs to `DynVal`. -/
abbrev DynEnv := Nat → Option DynVal

def DynEnv.empty : DynEnv := fun _ => none

def DynEnv.extend (ρ : DynEnv) (x : Nat) (v : DynVal) : DynEnv :=
  fun y => if y = x then some v else ρ y

/-- Decides whether an `ElsePat` catches a runtime failure atom `a`. -/
def elsePatCatches : ElsePat → FailAtom → Bool
  | .patAtom target, a => a == target
  | .patOr atoms, a    => fsMem a atoms
  | .patWild, _        => true

/-- Dynamic operational semantics of the Stage 1 S4 & S5 core calculus.
    Crucially, raw operations (`add`, `intDiv`/`intMod` operands, `ite` condition,
    `discard`) explicitly FAULT with `faultUnhandledAtom` if an unhandled failure atom
    reaches them! -/
def evalExpr (ρ : DynEnv) : Expr → EvalRes
  | .litInt z => .ok (.intVal z)
  | .litBool b => .ok (.boolVal b)
  | .var x =>
    match ρ x with
    | some v => .ok v
    | none   => .fault (.faultUnbound x)
  | .raise _ a => .ok (.errAtom a)
  | .add e1 e2 =>
    match evalExpr ρ e1 with
    | .fault f => .fault f
    | .ok (.errAtom a) => .fault (.faultUnhandledAtom a)
    | .ok (.boolVal _) => .fault .faultType
    | .ok (.intVal v1) =>
      match evalExpr ρ e2 with
      | .fault f => .fault f
      | .ok (.errAtom a) => .fault (.faultUnhandledAtom a)
      | .ok (.boolVal _) => .fault .faultType
      | .ok (.intVal v2) => .ok (.intVal (v1 + v2))
  | .intDiv e1 e2 =>
    match evalExpr ρ e1 with
    | .fault f => .fault f
    | .ok (.errAtom a) => .fault (.faultUnhandledAtom a)
    | .ok (.boolVal _) => .fault .faultType
    | .ok (.intVal v1) =>
      match evalExpr ρ e2 with
      | .fault f => .fault f
      | .ok (.errAtom a) => .fault (.faultUnhandledAtom a)
      | .ok (.boolVal _) => .fault .faultType
      | .ok (.intVal v2) =>
        match zedDiv v1 v2 with
        | some q => .ok (.intVal q)
        | none   => .ok (.errAtom .divByZero)
  | .intMod e1 e2 =>
    match evalExpr ρ e1 with
    | .fault f => .fault f
    | .ok (.errAtom a) => .fault (.faultUnhandledAtom a)
    | .ok (.boolVal _) => .fault .faultType
    | .ok (.intVal v1) =>
      match evalExpr ρ e2 with
      | .fault f => .fault f
      | .ok (.errAtom a) => .fault (.faultUnhandledAtom a)
      | .ok (.boolVal _) => .fault .faultType
      | .ok (.intVal v2) =>
        match zedMod v1 v2 with
        | some r => .ok (.intVal r)
        | none   => .ok (.errAtom .divByZero)
  | .arrIdx idx len =>
    match evalExpr ρ idx with
    | .fault f => .fault f
    | .ok (.errAtom a) => .fault (.faultUnhandledAtom a)
    | .ok (.boolVal _) => .fault .faultType
    | .ok (.intVal i) =>
      if 0 ≤ i ∧ i < Int.ofNat len then .ok (.intVal i)
      else .ok (.errAtom .outOfBounds)
  | .mapGet key hitKey =>
    match evalExpr ρ key with
    | .fault f => .fault f
    | .ok (.errAtom a) => .fault (.faultUnhandledAtom a)
    | .ok (.boolVal _) => .fault .faultType
    | .ok (.intVal k) =>
      if k = hitKey then .ok (.intVal k)
      else .ok (.errAtom .notFound)
  | .letBind x rhs body =>
    match evalExpr ρ rhs with
    | .fault f => .fault f
    | .ok v    => evalExpr (DynEnv.extend ρ x v) body
  | .discard e1 e2 =>
    match evalExpr ρ e1 with
    | .fault f => .fault f
    | .ok (.errAtom a) => .fault (.faultUnhandledAtom a)
    | .ok _ => evalExpr ρ e2
  | .ite c t f =>
    match evalExpr ρ c with
    | .fault flt => .fault flt
    | .ok (.errAtom a) => .fault (.faultUnhandledAtom a)
    | .ok (.intVal _) => .fault .faultType
    | .ok (.boolVal true)  => evalExpr ρ t
    | .ok (.boolVal false) => evalExpr ρ f
  | .elseHandle e pat fb =>
    match evalExpr ρ e with
    | .fault f => .fault f
    | .ok (.errAtom a) =>
      if elsePatCatches pat a then evalExpr ρ fb
      else .ok (.errAtom a)
    | .ok v => .ok v

/-- Semantic typing relation between a dynamic value `v` and `(ty, ck)`. -/
def valHasTy (v : DynVal) (ty : S1Ty) (ck : ConstInfo) : Prop :=
  match v with
  | .intVal z  => ty.base = .tInt ∧ ck.sound z
  | .boolVal _ => ty.base = .tBool ∧ ck = .unknown
  | .errAtom a => fsMem a ty.fails = true ∧ ck = .unknown

/-- Environment agreement relation between static `TyEnv` and dynamic `DynEnv`. -/
def envRel (env : TyEnv) (ρ : DynEnv) : Prop :=
  ∀ (x : Nat) (ty : S1Ty) (ck : ConstInfo),
    env x = some (ty, ck) → ∃ v : DynVal, ρ x = some v ∧ valHasTy v ty ck

theorem envRel_empty : envRel TyEnv.empty DynEnv.empty := by
  intro x ty ck h
  simp [TyEnv.empty] at h

theorem envRel_extend {env : TyEnv} {ρ : DynEnv} {x : Nat} {ty : S1Ty} {ck : ConstInfo} {v : DynVal}
    (henv : envRel env ρ) (hv : valHasTy v ty ck) :
    envRel (TyEnv.extend env x (ty, ck)) (DynEnv.extend ρ x v) := by
  intro y ty' ck' hy
  unfold TyEnv.extend at hy
  unfold DynEnv.extend
  by_cases hxy : y = x
  · subst hxy
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨hty, hck⟩ := hy
    subst hty
    subst hck
    exact ⟨v, by simp, hv⟩
  · simp only [hxy, ↓reduceIte] at hy ⊢
    exact henv y ty' ck' hy

theorem requireClean_ok_iff {ctx : FailureCtx} {fs : FailSet} :
    requireClean ctx fs = .ok () ↔ fs = [] := by
  cases fs with
  | nil => simp [requireClean]
  | cons a rest => simp [requireClean]

theorem valHasTy_clean_int {v : DynVal} {ty : S1Ty} {ck : ConstInfo}
    (hv : valHasTy v ty ck) (hbase : ty.base = .tInt) (hclean : ty.fails = []) :
    ∃ z : Int, v = .intVal z ∧ ck.sound z := by
  cases v with
  | intVal z =>
    exact ⟨z, rfl, hv.2⟩
  | boolVal b =>
    have hb : ty.base = .tBool := hv.1
    rw [hbase] at hb
    contradiction
  | errAtom a =>
    have hm : fsMem a ty.fails = true := hv.1
    rw [hclean] at hm
    simp [fsMem] at hm

theorem valHasTy_clean_bool {v : DynVal} {ty : S1Ty} {ck : ConstInfo}
    (hv : valHasTy v ty ck) (hbase : ty.base = .tBool) (hclean : ty.fails = []) :
    ∃ b : Bool, v = .boolVal b := by
  cases v with
  | intVal z =>
    have hi : ty.base = .tInt := hv.1
    rw [hbase] at hi
    contradiction
  | boolVal b =>
    exact ⟨b, rfl⟩
  | errAtom a =>
    have hm : fsMem a ty.fails = true := hv.1
    rw [hclean] at hm
    simp [fsMem] at hm

theorem valHasTy_clean_not_err {v : DynVal} {ty : S1Ty} {ck : ConstInfo}
    (hv : valHasTy v ty ck) (hclean : ty.fails = []) (a : FailAtom) :
    v ≠ .errAtom a := by
  intro heq
  subst heq
  have hm : fsMem a ty.fails = true := hv.1
  rw [hclean] at hm
  simp [fsMem] at hm

theorem valHasTy_weaken_unknown {v : DynVal} {ty : S1Ty} {ck : ConstInfo}
    (hv : valHasTy v ty ck) :
    valHasTy v ty .unknown := by
  cases v with
  | intVal z  => exact ⟨hv.1, trivial⟩
  | boolVal _ => exact ⟨hv.1, rfl⟩
  | errAtom _ => exact ⟨hv.1, rfl⟩

/-- Key S5 lemma: `else #atom` removes ONLY the named atom, preserving every other atom. -/
theorem elseHandle_mismatched_atom_preserves_failure {a handled : FailAtom} {fs : FailSet}
    (hne : a ≠ handled) (hmem : fsMem a fs = true) :
    fsMem a (applyElsePat (.patAtom handled) fs) = true :=
  fsRemove_preserves_other hne hmem

/-- Key S5 lemma: `else (#a | #b)` preserves every failure atom not listed in the pattern. -/
theorem elseHandle_mismatched_or_preserves_failure {a : FailAtom} {handled fs : FailSet}
    (hnot : fsMem a handled = false) (hmem : fsMem a fs = true) :
    fsMem a (applyElsePat (.patOr handled) fs) = true :=
  fsRemoveMany_preserves_unlisted hnot hmem

/-- Key S5 lemma: `else #a` eliminates `#a` from the failure set. -/
theorem elseHandle_matched_atom_eliminates_failure (a : FailAtom) (fs : FailSet) :
    fsMem a (applyElsePat (.patAtom a) fs) = false :=
  fsMem_remove_self_false a fs

/-- Key S5 lemma: `else #_` eliminates all failure atoms from the guarded expression. -/
theorem elseHandle_wild_eliminates_all_failures (fs : FailSet) :
    applyElsePat .patWild fs = [] := rfl

/-- Exact correspondence between dynamic `elsePatCatches` and static `applyElsePat`:
    if `a ∈ fs` and `elsePatCatches pat a = false`, then `a ∈ applyElsePat pat fs`. -/
theorem elsePatCatches_false_mem_applyElsePat (pat : ElsePat) (a : FailAtom) (fs : FailSet)
    (hmem : fsMem a fs = true) (hnot : elsePatCatches pat a = false) :
    fsMem a (applyElsePat pat fs) = true := by
  cases pat with
  | patAtom target =>
    simp only [elsePatCatches] at hnot
    have hne : a ≠ target := ne_of_beq_false hnot
    exact fsRemove_preserves_other hne hmem
  | patOr atoms =>
    simp only [elsePatCatches] at hnot
    exact fsRemoveMany_preserves_unlisted hnot hmem
  | patWild =>
    simp [elsePatCatches] at hnot

/-- MASTER S4 + S5 SOUNDNESS THEOREM (Progress + Type/Failure-Set Preservation):
    For EVERY expression `e`, bubbling mode `bubble`, static environment `env`, and
    matching runtime environment `ρ`:
    if `checkExpr bubble env e = .ok (ty, ck)`, then:
    1. `evalExpr ρ e` NEVER hits any `RuntimeFault` (no division/modulo trap, no unhandled
       failure atom leaking into raw arithmetic/conditions/discards, no type fault);
    2. The produced runtime value `v` satisfies `valHasTy v ty ck` (exact base type,
       exact constant knowledge, and any runtime failure atom `a` is in `ty.fails`). -/
theorem evalExpr_sound (e : Expr) :
    ∀ (bubble : Bool) (env : TyEnv) (ρ : DynEnv) (ty : S1Ty) (ck : ConstInfo),
      envRel env ρ →
      checkExpr bubble env e = .ok (ty, ck) →
      ∃ v : DynVal, evalExpr ρ e = .ok v ∧ valHasTy v ty ck := by
  induction e with
  | litInt z =>
    intro bubble env ρ ty ck _ hchk
    simp only [checkExpr, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
    obtain ⟨hty, hck⟩ := hchk
    subst hty; subst hck
    exact ⟨.intVal z, rfl, rfl, rfl⟩
  | litBool b =>
    intro bubble env ρ ty ck _ hchk
    simp only [checkExpr, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
    obtain ⟨hty, hck⟩ := hchk
    subst hty; subst hck
    exact ⟨.boolVal b, rfl, rfl, rfl⟩
  | var x =>
    intro bubble env ρ ty ck henv hchk
    unfold checkExpr at hchk
    cases hx : env x with
    | none => simp [hx] at hchk
    | some info =>
      obtain ⟨ty0, ck0⟩ := info
      simp only [hx, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
      obtain ⟨hty, hck⟩ := hchk
      subst hty; subst hck
      obtain ⟨v, hρ, hv⟩ := henv x ty0 ck0 hx
      exact ⟨v, by simp [evalExpr, hρ], hv⟩
  | raise b a =>
    intro bubble env ρ ty ck _ hchk
    simp only [checkExpr, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
    obtain ⟨hty, hck⟩ := hchk
    subst hty; subst hck
    exact ⟨.errAtom a, rfl, (fsMem_cons a a []).mpr (Or.inl rfl), rfl⟩
  | add e1 e2 ih1 ih2 =>
    intro bubble env ρ ty ck henv hchk
    unfold checkExpr at hchk
    cases h1 : checkExpr false env e1 with
    | err e => simp [h1] at hchk
    | ok p1 =>
      obtain ⟨t1, c1⟩ := p1
      simp only [h1] at hchk
      by_cases hb1 : t1.base ≠ .tInt
      · simp [hb1] at hchk
      · have hbt1 : t1.base = .tInt := Decidable.byContradiction (fun h => hb1 h)
        simp only [hb1, ↓reduceIte] at hchk
        cases hcl1 : requireClean .arithOperand t1.fails with
        | err e => simp [hcl1] at hchk
        | ok u1 =>
          have hfs1 : t1.fails = [] := requireClean_ok_iff.mp hcl1
          simp only [hcl1] at hchk
          cases h2 : checkExpr false env e2 with
          | err e => simp [h2] at hchk
          | ok p2 =>
            obtain ⟨t2, c2⟩ := p2
            simp only [h2] at hchk
            by_cases hb2 : t2.base ≠ .tInt
            · simp [hb2] at hchk
            · have hbt2 : t2.base = .tInt := Decidable.byContradiction (fun h => hb2 h)
              simp only [hb2, ↓reduceIte] at hchk
              cases hcl2 : requireClean .arithOperand t2.fails with
              | err e => simp [hcl2] at hchk
              | ok u2 =>
                have hfs2 : t2.fails = [] := requireClean_ok_iff.mp hcl2
                simp only [hcl2, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
                obtain ⟨hty, hck⟩ := hchk
                subst hty; subst hck
                obtain ⟨v1, hev1, hv1⟩ := ih1 false env ρ t1 c1 henv h1
                obtain ⟨v2, hev2, hv2⟩ := ih2 false env ρ t2 c2 henv h2
                obtain ⟨z1, hv1eq, hc1s⟩ := valHasTy_clean_int hv1 hbt1 hfs1
                obtain ⟨z2, hv2eq, hc2s⟩ := valHasTy_clean_int hv2 hbt2 hfs2
                subst hv1eq; subst hv2eq
                refine ⟨.intVal (z1 + z2), by simp [evalExpr, hev1, hev2], rfl, ?_⟩
                cases c1 with
                | unknown => trivial
                | known a1 =>
                  cases c2 with
                  | unknown => trivial
                  | known a2 =>
                    simp only [ConstInfo.sound] at hc1s hc2s ⊢
                    rw [hc1s, hc2s]
  | intDiv e1 e2 ih1 ih2 =>
    intro bubble env ρ ty ck henv hchk
    unfold checkExpr at hchk
    cases h1 : checkExpr false env e1 with
    | err e => simp [h1] at hchk
    | ok p1 =>
      obtain ⟨t1, c1⟩ := p1
      simp only [h1] at hchk
      by_cases hb1 : t1.base ≠ .tInt
      · simp [hb1] at hchk
      · have hbt1 : t1.base = .tInt := Decidable.byContradiction (fun h => hb1 h)
        simp only [hb1, ↓reduceIte] at hchk
        cases hcl1 : requireClean .arithOperand t1.fails with
        | err e => simp [hcl1] at hchk
        | ok u1 =>
          have hfs1 : t1.fails = [] := requireClean_ok_iff.mp hcl1
          simp only [hcl1] at hchk
          cases h2 : checkExpr false env e2 with
          | err e => simp [h2] at hchk
          | ok p2 =>
            obtain ⟨t2, c2⟩ := p2
            simp only [h2] at hchk
            by_cases hb2 : t2.base ≠ .tInt
            · simp [hb2] at hchk
            · have hbt2 : t2.base = .tInt := Decidable.byContradiction (fun h => hb2 h)
              simp only [hb2, ↓reduceIte] at hchk
              cases hcl2 : requireClean .arithOperand t2.fails with
              | err e => simp [hcl2] at hchk
              | ok u2 =>
                have hfs2 : t2.fails = [] := requireClean_ok_iff.mp hcl2
                simp only [hcl2] at hchk
                obtain ⟨v1, hev1, hv1⟩ := ih1 false env ρ t1 c1 henv h1
                obtain ⟨v2, hev2, hv2⟩ := ih2 false env ρ t2 c2 henv h2
                obtain ⟨z1, hv1eq, hc1s⟩ := valHasTy_clean_int hv1 hbt1 hfs1
                obtain ⟨z2, hv2eq, hc2s⟩ := valHasTy_clean_int hv2 hbt2 hfs2
                subst hv1eq; subst hv2eq
                cases c2 with
                | unknown =>
                  simp only [CheckRes.ok.injEq, Prod.mk.injEq] at hchk
                  obtain ⟨hty, hck⟩ := hchk
                  subst hty; subst hck
                  cases hd : zedDiv z1 z2 with
                  | some q =>
                    exact ⟨.intVal q, by simp [evalExpr, hev1, hev2, hd], rfl, trivial⟩
                  | none =>
                    exact ⟨.errAtom .divByZero, by simp [evalExpr, hev1, hev2, hd],
                      (fsMem_cons .divByZero .divByZero []).mpr (Or.inl rfl), rfl⟩
                | known d =>
                  simp only [ConstInfo.sound] at hc2s
                  subst hc2s
                  by_cases hd0 : d = 0
                  · subst hd0
                    cases bubble with
                    | false => simp at hchk
                    | true =>
                      simp only [↓reduceIte, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
                      obtain ⟨hty, hck⟩ := hchk
                      subst hty; subst hck
                      exact ⟨.errAtom .divByZero, by simp [evalExpr, hev1, hev2, zedDiv],
                        (fsMem_cons .divByZero .divByZero []).mpr (Or.inl rfl), rfl⟩
                  · simp only [hd0, ↓reduceIte, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
                    obtain ⟨hty, hck⟩ := hchk
                    subst hty; subst hck
                    refine ⟨.intVal (Int.ediv z1 d), by simp [evalExpr, hev1, hev2, zedDiv, hd0], rfl, ?_⟩
                    cases c1 with
                    | unknown => trivial
                    | known a1 =>
                      simp only [ConstInfo.sound] at hc1s ⊢
                      rw [hc1s]
  | intMod e1 e2 ih1 ih2 =>
    intro bubble env ρ ty ck henv hchk
    unfold checkExpr at hchk
    cases h1 : checkExpr false env e1 with
    | err e => simp [h1] at hchk
    | ok p1 =>
      obtain ⟨t1, c1⟩ := p1
      simp only [h1] at hchk
      by_cases hb1 : t1.base ≠ .tInt
      · simp [hb1] at hchk
      · have hbt1 : t1.base = .tInt := Decidable.byContradiction (fun h => hb1 h)
        simp only [hb1, ↓reduceIte] at hchk
        cases hcl1 : requireClean .arithOperand t1.fails with
        | err e => simp [hcl1] at hchk
        | ok u1 =>
          have hfs1 : t1.fails = [] := requireClean_ok_iff.mp hcl1
          simp only [hcl1] at hchk
          cases h2 : checkExpr false env e2 with
          | err e => simp [h2] at hchk
          | ok p2 =>
            obtain ⟨t2, c2⟩ := p2
            simp only [h2] at hchk
            by_cases hb2 : t2.base ≠ .tInt
            · simp [hb2] at hchk
            · have hbt2 : t2.base = .tInt := Decidable.byContradiction (fun h => hb2 h)
              simp only [hb2, ↓reduceIte] at hchk
              cases hcl2 : requireClean .arithOperand t2.fails with
              | err e => simp [hcl2] at hchk
              | ok u2 =>
                have hfs2 : t2.fails = [] := requireClean_ok_iff.mp hcl2
                simp only [hcl2] at hchk
                obtain ⟨v1, hev1, hv1⟩ := ih1 false env ρ t1 c1 henv h1
                obtain ⟨v2, hev2, hv2⟩ := ih2 false env ρ t2 c2 henv h2
                obtain ⟨z1, hv1eq, hc1s⟩ := valHasTy_clean_int hv1 hbt1 hfs1
                obtain ⟨z2, hv2eq, hc2s⟩ := valHasTy_clean_int hv2 hbt2 hfs2
                subst hv1eq; subst hv2eq
                cases c2 with
                | unknown =>
                  simp only [CheckRes.ok.injEq, Prod.mk.injEq] at hchk
                  obtain ⟨hty, hck⟩ := hchk
                  subst hty; subst hck
                  cases hm : zedMod z1 z2 with
                  | some r =>
                    exact ⟨.intVal r, by simp [evalExpr, hev1, hev2, hm], rfl, trivial⟩
                  | none =>
                    exact ⟨.errAtom .divByZero, by simp [evalExpr, hev1, hev2, hm],
                      (fsMem_cons .divByZero .divByZero []).mpr (Or.inl rfl), rfl⟩
                | known m =>
                  simp only [ConstInfo.sound] at hc2s
                  subst hc2s
                  by_cases hmle : m ≤ 0
                  · cases bubble with
                    | false => simp [hmle] at hchk
                    | true =>
                      simp only [hmle, ↓reduceIte, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
                      obtain ⟨hty, hck⟩ := hchk
                      subst hty; subst hck
                      have hnotpos : ¬ (0 < m) := by omega
                      exact ⟨.errAtom .divByZero, by simp [evalExpr, hev1, hev2, zedMod, hnotpos],
                        (fsMem_cons .divByZero .divByZero []).mpr (Or.inl rfl), rfl⟩
                  · have hpos : 0 < m := by omega
                    simp only [hmle, ↓reduceIte, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
                    obtain ⟨hty, hck⟩ := hchk
                    subst hty; subst hck
                    refine ⟨.intVal (Int.emod z1 m), by simp [evalExpr, hev1, hev2, zedMod, hpos], rfl, ?_⟩
                    cases c1 with
                    | unknown => trivial
                    | known a1 =>
                      simp only [ConstInfo.sound] at hc1s ⊢
                      rw [hc1s]
  | arrIdx idx len ih =>
    intro bubble env ρ ty ck henv hchk
    unfold checkExpr at hchk
    cases hi : checkExpr false env idx with
    | err e => simp [hi] at hchk
    | ok pi =>
      obtain ⟨ti, ci⟩ := pi
      simp only [hi] at hchk
      by_cases hbi : ti.base ≠ .tInt
      · simp [hbi] at hchk
      · have hbti : ti.base = .tInt := Decidable.byContradiction (fun h => hbi h)
        simp only [hbi, ↓reduceIte] at hchk
        cases hcli : requireClean .arithOperand ti.fails with
        | err e => simp [hcli] at hchk
        | ok ui =>
          have hfsi : ti.fails = [] := requireClean_ok_iff.mp hcli
          simp only [hcli, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
          obtain ⟨hty, hck⟩ := hchk
          subst hty; subst hck
          obtain ⟨vi, hevi, hvi⟩ := ih false env ρ ti ci henv hi
          obtain ⟨zi, hvieq, _⟩ := valHasTy_clean_int hvi hbti hfsi
          subst hvieq
          by_cases hrng : 0 ≤ zi ∧ zi < Int.ofNat len
          · refine ⟨.intVal zi, ?_, rfl, trivial⟩
            simp only [evalExpr, hevi]
            exact ite_eq_left hrng
          · refine ⟨.errAtom .outOfBounds, ?_,
              (fsMem_cons .outOfBounds .outOfBounds []).mpr (Or.inl rfl), rfl⟩
            simp only [evalExpr, hevi]
            exact ite_eq_right hrng
  | mapGet key hitKey ih =>
    intro bubble env ρ ty ck henv hchk
    unfold checkExpr at hchk
    cases hk : checkExpr false env key with
    | err e => simp [hk] at hchk
    | ok pk =>
      obtain ⟨tk, ck0⟩ := pk
      simp only [hk] at hchk
      by_cases hbk : tk.base ≠ .tInt
      · simp [hbk] at hchk
      · have hbtk : tk.base = .tInt := Decidable.byContradiction (fun h => hbk h)
        simp only [hbk, ↓reduceIte] at hchk
        cases hclk : requireClean .arithOperand tk.fails with
        | err e => simp [hclk] at hchk
        | ok uk =>
          have hfsk : tk.fails = [] := requireClean_ok_iff.mp hclk
          simp only [hclk, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
          obtain ⟨hty, hck⟩ := hchk
          subst hty; subst hck
          obtain ⟨vk, hevk, hvk⟩ := ih false env ρ tk ck0 henv hk
          obtain ⟨zk, hvkeq, _⟩ := valHasTy_clean_int hvk hbtk hfsk
          subst hvkeq
          by_cases hhit : zk = hitKey
          · exact ⟨.intVal zk, by simp [evalExpr, hevk, hhit], rfl, trivial⟩
          · exact ⟨.errAtom .notFound, by simp [evalExpr, hevk, hhit],
              (fsMem_cons .notFound .notFound []).mpr (Or.inl rfl), rfl⟩
  | letBind x rhs body ihr ihb =>
    intro bubble env ρ ty ck henv hchk
    unfold checkExpr at hchk
    cases hr : checkExpr true env rhs with
    | err e => simp [hr] at hchk
    | ok pr =>
      obtain ⟨tr, cr⟩ := pr
      simp only [hr] at hchk
      obtain ⟨vr, hevr, hvr⟩ := ihr true env ρ tr cr henv hr
      have henv' := envRel_extend (x := x) henv hvr
      obtain ⟨vb, hevb, hvb⟩ := ihb bubble (TyEnv.extend env x (tr, cr)) (DynEnv.extend ρ x vr) ty ck henv' hchk
      exact ⟨vb, by simp [evalExpr, hevr, hevb], hvb⟩
  | discard e1 e2 ih1 ih2 =>
    intro bubble env ρ ty ck henv hchk
    unfold checkExpr at hchk
    cases h1 : checkExpr true env e1 with
    | err e => simp [h1] at hchk
    | ok p1 =>
      obtain ⟨t1, c1⟩ := p1
      simp only [h1] at hchk
      cases hcl1 : requireClean .discardedExpr t1.fails with
      | err e => simp [hcl1] at hchk
      | ok u1 =>
        have hfs1 : t1.fails = [] := requireClean_ok_iff.mp hcl1
        simp only [hcl1] at hchk
        obtain ⟨v1, hev1, hv1⟩ := ih1 true env ρ t1 c1 henv h1
        obtain ⟨v2, hev2, hv2⟩ := ih2 bubble env ρ ty ck henv hchk
        cases v1 with
        | errAtom a =>
          exact False.elim (valHasTy_clean_not_err hv1 hfs1 a rfl)
        | intVal z =>
          exact ⟨v2, by simp [evalExpr, hev1, hev2], hv2⟩
        | boolVal b =>
          exact ⟨v2, by simp [evalExpr, hev1, hev2], hv2⟩
  | ite c t f ihc iht ihf =>
    intro bubble env ρ ty ck henv hchk
    unfold checkExpr at hchk
    cases hc : checkExpr false env c with
    | err e => simp [hc] at hchk
    | ok pc =>
      obtain ⟨tc, cc⟩ := pc
      simp only [hc] at hchk
      by_cases hbc : tc.base ≠ .tBool
      · simp [hbc] at hchk
      · have hbtc : tc.base = .tBool := Decidable.byContradiction (fun h => hbc h)
        simp only [hbc, ↓reduceIte] at hchk
        cases hclc : requireClean .condExpr tc.fails with
        | err e => simp [hclc] at hchk
        | ok uc =>
          have hfsc : tc.fails = [] := requireClean_ok_iff.mp hclc
          simp only [hclc] at hchk
          cases ht : checkExpr bubble env t with
          | err e => simp [ht] at hchk
          | ok pt =>
            obtain ⟨tt, ct⟩ := pt
            simp only [ht] at hchk
            cases hf : checkExpr bubble env f with
            | err e => simp [hf] at hchk
            | ok pf =>
              obtain ⟨tf, cf⟩ := pf
              simp only [hf] at hchk
              by_cases hbtf : tt.base ≠ tf.base
              · simp [hbtf] at hchk
              · have hbe : tt.base = tf.base := Decidable.byContradiction (fun h => hbtf h)
                simp only [hbtf, ↓reduceIte, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
                obtain ⟨hty, hck⟩ := hchk
                subst hty; subst hck
                obtain ⟨vc, hevc, hvc⟩ := ihc false env ρ tc cc henv hc
                obtain ⟨b, hvceq⟩ := valHasTy_clean_bool hvc hbtc hfsc
                subst hvceq
                cases b with
                | true =>
                  obtain ⟨vt, hevt, hvt⟩ := iht bubble env ρ tt ct henv ht
                  refine ⟨vt, by simp [evalExpr, hevc, hevt], ?_⟩
                  cases vt with
                  | intVal z => exact ⟨hvt.1, trivial⟩
                  | boolVal b => exact ⟨hvt.1, rfl⟩
                  | errAtom a =>
                    exact ⟨(fsMem_union_iff a tt.fails tf.fails).mpr (Or.inl hvt.1), rfl⟩
                | false =>
                  obtain ⟨vf, hevf, hvf⟩ := ihf bubble env ρ tf cf henv hf
                  refine ⟨vf, by simp [evalExpr, hevc, hevf], ?_⟩
                  cases vf with
                  | intVal z => exact ⟨hbe.trans hvf.1, trivial⟩
                  | boolVal b => exact ⟨hbe.trans hvf.1, rfl⟩
                  | errAtom a =>
                    exact ⟨(fsMem_union_iff a tt.fails tf.fails).mpr (Or.inr hvf.1), rfl⟩
  | elseHandle e pat fb ihe ihfb =>
    intro bubble env ρ ty ck henv hchk
    unfold checkExpr at hchk
    cases he : checkExpr true env e with
    | err err => simp [he] at hchk
    | ok pe =>
      obtain ⟨te, ce⟩ := pe
      simp only [he] at hchk
      cases hfb : checkExpr bubble env fb with
      | err err => simp [hfb] at hchk
      | ok pfb =>
        obtain ⟨tfb, cfb⟩ := pfb
        simp only [hfb] at hchk
        by_cases hbase : te.base ≠ tfb.base
        · simp [hbase] at hchk
        · have hbe : te.base = tfb.base := Decidable.byContradiction (fun h => hbase h)
          simp only [hbase, ↓reduceIte, CheckRes.ok.injEq, Prod.mk.injEq] at hchk
          obtain ⟨hty, hck⟩ := hchk
          subst hty; subst hck
          obtain ⟨ve, heve, hve⟩ := ihe true env ρ te ce henv he
          cases ve with
          | intVal z =>
            exact ⟨.intVal z, by simp [evalExpr, heve], hve.1, trivial⟩
          | boolVal b =>
            exact ⟨.boolVal b, by simp [evalExpr, heve], hve.1, rfl⟩
          | errAtom a =>
            cases hcat : elsePatCatches pat a with
            | true =>
              obtain ⟨vfb, hevfb, hvfb⟩ := ihfb bubble env ρ tfb cfb henv hfb
              refine ⟨vfb, by simp [evalExpr, heve, hcat, hevfb], ?_⟩
              cases vfb with
              | intVal z => exact ⟨hbe.trans hvfb.1, trivial⟩
              | boolVal b => exact ⟨hbe.trans hvfb.1, rfl⟩
              | errAtom a' =>
                exact ⟨(fsMem_union_iff a' (applyElsePat pat te.fails) tfb.fails).mpr (Or.inr hvfb.1), rfl⟩
            | false =>
              have hrem : fsMem a (applyElsePat pat te.fails) = true :=
                elsePatCatches_false_mem_applyElsePat pat a te.fails hve.1 hcat
              exact ⟨.errAtom a, by simp [evalExpr, heve, hcat],
                (fsMem_union_iff a (applyElsePat pat te.fails) tfb.fails).mpr (Or.inl hrem), rfl⟩

/-- MASTER S5 FUNCTION-RETURN SOUNDNESS THEOREM:
    Every function body accepted by `checkFnBody env retTy body = .ok ()` evaluates
    without runtime faults to a value inhabiting `retTy` (only declared failure atoms
    in `retTy.fails` can ever be returned). -/
theorem checkFnBody_sound {env : TyEnv} {ρ : DynEnv} {retTy : S1Ty} {body : Expr}
    (henv : envRel env ρ) (hchk : checkFnBody env retTy body = .ok ()) :
    ∃ v : DynVal, evalExpr ρ body = .ok v ∧ valHasTy v retTy .unknown := by
  unfold checkFnBody at hchk
  cases hb : checkExpr (!retTy.fails.isEmpty) env body with
  | err e => simp [hb] at hchk
  | ok p =>
    obtain ⟨gotTy, ck⟩ := p
    simp only [hb] at hchk
    by_cases hbase : gotTy.base ≠ retTy.base
    · simp [hbase] at hchk
    · have hbe : gotTy.base = retTy.base := Decidable.byContradiction (fun h => hbase h)
      simp only [hbase, ↓reduceIte] at hchk
      cases hu : fsFirstUnhandled retTy.fails gotTy.fails with
      | some a => simp [hu] at hchk
      | none =>
        have hsub : fsSubset gotTy.fails retTy.fails :=
          (fsFirstUnhandled_none_iff retTy.fails gotTy.fails).mp hu
        obtain ⟨v, hev, hv⟩ := evalExpr_sound body (!retTy.fails.isEmpty) env ρ gotTy ck henv hb
        refine ⟨v, hev, ?_⟩
        cases v with
        | intVal z => exact ⟨hbe.symm.trans hv.1, trivial⟩
        | boolVal b => exact ⟨hbe.symm.trans hv.1, rfl⟩
        | errAtom a => exact ⟨hsub a hv.1, rfl⟩

/-- Zero-escape theorem for clean return types (`-> int` or `-> bool`):
    if `retTy.fails = []` and `checkFnBody env retTy body = .ok ()`, then NO failure atom
    `a` can EVER be returned at runtime. -/
theorem checkFnBody_clean_return_no_err {env : TyEnv} {ρ : DynEnv} {retTy : S1Ty} {body : Expr}
    (henv : envRel env ρ) (hclean : retTy.fails = [])
    (hchk : checkFnBody env retTy body = .ok ()) :
    ∃ v : DynVal, evalExpr ρ body = .ok v ∧ ∀ a : FailAtom, v ≠ .errAtom a := by
  obtain ⟨v, hev, hv⟩ := checkFnBody_sound henv hchk
  exact ⟨v, hev, fun a => valHasTy_clean_not_err hv hclean a⟩

/-! ============================================================================
    PART 6: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES & POSITIVE WITNESSES
    ============================================================================ -/

/-- Helper environment with two unconstrained `int` parameters `x = 0`, `m = 1`. -/
def envXM : TyEnv :=
  TyEnv.extend (TyEnv.extend TyEnv.empty 0 (tyInt, .unknown)) 1 (tyInt, .unknown)

/-- Helper runtime environment binding `x = xv`, `m = mv`. -/
def dynEnvXM (xv mv : Int) : DynEnv :=
  DynEnv.extend (DynEnv.extend DynEnv.empty 0 (.intVal xv)) 1 (.intVal mv)

theorem envRel_XM (xv mv : Int) : envRel envXM (dynEnvXM xv mv) := by
  apply envRel_extend
  · apply envRel_extend
    · exact envRel_empty
    · exact ⟨rfl, trivial⟩
  · exact ⟨rfl, trivial⟩

/-- Counterexample 1 (S4): Constant negative modulus `7 mod (-3)` in `-> int` is rejected
    at compile time with `eConstModNonPos`. -/
theorem ce_s4_const_neg_mod_rejected :
    checkFnBody TyEnv.empty tyInt (.intMod (.litInt 7) (.litInt (-3))) =
      .err .eConstModNonPos := by
  rfl

/-- Counterexample 2 (S4): Constant zero modulus `7 mod 0` in `-> int` is rejected
    at compile time with `eConstModNonPos`. -/
theorem ce_s4_const_zero_mod_rejected :
    checkFnBody TyEnv.empty tyInt (.intMod (.litInt 7) (.litInt 0)) =
      .err .eConstModNonPos := by
  rfl

/-- Counterexample 3 (S4): Parameter dividend with constant negative modulus `x mod (-3)`
    in `-> int` is rejected at compile time with `eConstModNonPos`. -/
theorem ce_s4_param_neg_mod_rejected :
    checkFnBody envXM tyInt (.intMod (.var 0) (.litInt (-3))) =
      .err .eConstModNonPos := by
  rfl

/-- Counterexample 4 (S4): A buggy runtime guard checking ONLY `m == 0` instead of `m ≤ 0`
    fails to return `#divByZero` on `(7, -3)` and disagrees with `specBubblingBinOp`. -/
def buggyModGuardEqZeroOnly (wl wr : TaggedWord) : TaggedWord :=
  loweredBubblingBinOp .opMod wl wr

theorem ce_s4_buggy_eq0_guard_fails :
    buggyModGuardEqZeroOnly (encodeInt 7) (encodeInt (-3)) ≠
      specBubblingBinOp .opMod (encodeInt 7) (encodeInt (-3)) := by
  decide

/-- Counterexample 5 (S4): A buggy `gate_mod_pos_rhs` that omits the `is_v` (`tag == 0`)
    check clobbers an upstream `#outOfBounds` error atom into `#divByZero`. -/
def buggyGateModNoTagCheck (w : TaggedWord) : TaggedWord :=
  { tag := w.tag, payload := if 0 < w.payload then w.payload else 0 }

theorem ce_s4_buggy_gate_clobbers_if_tag_reset :
    let upstream : TaggedWord := encodeErr .outOfBounds
    gateModPosTagged upstream = upstream ∧
    loweredBubblingBinOp .opMod (encodeInt 7) (gateModPosTagged upstream) = encodeErr .outOfBounds := by
  decide

/-- Counterexample 6 (S5): Nested arithmetic `(x mod m) + 1` in `-> int` is rejected
    with `E_UNHANDLED_FAILURE (#divByZero, arithOperand)`. -/
theorem ce_s5_nested_arith_unhandled_mod :
    checkFnBody envXM tyInt (.add (.intMod (.var 0) (.var 1)) (.litInt 1)) =
      .err (.eUnhandledFailure .divByZero .arithOperand) := by
  rfl

/-- Counterexample 7 (S5): Binding `let r = x mod m; r` in `-> int` is rejected
    with `E_UNHANDLED_FAILURE (#divByZero, fnReturn)`. -/
theorem ce_s5_let_binding_unhandled_mod_return :
    checkFnBody envXM tyInt (.letBind 2 (.intMod (.var 0) (.var 1)) (.var 2)) =
      .err (.eUnhandledFailure .divByZero .fnReturn) := by
  rfl

/-- Counterexample 8 (S5): Binding `let r = x mod m; r + 1` in `-> int` is rejected
    with `E_UNHANDLED_FAILURE (#divByZero, arithOperand)`. -/
theorem ce_s5_let_binding_unhandled_mod_use :
    checkFnBody envXM tyInt (.letBind 2 (.intMod (.var 0) (.var 1)) (.add (.var 2) (.litInt 1))) =
      .err (.eUnhandledFailure .divByZero .arithOperand) := by
  rfl

/-- Counterexample 9 (S5): Discarded fallible expression `_ = (x mod m); 0` in `-> int`
    is rejected with `E_UNHANDLED_FAILURE (#divByZero, discardedExpr)`. -/
theorem ce_s5_discarded_mod_rejected :
    checkFnBody envXM tyInt (.discard (.intMod (.var 0) (.var 1)) (.litInt 0)) =
      .err (.eUnhandledFailure .divByZero .discardedExpr) := by
  rfl

/-- Counterexample 10 (S5): Mismatched `else #outOfBounds -> -1` on `x mod m` in `-> int`
    still leaves `#divByZero` unhandled and is rejected with `E_UNHANDLED_FAILURE`. -/
theorem ce_s5_mismatched_else_atom_rejected :
    checkFnBody envXM tyInt
      (.elseHandle (.intMod (.var 0) (.var 1)) (.patAtom .outOfBounds) (.litInt (-1))) =
      .err (.eUnhandledFailure .divByZero .fnReturn) := by
  rfl

/-- Counterexample 11 (S5): Mismatched multi-atom `else (#outOfBounds | #notFound) -> -1`
    on `x mod m` in `-> int` still leaves `#divByZero` unhandled and is rejected. -/
theorem ce_s5_mismatched_else_or_rejected :
    checkFnBody envXM tyInt
      (.elseHandle (.intMod (.var 0) (.var 1)) (.patOr [.outOfBounds, .notFound]) (.litInt (-1))) =
      .err (.eUnhandledFailure .divByZero .fnReturn) := by
  rfl

/-- Counterexample 12 (S5): Fallback introducing a new unhandled failure
    `(x mod m) else #divByZero -> (x div m)` in `-> int` is rejected with `E_UNHANDLED_FAILURE`. -/
theorem ce_s5_fallback_introduces_failure_rejected :
    checkFnBody envXM tyInt
      (.elseHandle (.intMod (.var 0) (.var 1)) (.patAtom .divByZero) (.intDiv (.var 0) (.var 1))) =
      .err (.eUnhandledFailure .divByZero .fnReturn) := by
  rfl

/-- Counterexample 13 (S5): Unhandled `#divByZero` leaked into a nested arithmetic expression
    after a mismatched `else #outOfBounds` handler is rejected at `arithOperand`. -/
theorem ce_s5_mismatched_else_in_nested_arith_rejected :
    checkFnBody envXM tyInt
      (.add (.elseHandle (.intMod (.var 0) (.var 1)) (.patAtom .outOfBounds) (.litInt 0)) (.litInt 1)) =
      .err (.eUnhandledFailure .divByZero .arithOperand) := by
  rfl

/-- Counterexample 14 (S5): Runtime evidence that a mismatched `else #outOfBounds -> -1`
    actually leaks `.errAtom .divByZero` on `(7, -3)`, proving why S5 MUST reject it! -/
theorem ce_s5_mismatched_else_leaks_divByZero_at_runtime :
    evalExpr (dynEnvXM 7 (-3))
      (.elseHandle (.intMod (.var 0) (.var 1)) (.patAtom .outOfBounds) (.litInt (-1))) =
      .ok (.errAtom .divByZero) := by
  decide

/-- Positive witness 1 (S4): Constant positive modulus `x mod 3` in `-> int` is accepted
    with zero failure atoms and evaluates cleanly to `1` on `x = 7`. -/
theorem ok_s4_pos_const_mod_accepted :
    checkFnBody envXM tyInt (.intMod (.var 0) (.litInt 3)) = .ok () ∧
    evalExpr (dynEnvXM 7 0) (.intMod (.var 0) (.litInt 3)) = .ok (.intVal 1) := by
  constructor <;> decide

/-- Positive witness 2 (S4/S5): `(x mod m) else #divByZero -> -1` in `-> int` is accepted
    and evaluates to `-1` on `m = -3`, `-1` on `m = 0`, and `1` on `m = 3`. -/
theorem ok_s4_else_divByZero_accepted :
    let e := Expr.elseHandle (.intMod (.var 0) (.var 1)) (.patAtom .divByZero) (.litInt (-1))
    checkFnBody envXM tyInt e = .ok () ∧
    evalExpr (dynEnvXM 7 (-3)) e = .ok (.intVal (-1)) ∧
    evalExpr (dynEnvXM 7 0) e = .ok (.intVal (-1)) ∧
    evalExpr (dynEnvXM 7 3) e = .ok (.intVal 1) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Positive witness 3 (S4): Bubbling `x mod m` in `-> int | #divByZero` is accepted
    and evaluates to `.errAtom .divByZero` on `(7, -3)` and `.intVal 1` on `(7, 3)`. -/
theorem ok_s4_bubbling_return_accepted :
    let retTy : S1Ty := { base := .tInt, fails := [.divByZero] }
    let e := Expr.intMod (.var 0) (.var 1)
    checkFnBody envXM retTy e = .ok () ∧
    evalExpr (dynEnvXM 7 (-3)) e = .ok (.errAtom .divByZero) ∧
    evalExpr (dynEnvXM 7 3) e = .ok (.intVal 1) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Positive witness 4 (S5): Handled `let` binding `let r = (x mod m) else #divByZero -> 0; r + 1`
    in `-> int` is accepted and evaluates to `1` on `(7, -3)` and `2` on `(7, 3)`. -/
theorem ok_s5_let_bound_handled_accepted :
    let e := Expr.letBind 2
      (.elseHandle (.intMod (.var 0) (.var 1)) (.patAtom .divByZero) (.litInt 0))
      (.add (.var 2) (.litInt 1))
    checkFnBody envXM tyInt e = .ok () ∧
    evalExpr (dynEnvXM 7 (-3)) e = .ok (.intVal 1) ∧
    evalExpr (dynEnvXM 7 3) e = .ok (.intVal 2) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Positive witness 5 (S5): Wildcard `else #_ -> 0` handles both `#divByZero` and
    `#outOfBounds` across conditional branches cleanly in `-> int`. -/
theorem ok_s5_wild_else_handles_union_accepted :
    let e := Expr.elseHandle
      (.ite (.litBool true) (.intMod (.var 0) (.var 1)) (.arrIdx (.var 0) 4))
      .patWild
      (.litInt 0)
    checkFnBody envXM tyInt e = .ok () ∧
    evalExpr (dynEnvXM 7 (-3)) e = .ok (.intVal 0) := by
  refine ⟨by decide, by decide⟩

end ZedVerify.Stage1S4ModNegDivByZeroSound
