/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  v19a Static Closure Capture Type Closure, Uniqueness Inference,
  and Elimination of `#any` Type Erasure Fallback

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/StaticTypeClosureUniqueInferSound.lean
  Compiler Grounding:
    - zed/selfhost/stage1_driver/check_any_audit.zed
    - zed/selfhost/stage1_driver/lower_clo_infer.zed
    - zed/selfhost/stage1_driver/lower_closure.zed
    - zed/selfhost/stage1_driver/lower_union.zed
    - zed/selfhost/stage1_driver/rc_meta.zed
    - zed/backend/x64_full/pipeline.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Stage-1 Type Universe (`S1Ty`), Structural `#any`-Freeness (`hasAny`),
             Acyclic Alias Expansion, and Type Precision Lattice (`Refines`)
    Part 2 — Unique Bidirectional Type Inference: Lambda Propagation, Form-2 Record
             & `#atomVal` Payload Scalarization, and Unique Struct Field Lookup
    Part 3 — Static Closure Capture Type Closure, Transitive Nested Capture Closure,
             `PendingClosure` Queue Refinement, and Collection HOF Refinement
    Part 4 — Runtime Value & Representation ABI (`RepKind`), Perceus RC Bitmask
             Exactness, Capture Unbox Soundness, and `#any` Erasure Elimination
    Part 5 — Fail-Closed `--forbid-any-erasure` & `@cryptosafe` Audit Soundness
             and End-to-End Pipeline `#any`-Elimination Theorem
    Part 6 — Constructive Negative-Control Counterexample Theorems (proving
             strict necessity of every uniqueness, layout, and audit guard)
    Part 7 — Executable Finite Kernel Witnesses (`rfl` / `decide`) & Master
             End-to-End Soundness Theorem
    Part 8 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/StaticTypeClosureUniqueInferSound.lean
-/

namespace ZedVerify.StaticTypeClosureUniqueInferSound

/-! ============================================================================
    Part 1: Stage-1 Type Universe (`S1Ty`), Structural `#any`-Freeness,
            Acyclic Alias Expansion, and Type Precision Lattice (`Refines`)
    ============================================================================ -/

/-- Type or struct identifier. -/
abbrev TyName := Nat

/-- Record or struct field identifier. -/
abbrev FieldName := Nat

/-- Atom tag identifier. -/
abbrev AtomTag := Nat

/-- Variable identifier in a lexical environment. -/
abbrev VarId := Nat

/-- Closure symbol identifier. -/
abbrev ClosureId := Nat

/-- Surface AST expression identifier. -/
abbrev ExprId := Nat

/-- Pointwise relation lifted to lists of equal length (self-contained `Init`-only). -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

theorem Forall2.length_eq {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Forall2 R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Stage-1 type universe modeling `S1Type` in `zed/selfhost/stage1_driver/s1_types.zed`. -/
inductive S1Ty where
  | any                                        : S1Ty
  | int                                        : S1Ty
  | f64                                        : S1Ty
  | bool                                       : S1Ty
  | str                                        : S1Ty
  | unit                                       : S1Ty
  | structTy  (sn : TyName)                    : S1Ty
  | arrayTy   (elem : S1Ty)                    : S1Ty
  | mapTy     (kt : S1Ty) (vt : S1Ty)          : S1Ty
  | atomTy    (tag : AtomTag)                  : S1Ty
  | atomValTy (tag : AtomTag) (payload : S1Ty) : S1Ty
  | fnTy      (params : List S1Ty) (ret : S1Ty) : S1Ty
  | recordTy  (fields : List (FieldName × S1Ty)) : S1Ty
  | unionTy   (members : List S1Ty)            : S1Ty
  | aliasTy   (an : TyName)                    : S1Ty
  deriving Repr

/- Structural equality decision procedure for nested inductive `S1Ty`. -/
mutual
def s1TyBeq : S1Ty → S1Ty → Bool
  | .any, .any => true
  | .int, .int => true
  | .f64, .f64 => true
  | .bool, .bool => true
  | .str, .str => true
  | .unit, .unit => true
  | .structTy a, .structTy b => a == b
  | .arrayTy a, .arrayTy b => s1TyBeq a b
  | .mapTy k1 v1, .mapTy k2 v2 => s1TyBeq k1 k2 && s1TyBeq v1 v2
  | .atomTy a, .atomTy b => a == b
  | .atomValTy t1 p1, .atomValTy t2 p2 => (t1 == t2) && s1TyBeq p1 p2
  | .fnTy ps1 r1, .fnTy ps2 r2 => s1TyListBeq ps1 ps2 && s1TyBeq r1 r2
  | .recordTy fs1, .recordTy fs2 => s1FieldListBeq fs1 fs2
  | .unionTy ms1, .unionTy ms2 => s1TyListBeq ms1 ms2
  | .aliasTy a, .aliasTy b => a == b
  | _, _ => false

def s1TyListBeq : List S1Ty → List S1Ty → Bool
  | [], [] => true
  | x :: xs, y :: ys => s1TyBeq x y && s1TyListBeq xs ys
  | _, _ => false

def s1FieldListBeq : List (FieldName × S1Ty) → List (FieldName × S1Ty) → Bool
  | [], [] => true
  | (n1, t1) :: xs, (n2, t2) :: ys => (n1 == n2) && s1TyBeq t1 t2 && s1FieldListBeq xs ys
  | _, _ => false
end

instance : BEq S1Ty := ⟨s1TyBeq⟩

/- Structural size metric for well-founded induction on `S1Ty`. -/
mutual
def S1Ty.size : S1Ty → Nat
  | .any              => 1
  | .int              => 1
  | .f64              => 1
  | .bool             => 1
  | .str              => 1
  | .unit             => 1
  | .structTy _       => 1
  | .arrayTy e        => 1 + e.size
  | .mapTy k v        => 1 + k.size + v.size
  | .atomTy _         => 1
  | .atomValTy _ p    => 1 + p.size
  | .fnTy ps r        => 1 + s1TyListSize ps + r.size
  | .recordTy fs      => 1 + s1FieldListSize fs
  | .unionTy ms       => 1 + s1TyListSize ms
  | .aliasTy _        => 1

def s1TyListSize : List S1Ty → Nat
  | []      => 0
  | t :: ts => 1 + t.size + s1TyListSize ts

def s1FieldListSize : List (FieldName × S1Ty) → Nat
  | []           => 0
  | (_, t) :: fs => 1 + t.size + s1FieldListSize fs
end

theorem s1TyBeq_refl_aux : ∀ (n : Nat) (t : S1Ty), t.size ≤ n → s1TyBeq t t = true := by
  intro n
  induction n with
  | zero =>
    intro t hLe
    cases t <;> simp [S1Ty.size] at hLe
  | succ m ih =>
    intro t hLe
    match t with
    | .any | .int | .f64 | .bool | .str | .unit => rfl
    | .structTy sn => simp [s1TyBeq]
    | .atomTy tag => simp [s1TyBeq]
    | .aliasTy an => simp [s1TyBeq]
    | .arrayTy e =>
      simp [S1Ty.size] at hLe
      exact ih e (by omega)
    | .mapTy k v =>
      simp [S1Ty.size] at hLe
      simp [s1TyBeq, ih k (by omega), ih v (by omega)]
    | .atomValTy tag p =>
      simp [S1Ty.size] at hLe
      simp [s1TyBeq, ih p (by omega)]
    | .fnTy ps r =>
      simp [S1Ty.size] at hLe
      have hL : ∀ ls, s1TyListSize ls ≤ m → s1TyListBeq ls ls = true := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons x xs ihx =>
          intro hS; simp [s1TyListSize] at hS
          simp [s1TyListBeq, ih x (by omega), ihx (by omega)]
      simp [s1TyBeq, hL ps (by omega), ih r (by omega)]
    | .recordTy fs =>
      simp [S1Ty.size] at hLe
      have hF : ∀ ls, s1FieldListSize ls ≤ m → s1FieldListBeq ls ls = true := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons x xs ihx =>
          cases x with
          | mk fnm fty =>
            intro hS; simp [s1FieldListSize] at hS
            simp [s1FieldListBeq, ih fty (by omega), ihx (by omega)]
      exact hF fs (by omega)
    | .unionTy ms =>
      simp [S1Ty.size] at hLe
      have hL : ∀ ls, s1TyListSize ls ≤ m → s1TyListBeq ls ls = true := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons x xs ihx =>
          intro hS; simp [s1TyListSize] at hS
          simp [s1TyListBeq, ih x (by omega), ihx (by omega)]
      exact hL ms (by omega)

theorem s1TyBeq_eq_of_true_aux :
    ∀ (n : Nat) (t1 t2 : S1Ty), t1.size ≤ n → s1TyBeq t1 t2 = true → t1 = t2 := by
  intro n
  induction n with
  | zero =>
    intro t1 _ hLe
    cases t1 <;> simp [S1Ty.size] at hLe
  | succ m ih =>
    intro t1 t2 hLe hEq
    match t1, t2 with
    | .any, .any => rfl
    | .int, .int => rfl
    | .f64, .f64 => rfl
    | .bool, .bool => rfl
    | .str, .str => rfl
    | .unit, .unit => rfl
    | .structTy a, .structTy b =>
      simp [s1TyBeq] at hEq; subst hEq; rfl
    | .atomTy a, .atomTy b =>
      simp [s1TyBeq] at hEq; subst hEq; rfl
    | .aliasTy a, .aliasTy b =>
      simp [s1TyBeq] at hEq; subst hEq; rfl
    | .arrayTy a, .arrayTy b =>
      simp [S1Ty.size] at hLe
      rw [ih a b (by omega) hEq]
    | .mapTy k1 v1, .mapTy k2 v2 =>
      simp [S1Ty.size] at hLe
      simp [s1TyBeq, Bool.and_eq_true] at hEq
      rw [ih k1 k2 (by omega) hEq.1, ih v1 v2 (by omega) hEq.2]
    | .atomValTy a1 p1, .atomValTy a2 p2 =>
      simp [S1Ty.size] at hLe
      simp [s1TyBeq, Bool.and_eq_true] at hEq
      rw [hEq.1, ih p1 p2 (by omega) hEq.2]
    | .fnTy ps1 r1, .fnTy ps2 r2 =>
      simp [S1Ty.size] at hLe
      simp [s1TyBeq, Bool.and_eq_true] at hEq
      have hL : ∀ l1 l2, s1TyListSize l1 ≤ m → s1TyListBeq l1 l2 = true → l1 = l2 := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 _ hl; cases l2 with
          | nil => rfl
          | cons _ _ => simp [s1TyListBeq] at hl
        | cons x xs ihx =>
          intro l2 hS hl; cases l2 with
          | nil => simp [s1TyListBeq] at hl
          | cons y ys =>
            simp [s1TyListSize] at hS
            simp [s1TyListBeq, Bool.and_eq_true] at hl
            rw [ih x y (by omega) hl.1, ihx ys (by omega) hl.2]
      rw [hL ps1 ps2 (by omega) hEq.1, ih r1 r2 (by omega) hEq.2]
    | .recordTy fs1, .recordTy fs2 =>
      simp [S1Ty.size] at hLe
      have hF : ∀ l1 l2, s1FieldListSize l1 ≤ m → s1FieldListBeq l1 l2 = true → l1 = l2 := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 _ hl; cases l2 with
          | nil => rfl
          | cons _ _ => simp [s1FieldListBeq] at hl
        | cons x xs ihx =>
          cases x with
          | mk n1 u1 =>
            intro l2 hS hl; cases l2 with
            | nil => simp [s1FieldListBeq] at hl
            | cons y ys =>
              cases y with
              | mk n2 u2 =>
                simp [s1FieldListSize] at hS
                simp [s1FieldListBeq, Bool.and_eq_true] at hl
                rw [hl.1.1, ih u1 u2 (by omega) hl.1.2, ihx ys (by omega) hl.2]
      rw [hF fs1 fs2 (by omega) hEq]
    | .unionTy ms1, .unionTy ms2 =>
      simp [S1Ty.size] at hLe
      have hL : ∀ l1 l2, s1TyListSize l1 ≤ m → s1TyListBeq l1 l2 = true → l1 = l2 := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 _ hl; cases l2 with
          | nil => rfl
          | cons _ _ => simp [s1TyListBeq] at hl
        | cons x xs ihx =>
          intro l2 hS hl; cases l2 with
          | nil => simp [s1TyListBeq] at hl
          | cons y ys =>
            simp [s1TyListSize] at hS
            simp [s1TyListBeq, Bool.and_eq_true] at hl
            rw [ih x y (by omega) hl.1, ihx ys (by omega) hl.2]
      rw [hL ms1 ms2 (by omega) hEq]
    | .any, .int | .any, .f64 | .any, .bool | .any, .str | .any, .unit
    | .any, .structTy _ | .any, .arrayTy _ | .any, .mapTy _ _ | .any, .atomTy _
    | .any, .atomValTy _ _ | .any, .fnTy _ _ | .any, .recordTy _ | .any, .unionTy _ | .any, .aliasTy _
    | .int, .any | .int, .f64 | .int, .bool | .int, .str | .int, .unit
    | .int, .structTy _ | .int, .arrayTy _ | .int, .mapTy _ _ | .int, .atomTy _
    | .int, .atomValTy _ _ | .int, .fnTy _ _ | .int, .recordTy _ | .int, .unionTy _ | .int, .aliasTy _
    | .f64, .any | .f64, .int | .f64, .bool | .f64, .str | .f64, .unit
    | .f64, .structTy _ | .f64, .arrayTy _ | .f64, .mapTy _ _ | .f64, .atomTy _
    | .f64, .atomValTy _ _ | .f64, .fnTy _ _ | .f64, .recordTy _ | .f64, .unionTy _ | .f64, .aliasTy _
    | .bool, .any | .bool, .int | .bool, .f64 | .bool, .str | .bool, .unit
    | .bool, .structTy _ | .bool, .arrayTy _ | .bool, .mapTy _ _ | .bool, .atomTy _
    | .bool, .atomValTy _ _ | .bool, .fnTy _ _ | .bool, .recordTy _ | .bool, .unionTy _ | .bool, .aliasTy _
    | .str, .any | .str, .int | .str, .f64 | .str, .bool | .str, .unit
    | .str, .structTy _ | .str, .arrayTy _ | .str, .mapTy _ _ | .str, .atomTy _
    | .str, .atomValTy _ _ | .str, .fnTy _ _ | .str, .recordTy _ | .str, .unionTy _ | .str, .aliasTy _
    | .unit, .any | .unit, .int | .unit, .f64 | .unit, .bool | .unit, .str
    | .unit, .structTy _ | .unit, .arrayTy _ | .unit, .mapTy _ _ | .unit, .atomTy _
    | .unit, .atomValTy _ _ | .unit, .fnTy _ _ | .unit, .recordTy _ | .unit, .unionTy _ | .unit, .aliasTy _
    | .structTy _, .any | .structTy _, .int | .structTy _, .f64 | .structTy _, .bool | .structTy _, .str | .structTy _, .unit
    | .structTy _, .arrayTy _ | .structTy _, .mapTy _ _ | .structTy _, .atomTy _
    | .structTy _, .atomValTy _ _ | .structTy _, .fnTy _ _ | .structTy _, .recordTy _ | .structTy _, .unionTy _ | .structTy _, .aliasTy _
    | .arrayTy _, .any | .arrayTy _, .int | .arrayTy _, .f64 | .arrayTy _, .bool | .arrayTy _, .str | .arrayTy _, .unit
    | .arrayTy _, .structTy _ | .arrayTy _, .mapTy _ _ | .arrayTy _, .atomTy _
    | .arrayTy _, .atomValTy _ _ | .arrayTy _, .fnTy _ _ | .arrayTy _, .recordTy _ | .arrayTy _, .unionTy _ | .arrayTy _, .aliasTy _
    | .mapTy _ _, .any | .mapTy _ _, .int | .mapTy _ _, .f64 | .mapTy _ _, .bool | .mapTy _ _, .str | .mapTy _ _, .unit
    | .mapTy _ _, .structTy _ | .mapTy _ _, .arrayTy _ | .mapTy _ _, .atomTy _
    | .mapTy _ _, .atomValTy _ _ | .mapTy _ _, .fnTy _ _ | .mapTy _ _, .recordTy _ | .mapTy _ _, .unionTy _ | .mapTy _ _, .aliasTy _
    | .atomTy _, .any | .atomTy _, .int | .atomTy _, .f64 | .atomTy _, .bool | .atomTy _, .str | .atomTy _, .unit
    | .atomTy _, .structTy _ | .atomTy _, .arrayTy _ | .atomTy _, .mapTy _ _
    | .atomTy _, .atomValTy _ _ | .atomTy _, .fnTy _ _ | .atomTy _, .recordTy _ | .atomTy _, .unionTy _ | .atomTy _, .aliasTy _
    | .atomValTy _ _, .any | .atomValTy _ _, .int | .atomValTy _ _, .f64 | .atomValTy _ _, .bool | .atomValTy _ _, .str | .atomValTy _ _, .unit
    | .atomValTy _ _, .structTy _ | .atomValTy _ _, .arrayTy _ | .atomValTy _ _, .mapTy _ _ | .atomValTy _ _, .atomTy _
    | .atomValTy _ _, .fnTy _ _ | .atomValTy _ _, .recordTy _ | .atomValTy _ _, .unionTy _ | .atomValTy _ _, .aliasTy _
    | .fnTy _ _, .any | .fnTy _ _, .int | .fnTy _ _, .f64 | .fnTy _ _, .bool | .fnTy _ _, .str | .fnTy _ _, .unit
    | .fnTy _ _, .structTy _ | .fnTy _ _, .arrayTy _ | .fnTy _ _, .mapTy _ _ | .fnTy _ _, .atomTy _
    | .fnTy _ _, .atomValTy _ _ | .fnTy _ _, .recordTy _ | .fnTy _ _, .unionTy _ | .fnTy _ _, .aliasTy _
    | .recordTy _, .any | .recordTy _, .int | .recordTy _, .f64 | .recordTy _, .bool | .recordTy _, .str | .recordTy _, .unit
    | .recordTy _, .structTy _ | .recordTy _, .arrayTy _ | .recordTy _, .mapTy _ _ | .recordTy _, .atomTy _
    | .recordTy _, .atomValTy _ _ | .recordTy _, .fnTy _ _ | .recordTy _, .unionTy _ | .recordTy _, .aliasTy _
    | .unionTy _, .any | .unionTy _, .int | .unionTy _, .f64 | .unionTy _, .bool | .unionTy _, .str | .unionTy _, .unit
    | .unionTy _, .structTy _ | .unionTy _, .arrayTy _ | .unionTy _, .mapTy _ _ | .unionTy _, .atomTy _
    | .unionTy _, .atomValTy _ _ | .unionTy _, .fnTy _ _ | .unionTy _, .recordTy _ | .unionTy _, .aliasTy _
    | .aliasTy _, .any | .aliasTy _, .int | .aliasTy _, .f64 | .aliasTy _, .bool | .aliasTy _, .str | .aliasTy _, .unit
    | .aliasTy _, .structTy _ | .aliasTy _, .arrayTy _ | .aliasTy _, .mapTy _ _ | .aliasTy _, .atomTy _
    | .aliasTy _, .atomValTy _ _ | .aliasTy _, .fnTy _ _ | .aliasTy _, .recordTy _ | .aliasTy _, .unionTy _ =>
      simp [s1TyBeq] at hEq

instance : LawfulBEq S1Ty where
  eq_of_beq {a b} h := s1TyBeq_eq_of_true_aux a.size a b (Nat.le_refl _) h
  rfl {a} := s1TyBeq_refl_aux a.size a (Nat.le_refl _)

instance : DecidableEq S1Ty := fun a b =>
  if h : (a == b) = true then
    isTrue (eq_of_beq h)
  else
    isFalse (fun hEq => h (hEq ▸ s1TyBeq_refl_aux a.size a (Nat.le_refl _)))

/- Structural `#any` check: returns `true` iff `ty` is `#any` or syntactically contains `#any`. -/
mutual
def hasAny : S1Ty → Bool
  | .any              => true
  | .int              => false
  | .f64              => false
  | .bool             => false
  | .str              => false
  | .unit             => false
  | .structTy _       => false
  | .arrayTy e        => hasAny e
  | .mapTy k v        => hasAny k || hasAny v
  | .atomTy _         => false
  | .atomValTy _ p    => hasAny p
  | .fnTy ps r        => hasAnyList ps || hasAny r
  | .recordTy fs      => hasAnyFields fs
  | .unionTy ms       => hasAnyList ms
  | .aliasTy _        => false

def hasAnyList : List S1Ty → Bool
  | []      => false
  | t :: ts => hasAny t || hasAnyList ts

def hasAnyFields : List (FieldName × S1Ty) → Bool
  | []           => false
  | (_, t) :: fs => hasAny t || hasAnyFields fs
end

/-- Propositional `#any`-freeness predicate. -/
def AnyFree (t : S1Ty) : Prop := hasAny t = false

theorem hasAny_any : hasAny .any = true := rfl
theorem hasAny_int : hasAny .int = false := rfl
theorem hasAny_f64 : hasAny .f64 = false := rfl
theorem hasAny_bool : hasAny .bool = false := rfl
theorem hasAny_str : hasAny .str = false := rfl
theorem hasAny_unit : hasAny .unit = false := rfl
theorem hasAny_structTy (sn : TyName) : hasAny (.structTy sn) = false := rfl
theorem hasAny_atomTy (tag : AtomTag) : hasAny (.atomTy tag) = false := rfl
theorem hasAny_aliasTy (an : TyName) : hasAny (.aliasTy an) = false := rfl

theorem hasAny_arrayTy (e : S1Ty) : hasAny (.arrayTy e) = hasAny e := rfl
theorem hasAny_mapTy (k v : S1Ty) : hasAny (.mapTy k v) = (hasAny k || hasAny v) := rfl
theorem hasAny_atomValTy (tag : AtomTag) (p : S1Ty) : hasAny (.atomValTy tag p) = hasAny p := rfl
theorem hasAny_fnTy (ps : List S1Ty) (r : S1Ty) :
    hasAny (.fnTy ps r) = (hasAnyList ps || hasAny r) := rfl
theorem hasAny_recordTy (fs : List (FieldName × S1Ty)) :
    hasAny (.recordTy fs) = hasAnyFields fs := rfl
theorem hasAny_unionTy (ms : List S1Ty) :
    hasAny (.unionTy ms) = hasAnyList ms := rfl

theorem hasAnyList_iff_exists (ts : List S1Ty) :
    hasAnyList ts = true ↔ ∃ t ∈ ts, hasAny t = true := by
  induction ts with
  | nil =>
    simp [hasAnyList]
  | cons x xs ih =>
    simp only [hasAnyList, Bool.or_eq_true, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl hx => exact ⟨x, Or.inl rfl, hx⟩
      | inr hxs =>
        obtain ⟨t, ht, ha⟩ := ih.mp hxs
        exact ⟨t, Or.inr ht, ha⟩
    · rintro ⟨t, ht, ha⟩
      cases ht with
      | inl hEq => subst hEq; exact Or.inl ha
      | inr hMem => exact Or.inr (ih.mpr ⟨t, hMem, ha⟩)

theorem hasAnyList_false_iff (ts : List S1Ty) :
    hasAnyList ts = false ↔ ∀ t ∈ ts, hasAny t = false := by
  induction ts with
  | nil =>
    simp [hasAnyList]
  | cons x xs ih =>
    simp only [hasAnyList, Bool.or_eq_false_iff, List.mem_cons]
    constructor
    · rintro ⟨hx, hxs⟩ t ht
      cases ht with
      | inl hEq => subst hEq; exact hx
      | inr hMem => exact ih.mp hxs t hMem
    · intro h
      exact ⟨h x (Or.inl rfl), ih.mpr (fun t ht => h t (Or.inr ht))⟩

theorem hasAnyFields_iff_exists (fs : List (FieldName × S1Ty)) :
    hasAnyFields fs = true ↔ ∃ f ∈ fs, hasAny f.2 = true := by
  induction fs with
  | nil =>
    simp [hasAnyFields]
  | cons x xs ih =>
    cases x with
    | mk fnm fty =>
      simp only [hasAnyFields, Bool.or_eq_true, List.mem_cons]
      constructor
      · intro h
        cases h with
        | inl hx => exact ⟨(fnm, fty), Or.inl rfl, hx⟩
        | inr hxs =>
          obtain ⟨f, hf, ha⟩ := ih.mp hxs
          exact ⟨f, Or.inr hf, ha⟩
      · rintro ⟨f, hf, ha⟩
        cases hf with
        | inl hEq => subst hEq; exact Or.inl ha
        | inr hMem => exact Or.inr (ih.mpr ⟨f, hMem, ha⟩)

theorem hasAnyFields_false_iff (fs : List (FieldName × S1Ty)) :
    hasAnyFields fs = false ↔ ∀ f ∈ fs, hasAny f.2 = false := by
  induction fs with
  | nil =>
    simp [hasAnyFields]
  | cons x xs ih =>
    cases x with
    | mk fnm fty =>
      simp only [hasAnyFields, Bool.or_eq_false_iff, List.mem_cons]
      constructor
      · rintro ⟨hx, hxs⟩ f hf
        cases hf with
        | inl hEq => subst hEq; exact hx
        | inr hMem => exact ih.mp hxs f hMem
      · intro h
        exact ⟨h (fnm, fty) (Or.inl rfl), ih.mpr (fun f hf => h f (Or.inr hf))⟩

theorem hasAnyList_append (xs ys : List S1Ty) :
    hasAnyList (xs ++ ys) = (hasAnyList xs || hasAnyList ys) := by
  induction xs with
  | nil => simp [hasAnyList]
  | cons x xs ih =>
    simp [hasAnyList, ih, Bool.or_assoc]

theorem hasAny_fnTy_false_iff (ps : List S1Ty) (r : S1Ty) :
    hasAny (.fnTy ps r) = false ↔ (∀ p ∈ ps, hasAny p = false) ∧ hasAny r = false := by
  simp [hasAny_fnTy, Bool.or_eq_false_iff, hasAnyList_false_iff]

theorem hasAny_mapTy_false_iff (k v : S1Ty) :
    hasAny (.mapTy k v) = false ↔ hasAny k = false ∧ hasAny v = false := by
  simp [hasAny_mapTy, Bool.or_eq_false_iff]

theorem ne_any_of_anyFree {t : S1Ty} (h : hasAny t = false) : t ≠ .any := by
  intro hEq
  subst hEq
  exact Bool.noConfusion h

/-! ### Alias Environments and Fuel-Bounded Expansion -/

/-- Type alias table mapping alias names to target `S1Ty`. -/
abbrev AliasEnv := List (TyName × S1Ty)

/-- Lookup an alias definition in `aliases`. -/
def lookupAlias (aliases : AliasEnv) (an : TyName) : Option S1Ty :=
  match aliases with
  | [] => none
  | (k, v) :: rest => if k == an then some v else lookupAlias rest an

/-- Fuel-bounded alias expansion modeling `s1_expand_alias`. -/
def expandAlias (aliases : AliasEnv) : Nat → S1Ty → S1Ty
  | 0, ty => ty
  | fuel + 1, .aliasTy an =>
    match lookupAlias aliases an with
    | some target => expandAlias aliases fuel target
    | none        => .aliasTy an
  | _ + 1, ty => ty

/-- Returns `true` iff `ty` is not an `.aliasTy`. -/
def isNonAlias : S1Ty → Bool
  | .aliasTy _ => false
  | _          => true

theorem expandAlias_non_alias (aliases : AliasEnv) (fuel : Nat) (ty : S1Ty)
    (h : isNonAlias ty = true) :
    expandAlias aliases fuel ty = ty := by
  cases fuel with
  | zero => rfl
  | succ f =>
    cases ty <;> simp [expandAlias, isNonAlias] at h ⊢

theorem expandAlias_zero (aliases : AliasEnv) (ty : S1Ty) :
    expandAlias aliases 0 ty = ty := rfl

theorem expandAlias_idempotent_of_non_alias (aliases : AliasEnv) (f1 f2 : Nat) (ty : S1Ty)
    (h : isNonAlias (expandAlias aliases f1 ty) = true) :
    expandAlias aliases f2 (expandAlias aliases f1 ty) = expandAlias aliases f1 ty :=
  expandAlias_non_alias aliases f2 (expandAlias aliases f1 ty) h

/-- All alias targets in `aliases` are `#any`-free. -/
def AliasEnvAnyFree (aliases : AliasEnv) : Prop :=
  ∀ an t, lookupAlias aliases an = some t → hasAny t = false

theorem expandAlias_preserves_anyFree (aliases : AliasEnv) (hEnv : AliasEnvAnyFree aliases)
    (fuel : Nat) (ty : S1Ty) (hTy : hasAny ty = false) :
    hasAny (expandAlias aliases fuel ty) = false := by
  induction fuel generalizing ty with
  | zero => exact hTy
  | succ f ih =>
    cases ty with
    | aliasTy an =>
      simp only [expandAlias]
      cases hLk : lookupAlias aliases an with
      | none => exact hasAny_aliasTy an
      | some target =>
        exact ih target (hEnv an target hLk)
    | _ =>
      simpa [expandAlias] using hTy

/-- Strict rank witness certifying that an alias environment is acyclic. -/
def AliasEnvRanked (aliases : AliasEnv) (rank : TyName → Nat) : Prop :=
  ∀ an target, lookupAlias aliases an = some target →
    match target with
    | .aliasTy an' => rank an' < rank an
    | _            => True

/-- Every defined alias in a ranked (acyclic) environment expands to a non-alias or
    undefined alias within `rank an + 1` steps. -/
theorem expandAlias_ranked_terminates (aliases : AliasEnv) (rank : TyName → Nat)
    (hRank : AliasEnvRanked aliases rank) :
    ∀ (bound : Nat) (an : TyName), rank an < bound →
      ∀ (fuel : Nat), bound ≤ fuel →
        match expandAlias aliases fuel (.aliasTy an) with
        | .aliasTy an' => lookupAlias aliases an' = none
        | _            => True := by
  intro bound
  induction bound with
  | zero =>
    intro an hLt
    exact absurd hLt (Nat.not_lt_zero _)
  | succ b ih =>
    intro an hLt fuel hFuel
    cases fuel with
    | zero => exact absurd hFuel (Nat.not_succ_le_zero b)
    | succ f =>
      simp only [expandAlias]
      cases hLk : lookupAlias aliases an with
      | none => exact hLk
      | some target =>
        have hStep := hRank an target hLk
        cases target with
        | aliasTy an' =>
          have hLt' : rank an' < b := Nat.lt_of_lt_of_le hStep (Nat.le_of_lt_succ hLt)
          exact ih an' hLt' f (Nat.le_of_succ_le_succ hFuel)
        | any => dsimp only; rw [expandAlias_non_alias aliases f .any rfl]; trivial
        | int => dsimp only; rw [expandAlias_non_alias aliases f .int rfl]; trivial
        | f64 => dsimp only; rw [expandAlias_non_alias aliases f .f64 rfl]; trivial
        | bool => dsimp only; rw [expandAlias_non_alias aliases f .bool rfl]; trivial
        | str => dsimp only; rw [expandAlias_non_alias aliases f .str rfl]; trivial
        | unit => dsimp only; rw [expandAlias_non_alias aliases f .unit rfl]; trivial
        | structTy sn => dsimp only; rw [expandAlias_non_alias aliases f (.structTy sn) rfl]; trivial
        | arrayTy e => dsimp only; rw [expandAlias_non_alias aliases f (.arrayTy e) rfl]; trivial
        | mapTy k v => dsimp only; rw [expandAlias_non_alias aliases f (.mapTy k v) rfl]; trivial
        | atomTy tag => dsimp only; rw [expandAlias_non_alias aliases f (.atomTy tag) rfl]; trivial
        | atomValTy tag p => dsimp only; rw [expandAlias_non_alias aliases f (.atomValTy tag p) rfl]; trivial
        | fnTy ps r => dsimp only; rw [expandAlias_non_alias aliases f (.fnTy ps r) rfl]; trivial
        | recordTy fs => dsimp only; rw [expandAlias_non_alias aliases f (.recordTy fs) rfl]; trivial
        | unionTy ms => dsimp only; rw [expandAlias_non_alias aliases f (.unionTy ms) rfl]; trivial

/- Alias-aware `#any` check with fuel bound (models `s1_type_contains_any`). -/
mutual
def hasAnyEnv (aliases : AliasEnv) : Nat → S1Ty → Bool
  | 0, ty => hasAny ty
  | _ + 1, .any => true
  | _ + 1, .int => false
  | _ + 1, .f64 => false
  | _ + 1, .bool => false
  | _ + 1, .str => false
  | _ + 1, .unit => false
  | _ + 1, .structTy _ => false
  | fuel + 1, .arrayTy e => hasAnyEnv aliases fuel e
  | fuel + 1, .mapTy k v => hasAnyEnv aliases fuel k || hasAnyEnv aliases fuel v
  | _ + 1, .atomTy _ => false
  | fuel + 1, .atomValTy _ p => hasAnyEnv aliases fuel p
  | fuel + 1, .fnTy ps r => hasAnyEnvList aliases fuel ps || hasAnyEnv aliases fuel r
  | fuel + 1, .recordTy fs => hasAnyEnvFields aliases fuel fs
  | fuel + 1, .unionTy ms => hasAnyEnvList aliases fuel ms
  | fuel + 1, .aliasTy an =>
    match lookupAlias aliases an with
    | some target => hasAnyEnv aliases fuel target
    | none        => false

def hasAnyEnvList (aliases : AliasEnv) (fuel : Nat) : List S1Ty → Bool
  | []      => false
  | t :: ts => hasAnyEnv aliases fuel t || hasAnyEnvList aliases fuel ts

def hasAnyEnvFields (aliases : AliasEnv) (fuel : Nat) : List (FieldName × S1Ty) → Bool
  | []           => false
  | (_, t) :: fs => hasAnyEnv aliases fuel t || hasAnyEnvFields aliases fuel fs
end

theorem hasAnyEnv_any (aliases : AliasEnv) (fuel : Nat) :
    hasAnyEnv aliases fuel .any = true := by
  cases fuel <;> simp [hasAnyEnv, hasAny]

theorem hasAnyEnv_empty_eq_hasAny :
    ∀ (fuel : Nat) (ty : S1Ty), hasAnyEnv [] fuel ty = hasAny ty := by
  intro fuel
  induction fuel with
  | zero => intro ty; simp [hasAnyEnv]
  | succ f ih =>
    intro ty
    match ty with
    | .any => simp [hasAnyEnv, hasAny]
    | .int => simp [hasAnyEnv, hasAny]
    | .f64 => simp [hasAnyEnv, hasAny]
    | .bool => simp [hasAnyEnv, hasAny]
    | .str => simp [hasAnyEnv, hasAny]
    | .unit => simp [hasAnyEnv, hasAny]
    | .structTy _ => simp [hasAnyEnv, hasAny]
    | .arrayTy e => simp [hasAnyEnv, hasAny, ih e]
    | .mapTy k v => simp [hasAnyEnv, hasAny, ih k, ih v]
    | .atomTy _ => simp [hasAnyEnv, hasAny]
    | .atomValTy _ p => simp [hasAnyEnv, hasAny, ih p]
    | .fnTy ps r =>
      have hList : ∀ ls, hasAnyEnvList [] f ls = hasAnyList ls := by
        intro ls
        induction ls with
        | nil => simp [hasAnyEnvList, hasAnyList]
        | cons x xs ihx => simp [hasAnyEnvList, hasAnyList, ih x, ihx]
      simp [hasAnyEnv, hasAny, hList ps, ih r]
    | .recordTy fs =>
      have hFields : ∀ ls, hasAnyEnvFields [] f ls = hasAnyFields ls := by
        intro ls
        induction ls with
        | nil => simp [hasAnyEnvFields, hasAnyFields]
        | cons x xs ihx =>
          cases x with
          | mk fnm fty => simp [hasAnyEnvFields, hasAnyFields, ih fty, ihx]
      simp [hasAnyEnv, hasAny, hFields fs]
    | .unionTy ms =>
      have hList : ∀ ls, hasAnyEnvList [] f ls = hasAnyList ls := by
        intro ls
        induction ls with
        | nil => simp [hasAnyEnvList, hasAnyList]
        | cons x xs ihx => simp [hasAnyEnvList, hasAnyList, ih x, ihx]
      simp [hasAnyEnv, hasAny, hList ms]
    | .aliasTy an =>
      simp [hasAnyEnv, lookupAlias, hasAny]

theorem ne_any_of_hasAnyEnv_false (aliases : AliasEnv) (fuel : Nat) (ty : S1Ty)
    (h : hasAnyEnv aliases fuel ty = false) : ty ≠ .any := by
  intro hEq
  subst hEq
  rw [hasAnyEnv_any] at h
  exact Bool.noConfusion h

/-! ### Type Precision / Refinement Partial Order (`Refines`) -/

/- Structural refinement partial order: `Refines t1 t2` (`t1 ⊑ t2`) means `t1` is at least
   as precise as `t2`: every `.any` hole in `t2` may be refined to any concrete type in `t1`,
   while all already-concrete constructors must match structurally. -/
mutual
def refinesBool : S1Ty → S1Ty → Bool
  | _, .any => true
  | .int, .int => true
  | .f64, .f64 => true
  | .bool, .bool => true
  | .str, .str => true
  | .unit, .unit => true
  | .structTy a, .structTy b => a == b
  | .atomTy a, .atomTy b => a == b
  | .aliasTy a, .aliasTy b => a == b
  | .arrayTy e1, .arrayTy e2 => refinesBool e1 e2
  | .mapTy k1 v1, .mapTy k2 v2 => refinesBool k1 k2 && refinesBool v1 v2
  | .atomValTy a1 p1, .atomValTy a2 p2 => (a1 == a2) && refinesBool p1 p2
  | .fnTy ps1 r1, .fnTy ps2 r2 => refinesListBool ps1 ps2 && refinesBool r1 r2
  | .recordTy fs1, .recordTy fs2 => refinesFieldsBool fs1 fs2
  | .unionTy ms1, .unionTy ms2 => refinesListBool ms1 ms2
  | _, _ => false

def refinesListBool : List S1Ty → List S1Ty → Bool
  | [], [] => true
  | x :: xs, y :: ys => refinesBool x y && refinesListBool xs ys
  | _, _ => false

def refinesFieldsBool : List (FieldName × S1Ty) → List (FieldName × S1Ty) → Bool
  | [], [] => true
  | (n1, t1) :: xs, (n2, t2) :: ys => (n1 == n2) && refinesBool t1 t2 && refinesFieldsBool xs ys
  | _, _ => false
end

/-- Propositional refinement relation `t1 ⊑ t2`. -/
def Refines (t1 t2 : S1Ty) : Prop := refinesBool t1 t2 = true

theorem refines_toAny (t : S1Ty) : Refines t .any := by
  cases t <;> rfl

/-- Reflexivity of `Refines`, proved by strong induction on `S1Ty.size`. -/
theorem refines_refl_aux : ∀ (n : Nat) (t : S1Ty), t.size ≤ n → refinesBool t t = true := by
  intro n
  induction n with
  | zero =>
    intro t hLe
    cases t <;> simp [S1Ty.size] at hLe
  | succ m ih =>
    intro t hLe
    match t with
    | .any | .int | .f64 | .bool | .str | .unit => rfl
    | .structTy _ | .atomTy _ | .aliasTy _ => simp [refinesBool]
    | .arrayTy e =>
      simp [S1Ty.size] at hLe
      exact ih e (by omega)
    | .mapTy k v =>
      simp [S1Ty.size] at hLe
      simp [refinesBool, ih k (by omega), ih v (by omega)]
    | .atomValTy _ p =>
      simp [S1Ty.size] at hLe
      simp [refinesBool, ih p (by omega)]
    | .fnTy ps r =>
      simp [S1Ty.size] at hLe
      have hL : ∀ ls, s1TyListSize ls ≤ m → refinesListBool ls ls = true := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons x xs ihx =>
          intro hS; simp [s1TyListSize] at hS
          simp [refinesListBool, ih x (by omega), ihx (by omega)]
      simp [refinesBool, hL ps (by omega), ih r (by omega)]
    | .recordTy fs =>
      simp [S1Ty.size] at hLe
      have hF : ∀ ls, s1FieldListSize ls ≤ m → refinesFieldsBool ls ls = true := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons x xs ihx =>
          cases x with
          | mk _ fty =>
            intro hS; simp [s1FieldListSize] at hS
            simp [refinesFieldsBool, ih fty (by omega), ihx (by omega)]
      exact hF fs (by omega)
    | .unionTy ms =>
      simp [S1Ty.size] at hLe
      have hL : ∀ ls, s1TyListSize ls ≤ m → refinesListBool ls ls = true := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons x xs ihx =>
          intro hS; simp [s1TyListSize] at hS
          simp [refinesListBool, ih x (by omega), ihx (by omega)]
      exact hL ms (by omega)

theorem refines_refl (t : S1Ty) : Refines t t :=
  refines_refl_aux t.size t (Nat.le_refl _)

/-- Transitivity of `Refines`. -/
theorem refines_trans_aux :
    ∀ (n : Nat) (t1 t2 t3 : S1Ty), t3.size ≤ n →
      refinesBool t1 t2 = true → refinesBool t2 t3 = true → refinesBool t1 t3 = true := by
  intro n
  induction n with
  | zero =>
    intro _ _ t3 hLe
    cases t3 <;> simp [S1Ty.size] at hLe
  | succ m ih =>
    intro t1 t2 t3 hLe h12 h23
    cases t3 with
    | any => cases t1 <;> rfl
    | int =>
      cases t2 <;> simp [refinesBool] at h23
      exact h12
    | f64 =>
      cases t2 <;> simp [refinesBool] at h23
      exact h12
    | bool =>
      cases t2 <;> simp [refinesBool] at h23
      exact h12
    | str =>
      cases t2 <;> simp [refinesBool] at h23
      exact h12
    | unit =>
      cases t2 <;> simp [refinesBool] at h23
      exact h12
    | structTy s3 =>
      cases t2 with
      | structTy s2 =>
        simp [refinesBool] at h23; subst h23; exact h12
      | _ => simp [refinesBool] at h23
    | atomTy a3 =>
      cases t2 with
      | atomTy a2 =>
        simp [refinesBool] at h23; subst h23; exact h12
      | _ => simp [refinesBool] at h23
    | aliasTy a3 =>
      cases t2 with
      | aliasTy a2 =>
        simp [refinesBool] at h23; subst h23; exact h12
      | _ => simp [refinesBool] at h23
    | arrayTy e3 =>
      cases t2 with
      | arrayTy e2 =>
        cases t1 with
        | arrayTy e1 =>
          simp [S1Ty.size] at hLe
          exact ih e1 e2 e3 (by omega) h12 h23
        | _ => simp [refinesBool] at h12
      | _ => simp [refinesBool] at h23
    | mapTy k3 v3 =>
      cases t2 with
      | mapTy k2 v2 =>
        cases t1 with
        | mapTy k1 v1 =>
          simp [S1Ty.size] at hLe
          simp [refinesBool, Bool.and_eq_true] at h12 h23 ⊢
          exact ⟨ih k1 k2 k3 (by omega) h12.1 h23.1, ih v1 v2 v3 (by omega) h12.2 h23.2⟩
        | _ => simp [refinesBool] at h12
      | _ => simp [refinesBool] at h23
    | atomValTy a3 p3 =>
      cases t2 with
      | atomValTy a2 p2 =>
        cases t1 with
        | atomValTy a1 p1 =>
          simp [S1Ty.size] at hLe
          simp [refinesBool, Bool.and_eq_true] at h12 h23 ⊢
          exact ⟨h12.1.trans h23.1, ih p1 p2 p3 (by omega) h12.2 h23.2⟩
        | _ => simp [refinesBool] at h12
      | _ => simp [refinesBool] at h23
    | fnTy ps3 r3 =>
      cases t2 with
      | fnTy ps2 r2 =>
        cases t1 with
        | fnTy ps1 r1 =>
          simp [S1Ty.size] at hLe
          simp [refinesBool, Bool.and_eq_true] at h12 h23 ⊢
          have hL : ∀ l1 l2 l3, s1TyListSize l3 ≤ m →
              refinesListBool l1 l2 = true → refinesListBool l2 l3 = true →
              refinesListBool l1 l3 = true := by
            intro l1 l2 l3
            induction l3 generalizing l1 l2 with
            | nil =>
              intro _ ha hb
              cases l2 with
              | nil => cases l1 <;> simp [refinesListBool] at ha ⊢
              | cons _ _ => simp [refinesListBool] at hb
            | cons z zs ihz =>
              intro hS ha hb
              cases l2 with
              | nil => simp [refinesListBool] at hb
              | cons y ys =>
                cases l1 with
                | nil => simp [refinesListBool] at ha
                | cons x xs =>
                  simp [s1TyListSize] at hS
                  simp [refinesListBool, Bool.and_eq_true] at ha hb ⊢
                  exact ⟨ih x y z (by omega) ha.1 hb.1, ihz xs ys (by omega) ha.2 hb.2⟩
          exact ⟨hL ps1 ps2 ps3 (by omega) h12.1 h23.1, ih r1 r2 r3 (by omega) h12.2 h23.2⟩
        | _ => simp [refinesBool] at h12
      | _ => simp [refinesBool] at h23
    | recordTy fs3 =>
      cases t2 with
      | recordTy fs2 =>
        cases t1 with
        | recordTy fs1 =>
          simp [S1Ty.size] at hLe
          have hF : ∀ l1 l2 l3, s1FieldListSize l3 ≤ m →
              refinesFieldsBool l1 l2 = true → refinesFieldsBool l2 l3 = true →
              refinesFieldsBool l1 l3 = true := by
            intro l1 l2 l3
            induction l3 generalizing l1 l2 with
            | nil =>
              intro _ ha hb
              cases l2 with
              | nil => cases l1 <;> simp [refinesFieldsBool] at ha ⊢
              | cons _ _ => simp [refinesFieldsBool] at hb
            | cons z zs ihz =>
              cases z with
              | mk n3 u3 =>
                intro hS ha hb
                cases l2 with
                | nil => simp [refinesFieldsBool] at hb
                | cons y ys =>
                  cases y with
                  | mk n2 u2 =>
                    cases l1 with
                    | nil => simp [refinesFieldsBool] at ha
                    | cons x xs =>
                      cases x with
                      | mk n1 u1 =>
                        simp [s1FieldListSize] at hS
                        simp [refinesFieldsBool, Bool.and_eq_true] at ha hb ⊢
                        exact ⟨⟨ha.1.1.trans hb.1.1, ih u1 u2 u3 (by omega) ha.1.2 hb.1.2⟩,
                          ihz xs ys (by omega) ha.2 hb.2⟩
          exact hF fs1 fs2 fs3 (by omega) h12 h23
        | _ => simp [refinesBool] at h12
      | _ => simp [refinesBool] at h23
    | unionTy ms3 =>
      cases t2 with
      | unionTy ms2 =>
        cases t1 with
        | unionTy ms1 =>
          simp [S1Ty.size] at hLe
          have hL : ∀ l1 l2 l3, s1TyListSize l3 ≤ m →
              refinesListBool l1 l2 = true → refinesListBool l2 l3 = true →
              refinesListBool l1 l3 = true := by
            intro l1 l2 l3
            induction l3 generalizing l1 l2 with
            | nil =>
              intro _ ha hb
              cases l2 with
              | nil => cases l1 <;> simp [refinesListBool] at ha ⊢
              | cons _ _ => simp [refinesListBool] at hb
            | cons z zs ihz =>
              intro hS ha hb
              cases l2 with
              | nil => simp [refinesListBool] at hb
              | cons y ys =>
                cases l1 with
                | nil => simp [refinesListBool] at ha
                | cons x xs =>
                  simp [s1TyListSize] at hS
                  simp [refinesListBool, Bool.and_eq_true] at ha hb ⊢
                  exact ⟨ih x y z (by omega) ha.1 hb.1, ihz xs ys (by omega) ha.2 hb.2⟩
          exact hL ms1 ms2 ms3 (by omega) h12 h23
        | _ => simp [refinesBool] at h12
      | _ => simp [refinesBool] at h23

theorem refines_trans {t1 t2 t3 : S1Ty} (h12 : Refines t1 t2) (h23 : Refines t2 t3) :
    Refines t1 t3 :=
  refines_trans_aux t3.size t1 t2 t3 (Nat.le_refl _) h12 h23

/-- Every `#any`-free type is a *minimal* (maximal-precision) element of `Refines`:
    no strictly more precise type exists below an `#any`-free type. -/
theorem refines_of_anyFree_right_aux :
    ∀ (n : Nat) (t1 t2 : S1Ty), t2.size ≤ n → hasAny t2 = false →
      refinesBool t1 t2 = true → t1 = t2 := by
  intro n
  induction n with
  | zero =>
    intro _ t2 hLe
    cases t2 <;> simp [S1Ty.size] at hLe
  | succ m ih =>
    intro t1 t2 hLe hFree hRef
    cases t2 with
    | any => simp [hasAny] at hFree
    | int => cases t1 <;> simp [refinesBool] at hRef; rfl
    | f64 => cases t1 <;> simp [refinesBool] at hRef; rfl
    | bool => cases t1 <;> simp [refinesBool] at hRef; rfl
    | str => cases t1 <;> simp [refinesBool] at hRef; rfl
    | unit => cases t1 <;> simp [refinesBool] at hRef; rfl
    | structTy s2 =>
      cases t1 with
      | structTy s1 => simp [refinesBool] at hRef; subst hRef; rfl
      | _ => simp [refinesBool] at hRef
    | atomTy a2 =>
      cases t1 with
      | atomTy a1 => simp [refinesBool] at hRef; subst hRef; rfl
      | _ => simp [refinesBool] at hRef
    | aliasTy a2 =>
      cases t1 with
      | aliasTy a1 => simp [refinesBool] at hRef; subst hRef; rfl
      | _ => simp [refinesBool] at hRef
    | arrayTy e2 =>
      cases t1 with
      | arrayTy e1 =>
        simp [S1Ty.size, hasAny] at hLe hFree
        rw [ih e1 e2 (by omega) hFree hRef]
      | _ => simp [refinesBool] at hRef
    | mapTy k2 v2 =>
      cases t1 with
      | mapTy k1 v1 =>
        simp [S1Ty.size, hasAny, Bool.or_eq_false_iff] at hLe hFree
        simp [refinesBool, Bool.and_eq_true] at hRef
        rw [ih k1 k2 (by omega) hFree.1 hRef.1, ih v1 v2 (by omega) hFree.2 hRef.2]
      | _ => simp [refinesBool] at hRef
    | atomValTy a2 p2 =>
      cases t1 with
      | atomValTy a1 p1 =>
        simp [S1Ty.size, hasAny] at hLe hFree
        simp [refinesBool, Bool.and_eq_true] at hRef
        rw [hRef.1, ih p1 p2 (by omega) hFree hRef.2]
      | _ => simp [refinesBool] at hRef
    | fnTy ps2 r2 =>
      cases t1 with
      | fnTy ps1 r1 =>
        simp [S1Ty.size, hasAny, Bool.or_eq_false_iff] at hLe hFree
        simp [refinesBool, Bool.and_eq_true] at hRef
        have hL : ∀ l1 l2, s1TyListSize l2 ≤ m → hasAnyList l2 = false →
            refinesListBool l1 l2 = true → l1 = l2 := by
          intro l1 l2
          induction l2 generalizing l1 with
          | nil =>
            intro _ _ hl; cases l1 with
            | nil => rfl
            | cons _ _ => simp [refinesListBool] at hl
          | cons y ys ihy =>
            intro hS hFL hl; cases l1 with
            | nil => simp [refinesListBool] at hl
            | cons x xs =>
              simp [s1TyListSize, hasAnyList, Bool.or_eq_false_iff] at hS hFL
              simp [refinesListBool, Bool.and_eq_true] at hl
              rw [ih x y (by omega) hFL.1 hl.1, ihy xs (by omega) hFL.2 hl.2]
        rw [hL ps1 ps2 (by omega) hFree.1 hRef.1, ih r1 r2 (by omega) hFree.2 hRef.2]
      | _ => simp [refinesBool] at hRef
    | recordTy fs2 =>
      cases t1 with
      | recordTy fs1 =>
        simp [S1Ty.size, hasAny] at hLe hFree
        have hF : ∀ l1 l2, s1FieldListSize l2 ≤ m → hasAnyFields l2 = false →
            refinesFieldsBool l1 l2 = true → l1 = l2 := by
          intro l1 l2
          induction l2 generalizing l1 with
          | nil =>
            intro _ _ hl; cases l1 with
            | nil => rfl
            | cons _ _ => simp [refinesFieldsBool] at hl
          | cons y ys ihy =>
            cases y with
            | mk n2 u2 =>
              intro hS hFL hl; cases l1 with
              | nil => simp [refinesFieldsBool] at hl
              | cons x xs =>
                cases x with
                | mk n1 u1 =>
                  simp [s1FieldListSize, hasAnyFields, Bool.or_eq_false_iff] at hS hFL
                  simp [refinesFieldsBool, Bool.and_eq_true] at hl
                  rw [hl.1.1, ih u1 u2 (by omega) hFL.1 hl.1.2, ihy xs (by omega) hFL.2 hl.2]
        rw [hF fs1 fs2 (by omega) hFree hRef]
      | _ => simp [refinesBool] at hRef
    | unionTy ms2 =>
      cases t1 with
      | unionTy ms1 =>
        simp [S1Ty.size, hasAny] at hLe hFree
        have hL : ∀ l1 l2, s1TyListSize l2 ≤ m → hasAnyList l2 = false →
            refinesListBool l1 l2 = true → l1 = l2 := by
          intro l1 l2
          induction l2 generalizing l1 with
          | nil =>
            intro _ _ hl; cases l1 with
            | nil => rfl
            | cons _ _ => simp [refinesListBool] at hl
          | cons y ys ihy =>
            intro hS hFL hl; cases l1 with
            | nil => simp [refinesListBool] at hl
            | cons x xs =>
              simp [s1TyListSize, hasAnyList, Bool.or_eq_false_iff] at hS hFL
              simp [refinesListBool, Bool.and_eq_true] at hl
              rw [ih x y (by omega) hFL.1 hl.1, ihy xs (by omega) hFL.2 hl.2]
        rw [hL ms1 ms2 (by omega) hFree hRef]
      | _ => simp [refinesBool] at hRef

theorem refines_of_anyFree_right {t1 t2 : S1Ty} (hFree : hasAny t2 = false) (hRef : Refines t1 t2) :
    t1 = t2 :=
  refines_of_anyFree_right_aux t2.size t1 t2 (Nat.le_refl _) hFree hRef

/-- Refinement preserves `#any`-freeness downward: if `t2` is `#any`-free and `t1 ⊑ t2`,
    then `t1` is also `#any`-free (in fact equal to `t2`). -/
theorem anyFree_of_refines {t1 t2 : S1Ty} (hFree : hasAny t2 = false) (hRef : Refines t1 t2) :
    hasAny t1 = false := by
  rw [refines_of_anyFree_right hFree hRef]
  exact hFree

/-! ============================================================================
    Part 2: Unique Bidirectional Type Inference — Lambdas, Form-2 Records,
            `#atomVal` Payloads, and Unique Struct Field Lookup
    ============================================================================ -/

/-- Unwraps top-level union members after alias expansion, modeling `s1_union_members_env`. -/
def unionMembersEnv (aliases : AliasEnv) (fuel : Nat) (ty : S1Ty) : List S1Ty :=
  match expandAlias aliases fuel ty with
  | .unionTy ms => ms
  | other       => [other]

/-- Unwraps enclosing container layers (`#array`, `#map` value, `#atomVal`, `#alias`)
    for lambda expectation propagation, modeling `propagate_lambda_from_ty` in
    `zed/selfhost/stage1_driver/check_any_audit.zed`. -/
def unwrapLambdaContainer (aliases : AliasEnv) (aliasFuel : Nat) : Nat → S1Ty → S1Ty
  | 0, ty => expandAlias aliases aliasFuel ty
  | steps + 1, ty =>
    match expandAlias aliases aliasFuel ty with
    | .arrayTy et      => unwrapLambdaContainer aliases aliasFuel steps et
    | .mapTy _ vt      => unwrapLambdaContainer aliases aliasFuel steps vt
    | .atomValTy _ pt  => unwrapLambdaContainer aliases aliasFuel steps pt
    | other            => other

/-- Predicate checking whether `ty` is an arity-matching, `#any`-free `#fn` type. -/
def fnTyMatchesArityClean (aliases : AliasEnv) (fuel : Nat) (ty : S1Ty) (arity : Nat) : Bool :=
  match ty with
  | .fnTy pts rt => (pts.length == arity) && !(hasAnyEnv aliases fuel (.fnTy pts rt))
  | _            => false

/-- Accumulator for unique candidate selection. -/
structure UniquePick (α : Type) where
  matched : Option α
  count   : Nat
  deriving DecidableEq, Repr

/-- Scans candidate types for a unique arity-matching, `#any`-free `#fn` type. -/
def scanUniqueLambdaFn (aliases : AliasEnv) (fuel : Nat) (arity : Nat)
    (cands : List S1Ty) : UniquePick S1Ty :=
  cands.foldl (fun acc raw =>
    let m := expandAlias aliases fuel raw
    if fnTyMatchesArityClean aliases fuel m arity then
      { matched := some m, count := acc.count + 1 }
    else
      acc) { matched := none, count := 0 }

/-- Bidirectional expected-type propagation for an unannotated lambda of given `arity`.
    Fails closed to `.any` whenever 0 or `≥ 2` arity-matching `#any`-free `#fn` candidates exist. -/
def propagateExpectedLambdaTy (aliases : AliasEnv) (fuel : Nat) (unwrapSteps : Nat)
    (expected : S1Ty) (arity : Nat) : S1Ty :=
  let unwrapped := unwrapLambdaContainer aliases fuel unwrapSteps expected
  let cands := unionMembersEnv aliases fuel unwrapped
  let pick := scanUniqueLambdaFn aliases fuel arity cands
  if pick.count == 1 then
    match pick.matched with
    | some ty => ty
    | none    => .any
  else
    .any

/-- Helper characterizing the `foldl` invariant of `scanUniqueLambdaFn`. -/
def countMatchingFns (aliases : AliasEnv) (fuel : Nat) (arity : Nat) (cands : List S1Ty) : Nat :=
  (cands.filter (fun raw => fnTyMatchesArityClean aliases fuel (expandAlias aliases fuel raw) arity)).length

theorem scanUniqueLambdaFn_foldl_count (aliases : AliasEnv) (fuel arity : Nat)
    (cands : List S1Ty) (init : UniquePick S1Ty) :
    (cands.foldl (fun acc raw =>
      let m := expandAlias aliases fuel raw
      if fnTyMatchesArityClean aliases fuel m arity then
        { matched := some m, count := acc.count + 1 }
      else acc) init).count = init.count + countMatchingFns aliases fuel arity cands := by
  induction cands generalizing init with
  | nil => simp [countMatchingFns]
  | cons x xs ih =>
    simp only [List.foldl_cons, countMatchingFns, List.filter_cons]
    by_cases hM : fnTyMatchesArityClean aliases fuel (expandAlias aliases fuel x) arity = true
    · simp only [hM, ↓reduceIte, List.length_cons]
      rw [ih]
      simp [countMatchingFns]
      omega
    · have hF : fnTyMatchesArityClean aliases fuel (expandAlias aliases fuel x) arity = false :=
        Bool.eq_false_iff.mpr hM
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp [countMatchingFns]

theorem scanUniqueLambdaFn_count (aliases : AliasEnv) (fuel arity : Nat) (cands : List S1Ty) :
    (scanUniqueLambdaFn aliases fuel arity cands).count =
      countMatchingFns aliases fuel arity cands := by
  simpa [scanUniqueLambdaFn] using
    scanUniqueLambdaFn_foldl_count aliases fuel arity cands { matched := none, count := 0 }

theorem scanUniqueLambdaFn_matched_valid (aliases : AliasEnv) (fuel arity : Nat)
    (cands : List S1Ty) (init : UniquePick S1Ty)
    (hInit : ∀ t, init.matched = some t →
      fnTyMatchesArityClean aliases fuel t arity = true) :
    ∀ t, (cands.foldl (fun acc raw =>
      let m := expandAlias aliases fuel raw
      if fnTyMatchesArityClean aliases fuel m arity then
        { matched := some m, count := acc.count + 1 }
      else acc) init).matched = some t →
      fnTyMatchesArityClean aliases fuel t arity = true := by
  induction cands generalizing init with
  | nil => exact hInit
  | cons x xs ih =>
    intro t hRes
    simp only [List.foldl_cons] at hRes
    by_cases hM : fnTyMatchesArityClean aliases fuel (expandAlias aliases fuel x) arity = true
    · simp only [hM, ↓reduceIte] at hRes
      exact ih { matched := some (expandAlias aliases fuel x), count := init.count + 1 }
        (fun u hu => by cases hu; exact hM) t hRes
    · have hF : fnTyMatchesArityClean aliases fuel (expandAlias aliases fuel x) arity = false :=
        Bool.eq_false_iff.mpr hM
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hRes
      exact ih init hInit t hRes

theorem scanUniqueLambdaFn_matched_mem (aliases : AliasEnv) (fuel arity : Nat)
    (cands : List S1Ty) (init : UniquePick S1Ty)
    (hInit : ∀ t, init.matched = some t → False) :
    ∀ t, (cands.foldl (fun acc raw =>
      let m := expandAlias aliases fuel raw
      if fnTyMatchesArityClean aliases fuel m arity then
        { matched := some m, count := acc.count + 1 }
      else acc) init).matched = some t →
      ∃ raw ∈ cands, expandAlias aliases fuel raw = t := by
  induction cands generalizing init with
  | nil =>
    intro t ht
    exact False.elim (hInit t ht)
  | cons x xs ih =>
    intro t hRes
    simp only [List.foldl_cons] at hRes
    by_cases hM : fnTyMatchesArityClean aliases fuel (expandAlias aliases fuel x) arity = true
    · simp only [hM, ↓reduceIte] at hRes
      have hStep : ∀ (ys : List S1Ty) (acc : UniquePick S1Ty) (u : S1Ty),
          (ys.foldl (fun a raw =>
            let m := expandAlias aliases fuel raw
            if fnTyMatchesArityClean aliases fuel m arity then
              { matched := some m, count := a.count + 1 }
            else a) acc).matched = some u →
          acc.matched = some u ∨ ∃ raw ∈ ys, expandAlias aliases fuel raw = u := by
        intro ys
        induction ys with
        | nil => intro acc u hu; exact Or.inl hu
        | cons y ys' ihy =>
          intro acc u hu
          simp only [List.foldl_cons] at hu
          by_cases hMy : fnTyMatchesArityClean aliases fuel (expandAlias aliases fuel y) arity = true
          · simp only [hMy, ↓reduceIte] at hu
            rcases ihy _ u hu with hEq | ⟨r, hr, hEr⟩
            · cases hEq
              exact Or.inr ⟨y, List.mem_cons_self, rfl⟩
            · exact Or.inr ⟨r, List.mem_cons_of_mem y hr, hEr⟩
          · have hFy : fnTyMatchesArityClean aliases fuel (expandAlias aliases fuel y) arity = false :=
              Bool.eq_false_iff.mpr hMy
            simp only [hFy, Bool.false_eq_true, ↓reduceIte] at hu
            rcases ihy _ u hu with hEq | ⟨r, hr, hEr⟩
            · exact Or.inl hEq
            · exact Or.inr ⟨r, List.mem_cons_of_mem y hr, hEr⟩
      rcases hStep xs _ t hRes with hEq | ⟨r, hr, hEr⟩
      · cases hEq
        exact ⟨x, List.mem_cons_self, rfl⟩
      · exact ⟨r, List.mem_cons_of_mem x hr, hEr⟩
    · have hF : fnTyMatchesArityClean aliases fuel (expandAlias aliases fuel x) arity = false :=
        Bool.eq_false_iff.mpr hM
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hRes
      obtain ⟨r, hr, hEr⟩ := ih init hInit t hRes
      exact ⟨r, List.mem_cons_of_mem x hr, hEr⟩

/-- **Theorem (Lambda Propagation Soundness & `#any`-Freeness):**
    Whenever `propagateExpectedLambdaTy` succeeds (returns `t ≠ .any`), `t` is guaranteed
    to be a `#fn(pts, rt)` with exact arity `pts.length = arity`, completely free of `#any`
    under `aliases`, and uniquely selected from the unwrapped expected union. -/
theorem propagateExpectedLambdaTy_sound (aliases : AliasEnv) (fuel unwrapSteps arity : Nat)
    (expected t : S1Ty)
    (hRes : propagateExpectedLambdaTy aliases fuel unwrapSteps expected arity = t)
    (hNe : t ≠ .any) :
    ∃ pts rt, t = .fnTy pts rt ∧ pts.length = arity ∧
      hasAnyEnv aliases fuel (.fnTy pts rt) = false ∧
      countMatchingFns aliases fuel arity
        (unionMembersEnv aliases fuel (unwrapLambdaContainer aliases fuel unwrapSteps expected)) = 1 := by
  unfold propagateExpectedLambdaTy at hRes
  dsimp only at hRes
  let cands := unionMembersEnv aliases fuel (unwrapLambdaContainer aliases fuel unwrapSteps expected)
  let pick := scanUniqueLambdaFn aliases fuel arity cands
  change (if pick.count == 1 then match pick.matched with | some ty => ty | none => .any else .any) = t at hRes
  by_cases hCnt : (pick.count == 1) = true
  · simp only [hCnt, ↓reduceIte] at hRes
    cases hMat : pick.matched with
    | none =>
      rw [hMat] at hRes
      exact absurd hRes.symm hNe
    | some u =>
      rw [hMat] at hRes
      subst hRes
      have hValid := scanUniqueLambdaFn_matched_valid aliases fuel arity cands
        { matched := none, count := 0 } (fun _ h => by cases h) u hMat
      cases u with
      | fnTy pts rt =>
        simp only [fnTyMatchesArityClean, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hValid
        have hCntEq : countMatchingFns aliases fuel arity cands = 1 := by
          have hc1 : pick.count = 1 := beq_iff_eq.mp hCnt
          rw [← scanUniqueLambdaFn_count aliases fuel arity cands]
          exact hc1
        exact ⟨pts, rt, rfl, hValid.1, hValid.2, hCntEq⟩
      | _ => simp [fnTyMatchesArityClean] at hValid
  · have hCntF : (pick.count == 1) = false := Bool.eq_false_iff.mpr hCnt
    simp only [hCntF, Bool.false_eq_true, ↓reduceIte] at hRes
    exact absurd hRes.symm hNe

/-- **Theorem (Lambda Propagation Fail-Closed on Ambiguity or Absence):**
    If the number of arity-matching `#any`-free `#fn` members in the unwrapped union is
    not equal to 1 (either 0 or `≥ 2`), `propagateExpectedLambdaTy` fails closed to `.any`. -/
theorem propagateExpectedLambdaTy_fail_closed (aliases : AliasEnv) (fuel unwrapSteps arity : Nat)
    (expected : S1Ty)
    (hNotOne : countMatchingFns aliases fuel arity
      (unionMembersEnv aliases fuel (unwrapLambdaContainer aliases fuel unwrapSteps expected)) ≠ 1) :
    propagateExpectedLambdaTy aliases fuel unwrapSteps expected arity = .any := by
  unfold propagateExpectedLambdaTy
  dsimp only
  have hCnt : (scanUniqueLambdaFn aliases fuel arity
      (unionMembersEnv aliases fuel (unwrapLambdaContainer aliases fuel unwrapSteps expected))).count ≠ 1 := by
    rw [scanUniqueLambdaFn_count]
    exact hNotOne
  have hBeq : ((scanUniqueLambdaFn aliases fuel arity
      (unionMembersEnv aliases fuel (unwrapLambdaContainer aliases fuel unwrapSteps expected))).count == 1) = false :=
    beq_false_of_ne hCnt
  simp [hBeq]

/-! ### Struct Layouts, Form-2 Record & `#atomVal` Payload Resolution -/

/-- Compiled struct layout descriptor (models `StructLayout` in `stage1_driver/types.zed`). -/
structure StructLayout where
  name           : TyName
  fields         : List (FieldName × S1Ty)
  isScalar1Field : Bool
  deriving DecidableEq, Repr

/-- Module struct table. -/
abbrev StructEnv := List StructLayout

/-- Lookup a struct layout by name. -/
def lookupStruct (senv : StructEnv) (sn : TyName) : Option StructLayout :=
  match senv with
  | [] => none
  | sl :: rest => if sl.name == sn then some sl else lookupStruct rest sn

/-- Field names of a struct layout. -/
def StructLayout.fieldNames (sl : StructLayout) : List FieldName :=
  sl.fields.map Prod.fst

/-- Checks whether a Form-2 record's field list `recFields` matches struct `sn`
    (exact field-set and arity match, modeling `s1_record_matches_struct`). -/
def recordMatchesStruct (senv : StructEnv) (recFields : List FieldName) (sn : TyName) : Bool :=
  match lookupStruct senv sn with
  | none => false
  | some sl =>
    let sf := sl.fieldNames
    (recFields.length == sf.length) &&
    recFields.all (fun f => sf.contains f) &&
    sf.all (fun f => recFields.contains f)

/-- Accumulator for distinct matching struct scan (`scan_matching_structs`). -/
structure StructPick where
  sname  : Option TyName
  scount : Nat
  deriving DecidableEq, Repr

/-- Scans union members for distinct struct names whose layout matches `recFields`. -/
def scanMatchingStructs (senv : StructEnv) (aliases : AliasEnv) (fuel : Nat)
    (recFields : List FieldName) (members : List S1Ty) (init : StructPick) : StructPick :=
  members.foldl (fun acc raw =>
    match expandAlias aliases fuel raw with
    | .structTy sn =>
      if recordMatchesStruct senv recFields sn && (acc.sname != some sn) then
        { sname := some sn, scount := acc.scount + 1 }
      else acc
    | _ => acc) init

/-- Resolves a standalone Form-2 record against an expected type (`resolve_record_to_struct`).
    Fails closed to `.any` if empty, unmatched, or ambiguous (`scount ≠ 1`). -/
def resolveRecordToStruct (senv : StructEnv) (aliases : AliasEnv) (fuel : Nat)
    (recFields : List FieldName) (expected : S1Ty) : S1Ty :=
  if recFields.isEmpty then .any
  else
    let exp0 := expandAlias aliases fuel expected
    let inner := match exp0 with
      | .arrayTy et => et
      | .mapTy _ vt => vt
      | other       => other
    let members := unionMembersEnv aliases fuel inner
    let pick := scanMatchingStructs senv aliases fuel recFields members { sname := none, scount := 0 }
    if pick.scount == 1 then
      match pick.sname with
      | some sn => .structTy sn
      | none    => .any
    else .any

/-- Resolves a Form-2 record inside `#atomVal(tag, { ... })` against an expected union
    (`resolve_atom_payload_record_to_struct`), replacing RC-boxed `#record` with `#struct(sn)`. -/
def resolveAtomPayloadToStruct (senv : StructEnv) (aliases : AliasEnv) (fuel : Nat)
    (tag : AtomTag) (recFields : List FieldName) (wantUnion : S1Ty) : S1Ty :=
  if recFields.isEmpty then .any
  else
    let outer := unionMembersEnv aliases fuel wantUnion
    let pick := outer.foldl (fun acc raw =>
      match expandAlias aliases fuel raw with
      | .atomValTy an pt =>
        if an == tag then
          let inners := unionMembersEnv aliases fuel pt
          scanMatchingStructs senv aliases fuel recFields inners acc
        else acc
      | _ => acc) { sname := none, scount := 0 }
    if pick.scount == 1 then
      match pick.sname with
      | some sn => .atomValTy tag (.structTy sn)
      | none    => .any
    else .any

theorem scanMatchingStructs_valid (senv : StructEnv) (aliases : AliasEnv) (fuel : Nat)
    (recFields : List FieldName) (members : List S1Ty) (init : StructPick)
    (hInit : ∀ sn, init.sname = some sn → recordMatchesStruct senv recFields sn = true) :
    ∀ sn, (scanMatchingStructs senv aliases fuel recFields members init).sname = some sn →
      recordMatchesStruct senv recFields sn = true := by
  induction members generalizing init with
  | nil => exact hInit
  | cons x xs ih =>
    intro sn hRes
    simp only [scanMatchingStructs, List.foldl_cons] at hRes
    cases hExp : expandAlias aliases fuel x with
    | structTy s =>
      rw [hExp] at hRes
      by_cases hCond : (recordMatchesStruct senv recFields s && (init.sname != some s)) = true
      · simp only [hCond, ↓reduceIte] at hRes
        have hMatch : recordMatchesStruct senv recFields s = true := (Bool.and_eq_true _ _ |>.mp hCond).1
        exact ih { sname := some s, scount := init.scount + 1 }
          (fun u hu => by cases hu; exact hMatch) sn hRes
      · have hCondF : (recordMatchesStruct senv recFields s && (init.sname != some s)) = false :=
          Bool.eq_false_iff.mpr hCond
        simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hRes
        exact ih init hInit sn hRes
    | _ =>
      rw [hExp] at hRes
      exact ih init hInit sn hRes

/-- **Theorem (Form-2 Record Resolution Soundness):**
    Whenever `resolveRecordToStruct` returns `t ≠ .any`, `t = .structTy sn` for a struct `sn`
    matching `recFields`, and `t` is strictly `#any`-free. -/
theorem resolveRecordToStruct_sound (senv : StructEnv) (aliases : AliasEnv) (fuel : Nat)
    (recFields : List FieldName) (expected t : S1Ty)
    (hRes : resolveRecordToStruct senv aliases fuel recFields expected = t)
    (hNe : t ≠ .any) :
    ∃ sn, t = .structTy sn ∧ recordMatchesStruct senv recFields sn = true ∧
      hasAny t = false ∧ recFields.isEmpty = false := by
  unfold resolveRecordToStruct at hRes
  by_cases hEmp : recFields.isEmpty = true
  · simp only [hEmp, ↓reduceIte] at hRes
    exact absurd hRes.symm hNe
  · have hEmpF : recFields.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hRes
    let inner := match expandAlias aliases fuel expected with
      | .arrayTy et => et
      | .mapTy _ vt => vt
      | other => other
    let members := unionMembersEnv aliases fuel inner
    let pick := scanMatchingStructs senv aliases fuel recFields members { sname := none, scount := 0 }
    change (if pick.scount == 1 then match pick.sname with | some sn => .structTy sn | none => .any else .any) = t at hRes
    by_cases hCnt : (pick.scount == 1) = true
    · simp only [hCnt, ↓reduceIte] at hRes
      cases hSn : pick.sname with
      | none =>
        rw [hSn] at hRes
        exact absurd hRes.symm hNe
      | some sn =>
        rw [hSn] at hRes
        subst hRes
        have hM := scanMatchingStructs_valid senv aliases fuel recFields members
          { sname := none, scount := 0 } (fun _ h => by cases h) sn hSn
        exact ⟨sn, rfl, hM, rfl, hEmpF⟩
    · have hCntF : (pick.scount == 1) = false := Bool.eq_false_iff.mpr hCnt
      simp only [hCntF, Bool.false_eq_true, ↓reduceIte] at hRes
      exact absurd hRes.symm hNe

/-- **Theorem (`#atomVal` Payload Record Scalarization Soundness):**
    Whenever `resolveAtomPayloadToStruct` returns `t ≠ .any`, `t = .atomValTy tag (.structTy sn)`
    for a struct `sn` matching `recFields`, completely `#any`-free and replacing RC-boxed `#record`. -/
theorem resolveAtomPayloadToStruct_sound (senv : StructEnv) (aliases : AliasEnv) (fuel : Nat)
    (tag : AtomTag) (recFields : List FieldName) (wantUnion t : S1Ty)
    (hRes : resolveAtomPayloadToStruct senv aliases fuel tag recFields wantUnion = t)
    (hNe : t ≠ .any) :
    ∃ sn, t = .atomValTy tag (.structTy sn) ∧ recordMatchesStruct senv recFields sn = true ∧
      hasAny t = false := by
  unfold resolveAtomPayloadToStruct at hRes
  by_cases hEmp : recFields.isEmpty = true
  · simp only [hEmp, ↓reduceIte] at hRes
    exact absurd hRes.symm hNe
  · have hEmpF : recFields.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hRes
    let outer := unionMembersEnv aliases fuel wantUnion
    have hOuterValid : ∀ (os : List S1Ty) (init : StructPick),
        (∀ sn, init.sname = some sn → recordMatchesStruct senv recFields sn = true) →
        ∀ sn, (os.foldl (fun acc raw =>
          match expandAlias aliases fuel raw with
          | .atomValTy an pt =>
            if an == tag then
              scanMatchingStructs senv aliases fuel recFields (unionMembersEnv aliases fuel pt) acc
            else acc
          | _ => acc) init).sname = some sn →
          recordMatchesStruct senv recFields sn = true := by
      intro os
      induction os with
      | nil => intro init hI; exact hI
      | cons x xs ih =>
        intro init hI sn hR
        simp only [List.foldl_cons] at hR
        cases hEx : expandAlias aliases fuel x with
        | atomValTy an pt =>
          rw [hEx] at hR
          by_cases hTag : (an == tag) = true
          · simp only [hTag, ↓reduceIte] at hR
            exact ih _ (scanMatchingStructs_valid senv aliases fuel recFields
              (unionMembersEnv aliases fuel pt) init hI) sn hR
          · have hTagF : (an == tag) = false := Bool.eq_false_iff.mpr hTag
            simp only [hTagF, Bool.false_eq_true, ↓reduceIte] at hR
            exact ih init hI sn hR
        | _ =>
          rw [hEx] at hR
          exact ih init hI sn hR
    let pick := outer.foldl (fun acc raw =>
      match expandAlias aliases fuel raw with
      | .atomValTy an pt =>
        if an == tag then
          scanMatchingStructs senv aliases fuel recFields (unionMembersEnv aliases fuel pt) acc
        else acc
      | _ => acc) { sname := none, scount := 0 }
    change (if pick.scount == 1 then match pick.sname with | some sn => .atomValTy tag (.structTy sn) | none => .any else .any) = t at hRes
    by_cases hCnt : (pick.scount == 1) = true
    · simp only [hCnt, ↓reduceIte] at hRes
      cases hSn : pick.sname with
      | none =>
        rw [hSn] at hRes
        exact absurd hRes.symm hNe
      | some sn =>
        rw [hSn] at hRes
        subst hRes
        have hM := hOuterValid outer { sname := none, scount := 0 } (fun _ h => by cases h) sn hSn
        exact ⟨sn, rfl, hM, rfl⟩
    · have hCntF : (pick.scount == 1) = false := Bool.eq_false_iff.mpr hCnt
      simp only [hCntF, Bool.false_eq_true, ↓reduceIte] at hRes
      exact absurd hRes.symm hNe

/-! ### Unique `#any` Field Lookup (`s1_lookup_unique_any_field` in `lower_union.zed`) -/

/-- Finds the 0-based field offset and type of `fnm` inside a field list. -/
def findFieldPosAux (fnm : FieldName) : Nat → List (FieldName × S1Ty) → Option (Nat × S1Ty)
  | _, [] => none
  | idx, (k, ty) :: rest =>
    if k == fnm then some (idx, ty) else findFieldPosAux fnm (idx + 1) rest

/-- Finds the 0-based field offset and type of `fnm` inside a `StructLayout`. -/
def findFieldPos (sl : StructLayout) (fnm : FieldName) : Option (Nat × S1Ty) :=
  findFieldPosAux fnm 0 sl.fields

/-- State of the unique-field agreement scan across all structs in `StructEnv`. -/
inductive UniqueFieldState where
  | empty
  | agreed (pos : Nat) (ty : S1Ty)
  | conflict
  deriving DecidableEq, Repr

/-- Step one struct layout into the unique-field agreement state.
    Rejects 1-field scalarized structs (`isScalar1Field = true`) and any offset or type mismatch. -/
def stepUniqueField (fnm : FieldName) (st : UniqueFieldState) (sl : StructLayout) : UniqueFieldState :=
  match st with
  | .conflict => .conflict
  | .empty =>
    match findFieldPos sl fnm with
    | none => .empty
    | some (pos, ty) =>
      if sl.isScalar1Field then .conflict else .agreed pos ty
  | .agreed hitPos hitTy =>
    match findFieldPos sl fnm with
    | none => .agreed hitPos hitTy
    | some (pos, ty) =>
      if sl.isScalar1Field then .conflict
      else if pos == hitPos && ty == hitTy then .agreed hitPos hitTy
      else .conflict

/-- Reserved built-in property names (`len`, `byte_len`, `args`, `frames`, `domain`)
    excluded from `s1_lookup_unique_any_field`. -/
def isReservedField (reserved : List FieldName) (fnm : FieldName) : Bool :=
  reserved.contains fnm

/-- Resolves a field on an `#any`-typed receiver iff `fnm` is not reserved and EVERY
    struct in `senv` defining `fnm` is non-scalarized and agrees on exact offset and type. -/
def lookupUniqueAnyField (reserved : List FieldName) (senv : StructEnv) (fnm : FieldName) :
    Option (Nat × S1Ty) :=
  if isReservedField reserved fnm then none
  else
    match senv.foldl (stepUniqueField fnm) .empty with
    | .agreed pos ty => some (pos, ty)
    | _              => none

theorem foldl_stepUniqueField_conflict (fnm : FieldName) (senv : StructEnv) :
    senv.foldl (stepUniqueField fnm) .conflict = .conflict := by
  induction senv with
  | nil => rfl
  | cons sl rest ih =>
    simp [List.foldl_cons, stepUniqueField, ih]

theorem foldl_stepUniqueField_agreed_preserves (fnm : FieldName) (senv : StructEnv)
    (p1 p2 : Nat) (t1 t2 : S1Ty)
    (h : senv.foldl (stepUniqueField fnm) (.agreed p1 t1) = .agreed p2 t2) :
    p1 = p2 ∧ t1 = t2 ∧
    ∀ sl ∈ senv, ∀ pos ty, findFieldPos sl fnm = some (pos, ty) →
      sl.isScalar1Field = false ∧ pos = p1 ∧ ty = t1 := by
  induction senv generalizing p1 t1 with
  | nil =>
    simp at h
    exact ⟨h.1, h.2, fun _ hMem => by cases hMem⟩
  | cons sl rest ih =>
    simp only [List.foldl_cons, stepUniqueField] at h
    cases hFind : findFieldPos sl fnm with
    | none =>
      rw [hFind] at h
      obtain ⟨hp, ht, hAll⟩ := ih p1 t1 h
      refine ⟨hp, ht, fun s hMem pos ty hF => ?_⟩
      cases hMem with
      | head => rw [hFind] at hF; cases hF
      | tail _ hIn => exact hAll s hIn pos ty hF
    | some pt =>
      cases pt with
      | mk pos0 ty0 =>
        rw [hFind] at h
        by_cases hSc : sl.isScalar1Field = true
        · simp only [hSc, ↓reduceIte] at h
          rw [foldl_stepUniqueField_conflict] at h
          cases h
        · have hScF : sl.isScalar1Field = false := Bool.eq_false_iff.mpr hSc
          simp only [hScF, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hEq : (pos0 == p1 && ty0 == t1) = true
          · simp only [hEq, ↓reduceIte] at h
            have hPEq : pos0 = p1 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hEq).1
            have hTEq : ty0 = t1 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hEq).2
            obtain ⟨hp, ht, hAll⟩ := ih p1 t1 h
            refine ⟨hp, ht, fun s hMem pos ty hF => ?_⟩
            cases hMem with
            | head =>
              rw [hFind] at hF
              cases hF
              exact ⟨hScF, hPEq, hTEq⟩
            | tail _ hIn => exact hAll s hIn pos ty hF
          · have hEqF : (pos0 == p1 && ty0 == t1) = false := Bool.eq_false_iff.mpr hEq
            simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at h
            rw [foldl_stepUniqueField_conflict] at h
            cases h

theorem foldl_stepUniqueField_empty_agreed (fnm : FieldName) (senv : StructEnv)
    (pos : Nat) (ty : S1Ty)
    (h : senv.foldl (stepUniqueField fnm) .empty = .agreed pos ty) :
    (∃ sl ∈ senv, findFieldPos sl fnm = some (pos, ty) ∧ sl.isScalar1Field = false) ∧
    (∀ sl ∈ senv, ∀ p t, findFieldPos sl fnm = some (p, t) →
      sl.isScalar1Field = false ∧ p = pos ∧ t = ty) := by
  induction senv with
  | nil => simp at h
  | cons sl rest ih =>
    simp only [List.foldl_cons, stepUniqueField] at h
    cases hFind : findFieldPos sl fnm with
    | none =>
      rw [hFind] at h
      obtain ⟨⟨w, hwMem, hwFind, hwSc⟩, hAll⟩ := ih h
      refine ⟨⟨w, List.mem_cons_of_mem sl hwMem, hwFind, hwSc⟩, fun s hMem p t hF => ?_⟩
      cases hMem with
      | head => rw [hFind] at hF; cases hF
      | tail _ hIn => exact hAll s hIn p t hF
    | some pt =>
      cases pt with
      | mk p0 t0 =>
        rw [hFind] at h
        by_cases hSc : sl.isScalar1Field = true
        · simp only [hSc, ↓reduceIte] at h
          rw [foldl_stepUniqueField_conflict] at h
          cases h
        · have hScF : sl.isScalar1Field = false := Bool.eq_false_iff.mpr hSc
          simp only [hScF, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hp, ht, hRest⟩ := foldl_stepUniqueField_agreed_preserves fnm rest p0 pos t0 ty h
          subst hp; subst ht
          refine ⟨⟨sl, List.mem_cons_self, hFind, hScF⟩, fun s hMem p t hF => ?_⟩
          cases hMem with
          | head =>
            rw [hFind] at hF
            cases hF
            exact ⟨hScF, rfl, rfl⟩
          | tail _ hIn => exact hRest s hIn p t hF

/-- **Theorem (Universal Struct Layout Agreement for `lookupUniqueAnyField`):**
    If `lookupUniqueAnyField reserved senv fnm = some (pos, ty)`, then `fnm` is not
    reserved, at least one non-scalarized struct defines `fnm`, and EVERY struct in
    `senv` defining `fnm` is non-scalarized and agrees on exact offset `pos` and type `ty`. -/
theorem lookupUniqueAnyField_sound (reserved : List FieldName) (senv : StructEnv)
    (fnm : FieldName) (pos : Nat) (ty : S1Ty)
    (h : lookupUniqueAnyField reserved senv fnm = some (pos, ty)) :
    isReservedField reserved fnm = false ∧
    (∃ sl ∈ senv, findFieldPos sl fnm = some (pos, ty) ∧ sl.isScalar1Field = false) ∧
    (∀ sl ∈ senv, ∀ p t, findFieldPos sl fnm = some (p, t) →
      sl.isScalar1Field = false ∧ p = pos ∧ t = ty) := by
  unfold lookupUniqueAnyField at h
  by_cases hRes : isReservedField reserved fnm = true
  · simp [hRes] at h
  · have hResF : isReservedField reserved fnm = false := Bool.eq_false_iff.mpr hRes
    simp only [hResF, Bool.false_eq_true, ↓reduceIte] at h
    cases hFold : senv.foldl (stepUniqueField fnm) .empty with
    | empty => rw [hFold] at h; cases h
    | conflict => rw [hFold] at h; cases h
    | agreed p t =>
      rw [hFold] at h
      cases h
      exact ⟨hResF, foldl_stepUniqueField_empty_agreed fnm senv pos ty hFold⟩

/-- **Theorem (Fail-Closed Rejection on Struct Offset/Type Disagreement):**
    If two structs in `senv` define `fnm` with different offsets or different types,
    `lookupUniqueAnyField` MUST return `none`. -/
theorem lookupUniqueAnyField_rejects_mismatch (reserved : List FieldName) (senv : StructEnv)
    (fnm : FieldName) (sl1 sl2 : StructLayout) (p1 p2 : Nat) (t1 t2 : S1Ty)
    (h1 : sl1 ∈ senv) (h2 : sl2 ∈ senv)
    (hf1 : findFieldPos sl1 fnm = some (p1, t1))
    (hf2 : findFieldPos sl2 fnm = some (p2, t2))
    (hNe : p1 ≠ p2 ∨ t1 ≠ t2) :
    lookupUniqueAnyField reserved senv fnm = none := by
  cases hRes : lookupUniqueAnyField reserved senv fnm with
  | none => rfl
  | some pt =>
    cases pt with
    | mk pos ty =>
      have ⟨_, _, hAll⟩ := lookupUniqueAnyField_sound reserved senv fnm pos ty hRes
      have ⟨_, hp1, ht1⟩ := hAll sl1 h1 p1 t1 hf1
      have ⟨_, hp2, ht2⟩ := hAll sl2 h2 p2 t2 hf2
      cases hNe with
      | inl hP => exact absurd (hp1.trans hp2.symm) hP
      | inr hT => exact absurd (ht1.trans ht2.symm) hT

/-- **Theorem (Fail-Closed Rejection on 1-Field Scalarized Struct):**
    If any struct in `senv` defining `fnm` is 1-field scalarized, `lookupUniqueAnyField`
    MUST return `none`. -/
theorem lookupUniqueAnyField_rejects_scalar1 (reserved : List FieldName) (senv : StructEnv)
    (fnm : FieldName) (sl : StructLayout) (p : Nat) (t : S1Ty)
    (hMem : sl ∈ senv) (hf : findFieldPos sl fnm = some (p, t))
    (hSc : sl.isScalar1Field = true) :
    lookupUniqueAnyField reserved senv fnm = none := by
  cases hRes : lookupUniqueAnyField reserved senv fnm with
  | none => rfl
  | some pt =>
    cases pt with
    | mk pos ty =>
      have ⟨_, _, hAll⟩ := lookupUniqueAnyField_sound reserved senv fnm pos ty hRes
      have ⟨hScF, _, _⟩ := hAll sl hMem p t hf
      rw [hSc] at hScF
      exact Bool.noConfusion hScF


/-! ============================================================================
    Part 3: Static Closure Capture Type Closure, Transitive Nested Capture
            Closure, `PendingClosure` Refinement & Collection HOF Refinement
    ============================================================================ -/

/-- Lexical variable-to-type environment. -/
abbrev TypeEnv := List (VarId × S1Ty)

/-- Lookup a variable's static type in `env`. -/
def lookupVar (env : TypeEnv) (v : VarId) : Option S1Ty :=
  match env with
  | [] => none
  | (k, t) :: rest => if k == v then some t else lookupVar rest v

/-- Extend a lexical type environment with a single variable binding. -/
def bindVar (env : TypeEnv) (v : VarId) (t : S1Ty) : TypeEnv :=
  (v, t) :: env

/-- Extend a lexical type environment with a list of `(VarId, S1Ty)` bindings. -/
def bindVars (env : TypeEnv) (bs : List (VarId × S1Ty)) : TypeEnv :=
  bs ++ env

theorem lookupVar_bindVars_mem_left (env : TypeEnv) (bs : List (VarId × S1Ty)) (v : VarId) :
    (∀ p ∈ bs, hasAny p.2 = false) →
    (∀ u t, lookupVar env u = some t → hasAny t = false) →
    ∀ t, lookupVar (bindVars env bs) v = some t → hasAny t = false := by
  intro hBs hEnv t hLk
  induction bs with
  | nil => exact hEnv v t hLk
  | cons b rest ih =>
    cases b with
    | mk k kt =>
      simp only [bindVars, List.cons_append, lookupVar] at hLk
      by_cases hEq : (k == v) = true
      · simp only [hEq, ↓reduceIte] at hLk
        cases hLk
        exact hBs (k, t) List.mem_cons_self
      · have hNe : (k == v) = false := Bool.eq_false_iff.mpr hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLk
        exact ih (fun p hp => hBs p (List.mem_cons_of_mem (k, kt) hp)) hLk

/-- Queued closure descriptor mirroring `PendingClosure` in `lower_frames.zed` / `lower_closure.zed`. -/
structure PendingClosure where
  cid        : ClosureId
  eid        : ExprId
  paramNames : List VarId
  paramTys   : List S1Ty
  capNames   : List VarId
  capTys     : List S1Ty
  retTy      : S1Ty
  deriving DecidableEq, Repr

/-- Fail-closed static capture type lifting: lifts every free variable `v ∈ caps` from `env`
    and rejects unbound or `#any`-tainted captures instead of falling back to `.any`. -/
def captureEnvTypes (env : TypeEnv) : List VarId → Option (List S1Ty)
  | [] => some []
  | v :: vs =>
    match lookupVar env v with
    | none => none
    | some t =>
      if hasAny t then none
      else
        match captureEnvTypes env vs with
        | none => none
        | some rest => some (t :: rest)

/-- Predicate stating that `env` binds every variable in `vars` to a concrete `#any`-free type. -/
def EnvAnyFreeOn (env : TypeEnv) (vars : List VarId) : Prop :=
  ∀ v ∈ vars, ∃ t, lookupVar env v = some t ∧ hasAny t = false

/-- Predicate stating that a closure's capture slots are closed under static `#any`-free types
    matching the enclosing environment `env`. -/
def CapturesClosed (env : TypeEnv) (pc : PendingClosure) : Prop :=
  Forall2 (fun v t => lookupVar env v = some t ∧ hasAny t = false) pc.capNames pc.capTys

/-- Predicate stating that every capture, parameter, and return type of `pc` is `#any`-free. -/
def ClosureFullyTyped (pc : PendingClosure) : Prop :=
  hasAnyList pc.capTys = false ∧ hasAnyList pc.paramTys = false ∧ hasAny pc.retTy = false

/-- **Theorem (Capture Type Closure Soundness):**
    If `captureEnvTypes env caps = some cts`, then `cts.length = caps.length`, every captured
    type is `#any`-free, and slot `k` agrees exactly with `lookupVar env (caps[k])`. -/
theorem captureEnvTypes_sound (env : TypeEnv) (caps : List VarId) (cts : List S1Ty)
    (h : captureEnvTypes env caps = some cts) :
    cts.length = caps.length ∧
    hasAnyList cts = false ∧
    Forall2 (fun v t => lookupVar env v = some t ∧ hasAny t = false) caps cts := by
  induction caps generalizing cts with
  | nil =>
    simp [captureEnvTypes] at h
    subst h
    exact ⟨rfl, rfl, Forall2.nil⟩
  | cons v vs ih =>
    simp only [captureEnvTypes] at h
    cases hLk : lookupVar env v with
    | none => rw [hLk] at h; cases h
    | some t =>
      rw [hLk] at h
      by_cases hA : hasAny t = true
      · simp [hA] at h
      · have hAF : hasAny t = false := Bool.eq_false_iff.mpr hA
        simp only [hAF, Bool.false_eq_true, ↓reduceIte] at h
        cases hRest : captureEnvTypes env vs with
        | none => rw [hRest] at h; cases h
        | some rest =>
          rw [hRest] at h
          cases h
          obtain ⟨hLen, hFree, hRel⟩ := ih rest hRest
          exact ⟨by simp [hLen], by simp [hasAnyList, hAF, hFree], Forall2.cons ⟨hLk, hAF⟩ hRel⟩

/-- **Theorem (Capture Type Closure Completeness):**
    Whenever `env` is `#any`-free on all free variables `caps`, `captureEnvTypes env caps`
    succeeds with an `#any`-free capture type vector of matching length. -/
theorem captureEnvTypes_complete (env : TypeEnv) (caps : List VarId)
    (hEnv : EnvAnyFreeOn env caps) :
    ∃ cts, captureEnvTypes env caps = some cts ∧
      cts.length = caps.length ∧
      hasAnyList cts = false ∧
      Forall2 (fun v t => lookupVar env v = some t ∧ hasAny t = false) caps cts := by
  induction caps with
  | nil =>
    exact ⟨[], rfl, rfl, rfl, Forall2.nil⟩
  | cons v vs ih =>
    obtain ⟨t, hLk, hAF⟩ := hEnv v List.mem_cons_self
    obtain ⟨rest, hRest, hLen, hFree, hRel⟩ :=
      ih (fun u hu => hEnv u (List.mem_cons_of_mem v hu))
    refine ⟨t :: rest, ?_, by simp [hLen], by simp [hasAnyList, hAF, hFree],
      Forall2.cons ⟨hLk, hAF⟩ hRel⟩
    simp [captureEnvTypes, hLk, hAF, hRest]

/-- Builds the lifted closure body's lexical type environment from its captured variables
    and parameter types (models `emit_closure_params_box` in `lower_closure.zed`). -/
def buildClosureBodyEnv (pc : PendingClosure) : TypeEnv :=
  (pc.paramNames.zip pc.paramTys) ++ (pc.capNames.zip pc.capTys)

theorem zip_snd_anyFree {α : Type} (xs : List α) (ts : List S1Ty)
    (hFree : hasAnyList ts = false) :
    ∀ p ∈ xs.zip ts, hasAny p.2 = false := by
  induction xs generalizing ts with
  | nil => intro p hp; simp at hp
  | cons x xs ih =>
    intro p hp
    cases ts with
    | nil => simp at hp
    | cons t ts' =>
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      simp only [hasAnyList, Bool.or_eq_false_iff] at hFree
      cases hp with
      | inl hEq => subst hEq; exact hFree.1
      | inr hMem => exact ih ts' hFree.2 p hMem

theorem lookupVar_all_anyFree_of_mem (env : TypeEnv)
    (hAll : ∀ p ∈ env, hasAny p.2 = false) :
    ∀ v t, lookupVar env v = some t → hasAny t = false := by
  induction env with
  | nil => intro v t h; simp [lookupVar] at h
  | cons b rest ih =>
    cases b with
    | mk k kt =>
      intro v t hLk
      simp only [lookupVar] at hLk
      by_cases hEq : (k == v) = true
      · simp only [hEq, ↓reduceIte] at hLk
        cases hLk
        exact hAll (k, kt) List.mem_cons_self
      · have hNe : (k == v) = false := Bool.eq_false_iff.mpr hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLk
        exact ih (fun p hp => hAll p (List.mem_cons_of_mem (k, kt) hp)) v t hLk

/-- **Theorem (Transitive Nested Closure Capture Type Closure):**
    If an outer closure `outer` is fully typed (`ClosureFullyTyped outer`), then EVERY
    binding in `buildClosureBodyEnv outer` is `#any`-free. Consequently, any inner nested
    closure whose free variables `innerCaps` are bound in `buildClosureBodyEnv outer`
    lifts a completely `#any`-free capture vector `innerCapTys` with zero `#any` leakage. -/
theorem nested_closure_captures_closed (outer : PendingClosure)
    (hOuter : ClosureFullyTyped outer)
    (innerCaps : List VarId)
    (hBound : ∀ v ∈ innerCaps, (lookupVar (buildClosureBodyEnv outer) v).isSome = true) :
    ∃ innerCapTys, captureEnvTypes (buildClosureBodyEnv outer) innerCaps = some innerCapTys ∧
      hasAnyList innerCapTys = false ∧
      Forall2 (fun v t => lookupVar (buildClosureBodyEnv outer) v = some t ∧ hasAny t = false)
        innerCaps innerCapTys := by
  have hEnvAll : ∀ p ∈ buildClosureBodyEnv outer, hasAny p.2 = false := by
    intro p hp
    simp only [buildClosureBodyEnv, List.mem_append] at hp
    cases hp with
    | inl hPar => exact zip_snd_anyFree outer.paramNames outer.paramTys hOuter.2.1 p hPar
    | inr hCap => exact zip_snd_anyFree outer.capNames outer.capTys hOuter.1 p hCap
  have hEnvFree : EnvAnyFreeOn (buildClosureBodyEnv outer) innerCaps := by
    intro v hv
    have hSome := hBound v hv
    cases hLk : lookupVar (buildClosureBodyEnv outer) v with
    | none => rw [hLk] at hSome; simp at hSome
    | some t =>
      exact ⟨t, rfl, lookupVar_all_anyFree_of_mem (buildClosureBodyEnv outer) hEnvAll v t hLk⟩
  obtain ⟨cts, hCap, _, hFree, hRel⟩ := captureEnvTypes_complete (buildClosureBodyEnv outer) innerCaps hEnvFree
  exact ⟨cts, hCap, hFree, hRel⟩

/-! ### Contextual `PendingClosure` Refinement (`lower_clo_infer.zed`) -/

/-- Refines a single type slot: replaces `.any` with `exp`, preserving any already-concrete type. -/
def refineSlot (pt exp : S1Ty) : S1Ty :=
  match pt with
  | .any  => exp
  | other => other

/-- Pointwise refinement of a closure's parameter type list against expected parameter types. -/
def refineParamTys : List S1Ty → List S1Ty → List S1Ty
  | [], _ => []
  | pt :: pts, [] => pt :: pts
  | pt :: pts, exp :: exps => refineSlot pt exp :: refineParamTys pts exps

/-- Refines a single `PendingClosure` using an expected type `expTy` (models `refine_one_closure_eid`). -/
def refineOneClosure (aliases : AliasEnv) (fuel : Nat) (pc : PendingClosure) (expTy : S1Ty) :
    PendingClosure :=
  match expandAlias aliases fuel expTy with
  | .fnTy expPts expRet =>
    { pc with
      paramTys := refineParamTys pc.paramTys expPts
      retTy    := refineSlot pc.retTy expRet }
  | _ => pc

/-- Refines all queued closures in `pcs` matching `targetEid`. -/
def refinePendingQueue (aliases : AliasEnv) (fuel : Nat) (pcs : List PendingClosure)
    (targetEid : ExprId) (expTy : S1Ty) : List PendingClosure :=
  pcs.map (fun pc => if pc.eid == targetEid then refineOneClosure aliases fuel pc expTy else pc)

theorem refineSlot_refines (pt exp : S1Ty) : Refines (refineSlot pt exp) pt := by
  cases pt with
  | any => exact refines_toAny exp
  | _ => exact refines_refl _

theorem refineSlot_idempotent (pt exp : S1Ty) :
    refineSlot (refineSlot pt exp) exp = refineSlot pt exp := by
  cases pt with
  | any =>
    cases exp <;> rfl
  | _ => rfl

theorem refineSlot_anyFree (pt exp : S1Ty)
    (hExp : hasAny exp = false) (hPt : pt = .any ∨ hasAny pt = false) :
    hasAny (refineSlot pt exp) = false := by
  cases hPt with
  | inl hA => subst hA; exact hExp
  | inr hF =>
    cases pt with
    | any => simp [hasAny] at hF
    | _ => exact hF

theorem refineParamTys_length (pts exps : List S1Ty) :
    (refineParamTys pts exps).length = pts.length := by
  induction pts generalizing exps with
  | nil => rfl
  | cons p ps ih =>
    cases exps with
    | nil => rfl
    | cons e es => simp [refineParamTys, ih es]

theorem refineParamTys_refines (pts exps : List S1Ty) :
    Forall2 Refines (refineParamTys pts exps) pts := by
  induction pts generalizing exps with
  | nil => exact Forall2.nil
  | cons p ps ih =>
    cases exps with
    | nil =>
      simp only [refineParamTys]
      have hRefl : ∀ ls, Forall2 Refines ls ls := by
        intro ls; induction ls with
        | nil => exact Forall2.nil
        | cons x xs ihx => exact Forall2.cons (refines_refl x) ihx
      exact hRefl (p :: ps)
    | cons e es =>
      exact Forall2.cons (refineSlot_refines p e) (ih es)

theorem refineParamTys_idempotent (pts exps : List S1Ty) :
    refineParamTys (refineParamTys pts exps) exps = refineParamTys pts exps := by
  induction pts generalizing exps with
  | nil => rfl
  | cons p ps ih =>
    cases exps with
    | nil => rfl
    | cons e es =>
      simp [refineParamTys, refineSlot_idempotent, ih es]

theorem refineParamTys_anyFree (pts exps : List S1Ty)
    (hLen : pts.length = exps.length)
    (hExps : hasAnyList exps = false)
    (hPts : ∀ p ∈ pts, p = .any ∨ hasAny p = false) :
    hasAnyList (refineParamTys pts exps) = false := by
  induction pts generalizing exps with
  | nil => rfl
  | cons p ps ih =>
    cases exps with
    | nil => simp at hLen
    | cons e es =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
      simp only [hasAnyList, Bool.or_eq_false_iff] at hExps
      simp only [refineParamTys, hasAnyList, Bool.or_eq_false_iff]
      exact ⟨refineSlot_anyFree p e hExps.1 (hPts p List.mem_cons_self),
        ih es hLen hExps.2 (fun q hq => hPts q (List.mem_cons_of_mem p hq))⟩

/-- **Theorem (Closure Refinement Preserves Captures & Monotonically Refines Types):** -/
theorem refineOneClosure_monotone (aliases : AliasEnv) (fuel : Nat)
    (pc : PendingClosure) (expTy : S1Ty) :
    let pc' := refineOneClosure aliases fuel pc expTy
    pc'.capNames = pc.capNames ∧
    pc'.capTys = pc.capTys ∧
    pc'.paramTys.length = pc.paramTys.length ∧
    Forall2 Refines pc'.paramTys pc.paramTys ∧
    Refines pc'.retTy pc.retTy := by
  unfold refineOneClosure
  cases hExp : expandAlias aliases fuel expTy with
  | fnTy expPts expRet =>
    exact ⟨rfl, rfl, refineParamTys_length pc.paramTys expPts,
      refineParamTys_refines pc.paramTys expPts, refineSlot_refines pc.retTy expRet⟩
  | _ =>
    have hRefl : ∀ ls, Forall2 Refines ls ls := by
      intro ls; induction ls with
      | nil => exact Forall2.nil
      | cons x xs ihx => exact Forall2.cons (refines_refl x) ihx
    exact ⟨rfl, rfl, rfl, hRefl pc.paramTys, refines_refl pc.retTy⟩

/-- **Theorem (Idempotence of `refineOneClosure`):** -/
theorem refineOneClosure_idempotent (aliases : AliasEnv) (fuel : Nat)
    (pc : PendingClosure) (expTy : S1Ty) :
    refineOneClosure aliases fuel (refineOneClosure aliases fuel pc expTy) expTy =
      refineOneClosure aliases fuel pc expTy := by
  unfold refineOneClosure
  cases hExp : expandAlias aliases fuel expTy with
  | fnTy expPts expRet =>
    simp [refineParamTys_idempotent, refineSlot_idempotent]
  | _ => rfl

/-- **Theorem (Complete `#any` Elimination on `PendingClosure` Under Concrete Expected Signature):**
    If `pc` has `#any`-free captures, each parameter/return slot is either unannotated (`.any`)
    or already `#any`-free, and `expTy` expands to a concrete `#any`-free `#fn(expPts, expRet)`
    matching `pc`'s arity, then `refineOneClosure` produces a completely `#any`-free
    `ClosureFullyTyped` closure. -/
theorem refineOneClosure_eliminates_any (aliases : AliasEnv) (fuel : Nat)
    (pc : PendingClosure) (expTy : S1Ty) (expPts : List S1Ty) (expRet : S1Ty)
    (hCaps : hasAnyList pc.capTys = false)
    (hPts : ∀ p ∈ pc.paramTys, p = .any ∨ hasAny p = false)
    (hRet : pc.retTy = .any ∨ hasAny pc.retTy = false)
    (hExp : expandAlias aliases fuel expTy = .fnTy expPts expRet)
    (hArity : pc.paramTys.length = expPts.length)
    (hExpFree : hasAny (.fnTy expPts expRet) = false) :
    ClosureFullyTyped (refineOneClosure aliases fuel pc expTy) := by
  unfold refineOneClosure
  rw [hExp]
  simp only [hasAny, Bool.or_eq_false_iff] at hExpFree
  exact ⟨hCaps,
    refineParamTys_anyFree pc.paramTys expPts hArity hExpFree.1 hPts,
    refineSlot_anyFree pc.retTy expRet hExpFree.2 hRet⟩

/-! ### Built-In Collection HOF Closure Refinement (`refine_arr_method_closures`) -/

/-- Built-in `[T]` array higher-order method categories in `lower_clo_infer.zed`. -/
inductive ArrHofKind where
  | hofUnary   -- `map`, `where`, `filter`, `flatMap`, `whereMap`, `sortBy`, `any`, `all`, `find`, ...
  | hofReduce  -- `reduce`, 1-arg `scan`
  | hofFoldl   -- `foldl`, 2-arg `scan`
  | hofFoldr   -- `foldr`
  deriving DecidableEq, Repr

/-- Expected parameter types synthesized for an array HOF closure argument. -/
def hofExpectedParamTys (kind : ArrHofKind) (elemTy initTy : S1Ty) : List S1Ty :=
  match kind with
  | .hofUnary  => [elemTy]
  | .hofReduce => [elemTy, elemTy]
  | .hofFoldl  => [initTy, elemTy]
  | .hofFoldr  => [elemTy, initTy]

/-- Refines a queued closure passed to a built-in array HOF method. -/
def refineArrHofClosure (aliases : AliasEnv) (fuel : Nat) (kind : ArrHofKind)
    (elemTy initTy : S1Ty) (pc : PendingClosure) : PendingClosure :=
  refineOneClosure aliases fuel pc (.fnTy (hofExpectedParamTys kind elemTy initTy) .any)

/-- **Theorem (Array HOF Parameter Refinement Eliminates `#any`):**
    For any array HOF (`map`/`filter`/`reduce`/`foldl`/`foldr`) on an `#any`-free element type
    `elemTy` (and `#any`-free accumulator `initTy`), refining an unannotated closure of matching
    arity eliminates all `#any` parameter slots. -/
theorem refineArrHofClosure_params_anyFree (aliases : AliasEnv) (fuel : Nat)
    (kind : ArrHofKind) (elemTy initTy : S1Ty) (pc : PendingClosure)
    (hElem : hasAny elemTy = false) (hInit : hasAny initTy = false)
    (hArity : pc.paramTys.length = (hofExpectedParamTys kind elemTy initTy).length)
    (hPts : ∀ p ∈ pc.paramTys, p = .any ∨ hasAny p = false) :
    hasAnyList (refineArrHofClosure aliases fuel kind elemTy initTy pc).paramTys = false := by
  unfold refineArrHofClosure refineOneClosure
  rw [expandAlias_non_alias aliases fuel (.fnTy (hofExpectedParamTys kind elemTy initTy) .any) rfl]
  have hHofFree : hasAnyList (hofExpectedParamTys kind elemTy initTy) = false := by
    cases kind <;> simp [hofExpectedParamTys, hasAnyList, hElem, hInit]
  exact refineParamTys_anyFree pc.paramTys (hofExpectedParamTys kind elemTy initTy) hArity hHofFree hPts

/-! ============================================================================
    Part 4: Runtime Value & Representation ABI (`RepKind`), Perceus RC Bitmask
            Exactness, Capture Unbox Soundness & `#any` Erasure Elimination
    ============================================================================ -/

/-- Low-ZIR / x64_full representation class modeling `REP_TAG` in `zed/backend/x64_full/pipeline.zed`
    and `s1_type_word_is_rc` in `zed/selfhost/stage1_driver/rc_meta.zed`. -/
inductive RepKind where
  | repScalar64  -- unboxed 64-bit integer / bool / unit / atom tag / 1-field scalar struct
  | repF64       -- unboxed IEEE-754 f64 in XMM/Word
  | repRcObj     -- Perceus RC-managed heap object (struct, array, map, str, atomVal, record, union)
  | repRcClosure -- Perceus RC-managed closure pair `(code_ptr, env_ptr)` (`REP_TAG[#rc_closure] = 7`)
  | repTaggedAny -- `#any` dynamic boxed/erased fallback representation (eliminated by v19a!)
  deriving DecidableEq, Repr

/-- Maps a static `S1Ty` to its compiled representation class.
    Crucially, `.any` is the SOLE type that falls back to `.repTaggedAny`. -/
def tyRepKind (senv : StructEnv) : S1Ty → RepKind
  | .any => .repTaggedAny
  | .int => .repScalar64
  | .f64 => .repF64
  | .bool => .repScalar64
  | .unit => .repScalar64
  | .atomTy _ => .repScalar64
  | .str => .repRcObj
  | .structTy sn =>
    match lookupStruct senv sn with
    | some sl => if sl.isScalar1Field then .repScalar64 else .repRcObj
    | none    => .repRcObj
  | .arrayTy _ => .repRcObj
  | .mapTy _ _ => .repRcObj
  | .atomValTy _ _ => .repRcObj
  | .fnTy _ _ => .repRcClosure
  | .recordTy _ => .repRcObj
  | .unionTy _ => .repRcObj
  | .aliasTy _ => .repRcObj

/-- Whether a `RepKind` requires Perceus RC tracking (`dup` / `drop`). -/
def RepKind.isRc : RepKind → Bool
  | .repScalar64  => false
  | .repF64       => false
  | .repRcObj     => true
  | .repRcClosure => true
  | .repTaggedAny => true

/-- Whether a static `S1Ty` is Perceus RC-managed (`s1_type_word_is_rc`). -/
def tyIsRc (senv : StructEnv) (ty : S1Ty) : Bool :=
  (tyRepKind senv ty).isRc

/-- Perceus RC bitmask emitted for a closure's capture environment (`s1_types_rc_flags`). -/
def closureRcMask (senv : StructEnv) (capTys : List S1Ty) : List Bool :=
  capTys.map (tyIsRc senv)

/-- **Theorem (Exact Characterization of `#any` Erasure Fallback):**
    `tyRepKind senv ty = .repTaggedAny` if and only if `ty = .any`. -/
theorem tyRepKind_eq_taggedAny_iff (senv : StructEnv) (ty : S1Ty) :
    tyRepKind senv ty = .repTaggedAny ↔ ty = .any := by
  constructor
  · intro h
    cases ty with
    | any => rfl
    | structTy sn =>
      simp only [tyRepKind] at h
      cases hLk : lookupStruct senv sn with
      | none => rw [hLk] at h; cases h
      | some sl =>
        rw [hLk] at h
        cases hSc : sl.isScalar1Field <;> simp [hSc] at h
    | _ => simp [tyRepKind] at h
  · intro h; subst h; rfl

/-- **Theorem (Elimination of `#any` Erasure Fallback for All `#any`-Free Types):**
    Every `#any`-free type is compiled to a concrete static representation (`repScalar64`,
    `repF64`, `repRcObj`, or `repRcClosure`) and NEVER falls back to `.repTaggedAny`. -/
theorem tyRepKind_ne_taggedAny_of_anyFree (senv : StructEnv) (ty : S1Ty)
    (hFree : hasAny ty = false) :
    tyRepKind senv ty ≠ .repTaggedAny := by
  intro hEq
  have hAny := (tyRepKind_eq_taggedAny_iff senv ty).mp hEq
  exact ne_any_of_anyFree hFree hAny

/-- Runtime value domain modeling Stage-1 lowered/runtime values. -/
inductive RtVal where
  | vInt     (n : Int)
  | vF64     (bits : Nat)
  | vBool    (b : Bool)
  | vStr     (sid : Nat)
  | vUnit
  | vAtom    (tag : AtomTag)
  | vStruct  (sn : TyName) (fields : List (FieldName × RtVal))
  | vArray   (elems : List RtVal)
  | vMap     (entries : List (RtVal × RtVal))
  | vAtomVal (tag : AtomTag) (payload : RtVal)
  | vClosure (cid : ClosureId) (envVals : List RtVal)
  | vRecord  (fields : List (FieldName × RtVal))
  deriving Repr

/-- Whether a runtime value is an RC-managed heap pointer at runtime. -/
def RtVal.isRcHeap (senv : StructEnv) : RtVal → Bool
  | .vInt _       => false
  | .vF64 _       => false
  | .vBool _      => false
  | .vUnit        => false
  | .vAtom _      => false
  | .vStr _       => true
  | .vStruct sn _ =>
    match lookupStruct senv sn with
    | some sl => !sl.isScalar1Field
    | none    => true
  | .vArray _     => true
  | .vMap _       => true
  | .vAtomVal _ _ => true
  | .vClosure _ _ => true
  | .vRecord _    => true

/-- Runtime typing judgment `ValHasTy senv v ty` linking runtime values to static `S1Ty`. -/
inductive ValHasTy (senv : StructEnv) : RtVal → S1Ty → Prop where
  | anyVal (v : RtVal) : ValHasTy senv v .any
  | intVal (n : Int) : ValHasTy senv (.vInt n) .int
  | f64Val (b : Nat) : ValHasTy senv (.vF64 b) .f64
  | boolVal (b : Bool) : ValHasTy senv (.vBool b) .bool
  | strVal (s : Nat) : ValHasTy senv (.vStr s) .str
  | unitVal : ValHasTy senv .vUnit .unit
  | atomVal (tag : AtomTag) : ValHasTy senv (.vAtom tag) (.atomTy tag)
  | structVal (sn : TyName) (sl : StructLayout) (fvals : List (FieldName × RtVal))
      (hLk : lookupStruct senv sn = some sl)
      (hLen : fvals.length = sl.fields.length)
      (hNames : ∀ (k : Nat) (fv : FieldName × RtVal) (ft : FieldName × S1Ty), fvals[k]? = some fv → sl.fields[k]? = some ft → fv.1 = ft.1)
      (hTys : ∀ (k : Nat) (fv : FieldName × RtVal) (ft : FieldName × S1Ty), fvals[k]? = some fv → sl.fields[k]? = some ft → ValHasTy senv fv.2 ft.2) :
      ValHasTy senv (.vStruct sn fvals) (.structTy sn)
  | arrayVal (et : S1Ty) (elems : List RtVal)
      (hElems : ∀ v ∈ elems, ValHasTy senv v et) :
      ValHasTy senv (.vArray elems) (.arrayTy et)
  | mapVal (kt vt : S1Ty) (entries : List (RtVal × RtVal))
      (hKeys : ∀ e ∈ entries, ValHasTy senv e.1 kt)
      (hVals : ∀ e ∈ entries, ValHasTy senv e.2 vt) :
      ValHasTy senv (.vMap entries) (.mapTy kt vt)
  | atomPayloadVal (tag : AtomTag) (pt : S1Ty) (pv : RtVal)
      (hPay : ValHasTy senv pv pt) :
      ValHasTy senv (.vAtomVal tag pv) (.atomValTy tag pt)
  | closureVal (cid : ClosureId) (pts : List S1Ty) (rt : S1Ty) (envVals : List RtVal) :
      ValHasTy senv (.vClosure cid envVals) (.fnTy pts rt)
  | recordVal (ftys : List (FieldName × S1Ty)) (fvals : List (FieldName × RtVal))
      (hLen : fvals.length = ftys.length)
      (hNames : ∀ (k : Nat) (fv : FieldName × RtVal) (ft : FieldName × S1Ty), fvals[k]? = some fv → ftys[k]? = some ft → fv.1 = ft.1)
      (hTys : ∀ (k : Nat) (fv : FieldName × RtVal) (ft : FieldName × S1Ty), fvals[k]? = some fv → ftys[k]? = some ft → ValHasTy senv fv.2 ft.2) :
      ValHasTy senv (.vRecord fvals) (.recordTy ftys)

/-- **Theorem (Single-Value Perceus RC Classification Exactness):**
    For any non-`#any`, non-union, non-alias concrete type `ty` and value `v` with
    `ValHasTy senv v ty`, the static RC flag `tyIsRc senv ty` matches the exact runtime
    heap-pointer status `v.isRcHeap senv`. -/
theorem tyIsRc_eq_val_isRcHeap (senv : StructEnv) (v : RtVal) (ty : S1Ty)
    (hTy : ValHasTy senv v ty) (hNeAny : ty ≠ .any) :
    tyIsRc senv ty = v.isRcHeap senv := by
  cases hTy with
  | anyVal _ => exact absurd rfl hNeAny
  | intVal _ => rfl
  | f64Val _ => rfl
  | boolVal _ => rfl
  | strVal _ => rfl
  | unitVal => rfl
  | atomVal _ => rfl
  | structVal sn sl _ hLk _ _ _ =>
    simp only [tyIsRc, tyRepKind, RtVal.isRcHeap, hLk]
    cases sl.isScalar1Field <;> rfl
  | arrayVal _ _ _ => rfl
  | mapVal _ _ _ _ _ => rfl
  | atomPayloadVal _ _ _ _ => rfl
  | closureVal _ _ _ _ => rfl
  | recordVal _ _ _ _ _ => rfl

/-- **Theorem (Perceus Closure RC Bitmask Exactness):**
    When a closure's capture environment values `envVals` are well-typed against an `#any`-free
    capture type vector `capTys`, the emitted Perceus RC bitmask `closureRcMask senv capTys`
    equals the exact runtime RC heap-pointer vector `envVals.map (RtVal.isRcHeap senv)` —
    guaranteeing zero memory leaks and zero spurious `drop`s on scalar captures. -/
theorem closureRcMask_exact (senv : StructEnv) (envVals : List RtVal) (capTys : List S1Ty)
    (hTyped : Forall2 (ValHasTy senv) envVals capTys)
    (hFree : hasAnyList capTys = false) :
    closureRcMask senv capTys = envVals.map (RtVal.isRcHeap senv) := by
  induction hTyped with
  | nil => rfl
  | @cons v t vs ts hVt hRest ih =>
    simp only [hasAnyList, Bool.or_eq_false_iff] at hFree
    simp only [closureRcMask, List.map_cons]
    have hNe : t ≠ .any := ne_any_of_anyFree hFree.1
    rw [tyIsRc_eq_val_isRcHeap senv v t hVt hNe]
    congr 1
    exact ih hFree.2

/-- **Theorem (Unboxed Static Capture Slot Load Soundness):**
    Loading capture slot `k` from a well-typed `#any`-free closure environment always succeeds,
    yields a value of the exact static capture type `cty`, and never invokes `#any` erasure. -/
theorem unboxedCaptureLoad_sound (senv : StructEnv) (envVals : List RtVal) (capTys : List S1Ty)
    (hTyped : Forall2 (ValHasTy senv) envVals capTys)
    (hFree : hasAnyList capTys = false)
    (k : Nat) (cty : S1Ty) (hCap : capTys[k]? = some cty) :
    ∃ v, envVals[k]? = some v ∧ ValHasTy senv v cty ∧
      hasAny cty = false ∧ tyRepKind senv cty ≠ .repTaggedAny := by
  induction hTyped generalizing k with
  | nil => simp at hCap
  | @cons v t vs ts hVt hRest ih =>
    simp only [hasAnyList, Bool.or_eq_false_iff] at hFree
    cases k with
    | zero =>
      simp at hCap
      subst hCap
      exact ⟨v, rfl, hVt, hFree.1, tyRepKind_ne_taggedAny_of_anyFree senv t hFree.1⟩
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hCap ⊢
      exact ih hFree.2 k' hCap

/-- Helper lemma linking `findFieldPosAux` to exact `List.getElem?` offset indexing. -/
theorem findFieldPosAux_getElem? (fnm : FieldName) (fs : List (FieldName × S1Ty))
    (base pos : Nat) (fty : S1Ty)
    (h : findFieldPosAux fnm base fs = some (pos, fty)) :
    base ≤ pos ∧ fs[pos - base]? = some (fnm, fty) := by
  induction fs generalizing base with
  | nil => simp [findFieldPosAux] at h
  | cons hd tl ih =>
    cases hd with
    | mk k ty =>
      simp only [findFieldPosAux] at h
      by_cases hEq : (k == fnm) = true
      · simp only [hEq, ↓reduceIte] at h
        cases h
        have hK : k = fnm := beq_iff_eq.mp hEq
        subst hK
        exact ⟨Nat.le_refl _, by simp⟩
      · have hNe : (k == fnm) = false := Bool.eq_false_iff.mpr hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hLe, hGet⟩ := ih (base + 1) h
        have hSub : pos - base = (pos - (base + 1)) + 1 := by omega
        refine ⟨by omega, ?_⟩
        rw [hSub]
        simpa using hGet

theorem forall2_getElem? {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (hRel : Forall2 R as bs) (k : Nat) (b : β) (hB : bs[k]? = some b) :
    ∃ a, as[k]? = some a ∧ R a b := by
  induction hRel generalizing k with
  | nil => simp at hB
  | @cons a0 b0 as0 bs0 h0 hR ih =>
    cases k with
    | zero =>
      simp at hB; subst hB
      exact ⟨a0, rfl, h0⟩
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hB ⊢
      exact ih k' hB

/-- **Theorem (Static Offset Load Soundness for `lookupUniqueAnyField`):**
    If `lookupUniqueAnyField reserved senv fnm = some (pos, fty)`, then for ANY runtime
    struct value `.vStruct sn fvals` typed against a struct `sl ∈ senv` defining `fnm`,
    loading the field directly at static word offset `pos` succeeds, returns the exact field
    `fnm`, and produces a runtime value of type `fty` with zero dynamic field-name lookup. -/
theorem uniqueFieldLoad_sound (reserved : List FieldName) (senv : StructEnv)
    (fnm : FieldName) (pos : Nat) (fty : S1Ty)
    (hUniq : lookupUniqueAnyField reserved senv fnm = some (pos, fty))
    (sl : StructLayout) (fvals : List (FieldName × RtVal))
    (hMem : sl ∈ senv)
    (hVal : Forall2 (fun fv ft => fv.1 = ft.1 ∧ ValHasTy senv fv.2 ft.2) fvals sl.fields)
    (p0 : Nat) (t0 : S1Ty) (hHasField : findFieldPos sl fnm = some (p0, t0)) :
    sl.isScalar1Field = false ∧
    ∃ fv, fvals[pos]? = some (fnm, fv) ∧ ValHasTy senv fv fty := by
  have ⟨_, _, hAll⟩ := lookupUniqueAnyField_sound reserved senv fnm pos fty hUniq
  have ⟨hNonScalar, hPosEq, hTyEq⟩ := hAll sl hMem p0 t0 hHasField
  subst hPosEq; subst hTyEq
  have ⟨_, hFieldAt⟩ := findFieldPosAux_getElem? fnm sl.fields 0 p0 t0 hHasField
  simp only [Nat.sub_zero] at hFieldAt
  obtain ⟨⟨fnActual, fv⟩, hFvAt, hNameEq, hFvTy⟩ := forall2_getElem? hVal p0 (fnm, t0) hFieldAt
  dsimp only at hNameEq hFvTy
  subst hNameEq
  exact ⟨hNonScalar, fv, hFvAt, hFvTy⟩

/-! ============================================================================
    Part 5: Fail-Closed `--forbid-any-erasure` & `@cryptosafe` Audit Soundness
            (`zed/selfhost/stage1_driver/check_any_audit.zed`)
    ============================================================================ -/

/-- Expression site category audited for `#any` erasure or un-scalarized `#record`. -/
inductive AuditSiteKind where
  | siteLambda
  | siteRecord
  | siteAtomVal
  deriving DecidableEq, Repr

/-- Machine-checkable root-cause tag matching `AnyLeakReason` in `check_any_audit.zed`. -/
inductive AnyLeakReason where
  | lambdaAnyDespiteExpected
  | lambdaUntypedAny
  | recordAnyDespiteExpected
  | recordUntypedAny
  | atomPayloadAnyDespiteExpected
  | atomPayloadUntypedAny
  | atomPayloadUnscalarizedRecord
  | cryptosafeAnyForbidden
  deriving DecidableEq, Repr

/-- Audited expression site modeling `AuditExprSite` in `check_any_audit.zed`. -/
structure AuditSite where
  siteId       : Nat
  kind         : AuditSiteKind
  expectedTy   : S1Ty
  actualTy     : S1Ty
  lamArity     : Nat
  atomTag      : AtomTag
  recFields    : List FieldName
  inCryptosafe : Bool
  deriving DecidableEq, Repr

/-- Fail-closed audit finding modeling `AnyLeakSite` in `check_any_audit.zed`. -/
structure AnyLeakFinding where
  siteId       : Nat
  kind         : AuditSiteKind
  reason       : AnyLeakReason
  expectedTy   : S1Ty
  actualTy     : S1Ty
  suggestedTy  : S1Ty
  inCryptosafe : Bool
  deriving DecidableEq, Repr

/-- Fail-closed audit verdict modeling `AnyAuditVerdict`. -/
inductive AuditVerdict where
  | clean
  | findings (fs : List AnyLeakFinding)
  deriving DecidableEq, Repr

/-- Checks whether `ty` is an `#atomVal(_, #record(_))` whose payload remained RC-boxed. -/
def isAtomRecordPayload (aliases : AliasEnv) (fuel : Nat) (ty : S1Ty) : Bool :=
  match expandAlias aliases fuel ty with
  | .atomValTy _ pt =>
    match expandAlias aliases fuel pt with
    | .recordTy _ => true
    | _           => false
  | _ => false

/-- Audits a single expression site (`audit_single_site` in `check_any_audit.zed`). -/
def auditSingleSite (senv : StructEnv) (aliases : AliasEnv) (fuel unwrapSteps : Nat)
    (site : AuditSite) : Option AnyLeakFinding :=
  let hasA := hasAnyEnv aliases fuel site.actualTy
  let expConcrete := !(hasAnyEnv aliases fuel site.expectedTy)
  match site.kind with
  | .siteLambda =>
    if !hasA then none
    else
      let sugg := propagateExpectedLambdaTy aliases fuel unwrapSteps site.expectedTy site.lamArity
      let reason :=
        if site.inCryptosafe then .cryptosafeAnyForbidden
        else if expConcrete || !(hasAnyEnv aliases fuel sugg) then .lambdaAnyDespiteExpected
        else .lambdaUntypedAny
      some { siteId := site.siteId, kind := site.kind, reason := reason,
             expectedTy := site.expectedTy, actualTy := site.actualTy,
             suggestedTy := sugg, inCryptosafe := site.inCryptosafe }
  | .siteRecord =>
    if !hasA then none
    else
      let sugg := resolveRecordToStruct senv aliases fuel site.recFields site.expectedTy
      let reason :=
        if site.inCryptosafe then .cryptosafeAnyForbidden
        else if expConcrete || !(hasAnyEnv aliases fuel sugg) then .recordAnyDespiteExpected
        else .recordUntypedAny
      some { siteId := site.siteId, kind := site.kind, reason := reason,
             expectedTy := site.expectedTy, actualTy := site.actualTy,
             suggestedTy := sugg, inCryptosafe := site.inCryptosafe }
  | .siteAtomVal =>
    let sugg := resolveAtomPayloadToStruct senv aliases fuel site.atomTag site.recFields site.expectedTy
    let suggConcrete := !(hasAnyEnv aliases fuel sugg)
    let unscalarRec := isAtomRecordPayload aliases fuel site.actualTy && suggConcrete
    if !hasA && !unscalarRec then none
    else
      let reason :=
        if site.inCryptosafe && hasA then .cryptosafeAnyForbidden
        else if unscalarRec then .atomPayloadUnscalarizedRecord
        else if expConcrete || suggConcrete then .atomPayloadAnyDespiteExpected
        else .atomPayloadUntypedAny
      some { siteId := site.siteId, kind := site.kind, reason := reason,
             expectedTy := site.expectedTy, actualTy := site.actualTy,
             suggestedTy := sugg, inCryptosafe := site.inCryptosafe }

/-- Runs the fail-closed static `#any` audit across all expression sites. -/
def auditNoUntrackedAny (senv : StructEnv) (aliases : AliasEnv) (fuel unwrapSteps : Nat)
    (sites : List AuditSite) : AuditVerdict :=
  let fs := sites.filterMap (auditSingleSite senv aliases fuel unwrapSteps)
  if fs.isEmpty then .clean else .findings fs

/-- Enforces `--forbid-any-erasure` fail-closed while unconditionally auditing `@cryptosafe`
    sites even when `forbidAny = false` (`audit_forbid_any_erasure`). -/
def auditForbidAnyErasure (senv : StructEnv) (aliases : AliasEnv) (fuel unwrapSteps : Nat)
    (sites : List AuditSite) (forbidAny : Bool) : AuditVerdict :=
  if forbidAny then auditNoUntrackedAny senv aliases fuel unwrapSteps sites
  else auditNoUntrackedAny senv aliases fuel unwrapSteps (sites.filter (fun s => s.inCryptosafe))

theorem auditSingleSite_none_implies_anyFree (senv : StructEnv) (aliases : AliasEnv)
    (fuel unwrapSteps : Nat) (site : AuditSite)
    (h : auditSingleSite senv aliases fuel unwrapSteps site = none) :
    hasAnyEnv aliases fuel site.actualTy = false := by
  unfold auditSingleSite at h
  cases hKind : site.kind with
  | siteLambda =>
    rw [hKind] at h
    cases hA : hasAnyEnv aliases fuel site.actualTy with
    | false => rfl
    | true => simp [hA] at h
  | siteRecord =>
    rw [hKind] at h
    cases hA : hasAnyEnv aliases fuel site.actualTy with
    | false => rfl
    | true => simp [hA] at h
  | siteAtomVal =>
    rw [hKind] at h
    cases hA : hasAnyEnv aliases fuel site.actualTy with
    | false => rfl
    | true => simp [hA] at h

theorem filterMap_isEmpty_iff {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).isEmpty = true ↔ ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.mem_cons]
    cases hFx : f x with
    | none =>
      simp only [ih]
      constructor
      · intro hAll y hy
        cases hy with
        | inl hEq => subst hEq; exact hFx
        | inr hMem => exact hAll y hMem
      · intro hAll y hy
        exact hAll y (Or.inr hy)
    | some b =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, false_iff]
      intro hAll
      have hNone := hAll x (Or.inl rfl)
      rw [hFx] at hNone
      cases hNone

/-- **Theorem (Fail-Closed Completeness of `auditNoUntrackedAny`):**
    `auditNoUntrackedAny` returns `.clean` if and only if EVERY site in `sites` passes
    `auditSingleSite` cleanly. -/
theorem auditNoUntrackedAny_clean_iff (senv : StructEnv) (aliases : AliasEnv)
    (fuel unwrapSteps : Nat) (sites : List AuditSite) :
    auditNoUntrackedAny senv aliases fuel unwrapSteps sites = .clean ↔
    ∀ s ∈ sites, auditSingleSite senv aliases fuel unwrapSteps s = none := by
  unfold auditNoUntrackedAny
  constructor
  · intro hClean
    by_cases hEmp : (sites.filterMap (auditSingleSite senv aliases fuel unwrapSteps)).isEmpty = true
    · exact (filterMap_isEmpty_iff _ sites).mp hEmp
    · have hEmpF : (sites.filterMap (auditSingleSite senv aliases fuel unwrapSteps)).isEmpty = false :=
        Bool.eq_false_iff.mpr hEmp
      simp [hEmpF] at hClean
  · intro hAll
    have hEmp := (filterMap_isEmpty_iff (auditSingleSite senv aliases fuel unwrapSteps) sites).mpr hAll
    simp [hEmp]

/-- **Theorem (Clean Audit Implies Zero `#any` Erasure Fallback Across All Sites):** -/
theorem auditNoUntrackedAny_clean_eliminates_any_fallback (senv : StructEnv)
    (fuel unwrapSteps : Nat) (sites : List AuditSite)
    (hClean : auditNoUntrackedAny senv [] fuel unwrapSteps sites = .clean) :
    ∀ s ∈ sites, hasAny s.actualTy = false ∧ tyRepKind senv s.actualTy ≠ .repTaggedAny := by
  intro s hs
  have hNone := (auditNoUntrackedAny_clean_iff senv [] fuel unwrapSteps sites).mp hClean s hs
  have hEnvFree := auditSingleSite_none_implies_anyFree senv [] fuel unwrapSteps s hNone
  rw [hasAnyEnv_empty_eq_hasAny] at hEnvFree
  exact ⟨hEnvFree, tyRepKind_ne_taggedAny_of_anyFree senv s.actualTy hEnvFree⟩

/-- **Theorem (`@cryptosafe` Unconditional `#any`-Freeness Invariant):**
    Even when `--forbid-any-erasure` is disabled (`forbidAny = false`), a `.clean` verdict
    from `auditForbidAnyErasure` STILL guarantees every `@cryptosafe` site is `#any`-free. -/
theorem auditForbidAnyErasure_cryptosafe_invariant (senv : StructEnv) (aliases : AliasEnv)
    (fuel unwrapSteps : Nat) (sites : List AuditSite) (forbidAny : Bool)
    (hClean : auditForbidAnyErasure senv aliases fuel unwrapSteps sites forbidAny = .clean) :
    ∀ s ∈ sites, s.inCryptosafe = true → hasAnyEnv aliases fuel s.actualTy = false := by
  intro s hs hCrypto
  unfold auditForbidAnyErasure at hClean
  cases forbidAny with
  | true =>
    simp only [↓reduceIte] at hClean
    have hNone := (auditNoUntrackedAny_clean_iff senv aliases fuel unwrapSteps sites).mp hClean s hs
    exact auditSingleSite_none_implies_anyFree senv aliases fuel unwrapSteps s hNone
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hClean
    have hInFilt : s ∈ sites.filter (fun x => x.inCryptosafe) :=
      List.mem_filter.mpr ⟨hs, hCrypto⟩
    have hNone := (auditNoUntrackedAny_clean_iff senv aliases fuel unwrapSteps _).mp hClean s hInFilt
    exact auditSingleSite_none_implies_anyFree senv aliases fuel unwrapSteps s hNone

/-- **Theorem (Audit Suggested Recovery Soundness):**
    Whenever `auditSingleSite` emits a finding with a non-`#any` `suggestedTy`, that
    suggested type is guaranteed `#any`-free (for `aliases = []`). -/
theorem auditSingleSite_suggested_anyFree (senv : StructEnv) (fuel unwrapSteps : Nat)
    (site : AuditSite) (finding : AnyLeakFinding)
    (hFind : auditSingleSite senv [] fuel unwrapSteps site = some finding)
    (hNe : finding.suggestedTy ≠ .any) :
    hasAny finding.suggestedTy = false := by
  unfold auditSingleSite at hFind
  cases hKind : site.kind with
  | siteLambda =>
    rw [hKind] at hFind
    by_cases hA : (!hasAnyEnv [] fuel site.actualTy) = true
    · simp [hA] at hFind
    · have hAF : (!hasAnyEnv [] fuel site.actualTy) = false := Bool.eq_false_iff.mpr hA
      simp only [hAF, Bool.false_eq_true, ↓reduceIte] at hFind
      cases hFind
      dsimp only at hNe ⊢
      obtain ⟨pts, rt, hEq, _, hClean, _⟩ :=
        propagateExpectedLambdaTy_sound [] fuel unwrapSteps site.lamArity site.expectedTy _ rfl hNe
      rw [hEq]
      rwa [hasAnyEnv_empty_eq_hasAny] at hClean
  | siteRecord =>
    rw [hKind] at hFind
    by_cases hA : (!hasAnyEnv [] fuel site.actualTy) = true
    · simp [hA] at hFind
    · have hAF : (!hasAnyEnv [] fuel site.actualTy) = false := Bool.eq_false_iff.mpr hA
      simp only [hAF, Bool.false_eq_true, ↓reduceIte] at hFind
      cases hFind
      dsimp only at hNe ⊢
      obtain ⟨_, _, _, hFree, _⟩ :=
        resolveRecordToStruct_sound senv [] fuel site.recFields site.expectedTy _ rfl hNe
      exact hFree
  | siteAtomVal =>
    rw [hKind] at hFind
    dsimp only at hFind
    split at hFind
    · cases hFind
    · cases hFind
      dsimp only at hNe ⊢
      obtain ⟨_, _, _, hFree⟩ :=
        resolveAtomPayloadToStruct_sound senv [] fuel site.atomTag site.recFields site.expectedTy _ rfl hNe
      exact hFree


/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexample Theorems
            (Proving Strict Necessity of Every Uniqueness, Layout & Audit Guard)
    ============================================================================ -/

/-- **Negative Control 1 (Ambiguous Union `#fn` Fails Closed):**
    An expected union containing two distinct 1-arg `#any`-free function types
    (`int -> int | str -> int`) MUST fail closed to `.any` rather than arbitrarily picking one. -/
theorem neg_ctrl_1_ambiguous_union_fn_fails_closed :
    let ambigUnion := S1Ty.unionTy [.fnTy [.int] .int, .fnTy [.str] .int]
    propagateExpectedLambdaTy [] 4 4 ambigUnion 1 = .any := by
  simp [propagateExpectedLambdaTy, unwrapLambdaContainer, unionMembersEnv, scanUniqueLambdaFn,
    fnTyMatchesArityClean, expandAlias, hasAnyEnv, hasAnyEnvList]

/-- **Negative Control 2 (Arity Mismatch Rejected):**
    A 2-arg expected `#fn([int, int], int)` MUST NOT refine a 1-arg unannotated lambda. -/
theorem neg_ctrl_2_arity_mismatch_rejected :
    let exp2 := S1Ty.fnTy [.int, .int] .int
    propagateExpectedLambdaTy [] 4 4 exp2 1 = .any := by
  rfl

/-- **Negative Control 3 (Ambiguous Form-2 Record Structs Fail Closed):**
    When two distinct structs in an expected union share the exact same field set `[0, 1]`,
    `resolveRecordToStruct` MUST fail closed to `.any`. -/
theorem neg_ctrl_3_ambiguous_struct_record_fails_closed :
    let s1 : StructLayout := { name := 1, fields := [(0, .int), (1, .int)], isScalar1Field := false }
    let s2 : StructLayout := { name := 2, fields := [(0, .int), (1, .int)], isScalar1Field := false }
    let senv : StructEnv := [s1, s2]
    let expUnion := S1Ty.unionTy [.structTy 1, .structTy 2]
    resolveRecordToStruct senv [] 4 [0, 1] expUnion = .any := by
  rfl

/-- **Negative Control 4 (Unique Field Lookup Rejects Offset Mismatch):**
    Two non-scalarized structs defining field `10` at offsets `0` vs `1` MUST cause
    `lookupUniqueAnyField` to return `none`. -/
theorem neg_ctrl_4_unique_field_offset_mismatch_rejected :
    let s1 : StructLayout := { name := 1, fields := [(10, .int), (11, .f64)], isScalar1Field := false }
    let s2 : StructLayout := { name := 2, fields := [(12, .str), (10, .int)], isScalar1Field := false }
    lookupUniqueAnyField [] [s1, s2] 10 = none := by
  rfl

/-- **Negative Control 5 (Unique Field Lookup Rejects 1-Field Scalarized Struct):**
    A 1-field scalarized struct defining field `20` MUST cause `lookupUniqueAnyField` to
    return `none` (preventing dereferencing an unboxed scalar word as a heap struct pointer). -/
theorem neg_ctrl_5_unique_field_1field_scalar_rejected :
    let sScalar : StructLayout := { name := 3, fields := [(20, .int)], isScalar1Field := true }
    lookupUniqueAnyField [] [sScalar] 20 = none := by
  rfl

/-- **Negative Control 6 (`@cryptosafe` Rejects `#any` Even When `--forbid-any-erasure` Is Off):**
    Even with `forbidAny = false`, a `@cryptosafe` lambda erased to `#any` MUST fail
    the audit with `.cryptosafeAnyForbidden`. -/
theorem neg_ctrl_6_cryptosafe_any_rejected_when_flag_false :
    let site : AuditSite := {
      siteId := 42, kind := .siteLambda, expectedTy := .fnTy [.int] .int,
      actualTy := .fnTy [.any] .int, lamArity := 1, atomTag := 0,
      recFields := [], inCryptosafe := true
    }
    auditForbidAnyErasure [] [] 4 4 [site] false =
      .findings [{
        siteId := 42, kind := .siteLambda, reason := .cryptosafeAnyForbidden,
        expectedTy := .fnTy [.int] .int, actualTy := .fnTy [.any] .int,
        suggestedTy := .fnTy [.int] .int, inCryptosafe := true
      }] := by
  simp [auditForbidAnyErasure, auditNoUntrackedAny, auditSingleSite, propagateExpectedLambdaTy,
    unwrapLambdaContainer, unionMembersEnv, scanUniqueLambdaFn, fnTyMatchesArityClean,
    expandAlias, hasAnyEnv, hasAnyEnvList]

/-- **Negative Control 7 (`#any`-Tainted Capture Fails Closed and Forces `.repTaggedAny`):**
    Leaving a captured variable typed as `.any` forces `.repTaggedAny` representation
    and causes `captureEnvTypes` to reject the capture vector (`none`). -/
theorem neg_ctrl_7_erased_any_capture_fails_closed :
    let env : TypeEnv := [(0, .int), (1, .any)]
    captureEnvTypes env [0, 1] = none ∧ tyRepKind [] .any = .repTaggedAny := by
  exact ⟨rfl, rfl⟩

/-! ============================================================================
    Part 7: Executable Kernel-Checked Positive Witnesses & Master Soundness Theorem
    ============================================================================ -/

/-- Sample struct environment used across executable positive witnesses:
    - Struct `1` (`Point2D`): non-scalarized `{ 10: int, 11: f64 }`
    - Struct `2` (`Point3D`): non-scalarized `{ 10: int, 11: f64, 12: f64 }` (shares prefix field `10` at offset `0`)
    - Struct `3` (`ScalarId`): 1-field scalarized `{ 20: int }` -/
def witnessStructEnv : StructEnv :=
  [ { name := 1, fields := [(10, .int), (11, .f64)], isScalar1Field := false }
  , { name := 2, fields := [(10, .int), (11, .f64), (12, .f64)], isScalar1Field := false }
  , { name := 3, fields := [(20, .int)], isScalar1Field := true } ]

/-- **Witness 1 (Nested Closure Capture Type Closure & Exact Perceus RC Bitmask):**
    Outer closure lifts `[int, f64, structTy 1]` captures -> Perceus RC bitmask `[false, false, true]`;
    inner nested closure lifting from `buildClosureBodyEnv outer` closes with zero `#any`. -/
theorem witness_1_nested_closure_capture_closure :
    let outerEnv : TypeEnv := [(0, .int), (1, .f64), (2, .structTy 1)]
    let outerCaps := captureEnvTypes outerEnv [0, 1, 2]
    let outerPc : PendingClosure := {
      cid := 100, eid := 10, paramNames := [3], paramTys := [.bool],
      capNames := [0, 1, 2], capTys := [.int, .f64, .structTy 1], retTy := .int
    }
    let innerCaps := captureEnvTypes (buildClosureBodyEnv outerPc) [3, 2, 0]
    outerCaps = some [.int, .f64, .structTy 1] ∧
    closureRcMask witnessStructEnv [.int, .f64, .structTy 1] = [false, false, true] ∧
    innerCaps = some [.bool, .structTy 1, .int] ∧
    closureRcMask witnessStructEnv [.bool, .structTy 1, .int] = [false, true, false] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Witness 2 (Bidirectional Lambda Propagation Through Alias + Array + Map + Union):**
    Alias `99 -> arrayTy (mapTy str (unionTy [atomTy 1, fnTy [int, str] bool]))` uniquely
    resolves a 2-arg unannotated lambda to `fnTy [int, str] bool`. -/
theorem witness_2_bidirectional_lambda_through_containers_and_alias :
    let aliases : AliasEnv :=
      [(99, .arrayTy (.mapTy .str (.unionTy [.atomTy 1, .fnTy [.int, .str] .bool])))]
    propagateExpectedLambdaTy aliases 4 4 (.aliasTy 99) 2 = .fnTy [.int, .str] .bool := by
  simp [propagateExpectedLambdaTy, unwrapLambdaContainer, unionMembersEnv, scanUniqueLambdaFn,
    fnTyMatchesArityClean, expandAlias, lookupAlias, hasAnyEnv, hasAnyEnvList]

/-- **Witness 3 (Array HOF `PendingClosure` Refinement Eliminates All `#any` Parameters):**
    Exercises `hofUnary` (`map`/`filter`), `hofReduce`, `hofFoldl`, and `hofFoldr`. -/
theorem witness_3_array_hof_queue_refinement :
    let pc1 : PendingClosure := {
      cid := 1, eid := 1, paramNames := [0], paramTys := [.any],
      capNames := [], capTys := [], retTy := .bool
    }
    let pc2 : PendingClosure := {
      cid := 2, eid := 2, paramNames := [0, 1], paramTys := [.any, .any],
      capNames := [], capTys := [], retTy := .f64
    }
    (refineArrHofClosure [] 4 .hofUnary .int .unit pc1).paramTys = [.int] ∧
    (refineArrHofClosure [] 4 .hofReduce .f64 .unit pc2).paramTys = [.f64, .f64] ∧
    (refineArrHofClosure [] 4 .hofFoldl .int .f64 pc2).paramTys = [.f64, .int] ∧
    (refineArrHofClosure [] 4 .hofFoldr .int .f64 pc2).paramTys = [.int, .f64] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Witness 4 (Form-2 Record & `#atomVal` Payload Scalarization to `#struct`):** -/
theorem witness_4_record_and_atomval_scalarization :
    let expUnion := S1Ty.unionTy [.atomTy 0, .structTy 1, .structTy 2]
    let expAtomUnion := S1Ty.unionTy [.atomTy 0, .atomValTy 7 (.structTy 1)]
    resolveRecordToStruct witnessStructEnv [] 4 [10, 11] expUnion = .structTy 1 ∧
    resolveAtomPayloadToStruct witnessStructEnv [] 4 7 [10, 11] expAtomUnion =
      .atomValTy 7 (.structTy 1) := by
  exact ⟨rfl, rfl⟩

/-- **Witness 5 (Unique `#any` Field Resolution Across Shared-Prefix Non-Scalarized Structs):** -/
theorem witness_5_unique_any_field_shared_prefix :
    lookupUniqueAnyField [999] witnessStructEnv 10 = some (0, .int) ∧
    lookupUniqueAnyField [999] witnessStructEnv 999 = none := by
  exact ⟨rfl, rfl⟩

/-- **Witness 6 (Fail-Closed `--forbid-any-erasure` Clean Pass & Un-Scalarized Payload Detection):** -/
theorem witness_6_forbid_any_erasure_clean_and_diagnostic :
    let cleanSite : AuditSite := {
      siteId := 1, kind := .siteLambda, expectedTy := .fnTy [.int] .int,
      actualTy := .fnTy [.int] .int, lamArity := 1, atomTag := 0,
      recFields := [], inCryptosafe := true
    }
    let unscalarSite : AuditSite := {
      siteId := 2, kind := .siteAtomVal,
      expectedTy := .unionTy [.atomTy 0, .atomValTy 7 (.structTy 1)],
      actualTy := .atomValTy 7 (.recordTy [(10, .int), (11, .f64)]),
      lamArity := 0, atomTag := 7, recFields := [10, 11], inCryptosafe := false
    }
    auditNoUntrackedAny witnessStructEnv [] 4 4 [cleanSite] = .clean ∧
    auditNoUntrackedAny witnessStructEnv [] 4 4 [unscalarSite] =
      .findings [{
        siteId := 2, kind := .siteAtomVal, reason := .atomPayloadUnscalarizedRecord,
        expectedTy := .unionTy [.atomTy 0, .atomValTy 7 (.structTy 1)],
        actualTy := .atomValTy 7 (.recordTy [(10, .int), (11, .f64)]),
        suggestedTy := .atomValTy 7 (.structTy 1), inCryptosafe := false
      }] := by
  simp [auditNoUntrackedAny, auditSingleSite, resolveAtomPayloadToStruct, scanMatchingStructs,
    recordMatchesStruct, lookupStruct, witnessStructEnv, StructLayout.fieldNames,
    unionMembersEnv, isAtomRecordPayload, expandAlias, hasAnyEnv, hasAnyEnvList,
    hasAnyEnvFields]

/-! ### Master End-to-End v19a Soundness Theorem -/

/-- **Master End-to-End Theorem (`v19a_static_type_closure_unique_infer_master_soundness`):**
    Unifies static closure capture type closure, transitive nested closure capture closure,
    contextual `PendingClosure` `#any` elimination, Perceus RC bitmask exactness,
    unboxed capture slot load soundness, and fail-closed `--forbid-any-erasure` elimination
    of the `.repTaggedAny` fallback across an entire verified module. -/
theorem v19a_static_type_closure_unique_infer_master_soundness
    (senv : StructEnv)
    (env : TypeEnv)
    (pc : PendingClosure)
    (expTy : S1Ty) (expPts : List S1Ty) (expRet : S1Ty)
    (envVals : List RtVal)
    (sites : List AuditSite)
    (fuel unwrapSteps : Nat)
    (hEnvCaps : EnvAnyFreeOn env pc.capNames)
    (hCapLifted : captureEnvTypes env pc.capNames = some pc.capTys)
    (hPts : ∀ p ∈ pc.paramTys, p = .any ∨ hasAny p = false)
    (hRet : pc.retTy = .any ∨ hasAny pc.retTy = false)
    (hExp : expandAlias [] fuel expTy = .fnTy expPts expRet)
    (hArity : pc.paramTys.length = expPts.length)
    (hExpFree : hasAny (.fnTy expPts expRet) = false)
    (hEnvValsTyped : Forall2 (ValHasTy senv) envVals pc.capTys)
    (hAuditClean : auditNoUntrackedAny senv [] fuel unwrapSteps sites = .clean) :
    let pc' := refineOneClosure [] fuel pc expTy
    -- (1) Outer closure is completely `#any`-free (captures, params, return)
    ClosureFullyTyped pc' ∧
    -- (2) Captures are preserved and closed against `env`
    CapturesClosed env pc' ∧
    -- (3) Perceus RC bitmask matches exact runtime heap-pointer status
    closureRcMask senv pc'.capTys = envVals.map (RtVal.isRcHeap senv) ∧
    -- (4) Every capture slot loads unboxed without `.repTaggedAny` fallback
    (∀ (k : Nat) cty, pc'.capTys[k]? = some cty →
      ∃ v, envVals[k]? = some v ∧ ValHasTy senv v cty ∧ tyRepKind senv cty ≠ .repTaggedAny) ∧
    -- (5) Every nested inner closure lifting from `buildClosureBodyEnv pc'` closes `#any`-free
    (∀ innerCaps, (∀ v ∈ innerCaps, (lookupVar (buildClosureBodyEnv pc') v).isSome = true) →
      ∃ innerCts, captureEnvTypes (buildClosureBodyEnv pc') innerCaps = some innerCts ∧
        hasAnyList innerCts = false) ∧
    -- (6) Every audited expression site is `#any`-free and never reaches `.repTaggedAny`
    (∀ s ∈ sites, hasAny s.actualTy = false ∧ tyRepKind senv s.actualTy ≠ .repTaggedAny) := by
  have ⟨_, hCapFree, hCapRel⟩ := captureEnvTypes_sound env pc.capNames pc.capTys hCapLifted
  have hMono := refineOneClosure_monotone [] fuel pc expTy
  have hFull : ClosureFullyTyped (refineOneClosure [] fuel pc expTy) :=
    refineOneClosure_eliminates_any [] fuel pc expTy expPts expRet
      hCapFree hPts hRet hExp hArity hExpFree
  have hCapNamesEq : (refineOneClosure [] fuel pc expTy).capNames = pc.capNames := hMono.1
  have hCapTysEq : (refineOneClosure [] fuel pc expTy).capTys = pc.capTys := hMono.2.1
  have hClosed : CapturesClosed env (refineOneClosure [] fuel pc expTy) := by
    unfold CapturesClosed
    rw [hCapNamesEq, hCapTysEq]
    exact hCapRel
  have hMask : closureRcMask senv (refineOneClosure [] fuel pc expTy).capTys =
      envVals.map (RtVal.isRcHeap senv) := by
    rw [hCapTysEq]
    exact closureRcMask_exact senv envVals pc.capTys hEnvValsTyped hCapFree
  have hLoad : ∀ (k : Nat) cty, (refineOneClosure [] fuel pc expTy).capTys[k]? = some cty →
      ∃ v, envVals[k]? = some v ∧ ValHasTy senv v cty ∧ tyRepKind senv cty ≠ .repTaggedAny := by
    intro k cty hAt
    rw [hCapTysEq] at hAt
    obtain ⟨v, hvAt, hvTy, _, hNoAny⟩ :=
      unboxedCaptureLoad_sound senv envVals pc.capTys hEnvValsTyped hCapFree k cty hAt
    exact ⟨v, hvAt, hvTy, hNoAny⟩
  have hNested : ∀ innerCaps,
      (∀ v ∈ innerCaps, (lookupVar (buildClosureBodyEnv (refineOneClosure [] fuel pc expTy)) v).isSome = true) →
      ∃ innerCts, captureEnvTypes (buildClosureBodyEnv (refineOneClosure [] fuel pc expTy)) innerCaps = some innerCts ∧
        hasAnyList innerCts = false := by
    intro innerCaps hBound
    obtain ⟨cts, hCap, hFree, _⟩ :=
      nested_closure_captures_closed (refineOneClosure [] fuel pc expTy) hFull innerCaps hBound
    exact ⟨cts, hCap, hFree⟩
  have hAudit := auditNoUntrackedAny_clean_eliminates_any_fallback senv fuel unwrapSteps sites hAuditClean
  have _ := hEnvCaps
  exact ⟨hFull, hClosed, hMask, hLoad, hNested, hAudit⟩

end ZedVerify.StaticTypeClosureUniqueInferSound

/-! ============================================================================
    Part 8: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.refines_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.refines_trans

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.refines_of_anyFree_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.refines_of_anyFree_right

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.propagateExpectedLambdaTy_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.propagateExpectedLambdaTy_sound

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.resolveRecordToStruct_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.resolveRecordToStruct_sound

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.resolveAtomPayloadToStruct_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.resolveAtomPayloadToStruct_sound

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.lookupUniqueAnyField_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.lookupUniqueAnyField_sound

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.captureEnvTypes_complete' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.captureEnvTypes_complete

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.nested_closure_captures_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.nested_closure_captures_closed

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.refineOneClosure_eliminates_any' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.refineOneClosure_eliminates_any

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.closureRcMask_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.closureRcMask_exact

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.uniqueFieldLoad_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.uniqueFieldLoad_sound

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.auditNoUntrackedAny_clean_eliminates_any_fallback' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.auditNoUntrackedAny_clean_eliminates_any_fallback

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.auditForbidAnyErasure_cryptosafe_invariant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.auditForbidAnyErasure_cryptosafe_invariant

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.v19a_static_type_closure_unique_infer_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.v19a_static_type_closure_unique_infer_master_soundness

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.neg_ctrl_1_ambiguous_union_fn_fails_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.neg_ctrl_1_ambiguous_union_fn_fails_closed

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.neg_ctrl_6_cryptosafe_any_rejected_when_flag_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.neg_ctrl_6_cryptosafe_any_rejected_when_flag_false

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.witness_1_nested_closure_capture_closure' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.witness_1_nested_closure_capture_closure

/-- info: 'ZedVerify.StaticTypeClosureUniqueInferSound.witness_6_forbid_any_erasure_clean_and_diagnostic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticTypeClosureUniqueInferSound.witness_6_forbid_any_erasure_clean_and_diagnostic
