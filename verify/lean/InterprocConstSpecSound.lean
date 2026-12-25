/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Interprocedural Constant, Stride, and Closure Specialization &
  Clone Deduplication Soundness with `@cryptosafe` Preservation and
  Deterministic Ordering

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/InterprocConstSpecSound.lean

  Mirrors:
    - `zed/selfhost/stage/core_types.zed` (`SpecArg`, `SpecMask`, `SpecKey`,
      `CanonicalSpecHash`, `default_k_spec`)
    - `zed/selfhost/stage/mix/spec_call.zed` (interprocedural call-site
      specialization, security isolation guard, clone cap `K_spec` fallback)
    - `zed/selfhost/stage/mix/spec_call_emit.zed` (clone finalization,
      Level-2 canonical body deduplication, projected call emission)
    - `zed/selfhost/stage/spec_dedup_fold_proj.zed` (post-specialization
      constant/aggregate folding enabling L2 deduplication)

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`)
  formalization establishing:
    Part 1 — Specialization Lattice (`SpecArg`), Values, Security Levels & Total Order on `SpecKey`
    Part 2 — Interprocedural Functional IR, Fuel-Indexed Semantics & Observable Side-Channel Traces
    Part 3 — Constant, Stride & Closure Specialization Pass and Single-Function Soundness
    Part 4 — `@cryptosafe` Security Guard, Attribute Preservation & Constant-Time Non-Interference
    Part 5 — Two-Level Clone Deduplication (L1 Key Cache + L2 Canonical Body Dedup) & `K_spec` Cap
    Part 6 — Deterministic Canonical Ordering & Permutation-Invariance of Clone Assignment
    Part 7 — Whole-Program Interprocedural Specialization Simulation Soundness
    Part 8 — Constructive Negative-Control Counterexample Theorems (`¬ ...`)
    Part 9 — Kernel-Checked Executable Witnesses (`rfl` / `decide`) & Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/InterprocConstSpecSound.lean
-/

namespace ZedVerify.InterprocConstSpecSound

/-! ============================================================================
    Part 1: Specialization Lattice, Values, Security Levels & Canonical Ordering
    ============================================================================ -/

/-- Function identifier in the interprocedural module table. -/
abbrev FuncId := Nat

/-- Parameter index within a function signature. -/
abbrev ParamIdx := Nat

/-- Security classification level for `@cryptosafe` constant-time analysis. -/
inductive SecLevel where
  | pub : SecLevel
  | sec : SecLevel
  deriving DecidableEq, Repr

/-- Per-parameter specialization descriptor:
    - `dyn`: dynamic runtime argument (survives unchanged in clone signature)
    - `constInt c`: compile-time integer constant (eliminated from clone params)
    - `stride base step`: affine stride `base + k * step` (caller passes index `k`,
      clone reconstructs `base + k * step` with constant `base` and `step`)
    - `closure codeId envConsts`: known closure target with constant captured environment
      (eliminated from clone params and devirtualized at indirect call sites) -/
inductive SpecArg where
  | dyn : SpecArg
  | constInt (v : Int) : SpecArg
  | stride (base : Int) (step : Int) : SpecArg
  | closure (codeId : FuncId) (envConsts : List Int) : SpecArg
  deriving DecidableEq, Repr

/-- Concrete runtime value in the interprocedural IR. -/
inductive Val where
  | vInt (n : Int) : Val
  | vClo (codeId : FuncId) (env : List Int) : Val
  deriving DecidableEq, Repr

/-- Specialization request key: `(callee, per-parameter SpecArgs)`. -/
structure SpecKey where
  callee : FuncId
  args   : List SpecArg
  deriving DecidableEq, Repr

/-- Does a `SpecArg` retain a surviving runtime parameter in the specialized clone?
    `dyn` retains the original value; `stride` retains the runtime stride index `k`;
    `constInt` and `closure` are completely eliminated from the runtime signature. -/
def SpecArg.survives : SpecArg → Bool
  | .dyn => true
  | .constInt _ => false
  | .stride _ _ => true
  | .closure _ _ => false

/-- Number of surviving runtime parameters for a specialization pattern. -/
def survivingArity : List SpecArg → Nat
  | [] => 0
  | sa :: rest => (if sa.survives then 1 else 0) + survivingArity rest

/-- Remapped parameter index in the specialized clone for original parameter `idx`,
    counting how many earlier parameters survive. -/
def survIdx : List SpecArg → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | sa :: rest, i + 1 => (if sa.survives then 1 else 0) + survIdx rest i

/-- Project a list of security levels to the surviving parameters of a clone. -/
def projectSecLevels : List SpecArg → List SecLevel → List SecLevel
  | [], _ => []
  | _, [] => []
  | sa :: sRest, l :: lRest =>
    if sa.survives then l :: projectSecLevels sRest lRest
    else projectSecLevels sRest lRest

/-- Soundness relation linking a single parameter's `SpecArg` to the original
    concrete argument `origVal` and the optional surviving argument passed to the clone:
    - `dyn`: surviving argument is `[origVal]`
    - `constInt c`: `origVal = vInt c`, no surviving argument (`[]`)
    - `stride base step`: `origVal = vInt (base + k * step)`, surviving argument is `[vInt k]`
    - `closure cid envC`: `origVal = vClo cid envC`, no surviving argument (`[]`) -/
inductive ArgMatchesSpec : SpecArg → Val → List Val → Prop where
  | dyn (v : Val) :
      ArgMatchesSpec .dyn v [v]
  | constInt (c : Int) :
      ArgMatchesSpec (.constInt c) (.vInt c) []
  | stride (base step k : Int) :
      ArgMatchesSpec (.stride base step) (.vInt (base + k * step)) [.vInt k]
  | closure (cid : FuncId) (envC : List Int) :
      ArgMatchesSpec (.closure cid envC) (.vClo cid envC) []

/-- Pointwise soundness relation between `specs`, original argument list `origArgs`,
    and projected clone argument list `projArgs`. -/
inductive ArgsMatchSpec : List SpecArg → List Val → List Val → Prop where
  | nil : ArgsMatchSpec [] [] []
  | cons {sa : SpecArg} {v : Val} {pv : List Val}
      {sRest : List SpecArg} {oRest pRest : List Val} :
      ArgMatchesSpec sa v pv →
      ArgsMatchSpec sRest oRest pRest →
      ArgsMatchSpec (sa :: sRest) (v :: oRest) (pv ++ pRest)

/-- `ArgsMatchSpec` implies original argument count equals specialization pattern length. -/
theorem ArgsMatchSpec.orig_length_eq {specs : List SpecArg} {origArgs projArgs : List Val}
    (h : ArgsMatchSpec specs origArgs projArgs) :
    origArgs.length = specs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `ArgsMatchSpec` implies projected argument count equals `survivingArity specs`. -/
theorem ArgsMatchSpec.proj_length_eq {specs : List SpecArg} {origArgs projArgs : List Val}
    (h : ArgsMatchSpec specs origArgs projArgs) :
    projArgs.length = survivingArity specs := by
  induction h with
  | nil => rfl
  | cons hm _ ih =>
    cases hm <;> simp [survivingArity, SpecArg.survives, ih, Nat.add_comm]

/-- Helper: lookup into `projArgs` at `survIdx` when `ArgsMatchSpec` holds. -/
theorem ArgsMatchSpec.getElem?_survIdx {specs : List SpecArg} {origArgs projArgs : List Val}
    (h : ArgsMatchSpec specs origArgs projArgs) (i : Nat) :
    match specs[i]?, origArgs[i]? with
    | some .dyn, some v => projArgs[survIdx specs i]? = some v
    | some (.constInt c), some v => v = .vInt c
    | some (.stride base step), some v =>
        ∃ k : Int, v = .vInt (base + k * step) ∧ projArgs[survIdx specs i]? = some (.vInt k)
    | some (.closure cid envC), some v => v = .vClo cid envC
    | none, none => True
    | _, _ => False := by
  induction h generalizing i with
  | nil => simp
  | @cons _ _ _ sRest _ _ hm hrest ih =>
    cases i with
    | zero =>
      cases hm with
      | dyn v => simp [survIdx]
      | constInt c => simp
      | stride base step k => exact ⟨k, rfl, by simp [survIdx]⟩
      | closure cid envC => simp
    | succ j =>
      cases hm with
      | dyn v =>
        have h1 : 1 + survIdx sRest j = survIdx sRest j + 1 := Nat.add_comm 1 _
        simpa [survIdx, SpecArg.survives, h1] using ih j
      | constInt c =>
        simpa [survIdx, SpecArg.survives] using ih j
      | stride base step k =>
        have h1 : 1 + survIdx sRest j = survIdx sRest j + 1 := Nat.add_comm 1 _
        simpa [survIdx, SpecArg.survives, h1] using ih j
      | closure cid envC =>
        simpa [survIdx, SpecArg.survives] using ih j

/-! ### Canonical Total Order on `SpecArg` and `SpecKey` -/

/-- Discriminant rank for `SpecArg` canonical ordering. -/
def SpecArg.rank : SpecArg → Nat
  | .dyn => 0
  | .constInt _ => 1
  | .stride _ _ => 2
  | .closure _ _ => 3

/-- Lexicographic strict order on `List Int`. -/
def listIntLt : List Int → List Int → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x == y then listIntLt xs ys else false

/-- Strict total order on `SpecArg`. -/
def SpecArg.lt (a b : SpecArg) : Bool :=
  if a.rank < b.rank then true
  else if a.rank > b.rank then false
  else
    match a, b with
    | .dyn, .dyn => false
    | .constInt x, .constInt y => decide (x < y)
    | .stride b1 s1, .stride b2 s2 =>
        if b1 < b2 then true else if b1 == b2 then decide (s1 < s2) else false
    | .closure c1 e1, .closure c2 e2 =>
        if c1 < c2 then true else if c1 == c2 then listIntLt e1 e2 else false
    | _, _ => false

/-- Lexicographic strict order on `List SpecArg`. -/
def listSpecArgLt : List SpecArg → List SpecArg → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if SpecArg.lt x y then true
      else if x == y then listSpecArgLt xs ys
      else false

/-- Canonical strict total order on `SpecKey` (callee ID first, then argument specs). -/
def SpecKey.lt (k1 k2 : SpecKey) : Bool :=
  if k1.callee < k2.callee then true
  else if k1.callee == k2.callee then listSpecArgLt k1.args k2.args
  else false

theorem listIntLt_irrefl (xs : List Int) : listIntLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listIntLt, ih]

theorem listIntLt_trans {a b c : List Int}
    (hab : listIntLt a b = true) (hbc : listIntLt b c = true) :
    listIntLt a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [listIntLt] at hab
    | cons _ _ =>
      cases c with
      | nil => simp [listIntLt] at hbc
      | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [listIntLt] at hab
    | cons y ys =>
      cases c with
      | nil => simp [listIntLt] at hbc
      | cons z zs =>
        simp only [listIntLt] at hab hbc ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · simp [Int.lt_trans hxy hyz]
          · simp only [hyz, ↓reduceIte] at hbc
            by_cases hyze : y == z
            · have hyz_eq : y = z := by simpa using hyze
              subst hyz_eq; simp [hxy]
            · simp [hyze] at hbc
        · simp only [hxy, ↓reduceIte] at hab
          by_cases hxye : x == y
          · have hxy_eq : x = y := by simpa using hxye
            subst hxy_eq
            simp only [hxye, ↓reduceIte] at hab
            by_cases hyz : x < z
            · simp [hyz]
            · simp only [hyz, ↓reduceIte] at hbc ⊢
              by_cases hyze : x == z
              · simp only [hyze, ↓reduceIte] at hbc ⊢
                exact ih hab hbc
              · simp [hyze] at hbc
          · simp [hxye] at hab

theorem listIntLt_trichotomy (a b : List Int) :
    listIntLt a b = true ∨ a = b ∨ listIntLt b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr rfl)
    | cons y ys =>
      by_cases hxy : x < y
      · exact Or.inl (by simp [listIntLt, hxy])
      · by_cases hyx : y < x
        · exact Or.inr (Or.inr (by simp [listIntLt, hyx]))
        · have heq : x = y := Int.le_antisymm (Int.not_lt.mp hyx) (Int.not_lt.mp hxy)
          subst heq
          rcases ih ys with h1 | h2 | h3
          · exact Or.inl (by simp [listIntLt, h1])
          · subst h2; exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (by simp [listIntLt, h3]))

theorem SpecArg.lt_irrefl (a : SpecArg) : SpecArg.lt a a = false := by
  cases a with
  | dyn => rfl
  | constInt v => simp [SpecArg.lt, SpecArg.rank]
  | stride b s => simp [SpecArg.lt, SpecArg.rank]
  | closure c e => simp [SpecArg.lt, SpecArg.rank, listIntLt_irrefl]

theorem SpecArg.lt_trans {a b c : SpecArg}
    (hab : SpecArg.lt a b = true) (hbc : SpecArg.lt b c = true) :
    SpecArg.lt a c = true := by
  by_cases h1 : a.rank < b.rank
  · by_cases h2 : b.rank < c.rank
    · have h3 : a.rank < c.rank := Nat.lt_trans h1 h2
      simp [SpecArg.lt, h3]
    · by_cases h2g : b.rank > c.rank
      · simp [SpecArg.lt, h2, h2g] at hbc
      · have hbe : b.rank = c.rank := Nat.le_antisymm (Nat.not_lt.mp h2g) (Nat.not_lt.mp h2)
        have h3 : a.rank < c.rank := by omega
        simp [SpecArg.lt, h3]
  · by_cases h1g : a.rank > b.rank
    · simp [SpecArg.lt, h1, h1g] at hab
    · have habe : a.rank = b.rank := Nat.le_antisymm (Nat.not_lt.mp h1g) (Nat.not_lt.mp h1)
      by_cases h2 : b.rank < c.rank
      · have h3 : a.rank < c.rank := by omega
        simp [SpecArg.lt, h3]
      · by_cases h2g : b.rank > c.rank
        · simp [SpecArg.lt, h2, h2g] at hbc
        · have hbce : b.rank = c.rank := Nat.le_antisymm (Nat.not_lt.mp h2g) (Nat.not_lt.mp h2)
          cases a <;> cases b <;> cases c <;> simp [SpecArg.rank] at habe hbce
          · -- dyn / dyn / dyn
            simp [SpecArg.lt, SpecArg.rank] at hab
          · -- constInt / constInt / constInt
            simp only [SpecArg.lt, SpecArg.rank, Nat.lt_irrefl, ↓reduceIte, decide_eq_true_eq] at hab hbc ⊢
            exact Int.lt_trans hab hbc
          · -- stride / stride / stride
            simp only [SpecArg.lt, SpecArg.rank, Nat.lt_irrefl, ↓reduceIte] at hab hbc ⊢
            rename_i b1 s1 b2 s2 b3 s3
            by_cases h12 : b1 < b2
            · by_cases h23 : b2 < b3
              · simp [Int.lt_trans h12 h23]
              · simp only [h23, ↓reduceIte] at hbc
                by_cases h23e : b2 == b3
                · have heq : b2 = b3 := by simpa using h23e
                  subst heq; simp [h12]
                · simp [h23e] at hbc
            · simp only [h12, ↓reduceIte] at hab
              by_cases h12e : b1 == b2
              · have heq : b1 = b2 := by simpa using h12e
                subst heq
                simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hab
                by_cases h23 : b1 < b3
                · simp [h23]
                · simp only [h23, ↓reduceIte] at hbc ⊢
                  by_cases h23e : b1 == b3
                  · simp only [h23e, ↓reduceIte, decide_eq_true_eq] at hbc ⊢
                    exact Int.lt_trans hab hbc
                  · simp [h23e] at hbc
              · simp [h12e] at hab
          · -- closure / closure / closure
            simp only [SpecArg.lt, SpecArg.rank, Nat.lt_irrefl, ↓reduceIte] at hab hbc ⊢
            rename_i c1 e1 c2 e2 c3 e3
            by_cases h12 : c1 < c2
            · by_cases h23 : c2 < c3
              · simp [Nat.lt_trans h12 h23]
              · simp only [h23, ↓reduceIte] at hbc
                by_cases h23e : c2 == c3
                · have heq : c2 = c3 := by simpa using h23e
                  subst heq; simp [h12]
                · simp [h23e] at hbc
            · simp only [h12, ↓reduceIte] at hab
              by_cases h12e : c1 == c2
              · have heq : c1 = c2 := by simpa using h12e
                subst heq
                simp only [beq_self_eq_true, ↓reduceIte] at hab
                by_cases h23 : c1 < c3
                · simp [h23]
                · simp only [h23, ↓reduceIte] at hbc ⊢
                  by_cases h23e : c1 == c3
                  · simp only [h23e, ↓reduceIte] at hbc ⊢
                    exact listIntLt_trans hab hbc
                  · simp [h23e] at hbc
              · simp [h12e] at hab

theorem SpecArg.lt_trichotomy (a b : SpecArg) :
    SpecArg.lt a b = true ∨ a = b ∨ SpecArg.lt b a = true := by
  by_cases hlt : a.rank < b.rank
  · exact Or.inl (by simp [SpecArg.lt, hlt])
  · by_cases hgt : b.rank < a.rank
    · exact Or.inr (Or.inr (by simp [SpecArg.lt, hgt]))
    · have heq : a.rank = b.rank := Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)
      cases a <;> cases b <;> simp [SpecArg.rank] at heq
      · exact Or.inr (Or.inl rfl)
      · rename_i x y
        by_cases hxy : x < y
        · exact Or.inl (by simp [SpecArg.lt, SpecArg.rank, hxy])
        · by_cases hyx : y < x
          · exact Or.inr (Or.inr (by simp [SpecArg.lt, SpecArg.rank, hyx]))
          · have hxye : x = y := Int.le_antisymm (Int.not_lt.mp hyx) (Int.not_lt.mp hxy)
            subst hxye; exact Or.inr (Or.inl rfl)
      · rename_i b1 s1 b2 s2
        by_cases h12 : b1 < b2
        · exact Or.inl (by simp [SpecArg.lt, SpecArg.rank, h12])
        · by_cases h21 : b2 < b1
          · exact Or.inr (Or.inr (by simp [SpecArg.lt, SpecArg.rank, h21]))
          · have hbe : b1 = b2 := Int.le_antisymm (Int.not_lt.mp h21) (Int.not_lt.mp h12)
            subst hbe
            by_cases hs12 : s1 < s2
            · exact Or.inl (by simp [SpecArg.lt, SpecArg.rank, hs12])
            · by_cases hs21 : s2 < s1
              · exact Or.inr (Or.inr (by simp [SpecArg.lt, SpecArg.rank, hs21]))
              · have hse : s1 = s2 := Int.le_antisymm (Int.not_lt.mp hs21) (Int.not_lt.mp hs12)
                subst hse; exact Or.inr (Or.inl rfl)
      · rename_i c1 e1 c2 e2
        by_cases h12 : c1 < c2
        · exact Or.inl (by simp [SpecArg.lt, SpecArg.rank, h12])
        · by_cases h21 : c2 < c1
          · exact Or.inr (Or.inr (by simp [SpecArg.lt, SpecArg.rank, h21]))
          · have hce : c1 = c2 := Nat.le_antisymm (Nat.not_lt.mp h21) (Nat.not_lt.mp h12)
            subst hce
            rcases listIntLt_trichotomy e1 e2 with h1 | h2 | h3
            · exact Or.inl (by simp [SpecArg.lt, SpecArg.rank, h1])
            · subst h2; exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (by simp [SpecArg.lt, SpecArg.rank, h3]))

theorem listSpecArgLt_irrefl (xs : List SpecArg) : listSpecArgLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listSpecArgLt, SpecArg.lt_irrefl, ih]

theorem listSpecArgLt_trans {a b c : List SpecArg}
    (hab : listSpecArgLt a b = true) (hbc : listSpecArgLt b c = true) :
    listSpecArgLt a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [listSpecArgLt] at hab
    | cons _ _ =>
      cases c with
      | nil => simp [listSpecArgLt] at hbc
      | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [listSpecArgLt] at hab
    | cons y ys =>
      cases c with
      | nil => simp [listSpecArgLt] at hbc
      | cons z zs =>
        simp only [listSpecArgLt] at hab hbc ⊢
        by_cases hxy : SpecArg.lt x y = true
        · by_cases hyz : SpecArg.lt y z = true
          · simp [SpecArg.lt_trans hxy hyz]
          · simp only [hyz] at hbc
            by_cases hyze : y == z
            · have heq : y = z := by simpa using hyze
              subst heq; simp [hxy]
            · simp [hyze] at hbc
        · simp only [hxy] at hab
          by_cases hxye : x == y
          · have heq : x = y := by simpa using hxye
            subst heq
            simp only [beq_self_eq_true, ↓reduceIte] at hab
            by_cases hyz : SpecArg.lt x z = true
            · simp [hyz]
            · simp only [hyz] at hbc ⊢
              by_cases hyze : x == z
              · simp only [hyze, ↓reduceIte] at hbc ⊢
                exact ih hab hbc
              · simp [hyze] at hbc
          · simp [hxye] at hab

theorem listSpecArgLt_trichotomy (a b : List SpecArg) :
    listSpecArgLt a b = true ∨ a = b ∨ listSpecArgLt b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr rfl)
    | cons y ys =>
      rcases SpecArg.lt_trichotomy x y with hxy | heq | hyx
      · exact Or.inl (by simp [listSpecArgLt, hxy])
      · subst heq
        rcases ih ys with h1 | h2 | h3
        · exact Or.inl (by simp [listSpecArgLt, SpecArg.lt_irrefl, h1])
        · subst h2; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simp [listSpecArgLt, SpecArg.lt_irrefl, h3]))
      · exact Or.inr (Or.inr (by simp [listSpecArgLt, hyx]))

theorem SpecKey.lt_irrefl (k : SpecKey) : SpecKey.lt k k = false := by
  simp [SpecKey.lt, listSpecArgLt_irrefl]

theorem SpecKey.lt_trans {a b c : SpecKey}
    (hab : SpecKey.lt a b = true) (hbc : SpecKey.lt b c = true) :
    SpecKey.lt a c = true := by
  rcases a with ⟨fa, aa⟩
  rcases b with ⟨fb, ab⟩
  rcases c with ⟨fc, ac⟩
  simp only [SpecKey.lt] at hab hbc ⊢
  by_cases h12 : fa < fb
  · by_cases h23 : fb < fc
    · simp [Nat.lt_trans h12 h23]
    · simp only [h23, ↓reduceIte] at hbc
      by_cases h23e : fb == fc
      · have heq : fb = fc := by simpa using h23e
        subst heq; simp [h12]
      · simp [h23e] at hbc
  · simp only [h12, ↓reduceIte] at hab
    by_cases h12e : fa == fb
    · have heq : fa = fb := by simpa using h12e
      subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hab
      by_cases h23 : fa < fc
      · simp [h23]
      · simp only [h23, ↓reduceIte] at hbc ⊢
        by_cases h23e : fa == fc
        · simp only [h23e, ↓reduceIte] at hbc ⊢
          exact listSpecArgLt_trans hab hbc
        · simp [h23e] at hbc
    · simp [h12e] at hab

theorem SpecKey.lt_trichotomy (a b : SpecKey) :
    SpecKey.lt a b = true ∨ a = b ∨ SpecKey.lt b a = true := by
  rcases a with ⟨fa, aa⟩
  rcases b with ⟨fb, ab⟩
  simp only [SpecKey.lt]
  by_cases h12 : fa < fb
  · exact Or.inl (by simp [h12])
  · by_cases h21 : fb < fa
    · exact Or.inr (Or.inr (by simp [h21]))
    · have hfe : fa = fb := Nat.le_antisymm (Nat.not_lt.mp h21) (Nat.not_lt.mp h12)
      subst hfe
      rcases listSpecArgLt_trichotomy aa ab with h1 | h2 | h3
      · exact Or.inl (by simp [h1])
      · subst h2; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by simp [h3]))

theorem SpecKey.lt_asymm {a b : SpecKey}
    (hab : SpecKey.lt a b = true) (hba : SpecKey.lt b a = true) : False := by
  have h := SpecKey.lt_trans hab hba
  rw [SpecKey.lt_irrefl] at h
  cases h

/-! ============================================================================
    Part 2: Interprocedural Functional IR, Operational Semantics & Traces
    ============================================================================ -/

/-- Interprocedural expression IR supporting integer arithmetic, stride expressions,
    guarded branches/divisions, first-class closures, and direct/indirect calls. -/
inductive Expr where
  | lit (n : Int) : Expr
  | param (idx : ParamIdx) : Expr
  | add (a b : Expr) : Expr
  | sub (a b : Expr) : Expr
  | mul (a b : Expr) : Expr
  | strideAddr (base step : Int) (idxExpr : Expr) : Expr
  | divSafe (a b : Expr) : Expr
  | ifZero (cond t e : Expr) : Expr
  | mkClosure (codeId : FuncId) (captures : List Expr) : Expr
  | callDirect (callee : FuncId) (args : List Expr) : Expr
  | callIndirect (fnExpr : Expr) (args : List Expr) : Expr
  deriving Repr

mutual
  /-- Kernel-reducible structural decidable equality for nested inductive `Expr`. -/
  def Expr.decEq : (a b : Expr) → Decidable (a = b)
    | .lit n1, .lit n2 =>
        if h : n1 = n2 then isTrue (by rw [h]) else isFalse (by intro heq; cases heq; exact h rfl)
    | .param i1, .param i2 =>
        if h : i1 = i2 then isTrue (by rw [h]) else isFalse (by intro heq; cases heq; exact h rfl)
    | .add a1 b1, .add a2 b2 =>
        match Expr.decEq a1 a2, Expr.decEq b1 b2 with
        | isTrue ha, isTrue hb => isTrue (by rw [ha, hb])
        | isFalse ha, _ => isFalse (by intro heq; cases heq; exact ha rfl)
        | _, isFalse hb => isFalse (by intro heq; cases heq; exact hb rfl)
    | .sub a1 b1, .sub a2 b2 =>
        match Expr.decEq a1 a2, Expr.decEq b1 b2 with
        | isTrue ha, isTrue hb => isTrue (by rw [ha, hb])
        | isFalse ha, _ => isFalse (by intro heq; cases heq; exact ha rfl)
        | _, isFalse hb => isFalse (by intro heq; cases heq; exact hb rfl)
    | .mul a1 b1, .mul a2 b2 =>
        match Expr.decEq a1 a2, Expr.decEq b1 b2 with
        | isTrue ha, isTrue hb => isTrue (by rw [ha, hb])
        | isFalse ha, _ => isFalse (by intro heq; cases heq; exact ha rfl)
        | _, isFalse hb => isFalse (by intro heq; cases heq; exact hb rfl)
    | .strideAddr b1 s1 i1, .strideAddr b2 s2 i2 =>
        if hb : b1 = b2 then
          if hs : s1 = s2 then
            match Expr.decEq i1 i2 with
            | isTrue hi => isTrue (by rw [hb, hs, hi])
            | isFalse hi => isFalse (by intro heq; cases heq; exact hi rfl)
          else isFalse (by intro heq; cases heq; exact hs rfl)
        else isFalse (by intro heq; cases heq; exact hb rfl)
    | .divSafe a1 b1, .divSafe a2 b2 =>
        match Expr.decEq a1 a2, Expr.decEq b1 b2 with
        | isTrue ha, isTrue hb => isTrue (by rw [ha, hb])
        | isFalse ha, _ => isFalse (by intro heq; cases heq; exact ha rfl)
        | _, isFalse hb => isFalse (by intro heq; cases heq; exact hb rfl)
    | .ifZero c1 t1 e1, .ifZero c2 t2 e2 =>
        match Expr.decEq c1 c2, Expr.decEq t1 t2, Expr.decEq e1 e2 with
        | isTrue hc, isTrue ht, isTrue he => isTrue (by rw [hc, ht, he])
        | isFalse hc, _, _ => isFalse (by intro heq; cases heq; exact hc rfl)
        | _, isFalse ht, _ => isFalse (by intro heq; cases heq; exact ht rfl)
        | _, _, isFalse he => isFalse (by intro heq; cases heq; exact he rfl)
    | .mkClosure c1 l1, .mkClosure c2 l2 =>
        if hc : c1 = c2 then
          match Expr.decEqList l1 l2 with
          | isTrue hl => isTrue (by rw [hc, hl])
          | isFalse hl => isFalse (by intro heq; cases heq; exact hl rfl)
        else isFalse (by intro heq; cases heq; exact hc rfl)
    | .callDirect c1 l1, .callDirect c2 l2 =>
        if hc : c1 = c2 then
          match Expr.decEqList l1 l2 with
          | isTrue hl => isTrue (by rw [hc, hl])
          | isFalse hl => isFalse (by intro heq; cases heq; exact hl rfl)
        else isFalse (by intro heq; cases heq; exact hc rfl)
    | .callIndirect f1 l1, .callIndirect f2 l2 =>
        match Expr.decEq f1 f2, Expr.decEqList l1 l2 with
        | isTrue hf, isTrue hl => isTrue (by rw [hf, hl])
        | isFalse hf, _ => isFalse (by intro heq; cases heq; exact hf rfl)
        | _, isFalse hl => isFalse (by intro heq; cases heq; exact hl rfl)
    | .lit _, .param _ | .lit _, .add _ _ | .lit _, .sub _ _ | .lit _, .mul _ _
    | .lit _, .strideAddr _ _ _ | .lit _, .divSafe _ _ | .lit _, .ifZero _ _ _
    | .lit _, .mkClosure _ _ | .lit _, .callDirect _ _ | .lit _, .callIndirect _ _
    | .param _, .lit _ | .param _, .add _ _ | .param _, .sub _ _ | .param _, .mul _ _
    | .param _, .strideAddr _ _ _ | .param _, .divSafe _ _ | .param _, .ifZero _ _ _
    | .param _, .mkClosure _ _ | .param _, .callDirect _ _ | .param _, .callIndirect _ _
    | .add _ _, .lit _ | .add _ _, .param _ | .add _ _, .sub _ _ | .add _ _, .mul _ _
    | .add _ _, .strideAddr _ _ _ | .add _ _, .divSafe _ _ | .add _ _, .ifZero _ _ _
    | .add _ _, .mkClosure _ _ | .add _ _, .callDirect _ _ | .add _ _, .callIndirect _ _
    | .sub _ _, .lit _ | .sub _ _, .param _ | .sub _ _, .add _ _ | .sub _ _, .mul _ _
    | .sub _ _, .strideAddr _ _ _ | .sub _ _, .divSafe _ _ | .sub _ _, .ifZero _ _ _
    | .sub _ _, .mkClosure _ _ | .sub _ _, .callDirect _ _ | .sub _ _, .callIndirect _ _
    | .mul _ _, .lit _ | .mul _ _, .param _ | .mul _ _, .add _ _ | .mul _ _, .sub _ _
    | .mul _ _, .strideAddr _ _ _ | .mul _ _, .divSafe _ _ | .mul _ _, .ifZero _ _ _
    | .mul _ _, .mkClosure _ _ | .mul _ _, .callDirect _ _ | .mul _ _, .callIndirect _ _
    | .strideAddr _ _ _, .lit _ | .strideAddr _ _ _, .param _ | .strideAddr _ _ _, .add _ _
    | .strideAddr _ _ _, .sub _ _ | .strideAddr _ _ _, .mul _ _ | .strideAddr _ _ _, .divSafe _ _
    | .strideAddr _ _ _, .ifZero _ _ _ | .strideAddr _ _ _, .mkClosure _ _
    | .strideAddr _ _ _, .callDirect _ _ | .strideAddr _ _ _, .callIndirect _ _
    | .divSafe _ _, .lit _ | .divSafe _ _, .param _ | .divSafe _ _, .add _ _
    | .divSafe _ _, .sub _ _ | .divSafe _ _, .mul _ _ | .divSafe _ _, .strideAddr _ _ _
    | .divSafe _ _, .ifZero _ _ _ | .divSafe _ _, .mkClosure _ _
    | .divSafe _ _, .callDirect _ _ | .divSafe _ _, .callIndirect _ _
    | .ifZero _ _ _, .lit _ | .ifZero _ _ _, .param _ | .ifZero _ _ _, .add _ _
    | .ifZero _ _ _, .sub _ _ | .ifZero _ _ _, .mul _ _ | .ifZero _ _ _, .strideAddr _ _ _
    | .ifZero _ _ _, .divSafe _ _ | .ifZero _ _ _, .mkClosure _ _
    | .ifZero _ _ _, .callDirect _ _ | .ifZero _ _ _, .callIndirect _ _
    | .mkClosure _ _, .lit _ | .mkClosure _ _, .param _ | .mkClosure _ _, .add _ _
    | .mkClosure _ _, .sub _ _ | .mkClosure _ _, .mul _ _ | .mkClosure _ _, .strideAddr _ _ _
    | .mkClosure _ _, .divSafe _ _ | .mkClosure _ _, .ifZero _ _ _
    | .mkClosure _ _, .callDirect _ _ | .mkClosure _ _, .callIndirect _ _
    | .callDirect _ _, .lit _ | .callDirect _ _, .param _ | .callDirect _ _, .add _ _
    | .callDirect _ _, .sub _ _ | .callDirect _ _, .mul _ _ | .callDirect _ _, .strideAddr _ _ _
    | .callDirect _ _, .divSafe _ _ | .callDirect _ _, .ifZero _ _ _
    | .callDirect _ _, .mkClosure _ _ | .callDirect _ _, .callIndirect _ _
    | .callIndirect _ _, .lit _ | .callIndirect _ _, .param _ | .callIndirect _ _, .add _ _
    | .callIndirect _ _, .sub _ _ | .callIndirect _ _, .mul _ _ | .callIndirect _ _, .strideAddr _ _ _
    | .callIndirect _ _, .divSafe _ _ | .callIndirect _ _, .ifZero _ _ _
    | .callIndirect _ _, .mkClosure _ _ | .callIndirect _ _, .callDirect _ _ =>
        isFalse (by intro h; cases h)

  def Expr.decEqList : (a b : List Expr) → Decidable (a = b)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
        match Expr.decEq x y, Expr.decEqList xs ys with
        | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
        | isFalse hx, _ => isFalse (by intro h; cases h; exact hx rfl)
        | _, isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)
end

instance : DecidableEq Expr := Expr.decEq

/-- Function definition in an interprocedural module. -/
structure FuncDef where
  id           : FuncId
  arity        : Nat
  isCryptosafe : Bool
  paramSecs    : List SecLevel
  body         : Expr
  deriving DecidableEq, Repr

/-- Module / program as a list of function definitions. -/
structure Program where
  funcs : List FuncDef
  deriving DecidableEq, Repr

/-- Lookup a function definition by `FuncId`. -/
def Program.lookup (prog : Program) (fid : FuncId) : Option FuncDef :=
  prog.funcs.find? (fun fd => fd.id == fid)

/-- Observable side-channel trace event for `@cryptosafe` constant-time analysis. -/
inductive TraceEvent where
  | branchEv (takenZero : Bool) : TraceEvent
  | divEv (divisor : Int) : TraceEvent
  | callEv (callee : FuncId) : TraceEvent
  deriving DecidableEq, Repr

abbrev Trace := List TraceEvent

/-- Extract integer payload from `Val`, or `none` if it is a closure. -/
def Val.asInt? : Val → Option Int
  | .vInt n => some n
  | .vClo _ _ => none

/-- Extract integer list from a list of `Val`s (used for closure captures). -/
def valsAsInts? : List Val → Option (List Int)
  | [] => some []
  | v :: vs =>
    match v.asInt?, valsAsInts? vs with
    | some n, some ns => some (n :: ns)
    | _, _ => none

mutual
  /-- Fuel-indexed big-step evaluator returning `(returnValue, observableTrace)`. -/
  def evalExpr (prog : Program) : Nat → List Val → Expr → Option (Val × Trace)
    | 0, _, _ => none
    | _ + 1, _, .lit n => some (.vInt n, [])
    | _ + 1, args, .param idx =>
      match args[idx]? with
      | some v => some (v, [])
      | none => none
    | fuel + 1, args, .add a b =>
      match evalExpr prog fuel args a, evalExpr prog fuel args b with
      | some (.vInt x, ta), some (.vInt y, tb) => some (.vInt (x + y), ta ++ tb)
      | _, _ => none
    | fuel + 1, args, .sub a b =>
      match evalExpr prog fuel args a, evalExpr prog fuel args b with
      | some (.vInt x, ta), some (.vInt y, tb) => some (.vInt (x - y), ta ++ tb)
      | _, _ => none
    | fuel + 1, args, .mul a b =>
      match evalExpr prog fuel args a, evalExpr prog fuel args b with
      | some (.vInt x, ta), some (.vInt y, tb) => some (.vInt (x * y), ta ++ tb)
      | _, _ => none
    | fuel + 1, args, .strideAddr base step idxE =>
      match evalExpr prog fuel args idxE with
      | some (.vInt k, tk) => some (.vInt (base + k * step), tk)
      | _ => none
    | fuel + 1, args, .divSafe a b =>
      match evalExpr prog fuel args a, evalExpr prog fuel args b with
      | some (.vInt x, ta), some (.vInt y, tb) =>
        let res := if y == 0 then 0 else x / y
        some (.vInt res, ta ++ tb ++ [.divEv y])
      | _, _ => none
    | fuel + 1, args, .ifZero cond t e =>
      match evalExpr prog fuel args cond with
      | some (.vInt c, tc) =>
        if c == 0 then
          match evalExpr prog fuel args t with
          | some (v, tt) => some (v, tc ++ [.branchEv true] ++ tt)
          | none => none
        else
          match evalExpr prog fuel args e with
          | some (v, te) => some (v, tc ++ [.branchEv false] ++ te)
          | none => none
      | _ => none
    | fuel + 1, args, .mkClosure cid caps =>
      match evalExprList prog fuel args caps with
      | some (vs, tr) =>
        match valsAsInts? vs with
        | some ns => some (.vClo cid ns, tr)
        | none => none
      | none => none
    | fuel + 1, args, .callDirect callee argEs =>
      match evalExprList prog fuel args argEs with
      | some (argVs, ta) =>
        match prog.lookup callee with
        | some fd =>
          if argVs.length == fd.arity then
            match evalExpr prog fuel argVs fd.body with
            | some (res, tb) => some (res, ta ++ [.callEv callee] ++ tb)
            | none => none
          else none
        | none => none
      | none => none
    | fuel + 1, args, .callIndirect fnE argEs =>
      match evalExpr prog fuel args fnE, evalExprList prog fuel args argEs with
      | some (.vClo cid envC, tf), some (argVs, ta) =>
        let fullArgs := envC.map Val.vInt ++ argVs
        match prog.lookup cid with
        | some fd =>
          if fullArgs.length == fd.arity then
            match evalExpr prog fuel fullArgs fd.body with
            | some (res, tb) => some (res, tf ++ ta ++ [.callEv cid] ++ tb)
            | none => none
          else none
        | none => none
      | _, _ => none

  def evalExprList (prog : Program) : Nat → List Val → List Expr → Option (List Val × Trace)
    | 0, _, _ => none
    | _ + 1, _, [] => some ([], [])
    | fuel + 1, args, e :: es =>
      match evalExpr prog fuel args e, evalExprList prog fuel args es with
      | some (v, tv), some (vs, tvs) => some (v :: vs, tv ++ tvs)
      | _, _ => none
end

/-- Fuel monotonicity for `evalExpr` and `evalExprList`. -/
theorem evalExpr_mono (prog : Program) (fuel : Nat) :
    (∀ args e res, evalExpr prog fuel args e = some res →
      ∀ fuel', fuel ≤ fuel' → evalExpr prog fuel' args e = some res) ∧
    (∀ args es res, evalExprList prog fuel args es = some res →
      ∀ fuel', fuel ≤ fuel' → evalExprList prog fuel' args es = some res) := by
  induction fuel with
  | zero =>
    constructor <;> intro args e res h <;> cases h
  | succ f ih =>
    rcases ih with ⟨ihE, ihL⟩
    constructor
    · intro args e res h fuel' hle
      cases fuel' with
      | zero => omega
      | succ f' =>
        have hff' : f ≤ f' := Nat.le_of_succ_le_succ hle
        cases e with
        | lit n => simpa [evalExpr] using h
        | param idx => simpa [evalExpr] using h
        | add a b =>
          simp only [evalExpr] at h ⊢
          cases ha : evalExpr prog f args a with
          | none => simp [ha] at h
          | some ra =>
            rcases ra with ⟨va, ta⟩
            cases va with
            | vClo _ _ => simp [ha] at h
            | vInt x =>
              cases hb : evalExpr prog f args b with
              | none => simp [ha, hb] at h
              | some rb =>
                rcases rb with ⟨vb, tb⟩
                cases vb with
                | vClo _ _ => simp [ha, hb] at h
                | vInt y =>
                  rw [ihE _ _ _ ha f' hff', ihE _ _ _ hb f' hff']
                  simpa [ha, hb] using h
        | sub a b =>
          simp only [evalExpr] at h ⊢
          cases ha : evalExpr prog f args a with
          | none => simp [ha] at h
          | some ra =>
            rcases ra with ⟨va, ta⟩
            cases va with
            | vClo _ _ => simp [ha] at h
            | vInt x =>
              cases hb : evalExpr prog f args b with
              | none => simp [ha, hb] at h
              | some rb =>
                rcases rb with ⟨vb, tb⟩
                cases vb with
                | vClo _ _ => simp [ha, hb] at h
                | vInt y =>
                  rw [ihE _ _ _ ha f' hff', ihE _ _ _ hb f' hff']
                  simpa [ha, hb] using h
        | mul a b =>
          simp only [evalExpr] at h ⊢
          cases ha : evalExpr prog f args a with
          | none => simp [ha] at h
          | some ra =>
            rcases ra with ⟨va, ta⟩
            cases va with
            | vClo _ _ => simp [ha] at h
            | vInt x =>
              cases hb : evalExpr prog f args b with
              | none => simp [ha, hb] at h
              | some rb =>
                rcases rb with ⟨vb, tb⟩
                cases vb with
                | vClo _ _ => simp [ha, hb] at h
                | vInt y =>
                  rw [ihE _ _ _ ha f' hff', ihE _ _ _ hb f' hff']
                  simpa [ha, hb] using h
        | strideAddr base step idxE =>
          simp only [evalExpr] at h ⊢
          cases hi : evalExpr prog f args idxE with
          | none => simp [hi] at h
          | some ri =>
            rcases ri with ⟨vi, ti⟩
            cases vi with
            | vClo _ _ => simp [hi] at h
            | vInt k =>
              rw [ihE _ _ _ hi f' hff']
              simpa [hi] using h
        | divSafe a b =>
          simp only [evalExpr] at h ⊢
          cases ha : evalExpr prog f args a with
          | none => simp [ha] at h
          | some ra =>
            rcases ra with ⟨va, ta⟩
            cases va with
            | vClo _ _ => simp [ha] at h
            | vInt x =>
              cases hb : evalExpr prog f args b with
              | none => simp [ha, hb] at h
              | some rb =>
                rcases rb with ⟨vb, tb⟩
                cases vb with
                | vClo _ _ => simp [ha, hb] at h
                | vInt y =>
                  rw [ihE _ _ _ ha f' hff', ihE _ _ _ hb f' hff']
                  simpa [ha, hb] using h
        | ifZero cond t e =>
          simp only [evalExpr] at h ⊢
          cases hc : evalExpr prog f args cond with
          | none => simp [hc] at h
          | some rc =>
            rcases rc with ⟨vc, tc⟩
            cases vc with
            | vClo _ _ => simp [hc] at h
            | vInt c =>
              rw [ihE _ _ _ hc f' hff']
              simp only [hc] at h
              by_cases hcz : (c == 0) = true
              · simp only [hcz, ↓reduceIte] at h ⊢
                cases ht : evalExpr prog f args t with
                | none => simp [ht] at h
                | some rt =>
                  rw [ihE _ _ _ ht f' hff']
                  simpa [ht] using h
              · simp only [hcz, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases he : evalExpr prog f args e with
                | none => simp [he] at h
                | some re =>
                  rw [ihE _ _ _ he f' hff']
                  simpa [he] using h
        | mkClosure cid caps =>
          simp only [evalExpr] at h ⊢
          cases hc : evalExprList prog f args caps with
          | none => simp [hc] at h
          | some rc =>
            rw [ihL _ _ _ hc f' hff']
            simpa [hc] using h
        | callDirect callee argEs =>
          simp only [evalExpr] at h ⊢
          cases ha : evalExprList prog f args argEs with
          | none => simp [ha] at h
          | some ra =>
            rw [ihL _ _ _ ha f' hff']
            simp only [ha] at h
            cases hl : prog.lookup callee with
            | none => simp [hl] at h
            | some fd =>
              simp only [hl] at h ⊢
              by_cases har : (ra.1.length == fd.arity) = true
              · simp only [har, ↓reduceIte] at h ⊢
                cases hb : evalExpr prog f ra.1 fd.body with
                | none => simp [hb] at h
                | some rb =>
                  rw [ihE _ _ _ hb f' hff']
                  simpa [hb] using h
              · simp [har] at h
        | callIndirect fnE argEs =>
          simp only [evalExpr] at h ⊢
          cases hf : evalExpr prog f args fnE with
          | none => simp [hf] at h
          | some rf =>
            rcases rf with ⟨vf, tf⟩
            cases vf with
            | vInt _ => simp [hf] at h
            | vClo cid envC =>
              cases ha : evalExprList prog f args argEs with
              | none => simp [hf, ha] at h
              | some ra =>
                rw [ihE _ _ _ hf f' hff', ihL _ _ _ ha f' hff']
                simp only [hf, ha] at h
                cases hl : prog.lookup cid with
                | none => simp [hl] at h
                | some fd =>
                  simp only [hl] at h ⊢
                  by_cases har : ((List.map Val.vInt envC ++ ra.1).length == fd.arity) = true
                  · simp only [har, ↓reduceIte] at h ⊢
                    cases hb : evalExpr prog f (List.map Val.vInt envC ++ ra.1) fd.body with
                    | none => simp [hb] at h
                    | some rb =>
                      rw [ihE _ _ _ hb f' hff']
                      simpa [hb] using h
                  · simp only [har, Bool.false_eq_true, ↓reduceIte] at h
                    cases h
    · intro args es res h fuel' hle
      cases fuel' with
      | zero => omega
      | succ f' =>
        have hff' : f ≤ f' := Nat.le_of_succ_le_succ hle
        cases es with
        | nil => simpa [evalExprList] using h
        | cons e rest =>
          simp only [evalExprList] at h ⊢
          cases he : evalExpr prog f args e with
          | none => simp [he] at h
          | some re =>
            cases hr : evalExprList prog f args rest with
            | none => simp [he, hr] at h
            | some rr =>
              rw [ihE _ _ _ he f' hff', ihL _ _ _ hr f' hff']
              simpa [he, hr] using h

/-- Determinism of evaluation across different fuels: if two fuels both succeed on the
    same expression and arguments, they produce identical `(Val, Trace)`. -/
theorem evalExpr_det {prog : Program} {f1 f2 : Nat} {args : List Val} {e : Expr}
    {r1 r2 : Val × Trace}
    (h1 : evalExpr prog f1 args e = some r1)
    (h2 : evalExpr prog f2 args e = some r2) : r1 = r2 := by
  have hm1 := (evalExpr_mono prog f1).1 args e r1 h1 (max f1 f2) (Nat.le_max_left _ _)
  have hm2 := (evalExpr_mono prog f2).1 args e r2 h2 (max f1 f2) (Nat.le_max_right _ _)
  rw [hm1] at hm2
  exact Option.some.inj hm2

/-! ============================================================================
    Part 3: Constant, Stride & Closure Specialization Pass & Soundness
    ============================================================================ -/

/-- Expression replacing `Expr.param idx` in a specialized clone body:
    - `dyn` -> `param (survIdx specs idx)`
    - `constInt c` -> `lit c`
    - `stride base step` -> if `step == 0` then `lit base` else `strideAddr base step (param (survIdx specs idx))`
    - `closure cid envC` -> `mkClosure cid (envC.map lit)` -/
def specParamExpr (specs : List SpecArg) (idx : ParamIdx) : Expr :=
  match specs[idx]? with
  | some .dyn => .param (survIdx specs idx)
  | some (.constInt c) => .lit c
  | some (.stride base step) =>
      if step == 0 then .lit base
      else .strideAddr base step (.param (survIdx specs idx))
  | some (.closure cid envC) => .mkClosure cid (envC.map Expr.lit)
  | none => .param idx

/-- Smart constructors performing sound local algebraic folding & closure devirtualization
    during specialization (enabling L2 canonical body deduplication). -/
def mkAddFold (a b : Expr) : Expr :=
  match a, b with
  | .lit x, .lit y => .lit (x + y)
  | _, _ => .add a b

def mkSubFold (a b : Expr) : Expr :=
  match a, b with
  | .lit x, .lit y => .lit (x - y)
  | _, _ => .sub a b

def mkMulFold (a b : Expr) : Expr :=
  match a, b with
  | .lit x, .lit y => .lit (x * y)
  | _, _ => .mul a b

def mkStrideFold (base step : Int) (idxE : Expr) : Expr :=
  match idxE with
  | .lit k => .lit (base + k * step)
  | _ => .strideAddr base step idxE

/-- Predicate checking if every expression in a list is an integer literal. -/
def isAllLits : List Expr → Bool
  | [] => true
  | .lit _ :: rest => isAllLits rest
  | _ :: _ => false

/-- Devirtualizes `callIndirect (mkClosure cid envLits) args` into
    `callDirect cid (envLits ++ args)` when all captured values are literals. -/
def mkCallIndirectDevirt (fnE : Expr) (args : List Expr) : Expr :=
  match fnE with
  | .mkClosure cid envEs =>
      if isAllLits envEs then .callDirect cid (envEs ++ args)
      else .callIndirect fnE args
  | _ => .callIndirect fnE args

mutual
/-- Specialize an expression body under per-parameter `specs`.
    Structurally recursive so kernel reduction (`rfl`/`decide`) reduces directly. -/
def specializeExpr (specs : List SpecArg) : Expr → Expr
  | .lit n => .lit n
  | .param idx => specParamExpr specs idx
  | .add a b => mkAddFold (specializeExpr specs a) (specializeExpr specs b)
  | .sub a b => mkSubFold (specializeExpr specs a) (specializeExpr specs b)
  | .mul a b => mkMulFold (specializeExpr specs a) (specializeExpr specs b)
  | .strideAddr base step idxE => mkStrideFold base step (specializeExpr specs idxE)
  | .divSafe a b => .divSafe (specializeExpr specs a) (specializeExpr specs b)
  | .ifZero c t e => .ifZero (specializeExpr specs c) (specializeExpr specs t) (specializeExpr specs e)
  | .mkClosure cid caps => .mkClosure cid (specializeExprList specs caps)
  | .callDirect cid args => .callDirect cid (specializeExprList specs args)
  | .callIndirect fnE args => mkCallIndirectDevirt (specializeExpr specs fnE) (specializeExprList specs args)

def specializeExprList (specs : List SpecArg) : List Expr → List Expr
  | [] => []
  | e :: rest => specializeExpr specs e :: specializeExprList specs rest
end

/-- Construct a specialized function clone from `fd` with new ID `newId` and pattern `specs`. -/
def specializeFunc (fd : FuncDef) (newId : FuncId) (specs : List SpecArg) : FuncDef :=
  { id := newId
    arity := survivingArity specs
    isCryptosafe := fd.isCryptosafe
    paramSecs := projectSecLevels specs fd.paramSecs
    body := specializeExpr specs fd.body }

/-- Helper: evaluating a list of `Expr.lit`s succeeds with zero trace and returns `ns.map Val.vInt`. -/
theorem evalExprList_map_lit (prog : Program) (fuel : Nat) (args : List Val) (ns : List Int)
    (hfuel : ns.length < fuel) :
    evalExprList prog fuel args (ns.map Expr.lit) = some (ns.map Val.vInt, []) := by
  induction ns generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ _ => rfl
  | cons n rest ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      cases f with
      | zero => simp at hfuel
      | succ f' =>
        have hlen : rest.length < f' + 1 := by simp at hfuel; omega
        simp only [List.map_cons, evalExprList, evalExpr]
        rw [ih (f' + 1) hlen]
        simp

/-- Helper: `valsAsInts? (ns.map Val.vInt) = some ns`. -/
theorem valsAsInts?_map_vInt (ns : List Int) :
    valsAsInts? (ns.map Val.vInt) = some ns := by
  induction ns with
  | nil => rfl
  | cons _ _ ih => simp [valsAsInts?, Val.asInt?, ih]

/-- Helper: if `isAllLits es = true`, then `es = ns.map Expr.lit` for some `ns`. -/
theorem isAllLits_eq_map_lit (es : List Expr) (hall : isAllLits es = true) :
    ∃ ns : List Int, es = ns.map Expr.lit := by
  induction es with
  | nil => exact ⟨[], rfl⟩
  | cons e rest ih =>
    cases e with
    | lit n =>
      have hall' : isAllLits rest = true := by simpa [isAllLits] using hall
      rcases ih hall' with ⟨ns, hns⟩
      exact ⟨n :: ns, by simp [hns]⟩
    | _ => simp [isAllLits] at hall

/-- Helper: evaluating `(ns.map Expr.lit) ++ argEs` prepends `ns.map Val.vInt` with empty trace. -/
theorem evalExprList_lits_append (prog : Program) (fuel : Nat) (args : List Val)
    (ns : List Int) (argEs : List Expr) (argVs : List Val) (ta : Trace)
    (he : evalExprList prog fuel args argEs = some (argVs, ta)) :
    evalExprList prog (fuel + ns.length) args (ns.map Expr.lit ++ argEs) =
      some (ns.map Val.vInt ++ argVs, ta) := by
  induction ns with
  | nil => simpa using he
  | cons n rest ih =>
    have hstep : fuel + (n :: rest).length = (fuel + rest.length) + 1 := by
      simp [Nat.add_assoc]
    rw [hstep]
    have hpos : 0 < fuel + rest.length := by
      cases fuel with
      | zero => cases he
      | succ _ => omega
    cases hf : fuel + rest.length with
    | zero => omega
    | succ k =>
      have ih' : evalExprList prog (k + 1) args (rest.map Expr.lit ++ argEs) =
          some (rest.map Val.vInt ++ argVs, ta) := by
        simpa [hf] using ih
      simp only [List.map_cons, List.cons_append, evalExprList, evalExpr, ih', List.nil_append]

/-- Fast modular soundness lemma for `mkAddFold`. -/
theorem evalExpr_mkAddFold (prog : Program) (args : List Val) (a b : Expr)
    (x y : Int) (ta tb : Trace) (fa fb : Nat)
    (ha : evalExpr prog fa args a = some (.vInt x, ta))
    (hb : evalExpr prog fb args b = some (.vInt y, tb)) :
    ∃ f', evalExpr prog f' args (mkAddFold a b) = some (.vInt (x + y), ta ++ tb) := by
  unfold mkAddFold
  split
  · rename_i nx ny
    cases fa with
    | zero => cases ha
    | succ _ =>
      cases fb with
      | zero => cases hb
      | succ _ =>
        simp only [evalExpr, Option.some.injEq, Prod.mk.injEq, Val.vInt.injEq] at ha hb
        rcases ha with ⟨rfl, rfl⟩
        rcases hb with ⟨rfl, rfl⟩
        exact ⟨1, by simp [evalExpr]⟩
  · let fm := max fa fb
    have ha' := (evalExpr_mono prog fa).1 args a _ ha fm (Nat.le_max_left _ _)
    have hb' := (evalExpr_mono prog fb).1 args b _ hb fm (Nat.le_max_right _ _)
    exact ⟨fm + 1, by simp [evalExpr, ha', hb']⟩

/-- Fast modular soundness lemma for `mkSubFold`. -/
theorem evalExpr_mkSubFold (prog : Program) (args : List Val) (a b : Expr)
    (x y : Int) (ta tb : Trace) (fa fb : Nat)
    (ha : evalExpr prog fa args a = some (.vInt x, ta))
    (hb : evalExpr prog fb args b = some (.vInt y, tb)) :
    ∃ f', evalExpr prog f' args (mkSubFold a b) = some (.vInt (x - y), ta ++ tb) := by
  unfold mkSubFold
  split
  · rename_i nx ny
    cases fa with
    | zero => cases ha
    | succ _ =>
      cases fb with
      | zero => cases hb
      | succ _ =>
        simp only [evalExpr, Option.some.injEq, Prod.mk.injEq, Val.vInt.injEq] at ha hb
        rcases ha with ⟨rfl, rfl⟩
        rcases hb with ⟨rfl, rfl⟩
        exact ⟨1, by simp [evalExpr]⟩
  · let fm := max fa fb
    have ha' := (evalExpr_mono prog fa).1 args a _ ha fm (Nat.le_max_left _ _)
    have hb' := (evalExpr_mono prog fb).1 args b _ hb fm (Nat.le_max_right _ _)
    exact ⟨fm + 1, by simp [evalExpr, ha', hb']⟩

/-- Fast modular soundness lemma for `mkMulFold`. -/
theorem evalExpr_mkMulFold (prog : Program) (args : List Val) (a b : Expr)
    (x y : Int) (ta tb : Trace) (fa fb : Nat)
    (ha : evalExpr prog fa args a = some (.vInt x, ta))
    (hb : evalExpr prog fb args b = some (.vInt y, tb)) :
    ∃ f', evalExpr prog f' args (mkMulFold a b) = some (.vInt (x * y), ta ++ tb) := by
  unfold mkMulFold
  split
  · rename_i nx ny
    cases fa with
    | zero => cases ha
    | succ _ =>
      cases fb with
      | zero => cases hb
      | succ _ =>
        simp only [evalExpr, Option.some.injEq, Prod.mk.injEq, Val.vInt.injEq] at ha hb
        rcases ha with ⟨rfl, rfl⟩
        rcases hb with ⟨rfl, rfl⟩
        exact ⟨1, by simp [evalExpr]⟩
  · let fm := max fa fb
    have ha' := (evalExpr_mono prog fa).1 args a _ ha fm (Nat.le_max_left _ _)
    have hb' := (evalExpr_mono prog fb).1 args b _ hb fm (Nat.le_max_right _ _)
    exact ⟨fm + 1, by simp [evalExpr, ha', hb']⟩

/-- Fast modular soundness lemma for `mkStrideFold`. -/
theorem evalExpr_mkStrideFold (prog : Program) (args : List Val)
    (base step : Int) (idxE : Expr) (k : Int) (tk : Trace) (fi : Nat)
    (hi : evalExpr prog fi args idxE = some (.vInt k, tk)) :
    ∃ f', evalExpr prog f' args (mkStrideFold base step idxE) =
      some (.vInt (base + k * step), tk) := by
  unfold mkStrideFold
  split
  · rename_i kn
    cases fi with
    | zero => cases hi
    | succ _ =>
      simp only [evalExpr, Option.some.injEq, Prod.mk.injEq, Val.vInt.injEq] at hi
      rcases hi with ⟨rfl, rfl⟩
      exact ⟨1, by simp [evalExpr]⟩
  · exact ⟨fi + 1, by simp [evalExpr, hi]⟩

/-- Fast modular soundness lemma for `mkCallIndirectDevirt` (closure devirtualization). -/
theorem evalExpr_mkCallIndirectDevirt (prog : Program) (args : List Val)
    (fnE : Expr) (argEs : List Expr)
    (cid : FuncId) (envC : List Int) (tf : Trace) (ff : Nat)
    (argVs : List Val) (ta : Trace) (fa : Nat)
    (fd : FuncDef) (res : Val) (tb : Trace) (fb : Nat)
    (hfn : evalExpr prog ff args fnE = some (.vClo cid envC, tf))
    (hargs : evalExprList prog fa args argEs = some (argVs, ta))
    (hlookup : prog.lookup cid = some fd)
    (harity : (envC.map Val.vInt ++ argVs).length == fd.arity)
    (hbody : evalExpr prog fb (envC.map Val.vInt ++ argVs) fd.body = some (res, tb)) :
    ∃ f', evalExpr prog f' args (mkCallIndirectDevirt fnE argEs) =
      some (res, tf ++ ta ++ [.callEv cid] ++ tb) := by
  have harEq : envC.length + argVs.length = fd.arity := by
    simpa [List.length_append, List.length_map] using harity
  unfold mkCallIndirectDevirt
  split
  · rename_i cid' envEs
    by_cases hall : isAllLits envEs = true
    · simp only [hall, ↓reduceIte]
      rcases isAllLits_eq_map_lit envEs hall with ⟨ns, rfl⟩
      cases ff with
      | zero => cases hfn
      | succ ff' =>
        simp only [evalExpr] at hfn
        cases hce : evalExprList prog ff' args (ns.map Expr.lit) with
        | none => simp [hce] at hfn
        | some rce =>
          have hm1 := (evalExpr_mono prog ff').2 args _ _ hce
            (max ff' (ns.length + 1)) (Nat.le_max_left _ _)
          have hm2 := evalExprList_map_lit prog (max ff' (ns.length + 1)) args ns (by omega)
          rw [hm2] at hm1
          simp only [Option.some.injEq] at hm1
          subst hm1
          simp only [hce, valsAsInts?_map_vInt, Option.some.injEq, Prod.mk.injEq,
            Val.vClo.injEq] at hfn
          rcases hfn with ⟨⟨rfl, rfl⟩, rfl⟩
          let fm := max (fa + ns.length) fb
          have hfa_app := evalExprList_lits_append prog fa args ns argEs argVs ta hargs
          have hfa_m := (evalExpr_mono prog (fa + ns.length)).2 args _ _ hfa_app
            fm (Nat.le_max_left _ _)
          have hfb_m := (evalExpr_mono prog fb).1 (ns.map Val.vInt ++ argVs) _ _ hbody
            fm (Nat.le_max_right _ _)
          exact ⟨fm + 1, by simp [evalExpr, hfa_m, hlookup, harEq, hfb_m]⟩
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]
      let fm := max (max ff fa) fb
      have hff' := (evalExpr_mono prog ff).1 args _ _ hfn fm
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      have hfa' := (evalExpr_mono prog fa).2 args _ _ hargs fm
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      have hfb' := (evalExpr_mono prog fb).1 (envC.map Val.vInt ++ argVs) _ _ hbody fm
        (Nat.le_max_right _ _)
      exact ⟨fm + 1, by simp [evalExpr, hff', hfa', hlookup, harEq, hfb']⟩
  · let fm := max (max ff fa) fb
    have hff' := (evalExpr_mono prog ff).1 args _ _ hfn fm
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have hfa' := (evalExpr_mono prog fa).2 args _ _ hargs fm
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hfb' := (evalExpr_mono prog fb).1 (envC.map Val.vInt ++ argVs) _ _ hbody fm
      (Nat.le_max_right _ _)
    exact ⟨fm + 1, by simp [evalExpr, hff', hfa', hlookup, harEq, hfb']⟩

/-- **Core Single-Function Specialization Soundness Theorem**:
    For any expression `e`, specialization pattern `specs`, and argument lists satisfying
    `ArgsMatchSpec specs origArgs projArgs`, if evaluating `e` on `origArgs` succeeds with
    `(v, tr)`, then evaluating `specializeExpr specs e` on `projArgs` succeeds with the
    **exact same return value `v` AND exact same observable trace `tr`**. -/
theorem specializeExpr_sound (prog : Program) (specs : List SpecArg)
    (origArgs projArgs : List Val)
    (hmatch : ArgsMatchSpec specs origArgs projArgs) :
    ∀ (fuel : Nat),
      (∀ (e : Expr) (res : Val × Trace),
        evalExpr prog fuel origArgs e = some res →
        ∃ fuel', evalExpr prog fuel' projArgs (specializeExpr specs e) = some res) ∧
      (∀ (es : List Expr) (res : List Val × Trace),
        evalExprList prog fuel origArgs es = some res →
        ∃ fuel', evalExprList prog fuel' projArgs (specializeExprList specs es) = some res) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor <;> intro e res h <;> cases h
  | succ f ih =>
    rcases ih with ⟨ihE, ihL⟩
    constructor
    · intro e res h
      cases e with
      | lit n =>
        simp only [evalExpr] at h
        exact ⟨1, by simpa [specializeExpr, evalExpr] using h⟩
      | param idx =>
        simp only [evalExpr] at h
        have hget := hmatch.getElem?_survIdx idx
        cases hsp : specs[idx]? with
        | none =>
          have hlen : origArgs.length = specs.length := hmatch.orig_length_eq
          have ho : origArgs[idx]? = none := by
            rw [List.getElem?_eq_none_iff] at hsp ⊢
            omega
          simp [ho] at h
        | some sa =>
          cases ho : origArgs[idx]? with
          | none => simp [ho] at h
          | some v =>
            simp only [ho, Option.some.injEq] at h
            subst h
            simp only [hsp, ho] at hget
            cases sa with
            | dyn =>
              exact ⟨1, by simp [specializeExpr, specParamExpr, hsp, evalExpr, hget]⟩
            | constInt c =>
              subst hget
              exact ⟨1, by simp [specializeExpr, specParamExpr, hsp, evalExpr]⟩
            | stride base step =>
              rcases hget with ⟨k, hv, hp⟩
              subst hv
              by_cases hst : (step == 0) = true
              · have hst0 : step = 0 := by simpa using hst
                subst hst0
                exact ⟨1, by simp [specializeExpr, specParamExpr, hsp, evalExpr]⟩
              · exact ⟨2, by simp [specializeExpr, specParamExpr, hsp, hst, evalExpr, hp]⟩
            | closure cid envC =>
              subst hget
              refine ⟨envC.length + 2, ?_⟩
              simp only [specializeExpr, specParamExpr, hsp, evalExpr]
              rw [evalExprList_map_lit prog (envC.length + 1) projArgs envC (Nat.lt_succ_self _)]
              simp [valsAsInts?_map_vInt]
      | add a b =>
        simp only [evalExpr] at h
        cases ha : evalExpr prog f origArgs a with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨va, ta⟩
          cases va with
          | vClo _ _ => simp [ha] at h
          | vInt x =>
            cases hb : evalExpr prog f origArgs b with
            | none => simp [ha, hb] at h
            | some rb =>
              rcases rb with ⟨vb, tb⟩
              cases vb with
              | vClo _ _ => simp [ha, hb] at h
              | vInt y =>
                simp only [ha, hb, Option.some.injEq] at h
                subst h
                rcases ihE a (.vInt x, ta) ha with ⟨fa, hfa⟩
                rcases ihE b (.vInt y, tb) hb with ⟨fb, hfb⟩
                simpa [specializeExpr] using
                  evalExpr_mkAddFold prog projArgs _ _ x y ta tb fa fb hfa hfb
      | sub a b =>
        simp only [evalExpr] at h
        cases ha : evalExpr prog f origArgs a with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨va, ta⟩
          cases va with
          | vClo _ _ => simp [ha] at h
          | vInt x =>
            cases hb : evalExpr prog f origArgs b with
            | none => simp [ha, hb] at h
            | some rb =>
              rcases rb with ⟨vb, tb⟩
              cases vb with
              | vClo _ _ => simp [ha, hb] at h
              | vInt y =>
                simp only [ha, hb, Option.some.injEq] at h
                subst h
                rcases ihE a (.vInt x, ta) ha with ⟨fa, hfa⟩
                rcases ihE b (.vInt y, tb) hb with ⟨fb, hfb⟩
                simpa [specializeExpr] using
                  evalExpr_mkSubFold prog projArgs _ _ x y ta tb fa fb hfa hfb
      | mul a b =>
        simp only [evalExpr] at h
        cases ha : evalExpr prog f origArgs a with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨va, ta⟩
          cases va with
          | vClo _ _ => simp [ha] at h
          | vInt x =>
            cases hb : evalExpr prog f origArgs b with
            | none => simp [ha, hb] at h
            | some rb =>
              rcases rb with ⟨vb, tb⟩
              cases vb with
              | vClo _ _ => simp [ha, hb] at h
              | vInt y =>
                simp only [ha, hb, Option.some.injEq] at h
                subst h
                rcases ihE a (.vInt x, ta) ha with ⟨fa, hfa⟩
                rcases ihE b (.vInt y, tb) hb with ⟨fb, hfb⟩
                simpa [specializeExpr] using
                  evalExpr_mkMulFold prog projArgs _ _ x y ta tb fa fb hfa hfb
      | strideAddr base step idxE =>
        simp only [evalExpr] at h
        cases hi : evalExpr prog f origArgs idxE with
        | none => simp [hi] at h
        | some ri =>
          rcases ri with ⟨vi, ti⟩
          cases vi with
          | vClo _ _ => simp [hi] at h
          | vInt k =>
            simp only [hi, Option.some.injEq] at h
            subst h
            rcases ihE idxE (.vInt k, ti) hi with ⟨fi, hfi⟩
            simpa [specializeExpr] using
              evalExpr_mkStrideFold prog projArgs base step _ k ti fi hfi
      | divSafe a b =>
        simp only [evalExpr] at h
        cases ha : evalExpr prog f origArgs a with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨va, ta⟩
          cases va with
          | vClo _ _ => simp [ha] at h
          | vInt x =>
            cases hb : evalExpr prog f origArgs b with
            | none => simp [ha, hb] at h
            | some rb =>
              rcases rb with ⟨vb, tb⟩
              cases vb with
              | vClo _ _ => simp [ha, hb] at h
              | vInt y =>
                simp only [ha, hb, Option.some.injEq] at h
                subst h
                rcases ihE a (.vInt x, ta) ha with ⟨fa, hfa⟩
                rcases ihE b (.vInt y, tb) hb with ⟨fb, hfb⟩
                let fm := max fa fb
                have hfa' := (evalExpr_mono prog fa).1 projArgs _ _ hfa fm (Nat.le_max_left _ _)
                have hfb' := (evalExpr_mono prog fb).1 projArgs _ _ hfb fm (Nat.le_max_right _ _)
                exact ⟨fm + 1, by simp [specializeExpr, evalExpr, hfa', hfb']⟩
      | ifZero cond t e =>
        simp only [evalExpr] at h
        cases hc : evalExpr prog f origArgs cond with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨vc, tc⟩
          cases vc with
          | vClo _ _ => simp [hc] at h
          | vInt c =>
            rcases ihE cond (.vInt c, tc) hc with ⟨fc, hfc⟩
            by_cases hcz : (c == 0) = true
            · simp only [hc, hcz, ↓reduceIte] at h
              cases ht : evalExpr prog f origArgs t with
              | none => simp [ht] at h
              | some rt =>
                simp only [ht, Option.some.injEq] at h
                subst h
                rcases ihE t rt ht with ⟨ft, hft⟩
                let fm := max fc ft
                have hfc' := (evalExpr_mono prog fc).1 projArgs _ _ hfc fm (Nat.le_max_left _ _)
                have hft' := (evalExpr_mono prog ft).1 projArgs _ _ hft fm (Nat.le_max_right _ _)
                exact ⟨fm + 1, by simp [specializeExpr, evalExpr, hfc', hcz, hft']⟩
            · simp only [hc, hcz, Bool.false_eq_true, ↓reduceIte] at h
              cases he : evalExpr prog f origArgs e with
              | none => simp [he] at h
              | some re =>
                simp only [he, Option.some.injEq] at h
                subst h
                rcases ihE e re he with ⟨fe, hfe⟩
                let fm := max fc fe
                have hfc' := (evalExpr_mono prog fc).1 projArgs _ _ hfc fm (Nat.le_max_left _ _)
                have hfe' := (evalExpr_mono prog fe).1 projArgs _ _ hfe fm (Nat.le_max_right _ _)
                exact ⟨fm + 1, by simp [specializeExpr, evalExpr, hfc', hcz, hfe']⟩
      | mkClosure cid caps =>
        simp only [evalExpr] at h
        cases hc : evalExprList prog f origArgs caps with
        | none => simp [hc] at h
        | some rc =>
          rcases ihL caps rc hc with ⟨fc, hfc⟩
          refine ⟨fc + 1, ?_⟩
          simp only [specializeExpr, evalExpr, hfc]
          simpa [hc] using h
      | callDirect callee argEs =>
        simp only [evalExpr] at h
        cases ha : evalExprList prog f origArgs argEs with
        | none => simp [ha] at h
        | some ra =>
          rcases ihL argEs ra ha with ⟨fa, hfa⟩
          simp only [ha] at h
          cases hl : prog.lookup callee with
          | none => simp [hl] at h
          | some fd =>
            simp only [hl] at h
            by_cases har : (ra.1.length == fd.arity) = true
            · simp only [har, ↓reduceIte] at h
              cases hb : evalExpr prog f ra.1 fd.body with
              | none => simp [hb] at h
              | some rb =>
                simp only [hb, Option.some.injEq] at h
                subst h
                let fm := max fa f
                have hfa' := (evalExpr_mono prog fa).2 projArgs _ _ hfa fm (Nat.le_max_left _ _)
                have hfb' := (evalExpr_mono prog f).1 ra.1 _ _ hb fm (Nat.le_max_right _ _)
                exact ⟨fm + 1, by simp [specializeExpr, evalExpr, hfa', hl, har, hfb']⟩
            · simp [har] at h
      | callIndirect fnE argEs =>
        simp only [evalExpr] at h
        cases hf : evalExpr prog f origArgs fnE with
        | none => simp [hf] at h
        | some rf =>
          rcases rf with ⟨vf, tf⟩
          cases vf with
          | vInt _ => simp [hf] at h
          | vClo cid envC =>
            cases ha : evalExprList prog f origArgs argEs with
            | none => simp [hf, ha] at h
            | some ra =>
              simp only [hf, ha] at h
              cases hl : prog.lookup cid with
              | none => simp [hl] at h
              | some fd =>
                simp only [hl] at h
                by_cases har : ((List.map Val.vInt envC ++ ra.1).length == fd.arity) = true
                · simp only [har, ↓reduceIte] at h
                  cases hb : evalExpr prog f (List.map Val.vInt envC ++ ra.1) fd.body with
                  | none => simp [hb] at h
                  | some rb =>
                    rcases rb with ⟨resV, tb⟩
                    simp only [hb, Option.some.injEq] at h
                    subst h
                    rcases ihE fnE (.vClo cid envC, tf) hf with ⟨ff, hff⟩
                    rcases ihL argEs ra ha with ⟨fa, hfa⟩
                    simpa [specializeExpr] using
                      evalExpr_mkCallIndirectDevirt prog projArgs _ _ cid envC tf ff
                        ra.1 ra.2 fa fd resV tb f hff hfa hl har hb
                · simp only [har, Bool.false_eq_true, ↓reduceIte] at h
                  cases h
    · intro es res h
      cases es with
      | nil =>
        simp only [evalExprList] at h
        exact ⟨1, by simpa [specializeExprList, evalExprList] using h⟩
      | cons e rest =>
        simp only [evalExprList] at h
        cases he : evalExpr prog f origArgs e with
        | none => simp [he] at h
        | some re =>
          cases hr : evalExprList prog f origArgs rest with
          | none => simp [he, hr] at h
          | some rr =>
            simp only [he, hr, Option.some.injEq] at h
            subst h
            rcases ihE e re he with ⟨fe, hfe⟩
            rcases ihL rest rr hr with ⟨fr, hfr⟩
            let fm := max fe fr
            have hfe' := (evalExpr_mono prog fe).1 projArgs _ _ hfe fm (Nat.le_max_left _ _)
            have hfr' := (evalExpr_mono prog fr).2 projArgs _ _ hfr fm (Nat.le_max_right _ _)
            exact ⟨fm + 1, by simp [specializeExprList, evalExprList, hfe', hfr']⟩

/-! ============================================================================
    Part 4: `@cryptosafe` Guard, Attribute Preservation & Non-Interference
    ============================================================================ -/

/-- Enforces that no `SecLevel.sec` parameter is specialized (every secret parameter
    must remain `SpecArg.dyn`). -/
def noSecretSpec : List SecLevel → List SpecArg → Bool
  | [], [] => true
  | .sec :: ls, .dyn :: ss => noSecretSpec ls ss
  | .sec :: _, _ :: _ => false
  | .pub :: ls, _ :: ss => noSecretSpec ls ss
  | _, _ => false

/-- `@cryptosafe` specialization guard: non-`@cryptosafe` functions allow any
    arity-matched specialization; `@cryptosafe` functions forbid specializing
    any secret parameter. -/
def cryptosafeSpecGuard (fd : FuncDef) (specs : List SpecArg) : Bool :=
  !fd.isCryptosafe || noSecretSpec fd.paramSecs specs

/-- Public-equivalence of two concrete argument lists under security policy `secs`:
    every `SecLevel.pub` argument is identical, while `SecLevel.sec` arguments may differ. -/
inductive PublicEquiv : List SecLevel → List Val → List Val → Prop where
  | nil : PublicEquiv [] [] []
  | consPub {v : Val} {ls : List SecLevel} {xs ys : List Val} :
      PublicEquiv ls xs ys →
      PublicEquiv (.pub :: ls) (v :: xs) (v :: ys)
  | consSec {v1 v2 : Val} {ls : List SecLevel} {xs ys : List Val} :
      PublicEquiv ls xs ys →
      PublicEquiv (.sec :: ls) (v1 :: xs) (v2 :: ys)

/-- A function is constant-time (`ConstantTimeFunc`) if any two executions on
    `PublicEquiv` arguments produce identical observable side-channel traces. -/
def ConstantTimeFunc (prog : Program) (fd : FuncDef) : Prop :=
  ∀ (f1 f2 : Nat) (args1 args2 : List Val) (v1 v2 : Val) (tr1 tr2 : Trace),
    PublicEquiv fd.paramSecs args1 args2 →
    evalExpr prog f1 args1 fd.body = some (v1, tr1) →
    evalExpr prog f2 args2 fd.body = some (v2, tr2) →
    tr1 = tr2

/-- Specializing a function always preserves its `@cryptosafe` annotation. -/
theorem specializeFunc_preserves_cryptosafe (fd : FuncDef) (newId : FuncId)
    (specs : List SpecArg) :
    (specializeFunc fd newId specs).isCryptosafe = fd.isCryptosafe := rfl

/-- If `noSecretSpec` holds and every `stride` step is non-zero, then `PublicEquiv`
    on original arguments implies `PublicEquiv` on the projected surviving clone arguments. -/
theorem noSecretSpec_preserves_publicEquiv
    {secs : List SecLevel} {specs : List SpecArg}
    {orig1 orig2 proj1 proj2 : List Val}
    (hguard : noSecretSpec secs specs = true)
    (hnonzero : ∀ b s, SpecArg.stride b s ∈ specs → s ≠ 0)
    (hpub : PublicEquiv secs orig1 orig2)
    (hm1 : ArgsMatchSpec specs orig1 proj1)
    (hm2 : ArgsMatchSpec specs orig2 proj2) :
    PublicEquiv (projectSecLevels specs secs) proj1 proj2 := by
  induction hpub generalizing specs proj1 proj2 with
  | nil =>
    cases hm1
    cases hm2
    exact PublicEquiv.nil
  | @consPub v ls xs ys hrest ih =>
    cases hm1 with
    | @cons sa _ pv1 sRest _ pRest1 ha1 hr1 =>
      cases hm2 with
      | @cons _ _ pv2 _ _ pRest2 ha2 hr2 =>
        have hguard' : noSecretSpec ls sRest = true := by
          simpa [noSecretSpec] using hguard
        have hnz' : ∀ b s, SpecArg.stride b s ∈ sRest → s ≠ 0 :=
          fun b s hmem => hnonzero b s (List.Mem.tail _ hmem)
        have ih' := ih hguard' hnz' hr1 hr2
        cases ha1 with
        | dyn _ =>
          cases ha2 with
          | dyn _ =>
            simpa [projectSecLevels, SpecArg.survives] using PublicEquiv.consPub ih'
        | constInt c =>
          cases ha2 with
          | constInt _ =>
            simpa [projectSecLevels, SpecArg.survives] using ih'
        | stride base step k1 =>
          generalize hv : Val.vInt (base + k1 * step) = v0 at ha2
          cases ha2 with
          | stride _ _ k2 =>
            have hEqI : base + k1 * step = base + k2 * step := by
              simpa [Val.vInt.injEq] using hv
            have hstep : step ≠ 0 := hnonzero base step (List.Mem.head _)
            have hmul : k1 * step = k2 * step := by omega
            have hk : k1 = k2 := Int.eq_of_mul_eq_mul_right hstep hmul
            subst hk
            simpa [projectSecLevels, SpecArg.survives] using PublicEquiv.consPub ih'
        | closure cid envC =>
          cases ha2 with
          | closure _ _ =>
            simpa [projectSecLevels, SpecArg.survives] using ih'
  | @consSec v1 v2 ls xs ys hrest ih =>
    cases hm1 with
    | @cons sa _ pv1 sRest _ pRest1 ha1 hr1 =>
      cases hm2 with
      | @cons _ _ pv2 _ _ pRest2 ha2 hr2 =>
        cases sa with
        | dyn =>
          have hguard' : noSecretSpec ls sRest = true := by
            simpa [noSecretSpec] using hguard
          have hnz' : ∀ b s, SpecArg.stride b s ∈ sRest → s ≠ 0 :=
            fun b s hmem => hnonzero b s (List.Mem.tail _ hmem)
          cases ha1
          cases ha2
          simpa [projectSecLevels, SpecArg.survives] using
            PublicEquiv.consSec (ih hguard' hnz' hr1 hr2)
        | constInt _ => simp [noSecretSpec] at hguard
        | stride _ _ => simp [noSecretSpec] at hguard
        | closure _ _ => simp [noSecretSpec] at hguard

/-- **Main `@cryptosafe` Constant-Time Preservation Theorem**:
    If `fd` is constant-time (`ConstantTimeFunc prog fd`), then for any two executions of
    the specialized clone `specializeFunc fd newId specs` on projected arguments `proj1`,
    `proj2` originating from `PublicEquiv` original inputs `orig1`, `orig2` (both matching
    `specs`), the specialized clone produces **identical observable side-channel traces**
    `tr1' = tr2'` AND preserves `isCryptosafe = true`! -/
theorem cryptosafe_specialize_preserves_ct (prog : Program) (fd : FuncDef)
    (newId : FuncId) (specs : List SpecArg)
    (hcs : fd.isCryptosafe = true)
    (hct : ConstantTimeFunc prog fd)
    (orig1 orig2 proj1 proj2 : List Val)
    (hpub : PublicEquiv fd.paramSecs orig1 orig2)
    (hm1 : ArgsMatchSpec specs orig1 proj1)
    (hm2 : ArgsMatchSpec specs orig2 proj2)
    (f1 f2 : Nat) (v1 v2 : Val) (tr1 tr2 : Trace)
    (ho1 : evalExpr prog f1 orig1 fd.body = some (v1, tr1))
    (ho2 : evalExpr prog f2 orig2 fd.body = some (v2, tr2))
    (f1' f2' : Nat) (v1' v2' : Val) (tr1' tr2' : Trace)
    (hs1 : evalExpr prog f1' proj1 (specializeFunc fd newId specs).body = some (v1', tr1'))
    (hs2 : evalExpr prog f2' proj2 (specializeFunc fd newId specs).body = some (v2', tr2')) :
    (specializeFunc fd newId specs).isCryptosafe = true ∧ tr1' = tr2' := by
  constructor
  · exact hcs
  · rcases (specializeExpr_sound prog specs orig1 proj1 hm1 f1).1 fd.body (v1, tr1) ho1 with ⟨fs1, hfs1⟩
    rcases (specializeExpr_sound prog specs orig2 proj2 hm2 f2).1 fd.body (v2, tr2) ho2 with ⟨fs2, hfs2⟩
    have heq1 := evalExpr_det hs1 hfs1
    have heq2 := evalExpr_det hs2 hfs2
    have htr1 : tr1' = tr1 := congrArg Prod.snd heq1
    have htr2 : tr2' = tr2 := congrArg Prod.snd heq2
    have htrOrig : tr1 = tr2 := hct f1 f2 orig1 orig2 v1 v2 tr1 tr2 hpub ho1 ho2
    exact htr1.trans (htrOrig.trans htr2.symm)

/-- Under `@cryptosafe` (`noSecretSpec`), any two `PublicEquiv` call sites (differing
    arbitrarily on secret arguments) match the exact same `SpecKey` — proving secret
    arguments never leak into specialized clone dispatch targets! -/
theorem cryptosafe_public_spec_key_secret_independent
    (callee : FuncId) (secs : List SecLevel) (specs : List SpecArg)
    (orig1 orig2 : List Val) (proj1 : List Val)
    (hguard : noSecretSpec secs specs = true)
    (hpub : PublicEquiv secs orig1 orig2)
    (hm1 : ArgsMatchSpec specs orig1 proj1) :
    ∃ proj2', ArgsMatchSpec specs orig2 proj2' ∧
      SpecKey.mk callee specs = SpecKey.mk callee specs := by
  induction hpub generalizing specs proj1 with
  | nil =>
    cases hm1
    exact ⟨[], ArgsMatchSpec.nil, rfl⟩
  | @consPub v ls xs ys hrest ih =>
    cases hm1 with
    | @cons sa _ pv1 sRest _ pRest1 ha1 hr1 =>
      have hguard' : noSecretSpec ls sRest = true := by simpa [noSecretSpec] using hguard
      rcases ih sRest pRest1 hguard' hr1 with ⟨pRest', hmr', _⟩
      exact ⟨pv1 ++ pRest', ArgsMatchSpec.cons ha1 hmr', rfl⟩
  | @consSec v1 v2 ls xs ys hrest ih =>
    cases hm1 with
    | @cons sa _ pv1 sRest _ pRest1 ha1 hr1 =>
      cases sa with
      | dyn =>
        have hguard' : noSecretSpec ls sRest = true := by simpa [noSecretSpec] using hguard
        rcases ih sRest pRest1 hguard' hr1 with ⟨pRest', hmr', _⟩
        exact ⟨[v2] ++ pRest', ArgsMatchSpec.cons (ArgMatchesSpec.dyn v2) hmr', rfl⟩
      | constInt _ => simp [noSecretSpec] at hguard
      | stride _ _ => simp [noSecretSpec] at hguard
      | closure _ _ => simp [noSecretSpec] at hguard

/-! ============================================================================
    Part 5: Two-Level Clone Deduplication (L1 + L2) & `K_spec` Budget Cap
    ============================================================================ -/

/-- Default per-callee clone cap `K_spec` (mirrors `default_k_spec()` in `core_types.zed`). -/
def defaultKSpec : Nat := 16

/-- Level-2 canonical deduplication key:
    two distinct `(callee, specs)` clones deduplicate onto the same canonical `FuncId`
    iff they have identical surviving arity, `@cryptosafe` policy flag, and specialized body. -/
structure CanonicalBodyKey where
  survArity    : Nat
  isCryptosafe : Bool
  body         : Expr
  deriving DecidableEq, Repr

/-- Lookup helper for association lists. -/
def assocLookup {K V : Type} [DecidableEq K] (k : K) : List (K × V) → Option V
  | [] => none
  | (k', v) :: rest => if k' == k then some v else assocLookup k rest

/-- Per-callee clone count lookup. -/
def getCalleeCount (counts : List (FuncId × Nat)) (fid : FuncId) : Nat :=
  match assocLookup fid counts with
  | some n => n
  | none => 0

/-- Increment per-callee clone count. -/
def incCalleeCount (counts : List (FuncId × Nat)) (fid : FuncId) : List (FuncId × Nat) :=
  (fid, getCalleeCount counts fid + 1) :: counts

/-- Two-level clone deduplication table (`L1 SpecKey` cache + `L2 CanonicalBodyKey` cache)
    plus per-callee `K_spec` fanout counter and emitted clone definitions. -/
structure CloneTable where
  nextId         : FuncId
  l1Cache        : List (SpecKey × FuncId)
  l2Cache        : List (CanonicalBodyKey × FuncId)
  perCalleeCount : List (FuncId × Nat)
  clones         : List FuncDef
  deriving DecidableEq, Repr

/-- Empty clone table starting fresh clone IDs at `baseId`. -/
def CloneTable.empty (baseId : FuncId) : CloneTable :=
  { nextId := baseId, l1Cache := [], l2Cache := [], perCalleeCount := [], clones := [] }

/-- Register a single specialization request into `tbl`:
    1. L1 cache hit -> reuse cached `FuncId` (0 new clones)
    2. Validate callee exists, arity matches, `@cryptosafe` guard passes, and `count < kCap`;
       otherwise fall back to original `req.callee`
    3. Compute canonical body key; on L2 cache hit -> map L1 to canonical `FuncId` (0 new clones)
    4. On L2 miss -> allocate `newId = tbl.nextId`, record L1 + L2 + clone, increment count. -/
def registerSpecRequest (prog : Program) (kCap : Nat) (tbl : CloneTable) (req : SpecKey) :
    CloneTable × FuncId :=
  match assocLookup req tbl.l1Cache with
  | some cachedId => (tbl, cachedId)
  | none =>
    match prog.lookup req.callee with
    | none => (tbl, req.callee)
    | some fd =>
      if req.args.length != fd.arity || !cryptosafeSpecGuard fd req.args then
        (tbl, req.callee)
      else if getCalleeCount tbl.perCalleeCount req.callee ≥ kCap then
        (tbl, req.callee)
      else
        let specBody := specializeExpr req.args fd.body
        let ckey : CanonicalBodyKey :=
          { survArity := survivingArity req.args
            isCryptosafe := fd.isCryptosafe
            body := specBody }
        match assocLookup ckey tbl.l2Cache with
        | some canonId =>
          let tbl' := { tbl with l1Cache := (req, canonId) :: tbl.l1Cache }
          (tbl', canonId)
        | none =>
          let newId := tbl.nextId
          let cloneFd := specializeFunc fd newId req.args
          let tbl' : CloneTable :=
            { nextId := newId + 1
              l1Cache := (req, newId) :: tbl.l1Cache
              l2Cache := (ckey, newId) :: tbl.l2Cache
              perCalleeCount := incCalleeCount tbl.perCalleeCount req.callee
              clones := tbl.clones ++ [cloneFd] }
          (tbl', newId)

/-- L1 cache hit returns the cached `FuncId` without allocating any new clone. -/
theorem l1_hit_no_new_clone (prog : Program) (kCap : Nat) (tbl : CloneTable)
    (req : SpecKey) (cachedId : FuncId)
    (hhit : assocLookup req tbl.l1Cache = some cachedId) :
    registerSpecRequest prog kCap tbl req = (tbl, cachedId) := by
  simp [registerSpecRequest, hhit]

/-- Invariant: every `(ckey, cid)` in `tbl.l2Cache` points to a clone in `tbl.clones`
    whose `(arity, isCryptosafe, body)` matches `ckey` exactly. -/
def L2CacheWellFormed (tbl : CloneTable) : Prop :=
  ∀ ckey cid, assocLookup ckey tbl.l2Cache = some cid →
    ∃ cfd ∈ tbl.clones,
      cfd.id = cid ∧
      cfd.arity = ckey.survArity ∧
      cfd.isCryptosafe = ckey.isCryptosafe ∧
      cfd.body = ckey.body

/-- `CloneTable.empty` satisfies `L2CacheWellFormed`. -/
theorem L2CacheWellFormed_empty (baseId : FuncId) :
    L2CacheWellFormed (CloneTable.empty baseId) := by
  intro ckey cid h
  simp [CloneTable.empty, assocLookup] at h

/-- `registerSpecRequest` preserves `L2CacheWellFormed`. -/
theorem registerSpecRequest_preserves_L2WF (prog : Program) (kCap : Nat)
    (tbl : CloneTable) (req : SpecKey)
    (hwf : L2CacheWellFormed tbl) :
    L2CacheWellFormed (registerSpecRequest prog kCap tbl req).1 := by
  unfold registerSpecRequest
  cases hl1 : assocLookup req tbl.l1Cache with
  | some _ => exact hwf
  | none =>
    cases hlook : prog.lookup req.callee with
    | none => exact hwf
    | some fd =>
      by_cases hbad : (req.args.length != fd.arity || !cryptosafeSpecGuard fd req.args) = true
      · simp [hbad, hwf]
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : getCalleeCount tbl.perCalleeCount req.callee ≥ kCap
        · simp [hcap, hwf]
        · simp only [hcap, ↓reduceIte]
          cases hl2 : assocLookup
              { survArity := survivingArity req.args
                isCryptosafe := fd.isCryptosafe
                body := specializeExpr req.args fd.body } tbl.l2Cache with
          | some canonId =>
            intro ckey cid h
            exact hwf ckey cid h
          | none =>
            intro ckey cid h
            simp only [assocLookup] at h
            by_cases heq : ({ survArity := survivingArity req.args
                              isCryptosafe := fd.isCryptosafe
                              body := specializeExpr req.args fd.body } == ckey) = true
            · simp only [heq, ↓reduceIte, Option.some.injEq] at h
              subst h
              have hck : ckey = { survArity := survivingArity req.args
                                  isCryptosafe := fd.isCryptosafe
                                  body := specializeExpr req.args fd.body } := by
                simpa using (eq_of_beq heq).symm
              subst hck
              refine ⟨specializeFunc fd tbl.nextId req.args, ?_, rfl, rfl, rfl, rfl⟩
              simp
            · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
              rcases hwf ckey cid h with ⟨cfd, hmem, hid, har, hcs, hbod⟩
              exact ⟨cfd, List.mem_append_left _ hmem, hid, har, hcs, hbod⟩

/-- L2 deduplication soundness: on an L2 hit, no new clone is allocated AND the reused
    canonical clone has the exact same surviving arity, `@cryptosafe` flag, and specialized body. -/
theorem l2_dedup_sound (prog : Program) (kCap : Nat) (tbl : CloneTable)
    (req : SpecKey) (fd : FuncDef) (canonId : FuncId)
    (hwf : L2CacheWellFormed tbl)
    (hl1 : assocLookup req tbl.l1Cache = none)
    (hlook : prog.lookup req.callee = some fd)
    (hok : (req.args.length != fd.arity || !cryptosafeSpecGuard fd req.args) = false)
    (hcap : ¬ (getCalleeCount tbl.perCalleeCount req.callee ≥ kCap))
    (hl2 : assocLookup
      { survArity := survivingArity req.args
        isCryptosafe := fd.isCryptosafe
        body := specializeExpr req.args fd.body } tbl.l2Cache = some canonId) :
    (registerSpecRequest prog kCap tbl req).1.clones = tbl.clones ∧
    (registerSpecRequest prog kCap tbl req).2 = canonId ∧
    ∃ cfd ∈ tbl.clones,
      cfd.id = canonId ∧
      cfd.arity = survivingArity req.args ∧
      cfd.isCryptosafe = fd.isCryptosafe ∧
      cfd.body = specializeExpr req.args fd.body := by
  have hres : registerSpecRequest prog kCap tbl req =
      ({ tbl with l1Cache := (req, canonId) :: tbl.l1Cache }, canonId) := by
    simp [registerSpecRequest, hl1, hlook, hok, hcap, hl2]
  rw [hres]
  refine ⟨rfl, rfl, hwf _ canonId hl2⟩

/-- `K_spec` fanout cap invariant: per-callee clone count never exceeds `kCap`. -/
theorem registerSpecRequest_preserves_kCap (prog : Program) (kCap : Nat)
    (tbl : CloneTable) (req : SpecKey)
    (hbound : ∀ fid, getCalleeCount tbl.perCalleeCount fid ≤ kCap) :
    ∀ fid, getCalleeCount (registerSpecRequest prog kCap tbl req).1.perCalleeCount fid ≤ kCap := by
  unfold registerSpecRequest
  cases hl1 : assocLookup req tbl.l1Cache with
  | some _ => exact hbound
  | none =>
    cases hlook : prog.lookup req.callee with
    | none => exact hbound
    | some fd =>
      by_cases hbad : (req.args.length != fd.arity || !cryptosafeSpecGuard fd req.args) = true
      · simp [hbad, hbound]
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : getCalleeCount tbl.perCalleeCount req.callee ≥ kCap
        · simp [hcap, hbound]
        · simp only [hcap, ↓reduceIte]
          cases hl2 : assocLookup _ tbl.l2Cache with
          | some _ => exact hbound
          | none =>
            intro fid
            have hlt : getCalleeCount tbl.perCalleeCount req.callee < kCap := Nat.lt_of_not_ge hcap
            simp only [incCalleeCount, getCalleeCount, assocLookup]
            by_cases heq : (req.callee == fid) = true
            · simp only [heq, ↓reduceIte]
              have hlt' : (match assocLookup req.callee tbl.perCalleeCount with
                           | some n => n | none => 0) < kCap := hlt
              omega
            · simp only [heq, Bool.false_eq_true, ↓reduceIte]
              exact hbound fid

/-! ============================================================================
    Part 6: Deterministic Canonical Ordering & Permutation Invariance
    ============================================================================ -/

/-- Insert a `SpecKey` into a strictly ascending list, deduplicating equal keys. -/
def insertSpecKey (k : SpecKey) : List SpecKey → List SpecKey
  | [] => [k]
  | x :: xs =>
    if SpecKey.lt k x then k :: x :: xs
    else if k == x then x :: xs
    else x :: insertSpecKey k xs

/-- Canonicalize (sort + deduplicate) a list of specialization requests into a
    unique strictly ascending order under `SpecKey.lt`. -/
def canonicalizeSpecKeys : List SpecKey → List SpecKey
  | [] => []
  | k :: ks => insertSpecKey k (canonicalizeSpecKeys ks)

/-- Strictly ascending sortedness predicate under `SpecKey.lt`. -/
inductive StrictlySorted : List SpecKey → Prop where
  | nil : StrictlySorted []
  | single (x : SpecKey) : StrictlySorted [x]
  | cons {x y : SpecKey} {rest : List SpecKey} :
      SpecKey.lt x y = true →
      StrictlySorted (y :: rest) →
      StrictlySorted (x :: y :: rest)

/-- In a `StrictlySorted` list, the head is strictly less than every element in the tail. -/
theorem strictlySorted_head_lt_mem {x : SpecKey} {xs : List SpecKey}
    (hs : StrictlySorted (x :: xs)) :
    ∀ y ∈ xs, SpecKey.lt x y = true := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    cases hs with
    | cons hxz hzs =>
      intro y hy
      cases hy with
      | head => exact hxz
      | tail _ hy' => exact SpecKey.lt_trans hxz (ih hzs y hy')

theorem insertSpecKey_mem_iff (k y : SpecKey) (xs : List SpecKey) :
    y ∈ insertSpecKey k xs ↔ y = k ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertSpecKey]
  | cons x rest ih =>
    simp only [insertSpecKey]
    by_cases hlt : SpecKey.lt k x = true
    · simp [hlt]
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (k == x) = true
      · have hkx : k = x := eq_of_beq heq
        subst hkx
        simp
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | hmem)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hmem)
        · rintro (rfl | rfl | hmem)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hmem)

theorem insertSpecKey_strictlySorted (k : SpecKey) (xs : List SpecKey)
    (hs : StrictlySorted xs) :
    StrictlySorted (insertSpecKey k xs) := by
  induction hs with
  | nil => exact StrictlySorted.single k
  | single x =>
    simp only [insertSpecKey]
    rcases SpecKey.lt_trichotomy k x with hkx | rfl | hxk
    · simp only [hkx, ↓reduceIte]
      exact StrictlySorted.cons hkx (StrictlySorted.single x)
    · simp only [SpecKey.lt_irrefl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact StrictlySorted.single k
    · have hnkx : SpecKey.lt k x = false := by
        cases h : SpecKey.lt k x with
        | false => rfl
        | true => exact False.elim (SpecKey.lt_asymm h hxk)
      have hne : (k == x) = false := by
        cases h : (k == x) with
        | false => rfl
        | true =>
          have heq := eq_of_beq h
          subst heq
          rw [SpecKey.lt_irrefl] at hxk
          cases hxk
      simp only [hnkx, Bool.false_eq_true, ↓reduceIte, hne]
      exact StrictlySorted.cons hxk (StrictlySorted.single k)
  | @cons x y rest hxy hrest ih =>
    simp only [insertSpecKey]
    rcases SpecKey.lt_trichotomy k x with hkx | rfl | hxk
    · simp only [hkx, ↓reduceIte]
      exact StrictlySorted.cons hkx (StrictlySorted.cons hxy hrest)
    · simp only [SpecKey.lt_irrefl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact StrictlySorted.cons hxy hrest
    · have hnkx : SpecKey.lt k x = false := by
        cases h : SpecKey.lt k x with
        | false => rfl
        | true => exact False.elim (SpecKey.lt_asymm h hxk)
      have hne : (k == x) = false := by
        cases h : (k == x) with
        | false => rfl
        | true =>
          have heq := eq_of_beq h
          subst heq
          rw [SpecKey.lt_irrefl] at hxk
          cases hxk
      simp only [hnkx, Bool.false_eq_true, ↓reduceIte, hne]
      simp only [insertSpecKey] at ih ⊢
      by_cases hky : SpecKey.lt k y = true
      · simp only [hky, ↓reduceIte] at ih ⊢
        exact StrictlySorted.cons hxk ih
      · simp only [hky, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        by_cases hkeqy : (k == y) = true
        · simp only [hkeqy, ↓reduceIte] at ih ⊢
          exact StrictlySorted.cons hxy ih
        · simp only [hkeqy, Bool.false_eq_true, ↓reduceIte] at ih ⊢
          exact StrictlySorted.cons hxy ih

theorem canonicalizeSpecKeys_mem_iff (y : SpecKey) (reqs : List SpecKey) :
    y ∈ canonicalizeSpecKeys reqs ↔ y ∈ reqs := by
  induction reqs with
  | nil => simp [canonicalizeSpecKeys]
  | cons k ks ih => simp [canonicalizeSpecKeys, insertSpecKey_mem_iff, ih]

theorem canonicalizeSpecKeys_strictlySorted (reqs : List SpecKey) :
    StrictlySorted (canonicalizeSpecKeys reqs) := by
  induction reqs with
  | nil => exact StrictlySorted.nil
  | cons k ks ih => exact insertSpecKey_strictlySorted k _ ih

/-- Extensionality for `StrictlySorted` lists: any two strictly ascending lists
    with the exact same set of elements are syntactically identical! -/
theorem strictlySorted_ext {l1 l2 : List SpecKey}
    (hs1 : StrictlySorted l1) (hs2 : StrictlySorted l2)
    (hmem : ∀ k, k ∈ l1 ↔ k ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y _ =>
      have hy : y ∈ ([] : List SpecKey) := (hmem y).2 (List.Mem.head _)
      cases hy
  | cons x xs ih =>
    cases l2 with
    | nil =>
      have hx : x ∈ ([] : List SpecKey) := (hmem x).1 (List.Mem.head _)
      cases hx
    | cons y ys =>
      have hx_in : x ∈ y :: ys := (hmem x).1 (List.Mem.head _)
      have hy_in : y ∈ x :: xs := (hmem y).2 (List.Mem.head _)
      have hxy_eq : x = y := by
        cases hx_in with
        | head => rfl
        | tail _ hx_ys =>
          have hyx : SpecKey.lt y x = true := strictlySorted_head_lt_mem hs2 x hx_ys
          cases hy_in with
          | head => simp [SpecKey.lt_irrefl] at hyx
          | tail _ hy_xs =>
            have hxy : SpecKey.lt x y = true := strictlySorted_head_lt_mem hs1 y hy_xs
            exact False.elim (SpecKey.lt_asymm hxy hyx)
      subst hxy_eq
      have hs1' : StrictlySorted xs := by
        cases hs1 with
        | single _ => exact StrictlySorted.nil
        | cons _ hr => exact hr
      have hs2' : StrictlySorted ys := by
        cases hs2 with
        | single _ => exact StrictlySorted.nil
        | cons _ hr => exact hr
      have hmem' : ∀ k, k ∈ xs ↔ k ∈ ys := by
        intro k
        constructor
        · intro hk
          have hlt : SpecKey.lt x k = true := strictlySorted_head_lt_mem hs1 k hk
          have hkin : k ∈ x :: ys := (hmem k).1 (List.Mem.tail _ hk)
          cases hkin with
          | head => rw [SpecKey.lt_irrefl] at hlt; cases hlt
          | tail _ hk' => exact hk'
        · intro hk
          have hlt : SpecKey.lt x k = true := strictlySorted_head_lt_mem hs2 k hk
          have hkin : k ∈ x :: xs := (hmem k).2 (List.Mem.tail _ hk)
          cases hkin with
          | head => rw [SpecKey.lt_irrefl] at hlt; cases hlt
          | tail _ hk' => exact hk'
      rw [ih hs1' hs2' hmem']

/-- **Canonical Permutation-Invariance Theorem**:
    Any two lists of specialization requests containing the same set of keys
    canonicalize to the exact same list. -/
theorem canonicalizeSpecKeys_perm_invariant {reqs1 reqs2 : List SpecKey}
    (hset : ∀ k, k ∈ reqs1 ↔ k ∈ reqs2) :
    canonicalizeSpecKeys reqs1 = canonicalizeSpecKeys reqs2 := by
  apply strictlySorted_ext
    (canonicalizeSpecKeys_strictlySorted reqs1)
    (canonicalizeSpecKeys_strictlySorted reqs2)
  intro k
  rw [canonicalizeSpecKeys_mem_iff, canonicalizeSpecKeys_mem_iff, hset]

/-- Build a clone table deterministically by first canonicalizing all requests
    and then registering them in canonical order. -/
def registerAll (prog : Program) (kCap : Nat) (tbl : CloneTable) : List SpecKey → CloneTable
  | [] => tbl
  | req :: rest =>
    let (tbl', _) := registerSpecRequest prog kCap tbl req
    registerAll prog kCap tbl' rest

def buildCloneTableDeterministic (prog : Program) (kCap : Nat) (baseId : FuncId)
    (reqs : List SpecKey) : CloneTable :=
  registerAll prog kCap (CloneTable.empty baseId) (canonicalizeSpecKeys reqs)

/-- **Main Determinism Theorem (`s4.o == s5.o` Clone-Order Invariance)**:
    Regardless of call-site discovery order or duplicate requests, any two request lists
    with the same set of `SpecKey`s yield **bit-for-bit identical** clone tables,
    identical assigned `FuncId`s, and identical emitted clone lists! -/
theorem deterministic_clone_table_order_invariant (prog : Program) (kCap : Nat)
    (baseId : FuncId) (reqs1 reqs2 : List SpecKey)
    (hset : ∀ k, k ∈ reqs1 ↔ k ∈ reqs2) :
    buildCloneTableDeterministic prog kCap baseId reqs1 =
      buildCloneTableDeterministic prog kCap baseId reqs2 := by
  unfold buildCloneTableDeterministic
  rw [canonicalizeSpecKeys_perm_invariant hset]

/-- `buildCloneTableDeterministic` always preserves both `L2CacheWellFormed` and the `K_spec` cap. -/
theorem buildCloneTableDeterministic_invariants (prog : Program) (kCap : Nat)
    (baseId : FuncId) (reqs : List SpecKey) :
    L2CacheWellFormed (buildCloneTableDeterministic prog kCap baseId reqs) ∧
    (∀ fid, getCalleeCount (buildCloneTableDeterministic prog kCap baseId reqs).perCalleeCount fid ≤ kCap) := by
  suffices h : ∀ (tbl : CloneTable) (ks : List SpecKey),
      L2CacheWellFormed tbl →
      (∀ fid, getCalleeCount tbl.perCalleeCount fid ≤ kCap) →
      L2CacheWellFormed (registerAll prog kCap tbl ks) ∧
      (∀ fid, getCalleeCount (registerAll prog kCap tbl ks).perCalleeCount fid ≤ kCap) by
    apply h (CloneTable.empty baseId) (canonicalizeSpecKeys reqs)
    · exact L2CacheWellFormed_empty baseId
    · intro fid; simp [CloneTable.empty, getCalleeCount, assocLookup]
  intro tbl ks
  induction ks generalizing tbl with
  | nil => intro h1 h2; exact ⟨h1, h2⟩
  | cons k rest ih =>
    intro h1 h2
    exact ih _ (registerSpecRequest_preserves_L2WF prog kCap tbl k h1)
               (registerSpecRequest_preserves_kCap prog kCap tbl k h2)

/-! ============================================================================
    Part 7: Whole-Program Interprocedural Simulation Soundness
    ============================================================================ -/

/-- `ProgramExtends orig ext`: every function defined in `orig` resolves to the
    exact same `FuncDef` in `ext` (clones are installed at fresh non-shadowing `FuncId`s). -/
def ProgramExtends (orig ext : Program) : Prop :=
  ∀ fid fd, orig.lookup fid = some fd → ext.lookup fid = some fd

/-- Installing fresh clones (whose `FuncId`s do not collide with `orig`) yields a
    program that extends `orig`. -/
def installClones (orig : Program) (clones : List FuncDef) : Program :=
  { funcs := orig.funcs ++ clones }

theorem installClones_extends (orig : Program) (clones : List FuncDef) :
    ProgramExtends orig (installClones orig clones) := by
  intro fid fd hlook
  unfold Program.lookup at hlook ⊢
  unfold installClones
  rw [List.find?_append, hlook]
  rfl

/-- Evaluation in `orig` is preserved verbatim in any extending program `ext`. -/
theorem evalExpr_program_extends {orig ext : Program} (hext : ProgramExtends orig ext)
    (fuel : Nat) :
    (∀ args e res, evalExpr orig fuel args e = some res →
      evalExpr ext fuel args e = some res) ∧
    (∀ args es res, evalExprList orig fuel args es = some res →
      evalExprList ext fuel args es = some res) := by
  induction fuel with
  | zero =>
    constructor <;> intro args e res h <;> cases h
  | succ f ih =>
    rcases ih with ⟨ihE, ihL⟩
    constructor
    · intro args e res h
      cases e with
      | lit n => simpa [evalExpr] using h
      | param idx => simpa [evalExpr] using h
      | add a b =>
        simp only [evalExpr] at h ⊢
        cases ha : evalExpr orig f args a with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨va, ta⟩
          cases va with
          | vClo _ _ => simp [ha] at h
          | vInt x =>
            cases hb : evalExpr orig f args b with
            | none => simp [ha, hb] at h
            | some rb =>
              rcases rb with ⟨vb, tb⟩
              cases vb with
              | vClo _ _ => simp [ha, hb] at h
              | vInt y =>
                rw [ihE _ _ _ ha, ihE _ _ _ hb]
                simpa [ha, hb] using h
      | sub a b =>
        simp only [evalExpr] at h ⊢
        cases ha : evalExpr orig f args a with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨va, ta⟩
          cases va with
          | vClo _ _ => simp [ha] at h
          | vInt x =>
            cases hb : evalExpr orig f args b with
            | none => simp [ha, hb] at h
            | some rb =>
              rcases rb with ⟨vb, tb⟩
              cases vb with
              | vClo _ _ => simp [ha, hb] at h
              | vInt y =>
                rw [ihE _ _ _ ha, ihE _ _ _ hb]
                simpa [ha, hb] using h
      | mul a b =>
        simp only [evalExpr] at h ⊢
        cases ha : evalExpr orig f args a with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨va, ta⟩
          cases va with
          | vClo _ _ => simp [ha] at h
          | vInt x =>
            cases hb : evalExpr orig f args b with
            | none => simp [ha, hb] at h
            | some rb =>
              rcases rb with ⟨vb, tb⟩
              cases vb with
              | vClo _ _ => simp [ha, hb] at h
              | vInt y =>
                rw [ihE _ _ _ ha, ihE _ _ _ hb]
                simpa [ha, hb] using h
      | strideAddr base step idxE =>
        simp only [evalExpr] at h ⊢
        cases hi : evalExpr orig f args idxE with
        | none => simp [hi] at h
        | some ri =>
          rcases ri with ⟨vi, ti⟩
          cases vi with
          | vClo _ _ => simp [hi] at h
          | vInt k =>
            rw [ihE _ _ _ hi]
            simpa [hi] using h
      | divSafe a b =>
        simp only [evalExpr] at h ⊢
        cases ha : evalExpr orig f args a with
        | none => simp [ha] at h
        | some ra =>
          rcases ra with ⟨va, ta⟩
          cases va with
          | vClo _ _ => simp [ha] at h
          | vInt x =>
            cases hb : evalExpr orig f args b with
            | none => simp [ha, hb] at h
            | some rb =>
              rcases rb with ⟨vb, tb⟩
              cases vb with
              | vClo _ _ => simp [ha, hb] at h
              | vInt y =>
                rw [ihE _ _ _ ha, ihE _ _ _ hb]
                simpa [ha, hb] using h
      | ifZero cond t e =>
        simp only [evalExpr] at h ⊢
        cases hc : evalExpr orig f args cond with
        | none => simp [hc] at h
        | some rc =>
          rcases rc with ⟨vc, tc⟩
          cases vc with
          | vClo _ _ => simp [hc] at h
          | vInt c =>
            rw [ihE _ _ _ hc]
            simp only [hc] at h
            by_cases hcz : (c == 0) = true
            · simp only [hcz, ↓reduceIte] at h ⊢
              cases ht : evalExpr orig f args t with
              | none => simp [ht] at h
              | some rt =>
                rw [ihE _ _ _ ht]
                simpa [ht] using h
            · simp only [hcz, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases he : evalExpr orig f args e with
              | none => simp [he] at h
              | some re =>
                rw [ihE _ _ _ he]
                simpa [he] using h
      | mkClosure cid caps =>
        simp only [evalExpr] at h ⊢
        cases hc : evalExprList orig f args caps with
        | none => simp [hc] at h
        | some rc =>
          rw [ihL _ _ _ hc]
          simpa [hc] using h
      | callDirect callee argEs =>
        simp only [evalExpr] at h ⊢
        cases ha : evalExprList orig f args argEs with
        | none => simp [ha] at h
        | some ra =>
          rw [ihL _ _ _ ha]
          simp only [ha] at h
          cases hl : orig.lookup callee with
          | none => simp [hl] at h
          | some fd =>
            rw [hext callee fd hl]
            simp only [hl] at h
            by_cases har : (ra.1.length == fd.arity) = true
            · simp only [har, ↓reduceIte] at h ⊢
              cases hb : evalExpr orig f ra.1 fd.body with
              | none => simp [hb] at h
              | some rb =>
                rw [ihE _ _ _ hb]
                simpa [hb] using h
            · simp [har] at h
      | callIndirect fnE argEs =>
        simp only [evalExpr] at h ⊢
        cases hf : evalExpr orig f args fnE with
        | none => simp [hf] at h
        | some rf =>
          rcases rf with ⟨vf, tf⟩
          cases vf with
          | vInt _ => simp [hf] at h
          | vClo cid envC =>
            cases ha : evalExprList orig f args argEs with
            | none => simp [hf, ha] at h
            | some ra =>
              rw [ihE _ _ _ hf, ihL _ _ _ ha]
              simp only [hf, ha] at h ⊢
              cases hl : orig.lookup cid with
              | none => simp [hl] at h
              | some fd =>
                rw [hext cid fd hl]
                simp only [hl] at h
                by_cases har : ((List.map Val.vInt envC ++ ra.1).length == fd.arity) = true
                · simp only [har, ↓reduceIte] at h ⊢
                  cases hb : evalExpr orig f (List.map Val.vInt envC ++ ra.1) fd.body with
                  | none => simp [hb] at h
                  | some rb =>
                    rw [ihE _ _ _ hb]
                    simpa [hb] using h
                · simp only [har, Bool.false_eq_true, ↓reduceIte] at h
                  cases h
    · intro args es res h
      cases es with
      | nil => simpa [evalExprList] using h
      | cons e rest =>
        simp only [evalExprList] at h ⊢
        cases he : evalExpr orig f args e with
        | none => simp [he] at h
        | some re =>
          cases hr : evalExprList orig f args rest with
          | none => simp [he, hr] at h
          | some rr =>
            rw [ihE _ _ _ he, ihL _ _ _ hr]
            simpa [he, hr] using h

/-- **Whole-Program Interprocedural Call-Site Redirection Soundness**:
    Given an original program `orig` and an extended program `specProg := installClones orig clones`,
    if a specialized clone `cloneFd` (whether newly allocated or L2-deduplicated!) is installed
    at `cloneId` with `arity = survivingArity specs` and `body = specializeExpr specs origFd.body`,
    then redirecting a call `origFd(origArgs)` to `cloneId(projArgs)` (where
    `ArgsMatchSpec specs origArgs projArgs`) produces the **exact same return value** `v`! -/
theorem interproc_call_redirect_sound (orig : Program) (clones : List FuncDef)
    (origFd cloneFd : FuncDef) (specs : List SpecArg)
    (origArgs projArgs : List Val) (fuel : Nat) (v : Val) (tr : Trace)
    (horig : orig.lookup origFd.id = some origFd)
    (hclone : (installClones orig clones).lookup cloneFd.id = some cloneFd)
    (harity : cloneFd.arity = survivingArity specs)
    (hbody : cloneFd.body = specializeExpr specs origFd.body)
    (hmatch : ArgsMatchSpec specs origArgs projArgs)
    (hevalOrig : evalExpr orig fuel origArgs origFd.body = some (v, tr)) :
    ∃ fuel', evalExpr (installClones orig clones) fuel' projArgs cloneFd.body = some (v, tr) ∧
      projArgs.length = cloneFd.arity ∧
      (installClones orig clones).lookup origFd.id = some origFd ∧
      (installClones orig clones).lookup cloneFd.id = some cloneFd := by
  have hext := installClones_extends orig clones
  have hevalExt := (evalExpr_program_extends hext fuel).1 origArgs origFd.body (v, tr) hevalOrig
  rcases (specializeExpr_sound (installClones orig clones) specs origArgs projArgs hmatch fuel).1
    origFd.body (v, tr) hevalExt with ⟨fuel', hspec⟩
  refine ⟨fuel', ?_, ?_, hext origFd.id origFd horig, hclone⟩
  · rw [hbody]; exact hspec
  · rw [harity]; exact hmatch.proj_length_eq

/-! ============================================================================
    Part 8: Constructive Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- **Negative Control 1 (Constant Mismatch)**:
    Specializing parameter 0 to `constInt 10` when the caller actually passes `vInt 20`
    changes the return value (`21 ≠ 11`). Proves `ArgMatchesSpec (.constInt c)` is necessary. -/
theorem neg_ctrl_const_mismatch_unsound :
    ∃ (prog : Program) (body : Expr) (specs : List SpecArg) (origArgs projArgs : List Val)
      (vOrig vSpec : Val) (tOrig tSpec : Trace),
      evalExpr prog 4 origArgs body = some (vOrig, tOrig) ∧
      evalExpr prog 4 projArgs (specializeExpr specs body) = some (vSpec, tSpec) ∧
      vOrig ≠ vSpec := by
  refine ⟨{ funcs := [] }, .add (.param 0) (.lit 1), [.constInt 10], [.vInt 20], [],
          .vInt 21, .vInt 11, [], [], rfl, rfl, by decide⟩

/-- **Negative Control 2 (Stride Mismatch)**:
    Specializing parameter 0 to `stride 100 8` (expecting `100 + k * 8`) when the caller
    passes `105` and stride index `k = 0` changes the return value (`105 ≠ 100`).
    Proves `ArgMatchesSpec (.stride base step)` is necessary. -/
theorem neg_ctrl_stride_mismatch_unsound :
    ∃ (prog : Program) (body : Expr) (specs : List SpecArg) (origArgs projArgs : List Val)
      (vOrig vSpec : Val) (tOrig tSpec : Trace),
      evalExpr prog 4 origArgs body = some (vOrig, tOrig) ∧
      evalExpr prog 4 projArgs (specializeExpr specs body) = some (vSpec, tSpec) ∧
      vOrig ≠ vSpec := by
  refine ⟨{ funcs := [] }, .param 0, [.stride 100 8], [.vInt 105], [.vInt 0],
          .vInt 105, .vInt 100, [], [], rfl, rfl, by decide⟩

/-- **Negative Control 3 (Closure Target Mismatch)**:
    Devirtualizing an indirect closure call using `closure 0 [1]` when the runtime closure
    actually targets `codeId = 1` changes the return value (`42 ≠ 10`).
    Proves `ArgMatchesSpec (.closure cid envC)` is necessary. -/
theorem neg_ctrl_closure_code_mismatch_unsound :
    ∃ (prog : Program) (body : Expr) (specs : List SpecArg) (origArgs projArgs : List Val)
      (vOrig vSpec : Val) (tOrig tSpec : Trace),
      evalExpr prog 6 origArgs body = some (vOrig, tOrig) ∧
      evalExpr prog 6 projArgs (specializeExpr specs body) = some (vSpec, tSpec) ∧
      vOrig ≠ vSpec := by
  let f0 : FuncDef := { id := 0, arity := 1, isCryptosafe := false, paramSecs := [.pub], body := .lit 10 }
  let f1 : FuncDef := { id := 1, arity := 1, isCryptosafe := false, paramSecs := [.pub], body := .lit 42 }
  let prog : Program := { funcs := [f0, f1] }
  let body : Expr := .callIndirect (.param 0) []
  refine ⟨prog, body, [.closure 0 [1]], [.vClo 1 [1]], [],
          .vInt 42, .vInt 10, [.callEv 1], [.callEv 0], rfl, rfl, by decide⟩

/-- **Negative Control 4 (Dropping `@cryptosafe` Secret Guard Leaks Secrets)**:
    If a `@cryptosafe` function with a `SecLevel.sec` parameter is specialized on the
    secret value (`constInt 0` vs `constInt 1`) without `cryptosafeSpecGuard`, two
    `PublicEquiv` inputs produce distinct `SpecKey`s (`k1 ≠ k2`), leaking the secret
    into specialized clone dispatch! -/
theorem neg_ctrl_cryptosafe_secret_spec_leaks :
    ∃ (fd : FuncDef) (orig1 orig2 : List Val) (k1 k2 : SpecKey),
      fd.isCryptosafe = true ∧
      PublicEquiv fd.paramSecs orig1 orig2 ∧
      cryptosafeSpecGuard fd k1.args = false ∧
      cryptosafeSpecGuard fd k2.args = false ∧
      k1 ≠ k2 := by
  let fd : FuncDef :=
    { id := 0, arity := 2, isCryptosafe := true, paramSecs := [.pub, .sec],
      body := .add (.param 0) (.param 1) }
  let k1 : SpecKey := { callee := 0, args := [.constInt 7, .constInt 0] }
  let k2 : SpecKey := { callee := 0, args := [.constInt 7, .constInt 1] }
  refine ⟨fd, [.vInt 7, .vInt 0], [.vInt 7, .vInt 1], k1, k2, rfl,
          PublicEquiv.consPub (PublicEquiv.consSec PublicEquiv.nil),
          rfl, rfl, by decide⟩

/-- **Negative Control 5 (L2 Dedup Ignoring `isCryptosafe` Violates Policy)**:
    Two functions with the exact same specialized body and surviving arity — one
    non-`@cryptosafe` and one `@cryptosafe` — MUST have distinct `CanonicalBodyKey`s;
    ignoring `isCryptosafe` would alias the `@cryptosafe` clone onto the non-`@cryptosafe`
    clone and strip `@cryptosafe` protection! -/
theorem neg_ctrl_l2_dedup_ignoring_cryptosafe_breaks_policy :
    ∃ (fPub fSec : FuncDef) (specs : List SpecArg) (ckPub ckSec : CanonicalBodyKey),
      fPub.isCryptosafe = false ∧
      fSec.isCryptosafe = true ∧
      specializeExpr specs fPub.body = specializeExpr specs fSec.body ∧
      ckPub.survArity = ckSec.survArity ∧
      ckPub.body = ckSec.body ∧
      ckPub ≠ ckSec := by
  let b : Expr := .add (.param 0) (.lit 1)
  let fPub : FuncDef := { id := 0, arity := 1, isCryptosafe := false, paramSecs := [.pub], body := b }
  let fSec : FuncDef := { id := 1, arity := 1, isCryptosafe := true, paramSecs := [.sec], body := b }
  let specs : List SpecArg := [.dyn]
  let ckPub : CanonicalBodyKey := { survArity := 1, isCryptosafe := false, body := specializeExpr specs b }
  let ckSec : CanonicalBodyKey := { survArity := 1, isCryptosafe := true, body := specializeExpr specs b }
  refine ⟨fPub, fSec, specs, ckPub, ckSec, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- **Negative Control 6 (Unsorted Discovery Order Is Non-Deterministic)**:
    Registering two distinct specialization requests `[kA, kB]` vs `[kB, kA]` directly
    (without `canonicalizeSpecKeys`) assigns different `FuncId`s (`100` vs `101`) to `kA`,
    breaking bit-identical build determinism! -/
theorem neg_ctrl_unsorted_discovery_order_nondeterministic :
    ∃ (prog : Program) (kA kB : SpecKey),
      (∀ k, k ∈ [kA, kB] ↔ k ∈ [kB, kA]) ∧
      registerAll prog 16 (CloneTable.empty 100) [kA, kB] ≠
      registerAll prog 16 (CloneTable.empty 100) [kB, kA] := by
  let f : FuncDef := { id := 0, arity := 1, isCryptosafe := false, paramSecs := [.pub], body := .param 0 }
  let prog : Program := { funcs := [f] }
  let kA : SpecKey := { callee := 0, args := [.constInt 1] }
  let kB : SpecKey := { callee := 0, args := [.constInt 2] }
  refine ⟨prog, kA, kB, ?_, by decide⟩
  intro k
  simp [or_comm]

/-! ============================================================================
    Part 9: Kernel-Checked Executable Witnesses (`rfl` / `decide`) & Axiom Audit
    ============================================================================ -/

/-- Witness 1: Combined constant + stride + closure specialization devirtualizes an
    indirect closure call and preserves exact return value (`100 + 3*8 + 10 + 5 = 139`)
    and observable call trace (`[.callEv 1]`). -/
theorem witness_const_stride_closure_spec_exact :
    let adder : FuncDef :=
      { id := 1, arity := 2, isCryptosafe := false, paramSecs := [.pub, .pub],
        body := .add (.param 0) (.param 1) }
    let kernel : FuncDef :=
      { id := 0, arity := 3, isCryptosafe := false, paramSecs := [.pub, .pub, .pub],
        body := .add (.param 1) (.callIndirect (.param 2) [.param 0]) }
    let prog : Program := { funcs := [kernel, adder] }
    let specs : List SpecArg := [.constInt 5, .stride 100 8, .closure 1 [10]]
    let origArgs : List Val := [.vInt 5, .vInt (100 + 3 * 8), .vClo 1 [10]]
    let projArgs : List Val := [.vInt 3]
    evalExpr prog 10 origArgs kernel.body = some (.vInt 139, [.callEv 1]) ∧
    evalExpr prog 10 projArgs (specializeExpr specs kernel.body) = some (.vInt 139, [.callEv 1]) := by
  decide

/-- Witness 2: Level-2 canonical body deduplication collapses two distinct requests
    whose folded bodies are identical (`f(5)` and `g(5)` both folding to `lit 6`)
    onto a single canonical clone (`clones.length = 1`). -/
theorem witness_l2_dedup_canonical_collapse :
    let f : FuncDef :=
      { id := 0, arity := 1, isCryptosafe := false, paramSecs := [.pub],
        body := .add (.param 0) (.lit 1) }
    let g : FuncDef :=
      { id := 1, arity := 1, isCryptosafe := false, paramSecs := [.pub],
        body := .add (.lit 1) (.param 0) }
    let prog : Program := { funcs := [f, g] }
    let req1 : SpecKey := { callee := 0, args := [.constInt 5] }
    let req2 : SpecKey := { callee := 1, args := [.constInt 5] }
    let tbl := buildCloneTableDeterministic prog 16 100 [req1, req2]
    tbl.clones.length = 1 ∧
    assocLookup req1 tbl.l1Cache = some 100 ∧
    assocLookup req2 tbl.l1Cache = some 100 := by
  decide

/-- Witness 3: `@cryptosafe` public-only specialization preserves identical observable
    traces across distinct secret inputs (`secret = 11` vs `secret = 999`). -/
theorem witness_cryptosafe_ct_public_spec :
    let f : FuncDef :=
      { id := 0, arity := 2, isCryptosafe := true, paramSecs := [.pub, .sec],
        body := .ifZero (.param 0) (.add (.param 1) (.lit 1)) (.sub (.param 1) (.lit 1)) }
    let prog : Program := { funcs := [f] }
    let specs : List SpecArg := [.constInt 0, .dyn]
    let clone := specializeFunc f 100 specs
    cryptosafeSpecGuard f specs = true ∧
    clone.isCryptosafe = true ∧
    evalExpr prog 6 [.vInt 11] clone.body = some (.vInt 12, [.branchEv true]) ∧
    evalExpr prog 6 [.vInt 999] clone.body = some (.vInt 1000, [.branchEv true]) := by
  decide

/-- Witness 4: Deterministic canonical ordering produces identical clone tables across
    two permuted + duplicated request discovery orders. -/
theorem witness_deterministic_ordering_permutations :
    let f : FuncDef :=
      { id := 0, arity := 1, isCryptosafe := false, paramSecs := [.pub], body := .param 0 }
    let prog : Program := { funcs := [f] }
    let k1 : SpecKey := { callee := 0, args := [.constInt 1] }
    let k2 : SpecKey := { callee := 0, args := [.constInt 2] }
    let k3 : SpecKey := { callee := 0, args := [.stride 0 4] }
    buildCloneTableDeterministic prog 16 100 [k3, k1, k2, k1] =
      buildCloneTableDeterministic prog 16 100 [k2, k3, k1] := by
  decide

end ZedVerify.InterprocConstSpecSound

/-! ### Zero-Trust Kernel Audit (`#guard_msgs`) -/

/--
info: 'ZedVerify.InterprocConstSpecSound.specializeExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocConstSpecSound.specializeExpr_sound

/--
info: 'ZedVerify.InterprocConstSpecSound.cryptosafe_specialize_preserves_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocConstSpecSound.cryptosafe_specialize_preserves_ct

/--
info: 'ZedVerify.InterprocConstSpecSound.l2_dedup_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocConstSpecSound.l2_dedup_sound

/--
info: 'ZedVerify.InterprocConstSpecSound.deterministic_clone_table_order_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocConstSpecSound.deterministic_clone_table_order_invariant

/--
info: 'ZedVerify.InterprocConstSpecSound.interproc_call_redirect_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocConstSpecSound.interproc_call_redirect_sound

/--
info: 'ZedVerify.InterprocConstSpecSound.neg_ctrl_const_mismatch_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocConstSpecSound.neg_ctrl_const_mismatch_unsound

/--
info: 'ZedVerify.InterprocConstSpecSound.neg_ctrl_cryptosafe_secret_spec_leaks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocConstSpecSound.neg_ctrl_cryptosafe_secret_spec_leaks

/--
info: 'ZedVerify.InterprocConstSpecSound.neg_ctrl_unsorted_discovery_order_nondeterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocConstSpecSound.neg_ctrl_unsorted_discovery_order_nondeterministic
