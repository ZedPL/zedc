/-
  ZedVerify.AdVjpGammaArraySet — Zero-trust Lean 4 (`--trust=0`) soundness proofs for
  reverse-mode AD (`vjp`) through `Gamma` conditionals and `ArraySet` + `else #outOfBounds`
  fallback in ZedPL (`crates/zed-zir/src/ad_vjp/{array_ops,ctrl_flow,ctrl_pb}.rs`):
  * Exact integer-ring vector state `Vec := List Int` (exact linear-map directional
    derivative model without floating-point rounding noise),
  * `arraySetWithFallback xs idx val fallback`, `vjpGamma cond brTrue brFalse dOut`
    (masking inactive branch adjoint to zero), and `vjpArraySetWithFallback`,
  * Exact adjointness theorems (`vjpGamma_adjoint_identity`, `vjpGammaBranch_adjoint_identity`,
    `vjpArraySet_inbounds_adjoint_identity`, `vjpArraySet_oob_routes_to_fallback`,
    `vjpArraySet_total_adjoint_identity`, `vjp_compose_gamma_arrayset_sound`,
    `vjp_compose_gamma_arrayset_shared_xs_sound`),
  * Fail-closed negative controls (`neg_ctrl_missing_zero_written_slot_breaks_adjoint`,
    `neg_ctrl_unmasked_inactive_branch_corrupts_grad`,
    `neg_ctrl_oob_wrong_routing_breaks_adjoint`).
  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.AdVjpGammaArraySet

/-! ## Section 1: Differentiable Vector State & Exact Inner-Product Algebra -/

/-- Exact integer-ring differentiable vector state (no FP rounding noise). -/
abbrev Vec := List Int

def zeroVec (n : Nat) : Vec := List.replicate n 0
def getAt (xs : Vec) (k : Nat) : Int := xs[k]?.getD 0

/-- Exact integer inner product `⟨a, b⟩ = ∑ k, a[k] * b[k]`. -/
def dot : Vec → Vec → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- Elementwise cotangent accumulation (supports sparse-empty `[]` identity). -/
def vecAdd : Vec → Vec → Vec
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

/-- Decidable signed bounds predicate `0 ≤ idx < xs.length`. -/
def inBounds (xs : Vec) (idx : Int) : Bool := decide (0 ≤ idx ∧ idx < xs.length)

theorem dot_zeroVec_right (a : Vec) (n : Nat) : dot a (zeroVec n) = 0 := by
  induction a generalizing n with
  | nil => rfl
  | cons x xs ih =>
      cases n with
      | zero => rfl
      | succ k =>
          change x * 0 + dot xs (zeroVec k) = 0
          rw [Int.mul_zero, ih k]; rfl
/-- info: 'ZedVerify.AdVjpGammaArraySet.dot_zeroVec_right' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.dot_zeroVec_right

theorem dot_vecAdd_right (a b c : Vec) : dot a (vecAdd b c) = dot a b + dot a c := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
      cases b with
      | nil => change dot (x :: xs) c = 0 + dot (x :: xs) c; rw [Int.zero_add]
      | cons y ys =>
          cases c with
          | nil => change dot (x :: xs) (y :: ys) = dot (x :: xs) (y :: ys) + 0; rw [Int.add_zero]
          | cons z zs =>
              change x * (y + z) + dot xs (vecAdd ys zs) = (x * y + dot xs ys) + (x * z + dot xs zs)
              rw [ih ys zs, Int.mul_add]; omega
/-- info: 'ZedVerify.AdVjpGammaArraySet.dot_vecAdd_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.dot_vecAdd_right

theorem getAt_zeroVec (n k : Nat) : getAt (zeroVec n) k = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ m ih => cases k with | zero => rfl | succ k' => exact ih k'
/-- info: 'ZedVerify.AdVjpGammaArraySet.getAt_zeroVec' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.getAt_zeroVec

theorem set_zeroVec_zero (n k : Nat) : (zeroVec n).set k 0 = zeroVec n := by
  induction n generalizing k with
  | zero => rfl
  | succ m ih =>
      cases k with
      | zero => rfl
      | succ k' => change 0 :: (zeroVec m).set k' 0 = 0 :: zeroVec m; rw [ih k']
/-- info: 'ZedVerify.AdVjpGammaArraySet.set_zeroVec_zero' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.set_zeroVec_zero

theorem dot_set_decomp (a b : Vec) (k : Nat) (v : Int)
    (ha : k < a.length) (hb : k < b.length) :
    dot (a.set k v) b = dot a (b.set k 0) + v * getAt b k := by
  induction a generalizing b k with
  | nil => cases ha
  | cons x xs ih =>
      cases b with
      | nil => cases hb
      | cons y ys =>
          cases k with
          | zero =>
              change v * y + dot xs ys = (x * 0 + dot xs ys) + v * y
              rw [Int.mul_zero, Int.zero_add, Int.add_comm]
          | succ k' =>
              have ha' : k' < xs.length := Nat.lt_of_succ_lt_succ ha
              have hb' : k' < ys.length := Nat.lt_of_succ_lt_succ hb
              change x * y + dot (xs.set k' v) ys = (x * y + dot xs (ys.set k' 0)) + v * getAt ys k'
              rw [ih ys k' ha' hb', Int.add_assoc]
/-- info: 'ZedVerify.AdVjpGammaArraySet.dot_set_decomp' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.dot_set_decomp

/-! ## Section 2: `Gamma`, `ArraySet` + `#outOfBounds` Fallback, and Composed AD Model -/

/-- Primal `Gamma` conditional selecting `brTrue` when `cond = true`, else `brFalse`. -/
def evalGamma (cond : Bool) (brTrue brFalse : Vec) : Vec := if cond then brTrue else brFalse

/-- Forward-mode JVP of `Gamma` w.r.t. branch tangents `(dTrue, dFalse)`. -/
def jvpGamma (cond : Bool) (dTrue dFalse : Vec) : Vec := if cond then dTrue else dFalse

/-- Reverse-mode VJP of `Gamma`: routes `dOut` to the active branch and masks the
    inactive branch adjoint to `zeroVec` of its primal dimension. -/
def vjpGamma (cond : Bool) (brTrue brFalse dOut : Vec) : Vec × Vec :=
  if cond then (dOut, zeroVec brFalse.length) else (zeroVec brTrue.length, dOut)

/-- Linear differentiable branch map (`jvp`, `vjp`) for shared-input `Gamma`. -/
structure DiffBranch where
  jvp : Vec → Vec
  vjp : Vec → Vec

def jvpGammaBranch (cond : Bool) (brTrue brFalse : DiffBranch) (dx : Vec) : Vec :=
  if cond then brTrue.jvp dx else brFalse.jvp dx

/-- Reverse-mode VJP of a shared-input `Gamma`: masks inactive branch adjoint to zero
    before accumulating branch cotangents. -/
def vjpGammaBranch (cond : Bool) (brTrue brFalse : DiffBranch) (inLen : Nat) (dOut : Vec) : Vec :=
  let (gT, gF) :=
    if cond then (brTrue.vjp dOut, zeroVec inLen) else (zeroVec inLen, brFalse.vjp dOut)
  vecAdd gT gF

/-- Primal `ArraySet` with `#outOfBounds` fallback: writes `val` at `idx` when
    `0 ≤ idx < xs.length`; otherwise returns `fallback`. -/
def arraySetWithFallback (xs : Vec) (idx val : Int) (fallback : Vec) : Vec :=
  if inBounds xs idx then xs.set idx.toNat val else fallback

/-- Forward-mode JVP of `arraySetWithFallback` w.r.t. `(dXs, dVal, dFallback)`. -/
def jvpArraySetWithFallback (xs : Vec) (idx : Int) (dXs : Vec) (dVal : Int)
    (dFallback : Vec) : Vec :=
  if inBounds xs idx then dXs.set idx.toNat dVal else dFallback

/-- Reverse-mode VJP of `arraySetWithFallback`, returning `(dXs, dVal, dFallback)`:
    in-bounds `(dOut.set idx 0, dOut[idx], 0)`; out-of-bounds `(0, 0, dOut)`. -/
def vjpArraySetWithFallback (xs : Vec) (idx _val : Int) (fallback dOut : Vec) :
    Vec × Int × Vec :=
  if inBounds xs idx then
    (dOut.set idx.toNat 0, getAt dOut idx.toNat, zeroVec fallback.length)
  else
    (zeroVec xs.length, 0, dOut)

/-- Chained `Gamma` selecting between `arraySetWithFallback` and an outer fallback `alt`. -/
def evalComposeGammaArraySet (cond : Bool) (xs : Vec) (idx val : Int) (fbInner alt : Vec) : Vec :=
  evalGamma cond (arraySetWithFallback xs idx val fbInner) alt

def jvpComposeGammaArraySet (cond : Bool) (xs : Vec) (idx : Int)
    (dXs : Vec) (dVal : Int) (dFbInner dAlt : Vec) : Vec :=
  jvpGamma cond (jvpArraySetWithFallback xs idx dXs dVal dFbInner) dAlt

/-- Reverse-mode VJP of chained `Gamma` + `arraySetWithFallback`: applies `vjpGamma`
    first, then pulls the masked true-branch cotangent back through `vjpArraySetWithFallback`. -/
def vjpComposeGammaArraySet (cond : Bool) (xs : Vec) (idx val : Int)
    (fbInner alt dOut : Vec) : Vec × Int × Vec × Vec :=
  let brTrue := arraySetWithFallback xs idx val fbInner
  let (dBrTrue, dAlt) := vjpGamma cond brTrue alt dOut
  let (dXs, dVal, dFbInner) := vjpArraySetWithFallback xs idx val fbInner dBrTrue
  (dXs, dVal, dFbInner, dAlt)

/-! ## Section 3: Theorem 1 — `Gamma` Reverse-Mode Adjoint Soundness -/

/-- Theorem 1: Exact inner-product / directional-derivative adjoint identity for `Gamma`
    for both `cond = true` and `cond = false`, with inactive branch masked to zero. -/
theorem vjpGamma_adjoint_identity (cond : Bool) (brTrue brFalse dTrue dFalse dOut : Vec) :
    dot (jvpGamma cond dTrue dFalse) dOut =
      dot dTrue (vjpGamma cond brTrue brFalse dOut).1 +
      dot dFalse (vjpGamma cond brTrue brFalse dOut).2 ∧
    (vjpGamma true brTrue brFalse dOut = (dOut, zeroVec brFalse.length) ∧
      dot (jvpGamma true dTrue dFalse) dOut = dot dTrue dOut) ∧
    (vjpGamma false brTrue brFalse dOut = (zeroVec brTrue.length, dOut) ∧
      dot (jvpGamma false dTrue dFalse) dOut = dot dFalse dOut) := by
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  cases cond with
  | false =>
      change dot dFalse dOut = dot dTrue (zeroVec brTrue.length) + dot dFalse dOut
      rw [dot_zeroVec_right, Int.zero_add]
  | true =>
      change dot dTrue dOut = dot dTrue dOut + dot dFalse (zeroVec brFalse.length)
      rw [dot_zeroVec_right, Int.add_zero]
/-- info: 'ZedVerify.AdVjpGammaArraySet.vjpGamma_adjoint_identity' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.vjpGamma_adjoint_identity

/-- Corollary: Shared-input `Gamma` over any two adjoint-sound linear branch operators
    preserves exact single-input adjointness `⟨J_gamma(dx), dOut⟩ = ⟨dx, VJP_gamma(dOut)⟩`. -/
theorem vjpGammaBranch_adjoint_identity (cond : Bool) (brTrue brFalse : DiffBranch)
    (inLen : Nat) (dx dOut : Vec)
    (hTrue : ∀ v u, dot (brTrue.jvp v) u = dot v (brTrue.vjp u))
    (hFalse : ∀ v u, dot (brFalse.jvp v) u = dot v (brFalse.vjp u)) :
    dot (jvpGammaBranch cond brTrue brFalse dx) dOut =
      dot dx (vjpGammaBranch cond brTrue brFalse inLen dOut) := by
  cases cond with
  | false =>
      change dot (brFalse.jvp dx) dOut = dot dx (vecAdd (zeroVec inLen) (brFalse.vjp dOut))
      rw [dot_vecAdd_right, dot_zeroVec_right, Int.zero_add, hFalse]
  | true =>
      change dot (brTrue.jvp dx) dOut = dot dx (vecAdd (brTrue.vjp dOut) (zeroVec inLen))
      rw [dot_vecAdd_right, dot_zeroVec_right, Int.add_zero, hTrue]
/-- info: 'ZedVerify.AdVjpGammaArraySet.vjpGammaBranch_adjoint_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.vjpGammaBranch_adjoint_identity

/-! ## Section 4: Theorems 2 & 3 — `ArraySet` In-Bounds & OOB Fallback Soundness -/

theorem inBounds_eq_true (xs : Vec) (idx : Int) (hIn : 0 ≤ idx ∧ idx < xs.length) :
    inBounds xs idx = true := by
  unfold inBounds; exact decide_eq_true hIn
/-- info: 'ZedVerify.AdVjpGammaArraySet.inBounds_eq_true' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.inBounds_eq_true

theorem inBounds_eq_false (xs : Vec) (idx : Int) (hOob : idx < 0 ∨ (xs.length : Int) ≤ idx) :
    inBounds xs idx = false := by
  unfold inBounds; exact decide_eq_false (by omega : ¬ (0 ≤ idx ∧ idx < xs.length))
/-- info: 'ZedVerify.AdVjpGammaArraySet.inBounds_eq_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.inBounds_eq_false

/-- Theorem 2: In-bounds (`0 ≤ idx < xs.length`), `arraySetWithFallback` writes `val` at `idx`
    and `vjpArraySetWithFallback` satisfies exact inner-product adjointness: `dVal = dOut[idx]`,
    untouched `j ≠ idx` retain `dOut[j]`, `dXs[idx] = 0`, and `dFallback = 0`. -/
theorem vjpArraySet_inbounds_adjoint_identity
    (xs : Vec) (idx val : Int) (fallback dXs : Vec) (dVal : Int) (dFallback dOut : Vec)
    (hIn : 0 ≤ idx ∧ idx < xs.length)
    (hdXs : dXs.length = xs.length) (hdOut : dOut.length = xs.length) :
    let res := vjpArraySetWithFallback xs idx val fallback dOut
    arraySetWithFallback xs idx val fallback = xs.set idx.toNat val ∧
    dot (jvpArraySetWithFallback xs idx dXs dVal dFallback) dOut =
      dot dXs res.1 + dVal * res.2.1 + dot dFallback res.2.2 ∧
    (res.2.1 = getAt dOut idx.toNat ∧ dOut[idx.toNat]? = some res.2.1) ∧
    (res.1[idx.toNat]? = some 0 ∧ getAt res.1 idx.toNat = 0) ∧
    (∀ j : Nat, j ≠ idx.toNat → res.1[j]? = dOut[j]?) ∧
    res.1.length = xs.length ∧
    (res.2.2 = zeroVec fallback.length ∧ dot dFallback res.2.2 = 0) := by
  have hb : inBounds xs idx = true := inBounds_eq_true xs idx hIn
  have hkXs : idx.toNat < xs.length := by omega
  have hkDXs : idx.toNat < dXs.length := hdXs.symm ▸ hkXs
  have hkDOut : idx.toNat < dOut.length := hdOut.symm ▸ hkXs
  have hPrimal : arraySetWithFallback xs idx val fallback = xs.set idx.toNat val := by
    unfold arraySetWithFallback; rw [hb]; rfl
  have hRes : vjpArraySetWithFallback xs idx val fallback dOut =
      (dOut.set idx.toNat 0, getAt dOut idx.toNat, zeroVec fallback.length) := by
    unfold vjpArraySetWithFallback; rw [hb]; rfl
  have hJvp : jvpArraySetWithFallback xs idx dXs dVal dFallback = dXs.set idx.toNat dVal := by
    unfold jvpArraySetWithFallback; rw [hb]; rfl
  have hGetSome : dOut[idx.toNat]? = some (getAt dOut idx.toNat) := by
    unfold getAt; rw [List.getElem?_eq_getElem hkDOut]; rfl
  have hSetZero : (dOut.set idx.toNat 0)[idx.toNat]? = some 0 := List.getElem?_set_self hkDOut
  dsimp only; rw [hRes, hJvp]
  refine ⟨hPrimal, ?_, ⟨rfl, hGetSome⟩, ⟨hSetZero, by unfold getAt; rw [hSetZero]; rfl⟩,
    fun j hne => List.getElem?_set_ne (Ne.symm hne),
    by rw [List.length_set, hdOut], ⟨rfl, dot_zeroVec_right dFallback fallback.length⟩⟩
  rw [dot_zeroVec_right, Int.add_zero]
  exact dot_set_decomp dXs dOut idx.toNat dVal hkDXs hkDOut
/-- info: 'ZedVerify.AdVjpGammaArraySet.vjpArraySet_inbounds_adjoint_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.vjpArraySet_inbounds_adjoint_identity

/-- Theorem 3: Out-of-bounds (`idx < 0 ∨ xs.length ≤ idx`), `arraySetWithFallback` returns
    `fallback`, and `vjpArraySetWithFallback` routes 100% of `dOut` to `dFallback` and `0`
    to `dVal` and `dXs`, preserving exact adjointness. -/
theorem vjpArraySet_oob_routes_to_fallback
    (xs : Vec) (idx val : Int) (fallback dXs : Vec) (dVal : Int) (dFallback dOut : Vec)
    (hOob : idx < 0 ∨ (xs.length : Int) ≤ idx) :
    let res := vjpArraySetWithFallback xs idx val fallback dOut
    arraySetWithFallback xs idx val fallback = fallback ∧
    dot (jvpArraySetWithFallback xs idx dXs dVal dFallback) dOut =
      dot dXs res.1 + dVal * res.2.1 + dot dFallback res.2.2 ∧
    res.2.2 = dOut ∧ res.2.1 = 0 ∧
    (res.1 = zeroVec xs.length ∧ dot dXs res.1 = 0) := by
  have hb : inBounds xs idx = false := inBounds_eq_false xs idx hOob
  have hPrimal : arraySetWithFallback xs idx val fallback = fallback := by
    unfold arraySetWithFallback; rw [hb]; rfl
  have hRes : vjpArraySetWithFallback xs idx val fallback dOut = (zeroVec xs.length, 0, dOut) := by
    unfold vjpArraySetWithFallback; rw [hb]; rfl
  have hJvp : jvpArraySetWithFallback xs idx dXs dVal dFallback = dFallback := by
    unfold jvpArraySetWithFallback; rw [hb]; rfl
  dsimp only; rw [hRes, hJvp]
  refine ⟨hPrimal, ?_, rfl, rfl, ⟨rfl, dot_zeroVec_right dXs xs.length⟩⟩
  rw [dot_zeroVec_right, Int.mul_zero, Int.zero_add, Int.zero_add]
/-- info: 'ZedVerify.AdVjpGammaArraySet.vjpArraySet_oob_routes_to_fallback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.vjpArraySet_oob_routes_to_fallback

/-- Unified `ArraySet` + `#outOfBounds` adjoint theorem across all `idx : Int`. -/
theorem vjpArraySet_total_adjoint_identity
    (xs : Vec) (idx val : Int) (fallback dXs : Vec) (dVal : Int) (dFallback dOut : Vec)
    (hdXs : dXs.length = xs.length)
    (hdOut : dOut.length = (arraySetWithFallback xs idx val fallback).length) :
    let res := vjpArraySetWithFallback xs idx val fallback dOut
    dot (jvpArraySetWithFallback xs idx dXs dVal dFallback) dOut =
      dot dXs res.1 + dVal * res.2.1 + dot dFallback res.2.2 := by
  cases hb : inBounds xs idx with
  | true =>
      have hIn : 0 ≤ idx ∧ idx < xs.length := of_decide_eq_true hb
      have hdLen : dOut.length = xs.length := by
        unfold arraySetWithFallback at hdOut; rw [hb] at hdOut
        simp only [ite_true, List.length_set] at hdOut; exact hdOut
      exact (vjpArraySet_inbounds_adjoint_identity xs idx val fallback dXs dVal dFallback dOut hIn hdXs hdLen).2.1
  | false =>
      have hNot : ¬ (0 ≤ idx ∧ idx < xs.length) := of_decide_eq_false hb
      have hOob : idx < 0 ∨ (xs.length : Int) ≤ idx :=
        Decidable.byCases (p := 0 ≤ idx)
          (fun hGe => Or.inr (Int.not_lt.mp (fun hLt => hNot ⟨hGe, hLt⟩)))
          (fun hLt => Or.inl (Int.lt_of_not_ge hLt))
      exact (vjpArraySet_oob_routes_to_fallback xs idx val fallback dXs dVal dFallback dOut hOob).2.1
/-- info: 'ZedVerify.AdVjpGammaArraySet.vjpArraySet_total_adjoint_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.vjpArraySet_total_adjoint_identity

/-! ## Section 5: Theorem 4 — Chained `Gamma` + `ArraySet` Composition Soundness -/

/-- Theorem 4: Chained `Gamma` selecting between `ArraySet` (+ `#outOfBounds` fallback) and
    an outer fallback branch `alt` preserves exact reverse-mode adjointness on all paths. -/
theorem vjp_compose_gamma_arrayset_sound
    (cond : Bool) (xs : Vec) (idx val : Int) (fbInner alt dXs : Vec) (dVal : Int)
    (dFbInner dAlt dOut : Vec)
    (hdXs : dXs.length = xs.length)
    (hdOut : dOut.length = (evalComposeGammaArraySet cond xs idx val fbInner alt).length) :
    let res := vjpComposeGammaArraySet cond xs idx val fbInner alt dOut
    dot (jvpComposeGammaArraySet cond xs idx dXs dVal dFbInner dAlt) dOut =
      dot dXs res.1 + dVal * res.2.1 + dot dFbInner res.2.2.1 + dot dAlt res.2.2.2 ∧
    (cond = false → res = (zeroVec xs.length, 0, zeroVec fbInner.length, dOut)) ∧
    (cond = true → (0 ≤ idx ∧ idx < xs.length) →
      res = (dOut.set idx.toNat 0, getAt dOut idx.toNat,
             zeroVec fbInner.length, zeroVec alt.length)) ∧
    (cond = true → (idx < 0 ∨ (xs.length : Int) ≤ idx) →
      res = (zeroVec xs.length, 0, dOut, zeroVec alt.length)) := by
  cases cond with
  | false =>
      have hRes : vjpComposeGammaArraySet false xs idx val fbInner alt dOut =
          (zeroVec xs.length, 0, zeroVec fbInner.length, dOut) := by
        unfold vjpComposeGammaArraySet vjpGamma vjpArraySetWithFallback arraySetWithFallback
        cases hb : inBounds xs idx with
        | true => simp only [Bool.false_eq_true, ↓reduceIte, List.length_set]; rw [set_zeroVec_zero, getAt_zeroVec]
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only; rw [hRes]
      refine ⟨?_, fun _ => rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
      change dot dAlt dOut =
        dot dXs (zeroVec xs.length) + dVal * 0 + dot dFbInner (zeroVec fbInner.length) + dot dAlt dOut
      rw [dot_zeroVec_right, Int.mul_zero, dot_zeroVec_right, Int.zero_add, Int.zero_add, Int.zero_add]
  | true =>
      have hAdj := vjpArraySet_total_adjoint_identity xs idx val fbInner dXs dVal dFbInner dOut hdXs hdOut
      dsimp only
      refine ⟨?_, fun h => Bool.noConfusion h, ?_, ?_⟩
      · change dot (jvpArraySetWithFallback xs idx dXs dVal dFbInner) dOut =
          dot dXs (vjpArraySetWithFallback xs idx val fbInner dOut).1 +
          dVal * (vjpArraySetWithFallback xs idx val fbInner dOut).2.1 +
          dot dFbInner (vjpArraySetWithFallback xs idx val fbInner dOut).2.2 +
          dot dAlt (zeroVec alt.length)
        rw [dot_zeroVec_right, Int.add_zero]; exact hAdj
      · intro _ hIn; have hb := inBounds_eq_true xs idx hIn
        unfold vjpComposeGammaArraySet vjpGamma vjpArraySetWithFallback
        simp only [↓reduceIte, hb]
      · intro _ hOob; have hb := inBounds_eq_false xs idx hOob
        unfold vjpComposeGammaArraySet vjpGamma vjpArraySetWithFallback
        simp only [↓reduceIte, hb, Bool.false_eq_true]
/-- info: 'ZedVerify.AdVjpGammaArraySet.vjp_compose_gamma_arrayset_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.vjp_compose_gamma_arrayset_sound

/-- Corollary: When both `#outOfBounds` and outer `Gamma` else-arm pass through shared `xs`,
    accumulating `gXsTotal = vecAdd gXs (vecAdd gFbInner gAlt)` preserves exact adjointness. -/
theorem vjp_compose_gamma_arrayset_shared_xs_sound
    (cond : Bool) (xs : Vec) (idx val : Int) (dXs : Vec) (dVal : Int) (dOut : Vec)
    (hdXs : dXs.length = xs.length)
    (hdOut : dOut.length = (evalComposeGammaArraySet cond xs idx val xs xs).length) :
    let res := vjpComposeGammaArraySet cond xs idx val xs xs dOut
    let gXsTotal := vecAdd res.1 (vecAdd res.2.2.1 res.2.2.2)
    dot (jvpComposeGammaArraySet cond xs idx dXs dVal dXs dXs) dOut =
      dot dXs gXsTotal + dVal * res.2.1 := by
  have h := (vjp_compose_gamma_arrayset_sound cond xs idx val xs xs dXs dVal dXs dXs dOut hdXs hdOut).1
  dsimp only at h ⊢; rw [dot_vecAdd_right, dot_vecAdd_right]; omega
/-- info: 'ZedVerify.AdVjpGammaArraySet.vjp_compose_gamma_arrayset_shared_xs_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.vjp_compose_gamma_arrayset_shared_xs_sound

/-! ## Section 6: Fail-Closed Negative Controls -/

/-- Buggy `ArraySet` VJP that forgets to zero the overwritten slot `idx` in `dXs`. -/
def buggyVjpArraySetNoZeroSlot (xs : Vec) (idx _val : Int) (fallback dOut : Vec) :
    Vec × Int × Vec :=
  if inBounds xs idx then (dOut, getAt dOut idx.toNat, zeroVec fallback.length)
  else (zeroVec xs.length, 0, dOut)

/-- Buggy `Gamma` VJP that fails to mask the inactive branch adjoint to zero. -/
def buggyVjpGammaUnmasked (_cond : Bool) (_brTrue _brFalse dOut : Vec) : Vec × Vec := (dOut, dOut)

/-- Buggy chained `Gamma` + `ArraySet` VJP using `buggyVjpGammaUnmasked`. -/
def buggyVjpComposeGammaUnmasked (cond : Bool) (xs : Vec) (idx val : Int)
    (fbInner alt dOut : Vec) : Vec × Int × Vec × Vec :=
  let (dBrTrue, dAlt) := buggyVjpGammaUnmasked cond (arraySetWithFallback xs idx val fbInner) alt dOut
  let (dXs, dVal, dFbInner) := vjpArraySetWithFallback xs idx val fbInner dBrTrue
  (dXs, dVal, dFbInner, dAlt)

/-- Buggy `ArraySet` VJP that wrongly routes OOB cotangent to `dXs` instead of `dFallback`. -/
def buggyVjpArraySetOobToXs (xs : Vec) (idx _val : Int) (fallback dOut : Vec) :
    Vec × Int × Vec :=
  if inBounds xs idx then (dOut.set idx.toNat 0, getAt dOut idx.toNat, zeroVec fallback.length)
  else (dOut, 0, zeroVec fallback.length)

/-- Negative Control 1: Omitting slot-`idx` zeroing in `dXs` strictly breaks the reverse-mode
    adjoint identity (`237 ≠ 198`, leaking `dXs[1] * dOut[1] = 39`), whereas
    `vjpArraySetWithFallback` matches the exact JVP inner product (`198 = 198`). -/
theorem neg_ctrl_missing_zero_written_slot_breaks_adjoint :
    let xs : Vec := [10, 20, 30]
    let fb : Vec := [1, 2, 3]
    let dXs : Vec := [2, 3, 5]
    let dFb : Vec := [1, 1, 1]
    let dOut : Vec := [11, 13, 17]
    let lhs := dot (jvpArraySetWithFallback xs 1 dXs 7 dFb) dOut
    let ok := vjpArraySetWithFallback xs 1 99 fb dOut
    let bad := buggyVjpArraySetNoZeroSlot xs 1 99 fb dOut
    lhs = 198 ∧
    dot dXs ok.1 + 7 * ok.2.1 + dot dFb ok.2.2 = lhs ∧
    dot dXs bad.1 + 7 * bad.2.1 + dot dFb bad.2.2 = 237 ∧
    dot dXs bad.1 + 7 * bad.2.1 + dot dFb bad.2.2 ≠ lhs := by
  decide
/-- info: 'ZedVerify.AdVjpGammaArraySet.neg_ctrl_missing_zero_written_slot_breaks_adjoint' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.neg_ctrl_missing_zero_written_slot_breaks_adjoint

/-- Negative Control 2: Failing to mask the inactive `Gamma` branch adjoint to zero leaks
    nonzero gradients into the inactive branch (`[11, 13] ≠ [0, 0]`), corrupts shared-input
    gradient accumulation (`[22, 26] ≠ [11, 13]`), and breaks adjointness both standalone
    (`207 ≠ 61`) and composed with `ArraySet` (`cond = false`: leaks `dVal = 13`, `284 ≠ 86`). -/
theorem neg_ctrl_unmasked_inactive_branch_corrupts_grad :
    let brT : Vec := [10, 20]; let brF : Vec := [30, 40]
    let dT : Vec := [2, 3]; let dF : Vec := [5, 7]; let dOut : Vec := [11, 13]
    let lhs := dot (jvpGamma true dT dF) dOut
    let ok := vjpGamma true brT brF dOut
    let bad := buggyVjpGammaUnmasked true brT brF dOut
    let dXs : Vec := [2, 3, 5]; let dFb : Vec := [1, 1, 1]; let dAlt : Vec := [2, 1, 3]
    let dOut3 : Vec := [11, 13, 17]
    let lhsC := dot (jvpComposeGammaArraySet false [10, 20, 30] 1 dXs 7 dFb dAlt) dOut3
    let okC := vjpComposeGammaArraySet false [10, 20, 30] 1 99 [1, 2, 3] [4, 5, 6] dOut3
    let badC := buggyVjpComposeGammaUnmasked false [10, 20, 30] 1 99 [1, 2, 3] [4, 5, 6] dOut3
    lhs = 61 ∧ ok.2 = [0, 0] ∧ dot dT ok.1 + dot dF ok.2 = lhs ∧
    bad.2 ≠ [0, 0] ∧ dot dT bad.1 + dot dF bad.2 ≠ lhs ∧
    vecAdd ok.1 ok.2 = [11, 13] ∧ vecAdd bad.1 bad.2 ≠ [11, 13] ∧
    lhsC = 86 ∧ okC.2.1 = 0 ∧
    dot dXs okC.1 + 7 * okC.2.1 + dot dFb okC.2.2.1 + dot dAlt okC.2.2.2 = lhsC ∧
    badC.2.1 = 13 ∧
    dot dXs badC.1 + 7 * badC.2.1 + dot dFb badC.2.2.1 + dot dAlt badC.2.2.2 ≠ lhsC := by
  decide
/-- info: 'ZedVerify.AdVjpGammaArraySet.neg_ctrl_unmasked_inactive_branch_corrupts_grad' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.neg_ctrl_unmasked_inactive_branch_corrupts_grad

/-- Negative Control 3: Routing out-of-bounds (`idx = 5 ≥ 2` or `idx = -1 < 0`) cotangent to
    `dXs` instead of `dFallback` breaks adjointness (`85 ≠ 133`), whereas
    `vjpArraySetWithFallback` routes 100% of `dOut` to `dFallback` (`133 = 133`). -/
theorem neg_ctrl_oob_wrong_routing_breaks_adjoint :
    let xs : Vec := [10, 20]; let fb : Vec := [1, 2]
    let dXs : Vec := [3, 4]; let dFb : Vec := [5, 6]; let dOut : Vec := [11, 13]
    let lhsHi := dot (jvpArraySetWithFallback xs 5 dXs 7 dFb) dOut
    let okHi := vjpArraySetWithFallback xs 5 99 fb dOut
    let badHi := buggyVjpArraySetOobToXs xs 5 99 fb dOut
    let lhsLo := dot (jvpArraySetWithFallback xs (-1) dXs 7 dFb) dOut
    let okLo := vjpArraySetWithFallback xs (-1) 99 fb dOut
    let badLo := buggyVjpArraySetOobToXs xs (-1) 99 fb dOut
    lhsHi = 133 ∧ dot dXs okHi.1 + 7 * okHi.2.1 + dot dFb okHi.2.2 = lhsHi ∧
    dot dXs badHi.1 + 7 * badHi.2.1 + dot dFb badHi.2.2 = 85 ∧
    dot dXs badHi.1 + 7 * badHi.2.1 + dot dFb badHi.2.2 ≠ lhsHi ∧
    lhsLo = 133 ∧ dot dXs okLo.1 + 7 * okLo.2.1 + dot dFb okLo.2.2 = lhsLo ∧
    dot dXs badLo.1 + 7 * badLo.2.1 + dot dFb badLo.2.2 ≠ lhsLo := by
  decide
/-- info: 'ZedVerify.AdVjpGammaArraySet.neg_ctrl_oob_wrong_routing_breaks_adjoint' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySet.neg_ctrl_oob_wrong_routing_breaks_adjoint

end ZedVerify.AdVjpGammaArraySet
