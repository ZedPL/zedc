/-
  Wave 90 Formal Proof (`w90_lean_10_n8_poly_residual`):
  Polynomial Root-Finder Horner Evaluation & Residual-Certificate Acceptance Soundness
  (CLAUDE_AUDIT N8).

  Standalone zero-trust Lean 4.36 mechanization for `zed/lib/math/poly_roots.zed`
  (`run_root_solver`, `RootsResult`, `PolyErr`) and
  `zed/lib/math/poly_roots_helpers.zed` (`eval_deriv_raw`, `deriv_raw`, `trim_raw`,
  `deflate_zeros`).

  Models and proves (using ONLY Lean 4.36 core / `Init`, ZERO external imports):
    1. Canonical ascending-degree polynomial representation `Poly = List Int`
       (`c_0 + c_1 x + ... + c_d x^d`), naive power-series evaluation `polyEvalNaive`,
       formal derivative `polyDeriv`, trailing-zero canonicalization `trimTrailingZeros`,
       zero-root deflation `deflateZeros`, and linear factor multiplication `polyMulLinear`.
    2. Single-pass descending Horner evaluation (`hornerEval`) and simultaneous
       `(P(x), P'(x))` Horner evaluation (`hornerEvalDeriv`), proving exact equivalence
       with naive power-series evaluation and the formal derivative (`hornerEval_eq_naive`,
       `hornerEvalDeriv_fst_eq_horner`, `hornerEvalDeriv_snd_eq_deriv`), plus invariance
       under trailing-zero trimming and linearity.
    3. Residual-certificate acceptance gate (`acceptRootWithCert`) and fail-closed error
       algebra (`PolyErr`), proving every accepted root carries an exact certificate
       satisfying `|P(r)| <= eps`, monotonicity in `eps`, and fail-closed rejection on
       large residuals or zero polynomials.
    4. Guarded Newton-Raphson iteration (`newtonStep`, `newtonLoop`, `newtonSolveCertified`),
       proving exact-root fixed-point preservation, zero-derivative fail-closed rejection,
       bounded iteration count, residual-certificate soundness `|P(r)| <= eps`, and strict
       fail-closed behavior on non-convergence, non-finite inputs, invalid budgets, and
       zero polynomials — never silently returning a bad root.
    5. Multi-root batch residual certification (`maxResidual`, `certifyRootBatch`),
       mirroring `RootsResult.max_residual`, proving `maxResidual <= eps` iff every root
       in the batch satisfies `|P(r)| <= eps`, and fail-closed rejection if any root fails.
    6. Six concrete negative-control refutation theorems (`¬ ...`) proving buggy solver
       variants (silent non-convergence return, step-size-only acceptance without residual
       check, zero-derivative fallback acceptance, unverified batch telemetry, reversed
       Horner fold, and non-finite guard bypass) violate soundness.
    7. Ten executable `rfl` / `decide` witnesses covering exact roots, approximate roots,
       multi-root batches, simultaneous Horner evaluation, and fail-closed error paths.
    8. Master soundness theorem (`poly_root_newton_residual_certificate_master_soundness`)
       audited with `#print axioms` (zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`).
-/

namespace ZedVerify.PolyRootNewtonResidualCertificateSound

/-! === PART 1: CANONICAL POLYNOMIAL REPRESENTATION & NAIVE EVALUATION === -/

/-- Ascending-degree polynomial `c_0 + c_1 x + ... + c_d x^d` matching `Poly.coeffs`. -/
abbrev Poly := List Int

/-- Canonical power-series evaluation `∑_{k} c_k * x^k` via recursive Horner-free definition. -/
def polyEvalNaive : Poly → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * polyEvalNaive cs x

/-- Formal derivative helper multiplying `c_{k}` by `k`. -/
def polyDerivAux (k : Nat) : Poly → Poly
  | [] => []
  | c :: cs => c * Int.ofNat k :: polyDerivAux (k + 1) cs

/-- Formal derivative `P'(x)` matching `deriv_raw` in `poly_roots_helpers.zed`. -/
def polyDeriv : Poly → Poly
  | [] => []
  | _ :: cs => polyDerivAux 1 cs

/-- Drops leading zeros from a reversed coefficient list. -/
def dropLeadingZeros : List Int → List Int
  | [] => []
  | c :: cs => if c = 0 then dropLeadingZeros cs else c :: cs

/-- Strips trailing zeros from ascending-degree coefficients (`trim_raw(cs, 0.0)`). -/
def trimTrailingZeros (cs : Poly) : Poly :=
  (dropLeadingZeros cs.reverse).reverse

/-- Deflates leading zero roots `x^m`, returning `(m, remainder)` (`deflate_zeros`). -/
def deflateZeros : Poly → Nat × Poly
  | [] => (0, [])
  | c :: cs =>
    if c = 0 then
      let (m, q) := deflateZeros cs
      (m + 1, q)
    else
      (0, c :: cs)

/-- Pointwise polynomial addition. -/
def polyAdd : Poly → Poly → Poly
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

/-- Scalar multiplication of a polynomial. -/
def polyScale (s : Int) : Poly → Poly
  | [] => []
  | c :: cs => (s * c) :: polyScale s cs

/-- Multiply polynomial `P(x)` by linear factor `(x - r)`. -/
def polyMulLinear (cs : Poly) (r : Int) : Poly :=
  polyAdd (0 :: cs) (polyScale (-r) cs)

theorem polyEvalNaive_nil (x : Int) : polyEvalNaive [] x = 0 := rfl

theorem polyEvalNaive_cons (c : Int) (cs : Poly) (x : Int) :
    polyEvalNaive (c :: cs) x = c + x * polyEvalNaive cs x := rfl

theorem polyEvalNaive_append (as bs : Poly) (x : Int) :
    polyEvalNaive (as ++ bs) x = polyEvalNaive as x + x ^ as.length * polyEvalNaive bs x := by
  induction as with
  | nil =>
    simp [polyEvalNaive]
  | cons a rest ih =>
    simp only [List.cons_append, polyEvalNaive, List.length_cons, ih]
    rw [Int.pow_succ]
    have hmul : x * (polyEvalNaive rest x + x ^ rest.length * polyEvalNaive bs x) =
        x * polyEvalNaive rest x + x ^ rest.length * x * polyEvalNaive bs x := by
      rw [Int.mul_add]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm x (x ^ rest.length)]
    rw [hmul, Int.add_assoc]

theorem polyEvalNaive_append_zero (cs : Poly) (x : Int) :
    polyEvalNaive (cs ++ [0]) x = polyEvalNaive cs x := by
  rw [polyEvalNaive_append]
  simp [polyEvalNaive]

theorem polyEvalNaive_dropLeadingZeros_reverse (rev : List Int) (x : Int) :
    polyEvalNaive (dropLeadingZeros rev).reverse x = polyEvalNaive rev.reverse x := by
  induction rev with
  | nil => rfl
  | cons c rest ih =>
    simp only [dropLeadingZeros]
    split
    · next hc =>
      subst hc
      rw [ih, List.reverse_cons, polyEvalNaive_append_zero]
    · rfl

theorem trimTrailingZeros_eval_eq (cs : Poly) (x : Int) :
    polyEvalNaive (trimTrailingZeros cs) x = polyEvalNaive cs x := by
  unfold trimTrailingZeros
  rw [polyEvalNaive_dropLeadingZeros_reverse, List.reverse_reverse]

theorem dropLeadingZeros_idempotent (xs : List Int) :
    dropLeadingZeros (dropLeadingZeros xs) = dropLeadingZeros xs := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
    simp only [dropLeadingZeros]
    split
    · exact ih
    · next hc => simp [dropLeadingZeros, hc]

theorem trimTrailingZeros_idempotent (cs : Poly) :
    trimTrailingZeros (trimTrailingZeros cs) = trimTrailingZeros cs := by
  unfold trimTrailingZeros
  rw [List.reverse_reverse, dropLeadingZeros_idempotent]

theorem deflateZeros_eval_eq (cs : Poly) (x : Int) :
    polyEvalNaive cs x = x ^ (deflateZeros cs).1 * polyEvalNaive (deflateZeros cs).2 x := by
  induction cs with
  | nil => simp [deflateZeros, polyEvalNaive]
  | cons c rest ih =>
    simp only [deflateZeros]
    split
    · next hc =>
      subst hc
      simp only [polyEvalNaive, Int.zero_add]
      rw [ih, Int.pow_succ, Int.mul_comm (x ^ (deflateZeros rest).1) x, Int.mul_assoc]
    · simp [polyEvalNaive]

theorem deflateZeros_zero_root (cs : Poly) (hm : 0 < (deflateZeros cs).1) :
    polyEvalNaive cs 0 = 0 := by
  rw [deflateZeros_eval_eq]
  cases h : (deflateZeros cs).1 with
  | zero => omega
  | succ k =>
    rw [Int.pow_succ, Int.mul_zero, Int.zero_mul]

theorem polyEvalNaive_add (as bs : Poly) (x : Int) :
    polyEvalNaive (polyAdd as bs) x = polyEvalNaive as x + polyEvalNaive bs x := by
  induction as generalizing bs with
  | nil => simp [polyAdd, polyEvalNaive]
  | cons a rest ih =>
    cases bs with
    | nil => simp [polyAdd, polyEvalNaive]
    | cons b brest =>
      simp only [polyAdd, polyEvalNaive, ih, Int.mul_add]
      omega

theorem polyEvalNaive_scale (s : Int) (cs : Poly) (x : Int) :
    polyEvalNaive (polyScale s cs) x = s * polyEvalNaive cs x := by
  induction cs with
  | nil => simp [polyScale, polyEvalNaive]
  | cons c rest ih =>
    simp only [polyScale, polyEvalNaive, ih, Int.mul_add]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm x s, Int.mul_assoc]

theorem polyMulLinear_eval (cs : Poly) (r x : Int) :
    polyEvalNaive (polyMulLinear cs r) x = (x - r) * polyEvalNaive cs x := by
  unfold polyMulLinear
  rw [polyEvalNaive_add, polyEvalNaive_cons, polyEvalNaive_scale]
  rw [Int.zero_add, Int.sub_mul, Int.neg_mul, Int.sub_eq_add_neg]

theorem polyMulLinear_root (cs : Poly) (r : Int) :
    polyEvalNaive (polyMulLinear cs r) r = 0 := by
  rw [polyMulLinear_eval, Int.sub_self, Int.zero_mul]

/-! === PART 2: HORNER EVALUATION & SIMULTANEOUS `(P(x), P'(x))` SOUNDNESS === -/

/-- Descending Horner accumulator fold over reversed coefficients. -/
def hornerFold (x : Int) (acc : Int) : List Int → Int
  | [] => acc
  | c :: cs => hornerFold x (acc * x + c) cs

/-- Horner's method polynomial evaluation `P(x)` matching `eval_deriv_raw`. -/
def hornerEval (cs : Poly) (x : Int) : Int :=
  hornerFold x 0 cs.reverse

/-- Single-pass simultaneous `(P(x), P'(x))` Horner accumulator loop (`eval_deriv_raw`). -/
def hornerDerivFold (x : Int) (val der : Int) : List Int → Int × Int
  | [] => (val, der)
  | c :: cs => hornerDerivFold x (val * x + c) (der * x + val) cs

/-- Single-pass simultaneous `(P(x), P'(x))` evaluation via Horner's method. -/
def hornerEvalDeriv (cs : Poly) (x : Int) : Int × Int :=
  hornerDerivFold x 0 0 cs.reverse

theorem hornerFold_append (x acc : Int) (as bs : List Int) :
    hornerFold x acc (as ++ bs) = hornerFold x (hornerFold x acc as) bs := by
  induction as generalizing acc with
  | nil => rfl
  | cons c rest ih => exact ih (acc * x + c)

theorem hornerFold_shift (x acc : Int) (rev : List Int) :
    hornerFold x acc rev = acc * x ^ rev.length + hornerFold x 0 rev := by
  induction rev generalizing acc with
  | nil => simp [hornerFold]
  | cons c rest ih =>
    simp only [hornerFold, List.length_cons]
    rw [ih (acc * x + c), ih (0 * x + c)]
    rw [Int.zero_mul, Int.zero_add]
    rw [Int.add_mul, Int.mul_assoc, Int.pow_succ, Int.mul_comm (x ^ rest.length) x]
    omega

theorem hornerEval_nil (x : Int) : hornerEval [] x = 0 := rfl

theorem hornerEval_cons (c : Int) (cs : Poly) (x : Int) :
    hornerEval (c :: cs) x = c + x * hornerEval cs x := by
  unfold hornerEval
  rw [List.reverse_cons, hornerFold_append]
  simp only [hornerFold]
  rw [Int.mul_comm (hornerFold x 0 cs.reverse) x, Int.add_comm]

/-- Core Theorem: Descending Horner evaluation equals canonical power-series evaluation. -/
theorem hornerEval_eq_naive (cs : Poly) (x : Int) :
    hornerEval cs x = polyEvalNaive cs x := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [hornerEval_cons, polyEvalNaive_cons, ih]

theorem hornerDerivFold_fst (x val der : Int) (rev : List Int) :
    (hornerDerivFold x val der rev).1 = hornerFold x val rev := by
  induction rev generalizing val der with
  | nil => rfl
  | cons c rest ih => exact ih (val * x + c) (der * x + val)

/-- First component of single-pass `hornerEvalDeriv` equals `hornerEval`. -/
theorem hornerEvalDeriv_fst_eq_horner (cs : Poly) (x : Int) :
    (hornerEvalDeriv cs x).1 = hornerEval cs x :=
  hornerDerivFold_fst x 0 0 cs.reverse

theorem hornerDerivFold_append (x val der : Int) (as bs : List Int) :
    hornerDerivFold x val der (as ++ bs) =
      let p := hornerDerivFold x val der as
      hornerDerivFold x p.1 p.2 bs := by
  induction as generalizing val der with
  | nil => rfl
  | cons c rest ih => exact ih (val * x + c) (der * x + val)

theorem hornerEvalDeriv_cons (c : Int) (cs : Poly) (x : Int) :
    hornerEvalDeriv (c :: cs) x =
      (c + x * (hornerEvalDeriv cs x).1,
       (hornerEvalDeriv cs x).1 + x * (hornerEvalDeriv cs x).2) := by
  unfold hornerEvalDeriv
  rw [List.reverse_cons, hornerDerivFold_append]
  simp only [hornerDerivFold]
  apply Prod.ext
  · dsimp only
    rw [Int.mul_comm _ x, Int.add_comm]
  · dsimp only
    rw [Int.mul_comm _ x, Int.add_comm]

theorem polyDerivAux_eval_shift (k : Nat) (cs : Poly) (x : Int) :
    polyEvalNaive (polyDerivAux (k + 1) cs) x =
      polyEvalNaive (polyDerivAux k cs) x + polyEvalNaive cs x := by
  induction cs generalizing k with
  | nil => simp [polyDerivAux, polyEvalNaive]
  | cons c rest ih =>
    simp only [polyDerivAux, polyEvalNaive]
    rw [ih (k + 1)]
    have hk : Int.ofNat (k + 1) = Int.ofNat k + 1 := by simp [Int.ofNat_eq_natCast]
    rw [hk, Int.mul_add, Int.mul_one, Int.mul_add]
    omega

theorem polyEvalNaive_polyDeriv_cons (c : Int) (cs : Poly) (x : Int) :
    polyEvalNaive (polyDeriv (c :: cs)) x =
      polyEvalNaive cs x + x * polyEvalNaive (polyDeriv cs) x := by
  cases cs with
  | nil => simp [polyDeriv, polyDerivAux, polyEvalNaive]
  | cons c1 rest =>
    simp only [polyDeriv, polyDerivAux, polyEvalNaive]
    rw [polyDerivAux_eval_shift 1 rest x]
    have h1 : Int.ofNat 1 = 1 := rfl
    rw [h1, Int.mul_one, Int.mul_add]
    omega

/-- Core Theorem: Second component of single-pass `hornerEvalDeriv` equals exact `P'(x)`. -/
theorem hornerEvalDeriv_snd_eq_deriv (cs : Poly) (x : Int) :
    (hornerEvalDeriv cs x).2 = hornerEval (polyDeriv cs) x := by
  rw [hornerEval_eq_naive]
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [hornerEvalDeriv_cons, polyEvalNaive_polyDeriv_cons]
    simp only
    rw [hornerEvalDeriv_fst_eq_horner, hornerEval_eq_naive, ih]

/-- Combined exactness of simultaneous single-pass Horner `(P(x), P'(x))`. -/
theorem hornerEvalDeriv_eq_pair_naive (cs : Poly) (x : Int) :
    hornerEvalDeriv cs x = (polyEvalNaive cs x, polyEvalNaive (polyDeriv cs) x) := by
  have h1 : (hornerEvalDeriv cs x).1 = polyEvalNaive cs x := by
    rw [hornerEvalDeriv_fst_eq_horner, hornerEval_eq_naive]
  have h2 : (hornerEvalDeriv cs x).2 = polyEvalNaive (polyDeriv cs) x := by
    rw [hornerEvalDeriv_snd_eq_deriv, hornerEval_eq_naive]
  cases h : hornerEvalDeriv cs x with
  | mk v d =>
    simp [h] at h1 h2
    rw [h1, h2]

theorem hornerEval_trimTrailingZeros (cs : Poly) (x : Int) :
    hornerEval (trimTrailingZeros cs) x = hornerEval cs x := by
  rw [hornerEval_eq_naive, hornerEval_eq_naive, trimTrailingZeros_eval_eq]

theorem polyDeriv_append_zero (cs : Poly) (x : Int) :
    polyEvalNaive (polyDeriv (cs ++ [0])) x = polyEvalNaive (polyDeriv cs) x := by
  induction cs with
  | nil => simp [polyDeriv, polyDerivAux, polyEvalNaive]
  | cons c rest ih =>
    simp only [List.cons_append]
    rw [polyEvalNaive_polyDeriv_cons, polyEvalNaive_polyDeriv_cons, polyEvalNaive_append_zero, ih]

theorem polyDeriv_dropLeadingZeros_reverse (rev : List Int) (x : Int) :
    polyEvalNaive (polyDeriv (dropLeadingZeros rev).reverse) x =
      polyEvalNaive (polyDeriv rev.reverse) x := by
  induction rev with
  | nil => rfl
  | cons c rest ih =>
    simp only [dropLeadingZeros]
    split
    · next hc =>
      subst hc
      rw [ih, List.reverse_cons, polyDeriv_append_zero]
    · rfl

theorem hornerEvalDeriv_trimTrailingZeros (cs : Poly) (x : Int) :
    hornerEvalDeriv (trimTrailingZeros cs) x = hornerEvalDeriv cs x := by
  rw [hornerEvalDeriv_eq_pair_naive, hornerEvalDeriv_eq_pair_naive]
  rw [trimTrailingZeros_eval_eq]
  congr 1
  unfold trimTrailingZeros
  rw [polyDeriv_dropLeadingZeros_reverse, List.reverse_reverse]

theorem hornerEval_add (as bs : Poly) (x : Int) :
    hornerEval (polyAdd as bs) x = hornerEval as x + hornerEval bs x := by
  rw [hornerEval_eq_naive, hornerEval_eq_naive, hornerEval_eq_naive, polyEvalNaive_add]

theorem hornerEval_scale (s : Int) (cs : Poly) (x : Int) :
    hornerEval (polyScale s cs) x = s * hornerEval cs x := by
  rw [hornerEval_eq_naive, hornerEval_eq_naive, polyEvalNaive_scale]

/-! === PART 3: RESIDUAL CERTIFICATES & FAIL-CLOSED ACCEPTANCE GATE === -/

/-- Fail-closed error atoms matching `PolyErr` in `zed/lib/math/poly_roots.zed`. -/
inductive PolyErr where
  | nonFinite
  | zeroDivisor
  | invalidMaxIter
  | zeroDerivative
  | nonConvergent
  | residualExceeded
deriving DecidableEq, Repr

/-- Certified single-root output carrying the root, verified residual `|P(r)|`, and iterations. -/
structure RootCert where
  root : Int
  residual : Nat
  iters : Nat
deriving DecidableEq, Repr

/-- Certified multi-root batch output matching `RootsResult` (`roots`, `iters`, `max_residual`). -/
structure BatchRootsCert where
  roots : List Int
  iters : Nat
  maxResidual : Nat
deriving DecidableEq, Repr

/-- Absolute polynomial residual `|P(r)|` computed via Horner's method. -/
def absResidual (cs : Poly) (r : Int) : Nat :=
  (hornerEval cs r).natAbs

theorem absResidual_eq_naive (cs : Poly) (r : Int) :
    absResidual cs r = (polyEvalNaive cs r).natAbs := by
  unfold absResidual
  rw [hornerEval_eq_naive]

theorem absResidual_trimTrailingZeros (cs : Poly) (r : Int) :
    absResidual (trimTrailingZeros cs) r = absResidual cs r := by
  unfold absResidual
  rw [hornerEval_trimTrailingZeros]

/-- Fail-closed residual-certificate acceptance gate for a candidate root `r`. -/
def acceptRootWithCert (cs : Poly) (r : Int) (eps : Nat) (iters : Nat) :
    Except PolyErr RootCert :=
  let pc := trimTrailingZeros cs
  if pc.isEmpty then
    .error .zeroDivisor
  else
    let res := absResidual pc r
    if res ≤ eps then
      .ok { root := r, residual := res, iters := iters }
    else
      .error .residualExceeded

theorem acceptRootWithCert_sound (cs : Poly) (r : Int) (eps iters : Nat) (cert : RootCert)
    (h : acceptRootWithCert cs r eps iters = .ok cert) :
    cert.root = r ∧
    cert.residual = (polyEvalNaive cs cert.root).natAbs ∧
    cert.residual ≤ eps ∧
    (polyEvalNaive cs cert.root).natAbs ≤ eps ∧
    trimTrailingZeros cs ≠ [] := by
  unfold acceptRootWithCert at h
  simp only at h
  split at h
  · cases h
  · next hne =>
    split at h
    · next hle =>
      injection h with hcert
      subst hcert
      have hres : absResidual (trimTrailingZeros cs) r = (polyEvalNaive cs r).natAbs := by
        rw [absResidual_trimTrailingZeros, absResidual_eq_naive]
      refine ⟨rfl, hres, hle, ?_, ?_⟩
      · rw [← hres]; exact hle
      · intro hemp
        simp [hemp] at hne
    · cases h

theorem acceptRootWithCert_rejects_large_residual (cs : Poly) (r : Int) (eps iters : Nat)
    (hne : trimTrailingZeros cs ≠ [])
    (hgt : eps < (polyEvalNaive cs r).natAbs) :
    acceptRootWithCert cs r eps iters = .error .residualExceeded := by
  unfold acceptRootWithCert
  simp only
  have his : (trimTrailingZeros cs).isEmpty = false := by
    cases h : trimTrailingZeros cs with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  rw [his]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hres : absResidual (trimTrailingZeros cs) r = (polyEvalNaive cs r).natAbs := by
    rw [absResidual_trimTrailingZeros, absResidual_eq_naive]
  rw [hres]
  have hnot : ¬ (polyEvalNaive cs r).natAbs ≤ eps := by omega
  simp [hnot]

theorem acceptRootWithCert_rejects_zero_poly (cs : Poly) (r : Int) (eps iters : Nat)
    (hzero : trimTrailingZeros cs = []) :
    acceptRootWithCert cs r eps iters = .error .zeroDivisor := by
  unfold acceptRootWithCert
  simp [hzero]

theorem acceptRootWithCert_monotonic_eps (cs : Poly) (r : Int) (eps1 eps2 iters : Nat)
    (cert : RootCert) (hle : eps1 ≤ eps2)
    (h : acceptRootWithCert cs r eps1 iters = .ok cert) :
    acceptRootWithCert cs r eps2 iters = .ok cert := by
  unfold acceptRootWithCert at h ⊢
  simp only at h ⊢
  split at h
  · cases h
  · next hne =>
    simp only [hne]
    split at h
    · next hres =>
      have hres2 : absResidual (trimTrailingZeros cs) r ≤ eps2 := Nat.le_trans hres hle
      simp only [hres2, ↓reduceIte]
      exact h
    · cases h

/-! === PART 4: GUARDED NEWTON-RAPHSON ITERATION & FAIL-CLOSED CONVERGENCE === -/

/-- Guarded integer Newton-Raphson step `x' = x - P(x) / P'(x)` using single-pass Horner. -/
def newtonStep (cs : Poly) (x : Int) : Except PolyErr Int :=
  let (v, d) := hornerEvalDeriv cs x
  if v = 0 then
    .ok x
  else if d = 0 then
    .error .zeroDerivative
  else
    .ok (x - v / d)

theorem newtonStep_exact_root_fixed_point (cs : Poly) (x : Int)
    (hroot : polyEvalNaive cs x = 0) :
    newtonStep cs x = .ok x := by
  unfold newtonStep
  rw [hornerEvalDeriv_eq_pair_naive]
  simp [hroot]

theorem newtonStep_zero_deriv_fails_closed (cs : Poly) (x : Int)
    (hval : polyEvalNaive cs x ≠ 0)
    (hder : polyEvalNaive (polyDeriv cs) x = 0) :
    newtonStep cs x = .error .zeroDerivative := by
  unfold newtonStep
  rw [hornerEvalDeriv_eq_pair_naive]
  simp [hval, hder]

/-- Bounded Newton-Raphson loop with residual-certificate acceptance at every step.
    Fails closed with `.nonConvergent` when `fuel` reaches `0` without satisfying `|P(x)| <= eps`,
    or with `.zeroDerivative` if `P'(x) = 0` at a non-root. -/
def newtonLoop (cs : Poly) (x : Int) (eps : Nat) : Nat → Nat → Except PolyErr RootCert
  | 0, used =>
    let res := absResidual cs x
    if res ≤ eps then
      .ok { root := x, residual := res, iters := used }
    else
      .error .nonConvergent
  | fuel + 1, used =>
    let res := absResidual cs x
    if res ≤ eps then
      .ok { root := x, residual := res, iters := used }
    else
      match newtonStep cs x with
      | .error e => .error e
      | .ok xNext =>
        if xNext = x then
          .error .nonConvergent
        else
          newtonLoop cs xNext eps fuel (used + 1)

theorem newtonLoop_immediate_accept (cs : Poly) (x : Int) (eps fuel used : Nat)
    (hle : absResidual cs x ≤ eps) :
    newtonLoop cs x eps fuel used =
      .ok { root := x, residual := absResidual cs x, iters := used } := by
  cases fuel with
  | zero => simp [newtonLoop, hle]
  | succ f => simp [newtonLoop, hle]

theorem newtonLoop_zero_fuel_rejects_bad (cs : Poly) (x : Int) (eps used : Nat)
    (hgt : eps < absResidual cs x) :
    newtonLoop cs x eps 0 used = .error .nonConvergent := by
  unfold newtonLoop
  have hnot : ¬ absResidual cs x ≤ eps := by omega
  simp [hnot]

/-- Core Loop Invariant: Any certificate returned by `newtonLoop` satisfies `|P(r)| <= eps`
    and respects the iteration budget `iters <= used + fuel`. -/
theorem newtonLoop_sound (cs : Poly) (eps : Nat) :
    ∀ (fuel used : Nat) (x : Int) (cert : RootCert),
      newtonLoop cs x eps fuel used = .ok cert →
      cert.residual = absResidual cs cert.root ∧
      cert.residual = (polyEvalNaive cs cert.root).natAbs ∧
      cert.residual ≤ eps ∧
      (polyEvalNaive cs cert.root).natAbs ≤ eps ∧
      cert.iters ≤ used + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro used x cert h
    unfold newtonLoop at h
    simp only at h
    split at h
    · next hle =>
      injection h with hc
      subst hc
      refine ⟨rfl, absResidual_eq_naive cs x, hle, ?_, Nat.le_add_right used 0⟩
      rw [← absResidual_eq_naive]; exact hle
    · cases h
  | succ f ih =>
    intro used x cert h
    unfold newtonLoop at h
    simp only at h
    split at h
    · next hle =>
      injection h with hc
      subst hc
      refine ⟨rfl, absResidual_eq_naive cs x, hle, ?_, Nat.le_add_right used (f + 1)⟩
      rw [← absResidual_eq_naive]; exact hle
    · cases hstep : newtonStep cs x with
      | error e =>
        rw [hstep] at h
        cases h
      | ok xNext =>
        rw [hstep] at h
        simp only at h
        split at h
        · cases h
        · have hrec := ih (used + 1) xNext cert h
          rcases hrec with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, h2, h3, h4, by omega⟩

/-- Full fail-closed certified polynomial Newton root-finder (CLAUDE_AUDIT N8).
    Validates finiteness, positive iteration budget, and non-zero canonical polynomial,
    then runs `newtonLoop` which only accepts roots satisfying `|P(r)| <= eps`. -/
def newtonSolveCertified (cs : Poly) (x0 : Int) (eps : Nat) (maxIter : Nat)
    (inputsFinite : Bool) : Except PolyErr RootCert :=
  if !inputsFinite then
    .error .nonFinite
  else if maxIter = 0 then
    .error .invalidMaxIter
  else
    let pc := trimTrailingZeros cs
    if pc.isEmpty then
      .error .zeroDivisor
    else
      newtonLoop pc x0 eps maxIter 0

theorem newtonSolveCertified_nonfinite_fails_closed (cs : Poly) (x0 : Int)
    (eps maxIter : Nat) :
    newtonSolveCertified cs x0 eps maxIter false = .error .nonFinite := by
  rfl

theorem newtonSolveCertified_zero_maxIter_fails_closed (cs : Poly) (x0 : Int)
    (eps : Nat) :
    newtonSolveCertified cs x0 eps 0 true = .error .invalidMaxIter := by
  rfl

theorem newtonSolveCertified_zero_poly_fails_closed (cs : Poly) (x0 : Int)
    (eps maxIter : Nat) (hmax : 0 < maxIter) (hzero : trimTrailingZeros cs = []) :
    newtonSolveCertified cs x0 eps maxIter true = .error .zeroDivisor := by
  unfold newtonSolveCertified
  have hne : maxIter ≠ 0 := by omega
  simp [hne, hzero]

/-- Main Single-Root Soundness Theorem:
    Every root accepted by `newtonSolveCertified` has finite inputs, positive budget,
    non-zero polynomial, exact residual `|P(r)| <= eps`, and `iters <= maxIter`. -/
theorem newtonSolveCertified_sound (cs : Poly) (x0 : Int) (eps maxIter : Nat)
    (inputsFinite : Bool) (cert : RootCert)
    (h : newtonSolveCertified cs x0 eps maxIter inputsFinite = .ok cert) :
    inputsFinite = true ∧
    0 < maxIter ∧
    trimTrailingZeros cs ≠ [] ∧
    cert.residual = (polyEvalNaive cs cert.root).natAbs ∧
    cert.residual ≤ eps ∧
    (polyEvalNaive cs cert.root).natAbs ≤ eps ∧
    cert.iters ≤ maxIter := by
  cases inputsFinite with
  | false =>
    simp [newtonSolveCertified] at h
  | true =>
    unfold newtonSolveCertified at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · next hmax =>
      split at h
      · cases h
      · next hne =>
        have hloop := newtonLoop_sound (trimTrailingZeros cs) eps maxIter 0 x0 cert h
        rcases hloop with ⟨_, hresTrim, hle, _, hiters⟩
        have hres : cert.residual = (polyEvalNaive cs cert.root).natAbs := by
          rw [hresTrim, trimTrailingZeros_eval_eq]
        refine ⟨rfl, by omega, ?_, hres, hle, ?_, by omega⟩
        · intro hemp
          simp [hemp] at hne
        · rw [← hres]; exact hle

/-- Fail-Closed Contrapositive: `newtonSolveCertified` NEVER silently returns a bad root
    with `|P(r)| > eps`. -/
theorem newtonSolveCertified_no_silent_bad_root (cs : Poly) (x0 : Int) (eps maxIter : Nat)
    (inputsFinite : Bool) (cert : RootCert)
    (h : newtonSolveCertified cs x0 eps maxIter inputsFinite = .ok cert) :
    ¬ (eps < (polyEvalNaive cs cert.root).natAbs) := by
  have hsound := newtonSolveCertified_sound cs x0 eps maxIter inputsFinite cert h
  omega

/-! === PART 5: MULTI-ROOT BATCH RESIDUAL CERTIFICATE (`max_residual`) SOUNDNESS === -/

/-- Maximum absolute residual `max_{r ∈ rs} |P(r)|` matching `RootsResult.max_residual`. -/
def maxResidual (cs : Poly) : List Int → Nat
  | [] => 0
  | r :: rs => Nat.max (absResidual cs r) (maxResidual cs rs)

theorem maxResidual_nil (cs : Poly) : maxResidual cs [] = 0 := rfl

theorem maxResidual_cons (cs : Poly) (r : Int) (rs : List Int) :
    maxResidual cs (r :: rs) = Nat.max (absResidual cs r) (maxResidual cs rs) := rfl

theorem maxResidual_ge_mem (cs : Poly) (rs : List Int) (r : Int) (hmem : r ∈ rs) :
    absResidual cs r ≤ maxResidual cs rs := by
  induction rs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [maxResidual]
    cases hmem with
    | head => exact Nat.le_max_left _ _
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem maxResidual_le_iff (cs : Poly) (rs : List Int) (eps : Nat) :
    maxResidual cs rs ≤ eps ↔ ∀ r ∈ rs, absResidual cs r ≤ eps := by
  constructor
  · intro hmax r hmem
    exact Nat.le_trans (maxResidual_ge_mem cs rs r hmem) hmax
  · intro hall
    induction rs with
    | nil => simp [maxResidual]
    | cons hd tl ih =>
      simp only [maxResidual]
      have hhd : absResidual cs hd ≤ eps := hall hd (List.Mem.head tl)
      have htl : maxResidual cs tl ≤ eps := ih (fun r hr => hall r (List.Mem.tail hd hr))
      exact Nat.max_le.mpr ⟨hhd, htl⟩

theorem maxResidual_trimTrailingZeros (cs : Poly) (rs : List Int) :
    maxResidual (trimTrailingZeros cs) rs = maxResidual cs rs := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [maxResidual, absResidual_trimTrailingZeros, ih]

/-- Fail-closed multi-root batch residual certificate gate. -/
def certifyRootBatch (cs : Poly) (rs : List Int) (eps : Nat) (iters : Nat)
    (inputsFinite : Bool) : Except PolyErr BatchRootsCert :=
  if !inputsFinite then
    .error .nonFinite
  else
    let pc := trimTrailingZeros cs
    if pc.isEmpty then
      .error .zeroDivisor
    else
      let mr := maxResidual pc rs
      if mr ≤ eps then
        .ok { roots := rs, iters := iters, maxResidual := mr }
      else
        .error .residualExceeded

theorem certifyRootBatch_nonfinite_fails_closed (cs : Poly) (rs : List Int)
    (eps iters : Nat) :
    certifyRootBatch cs rs eps iters false = .error .nonFinite := by
  rfl

theorem certifyRootBatch_sound (cs : Poly) (rs : List Int) (eps iters : Nat)
    (inputsFinite : Bool) (cert : BatchRootsCert)
    (h : certifyRootBatch cs rs eps iters inputsFinite = .ok cert) :
    inputsFinite = true ∧
    trimTrailingZeros cs ≠ [] ∧
    cert.roots = rs ∧
    cert.maxResidual = maxResidual cs cert.roots ∧
    cert.maxResidual ≤ eps ∧
    ∀ r ∈ cert.roots, (polyEvalNaive cs r).natAbs ≤ eps := by
  unfold certifyRootBatch at h
  cases inputsFinite with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at h
    cases h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · next hne =>
      split at h
      · next hle =>
        injection h with hc
        subst hc
        have hmr : maxResidual (trimTrailingZeros cs) rs = maxResidual cs rs :=
          maxResidual_trimTrailingZeros cs rs
        refine ⟨rfl, ?_, rfl, hmr, hle, ?_⟩
        · intro hemp
          simp [hemp] at hne
        · intro r hr
          rw [← absResidual_eq_naive]
          have hbound : maxResidual cs rs ≤ eps := by rw [← hmr]; exact hle
          exact (maxResidual_le_iff cs rs eps).mp hbound r hr
      · cases h

theorem certifyRootBatch_rejects_any_bad_root (cs : Poly) (rs : List Int)
    (eps iters : Nat) (inputsFinite : Bool) (r : Int)
    (hmem : r ∈ rs) (hbad : eps < (polyEvalNaive cs r).natAbs) :
    ∀ cert, certifyRootBatch cs rs eps iters inputsFinite ≠ .ok cert := by
  intro cert hok
  have hsound := certifyRootBatch_sound cs rs eps iters inputsFinite cert hok
  rcases hsound with ⟨_, _, hroots, _, _, hall⟩
  rw [← hroots] at hmem
  have hle := hall r hmem
  omega

/-! === PART 6: NEGATIVE-CONTROL REFUTATION THEOREMS (`¬ ...`) FOR BUGGY VARIANTS === -/

/-- Buggy Variant 1: On `maxIter` exhaustion, silently returns the last iterate without
    checking `|P(x)| <= eps`. -/
def buggyNewtonSilentLoop (cs : Poly) (x : Int) (eps : Nat) : Nat → Nat → Except PolyErr RootCert
  | 0, used => .ok { root := x, residual := absResidual cs x, iters := used }
  | fuel + 1, used =>
    let res := absResidual cs x
    if res ≤ eps then
      .ok { root := x, residual := res, iters := used }
    else
      match newtonStep cs x with
      | .error e => .error e
      | .ok xNext => buggyNewtonSilentLoop cs xNext eps fuel (used + 1)

/-- Negative Control 1: Silent non-convergence return accepts a bad root violating `|P(r)| <= eps`.
    For `P(x) = x^2 - 9` (`[-9, 0, 1]`), `x0 = 10`, `eps = 0`, `maxIter = 1`:
    Newton step gives `x1 = 10 - 91 / 20 = 6`, `|P(6)| = 27 > 0`, yet the buggy loop returns `.ok`. -/
theorem neg_control_silent_nonconvergence_returns_bad_root :
    ¬ (∀ cs x0 eps maxIter cert,
        buggyNewtonSilentLoop cs x0 eps maxIter 0 = .ok cert →
        (polyEvalNaive cs cert.root).natAbs ≤ eps) := by
  intro h
  have hbad := h [-9, 0, 1] 10 0 1 { root := 6, residual := 27, iters := 1 } rfl
  have hcontra : ¬ ((polyEvalNaive [-9, 0, 1] 6).natAbs ≤ 0) := by decide
  exact hcontra hbad

/-- Buggy Variant 2: Accepts `x` whenever the Newton step size is `0` (`xNext = x`),
    without checking whether `|P(x)| <= eps`. -/
def buggyStepOnlyAccept (cs : Poly) (x : Int) : Except PolyErr Int :=
  match newtonStep cs x with
  | .error e => .error e
  | .ok xNext => if xNext = x then .ok x else .error .nonConvergent

/-- Negative Control 2: Step-size-only acceptance accepts a non-root when integer Newton stalls.
    For `P(x) = 2 + 3x` (`[2, 3]`) at `x = 0`, `P(0) = 2`, `P'(0) = 3`, step `2 / 3 = 0`,
    so `xNext = 0 = x`, yet `|P(0)| = 2 > 0`. -/
theorem neg_control_step_only_accepts_nonroot :
    ¬ (∀ cs x eps r,
        buggyStepOnlyAccept cs x = .ok r →
        (polyEvalNaive cs r).natAbs ≤ eps) := by
  intro h
  have hbad := h [2, 3] 0 0 0 rfl
  have hcontra : ¬ ((polyEvalNaive [2, 3] 0).natAbs ≤ 0) := by decide
  exact hcontra hbad

/-- Buggy Variant 3: Treats `P'(x) = 0` as convergence by returning `x` instead of failing closed. -/
def buggyZeroDerivAccept (cs : Poly) (x : Int) : Except PolyErr Int :=
  let (v, d) := hornerEvalDeriv cs x
  if v = 0 || d = 0 then .ok x else .ok (x - v / d)

/-- Negative Control 3: Accepting on `P'(x) = 0` accepts a stationary point (extremum) that is
    not a root. For `P(x) = 5 + x^2` (`[5, 0, 1]`) at `x = 0`, `P'(0) = 0` and `|P(0)| = 5 > 0`. -/
theorem neg_control_zero_deriv_accepts_extremum :
    ¬ (∀ cs x eps r,
        buggyZeroDerivAccept cs x = .ok r →
        (polyEvalNaive cs r).natAbs ≤ eps) := by
  intro h
  have hbad := h [5, 0, 1] 0 0 0 rfl
  have hcontra : ¬ ((polyEvalNaive [5, 0, 1] 0).natAbs ≤ 0) := by decide
  exact hcontra hbad

/-- Buggy Variant 4: Computes `maxResidual` for telemetry only without gating `maxResidual <= eps`. -/
def buggyBatchNoResidualCheck (cs : Poly) (rs : List Int) (iters : Nat) :
    Except PolyErr BatchRootsCert :=
  let pc := trimTrailingZeros cs
  if pc.isEmpty then .error .zeroDivisor
  else .ok { roots := rs, iters := iters, maxResidual := maxResidual pc rs }

/-- Negative Control 4: Unverified batch telemetry returns bad roots with `|P(r)| > eps`. -/
theorem neg_control_unverified_batch_returns_bad_root :
    ¬ (∀ cs rs eps iters cert,
        buggyBatchNoResidualCheck cs rs iters = .ok cert →
        ∀ r ∈ cert.roots, (polyEvalNaive cs r).natAbs ≤ eps) := by
  intro h
  have hbad := h [-6, 11, -6, 1] [1, 2, 4] 0 5
    { roots := [1, 2, 4], iters := 5, maxResidual := 6 } rfl 4 (by decide)
  have hcontra : ¬ ((polyEvalNaive [-6, 11, -6, 1] 4).natAbs ≤ 0) := by decide
  exact hcontra hbad

/-- Buggy Variant 5: Folds coefficients in ascending order instead of descending order. -/
def buggyHornerReversed (cs : Poly) (x : Int) : Int :=
  hornerFold x 0 cs

/-- Negative Control 5: Reversed Horner disagrees with canonical polynomial evaluation.
    For `P(x) = 1 + 2x` (`[1, 2]`) at `x = 3`: `P(3) = 7`, whereas reversed Horner gives `5`. -/
theorem neg_control_reversed_horner_disagrees_with_naive :
    ¬ (∀ cs x, buggyHornerReversed cs x = polyEvalNaive cs x) := by
  intro h
  have hbad := h [1, 2] 3
  have hcontra : buggyHornerReversed [1, 2] 3 ≠ polyEvalNaive [1, 2] 3 := by decide
  exact hcontra hbad

/-- Buggy Variant 6: Omits the `inputsFinite` guard before running `newtonLoop`. -/
def buggyNoFiniteGuard (cs : Poly) (x0 : Int) (eps maxIter : Nat)
    (_inputsFinite : Bool) : Except PolyErr RootCert :=
  if maxIter = 0 then .error .invalidMaxIter
  else
    let pc := trimTrailingZeros cs
    if pc.isEmpty then .error .zeroDivisor
    else newtonLoop pc x0 eps maxIter 0

/-- Negative Control 6: Bypassing the `inputsFinite` guard accepts roots on non-finite inputs. -/
theorem neg_control_nonfinite_bypass_violates_fail_closed :
    ¬ (∀ cs x0 eps maxIter cert,
        buggyNoFiniteGuard cs x0 eps maxIter false ≠ .ok cert) := by
  intro h
  exact h [-5, 1] 5 0 1 { root := 5, residual := 0, iters := 0 } rfl

/-! === PART 7: EXECUTABLE `rfl` / `decide` WITNESSES === -/

/-- Witness 1: Exact linear root `P(x) = x - 5` (`[-5, 1]`) from `x0 = 0` converges in 1 step. -/
theorem witness_linear_exact_root :
    newtonSolveCertified [-5, 1] 0 0 10 true =
      .ok { root := 5, residual := 0, iters := 1 } :=
  rfl

/-- Witness 2: Cubic `P(x) = (x - 2)(x^2 + 1) = -2 + x - 2x^2 + x^3` from `x0 = 0`
    converges to exact root `r = 2` with `residual = 0` in 1 Newton step. -/
theorem witness_cubic_exact_root :
    newtonSolveCertified [-2, 1, -2, 1] 0 0 10 true =
      .ok { root := 2, residual := 0, iters := 1 } :=
  rfl

/-- Witness 3: Multi-step Newton on `P(x) = (x - 3)^2 = 9 - 6x + x^2` (`[9, -6, 1]`)
    from `x0 = 11` with `eps = 1` converges in 3 steps (`11 -> 7 -> 5 -> 4`) with `|P(4)| = 1 <= 1`. -/
theorem witness_quadratic_multistep_root :
    newtonSolveCertified [9, -6, 1] 11 1 10 true =
      .ok { root := 4, residual := 1, iters := 3 } :=
  rfl

/-- Witness 4: Approximate root acceptance within tolerance `eps = 2` for `P(x) = 2 + 3x`. -/
theorem witness_approx_root_within_eps :
    newtonSolveCertified [2, 3] 0 2 5 true =
      .ok { root := 0, residual := 2, iters := 0 } :=
  rfl

/-- Witness 5: Insufficient iteration budget on `P(x) = x^2 - 9` fails closed with `.nonConvergent`. -/
theorem witness_budget_exhausted_fails_closed :
    newtonSolveCertified [-9, 0, 1] 10 0 1 true = .error .nonConvergent :=
  rfl

/-- Witness 6: Stationary extremum `P(x) = 5 + x^2` at `x0 = 0` fails closed with `.zeroDerivative`. -/
theorem witness_zero_deriv_fails_closed :
    newtonSolveCertified [5, 0, 1] 0 0 10 true = .error .zeroDerivative :=
  rfl

/-- Witness 7: Trailing-zero-only polynomial `[0, 0, 0]` fails closed with `.zeroDivisor`. -/
theorem witness_zero_poly_fails_closed :
    newtonSolveCertified [0, 0, 0] 1 0 10 true = .error .zeroDivisor :=
  rfl

/-- Witness 8: Batch certification accepts exact roots `[1, 2, 3]` of `(x-1)(x-2)(x-3)`
    and rejects perturbed batch `[1, 2, 4]` with `.residualExceeded`. -/
theorem witness_batch_cert_accept_and_reject :
    certifyRootBatch [-6, 11, -6, 1] [1, 2, 3] 0 4 true =
      .ok { roots := [1, 2, 3], iters := 4, maxResidual := 0 } ∧
    certifyRootBatch [-6, 11, -6, 1] [1, 2, 4] 0 4 true =
      .error .residualExceeded :=
  ⟨rfl, rfl⟩

/-- Witness 9: Single-pass Horner simultaneous `(P(3), P'(3))` on `P(x) = -6 + 11x - 6x^2 + x^3`. -/
theorem witness_horner_eval_deriv_cubic :
    hornerEvalDeriv [-6, 11, -6, 1] 3 = (0, 2) :=
  rfl

/-- Witness 10: Decidable residual check on exact cubic root vs perturbed root. -/
theorem witness_decidable_residual_separation :
    absResidual [-6, 11, -6, 1] 3 ≤ 0 ∧ ¬ (absResidual [-6, 11, -6, 1] 4 ≤ 0) := by
  decide

/-! === PART 8: MASTER SOUNDNESS THEOREM & AXIOM AUDIT === -/

/-- Master Soundness Theorem for CLAUDE_AUDIT N8:
    Bundles Horner evaluation & simultaneous derivative exactness, certified Newton
    acceptance soundness (`|P(r)| <= eps`, bounded iterations, fail-closed guards),
    and multi-root batch residual certificate soundness. -/
theorem poly_root_newton_residual_certificate_master_soundness :
    (∀ cs x, hornerEval cs x = polyEvalNaive cs x) ∧
    (∀ cs x, hornerEvalDeriv cs x = (polyEvalNaive cs x, polyEvalNaive (polyDeriv cs) x)) ∧
    (∀ cs x0 eps maxIter fin cert,
      newtonSolveCertified cs x0 eps maxIter fin = .ok cert →
      fin = true ∧ 0 < maxIter ∧ trimTrailingZeros cs ≠ [] ∧
      cert.residual = (polyEvalNaive cs cert.root).natAbs ∧
      (polyEvalNaive cs cert.root).natAbs ≤ eps ∧
      cert.iters ≤ maxIter) ∧
    (∀ cs x0 eps maxIter,
      newtonSolveCertified cs x0 eps maxIter false = .error .nonFinite) ∧
    (∀ cs rs eps iters fin cert,
      certifyRootBatch cs rs eps iters fin = .ok cert →
      cert.maxResidual ≤ eps ∧
      ∀ r ∈ cert.roots, (polyEvalNaive cs r).natAbs ≤ eps) := by
  refine ⟨hornerEval_eq_naive, hornerEvalDeriv_eq_pair_naive, ?_, ?_, ?_⟩
  · intro cs x0 eps maxIter fin cert h
    have hs := newtonSolveCertified_sound cs x0 eps maxIter fin cert h
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  · intro cs x0 eps maxIter
    exact newtonSolveCertified_nonfinite_fails_closed cs x0 eps maxIter
  · intro cs rs eps iters fin cert h
    have hs := certifyRootBatch_sound cs rs eps iters fin cert h
    exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2⟩

#print axioms hornerEval_eq_naive
#print axioms hornerEvalDeriv_eq_pair_naive
#print axioms newtonSolveCertified_sound
#print axioms certifyRootBatch_sound
#print axioms poly_root_newton_residual_certificate_master_soundness

end ZedVerify.PolyRootNewtonResidualCertificateSound
