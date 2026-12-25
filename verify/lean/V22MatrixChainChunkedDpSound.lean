/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (#354):
  `v22` Chunked (`<= 50` Linear-Time) Optimal Matrix-Chain Multiplication DP &
  Algebraic Reassociation Licensing (Exact Rings vs Strict `f64` & Non-Associative Octonions)

  Mirrors:
    - `zed/lib/tensor/matmul_chain.zed`
    - `zed/lib/math/matrix_chain.zed`
    - `zed/selfhost/opt/matmul_chain_dp_opt.zed`
  Scope: Formalizes a mechanized Lean 4 model of the chunked matrix-chain DP and algebraic reassociation licensing pass's invariants.
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/V22MatrixChainChunkedDpSound.lean
-/

namespace ZedVerify.V22MatrixChainChunkedDpSound

/-! ## 1. Exact Ring Matrix Multiplication Associativity & Arbitrary Parenthesization -/

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

theorem sumNat_add (k : Nat) (f g : Nat → Int) :
    sumNat k (fun i => f i + g i) = sumNat k f + sumNat k g := by
  induction k with | zero => rfl | succ k ih => simp only [sumNat, ih]; omega

theorem sumNat_mul_left (k : Nat) (c : Int) (f : Nat → Int) :
    c * sumNat k f = sumNat k (fun i => c * f i) := by
  induction k with | zero => simp [sumNat] | succ k ih => simp only [sumNat, Int.mul_add, ih]

theorem sumNat_mul_right (k : Nat) (f : Nat → Int) (c : Int) :
    sumNat k f * c = sumNat k (fun i => f i * c) := by
  induction k with | zero => simp [sumNat] | succ k ih => simp only [sumNat, Int.add_mul, ih]

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
      sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [sumNat]
      induction n with
      | zero => rfl
      | succ n ihn => simp [sumNat, ← ihn]
  | succ m ihm =>
      simp only [sumNat, ihm, ← sumNat_add]

/-- Exact integer matrix (`rows × cols`). -/
structure DynMat where
  rows : Nat
  cols : Nat
  entry : Nat → Nat → Int

def dynMul (A B : DynMat) : DynMat :=
  { rows := A.rows, cols := B.cols
    entry := fun r c => sumNat A.cols (fun t => A.entry r t * B.entry t c) }

/-- **(a) Exact Ring Matrix Multiplication Associativity**: `(A * B) * C = A * (B * C)`. -/
theorem dynMul_assoc (A B C : DynMat) :
    dynMul (dynMul A B) C = dynMul A (dynMul B C) := by
  cases A with | mk ra ca ea =>
  cases B with | mk rb cb eb =>
  cases C with | mk rc cc ec =>
  simp only [dynMul, DynMat.mk.injEq, true_and]
  funext r c
  calc sumNat cb (fun t => sumNat ca (fun u => ea r u * eb u t) * ec t c)
      = sumNat cb (fun t => sumNat ca (fun u => (ea r u * eb u t) * ec t c)) := by
          congr 1; funext t; exact sumNat_mul_right ca _ _
    _ = sumNat ca (fun u => sumNat cb (fun t => (ea r u * eb u t) * ec t c)) := sumNat_swap cb ca _
    _ = sumNat ca (fun u => sumNat cb (fun t => ea r u * (eb u t * ec t c))) := by
          congr 1; funext u; congr 1; funext t; exact Int.mul_assoc _ _ _
    _ = sumNat ca (fun u => ea r u * sumNat cb (fun t => eb u t * ec t c)) := by
          congr 1; funext u; exact (sumNat_mul_left cb _ _).symm

/-- Binary parenthesization tree over a matrix chain. -/
inductive ChainTree where
  | leaf (idx : Nat)
  | node (l r : ChainTree)
  deriving Repr, DecidableEq

/-- Exact contiguous leaf-span invariant: `t` parenthesizes matrices `[i ..= j]`. -/
inductive Span : Nat → Nat → ChainTree → Prop where
  | leaf (i : Nat) : Span i i (.leaf i)
  | node {i k j : Nat} {l r : ChainTree} :
      Span i k l → Span (k + 1) j r → Span i j (.node l r)

theorem Span.le {i j : Nat} {t : ChainTree} (h : Span i j t) : i ≤ j := by
  induction h with
  | leaf _ => exact Nat.le_refl _
  | node _ _ ihl ihr => omega

def evalTree (M : Nat → DynMat) : ChainTree → DynMat
  | .leaf i => M i
  | .node l r => dynMul (evalTree M l) (evalTree M r)

def evalLtrRange (M : Nat → DynMat) (i : Nat) : Nat → DynMat
  | 0 => M i
  | len + 1 => dynMul (evalLtrRange M i len) (M (i + len + 1))

theorem evalLtrRange_split (M : Nat → DynMat) (i k : Nat) (d : Nat) (hik : i ≤ k) :
    dynMul (evalLtrRange M i (k - i)) (evalLtrRange M (k + 1) d) =
      evalLtrRange M i (k - i + d + 1) := by
  induction d with
  | zero =>
      have hidx : i + (k - i) + 1 = k + 1 := by omega
      simp [evalLtrRange, hidx]
  | succ d ih =>
      have hidx : k + 1 + d + 1 = i + (k - i + d + 1) + 1 := by omega
      have hlen : k - i + (d + 1) + 1 = (k - i + d + 1) + 1 := by omega
      rw [hlen]
      show dynMul (evalLtrRange M i (k - i)) (dynMul (evalLtrRange M (k + 1) d) (M (k + 1 + d + 1))) =
           dynMul (evalLtrRange M i (k - i + d + 1)) (M (i + (k - i + d + 1) + 1))
      rw [← dynMul_assoc, ih, hidx]

/-- **Arbitrary Parenthesization Equivalence**: EVERY binary parenthesization `t` spanning `[i ..= j]`
    yields the EXACT SAME exact-ring matrix product as canonical left-to-right multiplication! -/
theorem evalTree_eq_evalLtrRange (M : Nat → DynMat) {i j : Nat} {t : ChainTree} (h : Span i j t) :
    evalTree M t = evalLtrRange M i (j - i) := by
  induction h with
  | leaf i => simp [evalTree, evalLtrRange]
  | @node i k j l r hl hr ihl ihr =>
      have hik : i ≤ k := hl.le
      have hkj : k + 1 ≤ j := hr.le
      simp only [evalTree, ihl, ihr, evalLtrRange_split M i k (j - (k + 1)) hik]
      congr 1; omega

/-! ## 2. **(b)** Interval DP Recurrence & Global Optimality (`plan_matrix_chain`) -/

def leafLo : ChainTree → Nat
  | .leaf i => i
  | .node l _ => leafLo l

def leafHi : ChainTree → Nat
  | .leaf i => i
  | .node _ r => leafHi r

theorem span_bounds {i j : Nat} {t : ChainTree} (h : Span i j t) :
    leafLo t = i ∧ leafHi t = j := by
  induction h with
  | leaf _ => exact ⟨rfl, rfl⟩
  | node _ _ ihl ihr => exact ⟨ihl.1, ihr.2⟩

/-- Scalar multiplication cost of parenthesization tree `t` for dimension vector `dims`. -/
def treeCost (dims : Nat → Nat) : ChainTree → Nat
  | .leaf _ => 0
  | .node l r =>
      treeCost dims l + treeCost dims r +
        dims (leafLo l) * dims (leafHi l + 1) * dims (leafHi r + 1)

def minOver (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k + 1 => min (minOver f k) (f (k + 1))

theorem minOver_le (f : Nat → Nat) (k m : Nat) (hm : m ≤ k) : minOver f k ≤ f m := by
  induction k with
  | zero => have hm0 : m = 0 := (by omega); subst hm0; exact Nat.le_refl _
  | succ k ih =>
      simp only [minOver]
      by_cases hmk : m ≤ k
      · exact Nat.le_trans (Nat.min_le_left _ _) (ih hmk)
      · have hmeq : m = k + 1 := by omega
        subst hmeq; exact Nat.min_le_right _ _

/-- Structural-fuel exact `O(n^3)` matrix-chain interval DP recurrence (`solve_window_dp`). -/
def dpCostFuel (dims : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | fuel + 1, len + 1, i =>
      minOver (fun off =>
        dpCostFuel dims fuel off i + dpCostFuel dims fuel (len - off) (i + off + 1) +
          dims i * dims (i + off + 1) * dims (i + len + 2)) len

def dpCost (dims : Nat → Nat) (len i : Nat) : Nat := dpCostFuel dims len len i

/-- Fuel invariance: for any `f1, f2 ≥ len`, `dpCostFuel dims f1 len i = dpCostFuel dims f2 len i`. -/
theorem dpCostFuel_eq_of_ge (dims : Nat → Nat) (len : Nat) :
    ∀ f1 f2 i, len ≤ f1 → len ≤ f2 → dpCostFuel dims f1 len i = dpCostFuel dims f2 len i := by
  -- Strong induction on `len` via an explicit bound `B`:
  suffices h : ∀ B len f1 f2 i, len ≤ B → len ≤ f1 → len ≤ f2 →
      dpCostFuel dims f1 len i = dpCostFuel dims f2 len i from
    fun f1 f2 i h1 h2 => h len len f1 f2 i (Nat.le_refl _) h1 h2
  intro B; induction B with
  | zero =>
      intro len f1 f2 i hB _ _
      have hl0 : len = 0 := (by omega); subst hl0; cases f1 <;> cases f2 <;> rfl
  | succ B ih =>
      intro len f1 f2 i hB h1 h2
      cases len with
      | zero => cases f1 <;> cases f2 <;> rfl
      | succ len =>
          cases f1 with | zero => omega | succ f1 =>
          cases f2 with | zero => omega | succ f2 =>
          simp only [dpCostFuel]
          have hcong : ∀ k, k ≤ len →
              minOver (fun off => dpCostFuel dims f1 off i +
                dpCostFuel dims f1 (len - off) (i + off + 1) +
                dims i * dims (i + off + 1) * dims (i + len + 2)) k =
              minOver (fun off => dpCostFuel dims f2 off i +
                dpCostFuel dims f2 (len - off) (i + off + 1) +
                dims i * dims (i + off + 1) * dims (i + len + 2)) k := by
            intro k; induction k with
            | zero =>
                intro _; simp only [minOver, Nat.sub_zero, Nat.add_zero]
                rw [ih 0 f1 f2 i (by omega) (by omega) (by omega),
                    ih len f1 f2 (i + 1) (by omega) (by omega) (by omega)]
            | succ k ihk =>
                intro hk; simp only [minOver]
                rw [ihk (by omega), ih (k + 1) f1 f2 i (by omega) (by omega) (by omega),
                    ih (len - (k + 1)) f1 f2 (i + (k + 1) + 1) (by omega) (by omega) (by omega)]
          exact hcong len (Nat.le_refl _)

/-- **DP Bellman Recurrence Inequality**:
    `dpCost(i, j) ≤ dpCost(i, k) + dpCost(k + 1, j) + d_i * d_{k + 1} * d_{j + 1}` for all `i ≤ k < j`. -/
theorem dpCost_le_split (dims : Nat → Nat) (i k j : Nat) (hik : i ≤ k) (hkj : k < j) :
    dpCost dims (j - i) i ≤
      dpCost dims (k - i) i + dpCost dims (j - (k + 1)) (k + 1) +
        dims i * dims (k + 1) * dims (j + 1) := by
  have hlen : j - i = (j - i - 1) + 1 := by omega
  rw [hlen]
  unfold dpCost
  simp only [dpCostFuel]
  have hmin := minOver_le (fun off =>
      dpCostFuel dims (j - i - 1) off i +
        dpCostFuel dims (j - i - 1) (j - i - 1 - off) (i + off + 1) +
        dims i * dims (i + off + 1) * dims (i + (j - i - 1) + 2))
    (j - i - 1) (k - i) (by omega)
  have h1 : dpCostFuel dims (j - i - 1) (k - i) i = dpCostFuel dims (k - i) (k - i) i :=
    dpCostFuel_eq_of_ge dims (k - i) (j - i - 1) (k - i) i (by omega) (Nat.le_refl _)
  have h2 : j - i - 1 - (k - i) = j - (k + 1) := by omega
  have h3 : i + (k - i) + 1 = k + 1 := by omega
  have h4 : i + (j - i - 1) + 2 = j + 1 := by omega
  have h5 : dpCostFuel dims (j - i - 1) (j - (k + 1)) (k + 1) =
      dpCostFuel dims (j - (k + 1)) (j - (k + 1)) (k + 1) :=
    dpCostFuel_eq_of_ge dims (j - (k + 1)) (j - i - 1) (j - (k + 1)) (k + 1) (by omega) (Nat.le_refl _)
  rw [h2, h3, h1, h5] at hmin
  rw [h4] at hmin ⊢
  exact hmin

/-- **Global DP Optimality Theorem**: `dpCost` is a lower bound on EVERY binary parenthesization! -/
theorem dpCost_le_treeCost (dims : Nat → Nat) {i j : Nat} {t : ChainTree} (h : Span i j t) :
    dpCost dims (j - i) i ≤ treeCost dims t := by
  induction h with
  | leaf i => simp [dpCost, dpCostFuel, treeCost]
  | @node i k j l r hl hr ihl ihr =>
      have hik : i ≤ k := hl.le
      have hkj : k < j := hr.le
      have hb := dpCost_le_split dims i k j hik hkj
      have hbl := span_bounds hl
      have hbr := span_bounds hr
      simp only [treeCost, hbl.1, hbl.2, hbr.2]
      omega

/-! ## 3. **(c)** Chunked `<= 50` Linear-Time Window Partitioning Preserves Exact Product (`N ≥ 1`) -/

def MAX_WINDOW : Nat := 50

def evalListLtr : List DynMat → Option DynMat
  | [] => none
  | m :: ms => some (ms.foldl dynMul m)

theorem foldl_dynMul_assoc (a b : DynMat) (ms : List DynMat) :
    ms.foldl dynMul (dynMul a b) = dynMul a (ms.foldl dynMul b) := by
  induction ms generalizing b with
  | nil => rfl
  | cons m ms ih => simp only [List.foldl_cons, dynMul_assoc, ih]

theorem evalListLtr_append (xs ys : List DynMat) (px py : DynMat)
    (hx : evalListLtr xs = some px) (hy : evalListLtr ys = some py) :
    evalListLtr (xs ++ ys) = some (dynMul px py) := by
  cases xs with
  | nil => simp [evalListLtr] at hx
  | cons x xs' =>
      cases ys with
      | nil => simp [evalListLtr] at hy
      | cons y ys' =>
          simp only [evalListLtr, Option.some.injEq] at hx hy
          subst hx; subst hy
          simp only [List.cons_append, evalListLtr, List.foldl_append, List.foldl_cons,
            Option.some.injEq]
          exact foldl_dynMul_assoc _ y ys'

/-- Evaluates one chunked `<= w` reduction pass (`reduce_eval_level_i64` with `w = 50`).
    Each contiguous run of `≤ w` matrices is multiplied (equivalently via optimal DP by part (a)). -/
def reduceOneLevel (w : Nat) (hw : w ≥ 2) (xs : List DynMat) : List DynMat :=
  match xs with
  | [] => []
  | m :: ms =>
      (match evalListLtr ((m :: ms).take w) with | some p => p | none => m) ::
        reduceOneLevel w hw ((m :: ms).drop w)
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

theorem reduceOneLevel_preserves_prod (w : Nat) (hw : w ≥ 2) :
    ∀ xs : List DynMat, evalListLtr (reduceOneLevel w hw xs) = evalListLtr xs := by
  intro xs
  suffices h : ∀ n (ys : List DynMat), ys.length ≤ n →
      evalListLtr (reduceOneLevel w hw ys) = evalListLtr ys from h xs.length xs (Nat.le_refl _)
  intro n; induction n with
  | zero =>
      intro ys hlen; cases ys with | nil => simp [reduceOneLevel] | cons _ _ => simp at hlen
  | succ n ih =>
      intro ys hlen; cases ys with
      | nil => simp [reduceOneLevel]
      | cons m ms =>
          rw [reduceOneLevel]
          have hchunk : (m :: ms).take w = m :: ms.take (w - 1) := by
            cases w with | zero => omega | succ w' => rfl
          have hchunkProd : evalListLtr ((m :: ms).take w) = some ((ms.take (w - 1)).foldl dynMul m) := by
            rw [hchunk]; rfl
          have hms : ms.length ≤ n := by simpa using hlen
          have hrestLen : ((m :: ms).drop w).length ≤ n := by simp; omega
          have hih := ih ((m :: ms).drop w) hrestLen
          cases hrest : (m :: ms).drop w with
          | nil =>
              have htakeAll : (m :: ms).take w = m :: ms := by
                have hsplit := List.take_append_drop w (m :: ms)
                rwa [hrest, List.append_nil] at hsplit
              have hnil : reduceOneLevel w hw [] = [] := by simp [reduceOneLevel]
              rw [hchunkProd, hnil]
              change some ((ms.take (w - 1)).foldl dynMul m) = evalListLtr (m :: ms)
              rw [← hchunkProd, htakeAll]
          | cons r rs =>
              rw [hrest] at hih
              have hsplit := List.take_append_drop w (m :: ms)
              rw [hrest] at hsplit
              have hrem : evalListLtr (r :: rs) = some (rs.foldl dynMul r) := rfl
              have hred : evalListLtr (reduceOneLevel w hw (r :: rs)) = some (rs.foldl dynMul r) :=
                hih.trans hrem
              have hcons : ((ms.take (w - 1)).foldl dynMul m :: reduceOneLevel w hw (r :: rs)) =
                  [(ms.take (w - 1)).foldl dynMul m] ++ reduceOneLevel w hw (r :: rs) := rfl
              rw [hchunkProd]; dsimp only
              rw [hcons, evalListLtr_append _ _ _ _ rfl hred,
                  ← hsplit, evalListLtr_append _ _ _ _ hchunkProd hrem]; rfl

theorem reduceOneLevel_strict_shrink (w : Nat) (hw : w ≥ 2) :
    ∀ xs : List DynMat, xs.length > 1 → (reduceOneLevel w hw xs).length < xs.length := by
  suffices h : ∀ n (ys : List DynMat), ys.length ≤ n → ys.length > 1 →
      (reduceOneLevel w hw ys).length < ys.length from fun xs => h xs.length xs (Nat.le_refl _)
  intro n; induction n with
  | zero => intro ys h1 h2; omega
  | succ n ih =>
      intro ys hlen hgt
      cases ys with
      | nil => simp at hgt
      | cons m ms =>
          rw [reduceOneLevel]; simp only [List.length_cons] at hlen hgt ⊢
          cases hrest : (m :: ms).drop w with
          | nil => simp [reduceOneLevel]; omega
          | cons r rs =>
              cases rs with
              | nil =>
                  have hdrop1 : ([r] : List DynMat).drop w = [] := List.drop_eq_nil_of_le (by simp; omega)
                  have hrl : ((m :: ms).drop w).length = 1 := by rw [hrest]; rfl
                  simp only [List.length_drop, List.length_cons] at hrl
                  rw [reduceOneLevel, hdrop1]; simp [reduceOneLevel]; omega
              | cons r2 rs2 =>
                  have hrl2 : (r :: r2 :: rs2).length = ms.length + 1 - w := by
                    rw [← hrest]; simp
                  have hshr := ih (r :: r2 :: rs2) (by omega) (by simp)
                  omega

/-- Full multi-level chunked `<= 50` linear-time matrix-chain evaluation (`eval_chunked_i64`). -/
def evalChunked (w : Nat) (hw : w ≥ 2) (xs : List DynMat) : Option DynMat :=
  if _h : xs.length ≤ 1 then evalListLtr xs
  else evalChunked w hw (reduceOneLevel w hw xs)
termination_by xs.length
decreasing_by
  exact reduceOneLevel_strict_shrink w hw xs (by omega)

/-- **Chunked `<= 50` Linear-Time Exact Product Preservation Theorem (`∀ N ≥ 1`)**:
    Multi-level `<= 50`-windowed DP chunking produces the EXACT SAME matrix product as
    canonical left-to-right multiplication for ALL chain lengths `N ≥ 1`! -/
theorem evalChunked_preserves_exact_product (xs : List DynMat) :
    evalChunked MAX_WINDOW (by decide) xs = evalListLtr xs := by
  suffices h : ∀ n (ys : List DynMat), ys.length ≤ n →
      evalChunked MAX_WINDOW (by decide) ys = evalListLtr ys from h xs.length xs (Nat.le_refl _)
  intro n; induction n with
  | zero => intro ys hlen; unfold evalChunked; simp [show ys.length ≤ 1 by omega]
  | succ n ih =>
      intro ys hlen; unfold evalChunked
      by_cases h1 : ys.length ≤ 1
      · simp [h1]
      · simp only [h1, ↓reduceDIte]
        have hshr := reduceOneLevel_strict_shrink MAX_WINDOW (by decide) ys (by omega)
        rw [ih _ (by omega), reduceOneLevel_preserves_prod]

/-! ## 4. **(d)** Algebraic Licensing: Strict `f64`, `@cryptosafe` & Non-Associative Octonions -/

inductive MatmulElemKind where
  | exactInt | exactRat | modRing (m : Int) | generalCommRing
  | strictF64 | strictF32 | approxF64 | approxF32
  | complexInt | quatInt | octonionInt | octonionF64
  deriving Repr, DecidableEq

inductive MatmulLicense where
  | exactRing | approxLicensed | refusedStrictFloat
  | refusedNonAssocOctonion | refusedCryptoSafe | refusedInvalidCarrier
  deriving Repr, DecidableEq

structure OptCfg where
  isCryptoSafe : Bool
  allowApprox : Bool
  deriving Repr, DecidableEq

/-- Mirrors `matmul_check_license` (`zed/selfhost/opt/matmul_chain_dp_opt.zed`). -/
def matmulCheckLicense (elem : MatmulElemKind) (approxLicensed : Bool) (cfg : OptCfg) : MatmulLicense :=
  match elem with
  | .exactInt | .exactRat | .generalCommRing | .complexInt | .quatInt => .exactRing
  | .modRing m => if m ≥ 2 then .exactRing else .refusedInvalidCarrier
  | .octonionInt | .octonionF64 => .refusedNonAssocOctonion
  | .strictF64 | .strictF32 => .refusedStrictFloat
  | .approxF64 | .approxF32 =>
      if cfg.isCryptoSafe then .refusedCryptoSafe
      else if approxLicensed && cfg.allowApprox then .approxLicensed
      else .refusedStrictFloat

def licenseAllowsReassoc : MatmulLicense → Bool
  | .exactRing | .approxLicensed => true
  | _ => false

/-- **Strict `f64` (`allow_approx = false`), `@cryptosafe`, and Octonion Refusal Theorem**:
    Strict `f64`, unapproved `@approx`, `@cryptosafe`, and octonions are NEVER reassociated! -/
theorem strict_f64_and_octonion_never_reassociated (approxNode : Bool) (cfg : OptCfg) :
    licenseAllowsReassoc (matmulCheckLicense .strictF64 approxNode cfg) = false ∧
    licenseAllowsReassoc (matmulCheckLicense .approxF64 approxNode { cfg with allowApprox := false }) = false ∧
    licenseAllowsReassoc (matmulCheckLicense .approxF64 approxNode { cfg with isCryptoSafe := true }) = false ∧
    matmulCheckLicense .octonionInt approxNode cfg = .refusedNonAssocOctonion ∧
    matmulCheckLicense .octonionF64 approxNode cfg = .refusedNonAssocOctonion := by
  cases cfg with | mk cs aa => cases approxNode <;> cases cs <;> cases aa <;> decide

/-- Exact Cayley-Dickson integer octonion `(a0 + a1 e1 + ... + a7 e7)` via Fano-plane triples
    `(1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)`. -/
structure OctInt where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  deriving Repr, DecidableEq

def octMul (a b : OctInt) : OctInt :=
  { c0 := a.c0*b.c0 - a.c1*b.c1 - a.c2*b.c2 - a.c3*b.c3 - a.c4*b.c4 - a.c5*b.c5 - a.c6*b.c6 - a.c7*b.c7
    c1 := a.c0*b.c1 + a.c1*b.c0 + a.c2*b.c3 - a.c3*b.c2 + a.c4*b.c5 - a.c5*b.c4 - a.c6*b.c7 + a.c7*b.c6
    c2 := a.c0*b.c2 - a.c1*b.c3 + a.c2*b.c0 + a.c3*b.c1 + a.c4*b.c6 + a.c5*b.c7 - a.c6*b.c4 - a.c7*b.c5
    c3 := a.c0*b.c3 + a.c1*b.c2 - a.c2*b.c1 + a.c3*b.c0 + a.c4*b.c7 - a.c5*b.c6 + a.c6*b.c5 - a.c7*b.c4
    c4 := a.c0*b.c4 - a.c1*b.c5 - a.c2*b.c6 - a.c3*b.c7 + a.c4*b.c0 + a.c5*b.c1 + a.c6*b.c2 + a.c7*b.c3
    c5 := a.c0*b.c5 + a.c1*b.c4 - a.c2*b.c7 + a.c3*b.c6 - a.c4*b.c1 + a.c5*b.c0 - a.c6*b.c3 + a.c7*b.c2
    c6 := a.c0*b.c6 + a.c1*b.c7 + a.c2*b.c4 - a.c3*b.c5 - a.c4*b.c2 + a.c5*b.c3 + a.c6*b.c0 - a.c7*b.c1
    c7 := a.c0*b.c7 - a.c1*b.c6 + a.c2*b.c5 + a.c3*b.c4 - a.c4*b.c3 - a.c5*b.c2 + a.c6*b.c1 + a.c7*b.c0 }

/-- **Mechanized Non-Associativity Counterexample (Octonions)**:
    `(e1 * e2) * e4 = +e7`, whereas `e1 * (e2 * e4) = -e7` (`+e7 ≠ -e7`)!
    Hence 1×1 octonion matrix chains CANNOT be reassociated by matrix-chain DP. -/
theorem counterexample_octonion_non_associative :
    let e1 : OctInt := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
    let e2 : OctInt := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
    let e4 : OctInt := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
    octMul (octMul e1 e2) e4 = ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ ∧
    octMul e1 (octMul e2 e4) = ⟨0, 0, 0, 0, 0, 0, 0, -1⟩ ∧
    octMul (octMul e1 e2) e4 ≠ octMul e1 (octMul e2 e4) := by
  decide

end ZedVerify.V22MatrixChainChunkedDpSound

#print axioms ZedVerify.V22MatrixChainChunkedDpSound.dynMul_assoc
#print axioms ZedVerify.V22MatrixChainChunkedDpSound.evalTree_eq_evalLtrRange
#print axioms ZedVerify.V22MatrixChainChunkedDpSound.dpCost_le_split
#print axioms ZedVerify.V22MatrixChainChunkedDpSound.dpCost_le_treeCost
#print axioms ZedVerify.V22MatrixChainChunkedDpSound.evalChunked_preserves_exact_product
#print axioms ZedVerify.V22MatrixChainChunkedDpSound.strict_f64_and_octonion_never_reassociated
#print axioms ZedVerify.V22MatrixChainChunkedDpSound.counterexample_octonion_non_associative
