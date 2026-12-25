/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Complex-Pair `(re, im)` Scalarization & Paired `a[j]` / `a[j + half]`
  Disjoint-Index Load/Store Hoisting in Radix-2 and Radix-4 FFT Butterfly Loops

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FftButterflyScalarizeSound.lean

  Mirrors:
    - `zed/lib/math/complex_fft_poly.zed` (`butterfly_group`, `fft_stage`, `radix2_core`)
    - `zed/lib/math/fft_dsp.zed`, `zed/lib/math/dsp.zed`, `zed/lib/math/fft_convolve.zed`
    - `zed/lib/math/fft_radix2_real.zed` (`butterfly_group`, `fft_stage`)
    - `zed/selfhost/opt/ad_opt/scalarize.zed` (loop-carried tuple scalarization)

  Self-contained, zero-import (`Init` only), zero-trust Lean 4.36.0 formalization covering:

    Part 1 — Uninterpreted Scalar Arithmetic (`ScalarOps`), Complex Pairs & AoS ↔ SoA Isomorphism
    Part 2 — Boxed Complex-Pair Semantics vs Unboxed Scalarized Register Semantics (Zero FP Reassociation)
    Part 3 — Disjoint-Index Array Algebra & Single-Butterfly Paired Load/Store Hoisting
    Part 4 — Radix-2 Inner Loop (`j < half`) & Outer Block Loop (`base += step`) Hoisting Soundness
    Part 5 — Radix-4 Butterfly Scalarization & 4-Way Disjoint Load/Store Hoisting Soundness
    Part 6 — Two-Buffer Aliasing Model, Decidable Compiler Guards & Fail-Closed Pass Soundness
    Part 7 — Fail-Closed Negative Counterexample & Boundary Necessity Theorems (8 Independent Guards)
    Part 8 — Kernel-Checked Executable Positive & Boundary Witnesses (`by decide`)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/FftButterflyScalarizeSound.lean
-/

namespace ZedVerify.FftButterflyScalarizeSound

/-! ============================================================================
    Part 1: Uninterpreted Scalar Arithmetic, Complex Pairs & AoS ↔ SoA Isomorphism
    ============================================================================ -/

/-- Abstract scalar arithmetic operations with NO algebraic laws assumed.
    Because neither associativity, commutativity, nor distributivity is assumed,
    every soundness theorem parameterized by `ScalarOps α` holds bit-exactly for
    IEEE-754 `f64`, fixed-point arithmetic, and modular NTT integers alike. -/
structure ScalarOps (α : Type) where
  zero : α
  add  : α → α → α
  sub  : α → α → α
  mul  : α → α → α
  neg  : α → α

/-- Exact integer scalar operations used for executable witnesses and counterexamples. -/
def intOps : ScalarOps Int where
  zero := 0
  add  := Int.add
  sub  := Int.sub
  mul  := Int.mul
  neg  := Int.neg

/-- Boxed complex number represented as a `(re, im)` pair. -/
structure Complex (α : Type) where
  re : α
  im : α
  deriving DecidableEq, Repr

/-- Zero complex value for a given `ScalarOps α`. -/
def Complex.zeroOf {α : Type} (ops : ScalarOps α) : Complex α :=
  ⟨ops.zero, ops.zero⟩

/-- Complex addition `(u.re + v.re, u.im + v.im)`. -/
def cAdd {α : Type} (ops : ScalarOps α) (u v : Complex α) : Complex α :=
  ⟨ops.add u.re v.re, ops.add u.im v.im⟩

/-- Complex subtraction `(u.re - v.re, u.im - v.im)`. -/
def cSub {α : Type} (ops : ScalarOps α) (u v : Complex α) : Complex α :=
  ⟨ops.sub u.re v.re, ops.sub u.im v.im⟩

/-- Complex multiplication `(w.re*v.re - w.im*v.im, w.re*v.im + w.im*v.re)`. -/
def cMul {α : Type} (ops : ScalarOps α) (w v : Complex α) : Complex α :=
  ⟨ops.sub (ops.mul w.re v.re) (ops.mul w.im v.im),
   ops.add (ops.mul w.re v.im) (ops.mul w.im v.re)⟩

/-- Multiplication by `-i`: `-i * (re + i*im) = im - i*re` (forward radix-4 quarter turn). -/
def cMulNegI {α : Type} (ops : ScalarOps α) (z : Complex α) : Complex α :=
  ⟨z.im, ops.neg z.re⟩

/-- Multiplication by `+i`: `+i * (re + i*im) = -im + i*re` (inverse radix-4 quarter turn). -/
def cMulPosI {α : Type} (ops : ScalarOps α) (z : Complex α) : Complex α :=
  ⟨ops.neg z.im, z.re⟩

/-- Quarter-turn multiplication parameterized by direction (`forward = true` uses `-i`,
    `forward = false` uses `+i`). -/
def cQuarterTurn {α : Type} (ops : ScalarOps α) (forward : Bool) (z : Complex α) : Complex α :=
  if forward then cMulNegI ops z else cMulPosI ops z

/-- Array-of-Structs (AoS) complex buffer: contiguous list of boxed `Complex α` pairs. -/
abbrev AoS (α : Type) := List (Complex α)

/-- Struct-of-Arrays (SoA) scalarized complex buffer: separate `re` and `im` arrays. -/
structure SoA (α : Type) where
  re : List α
  im : List α
  deriving DecidableEq, Repr

/-- Well-formedness invariant for an SoA buffer: `re` and `im` have identical lengths. -/
def SoA.wf {α : Type} (s : SoA α) : Prop :=
  s.re.length = s.im.length

/-- Length of an SoA buffer (real channel length). -/
def SoA.len {α : Type} (s : SoA α) : Nat :=
  s.re.length

/-- Convert AoS to SoA by projecting real and imaginary lanes. -/
def aosToSoa {α : Type} (a : AoS α) : SoA α :=
  ⟨a.map Complex.re, a.map Complex.im⟩

/-- Convert SoA back to AoS by zipping real and imaginary lanes. -/
def soaToAos {α : Type} (s : SoA α) : AoS α :=
  List.zipWith Complex.mk s.re s.im

/-- Pointwise complex update on an AoS buffer. -/
def aosSet {α : Type} (a : AoS α) (idx : Nat) (v : Complex α) : AoS α :=
  a.set idx v

/-- Pointwise scalarized update on an SoA buffer. -/
def soaSet {α : Type} (s : SoA α) (idx : Nat) (reVal imVal : α) : SoA α :=
  ⟨s.re.set idx reVal, s.im.set idx imVal⟩

/-- Total complex lookup on an AoS buffer with explicit fallback `zero`. -/
def aosGet {α : Type} (ops : ScalarOps α) (a : AoS α) (idx : Nat) : Complex α :=
  a[idx]?.getD (Complex.zeroOf ops)

/-- Total scalarized lookup on an SoA buffer returning `(re, im)` with explicit fallback `zero`. -/
def soaGet {α : Type} (ops : ScalarOps α) (s : SoA α) (idx : Nat) : α × α :=
  (s.re[idx]?.getD ops.zero, s.im[idx]?.getD ops.zero)

theorem aosToSoa_wf {α : Type} (a : AoS α) : (aosToSoa a).wf := by
  simp [aosToSoa, SoA.wf]

theorem aosToSoa_len {α : Type} (a : AoS α) : (aosToSoa a).len = a.length := by
  simp [aosToSoa, SoA.len]

theorem soaSet_wf {α : Type} {s : SoA α} (hwf : s.wf) (idx : Nat) (r i : α) :
    (soaSet s idx r i).wf := by
  simp [soaSet, SoA.wf] at *
  exact hwf

theorem soaSet_len {α : Type} (s : SoA α) (idx : Nat) (r i : α) :
    (soaSet s idx r i).len = s.len := by
  simp [soaSet, SoA.len]

theorem soaToAos_aosToSoa {α : Type} (a : AoS α) :
    soaToAos (aosToSoa a) = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp [soaToAos, aosToSoa] at *

theorem zipWith_re_eq {α : Type} (rs is : List α) (h : rs.length = is.length) :
    (List.zipWith Complex.mk rs is).map Complex.re = rs := by
  induction rs generalizing is with
  | nil =>
    cases is with
    | nil => rfl
    | cons _ _ => simp at h
  | cons r rs' ih =>
    cases is with
    | nil => simp at h
    | cons i is' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [List.zipWith, ih is' h]

theorem zipWith_im_eq {α : Type} (rs is : List α) (h : rs.length = is.length) :
    (List.zipWith Complex.mk rs is).map Complex.im = is := by
  induction rs generalizing is with
  | nil =>
    cases is with
    | nil => rfl
    | cons _ _ => simp at h
  | cons r rs' ih =>
    cases is with
    | nil => simp at h
    | cons i is' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [List.zipWith, ih is' h]

theorem aosToSoa_soaToAos {α : Type} {s : SoA α} (hwf : s.wf) :
    aosToSoa (soaToAos s) = s := by
  cases s with
  | mk rs is =>
    simp only [SoA.wf] at hwf
    simp [aosToSoa, soaToAos, zipWith_re_eq rs is hwf, zipWith_im_eq rs is hwf]

theorem aosToSoa_set {α : Type} (a : AoS α) (idx : Nat) (v : Complex α) :
    aosToSoa (aosSet a idx v) = soaSet (aosToSoa a) idx v.re v.im := by
  simp [aosToSoa, aosSet, soaSet]

theorem aosGet_eq_soaGet {α : Type} (ops : ScalarOps α) (a : AoS α) (idx : Nat) :
    let u := aosGet ops a idx
    let (ur, ui) := soaGet ops (aosToSoa a) idx
    u.re = ur ∧ u.im = ui := by
  simp only [aosGet, soaGet, aosToSoa, List.getElem?_map]
  cases h : a[idx]? with
  | none => simp [Complex.zeroOf]
  | some c => simp

/-! ============================================================================
    Part 2: Boxed Complex-Pair Semantics vs Unboxed Scalarized Register Semantics
    ============================================================================ -/

/-- Allocation & Perceus RC counter tracking boxed complex-pair operations. -/
structure AllocCost where
  pairAllocs : Nat
  pairDrops  : Nat
  deriving DecidableEq, Repr

/-- Combine two allocation cost records. -/
def AllocCost.add (c1 c2 : AllocCost) : AllocCost :=
  ⟨c1.pairAllocs + c2.pairAllocs, c1.pairDrops + c2.pairDrops⟩

/-- Boxed radix-2 butterfly step: allocates intermediate `t`, `u'`, `v'` complex pairs
    (and loads boxed `u`, `v`), returning `(u', v')` alongside its allocation cost. -/
def radix2Boxed {α : Type} (ops : ScalarOps α)
    (u v w : Complex α) : Complex α × Complex α × AllocCost :=
  let t  := cMul ops w v
  let u' := cAdd ops u t
  let v' := cSub ops u t
  -- 2 loaded boxed pairs (`u`, `v`) + 3 allocated pairs (`t`, `u'`, `v'`),
  -- dropping `u`, `v`, `t` after stores (3 drops).
  (u', v', ⟨5, 3⟩)

/-- Unboxed scalarized radix-2 butterfly step operating purely on 4+2 scalar registers
    `(u_re, u_im, v_re, v_im, w_re, w_im)` with zero heap allocations and zero drops. -/
def radix2Scalar {α : Type} (ops : ScalarOps α)
    (uRe uIm vRe vIm wRe wIm : α) : α × α × α × α × AllocCost :=
  let tRe  := ops.sub (ops.mul wRe vRe) (ops.mul wIm vIm)
  let tIm  := ops.add (ops.mul wRe vIm) (ops.mul wIm vRe)
  let uRe' := ops.add uRe tRe
  let uIm' := ops.add uIm tIm
  let vRe' := ops.sub uRe tRe
  let vIm' := ops.sub uIm tIm
  (uRe', uIm', vRe', vIm', ⟨0, 0⟩)

/-- Bit-exact equivalence of boxed and scalarized radix-2 butterflies for ANY `ScalarOps α`
    (no floating-point reassociation or algebraic identities required). -/
theorem radix2_scalar_eq_boxed {α : Type} (ops : ScalarOps α)
    (u v w : Complex α) :
    let (u', v', _) := radix2Boxed ops u v w
    let (ur', ui', vr', vi', cost) := radix2Scalar ops u.re u.im v.re v.im w.re w.im
    u'.re = ur' ∧ u'.im = ui' ∧ v'.re = vr' ∧ v'.im = vi' ∧ cost = ⟨0, 0⟩ := by
  simp [radix2Boxed, radix2Scalar, cMul, cAdd, cSub]

/-- Exact allocation savings of a single scalarized radix-2 butterfly: 5 → 0 allocations. -/
theorem radix2_scalar_zero_alloc {α : Type} (ops : ScalarOps α)
    (uRe uIm vRe vIm wRe wIm : α) :
    (radix2Scalar ops uRe uIm vRe vIm wRe wIm).2.2.2.2 = ⟨0, 0⟩ := by
  rfl

/-- Boxed radix-4 butterfly step on 4 complex values `(a0, a1, a2, a3)` with twiddles
    `(w1, w2, w3)` and direction flag `forward`. -/
def radix4Boxed {α : Type} (ops : ScalarOps α) (forward : Bool)
    (a0 a1 a2 a3 w1 w2 w3 : Complex α) :
    Complex α × Complex α × Complex α × Complex α × AllocCost :=
  let x0 := a0
  let x1 := cMul ops w1 a1
  let x2 := cMul ops w2 a2
  let x3 := cMul ops w3 a3
  let t0 := cAdd ops x0 x2
  let t1 := cSub ops x0 x2
  let t2 := cAdd ops x1 x3
  let t3 := cSub ops x1 x3
  let q3 := cQuarterTurn ops forward t3
  let y0 := cAdd ops t0 t2
  let y2 := cSub ops t0 t2
  let y1 := cAdd ops t1 q3
  let y3 := cSub ops t1 q3
  -- 4 loaded + 3 twiddled + 4 intermediate + 1 quarter-turn + 4 output = 16 pairs.
  (y0, y1, y2, y3, ⟨16, 12⟩)

/-- Unboxed scalarized radix-4 butterfly operating purely in scalar registers (0 allocs). -/
def radix4Scalar {α : Type} (ops : ScalarOps α) (forward : Bool)
    (a0Re a0Im a1Re a1Im a2Re a2Im a3Re a3Im w1Re w1Im w2Re w2Im w3Re w3Im : α) :
    (α × α) × (α × α) × (α × α) × (α × α) × AllocCost :=
  let x1Re := ops.sub (ops.mul w1Re a1Re) (ops.mul w1Im a1Im)
  let x1Im := ops.add (ops.mul w1Re a1Im) (ops.mul w1Im a1Re)
  let x2Re := ops.sub (ops.mul w2Re a2Re) (ops.mul w2Im a2Im)
  let x2Im := ops.add (ops.mul w2Re a2Im) (ops.mul w2Im a2Re)
  let x3Re := ops.sub (ops.mul w3Re a3Re) (ops.mul w3Im a3Im)
  let x3Im := ops.add (ops.mul w3Re a3Im) (ops.mul w3Im a3Re)
  let t0Re := ops.add a0Re x2Re
  let t0Im := ops.add a0Im x2Im
  let t1Re := ops.sub a0Re x2Re
  let t1Im := ops.sub a0Im x2Im
  let t2Re := ops.add x1Re x3Re
  let t2Im := ops.add x1Im x3Im
  let t3Re := ops.sub x1Re x3Re
  let t3Im := ops.sub x1Im x3Im
  let q3Re := if forward then t3Im else ops.neg t3Im
  let q3Im := if forward then ops.neg t3Re else t3Re
  let y0Re := ops.add t0Re t2Re
  let y0Im := ops.add t0Im t2Im
  let y2Re := ops.sub t0Re t2Re
  let y2Im := ops.sub t0Im t2Im
  let y1Re := ops.add t1Re q3Re
  let y1Im := ops.add t1Im q3Im
  let y3Re := ops.sub t1Re q3Re
  let y3Im := ops.sub t1Im q3Im
  ((y0Re, y0Im), (y1Re, y1Im), (y2Re, y2Im), (y3Re, y3Im), ⟨0, 0⟩)

/-- Bit-exact equivalence of boxed and scalarized radix-4 butterflies for ANY `ScalarOps α`. -/
theorem radix4_scalar_eq_boxed {α : Type} (ops : ScalarOps α) (forward : Bool)
    (a0 a1 a2 a3 w1 w2 w3 : Complex α) :
    let (y0, y1, y2, y3, _) := radix4Boxed ops forward a0 a1 a2 a3 w1 w2 w3
    let (s0, s1, s2, s3, cost) :=
      radix4Scalar ops forward a0.re a0.im a1.re a1.im a2.re a2.im a3.re a3.im
        w1.re w1.im w2.re w2.im w3.re w3.im
    y0.re = s0.1 ∧ y0.im = s0.2 ∧
    y1.re = s1.1 ∧ y1.im = s1.2 ∧
    y2.re = s2.1 ∧ y2.im = s2.2 ∧
    y3.re = s3.1 ∧ y3.im = s3.2 ∧
    cost = ⟨0, 0⟩ := by
  cases forward <;>
    simp [radix4Boxed, radix4Scalar, cMul, cAdd, cSub, cQuarterTurn, cMulNegI, cMulPosI]

/-! ============================================================================
    Part 3: Disjoint-Index Array Algebra & Single-Butterfly Load/Store Hoisting
    ============================================================================ -/

theorem list_set_getElem?_eq {α : Type} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    (xs.set i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [List.set]
    | succ k =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp [List.set, ih k hi]

theorem list_set_getElem?_ne {α : Type} (xs : List α) (i j : Nat) (v : α)
    (hne : j ≠ i) :
    (xs.set i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ m => simp [List.set]
    | succ k =>
      cases j with
      | zero => simp [List.set]
      | succ m =>
        have hkm : m ≠ k := fun h => hne (congrArg Nat.succ h)
        simp [List.set, ih k m hkm]

theorem list_set_comm {α : Type} (xs : List α) (i j : Nat) (vi vj : α)
    (hne : i ≠ j) :
    (xs.set i vi).set j vj = (xs.set j vj).set i vi := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ m => simp [List.set]
    | succ k =>
      cases j with
      | zero => simp [List.set]
      | succ m =>
        have hkm : k ≠ m := fun h => hne (congrArg Nat.succ h)
        simp [List.set, ih k m hkm]

theorem list_set_overwrite {α : Type} (xs : List α) (i : Nat) (v1 v2 : α) :
    (xs.set i v1).set i v2 = xs.set i v2 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [List.set, ih k]

theorem list_ext_getElem? {α : Type} {xs ys : List α}
    (hlen : xs.length = ys.length)
    (hget : ∀ (i : Nat), xs[i]? = ys[i]?) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have h0 := hget 0
      simp at h0
      subst h0
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have htail : ∀ (i : Nat), xs[i]? = ys[i]? := fun i => by
        simpa using hget (i + 1)
      rw [ih hlen htail]

theorem aosGet_set_ne {α : Type} (ops : ScalarOps α) (a : AoS α) (i j : Nat)
    (v : Complex α) (hne : j ≠ i) :
    aosGet ops (aosSet a i v) j = aosGet ops a j := by
  simp [aosGet, aosSet, list_set_getElem?_ne a i j v hne]

theorem aosGet_set_eq {α : Type} (ops : ScalarOps α) (a : AoS α) (i : Nat)
    (v : Complex α) (hi : i < a.length) :
    aosGet ops (aosSet a i v) i = v := by
  simp [aosGet, aosSet, list_set_getElem?_eq a i v hi]

theorem soaSet_comm {α : Type} (s : SoA α) (i j : Nat) (ri ii rj ij : α)
    (hne : i ≠ j) :
    soaSet (soaSet s i ri ii) j rj ij = soaSet (soaSet s j rj ij) i ri ii := by
  cases s
  simp [soaSet, list_set_comm _ i j _ _ hne]

/-- Radix-2 paired indices `(i1, i2) = (base + j, base + j + half)` are distinct iff `half > 0`. -/
theorem radix2_indices_disjoint (base j half : Nat) (hhalf : 0 < half) :
    base + j ≠ base + j + half := by
  omega

/-- Radix-2 paired indices are both in bounds whenever `base + 2 * half ≤ n` and `j < half`. -/
theorem radix2_indices_in_bounds (base j half n : Nat)
    (hblock : base + 2 * half ≤ n) (hj : j < half) :
    base + j < n ∧ base + j + half < n := by
  omega

/-- Unhoisted (sequential) AoS radix-2 butterfly where `a[i1]` is loaded, then `a[i2]` is loaded,
    then `a[i1]` is stored, then `a[i2]` is stored. -/
def radix2AosStep {α : Type} (ops : ScalarOps α)
    (a : AoS α) (i1 i2 : Nat) (w : Complex α) : AoS α :=
  let u := aosGet ops a i1
  let v := aosGet ops a i2
  let (u', v', _) := radix2Boxed ops u v w
  aosSet (aosSet a i1 u') i2 v'

/-- Interleaved-write AoS radix-2 butterfly where `a[i1]` is written BEFORE `a[i2]` is reloaded
    for the second store. Sound ONLY when `i1 ≠ i2` (`half > 0`). -/
def radix2AosInterleavedStep {α : Type} (ops : ScalarOps α)
    (a : AoS α) (i1 i2 : Nat) (w : Complex α) : AoS α :=
  let u  := aosGet ops a i1
  let v1 := aosGet ops a i2
  let t1 := cMul ops w v1
  let a1 := aosSet a i1 (cAdd ops u t1)
  let v2 := aosGet ops a1 i2
  let t2 := cMul ops w v2
  aosSet a1 i2 (cSub ops u t2)

/-- Hoisted scalarized SoA radix-2 butterfly: both `(re, im)` pairs at `i1` and `i2` are hoisted
    into scalar registers, computed with 0 allocations, and stored back in paired fashion. -/
def radix2SoaHoistedStep {α : Type} (ops : ScalarOps α)
    (s : SoA α) (i1 i2 : Nat) (wRe wIm : α) : SoA α :=
  let (uRe, uIm) := soaGet ops s i1
  let (vRe, vIm) := soaGet ops s i2
  let (uRe', uIm', vRe', vIm', _) := radix2Scalar ops uRe uIm vRe vIm wRe wIm
  soaSet (soaSet s i1 uRe' uIm') i2 vRe' vIm'

/-- Swapped-store-order SoA radix-2 butterfly: stores `i2` before `i1`. -/
def radix2SoaHoistedStepSwapped {α : Type} (ops : ScalarOps α)
    (s : SoA α) (i1 i2 : Nat) (wRe wIm : α) : SoA α :=
  let (uRe, uIm) := soaGet ops s i1
  let (vRe, vIm) := soaGet ops s i2
  let (uRe', uIm', vRe', vIm', _) := radix2Scalar ops uRe uIm vRe vIm wRe wIm
  soaSet (soaSet s i2 vRe' vIm') i1 uRe' uIm'

/-- When `i1 ≠ i2`, hoisting the second load `a[i2]` above the first store `a[i1] := u'`
    is exact. -/
theorem radix2_hoist_load_above_store {α : Type} (ops : ScalarOps α)
    (a : AoS α) (i1 i2 : Nat) (w : Complex α) (hne : i1 ≠ i2) :
    radix2AosInterleavedStep ops a i1 i2 w = radix2AosStep ops a i1 i2 w := by
  dsimp only [radix2AosInterleavedStep, radix2AosStep, radix2Boxed]
  rw [aosGet_set_ne ops a i1 i2 _ (Ne.symm hne)]

/-- Single-butterfly AoS-to-SoA scalarization commutation theorem:
    `aosToSoa (radix2AosStep a i1 i2 w) = radix2SoaHoistedStep (aosToSoa a) i1 i2 w.re w.im`. -/
theorem radix2_aos_to_soa_step {α : Type} (ops : ScalarOps α)
    (a : AoS α) (i1 i2 : Nat) (w : Complex α) :
    aosToSoa (radix2AosStep ops a i1 i2 w) =
    radix2SoaHoistedStep ops (aosToSoa a) i1 i2 w.re w.im := by
  dsimp only [radix2AosStep, radix2SoaHoistedStep]
  have h1 := aosGet_eq_soaGet ops a i1
  have h2 := aosGet_eq_soaGet ops a i2
  dsimp only at h1 h2
  rw [aosToSoa_set, aosToSoa_set]
  simp only [radix2Boxed, radix2Scalar, cMul, cAdd, cSub, h1.1, h1.2, h2.1, h2.2]

/-- Store-order commutation for scalarized radix-2 butterfly when `i1 ≠ i2`. -/
theorem radix2_soa_store_order_comm {α : Type} (ops : ScalarOps α)
    (s : SoA α) (i1 i2 : Nat) (wRe wIm : α) (hne : i1 ≠ i2) :
    radix2SoaHoistedStepSwapped ops s i1 i2 wRe wIm =
    radix2SoaHoistedStep ops s i1 i2 wRe wIm := by
  dsimp only [radix2SoaHoistedStepSwapped, radix2SoaHoistedStep]
  exact (soaSet_comm s i1 i2 _ _ _ _ hne).symm

/-- Frame theorem: a radix-2 butterfly step preserves every index `k ∉ {i1, i2}` and length. -/
theorem radix2_aos_step_length {α : Type} (ops : ScalarOps α)
    (a : AoS α) (i1 i2 : Nat) (w : Complex α) :
    (radix2AosStep ops a i1 i2 w).length = a.length := by
  simp [radix2AosStep, aosSet]

theorem radix2_aos_step_frame {α : Type} (ops : ScalarOps α)
    (a : AoS α) (i1 i2 k : Nat) (w : Complex α)
    (hk1 : k ≠ i1) (hk2 : k ≠ i2) :
    (radix2AosStep ops a i1 i2 w)[k]? = a[k]? := by
  dsimp only [radix2AosStep, aosSet]
  rw [list_set_getElem?_ne _ i2 k _ hk2]
  rw [list_set_getElem?_ne _ i1 k _ hk1]

theorem radix2_aos_step_get_i1 {α : Type} (ops : ScalarOps α)
    (a : AoS α) (i1 i2 : Nat) (w : Complex α)
    (hne : i1 ≠ i2) (hi1 : i1 < a.length) :
    (radix2AosStep ops a i1 i2 w)[i1]? =
    some (cAdd ops (aosGet ops a i1) (cMul ops w (aosGet ops a i2))) := by
  dsimp only [radix2AosStep, radix2Boxed, aosSet]
  rw [list_set_getElem?_ne _ i2 i1 _ hne]
  rw [list_set_getElem?_eq _ i1 _ hi1]

theorem radix2_aos_step_get_i2 {α : Type} (ops : ScalarOps α)
    (a : AoS α) (i1 i2 : Nat) (w : Complex α)
    (hi2 : i2 < a.length) :
    (radix2AosStep ops a i1 i2 w)[i2]? =
    some (cSub ops (aosGet ops a i1) (cMul ops w (aosGet ops a i2))) := by
  dsimp only [radix2AosStep, radix2Boxed, aosSet]
  have hlen : (a.set i1 (cAdd ops (aosGet ops a i1) (cMul ops w (aosGet ops a i2)))).length = a.length := by
    simp
  rw [list_set_getElem?_eq _ i2 _ (by omega)]

/-- Commutation of two radix-2 butterflies touching completely disjoint index pairs. -/
theorem radix2_aos_steps_comm {α : Type} (ops : ScalarOps α)
    (a : AoS α) (i1 i2 j1 j2 : Nat) (w1 w2 : Complex α)
    (h11 : i1 ≠ j1) (h12 : i1 ≠ j2) (h21 : i2 ≠ j1) (h22 : i2 ≠ j2) :
    radix2AosStep ops (radix2AosStep ops a i1 i2 w1) j1 j2 w2 =
    radix2AosStep ops (radix2AosStep ops a j1 j2 w2) i1 i2 w1 := by
  dsimp only [radix2AosStep, radix2Boxed]
  rw [aosGet_set_ne ops _ i2 j1 _ (Ne.symm h21),
      aosGet_set_ne ops _ i1 j1 _ (Ne.symm h11),
      aosGet_set_ne ops _ i2 j2 _ (Ne.symm h22),
      aosGet_set_ne ops _ i1 j2 _ (Ne.symm h12),
      aosGet_set_ne ops _ j2 i1 _ h12,
      aosGet_set_ne ops _ j1 i1 _ h11,
      aosGet_set_ne ops _ j2 i2 _ h22,
      aosGet_set_ne ops _ j1 i2 _ h21]
  unfold aosSet
  rw [list_set_comm _ i2 j1 _ _ h21]
  rw [list_set_comm _ i1 j1 _ _ h11]
  rw [list_set_comm _ i2 j2 _ _ h22]
  rw [list_set_comm _ i1 j2 _ _ h12]

/-! ============================================================================
    Part 4: Radix-2 Inner Loop (`j < half`) & Outer Block Loop (`base += step`)
            Disjointness, Batch Load/Store Hoisting & End-to-End Soundness
    ============================================================================ -/

/-- Pairwise disjointness of two distinct inner-loop iterations `j1 < j2 < half`
    within a single radix-2 butterfly block starting at `base`. -/
theorem inner_radix2_pairwise_disjoint (base half j1 j2 : Nat)
    (hj1 : j1 < half) (hj2 : j2 < half) (hne : j1 ≠ j2) :
    (base + j1 ≠ base + j2) ∧
    (base + j1 ≠ base + j2 + half) ∧
    (base + j1 + half ≠ base + j2) ∧
    (base + j1 + half ≠ base + j2 + half) := by
  omega

/-- Pairwise disjointness across distinct outer blocks `b1 ≠ b2` whenever `step ≥ 2 * half`. -/
theorem outer_radix2_block_disjoint (step half b1 b2 j1 j2 : Nat)
    (hstep : 2 * half ≤ step) (hj1 : j1 < half) (hj2 : j2 < half) (hb : b1 ≠ b2) :
    (b1 * step + j1 ≠ b2 * step + j2) ∧
    (b1 * step + j1 ≠ b2 * step + j2 + half) ∧
    (b1 * step + j1 + half ≠ b2 * step + j2) ∧
    (b1 * step + j1 + half ≠ b2 * step + j2 + half) := by
  have hcase : b1 < b2 ∨ b2 < b1 := Nat.lt_or_gt_of_ne hb
  cases hcase with
  | inl hlt =>
    have hmul : (b1 + 1) * step ≤ b2 * step := Nat.mul_le_mul_right step hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  | inr hgt =>
    have hmul : (b2 + 1) * step ≤ b1 * step := Nat.mul_le_mul_right step hgt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Sequential AoS execution of the inner radix-2 butterfly loop for `j = 0, 1, ..., count - 1`. -/
def radix2InnerAosSeq {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (base half : Nat) : Nat → AoS α → AoS α
  | 0, a => a
  | k + 1, a =>
    let aPrev := radix2InnerAosSeq ops twiddle base half k a
    radix2AosStep ops aPrev (base + k) (base + k + half) (twiddle k)

/-- Sequential SoA scalarized execution of the inner radix-2 butterfly loop for `j = 0, ..., count - 1`. -/
def radix2InnerSoaSeq {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (base half : Nat) : Nat → SoA α → SoA α
  | 0, s => s
  | k + 1, s =>
    let sPrev := radix2InnerSoaSeq ops twiddle base half k s
    let w := twiddle k
    radix2SoaHoistedStep ops sPrev (base + k) (base + k + half) w.re w.im

/-- Batch-hoisted SoA execution of the inner radix-2 butterfly loop:
    ALL paired loads `(s[base+j], s[base+j+half])` are hoisted from the ORIGINAL buffer `s0`
    before ANY store takes place, and all paired stores are emitted afterward! -/
def radix2InnerSoaBatchHoisted {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (base half : Nat) (s0 : SoA α) : Nat → SoA α → SoA α
  | 0, acc => acc
  | k + 1, acc =>
    let accPrev := radix2InnerSoaBatchHoisted ops twiddle base half s0 k acc
    let i1 := base + k
    let i2 := base + k + half
    let (uRe, uIm) := soaGet ops s0 i1
    let (vRe, vIm) := soaGet ops s0 i2
    let w := twiddle k
    let (uRe', uIm', vRe', vIm', _) := radix2Scalar ops uRe uIm vRe vIm w.re w.im
    soaSet (soaSet accPrev i1 uRe' uIm') i2 vRe' vIm'

theorem radix2InnerAosSeq_length {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (base half count : Nat) (a : AoS α) :
    (radix2InnerAosSeq ops twiddle base half count a).length = a.length := by
  induction count with
  | zero => rfl
  | succ k ih =>
    simp [radix2InnerAosSeq, radix2_aos_step_length, ih]

theorem radix2InnerSoaSeq_wf {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (base half count : Nat) {s : SoA α} (hwf : s.wf) :
    (radix2InnerSoaSeq ops twiddle base half count s).wf := by
  induction count with
  | zero => exact hwf
  | succ k ih =>
    dsimp only [radix2InnerSoaSeq, radix2SoaHoistedStep]
    exact soaSet_wf (soaSet_wf ih _ _ _) _ _ _

/-- Frame lemma for `radix2InnerAosSeq`: indices outside `[base, base + count)` and
    `[base + half, base + half + count)` are untouched. -/
theorem radix2InnerAosSeq_frame {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (base half count idx : Nat) (a : AoS α)
    (h1 : ∀ j, j < count → idx ≠ base + j)
    (h2 : ∀ j, j < count → idx ≠ base + j + half) :
    (radix2InnerAosSeq ops twiddle base half count a)[idx]? = a[idx]? := by
  induction count with
  | zero => rfl
  | succ k ih =>
    dsimp only [radix2InnerAosSeq]
    have hk1 : idx ≠ base + k := h1 k (Nat.lt_succ_self k)
    have hk2 : idx ≠ base + k + half := h2 k (Nat.lt_succ_self k)
    rw [radix2_aos_step_frame ops _ _ _ idx _ hk1 hk2]
    exact ih (fun j hj => h1 j (Nat.lt_succ_of_lt hj))
             (fun j hj => h2 j (Nat.lt_succ_of_lt hj))

/-- Exact AoS-to-SoA scalarization soundness across the entire inner radix-2 loop. -/
theorem radix2_inner_aos_eq_soa {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (base half count : Nat) (a : AoS α) :
    aosToSoa (radix2InnerAosSeq ops twiddle base half count a) =
    radix2InnerSoaSeq ops twiddle base half count (aosToSoa a) := by
  induction count with
  | zero => rfl
  | succ k ih =>
    simp only [radix2InnerAosSeq, radix2InnerSoaSeq]
    rw [radix2_aos_to_soa_step, ih]

/-- Frame lemma for `radix2InnerSoaSeq` on real and imaginary channels. -/
theorem radix2InnerSoaSeq_get_frame {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (base half count idx : Nat) (s : SoA α)
    (h1 : ∀ j, j < count → idx ≠ base + j)
    (h2 : ∀ j, j < count → idx ≠ base + j + half) :
    soaGet ops (radix2InnerSoaSeq ops twiddle base half count s) idx = soaGet ops s idx := by
  induction count with
  | zero => rfl
  | succ k ih =>
    dsimp only [radix2InnerSoaSeq, radix2SoaHoistedStep, soaGet, soaSet]
    have hk1 : idx ≠ base + k := h1 k (Nat.lt_succ_self k)
    have hk2 : idx ≠ base + k + half := h2 k (Nat.lt_succ_self k)
    rw [list_set_getElem?_ne _ (base + k + half) idx _ hk2]
    rw [list_set_getElem?_ne _ (base + k) idx _ hk1]
    rw [list_set_getElem?_ne _ (base + k + half) idx _ hk2]
    rw [list_set_getElem?_ne _ (base + k) idx _ hk1]
    exact ih (fun j hj => h1 j (Nat.lt_succ_of_lt hj))
             (fun j hj => h2 j (Nat.lt_succ_of_lt hj))

/-- Batch Load/Store Hoisting Soundness for the inner radix-2 butterfly loop:
    whenever `count ≤ half`, hoisting ALL `2 * count` complex loads from the initial buffer `s`
    before ANY store takes place yields the EXACT same SoA buffer as sequential execution! -/
theorem radix2_inner_batch_hoist_sound {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (base half count : Nat) (s : SoA α)
    (hcount : count ≤ half) :
    radix2InnerSoaBatchHoisted ops twiddle base half s count s =
    radix2InnerSoaSeq ops twiddle base half count s := by
  induction count with
  | zero => rfl
  | succ k ih =>
    have hk_le : k ≤ half := Nat.le_of_succ_le hcount
    have hk_lt : k < half := hcount
    dsimp only [radix2InnerSoaBatchHoisted, radix2InnerSoaSeq, radix2SoaHoistedStep]
    rw [ih hk_le]
    have hi1 : soaGet ops (radix2InnerSoaSeq ops twiddle base half k s) (base + k) =
               soaGet ops s (base + k) :=
      radix2InnerSoaSeq_get_frame ops twiddle base half k (base + k) s
        (fun j hj => by omega)
        (fun j hj => by omega)
    have hi2 : soaGet ops (radix2InnerSoaSeq ops twiddle base half k s) (base + k + half) =
               soaGet ops s (base + k + half) :=
      radix2InnerSoaSeq_get_frame ops twiddle base half k (base + k + half) s
        (fun j hj => by omega)
        (fun j hj => by omega)
    rw [hi1, hi2]

/-- End-to-End Inner Radix-2 Scalarization + Batch Load/Store Hoisting Soundness Theorem:
    for `count ≤ half`, converting AoS to SoA, hoisting all loads before all stores,
    running scalarized 0-alloc butterflies, and converting back to AoS is BIT-EXACT with
    sequential boxed AoS execution for any `ScalarOps α`. -/
theorem radix2_inner_end_to_end_sound {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (base half count : Nat) (a : AoS α)
    (hcount : count ≤ half) :
    soaToAos (radix2InnerSoaBatchHoisted ops twiddle base half (aosToSoa a) count (aosToSoa a)) =
    radix2InnerAosSeq ops twiddle base half count a := by
  rw [radix2_inner_batch_hoist_sound ops twiddle base half count (aosToSoa a) hcount]
  rw [← radix2_inner_aos_eq_soa ops twiddle base half count a]
  exact soaToAos_aosToSoa _

/-- Outer `butterfly_group` loop (mirroring `zed/lib/math/complex_fft_poly.zed::butterfly_group`):
    for a fixed `j < half` and loop-invariant twiddle `w = twiddle(j)`, runs across
    `numBlocks` disjoint blocks `base = 0, step, 2*step, ..., (numBlocks - 1) * step`. -/
def radix2GroupAos {α : Type} (ops : ScalarOps α)
    (step half j : Nat) (w : Complex α) : Nat → AoS α → AoS α
  | 0, a => a
  | b + 1, a =>
    let aPrev := radix2GroupAos ops step half j w b a
    let base := b * step
    radix2AosStep ops aPrev (base + j) (base + j + half) w

/-- Scalarized hoisted `butterfly_group` loop where twiddle `(wRe, wIm)` is hoisted out of
    the `base` loop and all block loads are hoisted from initial `s0`. -/
def radix2GroupSoaHoisted {α : Type} (ops : ScalarOps α)
    (step half j : Nat) (wRe wIm : α) (s0 : SoA α) : Nat → SoA α → SoA α
  | 0, acc => acc
  | b + 1, acc =>
    let accPrev := radix2GroupSoaHoisted ops step half j wRe wIm s0 b acc
    let i1 := b * step + j
    let i2 := b * step + j + half
    let (uRe, uIm) := soaGet ops s0 i1
    let (vRe, vIm) := soaGet ops s0 i2
    let (uRe', uIm', vRe', vIm', _) := radix2Scalar ops uRe uIm vRe vIm wRe wIm
    soaSet (soaSet accPrev i1 uRe' uIm') i2 vRe' vIm'

/-- Sequential SoA `butterfly_group` helper. -/
def radix2GroupSoaSeq {α : Type} (ops : ScalarOps α)
    (step half j : Nat) (wRe wIm : α) : Nat → SoA α → SoA α
  | 0, s => s
  | b + 1, s =>
    let sPrev := radix2GroupSoaSeq ops step half j wRe wIm b s
    radix2SoaHoistedStep ops sPrev (b * step + j) (b * step + j + half) wRe wIm

theorem radix2GroupSoaHoisted_wf {α : Type} (ops : ScalarOps α)
    (step half j : Nat) (wRe wIm : α) (s0 : SoA α) (numBlocks : Nat) {acc : SoA α}
    (hwf : acc.wf) :
    (radix2GroupSoaHoisted ops step half j wRe wIm s0 numBlocks acc).wf := by
  induction numBlocks with
  | zero => exact hwf
  | succ b ih =>
    dsimp only [radix2GroupSoaHoisted]
    exact soaSet_wf (soaSet_wf ih _ _ _) _ _ _

theorem radix2Group_aos_eq_soa {α : Type} (ops : ScalarOps α)
    (step half j numBlocks : Nat) (w : Complex α) (a : AoS α) :
    aosToSoa (radix2GroupAos ops step half j w numBlocks a) =
    radix2GroupSoaSeq ops step half j w.re w.im numBlocks (aosToSoa a) := by
  induction numBlocks with
  | zero => rfl
  | succ b ih =>
    simp only [radix2GroupAos, radix2GroupSoaSeq]
    rw [radix2_aos_to_soa_step, ih]

theorem radix2GroupSoaSeq_frame {α : Type} (ops : ScalarOps α)
    (step half j numBlocks idx : Nat) (wRe wIm : α) (s : SoA α)
    (h1 : ∀ b, b < numBlocks → idx ≠ b * step + j)
    (h2 : ∀ b, b < numBlocks → idx ≠ b * step + j + half) :
    soaGet ops (radix2GroupSoaSeq ops step half j wRe wIm numBlocks s) idx = soaGet ops s idx := by
  induction numBlocks with
  | zero => rfl
  | succ b ih =>
    dsimp only [radix2GroupSoaSeq, radix2SoaHoistedStep, soaGet, soaSet]
    have hb1 : idx ≠ b * step + j := h1 b (Nat.lt_succ_self b)
    have hb2 : idx ≠ b * step + j + half := h2 b (Nat.lt_succ_self b)
    rw [list_set_getElem?_ne _ (b * step + j + half) idx _ hb2]
    rw [list_set_getElem?_ne _ (b * step + j) idx _ hb1]
    rw [list_set_getElem?_ne _ (b * step + j + half) idx _ hb2]
    rw [list_set_getElem?_ne _ (b * step + j) idx _ hb1]
    exact ih (fun k hk => h1 k (Nat.lt_succ_of_lt hk))
             (fun k hk => h2 k (Nat.lt_succ_of_lt hk))

/-- Outer `butterfly_group` Load/Store & Twiddle Hoisting Soundness:
    when `step ≥ 2 * half` and `j < half`, hoisting both the twiddle `(wRe, wIm)` and all
    paired block loads out of the `base` loop is bit-exact with sequential `butterfly_group`. -/
theorem radix2_group_hoist_sound {α : Type} (ops : ScalarOps α)
    (step half j numBlocks : Nat) (w : Complex α) (a : AoS α)
    (hstep : 2 * half ≤ step) (hj : j < half) :
    soaToAos (radix2GroupSoaHoisted ops step half j w.re w.im (aosToSoa a) numBlocks (aosToSoa a)) =
    radix2GroupAos ops step half j w numBlocks a := by
  have hhoist : ∀ s : SoA α,
      radix2GroupSoaHoisted ops step half j w.re w.im s numBlocks s =
      radix2GroupSoaSeq ops step half j w.re w.im numBlocks s := by
    intro s
    induction numBlocks with
    | zero => rfl
    | succ b ih =>
      dsimp only [radix2GroupSoaHoisted, radix2GroupSoaSeq, radix2SoaHoistedStep]
      rw [ih]
      have hi1 : soaGet ops (radix2GroupSoaSeq ops step half j w.re w.im b s) (b * step + j) =
                 soaGet ops s (b * step + j) :=
        radix2GroupSoaSeq_frame ops step half j b (b * step + j) w.re w.im s
          (fun k hk => (outer_radix2_block_disjoint step half b k j j hstep hj hj (by omega)).1)
          (fun k hk => (outer_radix2_block_disjoint step half b k j j hstep hj hj (by omega)).2.1)
      have hi2 : soaGet ops (radix2GroupSoaSeq ops step half j w.re w.im b s) (b * step + j + half) =
                 soaGet ops s (b * step + j + half) :=
        radix2GroupSoaSeq_frame ops step half j b (b * step + j + half) w.re w.im s
          (fun k hk => (outer_radix2_block_disjoint step half b k j j hstep hj hj (by omega)).2.2.1)
          (fun k hk => (outer_radix2_block_disjoint step half b k j j hstep hj hj (by omega)).2.2.2)
      rw [hi1, hi2]
  rw [hhoist (aosToSoa a), ← radix2Group_aos_eq_soa, soaToAos_aosToSoa]

/-- Full radix-2 FFT stage over `numBlocks` outer blocks and `half` inner butterflies per block. -/
def radix2StageAos {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (step half numBlocks : Nat) : Nat → AoS α → AoS α
  | 0, a => a
  | j + 1, a =>
    let aPrev := radix2StageAos ops twiddle step half numBlocks j a
    radix2GroupAos ops step half j (twiddle j) numBlocks aPrev

/-- Full scalarized hoisted radix-2 FFT stage. -/
def radix2StageSoaHoisted {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (step half numBlocks : Nat) : Nat → SoA α → SoA α
  | 0, s => s
  | j + 1, s =>
    let sPrev := radix2StageSoaHoisted ops twiddle step half numBlocks j s
    let w := twiddle j
    radix2GroupSoaHoisted ops step half j w.re w.im sPrev numBlocks sPrev

theorem radix2StageSoaHoisted_wf {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (step half numBlocks jCount : Nat) {s : SoA α} (hwf : s.wf) :
    (radix2StageSoaHoisted ops twiddle step half numBlocks jCount s).wf := by
  induction jCount with
  | zero => exact hwf
  | succ j ih =>
    dsimp only [radix2StageSoaHoisted]
    exact radix2GroupSoaHoisted_wf ops step half j _ _ _ numBlocks ih

/-- End-to-End Full Radix-2 FFT Stage Soundness:
    for `step ≥ 2 * half` and `jCount ≤ half`, the entire scalarized + hoisted radix-2 stage
    matches sequential boxed AoS execution bit-for-bit. -/
theorem radix2_full_stage_sound {α : Type} (ops : ScalarOps α)
    (twiddle : Nat → Complex α) (step half numBlocks jCount : Nat) (a : AoS α)
    (hstep : 2 * half ≤ step) (hj : jCount ≤ half) :
    soaToAos (radix2StageSoaHoisted ops twiddle step half numBlocks jCount (aosToSoa a)) =
    radix2StageAos ops twiddle step half numBlocks jCount a := by
  induction jCount with
  | zero =>
    simp [radix2StageSoaHoisted, radix2StageAos, soaToAos_aosToSoa]
  | succ j ih =>
    have hj_le : j ≤ half := Nat.le_of_succ_le hj
    have hj_lt : j < half := hj
    simp only [radix2StageSoaHoisted, radix2StageAos]
    have hprev := ih hj_le
    have hwf := radix2StageSoaHoisted_wf ops twiddle step half numBlocks j (aosToSoa_wf a)
    have hprev_soa : radix2StageSoaHoisted ops twiddle step half numBlocks j (aosToSoa a) =
        aosToSoa (radix2StageAos ops twiddle step half numBlocks j a) := by
      rw [← hprev, aosToSoa_soaToAos hwf]
    rw [hprev_soa]
    exact radix2_group_hoist_sound ops step half j numBlocks (twiddle j) _ hstep hj_lt

/-! ============================================================================
    Part 5: Radix-4 Butterfly Scalarization & 4-Way Disjoint Load/Store Hoisting
    ============================================================================ -/

/-- All 6 index pairs in a radix-4 butterfly `(base+j, base+j+q, base+j+2q, base+j+3q)`
    are pairwise distinct whenever `q > 0`. -/
theorem radix4_indices_pairwise_disjoint (base j q : Nat) (hq : 0 < q) :
    (base + j ≠ base + j + q) ∧
    (base + j ≠ base + j + 2 * q) ∧
    (base + j ≠ base + j + 3 * q) ∧
    (base + j + q ≠ base + j + 2 * q) ∧
    (base + j + q ≠ base + j + 3 * q) ∧
    (base + j + 2 * q ≠ base + j + 3 * q) := by
  omega

/-- All 4 indices of a radix-4 butterfly are in bounds whenever `base + 4 * q ≤ n` and `j < q`. -/
theorem radix4_indices_in_bounds (base j q n : Nat)
    (hblock : base + 4 * q ≤ n) (hj : j < q) :
    base + j < n ∧
    base + j + q < n ∧
    base + j + 2 * q < n ∧
    base + j + 3 * q < n := by
  omega

/-- Complete 16-pair disjointness between two distinct inner iterations `j1 ≠ j2` (`< q`)
    of a radix-4 butterfly block. -/
theorem inner_radix4_iter_disjoint (base q j1 j2 : Nat)
    (hj1 : j1 < q) (hj2 : j2 < q) (hne : j1 ≠ j2) (m1 m2 : Nat) :
    base + j1 + m1 * q ≠ base + j2 + m2 * q := by
  intro heq
  have h1 : (base + j1 + m1 * q) - base = j1 + m1 * q := by omega
  have h2 : (base + j2 + m2 * q) - base = j2 + m2 * q := by omega
  have h3 : j1 + m1 * q = j2 + m2 * q := by omega
  have hmod1 : (j1 + m1 * q) % q = j1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj1]
  have hmod2 : (j2 + m2 * q) % q = j2 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj2]
  rw [h3] at hmod1
  exact hne (hmod1.symm.trans hmod2)

/-- Sequential AoS radix-4 butterfly step on indices `(i0, i1, i2, i3)`. -/
def radix4AosStep {α : Type} (ops : ScalarOps α) (forward : Bool)
    (a : AoS α) (i0 i1 i2 i3 : Nat) (w1 w2 w3 : Complex α) : AoS α :=
  let a0 := aosGet ops a i0
  let a1 := aosGet ops a i1
  let a2 := aosGet ops a i2
  let a3 := aosGet ops a i3
  let (y0, y1, y2, y3, _) := radix4Boxed ops forward a0 a1 a2 a3 w1 w2 w3
  aosSet (aosSet (aosSet (aosSet a i0 y0) i1 y1) i2 y2) i3 y3

/-- Scalarized hoisted SoA radix-4 butterfly step on indices `(i0, i1, i2, i3)`. -/
def radix4SoaHoistedStep {α : Type} (ops : ScalarOps α) (forward : Bool)
    (s : SoA α) (i0 i1 i2 i3 : Nat) (w1 w2 w3 : Complex α) : SoA α :=
  let (a0Re, a0Im) := soaGet ops s i0
  let (a1Re, a1Im) := soaGet ops s i1
  let (a2Re, a2Im) := soaGet ops s i2
  let (a3Re, a3Im) := soaGet ops s i3
  let (s0, s1, s2, s3, _) :=
    radix4Scalar ops forward a0Re a0Im a1Re a1Im a2Re a2Im a3Re a3Im
      w1.re w1.im w2.re w2.im w3.re w3.im
  soaSet (soaSet (soaSet (soaSet s i0 s0.1 s0.2) i1 s1.1 s1.2) i2 s2.1 s2.2) i3 s3.1 s3.2

/-- Single-butterfly AoS-to-SoA scalarization soundness for radix-4. -/
theorem radix4_aos_to_soa_step {α : Type} (ops : ScalarOps α) (forward : Bool)
    (a : AoS α) (i0 i1 i2 i3 : Nat) (w1 w2 w3 : Complex α) :
    aosToSoa (radix4AosStep ops forward a i0 i1 i2 i3 w1 w2 w3) =
    radix4SoaHoistedStep ops forward (aosToSoa a) i0 i1 i2 i3 w1 w2 w3 := by
  dsimp only [radix4AosStep, radix4SoaHoistedStep]
  have h0 := aosGet_eq_soaGet ops a i0
  have h1 := aosGet_eq_soaGet ops a i1
  have h2 := aosGet_eq_soaGet ops a i2
  have h3 := aosGet_eq_soaGet ops a i3
  dsimp only at h0 h1 h2 h3
  rw [aosToSoa_set, aosToSoa_set, aosToSoa_set, aosToSoa_set]
  cases forward <;>
    simp [radix4Boxed, radix4Scalar, cMul, cAdd, cSub, cQuarterTurn, cMulNegI, cMulPosI,
      h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- Sequential AoS inner radix-4 butterfly loop (`j = 0, ..., count - 1`). -/
def radix4InnerAosSeq {α : Type} (ops : ScalarOps α) (forward : Bool)
    (tw1 tw2 tw3 : Nat → Complex α) (base q : Nat) : Nat → AoS α → AoS α
  | 0, a => a
  | k + 1, a =>
    let aPrev := radix4InnerAosSeq ops forward tw1 tw2 tw3 base q k a
    radix4AosStep ops forward aPrev
      (base + k) (base + k + q) (base + k + 2 * q) (base + k + 3 * q)
      (tw1 k) (tw2 k) (tw3 k)

/-- Sequential SoA inner radix-4 butterfly loop. -/
def radix4InnerSoaSeq {α : Type} (ops : ScalarOps α) (forward : Bool)
    (tw1 tw2 tw3 : Nat → Complex α) (base q : Nat) : Nat → SoA α → SoA α
  | 0, s => s
  | k + 1, s =>
    let sPrev := radix4InnerSoaSeq ops forward tw1 tw2 tw3 base q k s
    radix4SoaHoistedStep ops forward sPrev
      (base + k) (base + k + q) (base + k + 2 * q) (base + k + 3 * q)
      (tw1 k) (tw2 k) (tw3 k)

/-- Batch-hoisted SoA inner radix-4 butterfly loop: all `4 * count` loads are hoisted
    from the initial buffer `s0` before any store takes place. -/
def radix4InnerSoaBatchHoisted {α : Type} (ops : ScalarOps α) (forward : Bool)
    (tw1 tw2 tw3 : Nat → Complex α) (base q : Nat) (s0 : SoA α) : Nat → SoA α → SoA α
  | 0, acc => acc
  | k + 1, acc =>
    let accPrev := radix4InnerSoaBatchHoisted ops forward tw1 tw2 tw3 base q s0 k acc
    let i0 := base + k
    let i1 := base + k + q
    let i2 := base + k + 2 * q
    let i3 := base + k + 3 * q
    let (a0Re, a0Im) := soaGet ops s0 i0
    let (a1Re, a1Im) := soaGet ops s0 i1
    let (a2Re, a2Im) := soaGet ops s0 i2
    let (a3Re, a3Im) := soaGet ops s0 i3
    let w1 := tw1 k
    let w2 := tw2 k
    let w3 := tw3 k
    let (s0', s1', s2', s3', _) :=
      radix4Scalar ops forward a0Re a0Im a1Re a1Im a2Re a2Im a3Re a3Im
        w1.re w1.im w2.re w2.im w3.re w3.im
    soaSet (soaSet (soaSet (soaSet accPrev i0 s0'.1 s0'.2) i1 s1'.1 s1'.2) i2 s2'.1 s2'.2) i3 s3'.1 s3'.2

theorem radix4_inner_aos_eq_soa {α : Type} (ops : ScalarOps α) (forward : Bool)
    (tw1 tw2 tw3 : Nat → Complex α) (base q count : Nat) (a : AoS α) :
    aosToSoa (radix4InnerAosSeq ops forward tw1 tw2 tw3 base q count a) =
    radix4InnerSoaSeq ops forward tw1 tw2 tw3 base q count (aosToSoa a) := by
  induction count with
  | zero => rfl
  | succ k ih =>
    simp only [radix4InnerAosSeq, radix4InnerSoaSeq]
    rw [radix4_aos_to_soa_step, ih]

theorem radix4InnerSoaSeq_get_frame {α : Type} (ops : ScalarOps α) (forward : Bool)
    (tw1 tw2 tw3 : Nat → Complex α) (base q count idx : Nat) (s : SoA α)
    (h0 : ∀ j, j < count → idx ≠ base + j)
    (h1 : ∀ j, j < count → idx ≠ base + j + q)
    (h2 : ∀ j, j < count → idx ≠ base + j + 2 * q)
    (h3 : ∀ j, j < count → idx ≠ base + j + 3 * q) :
    soaGet ops (radix4InnerSoaSeq ops forward tw1 tw2 tw3 base q count s) idx = soaGet ops s idx := by
  induction count with
  | zero => rfl
  | succ k ih =>
    dsimp only [radix4InnerSoaSeq, radix4SoaHoistedStep, soaGet, soaSet]
    have hk0 : idx ≠ base + k := h0 k (Nat.lt_succ_self k)
    have hk1 : idx ≠ base + k + q := h1 k (Nat.lt_succ_self k)
    have hk2 : idx ≠ base + k + 2 * q := h2 k (Nat.lt_succ_self k)
    have hk3 : idx ≠ base + k + 3 * q := h3 k (Nat.lt_succ_self k)
    rw [list_set_getElem?_ne _ (base + k + 3 * q) idx _ hk3]
    rw [list_set_getElem?_ne _ (base + k + 2 * q) idx _ hk2]
    rw [list_set_getElem?_ne _ (base + k + q) idx _ hk1]
    rw [list_set_getElem?_ne _ (base + k) idx _ hk0]
    rw [list_set_getElem?_ne _ (base + k + 3 * q) idx _ hk3]
    rw [list_set_getElem?_ne _ (base + k + 2 * q) idx _ hk2]
    rw [list_set_getElem?_ne _ (base + k + q) idx _ hk1]
    rw [list_set_getElem?_ne _ (base + k) idx _ hk0]
    exact ih
      (fun j hj => h0 j (Nat.lt_succ_of_lt hj))
      (fun j hj => h1 j (Nat.lt_succ_of_lt hj))
      (fun j hj => h2 j (Nat.lt_succ_of_lt hj))
      (fun j hj => h3 j (Nat.lt_succ_of_lt hj))

/-- End-to-End Radix-4 Scalarization + 4-Way Batch Load/Store Hoisting Soundness Theorem:
    whenever `count ≤ q`, hoisting all `4 * count` loads before all stores in scalarized SoA
    registers yields the EXACT same output as sequential boxed AoS execution. -/
theorem radix4_inner_end_to_end_sound {α : Type} (ops : ScalarOps α) (forward : Bool)
    (tw1 tw2 tw3 : Nat → Complex α) (base q count : Nat) (a : AoS α)
    (hcount : count ≤ q) :
    soaToAos (radix4InnerSoaBatchHoisted ops forward tw1 tw2 tw3 base q (aosToSoa a) count (aosToSoa a)) =
    radix4InnerAosSeq ops forward tw1 tw2 tw3 base q count a := by
  have hhoist : ∀ s : SoA α,
      radix4InnerSoaBatchHoisted ops forward tw1 tw2 tw3 base q s count s =
      radix4InnerSoaSeq ops forward tw1 tw2 tw3 base q count s := by
    intro s
    induction count with
    | zero => rfl
    | succ k ih =>
      have hk_le : k ≤ q := Nat.le_of_succ_le hcount
      have hk_lt : k < q := hcount
      dsimp only [radix4InnerSoaBatchHoisted, radix4InnerSoaSeq, radix4SoaHoistedStep]
      rw [ih hk_le]
      have frame_m : ∀ m : Nat,
          soaGet ops (radix4InnerSoaSeq ops forward tw1 tw2 tw3 base q k s) (base + k + m * q) =
          soaGet ops s (base + k + m * q) := fun m =>
        radix4InnerSoaSeq_get_frame ops forward tw1 tw2 tw3 base q k (base + k + m * q) s
          (fun j hj => by
            have h := inner_radix4_iter_disjoint base q k j hk_lt (by omega) (by omega) m 0
            simpa using h)
          (fun j hj => by
            have h := inner_radix4_iter_disjoint base q k j hk_lt (by omega) (by omega) m 1
            simpa using h)
          (fun j hj => by
            have h := inner_radix4_iter_disjoint base q k j hk_lt (by omega) (by omega) m 2
            simpa using h)
          (fun j hj => by
            have h := inner_radix4_iter_disjoint base q k j hk_lt (by omega) (by omega) m 3
            simpa using h)
      have h0 : soaGet ops (radix4InnerSoaSeq ops forward tw1 tw2 tw3 base q k s) (base + k) =
                soaGet ops s (base + k) := by simpa using frame_m 0
      have h1 : soaGet ops (radix4InnerSoaSeq ops forward tw1 tw2 tw3 base q k s) (base + k + q) =
                soaGet ops s (base + k + q) := by simpa using frame_m 1
      have h2 : soaGet ops (radix4InnerSoaSeq ops forward tw1 tw2 tw3 base q k s) (base + k + 2 * q) =
                soaGet ops s (base + k + 2 * q) := frame_m 2
      have h3 : soaGet ops (radix4InnerSoaSeq ops forward tw1 tw2 tw3 base q k s) (base + k + 3 * q) =
                soaGet ops s (base + k + 3 * q) := frame_m 3
      rw [h0, h1, h2, h3]
  rw [hhoist (aosToSoa a), ← radix4_inner_aos_eq_soa, soaToAos_aosToSoa]

/-! ============================================================================
    Part 6: Buffer-Aliasing Store Model, Decidable Compiler Guards & Pass Soundness
    ============================================================================ -/

/-- Buffer identifier in a flat heap store (modeling separate vs aliased arrays). -/
abbrev BufId := Nat

/-- Flat multi-buffer heap mapping `BufId → List α`. -/
abbrev BufHeap (α : Type) := BufId → List α

/-- Update buffer `bid` at index `idx` with value `v`. -/
def bufHeapSet {α : Type} (h : BufHeap α) (bid idx : Nat) (v : α) : BufHeap α :=
  fun b => if b = bid then (h bid).set idx v else h b

/-- Read buffer `bid` at index `idx` with fallback `zero`. -/
def bufHeapGet {α : Type} (ops : ScalarOps α) (h : BufHeap α) (bid idx : Nat) : α :=
  (h bid)[idx]?.getD ops.zero

/-- Unhoisted sequential execution on a flat multi-buffer heap where `re` is written
    BEFORE `im` is loaded — exposes buffer aliasing bugs if `reBuf = imBuf`. -/
def radix2HeapWriteReFirst {α : Type} (ops : ScalarOps α)
    (h : BufHeap α) (reBuf imBuf i1 i2 : Nat) (wRe wIm : α) : BufHeap α :=
  let uRe := bufHeapGet ops h reBuf i1
  let vRe := bufHeapGet ops h reBuf i2
  let vIm0 := bufHeapGet ops h imBuf i2
  let tRe := ops.sub (ops.mul wRe vRe) (ops.mul wIm vIm0)
  let h1 := bufHeapSet (bufHeapSet h reBuf i1 (ops.add uRe tRe)) reBuf i2 (ops.sub uRe tRe)
  -- Reload `im` after `re` writes: if `reBuf = imBuf`, this observes clobbered values!
  let uIm := bufHeapGet ops h1 imBuf i1
  let vIm := bufHeapGet ops h1 imBuf i2
  let tIm := ops.add (ops.mul wRe vIm) (ops.mul wIm vRe)
  bufHeapSet (bufHeapSet h1 imBuf i1 (ops.add uIm tIm)) imBuf i2 (ops.sub uIm tIm)

/-- Hoisted scalarized execution on a flat multi-buffer heap: loads all 4 scalars first,
    then writes both `re` and `im` buffers. -/
def radix2HeapHoisted {α : Type} (ops : ScalarOps α)
    (h : BufHeap α) (reBuf imBuf i1 i2 : Nat) (wRe wIm : α) : BufHeap α :=
  let uRe := bufHeapGet ops h reBuf i1
  let uIm := bufHeapGet ops h imBuf i1
  let vRe := bufHeapGet ops h reBuf i2
  let vIm := bufHeapGet ops h imBuf i2
  let (uRe', uIm', vRe', vIm', _) := radix2Scalar ops uRe uIm vRe vIm wRe wIm
  let h1 := bufHeapSet (bufHeapSet h reBuf i1 uRe') reBuf i2 vRe'
  bufHeapSet (bufHeapSet h1 imBuf i1 uIm') imBuf i2 vIm'

/-- Non-aliasing soundness: when `reBuf ≠ imBuf`, hoisting `im` loads above `re` stores
    is bit-exact across the entire multi-buffer heap. -/
theorem radix2_heap_noalias_sound {α : Type} (ops : ScalarOps α)
    (h : BufHeap α) (reBuf imBuf i1 i2 : Nat) (wRe wIm : α)
    (hnoalias : reBuf ≠ imBuf) :
    radix2HeapWriteReFirst ops h reBuf imBuf i1 i2 wRe wIm =
    radix2HeapHoisted ops h reBuf imBuf i1 i2 wRe wIm := by
  have hne : imBuf ≠ reBuf := Ne.symm hnoalias
  dsimp only [radix2HeapWriteReFirst, radix2HeapHoisted, radix2Scalar]
  have hget : ∀ idx, bufHeapGet ops
      (bufHeapSet (bufHeapSet h reBuf i1
        (ops.add (bufHeapGet ops h reBuf i1)
          (ops.sub (ops.mul wRe (bufHeapGet ops h reBuf i2))
                   (ops.mul wIm (bufHeapGet ops h imBuf i2)))))
        reBuf i2
        (ops.sub (bufHeapGet ops h reBuf i1)
          (ops.sub (ops.mul wRe (bufHeapGet ops h reBuf i2))
                   (ops.mul wIm (bufHeapGet ops h imBuf i2)))))
      imBuf idx = bufHeapGet ops h imBuf idx := fun idx => by
    simp [bufHeapGet, bufHeapSet, hne]
  rw [hget i1, hget i2]

/-- Compiler pass guard parameters for radix-2 FFT butterfly scalarization & hoisting. -/
structure Radix2PassConfig where
  n         : Nat
  step      : Nat
  half      : Nat
  numBlocks : Nat
  jCount    : Nat
  reBuf     : BufId
  imBuf     : BufId
  twBuf     : BufId
  deriving DecidableEq, Repr

/-- Decidable compiler guard checking all mandatory safety & disjointness preconditions:
    1. `0 < half` (strictly positive butterfly stride: `i1 ≠ i2`)
    2. `2 * half ≤ step` (non-overlapping outer blocks)
    3. `jCount ≤ half` (inner loop stays within lower half of each block)
    4. `numBlocks = 0 ∨ (numBlocks - 1) * step + 2 * half ≤ n` (in-bounds for all blocks)
    5. `reBuf ≠ imBuf` (SoA real/imaginary buffers do not alias)
    6. `twBuf ≠ reBuf ∧ twBuf ≠ imBuf` (twiddle table does not alias data buffers). -/
def checkRadix2Guard (cfg : Radix2PassConfig) : Bool :=
  decide (0 < cfg.half) &&
  decide (2 * cfg.half ≤ cfg.step) &&
  decide (cfg.jCount ≤ cfg.half) &&
  decide (cfg.numBlocks = 0 ∨ (cfg.numBlocks - 1) * cfg.step + 2 * cfg.half ≤ cfg.n) &&
  decide (cfg.reBuf ≠ cfg.imBuf) &&
  decide (cfg.twBuf ≠ cfg.reBuf ∧ cfg.twBuf ≠ cfg.imBuf)

/-- Fail-closed radix-2 optimizer pass: runs the scalarized hoisted stage if and only if
    `checkRadix2Guard cfg = true`; otherwise falls back conservatively to the unoptimized AoS loop. -/
def runGuardedRadix2Pass {α : Type} (ops : ScalarOps α)
    (cfg : Radix2PassConfig) (twiddle : Nat → Complex α) (a : AoS α) : AoS α :=
  if checkRadix2Guard cfg then
    soaToAos (radix2StageSoaHoisted ops twiddle cfg.step cfg.half cfg.numBlocks cfg.jCount (aosToSoa a))
  else
    radix2StageAos ops twiddle cfg.step cfg.half cfg.numBlocks cfg.jCount a

/-- Main Fail-Closed Compiler Pass Soundness Theorem (Radix-2):
    `runGuardedRadix2Pass` is unconditionally equivalent to the unoptimized boxed AoS stage
    for ALL configurations `cfg` (both accepted and rejected)! -/
theorem guarded_radix2_pass_sound {α : Type} (ops : ScalarOps α)
    (cfg : Radix2PassConfig) (twiddle : Nat → Complex α) (a : AoS α) :
    runGuardedRadix2Pass ops cfg twiddle a =
    radix2StageAos ops twiddle cfg.step cfg.half cfg.numBlocks cfg.jCount a := by
  unfold runGuardedRadix2Pass
  by_cases hg : checkRadix2Guard cfg = true
  · simp only [hg, ite_true]
    simp only [checkRadix2Guard, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hstep : 2 * cfg.half ≤ cfg.step := hg.1.1.1.1.2
    have hj : cfg.jCount ≤ cfg.half := hg.1.1.1.2
    exact radix2_full_stage_sound ops twiddle cfg.step cfg.half cfg.numBlocks cfg.jCount a hstep hj
  · simp [hg]

/-- Compiler pass guard parameters for radix-4 FFT butterfly scalarization & hoisting. -/
structure Radix4PassConfig where
  n      : Nat
  base   : Nat
  q      : Nat
  count  : Nat
  reBuf  : BufId
  imBuf  : BufId
  twBuf  : BufId
  deriving DecidableEq, Repr

/-- Decidable compiler guard for radix-4 butterfly scalarization & 4-way load/store hoisting. -/
def checkRadix4Guard (cfg : Radix4PassConfig) : Bool :=
  decide (0 < cfg.q) &&
  decide (cfg.count ≤ cfg.q) &&
  decide (cfg.base + 4 * cfg.q ≤ cfg.n) &&
  decide (cfg.reBuf ≠ cfg.imBuf) &&
  decide (cfg.twBuf ≠ cfg.reBuf ∧ cfg.twBuf ≠ cfg.imBuf)

/-- Fail-closed radix-4 optimizer pass. -/
def runGuardedRadix4Pass {α : Type} (ops : ScalarOps α) (forward : Bool)
    (cfg : Radix4PassConfig) (tw1 tw2 tw3 : Nat → Complex α) (a : AoS α) : AoS α :=
  if checkRadix4Guard cfg then
    soaToAos (radix4InnerSoaBatchHoisted ops forward tw1 tw2 tw3 cfg.base cfg.q (aosToSoa a) cfg.count (aosToSoa a))
  else
    radix4InnerAosSeq ops forward tw1 tw2 tw3 cfg.base cfg.q cfg.count a

/-- Main Fail-Closed Compiler Pass Soundness Theorem (Radix-4):
    `runGuardedRadix4Pass` is unconditionally equivalent to the unoptimized boxed AoS loop
    for ALL configurations `cfg`! -/
theorem guarded_radix4_pass_sound {α : Type} (ops : ScalarOps α) (forward : Bool)
    (cfg : Radix4PassConfig) (tw1 tw2 tw3 : Nat → Complex α) (a : AoS α) :
    runGuardedRadix4Pass ops forward cfg tw1 tw2 tw3 a =
    radix4InnerAosSeq ops forward tw1 tw2 tw3 cfg.base cfg.q cfg.count a := by
  unfold runGuardedRadix4Pass
  by_cases hg : checkRadix4Guard cfg = true
  · simp only [hg, ite_true]
    simp only [checkRadix4Guard, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hcount : cfg.count ≤ cfg.q := hg.1.1.1.2
    exact radix4_inner_end_to_end_sound ops forward tw1 tw2 tw3 cfg.base cfg.q cfg.count a hcount
  · simp [hg]

/-! ============================================================================
    Part 7: Fail-Closed Negative Counterexample & Boundary Necessity Theorems
    ============================================================================ -/

/-- Counterexample 1 (`half = 0` violates `i1 ≠ i2`):
    When `half = 0`, `i1 = i2 = 0`, so hoisting the load of `a[i2]` above the store to `a[i1]`
    diverges from the interleaved execution! -/
theorem counterexample_half_zero_unsound :
    let a : AoS Int := [⟨1, 0⟩, ⟨2, 0⟩]
    let w : Complex Int := ⟨1, 0⟩
    radix2AosInterleavedStep intOps a 0 (0 + 0) w ≠
    radix2AosStep intOps a 0 (0 + 0) w := by
  decide

/-- Counterexample 2 (`half = 0` breaks store-order commutation):
    When `i1 = i2 = 0`, swapping the two stores overwrites `a[0]` with `u'` instead of `v'`. -/
theorem counterexample_half_zero_store_swap_unsound :
    let s : SoA Int := ⟨[3, 0], [0, 0]⟩
    radix2SoaHoistedStepSwapped intOps s 0 0 1 0 ≠
    radix2SoaHoistedStep intOps s 0 0 1 0 := by
  decide

/-- Counterexample 3 (`jCount > half` causes inner-loop overlap):
    When `half = 1` and `count = 2`, iteration `j = 1` reads index `base + 1 = base + 0 + half`,
    which was already overwritten by iteration `j = 0`. Batch hoisting reads the stale value! -/
theorem counterexample_j_ge_half_overlap_unsound :
    let a : AoS Int := [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩]
    let tw : Nat → Complex Int := fun _ => ⟨1, 0⟩
    soaToAos (radix2InnerSoaBatchHoisted intOps tw 0 1 (aosToSoa a) 2 (aosToSoa a)) ≠
    radix2InnerAosSeq intOps tw 0 1 2 a := by
  decide

/-- Counterexample 4 (`step < 2 * half` causes outer-block overlap):
    When `half = 2`, `step = 2 < 2 * half = 4`, block `b = 1` at `base = 2` overlaps block `b = 0`'s
    upper half `[2, 4)`. Hoisting block loads diverges from sequential `butterfly_group`! -/
theorem counterexample_step_too_small_unsound :
    let a : AoS Int := [⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩]
    let w : Complex Int := ⟨1, 0⟩
    soaToAos (radix2GroupSoaHoisted intOps 2 2 0 w.re w.im (aosToSoa a) 2 (aosToSoa a)) ≠
    radix2GroupAos intOps 2 2 0 w 2 a := by
  decide

/-- Counterexample 5 (`reBuf = imBuf` aliasing breaks scalarized SoA load hoisting):
    When `re` and `im` alias the same buffer ID `0`, writing `re` clobbers `im` before `im`
    is loaded in sequential execution, diverging from hoisted scalarized execution! -/
theorem counterexample_aliased_re_im_buffers_unsound :
    let h : BufHeap Int := fun _ => [1, 2]
    (radix2HeapWriteReFirst intOps h 0 0 0 1 1 1) 0 ≠
    (radix2HeapHoisted intOps h 0 0 0 1 1 1) 0 := by
  decide

/-- Counterexample 6 (`count > q` breaks radix-4 batch hoisting):
    When `q = 1` and `count = 2`, iteration `k = 1` reads `base + 1`, which collides with
    iteration `k = 0`'s `i1 = base + 1`, breaking 4-way batch load hoisting! -/
theorem counterexample_radix4_overlap_unsound :
    let a : AoS Int := [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩]
    let tw : Nat → Complex Int := fun _ => ⟨1, 0⟩
    soaToAos (radix4InnerSoaBatchHoisted intOps true tw tw tw 0 1 (aosToSoa a) 2 (aosToSoa a)) ≠
    radix4InnerAosSeq intOps true tw tw tw 0 1 2 a := by
  decide

/-- Counterexample 7 (Out-of-bounds upper index `i2 ≥ a.length` breaks paired update invariant):
    When `base + 2 * half > n`, storing to `i2 = base + j + half` is silently dropped, so
    `a'[i2]? = none ≠ some v'`, violating the expected postcondition of `radix2_aos_step_get_i2`. -/
theorem counterexample_oob_upper_index_dropped :
    let a : AoS Int := [⟨1, 0⟩, ⟨2, 0⟩]
    let w : Complex Int := ⟨1, 0⟩
    (radix2AosStep intOps a 0 2 w)[2]? = none := by
  decide

/-- Counterexample 8 (Twiddle buffer aliasing data buffer breaks loop-invariant twiddle hoisting):
    If the twiddle factor `w` is stored inside the same array `a` at index `0` and mutated by
    block `0`, hoisting `w` out of the `base` loop reads the stale twiddle for block `1`. -/
theorem counterexample_twiddle_alias_unsound :
    let a0 : AoS Int := [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩]
    -- Unhoisted: block 0 reads w from a0[0], writes a1[0], then block 1 reads w from a1[0]
    let w0 := aosGet intOps a0 0
    let a1 := radix2AosStep intOps a0 0 1 w0
    let w1_unhoisted := aosGet intOps a1 0
    let a2_unhoisted := radix2AosStep intOps a1 2 3 w1_unhoisted
    -- Hoisted: block 1 reuses w0 hoisted before block 0
    let a2_hoisted := radix2AosStep intOps a1 2 3 w0
    a2_hoisted ≠ a2_unhoisted := by
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive & Boundary Witnesses (`by decide`)
    ============================================================================ -/

/-- Witness 1: 4-point radix-2 stage (`n = 4, step = 4, half = 2, numBlocks = 1`) —
    guarded pass accepts and matches sequential boxed AoS bit-for-bit. -/
theorem witness_radix2_4pt_stage :
    let cfg : Radix2PassConfig := ⟨4, 4, 2, 1, 2, 0, 1, 2⟩
    let a : AoS Int := [⟨1, 2⟩, ⟨3, -1⟩, ⟨0, 4⟩, ⟨-2, 5⟩]
    let tw : Nat → Complex Int := fun j => if j = 0 then ⟨1, 0⟩ else ⟨0, -1⟩
    checkRadix2Guard cfg = true ∧
    runGuardedRadix2Pass intOps cfg tw a = radix2StageAos intOps tw 4 2 1 2 a := by
  decide

/-- Witness 2: 8-point radix-2 stage with 2 outer blocks (`n = 8, step = 4, half = 2, numBlocks = 2`) —
    verifies both inner-loop and outer-block disjoint hoisting simultaneously. -/
theorem witness_radix2_8pt_two_blocks :
    let cfg : Radix2PassConfig := ⟨8, 4, 2, 2, 2, 0, 1, 2⟩
    let a : AoS Int := [⟨1, 0⟩, ⟨2, 1⟩, ⟨3, -1⟩, ⟨4, 2⟩, ⟨-1, 3⟩, ⟨0, -2⟩, ⟨5, 1⟩, ⟨-3, 4⟩]
    let tw : Nat → Complex Int := fun j => if j = 0 then ⟨1, 0⟩ else ⟨0, -1⟩
    checkRadix2Guard cfg = true ∧
    runGuardedRadix2Pass intOps cfg tw a = radix2StageAos intOps tw 4 2 2 2 a := by
  decide

/-- Witness 3: 8-point radix-4 stage (`n = 8, base = 0, q = 2, count = 2`, both forward and inverse) —
    guarded radix-4 pass accepts and matches sequential boxed AoS bit-for-bit. -/
theorem witness_radix4_8pt_fwd_and_inv :
    let cfg : Radix4PassConfig := ⟨8, 0, 2, 2, 0, 1, 2⟩
    let a : AoS Int := [⟨1, 1⟩, ⟨2, -1⟩, ⟨3, 0⟩, ⟨-1, 2⟩, ⟨0, 3⟩, ⟨4, -2⟩, ⟨-2, 1⟩, ⟨1, -3⟩]
    let tw1 : Nat → Complex Int := fun _ => ⟨1, 0⟩
    let tw2 : Nat → Complex Int := fun j => if j = 0 then ⟨1, 0⟩ else ⟨0, -1⟩
    let tw3 : Nat → Complex Int := fun j => if j = 0 then ⟨1, 0⟩ else ⟨-1, 0⟩
    checkRadix4Guard cfg = true ∧
    runGuardedRadix4Pass intOps true cfg tw1 tw2 tw3 a =
      radix4InnerAosSeq intOps true tw1 tw2 tw3 0 2 2 a ∧
    runGuardedRadix4Pass intOps false cfg tw1 tw2 tw3 a =
      radix4InnerAosSeq intOps false tw1 tw2 tw3 0 2 2 a := by
  decide

/-- Witness 4: Guard rejects every unsafe configuration (zero half, overlapping step,
    aliased re/im buffers, aliased twiddle buffer, and out-of-bounds block). -/
theorem witness_guards_reject_unsafe_configs :
    checkRadix2Guard ⟨8, 4, 0, 2, 0, 0, 1, 2⟩ = false ∧
    checkRadix2Guard ⟨8, 2, 2, 2, 2, 0, 1, 2⟩ = false ∧
    checkRadix2Guard ⟨8, 4, 2, 2, 2, 0, 0, 2⟩ = false ∧
    checkRadix2Guard ⟨8, 4, 2, 2, 2, 0, 1, 1⟩ = false ∧
    checkRadix2Guard ⟨6, 4, 2, 2, 2, 0, 1, 2⟩ = false ∧
    checkRadix4Guard ⟨8, 0, 0, 0, 0, 1, 2⟩ = false ∧
    checkRadix4Guard ⟨8, 0, 2, 3, 0, 1, 2⟩ = false ∧
    checkRadix4Guard ⟨7, 0, 2, 2, 0, 1, 2⟩ = false := by
  decide

/-- Witness 5: Allocation elimination witness — boxed radix-2 butterfly incurs `⟨5, 3⟩`
    and boxed radix-4 incurs `⟨16, 12⟩`, while scalarized butterflies incur `⟨0, 0⟩`. -/
theorem witness_zero_alloc_scalarization :
    (radix2Boxed intOps ⟨3, 4⟩ ⟨1, -2⟩ ⟨0, 1⟩).2.2 = ⟨5, 3⟩ ∧
    (radix2Scalar intOps 3 4 1 (-2) 0 1).2.2.2.2 = ⟨0, 0⟩ ∧
    (radix4Boxed intOps true ⟨1, 0⟩ ⟨2, 1⟩ ⟨3, -1⟩ ⟨4, 2⟩ ⟨1, 0⟩ ⟨0, -1⟩ ⟨-1, 0⟩).2.2.2.2 = ⟨16, 12⟩ ∧
    (radix4Scalar intOps true 1 0 2 1 3 (-1) 4 2 1 0 0 (-1) (-1) 0).2.2.2.2 = ⟨0, 0⟩ := by
  decide

end ZedVerify.FftButterflyScalarizeSound
