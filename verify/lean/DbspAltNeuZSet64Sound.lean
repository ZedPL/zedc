/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (#304):
  DBSP AltNeu Bilinear Equijoin, Incremental H(dS) Stream Distinct,
  and Injective 64-Bit (Int64 × Int64) ZSet Key Pairing

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DbspAltNeuZSet64Sound.lean
  Related commit: 68b1d62 (GitHub Issue #14 fix)

  Complete zero-trust, zero-import formal proofs covering three DBSP soundness
  pillars plus concrete Issue #14 regression witnesses and fail-closed negative
  controls:

    Part 1 — Z-Set Abelian Group, Prefix Integration, and Wave Telescoping
      - `ZSet K := K → Int` with `zZero`, `zAdd`, `zNeg`, `zSub`, `zSingle`
      - Full abelian group laws and finite wave-list summation (`sumList`)
      - Prefix integration `integratePrefix` and general telescoping theorem
        `integratePrefix_telescope`

    Part 2 — Bilinear `AltNeu` Equijoin Identity & Cumulative Telescoping Across `T` Waves
      - Scalar `AltNeu` identity:
          `dA * b_prev + (a_prev + dA) * dB = (a_prev + dA) * (b_prev + dB) - a_prev * b_prev`
      - General `BilinearOp` `AltNeu` wave delta identity and 3-term equivalence
      - Cumulative telescoping across `T` waves:
          `integratePrefix (altNeuStream B dA dB) T = B.op (integratePrefix dA T) (integratePrefix dB T)`
      - Concrete Z-set equijoin `zEquiJoin` bilinear proof, wave identity, and `T`-wave telescoping
      - Finite wave-list `streamJoinAltNeu` length preservation and cumulative sum soundness
      - Concrete 3-wave Issue #14 regression witness

    Part 3 — Incremental `H(dS)` `stream_distinct` Soundness & Wave-Count Preservation
      - Positive-support `zDistinct` idempotence, zero-preservation, and `{0, 1}` range
      - Indexed incremental `H(dS)[t] = distinct(I(dS)[t]) - distinct(I(dS)[t-1])`
        (and prefix-indexed formulation `distinct(I(dS)[t+1]) - distinct(I(dS)[t])`)
      - Telescoping across `T` waves: `integratePrefix (incDistinctH dS) T = zDistinct (integratePrefix dS T)`
      - Delta weight bounds `H(dS)[t] k ∈ {-1, 0, +1}` and positive-support invariance
      - Finite wave-list `streamDistinctH` exact wave-count preservation `len(H(dS)) = len(dS)`
        and cumulative telescoping `sumList (streamDistinctH dS) = zDistinct (sumList dS)`
      - Concrete Issue #14 3-wave regression witnesses

    Part 4 — Full 64-Bit `(Int64 × Int64)` Pair Key Injectivity & Negative Controls
      - `packKV64` and `BoxedKV64` injectivity and round-trip soundness
      - Exact non-collision proofs: `1 ≠ 4294967297`, `10 ≠ 4294967306`, `0 ≠ 4294967296`
        in `Int64` and `Int64 × Int64`
      - `ZSet (Int64 × Int64)` non-merging, cancellation, and zero-crosstalk equijoin proofs
      - Negative Control 1: Legacy 32-bit packing collides on `(1, v)` vs `(4294967297, v)`,
        `(k, 10)` vs `(k, 4294967306)`, and `(0, v)` vs `(4294967296, v)` (not injective)
      - Negative Control 2: Omitting the `dA * dB` cross-term corrupts `AltNeu` telescoping
      - Negative Control 3: Pointwise `distinct(dS)` fails to telescope to `distinct(I(dS))`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DbspAltNeuZSet64Sound.lean
-/

namespace ZedVerify.DbspAltNeuZSet64Sound

/-! ============================================================================
    Part 1: Z-Set Abelian Group, Prefix Integration, and Wave Telescoping
    ============================================================================ -/

/-- A Z-set maps keys `K` to signed integer weights (`+1` insertion, `-1` retraction, `0` absent). -/
abbrev ZSet (K : Type) := K → Int

/-- The empty Z-set (zero weight at every key). -/
def zZero {K : Type} : ZSet K :=
  fun _ => 0

/-- Pointwise addition of Z-sets. -/
def zAdd {K : Type} (a b : ZSet K) : ZSet K :=
  fun k => a k + b k

/-- Pointwise negation of a Z-set. -/
def zNeg {K : Type} (a : ZSet K) : ZSet K :=
  fun k => -a k

/-- Pointwise subtraction of Z-sets. -/
def zSub {K : Type} (a b : ZSet K) : ZSet K :=
  fun k => a k - b k

/-- Singleton Z-set assigning weight `w` to key `k0` and `0` elsewhere. -/
def zSingle {K : Type} [DecidableEq K] (k0 : K) (w : Int) : ZSet K :=
  fun k => if k = k0 then w else 0

theorem zAdd_assoc {K : Type} (a b c : ZSet K) :
    zAdd (zAdd a b) c = zAdd a (zAdd b c) := by
  funext k
  exact Int.add_assoc (a k) (b k) (c k)

theorem zAdd_comm {K : Type} (a b : ZSet K) :
    zAdd a b = zAdd b a := by
  funext k
  exact Int.add_comm (a k) (b k)

theorem zZero_add {K : Type} (a : ZSet K) :
    zAdd zZero a = a := by
  funext k
  exact Int.zero_add (a k)

theorem zAdd_zero {K : Type} (a : ZSet K) :
    zAdd a zZero = a := by
  funext k
  exact Int.add_zero (a k)

theorem zAdd_neg {K : Type} (a : ZSet K) :
    zAdd a (zNeg a) = zZero := by
  funext k
  exact Int.add_right_neg (a k)

theorem zNeg_add {K : Type} (a : ZSet K) :
    zAdd (zNeg a) a = zZero := by
  funext k
  exact Int.add_left_neg (a k)

theorem zSub_eq_add_neg {K : Type} (a b : ZSet K) :
    zSub a b = zAdd a (zNeg b) := by
  funext k
  exact Int.sub_eq_add_neg

theorem zSub_self {K : Type} (a : ZSet K) :
    zSub a a = zZero := by
  funext k
  exact Int.sub_self (a k)

theorem zSub_zero {K : Type} (a : ZSet K) :
    zSub a zZero = a := by
  funext k
  exact Int.sub_zero (a k)

theorem zAdd_sub_cancel {K : Type} (a b : ZSet K) :
    zSub (zAdd a b) b = a := by
  funext k
  dsimp [zSub, zAdd]
  omega

theorem zSub_add_cancel {K : Type} (a b : ZSet K) :
    zAdd (zSub a b) b = a := by
  funext k
  dsimp [zAdd, zSub]
  omega

/-- Prefix integration over the first `T` waves of a delta stream `dS : Nat → ZSet K`:
    `integratePrefix dS 0 = 0`, `integratePrefix dS (T + 1) = integratePrefix dS T + dS T`. -/
def integratePrefix {K : Type} (dS : Nat → ZSet K) : Nat → ZSet K
  | 0 => zZero
  | T + 1 => zAdd (integratePrefix dS T) (dS T)

/-- General telescoping law for prefix sums of adjacent differences `f (t + 1) - f t`. -/
theorem integratePrefix_telescope {K : Type} (f : Nat → ZSet K) (T : Nat) :
    integratePrefix (fun t => zSub (f (t + 1)) (f t)) T = zSub (f T) (f 0) := by
  induction T with
  | zero =>
      dsimp [integratePrefix]
      exact (zSub_self (f 0)).symm
  | succ T ih =>
      dsimp [integratePrefix]
      rw [ih]
      funext k
      dsimp [zAdd, zSub]
      omega

/-- Telescoping law when the cumulative stream starts at `f 0 = zZero`. -/
theorem integratePrefix_telescope_zero {K : Type} (f : Nat → ZSet K) (h0 : f 0 = zZero) (T : Nat) :
    integratePrefix (fun t => zSub (f (t + 1)) (f t)) T = f T := by
  rw [integratePrefix_telescope f T, h0, zSub_zero]

/-- Sum of a finite list of Z-set wave deltas. -/
def sumList {K : Type} : List (ZSet K) → ZSet K
  | [] => zZero
  | x :: xs => zAdd x (sumList xs)

theorem sumList_nil {K : Type} : sumList ([] : List (ZSet K)) = zZero := rfl

theorem sumList_cons {K : Type} (x : ZSet K) (xs : List (ZSet K)) :
    sumList (x :: xs) = zAdd x (sumList xs) := rfl

theorem sumList_append {K : Type} (xs ys : List (ZSet K)) :
    sumList (xs ++ ys) = zAdd (sumList xs) (sumList ys) := by
  induction xs with
  | nil =>
      simp [sumList, zZero_add]
  | cons x xs ih =>
      simp [sumList, ih, zAdd_assoc]

/-! ============================================================================
    Part 2: Bilinear `AltNeu` Equijoin Identity & Cumulative Telescoping Across `T` Waves
    ============================================================================ -/

/-- Exact scalar `AltNeu` bilinear identity:
    `dA * b_prev + (a_prev + dA) * dB = (a_prev + dA) * (b_prev + dB) - a_prev * b_prev`. -/
theorem altneu_int_identity (a_prev b_prev dA dB : Int) :
    dA * b_prev + (a_prev + dA) * dB =
      (a_prev + dA) * (b_prev + dB) - a_prev * b_prev := by
  have h1 : (a_prev + dA) * (b_prev + dB) =
      (a_prev + dA) * b_prev + (a_prev + dA) * dB := Int.mul_add (a_prev + dA) b_prev dB
  have h2 : (a_prev + dA) * b_prev = a_prev * b_prev + dA * b_prev :=
    Int.add_mul a_prev dA b_prev
  rw [h1, h2]
  omega

/-- Symmetric `AltNeu` form (`a_prev * dB + dA * (b_prev + dB)`). -/
theorem altneu_int_identity_sym (a_prev b_prev dA dB : Int) :
    a_prev * dB + dA * (b_prev + dB) =
      (a_prev + dA) * (b_prev + dB) - a_prev * b_prev := by
  have h1 : (a_prev + dA) * (b_prev + dB) =
      a_prev * (b_prev + dB) + dA * (b_prev + dB) := Int.add_mul a_prev dA (b_prev + dB)
  have h2 : a_prev * (b_prev + dB) = a_prev * b_prev + a_prev * dB :=
    Int.mul_add a_prev b_prev dB
  rw [h1, h2]
  omega

/-- Equivalence between `AltNeu` two-term form and expanded three-term product rule. -/
theorem altneu_int_eq_three_term (a_prev b_prev dA dB : Int) :
    dA * b_prev + (a_prev + dA) * dB =
      dA * b_prev + a_prev * dB + dA * dB := by
  have h := Int.add_mul a_prev dA dB
  omega

/-- A bilinear operator on Z-sets distributes over `zAdd` in both arguments. -/
structure BilinearOp (K1 K2 K3 : Type) where
  op : ZSet K1 → ZSet K2 → ZSet K3
  left_add : ∀ a1 a2 b, op (zAdd a1 a2) b = zAdd (op a1 b) (op a2 b)
  right_add : ∀ a b1 b2, op a (zAdd b1 b2) = zAdd (op a b1) (op a b2)

theorem BilinearOp.left_zero {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3) (b : ZSet K2) :
    B.op zZero b = zZero := by
  have h : B.op (zAdd zZero zZero) b = zAdd (B.op zZero b) (B.op zZero b) :=
    B.left_add zZero zZero b
  rw [zZero_add] at h
  funext k
  have hk := congrFun h k
  dsimp [zAdd, zZero] at hk ⊢
  omega

theorem BilinearOp.right_zero {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3) (a : ZSet K1) :
    B.op a zZero = zZero := by
  have h : B.op a (zAdd zZero zZero) = zAdd (B.op a zZero) (B.op a zZero) :=
    B.right_add a zZero zZero
  rw [zZero_add] at h
  funext k
  have hk := congrFun h k
  dsimp [zAdd, zZero] at hk ⊢
  omega

/-- Single-wave `AltNeu` bilinear delta: `dA ⋈ B_prev + (A_prev + dA) ⋈ dB`. -/
def altNeuWaveDelta {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (a_prev : ZSet K1) (b_prev : ZSet K2) (dA : ZSet K1) (dB : ZSet K2) : ZSet K3 :=
  zAdd (B.op dA b_prev) (B.op (zAdd a_prev dA) dB)

/-- General bilinear `AltNeu` identity:
    `dA ⋈ B_prev + (A_prev + dA) ⋈ dB = (A_prev + dA) ⋈ (B_prev + dB) - A_prev ⋈ B_prev`. -/
theorem altNeuWaveDelta_eq_diff {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (a_prev : ZSet K1) (b_prev : ZSet K2) (dA : ZSet K1) (dB : ZSet K2) :
    altNeuWaveDelta B a_prev b_prev dA dB =
      zSub (B.op (zAdd a_prev dA) (zAdd b_prev dB)) (B.op a_prev b_prev) := by
  dsimp [altNeuWaveDelta]
  rw [B.right_add (zAdd a_prev dA) b_prev dB]
  rw [B.left_add a_prev dA b_prev]
  funext k
  dsimp [zAdd, zSub]
  omega

/-- General bilinear `AltNeu` equals the three-term product rule `dA ⋈ B_prev + A_prev ⋈ dB + dA ⋈ dB`. -/
theorem altNeuWaveDelta_eq_three_term {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (a_prev : ZSet K1) (b_prev : ZSet K2) (dA : ZSet K1) (dB : ZSet K2) :
    altNeuWaveDelta B a_prev b_prev dA dB =
      zAdd (zAdd (B.op dA b_prev) (B.op a_prev dB)) (B.op dA dB) := by
  dsimp [altNeuWaveDelta]
  rw [B.left_add a_prev dA dB]
  exact (zAdd_assoc (B.op dA b_prev) (B.op a_prev dB) (B.op dA dB)).symm

/-- Stream of `AltNeu` wave deltas produced from input delta streams `dA`, `dB`. -/
def altNeuStream {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (dA : Nat → ZSet K1) (dB : Nat → ZSet K2) (t : Nat) : ZSet K3 :=
  altNeuWaveDelta B (integratePrefix dA t) (integratePrefix dB t) (dA t) (dB t)

/-- Cumulative telescoping of `AltNeu` across `T` waves:
    integrating `T` waves of `altNeuStream B dA dB` equals the full bilinear product
    of the `T`-wave integrated inputs `B.op (I(dA)[T]) (I(dB)[T])`. -/
theorem altNeuStream_telescope {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (dA : Nat → ZSet K1) (dB : Nat → ZSet K2) (T : Nat) :
    integratePrefix (altNeuStream B dA dB) T =
      B.op (integratePrefix dA T) (integratePrefix dB T) := by
  have hstep : altNeuStream B dA dB =
      fun t => zSub
        (B.op (integratePrefix dA (t + 1)) (integratePrefix dB (t + 1)))
        (B.op (integratePrefix dA t) (integratePrefix dB t)) := by
    funext t
    dsimp [altNeuStream, integratePrefix]
    exact altNeuWaveDelta_eq_diff B (integratePrefix dA t) (integratePrefix dB t) (dA t) (dB t)
  rw [hstep]
  apply integratePrefix_telescope_zero
    (fun t => B.op (integratePrefix dA t) (integratePrefix dB t))
  dsimp [integratePrefix]
  exact B.left_zero zZero

/-- Concrete Z-set equijoin on shared join key `K` with payloads `V1`, `V2`. -/
def zEquiJoin {K V1 V2 : Type} (a : ZSet (K × V1)) (b : ZSet (K × V2)) :
    ZSet (K × V1 × V2) :=
  fun (k, v1, v2) => a (k, v1) * b (k, v2)

/-- `zEquiJoin` is a bilinear operator on Z-sets. -/
def zEquiJoinBilinear (K V1 V2 : Type) : BilinearOp (K × V1) (K × V2) (K × V1 × V2) where
  op := zEquiJoin
  left_add := fun a1 a2 b => by
    funext ⟨k, v1, v2⟩
    dsimp [zEquiJoin, zAdd]
    exact Int.add_mul (a1 (k, v1)) (a2 (k, v1)) (b (k, v2))
  right_add := fun a b1 b2 => by
    funext ⟨k, v1, v2⟩
    dsimp [zEquiJoin, zAdd]
    exact Int.mul_add (a (k, v1)) (b1 (k, v2)) (b2 (k, v2))

/-- Concrete single-wave `AltNeu` equijoin identity. -/
theorem zEquiJoin_altNeu_wave_identity {K V1 V2 : Type}
    (a_prev dA : ZSet (K × V1)) (b_prev dB : ZSet (K × V2)) :
    zAdd (zEquiJoin dA b_prev) (zEquiJoin (zAdd a_prev dA) dB) =
      zSub (zEquiJoin (zAdd a_prev dA) (zAdd b_prev dB)) (zEquiJoin a_prev b_prev) :=
  altNeuWaveDelta_eq_diff (zEquiJoinBilinear K V1 V2) a_prev b_prev dA dB

/-- Concrete cumulative `AltNeu` equijoin telescoping across `T` waves. -/
theorem zEquiJoin_altNeu_telescope {K V1 V2 : Type}
    (dA : Nat → ZSet (K × V1)) (dB : Nat → ZSet (K × V2)) (T : Nat) :
    integratePrefix (altNeuStream (zEquiJoinBilinear K V1 V2) dA dB) T =
      zEquiJoin (integratePrefix dA T) (integratePrefix dB T) :=
  altNeuStream_telescope (zEquiJoinBilinear K V1 V2) dA dB T

/-- Finite wave-list `AltNeu` stream join loop mirroring `s1_zset_stream_join` in `rt_shim.c`:
    maintains running accumulators `accA`, `accB`, computes `nextA = accA + da`,
    emits `da ⋈ accB + nextA ⋈ db`, and advances `accB` to `accB + db`. -/
def streamJoinAltNeuLoop {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accA : ZSet K1) (accB : ZSet K2) :
    List (ZSet K1) → List (ZSet K2) → List (ZSet K3)
  | [], _ => []
  | _, [] => []
  | da :: das, db :: dbs =>
      let nextA := zAdd accA da
      let nextB := zAdd accB db
      let waveDelta := altNeuWaveDelta B accA accB da db
      waveDelta :: streamJoinAltNeuLoop B nextA nextB das dbs

/-- Top-level finite wave-list `AltNeu` stream join starting from empty accumulators. -/
def streamJoinAltNeu {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (wa : List (ZSet K1)) (wb : List (ZSet K2)) : List (ZSet K3) :=
  streamJoinAltNeuLoop B zZero zZero wa wb

theorem streamJoinAltNeuLoop_length {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accA : ZSet K1) (accB : ZSet K2) (wa : List (ZSet K1)) (wb : List (ZSet K2)) :
    (streamJoinAltNeuLoop B accA accB wa wb).length = Nat.min wa.length wb.length := by
  induction wa generalizing accA accB wb with
  | nil =>
      cases wb <;> simp [streamJoinAltNeuLoop]
  | cons da das ih =>
      cases wb with
      | nil => simp [streamJoinAltNeuLoop]
      | cons db dbs =>
          simp [streamJoinAltNeuLoop, ih, Nat.succ_min_succ]

/-- `streamJoinAltNeu` preserves wave count `min(len(wa), len(wb))`. -/
theorem streamJoinAltNeu_length {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (wa : List (ZSet K1)) (wb : List (ZSet K2)) :
    (streamJoinAltNeu B wa wb).length = Nat.min wa.length wb.length :=
  streamJoinAltNeuLoop_length B zZero zZero wa wb

/-- When `wa` and `wb` have equal wave count, `streamJoinAltNeu` preserves that exact wave count. -/
theorem streamJoinAltNeu_length_eq {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (wa : List (ZSet K1)) (wb : List (ZSet K2)) (hlen : wa.length = wb.length) :
    (streamJoinAltNeu B wa wb).length = wa.length := by
  rw [streamJoinAltNeu_length, hlen]
  simp

theorem streamJoinAltNeuLoop_sum {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accA : ZSet K1) (accB : ZSet K2) (wa : List (ZSet K1)) (wb : List (ZSet K2))
    (hlen : wa.length = wb.length) :
    sumList (streamJoinAltNeuLoop B accA accB wa wb) =
      zSub (B.op (zAdd accA (sumList wa)) (zAdd accB (sumList wb))) (B.op accA accB) := by
  induction wa generalizing accA accB wb with
  | nil =>
      cases wb with
      | nil =>
          simp [streamJoinAltNeuLoop, sumList, zAdd_zero, zSub_self]
      | cons _ _ =>
          simp at hlen
  | cons da das ih =>
      cases wb with
      | nil =>
          simp at hlen
      | cons db dbs =>
          have hlen' : das.length = dbs.length := Nat.succ.inj hlen
          dsimp [streamJoinAltNeuLoop, sumList]
          rw [ih (zAdd accA da) (zAdd accB db) dbs hlen']
          rw [altNeuWaveDelta_eq_diff B accA accB da db]
          rw [zAdd_assoc accA da (sumList das), zAdd_assoc accB db (sumList dbs)]
          funext k
          dsimp [zAdd, zSub]
          omega

/-- Finite wave-list telescoping: summing all waves emitted by `streamJoinAltNeu` equals
    the full bilinear product of the summed input waves. -/
theorem streamJoinAltNeu_sum_eq_join_sum {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (wa : List (ZSet K1)) (wb : List (ZSet K2)) (hlen : wa.length = wb.length) :
    sumList (streamJoinAltNeu B wa wb) = B.op (sumList wa) (sumList wb) := by
  dsimp [streamJoinAltNeu]
  rw [streamJoinAltNeuLoop_sum B zZero zZero wa wb hlen]
  rw [zZero_add, zZero_add, B.left_zero zZero, zSub_zero]

/-- Issue #14 concrete 3-wave `AltNeu` equijoin regression witness:
    `wa = [[(1,10,+1)], [(2,20,+1)], [(1,10,-1)]]`
    `wb = [[(1,100,+1)], [(1,200,+1)], [(2,300,+1)]]`
    emits exact wave deltas:
      wave 0: `(1, 10, 100) -> +1`
      wave 1: `(1, 10, 200) -> +1`
      wave 2: `(1, 10, 100) -> -1`, `(1, 10, 200) -> -1`, `(2, 20, 300) -> +1`. -/
theorem issue14_altneu_3wave_exact :
    let wa : List (ZSet (Int × Int)) :=
      [zSingle (1, 10) 1, zSingle (2, 20) 1, zSingle (1, 10) (-1)]
    let wb : List (ZSet (Int × Int)) :=
      [zSingle (1, 100) 1, zSingle (1, 200) 1, zSingle (2, 300) 1]
    let dj := streamJoinAltNeu (zEquiJoinBilinear Int Int Int) wa wb
    dj.length = 3 ∧
      (∀ k, (dj[0]! k) = zSingle (1, 10, 100) 1 k) ∧
      (∀ k, (dj[1]! k) = zSingle (1, 10, 200) 1 k) ∧
      (∀ k, (dj[2]! k) =
        zAdd (zAdd (zSingle (1, 10, 100) (-1)) (zSingle (1, 10, 200) (-1)))
          (zSingle (2, 20, 300) 1) k) ∧
      (∀ k, sumList dj k = zSingle (2, 20, 300) 1 k) := by
  intro wa wb dj
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro ⟨k, v1, v2⟩
    change zAdd (zEquiJoin (zSingle (1, 10) 1) zZero)
      (zEquiJoin (zAdd zZero (zSingle (1, 10) 1)) (zSingle (1, 100) 1)) (k, v1, v2) =
      zSingle (1, 10, 100) 1 (k, v1, v2)
    simp only [zAdd, zEquiJoin, zSingle, zZero]
    by_cases hk : k = 1 <;> by_cases hv1 : v1 = 10 <;> by_cases hv2 : v2 = 100 <;> simp_all
  · intro ⟨k, v1, v2⟩
    change zAdd (zEquiJoin (zSingle (2, 20) 1) (zAdd zZero (zSingle (1, 100) 1)))
      (zEquiJoin (zAdd (zAdd zZero (zSingle (1, 10) 1)) (zSingle (2, 20) 1))
        (zSingle (1, 200) 1)) (k, v1, v2) =
      zSingle (1, 10, 200) 1 (k, v1, v2)
    simp only [zAdd, zEquiJoin, zSingle, zZero]
    by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;>
      by_cases hv1a : v1 = 10 <;> by_cases hv1b : v1 = 20 <;>
      by_cases hv2a : v2 = 100 <;> by_cases hv2b : v2 = 200 <;> simp_all
  · intro ⟨k, v1, v2⟩
    change zAdd (zEquiJoin (zSingle (1, 10) (-1))
        (zAdd (zAdd zZero (zSingle (1, 100) 1)) (zSingle (1, 200) 1)))
      (zEquiJoin (zAdd (zAdd (zAdd zZero (zSingle (1, 10) 1)) (zSingle (2, 20) 1))
        (zSingle (1, 10) (-1))) (zSingle (2, 300) 1)) (k, v1, v2) =
      zAdd (zAdd (zSingle (1, 10, 100) (-1)) (zSingle (1, 10, 200) (-1)))
        (zSingle (2, 20, 300) 1) (k, v1, v2)
    simp only [zAdd, zEquiJoin, zSingle, zZero]
    by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;>
      by_cases hv1a : v1 = 10 <;> by_cases hv1b : v1 = 20 <;>
      by_cases hv2a : v2 = 100 <;> by_cases hv2b : v2 = 200 <;>
      by_cases hv2c : v2 = 300 <;> simp_all
  · intro ⟨k, v1, v2⟩
    have hsum := streamJoinAltNeu_sum_eq_join_sum (zEquiJoinBilinear Int Int Int) wa wb rfl
    have hk := congrFun hsum (k, v1, v2)
    rw [hk]
    simp only [wa, wb, sumList, zEquiJoinBilinear, zEquiJoin, zSingle, zAdd, zZero]
    by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;>
      by_cases hv1a : v1 = 10 <;> by_cases hv1b : v1 = 20 <;>
      by_cases hv2a : v2 = 100 <;> by_cases hv2b : v2 = 200 <;>
      by_cases hv2c : v2 = 300 <;> simp_all

/-! ============================================================================
    Part 3: Incremental `H(dS)` `stream_distinct` Soundness & Wave-Count Preservation
    ============================================================================ -/

/-- Scalar positive-support indicator `distinct(w) = 1` if `w > 0`, else `0`. -/
def zDistinctWeight (w : Int) : Int :=
  if w > 0 then 1 else 0

/-- Z-set positive-support `distinct` operator (`s1_zset_distinct` in `rt_shim.c`). -/
def zDistinct {K : Type} (z : ZSet K) : ZSet K :=
  fun k => zDistinctWeight (z k)

theorem zDistinct_zero {K : Type} :
    zDistinct (zZero : ZSet K) = zZero := by
  funext k
  rfl

theorem zDistinct_range {K : Type} (z : ZSet K) (k : K) :
    zDistinct z k = 0 ∨ zDistinct z k = 1 := by
  dsimp [zDistinct, zDistinctWeight]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem zDistinct_nonneg {K : Type} (z : ZSet K) (k : K) :
    0 ≤ zDistinct z k := by
  rcases zDistinct_range z k with h | h <;> rw [h] <;> omega

theorem zDistinct_le_one {K : Type} (z : ZSet K) (k : K) :
    zDistinct z k ≤ 1 := by
  rcases zDistinct_range z k with h | h <;> rw [h] <;> omega

theorem zDistinct_idempotent {K : Type} (z : ZSet K) :
    zDistinct (zDistinct z) = zDistinct z := by
  funext k
  dsimp [zDistinct, zDistinctWeight]
  split
  · decide
  · decide

/-- 0-based inclusive cumulative integration `I(dS)[t]` (`t = 0` is `dS 0`,
    `t + 1` is `I(dS)[t] + dS (t + 1)`). -/
def integrateAt {K : Type} (dS : Nat → ZSet K) : Nat → ZSet K
  | 0 => dS 0
  | t + 1 => zAdd (integrateAt dS t) (dS (t + 1))

/-- Previous cumulative state `I(dS)[t - 1]` with `0` at `t = 0`. -/
def integratePrev {K : Type} (dS : Nat → ZSet K) : Nat → ZSet K
  | 0 => zZero
  | t + 1 => integrateAt dS t

theorem integrateAt_eq_integratePrefix_succ {K : Type} (dS : Nat → ZSet K) (t : Nat) :
    integrateAt dS t = integratePrefix dS (t + 1) := by
  induction t with
  | zero =>
      dsimp [integrateAt, integratePrefix]
      exact (zZero_add (dS 0)).symm
  | succ t ih =>
      show zAdd (integrateAt dS t) (dS (t + 1)) = zAdd (integratePrefix dS (t + 1)) (dS (t + 1))
      rw [ih]

theorem integratePrev_eq_integratePrefix {K : Type} (dS : Nat → ZSet K) (t : Nat) :
    integratePrev dS t = integratePrefix dS t := by
  cases t with
  | zero => rfl
  | succ t =>
      dsimp [integratePrev]
      exact integrateAt_eq_integratePrefix_succ dS t

/-- Incremental DBSP `H(dS)` operator:
    `H(dS)[t] = distinct(I(dS)[t]) - distinct(I(dS)[t - 1])` (with `I(dS)[-1] = 0`). -/
def incDistinctH {K : Type} (dS : Nat → ZSet K) (t : Nat) : ZSet K :=
  zSub (zDistinct (integrateAt dS t)) (zDistinct (integratePrev dS t))

/-- Equivalent `integratePrefix` characterization of `H(dS)`. -/
theorem incDistinctH_eq_prefix_diff {K : Type} (dS : Nat → ZSet K) (t : Nat) :
    incDistinctH dS t =
      zSub (zDistinct (integratePrefix dS (t + 1))) (zDistinct (integratePrefix dS t)) := by
  dsimp [incDistinctH]
  rw [integrateAt_eq_integratePrefix_succ, integratePrev_eq_integratePrefix]

/-- Telescoping of `H(dS)` across `T` waves:
    `I(H(dS))[T] = distinct(I(dS)[T])`. -/
theorem incDistinctH_telescope {K : Type} (dS : Nat → ZSet K) (T : Nat) :
    integratePrefix (incDistinctH dS) T = zDistinct (integratePrefix dS T) := by
  have hfn : incDistinctH dS =
      fun t => zSub (zDistinct (integratePrefix dS (t + 1))) (zDistinct (integratePrefix dS t)) := by
    funext t
    exact incDistinctH_eq_prefix_diff dS t
  rw [hfn]
  apply integratePrefix_telescope_zero (fun t => zDistinct (integratePrefix dS t))
  dsimp [integratePrefix]
  exact zDistinct_zero

/-- 0-based inclusive telescoping form:
    `I_at(H(dS))[T] = distinct(I_at(dS)[T])`. -/
theorem incDistinctH_telescope_at {K : Type} (dS : Nat → ZSet K) (T : Nat) :
    integrateAt (incDistinctH dS) T = zDistinct (integrateAt dS T) := by
  rw [integrateAt_eq_integratePrefix_succ, integrateAt_eq_integratePrefix_succ]
  exact incDistinctH_telescope dS (T + 1)

/-- Every emitted delta weight of `H(dS)` is bounded in `{-1, 0, +1}`. -/
theorem incDistinctH_weight_bounds {K : Type} (dS : Nat → ZSet K) (t : Nat) (k : K) :
    incDistinctH dS t k = -1 ∨ incDistinctH dS t k = 0 ∨ incDistinctH dS t k = 1 := by
  dsimp [incDistinctH, zSub]
  rcases zDistinct_range (integrateAt dS t) k with h1 | h1 <;>
    rcases zDistinct_range (integratePrev dS t) k with h2 | h2 <;>
    rw [h1, h2] <;> decide

/-- If a key's delta is `0` at wave `t`, then `H(dS)` emits `0` for that key. -/
theorem incDistinctH_zero_delta {K : Type} (dS : Nat → ZSet K) (t : Nat) (k : K)
    (h0 : dS t k = 0) :
    incDistinctH dS t k = 0 := by
  rw [incDistinctH_eq_prefix_diff]
  dsimp [zSub, zDistinct, integratePrefix, zAdd]
  rw [h0, Int.add_zero]
  exact Int.sub_self _

/-- If a key remains strictly positive before and after wave `t`, `H(dS)` emits `0`
    (multiplicity changes within positive support produce no duplicate emission). -/
theorem incDistinctH_pos_to_pos {K : Type} (dS : Nat → ZSet K) (t : Nat) (k : K)
    (hprev : integratePrefix dS t k > 0) (hcur : integratePrefix dS (t + 1) k > 0) :
    incDistinctH dS t k = 0 := by
  rw [incDistinctH_eq_prefix_diff]
  simp [zSub, zDistinct, zDistinctWeight, hcur, hprev]

/-- Finite wave-list `H(dS)` loop mirroring `s1_zset_stream_distinct` in `rt_shim.c`:
    accumulates `acc := acc + d`, computes `cur_dist := distinct(acc)`,
    emits `cur_dist - prev_dist` for EVERY wave (never dropping empty waves),
    and updates `prev_dist := cur_dist`. -/
def streamDistinctHLoop {K : Type} (acc prevDist : ZSet K) :
    List (ZSet K) → List (ZSet K)
  | [] => []
  | d :: ds =>
      let nextAcc := zAdd acc d
      let curDist := zDistinct nextAcc
      let delta := zSub curDist prevDist
      delta :: streamDistinctHLoop nextAcc curDist ds

/-- Top-level finite wave-list incremental `H(dS)` (`stream_distinct`). -/
def streamDistinctH {K : Type} (dS : List (ZSet K)) : List (ZSet K) :=
  streamDistinctHLoop zZero zZero dS

theorem streamDistinctHLoop_length {K : Type} (acc prevDist : ZSet K) (dS : List (ZSet K)) :
    (streamDistinctHLoop acc prevDist dS).length = dS.length := by
  induction dS generalizing acc prevDist with
  | nil => rfl
  | cons d ds ih =>
      simp [streamDistinctHLoop, ih]

/-- `stream_distinct` preserves exact wave count: `len(H(dS)) = len(dS)`. -/
theorem streamDistinctH_length {K : Type} (dS : List (ZSet K)) :
    (streamDistinctH dS).length = dS.length :=
  streamDistinctHLoop_length zZero zZero dS

theorem streamDistinctHLoop_sum {K : Type} (acc prevDist : ZSet K)
    (hprev : prevDist = zDistinct acc) (dS : List (ZSet K)) :
    sumList (streamDistinctHLoop acc prevDist dS) =
      zSub (zDistinct (zAdd acc (sumList dS))) prevDist := by
  induction dS generalizing acc prevDist with
  | nil =>
      simp [streamDistinctHLoop, sumList, zAdd_zero, hprev, zSub_self]
  | cons d ds ih =>
      dsimp [streamDistinctHLoop, sumList]
      rw [ih (zAdd acc d) (zDistinct (zAdd acc d)) rfl]
      rw [zAdd_assoc acc d (sumList ds)]
      funext k
      dsimp [zAdd, zSub]
      omega

/-- Finite wave-list telescoping: summing all waves of `streamDistinctH dS` equals
    `zDistinct (sumList dS)`. -/
theorem streamDistinctH_telescope {K : Type} (dS : List (ZSet K)) :
    sumList (streamDistinctH dS) = zDistinct (sumList dS) := by
  dsimp [streamDistinctH]
  rw [streamDistinctHLoop_sum zZero zZero zDistinct_zero.symm dS]
  rw [zZero_add, zSub_zero]

/-- Issue #14 concrete 3-wave `stream_distinct` witness 1:
    `[+2, -1, -1]` produces `[+1, 0, -1]` with length 3 and total sum `0`. -/
theorem issue14_stream_distinct_witness_1 :
    let s : List (ZSet (Int × Int)) :=
      [zSingle (1, 10) 2, zSingle (1, 10) (-1), zSingle (1, 10) (-1)]
    let dd := streamDistinctH s
    dd.length = 3 ∧
      (∀ k, dd[0]! k = zSingle (1, 10) 1 k) ∧
      (∀ k, dd[1]! k = zZero k) ∧
      (∀ k, dd[2]! k = zSingle (1, 10) (-1) k) ∧
      sumList dd = zZero := by
  intro s dd
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro k
    change zSub (zDistinct (zAdd zZero (zSingle (1, 10) 2))) zZero k = zSingle (1, 10) 1 k
    by_cases h : k = (1, 10) <;>
      simp [zSub, zDistinct, zDistinctWeight, zAdd, zZero, zSingle, h]
  · intro k
    change zSub (zDistinct (zAdd (zAdd zZero (zSingle (1, 10) 2)) (zSingle (1, 10) (-1))))
      (zDistinct (zAdd zZero (zSingle (1, 10) 2))) k = zZero k
    by_cases h : k = (1, 10) <;>
      simp [zSub, zDistinct, zDistinctWeight, zAdd, zZero, zSingle, h]
  · intro k
    change zSub (zDistinct (zAdd (zAdd (zAdd zZero (zSingle (1, 10) 2))
        (zSingle (1, 10) (-1))) (zSingle (1, 10) (-1))))
      (zDistinct (zAdd (zAdd zZero (zSingle (1, 10) 2)) (zSingle (1, 10) (-1)))) k =
      zSingle (1, 10) (-1) k
    by_cases h : k = (1, 10) <;>
      simp [zSub, zDistinct, zDistinctWeight, zAdd, zZero, zSingle, h]
  · rw [streamDistinctH_telescope]
    funext k
    by_cases h : k = (1, 10) <;>
      simp [s, sumList, zDistinct, zDistinctWeight, zSingle, zAdd, zZero, h]

/-- Issue #14 concrete 3-wave `stream_distinct` witness 2:
    `[+1, +1, -2]` produces `[+1, 0, -1]` with length 3 and total sum `0`. -/
theorem issue14_stream_distinct_witness_2 :
    let s : List (ZSet (Int × Int)) :=
      [zSingle (1, 10) 1, zSingle (1, 10) 1, zSingle (1, 10) (-2)]
    let dd := streamDistinctH s
    dd.length = 3 ∧
      (∀ k, dd[0]! k = zSingle (1, 10) 1 k) ∧
      (∀ k, dd[1]! k = zZero k) ∧
      (∀ k, dd[2]! k = zSingle (1, 10) (-1) k) ∧
      sumList dd = zZero := by
  intro s dd
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro k
    change zSub (zDistinct (zAdd zZero (zSingle (1, 10) 1))) zZero k = zSingle (1, 10) 1 k
    by_cases h : k = (1, 10) <;>
      simp [zSub, zDistinct, zDistinctWeight, zAdd, zZero, zSingle, h]
  · intro k
    change zSub (zDistinct (zAdd (zAdd zZero (zSingle (1, 10) 1)) (zSingle (1, 10) 1)))
      (zDistinct (zAdd zZero (zSingle (1, 10) 1))) k = zZero k
    by_cases h : k = (1, 10) <;>
      simp [zSub, zDistinct, zDistinctWeight, zAdd, zZero, zSingle, h]
  · intro k
    change zSub (zDistinct (zAdd (zAdd (zAdd zZero (zSingle (1, 10) 1))
        (zSingle (1, 10) 1)) (zSingle (1, 10) (-2))))
      (zDistinct (zAdd (zAdd zZero (zSingle (1, 10) 1)) (zSingle (1, 10) 1))) k =
      zSingle (1, 10) (-1) k
    by_cases h : k = (1, 10) <;>
      simp [zSub, zDistinct, zDistinctWeight, zAdd, zZero, zSingle, h]
  · rw [streamDistinctH_telescope]
    funext k
    by_cases h : k = (1, 10) <;>
      simp [s, sumList, zDistinct, zDistinctWeight, zSingle, zAdd, zZero, h]

/-! ============================================================================
    Part 4: Full 64-Bit `(Int64 × Int64)` Pair Key Injectivity & Negative Controls
    ============================================================================ -/

/-- Full 64-bit `(k, v)` ZSet key type (`Int64 × Int64`). -/
abbrev ZSet64Key := Int64 × Int64

/-- Full 64-bit pair constructor (`s1_zset_make_kv` with `S1_KIND_BOX(2)` in `rt_shim.c`). -/
def packKV64 (k v : Int64) : ZSet64Key :=
  (k, v)

/-- Full 64-bit pair deconstructor (`s1_zset_unpack_kv` for `kkind = 2`). -/
def unpackKV64 (p : ZSet64Key) : Int64 × Int64 :=
  (p.1, p.2)

/-- Explicit boxed 2-word 64-bit key representation matching `S1_KIND_BOX(2)`. -/
structure BoxedKV64 where
  key : Int64
  val : Int64
  deriving DecidableEq

/-- Full 64-bit pair key `(Int64 × Int64)` is strictly injective: equal pairs have equal
    64-bit keys and equal 64-bit values. -/
theorem packKV64_injective (k1 v1 k2 v2 : Int64) :
    packKV64 k1 v1 = packKV64 k2 v2 → k1 = k2 ∧ v1 = v2 := by
  intro h
  cases h
  exact ⟨rfl, rfl⟩

/-- Contrapositive form: distinct 64-bit keys or values never collide under `packKV64`. -/
theorem packKV64_ne_of_ne (k1 v1 k2 v2 : Int64) (hne : k1 ≠ k2 ∨ v1 ≠ v2) :
    packKV64 k1 v1 ≠ packKV64 k2 v2 := by
  intro heq
  have ⟨hk, hv⟩ := packKV64_injective k1 v1 k2 v2 heq
  rcases hne with h | h
  · exact h hk
  · exact h hv

/-- Exact round-trip soundness of `unpackKV64 ∘ packKV64`. -/
theorem unpackKV64_packKV64 (k v : Int64) :
    unpackKV64 (packKV64 k v) = (k, v) := rfl

/-- Boxed 2-word 64-bit pair representation `BoxedKV64` is strictly injective. -/
theorem boxedKV64_injective (k1 v1 k2 v2 : Int64) :
    BoxedKV64.mk k1 v1 = BoxedKV64.mk k2 v2 → k1 = k2 ∧ v1 = v2 := by
  intro h
  cases h
  exact ⟨rfl, rfl⟩

/-- `1 ≠ 4294967297` (`1 + 2^32`) in `Int64`. -/
theorem int64_one_ne_4294967297 : (1 : Int64) ≠ (4294967297 : Int64) := by
  decide

/-- `10 ≠ 4294967306` (`10 + 2^32`) in `Int64`. -/
theorem int64_10_ne_4294967306 : (10 : Int64) ≠ (4294967306 : Int64) := by
  decide

/-- `0 ≠ 4294967296` (`2^32`) in `Int64`. -/
theorem int64_zero_ne_4294967296 : (0 : Int64) ≠ (4294967296 : Int64) := by
  decide

/-- `(1, v)` and `(4294967297, v)` NEVER collide in `Int64 × Int64` for any `v : Int64`. -/
theorem packKV64_1_ne_4294967297 (v : Int64) :
    packKV64 (1 : Int64) v ≠ packKV64 (4294967297 : Int64) v :=
  packKV64_ne_of_ne 1 v 4294967297 v (Or.inl int64_one_ne_4294967297)

/-- `(k, 10)` and `(k, 4294967306)` NEVER collide in `Int64 × Int64` for any `k : Int64`. -/
theorem packKV64_val_10_ne_4294967306 (k : Int64) :
    packKV64 k (10 : Int64) ≠ packKV64 k (4294967306 : Int64) :=
  packKV64_ne_of_ne k 10 k 4294967306 (Or.inr int64_10_ne_4294967306)

/-- `(0, v)` and `(4294967296, v)` NEVER collide in `Int64 × Int64` for any `v : Int64`. -/
theorem packKV64_zero_ne_4294967296 (v : Int64) :
    packKV64 (0 : Int64) v ≠ packKV64 (4294967296 : Int64) v :=
  packKV64_ne_of_ne 0 v 4294967296 v (Or.inl int64_zero_ne_4294967296)

/-- Inserting `(1, 10, +1)` and `(4294967297, 10, +1)` into `ZSet (Int64 × Int64)` keeps both
    keys separate with weight `1` (never merging to weight `2`), and retracting `(4294967297, 10, -1)`
    leaves `(1, 10)` intact at weight `1` and `(4294967297, 10)` at weight `0`. -/
theorem zset64_wide_keys_no_merge_and_exact_cancel :
    let k1 : Int64 := 1
    let k2 : Int64 := 4294967297
    let v : Int64 := 10
    let zKeys : ZSet ZSet64Key :=
      zAdd (zSingle (packKV64 k1 v) 1) (zSingle (packKV64 k2 v) 1)
    let zCancel : ZSet ZSet64Key :=
      zAdd zKeys (zSingle (packKV64 k2 v) (-1))
    zKeys (packKV64 k1 v) = 1 ∧
      zKeys (packKV64 k2 v) = 1 ∧
      zCancel (packKV64 k1 v) = 1 ∧
      zCancel (packKV64 k2 v) = 0 := by
  decide

/-- Equijoin over `ZSet (Int64 × Int64)` with keys `1` and `4294967297` produces exact
    per-key weights with zero cross-key crosstalk. -/
theorem zset64_equijoin_wide_keys_no_crosstalk :
    let k1 : Int64 := 1
    let k2 : Int64 := 4294967297
    let lhs : ZSet ZSet64Key :=
      zAdd (zSingle (k1, (10 : Int64)) 1) (zSingle (k2, (10 : Int64)) 1)
    let rhs : ZSet ZSet64Key :=
      zAdd (zSingle (k1, (100 : Int64)) 2) (zSingle (k2, (200 : Int64)) 3)
    let joined := zEquiJoin lhs rhs
    joined (k1, 10, 100) = 2 ∧
      joined (k2, 10, 200) = 3 ∧
      joined (k1, 10, 200) = 0 ∧
      joined (k2, 10, 100) = 0 := by
  decide

/-! ============================================================================
    Part 5: Fail-Closed Negative Controls
    ============================================================================ -/

/-- Legacy buggy 32-bit packing that truncates both `k` and `v` to 32 bits before packing
    into a single 64-bit word: `((k & 0xFFFFFFFF) << 32) | (v & 0xFFFFFFFF)`. -/
def legacyPack32 (k v : Int64) : UInt64 :=
  ((k.toUInt64 &&& 0xFFFFFFFF) <<< 32) ||| (v.toUInt64 &&& 0xFFFFFFFF)

/-- Negative Control 1a: Legacy 32-bit packing silently collides `(1, v)` with `(4294967297, v)`
    for EVERY `v : Int64`. -/
theorem neg_ctrl_legacyPack32_collides_1_and_4294967297 (v : Int64) :
    legacyPack32 (1 : Int64) v = legacyPack32 (4294967297 : Int64) v := by
  dsimp [legacyPack32]
  have h : ((1 : Int64).toUInt64 &&& 0xFFFFFFFF) = ((4294967297 : Int64).toUInt64 &&& 0xFFFFFFFF) := by
    decide
  rw [h]

/-- Negative Control 1b: Legacy 32-bit packing silently collides `(k, 10)` with `(k, 4294967306)`
    for EVERY `k : Int64`. -/
theorem neg_ctrl_legacyPack32_collides_val_10_and_4294967306 (k : Int64) :
    legacyPack32 k (10 : Int64) = legacyPack32 k (4294967306 : Int64) := by
  dsimp [legacyPack32]
  have h : ((10 : Int64).toUInt64 &&& 0xFFFFFFFF) = ((4294967306 : Int64).toUInt64 &&& 0xFFFFFFFF) := by
    decide
  rw [h]

/-- Negative Control 1c: Legacy 32-bit packing silently collides `(0, v)` with `(4294967296, v)`
    for EVERY `v : Int64`. -/
theorem neg_ctrl_legacyPack32_collides_0_and_4294967296 (v : Int64) :
    legacyPack32 (0 : Int64) v = legacyPack32 (4294967296 : Int64) v := by
  dsimp [legacyPack32]
  have h : ((0 : Int64).toUInt64 &&& 0xFFFFFFFF) = ((4294967296 : Int64).toUInt64 &&& 0xFFFFFFFF) := by
    decide
  rw [h]

/-- Negative Control 1d: Legacy 32-bit packing is NOT injective on `Int64 × Int64`. -/
theorem neg_ctrl_legacyPack32_not_injective :
    ¬ (∀ k1 v1 k2 v2 : Int64, legacyPack32 k1 v1 = legacyPack32 k2 v2 → k1 = k2 ∧ v1 = v2) := by
  intro hinj
  have hcol := neg_ctrl_legacyPack32_collides_1_and_4294967297 (10 : Int64)
  have ⟨hk, _⟩ := hinj 1 10 4294967297 10 hcol
  exact int64_one_ne_4294967297 hk

/-- Negative Control 2: Omitting the `dA * dB` cross-term (`dA * b_prev + a_prev * dB`)
    violates the exact wave-delta identity on simultaneous insertions (`a_prev = 0, b_prev = 0, dA = 1, dB = 1`). -/
theorem neg_ctrl_missing_cross_term_fails :
    ∃ a_prev b_prev dA dB : Int,
      dA * b_prev + a_prev * dB ≠
        (a_prev + dA) * (b_prev + dB) - a_prev * b_prev := by
  exact ⟨0, 0, 1, 1, by decide⟩

/-- Negative Control 3: Applying `zDistinct` pointwise to each delta wave instead of
    incremental `H(dS)` fails to telescope to `zDistinct (sumList dS)`. -/
theorem neg_ctrl_pointwise_distinct_fails_telescope :
    let dS : List (ZSet Int) := [zSingle 1 1, zSingle 1 1, zSingle 1 (-2)]
    sumList (dS.map zDistinct) ≠ zDistinct (sumList dS) := by
  intro dS h
  have h1 := congrFun h 1
  dsimp [dS, List.map, sumList, zDistinct, zDistinctWeight, zSingle, zAdd, zZero] at h1
  omega

end ZedVerify.DbspAltNeuZSet64Sound
