/-
  Wave 40 — Issues #14/#15/#16 & C42 DBSP Stream Algebra and Static Element-Type
  Dispatch Formal Soundness Proofs (`w40_lean_dbspissue14allemptyzsetstreamsou`).
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DbspIssue14AllEmptyZSetStreamSound.lean
  Models and proves end-to-end soundness of:
  1. Z-Set Abelian Group & Finite Stream Algebra (`I`, `D`, `delay_n`):
     - `ZSet K := K → Int` with `zZero`, `zAdd`, `zNeg`, `zSub`, `zSingle` and full
       abelian group laws.
     - Polymorphic `AbelianGroup` structure instantiated for both `Int` and `ZSet K`.
     - Exact finite-stream operators `streamIntegrate` (`I`, modeling `s1_arr_integrate`),
       `streamDifferentiate` (`D`, modeling `s1_arr_differentiate`), and `streamDelayN`
       (`delay(n)`, modeling `s1_arr_delay_n`).
     - Universal stream calculus identities: `D(I(s)) = s`, `I(D(s)) = s`, exact length
       preservation, additive linearity of `I`, `delay(0) = id`, and all-empty zero-wave
       preservation (`I`, `D`, `delay_n` map `zeroWaveStream n` to `zeroWaveStream n`).
  2. Bilinear `AltNeu` Equijoin with `max(len(a), len(b))` Zero-Padding:
     - `BilinearOp K1 K2 K3` and concrete `zEquiJoinBilinear` equijoin.
     - Single-wave `AltNeu` delta `dA ⋈ B_prev + (A_prev + dA) ⋈ dB` equals
       `(A_prev + dA) ⋈ (B_prev + dB) - A_prev ⋈ B_prev` and the 3-term product rule.
     - `streamJoinAltNeuPad` mirroring `s1_arr_stream_join` in `rt_shim.c` (iterating
       for `max(wa.length, wb.length)` waves with `zZero` padding).
     - Universal `max`-length preservation, cumulative telescoping
       `sumList (streamJoinAltNeuPad B wa wb) = B.op (sumList wa) (sumList wb)` even
       for unequal-length streams, all-empty wave preservation (left-empty, right-empty,
       both-empty), and staggered-wave join soundness.
  3. Incremental `H(dS)` `stream_distinct` Soundness & Zero-Wave Preservation:
     - Positive-support `zDistinct` (`w > 0 → 1`, else `0`) with idempotence and
       `zDistinct zZero = zZero`.
     - `streamDistinctH` mirroring `s1_arr_stream_distinct` in `rt_shim.c`.
     - Exact length preservation `len(H(dS)) = len(dS)`, cumulative telescoping
       `sumList (streamDistinctH dS) = zDistinct (sumList dS)`, prefix-integration
       commutation `I(H(dS)) = map zDistinct (I(dS))`, pointwise delta bounds `∈ {-1, 0, +1}`,
       and all-empty zero-wave preservation `streamDistinctH (emptyZSetStream n) = emptyZSetStream n`.
  4. Issue #15 Event-Time Tumbling Window Cancellation & Watermark Soundness:
     - Executable `tumblingWindow` with bucket bounds `(start, start + size, rows)`,
       window-end watermark lateness cutoff `wEnd ≤ maxTs - lateness`, and empty-bucket
       cancellation.
     - Proves exact window width `wEnd - wStart = size` and strictly non-empty emitted buckets.
  5. C42 Static Element-Type Dispatch (`lower_rt_coll_check.zed`) & Runtime Word
     Representation (`rt_shim.c`):
     - Models `S1Type`, alias expansion `expandAlias`, `isZSetElemTy`, and `lowerStreamMethod`.
     - Models `plainDedup` (`s1_set_union(p, [])`) with membership preservation,
       duplicate-freeness (`NoDupList`), and all-zero collapse (`plainDedup [0, ..., 0] = [0]`),
       plus `plainZip` (`s1_arr_zip`) with `min`-length preservation.
     - Models runtime word arrays where word `0` represents BOTH empty `ZSet` and integer `0`,
       together with `rtIsZSetStream` (`s1_arr_is_zset_stream`).
     - Proves static C42 dispatch keeps every `Stream(ZSet)` (including all-empty waves
       `[zset([]), zset([])]`, `__ZSet`, and type aliases) on DBSP `AltNeu` / `H(dS)`, while
       routing plain `[int]` streams (including `[0, 0, 0]`) to `plainDedup` and `plainZip`.
  6. Executable Finite-Association Reference Evaluator & Full Bisimulation:
     - Decidable `FinZSet` / `FinJoinZSet` operations proved homomorphic to abstract `ZSet`
       denotations (`fzEval_add`, `fzEval_neg`, `fzEval_sub`, `fjEval_equiJoin`,
       `fzStreamJoinAltNeu_sound`, `fzStream_DI_sound`, `fzStream_ID_sound`).
  7. Concrete Positive Regression Witnesses (Issues #14, #15, #16 & C42) and
     5 Adversarial Negative-Control Counterexamples.
  8. Unified Master Soundness Theorem & `#print axioms` verification.
  Standalone zero-trust Lean 4.36 proof (zero external imports, standard core logic only).
  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DbspIssue14AllEmptyZSetStreamSound.lean
-/

namespace ZedVerify.DbspIssue14AllEmptyZSetStreamSound

/-! ============================================================================
    PART 1: Z-SET ABELIAN GROUP & FINITE STREAM ALGEBRA (`I`, `D`, `delay_n`)
    ============================================================================ -/
/-- A Z-set maps keys `K` to signed integer weights (`+1` insert, `-1` retract, `0` absent). -/
abbrev ZSet (K : Type) := K → Int
/-- The empty Z-set (zero weight at every key). -/
def zZero {K : Type} : ZSet K := fun _ => 0
/-- Pointwise addition of Z-sets. -/
def zAdd {K : Type} (a b : ZSet K) : ZSet K := fun k => a k + b k
/-- Pointwise negation of a Z-set. -/
def zNeg {K : Type} (a : ZSet K) : ZSet K := fun k => -a k
/-- Pointwise subtraction of Z-sets. -/
def zSub {K : Type} (a b : ZSet K) : ZSet K := fun k => a k - b k
/-- Singleton Z-set assigning weight `w` to key `k0` and `0` elsewhere. -/
def zSingle {K : Type} [DecidableEq K] (k0 : K) (w : Int) : ZSet K :=
  fun k => if k = k0 then w else 0
theorem zAdd_assoc {K : Type} (a b c : ZSet K) :
    zAdd (zAdd a b) c = zAdd a (zAdd b c) := by
  funext k; exact Int.add_assoc (a k) (b k) (c k)
theorem zAdd_comm {K : Type} (a b : ZSet K) : zAdd a b = zAdd b a := by
  funext k; exact Int.add_comm (a k) (b k)
theorem zZero_add {K : Type} (a : ZSet K) : zAdd zZero a = a := by
  funext k; exact Int.zero_add (a k)
theorem zAdd_zero {K : Type} (a : ZSet K) : zAdd a zZero = a := by
  funext k; exact Int.add_zero (a k)
theorem zAdd_neg {K : Type} (a : ZSet K) : zAdd a (zNeg a) = zZero := by
  funext k; exact Int.add_right_neg (a k)
theorem zNeg_add {K : Type} (a : ZSet K) : zAdd (zNeg a) a = zZero := by
  funext k; exact Int.add_left_neg (a k)
theorem zSub_eq_add_neg {K : Type} (a b : ZSet K) : zSub a b = zAdd a (zNeg b) := by
  funext k; exact Int.sub_eq_add_neg
theorem zSub_self {K : Type} (a : ZSet K) : zSub a a = zZero := by
  funext k; exact Int.sub_self (a k)
theorem zSub_zero {K : Type} (a : ZSet K) : zSub a zZero = a := by
  funext k; exact Int.sub_zero (a k)
theorem zZero_sub {K : Type} (a : ZSet K) : zSub zZero a = zNeg a := by
  funext k; exact Int.zero_sub (a k)
theorem zAdd_sub_cancel {K : Type} (a b : ZSet K) : zSub (zAdd a b) b = a := by
  funext k; dsimp [zSub, zAdd]; omega
theorem zAdd_sub_cancel_left {K : Type} (a b : ZSet K) : zSub (zAdd a b) a = b := by
  funext k; dsimp [zSub, zAdd]; omega
theorem zSub_add_cancel {K : Type} (a b : ZSet K) : zAdd (zSub a b) b = a := by
  funext k; dsimp [zAdd, zSub]; omega
theorem zAdd_sub_left_cancel {K : Type} (a b : ZSet K) : zAdd a (zSub b a) = b := by
  funext k; dsimp [zAdd, zSub]; omega
theorem zNeg_zero {K : Type} : zNeg (zZero : ZSet K) = zZero := by
  funext k; rfl
theorem zNeg_neg {K : Type} (a : ZSet K) : zNeg (zNeg a) = a := by
  funext k; dsimp [zNeg]; omega
/-- Lightweight abelian group interface shared by `Int` streams and `ZSet K` streams. -/
structure AbelianGroup (A : Type) where
  zero       : A
  add        : A → A → A
  neg        : A → A
  sub        : A → A → A
  add_assoc  : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm   : ∀ a b, add a b = add b a
  zero_add   : ∀ a, add zero a = a
  add_zero   : ∀ a, add a zero = a
  sub_eq     : ∀ a b, sub a b = add a (neg b)
  add_neg    : ∀ a, add a (neg a) = zero
  add_sub_l  : ∀ a b, sub (add a b) a = b
  add_sub_r  : ∀ a b, add a (sub b a) = b
/-- Abelian group instance on `Int` (matching `s1_arr_integrate`/`s1_arr_differentiate` with `erc = 0`). -/
def intAbelianGroup : AbelianGroup Int where
  zero := 0
  add  := (· + ·)
  neg  := (- ·)
  sub  := (· - ·)
  add_assoc := Int.add_assoc
  add_comm  := Int.add_comm
  zero_add  := Int.zero_add
  add_zero  := Int.add_zero
  sub_eq    := fun _ _ => Int.sub_eq_add_neg
  add_neg   := Int.add_right_neg
  add_sub_l := fun a b => by omega
  add_sub_r := fun a b => by omega
/-- Abelian group instance on `ZSet K` (matching `s1_arr_integrate`/`s1_arr_differentiate` with `erc = 1`). -/
def zsetAbelianGroup (K : Type) : AbelianGroup (ZSet K) where
  zero := zZero
  add  := zAdd
  neg  := zNeg
  sub  := zSub
  add_assoc := zAdd_assoc
  add_comm  := zAdd_comm
  zero_add  := zZero_add
  add_zero  := zAdd_zero
  sub_eq    := zSub_eq_add_neg
  add_neg   := zAdd_neg
  add_sub_l := zAdd_sub_cancel_left
  add_sub_r := zAdd_sub_left_cancel
/-- Sum of a finite wave-list of Z-sets. -/
def sumList {K : Type} : List (ZSet K) → ZSet K
  | []      => zZero
  | x :: xs => zAdd x (sumList xs)
theorem sumList_append {K : Type} (xs ys : List (ZSet K)) :
    sumList (xs ++ ys) = zAdd (sumList xs) (sumList ys) := by
  induction xs with
  | nil => simp [sumList, zZero_add]
  | cons x xs ih => simp only [List.cons_append, sumList, ih, zAdd_assoc]
theorem sumList_replicate_zero {K : Type} (n : Nat) :
    sumList (List.replicate n (zZero : ZSet K)) = zZero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, sumList, ih, zZero_add]
theorem replicate_append_eq {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]
/-- All-zero / all-empty wave stream of length `n`. -/
def zeroWaveStream {A : Type} (G : AbelianGroup A) (n : Nat) : List A :=
  List.replicate n G.zero
/-- All-empty `Stream(ZSet K)` of length `n` (representing `[zset([]), ..., zset([])]`). -/
def emptyZSetStream {K : Type} (n : Nat) : List (ZSet K) :=
  List.replicate n zZero
/-- Pointwise stream addition for equal-length streams over an abelian group. -/
def streamAdd {A : Type} (G : AbelianGroup A) : List A → List A → List A
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => G.add x y :: streamAdd G xs ys
/-- Loop helper for finite-stream integration `I` starting from accumulator `acc`. -/
def streamIntegrateLoop {A : Type} (G : AbelianGroup A) (acc : A) : List A → List A
  | []      => []
  | x :: xs =>
      let next := G.add acc x
      next :: streamIntegrateLoop G next xs
/-- Finite-stream integration `I(s)` mirroring `s1_arr_integrate` in `rt_shim.c`. -/
def streamIntegrate {A : Type} (G : AbelianGroup A) (s : List A) : List A :=
  streamIntegrateLoop G G.zero s
/-- Loop helper for finite-stream differentiation `D` starting from previous value `prev`. -/
def streamDifferentiateLoop {A : Type} (G : AbelianGroup A) (prev : A) : List A → List A
  | []      => []
  | x :: xs =>
      let d := G.sub x prev
      d :: streamDifferentiateLoop G x xs
/-- Finite-stream differentiation `D(s)` mirroring `s1_arr_differentiate` in `rt_shim.c`. -/
def streamDifferentiate {A : Type} (G : AbelianGroup A) (s : List A) : List A :=
  streamDifferentiateLoop G G.zero s
/-- Finite-stream multi-step delay `delay(steps)` mirroring `s1_arr_delay_n` in `rt_shim.c`. -/
def streamDelayN {A : Type} (G : AbelianGroup A) (steps : Nat) (s : List A) : List A :=
  let pad := min steps s.length
  List.replicate pad G.zero ++ s.take (s.length - pad)
theorem streamIntegrateLoop_length {A : Type} (G : AbelianGroup A) (acc : A) (s : List A) :
    (streamIntegrateLoop G acc s).length = s.length := by
  induction s generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [streamIntegrateLoop, List.length_cons, ih]
theorem streamIntegrate_length {A : Type} (G : AbelianGroup A) (s : List A) :
    (streamIntegrate G s).length = s.length :=
  streamIntegrateLoop_length G G.zero s
theorem streamDifferentiateLoop_length {A : Type} (G : AbelianGroup A) (prev : A) (s : List A) :
    (streamDifferentiateLoop G prev s).length = s.length := by
  induction s generalizing prev with
  | nil => rfl
  | cons x xs ih => simp only [streamDifferentiateLoop, List.length_cons, ih]
theorem streamDifferentiate_length {A : Type} (G : AbelianGroup A) (s : List A) :
    (streamDifferentiate G s).length = s.length :=
  streamDifferentiateLoop_length G G.zero s
theorem streamDelayN_length {A : Type} (G : AbelianGroup A) (steps : Nat) (s : List A) :
    (streamDelayN G steps s).length = s.length := by
  dsimp [streamDelayN]
  rw [List.length_append, List.length_replicate, List.length_take]
  omega
theorem streamDelayN_zero_steps {A : Type} (G : AbelianGroup A) (s : List A) :
    streamDelayN G 0 s = s := by
  dsimp [streamDelayN]
  simp
theorem streamDelayN_ge_length {A : Type} (G : AbelianGroup A) (steps : Nat) (s : List A)
    (h : s.length ≤ steps) :
    streamDelayN G steps s = zeroWaveStream G s.length := by
  dsimp [streamDelayN, zeroWaveStream]
  have hmin : min steps s.length = s.length := by omega
  have hsub : s.length - s.length = 0 := by omega
  rw [hmin, hsub, List.take_zero, List.append_nil]
theorem streamDifferentiateLoop_streamIntegrateLoop {A : Type} (G : AbelianGroup A)
    (acc : A) (s : List A) :
    streamDifferentiateLoop G acc (streamIntegrateLoop G acc s) = s := by
  induction s generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      dsimp [streamIntegrateLoop, streamDifferentiateLoop]
      rw [G.add_sub_l, ih (G.add acc x)]
/-- **Fundamental Theorem of DBSP Calculus (1)**: `D(I(s)) = s` universally. -/
theorem streamDifferentiate_streamIntegrate {A : Type} (G : AbelianGroup A) (s : List A) :
    streamDifferentiate G (streamIntegrate G s) = s :=
  streamDifferentiateLoop_streamIntegrateLoop G G.zero s
theorem streamIntegrateLoop_streamDifferentiateLoop {A : Type} (G : AbelianGroup A)
    (prev : A) (s : List A) :
    streamIntegrateLoop G prev (streamDifferentiateLoop G prev s) = s := by
  induction s generalizing prev with
  | nil => rfl
  | cons x xs ih =>
      dsimp [streamDifferentiateLoop, streamIntegrateLoop]
      rw [G.add_sub_r, ih x]
/-- **Fundamental Theorem of DBSP Calculus (2)**: `I(D(s)) = s` universally. -/
theorem streamIntegrate_streamDifferentiate {A : Type} (G : AbelianGroup A) (s : List A) :
    streamIntegrate G (streamDifferentiate G s) = s :=
  streamIntegrateLoop_streamDifferentiateLoop G G.zero s
theorem streamIntegrateLoop_add {A : Type} (G : AbelianGroup A)
    (acc1 acc2 : A) (s1 s2 : List A) :
    streamIntegrateLoop G (G.add acc1 acc2) (streamAdd G s1 s2) =
      streamAdd G (streamIntegrateLoop G acc1 s1) (streamIntegrateLoop G acc2 s2) := by
  induction s1 generalizing acc1 acc2 s2 with
  | nil => simp [streamAdd, streamIntegrateLoop]
  | cons x xs ih =>
      cases s2 with
      | nil => simp [streamAdd, streamIntegrateLoop]
      | cons y ys =>
          dsimp [streamAdd, streamIntegrateLoop]
          have h4 : G.add (G.add acc1 acc2) (G.add x y) = G.add (G.add acc1 x) (G.add acc2 y) := by
            rw [G.add_assoc, ← G.add_assoc acc2 x y, G.add_comm acc2 x,
                G.add_assoc x acc2 y, ← G.add_assoc]
          rw [h4, ih (G.add acc1 x) (G.add acc2 y) ys]
/-- **Linearity of `I`**: `I(s1 + s2) = I(s1) + I(s2)` on any abelian group. -/
theorem streamIntegrate_add {A : Type} (G : AbelianGroup A) (s1 s2 : List A) :
    streamIntegrate G (streamAdd G s1 s2) =
      streamAdd G (streamIntegrate G s1) (streamIntegrate G s2) := by
  have h := streamIntegrateLoop_add G G.zero G.zero s1 s2
  rw [G.zero_add] at h
  exact h
/-- Zero-wave preservation for `I`: integrating an all-empty stream yields the same all-empty stream. -/
theorem streamIntegrate_zeroWave {A : Type} (G : AbelianGroup A) (n : Nat) :
    streamIntegrate G (zeroWaveStream G n) = zeroWaveStream G n := by
  dsimp [streamIntegrate, zeroWaveStream]
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, streamIntegrateLoop, G.add_zero]
      exact congrArg (G.zero :: ·) ih
/-- Zero-wave preservation for `D`: differentiating an all-empty stream yields the same all-empty stream. -/
theorem streamDifferentiate_zeroWave {A : Type} (G : AbelianGroup A) (n : Nat) :
    streamDifferentiate G (zeroWaveStream G n) = zeroWaveStream G n := by
  have h1 := streamDifferentiate_streamIntegrate G (zeroWaveStream G n)
  rw [streamIntegrate_zeroWave] at h1
  exact h1
/-- Zero-wave preservation for `delay(steps)`. -/
theorem streamDelayN_zeroWave {A : Type} (G : AbelianGroup A) (steps n : Nat) :
    streamDelayN G steps (zeroWaveStream G n) = zeroWaveStream G n := by
  dsimp [streamDelayN, zeroWaveStream]
  rw [List.length_replicate, List.take_replicate, replicate_append_eq]
  have hsum : min steps n + min (n - min steps n) n = n := by omega
  rw [hsum]

/-! ============================================================================
    PART 2: BILINEAR `AltNeu` EQUIJOIN WITH `max`-LENGTH ZERO-PADDING
    ============================================================================ -/
/-- A bilinear operator `op : ZSet K1 → ZSet K2 → ZSet K3`. -/
structure BilinearOp (K1 K2 K3 : Type) where
  op         : ZSet K1 → ZSet K2 → ZSet K3
  add_left   : ∀ a1 a2 b, op (zAdd a1 a2) b = zAdd (op a1 b) (op a2 b)
  add_right  : ∀ a b1 b2, op a (zAdd b1 b2) = zAdd (op a b1) (op a b2)
  zero_left  : ∀ b, op zZero b = zZero
  zero_right : ∀ a, op a zZero = zZero
/-- Concrete DBSP equijoin `a ⋈ b` pairing `(k, v1)` with `(k, v2)` by weight multiplication. -/
def zEquiJoin {K V1 V2 : Type} (a : ZSet (K × V1)) (b : ZSet (K × V2)) :
    ZSet (K × (V1 × V2)) :=
  fun ⟨k, v1, v2⟩ => a (k, v1) * b (k, v2)
/-- `zEquiJoin` is a `BilinearOp`. -/
def zEquiJoinBilinear (K V1 V2 : Type) : BilinearOp (K × V1) (K × V2) (K × (V1 × V2)) where
  op := zEquiJoin
  add_left := fun a1 a2 b => by funext ⟨k, v1, v2⟩; exact Int.add_mul (a1 (k, v1)) (a2 (k, v1)) (b (k, v2))
  add_right := fun a b1 b2 => by funext ⟨k, v1, v2⟩; exact Int.mul_add (a (k, v1)) (b1 (k, v2)) (b2 (k, v2))
  zero_left := fun b => by funext ⟨k, v1, v2⟩; exact Int.zero_mul (b (k, v2))
  zero_right := fun a => by funext ⟨k, v1, v2⟩; exact Int.mul_zero (a (k, v1))
/-- Single-wave `AltNeu` delta matching `s1_zset_join_wave_altneu(da, acc_b, next_a, db)` in `rt_shim.c`. -/
def joinWaveAltNeu {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (da : ZSet K1) (bPrev : ZSet K2) (aCur : ZSet K1) (db : ZSet K2) : ZSet K3 :=
  zAdd (B.op da bPrev) (B.op aCur db)
/-- **Exact Bilinear `AltNeu` Single-Wave Identity**:
    `dA ⋈ B_prev + (A_prev + dA) ⋈ dB = (A_prev + dA) ⋈ (B_prev + dB) - A_prev ⋈ B_prev`. -/
theorem joinWaveAltNeu_identity {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (aPrev dA : ZSet K1) (bPrev dB : ZSet K2) :
    joinWaveAltNeu B dA bPrev (zAdd aPrev dA) dB =
      zSub (B.op (zAdd aPrev dA) (zAdd bPrev dB)) (B.op aPrev bPrev) := by
  dsimp [joinWaveAltNeu]
  rw [B.add_right (zAdd aPrev dA) bPrev dB, B.add_left aPrev dA bPrev]
  funext k; dsimp [zAdd, zSub]; omega
/-- `AltNeu` two-term form equals the expanded three-term product rule. -/
theorem joinWaveAltNeu_eq_three_term {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (aPrev dA : ZSet K1) (bPrev dB : ZSet K2) :
    joinWaveAltNeu B dA bPrev (zAdd aPrev dA) dB =
      zAdd (zAdd (B.op dA bPrev) (B.op aPrev dB)) (B.op dA dB) := by
  dsimp [joinWaveAltNeu]
  rw [B.add_left aPrev dA dB, zAdd_assoc]
/-- Right-tail helper (pure structural recursion on `wb`) when left stream is exhausted (`dA = zZero`). -/
def streamJoinAltNeuRightLoop {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accA : ZSet K1) (accB : ZSet K2) : List (ZSet K2) → List (ZSet K3)
  | [] => []
  | db :: dbs =>
      let wave  := joinWaveAltNeu B zZero accB accA db
      let nextB := zAdd accB db
      wave :: streamJoinAltNeuRightLoop B accA nextB dbs
/-- Finite wave-list `AltNeu` stream join loop (pure structural recursion on `wa`) mirroring
    `s1_arr_stream_join` in `rt_shim.c` (lines 12733–12748) with `max`-length zero-padding. -/
def streamJoinAltNeuPadLoop {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accA : ZSet K1) (accB : ZSet K2) : List (ZSet K1) → List (ZSet K2) → List (ZSet K3)
  | [], wb => streamJoinAltNeuRightLoop B accA accB wb
  | da :: das, [] =>
      let nextA := zAdd accA da
      let wave  := joinWaveAltNeu B da accB nextA zZero
      wave :: streamJoinAltNeuPadLoop B nextA accB das []
  | da :: das, db :: dbs =>
      let nextA := zAdd accA da
      let wave  := joinWaveAltNeu B da accB nextA db
      let nextB := zAdd accB db
      wave :: streamJoinAltNeuPadLoop B nextA nextB das dbs
/-- Top-level `max`-padded `AltNeu` stream join starting from empty accumulators. -/
def streamJoinAltNeuPad {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (wa : List (ZSet K1)) (wb : List (ZSet K2)) : List (ZSet K3) :=
  streamJoinAltNeuPadLoop B zZero zZero wa wb
theorem streamJoinAltNeuRightLoop_length {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accA : ZSet K1) (accB : ZSet K2) (wb : List (ZSet K2)) :
    (streamJoinAltNeuRightLoop B accA accB wb).length = wb.length := by
  induction wb generalizing accB with
  | nil => rfl
  | cons db dbs ih => simp only [streamJoinAltNeuRightLoop, List.length_cons, ih]
theorem streamJoinAltNeuPadLoop_length {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accA : ZSet K1) (accB : ZSet K2) (wa : List (ZSet K1)) (wb : List (ZSet K2)) :
    (streamJoinAltNeuPadLoop B accA accB wa wb).length = max wa.length wb.length := by
  induction wa generalizing accA accB wb with
  | nil =>
      simp only [streamJoinAltNeuPadLoop, streamJoinAltNeuRightLoop_length, List.length_nil]
      omega
  | cons da das iha =>
      cases wb with
      | nil =>
          simp only [streamJoinAltNeuPadLoop, List.length_cons, List.length_nil]
          rw [iha (zAdd accA da) accB []]
          simp only [List.length_nil]
          omega
      | cons db dbs =>
          simp only [streamJoinAltNeuPadLoop, List.length_cons]
          rw [iha (zAdd accA da) (zAdd accB db) dbs]
          omega
/-- **`streamJoinAltNeuPad` exact wave-count preservation**:
    `len(wa.stream_join(wb)) = max(len(wa), len(wb))` (matching `rt_shim.c` line 12733). -/
theorem streamJoinAltNeuPad_length {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (wa : List (ZSet K1)) (wb : List (ZSet K2)) :
    (streamJoinAltNeuPad B wa wb).length = max wa.length wb.length :=
  streamJoinAltNeuPadLoop_length B zZero zZero wa wb
theorem streamJoinAltNeuRightLoop_sum {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accA : ZSet K1) (accB : ZSet K2) (wb : List (ZSet K2)) :
    sumList (streamJoinAltNeuRightLoop B accA accB wb) =
      zSub (B.op accA (zAdd accB (sumList wb))) (B.op accA accB) := by
  induction wb generalizing accB with
  | nil => simp [streamJoinAltNeuRightLoop, sumList, zAdd_zero, zSub_self]
  | cons db dbs ih =>
      simp only [streamJoinAltNeuRightLoop, sumList]
      rw [ih (zAdd accB db)]
      have hw := joinWaveAltNeu_identity B accA zZero accB db
      rw [zAdd_zero] at hw
      rw [hw, zAdd_assoc accB db (sumList dbs)]
      funext k; dsimp [zAdd, zSub]; omega
/-- Loop telescoping invariant for `streamJoinAltNeuPadLoop` over arbitrary lengths. -/
theorem streamJoinAltNeuPadLoop_sum {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accA : ZSet K1) (accB : ZSet K2) (wa : List (ZSet K1)) (wb : List (ZSet K2)) :
    sumList (streamJoinAltNeuPadLoop B accA accB wa wb) =
      zSub (B.op (zAdd accA (sumList wa)) (zAdd accB (sumList wb))) (B.op accA accB) := by
  induction wa generalizing accA accB wb with
  | nil =>
      simp only [streamJoinAltNeuPadLoop, sumList, zAdd_zero]
      exact streamJoinAltNeuRightLoop_sum B accA accB wb
  | cons da das iha =>
      cases wb with
      | nil =>
          simp only [streamJoinAltNeuPadLoop, sumList]
          rw [iha (zAdd accA da) accB []]
          have hw := joinWaveAltNeu_identity B accA da accB zZero
          rw [zAdd_zero] at hw
          rw [hw]
          simp only [sumList, zAdd_zero]
          rw [zAdd_assoc accA da (sumList das)]
          funext k; dsimp [zAdd, zSub]; omega
      | cons db dbs =>
          simp only [streamJoinAltNeuPadLoop, sumList]
          rw [iha (zAdd accA da) (zAdd accB db) dbs]
          rw [joinWaveAltNeu_identity B accA da accB db]
          rw [zAdd_assoc accA da (sumList das), zAdd_assoc accB db (sumList dbs)]
          funext k; dsimp [zAdd, zSub]; omega
/-- **Universal `AltNeu` Telescoping Across Arbitrary-Length Wave Streams**:
    `sumList (streamJoinAltNeuPad B wa wb) = B.op (sumList wa) (sumList wb)`. -/
theorem streamJoinAltNeuPad_sum {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (wa : List (ZSet K1)) (wb : List (ZSet K2)) :
    sumList (streamJoinAltNeuPad B wa wb) = B.op (sumList wa) (sumList wb) := by
  dsimp [streamJoinAltNeuPad]
  rw [streamJoinAltNeuPadLoop_sum B zZero zZero wa wb]
  rw [zZero_add, zZero_add, B.zero_left, zSub_zero]
theorem streamJoinAltNeuRightLoop_empty {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accA : ZSet K1) (m : Nat) :
    streamJoinAltNeuRightLoop B accA zZero (emptyZSetStream m) = emptyZSetStream m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [emptyZSetStream, List.replicate_succ, streamJoinAltNeuRightLoop,
        joinWaveAltNeu, B.zero_left, B.zero_right, zAdd_zero]
      exact congrArg (zZero :: ·) ih
theorem streamJoinAltNeuRightLoop_accA_zero {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accB : ZSet K2) (wb : List (ZSet K2)) :
    streamJoinAltNeuRightLoop B zZero accB wb = emptyZSetStream wb.length := by
  induction wb generalizing accB with
  | nil => rfl
  | cons db dbs ih =>
      simp only [streamJoinAltNeuRightLoop, joinWaveAltNeu, B.zero_left, zAdd_zero,
        List.length_cons, emptyZSetStream, List.replicate_succ]
      exact congrArg (zZero :: ·) (ih (zAdd accB db))
/-- **Issue #16 Right-Empty Zero-Wave Preservation**:
    Joining ANY stream `wa` against `emptyZSetStream m` emits `emptyZSetStream (max wa.length m)`. -/
theorem streamJoinAltNeuPad_right_empty {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accA : ZSet K1) (wa : List (ZSet K1)) (m : Nat) :
    streamJoinAltNeuPadLoop B accA zZero wa (emptyZSetStream m) =
      emptyZSetStream (max wa.length m) := by
  induction wa generalizing accA m with
  | nil =>
      simp only [streamJoinAltNeuPadLoop, List.length_nil]
      have hm : max 0 m = m := by omega
      rw [hm]
      exact streamJoinAltNeuRightLoop_empty B accA m
  | cons da das iha =>
      cases m with
      | zero =>
          simp only [emptyZSetStream, List.replicate_zero, streamJoinAltNeuPadLoop,
            joinWaveAltNeu, B.zero_right, zAdd_zero, List.length_cons]
          have hm : max (das.length + 1) 0 = das.length + 1 := by omega
          rw [hm, List.replicate_succ]
          have hrec := iha (zAdd accA da) 0
          have hm2 : max das.length 0 = das.length := by omega
          simp only [emptyZSetStream, List.replicate_zero, hm2] at hrec
          exact congrArg (zZero :: ·) hrec
      | succ m =>
          simp only [emptyZSetStream, List.replicate_succ, streamJoinAltNeuPadLoop,
            joinWaveAltNeu, B.zero_right, zAdd_zero, List.length_cons]
          have hm : max (das.length + 1) (m + 1) = max das.length m + 1 := by omega
          rw [hm, List.replicate_succ]
          have hrec := iha (zAdd accA da) m
          simp only [emptyZSetStream] at hrec
          exact congrArg (zZero :: ·) hrec
/-- **Issue #16 Left-Empty Zero-Wave Preservation**:
    Joining `emptyZSetStream n` against ANY stream `wb` emits `emptyZSetStream (max n wb.length)`. -/
theorem streamJoinAltNeuPad_left_empty {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (accB : ZSet K2) (n : Nat) (wb : List (ZSet K2)) :
    streamJoinAltNeuPadLoop B zZero accB (emptyZSetStream n) wb =
      emptyZSetStream (max n wb.length) := by
  induction n generalizing accB wb with
  | zero =>
      simp only [emptyZSetStream, List.replicate_zero, streamJoinAltNeuPadLoop]
      have hm : max 0 wb.length = wb.length := by omega
      rw [hm]
      exact streamJoinAltNeuRightLoop_accA_zero B accB wb
  | succ n ihn =>
      cases wb with
      | nil =>
          simp only [emptyZSetStream, List.replicate_succ, streamJoinAltNeuPadLoop,
            joinWaveAltNeu, B.zero_left, zAdd_zero, List.length_nil]
          have hm : max (n + 1) 0 = n + 1 := by omega
          rw [hm, List.replicate_succ]
          have hrec := ihn accB []
          have hm2 : max n 0 = n := by omega
          simp only [emptyZSetStream, List.length_nil, hm2] at hrec
          exact congrArg (zZero :: ·) hrec
      | cons db dbs =>
          simp only [emptyZSetStream, List.replicate_succ, streamJoinAltNeuPadLoop,
            joinWaveAltNeu, B.zero_left, zAdd_zero, List.length_cons]
          have hm : max (n + 1) (dbs.length + 1) = max n dbs.length + 1 := by omega
          rw [hm, List.replicate_succ]
          have hrec := ihn (zAdd accB db) dbs
          simp only [emptyZSetStream] at hrec
          exact congrArg (zZero :: ·) hrec
theorem streamJoinAltNeuPad_all_empty_right {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (wa : List (ZSet K1)) (m : Nat) :
    streamJoinAltNeuPad B wa (emptyZSetStream m) = emptyZSetStream (max wa.length m) :=
  streamJoinAltNeuPad_right_empty B zZero wa m
theorem streamJoinAltNeuPad_all_empty_left {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (n : Nat) (wb : List (ZSet K2)) :
    streamJoinAltNeuPad B (emptyZSetStream n) wb = emptyZSetStream (max n wb.length) :=
  streamJoinAltNeuPad_left_empty B zZero n wb
theorem streamJoinAltNeuPad_all_empty_both {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (n m : Nat) :
    streamJoinAltNeuPad B (emptyZSetStream n) (emptyZSetStream m) = emptyZSetStream (max n m) := by
  have h := streamJoinAltNeuPad_all_empty_right B (emptyZSetStream n) m
  rw [emptyZSetStream, List.length_replicate] at h
  exact h
/-- **Issue #16 Staggered-Wave Soundness**:
    `[da0, zZero]` joined with `[zZero, db1]` emits `[zZero, B.op da0 db1]`. -/
theorem streamJoinAltNeuPad_staggered {K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3)
    (da0 : ZSet K1) (db1 : ZSet K2) :
    streamJoinAltNeuPad B [da0, zZero] [zZero, db1] = [zZero, B.op da0 db1] := by
  simp only [streamJoinAltNeuPad, streamJoinAltNeuPadLoop, streamJoinAltNeuRightLoop,
    joinWaveAltNeu, zZero_add, zAdd_zero, B.zero_left, B.zero_right]

/-! ============================================================================
    PART 3: INCREMENTAL `H(dS)` `stream_distinct` SOUNDNESS & ZERO-WAVE PRESERVATION
    ============================================================================ -/
/-- Positive-support indicator on a single integer weight: `1` if `w > 0`, `0` otherwise. -/
def zDistinctWeight (w : Int) : Int := if w > 0 then 1 else 0
/-- Positive-support distinct operator on a `ZSet K`. -/
def zDistinct {K : Type} (z : ZSet K) : ZSet K := fun k => zDistinctWeight (z k)
theorem zDistinct_zero {K : Type} : zDistinct (zZero : ZSet K) = zZero := by
  funext k; rfl
theorem zDistinctWeight_idempotent (w : Int) :
    zDistinctWeight (zDistinctWeight w) = zDistinctWeight w := by
  dsimp [zDistinctWeight]; split <;> simp
theorem zDistinct_idempotent {K : Type} (z : ZSet K) :
    zDistinct (zDistinct z) = zDistinct z := by
  funext k; exact zDistinctWeight_idempotent (z k)
theorem zDistinctWeight_range (w : Int) :
    zDistinctWeight w = 0 ∨ zDistinctWeight w = 1 := by
  dsimp [zDistinctWeight]; split
  · exact Or.inr rfl
  · exact Or.inl rfl
/-- Finite wave-list `H(dS)` loop mirroring `s1_arr_stream_distinct` in `rt_shim.c`. -/
def streamDistinctHLoop {K : Type} (acc : ZSet K) (prevDist : ZSet K) :
    List (ZSet K) → List (ZSet K)
  | [] => []
  | d :: ds =>
      let nextAcc := zAdd acc d
      let curDist := zDistinct nextAcc
      let delta   := zSub curDist prevDist
      delta :: streamDistinctHLoop nextAcc curDist ds
/-- Top-level finite wave-list incremental `H(dS)` (`stream_distinct`). -/
def streamDistinctH {K : Type} (dS : List (ZSet K)) : List (ZSet K) :=
  streamDistinctHLoop zZero zZero dS
theorem streamDistinctHLoop_length {K : Type} (acc prevDist : ZSet K) (dS : List (ZSet K)) :
    (streamDistinctHLoop acc prevDist dS).length = dS.length := by
  induction dS generalizing acc prevDist with
  | nil => rfl
  | cons d ds ih => simp only [streamDistinctHLoop, List.length_cons, ih]
/-- **`stream_distinct` exact wave-count preservation**: `len(H(dS)) = len(dS)`. -/
theorem streamDistinctH_length {K : Type} (dS : List (ZSet K)) :
    (streamDistinctH dS).length = dS.length :=
  streamDistinctHLoop_length zZero zZero dS
theorem streamDistinctHLoop_sum_inv {K : Type} (acc : ZSet K) (dS : List (ZSet K)) :
    sumList (streamDistinctHLoop acc (zDistinct acc) dS) =
      zSub (zDistinct (zAdd acc (sumList dS))) (zDistinct acc) := by
  induction dS generalizing acc with
  | nil => simp [streamDistinctHLoop, sumList, zAdd_zero, zSub_self]
  | cons d ds ih =>
      dsimp [streamDistinctHLoop, sumList]
      rw [ih (zAdd acc d), zAdd_assoc acc d (sumList ds)]
      funext k; dsimp [zAdd, zSub]; omega
/-- **Universal `H(dS)` Cumulative Telescoping**: `sumList (streamDistinctH dS) = zDistinct (sumList dS)`. -/
theorem streamDistinctH_sum {K : Type} (dS : List (ZSet K)) :
    sumList (streamDistinctH dS) = zDistinct (sumList dS) := by
  have h := streamDistinctHLoop_sum_inv (zZero : ZSet K) dS
  rw [zDistinct_zero, zZero_add, zSub_zero] at h
  exact h
theorem streamIntegrateLoop_streamDistinctHLoop {K : Type} (acc : ZSet K) (dS : List (ZSet K)) :
    streamIntegrateLoop (zsetAbelianGroup K) (zDistinct acc)
        (streamDistinctHLoop acc (zDistinct acc) dS) =
      (streamIntegrateLoop (zsetAbelianGroup K) acc dS).map zDistinct := by
  induction dS generalizing acc with
  | nil => rfl
  | cons d ds ih =>
      dsimp [streamDistinctHLoop, streamIntegrateLoop, zsetAbelianGroup, List.map]
      rw [zAdd_sub_left_cancel (zDistinct acc) (zDistinct (zAdd acc d))]
      exact congrArg (zDistinct (zAdd acc d) :: ·) (ih (zAdd acc d))
/-- **DBSP Incremental Distinct Commutation**: `I(H(dS)) = map zDistinct (I(dS))`. -/
theorem streamIntegrate_streamDistinctH {K : Type} (dS : List (ZSet K)) :
    streamIntegrate (zsetAbelianGroup K) (streamDistinctH dS) =
      (streamIntegrate (zsetAbelianGroup K) dS).map zDistinct := by
  have h := streamIntegrateLoop_streamDistinctHLoop (zZero : ZSet K) dS
  rw [zDistinct_zero] at h
  exact h
/-- **Issue #16 `stream_distinct` All-Empty Zero-Wave Preservation**:
    `streamDistinctH (emptyZSetStream n) = emptyZSetStream n` for EVERY `n : Nat`. -/
theorem streamDistinctH_all_empty {K : Type} (n : Nat) :
    streamDistinctH (emptyZSetStream n : List (ZSet K)) = emptyZSetStream n := by
  dsimp [streamDistinctH, emptyZSetStream]
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, streamDistinctHLoop, zAdd_zero, zDistinct_zero, zSub_self]
      exact congrArg (zZero :: ·) ih
theorem streamDistinctHLoop_weight_bound {K : Type} (acc : ZSet K) (dS : List (ZSet K))
    (w : ZSet K) (hw : w ∈ streamDistinctHLoop acc (zDistinct acc) dS) (k : K) :
    w k = -1 ∨ w k = 0 ∨ w k = 1 := by
  induction dS generalizing acc with
  | nil => simp [streamDistinctHLoop] at hw
  | cons d ds ih =>
      simp only [streamDistinctHLoop, List.mem_cons] at hw
      rcases hw with rfl | htail
      · dsimp [zSub]
        rcases zDistinctWeight_range ((zAdd acc d) k) with h1 | h1 <;>
        rcases zDistinctWeight_range (acc k) with h2 | h2 <;>
        simp [zDistinct, h1, h2]
      · exact ih (zAdd acc d) htail
theorem streamDistinctH_weight_bound {K : Type} (dS : List (ZSet K))
    (w : ZSet K) (hw : w ∈ streamDistinctH dS) (k : K) :
    w k = -1 ∨ w k = 0 ∨ w k = 1 := by
  have h := streamDistinctHLoop_weight_bound (zZero : ZSet K) dS w
  rw [zDistinct_zero] at h
  exact h hw k

/-! ============================================================================
    PART 4: ISSUE #15 EVENT-TIME TUMBLING WINDOW CANCELLATION & WATERMARK
    ============================================================================ -/
/-- An event-time record `(ts, key, val, weight)` matching `Stream((int, int, int, int))`. -/
structure TimedEvent where
  ts     : Int
  key    : Int
  val    : Int
  weight : Int
  deriving DecidableEq, Repr
/-- Floor-aligned tumbling window start for timestamp `ts` and window size `size`. -/
def windowStart (size : Int) (ts : Int) : Int :=
  (ts / size) * size
/-- A tumbling window bucket `(start, end, rows)` matching Issue #15 tuple fields. -/
structure WindowBucket where
  wStart : Int
  wEnd   : Int
  rows   : List ((Int × Int) × Int)
  deriving DecidableEq, Repr
/-- Accumulate a single `(k, v, w)` entry into a canonical association list, dropping zero weights. -/
def assocAddEntry (rows : List ((Int × Int) × Int)) (kv : Int × Int) (w : Int) :
    List ((Int × Int) × Int) :=
  match rows with
  | [] => if w == 0 then [] else [(kv, w)]
  | (kv', w') :: rest =>
      if kv == kv' then
        let nw := w' + w
        if nw == 0 then rest else (kv', nw) :: rest
      else
        (kv', w') :: assocAddEntry rest kv w
/-- Insert an event into the matching bucket list, preserving `wEnd = wStart + size`. -/
def insertBucket (size : Int) (buckets : List WindowBucket) (s : Int)
    (kv : Int × Int) (w : Int) : List WindowBucket :=
  match buckets with
  | [] =>
      let nr := assocAddEntry [] kv w
      if nr.isEmpty then [] else [{ wStart := s, wEnd := s + size, rows := nr }]
  | b :: rest =>
      if b.wStart == s then
        let nr := assocAddEntry b.rows kv w
        if nr.isEmpty then rest else { b with rows := nr } :: rest
      else
        b :: insertBucket size rest s kv w
/-- Event-time tumbling window fold with window-end watermark lateness
    (drops events whose bucket end `wStart + size ≤ maxTs - lateness`). -/
def tumblingWindowLoop (size lateness : Int) (maxTs : Option Int) (buckets : List WindowBucket) :
    List TimedEvent → List WindowBucket
  | [] => buckets
  | e :: es =>
      let s := windowStart size e.ts
      let wEnd := s + size
      let isLate := match maxTs with
        | none => false
        | some wm => decide (wEnd ≤ wm - lateness)
      if isLate then
        tumblingWindowLoop size lateness maxTs buckets es
      else
        let nextWm := match maxTs with
          | none => some e.ts
          | some wm => some (if e.ts > wm then e.ts else wm)
        let nextBuckets := insertBucket size buckets s (e.key, e.val) e.weight
        tumblingWindowLoop size lateness nextWm nextBuckets es
def tumblingWindow (size lateness : Int) (evs : List TimedEvent) : List WindowBucket :=
  tumblingWindowLoop size lateness none [] evs
theorem insertBucket_invariants (size : Int) (buckets : List WindowBucket) (s : Int)
    (kv : Int × Int) (w : Int)
    (hInv : ∀ b ∈ buckets, b.wEnd - b.wStart = size ∧ b.rows ≠ []) :
    ∀ b ∈ insertBucket size buckets s kv w, b.wEnd - b.wStart = size ∧ b.rows ≠ [] := by
  induction buckets with
  | nil =>
      intro b hb
      dsimp [insertBucket] at hb
      split at hb
      · cases hb
      · rename_i hne
        simp only [List.mem_singleton] at hb
        subst hb
        refine ⟨by dsimp; omega, ?_⟩
        intro hemp
        dsimp at hemp
        exact hne (by simp [hemp])
  | cons hd tl ih =>
      intro b hb
      dsimp [insertBucket] at hb
      split at hb
      · split at hb
        · exact hInv b (List.mem_cons_of_mem hd hb)
        · rename_i hne
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hmem
          · have hhd := hInv hd (List.mem_cons_self ..)
            refine ⟨hhd.1, ?_⟩
            intro hemp
            dsimp at hemp
            exact hne (by simp [hemp])
          · exact hInv b (List.mem_cons_of_mem hd hmem)
      · simp only [List.mem_cons] at hb
        rcases hb with rfl | hmem
        · exact hInv b (List.mem_cons_self ..)
        · exact ih (fun x hx => hInv x (List.mem_cons_of_mem hd hx)) b hmem
theorem tumblingWindowLoop_invariants (size lateness : Int) (maxTs : Option Int)
    (buckets : List WindowBucket) (evs : List TimedEvent)
    (hInv : ∀ b ∈ buckets, b.wEnd - b.wStart = size ∧ b.rows ≠ []) :
    ∀ b ∈ tumblingWindowLoop size lateness maxTs buckets evs,
      b.wEnd - b.wStart = size ∧ b.rows ≠ [] := by
  induction evs generalizing maxTs buckets with
  | nil => exact hInv
  | cons e es ih =>
      simp only [tumblingWindowLoop]
      cases maxTs with
      | none =>
          simp only [Bool.false_eq_true, ite_false]
          exact ih _ _ (insertBucket_invariants size buckets (windowStart size e.ts) (e.key, e.val) e.weight hInv)
      | some wm =>
          by_cases hlate : decide (windowStart size e.ts + size ≤ wm - lateness) = true
          · simp only [hlate, ite_true]
            exact ih (some wm) buckets hInv
          · simp only [hlate]
            exact ih _ _ (insertBucket_invariants size buckets (windowStart size e.ts) (e.key, e.val) e.weight hInv)
/-- **Issue #15 Window Span & Non-Empty Bucket Theorem**:
    Every bucket produced by `tumblingWindow size lateness evs` has exact span
    `b.wEnd - b.wStart = size` and strictly non-empty `rows`. -/
theorem tumblingWindow_invariants (size lateness : Int) (evs : List TimedEvent) :
    ∀ b ∈ tumblingWindow size lateness evs, b.wEnd - b.wStart = size ∧ b.rows ≠ [] :=
  tumblingWindowLoop_invariants size lateness none [] evs (fun _ h => nomatch h)

/-! ============================================================================
    PART 5: C42 STATIC ELEMENT-TYPE DISPATCH & RUNTIME WORD REPRESENTATION
    ============================================================================ -/
/-- Stage-1 static types mirroring `S1Type` in `zed/selfhost/stage1_driver/`. -/
inductive S1Type where
  | tInt
  | tBool
  | tStr
  | tAny
  | tStruct (name : String)
  | tAlias  (name : String)
  | tArray  (elem : S1Type)
  | tTuple  (fst snd : S1Type)
  deriving DecidableEq, Repr
/-- Alias environment mapping type alias names to their underlying `S1Type`. -/
abbrev AliasEnv := List (String × S1Type)
def lookupAlias (env : AliasEnv) (name : String) : Option S1Type :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupAlias rest name
/-- Bounded alias expansion mirroring `s1_expand_alias(me.aliases, ety)`. -/
def expandAlias (env : AliasEnv) : Nat → S1Type → S1Type
  | 0, ty => ty
  | fuel + 1, .tAlias name =>
      match lookupAlias env name with
      | some resolved => expandAlias env fuel resolved
      | none => .tAlias name
  | _ + 1, ty => ty
/-- Exact C42 static predicate mirroring `is_zset_elem_ty` (`lower_rt_coll_check.zed` lines 70–75). -/
def isZSetElemTy (env : AliasEnv) (ety : S1Type) : Bool :=
  match expandAlias env 8 ety with
  | .tAny => true
  | .tStruct sn => sn == "ZSet" || sn == "__ZSet"
  | .tAlias an => an == "ZSet"
  | _ => false
/-- Stream methods handled by `lower_arr_stream_method` (`lower_rt_coll_check.zed` lines 78–122). -/
inductive StreamMethod where
  | integrate
  | differentiate
  | delay0
  | delayN
  | streamDistinct
  | streamJoin
  deriving DecidableEq, Repr
/-- Lowered runtime target selected by `lower_arr_stream_method`. -/
inductive LoweredStreamCall where
  | rtIntegrate
  | rtDifferentiate
  | rtDelay0
  | rtDelayN
  | rtStreamDistinct  -- `s1_arr_stream_distinct` (DBSP incremental `H(dS)`)
  | rtSetUnionEmpty   -- `s1_set_union(p, s1_arr_empty())` (plain element dedup)
  | rtStreamJoin      -- `s1_arr_stream_join` (DBSP bilinear `AltNeu`)
  | rtArrZip          -- `s1_arr_zip` (plain pairwise zip)
  deriving DecidableEq, Repr
/-- Extract element type from an optional argument type (`#array(ot) -> ot`, else `#any`). -/
def argArrayElemTy : Option S1Type → S1Type
  | some (.tArray ot) => ot
  | _ => .tAny
/-- Exact C42 static dispatch lowering mirroring `lower_arr_stream_method`
    (`lower_rt_coll_check.zed` lines 78–122). -/
def lowerStreamMethod (env : AliasEnv) (ety : S1Type) (m : StreamMethod)
    (argTy : Option S1Type) : LoweredStreamCall :=
  match m with
  | .integrate => .rtIntegrate
  | .differentiate => .rtDifferentiate
  | .delay0 => .rtDelay0
  | .delayN => .rtDelayN
  | .streamDistinct =>
      if isZSetElemTy env ety then .rtStreamDistinct else .rtSetUnionEmpty
  | .streamJoin =>
      let aEty := argArrayElemTy argTy
      if isZSetElemTy env ety && isZSetElemTy env aEty then
        .rtStreamJoin
      else
        .rtArrZip
/-- Plain-element first-occurrence deduplication (modeling `s1_set_union(p, [])` / `s1_arr_dedup`). -/
def plainDedupLoop {α : Type} [DecidableEq α] (seen : List α) : List α → List α
  | [] => []
  | x :: xs =>
      if x ∈ seen then plainDedupLoop seen xs
      else x :: plainDedupLoop (x :: seen) xs
def plainDedup {α : Type} [DecidableEq α] (xs : List α) : List α :=
  plainDedupLoop [] xs
/-- Pairwise duplicate-free predicate on lists. -/
inductive NoDupList {α : Type} : List α → Prop where
  | nil : NoDupList []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDupList xs → NoDupList (x :: xs)
theorem plainDedupLoop_mem {α : Type} [DecidableEq α] (seen xs : List α) (y : α) :
    y ∈ plainDedupLoop seen xs ↔ y ∈ xs ∧ y ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [plainDedupLoop]
  | cons x xs ih =>
      dsimp [plainDedupLoop]
      split
      · rename_i hxs
        rw [ih seen]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem x h1, h2⟩
        · intro ⟨h1, h2⟩
          simp only [List.mem_cons] at h1
          rcases h1 with rfl | htail
          · exact False.elim (h2 hxs)
          · exact ⟨htail, h2⟩
      · rename_i hnxs
        simp only [List.mem_cons, ih (x :: seen)]
        constructor
        · intro h
          rcases h with rfl | ⟨h1, h2⟩
          · exact ⟨Or.inl rfl, hnxs⟩
          · exact ⟨Or.inr h1, fun hs => h2 (Or.inr hs)⟩
        · intro ⟨h1, h2⟩
          rcases h1 with rfl | htail
          · exact Or.inl rfl
          · by_cases hyx : y = x
            · exact Or.inl hyx
            · exact Or.inr ⟨htail, fun hs => by
                rcases hs with rfl | hseen
                · exact hyx rfl
                · exact h2 hseen⟩
/-- **Plain Deduplication Membership Preservation**: `y ∈ plainDedup xs ↔ y ∈ xs`. -/
theorem plainDedup_mem {α : Type} [DecidableEq α] (xs : List α) (y : α) :
    y ∈ plainDedup xs ↔ y ∈ xs := by
  rw [plainDedup, plainDedupLoop_mem]; simp
theorem plainDedupLoop_nodup {α : Type} [DecidableEq α] (seen xs : List α) :
    NoDupList (plainDedupLoop seen xs) := by
  induction xs generalizing seen with
  | nil => exact NoDupList.nil
  | cons x xs ih =>
      dsimp [plainDedupLoop]
      split
      · exact ih seen
      · refine NoDupList.cons ?_ (ih (x :: seen))
        intro hmem
        have ⟨_, hnot⟩ := (plainDedupLoop_mem (x :: seen) xs x).mp hmem
        exact hnot (List.mem_cons_self ..)
/-- **Plain Deduplication Duplicate-Freeness**: `plainDedup xs` never contains duplicates. -/
theorem plainDedup_nodup {α : Type} [DecidableEq α] (xs : List α) :
    NoDupList (plainDedup xs) :=
  plainDedupLoop_nodup [] xs
/-- Plain-element pairwise zip (modeling `s1_arr_zip`). -/
def plainZip {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a, b) :: plainZip as bs
theorem plainZip_length {α β : Type} (xs : List α) (ys : List β) :
    (plainZip xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [plainZip]
  | cons x xs ih =>
      cases ys with
      | nil => simp [plainZip]
      | cons y ys =>
          simp only [plainZip, List.length_cons, ih]
          omega
theorem plainDedupLoop_all_seen {α : Type} [DecidableEq α] (seen : List α) (x : α)
    (hx : x ∈ seen) (n : Nat) :
    plainDedupLoop seen (List.replicate n x) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, plainDedupLoop, hx, ite_true]
      exact ih
/-- Plain deduplication collapses any non-empty all-zero `[int]` stream `[0, ..., 0]` to `[0]`. -/
theorem plainDedup_all_zeros (n : Nat) :
    plainDedup (List.replicate (n + 1) (0 : Int)) = [0] := by
  dsimp [plainDedup]
  simp only [List.replicate_succ, plainDedupLoop, List.not_mem_nil, ite_false]
  rw [plainDedupLoop_all_seen [0] 0 (List.mem_cons_self ..) n]
/-- Low-level runtime word in `S1Arr` (`rt_shim.c`):
    CRITICAL: `wordZero` represents BOTH an empty `ZSet` (`zset([])`) AND integer `0`! -/
inductive RuntimeWord where
  | wordZero                 -- `0`: empty `ZSet` OR integer `0`
  | wordNonZeroInt (v : Int) -- non-zero scalar integer
  | wordMapNode (id : Nat)   -- non-null heap pointer with `S1_KIND_MAP_NODE` (non-empty `ZSet`)
  | wordOtherHeap (id : Nat) -- non-null heap pointer of non-map kind
  deriving DecidableEq, Repr
/-- Runtime array descriptor mirroring `S1Arr` (`elem_rc` flag + word buffer). -/
structure RuntimeArr where
  elemRc : Bool
  words  : List RuntimeWord
  deriving DecidableEq, Repr
/-- Exact runtime predicate mirroring `s1_arr_is_zset_stream` (`rt_shim.c` lines 12436–12445). -/
def rtIsZSetStream (a : RuntimeArr) : Bool :=
  a.words.all fun w =>
    match w with
    | .wordZero => true
    | .wordMapNode _ => a.elemRc
    | .wordNonZeroInt _ => false
    | .wordOtherHeap _ => false
/-- Legacy pre-Issue-#16 heuristic: required at least one non-null `wordMapNode` element,
    which misclassified all-empty `Stream(ZSet)` (`[zset([]), zset([])]`) as non-ZSet! -/
def legacyIssue16IsZSetStream (a : RuntimeArr) : Bool :=
  rtIsZSetStream a && a.words.any fun w =>
    match w with
    | .wordMapNode _ => true
    | _ => false
def IsValidZSetRuntimeArr (a : RuntimeArr) : Prop :=
  a.elemRc = true ∧
  ∀ w ∈ a.words, w = .wordZero ∨ ∃ id, w = .wordMapNode id
def IsValidIntRuntimeArr (a : RuntimeArr) : Prop :=
  a.elemRc = false ∧
  ∀ w ∈ a.words, w = .wordZero ∨ ∃ v, w = .wordNonZeroInt v
/-- **Runtime ZSet Stream Recognition Theorem**:
    `rtIsZSetStream` returns `true` for EVERY valid encoded `Stream(ZSet)`, including all-empty waves. -/
theorem rtIsZSetStream_valid_zset (a : RuntimeArr) (h : IsValidZSetRuntimeArr a) :
    rtIsZSetStream a = true := by
  rcases h with ⟨hrc, hmem⟩
  dsimp [rtIsZSetStream]
  rw [List.all_eq_true]
  intro w hw
  rcases hmem w hw with rfl | ⟨id, rfl⟩
  · rfl
  · simp [hrc]
def encodeAllEmptyZSetArr (n : Nat) : RuntimeArr :=
  { elemRc := true, words := List.replicate n .wordZero }
theorem encodeAllEmptyZSetArr_valid (n : Nat) :
    IsValidZSetRuntimeArr (encodeAllEmptyZSetArr n) := by
  refine ⟨rfl, ?_⟩
  intro w hw
  exact Or.inl (List.eq_of_mem_replicate hw)
theorem rtIsZSetStream_all_empty_zset (n : Nat) :
    rtIsZSetStream (encodeAllEmptyZSetArr n) = true :=
  rtIsZSetStream_valid_zset (encodeAllEmptyZSetArr n) (encodeAllEmptyZSetArr_valid n)
def encodeAllZeroIntArr (n : Nat) : RuntimeArr :=
  { elemRc := false, words := List.replicate n .wordZero }
theorem encodeAllZeroIntArr_valid (n : Nat) :
    IsValidIntRuntimeArr (encodeAllZeroIntArr n) := by
  refine ⟨rfl, ?_⟩
  intro w hw
  exact Or.inl (List.eq_of_mem_replicate hw)
/-- **C42 Static Dispatch Soundness Theorems**. -/
theorem c42_isZSetElemTy_zset (env : AliasEnv) : isZSetElemTy env (.tStruct "ZSet") = true := rfl
theorem c42_isZSetElemTy_dunder_zset (env : AliasEnv) : isZSetElemTy env (.tStruct "__ZSet") = true := rfl
theorem c42_isZSetElemTy_int (env : AliasEnv) : isZSetElemTy env .tInt = false := rfl
theorem c42_isZSetElemTy_bool (env : AliasEnv) : isZSetElemTy env .tBool = false := rfl
theorem c42_isZSetElemTy_str (env : AliasEnv) : isZSetElemTy env .tStr = false := rfl
theorem c42_zset_stream_distinct_routes_dbsp (env : AliasEnv) (ety : S1Type)
    (hz : isZSetElemTy env ety = true) :
    lowerStreamMethod env ety .streamDistinct none = .rtStreamDistinct := by
  simp [lowerStreamMethod, hz]
theorem c42_zset_stream_join_routes_altneu (env : AliasEnv) (ety1 ety2 : S1Type)
    (hz1 : isZSetElemTy env ety1 = true) (hz2 : isZSetElemTy env ety2 = true) :
    lowerStreamMethod env ety1 .streamJoin (some (.tArray ety2)) = .rtStreamJoin := by
  simp [lowerStreamMethod, argArrayElemTy, hz1, hz2]
theorem c42_int_stream_distinct_routes_dedup (env : AliasEnv) :
    lowerStreamMethod env .tInt .streamDistinct none = .rtSetUnionEmpty := rfl
theorem c42_int_stream_join_routes_zip (env : AliasEnv) (argTy : Option S1Type) :
    lowerStreamMethod env .tInt .streamJoin argTy = .rtArrZip := rfl
theorem c42_right_int_stream_join_routes_zip (env : AliasEnv) (ety : S1Type) :
    lowerStreamMethod env ety .streamJoin (some (.tArray .tInt)) = .rtArrZip := by
  simp [lowerStreamMethod, argArrayElemTy, isZSetElemTy, expandAlias]
theorem c42_alias_zset_routes_dbsp :
    let env : AliasEnv := [("WaveZSet", .tAlias "MyZSet"), ("MyZSet", .tStruct "ZSet")]
    lowerStreamMethod env (.tAlias "WaveZSet") .streamDistinct none = .rtStreamDistinct ∧
    lowerStreamMethod env (.tAlias "WaveZSet") .streamJoin (some (.tArray (.tAlias "WaveZSet"))) = .rtStreamJoin := by
  decide
theorem c42_alias_int_routes_plain :
    let env : AliasEnv := [("MyInt", .tInt)]
    lowerStreamMethod env (.tAlias "MyInt") .streamDistinct none = .rtSetUnionEmpty ∧
    lowerStreamMethod env (.tAlias "MyInt") .streamJoin (some (.tArray (.tAlias "MyInt"))) = .rtArrZip := by
  decide

/-! ============================================================================
    PART 6: EXECUTABLE FINITE-ASSOCIATION REFERENCE EVALUATOR & BISIMULATION
    ============================================================================ -/
/-- Decidable finite-association representation of a `ZSet (Int × Int)`. -/
abbrev FinZSet := List ((Int × Int) × Int)
/-- Decidable finite-association representation of a joined `ZSet (Int × (Int × Int))`. -/
abbrev FinJoinZSet := List ((Int × (Int × Int)) × Int)
def fzWeight (z : FinZSet) (kv : Int × Int) : Int :=
  match z with
  | [] => 0
  | (kv', w) :: rest => (if kv == kv' then w else 0) + fzWeight rest kv
def fzEval (z : FinZSet) : ZSet (Int × Int) := fun kv => fzWeight z kv
def fjWeight (z : FinJoinZSet) (k : Int × (Int × Int)) : Int :=
  match z with
  | [] => 0
  | (k', w) :: rest => (if k == k' then w else 0) + fjWeight rest k
def fjEval (z : FinJoinZSet) : ZSet (Int × (Int × Int)) := fun k => fjWeight z k
/-- Structural `FinZSet` insertion (merges duplicate keys, drops zero weights). -/
def fzInsertRaw (kv : Int × Int) (w : Int) : FinZSet → FinZSet
  | [] => [(kv, w)]
  | (kv', w') :: rest =>
      if kv == kv' then
        let nw := w' + w
        if nw == 0 then rest else (kv', nw) :: rest
      else
        (kv', w') :: fzInsertRaw kv w rest
def fzInsert (z : FinZSet) (kv : Int × Int) (w : Int) : FinZSet :=
  if w == 0 then z else fzInsertRaw kv w z
def fzAdd (a b : FinZSet) : FinZSet :=
  b.foldl (fun acc (kv, w) => fzInsert acc kv w) a
def fzNeg (z : FinZSet) : FinZSet :=
  z.map (fun (kv, w) => (kv, -w))
def fzSub (a b : FinZSet) : FinZSet :=
  fzAdd a (fzNeg b)
def fzNormalize (z : FinZSet) : FinZSet := fzAdd [] z
def fzDistinct (z : FinZSet) : FinZSet :=
  (fzNormalize z).filterMap fun (kv, w) => if w > 0 then some (kv, 1) else none
def fjInsertRaw (k : Int × (Int × Int)) (w : Int) : FinJoinZSet → FinJoinZSet
  | [] => [(k, w)]
  | (k', w') :: rest =>
      if k == k' then
        let nw := w' + w
        if nw == 0 then rest else (k', nw) :: rest
      else
        (k', w') :: fjInsertRaw k w rest
def fjInsert (z : FinJoinZSet) (k : Int × (Int × Int)) (w : Int) : FinJoinZSet :=
  if w == 0 then z else fjInsertRaw k w z
def fjAdd (a b : FinJoinZSet) : FinJoinZSet :=
  b.foldl (fun acc (k, w) => fjInsert acc k w) a
def fzEquiJoin (a b : FinZSet) : FinJoinZSet :=
  a.foldl (fun acc ((ka, va), wa) =>
    b.foldl (fun acc2 ((kb, vb), wb) =>
      if ka == kb then fjInsert acc2 (ka, (va, vb)) (wa * wb) else acc2
    ) acc
  ) []
def fzJoinWaveAltNeu (da bPrev aCur db : FinZSet) : FinJoinZSet :=
  fjAdd (fzEquiJoin da bPrev) (fzEquiJoin aCur db)
/-- Pure structural right-tail loop for executable `AltNeu` join (reduces cleanly in `decide`). -/
def fzStreamJoinRightLoop (accA accB : FinZSet) : List FinZSet → List FinJoinZSet
  | [] => []
  | db :: dbs =>
      let wave  := fzJoinWaveAltNeu [] accB accA db
      let nextB := fzAdd accB db
      wave :: fzStreamJoinRightLoop accA nextB dbs
/-- Pure structural `max`-padded executable `AltNeu` `stream_join` mirroring `s1_arr_stream_join`. -/
def fzStreamJoinAltNeuLoop (accA accB : FinZSet) :
    List FinZSet → List FinZSet → List FinJoinZSet
  | [], wb => fzStreamJoinRightLoop accA accB wb
  | da :: das, [] =>
      let nextA := fzAdd accA da
      let wave  := fzJoinWaveAltNeu da accB nextA []
      wave :: fzStreamJoinAltNeuLoop nextA accB das []
  | da :: das, db :: dbs =>
      let nextA := fzAdd accA da
      let wave  := fzJoinWaveAltNeu da accB nextA db
      let nextB := fzAdd accB db
      wave :: fzStreamJoinAltNeuLoop nextA nextB das dbs
def fzStreamJoinAltNeu (wa wb : List FinZSet) : List FinJoinZSet :=
  fzStreamJoinAltNeuLoop [] [] wa wb
def fzStreamDistinctHLoop (acc prevDist : FinZSet) : List FinZSet → List FinZSet
  | [] => []
  | d :: ds =>
      let nextAcc := fzAdd acc d
      let curDist := fzDistinct nextAcc
      let delta   := fzSub curDist prevDist
      delta :: fzStreamDistinctHLoop nextAcc curDist ds
def fzStreamDistinctH (dS : List FinZSet) : List FinZSet :=
  fzStreamDistinctHLoop [] [] dS
def fzStreamIntegrateLoop (acc : FinZSet) : List FinZSet → List FinZSet
  | [] => []
  | d :: ds =>
      let next := fzAdd acc d
      next :: fzStreamIntegrateLoop next ds
def fzStreamIntegrate (s : List FinZSet) : List FinZSet :=
  fzStreamIntegrateLoop [] s
def fzStreamDifferentiateLoop (prev : FinZSet) : List FinZSet → List FinZSet
  | [] => []
  | x :: xs =>
      let d := fzSub x prev
      d :: fzStreamDifferentiateLoop x xs
def fzStreamDifferentiate (s : List FinZSet) : List FinZSet :=
  fzStreamDifferentiateLoop [] s
theorem fzWeight_insertRaw (z : FinZSet) (kv : Int × Int) (w : Int) (q : Int × Int) :
    fzWeight (fzInsertRaw kv w z) q = fzWeight z q + (if q == kv then w else 0) := by
  induction z with
  | nil => simp [fzInsertRaw, fzWeight]
  | cons hd tl ih =>
      rcases hd with ⟨kv', w'⟩
      simp only [fzInsertRaw, fzWeight]
      cases hkk : (kv == kv')
      · simp only [Bool.false_eq_true, ite_false, fzWeight]
        rw [ih]; omega
      · have heq : kv = kv' := by simpa using hkk
        subst heq
        simp only [ite_true]
        cases hsum : (w' + w == 0)
        · simp only [Bool.false_eq_true, ite_false, fzWeight]
          cases hqk : (q == kv) <;> simp <;> omega
        · have hs0 : w' + w = 0 := by simpa using hsum
          simp only [ite_true]
          cases hqk : (q == kv) <;> simp <;> omega
theorem fzWeight_insert (z : FinZSet) (kv : Int × Int) (w : Int) (q : Int × Int) :
    fzWeight (fzInsert z kv w) q = fzWeight z q + (if q == kv then w else 0) := by
  dsimp [fzInsert]
  cases hw0 : (w == 0)
  · simp only [Bool.false_eq_true, ite_false]
    exact fzWeight_insertRaw z kv w q
  · have hw : w = 0 := by simpa using hw0
    subst hw
    simp
theorem fzWeight_foldl_insert (acc b : FinZSet) (q : Int × Int) :
    fzWeight (b.foldl (fun a (kv, w) => fzInsert a kv w) acc) q =
      fzWeight acc q + fzWeight b q := by
  induction b generalizing acc with
  | nil => simp [fzWeight]
  | cons hd tl ih =>
      rcases hd with ⟨kv, w⟩
      simp only [List.foldl_cons, fzWeight]
      rw [ih (fzInsert acc kv w), fzWeight_insert]
      omega
theorem fzEval_add (a b : FinZSet) :
    fzEval (fzAdd a b) = zAdd (fzEval a) (fzEval b) := by
  funext q; exact fzWeight_foldl_insert a b q
theorem fzEval_neg (z : FinZSet) :
    fzEval (fzNeg z) = zNeg (fzEval z) := by
  funext q
  dsimp [fzEval, fzNeg, zNeg]
  induction z with
  | nil => simp [fzWeight]
  | cons hd tl ih =>
      rcases hd with ⟨kv, w⟩
      simp only [List.map_cons, fzWeight]
      rw [ih]
      cases hq : (q == kv) <;> simp <;> omega
theorem fzEval_sub (a b : FinZSet) :
    fzEval (fzSub a b) = zSub (fzEval a) (fzEval b) := by
  dsimp [fzSub]
  rw [fzEval_add, fzEval_neg, zSub_eq_add_neg]
theorem fjWeight_insertRaw (z : FinJoinZSet) (k : Int × (Int × Int)) (w : Int)
    (q : Int × (Int × Int)) :
    fjWeight (fjInsertRaw k w z) q = fjWeight z q + (if q == k then w else 0) := by
  induction z with
  | nil => simp [fjInsertRaw, fjWeight]
  | cons hd tl ih =>
      rcases hd with ⟨k', w'⟩
      simp only [fjInsertRaw, fjWeight]
      cases hkk : (k == k')
      · simp only [Bool.false_eq_true, ite_false, fjWeight]
        rw [ih]; omega
      · have heq : k = k' := by simpa using hkk
        subst heq
        simp only [ite_true]
        cases hsum : (w' + w == 0)
        · simp only [Bool.false_eq_true, ite_false, fjWeight]
          cases hqk : (q == k) <;> simp <;> omega
        · have hs0 : w' + w = 0 := by simpa using hsum
          simp only [ite_true]
          cases hqk : (q == k) <;> simp <;> omega
theorem fjWeight_insert (z : FinJoinZSet) (k : Int × (Int × Int)) (w : Int)
    (q : Int × (Int × Int)) :
    fjWeight (fjInsert z k w) q = fjWeight z q + (if q == k then w else 0) := by
  dsimp [fjInsert]
  cases hw0 : (w == 0)
  · simp only [Bool.false_eq_true, ite_false]
    exact fjWeight_insertRaw z k w q
  · have hw : w = 0 := by simpa using hw0
    subst hw
    simp
theorem fjWeight_foldl_insert (acc b : FinJoinZSet) (q : Int × (Int × Int)) :
    fjWeight (b.foldl (fun a (k, w) => fjInsert a k w) acc) q =
      fjWeight acc q + fjWeight b q := by
  induction b generalizing acc with
  | nil => simp [fjWeight]
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [List.foldl_cons, fjWeight]
      rw [ih (fjInsert acc k w), fjWeight_insert]
      omega
theorem fjEval_add (a b : FinJoinZSet) :
    fjEval (fjAdd a b) = zAdd (fjEval a) (fjEval b) := by
  funext q; exact fjWeight_foldl_insert a b q
theorem fjWeight_inner_join (acc : FinJoinZSet) (ka va wa : Int) (b : FinZSet)
    (q : Int × (Int × Int)) :
    fjWeight (b.foldl (fun acc2 ((kb, vb), wb) =>
        if ka == kb then fjInsert acc2 (ka, (va, vb)) (wa * wb) else acc2) acc) q =
      fjWeight acc q + (if (q.1, q.2.1) == (ka, va) then wa else 0) * fzWeight b (q.1, q.2.2) := by
  induction b generalizing acc with
  | nil => simp [fzWeight]
  | cons hd tl ih =>
      rcases hd with ⟨⟨kb, vb⟩, wb⟩
      simp only [List.foldl_cons, fzWeight]
      cases hkab : (ka == kb)
      · simp only [Bool.false_eq_true, ite_false]
        rw [ih acc]
        rcases q with ⟨qk, qva, qvb⟩
        dsimp
        cases h1 : ((qk, qva) == (ka, va))
        · simp
        · have heq1 : qk = ka ∧ qva = va := by simpa using h1
          rcases heq1 with ⟨rfl, rfl⟩
          have hneq : ((qk, qvb) == (kb, vb)) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
            intro hqkb _
            subst hqkb
            simp at hkab
          simp [hneq]
      · have heq : ka = kb := by simpa using hkab
        subst heq
        simp only [ite_true]
        rw [ih (fjInsert acc (ka, (va, vb)) (wa * wb)), fjWeight_insert]
        rcases q with ⟨qk, qva, qvb⟩
        dsimp
        cases h1 : ((qk, qva) == (ka, va))
        · have hneq : ((qk, (qva, qvb)) == (ka, (va, vb))) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
            intro hqk hqva _
            subst hqk; subst hqva; simp at h1
          simp [hneq]
        · have heq1 : qk = ka ∧ qva = va := by simpa using h1
          rcases heq1 with ⟨rfl, rfl⟩
          cases h2 : (qvb == vb)
          · have hneq1 : ((qk, (qva, qvb)) == (qk, (qva, vb))) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
              intro _ _ hqv; subst hqv; simp at h2
            have hneq2 : ((qk, qvb) == (qk, vb)) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
              intro _ hqv; subst hqv; simp at h2
            simp [hneq1, hneq2]
          · have heq2 : qvb = vb := by simpa using h2
            subst heq2
            simp only [beq_self_eq_true, ite_true]
            rw [Int.mul_add]
            omega
theorem fjWeight_outer_join (acc : FinJoinZSet) (a b : FinZSet) (q : Int × (Int × Int)) :
    fjWeight (a.foldl (fun acc1 ((ka, va), wa) =>
        b.foldl (fun acc2 ((kb, vb), wb) =>
          if ka == kb then fjInsert acc2 (ka, (va, vb)) (wa * wb) else acc2) acc1) acc) q =
      fjWeight acc q + fzWeight a (q.1, q.2.1) * fzWeight b (q.1, q.2.2) := by
  induction a generalizing acc with
  | nil => simp [fzWeight]
  | cons hd tl ih =>
      rcases hd with ⟨⟨ka, va⟩, wa⟩
      simp only [List.foldl_cons, fzWeight]
      rw [ih, fjWeight_inner_join, Int.add_mul]
      omega
/-- **Homomorphism**: executable `fzEquiJoin` matches abstract `zEquiJoin` at every key. -/
theorem fjEval_equiJoin (a b : FinZSet) :
    fjEval (fzEquiJoin a b) = zEquiJoin (fzEval a) (fzEval b) := by
  funext ⟨k, v1, v2⟩
  dsimp [fjEval, fzEquiJoin, zEquiJoin, fzEval]
  rw [fjWeight_outer_join [] a b (k, (v1, v2))]
  simp [fjWeight]
theorem fjEval_joinWaveAltNeu (da bPrev aCur db : FinZSet) :
    fjEval (fzJoinWaveAltNeu da bPrev aCur db) =
      joinWaveAltNeu (zEquiJoinBilinear Int Int Int)
        (fzEval da) (fzEval bPrev) (fzEval aCur) (fzEval db) := by
  dsimp [fzJoinWaveAltNeu, joinWaveAltNeu, zEquiJoinBilinear]
  rw [fjEval_add, fjEval_equiJoin, fjEval_equiJoin]
theorem fzStreamJoinRightLoop_sound (accA accB : FinZSet) (wb : List FinZSet) :
    (fzStreamJoinRightLoop accA accB wb).map fjEval =
      streamJoinAltNeuRightLoop (zEquiJoinBilinear Int Int Int)
        (fzEval accA) (fzEval accB) (wb.map fzEval) := by
  induction wb generalizing accB with
  | nil => rfl
  | cons db dbs ih =>
      simp only [fzStreamJoinRightLoop, List.map_cons, streamJoinAltNeuRightLoop]
      rw [fjEval_joinWaveAltNeu]
      have h0 : fzEval [] = (zZero : ZSet (Int × Int)) := rfl
      rw [h0]
      have hrec := ih (fzAdd accB db)
      rw [fzEval_add] at hrec
      exact congrArg (_ :: ·) hrec
/-- **Full Wave-by-Wave Bisimulation for `stream_join`**:
    Executable `fzStreamJoinAltNeu wa wb` equals abstract `streamJoinAltNeuPad` wave-by-wave. -/
theorem fzStreamJoinAltNeuLoop_sound (accA accB : FinZSet) (wa wb : List FinZSet) :
    (fzStreamJoinAltNeuLoop accA accB wa wb).map fjEval =
      streamJoinAltNeuPadLoop (zEquiJoinBilinear Int Int Int)
        (fzEval accA) (fzEval accB) (wa.map fzEval) (wb.map fzEval) := by
  induction wa generalizing accA accB wb with
  | nil =>
      simp only [fzStreamJoinAltNeuLoop, List.map_nil, streamJoinAltNeuPadLoop]
      exact fzStreamJoinRightLoop_sound accA accB wb
  | cons da das iha =>
      cases wb with
      | nil =>
          simp only [fzStreamJoinAltNeuLoop, List.map_cons, List.map_nil, streamJoinAltNeuPadLoop]
          rw [fjEval_joinWaveAltNeu, fzEval_add]
          have h0 : fzEval [] = (zZero : ZSet (Int × Int)) := rfl
          rw [h0]
          have hrec := iha (fzAdd accA da) accB []
          rw [fzEval_add] at hrec
          exact congrArg (_ :: ·) hrec
      | cons db dbs =>
          simp only [fzStreamJoinAltNeuLoop, List.map_cons, streamJoinAltNeuPadLoop]
          rw [fjEval_joinWaveAltNeu, fzEval_add]
          have hrec := iha (fzAdd accA da) (fzAdd accB db) dbs
          rw [fzEval_add, fzEval_add] at hrec
          exact congrArg (_ :: ·) hrec
theorem fzStreamJoinAltNeu_sound (wa wb : List FinZSet) :
    (fzStreamJoinAltNeu wa wb).map fjEval =
      streamJoinAltNeuPad (zEquiJoinBilinear Int Int Int) (wa.map fzEval) (wb.map fzEval) :=
  fzStreamJoinAltNeuLoop_sound [] [] wa wb
theorem fzStreamIntegrateLoop_sound (acc : FinZSet) (s : List FinZSet) :
    (fzStreamIntegrateLoop acc s).map fzEval =
      streamIntegrateLoop (zsetAbelianGroup (Int × Int)) (fzEval acc) (s.map fzEval) := by
  induction s generalizing acc with
  | nil => rfl
  | cons d ds ih =>
      simp only [fzStreamIntegrateLoop, List.map_cons, streamIntegrateLoop, zsetAbelianGroup]
      rw [fzEval_add]
      exact congrArg (zAdd (fzEval acc) (fzEval d) :: ·) (by
        have h := ih (fzAdd acc d)
        rw [fzEval_add] at h
        exact h)
theorem fzStreamIntegrate_sound (s : List FinZSet) :
    (fzStreamIntegrate s).map fzEval =
      streamIntegrate (zsetAbelianGroup (Int × Int)) (s.map fzEval) :=
  fzStreamIntegrateLoop_sound [] s
theorem fzStreamDifferentiateLoop_sound (prev : FinZSet) (s : List FinZSet) :
    (fzStreamDifferentiateLoop prev s).map fzEval =
      streamDifferentiateLoop (zsetAbelianGroup (Int × Int)) (fzEval prev) (s.map fzEval) := by
  induction s generalizing prev with
  | nil => rfl
  | cons x xs ih =>
      simp only [fzStreamDifferentiateLoop, List.map_cons, streamDifferentiateLoop, zsetAbelianGroup]
      rw [fzEval_sub]
      exact congrArg (zSub (fzEval x) (fzEval prev) :: ·) (ih x)
theorem fzStreamDifferentiate_sound (s : List FinZSet) :
    (fzStreamDifferentiate s).map fzEval =
      streamDifferentiate (zsetAbelianGroup (Int × Int)) (s.map fzEval) :=
  fzStreamDifferentiateLoop_sound [] s
theorem fzStream_DI_sound (s : List FinZSet) :
    (fzStreamDifferentiate (fzStreamIntegrate s)).map fzEval = s.map fzEval := by
  rw [fzStreamDifferentiate_sound, fzStreamIntegrate_sound]
  exact streamDifferentiate_streamIntegrate (zsetAbelianGroup (Int × Int)) (s.map fzEval)
theorem fzStream_ID_sound (s : List FinZSet) :
    (fzStreamIntegrate (fzStreamDifferentiate s)).map fzEval = s.map fzEval := by
  rw [fzStreamIntegrate_sound, fzStreamDifferentiate_sound]
  exact streamIntegrate_streamDifferentiate (zsetAbelianGroup (Int × Int)) (s.map fzEval)
/-- End-to-end typed stream value combining static element type and executable payload. -/
inductive TypedStreamVal where
  | zsetStream (waves : List FinZSet)
  | intStream  (vals  : List Int)
  deriving DecidableEq, Repr
/-- End-to-end result of C42-dispatched stream execution. -/
inductive DispatchedResult where
  | zsetWaves (waves : List FinZSet)
  | joinWaves (waves : List FinJoinZSet)
  | intVals   (vals  : List Int)
  | intPairs  (pairs : List (Int × Int))
  | dispatchMismatch
  deriving DecidableEq, Repr
def encodeTypedStream : TypedStreamVal → RuntimeArr
  | .zsetStream waves =>
      { elemRc := true
      , words := waves.map fun z => if z.isEmpty then .wordZero else .wordMapNode 1 }
  | .intStream vals =>
      { elemRc := false
      , words := vals.map fun v => if v == 0 then .wordZero else .wordNonZeroInt v }
theorem encodeTypedStream_zset_valid (waves : List FinZSet) :
    IsValidZSetRuntimeArr (encodeTypedStream (.zsetStream waves)) := by
  refine ⟨rfl, ?_⟩
  intro w hw
  simp only [encodeTypedStream, List.mem_map] at hw
  rcases hw with ⟨z, _, rfl⟩
  cases z.isEmpty
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl rfl
theorem encodeTypedStream_int_valid (vals : List Int) :
    IsValidIntRuntimeArr (encodeTypedStream (.intStream vals)) := by
  refine ⟨rfl, ?_⟩
  intro w hw
  simp only [encodeTypedStream, List.mem_map] at hw
  rcases hw with ⟨v, _, rfl⟩
  by_cases hv : (v == 0) = true <;> simp [hv]
def execDispatchedDistinct (env : AliasEnv) (ety : S1Type) (s : TypedStreamVal) :
    DispatchedResult :=
  match lowerStreamMethod env ety .streamDistinct none with
  | .rtStreamDistinct =>
      if rtIsZSetStream (encodeTypedStream s) then
        match s with
        | .zsetStream waves => .zsetWaves (fzStreamDistinctH waves)
        | .intStream vals   => .intVals vals
      else
        match s with
        | .intStream vals   => .intVals (plainDedup vals)
        | .zsetStream waves => .zsetWaves (plainDedup waves)
  | .rtSetUnionEmpty =>
      match s with
      | .intStream vals   => .intVals (plainDedup vals)
      | .zsetStream waves => .zsetWaves (plainDedup waves)
  | _ => .dispatchMismatch
def execDispatchedJoin (env : AliasEnv) (ety1 ety2 : S1Type)
    (s1 s2 : TypedStreamVal) : DispatchedResult :=
  match lowerStreamMethod env ety1 .streamJoin (some (.tArray ety2)) with
  | .rtStreamJoin =>
      if rtIsZSetStream (encodeTypedStream s1) && rtIsZSetStream (encodeTypedStream s2) then
        match s1, s2 with
        | .zsetStream wa, .zsetStream wb => .joinWaves (fzStreamJoinAltNeu wa wb)
        | _, _ => .dispatchMismatch
      else
        match s1, s2 with
        | .intStream a, .intStream b => .intPairs (plainZip a b)
        | _, _ => .dispatchMismatch
  | .rtArrZip =>
      match s1, s2 with
      | .intStream a, .intStream b => .intPairs (plainZip a b)
      | _, _ => .dispatchMismatch
  | _ => .dispatchMismatch
theorem execDispatchedDistinct_zset_sound (env : AliasEnv) (ety : S1Type)
    (hz : isZSetElemTy env ety = true) (waves : List FinZSet) :
    execDispatchedDistinct env ety (.zsetStream waves) =
      .zsetWaves (fzStreamDistinctH waves) := by
  dsimp [execDispatchedDistinct]
  rw [c42_zset_stream_distinct_routes_dbsp env ety hz]
  have hrt := rtIsZSetStream_valid_zset _ (encodeTypedStream_zset_valid waves)
  simp [hrt]
theorem execDispatchedDistinct_int_sound (env : AliasEnv) (vals : List Int) :
    execDispatchedDistinct env .tInt (.intStream vals) = .intVals (plainDedup vals) := rfl
theorem execDispatchedJoin_zset_sound (env : AliasEnv) (ety1 ety2 : S1Type)
    (hz1 : isZSetElemTy env ety1 = true) (hz2 : isZSetElemTy env ety2 = true)
    (wa wb : List FinZSet) :
    execDispatchedJoin env ety1 ety2 (.zsetStream wa) (.zsetStream wb) =
      .joinWaves (fzStreamJoinAltNeu wa wb) := by
  dsimp [execDispatchedJoin]
  rw [c42_zset_stream_join_routes_altneu env ety1 ety2 hz1 hz2]
  have hrt1 := rtIsZSetStream_valid_zset _ (encodeTypedStream_zset_valid wa)
  have hrt2 := rtIsZSetStream_valid_zset _ (encodeTypedStream_zset_valid wb)
  simp [hrt1, hrt2]
theorem execDispatchedJoin_int_sound (env : AliasEnv) (a b : List Int) :
    execDispatchedJoin env .tInt .tInt (.intStream a) (.intStream b) =
      .intPairs (plainZip a b) := rfl

/-! ============================================================================
    PART 7: CONCRETE POSITIVE WITNESSES (ISSUES #14/#15/#16 & C42)
            AND ADVERSARIAL NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/
/-- **Positive Witness 1 (Issue #14)**:
    Exact 3-wave `AltNeu` equijoin regression from `issue14_dbsp_stream_zset64_rtg_tests.zed`. -/
theorem witness_issue14_stream_join_exact_deltas :
    let wa : List FinZSet := [[((1, 10), 1)], [((2, 20), 1)], [((1, 10), -1)]]
    let wb : List FinZSet := [[((1, 100), 1)], [((1, 200), 1)], [((2, 300), 1)]]
    let dj := fzStreamJoinAltNeu wa wb
    dj.length = 3 ∧
    dj = [
      [((1, (10, 100)), 1)],
      [((1, (10, 200)), 1)],
      [((1, (10, 100)), -1), ((1, (10, 200)), -1), ((2, (20, 300)), 1)]
    ] := by
  decide
/-- **Positive Witness 2 (Issue #14)**:
    Exact 3-wave incremental `H(dS)` `stream_distinct` regression without dropping empty middle waves. -/
theorem witness_issue14_stream_distinct_exact :
    let s1 : List FinZSet := [[((1, 10), 2)], [((1, 10), -1)], [((1, 10), -1)]]
    let s2 : List FinZSet := [[((1, 10), 1)], [((1, 10), 1)], [((1, 10), -2)]]
    fzStreamDistinctH s1 = [[((1, 10), 1)], [], [((1, 10), -1)]] ∧
    fzStreamDistinctH s2 = [[((1, 10), 1)], [], [((1, 10), -1)]] := by
  decide
/-- **Positive Witness 3 (Issue #14)**:
    Exact `D(I(s))` and `I(D(s))` semantic equality on 3-wave `Stream(ZSet)` and all-empty waves. -/
theorem witness_issue14_DI_ID_concrete :
    let s : List FinZSet := [[((1, 10), 1)], [((2, 20), 2)], [((1, 10), -1), ((3, 30), 1)]]
    let emp : List FinZSet := [[], [], []]
    (fzStreamDifferentiate (fzStreamIntegrate s)).map fzEval = s.map fzEval ∧
    (fzStreamIntegrate (fzStreamDifferentiate s)).map fzEval = s.map fzEval ∧
    fzStreamDifferentiate (fzStreamIntegrate emp) = emp ∧
    fzStreamIntegrate (fzStreamDifferentiate emp) = emp := by
  refine ⟨fzStream_DI_sound _, fzStream_ID_sound _, by decide, by decide⟩
/-- **Positive Witness 4 (Issue #15)**:
    Exact tumbling window `(start, end, rows)`, cancellation to empty bucket, and watermark lateness drop. -/
theorem witness_issue15_window_end_cancellation_and_lateness :
    let evs : List TimedEvent := [
      { ts := 2,  key := 1, val := 10, weight := 1 },
      { ts := 8,  key := 1, val := 10, weight := 2 },
      { ts := 11, key := 2, val := 20, weight := 1 },
      { ts := 9,  key := 1, val := 10, weight := -1 }
    ]
    let cancelled : List TimedEvent := [
      { ts := 2,  key := 1, val := 10, weight := 1 },
      { ts := 4,  key := 1, val := 10, weight := -1 },
      { ts := 12, key := 2, val := 20, weight := 3 }
    ]
    let lateDropped : List TimedEvent := [
      { ts := 2,  key := 1, val := 10, weight := 1 },
      { ts := 15, key := 2, val := 20, weight := 1 },
      { ts := 9,  key := 1, val := 10, weight := 5 },
      { ts := 10, key := 3, val := 30, weight := 1 }
    ]
    tumblingWindow 10 2 evs = [
      { wStart := 0,  wEnd := 10, rows := [((1, 10), 2)] },
      { wStart := 10, wEnd := 20, rows := [((2, 20), 1)] }
    ] ∧
    tumblingWindow 10 0 cancelled = [
      { wStart := 10, wEnd := 20, rows := [((2, 20), 3)] }
    ] ∧
    tumblingWindow 10 2 lateDropped = [
      { wStart := 0,  wEnd := 10, rows := [((1, 10), 1)] },
      { wStart := 10, wEnd := 20, rows := [((2, 20), 1), ((3, 30), 1)] }
    ] := by
  decide
/-- **Positive Witness 5 (Issue #16)**:
    All-empty `Stream(ZSet)` waves stay on DBSP `AltNeu` `stream_join` and `H(dS)` `stream_distinct`. -/
theorem witness_issue16_all_empty_zset_streams :
    let nonEmpty : List FinZSet := [[((1, 10), 1)], [((2, 20), 1)]]
    let allEmpty : List FinZSet := [[], []]
    let zTy := S1Type.tStruct "ZSet"
    execDispatchedJoin [] zTy zTy (.zsetStream nonEmpty) (.zsetStream allEmpty) = .joinWaves [[], []] ∧
    execDispatchedJoin [] zTy zTy (.zsetStream allEmpty) (.zsetStream nonEmpty) = .joinWaves [[], []] ∧
    execDispatchedJoin [] zTy zTy (.zsetStream allEmpty) (.zsetStream allEmpty) = .joinWaves [[], []] ∧
    execDispatchedDistinct [] zTy (.zsetStream allEmpty) = .zsetWaves [[], []] ∧
    execDispatchedJoin [] zTy zTy
      (.zsetStream [[((1, 10), 1)], []])
      (.zsetStream [[], [((1, 100), 1)]]) = .joinWaves [[], [((1, (10, 100)), 1)]] := by
  decide
/-- **Positive Witness 6 (C42)**:
    Exact match to `test_c42_stream_static_ety` in `audit_c32_c36_c41_c42_c45_s10_rtg_tests.zed`. -/
theorem witness_c42_static_ety_dispatch_exact :
    let zTy := S1Type.tStruct "ZSet"
    let zArrTy := some (S1Type.tArray zTy)
    let iArrTy := some (S1Type.tArray S1Type.tInt)
    lowerStreamMethod [] .tInt .streamDistinct none = .rtSetUnionEmpty ∧
    lowerStreamMethod [] .tInt .streamJoin iArrTy = .rtArrZip ∧
    lowerStreamMethod [] zTy .streamDistinct none = .rtStreamDistinct ∧
    lowerStreamMethod [] zTy .streamJoin zArrTy = .rtStreamJoin ∧
    execDispatchedDistinct [] .tInt (.intStream [0, 0, 0]) = .intVals [0] ∧
    execDispatchedJoin [] .tInt .tInt (.intStream [0, 0, 0]) (.intStream [0]) = .intPairs [(0, 0)] ∧
    execDispatchedDistinct [] zTy (.zsetStream [[], []]) = .zsetWaves [[], []] ∧
    execDispatchedJoin [] zTy zTy (.zsetStream [[], []]) (.zsetStream [[]]) = .joinWaves [[], []] := by
  decide
/-- **Adversarial Negative Control 1 (Issue #16 Bug)**:
    `legacyIssue16IsZSetStream` misclassifies all-empty `Stream(ZSet)` as non-ZSet, collapsing len 2 → 1. -/
theorem neg_ctrl_issue16_legacy_heuristic_misclassifies_all_empty_zset :
    let arr := encodeTypedStream (.zsetStream [[], []])
    legacyIssue16IsZSetStream arr = false ∧
    rtIsZSetStream arr = true ∧
    (plainDedup ([[], []] : List FinZSet)).length = 1 ∧
    (fzStreamDistinctH [[], []]).length = 2 := by
  decide
/-- **Adversarial Negative Control 2 (C42 Bug)**:
    Without static element-type dispatch, `rtIsZSetStream` returns `true` on all-zero `[int]`,
    misrouting `[0, 0, 0].stream_distinct()` and `[0, 0, 0].stream_join([0])`! -/
theorem neg_ctrl_c42_without_static_dispatch_misroutes_all_zero_int :
    let arr3 := encodeTypedStream (.intStream [0, 0, 0])
    let arr1 := encodeTypedStream (.intStream [0])
    rtIsZSetStream arr3 = true ∧
    rtIsZSetStream arr1 = true ∧
    (plainDedup ([0, 0, 0] : List Int)).length ≠ ([0, 0, 0] : List Int).length ∧
    (plainZip ([0, 0, 0] : List Int) ([0] : List Int)).length ≠ max 3 1 := by
  decide
/-- **Adversarial Negative Control 3 (`AltNeu` Missing Cross-Term)**. -/
theorem neg_ctrl_altneu_missing_cross_term :
    ∃ aPrev bPrev dA dB : Int,
      dA * bPrev + aPrev * dB ≠ (aPrev + dA) * (bPrev + dB) - aPrev * bPrev := by
  exact ⟨0, 0, 1, 1, by decide⟩
/-- **Adversarial Negative Control 4 (Pointwise `distinct` Breaks Telescoping)**. -/
theorem neg_ctrl_pointwise_distinct_breaks_telescoping :
    let dS : List (ZSet Int) := [zSingle 1 1, zSingle 1 1, zSingle 1 (-2)]
    sumList (dS.map zDistinct) ≠ zDistinct (sumList dS) := by
  intro dS h
  have h1 := congrFun h 1
  dsimp [dS, List.map, sumList, zDistinct, zDistinctWeight, zSingle, zAdd, zZero] at h1
  omega
/-- **Adversarial Negative Control 5 (Min-Length Truncation Breaks Unequal-Length `AltNeu` Join)**. -/
theorem neg_ctrl_min_truncation_breaks_unequal_len_join :
    let wa : List FinZSet := [[((1, 10), 1)]]
    let wb : List FinZSet := [[], [((1, 100), 1)]]
    let padJoin : List FinJoinZSet := fzStreamJoinAltNeu wa wb
    let truncJoin : List FinJoinZSet := padJoin.take (min wa.length wb.length)
    padJoin = [[], [((1, (10, 100)), 1)]] ∧
    truncJoin = [[]] ∧
    padJoin.length ≠ truncJoin.length := by
  decide

/-! ============================================================================
    PART 8: UNIFIED MASTER SOUNDNESS THEOREM & CORE LOGIC VERIFICATION
    ============================================================================ -/
/-- **Unified Master Soundness Theorem (Issues #14/#15/#16 & C42)**. -/
theorem master_dbsp_issue14_15_16_c42_soundness
    {K K1 K2 K3 : Type} (B : BilinearOp K1 K2 K3) (env : AliasEnv) :
    (∀ s : List (ZSet K),
      streamDifferentiate (zsetAbelianGroup K) (streamIntegrate (zsetAbelianGroup K) s) = s ∧
      streamIntegrate (zsetAbelianGroup K) (streamDifferentiate (zsetAbelianGroup K) s) = s) ∧
    (∀ n : Nat,
      streamIntegrate (zsetAbelianGroup K) (emptyZSetStream n) = emptyZSetStream n ∧
      streamDifferentiate (zsetAbelianGroup K) (emptyZSetStream n) = emptyZSetStream n) ∧
    (∀ (wa : List (ZSet K1)) (wb : List (ZSet K2)),
      (streamJoinAltNeuPad B wa wb).length = max wa.length wb.length ∧
      sumList (streamJoinAltNeuPad B wa wb) = B.op (sumList wa) (sumList wb)) ∧
    (∀ (n m : Nat),
      streamJoinAltNeuPad B (emptyZSetStream n) (emptyZSetStream m) =
        emptyZSetStream (max n m)) ∧
    (∀ dS : List (ZSet K),
      (streamDistinctH dS).length = dS.length ∧
      sumList (streamDistinctH dS) = zDistinct (sumList dS) ∧
      streamIntegrate (zsetAbelianGroup K) (streamDistinctH dS) =
        (streamIntegrate (zsetAbelianGroup K) dS).map zDistinct) ∧
    (∀ n : Nat,
      streamDistinctH (emptyZSetStream n : List (ZSet K)) = emptyZSetStream n) ∧
    (∀ (ety : S1Type) (waves : List FinZSet), isZSetElemTy env ety = true →
      execDispatchedDistinct env ety (.zsetStream waves) = .zsetWaves (fzStreamDistinctH waves)) ∧
    (∀ (ety1 ety2 : S1Type) (wa wb : List FinZSet),
      isZSetElemTy env ety1 = true → isZSetElemTy env ety2 = true →
      execDispatchedJoin env ety1 ety2 (.zsetStream wa) (.zsetStream wb) =
        .joinWaves (fzStreamJoinAltNeu wa wb)) ∧
    (∀ (vals : List Int),
      execDispatchedDistinct env .tInt (.intStream vals) = .intVals (plainDedup vals)) ∧
    (∀ (a b : List Int),
      execDispatchedJoin env .tInt .tInt (.intStream a) (.intStream b) = .intPairs (plainZip a b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact ⟨streamDifferentiate_streamIntegrate (zsetAbelianGroup K) s,
           streamIntegrate_streamDifferentiate (zsetAbelianGroup K) s⟩
  · intro n
    exact ⟨streamIntegrate_zeroWave (zsetAbelianGroup K) n,
           streamDifferentiate_zeroWave (zsetAbelianGroup K) n⟩
  · intro wa wb
    exact ⟨streamJoinAltNeuPad_length B wa wb, streamJoinAltNeuPad_sum B wa wb⟩
  · intro n m
    exact streamJoinAltNeuPad_all_empty_both B n m
  · intro dS
    exact ⟨streamDistinctH_length dS, streamDistinctH_sum dS, streamIntegrate_streamDistinctH dS⟩
  · intro n
    exact streamDistinctH_all_empty n
  · intro ety waves hz
    exact execDispatchedDistinct_zset_sound env ety hz waves
  · intro ety1 ety2 wa wb hz1 hz2
    exact execDispatchedJoin_zset_sound env ety1 ety2 hz1 hz2 wa wb
  · intro vals
    exact execDispatchedDistinct_int_sound env vals
  · intro a b
    exact execDispatchedJoin_int_sound env a b

#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamDifferentiate_streamIntegrate
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamIntegrate_streamDifferentiate
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamIntegrate_add
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamIntegrate_zeroWave
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamDifferentiate_zeroWave
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamDelayN_zeroWave
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.joinWaveAltNeu_identity
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamJoinAltNeuPad_length
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamJoinAltNeuPad_sum
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamJoinAltNeuPad_all_empty_right
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamJoinAltNeuPad_all_empty_left
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamJoinAltNeuPad_all_empty_both
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamJoinAltNeuPad_staggered
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamDistinctH_length
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamDistinctH_sum
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamIntegrate_streamDistinctH
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.streamDistinctH_all_empty
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.tumblingWindow_invariants
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.plainDedup_mem
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.plainDedup_nodup
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.plainDedup_all_zeros
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.plainZip_length
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.rtIsZSetStream_valid_zset
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.fjEval_equiJoin
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.fzStreamJoinAltNeu_sound
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.fzStream_DI_sound
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.fzStream_ID_sound
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.execDispatchedDistinct_zset_sound
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.execDispatchedDistinct_int_sound
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.execDispatchedJoin_zset_sound
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.execDispatchedJoin_int_sound
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.witness_issue14_stream_join_exact_deltas
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.witness_issue14_stream_distinct_exact
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.witness_issue15_window_end_cancellation_and_lateness
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.witness_issue16_all_empty_zset_streams
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.witness_c42_static_ety_dispatch_exact
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.neg_ctrl_issue16_legacy_heuristic_misclassifies_all_empty_zset
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.neg_ctrl_c42_without_static_dispatch_misroutes_all_zero_int
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.neg_ctrl_altneu_missing_cross_term
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.neg_ctrl_pointwise_distinct_breaks_telescoping
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.neg_ctrl_min_truncation_breaks_unequal_len_join
#print axioms ZedVerify.DbspIssue14AllEmptyZSetStreamSound.master_dbsp_issue14_15_16_c42_soundness

end ZedVerify.DbspIssue14AllEmptyZSetStreamSound
