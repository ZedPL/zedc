/-
  IrOptV13SimdInt64ColdSplitSound.lean
  V13 4-Wide Int64 Vectorization & Cold Slowpath Block Reordering Soundness.

  Zero-trust Lean 4.36 formalization (pure Lean 4 core + Init, zero external imports):
    1. Bounded Signed 64-Bit Arithmetic & 4-Lane Int64 Vector Operations
    2. 4-Wide Vectorized Loop + Scalar Epilogue & 4-Lane Reduction Equivalence
    3. CFG Cold Slowpath Block Reordering & Identical Control-Flow Reachability
    4. Combined V13 Vector+ColdSplit Pipeline Soundness & Negative Counterexamples
-/

namespace IrOptV13SimdInt64ColdSplitSound

/-! ## 1. Bounded Signed 64-Bit Arithmetic & 4-Lane Int64 Vector Model -/

/-- Minimum signed 64-bit two's-complement integer (`-2^63`). -/
def I64_MIN : Int := -(2 ^ 63)

/-- Maximum signed 64-bit two's-complement integer (`2^63 - 1`). -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- Two's-complement 64-bit modulus (`2^64`). -/
def I64_MOD : Int := 2 ^ 64

/-- Predicate stating that a mathematical integer fits in signed 64-bit range. -/
def inI64Range (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Two's-complement 64-bit wrapping projection into `[I64_MIN, I64_MAX]`. -/
def wrapI64 (x : Int) : Int :=
  (x + 2 ^ 63) % I64_MOD - 2 ^ 63

/-- Theorem 1: `wrapI64` is the identity on every integer within signed 64-bit range. -/
theorem wrapI64_id_of_inRange {x : Int} (hx : inI64Range x) :
    wrapI64 x = x := by
  unfold wrapI64 I64_MOD
  unfold inI64Range I64_MIN I64_MAX at hx
  have hlo : 0 ≤ x + 2 ^ 63 := by omega
  have hhi : x + 2 ^ 63 < 2 ^ 64 := by omega
  rw [Int.emod_eq_of_lt hlo hhi]; omega

/-- Theorem 2: `wrapI64` always lands inside the signed 64-bit range `[I64_MIN, I64_MAX]`. -/
theorem wrapI64_inRange (x : Int) :
    inI64Range (wrapI64 x) := by
  unfold inI64Range wrapI64 I64_MIN I64_MAX I64_MOD
  have hpos : (0 : Int) < 2 ^ 64 := by decide
  have hge : 0 ≤ (x + 2 ^ 63) % (2 ^ 64) := Int.emod_nonneg _ (by omega)
  have hlt : (x + 2 ^ 63) % (2 ^ 64) < 2 ^ 64 := Int.emod_lt_of_pos _ hpos
  omega

/-- Supported V13 64-bit integer vector lane operations. -/
inductive I64Op where
  | add | sub | mul | min | max
  deriving DecidableEq, Repr

/-- Exact mathematical integer semantics of an `I64Op`. -/
def evalExact : I64Op → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .min, x, y => if x ≤ y then x else y
  | .max, x, y => if x ≤ y then y else x

/-- Hardware 64-bit two's-complement wrapping semantics of an `I64Op`. -/
def evalWrap (op : I64Op) (x y : Int) : Int :=
  wrapI64 (evalExact op x y)

/-- Non-overflow contract for a single `I64Op` invocation. -/
def noOverflow (op : I64Op) (x y : Int) : Prop :=
  inI64Range x ∧ inI64Range y ∧ inI64Range (evalExact op x y)

/-- Theorem 3: Under `noOverflow`, wrapping 64-bit evaluation is bit-exact with `evalExact`. -/
theorem evalWrap_eq_evalExact {op : I64Op} {x y : Int} (h : noOverflow op x y) :
    evalWrap op x y = evalExact op x y :=
  wrapI64_id_of_inRange h.2.2

/-- A 4-wide Int64 SIMD register (256-bit AVX2 `ymm` holding 4×`i64`). -/
structure Vec4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
  deriving DecidableEq, Repr

/-- Extract lane `k` (`0..3`, defaulting to `0` if out of bounds) from a `Vec4`. -/
def Vec4.lane (v : Vec4) : Nat → Int
  | 0 => v.l0
  | 1 => v.l1
  | 2 => v.l2
  | 3 => v.l3
  | _ => 0

/-- Load 4 consecutive elements starting at `base` from an array into a `Vec4`. -/
def load4 (xs : List Int) (base : Nat) : Vec4 :=
  { l0 := xs.getD base 0
  , l1 := xs.getD (base + 1) 0
  , l2 := xs.getD (base + 2) 0
  , l3 := xs.getD (base + 3) 0 }

/-- Store a `Vec4` as 4 consecutive elements. -/
def store4 (v : Vec4) : List Int :=
  [v.l0, v.l1, v.l2, v.l3]

/-- 4-lane parallel wrapping `I64Op` execution on two `Vec4` operands. -/
def vec4Apply (op : I64Op) (va vb : Vec4) : Vec4 :=
  { l0 := evalWrap op va.l0 vb.l0
  , l1 := evalWrap op va.l1 vb.l1
  , l2 := evalWrap op va.l2 vb.l2
  , l3 := evalWrap op va.l3 vb.l3 }

/-- Theorem 4: Every lane `k < 4` of `vec4Apply` matches scalar `evalWrap` on that lane. -/
theorem vec4Apply_lane_eq (op : I64Op) (va vb : Vec4) {k : Nat} (hk : k < 4) :
    (vec4Apply op va vb).lane k = evalWrap op (va.lane k) (vb.lane k) := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => omega

/-- Theorem 5: When all 4 lanes satisfy `noOverflow`, `vec4Apply` is bit-exact with `evalExact`. -/
theorem vec4Apply_exact_of_noOverflow (op : I64Op) (va vb : Vec4)
    (h : ∀ k, k < 4 → noOverflow op (va.lane k) (vb.lane k))
    {k : Nat} (hk : k < 4) :
    (vec4Apply op va vb).lane k = evalExact op (va.lane k) (vb.lane k) := by
  rw [vec4Apply_lane_eq op va vb hk]
  exact evalWrap_eq_evalExact (h k hk)

/-! ## 2. 4-Wide Vector Loop + Scalar Epilogue & 4-Lane Reduction Equivalence -/

/-- Reference scalar execution over `k` prefix indices using mathematical `evalExact`. -/
def scalarExactPrefix (op : I64Op) (xs ys : List Int) : Nat → List Int
  | 0 => []
  | k + 1 => scalarExactPrefix op xs ys k ++ [evalExact op (xs.getD k 0) (ys.getD k 0)]

/-- Reference scalar execution over `xs.length` elements using mathematical `evalExact`. -/
def scalarExec (op : I64Op) (xs ys : List Int) : List Int :=
  scalarExactPrefix op xs ys xs.length

/-- Reference wrapping scalar execution over `k` prefix indices using `evalWrap`. -/
def scalarWrapPrefix (op : I64Op) (xs ys : List Int) : Nat → List Int
  | 0 => []
  | k + 1 => scalarWrapPrefix op xs ys k ++ [evalWrap op (xs.getD k 0) (ys.getD k 0)]

/-- Reference wrapping scalar execution over `xs.length` elements. -/
def scalarWrapExec (op : I64Op) (xs ys : List Int) : List Int :=
  scalarWrapPrefix op xs ys xs.length

/-- Main 4-wide vector loop executing `q` full 4-lane blocks (`0 .. 4*q - 1`). -/
def vecMainBlocks (op : I64Op) (xs ys : List Int) : Nat → List Int
  | 0 => []
  | k + 1 =>
    vecMainBlocks op xs ys k ++ store4 (vec4Apply op (load4 xs (4 * k)) (load4 ys (4 * k)))

/-- Scalar epilogue executing `r` remaining elements starting at `base`. -/
def scalarEpilogue (op : I64Op) (xs ys : List Int) (base : Nat) : Nat → List Int
  | 0 => []
  | k + 1 =>
    scalarEpilogue op xs ys base k ++
      [evalWrap op (xs.getD (base + k) 0) (ys.getD (base + k) 0)]

/-- Complete V13 4-wide Int64 vectorized execution with `n % 4` scalar epilogue. -/
def v13VecExec (op : I64Op) (xs ys : List Int) : List Int :=
  vecMainBlocks op xs ys (xs.length / 4) ++
    scalarEpilogue op xs ys (4 * (xs.length / 4)) (xs.length % 4)

/-- Bounded non-overflow precondition over all elements of equal-length arrays `xs` and `ys`. -/
def ArrayNoOverflow (op : I64Op) (xs ys : List Int) : Prop :=
  xs.length = ys.length ∧ ∀ i, i < xs.length → noOverflow op (xs.getD i 0) (ys.getD i 0)

private theorem list_getD_append_left {α : Type} (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_right {α : Type} (l1 l2 : List α) (i : Nat) (d : α)
    (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-- Theorem 6: `vecMainBlocks` produces exactly `4 * q` elements. -/
theorem vecMainBlocks_length (op : I64Op) (xs ys : List Int) (q : Nat) :
    (vecMainBlocks op xs ys q).length = 4 * q := by
  induction q with
  | zero => rfl
  | succ k ih => simp [vecMainBlocks, store4, ih]; omega

/-- Theorem 7: `scalarEpilogue` produces exactly `r` elements. -/
theorem scalarEpilogue_length (op : I64Op) (xs ys : List Int) (base r : Nat) :
    (scalarEpilogue op xs ys base r).length = r := by
  induction r with
  | zero => rfl
  | succ k ih => simp [scalarEpilogue, ih]

/-- Theorem 8: `v13VecExec` preserves exact array length `xs.length`. -/
theorem v13VecExec_length (op : I64Op) (xs ys : List Int) :
    (v13VecExec op xs ys).length = xs.length := by
  unfold v13VecExec
  rw [List.length_append, vecMainBlocks_length, scalarEpilogue_length, Nat.div_add_mod]

/-- Theorem 9: `vecMainBlocks` matches `scalarWrapPrefix` over `4 * q` elements. -/
theorem vecMainBlocks_eq_scalarWrapPrefix (op : I64Op) (xs ys : List Int) (q : Nat) :
    vecMainBlocks op xs ys q = scalarWrapPrefix op xs ys (4 * q) := by
  induction q with
  | zero => rfl
  | succ k ih =>
    have h4 : 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 := by omega
    rw [vecMainBlocks, ih, h4]
    simp [scalarWrapPrefix, store4, vec4Apply, load4, List.append_assoc]

/-- Theorem 10: Appending `scalarEpilogue` extends `scalarWrapPrefix` from `base` to `base + r`. -/
theorem scalarWrapPrefix_append_epilogue (op : I64Op) (xs ys : List Int) (base r : Nat) :
    scalarWrapPrefix op xs ys base ++ scalarEpilogue op xs ys base r =
      scalarWrapPrefix op xs ys (base + r) := by
  induction r with
  | zero => simp [scalarEpilogue]
  | succ k ih =>
    have hadd : base + (k + 1) = (base + k) + 1 := by omega
    rw [scalarEpilogue, ← List.append_assoc, ih, hadd, scalarWrapPrefix]

/-- Theorem 11 (Bit-Exact Wrapping Equivalence): `v13VecExec` equals `scalarWrapExec` for all inputs. -/
theorem v13VecExec_eq_scalarWrapExec (op : I64Op) (xs ys : List Int) :
    v13VecExec op xs ys = scalarWrapExec op xs ys := by
  unfold v13VecExec scalarWrapExec
  rw [vecMainBlocks_eq_scalarWrapPrefix, scalarWrapPrefix_append_epilogue, Nat.div_add_mod]

private theorem scalarWrapPrefix_eq_scalarExactPrefix (op : I64Op) (xs ys : List Int) :
    ∀ k, (∀ i, i < k → noOverflow op (xs.getD i 0) (ys.getD i 0)) →
      scalarWrapPrefix op xs ys k = scalarExactPrefix op xs ys k
  | 0, _ => rfl
  | k + 1, h => by
    rw [scalarWrapPrefix, scalarExactPrefix,
        scalarWrapPrefix_eq_scalarExactPrefix op xs ys k (fun i hi => h i (by omega)),
        evalWrap_eq_evalExact (h k (by omega))]

/-- Theorem 12 (Bit-Exact Non-Overflowing Vector Soundness): Under `ArrayNoOverflow`,
    4-wide Int64 vectorization + scalar epilogue is bit-exact with mathematical `scalarExec`. -/
theorem v13VecExec_eq_scalarExec_of_noOverflow {op : I64Op} {xs ys : List Int}
    (h : ArrayNoOverflow op xs ys) :
    v13VecExec op xs ys = scalarExec op xs ys := by
  rw [v13VecExec_eq_scalarWrapExec]
  exact scalarWrapPrefix_eq_scalarExactPrefix op xs ys xs.length h.2

private theorem scalarExactPrefix_length (op : I64Op) (xs ys : List Int) (k : Nat) :
    (scalarExactPrefix op xs ys k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [scalarExactPrefix, ih]

private theorem scalarExactPrefix_getD (op : I64Op) (xs ys : List Int) :
    ∀ k i, i < k → (scalarExactPrefix op xs ys k).getD i 0 = evalExact op (xs.getD i 0) (ys.getD i 0)
  | 0, _, hi => by omega
  | k + 1, i, hi => by
    rw [scalarExactPrefix]
    by_cases hlt : i < k
    · rw [list_getD_append_left _ _ _ _ (by rw [scalarExactPrefix_length]; exact hlt)]
      exact scalarExactPrefix_getD op xs ys k i hlt
    · have heq : i = k := by omega
      subst heq
      rw [list_getD_append_right _ _ _ _ (by rw [scalarExactPrefix_length]; omega)]
      rw [scalarExactPrefix_length, Nat.sub_self]; rfl

/-- Theorem 13 (Lane-Wise Exactness & Range Preservation): Under `ArrayNoOverflow`, every output
    element `i < xs.length` of `v13VecExec` equals `evalExact` and remains in `inI64Range`. -/
theorem v13VecExec_lane_exact {op : I64Op} {xs ys : List Int}
    (h : ArrayNoOverflow op xs ys) {i : Nat} (hi : i < xs.length) :
    (v13VecExec op xs ys).getD i 0 = evalExact op (xs.getD i 0) (ys.getD i 0) ∧
      inI64Range ((v13VecExec op xs ys).getD i 0) := by
  rw [v13VecExec_eq_scalarExec_of_noOverflow h]
  unfold scalarExec
  have hget := scalarExactPrefix_getD op xs ys xs.length i hi
  exact ⟨hget, hget ▸ (h.2 i hi).2.2⟩

/-- Theorem 14: For short arrays (`xs.length < 4`), `vecMainBlocks` is empty and only the scalar
    epilogue runs. -/
theorem v13VecExec_tail_only_when_lt4 (op : I64Op) (xs ys : List Int) (hlt : xs.length < 4) :
    vecMainBlocks op xs ys (xs.length / 4) = [] ∧
      v13VecExec op xs ys = scalarEpilogue op xs ys 0 xs.length := by
  have hdiv : xs.length / 4 = 0 := Nat.div_eq_of_lt hlt
  have hmod : xs.length % 4 = xs.length := Nat.mod_eq_of_lt hlt
  refine ⟨by rw [hdiv]; rfl, ?_⟩
  unfold v13VecExec; rw [hdiv, hmod]; rfl

/-- Theorem 15: When `xs.length` is a multiple of 4, `scalarEpilogue` is empty and only the
    4-wide vector loop runs. -/
theorem v13VecExec_no_epilogue_when_mult4 (op : I64Op) (xs ys : List Int)
    (hmod : xs.length % 4 = 0) :
    scalarEpilogue op xs ys (4 * (xs.length / 4)) (xs.length % 4) = [] ∧
      v13VecExec op xs ys = vecMainBlocks op xs ys (xs.length / 4) := by
  refine ⟨by rw [hmod]; rfl, ?_⟩
  unfold v13VecExec; rw [hmod]; simp [scalarEpilogue]

/-- Reference scalar sum reduction over `k` prefix elements. -/
def scalarSumPrefix (xs : List Int) : Nat → Int
  | 0 => 0
  | k + 1 => scalarSumPrefix xs k + xs.getD k 0

/-- 4-lane vector accumulator state for horizontal Int64 sum reduction. -/
def vec4SumMain (xs : List Int) : Nat → Vec4
  | 0 => { l0 := 0, l1 := 0, l2 := 0, l3 := 0 }
  | k + 1 =>
    let acc := vec4SumMain xs k
    let v := load4 xs (4 * k)
    { l0 := acc.l0 + v.l0, l1 := acc.l1 + v.l1, l2 := acc.l2 + v.l2, l3 := acc.l3 + v.l3 }

/-- Horizontal sum of all 4 lanes in a `Vec4`. -/
def Vec4.hsum (v : Vec4) : Int :=
  v.l0 + v.l1 + v.l2 + v.l3

/-- Scalar epilogue sum reduction over `r` elements starting at `base`. -/
def scalarSumEpilogue (xs : List Int) (base : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => scalarSumEpilogue xs base k + xs.getD (base + k) 0

/-- Complete V13 4-lane vectorized Int64 sum reduction with scalar epilogue. -/
def v13VecSumReduce (xs : List Int) : Int :=
  (vec4SumMain xs (xs.length / 4)).hsum +
    scalarSumEpilogue xs (4 * (xs.length / 4)) (xs.length % 4)

private theorem vec4SumMain_hsum_eq (xs : List Int) (q : Nat) :
    (vec4SumMain xs q).hsum = scalarSumPrefix xs (4 * q) := by
  induction q with
  | zero => rfl
  | succ k ih =>
    have h4 : 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 := by omega
    rw [h4, scalarSumPrefix, scalarSumPrefix, scalarSumPrefix, scalarSumPrefix, ← ih]
    simp only [vec4SumMain, Vec4.hsum, load4]; omega

private theorem scalarSumPrefix_add_epilogue (xs : List Int) (base r : Nat) :
    scalarSumPrefix xs base + scalarSumEpilogue xs base r = scalarSumPrefix xs (base + r) := by
  induction r with
  | zero => simp [scalarSumEpilogue]
  | succ k ih =>
    have hadd : base + (k + 1) = (base + k) + 1 := by omega
    rw [scalarSumEpilogue, hadd, scalarSumPrefix, ← ih]; omega

/-- Theorem 16 (4-Lane Horizontal Sum Reduction Equivalence): Exact integer sum via 4-lane
    vector accumulators + horizontal reduction + scalar epilogue equals scalar sequential sum. -/
theorem v13VecSumReduce_eq_scalarSum (xs : List Int) :
    v13VecSumReduce xs = scalarSumPrefix xs xs.length := by
  unfold v13VecSumReduce
  rw [vec4SumMain_hsum_eq, scalarSumPrefix_add_epilogue, Nat.div_add_mod]

/-! ## 3. CFG Cold Slowpath Block Reordering & Identical Control-Flow Reachability -/

/-- Block execution frequency classification for V13 cold splitting. -/
inductive BlockTemp where
  | hot | cold
  deriving DecidableEq, Repr

/-- Machine state threaded through CFG execution. -/
structure CfgState where
  regs : List Int
  flag : Bool
  deriving DecidableEq, Repr

/-- Explicit-target basic block terminator. -/
inductive Term where
  | ret (val : CfgState → Int)
  | jmp (target : Nat)
  | br (cond : CfgState → Bool) (tTarget : Nat) (fTarget : Nat)
  | trap (code : Nat)

/-- A labeled CFG basic block with temperature tag, pure state transformer, and terminator. -/
structure Block where
  id : Nat
  temp : BlockTemp
  body : CfgState → CfgState
  term : Term

/-- A control-flow graph with an explicit entry block ID and ordered list of basic blocks. -/
structure Cfg where
  entry : Nat
  blocks : List Block

/-- Well-formedness invariant: every basic block in a CFG has a distinct `Block.id`. -/
def UniqueBlockIds (bs : List Block) : Prop :=
  (bs.map Block.id).Nodup

/-- Lookup a basic block by its `Block.id`. -/
def lookupBlock : List Block → Nat → Option Block
  | [], _ => none
  | b :: bs, bid => if b.id = bid then some b else lookupBlock bs bid

/-- Partition hot blocks into the contiguous hot prefix. -/
def hotBlocks (bs : List Block) : List Block :=
  bs.filter (fun b => b.temp == .hot)

/-- Partition cold slowpath blocks into the contiguous cold suffix. -/
def coldBlocks (bs : List Block) : List Block :=
  bs.filter (fun b => b.temp == .cold)

/-- V13 cold-split block reordering: all hot blocks placed contiguously before all cold blocks. -/
def coldSplitBlocks (bs : List Block) : List Block :=
  hotBlocks bs ++ coldBlocks bs

/-- V13 cold-split CFG transformation. -/
def coldSplitCfg (cfg : Cfg) : Cfg :=
  { entry := cfg.entry, blocks := coldSplitBlocks cfg.blocks }

private theorem mem_hotBlocks_iff (bs : List Block) (b : Block) :
    b ∈ hotBlocks bs ↔ b ∈ bs ∧ b.temp = .hot := by
  simp [hotBlocks]

private theorem mem_coldBlocks_iff (bs : List Block) (b : Block) :
    b ∈ coldBlocks bs ↔ b ∈ bs ∧ b.temp = .cold := by
  simp [coldBlocks]

/-- Theorem 17: `coldSplitBlocks` preserves exact block membership (`b ∈ coldSplitBlocks bs ↔ b ∈ bs`). -/
theorem mem_coldSplitBlocks_iff (bs : List Block) (b : Block) :
    b ∈ coldSplitBlocks bs ↔ b ∈ bs := by
  unfold coldSplitBlocks
  rw [List.mem_append, mem_hotBlocks_iff, mem_coldBlocks_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    cases ht : b.temp with
    | hot => exact Or.inl ⟨h, rfl⟩
    | cold => exact Or.inr ⟨h, rfl⟩

/-- Theorem 18: `coldSplitBlocks` preserves exact block count (`length`). -/
theorem coldSplitBlocks_length (bs : List Block) :
    (coldSplitBlocks bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold coldSplitBlocks hotBlocks coldBlocks at ih ⊢
    cases ht : b.temp <;> (simp [ht, List.length_append] at ih ⊢; omega)

/-- Theorem 19 (Hot-Before-Cold Layout Invariant): In `coldSplitBlocks bs`, every hot block
    sits at a layout index strictly less than every cold block's layout index. -/
theorem coldSplitBlocks_hot_before_cold (bs : List Block)
    (i j : Nat) (hi : i < (coldSplitBlocks bs).length) (hj : j < (coldSplitBlocks bs).length)
    (hHot : ((coldSplitBlocks bs)[i]'hi).temp = .hot)
    (hCold : ((coldSplitBlocks bs)[j]'hj).temp = .cold) :
    i < j := by
  have hiLt : i < (hotBlocks bs).length := by
    cases Nat.lt_or_ge i (hotBlocks bs).length with
    | inl hlt => exact hlt
    | inr hle =>
      have hmem : (coldSplitBlocks bs)[i]'hi ∈ coldBlocks bs := by
        have heq : (coldSplitBlocks bs)[i]'hi =
            (coldBlocks bs)[i - (hotBlocks bs).length]'(by
              unfold coldSplitBlocks at hi; rw [List.length_append] at hi; omega) := by
          unfold coldSplitBlocks; exact List.getElem_append_right hle
        rw [heq]; exact List.getElem_mem _
      have htc := (mem_coldBlocks_iff bs _).mp hmem
      rw [hHot] at htc; cases htc.2
  have hjGe : (hotBlocks bs).length ≤ j := by
    cases Nat.lt_or_ge j (hotBlocks bs).length with
    | inr hge => exact hge
    | inl hjLt =>
      have hmem : (coldSplitBlocks bs)[j]'hj ∈ hotBlocks bs := by
        have heq : (coldSplitBlocks bs)[j]'hj = (hotBlocks bs)[j]'hjLt := by
          unfold coldSplitBlocks; exact List.getElem_append_left hjLt
        rw [heq]; exact List.getElem_mem _
      have hth := (mem_hotBlocks_iff bs _).mp hmem
      rw [hCold] at hth; cases hth.2
  omega

private theorem nodup_filter_map_id (p : Block → Bool) (bs : List Block)
    (h : (bs.map Block.id).Nodup) :
    ((bs.filter p).map Block.id).Nodup := by
  induction bs with
  | nil => exact List.nodup_nil
  | cons b rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hp : p b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    | true =>
      simp only [↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b', hb', hid⟩
      exact h.1 (List.mem_map.mpr ⟨b', (List.mem_filter.mp hb').1, hid⟩)

private theorem mem_eq_of_unique_id {bs : List Block} (h : (bs.map Block.id).Nodup)
    {b1 b2 : Block} (h1 : b1 ∈ bs) (h2 : b2 ∈ bs) (hid : b1.id = b2.id) :
    b1 = b2 := by
  induction bs with
  | nil => cases h1
  | cons b rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with rfl | h2r
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b2, h2r, hid.symm⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨b1, h1r, hid⟩) h.1
    · exact ih h.2 h1r h2r

/-- Theorem 20: `coldSplitBlocks` preserves `UniqueBlockIds`. -/
theorem coldSplitBlocks_unique_ids {bs : List Block} (h : UniqueBlockIds bs) :
    UniqueBlockIds (coldSplitBlocks bs) := by
  unfold UniqueBlockIds coldSplitBlocks
  rw [List.map_append, List.nodup_append]
  refine ⟨nodup_filter_map_id _ bs h, nodup_filter_map_id _ bs h, ?_⟩
  intro x hxHot y hyCold hxy
  subst hxy
  rw [List.mem_map] at hxHot hyCold
  rcases hxHot with ⟨b1, hb1, hid1⟩
  rcases hyCold with ⟨b2, hb2, hid2⟩
  have h1 := (mem_hotBlocks_iff bs b1).mp hb1
  have h2 := (mem_coldBlocks_iff bs b2).mp hb2
  have heq := mem_eq_of_unique_id h h1.1 h2.1 (hid1.trans hid2.symm)
  subst heq; rw [h1.2] at h2; cases h2.2

private theorem lookupBlock_some_iff_mem {bs : List Block} (h : UniqueBlockIds bs)
    (bid : Nat) (b : Block) :
    lookupBlock bs bid = some b ↔ b ∈ bs ∧ b.id = bid := by
  induction bs with
  | nil => simp [lookupBlock]
  | cons hd tl ih =>
    simp only [UniqueBlockIds, List.map_cons, List.nodup_cons] at h
    unfold lookupBlock
    by_cases heq : hd.id = bid
    · simp only [heq, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨List.mem_cons_self, heq⟩
      · rintro ⟨hmem, hbid⟩
        rcases List.mem_cons.mp hmem with rfl | htl
        · rfl
        · exact absurd (List.mem_map.mpr ⟨b, htl, hbid.trans heq.symm⟩) h.1
    · simp only [heq, ↓reduceIte]; rw [ih h.2]
      constructor
      · rintro ⟨htl, hbid⟩; exact ⟨List.mem_cons_of_mem hd htl, hbid⟩
      · rintro ⟨hmem, hbid⟩
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact absurd hbid heq
        · exact ⟨htl, hbid⟩

private theorem lookupBlock_none_iff {bs : List Block} (bid : Nat) :
    lookupBlock bs bid = none ↔ ∀ b ∈ bs, b.id ≠ bid := by
  induction bs with
  | nil => simp [lookupBlock]
  | cons hd tl ih =>
    unfold lookupBlock
    by_cases heq : hd.id = bid
    · simp [heq]
    · simp [heq, ih]

/-- Theorem 21 (Exact Block Lookup Preservation): Under `UniqueBlockIds`, `coldSplitBlocks`
    preserves `lookupBlock` for every block ID. -/
theorem lookupBlock_coldSplit_eq {bs : List Block} (h : UniqueBlockIds bs) (bid : Nat) :
    lookupBlock (coldSplitBlocks bs) bid = lookupBlock bs bid := by
  have hSplit := coldSplitBlocks_unique_ids h
  cases hOrig : lookupBlock bs bid with
  | none =>
    rw [lookupBlock_none_iff] at hOrig ⊢
    intro b hb; exact hOrig b ((mem_coldSplitBlocks_iff bs b).mp hb)
  | some b =>
    rw [lookupBlock_some_iff_mem h] at hOrig
    rw [lookupBlock_some_iff_mem hSplit]
    exact ⟨(mem_coldSplitBlocks_iff bs b).mpr hOrig.1, hOrig.2⟩

/-- Observable outcome of a CFG execution. -/
inductive CfgOutcome where
  | returned (val : Int) (finalState : CfgState)
  | trapped (code : Nat) (finalState : CfgState)
  | missingBlock (bid : Nat)
  | outOfFuel (bid : Nat) (state : CfgState)
  deriving DecidableEq, Repr

/-- Single-step CFG transition result. -/
inductive StepResult where
  | next (nextBid : Nat) (nextState : CfgState)
  | done (outcome : CfgOutcome)
  deriving DecidableEq, Repr

/-- Execute one basic block `bid` in `cfg` starting from state `s`. -/
def cfgStep (cfg : Cfg) (bid : Nat) (s : CfgState) : StepResult :=
  match lookupBlock cfg.blocks bid with
  | none => .done (.missingBlock bid)
  | some b =>
    let s' := b.body s
    match b.term with
    | .ret f => .done (.returned (f s') s')
    | .jmp tgt => .next tgt s'
    | .br cond tTgt fTgt => .next (if cond s' then tTgt else fTgt) s'
    | .trap code => .done (.trapped code s')

/-- Fuel-bounded CFG interpreter starting from block `bid` and state `s`. -/
def cfgRun (cfg : Cfg) : Nat → Nat → CfgState → CfgOutcome
  | 0, bid, s => .outOfFuel bid s
  | fuel + 1, bid, s =>
    match cfgStep cfg bid s with
    | .done out => out
    | .next nextBid nextState => cfgRun cfg fuel nextBid nextState

/-- Theorem 22: Under `UniqueBlockIds`, `coldSplitCfg` preserves single-step execution identically. -/
theorem cfgStep_coldSplit_eq {cfg : Cfg} (h : UniqueBlockIds cfg.blocks)
    (bid : Nat) (s : CfgState) :
    cfgStep (coldSplitCfg cfg) bid s = cfgStep cfg bid s := by
  unfold cfgStep coldSplitCfg; dsimp only; rw [lookupBlock_coldSplit_eq h bid]

/-- Theorem 23 (Full Execution Equivalence): Under `UniqueBlockIds`, `coldSplitCfg` produces
    the identical `CfgOutcome` for every fuel bound, starting block, and state. -/
theorem cfgRun_coldSplit_eq {cfg : Cfg} (h : UniqueBlockIds cfg.blocks)
    (fuel bid : Nat) (s : CfgState) :
    cfgRun (coldSplitCfg cfg) fuel bid s = cfgRun cfg fuel bid s := by
  induction fuel generalizing bid s with
  | zero => rfl
  | succ k ih =>
    unfold cfgRun; rw [cfgStep_coldSplit_eq h bid s]
    cases cfgStep cfg bid s with
    | done out => rfl
    | next nextBid nextState => exact ih nextBid nextState

/-- Static directed CFG edge relation between block IDs. -/
def CfgEdge (cfg : Cfg) (u v : Nat) : Prop :=
  ∃ b, lookupBlock cfg.blocks u = some b ∧
    match b.term with
    | .jmp tgt => v = tgt
    | .br _ tTgt fTgt => v = tTgt ∨ v = fTgt
    | .ret _ => False
    | .trap _ => False

/-- Reflexive-transitive control-flow reachability in a CFG. -/
inductive Reachable (cfg : Cfg) : Nat → Nat → Prop where
  | refl (u : Nat) : Reachable cfg u u
  | step {u w v : Nat} (hedge : CfgEdge cfg u w) (hrest : Reachable cfg w v) : Reachable cfg u v

/-- Theorem 24: Under `UniqueBlockIds`, `coldSplitCfg` preserves all static CFG edges. -/
theorem cfgEdge_coldSplit_iff {cfg : Cfg} (h : UniqueBlockIds cfg.blocks) (u v : Nat) :
    CfgEdge (coldSplitCfg cfg) u v ↔ CfgEdge cfg u v := by
  unfold CfgEdge coldSplitCfg; dsimp only; rw [lookupBlock_coldSplit_eq h u]

/-- Theorem 25 (Identical Control-Flow Reachability): Under `UniqueBlockIds`, a block `v` is
    reachable from `u` in `coldSplitCfg cfg` iff it is reachable from `u` in `cfg`. -/
theorem reachable_coldSplit_iff {cfg : Cfg} (h : UniqueBlockIds cfg.blocks) (u v : Nat) :
    Reachable (coldSplitCfg cfg) u v ↔ Reachable cfg u v := by
  constructor
  · intro hr
    induction hr with
    | refl x => exact Reachable.refl x
    | step hedge _ ih => exact Reachable.step ((cfgEdge_coldSplit_iff h _ _).mp hedge) ih
  · intro hr
    induction hr with
    | refl x => exact Reachable.refl x
    | step hedge _ ih => exact Reachable.step ((cfgEdge_coldSplit_iff h _ _).mpr hedge) ih

private theorem hotBlocks_coldBlocks_nil (bs : List Block) : hotBlocks (coldBlocks bs) = [] := by
  induction bs with
  | nil => rfl
  | cons b rest ih => unfold hotBlocks coldBlocks at ih ⊢; cases ht : b.temp <;> simp [ht, ih]

private theorem coldBlocks_hotBlocks_nil (bs : List Block) : coldBlocks (hotBlocks bs) = [] := by
  induction bs with
  | nil => rfl
  | cons b rest ih => unfold hotBlocks coldBlocks at ih ⊢; cases ht : b.temp <;> simp [ht, ih]

private theorem hotBlocks_idempotent (bs : List Block) : hotBlocks (hotBlocks bs) = hotBlocks bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih => unfold hotBlocks at ih ⊢; cases ht : b.temp <;> simp [ht, ih]

private theorem coldBlocks_idempotent (bs : List Block) : coldBlocks (coldBlocks bs) = coldBlocks bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih => unfold coldBlocks at ih ⊢; cases ht : b.temp <;> simp [ht, ih]

/-- Theorem 26 (Idempotence): Applying `coldSplitCfg` twice yields the exact same CFG. -/
theorem coldSplitCfg_idempotent (cfg : Cfg) :
    coldSplitCfg (coldSplitCfg cfg) = coldSplitCfg cfg := by
  unfold coldSplitCfg coldSplitBlocks
  congr 1
  simp only [hotBlocks, coldBlocks, List.filter_append]
  have h1 := hotBlocks_idempotent cfg.blocks
  have h2 := hotBlocks_coldBlocks_nil cfg.blocks
  have h3 := coldBlocks_hotBlocks_nil cfg.blocks
  have h4 := coldBlocks_idempotent cfg.blocks
  unfold hotBlocks at h1 h2 h3
  unfold coldBlocks at h2 h3 h4
  rw [h1, h2, h3, h4, List.append_nil, List.nil_append]

/-! ## 4. Combined V13 Vector+ColdSplit Soundness & Negative Counterexamples -/

/-- Decidable check whether every element pair `(xs[i], ys[i])` satisfies `noOverflow`. -/
def allNoOverflowB (op : I64Op) (xs ys : List Int) : Bool :=
  decide (xs.length = ys.length) &&
    (List.range xs.length).all fun i =>
      let x := xs.getD i 0
      let y := ys.getD i 0
      let r := evalExact op x y
      decide (I64_MIN ≤ x ∧ x ≤ I64_MAX ∧ I64_MIN ≤ y ∧ y ≤ I64_MAX ∧ I64_MIN ≤ r ∧ r ≤ I64_MAX)

private theorem allNoOverflowB_eq_true_iff (op : I64Op) (xs ys : List Int) :
    allNoOverflowB op xs ys = true ↔ ArrayNoOverflow op xs ys := by
  unfold allNoOverflowB ArrayNoOverflow noOverflow inI64Range
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun i hi => ?_⟩
    have h := hall i hi
    exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun i hi => ?_⟩
    have h := hall i hi
    exact ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩

/-- Reference unoptimized scalar CFG with an interleaved cold overflow trap block (`id = 3`). -/
def scalarRefCfg (op : I64Op) (xs ys : List Int) : Cfg :=
  { entry := 0
  , blocks :=
    [ { id := 0, temp := .hot,  body := id, term := .br (fun _ => allNoOverflowB op xs ys) 1 3 }
    , { id := 3, temp := .cold, body := id, term := .trap 1 }
    , { id := 1, temp := .hot,  body := fun s => { s with regs := scalarExec op xs ys }, term := .jmp 2 }
    , { id := 2, temp := .hot,  body := id, term := .ret (fun s => scalarSumPrefix s.regs s.regs.length) } ] }

/-- V13 vectorized CFG before cold splitting (still has interleaved cold block `id = 3`). -/
def v13PreSplitCfg (op : I64Op) (xs ys : List Int) : Cfg :=
  { entry := 0
  , blocks :=
    [ { id := 0, temp := .hot,  body := id, term := .br (fun _ => allNoOverflowB op xs ys) 1 3 }
    , { id := 3, temp := .cold, body := id, term := .trap 1 }
    , { id := 1, temp := .hot,  body := fun s => { s with regs := v13VecExec op xs ys }, term := .jmp 2 }
    , { id := 2, temp := .hot,  body := id, term := .ret (fun s => v13VecSumReduce s.regs) } ] }

/-- Final V13 CFG after both 4-wide Int64 vectorization and cold slowpath block reordering. -/
def v13OptCfg (op : I64Op) (xs ys : List Int) : Cfg :=
  coldSplitCfg (v13PreSplitCfg op xs ys)

private theorem v13PreSplitCfg_unique (op : I64Op) (xs ys : List Int) :
    UniqueBlockIds (v13PreSplitCfg op xs ys).blocks := by
  simp [UniqueBlockIds, v13PreSplitCfg]

/-- Theorem 27 (Combined V13 Fastpath Soundness): On bounded non-overflowing arrays, the
    vectorized + cold-split CFG returns the bit-exact scalar result and identical state. -/
theorem v13OptCfg_fastpath_sound {op : I64Op} {xs ys : List Int}
    (h : ArrayNoOverflow op xs ys) (s0 : CfgState) :
    cfgRun (v13OptCfg op xs ys) 4 0 s0 = cfgRun (scalarRefCfg op xs ys) 4 0 s0 := by
  unfold v13OptCfg
  rw [cfgRun_coldSplit_eq (v13PreSplitCfg_unique op xs ys)]
  have hb : allNoOverflowB op xs ys = true := (allNoOverflowB_eq_true_iff op xs ys).mpr h
  simp [cfgRun, cfgStep, v13PreSplitCfg, scalarRefCfg, lookupBlock, hb]
  rw [v13VecExec_eq_scalarExec_of_noOverflow h, v13VecSumReduce_eq_scalarSum]
  exact ⟨rfl, rfl⟩

/-- Theorem 28 (Combined V13 Cold Slowpath Preservation): On overflowing or mismatched inputs,
    the vectorized + cold-split CFG hits the exact same cold slowpath trap as the scalar CFG. -/
theorem v13OptCfg_slowpath_preserved {op : I64Op} {xs ys : List Int}
    (hfail : ¬ ArrayNoOverflow op xs ys) (s0 : CfgState) :
    cfgRun (v13OptCfg op xs ys) 4 0 s0 = .trapped 1 s0 ∧
      cfgRun (scalarRefCfg op xs ys) 4 0 s0 = .trapped 1 s0 := by
  have hb : allNoOverflowB op xs ys = false := by
    cases hEq : allNoOverflowB op xs ys with
    | false => rfl
    | true => exact absurd ((allNoOverflowB_eq_true_iff op xs ys).mp hEq) hfail
  unfold v13OptCfg
  rw [cfgRun_coldSplit_eq (v13PreSplitCfg_unique op xs ys)]
  simp [cfgRun, cfgStep, v13PreSplitCfg, scalarRefCfg, lookupBlock, hb]

/-- Theorem 29 (Combined V13 Cold-Split Block Order): `v13OptCfg` places the 3 hot blocks
    `[0, 1, 2]` contiguously ahead of the cold slowpath block `[3]`. -/
theorem v13OptCfg_block_id_order (op : I64Op) (xs ys : List Int) :
    (v13OptCfg op xs ys).blocks.map Block.id = [0, 1, 2, 3] := by
  rfl

/-! ### Negative Counterexamples & Necessity of Preconditions -/

/-- Theorem 30 (Negative Counterexample — Int64 Addition Overflow): Without `noOverflow`,
    64-bit wrapping `add` wraps `I64_MAX + 1` to `I64_MIN` and diverges from exact `int` addition. -/
theorem counterexample_i64_add_overflow :
    inI64Range I64_MAX ∧ inI64Range 1 ∧
      evalWrap .add I64_MAX 1 ≠ evalExact .add I64_MAX 1 := by
  refine ⟨by unfold inI64Range I64_MIN I64_MAX; decide,
          by unfold inI64Range I64_MIN I64_MAX; decide,
          by decide⟩

/-- Theorem 31 (Negative Counterexample — Int64 Multiplication Overflow): Two in-range
    signed 64-bit operands (`2^32 * 2^32 = 2^64`) wrap to `0`, diverging from exact multiplication. -/
theorem counterexample_i64_mul_overflow :
    inI64Range (2 ^ 32) ∧
      evalWrap .mul (2 ^ 32) (2 ^ 32) ≠ evalExact .mul (2 ^ 32) (2 ^ 32) := by
  refine ⟨by unfold inI64Range I64_MIN I64_MAX; decide, by decide⟩

/-- Theorem 32 (Negative Counterexample — Missing Scalar Epilogue): Omitting the `n % 4`
    scalar epilogue on a 5-element array drops the 5th lane and breaks equivalence. -/
theorem counterexample_missing_epilogue_unsound :
    let xs : List Int := [1, 2, 3, 4, 5]
    let ys : List Int := [10, 20, 30, 40, 50]
    ArrayNoOverflow .add xs ys ∧
      vecMainBlocks .add xs ys (xs.length / 4) ≠ scalarExec .add xs ys := by
  refine ⟨⟨rfl, ?_⟩, by decide⟩
  intro i hi
  have hi5 : i < 5 := hi
  match i with
  | 0 | 1 | 2 | 3 | 4 => unfold noOverflow inI64Range I64_MIN I64_MAX evalExact; decide
  | i + 5 => omega

/-- Theorem 33 (Negative Counterexample — Duplicate Block IDs Break Cold Split):
    When `UniqueBlockIds` is violated (duplicate `id = 0` with `cold` before `hot`),
    `coldSplitCfg` reverses which block is selected and changes the return value (`99` vs `42`). -/
theorem counterexample_duplicate_block_id_breaks_coldSplit :
    let cfg : Cfg :=
      { entry := 0
      , blocks :=
        [ { id := 0, temp := .cold, body := id, term := .ret (fun _ => 99) }
        , { id := 0, temp := .hot,  body := id, term := .ret (fun _ => 42) } ] }
    let s0 : CfgState := { regs := [], flag := false }
    ¬ UniqueBlockIds cfg.blocks ∧
      cfgRun (coldSplitCfg cfg) 2 0 s0 ≠ cfgRun cfg 2 0 s0 := by
  refine ⟨by unfold UniqueBlockIds; decide, ?_⟩
  intro h
  simp [cfgRun, cfgStep, coldSplitCfg, coldSplitBlocks, hotBlocks, coldBlocks, lookupBlock] at h

/-- Minimal implicit-fallthrough block model where `.fallthrough` jumps to layout index `idx + 1`. -/
inductive FallthroughTerm where
  | fallthrough
  | ret (v : Int)
  deriving DecidableEq, Repr

structure FallthroughBlock where
  id : Nat
  temp : BlockTemp
  term : FallthroughTerm
  deriving DecidableEq, Repr

/-- Execute a fallthrough-layout block list by positional index. -/
def runFallthrough (bs : List FallthroughBlock) : Nat → Nat → Option Int
  | 0, _ => none
  | fuel + 1, idx =>
    match bs[idx]? with
    | none => none
    | some b =>
      match b.term with
      | .ret v => some v
      | .fallthrough => runFallthrough bs fuel (idx + 1)

/-- Theorem 34 (Negative Counterexample — Implicit Fallthrough Breaks Reordering):
    Moving a cold block out-of-line without explicit jump targets changes control-flow
    reachability and changes the returned value (`some 10` vs `some 20`). -/
theorem counterexample_implicit_fallthrough_breaks_reorder :
    let orig : List FallthroughBlock :=
      [ { id := 0, temp := .hot,  term := .fallthrough }
      , { id := 1, temp := .cold, term := .ret 10 }
      , { id := 2, temp := .hot,  term := .ret 20 } ]
    let reordered : List FallthroughBlock :=
      orig.filter (fun b => b.temp == .hot) ++ orig.filter (fun b => b.temp == .cold)
    runFallthrough orig 4 0 = some 10 ∧
      runFallthrough reordered 4 0 = some 20 ∧
      runFallthrough reordered 4 0 ≠ runFallthrough orig 4 0 := by
  decide

end IrOptV13SimdInt64ColdSplitSound
