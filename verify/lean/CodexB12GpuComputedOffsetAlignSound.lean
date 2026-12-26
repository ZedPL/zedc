/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  Codex B12 GPU Computed-Offset Memory Access Alignment Soundness

  Formalizes and machine-proves that the GPU memory access alignment check over
  `base + dyn_offset + disp` guarantees natural element alignment (non-negative
  effective address divisible by `elem.alignBytes`) for all non-negative aligned
  bases, dynamically computed offsets, and static displacements, while rejecting
  misaligned, negative, or opaque accesses fail-closed.

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexB12GpuComputedOffsetAlignSound.lean
-/

namespace ZedVerify.CodexB12GpuComputedOffsetAlignSound

/-! ## Section 1: GPU Element Types, Natural Alignment & Address Spaces -/

/-- GPU memory element types with their natural power-of-two byte alignments. -/
inductive ElemType where
  | i8
  | i16
  | i32
  | f32
  | i64
  | f64
  | v128
  deriving Repr, DecidableEq

/-- Natural byte alignment required by GPU hardware for each element type. -/
def ElemType.alignBytes : ElemType → Nat
  | .i8   => 1
  | .i16  => 2
  | .i32  => 4
  | .f32  => 4
  | .i64  => 8
  | .f64  => 8
  | .v128 => 16

theorem ElemType.alignBytes_pos (e : ElemType) : 0 < e.alignBytes := by
  cases e <;> decide

theorem ElemType.alignBytes_ne_zero (e : ElemType) : e.alignBytes ≠ 0 := by
  cases e <;> decide

theorem ElemType.alignBytes_dvd_16 (e : ElemType) : e.alignBytes ∣ 16 := by
  cases e <;> decide

/-- GPU address spaces targeted by memory instructions. -/
inductive AddrSpace where
  | global
  | shared
  | localMem
  | constant
  deriving Repr, DecidableEq

/-- Effective byte address computed by a GPU memory access `base + dyn_offset + disp`. -/
def effectiveAddr (base dynOffset disp : Int) : Int :=
  base + dynOffset + disp

/-- Natural alignment predicate: the effective byte address is non-negative and
    evenly divisible by `align`. -/
def NaturalAligned (addr : Int) (align : Nat) : Prop :=
  0 ≤ addr ∧ (align : Int) ∣ addr

/-! ## Section 2: Concrete GPU Memory Access Operational Semantics -/

/-- Outcome of an alignment-checked GPU hardware memory access. -/
inductive AlignExecResult where
  | ok (byteAddr : Nat)
  | trapNegative (rawAddr : Int)
  | trapMisaligned (byteAddr : Nat) (reqAlign : Nat)
  deriving Repr, DecidableEq

/-- Outcome of a full bounds-and-alignment-checked GPU memory access. -/
inductive MemExecResult where
  | ok (space : AddrSpace) (byteAddr : Nat) (elem : ElemType)
  | trapNegative (rawAddr : Int)
  | trapMisaligned (byteAddr : Nat) (reqAlign : Nat)
  | trapOutOfBounds (byteAddr : Nat) (width : Nat) (bufSize : Nat)
  deriving Repr, DecidableEq

/-- Operational semantics of GPU hardware alignment checking on `base + dynOffset + disp`. -/
def execAlignedAccess (base dynOffset disp : Int) (elem : ElemType) : AlignExecResult :=
  let addr := effectiveAddr base dynOffset disp
  if addr < 0 then
    .trapNegative addr
  else
    let uaddr := addr.toNat
    let req := elem.alignBytes
    if uaddr % req == 0 then
      .ok uaddr
    else
      .trapMisaligned uaddr req

/-- Operational semantics of a bounded, aligned GPU memory access in `space`. -/
def execGpuMemAccess
    (space : AddrSpace) (base dynOffset disp : Int) (elem : ElemType) (bufSize : Nat) :
    MemExecResult :=
  let addr := effectiveAddr base dynOffset disp
  if addr < 0 then
    .trapNegative addr
  else
    let uaddr := addr.toNat
    let req := elem.alignBytes
    if uaddr % req == 0 then
      if uaddr + req ≤ bufSize then
        .ok space uaddr elem
      else
        .trapOutOfBounds uaddr req bufSize
    else
      .trapMisaligned uaddr req

/-! ## Section 3: Computed Dynamic Offset IR & Runtime Environment -/

/-- Runtime GPU thread/kernel scalar environment supplying parameter values
    (e.g., `tid.x`, `blockIdx.x`, loop induction variables), branch predicates,
    and opaque runtime values. -/
structure GpuEnv where
  param   : Nat → Int
  cond    : Nat → Bool
  unknown : Nat → Int

/-- Non-negativity invariant on runtime index parameters (`tid ≥ 0`, loop indices ≥ 0). -/
def NonNegEnv (env : GpuEnv) : Prop :=
  ∀ id : Nat, 0 ≤ env.param id

/-- Structured IR expressions for computing dynamic byte offsets `dyn_offset`. -/
inductive OffsetExpr where
  | const (c : Int)
  | param (id : Nat)
  | scale (e : OffsetExpr) (stride : Int)
  | shl (e : OffsetExpr) (shift : Nat)
  | add (e1 e2 : OffsetExpr)
  | select (condId : Nat) (eThen eElse : OffsetExpr)
  | alignDown (e : OffsetExpr) (modulus : Nat)
  | unknown (id : Nat)
  deriving Repr, DecidableEq

/-- Concrete operational evaluation of a dynamic offset expression `OffsetExpr`. -/
def evalOffset (env : GpuEnv) : OffsetExpr → Int
  | .const c => c
  | .param id => env.param id
  | .scale e stride => evalOffset env e * stride
  | .shl e shift => evalOffset env e * ((2 ^ shift : Nat) : Int)
  | .add e1 e2 => evalOffset env e1 + evalOffset env e2
  | .select condId eThen eElse =>
      if env.cond condId then evalOffset env eThen else evalOffset env eElse
  | .alignDown e modulus =>
      if modulus == 0 then evalOffset env e
      else ((modulus : Int) * (evalOffset env e / (modulus : Int)))
  | .unknown id => env.unknown id

/-! ## Section 4: Static Zero-Trust Alignment & Non-Negativity Analyzer -/

/-- Abstract domain summarizing non-negativity and guaranteed divisibility of a dynamic offset.
    Invariant:
      - `nonNeg = true → 0 ≤ evalOffset env e`
      - `(alignDiv : Int) ∣ evalOffset env e`
    Note: `alignDiv = 0` represents exact zero (`0 ∣ v ↔ v = 0`), which is divisible by
    every alignment `req` (`req ∣ 0`). `alignDiv = 1` represents arbitrary integer alignment. -/
structure OffsetSummary where
  nonNeg   : Bool
  alignDiv : Nat
  deriving Repr, DecidableEq

/-- Bottom-up static abstract interpreter for dynamic offset expressions. -/
def analyzeOffset : OffsetExpr → OffsetSummary
  | .const c =>
      { nonNeg := decide (0 ≤ c), alignDiv := c.natAbs }
  | .param _ =>
      { nonNeg := true, alignDiv := 1 }
  | .scale e stride =>
      let s := analyzeOffset e
      { nonNeg := s.nonNeg && decide (0 ≤ stride),
        alignDiv := s.alignDiv * stride.natAbs }
  | .shl e shift =>
      let s := analyzeOffset e
      { nonNeg := s.nonNeg,
        alignDiv := s.alignDiv * (2 ^ shift) }
  | .add e1 e2 =>
      let s1 := analyzeOffset e1
      let s2 := analyzeOffset e2
      { nonNeg := s1.nonNeg && s2.nonNeg,
        alignDiv := Nat.gcd s1.alignDiv s2.alignDiv }
  | .select _ eThen eElse =>
      let s1 := analyzeOffset eThen
      let s2 := analyzeOffset eElse
      { nonNeg := s1.nonNeg && s2.nonNeg,
        alignDiv := Nat.gcd s1.alignDiv s2.alignDiv }
  | .alignDown e modulus =>
      if modulus == 0 then
        { nonNeg := false, alignDiv := 1 }
      else
        let s := analyzeOffset e
        { nonNeg := s.nonNeg, alignDiv := modulus }
  | .unknown _ =>
      { nonNeg := false, alignDiv := 1 }

/-- Static check that `base` is non-negative and aligned to `reqAlign`. -/
def checkBaseAligned (base : Int) (reqAlign : Nat) : Bool :=
  decide (0 ≤ base) && decide ((reqAlign : Int) ∣ base)

/-- Static check that `dynExpr` is guaranteed non-negative and a multiple of `reqAlign`. -/
def checkOffsetAligned (dynExpr : OffsetExpr) (reqAlign : Nat) : Bool :=
  let s := analyzeOffset dynExpr
  s.nonNeg && decide (reqAlign ∣ s.alignDiv)

/-- Static check that static displacement `disp` is non-negative and aligned to `reqAlign`. -/
def checkDispAligned (disp : Int) (reqAlign : Nat) : Bool :=
  decide (0 ≤ disp) && decide ((reqAlign : Int) ∣ disp)

/-- Complete static GPU memory access alignment gate over `base + dyn_offset + disp`. -/
def checkGpuAccessAlign
    (base : Int) (dynExpr : OffsetExpr) (disp : Int) (elem : ElemType) : Bool :=
  let req := elem.alignBytes
  checkBaseAligned base req &&
  checkOffsetAligned dynExpr req &&
  checkDispAligned disp req

/-! ## Section 5: Core Integer Divisibility & Non-Negativity Lemmas -/

private theorem natAbs_dvd_self (c : Int) : (c.natAbs : Int) ∣ c := by
  cases c with
  | ofNat n =>
      exact ⟨1, by simp⟩
  | negSucc n =>
      exact ⟨-1, by omega⟩

private theorem int_mul_dvd_mul {a b c d : Int} (h1 : a ∣ b) (h2 : c ∣ d) :
    (a * c) ∣ (b * d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 * k2, ?_⟩
  rw [hk1, hk2]
  calc
    a * k1 * (c * k2) = a * (k1 * (c * k2)) := Int.mul_assoc a k1 (c * k2)
    _ = a * (c * (k1 * k2)) := by rw [Int.mul_left_comm k1 c k2]
    _ = (a * c) * (k1 * k2) := (Int.mul_assoc a c (k1 * k2)).symm

private theorem int_dvd_add {a b c : Int} (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ (b + c) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 + k2, ?_⟩
  rw [hk1, hk2, Int.mul_add]

private theorem int_dvd_trans {a b c : Int} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 * k2, ?_⟩
  rw [hk2, hk1, Int.mul_assoc]

private theorem nat_dvd_to_int {m n : Nat} (h : m ∣ n) : (m : Int) ∣ (n : Int) := by
  rcases h with ⟨k, hk⟩
  refine ⟨(k : Int), ?_⟩
  rw [hk, Int.natCast_mul]

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change 0 ≤ ((m * n : Nat) : Int)
          exact Int.natCast_nonneg (m * n)
      | negSucc _ => omega
  | negSucc _ => omega

private theorem int_nat_mul_negSucc_lt_zero {a : Nat} (ha : 0 < a) (m : Nat) :
    (a : Int) * Int.negSucc m < 0 := by
  have h1 : (a : Int) * Int.negSucc m = -((a * (m + 1) : Nat) : Int) := by
    rw [Int.negSucc_eq, Int.mul_neg]
    simp [Int.natCast_mul, Int.natCast_add]
  rw [h1]
  have hpos : 0 < a * (m + 1) := Nat.mul_pos ha (Nat.succ_pos m)
  omega

private theorem natural_aligned_toNat_mod_zero
    {addr : Int} {align : Nat} (hnn : 0 ≤ addr) (hdvd : (align : Int) ∣ addr) :
    addr.toNat % align = 0 := by
  rcases hdvd with ⟨k, hk⟩
  cases addr with
  | ofNat n =>
      cases k with
      | ofNat m =>
          have hnat : n = align * m := by
            have hcast : (n : Int) = ((align * m : Nat) : Int) := by
              rw [Int.natCast_mul]
              exact hk
            exact Int.ofNat.inj hcast
          change n % align = 0
          simp [hnat]
      | negSucc m =>
          cases align with
          | zero =>
              simp at hk
              simp [hk]
          | succ a =>
              have hlt : ((a + 1 : Nat) : Int) * Int.negSucc m < 0 :=
                int_nat_mul_negSucc_lt_zero (Nat.succ_pos a) m
              have hnn' : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
              rw [hk] at hnn'
              omega
  | negSucc _ => omega

/-! ## Section 6: Positive Soundness Theorems -/

/-- **Theorem 1 (Abstract Interpreter Soundness)**:
    Under `NonNegEnv env`, `analyzeOffset e` soundly over-approximates both non-negativity
    and divisibility of `evalOffset env e` for every `OffsetExpr`. -/
theorem analyzeOffset_sound (env : GpuEnv) (henv : NonNegEnv env) (e : OffsetExpr) :
    ((analyzeOffset e).nonNeg = true → 0 ≤ evalOffset env e) ∧
    (((analyzeOffset e).alignDiv : Int) ∣ evalOffset env e) := by
  induction e with
  | const c =>
      constructor
      · intro hnn
        simp only [analyzeOffset, decide_eq_true_eq] at hnn
        exact hnn
      · simp only [analyzeOffset, evalOffset]
        exact natAbs_dvd_self c
  | param id =>
      constructor
      · intro _
        exact henv id
      · simp only [analyzeOffset, evalOffset]
        exact ⟨env.param id, by omega⟩
  | scale e stride ih =>
      rcases ih with ⟨ih_nn, ih_dvd⟩
      constructor
      · intro hnn
        simp only [analyzeOffset, Bool.and_eq_true, decide_eq_true_eq] at hnn
        simp only [evalOffset]
        exact int_mul_nonneg (ih_nn hnn.1) hnn.2
      · simp only [analyzeOffset, evalOffset, Int.natCast_mul]
        exact int_mul_dvd_mul ih_dvd (natAbs_dvd_self stride)
  | shl e shift ih =>
      rcases ih with ⟨ih_nn, ih_dvd⟩
      constructor
      · intro hnn
        simp only [analyzeOffset] at hnn
        simp only [evalOffset]
        exact int_mul_nonneg (ih_nn hnn) (Int.natCast_nonneg (2 ^ shift))
      · simp only [analyzeOffset, evalOffset, Int.natCast_mul]
        exact int_mul_dvd_mul ih_dvd ⟨1, (Int.mul_one _).symm⟩
  | add e1 e2 ih1 ih2 =>
      rcases ih1 with ⟨ih1_nn, ih1_dvd⟩
      rcases ih2 with ⟨ih2_nn, ih2_dvd⟩
      constructor
      · intro hnn
        simp only [analyzeOffset, Bool.and_eq_true] at hnn
        simp only [evalOffset]
        have h1 := ih1_nn hnn.1
        have h2 := ih2_nn hnn.2
        omega
      · simp only [analyzeOffset, evalOffset]
        have hg1 : ((Nat.gcd (analyzeOffset e1).alignDiv (analyzeOffset e2).alignDiv : Nat) : Int) ∣
            ((analyzeOffset e1).alignDiv : Int) :=
          nat_dvd_to_int (Nat.gcd_dvd_left _ _)
        have hg2 : ((Nat.gcd (analyzeOffset e1).alignDiv (analyzeOffset e2).alignDiv : Nat) : Int) ∣
            ((analyzeOffset e2).alignDiv : Int) :=
          nat_dvd_to_int (Nat.gcd_dvd_right _ _)
        exact int_dvd_add (int_dvd_trans hg1 ih1_dvd) (int_dvd_trans hg2 ih2_dvd)
  | select condId eThen eElse ih1 ih2 =>
      rcases ih1 with ⟨ih1_nn, ih1_dvd⟩
      rcases ih2 with ⟨ih2_nn, ih2_dvd⟩
      constructor
      · intro hnn
        simp only [analyzeOffset, Bool.and_eq_true] at hnn
        simp only [evalOffset]
        split
        · exact ih1_nn hnn.1
        · exact ih2_nn hnn.2
      · simp only [analyzeOffset, evalOffset]
        have hg1 : ((Nat.gcd (analyzeOffset eThen).alignDiv (analyzeOffset eElse).alignDiv : Nat) : Int) ∣
            ((analyzeOffset eThen).alignDiv : Int) :=
          nat_dvd_to_int (Nat.gcd_dvd_left _ _)
        have hg2 : ((Nat.gcd (analyzeOffset eThen).alignDiv (analyzeOffset eElse).alignDiv : Nat) : Int) ∣
            ((analyzeOffset eElse).alignDiv : Int) :=
          nat_dvd_to_int (Nat.gcd_dvd_right _ _)
        split
        · exact int_dvd_trans hg1 ih1_dvd
        · exact int_dvd_trans hg2 ih2_dvd
  | alignDown e modulus ih =>
      rcases ih with ⟨ih_nn, _⟩
      by_cases hm : modulus = 0
      · subst hm
        constructor
        · intro hnn
          simp [analyzeOffset] at hnn
        · simp only [analyzeOffset, beq_self_eq_true, ↓reduceIte]
          exact ⟨evalOffset env (.alignDown e 0), by omega⟩
      · have hm_beq : (modulus == 0) = false := beq_false_of_ne hm
        constructor
        · intro hnn
          simp only [analyzeOffset, hm_beq, Bool.false_eq_true, ↓reduceIte] at hnn
          simp only [evalOffset, hm_beq, Bool.false_eq_true, ↓reduceIte]
          have hnn_e := ih_nn hnn
          exact int_mul_nonneg (Int.natCast_nonneg modulus)
            (Int.ediv_nonneg hnn_e (Int.natCast_nonneg modulus))
        · simp only [analyzeOffset, evalOffset, hm_beq, Bool.false_eq_true, ↓reduceIte]
          exact ⟨evalOffset env e / (modulus : Int), rfl⟩
  | unknown id =>
      constructor
      · intro hnn
        simp [analyzeOffset] at hnn
      · simp only [analyzeOffset, evalOffset]
        exact ⟨env.unknown id, by omega⟩

/-- **Theorem 2 (Core Algebraic Natural-Alignment Soundness)**:
    For any non-negative `base`, `dynOffset`, and `disp` that are each divisible by `align`,
    the effective address `base + dynOffset + disp` is non-negative, divisible by `align`,
    and satisfies `(effectiveAddr base dynOffset disp).toNat % align = 0`. -/
theorem effectiveAddr_natural_align_sound
    (base dynOffset disp : Int) (align : Nat)
    (hbase_nn : 0 ≤ base) (hdyn_nn : 0 ≤ dynOffset) (hdisp_nn : 0 ≤ disp)
    (hbase_dvd : (align : Int) ∣ base)
    (hdyn_dvd : (align : Int) ∣ dynOffset)
    (hdisp_dvd : (align : Int) ∣ disp) :
    NaturalAligned (effectiveAddr base dynOffset disp) align ∧
    (effectiveAddr base dynOffset disp).toNat % align = 0 := by
  have haddr_nn : 0 ≤ effectiveAddr base dynOffset disp := by
    unfold effectiveAddr
    omega
  have haddr_dvd : (align : Int) ∣ effectiveAddr base dynOffset disp := by
    unfold effectiveAddr
    exact int_dvd_add (int_dvd_add hbase_dvd hdyn_dvd) hdisp_dvd
  exact ⟨⟨haddr_nn, haddr_dvd⟩, natural_aligned_toNat_mod_zero haddr_nn haddr_dvd⟩

/-- **Theorem 3 (Static Gate Soundness)**:
    If `NonNegEnv env` and `checkGpuAccessAlign base dynExpr disp elem = true`, then
    the computed effective address `base + evalOffset env dynExpr + disp` is naturally
    aligned to `elem.alignBytes`. -/
theorem checkGpuAccessAlign_sound
    (env : GpuEnv) (henv : NonNegEnv env)
    (base : Int) (dynExpr : OffsetExpr) (disp : Int) (elem : ElemType)
    (hchk : checkGpuAccessAlign base dynExpr disp elem = true) :
    NaturalAligned (effectiveAddr base (evalOffset env dynExpr) disp) elem.alignBytes ∧
    (effectiveAddr base (evalOffset env dynExpr) disp).toNat % elem.alignBytes = 0 := by
  simp only [checkGpuAccessAlign, checkBaseAligned, checkOffsetAligned, checkDispAligned,
    Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hbase_nn, hbase_dvd⟩, ⟨hoff_nn, hoff_dvd⟩⟩, ⟨hdisp_nn, hdisp_dvd⟩⟩
  have hana := analyzeOffset_sound env henv dynExpr
  have hdyn_nn : 0 ≤ evalOffset env dynExpr := hana.1 hoff_nn
  have hdyn_dvd : (elem.alignBytes : Int) ∣ evalOffset env dynExpr :=
    int_dvd_trans (nat_dvd_to_int hoff_dvd) hana.2
  exact effectiveAddr_natural_align_sound
    base (evalOffset env dynExpr) disp elem.alignBytes
    hbase_nn hdyn_nn hdisp_nn hbase_dvd hdyn_dvd hdisp_dvd

/-- **Theorem 4 (Operational Alignment-Trap Freedom)**:
    Any GPU memory access passing `checkGpuAccessAlign` under a non-negative environment
    executes without negative-address or misalignment traps in `execAlignedAccess`. -/
theorem execAlignedAccess_no_fault
    (env : GpuEnv) (henv : NonNegEnv env)
    (base : Int) (dynExpr : OffsetExpr) (disp : Int) (elem : ElemType)
    (hchk : checkGpuAccessAlign base dynExpr disp elem = true) :
    execAlignedAccess base (evalOffset env dynExpr) disp elem =
      .ok (effectiveAddr base (evalOffset env dynExpr) disp).toNat := by
  have hsound := checkGpuAccessAlign_sound env henv base dynExpr disp elem hchk
  have hnn : 0 ≤ effectiveAddr base (evalOffset env dynExpr) disp := hsound.1.1
  have hmod : (effectiveAddr base (evalOffset env dynExpr) disp).toNat % elem.alignBytes = 0 :=
    hsound.2
  have hnotlt : ¬ (effectiveAddr base (evalOffset env dynExpr) disp < 0) := by omega
  unfold execAlignedAccess
  simp only [hnotlt, ↓reduceIte, hmod, beq_self_eq_true]

/-- **Theorem 5 (Full Bounded GPU Memory Access Soundness)**:
    Any GPU memory access passing `checkGpuAccessAlign` whose effective address plus
    element width fits within `bufSize` succeeds cleanly in `execGpuMemAccess`. -/
theorem execGpuMemAccess_inbounds_ok
    (env : GpuEnv) (henv : NonNegEnv env)
    (space : AddrSpace) (base : Int) (dynExpr : OffsetExpr) (disp : Int)
    (elem : ElemType) (bufSize : Nat)
    (hchk : checkGpuAccessAlign base dynExpr disp elem = true)
    (hbounds : (effectiveAddr base (evalOffset env dynExpr) disp).toNat + elem.alignBytes ≤ bufSize) :
    execGpuMemAccess space base (evalOffset env dynExpr) disp elem bufSize =
      .ok space (effectiveAddr base (evalOffset env dynExpr) disp).toNat elem := by
  have hsound := checkGpuAccessAlign_sound env henv base dynExpr disp elem hchk
  have hnn : 0 ≤ effectiveAddr base (evalOffset env dynExpr) disp := hsound.1.1
  have hmod : (effectiveAddr base (evalOffset env dynExpr) disp).toNat % elem.alignBytes = 0 :=
    hsound.2
  have hnotlt : ¬ (effectiveAddr base (evalOffset env dynExpr) disp < 0) := by omega
  unfold execGpuMemAccess
  simp only [hnotlt, ↓reduceIte, hmod, beq_self_eq_true, hbounds]

/-- **Theorem 6 (Sub-Alignment Monotonicity)**:
    If an access passes `checkGpuAccessAlign` for a wider element type `elemWide`,
    it automatically passes `checkGpuAccessAlign` (and is naturally aligned) for any
    narrower element type `elemNarrow` whose alignment divides `elemWide.alignBytes`
    (e.g., `v128 → f64 → f32 → i16 → i8`). -/
theorem subalignment_monotonicity
    (base : Int) (dynExpr : OffsetExpr) (disp : Int)
    (elemWide elemNarrow : ElemType)
    (hdvd : elemNarrow.alignBytes ∣ elemWide.alignBytes)
    (hchk : checkGpuAccessAlign base dynExpr disp elemWide = true) :
    checkGpuAccessAlign base dynExpr disp elemNarrow = true := by
  simp only [checkGpuAccessAlign, checkBaseAligned, checkOffsetAligned, checkDispAligned,
    Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
  rcases hchk with ⟨⟨⟨hbase_nn, hbase_dvd⟩, ⟨hoff_nn, hoff_dvd⟩⟩, ⟨hdisp_nn, hdisp_dvd⟩⟩
  have hdvd_int : (elemNarrow.alignBytes : Int) ∣ (elemWide.alignBytes : Int) :=
    nat_dvd_to_int hdvd
  exact ⟨⟨⟨hbase_nn, int_dvd_trans hdvd_int hbase_dvd⟩,
          ⟨hoff_nn, Nat.dvd_trans hdvd hoff_dvd⟩⟩,
         ⟨hdisp_nn, int_dvd_trans hdvd_int hdisp_dvd⟩⟩

/-- **Theorem 7 (2D Strided GPU Tile Indexing Soundness)**:
    A 2D tiled GPU addressing pattern `base + (row * tileStride + col * elem.alignBytes) + disp`
    passes `checkGpuAccessAlign` and executes without alignment fault whenever `base`,
    `tileStride`, and `disp` are non-negative multiples of `elem.alignBytes`. -/
theorem tiled_2d_strided_access_sound
    (env : GpuEnv) (henv : NonNegEnv env)
    (base tileStride disp : Int) (rowId colId : Nat) (elem : ElemType)
    (hbase_nn : 0 ≤ base) (hbase_dvd : (elem.alignBytes : Int) ∣ base)
    (hstride_nn : 0 ≤ tileStride) (hstride_dvd : (elem.alignBytes : Int) ∣ tileStride)
    (hdisp_nn : 0 ≤ disp) (hdisp_dvd : (elem.alignBytes : Int) ∣ disp) :
    let dynExpr := OffsetExpr.add
      (.scale (.param rowId) tileStride)
      (.scale (.param colId) (elem.alignBytes : Int))
    checkGpuAccessAlign base dynExpr disp elem = true ∧
    execAlignedAccess base (evalOffset env dynExpr) disp elem =
      .ok (effectiveAddr base (evalOffset env dynExpr) disp).toNat := by
  intro dynExpr
  have hstride_nat : elem.alignBytes ∣ tileStride.natAbs := by
    rcases hstride_dvd with ⟨k, hk⟩
    cases tileStride with
    | ofNat n =>
        cases k with
        | ofNat m =>
            have hcast : (n : Int) = ((elem.alignBytes * m : Nat) : Int) := by
              rw [Int.natCast_mul]
              exact hk
            exact ⟨m, Int.ofNat.inj hcast⟩
        | negSucc m =>
            have hlt := int_nat_mul_negSucc_lt_zero elem.alignBytes_pos m
            omega
    | negSucc _ => omega
  have hchk : checkGpuAccessAlign base dynExpr disp elem = true := by
    simp only [dynExpr, checkGpuAccessAlign, checkBaseAligned, checkOffsetAligned,
      checkDispAligned, analyzeOffset, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hbase_nn, hbase_dvd⟩, ⟨⟨⟨trivial, hstride_nn⟩, ⟨trivial, by omega⟩⟩, ?_⟩⟩,
            ⟨hdisp_nn, hdisp_dvd⟩⟩
    exact decide_eq_true (Nat.dvd_gcd (by simpa using hstride_nat) (by simp))
  exact ⟨hchk, execAlignedAccess_no_fault env henv base dynExpr disp elem hchk⟩

/-- **Theorem 8 (Bit-Shift Thread Scaling Soundness)**:
    A shift-scaled thread offset `base + (tid << shift) + disp` passes `checkGpuAccessAlign`
    and executes without alignment fault whenever `elem.alignBytes ∣ 2 ^ shift`
    (e.g., `shift ≥ 2` for `f32`, `shift ≥ 3` for `f64`, `shift ≥ 4` for `v128`). -/
theorem shifted_thread_index_sound
    (env : GpuEnv) (henv : NonNegEnv env)
    (base disp : Int) (tidId shift : Nat) (elem : ElemType)
    (hbase_nn : 0 ≤ base) (hbase_dvd : (elem.alignBytes : Int) ∣ base)
    (hshift : elem.alignBytes ∣ 2 ^ shift)
    (hdisp_nn : 0 ≤ disp) (hdisp_dvd : (elem.alignBytes : Int) ∣ disp) :
    let dynExpr := OffsetExpr.shl (.param tidId) shift
    checkGpuAccessAlign base dynExpr disp elem = true ∧
    execAlignedAccess base (evalOffset env dynExpr) disp elem =
      .ok (effectiveAddr base (evalOffset env dynExpr) disp).toNat := by
  intro dynExpr
  have hchk : checkGpuAccessAlign base dynExpr disp elem = true := by
    simp only [dynExpr, checkGpuAccessAlign, checkBaseAligned, checkOffsetAligned,
      checkDispAligned, analyzeOffset, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hbase_nn, hbase_dvd⟩, ⟨trivial, ?_⟩⟩, ⟨hdisp_nn, hdisp_dvd⟩⟩
    simpa using hshift
  exact ⟨hchk, execAlignedAccess_no_fault env henv base dynExpr disp elem hchk⟩

/-- **Theorem 9 (Branchless Select Offset Alignment Preservation)**:
    If both arms of a conditional dynamic offset `select cond eThen eElse` pass
    `checkOffsetAligned`, then the `select` expression passes `checkOffsetAligned`
    and preserves natural alignment under any runtime predicate valuation. -/
theorem select_offset_alignment_preserved
    (condId : Nat) (eThen eElse : OffsetExpr) (reqAlign : Nat)
    (hThen : checkOffsetAligned eThen reqAlign = true)
    (hElse : checkOffsetAligned eElse reqAlign = true) :
    checkOffsetAligned (.select condId eThen eElse) reqAlign = true := by
  simp only [checkOffsetAligned, analyzeOffset, Bool.and_eq_true, decide_eq_true_eq] at hThen hElse ⊢
  exact ⟨⟨hThen.1, hElse.1⟩, decide_eq_true (Nat.dvd_gcd hThen.2 hElse.2)⟩

/-- **Theorem 10 (Runtime `alignDown` Rounding Soundness)**:
    Rounding any statically non-negative dynamic offset expression down to a multiple of
    `elem.alignBytes` passes `checkOffsetAligned` and guarantees natural alignment. -/
theorem alignDown_offset_sound
    (env : GpuEnv) (henv : NonNegEnv env)
    (base disp : Int) (e : OffsetExpr) (elem : ElemType)
    (hbase_nn : 0 ≤ base) (hbase_dvd : (elem.alignBytes : Int) ∣ base)
    (he_nn : (analyzeOffset e).nonNeg = true)
    (hdisp_nn : 0 ≤ disp) (hdisp_dvd : (elem.alignBytes : Int) ∣ disp) :
    let dynExpr := OffsetExpr.alignDown e elem.alignBytes
    checkGpuAccessAlign base dynExpr disp elem = true ∧
    execAlignedAccess base (evalOffset env dynExpr) disp elem =
      .ok (effectiveAddr base (evalOffset env dynExpr) disp).toNat := by
  intro dynExpr
  have hne : (elem.alignBytes == 0) = false := beq_false_of_ne elem.alignBytes_ne_zero
  have hchk : checkGpuAccessAlign base dynExpr disp elem = true := by
    simp only [dynExpr, checkGpuAccessAlign, checkBaseAligned, checkOffsetAligned,
      checkDispAligned, analyzeOffset, hne, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hbase_nn, hbase_dvd⟩, ⟨he_nn, Nat.dvd_refl _⟩⟩, ⟨hdisp_nn, hdisp_dvd⟩⟩
  exact ⟨hchk, execAlignedAccess_no_fault env henv base dynExpr disp elem hchk⟩

/-! ## Section 7: Fail-Closed Negative-Control Theorems -/

private def sampleEnv : GpuEnv :=
  { param   := fun id => if id == 0 then 1 else 3,
    cond    := fun _ => true,
    unknown := fun _ => -5 }

/-- **Negative Control 1 (Unaligned Static Displacement Rejected & Traps)**:
    A 4-byte displacement (`disp = 4`) on an 8-byte `f64` access fails `checkGpuAccessAlign`
    and traps with `.trapMisaligned` at runtime. -/
theorem neg_unaligned_disp_rejected_and_traps :
    let dynExpr := OffsetExpr.shl (.param 0) 3
    checkGpuAccessAlign 4096 dynExpr 4 .f64 = false ∧
    execAlignedAccess 4096 (evalOffset sampleEnv dynExpr) 4 .f64 =
      .trapMisaligned 4108 8 := by
  decide

/-- **Negative Control 2 (Unaligned Base Address Rejected & Traps)**:
    An unaligned base pointer (`base = 4098`) on a 4-byte `f32` access fails
    `checkGpuAccessAlign` and traps with `.trapMisaligned` at runtime. -/
theorem neg_unaligned_base_rejected_and_traps :
    let dynExpr := OffsetExpr.scale (.param 0) 4
    checkGpuAccessAlign 4098 dynExpr 0 .f32 = false ∧
    execAlignedAccess 4098 (evalOffset sampleEnv dynExpr) 0 .f32 =
      .trapMisaligned 4102 4 := by
  decide

/-- **Negative Control 3 (Unaligned Dynamic Stride Rejected & Traps)**:
    A dynamic stride of 6 bytes (`tid * 6`) on an 8-byte `i64` access fails
    `checkGpuAccessAlign` and traps with `.trapMisaligned` at `tid = 1`. -/
theorem neg_unaligned_dyn_stride_rejected_and_traps :
    let dynExpr := OffsetExpr.scale (.param 0) 6
    checkGpuAccessAlign 4096 dynExpr 0 .i64 = false ∧
    execAlignedAccess 4096 (evalOffset sampleEnv dynExpr) 0 .i64 =
      .trapMisaligned 4102 8 := by
  decide

/-- **Negative Control 4 (Negative Displacement Rejected Even When Divisible)**:
    A negative displacement (`disp = -8`) divides evenly by 8, yet `checkGpuAccessAlign`
    rejects it fail-closed because `base + dyn_offset + disp` can underflow below `0`
    and trigger `.trapNegative`. -/
theorem neg_negative_disp_rejected_and_traps :
    let dynExpr := OffsetExpr.const 0
    checkGpuAccessAlign 0 dynExpr (-8) .f64 = false ∧
    execAlignedAccess 0 (evalOffset sampleEnv dynExpr) (-8) .f64 =
      .trapNegative (-8) := by
  decide

/-- **Negative Control 5 (Negative Dynamic Stride Rejected & Traps)**:
    A negative dynamic stride (`tid * (-8)`) is rejected fail-closed by `checkGpuAccessAlign`
    and triggers `.trapNegative` at `base = 0, tid = 1`. -/
theorem neg_negative_stride_rejected_and_traps :
    let dynExpr := OffsetExpr.scale (.param 0) (-8)
    checkGpuAccessAlign 0 dynExpr 0 .f64 = false ∧
    execAlignedAccess 0 (evalOffset sampleEnv dynExpr) 0 .f64 =
      .trapNegative (-8) := by
  decide

/-- **Negative Control 6 (Opaque Unknown Offset Rejected Fail-Closed for All Element Types)**:
    `.unknown id` is unconditionally rejected by `checkGpuAccessAlign` for every `ElemType`
    (including 1-byte `i8` because non-negativity is unverified), and traps under `sampleEnv`. -/
theorem neg_unknown_offset_fail_closed (base disp : Int) (id : Nat) (elem : ElemType) :
    checkGpuAccessAlign base (.unknown id) disp elem = false ∧
    execAlignedAccess 0 (evalOffset sampleEnv (.unknown id)) 0 .i8 =
      .trapNegative (-5) := by
  constructor
  · simp [checkGpuAccessAlign, checkOffsetAligned, analyzeOffset]
  · simp [execAlignedAccess, effectiveAddr, evalOffset, sampleEnv]

/-- **Negative Control 7 (`alignDown` With Zero Modulus Fails Closed)**:
    `alignDown e 0` is rejected fail-closed by `checkGpuAccessAlign` for all bases,
    displacements, and element types. -/
theorem neg_alignDown_zero_fail_closed (base disp : Int) (e : OffsetExpr) (elem : ElemType) :
    checkGpuAccessAlign base (.alignDown e 0) disp elem = false := by
  simp [checkGpuAccessAlign, checkOffsetAligned, analyzeOffset]

/-- **Negative Control 8 (`NonNegEnv` Hypothesis Is Necessary)**:
    If the runtime environment violates `NonNegEnv` (e.g., `tid = -1`), an access that
    statically passes `checkGpuAccessAlign` can produce a negative address and trap. -/
theorem neg_nonneg_env_hypothesis_necessary :
    let badEnv : GpuEnv := { param := fun _ => -1, cond := fun _ => true, unknown := fun _ => 0 }
    let dynExpr := OffsetExpr.scale (.param 0) 8
    checkGpuAccessAlign 0 dynExpr 0 .f64 = true ∧
    ¬ NonNegEnv badEnv ∧
    execAlignedAccess 0 (evalOffset badEnv dynExpr) 0 .f64 = .trapNegative (-8) := by
  intro badEnv dynExpr
  refine ⟨by decide, ?_, by decide⟩
  intro hnn
  have h0 := hnn 0
  simp [badEnv] at h0

/-! ## Section 8: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.analyzeOffset_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms analyzeOffset_sound

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.effectiveAddr_natural_align_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms effectiveAddr_natural_align_sound

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.checkGpuAccessAlign_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkGpuAccessAlign_sound

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.execAlignedAccess_no_fault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms execAlignedAccess_no_fault

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.execGpuMemAccess_inbounds_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms execGpuMemAccess_inbounds_ok

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.subalignment_monotonicity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms subalignment_monotonicity

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.tiled_2d_strided_access_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tiled_2d_strided_access_sound

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.shifted_thread_index_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shifted_thread_index_sound

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.select_offset_alignment_preserved' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms select_offset_alignment_preserved

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.alignDown_offset_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alignDown_offset_sound

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.neg_unaligned_disp_rejected_and_traps' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms neg_unaligned_disp_rejected_and_traps

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.neg_unknown_offset_fail_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_unknown_offset_fail_closed

/--
info: 'ZedVerify.CodexB12GpuComputedOffsetAlignSound.neg_nonneg_env_hypothesis_necessary' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms neg_nonneg_env_hypothesis_necessary

end ZedVerify.CodexB12GpuComputedOffsetAlignSound
