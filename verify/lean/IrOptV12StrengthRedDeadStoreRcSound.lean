/-
  IrOptV12StrengthRedDeadStoreRcSound.lean
  Soundness of V12 Strength Reduction, IV Linearization & Dead Alloc RC Elimination.

  Zero-trust Lean 4.36 formalization (pure Lean 4 core + Init, zero external imports):
    1. Power-of-2 shift/mask strength reduction on non-negative integers (`*`, `tdiv`, `ediv`,
       `tmod`, `emod`, division-remainder reconstruction, chained shifts, IR rewrite soundness,
       and a negative-integer counterexample showing `0 ≤ x` is mandatory).
    2. Induction variable (IV) stride linearization by induction (closed form, `a * i_n + b`,
       power-of-2 scaled IVs, nested affine composition, 2D row-major stride linearization,
       non-negativity preservation, monotonicity, LFTR for `<`, `≤`, `=`, and negative-stride
       counterexample).
    3. Dead store & dead `alloc -> drop` RC elimination (small-step register/heap/RC semantics,
       well-formedness preservation, dead-store overwrite elimination, balanced `incRc -> decRc`
       cancellation, inductive `alloc -> stores* -> drop` and `alloc -> incRc^n -> stores* ->
       decRc^(n+1)` heap-identity theorems, block-level elimination soundness, and escaping-load
       counterexample).
    4. End-to-end V12 combined pipeline soundness across arbitrary loop iterations `n : Nat`.
-/

namespace IrOptV12StrengthRedDeadStoreRcSound

/-! ## 1. Power-of-2 Shift & Mask Strength Reduction on Non-Negative Integers -/

def pow2 (k : Nat) : Nat := 2 ^ k
def pow2Int (k : Nat) : Int := (2 ^ k : Nat)
def maskOf (k : Nat) : Nat := 2 ^ k - 1
def NonNeg (x : Int) : Prop := 0 ≤ x

theorem pow2_pos (k : Nat) : 0 < pow2 k := Nat.two_pow_pos k
theorem pow2Int_pos (k : Nat) : 0 < pow2Int k := by
  unfold pow2Int; have h := Nat.two_pow_pos k; omega
theorem pow2Int_ne_zero (k : Nat) : pow2Int k ≠ 0 := by
  have h := pow2Int_pos k; omega
theorem nat_mul_pow2_eq_shiftLeft (n k : Nat) : n * pow2 k = n <<< k :=
  (Nat.shiftLeft_eq n k).symm
theorem nat_div_pow2_eq_shiftRight (n k : Nat) : n / pow2 k = n >>> k :=
  (Nat.shiftRight_eq_div_pow n k).symm
theorem nat_mod_pow2_eq_land_mask (n k : Nat) : n % pow2 k = n &&& maskOf k :=
  (Nat.and_two_pow_sub_one_eq_mod n k).symm
theorem int_ofNat_toNat_of_nonneg {x : Int} (hx : NonNeg x) : (x.toNat : Int) = x :=
  Int.toNat_of_nonneg hx

/-- Multiplication of a non-negative integer by `2^k` equals unsigned left shift. -/
theorem int_nonneg_mul_pow2_eq_shiftLeft {x : Int} (hx : NonNeg x) (k : Nat) :
    x * pow2Int k = ((x.toNat <<< k : Nat) : Int) := by
  have hcast : (x.toNat : Int) = x := int_ofNat_toNat_of_nonneg hx
  rw [← hcast, pow2Int, Int.toNat_natCast, ← Int.natCast_mul, Nat.shiftLeft_eq]

/-- Truncating division `Int.tdiv` of a non-negative integer by `2^k` equals right shift. -/
theorem int_nonneg_tdiv_pow2_eq_shiftRight {x : Int} (hx : NonNeg x) (k : Nat) :
    Int.tdiv x (pow2Int k) = ((x.toNat >>> k : Nat) : Int) := by
  have hcast : (x.toNat : Int) = x := int_ofNat_toNat_of_nonneg hx
  rw [← hcast, pow2Int, Int.toNat_natCast, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
      ← Int.natCast_ediv, Nat.shiftRight_eq_div_pow]

/-- Euclidean division `/` of a non-negative integer by `2^k` equals right shift. -/
theorem int_nonneg_ediv_pow2_eq_shiftRight {x : Int} (hx : NonNeg x) (k : Nat) :
    x / pow2Int k = ((x.toNat >>> k : Nat) : Int) := by
  have hcast : (x.toNat : Int) = x := int_ofNat_toNat_of_nonneg hx
  rw [← hcast, pow2Int, Int.toNat_natCast, ← Int.natCast_ediv, Nat.shiftRight_eq_div_pow]

/-- Truncating remainder `Int.tmod` of a non-negative integer by `2^k` equals bitwise AND with `2^k - 1`. -/
theorem int_nonneg_tmod_pow2_eq_land_mask {x : Int} (hx : NonNeg x) (k : Nat) :
    Int.tmod x (pow2Int k) = ((x.toNat &&& maskOf k : Nat) : Int) := by
  have hcast : (x.toNat : Int) = x := int_ofNat_toNat_of_nonneg hx
  rw [← hcast, pow2Int, Int.toNat_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _),
      ← Int.natCast_emod, maskOf, Nat.and_two_pow_sub_one_eq_mod]

/-- Euclidean remainder `%` of a non-negative integer by `2^k` equals bitwise AND with `2^k - 1`. -/
theorem int_nonneg_emod_pow2_eq_land_mask {x : Int} (hx : NonNeg x) (k : Nat) :
    x % pow2Int k = ((x.toNat &&& maskOf k : Nat) : Int) := by
  have hcast : (x.toNat : Int) = x := int_ofNat_toNat_of_nonneg hx
  rw [← hcast, pow2Int, Int.toNat_natCast, ← Int.natCast_emod, maskOf,
      Nat.and_two_pow_sub_one_eq_mod]

/-- Strength-reduced quotient and remainder reconstruct `x` exactly. -/
theorem int_nonneg_shift_mask_reconstruct {x : Int} (hx : NonNeg x) (k : Nat) :
    ((x.toNat >>> k : Nat) : Int) * pow2Int k + ((x.toNat &&& maskOf k : Nat) : Int) = x := by
  have hnat : (x.toNat / 2 ^ k) * 2 ^ k + x.toNat % 2 ^ k = x.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod x.toNat (2 ^ k)
  rw [Nat.shiftRight_eq_div_pow, maskOf, Nat.and_two_pow_sub_one_eq_mod, pow2Int,
      ← Int.natCast_mul, ← Int.natCast_add, hnat]
  exact int_ofNat_toNat_of_nonneg hx

/-- Strength-reduced remainder satisfies `0 ≤ (x &&& (2^k - 1)) < 2^k`. -/
theorem int_nonneg_mask_bounds {x : Int} (_hx : NonNeg x) (k : Nat) :
    0 ≤ ((x.toNat &&& maskOf k : Nat) : Int) ∧
      ((x.toNat &&& maskOf k : Nat) : Int) < pow2Int k := by
  exact ⟨Int.natCast_nonneg _, by rw [maskOf, Nat.and_two_pow_sub_one_eq_mod, pow2Int]; exact Int.ofNat_lt.mpr (Nat.mod_lt x.toNat (Nat.two_pow_pos k))⟩

/-- Chained power-of-2 multiplications collapse into a single left shift by `k1 + k2`. -/
theorem int_nonneg_mul_pow2_compose {x : Int} (hx : NonNeg x) (k1 k2 : Nat) :
    (x * pow2Int k1) * pow2Int k2 = ((x.toNat <<< (k1 + k2) : Nat) : Int) := by
  have hx1 : NonNeg (x * pow2Int k1) := by
    rw [int_nonneg_mul_pow2_eq_shiftLeft hx k1]; exact Int.natCast_nonneg _
  rw [int_nonneg_mul_pow2_eq_shiftLeft hx1 k2, int_nonneg_mul_pow2_eq_shiftLeft hx k1]
  simp only [Int.toNat_natCast, Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_assoc]

/-- Chained power-of-2 divisions collapse into a single right shift by `k1 + k2`. -/
theorem int_nonneg_div_pow2_compose {x : Int} (hx : NonNeg x) (k1 k2 : Nat) :
    (x / pow2Int k1) / pow2Int k2 = ((x.toNat >>> (k1 + k2) : Nat) : Int) := by
  have hx1 : NonNeg (x / pow2Int k1) := by
    rw [int_nonneg_ediv_pow2_eq_shiftRight hx k1]; exact Int.natCast_nonneg _
  rw [int_nonneg_ediv_pow2_eq_shiftRight hx1 k2, int_nonneg_ediv_pow2_eq_shiftRight hx k1]
  simp only [Int.toNat_natCast, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]

inductive SrOp where
  | mulPow2 (k : Nat) | tdivPow2 (k : Nat) | tmodPow2 (k : Nat)
  | shlNat (k : Nat)  | shrNat (k : Nat)   | bandMask (k : Nat)
  deriving DecidableEq, Repr

def evalSrOp (op : SrOp) (x : Int) : Int :=
  match op with
  | .mulPow2 k  => x * pow2Int k
  | .tdivPow2 k => Int.tdiv x (pow2Int k)
  | .tmodPow2 k => Int.tmod x (pow2Int k)
  | .shlNat k   => ((x.toNat <<< k : Nat) : Int)
  | .shrNat k   => ((x.toNat >>> k : Nat) : Int)
  | .bandMask k => ((x.toNat &&& maskOf k : Nat) : Int)

def srRewrite (nonNegProven : Bool) (op : SrOp) : SrOp :=
  if !nonNegProven then op
  else
    match op with
    | .mulPow2 k  => .shlNat k
    | .tdivPow2 k => .shrNat k
    | .tmodPow2 k => .bandMask k
    | other       => other

/-- Soundness of V12 power-of-2 shift/mask strength reduction under `nonNegProven`. -/
theorem srRewrite_sound (nonNegProven : Bool) (op : SrOp) (x : Int)
    (hguard : nonNegProven = true → NonNeg x) :
    evalSrOp (srRewrite nonNegProven op) x = evalSrOp op x := by
  cases nonNegProven with
  | false => rfl
  | true =>
    have hx : NonNeg x := hguard rfl
    cases op with
    | mulPow2 k => simp only [srRewrite, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalSrOp]; exact (int_nonneg_mul_pow2_eq_shiftLeft hx k).symm
    | tdivPow2 k => simp only [srRewrite, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalSrOp]; exact (int_nonneg_tdiv_pow2_eq_shiftRight hx k).symm
    | tmodPow2 k => simp only [srRewrite, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalSrOp]; exact (int_nonneg_tmod_pow2_eq_land_mask hx k).symm
    | shlNat _ | shrNat _ | bandMask _ => rfl

/-- Negative control: on `x = -1`, unsigned mask/shift disagrees with `Int.tmod` and `Int.ediv`. -/
theorem neg_input_strength_reduction_unsound :
    Int.tmod (-1 : Int) (pow2Int 1) ≠ (((-1 : Int).toNat &&& maskOf 1 : Nat) : Int) ∧
      Int.tdiv (-1 : Int) (pow2Int 1) ≠ (-1 : Int) / pow2Int 1 := by
  decide

/-! ## 2. Induction Variable (IV) Stride Linearization by Induction -/

def basicIv (init step : Int) (n : Nat) : Int := init + (n : Int) * step
def affineOfIv (a b init step : Int) (n : Nat) : Int := a * basicIv init step n + b

def linIv (acc0 stride : Int) : Nat → Int
  | 0     => acc0
  | n + 1 => linIv acc0 stride n + stride

theorem basicIv_zero (init step : Int) : basicIv init step 0 = init := by
  unfold basicIv; omega
theorem basicIv_succ (init step : Int) (n : Nat) :
    basicIv init step (n + 1) = basicIv init step n + step := by
  unfold basicIv; rw [Int.natCast_succ, Int.add_mul, Int.one_mul]; omega

/-- Closed form of the additive linearized IV recurrence, proved by induction on `n`. -/
theorem linIv_closed_form (acc0 stride : Int) (n : Nat) :
    linIv acc0 stride n = acc0 + (n : Int) * stride := by
  induction n with
  | zero => simp [linIv]
  | succ k ih =>
    simp only [linIv, ih]; rw [Int.natCast_succ, Int.add_mul, Int.one_mul]; omega

/-- Core IV stride linearization theorem (by induction on iteration `n`). -/
theorem iv_stride_linearization_sound (a b init step : Int) (n : Nat) :
    linIv (a * init + b) (a * step) n = affineOfIv a b init step n := by
  induction n with
  | zero => simp [linIv, affineOfIv, basicIv]
  | succ k ih =>
    simp only [linIv, ih, affineOfIv]; rw [basicIv_succ, Int.mul_add]; omega

/-- Power-of-2 scaled IV linearization using left-shift initialization for `0 ≤ init`. -/
theorem iv_stride_linearization_pow2_scale {init : Int} (hinit : NonNeg init)
    (b step : Int) (k n : Nat) :
    linIv (((init.toNat <<< k : Nat) : Int) + b) (pow2Int k * step) n =
      affineOfIv (pow2Int k) b init step n := by
  have h0 : ((init.toNat <<< k : Nat) : Int) = pow2Int k * init := by
    rw [Int.mul_comm, int_nonneg_mul_pow2_eq_shiftLeft hinit k]
  rw [h0]
  exact iv_stride_linearization_sound (pow2Int k) b init step n

/-- Composing two affine IV derivations collapses into a single linearized IV. -/
theorem iv_linearization_compose (c d a b init step : Int) (n : Nat) :
    linIv (c * (a * init + b) + d) (c * (a * step)) n =
      c * affineOfIv a b init step n + d := by
  induction n with
  | zero => simp [linIv, affineOfIv, basicIv]
  | succ k ih =>
    simp only [linIv, ih, affineOfIv]
    rw [basicIv_succ, Int.mul_add a, Int.mul_add c (a * basicIv init step k + a * step) b,
        Int.mul_add c (a * basicIv init step k) (a * step), Int.mul_add c (a * basicIv init step k) b]
    omega

/-- 2D row-major array address linearization for inner IV `col_n = col0 + n`. -/
theorem iv_2d_row_major_linearization (row cols col0 elemSize : Int) (n : Nat) :
    linIv ((row * cols + col0) * elemSize) elemSize n =
      (row * cols + basicIv col0 1 n) * elemSize := by
  induction n with
  | zero => simp [linIv, basicIv]
  | succ k ih =>
    simp only [linIv, ih]
    rw [basicIv_succ]
    have h1 : row * cols + (basicIv col0 1 k + 1) = (row * cols + basicIv col0 1 k) + 1 := by omega
    rw [h1, Int.add_mul (row * cols + basicIv col0 1 k) 1 elemSize, Int.one_mul]

/-- Non-negativity preservation for linearized IVs, discharging Part 1's `0 ≤ x` guard. -/
theorem iv_linearization_nonneg_preserved {a b init step : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hinit : 0 ≤ init) (hstep : 0 ≤ step) (n : Nat) :
    NonNeg (linIv (a * init + b) (a * step) n) := by
  unfold NonNeg
  induction n with
  | zero => simp only [linIv]; have hmul := Int.mul_nonneg ha hinit; omega
  | succ _ ih => simp only [linIv]; have hstride := Int.mul_nonneg ha hstep; omega

/-- Monotonicity of non-negative-stride linearized IVs. -/
theorem iv_linearization_monotone {acc0 stride : Int} (hs : 0 ≤ stride) {m n : Nat} (hmn : m ≤ n) :
    linIv acc0 stride m ≤ linIv acc0 stride n := by
  rw [linIv_closed_form, linIv_closed_form]
  have hdiff : 0 ≤ ((n : Int) - (m : Int)) * stride := Int.mul_nonneg (by omega) hs
  have hsub : (n : Int) * stride - (m : Int) * stride = ((n : Int) - (m : Int)) * stride :=
    (Int.sub_mul (n : Int) (m : Int) stride).symm
  omega

/-- Linear Function Test Replacement (LFTR) for `<` when `a > 0`. -/
theorem iv_lftr_lt_iff {a : Int} (ha : 0 < a) (b init step limit : Int) (n : Nat) :
    basicIv init step n < limit ↔
      linIv (a * init + b) (a * step) n < a * limit + b := by
  rw [iv_stride_linearization_sound, affineOfIv]
  constructor
  · intro hlt
    have hmul : 0 < a * (limit - basicIv init step n) := Int.mul_pos ha (by omega)
    rw [Int.mul_sub] at hmul; omega
  · intro hlt
    by_cases h : basicIv init step n < limit
    · exact h
    · have hmul : 0 ≤ a * (basicIv init step n - limit) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at hmul; omega

/-- Linear Function Test Replacement (LFTR) for `≤` when `a > 0`. -/
theorem iv_lftr_le_iff {a : Int} (ha : 0 < a) (b init step limit : Int) (n : Nat) :
    basicIv init step n ≤ limit ↔
      linIv (a * init + b) (a * step) n ≤ a * limit + b := by
  rw [iv_stride_linearization_sound, affineOfIv]
  constructor
  · intro hle
    have hmul : 0 ≤ a * (limit - basicIv init step n) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hmul; omega
  · intro hle
    by_cases h : basicIv init step n ≤ limit
    · exact h
    · have hmul : 0 < a * (basicIv init step n - limit) := Int.mul_pos ha (by omega)
      rw [Int.mul_sub] at hmul; omega

/-- Linear Function Test Replacement (LFTR) for `=` when `a ≠ 0`. -/
theorem iv_lftr_eq_iff {a : Int} (ha : a ≠ 0) (b init step limit : Int) (n : Nat) :
    basicIv init step n = limit ↔
      linIv (a * init + b) (a * step) n = a * limit + b := by
  rw [iv_stride_linearization_sound, affineOfIv]
  constructor
  · intro heq; rw [heq]
  · intro heq
    have hmul : a * basicIv init step n = a * limit := by omega
    exact Int.eq_of_mul_eq_mul_left ha hmul

/-- Negative control: LFTR for `<` is unsound when `a < 0` (`a = -1`). -/
theorem iv_lftr_neg_scale_counterexample :
    basicIv 0 1 0 < 5 ∧ ¬ (linIv ((-1) * 0 + 0) ((-1) * 1) 0 < (-1) * 5 + 0) := by
  decide

/-! ## 3. Dead Store & Dead `alloc -> drop` RC Elimination -/

abbrev ObjId := Nat
abbrev FieldId := Nat
abbrev RegId := Nat

structure HeapObj where
  rc : Nat
  fields : FieldId → Int
abbrev Heap := ObjId → Option HeapObj
abbrev RegFile := RegId → Int
structure MachineState where
  regs : RegFile
  heap : Heap
  nextFresh : ObjId

def updateReg (regs : RegFile) (r : RegId) (v : Int) : RegFile :=
  fun r' => if r' = r then v else regs r'
def updateField (fields : FieldId → Int) (f : FieldId) (v : Int) : FieldId → Int :=
  fun f' => if f' = f then v else fields f'
def updateHeap (heap : Heap) (oid : ObjId) (obj : Option HeapObj) : Heap :=
  fun oid' => if oid' = oid then obj else heap oid'
def WellFormedHeap (s : MachineState) : Prop :=
  ∀ oid : ObjId, s.nextFresh ≤ oid → s.heap oid = none

inductive RcInstr where
  | alloc (dst : RegId) (initVal : Int)
  | store (ptrReg : RegId) (f : FieldId) (val : Int)
  | load (dst : RegId) (ptrReg : RegId) (f : FieldId)
  | incRc (ptrReg : RegId)
  | decRc (ptrReg : RegId)
  | nop
  deriving DecidableEq, Repr

def execInstr (ins : RcInstr) (s : MachineState) : MachineState :=
  match ins with
  | .alloc dst initVal =>
    let oid := s.nextFresh
    { regs := updateReg s.regs dst (oid : Int)
      heap := updateHeap s.heap oid (some { rc := 1, fields := fun _ => initVal })
      nextFresh := oid + 1 }
  | .store ptrReg f val =>
    let oid := (s.regs ptrReg).toNat
    match s.heap oid with
    | some obj =>
      { s with heap := updateHeap s.heap oid (some { obj with fields := updateField obj.fields f val }) }
    | none => s
  | .load dst ptrReg f =>
    let oid := (s.regs ptrReg).toNat
    match s.heap oid with
    | some obj => { s with regs := updateReg s.regs dst (obj.fields f) }
    | none => s
  | .incRc ptrReg =>
    let oid := (s.regs ptrReg).toNat
    match s.heap oid with
    | some obj => { s with heap := updateHeap s.heap oid (some { obj with rc := obj.rc + 1 }) }
    | none => s
  | .decRc ptrReg =>
    let oid := (s.regs ptrReg).toNat
    match s.heap oid with
    | some obj =>
      if obj.rc ≤ 1 then { s with heap := updateHeap s.heap oid none }
      else { s with heap := updateHeap s.heap oid (some { obj with rc := obj.rc - 1 }) }
    | none => s
  | .nop => s

def execProg : List RcInstr → MachineState → MachineState
  | [], s => s
  | ins :: rest, s => execProg rest (execInstr ins s)

theorem execProg_append (p1 p2 : List RcInstr) (s : MachineState) :
    execProg (p1 ++ p2) s = execProg p2 (execProg p1 s) := by
  induction p1 generalizing s with
  | nil => rfl
  | cons ins rest ih => simp only [List.cons_append, execProg]; exact ih (execInstr ins s)

theorem updateField_overwrite (fields : FieldId → Int) (f : FieldId) (v1 v2 : Int) :
    updateField (updateField fields f v1) f v2 = updateField fields f v2 := by
  funext f'; unfold updateField; by_cases h : f' = f <;> simp [h]
theorem updateHeap_overwrite (heap : Heap) (oid : ObjId) (o1 o2 : Option HeapObj) :
    updateHeap (updateHeap heap oid o1) oid o2 = updateHeap heap oid o2 := by
  funext oid'; unfold updateHeap; by_cases h : oid' = oid <;> simp [h]
theorem updateHeap_eq_self (heap : Heap) (oid : ObjId) (v : Option HeapObj)
    (h : heap oid = v) : updateHeap heap oid v = heap := by
  funext oid'; unfold updateHeap; by_cases heq : oid' = oid
  · subst heq; simp [h]
  · simp [heq]

theorem updateHeap_wf_of_live {s : MachineState} {oid0 : ObjId} {obj : HeapObj}
    (hwf : WellFormedHeap s) (hlive : s.heap oid0 = some obj) (v : Option HeapObj) :
    ∀ oid, s.nextFresh ≤ oid → updateHeap s.heap oid0 v oid = none := by
  intro oid hge
  unfold updateHeap
  by_cases heq : oid = oid0
  · subst heq; rw [hwf oid hge] at hlive; cases hlive
  · simp only [heq, ↓reduceIte]; exact hwf oid hge

/-- Every instruction preserves `WellFormedHeap`. -/
theorem execInstr_preserves_wf (ins : RcInstr) (s : MachineState) (hwf : WellFormedHeap s) :
    WellFormedHeap (execInstr ins s) := by
  intro oid hge
  cases ins with
  | alloc dst initVal =>
    change s.nextFresh + 1 ≤ oid at hge
    dsimp only [execInstr]
    unfold updateHeap
    have hne : oid ≠ s.nextFresh := Nat.ne_of_gt hge
    simp only [hne, ↓reduceIte]; exact hwf oid (Nat.le_of_succ_le hge)
  | store ptrReg f val =>
    dsimp only [execInstr] at hge ⊢
    cases hobj : s.heap (s.regs ptrReg).toNat with
    | none => simp only [hobj] at hge ⊢; exact hwf oid hge
    | some obj => simp only [hobj] at hge ⊢; exact updateHeap_wf_of_live hwf hobj _ oid hge
  | load dst ptrReg f =>
    dsimp only [execInstr] at hge ⊢
    cases hobj : s.heap (s.regs ptrReg).toNat <;> (simp only [hobj] at hge ⊢; exact hwf oid hge)
  | incRc ptrReg =>
    dsimp only [execInstr] at hge ⊢
    cases hobj : s.heap (s.regs ptrReg).toNat with
    | none => simp only [hobj] at hge ⊢; exact hwf oid hge
    | some obj => simp only [hobj] at hge ⊢; exact updateHeap_wf_of_live hwf hobj _ oid hge
  | decRc ptrReg =>
    dsimp only [execInstr] at hge ⊢
    cases hobj : s.heap (s.regs ptrReg).toNat with
    | none => simp only [hobj] at hge ⊢; exact hwf oid hge
    | some obj =>
      simp only [hobj] at hge ⊢
      by_cases hrc : obj.rc ≤ 1
      · simp only [hrc, ↓reduceIte] at hge ⊢
        exact updateHeap_wf_of_live hwf hobj none oid hge
      · simp only [hrc, ↓reduceIte] at hge ⊢
        exact updateHeap_wf_of_live hwf hobj _ oid hge
  | nop => exact hwf oid hge

theorem execProg_preserves_wf (p : List RcInstr) (s : MachineState) (hwf : WellFormedHeap s) :
    WellFormedHeap (execProg p s) := by
  induction p generalizing s with
  | nil => exact hwf
  | cons ins rest ih => exact ih (execInstr ins s) (execInstr_preserves_wf ins s hwf)

def ObsEquivExceptReg (deadReg : RegId) (s1 s2 : MachineState) : Prop :=
  (∀ r : RegId, r ≠ deadReg → s1.regs r = s2.regs r) ∧
    (∀ oid : ObjId, s1.heap oid = s2.heap oid)

theorem obsEquivExceptReg_refl (deadReg : RegId) (s : MachineState) :
    ObsEquivExceptReg deadReg s s := ⟨fun _ _ => rfl, fun _ => rfl⟩
theorem obsEquivExceptReg_symm {deadReg : RegId} {s1 s2 : MachineState}
    (h : ObsEquivExceptReg deadReg s1 s2) : ObsEquivExceptReg deadReg s2 s1 :=
  ⟨fun r hr => (h.1 r hr).symm, fun oid => (h.2 oid).symm⟩
theorem obsEquivExceptReg_trans {deadReg : RegId} {s1 s2 s3 : MachineState}
    (h12 : ObsEquivExceptReg deadReg s1 s2) (h23 : ObsEquivExceptReg deadReg s2 s3) :
    ObsEquivExceptReg deadReg s1 s3 :=
  ⟨fun r hr => (h12.1 r hr).trans (h23.1 r hr), fun oid => (h12.2 oid).trans (h23.2 oid)⟩

/-- Dead store overwrite elimination: two consecutive stores to `(ptrReg, f)` collapse to the second. -/
theorem dead_store_overwrite_elim (ptrReg : RegId) (f : FieldId) (v1 v2 : Int) (s : MachineState) :
    execProg [.store ptrReg f v1, .store ptrReg f v2] s =
      execProg [.store ptrReg f v2] s := by
  simp only [execProg, execInstr]
  cases hobj : s.heap (s.regs ptrReg).toNat with
  | none => dsimp only; rw [hobj]
  | some obj =>
    have hlookup : updateHeap s.heap (s.regs ptrReg).toNat
        (some { rc := obj.rc, fields := updateField obj.fields f v1 }) (s.regs ptrReg).toNat =
        some { rc := obj.rc, fields := updateField obj.fields f v1 } := by
      unfold updateHeap; simp
    dsimp only
    rw [hlookup]
    dsimp only
    congr 1
    rw [updateHeap_overwrite]
    congr 2
    cases obj
    simp only [HeapObj.mk.injEq, true_and]
    exact updateField_overwrite _ f v1 v2

/-- Balanced RC cancellation: on any live object (`rc ≥ 1`), `[incRc ptrReg, decRc ptrReg]` is identity. -/
theorem balanced_inc_dec_rc_cancel (ptrReg : RegId) (s : MachineState)
    (hlive : ∀ obj, s.heap (s.regs ptrReg).toNat = some obj → 1 ≤ obj.rc) :
    execProg [.incRc ptrReg, .decRc ptrReg] s = s := by
  simp only [execProg, execInstr]
  cases hobj : s.heap (s.regs ptrReg).toNat with
  | none => dsimp only; rw [hobj]
  | some obj =>
    have hrc : 1 ≤ obj.rc := hlive obj hobj
    have hnotle : ¬ (obj.rc + 1 ≤ 1) := by omega
    have hlookup : updateHeap s.heap (s.regs ptrReg).toNat
        (some { rc := obj.rc + 1, fields := obj.fields }) (s.regs ptrReg).toNat =
        some { rc := obj.rc + 1, fields := obj.fields } := by
      unfold updateHeap; simp
    simp only [hlookup, hnotle, ↓reduceIte]
    cases s with
    | mk regs heap nextFresh =>
      simp only [MachineState.mk.injEq, true_and, and_true]
      rw [updateHeap_overwrite]
      have hrcEq : ({ rc := obj.rc + 1 - 1, fields := obj.fields } : HeapObj) = obj := by
        cases obj; simp
      rw [hrcEq]
      exact updateHeap_eq_self heap (regs ptrReg).toNat (some obj) hobj

/-- Basic dead `alloc -> drop` elimination: leaves heap identical and preserves all `r' ≠ r`. -/
theorem dead_alloc_drop_elim_sound (r : RegId) (initVal : Int) (s : MachineState)
    (hwf : WellFormedHeap s) :
    ObsEquivExceptReg r (execProg [.alloc r initVal, .decRc r] s) s := by
  have hr : (updateReg s.regs r (s.nextFresh : Int) r).toNat = s.nextFresh := by
    unfold updateReg; simp
  have hlookup : updateHeap s.heap s.nextFresh (some { rc := 1, fields := fun _ => initVal })
      s.nextFresh = some { rc := 1, fields := fun _ => initVal } := by
    unfold updateHeap; simp
  simp only [execProg, execInstr, hr, hlookup, Nat.le_refl, ↓reduceIte]
  constructor
  · intro r' hr'; unfold updateReg; simp [hr']
  · intro oid
    rw [updateHeap_overwrite]
    rw [updateHeap_eq_self s.heap s.nextFresh none (hwf s.nextFresh (Nat.le_refl _))]

def mkDeadStores (r : RegId) (writes : List (FieldId × Int)) : List RcInstr :=
  writes.map (fun fw => .store r fw.1 fw.2)

/-- Executing any sequence of dead stores to a live object only updates its fields. -/
theorem exec_dead_stores_preserves_shape (r : RegId) (writes : List (FieldId × Int))
    (s : MachineState) (obj : HeapObj) (hobj : s.heap (s.regs r).toNat = some obj) :
    ∃ fields',
      (execProg (mkDeadStores r writes) s).regs = s.regs ∧
      (execProg (mkDeadStores r writes) s).nextFresh = s.nextFresh ∧
      (execProg (mkDeadStores r writes) s).heap =
        updateHeap s.heap (s.regs r).toNat (some { obj with fields := fields' }) := by
  induction writes generalizing s obj with
  | nil =>
    refine ⟨obj.fields, rfl, rfl, ?_⟩
    exact (updateHeap_eq_self s.heap (s.regs r).toNat (some obj) hobj).symm
  | cons fw rest ih =>
    let obj1 : HeapObj := { obj with fields := updateField obj.fields fw.1 fw.2 }
    have hstep : execInstr (.store r fw.1 fw.2) s =
        { s with heap := updateHeap s.heap (s.regs r).toNat (some obj1) } := by
      simp [execInstr, hobj, obj1]
    have hobj1 : (updateHeap s.heap (s.regs r).toNat (some obj1)) (s.regs r).toNat = some obj1 := by
      unfold updateHeap; simp
    rcases ih { s with heap := updateHeap s.heap (s.regs r).toNat (some obj1) } obj1 hobj1 with
      ⟨fields', hregs, hfresh, hheap⟩
    refine ⟨fields', ?_, ?_, ?_⟩
    · change (execProg (mkDeadStores r rest) (execInstr (.store r fw.1 fw.2) s)).regs = s.regs
      rw [hstep, hregs]
    · change (execProg (mkDeadStores r rest) (execInstr (.store r fw.1 fw.2) s)).nextFresh = s.nextFresh
      rw [hstep, hfresh]
    · change (execProg (mkDeadStores r rest) (execInstr (.store r fw.1 fw.2) s)).heap = _
      rw [hstep, hheap]
      exact updateHeap_overwrite s.heap (s.regs r).toNat (some obj1)
        (some { obj with fields := fields' })

/-- Generalized dead `alloc -> stores* -> drop` elimination soundness. -/
theorem dead_alloc_stores_drop_elim_sound (r : RegId) (initVal : Int)
    (writes : List (FieldId × Int)) (s : MachineState) (hwf : WellFormedHeap s) :
    ObsEquivExceptReg r (execProg (.alloc r initVal :: (mkDeadStores r writes ++ [.decRc r])) s) s := by
  rw [execProg, execProg_append]
  let s1 := execInstr (.alloc r initVal) s
  let obj0 : HeapObj := { rc := 1, fields := fun _ => initVal }
  have hr1 : (s1.regs r).toNat = s.nextFresh := by
    simp only [s1, execInstr, updateReg, ↓reduceIte, Int.toNat_natCast]
  have hobj0 : s1.heap (s1.regs r).toNat = some obj0 := by
    rw [hr1]; simp only [s1, execInstr, updateHeap, ↓reduceIte, obj0]
  rcases exec_dead_stores_preserves_shape r writes s1 obj0 hobj0 with
    ⟨fields', hregs, _hfresh, hheap⟩
  let s2 := execProg (mkDeadStores r writes) s1
  have hr2 : (s2.regs r).toNat = s.nextFresh := by
    change (s2.regs r).toNat = s.nextFresh; rw [hregs, hr1]
  have hobj2 : s2.heap (s2.regs r).toNat = some { obj0 with fields := fields' } := by
    change s2.heap (s2.regs r).toNat = _; rw [hheap, hregs]; unfold updateHeap; simp
  have hdrop : execProg [.decRc r] s2 =
      { s2 with heap := updateHeap s2.heap (s2.regs r).toNat none } := by
    simp [execProg, execInstr, hobj2, obj0]
  change ObsEquivExceptReg r (execProg [.decRc r] s2) s
  rw [hdrop]
  constructor
  · intro r' hr'
    change s2.regs r' = s.regs r'; rw [hregs]
    simp only [s1, execInstr, updateReg, hr', ↓reduceIte]
  · intro oid
    change updateHeap s2.heap (s2.regs r).toNat none oid = s.heap oid
    rw [hr2, show s2.heap = updateHeap s1.heap s.nextFresh (some { obj0 with fields := fields' }) by
      rw [← hr1]; exact hheap]
    rw [updateHeap_overwrite]
    have hs1h : s1.heap = updateHeap s.heap s.nextFresh (some obj0) := rfl
    rw [hs1h, updateHeap_overwrite,
        updateHeap_eq_self s.heap s.nextFresh none (hwf s.nextFresh (Nat.le_refl _))]

theorem replicate_succ_append {α : Type} (n : Nat) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change x :: List.replicate (k + 1) x = x :: List.replicate k x ++ [x]
    rw [ih]; rfl

/-- `n` consecutive `incRc r` instructions increment a live object's `rc` by `n`. -/
theorem exec_replicate_incRc (r : RegId) (n : Nat) (s : MachineState) (obj : HeapObj)
    (hobj : s.heap (s.regs r).toNat = some obj) :
    execProg (List.replicate n (.incRc r)) s =
      { s with heap := updateHeap s.heap (s.regs r).toNat (some { obj with rc := obj.rc + n }) } := by
  induction n generalizing s obj with
  | zero =>
    simp only [List.replicate_zero, execProg, Nat.add_zero]
    cases s
    simp only [MachineState.mk.injEq, true_and, and_true]
    exact (updateHeap_eq_self _ _ (some obj) hobj).symm
  | succ k ih =>
    simp only [List.replicate_succ, execProg]
    let obj1 : HeapObj := { obj with rc := obj.rc + 1 }
    have hstep : execInstr (.incRc r) s =
        { s with heap := updateHeap s.heap (s.regs r).toNat (some obj1) } := by
      simp [execInstr, hobj, obj1]
    rw [hstep]
    have hobj1 : (updateHeap s.heap (s.regs r).toNat (some obj1)) (s.regs r).toNat = some obj1 := by
      unfold updateHeap; simp
    rw [ih { s with heap := updateHeap s.heap (s.regs r).toNat (some obj1) } obj1 hobj1]
    simp only [MachineState.mk.injEq, true_and, and_true]
    rw [updateHeap_overwrite]; congr 2; cases obj
    simp only [HeapObj.mk.injEq, and_true, obj1]; omega

/-- `n` consecutive `decRc r` instructions decrement `rc` by `n` while `n < obj.rc`. -/
theorem exec_replicate_decRc_live (r : RegId) (n : Nat) (s : MachineState) (obj : HeapObj)
    (hobj : s.heap (s.regs r).toNat = some obj) (hrc : n < obj.rc) :
    execProg (List.replicate n (.decRc r)) s =
      { s with heap := updateHeap s.heap (s.regs r).toNat (some { obj with rc := obj.rc - n }) } := by
  induction n generalizing s obj with
  | zero =>
    simp only [List.replicate_zero, execProg, Nat.sub_zero]
    cases s
    simp only [MachineState.mk.injEq, true_and, and_true]
    exact (updateHeap_eq_self _ _ (some obj) hobj).symm
  | succ k ih =>
    simp only [List.replicate_succ, execProg]
    have hnotle : ¬ (obj.rc ≤ 1) := by omega
    let obj1 : HeapObj := { obj with rc := obj.rc - 1 }
    have hstep : execInstr (.decRc r) s =
        { s with heap := updateHeap s.heap (s.regs r).toNat (some obj1) } := by
      simp [execInstr, hobj, hnotle, obj1]
    rw [hstep]
    have hobj1 : (updateHeap s.heap (s.regs r).toNat (some obj1)) (s.regs r).toNat = some obj1 := by
      unfold updateHeap; simp
    have hrc1 : k < obj1.rc := by simp only [obj1]; omega
    rw [ih { s with heap := updateHeap s.heap (s.regs r).toNat (some obj1) } obj1 hobj1 hrc1]
    simp only [MachineState.mk.injEq, true_and, and_true]
    rw [updateHeap_overwrite]; congr 2; cases obj
    simp only [HeapObj.mk.injEq, and_true, obj1]; omega

/-- Full balanced RC burst elimination:
    `alloc r v; incRc^n r; stores*; decRc^(n+1) r` leaves the heap identical to `s.heap`
    and preserves all live registers `r' ≠ r`. -/
theorem dead_alloc_rc_burst_drop_elim_sound (r : RegId) (initVal : Int) (n : Nat)
    (writes : List (FieldId × Int)) (s : MachineState) (hwf : WellFormedHeap s) :
    ObsEquivExceptReg r
      (execProg (.alloc r initVal ::
        (List.replicate n (.incRc r) ++ mkDeadStores r writes ++ List.replicate (n + 1) (.decRc r))) s)
      s := by
  rw [execProg, execProg_append, execProg_append]
  let s1 := execInstr (.alloc r initVal) s
  let obj0 : HeapObj := { rc := 1, fields := fun _ => initVal }
  have hr1 : (s1.regs r).toNat = s.nextFresh := by
    simp only [s1, execInstr, updateReg, ↓reduceIte, Int.toNat_natCast]
  have hobj0 : s1.heap (s1.regs r).toNat = some obj0 := by
    rw [hr1]; simp only [s1, execInstr, updateHeap, ↓reduceIte, obj0]
  have hs2 := exec_replicate_incRc r n s1 obj0 hobj0
  let objInc : HeapObj := { obj0 with rc := 1 + n }
  let s2 := { s1 with heap := updateHeap s1.heap (s1.regs r).toNat (some objInc) }
  have hobj2 : s2.heap (s2.regs r).toNat = some objInc := by
    simp only [s2]; unfold updateHeap; simp
  rcases exec_dead_stores_preserves_shape r writes s2 objInc hobj2 with
    ⟨fields', hregs3, _hfresh3, hheap3⟩
  let s3 := execProg (mkDeadStores r writes) s2
  have hs3_eq : execProg (mkDeadStores r writes) (execProg (List.replicate n (.incRc r)) s1) = s3 := by
    rw [hs2]
  rw [hs3_eq, replicate_succ_append n (RcInstr.decRc r), execProg_append]
  let obj3 : HeapObj := { objInc with fields := fields' }
  have hobj3 : s3.heap (s3.regs r).toNat = some obj3 := by
    change s3.heap (s3.regs r).toNat = some obj3
    rw [hheap3, hregs3]; unfold updateHeap; simp [obj3]
  have hlt3 : n < obj3.rc := by simp only [obj3, objInc]; omega
  rw [exec_replicate_decRc_live r n s3 obj3 hobj3 hlt3]
  let obj4 : HeapObj := { obj3 with rc := obj3.rc - n }
  have hrc4 : obj4.rc = 1 := by simp only [obj4, obj3, objInc]; omega
  have hdrop_final : execProg [.decRc r]
      { s3 with heap := updateHeap s3.heap (s3.regs r).toNat (some obj4) } =
      { s3 with heap := updateHeap s3.heap (s3.regs r).toNat none } := by
    have hlookup : updateHeap s3.heap (s3.regs r).toNat (some obj4) (s3.regs r).toNat = some obj4 := by
      unfold updateHeap; simp
    simp only [execProg, execInstr, hlookup, hrc4, Nat.le_refl, ↓reduceIte]
    congr 1; exact updateHeap_overwrite s3.heap (s3.regs r).toNat (some obj4) none
  rw [hdrop_final]
  have hr3 : (s3.regs r).toNat = s.nextFresh := by
    change (s3.regs r).toNat = s.nextFresh; rw [hregs3]; exact hr1
  constructor
  · intro r' hr'
    change s3.regs r' = s.regs r'; rw [hregs3]
    simp only [s2, s1, execInstr, updateReg, hr', ↓reduceIte]
  · intro oid
    change updateHeap s3.heap (s3.regs r).toNat none oid = s.heap oid
    rw [hr3]
    have hs3h : s3.heap = updateHeap s.heap s.nextFresh (some obj3) := by
      change (execProg (mkDeadStores r writes) s2).heap = _
      rw [hheap3]
      change updateHeap (updateHeap s1.heap (s1.regs r).toNat (some objInc)) (s1.regs r).toNat (some obj3) = _
      rw [hr1, updateHeap_overwrite]
      have hs1h : s1.heap = updateHeap s.heap s.nextFresh (some obj0) := rfl
      rw [hs1h, updateHeap_overwrite]
    rw [hs3h, updateHeap_overwrite,
        updateHeap_eq_self s.heap s.nextFresh none (hwf s.nextFresh (Nat.le_refl _))]

def nonAllocNoRead (deadReg : RegId) : RcInstr → Prop
  | .alloc _ _     => False
  | .store ptr _ _ => ptr ≠ deadReg
  | .load _ ptr _  => ptr ≠ deadReg
  | .incRc ptr     => ptr ≠ deadReg
  | .decRc ptr     => ptr ≠ deadReg
  | .nop           => True

theorem obsEquiv_updateHeap {deadReg : RegId} {s1 s2 : MachineState}
    (hobs : ObsEquivExceptReg deadReg s1 s2) (oid0 : ObjId) (v : Option HeapObj) :
    ObsEquivExceptReg deadReg
      { s1 with heap := updateHeap s1.heap oid0 v }
      { s2 with heap := updateHeap s2.heap oid0 v } := by
  refine ⟨hobs.1, fun oid => ?_⟩
  unfold updateHeap; by_cases h : oid = oid0 <;> simp [h, hobs.2 oid]

/-- Any non-allocating instruction that does not read `deadReg` preserves `ObsEquivExceptReg`. -/
theorem execInstr_preserves_obsEquiv {deadReg : RegId} {ins : RcInstr}
    (hnoRead : nonAllocNoRead deadReg ins) {s1 s2 : MachineState}
    (hobs : ObsEquivExceptReg deadReg s1 s2) :
    ObsEquivExceptReg deadReg (execInstr ins s1) (execInstr ins s2) := by
  cases ins with
  | alloc _ _ => exact False.elim hnoRead
  | store ptr f v =>
    have hptr : s1.regs ptr = s2.regs ptr := hobs.1 ptr hnoRead
    have hh : s1.heap (s2.regs ptr).toNat = s2.heap (s2.regs ptr).toNat := hobs.2 _
    simp only [execInstr, hptr, hh]
    cases s2.heap (s2.regs ptr).toNat with
    | none => exact hobs | some _ => exact obsEquiv_updateHeap hobs _ _
  | load dst ptr f =>
    have hptr : s1.regs ptr = s2.regs ptr := hobs.1 ptr hnoRead
    have hh : s1.heap (s2.regs ptr).toNat = s2.heap (s2.regs ptr).toNat := hobs.2 _
    simp only [execInstr, hptr, hh]
    cases s2.heap (s2.regs ptr).toNat with
    | none => exact hobs
    | some obj =>
      refine ⟨fun r hr => ?_, hobs.2⟩
      unfold updateReg; by_cases h : r = dst <;> simp [h, hobs.1 r hr]
  | incRc ptr =>
    have hptr : s1.regs ptr = s2.regs ptr := hobs.1 ptr hnoRead
    have hh : s1.heap (s2.regs ptr).toNat = s2.heap (s2.regs ptr).toNat := hobs.2 _
    simp only [execInstr, hptr, hh]
    cases s2.heap (s2.regs ptr).toNat with
    | none => exact hobs | some _ => exact obsEquiv_updateHeap hobs _ _
  | decRc ptr =>
    have hptr : s1.regs ptr = s2.regs ptr := hobs.1 ptr hnoRead
    have hh : s1.heap (s2.regs ptr).toNat = s2.heap (s2.regs ptr).toNat := hobs.2 _
    simp only [execInstr, hptr, hh]
    cases s2.heap (s2.regs ptr).toNat with
    | none => exact hobs
    | some obj =>
      by_cases hrc : obj.rc ≤ 1 <;> simp only [hrc, ↓reduceIte] <;> exact obsEquiv_updateHeap hobs _ _
  | nop => exact hobs

/-- Lift `ObsEquivExceptReg` preservation to a suffix program of non-allocating, non-reading instructions. -/
theorem execProg_preserves_obsEquiv {deadReg : RegId} {p : List RcInstr}
    (hp : ∀ ins ∈ p, nonAllocNoRead deadReg ins) {s1 s2 : MachineState}
    (hobs : ObsEquivExceptReg deadReg s1 s2) :
    ObsEquivExceptReg deadReg (execProg p s1) (execProg p s2) := by
  induction p generalizing s1 s2 with
  | nil => exact hobs
  | cons ins rest ih =>
    exact ih (fun i hi => hp i (List.Mem.tail _ hi))
      (execInstr_preserves_obsEquiv (hp ins (List.Mem.head _)) hobs)

/-- Block-level dead `alloc -> stores* -> drop` elimination soundness. -/
theorem elimDeadAllocBlock_sound (r : RegId) (initVal : Int) (writes : List (FieldId × Int))
    (prefixCode suffixCode : List RcInstr)
    (hsuf : ∀ ins ∈ suffixCode, nonAllocNoRead r ins)
    (s : MachineState) (hwf : WellFormedHeap s) :
    ObsEquivExceptReg r
      (execProg (prefixCode ++ (.alloc r initVal :: (mkDeadStores r writes ++ [.decRc r])) ++ suffixCode) s)
      (execProg (prefixCode ++ suffixCode) s) := by
  rw [execProg_append, execProg_append, execProg_append]
  have hwf1 := execProg_preserves_wf prefixCode s hwf
  have hmid := dead_alloc_stores_drop_elim_sound r initVal writes (execProg prefixCode s) hwf1
  exact execProg_preserves_obsEquiv hsuf hmid

/-- Negative control: if a `load` escapes a value before `drop`, elimination changes the result. -/
theorem escaping_load_not_dead_counterexample :
    let s0 : MachineState := { regs := fun _ => 0, heap := fun _ => none, nextFresh := 0 }
    let orig := execProg [.alloc 0 10, .store 0 0 42, .load 1 0 0, .decRc 0] s0
    let elim := execProg [.load 1 0 0] s0
    orig.regs 1 ≠ elim.regs 1 := by
  decide

/-! ## 4. End-to-End V12 Combined Pipeline Soundness -/

def v12UnoptIter (a b init step : Int) (k n : Nat)
    (deadReg : RegId) (initVal : Int) (writes : List (FieldId × Int))
    (s : MachineState) : Int × Int × MachineState :=
  let idx := affineOfIv a b init step n
  let q := Int.tdiv idx (pow2Int k)
  let rem := Int.tmod idx (pow2Int k)
  let s' := execProg (.alloc deadReg initVal :: (mkDeadStores deadReg writes ++ [.decRc deadReg])) s
  (q, rem, s')

def v12OptIter (a b init step : Int) (k n : Nat)
    (s : MachineState) : Int × Int × MachineState :=
  let idx := linIv (a * init + b) (a * step) n
  (((idx.toNat >>> k : Nat) : Int), ((idx.toNat &&& maskOf k : Nat) : Int), s)

/-- End-to-end V12 combined soundness theorem:
    jointly preserves strength-reduced linearized quotient/remainder and observable machine state. -/
theorem v12_combined_sr_iv_dead_rc_sound
    {a b init step : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hinit : 0 ≤ init) (hstep : 0 ≤ step)
    (k n : Nat) (deadReg : RegId) (initVal : Int) (writes : List (FieldId × Int))
    (s : MachineState) (hwf : WellFormedHeap s) :
    let u := v12UnoptIter a b init step k n deadReg initVal writes s
    let o := v12OptIter a b init step k n s
    u.1 = o.1 ∧ u.2.1 = o.2.1 ∧ ObsEquivExceptReg deadReg u.2.2 o.2.2 := by
  have hlin := iv_stride_linearization_sound a b init step n
  have hnn := iv_linearization_nonneg_preserved ha hb hinit hstep n
  refine ⟨?_, ?_, ?_⟩
  · simp only [v12UnoptIter, v12OptIter, ← hlin]
    exact int_nonneg_tdiv_pow2_eq_shiftRight hnn k
  · simp only [v12UnoptIter, v12OptIter, ← hlin]
    exact int_nonneg_tmod_pow2_eq_land_mask hnn k
  · simp only [v12UnoptIter, v12OptIter]
    exact dead_alloc_stores_drop_elim_sound deadReg initVal writes s hwf

def runDeadAllocLoop (deadReg : RegId) (initVal : Int) (writes : List (FieldId × Int)) :
    Nat → MachineState → MachineState
  | 0, s => s
  | m + 1, s =>
    let s1 := execProg (.alloc deadReg initVal :: (mkDeadStores deadReg writes ++ [.decRc deadReg])) s
    runDeadAllocLoop deadReg initVal writes m s1

/-- Multi-iteration dead-alloc loop elimination soundness for arbitrary trip count `m : Nat`. -/
theorem v12_dead_alloc_loop_elim_sound (deadReg : RegId) (initVal : Int)
    (writes : List (FieldId × Int)) (m : Nat) (s : MachineState) (hwf : WellFormedHeap s) :
    ObsEquivExceptReg deadReg (runDeadAllocLoop deadReg initVal writes m s) s := by
  induction m generalizing s with
  | zero => exact obsEquivExceptReg_refl deadReg s
  | succ k ih =>
    simp only [runDeadAllocLoop]
    let body := .alloc deadReg initVal :: (mkDeadStores deadReg writes ++ [.decRc deadReg])
    have hwf1 := execProg_preserves_wf body s hwf
    have h1 := dead_alloc_stores_drop_elim_sound deadReg initVal writes s hwf
    exact obsEquivExceptReg_trans (ih (execProg body s) hwf1) h1

end IrOptV12StrengthRedDeadStoreRcSound
