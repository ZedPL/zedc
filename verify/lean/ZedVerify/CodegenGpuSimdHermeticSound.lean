/-!
# Hermetic GPU IR Validation & SIMD EVL/FastDiv Soundness

Zero-trust Lean 4 formalization of `zed/selfhost/codegen/{gpu,simd}/`:
- Part A (`zed/selfhost/codegen/gpu/{tiled,tiled_plan,tiled_spirv,schedule}.zed`): workgroup bounds,
  shared-memory cap, balanced barrier convergence, and affine index OOB safety.
- Part B (`zed/selfhost/codegen/simd/ir_reduce_evl.zed`): SIMD EVL tail masking (`n / vl` full chunks
  + masked tail `n % vl`) covering `0 <= i < n` once with zero OOB lane writes.
- Part C (`zed/selfhost/codegen/simd/{types,ir_fastdiv_bounds}.zed`): unsigned FastDiv `(x * m) >>> (W + s)`,
  Zed's 64-bit `umulhi` lowering, and negative controls (`d = 0`, under-approx `m`).
-/

namespace ZedVerify.GpuSimdHermetic

/-! ## Part A: Hermetic GPU IR Structural Validation -/

structure GpuLimits where
  maxWg : Nat
  maxShared : Nat

structure GpuConfig where
  wgSize : Nat
  numGroups : Nat
  sharedElems : Nat
  elemBytes : Nat
  globalLen : Nat

def sharedBytes (cfg : GpuConfig) : Nat := cfg.sharedElems * cfg.elemBytes

structure AffineIdx where
  base : Nat
  cGid : Nat
  cTid : Nat
  cIv : Nat

def AffineIdx.eval (e : AffineIdx) (gid tid iv : Nat) : Nat :=
  e.base + e.cGid * gid + e.cTid * tid + e.cIv * iv
def AffineIdx.maxVal (e : AffineIdx) (gLim tLim iLim : Nat) : Nat :=
  e.base + e.cGid * (gLim - 1) + e.cTid * (tLim - 1) + e.cIv * (iLim - 1)

inductive CondExpr where | uniform (id : Nat) | divergent (id : Nat)
inductive MemSpace where | global | shared
inductive GpuStmt where
  | nop
  | load (space : MemSpace) (idx : AffineIdx)
  | barrier (id : Nat)
  | seq (s1 s2 : GpuStmt)
  | ite (cond : CondExpr) (thn els : GpuStmt)

structure CondEnv where
  uPred : Nat -> Nat -> Nat -> Bool
  dPred : Nat -> Nat -> Nat -> Nat -> Bool

def evalCond (env : CondEnv) (c : CondExpr) (gid tid iv : Nat) : Bool :=
  match c with | .uniform id => env.uPred id gid iv | .divergent id => env.dPred id gid tid iv
def nextDiv (inDiv : Bool) : CondExpr -> Bool
  | .uniform _ => inDiv
  | .divergent _ => true

def validateHeader (lim : GpuLimits) (cfg : GpuConfig) : Bool :=
  decide (0 < cfg.wgSize ∧ cfg.wgSize ≤ lim.maxWg ∧
    0 < cfg.numGroups ∧ 0 < cfg.elemBytes ∧ sharedBytes cfg ≤ lim.maxShared)
def checkStmt (cfg : GpuConfig) (inDiv : Bool) (ivBound : Nat) : GpuStmt -> Bool
  | .nop => true
  | .load .global idx => decide (idx.maxVal cfg.numGroups cfg.wgSize ivBound < cfg.globalLen)
  | .load .shared idx => decide (idx.cGid = 0 ∧ idx.maxVal 1 cfg.wgSize ivBound < cfg.sharedElems)
  | .barrier _ => !inDiv
  | .seq s1 s2 => checkStmt cfg inDiv ivBound s1 && checkStmt cfg inDiv ivBound s2
  | .ite c t e => checkStmt cfg (nextDiv inDiv c) ivBound t && checkStmt cfg (nextDiv inDiv c) ivBound e
def validateKernel (lim : GpuLimits) (cfg : GpuConfig) (ivBound : Nat) (body : GpuStmt) : Bool :=
  validateHeader lim cfg && checkStmt cfg false ivBound body

def barrierTrace (env : CondEnv) (gid tid iv : Nat) : GpuStmt -> List Nat
  | .nop | .load _ _ => []
  | .barrier id => [id]
  | .seq s1 s2 => barrierTrace env gid tid iv s1 ++ barrierTrace env gid tid iv s2
  | .ite c t e =>
    if evalCond env c gid tid iv then barrierTrace env gid tid iv t else barrierTrace env gid tid iv e
def loadTrace (env : CondEnv) (gid tid iv : Nat) : GpuStmt -> List (MemSpace × Nat)
  | .nop | .barrier _ => []
  | .load sp idx => [(sp, idx.eval gid tid iv)]
  | .seq s1 s2 => loadTrace env gid tid iv s1 ++ loadTrace env gid tid iv s2
  | .ite c t e =>
    if evalCond env c gid tid iv then loadTrace env gid tid iv t else loadTrace env gid tid iv e
def loadInBounds (lim : GpuLimits) (cfg : GpuConfig) (sp : MemSpace) (addr : Nat) : Prop :=
  match sp with
  | .global => addr < cfg.globalLen
  | .shared =>
    addr < cfg.sharedElems ∧ (addr + 1) * cfg.elemBytes ≤ sharedBytes cfg ∧
    (addr + 1) * cfg.elemBytes ≤ lim.maxShared

private theorem validateHeader_spec {lim : GpuLimits} {cfg : GpuConfig}
    (h : validateHeader lim cfg = true) :
    0 < cfg.wgSize ∧ cfg.wgSize ≤ lim.maxWg ∧ 0 < cfg.numGroups ∧
    0 < cfg.elemBytes ∧ sharedBytes cfg ≤ lim.maxShared := by
  simpa [validateHeader] using h

/-- Theorem 1: Affine index evaluation is bounded above by `AffineIdx.maxVal`. -/
theorem affine_eval_le_maxVal (e : AffineIdx) (gid tid iv gLim tLim iLim : Nat)
    (hg : gid < gLim) (ht : tid < tLim) (hi : iv < iLim) :
    e.eval gid tid iv ≤ e.maxVal gLim tLim iLim := by
  unfold AffineIdx.eval AffineIdx.maxVal
  have h1 := Nat.mul_le_mul_left e.cGid (show gid ≤ gLim - 1 by omega)
  have h2 := Nat.mul_le_mul_left e.cTid (show tid ≤ tLim - 1 by omega)
  have h3 := Nat.mul_le_mul_left e.cIv (show iv ≤ iLim - 1 by omega)
  omega
/-- info: 'ZedVerify.GpuSimdHermetic.affine_eval_le_maxVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms affine_eval_le_maxVal

/-- Theorem 2: Any statement validated inside a divergent branch executes zero barriers. -/
theorem gpu_div_branch_no_barrier (cfg : GpuConfig) (env : CondEnv) (s : GpuStmt)
    (ivBound gid tid iv : Nat) (h : checkStmt cfg true ivBound s = true) :
    barrierTrace env gid tid iv s = [] := by
  induction s with
  | nop | load _ _ => rfl
  | barrier _ => simp [checkStmt] at h
  | seq s1 s2 ih1 ih2 =>
    simp only [checkStmt, Bool.and_eq_true] at h
    simp [barrierTrace, ih1 h.1, ih2 h.2]
  | ite c t e iht ihe =>
    have hnd : nextDiv true c = true := by cases c <;> rfl
    simp only [checkStmt, hnd, Bool.and_eq_true] at h
    simp only [barrierTrace]
    split
    · exact iht h.1
    · exact ihe h.2
/-- info: 'ZedVerify.GpuSimdHermetic.gpu_div_branch_no_barrier' depends on axioms: [propext] -/
#guard_msgs in #print axioms gpu_div_branch_no_barrier

/-- Theorem 3: Validated GPU IR guarantees lockstep barrier convergence across all threads. -/
theorem gpu_balanced_barrier_convergence (cfg : GpuConfig) (env : CondEnv) (s : GpuStmt)
    (ivBound gid tid1 tid2 iv : Nat) (h : checkStmt cfg false ivBound s = true) :
    barrierTrace env gid tid1 iv s = barrierTrace env gid tid2 iv s := by
  induction s with
  | nop | load _ _ | barrier _ => rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [checkStmt, Bool.and_eq_true] at h
    simp [barrierTrace, ih1 h.1, ih2 h.2]
  | ite c t e iht ihe =>
    cases c with
    | uniform id =>
      simp only [checkStmt, nextDiv, Bool.and_eq_true] at h
      by_cases hu : env.uPred id gid iv = true
      · simp [barrierTrace, evalCond, hu, iht h.1]
      · simp [barrierTrace, evalCond, hu, ihe h.2]
    | divergent _ =>
      simp only [checkStmt, nextDiv, Bool.and_eq_true] at h
      simp only [barrierTrace, gpu_div_branch_no_barrier cfg env _ ivBound gid _ iv h.1,
        gpu_div_branch_no_barrier cfg env _ ivBound gid _ iv h.2, ite_self]
/-- info: 'ZedVerify.GpuSimdHermetic.gpu_balanced_barrier_convergence' depends on axioms: [propext] -/
#guard_msgs in #print axioms gpu_balanced_barrier_convergence

/-- Theorem 4: Valid header + structural IR checks imply zero out-of-bounds global/shared loads. -/
theorem gpu_loads_in_bounds (lim : GpuLimits) (cfg : GpuConfig) (env : CondEnv) (s : GpuStmt)
    (hh : validateHeader lim cfg = true) (inDiv : Bool) (ivBound gid tid iv : Nat)
    (hc : checkStmt cfg inDiv ivBound s = true)
    (hg : gid < cfg.numGroups) (ht : tid < cfg.wgSize) (hi : iv < ivBound)
    (entry : MemSpace × Nat) (hm : entry ∈ loadTrace env gid tid iv s) :
    loadInBounds lim cfg entry.1 entry.2 := by
  have hhd := validateHeader_spec hh
  induction s generalizing inDiv with
  | nop | barrier _ => cases hm
  | load sp idx =>
    simp only [loadTrace, List.mem_singleton] at hm
    subst hm
    cases sp with
    | global =>
      simp only [checkStmt, decide_eq_true_eq] at hc
      exact Nat.lt_of_le_of_lt (affine_eval_le_maxVal idx gid tid iv _ _ _ hg ht hi) hc
    | shared =>
      simp only [checkStmt, decide_eq_true_eq] at hc
      have hlt : idx.eval gid tid iv < cfg.sharedElems := by
        rw [show idx.eval gid tid iv = idx.eval 0 tid iv by simp [AffineIdx.eval, hc.1]]
        exact Nat.lt_of_le_of_lt (affine_eval_le_maxVal idx 0 tid iv 1 _ _ (by omega) ht hi) hc.2
      have hb := Nat.mul_le_mul_right cfg.elemBytes hlt
      exact ⟨hlt, hb, Nat.le_trans hb hhd.2.2.2.2⟩
  | seq s1 s2 ih1 ih2 =>
    simp only [checkStmt, Bool.and_eq_true] at hc
    simp only [loadTrace, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ih1 inDiv hc.1 h1
    · exact ih2 inDiv hc.2 h2
  | ite c t e iht ihe =>
    simp only [checkStmt, Bool.and_eq_true] at hc
    simp only [loadTrace] at hm
    split at hm
    · exact iht (nextDiv inDiv c) hc.1 hm
    · exact ihe (nextDiv inDiv c) hc.2 hm
/-- info: 'ZedVerify.GpuSimdHermetic.gpu_loads_in_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gpu_loads_in_bounds

/-- Theorem 5: Master hermetic GPU IR soundness (wg bounds, smem budget, barriers, zero OOB loads). -/
theorem gpu_hermetic_kernel_sound (lim : GpuLimits) (cfg : GpuConfig)
    (env : CondEnv) (ivBound : Nat) (body : GpuStmt)
    (hvalid : validateKernel lim cfg ivBound body = true) :
    (0 < cfg.wgSize ∧ cfg.wgSize ≤ lim.maxWg ∧ sharedBytes cfg ≤ lim.maxShared) ∧
    (∀ gid tid1 tid2 iv, barrierTrace env gid tid1 iv body = barrierTrace env gid tid2 iv body) ∧
    (∀ gid tid iv entry, gid < cfg.numGroups -> tid < cfg.wgSize -> iv < ivBound ->
      entry ∈ loadTrace env gid tid iv body -> loadInBounds lim cfg entry.1 entry.2) := by
  simp only [validateKernel, Bool.and_eq_true] at hvalid
  have hhd := validateHeader_spec hvalid.1
  exact ⟨⟨hhd.1, hhd.2.1, hhd.2.2.2.2⟩,
    fun gid t1 t2 iv => gpu_balanced_barrier_convergence cfg env body ivBound gid t1 t2 iv hvalid.2,
    fun gid tid iv e hg ht hi hm =>
      gpu_loads_in_bounds lim cfg env body hvalid.1 false ivBound gid tid iv hvalid.2 hg ht hi e hm⟩
/-- info: 'ZedVerify.GpuSimdHermetic.gpu_hermetic_kernel_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gpu_hermetic_kernel_sound

/-- Theorem 6 (Negative Control): Divergent barriers and wg/smem violations fail validation. -/
theorem neg_gpu_structural_violations (lim : GpuLimits) (cfg : GpuConfig)
    (ivBound : Nat) (body : GpuStmt) :
    let bad := GpuStmt.ite (.divergent 0) (.barrier 0) .nop
    let env : CondEnv := { uPred := fun _ _ _ => false, dPred := fun _ _ tid _ => decide (tid = 0) }
    (validateKernel lim cfg ivBound bad = false ∧
      barrierTrace env 0 0 0 bad ≠ barrierTrace env 0 1 0 bad) ∧
    ((cfg.wgSize = 0 ∨ lim.maxWg < cfg.wgSize ∨ lim.maxShared < sharedBytes cfg) ->
      validateKernel lim cfg ivBound body = false) := by
  refine ⟨⟨by simp [validateKernel, checkStmt, nextDiv], by simp [barrierTrace, evalCond]⟩, fun hbad => ?_⟩
  have hh : validateHeader lim cfg = false := by simp only [validateHeader, decide_eq_false_iff_not]; omega
  simp [validateKernel, hh]
/-- info: 'ZedVerify.GpuSimdHermetic.neg_gpu_structural_violations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms neg_gpu_structural_violations

/-! ## Part B: SIMD Explicit-Vector-Length (EVL) Tail Masking -/

def fullLoopIndices (k vl : Nat) : List Nat :=
  match k with
  | 0 => []
  | k' + 1 => fullLoopIndices k' vl ++ (List.range vl).map (fun l => k' * vl + l)
def tailMaskIndices (n vl : Nat) : List Nat :=
  ((List.range vl).filter (fun l => decide (l < n % vl))).map (fun l => (n / vl) * vl + l)
def evlWriteTrace (n vl : Nat) : List Nat := fullLoopIndices (n / vl) vl ++ tailMaskIndices n vl
def applyTrace {α : Type} (src : Nat -> α) (f : α -> α) (dst : Nat -> α) (tr : List Nat) : Nat -> α :=
  tr.foldl (fun d idx i => if i = idx then f (src idx) else d i) dst

private theorem range_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun l => a + l) := by
  induction b with
  | zero => simp
  | succ b' ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append]
    simp [List.append_assoc]

private theorem fullLoopIndices_eq_range (k vl : Nat) : fullLoopIndices k vl = List.range (k * vl) := by
  induction k with
  | zero => simp [fullLoopIndices]
  | succ k' ih => rw [fullLoopIndices, ih, Nat.add_mul, Nat.one_mul, range_add]

private theorem filter_range_lt (m vl : Nat) (h : m ≤ vl) :
    (List.range vl).filter (fun l => decide (l < m)) = List.range m := by
  induction vl with
  | zero => simp [Nat.le_zero.mp h]
  | succ vl' ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hle : m ≤ vl'
    · have hf : decide (vl' < m) = false := by simp only [decide_eq_false_iff_not]; omega
      simp [ih hle, hf]
    · have heq : m = vl' + 1 := by omega
      subst heq
      rw [List.filter_eq_self.mpr (by intro x hx; simp only [List.mem_range] at hx; simp; omega)]
      simp [List.range_succ]

private theorem applyTrace_spec {α : Type} (src : Nat -> α) (f : α -> α)
    (tr : List Nat) (dst : Nat -> α) (i : Nat) :
    applyTrace src f dst tr i = if i ∈ tr then f (src i) else dst i := by
  induction tr generalizing dst with
  | nil => simp [applyTrace]
  | cons x xs ih =>
    simp only [applyTrace, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases hmem : i ∈ xs
    · simp [hmem]
    · by_cases heq : i = x <;> simp [hmem, heq]

/-- Theorem 7: The EVL write trace equals `List.range n` for any `n` and `0 < vl`. -/
theorem evl_write_trace_eq_range (n vl : Nat) (hvl : 0 < vl) :
    evlWriteTrace n vl = List.range n := by
  unfold evlWriteTrace tailMaskIndices
  rw [fullLoopIndices_eq_range, filter_range_lt (n % vl) vl (Nat.le_of_lt (Nat.mod_lt n hvl)),
    ← range_add, Nat.mul_comm (n / vl) vl, Nat.div_add_mod]
/-- info: 'ZedVerify.GpuSimdHermetic.evl_write_trace_eq_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evl_write_trace_eq_range

/-- Theorem 8: EVL covers every `0 <= i < n` exactly once and writes zero out-of-bounds lanes. -/
theorem evl_exact_once_zero_oob (n vl : Nat) (hvl : 0 < vl) :
    (∀ i, i < n -> (evlWriteTrace n vl).count i = 1) ∧
    (∀ i, n ≤ i -> (evlWriteTrace n vl).count i = 0) := by
  rw [evl_write_trace_eq_range n vl hvl]
  refine ⟨fun i hi => by simp [hi], fun i hi => ?_⟩
  exact List.count_eq_zero.mpr (by simp only [List.mem_range]; omega)
/-- info: 'ZedVerify.GpuSimdHermetic.evl_exact_once_zero_oob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evl_exact_once_zero_oob

/-- Theorem 9: Every `i < n` has unique injective `(chunk, lane)` EVL partition coordinates. -/
theorem evl_partition_coords_unique (n vl : Nat) (hvl : 0 < vl) :
    (∀ i, i < n ->
      (i / vl) * vl + i % vl = i ∧ i % vl < vl ∧
      (i / vl < n / vl ∨ (i / vl = n / vl ∧ i % vl < n % vl))) ∧
    (∀ c1 l1 c2 l2, l1 < vl -> l2 < vl -> c1 * vl + l1 = c2 * vl + l2 -> c1 = c2 ∧ l1 = l2) := by
  constructor
  · intro i hi
    have hdiv : (i / vl) * vl + i % vl = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i vl
    refine ⟨hdiv, Nat.mod_lt i hvl, ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.div_le_div_right (Nat.le_of_lt hi)) with hlt | heq
    · exact Or.inl hlt
    · have hn : (n / vl) * vl + n % vl = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n vl
      rw [heq] at hdiv
      exact Or.inr ⟨heq, by omega⟩
  · have hproj : ∀ c l, l < vl -> (c * vl + l) / vl = c := fun c l hl => by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hvl, Nat.div_eq_of_lt hl, Nat.zero_add]
    intro c1 l1 c2 l2 hl1 hl2 heq
    have hc : c1 = c2 := by rw [← hproj c1 l1 hl1, heq, hproj c2 l2 hl2]
    subst hc
    exact ⟨rfl, by omega⟩
/-- info: 'ZedVerify.GpuSimdHermetic.evl_partition_coords_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evl_partition_coords_unique

/-- Theorem 10: Buffer-level EVL soundness (`i < n` updated to `f (src i)`, `i >= n` untouched). -/
theorem evl_exec_buf_sound {α : Type} (src dstInit : Nat -> α) (f : α -> α)
    (n vl : Nat) (hvl : 0 < vl) :
    (∀ i, i < n -> applyTrace src f dstInit (evlWriteTrace n vl) i = f (src i)) ∧
    (∀ i, n ≤ i -> applyTrace src f dstInit (evlWriteTrace n vl) i = dstInit i) := by
  rw [evl_write_trace_eq_range n vl hvl]
  exact ⟨fun i hi => by rw [applyTrace_spec]; simp [hi],
    fun i hi => by rw [applyTrace_spec]; simp [Nat.not_lt.mpr hi]⟩
/-- info: 'ZedVerify.GpuSimdHermetic.evl_exec_buf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evl_exec_buf_sound

/-- Theorem 11 (Negative Control): Unmasked full-width tail on `n % vl != 0` writes OOB index `n`. -/
theorem neg_evl_unmasked_tail_oob {α : Type} (src dstInit : Nat -> α) (f : α -> α)
    (n vl : Nat) (hvl : 0 < vl) (hrem : n % vl ≠ 0) (hdiff : f (src n) ≠ dstInit n) :
    let unmasked := fullLoopIndices (n / vl) vl ++
      (if n % vl = 0 then [] else (List.range vl).map (fun l => (n / vl) * vl + l))
    n ∈ unmasked ∧ applyTrace src f dstInit unmasked n ≠ dstInit n := by
  have hn : (n / vl) * vl + n % vl = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n vl
  have hmem : n ∈ fullLoopIndices (n / vl) vl ++
      (if n % vl = 0 then [] else (List.range vl).map (fun l => (n / vl) * vl + l)) := by
    simp only [hrem, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨n % vl, Nat.mod_lt n hvl, hn⟩
  exact ⟨hmem, by rw [applyTrace_spec]; simp [hmem, hdiff]⟩
/-- info: 'ZedVerify.GpuSimdHermetic.neg_evl_unmasked_tail_oob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_evl_unmasked_tail_oob

/-! ## Part C: Unsigned FastDiv Magic Multiplier Soundness -/

/-- Theorem 12: General unsigned FastDiv exactness `(x * m) >>> (W + s) = x / d`. -/
theorem fastdiv_magic_exact (W s d m x : Nat) (hd : 0 < d)
    (hge : 2 ^ (W + s) ≤ m * d) (herr : x * (m * d - 2 ^ (W + s)) < 2 ^ (W + s)) :
    (x * m) >>> (W + s) = x / d := by
  rw [Nat.shiftRight_eq_div_pow]
  let P := 2 ^ (W + s); let e := m * d - P; let q := x / d; let r := x % d
  have hPpos : 0 < P := Nat.two_pow_pos (W + s)
  have herr' : x * e < P := herr
  have hmd : m * d = P + e := by omega
  have hx : q * d + r = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x d
  have hlo : q * P ≤ x * m := Nat.le_trans (Nat.mul_le_mul_left q hge) <| by
    rw [← Nat.mul_assoc, Nat.mul_comm (q * m) d, ← Nat.mul_assoc, Nat.mul_comm d q]
    exact Nat.mul_le_mul_right m (by omega)
  have hhi_d : (x * m) * d < ((q + 1) * P) * d := by
    have hmul : (x * m) * d = q * d * P + r * P + x * e := by
      rw [Nat.mul_assoc, hmd, Nat.mul_add, ← hx, Nat.add_mul]
    have hrhs : ((q + 1) * P) * d = q * d * P + d * P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc q P d, Nat.mul_comm P d, ← Nat.mul_assoc]
    have hrstep : (r + 1) * P ≤ d * P := Nat.mul_le_mul_right P (Nat.mod_lt x hd)
    have hradd : (r + 1) * P = r * P + P := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hhi : x * m < q * P + P := by
    have := Nat.lt_of_mul_lt_mul_right hhi_d
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hdiff : x * m = P * q + (x * m - q * P) := by rw [Nat.mul_comm P q]; omega
  show (x * m) / P = q
  rw [hdiff, Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
/-- info: 'ZedVerify.GpuSimdHermetic.fastdiv_magic_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fastdiv_magic_exact

private theorem fastdiv_ceil_exact_width (W s d x : Nat) (hd : 0 < d) (hds : d ≤ 2 ^ s)
    (hx : x < 2 ^ W) : (x * (2 ^ (W + s) / d + 1)) >>> (W + s) = x / d := by
  have hdiv := Nat.div_add_mod (2 ^ (W + s)) d
  have hmod_lt : 2 ^ (W + s) % d < d := Nat.mod_lt _ hd
  have hmul : (2 ^ (W + s) / d + 1) * d = 2 ^ (W + s) + (d - 2 ^ (W + s) % d) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (W + s) / d) d]; omega
  have h1 := Nat.mul_le_mul_left x (show (2 ^ (W + s) / d + 1) * d - 2 ^ (W + s) ≤ 2 ^ s by omega)
  have h2 : x * 2 ^ s < 2 ^ W * 2 ^ s := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos s)
  rw [← Nat.pow_add] at h2
  exact fastdiv_magic_exact W s d (2 ^ (W + s) / d + 1) x hd (by omega) (Nat.lt_of_le_of_lt h1 h2)

/-- Theorem 13: Exact 32-bit `(x * m) >>> (32 + s)` and 64-bit `(x * m) >>> (64 + s)` FastDiv. -/
theorem fastdiv_ceil_exact_32_64 (s d : Nat) (hd : 0 < d) (hds : d ≤ 2 ^ s) :
    (∀ x, x < 2 ^ 32 -> (x * (2 ^ (32 + s) / d + 1)) >>> (32 + s) = x / d) ∧
    (∀ x, x < 2 ^ 64 -> (x * (2 ^ (64 + s) / d + 1)) >>> (64 + s) = x / d) :=
  ⟨fun x hx => fastdiv_ceil_exact_width 32 s d x hd hds hx,
   fun x hx => fastdiv_ceil_exact_width 64 s d x hd hds hx⟩
/-- info: 'ZedVerify.GpuSimdHermetic.fastdiv_ceil_exact_32_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fastdiv_ceil_exact_32_64

def validFastDiv64 (d l : Nat) : Bool := decide (1 ≤ l ∧ l ≤ 64 ∧ 2 ^ (l - 1) < d ∧ d ≤ 2 ^ l)
def magicMul64 (d l : Nat) : Nat := 2 ^ (64 + l) / d + 1 - 2 ^ 64
def evalFastDiv64 (d l u : Nat) : Nat :=
  let t := (u * magicMul64 d l) >>> 64; (((u - t) >>> 1) + t) >>> (l - 1)

/-- Theorem 14: Exactness and 64-bit overflow-freedom of Zed's `umulhi` FastDiv lowering. -/
theorem zed_fastdiv64_umulhi_sound (d l : Nat) (hv : validFastDiv64 d l = true) :
    magicMul64 d l < 2 ^ 64 ∧
    (∀ u, u < 2 ^ 64 ->
      (u * magicMul64 d l) >>> 64 ≤ u ∧
      ((u - (u * magicMul64 d l) >>> 64) >>> 1) + (u * magicMul64 d l) >>> 64 < 2 ^ 64 ∧
      evalFastDiv64 d l u = u / d ∧ u - evalFastDiv64 d l u * d = u % d) := by
  have hls : 1 ≤ l ∧ l ≤ 64 ∧ 2 ^ (l - 1) < d ∧ d ≤ 2 ^ l := by simpa [validFastDiv64] using hv
  have h2l : 0 < 2 ^ (l - 1) := Nat.two_pow_pos (l - 1)
  have hdpos : 0 < d := by omega
  have h264 : 0 < 2 ^ 64 := Nat.two_pow_pos 64
  have hm_ge : 2 ^ 64 ≤ 2 ^ (64 + l) / d + 1 :=
    Nat.le_trans ((Nat.le_div_iff_mul_le hdpos).mpr
      (by rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ hls.2.2.2)) (Nat.le_succ _)
  have hm_lt : 2 ^ (64 + l) / d + 1 < 2 ^ 65 := by
    have h64l : 2 ^ (64 + l) = 2 ^ 65 * 2 ^ (l - 1) := by rw [← Nat.pow_add]; congr 1; omega
    have hpow63 : 2 ^ (l - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have hsub : (2 ^ 65 - 1) * (2 ^ (l - 1) + 1) =
        2 ^ 65 * 2 ^ (l - 1) + 2 ^ 65 - (2 ^ (l - 1) + 1) := by
      rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have hdiv_lt : 2 ^ (64 + l) / d < 2 ^ 65 - 1 :=
      (Nat.div_lt_iff_lt_mul hdpos).mpr
        (Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ hls.2.2.1))
    omega
  have hmagic_lt : magicMul64 d l < 2 ^ 64 := by unfold magicMul64; omega
  refine ⟨hmagic_lt, fun u hu => ?_⟩
  let m' := magicMul64 d l; let t := (u * m') >>> 64
  have ht_le : t ≤ u := by
    rw [show t = u * m' / 2 ^ 64 from Nat.shiftRight_eq_div_pow _ _]
    exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left u (Nat.le_of_lt hmagic_lt)))
      (Nat.le_of_eq (Nat.mul_div_cancel u h264))
  have hstep1 : ((u - t) >>> 1) + t = (u + t) / 2 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one,
      show u + t = (u - t) + 2 * t by omega, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  have hstep2 : u + t = u * (2 ^ (64 + l) / d + 1) / 2 ^ 64 := by
    rw [show 2 ^ (64 + l) / d + 1 = 2 ^ 64 + m' by unfold m' magicMul64; omega,
      Nat.mul_add, Nat.mul_comm u (2 ^ 64), Nat.mul_add_div h264,
      show t = u * m' / 2 ^ 64 from Nat.shiftRight_eq_div_pow _ _]
  have heval : evalFastDiv64 d l u = u / d := by
    show (((u - t) >>> 1) + t) >>> (l - 1) = u / d
    rw [hstep1, hstep2, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    have hp : 2 ^ 64 * (2 * 2 ^ (l - 1)) = 2 ^ (64 + l) := by
      rw [← Nat.pow_one 2, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [hp, ← Nat.shiftRight_eq_div_pow]
    exact fastdiv_ceil_exact_width 64 l d u hdpos hls.2.2.2 hu
  have hrem := Nat.div_add_mod u d; rw [Nat.mul_comm] at hrem
  exact ⟨ht_le, by show ((u - t) >>> 1) + t < 2 ^ 64; rw [Nat.shiftRight_eq_div_pow]; omega,
    heval, by rw [heval]; omega⟩
/-- info: 'ZedVerify.GpuSimdHermetic.zed_fastdiv64_umulhi_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zed_fastdiv64_umulhi_sound

/-- Theorem 15 (Negative Control): `d = 0` is rejected and admits no Euclidean quotient. -/
theorem neg_fastdiv_zero_divisor :
    (∀ l, validFastDiv64 0 l = false) ∧ (∀ q, ¬ (q * 0 ≤ 1 ∧ 1 < (q + 1) * 0)) := by
  refine ⟨fun l => ?_, fun q h => by omega⟩
  have hpos := Nat.two_pow_pos (l - 1)
  simp only [validFastDiv64, decide_eq_false_iff_not]; omega
/-- info: 'ZedVerify.GpuSimdHermetic.neg_fastdiv_zero_divisor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms neg_fastdiv_zero_divisor

/-- Theorem 16 (Negative Control): Under-approximated `m` (`m * d < 2^(W + s)`) fails at `x = d`. -/
theorem neg_fastdiv_underapprox_magic (W s d m : Nat) (hd : 0 < d)
    (hunder : m * d < 2 ^ (W + s)) :
    (d * m) >>> (W + s) ≠ d / d ∧
    (2 ^ (W + s) % d ≠ 0 -> (d * (2 ^ (W + s) / d)) >>> (W + s) ≠ d / d) := by
  have h1 : (d * m) >>> (W + s) = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm]; exact Nat.div_eq_of_lt hunder
  have hdiv : d / d = 1 := Nat.div_self hd
  refine ⟨by rw [h1, hdiv]; decide, fun hmod => ?_⟩
  have hfl : d * (2 ^ (W + s) / d) < 2 ^ (W + s) := by have := Nat.div_add_mod (2 ^ (W + s)) d; omega
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hfl, hdiv]; decide
/-- info: 'ZedVerify.GpuSimdHermetic.neg_fastdiv_underapprox_magic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms neg_fastdiv_underapprox_magic

end ZedVerify.GpuSimdHermetic
