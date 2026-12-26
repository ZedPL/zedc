/-!
# CLAUDE L8/L9/L10 Machine-Code Verifier Separate Int/XMM ABI Secret-Mask & Wide-Store Soundness
Zero-trust standalone (`Init`-only) Lean 4.36.0 soundness formalization for `ZedPL/zedc`:
1. **SysV AMD64 Separate GPR/XMM ABI Secret-Mask Assignment (`CLAUDE L8`)**:
   Models `check_ext.zed:compute_secret_arg_masks` with independent integer (`rdi..r9`,
   `0..5`) and XMM (`xmm0..xmm7`, `0..7`) parameter counters plus 2-GPR tagged pairs,
   proving within-class injectivity, frame-register disjointness, cross-class non-aliasing,
   cross-class insertion invariance, and exact secret bit assignment.
2. **Disjoint Register-Class Tracking & 16-Byte Dual-Slot Stack Stores (`CLAUDE L9/L10`)**:
   Models `mop_verify_types.zed` and `mop_verify_ct.zed` over separate 16-bit GPR/XMM
   secret masks, 128-bit `movaps` dual-slot stack stores (`[rbp+off]` and `[rbp+off+8]`),
   explicit `movq` cross-class transfers, flag taint, and `ret` exit-scrub enforcement.
3. **Relational Non-Interference & Secret-Branch Completeness**:
   Proves single-step simulation, multi-step branch-trace non-interference, universal
   secret-branch rejection, end-to-end ABI-to-machine-code non-interference, and CFG
   lattice-join monotonicity.
4. **Negative Counterexamples & Buggy-Verifier Refutations**:
   Proves concrete rejection of GPR, XMM, `movq`-transferred, and `movaps` upper-half
   secret branches, rejection of half-slot `wipe8` before `ret`, and formal refutation
   of both the pre-L8 unified ABI counter and the pre-L9 single-slot `movaps` model.
-/

namespace MopVerifyAbiRegClassSecretMaskSound

/-! ## 1. Architectural x86-64 Register Encodings, SysV ABI Tables & Bitmasks -/
abbrev RegId := Fin 16
def REG_RAX : RegId := ⟨0, by decide⟩
def REG_RCX : RegId := ⟨1, by decide⟩
def REG_RDX : RegId := ⟨2, by decide⟩
def REG_RBX : RegId := ⟨3, by decide⟩
def REG_RSP : RegId := ⟨4, by decide⟩
def REG_RBP : RegId := ⟨5, by decide⟩
def REG_RSI : RegId := ⟨6, by decide⟩
def REG_RDI : RegId := ⟨7, by decide⟩
def REG_R8  : RegId := ⟨8, by decide⟩
def REG_R9  : RegId := ⟨9, by decide⟩
def XMM0    : RegId := ⟨0, by decide⟩
def XMM1    : RegId := ⟨1, by decide⟩
def XMM7    : RegId := ⟨7, by decide⟩

/-- SysV AMD64 integer parameter table: `0..5 ↦ [rdi, rsi, rdx, rcx, r8, r9]`. -/
def sysvGprArg : Nat → Option RegId
  | 0 => some REG_RDI | 1 => some REG_RSI | 2 => some REG_RDX
  | 3 => some REG_RCX | 4 => some REG_R8  | 5 => some REG_R9 | _ => none

/-- SysV AMD64 XMM parameter table: `0..7 ↦ xmm0..xmm7`. -/
def sysvXmmArg (idx : Nat) : Option RegId :=
  if h : idx < 8 then some ⟨idx, by omega⟩ else none

/-- 16-bit register taint mask queries and updates (`mop_checks.zed:bit_is_set` / `bit_set`). -/
def maskHas (m : Nat) (r : RegId) : Bool := ((m >>> r.val) &&& 1) == 1
def maskSet (m : Nat) (r : RegId) : Nat := m ||| (1 <<< r.val)
def maskClear (m : Nat) (r : RegId) : Nat := m &&& (65535 ^^^ (1 <<< r.val))
def maskAssign (m : Nat) (r : RegId) (b : Bool) : Nat := if b then maskSet m r else maskClear m r
def maskOr (a b : Nat) : Nat := a ||| b
private theorem maskHas_eq_testBit (m : Nat) (r : RegId) : maskHas m r = m.testBit r.val := by
  unfold maskHas; rw [Nat.testBit, Nat.and_one_is_mod]
  have hlt : (m >>> r.val) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (by omega : (m >>> r.val) % 2 = 0 ∨ (m >>> r.val) % 2 = 1) with h | h <;> simp [h]
private theorem testBit_65535 (r : RegId) : (65535 : Nat).testBit r.val = true := by
  revert r; decide
private theorem testBit_one_ne_zero {k : Nat} (hk : k ≠ 0) : (1 : Nat).testBit k = false := by
  cases k with
  | zero => exact absurd rfl hk
  | succ n =>
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have h2 : 2 ≤ 2 ^ (n + 1) := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hdiv : 1 / 2 ^ (n + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
private theorem testBit_shiftLeft_one_ne (r s : RegId) (hne : s ≠ r) :
    (1 <<< r.val).testBit s.val = false := by
  have hneVal : s.val ≠ r.val := fun h => hne (Fin.ext h)
  rw [Nat.testBit_shiftLeft]
  by_cases hge : r.val ≤ s.val
  · simp [hge, testBit_one_ne_zero (by omega : s.val - r.val ≠ 0)]
  · simp [hge]
theorem maskHas_zero (r : RegId) : maskHas 0 r = false := by
  rw [maskHas_eq_testBit]; simp
theorem maskHas_maskSet_self (m : Nat) (r : RegId) : maskHas (maskSet m r) r = true := by
  rw [maskHas_eq_testBit]; unfold maskSet; simp [Nat.testBit_or, Nat.testBit_shiftLeft]
theorem maskHas_maskSet_ne (m : Nat) (r s : RegId) (hne : s ≠ r) :
    maskHas (maskSet m r) s = maskHas m s := by
  rw [maskHas_eq_testBit, maskHas_eq_testBit]; unfold maskSet
  simp [Nat.testBit_or, testBit_shiftLeft_one_ne r s hne]
theorem maskHas_maskClear_self (m : Nat) (r : RegId) : maskHas (maskClear m r) r = false := by
  rw [maskHas_eq_testBit]; unfold maskClear
  simp [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_65535 r]
theorem maskHas_maskClear_ne (m : Nat) (r s : RegId) (hne : s ≠ r) :
    maskHas (maskClear m r) s = maskHas m s := by
  rw [maskHas_eq_testBit, maskHas_eq_testBit]; unfold maskClear
  simp [Nat.testBit_and, Nat.testBit_xor, testBit_65535 s, testBit_shiftLeft_one_ne r s hne]
theorem maskHas_maskAssign_self (m : Nat) (r : RegId) (b : Bool) :
    maskHas (maskAssign m r b) r = b := by
  cases b <;> simp [maskAssign, maskHas_maskSet_self, maskHas_maskClear_self]
theorem maskHas_maskAssign_ne (m : Nat) (r s : RegId) (b : Bool) (hne : s ≠ r) :
    maskHas (maskAssign m r b) s = maskHas m s := by
  cases b <;> simp [maskAssign, maskHas_maskSet_ne m r s hne, maskHas_maskClear_ne m r s hne]
theorem maskHas_maskOr (a b : Nat) (r : RegId) :
    maskHas (maskOr a b) r = (maskHas a r || maskHas b r) := by
  rw [maskHas_eq_testBit, maskHas_eq_testBit, maskHas_eq_testBit]; unfold maskOr; simp [Nat.testBit_or]

/-- Theorem 1: SysV GPR argument slots `0..5` map injectively to distinct physical GPRs. -/
theorem sysvGprArg_inj {i j : Nat} {r : RegId}
    (hi : sysvGprArg i = some r) (hj : sysvGprArg j = some r) : i = j := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | _ | j <;>
  simp [sysvGprArg] at hi hj <;>
  (try (subst hi; cases hj; rfl)) <;>
  (subst hi; exfalso; revert hj; decide)

/-- Theorem 2: SysV GPR argument registers are never stack/frame pointers (`RSP`, `RBP`). -/
theorem sysvGprArg_ne_frame {i : Nat} {r : RegId} (h : sysvGprArg i = some r) :
    r ≠ REG_RSP ∧ r ≠ REG_RBP := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [sysvGprArg] at h
  all_goals (subst h; decide)

/-- Theorem 3: SysV XMM argument slots `0..7` map injectively to distinct XMM registers. -/
theorem sysvXmmArg_inj {i j : Nat} {r : RegId}
    (hi : sysvXmmArg i = some r) (hj : sysvXmmArg j = some r) : i = j := by
  unfold sysvXmmArg at hi hj; split at hi <;> split at hj <;> simp at hi hj
  simpa using congrArg Fin.val (hi.trans hj.symm)

/-! ## 2. Separate Int / XMM Parameter-Class Assignment (`CLAUDE L8`) -/

inductive ParamClass where | intScalar | f64Xmm | taggedPair deriving DecidableEq, Repr

structure ParamSpec where
  pclass   : ParamClass
  isSecret : Bool
  deriving DecidableEq, Repr

structure AbiAcc where
  gIdx    : Nat
  xIdx    : Nat
  gprMask : Nat
  xmmMask : Nat
  deriving DecidableEq, Repr
def abiAccInit : AbiAcc := ⟨0, 0, 0, 0⟩
def setOptReg (m : Nat) (o : Option RegId) (sec : Bool) : Nat :=
  if sec then match o with | some r => maskSet m r | none => m else m

/-- Exact step of `compute_secret_arg_masks` (`check_ext.zed:388-419`). -/
def assignParam (acc : AbiAcc) (p : ParamSpec) : AbiAcc :=
  match p.pclass with
  | .f64Xmm =>
    { acc with xIdx := acc.xIdx + 1, xmmMask := setOptReg acc.xmmMask (sysvXmmArg acc.xIdx) p.isSecret }
  | .taggedPair =>
    let m1 := setOptReg acc.gprMask (sysvGprArg acc.gIdx) p.isSecret
    let m2 := setOptReg m1 (sysvGprArg (acc.gIdx + 1)) p.isSecret
    { acc with gIdx := acc.gIdx + 2, gprMask := m2 }
  | .intScalar =>
    { acc with gIdx := acc.gIdx + 1, gprMask := setOptReg acc.gprMask (sysvGprArg acc.gIdx) p.isSecret }
def computeSecretArgMasksFrom (acc : AbiAcc) (ps : List ParamSpec) : AbiAcc := ps.foldl assignParam acc
def computeSecretArgMasks (ps : List ParamSpec) : AbiAcc := computeSecretArgMasksFrom abiAccInit ps

/-- Theorem 4: Integer and tagged-pair parameters never modify `xmmMask` or `xIdx`. -/
theorem assignParam_nonXmm_preserves_xmm (acc : AbiAcc) (p : ParamSpec) (h : p.pclass ≠ .f64Xmm) :
    (assignParam acc p).xmmMask = acc.xmmMask ∧ (assignParam acc p).xIdx = acc.xIdx := by
  cases hp : p.pclass with
  | f64Xmm => exact absurd hp h
  | intScalar => simp [assignParam, hp]
  | taggedPair => simp [assignParam, hp]

/-- Theorem 5: `f64Xmm` parameters never modify `gprMask` or `gIdx`. -/
theorem assignParam_xmm_preserves_gpr (acc : AbiAcc) (sec : Bool) :
    (assignParam acc ⟨.f64Xmm, sec⟩).gprMask = acc.gprMask ∧
    (assignParam acc ⟨.f64Xmm, sec⟩).gIdx = acc.gIdx := by
  simp [assignParam]

/-- Theorem 6: All-public parameter signatures produce zero GPR and XMM secret masks. -/
theorem computeSecretArgMasks_allPublic_zero (ps : List ParamSpec)
    (hpub : ∀ p ∈ ps, p.isSecret = false) :
    (computeSecretArgMasks ps).gprMask = 0 ∧ (computeSecretArgMasks ps).xmmMask = 0 := by
  suffices ∀ acc, acc.gprMask = 0 → acc.xmmMask = 0 →
      (computeSecretArgMasksFrom acc ps).gprMask = 0 ∧ (computeSecretArgMasksFrom acc ps).xmmMask = 0 from
    this abiAccInit rfl rfl
  induction ps with
  | nil => intro acc hg hx; exact ⟨hg, hx⟩
  | cons p rest ih =>
    intro acc hg hx
    have hp : p.isSecret = false := hpub p (List.mem_cons_self ..)
    apply ih (fun q hq => hpub q (List.mem_cons_of_mem _ hq))
    · cases hc : p.pclass <;> simp [assignParam, setOptReg, hp, hc, hg]
    · cases hc : p.pclass <;> simp [assignParam, setOptReg, hp, hc, hx]

/-- Theorem 7: Stripping all `f64Xmm` parameters leaves `gprMask` and `gIdx` invariant. -/
theorem computeSecretArgMasks_gpr_independent_of_f64 (ps : List ParamSpec) :
    let nonXmm := ps.filter (fun p => p.pclass != .f64Xmm)
    (computeSecretArgMasks ps).gprMask = (computeSecretArgMasks nonXmm).gprMask ∧
    (computeSecretArgMasks ps).gIdx = (computeSecretArgMasks nonXmm).gIdx := by
  suffices ∀ acc1 acc2, acc1.gprMask = acc2.gprMask → acc1.gIdx = acc2.gIdx →
      (computeSecretArgMasksFrom acc1 ps).gprMask =
        (computeSecretArgMasksFrom acc2 (ps.filter (fun p => p.pclass != .f64Xmm))).gprMask ∧
      (computeSecretArgMasksFrom acc1 ps).gIdx =
        (computeSecretArgMasksFrom acc2 (ps.filter (fun p => p.pclass != .f64Xmm))).gIdx from
    this abiAccInit abiAccInit rfl rfl
  induction ps with
  | nil => intro acc1 acc2 hgm hgi; exact ⟨hgm, hgi⟩
  | cons p rest ih =>
    intro acc1 acc2 hgm hgi
    cases hp : p.pclass with
    | f64Xmm =>
      simp only [computeSecretArgMasksFrom, List.foldl, List.filter, hp, bne_self_eq_false]
      exact ih (assignParam acc1 p) acc2 (by simp [assignParam, hp, hgm]) (by simp [assignParam, hp, hgi])
    | intScalar =>
      simp only [computeSecretArgMasksFrom, List.foldl, List.filter, hp, bne]
      exact ih (assignParam acc1 p) (assignParam acc2 p)
        (by simp [assignParam, hp, hgm, hgi]) (by simp [assignParam, hp, hgi])
    | taggedPair =>
      simp only [computeSecretArgMasksFrom, List.foldl, List.filter, hp, bne]
      exact ih (assignParam acc1 p) (assignParam acc2 p)
        (by simp [assignParam, hp, hgm, hgi]) (by simp [assignParam, hp, hgi])

/-- Theorem 8: Stripping all integer/tagged parameters leaves `xmmMask` and `xIdx` invariant. -/
theorem computeSecretArgMasks_xmm_independent_of_gpr (ps : List ParamSpec) :
    let onlyXmm := ps.filter (fun p => p.pclass == .f64Xmm)
    (computeSecretArgMasks ps).xmmMask = (computeSecretArgMasks onlyXmm).xmmMask ∧
    (computeSecretArgMasks ps).xIdx = (computeSecretArgMasks onlyXmm).xIdx := by
  suffices ∀ acc1 acc2, acc1.xmmMask = acc2.xmmMask → acc1.xIdx = acc2.xIdx →
      (computeSecretArgMasksFrom acc1 ps).xmmMask =
        (computeSecretArgMasksFrom acc2 (ps.filter (fun p => p.pclass == .f64Xmm))).xmmMask ∧
      (computeSecretArgMasksFrom acc1 ps).xIdx =
        (computeSecretArgMasksFrom acc2 (ps.filter (fun p => p.pclass == .f64Xmm))).xIdx from
    this abiAccInit abiAccInit rfl rfl
  induction ps with
  | nil => intro acc1 acc2 hxm hxi; exact ⟨hxm, hxi⟩
  | cons p rest ih =>
    intro acc1 acc2 hxm hxi
    cases hp : p.pclass with
    | f64Xmm =>
      simp only [computeSecretArgMasksFrom, List.foldl, List.filter, hp, beq_self_eq_true]
      exact ih (assignParam acc1 p) (assignParam acc2 p)
        (by simp [assignParam, hp, hxm, hxi]) (by simp [assignParam, hp, hxi])
    | intScalar =>
      simp only [computeSecretArgMasksFrom, List.foldl, List.filter, hp]
      exact ih (assignParam acc1 p) acc2 (by simp [assignParam, hp, hxm]) (by simp [assignParam, hp, hxi])
    | taggedPair =>
      simp only [computeSecretArgMasksFrom, List.foldl, List.filter, hp]
      exact ih (assignParam acc1 p) acc2 (by simp [assignParam, hp, hxm]) (by simp [assignParam, hp, hxi])
private theorem maskHas_setOptReg_mono (m : Nat) (o : Option RegId) (sec : Bool) (r : RegId)
    (h : maskHas m r = true) : maskHas (setOptReg m o sec) r = true := by
  unfold setOptReg; split
  · cases o with
    | none => exact h
    | some r0 =>
      by_cases heq : r = r0
      · subst heq; exact maskHas_maskSet_self m r
      · rw [maskHas_maskSet_ne m r0 r heq]; exact h
  · exact h
private theorem computeSecretArgMasksFrom_gpr_mono (acc : AbiAcc) (ps : List ParamSpec) (r : RegId)
    (h : maskHas acc.gprMask r = true) : maskHas (computeSecretArgMasksFrom acc ps).gprMask r = true := by
  induction ps generalizing acc with
  | nil => exact h
  | cons p rest ih =>
    apply ih
    cases hc : p.pclass with
    | f64Xmm => simpa [assignParam, hc] using h
    | intScalar => simpa [assignParam, hc] using maskHas_setOptReg_mono acc.gprMask (sysvGprArg acc.gIdx) p.isSecret r h
    | taggedPair =>
      simpa [assignParam, hc] using
        maskHas_setOptReg_mono _ (sysvGprArg (acc.gIdx + 1)) p.isSecret r
          (maskHas_setOptReg_mono acc.gprMask (sysvGprArg acc.gIdx) p.isSecret r h)
private theorem computeSecretArgMasksFrom_xmm_mono (acc : AbiAcc) (ps : List ParamSpec) (r : RegId)
    (h : maskHas acc.xmmMask r = true) : maskHas (computeSecretArgMasksFrom acc ps).xmmMask r = true := by
  induction ps generalizing acc with
  | nil => exact h
  | cons p rest ih =>
    apply ih
    cases hc : p.pclass with
    | f64Xmm => simpa [assignParam, hc] using maskHas_setOptReg_mono acc.xmmMask (sysvXmmArg acc.xIdx) p.isSecret r h
    | intScalar => simpa [assignParam, hc] using h
    | taggedPair => simpa [assignParam, hc] using h

/-- Theorem 9: Any secret `intScalar` parameter at GPR slot `g < 6` sets its SysV GPR bit. -/
theorem computeSecretArgMasks_secret_int_sets_bit (pre post : List ParamSpec) (r : RegId)
    (hslot : sysvGprArg (computeSecretArgMasks pre).gIdx = some r) :
    maskHas (computeSecretArgMasks (pre ++ ⟨.intScalar, true⟩ :: post)).gprMask r = true := by
  unfold computeSecretArgMasks computeSecretArgMasksFrom at hslot ⊢
  rw [List.foldl_append]; simp only [List.foldl]
  apply computeSecretArgMasksFrom_gpr_mono; simp [assignParam, setOptReg, hslot, maskHas_maskSet_self]

/-- Theorem 10: Any secret `f64Xmm` parameter at XMM slot `x < 8` sets its SysV XMM bit. -/
theorem computeSecretArgMasks_secret_xmm_sets_bit (pre post : List ParamSpec) (r : RegId)
    (hslot : sysvXmmArg (computeSecretArgMasks pre).xIdx = some r) :
    maskHas (computeSecretArgMasks (pre ++ ⟨.f64Xmm, true⟩ :: post)).xmmMask r = true := by
  unfold computeSecretArgMasks computeSecretArgMasksFrom at hslot ⊢
  rw [List.foldl_append]; simp only [List.foldl]
  apply computeSecretArgMasksFrom_xmm_mono; simp [assignParam, setOptReg, hslot, maskHas_maskSet_self]

/-- Theorem 11: A secret `taggedPair` at GPR slot `g` sets both `sysvGprArg g` and `sysvGprArg (g+1)`. -/
theorem computeSecretArgMasks_secret_tagged_sets_both (pre post : List ParamSpec) (r0 r1 : RegId)
    (h0 : sysvGprArg (computeSecretArgMasks pre).gIdx = some r0)
    (h1 : sysvGprArg ((computeSecretArgMasks pre).gIdx + 1) = some r1) :
    maskHas (computeSecretArgMasks (pre ++ ⟨.taggedPair, true⟩ :: post)).gprMask r0 = true ∧
    maskHas (computeSecretArgMasks (pre ++ ⟨.taggedPair, true⟩ :: post)).gprMask r1 = true := by
  unfold computeSecretArgMasks computeSecretArgMasksFrom at h0 h1 ⊢
  rw [List.foldl_append]; simp only [List.foldl]
  constructor
  · apply computeSecretArgMasksFrom_gpr_mono; simp only [assignParam]
    apply maskHas_setOptReg_mono; simp [setOptReg, h0, maskHas_maskSet_self]
  · apply computeSecretArgMasksFrom_gpr_mono; simp [assignParam, setOptReg, h1, maskHas_maskSet_self]

/-! ## 3. Machine Semantics, Separate Register Classes & 16-Byte Wide Stores (`CLAUDE L9/L10`) -/
abbrev Word := Nat
abbrev Vec128 := Word × Word

structure ConcState where
  gpr   : RegId → Word
  xmm   : RegId → Vec128
  stack : Int → Word
  flags : Bool
def updReg {α : Type} (f : RegId → α) (r : RegId) (v : α) : RegId → α :=
  fun i => if i = r then v else f i
def updStack (m : Int → Word) (off : Int) (v : Word) : Int → Word :=
  fun a => if a = off then v else m a

inductive MOpInst where
  | movGpr       (dst src : RegId)
  | xorGprSelf   (dst : RegId)
  | movXmm       (dst src : RegId)
  | xorXmmSelf   (dst : RegId)
  | movqXmmToGpr (dst src : RegId)
  | movqGprToXmm (dst src : RegId)
  | store8Gpr    (src : RegId) (off : Int)
  | load8Gpr     (dst : RegId) (off : Int)
  | store16Xmm   (src : RegId) (off : Int)
  | load16Xmm    (dst : RegId) (off : Int)
  | wipe8        (off : Int)
  | wipe16       (off : Int)
  | cmpGpr       (r1 r2 : RegId)
  | ucomisdXmm   (r1 r2 : RegId)
  | jcc          (target : Nat)
  | ret
  deriving DecidableEq, Repr
def stepConc (c : ConcState) : MOpInst → ConcState × Option Bool
  | .movGpr dst src => ({ c with gpr := updReg c.gpr dst (c.gpr src) }, none)
  | .xorGprSelf dst => ({ c with gpr := updReg c.gpr dst 0, flags := true }, none)
  | .movXmm dst src => ({ c with xmm := updReg c.xmm dst (c.xmm src) }, none)
  | .xorXmmSelf dst => ({ c with xmm := updReg c.xmm dst (0, 0) }, none)
  | .movqXmmToGpr dst src => ({ c with gpr := updReg c.gpr dst (c.xmm src).1 }, none)
  | .movqGprToXmm dst src => ({ c with xmm := updReg c.xmm dst (c.gpr src, 0) }, none)
  | .store8Gpr src off => ({ c with stack := updStack c.stack off (c.gpr src) }, none)
  | .load8Gpr dst off => ({ c with gpr := updReg c.gpr dst (c.stack off) }, none)
  | .store16Xmm src off =>
    let v := c.xmm src
    ({ c with stack := updStack (updStack c.stack off v.1) (off + 8) v.2 }, none)
  | .load16Xmm dst off => ({ c with xmm := updReg c.xmm dst (c.stack off, c.stack (off + 8)) }, none)
  | .wipe8 off => ({ c with stack := updStack c.stack off 0 }, none)
  | .wipe16 off => ({ c with stack := updStack (updStack c.stack off 0) (off + 8) 0 }, none)
  | .cmpGpr r1 r2 => ({ c with flags := decide (c.gpr r1 = c.gpr r2) }, none)
  | .ucomisdXmm r1 r2 => ({ c with flags := decide (c.xmm r1 = c.xmm r2) }, none)
  | .jcc _ => (c, some c.flags)
  | .ret => (c, none)
def runConc (c : ConcState) : List MOpInst → ConcState × List (Option Bool)
  | [] => (c, [])
  | ins :: rest => let (c1, obs) := stepConc c ins; let (c2, tr) := runConc c1 rest; (c2, obs :: tr)

structure AbsState where
  gprSec     : Nat
  xmmSec     : Nat
  secSlots   : List Int
  dirtySlots : List Int
  flagsSec   : Bool
  deriving DecidableEq, Repr
def initAbsState (acc : AbiAcc) : AbsState :=
  { gprSec := acc.gprMask, xmmSec := acc.xmmMask, secSlots := [], dirtySlots := [], flagsSec := false }
def slotHas (l : List Int) (off : Int) : Bool := l.contains off
def slotAdd (l : List Int) (off : Int) : List Int := if l.contains off then l else off :: l
def slotRemove (l : List Int) (off : Int) : List Int := l.filter (fun a => a != off)
def slotAssign (l : List Int) (off : Int) (sec : Bool) : List Int := if sec then slotAdd l off else slotRemove l off
def slotAssign16 (l : List Int) (off : Int) (sec : Bool) : List Int := slotAssign (slotAssign l off sec) (off + 8) sec
def dirtyMark (l : List Int) (off : Int) (sec : Bool) : List Int := if sec then slotAdd l off else l
def dirtyMark16 (l : List Int) (off : Int) (sec : Bool) : List Int := dirtyMark (dirtyMark l off sec) (off + 8) sec
theorem slotHas_slotAdd_self (l : List Int) (off : Int) : slotHas (slotAdd l off) off = true := by
  unfold slotHas slotAdd; split
  · assumption
  · simp
theorem slotHas_slotAdd_ne (l : List Int) (off a : Int) (hne : a ≠ off) :
    slotHas (slotAdd l off) a = slotHas l a := by
  unfold slotHas slotAdd; split
  · rfl
  · simp [hne]
theorem slotHas_slotRemove_self (l : List Int) (off : Int) : slotHas (slotRemove l off) off = false := by
  unfold slotHas slotRemove; simp
theorem slotHas_slotRemove_ne (l : List Int) (off a : Int) (hne : a ≠ off) :
    slotHas (slotRemove l off) a = slotHas l a := by
  unfold slotHas slotRemove
  cases h : l.contains a with
  | true =>
    rw [List.contains_iff_exists_mem_beq] at h ⊢
    rcases h with ⟨x, hx, hxa⟩
    have hxe : a = x := by simpa using hxa
    subst hxe
    exact ⟨a, List.mem_filter.mpr ⟨hx, by simp [hne]⟩, by simp⟩
  | false =>
    cases h2 : (l.filter (fun x => x != off)).contains a with
    | false => rfl
    | true =>
      rw [List.contains_iff_exists_mem_beq] at h2; rcases h2 with ⟨x, hx, hxa⟩
      have : l.contains a = true := List.contains_iff_exists_mem_beq.mpr ⟨x, (List.mem_filter.mp hx).1, hxa⟩
      rw [h] at this; cases this
theorem slotHas_slotAssign_self (l : List Int) (off : Int) (b : Bool) :
    slotHas (slotAssign l off b) off = b := by
  cases b <;> simp [slotAssign, slotHas_slotAdd_self, slotHas_slotRemove_self]
theorem slotHas_slotAssign_ne (l : List Int) (off a : Int) (b : Bool) (hne : a ≠ off) :
    slotHas (slotAssign l off b) a = slotHas l a := by
  cases b <;> simp [slotAssign, slotHas_slotAdd_ne l off a hne, slotHas_slotRemove_ne l off a hne]

/-- Abstract single-step verifier (`mop_verify_ct.zed` + `mop_verify_types.zed`). -/
def stepAbs (s : AbsState) : MOpInst → Option AbsState
  | .movGpr dst src => some { s with gprSec := maskAssign s.gprSec dst (maskHas s.gprSec src) }
  | .xorGprSelf dst => some { s with gprSec := maskClear s.gprSec dst, flagsSec := false }
  | .movXmm dst src => some { s with xmmSec := maskAssign s.xmmSec dst (maskHas s.xmmSec src) }
  | .xorXmmSelf dst => some { s with xmmSec := maskClear s.xmmSec dst }
  | .movqXmmToGpr dst src => some { s with gprSec := maskAssign s.gprSec dst (maskHas s.xmmSec src) }
  | .movqGprToXmm dst src => some { s with xmmSec := maskAssign s.xmmSec dst (maskHas s.gprSec src) }
  | .store8Gpr src off =>
    let sec := maskHas s.gprSec src
    some { s with secSlots := slotAssign s.secSlots off sec, dirtySlots := dirtyMark s.dirtySlots off sec }
  | .load8Gpr dst off => some { s with gprSec := maskAssign s.gprSec dst (slotHas s.secSlots off) }
  | .store16Xmm src off =>
    let sec := maskHas s.xmmSec src
    some { s with secSlots := slotAssign16 s.secSlots off sec, dirtySlots := dirtyMark16 s.dirtySlots off sec }
  | .load16Xmm dst off =>
    some { s with xmmSec := maskAssign s.xmmSec dst (slotHas s.secSlots off || slotHas s.secSlots (off + 8)) }
  | .wipe8 off => some { s with secSlots := slotRemove s.secSlots off, dirtySlots := slotRemove s.dirtySlots off }
  | .wipe16 off =>
    some { s with
      secSlots := slotRemove (slotRemove s.secSlots off) (off + 8)
      dirtySlots := slotRemove (slotRemove s.dirtySlots off) (off + 8) }
  | .cmpGpr r1 r2 => some { s with flagsSec := maskHas s.gprSec r1 || maskHas s.gprSec r2 }
  | .ucomisdXmm r1 r2 => some { s with flagsSec := maskHas s.xmmSec r1 || maskHas s.xmmSec r2 }
  | .jcc _ => if s.flagsSec then none else some s
  | .ret => if s.dirtySlots.isEmpty then some s else none
def verifyProg (s : AbsState) : List MOpInst → Option AbsState
  | [] => some s
  | ins :: rest => match stepAbs s ins with | none => none | some s1 => verifyProg s1 rest

/-! ## 4. Register-Class Non-Aliasing & 16-Byte Wide-Store Soundness Theorems -/

/-- Theorem 12: Pure GPR operations never modify `xmmSec` (zero GPR→XMM aliasing). -/
theorem stepAbs_gpr_ops_preserve_xmm (s : AbsState) (dst src : RegId) (off : Int) :
    (stepAbs s (.movGpr dst src)).map AbsState.xmmSec = some s.xmmSec ∧
    (stepAbs s (.xorGprSelf dst)).map AbsState.xmmSec = some s.xmmSec ∧
    (stepAbs s (.store8Gpr src off)).map AbsState.xmmSec = some s.xmmSec ∧
    (stepAbs s (.load8Gpr dst off)).map AbsState.xmmSec = some s.xmmSec ∧
    (stepAbs s (.cmpGpr dst src)).map AbsState.xmmSec = some s.xmmSec := by
  simp [stepAbs]

/-- Theorem 13: Pure XMM operations never modify `gprSec` (zero XMM→GPR aliasing). -/
theorem stepAbs_xmm_ops_preserve_gpr (s : AbsState) (dst src : RegId) (off : Int) :
    (stepAbs s (.movXmm dst src)).map AbsState.gprSec = some s.gprSec ∧
    (stepAbs s (.xorXmmSelf dst)).map AbsState.gprSec = some s.gprSec ∧
    (stepAbs s (.store16Xmm src off)).map AbsState.gprSec = some s.gprSec ∧
    (stepAbs s (.load16Xmm dst off)).map AbsState.gprSec = some s.gprSec ∧
    (stepAbs s (.ucomisdXmm dst src)).map AbsState.gprSec = some s.gprSec := by
  simp [stepAbs]

/-- Theorem 14: Tainting GPR index `r` via `movGpr` never aliases XMM register `r` of the same index. -/
theorem stepAbs_same_index_no_alias_gpr_to_xmm (s : AbsState) (r src : RegId)
    (hpubXmm : maskHas s.xmmSec r = false) :
    ∃ s', stepAbs s (.movGpr r src) = some s' ∧ maskHas s'.xmmSec r = false :=
  ⟨_, rfl, hpubXmm⟩

/-- Theorem 15: Tainting XMM index `r` via `movXmm` never aliases GPR register `r` of the same index. -/
theorem stepAbs_same_index_no_alias_xmm_to_gpr (s : AbsState) (r src : RegId)
    (hpubGpr : maskHas s.gprSec r = false) :
    ∃ s', stepAbs s (.movXmm r src) = some s' ∧ maskHas s'.gprSec r = false :=
  ⟨_, rfl, hpubGpr⟩

/-- Theorem 16: `store16Xmm` with a secret XMM taints and marks dirty BOTH `[off]` and `[off+8]`. -/
theorem stepAbs_store16Xmm_taints_both_slots (s : AbsState) (src : RegId) (off : Int)
    (hsec : maskHas s.xmmSec src = true) :
    ∃ s', stepAbs s (.store16Xmm src off) = some s' ∧
      slotHas s'.secSlots off = true ∧ slotHas s'.secSlots (off + 8) = true ∧
      slotHas s'.dirtySlots off = true ∧ slotHas s'.dirtySlots (off + 8) = true := by
  have hne : off ≠ off + 8 := by omega
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [hsec, slotAssign16, slotAssign]; rw [slotHas_slotAdd_ne _ (off + 8) off hne]; exact slotHas_slotAdd_self _ _
  · simp [hsec, slotAssign16, slotAssign, slotHas_slotAdd_self]
  · simp [hsec, dirtyMark16, dirtyMark]; rw [slotHas_slotAdd_ne _ (off + 8) off hne]; exact slotHas_slotAdd_self _ _
  · simp [hsec, dirtyMark16, dirtyMark, slotHas_slotAdd_self]

/-- Theorem 17: `store16Xmm` preserves secret taint of all unrelated stack slots `a ∉ {off, off+8}`. -/
theorem stepAbs_store16Xmm_preserves_other_slots (s : AbsState) (src : RegId) (off a : Int)
    (h1 : a ≠ off) (h2 : a ≠ off + 8) :
    ∃ s', stepAbs s (.store16Xmm src off) = some s' ∧ slotHas s'.secSlots a = slotHas s.secSlots a := by
  refine ⟨_, rfl, ?_⟩; unfold slotAssign16
  rw [slotHas_slotAssign_ne _ (off + 8) a _ h2]; exact slotHas_slotAssign_ne _ off a _ h1

/-- Theorem 18: Loading `[off+8]` into a GPR after a secret `store16Xmm` at `off` taints that GPR. -/
theorem stepAbs_load8Gpr_upper_half_catches_taint (s : AbsState) (src dst : RegId) (off : Int)
    (hsec : maskHas s.xmmSec src = true) :
    ∃ s', verifyProg s [.store16Xmm src off, .load8Gpr dst (off + 8)] = some s' ∧
      maskHas s'.gprSec dst = true := by
  rcases stepAbs_store16Xmm_taints_both_slots s src off hsec with ⟨s1, hs1, _, hhi, _, _⟩
  refine ⟨{ s1 with gprSec := maskAssign s1.gprSec dst (slotHas s1.secSlots (off + 8)) }, ?_, ?_⟩
  · dsimp only [verifyProg]; rw [hs1]; rfl
  · simp [hhi, maskHas_maskAssign_self]

/-- Theorem 19: A single 8-byte `wipe8` (lower or upper half) after secret `store16Xmm` leaves the other half dirty. -/
theorem stepAbs_half_wipe_leaves_dirty (s : AbsState) (src : RegId) (off : Int)
    (hsec : maskHas s.xmmSec src = true) :
    (∃ s1, verifyProg s [.store16Xmm src off, .wipe8 off] = some s1 ∧
      slotHas s1.dirtySlots (off + 8) = true ∧ s1.dirtySlots.isEmpty = false) ∧
    (∃ s2, verifyProg s [.store16Xmm src off, .wipe8 (off + 8)] = some s2 ∧
      slotHas s2.dirtySlots off = true ∧ s2.dirtySlots.isEmpty = false) := by
  rcases stepAbs_store16Xmm_taints_both_slots s src off hsec with ⟨s0, hs0, _, _, hdLo, hdHi⟩
  have hne1 : off + 8 ≠ off := by omega
  have hne2 : off ≠ off + 8 := by omega
  constructor
  · refine ⟨{ s0 with secSlots := slotRemove s0.secSlots off, dirtySlots := slotRemove s0.dirtySlots off }, ?_, ?_, ?_⟩
    · dsimp only [verifyProg]; rw [hs0]; rfl
    · exact (slotHas_slotRemove_ne s0.dirtySlots off (off + 8) hne1).trans hdHi
    · have hhas : (slotRemove s0.dirtySlots off).contains (off + 8) = true := by
        simpa [slotHas] using (slotHas_slotRemove_ne s0.dirtySlots off (off + 8) hne1).trans hdHi
      cases hdl : slotRemove s0.dirtySlots off with | nil => simp [hdl] at hhas | cons _ _ => rfl
  · refine ⟨{ s0 with secSlots := slotRemove s0.secSlots (off + 8), dirtySlots := slotRemove s0.dirtySlots (off + 8) }, ?_, ?_, ?_⟩
    · dsimp only [verifyProg]; rw [hs0]; rfl
    · exact (slotHas_slotRemove_ne s0.dirtySlots (off + 8) off hne2).trans hdLo
    · have hhas : (slotRemove s0.dirtySlots (off + 8)).contains off = true := by
        simpa [slotHas] using (slotHas_slotRemove_ne s0.dirtySlots (off + 8) off hne2).trans hdLo
      cases hdl : slotRemove s0.dirtySlots (off + 8) with | nil => simp [hdl] at hhas | cons _ _ => rfl

/-- Theorem 20: Full `wipe16 off` clears both `[off]` and `[off+8]` from `secSlots` and `dirtySlots`. -/
theorem stepAbs_full_wipe16_clears_both (s : AbsState) (off : Int) :
    ∃ s', stepAbs s (.wipe16 off) = some s' ∧
      slotHas s'.secSlots off = false ∧ slotHas s'.secSlots (off + 8) = false ∧
      slotHas s'.dirtySlots off = false ∧ slotHas s'.dirtySlots (off + 8) = false := by
  have hne : off ≠ off + 8 := by omega
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [slotHas_slotRemove_ne _ (off + 8) off hne]; exact slotHas_slotRemove_self _ _
  · exact slotHas_slotRemove_self _ _
  · rw [slotHas_slotRemove_ne _ (off + 8) off hne]; exact slotHas_slotRemove_self _ _
  · exact slotHas_slotRemove_self _ _

/-! ## 5. Relational Low-Equivalence, Non-Interference & Secret-Branch Completeness -/

structure LowEquiv (s : AbsState) (c1 c2 : ConcState) : Prop where
  gprEq   : ∀ r : RegId, maskHas s.gprSec r = false → c1.gpr r = c2.gpr r
  xmmEq   : ∀ r : RegId, maskHas s.xmmSec r = false → c1.xmm r = c2.xmm r
  stackEq : ∀ off : Int, slotHas s.secSlots off = false → c1.stack off = c2.stack off
  flagsEq : s.flagsSec = false → c1.flags = c2.flags

/-- Theorem 21: Single-step soundness — every verified instruction preserves `LowEquiv`
    and emits identical concrete branch observations across low-equivalent states. -/
theorem step_sound_lowEquiv_and_obs {s s' : AbsState} {c1 c2 : ConcState} {ins : MOpInst}
    (hle : LowEquiv s c1 c2) (hstep : stepAbs s ins = some s') :
    LowEquiv s' (stepConc c1 ins).1 (stepConc c2 ins).1 ∧
    (stepConc c1 ins).2 = (stepConc c2 ins).2 := by
  cases ins with
  | movGpr dst src =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨?_, hle.xmmEq, hle.stackEq, hle.flagsEq⟩, rfl⟩; intro r hr
    by_cases h : r = dst
    · subst h; rw [maskHas_maskAssign_self] at hr; simp [stepConc, updReg, hle.gprEq src hr]
    · rw [maskHas_maskAssign_ne _ dst r _ h] at hr; simp [stepConc, updReg, h, hle.gprEq r hr]
  | xorGprSelf dst =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨?_, hle.xmmEq, hle.stackEq, fun _ => rfl⟩, rfl⟩; intro r hr
    by_cases h : r = dst
    · subst h; simp [stepConc, updReg]
    · rw [maskHas_maskClear_ne _ dst r h] at hr; simp [stepConc, updReg, h, hle.gprEq r hr]
  | movXmm dst src =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨hle.gprEq, ?_, hle.stackEq, hle.flagsEq⟩, rfl⟩; intro r hr
    by_cases h : r = dst
    · subst h; rw [maskHas_maskAssign_self] at hr; simp [stepConc, updReg, hle.xmmEq src hr]
    · rw [maskHas_maskAssign_ne _ dst r _ h] at hr; simp [stepConc, updReg, h, hle.xmmEq r hr]
  | xorXmmSelf dst =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨hle.gprEq, ?_, hle.stackEq, hle.flagsEq⟩, rfl⟩; intro r hr
    by_cases h : r = dst
    · subst h; simp [stepConc, updReg]
    · rw [maskHas_maskClear_ne _ dst r h] at hr; simp [stepConc, updReg, h, hle.xmmEq r hr]
  | movqXmmToGpr dst src =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨?_, hle.xmmEq, hle.stackEq, hle.flagsEq⟩, rfl⟩; intro r hr
    by_cases h : r = dst
    · subst h; rw [maskHas_maskAssign_self] at hr; simp [stepConc, updReg, hle.xmmEq src hr]
    · rw [maskHas_maskAssign_ne _ dst r _ h] at hr; simp [stepConc, updReg, h, hle.gprEq r hr]
  | movqGprToXmm dst src =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨hle.gprEq, ?_, hle.stackEq, hle.flagsEq⟩, rfl⟩; intro r hr
    by_cases h : r = dst
    · subst h; rw [maskHas_maskAssign_self] at hr; simp [stepConc, updReg, hle.gprEq src hr]
    · rw [maskHas_maskAssign_ne _ dst r _ h] at hr; simp [stepConc, updReg, h, hle.xmmEq r hr]
  | store8Gpr src off =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨hle.gprEq, hle.xmmEq, ?_, hle.flagsEq⟩, rfl⟩; intro a ha
    by_cases h : a = off
    · subst h; rw [slotHas_slotAssign_self] at ha; simp [stepConc, updStack, hle.gprEq src ha]
    · rw [slotHas_slotAssign_ne _ off a _ h] at ha; simp [stepConc, updStack, h, hle.stackEq a ha]
  | load8Gpr dst off =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨?_, hle.xmmEq, hle.stackEq, hle.flagsEq⟩, rfl⟩; intro r hr
    by_cases h : r = dst
    · subst h; rw [maskHas_maskAssign_self] at hr; simp [stepConc, updReg, hle.stackEq off hr]
    · rw [maskHas_maskAssign_ne _ dst r _ h] at hr; simp [stepConc, updReg, h, hle.gprEq r hr]
  | store16Xmm src off =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨hle.gprEq, hle.xmmEq, ?_, hle.flagsEq⟩, rfl⟩; intro a ha; unfold slotAssign16 at ha
    by_cases hhi : a = off + 8
    · subst hhi; rw [slotHas_slotAssign_self] at ha; simp [stepConc, updStack, hle.xmmEq src ha]
    · rw [slotHas_slotAssign_ne _ (off + 8) a _ hhi] at ha
      by_cases hlo : a = off
      · subst hlo; rw [slotHas_slotAssign_self] at ha; simp [stepConc, updStack, hhi, hle.xmmEq src ha]
      · rw [slotHas_slotAssign_ne _ off a _ hlo] at ha; simp [stepConc, updStack, hhi, hlo, hle.stackEq a ha]
  | load16Xmm dst off =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨hle.gprEq, ?_, hle.stackEq, hle.flagsEq⟩, rfl⟩; intro r hr
    by_cases h : r = dst
    · subst h; rw [maskHas_maskAssign_self] at hr
      have hlo : slotHas s.secSlots off = false := by cases hx : slotHas s.secSlots off <;> simp_all
      have hhi : slotHas s.secSlots (off + 8) = false := by cases hx : slotHas s.secSlots (off + 8) <;> simp_all
      simp [stepConc, updReg, hle.stackEq off hlo, hle.stackEq (off + 8) hhi]
    · rw [maskHas_maskAssign_ne _ dst r _ h] at hr; simp [stepConc, updReg, h, hle.xmmEq r hr]
  | wipe8 off =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨hle.gprEq, hle.xmmEq, ?_, hle.flagsEq⟩, rfl⟩; intro a ha
    by_cases h : a = off
    · subst h; simp [stepConc, updStack]
    · rw [slotHas_slotRemove_ne _ off a h] at ha; simp [stepConc, updStack, h, hle.stackEq a ha]
  | wipe16 off =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨hle.gprEq, hle.xmmEq, ?_, hle.flagsEq⟩, rfl⟩; intro a ha
    by_cases hhi : a = off + 8
    · subst hhi; simp [stepConc, updStack]
    · rw [slotHas_slotRemove_ne _ (off + 8) a hhi] at ha
      by_cases hlo : a = off
      · subst hlo; simp [stepConc, updStack, hhi]
      · rw [slotHas_slotRemove_ne _ off a hlo] at ha; simp [stepConc, updStack, hhi, hlo, hle.stackEq a ha]
  | cmpGpr r1 r2 =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨hle.gprEq, hle.xmmEq, hle.stackEq, ?_⟩, rfl⟩; intro hf
    have h1 : maskHas s.gprSec r1 = false := by cases hx : maskHas s.gprSec r1 <;> simp_all
    have h2 : maskHas s.gprSec r2 = false := by cases hx : maskHas s.gprSec r2 <;> simp_all
    simp [stepConc, hle.gprEq r1 h1, hle.gprEq r2 h2]
  | ucomisdXmm r1 r2 =>
    simp [stepAbs] at hstep; subst hstep
    refine ⟨⟨hle.gprEq, hle.xmmEq, hle.stackEq, ?_⟩, rfl⟩; intro hf
    have h1 : maskHas s.xmmSec r1 = false := by cases hx : maskHas s.xmmSec r1 <;> simp_all
    have h2 : maskHas s.xmmSec r2 = false := by cases hx : maskHas s.xmmSec r2 <;> simp_all
    simp [stepConc, hle.xmmEq r1 h1, hle.xmmEq r2 h2]
  | jcc _ =>
    simp only [stepAbs] at hstep
    cases hfl : s.flagsSec with
    | true => simp [hfl] at hstep
    | false => simp [hfl] at hstep; subst hstep; exact ⟨hle, by simp [stepConc, hle.flagsEq hfl]⟩
  | ret =>
    simp only [stepAbs] at hstep
    cases hempty : s.dirtySlots.isEmpty with
    | false => simp [hempty] at hstep
    | true => simp [hempty] at hstep; subst hstep; exact ⟨hle, rfl⟩

/-- Theorem 22: Multi-step non-interference — any verified instruction sequence produces
    low-equivalent final states and identical branch observation traces. -/
theorem verifyProg_sound_noninterference {s s' : AbsState} {c1 c2 : ConcState} {prog : List MOpInst}
    (hle : LowEquiv s c1 c2) (hver : verifyProg s prog = some s') :
    LowEquiv s' (runConc c1 prog).1 (runConc c2 prog).1 ∧
    (runConc c1 prog).2 = (runConc c2 prog).2 := by
  induction prog generalizing s c1 c2 with
  | nil => simp [verifyProg] at hver; subst hver; exact ⟨hle, rfl⟩
  | cons ins rest ih =>
    simp only [verifyProg] at hver
    cases h1 : stepAbs s ins with
    | none => simp [h1] at hver
    | some s1 =>
      simp only [h1] at hver
      have ⟨hle1, hobs1⟩ := step_sound_lowEquiv_and_obs hle h1
      have ⟨hle2, htr2⟩ := ih hle1 hver
      exact ⟨hle2, by simp [runConc, hobs1, htr2]⟩

/-- Theorem 23: Universal secret-branch detection — if two low-equivalent entry states
    diverge in their branch trace, `verifyProg` MUST return `none`. -/
theorem verifyProg_catches_every_secret_branch {s : AbsState} {c1 c2 : ConcState} {prog : List MOpInst}
    (hle : LowEquiv s c1 c2) (hdiv : (runConc c1 prog).2 ≠ (runConc c2 prog).2) :
    verifyProg s prog = none := by
  cases h : verifyProg s prog with
  | none => rfl
  | some s' => exact absurd (verifyProg_sound_noninterference hle h).2 hdiv

/-- Theorem 24: End-to-end L8+L9+L10 ABI-to-machine-code non-interference. -/
theorem abi_entry_verifyProg_noninterference (ps : List ParamSpec) (prog : List MOpInst)
    (c1 c2 : ConcState) (s' : AbsState)
    (hEntry : LowEquiv (initAbsState (computeSecretArgMasks ps)) c1 c2)
    (hVer : verifyProg (initAbsState (computeSecretArgMasks ps)) prog = some s') :
    (runConc c1 prog).2 = (runConc c2 prog).2 :=
  (verifyProg_sound_noninterference hEntry hVer).2

/-! ## 6. CFG Lattice-Join Soundness & Monotonicity -/
def absLe (a b : AbsState) : Prop :=
  (∀ r : RegId, maskHas a.gprSec r = true → maskHas b.gprSec r = true) ∧
  (∀ r : RegId, maskHas a.xmmSec r = true → maskHas b.xmmSec r = true) ∧
  (∀ off : Int, slotHas a.secSlots off = true → slotHas b.secSlots off = true) ∧
  (∀ off : Int, slotHas a.dirtySlots off = true → slotHas b.dirtySlots off = true) ∧
  (a.flagsSec = true → b.flagsSec = true)
def joinAbs (a b : AbsState) : AbsState :=
  { gprSec := maskOr a.gprSec b.gprSec, xmmSec := maskOr a.xmmSec b.xmmSec
    secSlots := a.secSlots ++ b.secSlots, dirtySlots := a.dirtySlots ++ b.dirtySlots
    flagsSec := a.flagsSec || b.flagsSec }
private theorem slotHas_append (l1 l2 : List Int) (off : Int) :
    slotHas (l1 ++ l2) off = (slotHas l1 off || slotHas l2 off) := by
  unfold slotHas; induction l1 with | nil => simp | cons x xs _ => simp [Bool.or_assoc]

/-- Theorem 25: `joinAbs` is an upper bound of its left operand. -/
theorem joinAbs_ge_left (a b : AbsState) : absLe a (joinAbs a b) :=
  ⟨fun r hr => by simp [joinAbs, maskHas_maskOr, hr],
   fun r hr => by simp [joinAbs, maskHas_maskOr, hr],
   fun off ho => by simp [joinAbs, slotHas_append, ho],
   fun off ho => by simp [joinAbs, slotHas_append, ho],
   fun hf => by simp [joinAbs, hf]⟩

/-- Theorem 26: `joinAbs` is an upper bound of its right operand. -/
theorem joinAbs_ge_right (a b : AbsState) : absLe b (joinAbs a b) :=
  ⟨fun r hr => by simp [joinAbs, maskHas_maskOr, hr],
   fun r hr => by simp [joinAbs, maskHas_maskOr, hr],
   fun off ho => by simp [joinAbs, slotHas_append, ho],
   fun off ho => by simp [joinAbs, slotHas_append, ho],
   fun hf => by simp [joinAbs, hf]⟩

/-- Theorem 27: Widening abstract taint along `absLe` preserves `LowEquiv` (CFG merge soundness). -/
theorem lowEquiv_mono {a b : AbsState} {c1 c2 : ConcState}
    (hle : absLe a b) (heq : LowEquiv a c1 c2) : LowEquiv b c1 c2 := by
  rcases hle with ⟨hg, hx, hs, _, hf⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr; apply heq.gprEq r
    cases ha : maskHas a.gprSec r with | false => rfl | true => exact absurd (hg r ha) (by simp [hr])
  · intro r hr; apply heq.xmmEq r
    cases ha : maskHas a.xmmSec r with | false => rfl | true => exact absurd (hx r ha) (by simp [hr])
  · intro off ho; apply heq.stackEq off
    cases ha : slotHas a.secSlots off with | false => rfl | true => exact absurd (hs off ha) (by simp [ho])
  · intro hfb; apply heq.flagsEq
    cases ha : a.flagsSec with | false => rfl | true => exact absurd (hf ha) (by simp [hfb])

/-! ## 7. Negative Counterexamples, Rejections & Buggy-Verifier Refutations -/

/-- Theorem 28: Branching on a secret SysV integer parameter (`rdi`) is rejected. -/
theorem reject_secret_gpr_branch :
    verifyProg (initAbsState (computeSecretArgMasks [⟨.intScalar, true⟩]))
      [.cmpGpr REG_RDI REG_RAX, .jcc 1] = none := by decide

/-- Theorem 29: Branching via `ucomisd` on a secret SysV XMM parameter (`xmm0`) is rejected. -/
theorem reject_secret_xmm_ucomisd_branch :
    verifyProg (initAbsState (computeSecretArgMasks [⟨.f64Xmm, true⟩]))
      [.ucomisdXmm XMM0 XMM1, .jcc 1] = none := by decide

/-- Theorem 30: Moving a secret XMM (`xmm0`) to a GPR via `movq` and branching is rejected. -/
theorem reject_secret_xmm_movq_gpr_branch :
    verifyProg (initAbsState (computeSecretArgMasks [⟨.f64Xmm, true⟩]))
      [.movqXmmToGpr REG_RAX XMM0, .cmpGpr REG_RAX REG_RCX, .jcc 1] = none := by decide

/-- Theorem 31: L9/L10 upper-half `movaps` leak (`store16Xmm` at `-16`, `load8Gpr` at `-8`, branch) is rejected. -/
theorem reject_movaps_upper_half_secret_branch :
    verifyProg (initAbsState (computeSecretArgMasks [⟨.f64Xmm, true⟩]))
      [.store16Xmm XMM0 (-16), .load8Gpr REG_RAX (-8), .cmpGpr REG_RAX REG_RCX, .jcc 1] = none := by decide

/-- Theorem 32: Half-slot `wipe8` after secret `store16Xmm` fails `ret` scrub check, while `wipe16` passes. -/
theorem reject_half_wipe_accept_full_wipe :
    let st := initAbsState (computeSecretArgMasks [⟨.f64Xmm, true⟩])
    verifyProg st [.store16Xmm XMM0 (-16), .wipe8 (-16), .ret] = none ∧
    verifyProg st [.store16Xmm XMM0 (-16), .wipe8 (-8), .ret] = none ∧
    (verifyProg st [.store16Xmm XMM0 (-16), .wipe16 (-16), .ret]).isSome = true := by decide

/-- Buggy pre-L8 unified counter incrementing a single index for both `f64Xmm` and `intScalar`. -/
def buggyUnifiedAssign (idx : Nat) (gMask xMask : Nat) : List ParamSpec → Nat × Nat
  | [] => (gMask, xMask)
  | p :: rest =>
    match p.pclass with
    | .f64Xmm => buggyUnifiedAssign (idx + 1) gMask (setOptReg xMask (sysvXmmArg idx) p.isSecret) rest
    | .intScalar => buggyUnifiedAssign (idx + 1) (setOptReg gMask (sysvGprArg idx) p.isSecret) xMask rest
    | .taggedPair =>
      let m1 := setOptReg gMask (sysvGprArg idx) p.isSecret
      buggyUnifiedAssign (idx + 2) (setOptReg m1 (sysvGprArg (idx + 1)) p.isSecret) xMask rest

/-- Theorem 33: Formal refutation of pre-L8 unified ABI counter — on `(public f64, secret int)`,
    the buggy counter misassigns the secret int to `rsi` instead of `rdi`, accepting a leaking
    branch on `rdi` that the fixed L8 verifier rejects and where concrete traces diverge. -/
theorem buggy_unified_counter_refuted :
    let sig : List ParamSpec := [⟨.f64Xmm, false⟩, ⟨.intScalar, true⟩]
    let prog : List MOpInst := [.cmpGpr REG_RDI REG_RAX, .jcc 1]
    let (bg, bx) := buggyUnifiedAssign 0 0 0 sig
    let c1 : ConcState := ⟨updReg (fun _ => 0) REG_RDI 0, fun _ => (0, 0), fun _ => 0, false⟩
    let c2 : ConcState := ⟨updReg (fun _ => 0) REG_RDI 1, fun _ => (0, 0), fun _ => 0, false⟩
    (verifyProg ⟨bg, bx, [], [], false⟩ prog).isSome = true ∧
    verifyProg (initAbsState (computeSecretArgMasks sig)) prog = none ∧
    (runConc c1 prog).2 ≠ (runConc c2 prog).2 := by decide

/-- Buggy pre-L9 single-slot `stepAbs` that only marks `[off]` (not `[off+8]`) on `store16Xmm`. -/
def buggyStepAbsSingleSlot (s : AbsState) : MOpInst → Option AbsState
  | .store16Xmm src off =>
    let sec := maskHas s.xmmSec src
    some { s with secSlots := slotAssign s.secSlots off sec, dirtySlots := dirtyMark s.dirtySlots off sec }
  | other => stepAbs s other
def buggyVerifySingleSlot (s : AbsState) : List MOpInst → Option AbsState
  | [] => some s
  | ins :: rest => match buggyStepAbsSingleSlot s ins with | none => none | some s1 => buggyVerifySingleSlot s1 rest

/-- Theorem 34: Formal refutation of pre-L9 single-slot `movaps` verifier — it accepts an
    upper-half `[off+8]` secret leak that the fixed L9/L10 verifier rejects and where
    concrete executions with differing upper XMM lanes diverge in branch trace. -/
theorem buggy_single_slot_store16_refuted :
    let st := initAbsState (computeSecretArgMasks [⟨.f64Xmm, true⟩])
    let prog : List MOpInst :=
      [.store16Xmm XMM0 (-16), .load8Gpr REG_RAX (-8), .cmpGpr REG_RAX REG_RCX, .jcc 1]
    let c1 : ConcState := ⟨fun _ => 0, updReg (fun _ => (0, 0)) XMM0 (0, 0), fun _ => 0, false⟩
    let c2 : ConcState := ⟨fun _ => 0, updReg (fun _ => (0, 0)) XMM0 (0, 1), fun _ => 0, false⟩
    (buggyVerifySingleSlot st prog).isSome = true ∧
    verifyProg st prog = none ∧
    (runConc c1 prog).2 ≠ (runConc c2 prog).2 := by decide

end MopVerifyAbiRegClassSecretMaskSound
