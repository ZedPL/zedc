/-
  Beyond-Perceus — Whole-Subgraph Mark-Reset Bump Frames Soundness
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusSubgraphBumpMarkResetSound.lean

  Formalizes compiler lowering of pure computation subgraphs returning scalars
  or unboxed records into thread-local mark-reset bump frames with O(1) bulk
  teardown, zero RC operations, and zero escaping pointers.

  Mechanized theorems:
    1. `scalarOrUnboxed_noPtrAtOrAbove`   — Scalar/unboxed returns carry zero pointers
    2. `resetArena_wf`                    — Bulk reset restores well-formedness & clean frontier
    3. `resetArena_cost_o1`               — Bulk teardown takes exactly 1 op & 0 RC ops
    4. `resetArena_preserves_below`       — Reset leaves all pre-mark memory intact
    5. `evalOps_sound`                    — Static type/locality checker implies purity,
                                            monotonicity, well-formedness & value typing
    6. `markReset_zero_escaping_pointers` — Post-reset heap & return value contain zero
                                            pointers into reclaimed frame `[mark, cursor)`
    7. `markReset_preserves_outer_state`  — Persistent heap `< mark` is unchanged, 0 RC ops
    8. `nested_frame_lifo_sound`          — Nested pure subgraphs compose LIFO safely
    9. `bump_vs_perceus_equiv`            — Exact equivalence vs Perceus RC (O(1) vs O(N))
   10. `example_nested_subgraph_verified` — Verified nested subgraph execution instance
   11. `neg_returned_local_ptr_dangles`   — Negative control: returning local ptr dangles
   12. `neg_impure_outer_store_rejected`  — Negative control: outer-heap store rejected
   13. `neg_under_reset_clobbers_outer`   — Negative control: resetting below mark corrupts

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusSubgraphBumpMarkResetSound.lean
-/

namespace ZedVerify.BeyondPerceusSubgraphBumpMarkResetSound

/-! ## Section 1: Values, Types, and Pointer-Freedom Discipline -/
abbrev Addr := Nat
abbrev Reg  := Nat

/-- Runtime values in the Beyond-Perceus subgraph machine. -/
inductive Val where
  | scalar     (n : Int)
  | unboxedRec (fields : List Int)
  | ptr        (a : Addr)
  deriving Repr, DecidableEq

/-- Static ownership/representation types tracked by the subgraph eligibility checker. -/
inductive Ty where
  | scalar | unboxedRec | localPtr | outerPtr
  deriving Repr, DecidableEq
def Val.isScalarOrUnboxed : Val → Bool
  | .scalar _ | .unboxedRec _ => true
  | .ptr _                    => false
def Ty.isUnboxedReturn : Ty → Bool
  | .scalar | .unboxedRec => true
  | .localPtr | .outerPtr => false
def Val.noPtrAtOrAbove (bound : Addr) : Val → Prop
  | .scalar _ | .unboxedRec _ => True
  | .ptr a                    => a < bound

/-- Theorem 1: Any scalar or unboxed record contains zero pointers at or above any bound. -/
theorem scalarOrUnboxed_noPtrAtOrAbove (v : Val) (bound : Addr)
    (h : v.isScalarOrUnboxed = true) : v.noPtrAtOrAbove bound := by
  cases v with | scalar _ | unboxedRec _ => trivial | ptr _ => simp [Val.isScalarOrUnboxed] at h
theorem noPtrAtOrAbove_mono {v : Val} {b1 b2 : Addr}
    (h : v.noPtrAtOrAbove b1) (hle : b1 ≤ b2) : v.noPtrAtOrAbove b2 := by
  cases v with | scalar _ | unboxedRec _ => trivial | ptr _ => exact Nat.lt_of_lt_of_le h hle

/-! ## Section 2: Thread-Local Bump Arena & Well-Formedness -/
/-- Thread-local bump arena. Addresses `< cursor` are live; `≥ cursor` are unallocated. -/
structure BumpArena where
  cursor      : Addr
  mem         : Addr → Option Val
  teardownOps : Nat
  rcOps       : Nat

/-- Well-formedness: clean frontier at/above `cursor` and no dangling pointers. -/
structure ArenaWF (a : BumpArena) : Prop where
  cleanFrontier : ∀ addr, a.cursor ≤ addr → a.mem addr = none
  noDangling    : ∀ addr v, a.mem addr = some v → v.noPtrAtOrAbove a.cursor

/-- Agreement of two stores on all addresses strictly below `mark`. -/
def AgreeBelow (mark : Addr) (m1 m2 : Addr → Option Val) : Prop :=
  ∀ addr, addr < mark → m1 addr = m2 addr

/-- O(1) bulk mark-reset teardown: restores `cursor := mark`, invalidates `[mark, cursor)`,
    and charges exactly 1 teardown op and 0 RC ops. -/
def resetArena (mark : Addr) (a : BumpArena) : BumpArena :=
  { cursor := mark, mem := fun addr => if addr < mark then a.mem addr else none
    teardownOps := a.teardownOps + 1, rcOps := a.rcOps }
def bumpAllocCell (a : BumpArena) (v : Val) : Addr × BumpArena :=
  (a.cursor, { cursor := a.cursor + 1, mem := fun i => if i = a.cursor then some v else a.mem i
               teardownOps := a.teardownOps, rcOps := a.rcOps })
def writeCell (a : BumpArena) (addr : Addr) (v : Val) : BumpArena :=
  { a with mem := fun i => if i = addr then some v else a.mem i }

/-- Theorem 2: Bulk reset restores well-formedness & clean frontier when pre-mark memory is untouched. -/
theorem resetArena_wf (a0 a1 : BumpArena) (hwf0 : ArenaWF a0)
    (hagree : AgreeBelow a0.cursor a0.mem a1.mem) : ArenaWF (resetArena a0.cursor a1) := by
  constructor
  · intro addr hge; simp only [resetArena]
    have hnot : ¬ (addr < a0.cursor) := Nat.not_lt.mpr hge; simp [hnot]
  · intro addr v hmem; simp only [resetArena] at hmem; split at hmem
    · rename_i hlt; rw [← hagree addr hlt] at hmem; exact hwf0.noDangling addr v hmem
    · cases hmem

/-- Theorem 3: Bulk teardown costs exactly 1 op and 0 RC ops regardless of allocation count. -/
theorem resetArena_cost_o1 (mark : Addr) (a : BumpArena) :
    (resetArena mark a).teardownOps = a.teardownOps + 1 ∧ (resetArena mark a).rcOps = a.rcOps :=
  ⟨rfl, rfl⟩

/-- Theorem 4: Reset preserves every memory cell strictly below `mark`. -/
theorem resetArena_preserves_below (mark : Addr) (a : BumpArena) :
    AgreeBelow mark a.mem (resetArena mark a).mem := by
  intro addr hlt; simp [resetArena, hlt]
theorem bumpAllocCell_wf (a : BumpArena) (v : Val) (hwf : ArenaWF a)
    (hv : v.noPtrAtOrAbove a.cursor) : ArenaWF (bumpAllocCell a v).2 := by
  constructor
  · intro addr hge; simp only [bumpAllocCell]
    have hne : addr ≠ a.cursor := Nat.ne_of_gt hge
    simp [hne, hwf.cleanFrontier addr (Nat.le_of_succ_le hge)]
  · intro addr w hmem; simp only [bumpAllocCell] at hmem; split at hmem
    · cases hmem; exact noPtrAtOrAbove_mono hv (Nat.le_succ _)
    · exact noPtrAtOrAbove_mono (hwf.noDangling addr w hmem) (Nat.le_succ _)
theorem writeCell_wf (a : BumpArena) (addr : Addr) (v : Val) (hwf : ArenaWF a)
    (hlt : addr < a.cursor) (hv : v.noPtrAtOrAbove a.cursor) : ArenaWF (writeCell a addr v) := by
  constructor
  · intro i hge; simp only [writeCell]
    have hne : i ≠ addr := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hge)
    simp [hne, hwf.cleanFrontier i hge]
  · intro i w hmem; simp only [writeCell] at hmem; split at hmem
    · cases hmem; exact hv
    · exact hwf.noDangling i w hmem

/-! ## Section 3: Pure Subgraph IR & Static Eligibility Checker -/
/-- Subgraph IR instructions. `storeLocal` is statically gated to `Ty.localPtr` so it
    cannot mutate pre-existing heap `< mark`; `nested` opens a LIFO child mark-reset frame. -/
inductive Op where
  | constScalar (dst : Reg) (n : Int)
  | addScalar   (dst r1 r2 : Reg)
  | mkUnboxed   (dst r1 r2 : Reg)
  | bumpAlloc   (dst src : Reg)
  | load        (dst ptrReg : Reg)
  | storeLocal  (ptrReg valReg : Reg)
  | nested      (dst : Reg) (body : List Op) (retReg : Reg)
  deriving Repr
abbrev RegFile := Reg → Val
abbrev TyEnv   := Reg → Ty

def setReg (rf : RegFile) (r : Reg) (v : Val) : RegFile := fun x => if x = r then v else rf x
def setTy  (te : TyEnv)   (r : Reg) (t : Ty)  : TyEnv   := fun x => if x = r then t else te x
def demoteTyEnv (te : TyEnv) : TyEnv := fun r => match te r with | .localPtr => .outerPtr | t => t

/- Executable static eligibility & type-escape checker for subgraph operations. -/
mutual
def checkOp (te : TyEnv) : Op → Option TyEnv
  | .constScalar dst _    => some (setTy te dst .scalar)
  | .addScalar dst r1 r2  => if te r1 == .scalar && te r2 == .scalar then some (setTy te dst .scalar) else none
  | .mkUnboxed dst r1 r2  => if te r1 == .scalar && te r2 == .scalar then some (setTy te dst .unboxedRec) else none
  | .bumpAlloc dst src    => if (te src).isUnboxedReturn then some (setTy te dst .localPtr) else none
  | .load dst ptrReg      => if te ptrReg == .localPtr || te ptrReg == .outerPtr then some (setTy te dst .scalar) else none
  | .storeLocal pReg vReg => if te pReg == .localPtr && (te vReg).isUnboxedReturn then some te else none
  | .nested dst body retReg =>
      match checkOps (demoteTyEnv te) body with
      | some te' => if (te' retReg).isUnboxedReturn then some (setTy te dst (te' retReg)) else none
      | none     => none
def checkOps (te : TyEnv) : List Op → Option TyEnv
  | []        => some te
  | op :: ops => match checkOp te op with | some te' => checkOps te' ops | none => none
end

/-- Top-level static eligibility check for a whole subgraph returning `retReg`. -/
def checkSubgraph (te : TyEnv) (body : List Op) (retReg : Reg) : Bool :=
  match checkOps te body with | some te' => (te' retReg).isUnboxedReturn | none => false

/-! ## Section 4: Executable Bump-Frame Semantics & Soundness Proof -/
def EnvSound (mark cursor : Addr) (te : TyEnv) (rf : RegFile) : Prop :=
  ∀ r, match te r with
    | .scalar     => ∃ n, rf r = .scalar n
    | .unboxedRec => ∃ fs, rf r = .unboxedRec fs
    | .localPtr   => ∃ a, rf r = .ptr a ∧ mark ≤ a ∧ a < cursor
    | .outerPtr   => ∃ a, rf r = .ptr a ∧ a < mark
def readScalar (a : BumpArena) (addr : Addr) : Int :=
  match a.mem addr with | some (.scalar n) | some (.unboxedRec (n::_)) => n | _ => 0

/- Executable bump-frame evaluator for subgraph operations. -/
mutual
def evalOp (a : BumpArena) (rf : RegFile) : Op → BumpArena × RegFile
  | .constScalar dst n   => (a, setReg rf dst (.scalar n))
  | .addScalar dst r1 r2 =>
      let n1 := match rf r1 with | .scalar x => x | _ => 0
      let n2 := match rf r2 with | .scalar x => x | _ => 0
      (a, setReg rf dst (.scalar (n1 + n2)))
  | .mkUnboxed dst r1 r2 =>
      let n1 := match rf r1 with | .scalar x => x | _ => 0
      let n2 := match rf r2 with | .scalar x => x | _ => 0
      (a, setReg rf dst (.unboxedRec [n1, n2]))
  | .bumpAlloc dst src   => let (addr, a') := bumpAllocCell a (rf src); (a', setReg rf dst (.ptr addr))
  | .load dst ptrReg     =>
      let v := match rf ptrReg with | .ptr addr => Val.scalar (readScalar a addr) | _ => Val.scalar 0
      (a, setReg rf dst v)
  | .storeLocal pReg vReg => match rf pReg with | .ptr addr => (writeCell a addr (rf vReg), rf) | _ => (a, rf)
  | .nested dst body retReg =>
      let (a1, rf1) := evalOps a rf body; (resetArena a.cursor a1, setReg rf dst (rf1 retReg))
def evalOps (a : BumpArena) (rf : RegFile) : List Op → BumpArena × RegFile
  | []        => (a, rf)
  | op :: ops => let (a', rf') := evalOp a rf op; evalOps a' rf' ops
end

/-- Execute a complete pure subgraph inside a thread-local mark-reset bump frame. -/
def runBumpFrame (a : BumpArena) (rf : RegFile) (body : List Op) (retReg : Reg) : Val × BumpArena :=
  let (a1, rf1) := evalOps a rf body; (rf1 retReg, resetArena a.cursor a1)
theorem envSound_demote {mark cursor : Addr} {te : TyEnv} {rf : RegFile}
    (hle : mark ≤ cursor) (hs : EnvSound mark cursor te rf) : EnvSound cursor cursor (demoteTyEnv te) rf := by
  intro r; have hr := hs r; simp only [demoteTyEnv]
  cases hte : te r with
  | scalar | unboxedRec => rw [hte] at hr; exact hr
  | localPtr => rw [hte] at hr; rcases hr with ⟨a, ha, _, hlt⟩; exact ⟨a, ha, hlt⟩
  | outerPtr => rw [hte] at hr; rcases hr with ⟨a, ha, hlt⟩; exact ⟨a, ha, Nat.lt_of_lt_of_le hlt hle⟩
theorem envSound_mono_cursor {mark c1 c2 : Addr} {te : TyEnv} {rf : RegFile}
    (hs : EnvSound mark c1 te rf) (hle : c1 ≤ c2) : EnvSound mark c2 te rf := by
  intro r; have hr := hs r
  cases hte : te r with
  | scalar | unboxedRec | outerPtr => rw [hte] at hr; exact hr
  | localPtr => rw [hte] at hr; rcases hr with ⟨a, ha, hge, hlt⟩; exact ⟨a, ha, hge, Nat.lt_of_lt_of_le hlt hle⟩
theorem envSound_setReg {mark cursor : Addr} {te : TyEnv} {rf : RegFile} {dst : Reg} {t : Ty} {v : Val}
    (hs : EnvSound mark cursor te rf)
    (hv : match t with
      | .scalar => ∃ n, v = .scalar n | .unboxedRec => ∃ fs, v = .unboxedRec fs
      | .localPtr => ∃ a, v = .ptr a ∧ mark ≤ a ∧ a < cursor | .outerPtr => ∃ a, v = .ptr a ∧ a < mark) :
    EnvSound mark cursor (setTy te dst t) (setReg rf dst v) := by
  intro r; by_cases h : r = dst
  · subst h; simp [setTy, setReg]; exact hv
  · simp [setTy, setReg, h]; exact hs r
theorem unboxed_env_noPtr {mark cursor : Addr} {te : TyEnv} {rf : RegFile} {r : Reg}
    (hs : EnvSound mark cursor te rf) (hu : (te r).isUnboxedReturn = true) : (rf r).noPtrAtOrAbove cursor := by
  have hr := hs r
  cases hte : te r with
  | scalar => rw [hte] at hr; rcases hr with ⟨n, hn⟩; rw [hn]; trivial
  | unboxedRec => rw [hte] at hr; rcases hr with ⟨fs, hfs⟩; rw [hfs]; trivial
  | localPtr | outerPtr => rw [hte] at hu; simp [Ty.isUnboxedReturn] at hu
theorem agreeBelow_trans {m : Addr} {f1 f2 f3 : Addr → Option Val}
    (h12 : AgreeBelow m f1 f2) (h23 : AgreeBelow m f2 f3) : AgreeBelow m f1 f3 :=
  fun addr hlt => (h12 addr hlt).trans (h23 addr hlt)
theorem agreeBelow_mono {m1 m2 : Addr} {f1 f2 : Addr → Option Val}
    (h : AgreeBelow m2 f1 f2) (hle : m1 ≤ m2) : AgreeBelow m1 f1 f2 :=
  fun addr hlt => h addr (Nat.lt_of_lt_of_le hlt hle)

/- Theorem 5 (Core Soundness): Statically checked subgraph ops preserve well-formedness,
   purity (`AgreeBelow mark`), monotonicity, `EnvSound`, and perform zero RC ops. -/
mutual
theorem evalOp_sound (mark : Addr) (a : BumpArena) (rf : RegFile) (te te' : TyEnv) (op : Op)
    (hmark : mark ≤ a.cursor) (hwf : ArenaWF a) (henv : EnvSound mark a.cursor te rf)
    (hchk : checkOp te op = some te') :
    let (a', rf') := evalOp a rf op
    a.cursor ≤ a'.cursor ∧ ArenaWF a' ∧ AgreeBelow mark a.mem a'.mem ∧
    EnvSound mark a'.cursor te' rf' ∧ a'.rcOps = a.rcOps := by
  cases op with
  | constScalar dst n =>
      simp only [checkOp, Option.some.injEq] at hchk; subst hchk
      exact ⟨Nat.le_refl _, hwf, fun _ _ => rfl, envSound_setReg henv ⟨n, rfl⟩, rfl⟩
  | addScalar dst r1 r2 =>
      simp only [checkOp] at hchk; split at hchk
      · simp only [Option.some.injEq] at hchk; subst hchk
        exact ⟨Nat.le_refl _, hwf, fun _ _ => rfl, envSound_setReg henv ⟨_, rfl⟩, rfl⟩
      · cases hchk
  | mkUnboxed dst r1 r2 =>
      simp only [checkOp] at hchk; split at hchk
      · simp only [Option.some.injEq] at hchk; subst hchk
        exact ⟨Nat.le_refl _, hwf, fun _ _ => rfl, envSound_setReg henv ⟨_, rfl⟩, rfl⟩
      · cases hchk
  | bumpAlloc dst src =>
      simp only [checkOp] at hchk; split at hchk
      · rename_i hsrc; simp only [Option.some.injEq] at hchk; subst hchk
        refine ⟨Nat.le_succ _, bumpAllocCell_wf a (rf src) hwf (unboxed_env_noPtr henv hsrc), ?_, ?_, rfl⟩
        · intro addr hlt; have hne : addr ≠ a.cursor := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hmark); simp [hne]
        · exact envSound_setReg (envSound_mono_cursor henv (Nat.le_succ _)) ⟨a.cursor, rfl, hmark, Nat.lt_succ_self _⟩
      · cases hchk
  | load dst ptrReg =>
      simp only [checkOp] at hchk; split at hchk
      · simp only [Option.some.injEq] at hchk; subst hchk
        refine ⟨Nat.le_refl _, hwf, fun _ _ => rfl, ?_, rfl⟩
        cases rf ptrReg <;> exact envSound_setReg henv ⟨_, rfl⟩
      · cases hchk
  | storeLocal ptrReg valReg =>
      simp only [checkOp] at hchk; split at hchk
      · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
        have hptrTy : te ptrReg = .localPtr := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).1
        have hvalTy : (te valReg).isUnboxedReturn = true := ((Bool.and_eq_true _ _).mp hcond).2
        have hptr := henv ptrReg; rw [hptrTy] at hptr
        rcases hptr with ⟨addr, haddr, hgeMark, hltCur⟩; simp only [evalOp, haddr]
        refine ⟨Nat.le_refl _, writeCell_wf a addr (rf valReg) hwf hltCur (unboxed_env_noPtr henv hvalTy), ?_, henv, rfl⟩
        intro i hlt; have hne : i ≠ addr := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hgeMark); simp [writeCell, hne]
      · cases hchk
  | nested dst body retReg =>
      simp only [checkOp] at hchk
      cases hbody : checkOps (demoteTyEnv te) body with
      | none => simp [hbody] at hchk
      | some teInner =>
          simp only [hbody] at hchk; split at hchk
          · rename_i hretUnboxed; simp only [Option.some.injEq] at hchk; subst hchk
            rcases evalOps_sound a.cursor a rf (demoteTyEnv te) teInner body
              (Nat.le_refl _) hwf (envSound_demote hmark henv) hbody with ⟨_, _, hagreeInner, henvInner, hrcInner⟩
            have hretTyped :
                match teInner retReg with
                | .scalar => ∃ n, (evalOps a rf body).2 retReg = .scalar n
                | .unboxedRec => ∃ fs, (evalOps a rf body).2 retReg = .unboxedRec fs
                | .localPtr => ∃ addr, (evalOps a rf body).2 retReg = .ptr addr ∧ mark ≤ addr ∧ addr < a.cursor
                | .outerPtr => ∃ addr, (evalOps a rf body).2 retReg = .ptr addr ∧ addr < mark := by
              have hr := henvInner retReg
              cases htr : teInner retReg with
              | scalar | unboxedRec => rw [htr] at hr; exact hr
              | localPtr | outerPtr => rw [htr] at hretUnboxed; simp [Ty.isUnboxedReturn] at hretUnboxed
            refine ⟨Nat.le_refl _, resetArena_wf a _ hwf hagreeInner,
              agreeBelow_mono (agreeBelow_trans hagreeInner (resetArena_preserves_below a.cursor _)) hmark,
              envSound_setReg henv hretTyped, hrcInner⟩
          · cases hchk

theorem evalOps_sound (mark : Addr) (a : BumpArena) (rf : RegFile) (te te' : TyEnv) (ops : List Op)
    (hmark : mark ≤ a.cursor) (hwf : ArenaWF a) (henv : EnvSound mark a.cursor te rf)
    (hchk : checkOps te ops = some te') :
    let (a', rf') := evalOps a rf ops
    a.cursor ≤ a'.cursor ∧ ArenaWF a' ∧ AgreeBelow mark a.mem a'.mem ∧
    EnvSound mark a'.cursor te' rf' ∧ a'.rcOps = a.rcOps := by
  cases ops with
  | nil => simp only [checkOps, Option.some.injEq] at hchk; subst hchk; exact ⟨Nat.le_refl _, hwf, fun _ _ => rfl, henv, rfl⟩
  | cons op rest =>
      simp only [checkOps] at hchk
      cases hop : checkOp te op with
      | none => simp [hop] at hchk
      | some teMid =>
          simp only [hop] at hchk
          rcases evalOp_sound mark a rf te teMid op hmark hwf henv hop with ⟨hle1, hwf1, hagree1, henv1, hrc1⟩
          rcases evalOps_sound mark (evalOp a rf op).1 (evalOp a rf op).2 teMid te' rest
            (Nat.le_trans hmark hle1) hwf1 henv1 hchk with ⟨hle2, hwf2, hagree2, henv2, hrc2⟩
          exact ⟨Nat.le_trans hle1 hle2, hwf2, agreeBelow_trans hagree1 hagree2, henv2, hrc2.trans hrc1⟩
end

/-- Theorem 6: Whole-subgraph mark-reset leaves ZERO escaping pointers in both the
    return value and every live post-reset memory cell. -/
theorem markReset_zero_escaping_pointers (a : BumpArena) (rf : RegFile) (te : TyEnv)
    (body : List Op) (retReg : Reg) (hwf : ArenaWF a) (henv : EnvSound a.cursor a.cursor te rf)
    (hchk : checkSubgraph te body retReg = true) :
    let (retVal, aFinal) := runBumpFrame a rf body retReg
    retVal.isScalarOrUnboxed = true ∧ retVal.noPtrAtOrAbove a.cursor ∧
    ArenaWF aFinal ∧ aFinal.cursor = a.cursor := by
  simp only [checkSubgraph] at hchk
  cases hops : checkOps te body with
  | none => simp [hops] at hchk
  | some te' =>
      simp only [hops] at hchk
      rcases evalOps_sound a.cursor a rf te te' body (Nat.le_refl _) hwf henv hops with ⟨_, _, hagree, henv', _⟩
      have hretUnboxed : ((evalOps a rf body).2 retReg).isScalarOrUnboxed = true := by
        have hr := henv' retReg
        cases htr : te' retReg with
        | scalar => rw [htr] at hr; rcases hr with ⟨n, hn⟩; rw [hn]; rfl
        | unboxedRec => rw [htr] at hr; rcases hr with ⟨fs, hfs⟩; rw [hfs]; rfl
        | localPtr | outerPtr => rw [htr] at hchk; simp [Ty.isUnboxedReturn] at hchk
      exact ⟨hretUnboxed, scalarOrUnboxed_noPtrAtOrAbove _ a.cursor hretUnboxed, resetArena_wf a _ hwf hagree, rfl⟩

/-- Theorem 7: Persistent heap `< mark` is observationally unchanged and zero RC ops run. -/
theorem markReset_preserves_outer_state (a : BumpArena) (rf : RegFile) (te : TyEnv)
    (body : List Op) (retReg : Reg) (hwf : ArenaWF a) (henv : EnvSound a.cursor a.cursor te rf)
    (hchk : checkSubgraph te body retReg = true) :
    let (_, aFinal) := runBumpFrame a rf body retReg
    AgreeBelow a.cursor a.mem aFinal.mem ∧ aFinal.rcOps = a.rcOps ∧ aFinal.cursor = a.cursor := by
  simp only [checkSubgraph] at hchk
  cases hops : checkOps te body with
  | none => simp [hops] at hchk
  | some te' =>
      rcases evalOps_sound a.cursor a rf te te' body (Nat.le_refl _) hwf henv hops with ⟨_, _, hagree, _, hrc⟩
      exact ⟨agreeBelow_trans hagree (resetArena_preserves_below a.cursor _), hrc, rfl⟩

/-- Theorem 8: Nested pure subgraphs compose LIFO without clobbering outer-frame cells. -/
theorem nested_frame_lifo_sound (outerMark : Addr) (a : BumpArena) (rf : RegFile)
    (te teInner : TyEnv) (dst retReg : Reg) (body : List Op) (hmark : outerMark ≤ a.cursor)
    (hwf : ArenaWF a) (henv : EnvSound outerMark a.cursor te rf)
    (hchkBody : checkOps (demoteTyEnv te) body = some teInner) :
    let (a', _) := evalOp a rf (.nested dst body retReg)
    a'.cursor = a.cursor ∧ AgreeBelow a.cursor a.mem a'.mem ∧ ArenaWF a' := by
  rcases evalOps_sound a.cursor a rf (demoteTyEnv te) teInner body
    (Nat.le_refl _) hwf (envSound_demote hmark henv) hchkBody with ⟨_, _, hagree, _, _⟩
  exact ⟨rfl, agreeBelow_trans hagree (resetArena_preserves_below a.cursor _), resetArena_wf a _ hwf hagree⟩

/-! ## Section 5: Perceus RC Reference Semantics & O(1) vs O(N) Equivalence -/
mutual
def countOpAllocs : Op → Nat
  | .bumpAlloc _ _   => 1
  | .nested _ body _ => countOpsAllocs body
  | _                => 0
def countOpsAllocs : List Op → Nat
  | []        => 0
  | op :: ops => countOpAllocs op + countOpsAllocs ops
end

/-- Reference Perceus RC execution: identical value/heap semantics, charging O(N) RC drops. -/
def runPerceusRef (a : BumpArena) (rf : RegFile) (body : List Op) (retReg : Reg) : Val × BumpArena :=
  let (a1, rf1) := evalOps a rf body
  (rf1 retReg, { cursor := a.cursor, mem := fun addr => if addr < a.cursor then a1.mem addr else none
                 teardownOps := a1.teardownOps, rcOps := a.rcOps + countOpsAllocs body })

/-- Theorem 9: Exact observational equivalence between Mark-Reset Bump Frames and Perceus RC. -/
theorem bump_vs_perceus_equiv (a : BumpArena) (rf : RegFile) (body : List Op) (retReg : Reg) :
    let (vBump, aBump) := runBumpFrame a rf body retReg
    let (vRc, aRc)     := runPerceusRef a rf body retReg
    vBump = vRc ∧ aBump.cursor = aRc.cursor ∧ aBump.mem = aRc.mem ∧
    aRc.rcOps = a.rcOps + countOpsAllocs body :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 6: Concrete Verified Instantiation & Negative Controls -/
def exInnerBody : List Op := [.constScalar 10 7, .bumpAlloc 11 10, .load 12 11, .addScalar 13 12 10]
def exOuterBody : List Op :=
  [.constScalar 1 10, .bumpAlloc 2 1, .constScalar 3 25, .storeLocal 2 3,
   .load 4 2, .nested 5 exInnerBody 13, .bumpAlloc 6 5, .load 7 6, .mkUnboxed 8 4 7]

def initTyEnv : TyEnv := fun _ => .scalar
def initRegFile : RegFile := fun _ => .scalar 0
def initArena : BumpArena :=
  { cursor := 1, mem := fun i => if i = 0 then some (.scalar 99) else none, teardownOps := 0, rcOps := 0 }

/-- Theorem 10: Verified end-to-end execution of `exOuterBody` (0 RC ops vs 3 Perceus drops). -/
theorem example_nested_subgraph_verified :
    checkSubgraph initTyEnv exOuterBody 8 = true ∧
    (runBumpFrame initArena initRegFile exOuterBody 8).1 = .unboxedRec [25, 14] ∧
    (runBumpFrame initArena initRegFile exOuterBody 8).2.mem 0 = some (.scalar 99) ∧
    (runBumpFrame initArena initRegFile exOuterBody 8).2.mem 1 = none ∧
    (runBumpFrame initArena initRegFile exOuterBody 8).2.rcOps = 0 ∧
    (runPerceusRef initArena initRegFile exOuterBody 8).2.rcOps = 3 ∧
    (runBumpFrame initArena initRegFile exOuterBody 8).2.teardownOps = 2 := by
  decide

/-- Theorem 11 (Negative Control 1): Returning a local bump pointer fails static check & dangles. -/
def badEscapeReturnBody : List Op := [.constScalar 1 42, .bumpAlloc 2 1]
theorem neg_returned_local_ptr_dangles :
    checkSubgraph initTyEnv badEscapeReturnBody 2 = false ∧
    (runBumpFrame initArena initRegFile badEscapeReturnBody 2).1 = .ptr 1 ∧
    (runBumpFrame initArena initRegFile badEscapeReturnBody 2).2.mem 1 = none := by
  decide

/-- Theorem 12 (Negative Control 2): Storing into an `outerPtr` (impurity) is statically rejected. -/
def outerPtrEnv : TyEnv := setTy initTyEnv 0 .outerPtr
def badImpureWriteBody : List Op := [.constScalar 1 77, .storeLocal 0 1]
theorem neg_impure_outer_store_rejected :
    checkSubgraph outerPtrEnv badImpureWriteBody 1 = false := by
  decide

/-- Theorem 13 (Negative Control 3): Resetting below `mark` clobbers live persistent cell `0`. -/
theorem neg_under_reset_clobbers_outer :
    initArena.mem 0 = some (.scalar 99) ∧ (resetArena 0 initArena).mem 0 = none := by
  decide
end ZedVerify.BeyondPerceusSubgraphBumpMarkResetSound
