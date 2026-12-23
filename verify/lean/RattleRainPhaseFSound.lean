/-
  Rattle/Rain Phase F Zero-Trust Lean 4 Soundness Suite (`--trust=0 -DwarningAsError=true`).

  Machine-checked soundness proofs for four newly landed Rattle/Rain compiler & verifier passes:
  1. `ZedVerify.RideauLeroyRegAllocSound`: Rideau–Leroy register-allocation symbolic-equation
     transfer, live-out verification, and parallel-copy preservation (including non-destination
     preservation matching `zed/backend/x64_full/check_alloc.zed`).
  2. `ZedVerify.BoundaryNanCanonBitSound`: Bit-level `BitVec 64` boundary-only IEEE-754 NaN
     canonicalization equivalence over arbitrary pure NaN-preserving arithmetic DAGs.
  3. `ZedVerify.LabeledUnionFindSound`: PLDI 2025 offset-labeled union-find (`x = y + c`)
     transitivity, multi-hop find, two-pass path-compression preservation, rank-oriented merge,
     contradiction unsatisfiability, and root-bound/BCE soundness (`zed/selfhost/domains/luf.zed`).
  4. `ZedVerify.PostLinkStackSccSound`: Concrete post-link `@stack(bytes: N)` ABI-aligned frame
     bounds, acyclic call-DAG DP upper bounds, and Tarjan condensed-SCC + `TerminationCert`
     bounded-recursion stack-depth soundness (`zed/tooling/zed_cert_verify/stack_depth_cert.zed`).

  All proofs use Lean 4 core only (`--trust=0`), zero `sorry`, zero warnings, zero custom axioms.
-/

/-!
## 1. Rideau–Leroy Register-Allocation Symbolic-Equation Transfer & Parallel-Copy Soundness
-/

namespace ZedVerify.RideauLeroyRegAllocSound

/-- Physical machine storage location: architectural register or stack spill slot. -/
inductive Loc where
  | reg (r : Nat)
  | spill (s : Nat)
  deriving DecidableEq, Repr

abbrev VReg := Nat
abbrev Val := Int
abbrev Env := VReg → Val
abbrev MState := Loc → Val
abbrev EqMap := Loc → Option VReg

/-- Rideau–Leroy symbolic agreement invariant: every mapped location holds its exact SSA value. -/
def agrees (eqm : EqMap) (env : Env) (st : MState) : Prop :=
  ∀ (l : Loc) (v : VReg), eqm l = some v → st l = env v

/-- Concrete single register/spill move (`dst ← src`) on machine state. -/
def stepMove (st : MState) (dst src : Loc) : MState :=
  fun l => if l = dst then st src else st l

/-- Abstract symbolic equation update for a single move (`eqm[dst ↦ eqm src]`). -/
def absMove (eqm : EqMap) (dst src : Loc) : EqMap :=
  fun l => if l = dst then eqm src else eqm l

/-- Concrete sequential execution of a lowered parallel-copy move list. -/
def stepSeq (st : MState) : List (Loc × Loc) → MState
  | [] => st
  | (dst, src) :: rest => stepSeq (stepMove st dst src) rest

/-- Abstract symbolic equation execution of a lowered parallel-copy move list. -/
def absSeq (eqm : EqMap) : List (Loc × Loc) → EqMap
  | [] => eqm
  | (dst, src) :: rest => absSeq (absMove eqm dst src) rest

/-- Symbolic origin tracking for `check_par_copy_equiv`: maps each location to its initial source. -/
def symMove (orig : Loc → Loc) (dst src : Loc) : Loc → Loc :=
  fun l => if l = dst then orig src else orig l

/-- Sequential symbolic origin propagation across lowered moves. -/
def symSeq (orig : Loc → Loc) : List (Loc × Loc) → (Loc → Loc)
  | [] => orig
  | (dst, src) :: rest => symSeq (symMove orig dst src) rest

/-- Concrete SSA environment update for `v := res`. -/
def updateEnv (env : Env) (v : VReg) (res : Val) : Env :=
  fun x => if x = v then res else env x

/-- Concrete machine state update for `dst := res`. -/
def updateMState (st : MState) (dst : Loc) (res : Val) : MState :=
  fun l => if l = dst then res else st l

/-- Abstract symbolic equation update when instruction defines `v` at home location `dst`. -/
def absDef (eqm : EqMap) (dst : Loc) (v : VReg) : EqMap :=
  fun l => if l = dst then some v else eqm l

/-- Concrete call step clobbering all caller-saved locations with arbitrary callee values `junk`. -/
def stepCall (clobbered : Loc → Bool) (junk : MState) (st : MState) : MState :=
  fun l => if clobbered l then junk l else st l

/-- Abstract call step clearing equations for all caller-saved locations. -/
def absClobber (clobbered : Loc → Bool) (eqm : EqMap) : EqMap :=
  fun l => if clobbered l then none else eqm l

/-- Decidable parallel-copy acceptance predicate: every `(dst, srcVreg)` equation holds post-sequence. -/
def parCopyOk (eqm : EqMap) : List (Loc × VReg) → Bool
  | [] => true
  | (dst, src) :: rest => (eqm dst == some src) && parCopyOk eqm rest

/-- Decidable symbolic parallel-copy destination check mirroring `check_par_copy_equiv`. -/
def parCopyDstsOk (orig : Loc → Loc) : List (Loc × Loc) → Bool
  | [] => true
  | (dst, src) :: rest => (orig dst == src) && parCopyDstsOk orig rest

/-- Decidable live-out acceptance predicate: every live vreg `v` resides at `home v`. -/
def liveOutOk (eqm : EqMap) (home : VReg → Loc) : List VReg → Bool
  | [] => true
  | v :: rest => (eqm (home v) == some v) && liveOutOk eqm home rest

/-- Single instruction trace step modeling moves, pure SSA definitions, and call clobbers. -/
inductive TraceStep where
  | move (dst src : Loc)
  | op (v : VReg) (dst : Loc) (res : Val)
  | call (clobbered : Loc → Bool) (junk : MState)

/-- Concrete execution of one instruction step. -/
def runStepConcrete (s : TraceStep) (env : Env) (st : MState) : Env × MState :=
  match s with
  | .move dst src => (env, stepMove st dst src)
  | .op v dst res => (updateEnv env v res, updateMState st dst res)
  | .call clob junk => (env, stepCall clob junk st)

/-- Abstract Rideau–Leroy equational transfer for one instruction step. -/
def runStepAbs (s : TraceStep) (eqm : EqMap) : EqMap :=
  match s with
  | .move dst src => absMove eqm dst src
  | .op v dst _ => absDef eqm dst v
  | .call clob _ => absClobber clob eqm

/-- SSA freshness precondition for `op`: no other mapped location holds `v`. -/
def stepFresh (s : TraceStep) (eqm : EqMap) : Prop :=
  match s with
  | .op v dst _ => ∀ l, l ≠ dst → eqm l ≠ some v
  | _ => True

/-- Multi-step concrete trace execution. -/
def runTraceConcrete : List TraceStep → Env → MState → Env × MState
  | [], env, st => (env, st)
  | s :: rest, env, st =>
      let (env', st') := runStepConcrete s env st
      runTraceConcrete rest env' st'

/-- Multi-step abstract symbolic equation transfer. -/
def runTraceAbs : List TraceStep → EqMap → EqMap
  | [], eqm => eqm
  | s :: rest, eqm => runTraceAbs rest (runStepAbs s eqm)

/-- All `op` steps in a trace satisfy SSA freshness. -/
def traceFresh : List TraceStep → EqMap → Prop
  | [], _ => True
  | s :: rest, eqm => stepFresh s eqm ∧ traceFresh rest (runStepAbs s eqm)

/-- A single register/spill move preserves Rideau–Leroy symbolic agreement. -/
theorem stepMove_preserves_agrees (eqm : EqMap) (env : Env) (st : MState) (dst src : Loc)
    (h : agrees eqm env st) :
    agrees (absMove eqm dst src) env (stepMove st dst src) := by
  intro l v hl
  unfold absMove at hl
  unfold stepMove
  if hld : l = dst then
    simp only [hld, ↓reduceIte] at hl ⊢
    exact h src v hl
  else
    simp only [hld, ↓reduceIte] at hl ⊢
    exact h l v hl
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.stepMove_preserves_agrees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.stepMove_preserves_agrees

/-- Any sequential move list preserves Rideau–Leroy symbolic agreement. -/
theorem stepSeq_preserves_agrees (moves : List (Loc × Loc)) (eqm : EqMap) (env : Env) (st : MState)
    (h : agrees eqm env st) :
    agrees (absSeq eqm moves) env (stepSeq st moves) := by
  induction moves generalizing eqm st with
  | nil => exact h
  | cons mv rest ih =>
      cases mv with
      | mk dst src =>
          exact ih (absMove eqm dst src) (stepMove st dst src)
            (stepMove_preserves_agrees eqm env st dst src h)
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.stepSeq_preserves_agrees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.stepSeq_preserves_agrees

/-- Symbolic origin tracking is exact for every location after any move sequence. -/
theorem symSeq_exact (moves : List (Loc × Loc)) (st0 : MState) (orig : Loc → Loc)
    (hcur : ∀ l, st0 l = st0 l) :
    ∀ (st : MState), (∀ l, st l = st0 (orig l)) →
      ∀ l, stepSeq st moves l = st0 (symSeq orig moves l) := by
  have _ := hcur
  induction moves generalizing orig with
  | nil =>
      intro st hst l
      exact hst l
  | cons mv rest ih =>
      cases mv with
      | mk dst src =>
          intro st hst l
          refine ih (symMove orig dst src) (stepMove st dst src) ?_ l
          intro x
          unfold stepMove symMove
          if hxd : x = dst then
            simp only [hxd, ↓reduceIte]
            exact hst src
          else
            simp only [hxd, ↓reduceIte]
            exact hst x
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.symSeq_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.symSeq_exact

/-- Helper: `parCopyDstsOk = true` implies every `(dst, src)` has symbolic origin `src`. -/
theorem parCopyDstsOk_mem (orig : Loc → Loc) (pairs : List (Loc × Loc))
    (hok : parCopyDstsOk orig pairs = true) :
    ∀ p, p ∈ pairs → orig p.1 = p.2 := by
  induction pairs with
  | nil =>
      intro p hp
      cases hp
  | cons hd tl ih =>
      cases hd with
      | mk d s =>
          simp only [parCopyDstsOk, Bool.and_eq_true, beq_iff_eq] at hok
          intro p hp
          cases hp with
          | head => exact hok.1
          | tail _ hmem => exact ih hok.2 p hmem
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.parCopyDstsOk_mem' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.parCopyDstsOk_mem

/-- Parallel-copy equivalence soundness (`check_par_copy_equiv`): every destination receives the
    exact simultaneous pre-state source value AND every preserved non-destination location is untouched. -/
theorem parCopyEquiv_sound (moves pairs : List (Loc × Loc)) (st : MState)
    (hdsts : parCopyDstsOk (symSeq id moves) pairs = true)
    (hpres : ∀ l, symSeq id moves l = l → stepSeq st moves l = st l) :
    (∀ d s, (d, s) ∈ pairs → stepSeq st moves d = st s) ∧
    (∀ l, symSeq id moves l = l → stepSeq st moves l = st l) := by
  constructor
  · intro d s hmem
    have hex := symSeq_exact moves st id (fun _ => rfl) st (fun _ => rfl) d
    have horg := parCopyDstsOk_mem (symSeq id moves) pairs hdsts (d, s) hmem
    rw [hex, horg]
  · exact hpres
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.parCopyEquiv_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.parCopyEquiv_sound

/-- Non-destination preservation corollary directly from `symSeq id moves l = l`. -/
theorem parCopyEquiv_preserves_live_loc (moves : List (Loc × Loc)) (st : MState) (l : Loc)
    (hkeep : symSeq id moves l = l) :
    stepSeq st moves l = st l := by
  have hex := symSeq_exact moves st id (fun _ => rfl) st (fun _ => rfl) l
  rw [hex, hkeep]
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.parCopyEquiv_preserves_live_loc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.parCopyEquiv_preserves_live_loc

/-- Helper: `parCopyOk = true` implies every `(dst, src)` satisfies `eqm dst = some src`. -/
theorem parCopyOk_mem (eqm : EqMap) (pairs : List (Loc × VReg))
    (hok : parCopyOk eqm pairs = true) :
    ∀ p, p ∈ pairs → eqm p.1 = some p.2 := by
  induction pairs with
  | nil =>
      intro p hp
      cases hp
  | cons hd tl ih =>
      cases hd with
      | mk d s =>
          simp only [parCopyOk, Bool.and_eq_true, beq_iff_eq] at hok
          intro p hp
          cases hp with
          | head => exact hok.1
          | tail _ hmem => exact ih hok.2 p hmem
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.parCopyOk_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.parCopyOk_mem

/-- Parallel-copy value preservation under Rideau–Leroy agreement. -/
theorem parCopy_agrees_sound (moves : List (Loc × Loc)) (pairs : List (Loc × VReg))
    (eqm : EqMap) (env : Env) (st : MState)
    (h : agrees eqm env st)
    (hok : parCopyOk (absSeq eqm moves) pairs = true) :
    ∀ dst src, (dst, src) ∈ pairs → stepSeq st moves dst = env src := by
  intro dst src hmem
  exact stepSeq_preserves_agrees moves eqm env st h dst src
    (parCopyOk_mem (absSeq eqm moves) pairs hok (dst, src) hmem)
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.parCopy_agrees_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.parCopy_agrees_sound

/-- Pure SSA op definition preserves agreement when `v` is SSA-fresh. -/
theorem stepOp_preserves_agrees (eqm : EqMap) (env : Env) (st : MState)
    (v : VReg) (dst : Loc) (res : Val)
    (h : agrees eqm env st)
    (hfresh : ∀ l, l ≠ dst → eqm l ≠ some v) :
    agrees (absDef eqm dst v) (updateEnv env v res) (updateMState st dst res) := by
  intro l w hl
  unfold absDef at hl
  unfold updateMState updateEnv
  if hld : l = dst then
    simp only [hld, ↓reduceIte] at hl ⊢
    injection hl with hvw
    subst hvw
    simp
  else
    simp only [hld, ↓reduceIte] at hl ⊢
    have hne : w ≠ v := by
      intro hwv
      subst hwv
      exact hfresh l hld hl
    simp only [hne, ↓reduceIte]
    exact h l w hl
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.stepOp_preserves_agrees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.stepOp_preserves_agrees

/-- Call clobbering preserves agreement on all non-clobbered locations. -/
theorem stepCall_preserves_agrees (clobbered : Loc → Bool) (junk st : MState)
    (eqm : EqMap) (env : Env) (h : agrees eqm env st) :
    agrees (absClobber clobbered eqm) env (stepCall clobbered junk st) := by
  intro l v hl
  unfold absClobber at hl
  unfold stepCall
  cases hc : clobbered l
  · rw [hc] at hl
    simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
    exact h l v hl
  · rw [hc] at hl
    simp at hl
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.stepCall_preserves_agrees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.stepCall_preserves_agrees

/-- Helper: `liveOutOk = true` implies every live output `v` is mapped at `home v`. -/
theorem liveOutOk_mem (eqm : EqMap) (home : VReg → Loc) (liveOuts : List VReg)
    (hok : liveOutOk eqm home liveOuts = true) :
    ∀ v, v ∈ liveOuts → eqm (home v) = some v := by
  induction liveOuts with
  | nil =>
      intro v hv
      cases hv
  | cons hd tl ih =>
      simp only [liveOutOk, Bool.and_eq_true, beq_iff_eq] at hok
      intro v hv
      cases hv with
      | head => exact hok.1
      | tail _ hmem => exact ih hok.2 v hmem
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.liveOutOk_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.liveOutOk_mem

/-- Master Rideau–Leroy trace soundness: if symbolic agreement holds initially and the validator
    accepts `liveOuts`, then every live output holds its exact SSA value post-trace. -/
theorem check_alloc_trace_sound (trace : List TraceStep) (eqm : EqMap) (env : Env) (st : MState)
    (home : VReg → Loc) (liveOuts : List VReg)
    (hinit : agrees eqm env st)
    (hfresh : traceFresh trace eqm)
    (hok : liveOutOk (runTraceAbs trace eqm) home liveOuts = true) :
    ∀ v, v ∈ liveOuts →
      (runTraceConcrete trace env st).2 (home v) = (runTraceConcrete trace env st).1 v := by
  have htrace : ∀ (tr : List TraceStep) (e0 : EqMap) (ev0 : Env) (s0 : MState),
      agrees e0 ev0 s0 → traceFresh tr e0 →
      agrees (runTraceAbs tr e0) (runTraceConcrete tr ev0 s0).1 (runTraceConcrete tr ev0 s0).2 := by
    intro tr
    induction tr with
    | nil =>
        intro e0 ev0 s0 ha _
        exact ha
    | cons s rest ih =>
        intro e0 ev0 s0 ha hf
        rcases hf with ⟨hfs, hfr⟩
        cases s with
        | move dst src =>
            exact ih (absMove e0 dst src) ev0 (stepMove s0 dst src)
              (stepMove_preserves_agrees e0 ev0 s0 dst src ha) hfr
        | op v dst res =>
            exact ih (absDef e0 dst v) (updateEnv ev0 v res) (updateMState s0 dst res)
              (stepOp_preserves_agrees e0 ev0 s0 v dst res ha hfs) hfr
        | call clob junk =>
            exact ih (absClobber clob e0) ev0 (stepCall clob junk s0)
              (stepCall_preserves_agrees clob junk s0 e0 ev0 ha) hfr
  have hfinal := htrace trace eqm env st hinit hfresh
  intro v hv
  exact hfinal (home v) v (liveOutOk_mem (runTraceAbs trace eqm) home liveOuts hok v hv)
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.check_alloc_trace_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.check_alloc_trace_sound

/-- Witness: naive 2-cycle swap is rejected, while scratch-broken swap is accepted and preserves `r2`. -/
theorem parCopy_cycle_swap_witness :
    let r0 := Loc.reg 0
    let r1 := Loc.reg 1
    let r2 := Loc.reg 2
    let tmp := Loc.reg 11
    let naive := [(r0, r1), (r1, r0)]
    let safe := [(tmp, r0), (r0, r1), (r1, tmp)]
    let spec := [(r0, r1), (r1, r0)]
    parCopyDstsOk (symSeq id naive) spec = false ∧
    parCopyDstsOk (symSeq id safe) spec = true ∧
    symSeq id safe r2 = r2 := by
  decide
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.parCopy_cycle_swap_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.parCopy_cycle_swap_witness

/-- Negative witness: clobbering a live register is rejected fail-closed by `liveOutOk`. -/
theorem neg_clobbered_live_reg_rejected :
    let eq0 : EqMap := fun l => if l = Loc.reg 0 then some 0 else none
    let eq1 : EqMap := absDef eq0 (Loc.reg 0) 1
    liveOutOk eq1 (fun _ => Loc.reg 0) [0, 1] = false := by
  decide
/--
info: 'ZedVerify.RideauLeroyRegAllocSound.neg_clobbered_live_reg_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RideauLeroyRegAllocSound.neg_clobbered_live_reg_rejected

end ZedVerify.RideauLeroyRegAllocSound

/-!
## 2. Bit-Level `BitVec 64` Boundary-Only IEEE-754 NaN Canonicalization Equivalence
-/

namespace ZedVerify.BoundaryNanCanonBitSound

/-- Canonical IEEE-754 binary64 quiet positive NaN (`0x7ff8_0000_0000_0000`). -/
def canonNan64 : BitVec 64 := 0x7ff8000000000000#64

/-- Binary64 exponent bitmask (`0x7ff0_0000_0000_0000`). -/
def expMask64 : BitVec 64 := 0x7ff0000000000000#64

/-- Binary64 significand/payload bitmask (`0x000f_ffff_ffff_ffff`). -/
def fracMask64 : BitVec 64 := 0x000fffffffffffff#64

/-- Sign bitmask for binary64 (`0x8000_0000_0000_0000`). -/
def signMask64 : BitVec 64 := 0x8000000000000000#64

/-- Decides whether a 64-bit IEEE-754 word encodes any quiet or signaling NaN. -/
def isNan64 (w : BitVec 64) : Bool :=
  (w &&& expMask64 == expMask64) && (w &&& fracMask64 != 0#64)

/-- Boundary NaN canonicalization on `BitVec 64`: collapses every NaN payload/sign to `canonNan64`. -/
def canon64 (w : BitVec 64) : BitVec 64 :=
  if isNan64 w then canonNan64 else w

/-- Two 64-bit IEEE-754 words are NaN-equivalent iff they yield identical boundary bits. -/
def NanBitEquiv (a b : BitVec 64) : Prop :=
  canon64 a = canon64 b

/-- Raw hardware `fcopysign` on `BitVec 64`: combines `x`'s magnitude/payload with `y`'s sign bit. -/
def copysign64 (x y : BitVec 64) : BitVec 64 :=
  (x &&& (~~~signMask64)) ||| (y &&& signMask64)

theorem canonNan64_isNan : isNan64 canonNan64 = true := by
  decide
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.canonNan64_isNan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.canonNan64_isNan

theorem canon64_nonNan_eq (w : BitVec 64) (h : isNan64 w = false) :
    canon64 w = w := by
  simp [canon64, h]
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.canon64_nonNan_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.canon64_nonNan_eq

theorem canon64_nan_eq (w : BitVec 64) (h : isNan64 w = true) :
    canon64 w = canonNan64 := by
  simp [canon64, h]
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.canon64_nan_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.canon64_nan_eq

theorem canon64_idempotent (w : BitVec 64) : canon64 (canon64 w) = canon64 w := by
  unfold canon64
  cases h : isNan64 w
  · simp [h]
  · simp [canonNan64_isNan]
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.canon64_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.canon64_idempotent

theorem canon64_preserves_isNan (w : BitVec 64) : isNan64 (canon64 w) = isNan64 w := by
  unfold canon64
  cases h : isNan64 w
  · simp [h]
  · simp [canonNan64_isNan]
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.canon64_preserves_isNan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.canon64_preserves_isNan

/-- Characterization of `NanBitEquiv`: either both words are NaN or both are non-NaN and bit-equal. -/
theorem nanBitEquiv_iff (a b : BitVec 64) :
    NanBitEquiv a b ↔ (isNan64 a = true ∧ isNan64 b = true) ∨ (isNan64 a = false ∧ a = b) := by
  unfold NanBitEquiv
  constructor
  · intro h
    cases ha : isNan64 a
    · cases hb : isNan64 b
      · rw [canon64_nonNan_eq a ha, canon64_nonNan_eq b hb] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [canon64_nonNan_eq a ha, canon64_nan_eq b hb] at h
        have hnan : isNan64 a = true := by rw [h]; exact canonNan64_isNan
        rw [ha] at hnan
        cases hnan
    · cases hb : isNan64 b
      · rw [canon64_nan_eq a ha, canon64_nonNan_eq b hb] at h
        have hnan : isNan64 b = true := by rw [← h]; exact canonNan64_isNan
        rw [hb] at hnan
        cases hnan
      · exact Or.inl ⟨rfl, rfl⟩
  · intro h
    rcases h with ⟨ha, hb⟩ | ⟨ha, rfl⟩
    · rw [canon64_nan_eq a ha, canon64_nan_eq b hb]
    · rfl
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.nanBitEquiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.nanBitEquiv_iff

/-- Any pure unary IEEE-754 op preserving NaN-ness is automatically congruent under `NanBitEquiv`. -/
theorem nanProp_un_compat (f : BitVec 64 → BitVec 64)
    (hprop : ∀ a, isNan64 a = true → isNan64 (f a) = true) :
    ∀ a₁ a₂, NanBitEquiv a₁ a₂ → NanBitEquiv (f a₁) (f a₂) := by
  intro a₁ a₂ h
  rcases (nanBitEquiv_iff a₁ a₂).mp h with ⟨h1, h2⟩ | ⟨_, rfl⟩
  · unfold NanBitEquiv
    rw [canon64_nan_eq _ (hprop a₁ h1), canon64_nan_eq _ (hprop a₂ h2)]
  · rfl
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.nanProp_un_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.nanProp_un_compat

/-- Any pure binary IEEE-754 op preserving NaN-ness is automatically congruent under `NanBitEquiv`. -/
theorem nanProp_bin_compat (f : BitVec 64 → BitVec 64 → BitVec 64)
    (hL : ∀ a b, isNan64 a = true → isNan64 (f a b) = true)
    (hR : ∀ a b, isNan64 b = true → isNan64 (f a b) = true) :
    ∀ a₁ a₂ b₁ b₂, NanBitEquiv a₁ a₂ → NanBitEquiv b₁ b₂ →
      NanBitEquiv (f a₁ b₁) (f a₂ b₂) := by
  intro a₁ a₂ b₁ b₂ ha hb
  rcases (nanBitEquiv_iff a₁ a₂).mp ha with ⟨ha1, ha2⟩ | ⟨_, rfl⟩
  · unfold NanBitEquiv
    rw [canon64_nan_eq _ (hL a₁ b₁ ha1), canon64_nan_eq _ (hL a₂ b₂ ha2)]
  · rcases (nanBitEquiv_iff b₁ b₂).mp hb with ⟨hb1, hb2⟩ | ⟨_, rfl⟩
    · unfold NanBitEquiv
      rw [canon64_nan_eq _ (hR a₁ b₁ hb1), canon64_nan_eq _ (hR a₁ b₂ hb2)]
    · rfl
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.nanProp_bin_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.nanProp_bin_compat

/-- Any pure ternary IEEE-754 op (`fma`) preserving NaN-ness is congruent under `NanBitEquiv`. -/
theorem nanProp_tri_compat (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (h1 : ∀ a b c, isNan64 a = true → isNan64 (f a b c) = true)
    (h2 : ∀ a b c, isNan64 b = true → isNan64 (f a b c) = true)
    (h3 : ∀ a b c, isNan64 c = true → isNan64 (f a b c) = true) :
    ∀ a₁ a₂ b₁ b₂ c₁ c₂,
      NanBitEquiv a₁ a₂ → NanBitEquiv b₁ b₂ → NanBitEquiv c₁ c₂ →
      NanBitEquiv (f a₁ b₁ c₁) (f a₂ b₂ c₂) := by
  intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc
  rcases (nanBitEquiv_iff a₁ a₂).mp ha with ⟨ha1, ha2⟩ | ⟨_, rfl⟩
  · unfold NanBitEquiv
    rw [canon64_nan_eq _ (h1 _ _ _ ha1), canon64_nan_eq _ (h1 _ _ _ ha2)]
  · rcases (nanBitEquiv_iff b₁ b₂).mp hb with ⟨hb1, hb2⟩ | ⟨_, rfl⟩
    · unfold NanBitEquiv
      rw [canon64_nan_eq _ (h2 _ _ _ hb1), canon64_nan_eq _ (h2 _ _ _ hb2)]
    · rcases (nanBitEquiv_iff c₁ c₂).mp hc with ⟨hc1, hc2⟩ | ⟨_, rfl⟩
      · unfold NanBitEquiv
        rw [canon64_nan_eq _ (h3 _ _ _ hc1), canon64_nan_eq _ (h3 _ _ _ hc2)]
      · rfl
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.nanProp_tri_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.nanProp_tri_compat

/-- `copysign64` preserves `isNan64` on its first argument (sign bit is disjoint from exp/frac masks). -/
theorem copysign64_preserves_isNan_left (x y : BitVec 64) (hx : isNan64 x = true) :
    isNan64 (copysign64 x y) = true := by
  have hdist : ∀ a b c : BitVec 64, (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
    intro a b c
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or]
    cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl
  have h1 : (~~~signMask64) &&& expMask64 = expMask64 := by decide
  have h2 : signMask64 &&& expMask64 = 0#64 := by decide
  have h3 : (~~~signMask64) &&& fracMask64 = fracMask64 := by decide
  have h4 : signMask64 &&& fracMask64 = 0#64 := by decide
  have hexp : copysign64 x y &&& expMask64 = x &&& expMask64 := by
    unfold copysign64
    rw [hdist, BitVec.and_assoc, BitVec.and_assoc, h1, h2, BitVec.and_zero, BitVec.or_zero]
  have hfrac : copysign64 x y &&& fracMask64 = x &&& fracMask64 := by
    unfold copysign64
    rw [hdist, BitVec.and_assoc, BitVec.and_assoc, h3, h4, BitVec.and_zero, BitVec.or_zero]
  unfold isNan64 at hx ⊢
  rw [hexp, hfrac]
  exact hx
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.copysign64_preserves_isNan_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.copysign64_preserves_isNan_left

/-- `copysign64` is congruent under `NanBitEquiv` when its sign-source argument is canonicalized. -/
theorem copysign64_compat (x₁ x₂ y₁ y₂ : BitVec 64)
    (hx : NanBitEquiv x₁ x₂) (hy : NanBitEquiv y₁ y₂) :
    NanBitEquiv (copysign64 x₁ (canon64 y₁)) (copysign64 x₂ (canon64 y₂)) := by
  have hyEq : canon64 y₁ = canon64 y₂ := hy
  rw [hyEq]
  rcases (nanBitEquiv_iff x₁ x₂).mp hx with ⟨hx1, hx2⟩ | ⟨_, rfl⟩
  · unfold NanBitEquiv
    rw [canon64_nan_eq _ (copysign64_preserves_isNan_left x₁ _ hx1),
        canon64_nan_eq _ (copysign64_preserves_isNan_left x₂ _ hx2)]
  · rfl
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.copysign64_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.copysign64_compat

/-- Pure interior binary64 unary ops. -/
inductive UnOp64 where
  | fneg | fabs | sqrt | floor | ceil | trunc | roundEven
  deriving DecidableEq, Repr

/-- Pure interior binary64 binary ops. -/
inductive BinOp64 where
  | fadd | fsub | fmul | fdiv
  deriving DecidableEq, Repr

/-- Hardware NaN-preserving binary64 arithmetic operations on `BitVec 64`. -/
structure PureArith64Ops where
  un : UnOp64 → BitVec 64 → BitVec 64
  bin : BinOp64 → BitVec 64 → BitVec 64 → BitVec 64
  fma : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64
  un_nan : ∀ op a, isNan64 a = true → isNan64 (un op a) = true
  bin_nan_l : ∀ op a b, isNan64 a = true → isNan64 (bin op a b) = true
  bin_nan_r : ∀ op a b, isNan64 b = true → isNan64 (bin op a b) = true
  fma_nan_1 : ∀ a b c, isNan64 a = true → isNan64 (fma a b c) = true
  fma_nan_2 : ∀ a b c, isNan64 b = true → isNan64 (fma a b c) = true
  fma_nan_3 : ∀ a b c, isNan64 c = true → isNan64 (fma a b c) = true

/-- Unboxed binary64 arithmetic expression DAG/tree. -/
inductive Arith64Expr where
  | lit (w : BitVec 64)
  | un (op : UnOp64) (a : Arith64Expr)
  | bin (op : BinOp64) (a b : Arith64Expr)
  | fma (a b c : Arith64Expr)
  | copysign (x y : Arith64Expr)

/-- Eager per-op canonicalizing binary64 evaluator. -/
def evalPerOp64 (ops : PureArith64Ops) : Arith64Expr → BitVec 64
  | .lit w => canon64 w
  | .un op a => canon64 (ops.un op (evalPerOp64 ops a))
  | .bin op a b => canon64 (ops.bin op (evalPerOp64 ops a) (evalPerOp64 ops b))
  | .fma a b c => canon64 (ops.fma (evalPerOp64 ops a) (evalPerOp64 ops b) (evalPerOp64 ops c))
  | .copysign x y => canon64 (copysign64 (evalPerOp64 ops x) (evalPerOp64 ops y))

/-- Boundary-only binary64 evaluator: interior ops stay raw; only `copysign`'s arg1 canonicalizes. -/
def evalBoundary64 (ops : PureArith64Ops) : Arith64Expr → BitVec 64
  | .lit w => w
  | .un op a => ops.un op (evalBoundary64 ops a)
  | .bin op a b => ops.bin op (evalBoundary64 ops a) (evalBoundary64 ops b)
  | .fma a b c => ops.fma (evalBoundary64 ops a) (evalBoundary64 ops b) (evalBoundary64 ops c)
  | .copysign x y => copysign64 (evalBoundary64 ops x) (canon64 (evalBoundary64 ops y))

theorem evalPerOp64_canonical (ops : PureArith64Ops) (e : Arith64Expr) :
    canon64 (evalPerOp64 ops e) = evalPerOp64 ops e := by
  cases e <;> exact canon64_idempotent _
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.evalPerOp64_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.evalPerOp64_canonical

/-- Interior raw evaluation stays `NanBitEquiv` to eager per-op canonicalization at every node. -/
theorem evalBoundary64_nanBitEquiv (ops : PureArith64Ops) (e : Arith64Expr) :
    NanBitEquiv (evalBoundary64 ops e) (evalPerOp64 ops e) := by
  induction e with
  | lit w =>
      unfold NanBitEquiv evalBoundary64 evalPerOp64
      exact (canon64_idempotent w).symm
  | un op a ih =>
      unfold NanBitEquiv evalBoundary64 evalPerOp64
      rw [canon64_idempotent]
      exact nanProp_un_compat (ops.un op) (ops.un_nan op) _ _ ih
  | bin op a b iha ihb =>
      unfold NanBitEquiv evalBoundary64 evalPerOp64
      rw [canon64_idempotent]
      exact nanProp_bin_compat (ops.bin op) (ops.bin_nan_l op) (ops.bin_nan_r op) _ _ _ _ iha ihb
  | fma a b c iha ihb ihc =>
      unfold NanBitEquiv evalBoundary64 evalPerOp64
      rw [canon64_idempotent]
      exact nanProp_tri_compat ops.fma ops.fma_nan_1 ops.fma_nan_2 ops.fma_nan_3
        _ _ _ _ _ _ iha ihb ihc
  | copysign x y ihx ihy =>
      have h1 := copysign64_compat _ _ _ _ ihx ihy
      unfold NanBitEquiv at h1 ⊢
      unfold evalBoundary64 evalPerOp64
      rw [evalPerOp64_canonical] at h1
      rw [canon64_idempotent]
      exact h1
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.evalBoundary64_nanBitEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.evalBoundary64_nanBitEquiv

/-- Master bit-level theorem: canonicalizing ONCE at an observation boundary produces bit-for-bit
    identical `BitVec 64` output to canonicalizing after every floating-point instruction. -/
theorem boundary_only_nan_canon64_bit_equiv (ops : PureArith64Ops) (e : Arith64Expr) :
    canon64 (evalBoundary64 ops e) = evalPerOp64 ops e := by
  have h := evalBoundary64_nanBitEquiv ops e
  unfold NanBitEquiv at h
  rw [evalPerOp64_canonical] at h
  exact h
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.boundary_only_nan_canon64_bit_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.boundary_only_nan_canon64_bit_equiv

/-- Bit-level witness: signaling/negative NaN payload differs before boundary canon and collapses
    to `canonNan64`; omitting `copysign`'s 2nd-arg canon leaks the negative sign bit onto `+1.0`. -/
theorem neg_raw_nan_payload_and_copysign_bit_witness :
    let rawNegNan : BitVec 64 := 0xfff8000000000042#64
    let posOne : BitVec 64 := 0x3ff0000000000000#64
    isNan64 rawNegNan = true ∧
    rawNegNan ≠ canonNan64 ∧
    canon64 rawNegNan = canonNan64 ∧
    canon64 (copysign64 posOne rawNegNan) ≠ canon64 (copysign64 posOne (canon64 rawNegNan)) := by
  decide
/--
info: 'ZedVerify.BoundaryNanCanonBitSound.neg_raw_nan_payload_and_copysign_bit_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundaryNanCanonBitSound.neg_raw_nan_payload_and_copysign_bit_witness

end ZedVerify.BoundaryNanCanonBitSound

/-!
## 3. Labeled Union-Find (`x = y + c`) Path-Compression & Transitivity Soundness
-/

namespace ZedVerify.LabeledUnionFindSound

/-- Concrete integer variable valuation. -/
abbrev ValEnv := Nat → Int

/-- Exact difference equality `x - y = c` (`x = y + c`) under valuation `env`. -/
def DiffEq (env : ValEnv) (x y : Nat) (c : Int) : Prop :=
  env x - env y = c

/-- Reflexivity: `x - x = 0`. -/
theorem diffEq_refl (env : ValEnv) (x : Nat) : DiffEq env x x 0 := by
  unfold DiffEq
  omega
/--
info: 'ZedVerify.LabeledUnionFindSound.diffEq_refl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.diffEq_refl

/-- Symmetry: `x - y = c → y - x = -c`. -/
theorem diffEq_symm (env : ValEnv) {x y : Nat} {c : Int} (h : DiffEq env x y c) :
    DiffEq env y x (-c) := by
  unfold DiffEq at h ⊢
  omega
/--
info: 'ZedVerify.LabeledUnionFindSound.diffEq_symm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.diffEq_symm

/-- Transitivity: `x - y = c1 ∧ y - z = c2 → x - z = c1 + c2`. -/
theorem diffEq_trans (env : ValEnv) {x y z : Nat} {c1 c2 : Int}
    (h1 : DiffEq env x y c1) (h2 : DiffEq env y z c2) :
    DiffEq env x z (c1 + c2) := by
  unfold DiffEq at h1 h2 ⊢
  omega
/--
info: 'ZedVerify.LabeledUnionFindSound.diffEq_trans' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.diffEq_trans

/-- Inconsistent offset cycle unsatisfiability: any 3-cycle with `c1 + c2 + c3 ≠ 0` is UNSAT. -/
theorem diffEq_cycle_unsat (x y z : Nat) (c1 c2 c3 : Int) (hne : c1 + c2 + c3 ≠ 0) :
    ¬ ∃ env : ValEnv, DiffEq env x y c1 ∧ DiffEq env y z c2 ∧ DiffEq env z x c3 := by
  intro ⟨env, h1, h2, h3⟩
  have h12 := diffEq_trans env h1 h2
  have h123 := diffEq_trans env h12 h3
  unfold DiffEq at h123
  omega
/--
info: 'ZedVerify.LabeledUnionFindSound.diffEq_cycle_unsat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.diffEq_cycle_unsat

/-- Offset-labeled union-find forest (`val(v) = val(parent v) + offset v`), mirroring `LabeledUf`. -/
structure LufForest where
  parent : Nat → Nat
  offset : Nat → Int

/-- Semantic forest invariant: every edge `v → parent v` is sound under valuation `env`. -/
def ValidForest (env : ValEnv) (f : LufForest) : Prop :=
  ∀ v, env v = env (f.parent v) + f.offset v

/-- Unconstrained singleton forest (`parent v = v`, `offset v = 0`). -/
def LufForest.init : LufForest :=
  ⟨fun v => v, fun _ => 0⟩

theorem init_valid (env : ValEnv) : ValidForest env LufForest.init := by
  intro v
  simp [LufForest.init]
/--
info: 'ZedVerify.LabeledUnionFindSound.init_valid' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.init_valid

/-- Fuel-bounded root walk accumulating total offset `val(v) - val(root)` (Pass 1 of `find`). -/
def findRoot (f : LufForest) : Nat → Nat → Option (Nat × Int)
  | 0, v => if f.parent v = v then some (v, 0) else none
  | fuel + 1, v =>
      if f.parent v = v then some (v, 0)
      else
        match findRoot f fuel (f.parent v) with
        | none => none
        | some (r, off) => some (r, f.offset v + off)

/-- Soundness of `findRoot`: if `findRoot f fuel v = some (r, off)` on a valid forest,
    then `r` is a root and `env v = env r + off` (by induction via offset transitivity). -/
theorem findRoot_sound (f : LufForest) (env : ValEnv) (hv : ValidForest env f) :
    ∀ (fuel v r : Nat) (off : Int),
      findRoot f fuel v = some (r, off) →
      f.parent r = r ∧ env v = env r + off
  | 0, v, r, off, h => by
      unfold findRoot at h
      split at h
      · rename_i hroot
        injection h with hpair
        cases hpair
        exact ⟨hroot, by omega⟩
      · cases h
  | fuel + 1, v, r, off, h => by
      unfold findRoot at h
      split at h
      · rename_i hroot
        injection h with hpair
        cases hpair
        exact ⟨hroot, by omega⟩
      · cases hrec : findRoot f fuel (f.parent v) with
        | none =>
            rw [hrec] at h
            cases h
        | some ro =>
            rcases ro with ⟨r', off'⟩
            rw [hrec] at h
            injection h with hpair
            cases hpair
            have ih := findRoot_sound f env hv fuel (f.parent v) r off' hrec
            have hstep := hv v
            exact ⟨ih.1, by omega⟩
/--
info: 'ZedVerify.LabeledUnionFindSound.findRoot_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.findRoot_sound

/-- Same-class difference query soundness (`labeled_uf_diff`): if `x` and `y` share root `r`
    with offsets `ox` and `oy`, then `x - y = ox - oy`. -/
theorem findRoot_same_class_diff (f : LufForest) (env : ValEnv) (hv : ValidForest env f)
    {fx fy x y r : Nat} {ox oy : Int}
    (hx : findRoot f fx x = some (r, ox))
    (hy : findRoot f fy y = some (r, oy)) :
    DiffEq env x y (ox - oy) := by
  have h1 := (findRoot_sound f env hv fx x r ox hx).2
  have h2 := (findRoot_sound f env hv fy y r oy hy).2
  unfold DiffEq
  omega
/--
info: 'ZedVerify.LabeledUnionFindSound.findRoot_same_class_diff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.findRoot_same_class_diff

/-- Single-node link update setting `parent[u] := p` and `offset[u] := off`. -/
def setEdge (f : LufForest) (u p : Nat) (off : Int) : LufForest :=
  ⟨fun w => if w = u then p else f.parent w,
   fun w => if w = u then off else f.offset w⟩

/-- Setting one semantically sound edge preserves `ValidForest env`. -/
theorem setEdge_preserves_valid (f : LufForest) (env : ValEnv) (u p : Nat) (off : Int)
    (hv : ValidForest env f) (heq : env u = env p + off) :
    ValidForest env (setEdge f u p off) := by
  intro w
  unfold setEdge
  if hwu : w = u then
    simp only [hwu, ↓reduceIte]
    exact heq
  else
    simp only [hwu, ↓reduceIte]
    exact hv w
/--
info: 'ZedVerify.LabeledUnionFindSound.setEdge_preserves_valid' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.setEdge_preserves_valid

/-- Pass 2 iterative path compression mirroring `labeled_uf.zed::labeled_uf_find_root`:
    rewires every ancestor along `v → ... → r` directly to `r` with accumulated offset `rem`. -/
def compressPath (f : LufForest) : Nat → Nat → Nat → Int → LufForest
  | 0, _, _, _ => f
  | fuel + 1, node, r, rem =>
      if node = r then f
      else
        let nxt := f.parent node
        let edgeOff := f.offset node
        let f1 := setEdge f node r rem
        compressPath f1 fuel nxt r (rem - edgeOff)

/-- Path-compression soundness: `compressPath` preserves `ValidForest env` for every valuation
    satisfying `f`, regardless of chain length. -/
theorem compressPath_preserves_valid (env : ValEnv) :
    ∀ (fuel : Nat) (f : LufForest) (node r : Nat) (rem : Int),
      ValidForest env f →
      env node = env r + rem →
      ValidForest env (compressPath f fuel node r rem)
  | 0, _, _, _, _, hv, _ => hv
  | fuel + 1, f, node, r, rem, hv, hrem => by
      unfold compressPath
      if hnr : node = r then
        simp only [hnr, ↓reduceIte]
        exact hv
      else
        simp only [hnr, ↓reduceIte]
        have hf1 : ValidForest env (setEdge f node r rem) :=
          setEdge_preserves_valid f env node r rem hv hrem
        have hstep := hv node
        have hnxt : env (f.parent node) = env r + (rem - f.offset node) := by omega
        exact compressPath_preserves_valid env fuel (setEdge f node r rem)
          (f.parent node) r (rem - f.offset node) hf1 hnxt
/--
info: 'ZedVerify.LabeledUnionFindSound.compressPath_preserves_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.compressPath_preserves_valid

/-- Combined two-pass `find` + path compression preserves `ValidForest env`. -/
theorem find_and_compress_sound (f : LufForest) (env : ValEnv) (fuel v r : Nat) (off : Int)
    (hv : ValidForest env f) (hfind : findRoot f fuel v = some (r, off)) :
    ValidForest env (compressPath f fuel v r off) ∧ env v = env r + off := by
  have hs := findRoot_sound f env hv fuel v r off hfind
  exact ⟨compressPath_preserves_valid env fuel f v r off hv hs.2, hs.2⟩
/--
info: 'ZedVerify.LabeledUnionFindSound.find_and_compress_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.find_and_compress_sound

/-- Rank-oriented merge soundness (`rx` linked under `ry` with `delta = c + oy - ox`). -/
theorem union_link_preserves_valid (f : LufForest) (env : ValEnv)
    {fx fy x y rx ry : Nat} {ox oy c : Int}
    (hv : ValidForest env f)
    (hx : findRoot f fx x = some (rx, ox))
    (hy : findRoot f fy y = some (ry, oy))
    (hassert : DiffEq env x y c) :
    ValidForest env (setEdge f rx ry (c + oy - ox)) := by
  have h1 := (findRoot_sound f env hv fx x rx ox hx).2
  have h2 := (findRoot_sound f env hv fy y ry oy hy).2
  unfold DiffEq at hassert
  exact setEdge_preserves_valid f env rx ry (c + oy - ox) hv (by omega)
/--
info: 'ZedVerify.LabeledUnionFindSound.union_link_preserves_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.union_link_preserves_valid

/-- Swapped rank-oriented merge soundness (`ry` linked under `rx` with `-(c + oy - ox)`). -/
theorem union_link_swapped_preserves_valid (f : LufForest) (env : ValEnv)
    {fx fy x y rx ry : Nat} {ox oy c : Int}
    (hv : ValidForest env f)
    (hx : findRoot f fx x = some (rx, ox))
    (hy : findRoot f fy y = some (ry, oy))
    (hassert : DiffEq env x y c) :
    ValidForest env (setEdge f ry rx (-(c + oy - ox))) := by
  have h1 := (findRoot_sound f env hv fx x rx ox hx).2
  have h2 := (findRoot_sound f env hv fy y ry oy hy).2
  unfold DiffEq at hassert
  exact setEdge_preserves_valid f env ry rx (-(c + oy - ox)) hv (by omega)
/--
info: 'ZedVerify.LabeledUnionFindSound.union_link_swapped_preserves_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.union_link_swapped_preserves_valid

/-- Contradiction soundness (`#offsetMismatch`): if `x` and `y` share root `r` with `ox - oy ≠ c`,
    no valuation satisfies both `f` and `x - y = c`. -/
theorem union_offset_contradiction_unsat (f : LufForest)
    {fx fy x y r : Nat} {ox oy c : Int}
    (hx : findRoot f fx x = some (r, ox))
    (hy : findRoot f fy y = some (r, oy))
    (hne : ox - oy ≠ c) :
    ¬ ∃ env : ValEnv, ValidForest env f ∧ DiffEq env x y c := by
  intro ⟨env, hv, hassert⟩
  have hcur := findRoot_same_class_diff f env hv hx hy
  unfold DiffEq at hcur hassert
  omega
/--
info: 'ZedVerify.LabeledUnionFindSound.union_offset_contradiction_unsat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.union_offset_contradiction_unsat

/-- Root-bound shift and BCE soundness (`labeled_uf_bounds_of` & `labeled_uf_prove_in_bounds`). -/
theorem luf_bounds_shift_and_bce_sound (env : ValEnv) {idx len r : Nat} {lo hi off c : Int}
    (hbound : lo ≤ env r ∧ env r ≤ hi)
    (hidx : env idx = env r + off)
    (hnonneg : 0 ≤ lo + off)
    (hdiff : DiffEq env idx len c)
    (hlt : c < 0) :
    lo + off ≤ env idx ∧ env idx ≤ hi + off ∧ 0 ≤ env idx ∧ env idx < env len := by
  unfold DiffEq at hdiff
  omega
/--
info: 'ZedVerify.LabeledUnionFindSound.luf_bounds_shift_and_bce_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.luf_bounds_shift_and_bce_sound

/-- Executable witness: 3-node chain `0 = 1 + 3`, `1 = 2 + 5` finds `(2, 8)`, compresses `0`
    directly to `2` with offset `8`, and detects mismatch `8 ≠ 7`. -/
theorem luf_chain_compress_witness :
    let f0 := LufForest.init
    let f1 := setEdge f0 0 1 3
    let f2 := setEdge f1 1 2 5
    let fc := compressPath f2 3 0 2 8
    findRoot f2 3 0 = some (2, 8) ∧
    fc.parent 0 = 2 ∧
    fc.offset 0 = 8 ∧
    findRoot fc 1 0 = some (2, 8) ∧
    decide ((8 : Int) - 0 = 7) = false := by
  decide
/--
info: 'ZedVerify.LabeledUnionFindSound.luf_chain_compress_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LabeledUnionFindSound.luf_chain_compress_witness

end ZedVerify.LabeledUnionFindSound

/-!
## 4. Concrete Post-Link `@stack` SCC Bound Soundness
-/

namespace ZedVerify.PostLinkStackSccSound

/-- Concrete ABI-aligned stack frame bytes mirroring `stack_depth_cert.zed::aligned_frame_bytes`. -/
def alignedFrameBytes (frameDepth retAddr align : Nat) : Nat :=
  let raw := frameDepth + retAddr
  if raw = 0 then 0 else ((raw + align - 1) / align) * align

/-- ABI-aligned frame size always upper-bounds raw `frameDepth + retAddr`. -/
theorem alignedFrameBytes_ge_raw (frameDepth retAddr align : Nat) (ha : 0 < align) :
    frameDepth + retAddr ≤ alignedFrameBytes frameDepth retAddr align := by
  unfold alignedFrameBytes
  dsimp only
  split
  · next h0 => omega
  · next hne =>
      have hdiv := Nat.div_add_mod (frameDepth + retAddr + align - 1) align
      have hmod : (frameDepth + retAddr + align - 1) % align < align := Nat.mod_lt _ ha
      have hmul : ((frameDepth + retAddr + align - 1) / align) * align =
          align * ((frameDepth + retAddr + align - 1) / align) := Nat.mul_comm _ _
      omega
/--
info: 'ZedVerify.PostLinkStackSccSound.alignedFrameBytes_ge_raw' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PostLinkStackSccSound.alignedFrameBytes_ge_raw

/-- ABI-aligned frame size is always an exact multiple of `align`. -/
theorem alignedFrameBytes_dvd (frameDepth retAddr align : Nat) :
    align ∣ alignedFrameBytes frameDepth retAddr align := by
  unfold alignedFrameBytes
  dsimp only
  split
  · exact Nat.dvd_zero align
  · exact ⟨(frameDepth + retAddr + align - 1) / align, Nat.mul_comm _ _⟩
/--
info: 'ZedVerify.PostLinkStackSccSound.alignedFrameBytes_dvd' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PostLinkStackSccSound.alignedFrameBytes_dvd

/-- Concrete post-link call graph annotated with Tarjan SCC condensation & `TerminationCert` bounds. -/
structure SccStackGraph where
  frame : Nat → Nat
  edges : List (Nat × Nat)
  sccOf : Nat → Nat
  sccBound : Nat → Nat
  sccHeavyFrame : Nat → Nat
  sccExitMax : Nat → Nat
  dp : Nat → Nat

/-- Valid concrete runtime call stack starting at `u` and ending at active frame `w`. -/
inductive CallStack (g : SccStackGraph) : Nat → Nat → List Nat → Prop where
  | single (u : Nat) : CallStack g u u [u]
  | step {u v w : Nat} {rest : List Nat}
      (he : (u, v) ∈ g.edges)
      (hrest : CallStack g v w rest) :
      CallStack g u w (u :: rest)

/-- Total concrete stack bytes live on a runtime call stack. -/
def stackBytes (g : SccStackGraph) : List Nat → Nat
  | [] => 0
  | u :: rest => g.frame u + stackBytes g rest

/-- Counts how many live activations on `stk` belong to SCC `cid`. -/
def countInScc (sccOf : Nat → Nat) (cid : Nat) : List Nat → Nat
  | [] => 0
  | u :: rest => (if sccOf u = cid then 1 else 0) + countInScc sccOf cid rest

/-- Acyclic call-DAG DP validity: `dp u ≥ frame u` and `dp u ≥ frame u + dp v` on every edge. -/
def AcyclicDpValid (g : SccStackGraph) : Prop :=
  (∀ u, g.frame u ≤ g.dp u) ∧
  (∀ u v, (u, v) ∈ g.edges → g.frame u + g.dp v ≤ g.dp u)

/-- Acyclic call-DAG soundness: bottom-up DP upper-bounds every concrete runtime call stack. -/
theorem acyclic_dp_bounds_runtime_stack (g : SccStackGraph) (hdp : AcyclicDpValid g) :
    ∀ {u w : Nat} {stk : List Nat}, CallStack g u w stk → stackBytes g stk ≤ g.dp u := by
  intro u w stk hstk
  induction hstk with
  | single x =>
      simp [stackBytes]
      exact hdp.1 x
  | step he hrest ih =>
      simp only [stackBytes]
      have hedge := hdp.2 _ _ he
      omega
/--
info: 'ZedVerify.PostLinkStackSccSound.acyclic_dp_bounds_runtime_stack' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PostLinkStackSccSound.acyclic_dp_bounds_runtime_stack

/-- Tarjan reverse-topological SCC condensation invariant + `eval_cyclic_scc_bytes` DP equations
    mirroring `zed/tooling/zed_cert_verify/stack_depth_cert.zed`. -/
structure SccDpCertified (g : SccStackGraph) : Prop where
  topo : ∀ u v, (u, v) ∈ g.edges → g.sccOf v ≤ g.sccOf u
  heavy : ∀ u, g.frame u ≤ g.sccHeavyFrame (g.sccOf u)
  exitBound : ∀ u v, (u, v) ∈ g.edges → g.sccOf v < g.sccOf u →
    g.dp v ≤ g.sccExitMax (g.sccOf u)
  dpEq : ∀ u, g.sccBound (g.sccOf u) * g.sccHeavyFrame (g.sccOf u) +
    g.sccExitMax (g.sccOf u) ≤ g.dp u

/-- Every runtime stack respects the certified activation bound `g.sccBound cid` in every SCC. -/
def RespectsTermBounds (g : SccStackGraph) (stk : List Nat) : Prop :=
  ∀ cid, countInScc g.sccOf cid stk ≤ g.sccBound cid

theorem countInScc_nonneg_tail (sccOf : Nat → Nat) (cid u : Nat) (rest : List Nat) :
    countInScc sccOf cid rest ≤ countInScc sccOf cid (u :: rest) := by
  simp only [countInScc]
  split <;> omega
/--
info: 'ZedVerify.PostLinkStackSccSound.countInScc_nonneg_tail' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PostLinkStackSccSound.countInScc_nonneg_tail

theorem respectsTermBounds_tail (g : SccStackGraph) (u : Nat) (rest : List Nat)
    (h : RespectsTermBounds g (u :: rest)) : RespectsTermBounds g rest := by
  intro cid
  exact Nat.le_trans (countInScc_nonneg_tail g.sccOf cid u rest) (h cid)
/--
info: 'ZedVerify.PostLinkStackSccSound.respectsTermBounds_tail' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PostLinkStackSccSound.respectsTermBounds_tail

/-- Core SCC prefix decomposition lemma: for any runtime call stack starting at `u` in SCC `cid`,
    its total bytes are bounded by `countInScc cid stk * heavy(cid) + exitMax(cid)`. -/
theorem scc_prefix_bytes_bound (g : SccStackGraph) (hcert : SccDpCertified g) :
    ∀ {u w : Nat} {stk : List Nat},
      CallStack g u w stk →
      RespectsTermBounds g stk →
      stackBytes g stk ≤
        countInScc g.sccOf (g.sccOf u) stk * g.sccHeavyFrame (g.sccOf u) +
          g.sccExitMax (g.sccOf u) := by
  intro u w stk hstk
  induction hstk with
  | single x =>
      intro _
      have hf := hcert.heavy x
      simp [stackBytes, countInScc]
      omega
  | @step x y z rest he hrest ih =>
      intro htb
      have htb_rest := respectsTermBounds_tail g x rest htb
      have hsub := ih htb_rest
      have htopo := hcert.topo x y he
      have hfx := hcert.heavy x
      by_cases hsame : g.sccOf y = g.sccOf x
      · -- Intra-SCC call: stays inside the same SCC, increments `countInScc` by 1.
        simp only [stackBytes, countInScc, ↓reduceIte]
        rw [hsame] at hsub
        have hmul : (1 + countInScc g.sccOf (g.sccOf x) rest) * g.sccHeavyFrame (g.sccOf x) =
            g.sccHeavyFrame (g.sccOf x) +
              countInScc g.sccOf (g.sccOf x) rest * g.sccHeavyFrame (g.sccOf x) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · -- Inter-SCC exit call: `sccOf y < sccOf x`, so suffix `rest` is bounded by `dp y ≤ exitMax`.
        have hlt : g.sccOf y < g.sccOf x := Nat.lt_of_le_of_ne htopo hsame
        have hcnt_y : countInScc g.sccOf (g.sccOf y) rest ≤ g.sccBound (g.sccOf y) :=
          htb_rest (g.sccOf y)
        have hmul_y : countInScc g.sccOf (g.sccOf y) rest * g.sccHeavyFrame (g.sccOf y) ≤
            g.sccBound (g.sccOf y) * g.sccHeavyFrame (g.sccOf y) :=
          Nat.mul_le_mul_right _ hcnt_y
        have hdp_y : stackBytes g rest ≤ g.dp y :=
          Nat.le_trans hsub (Nat.le_trans (Nat.add_le_add_right hmul_y _) (hcert.dpEq y))
        have hexit : g.dp y ≤ g.sccExitMax (g.sccOf x) := hcert.exitBound x y he hlt
        simp only [stackBytes, countInScc, ↓reduceIte]
        have hge1 : 1 ≤ 1 + countInScc g.sccOf (g.sccOf x) rest := by omega
        have h1f : g.sccHeavyFrame (g.sccOf x) ≤
            (1 + countInScc g.sccOf (g.sccOf x) rest) * g.sccHeavyFrame (g.sccOf x) := by
          calc
            g.sccHeavyFrame (g.sccOf x) = 1 * g.sccHeavyFrame (g.sccOf x) := (Nat.one_mul _).symm
            _ ≤ (1 + countInScc g.sccOf (g.sccOf x) rest) * g.sccHeavyFrame (g.sccOf x) :=
              Nat.mul_le_mul_right _ hge1
        omega
/--
info: 'ZedVerify.PostLinkStackSccSound.scc_prefix_bytes_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PostLinkStackSccSound.scc_prefix_bytes_bound

/-- Master post-link `@stack` SCC soundness theorem: for EVERY condensed call-DAG with certified
    SCC DP and `TerminationCert` activation bounds, `g.dp u` upper-bounds every runtime stack depth! -/
theorem scc_dp_bounds_runtime_stack (g : SccStackGraph) (hcert : SccDpCertified g)
    {u w : Nat} {stk : List Nat}
    (hstk : CallStack g u w stk)
    (htb : RespectsTermBounds g stk) :
    stackBytes g stk ≤ g.dp u := by
  have hpref := scc_prefix_bytes_bound g hcert hstk htb
  have hcnt := htb (g.sccOf u)
  have hmul : countInScc g.sccOf (g.sccOf u) stk * g.sccHeavyFrame (g.sccOf u) ≤
      g.sccBound (g.sccOf u) * g.sccHeavyFrame (g.sccOf u) :=
    Nat.mul_le_mul_right _ hcnt
  exact Nat.le_trans hpref (Nat.le_trans (Nat.add_le_add_right hmul _) (hcert.dpEq u))
/--
info: 'ZedVerify.PostLinkStackSccSound.scc_dp_bounds_runtime_stack' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PostLinkStackSccSound.scc_dp_bounds_runtime_stack

/-- `@stack(bytes: N)` and global-budget corollary: if `g.dp u ≤ budget`, no runtime execution
    rooted at `u` can ever exceed `budget` concrete stack bytes. -/
theorem stack_budget_contract_sound (g : SccStackGraph) (hcert : SccDpCertified g)
    (u budget : Nat) (hbud : g.dp u ≤ budget)
    {w : Nat} {stk : List Nat}
    (hstk : CallStack g u w stk)
    (htb : RespectsTermBounds g stk) :
    stackBytes g stk ≤ budget :=
  Nat.le_trans (scc_dp_bounds_runtime_stack g hcert hstk htb) hbud
/--
info: 'ZedVerify.PostLinkStackSccSound.stack_budget_contract_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PostLinkStackSccSound.stack_budget_contract_sound

/-- Concrete witness: ABI alignment (`24 + 8 → 32`, `25 + 8 → 48`), cyclic SCC `k = 4`
    (`4 * 48 + 16 = 208`) accepted under `@stack(bytes: 208)` and rejected under `@stack(bytes: 192)`. -/
theorem post_link_stack_scc_witness :
    alignedFrameBytes 24 8 16 = 32 ∧
    alignedFrameBytes 25 8 16 = 48 ∧
    decide (4 * 48 + 16 ≤ 208) = true ∧
    decide (4 * 48 + 16 ≤ 192) = false := by
  decide
/--
info: 'ZedVerify.PostLinkStackSccSound.post_link_stack_scc_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.PostLinkStackSccSound.post_link_stack_scc_witness

end ZedVerify.PostLinkStackSccSound
