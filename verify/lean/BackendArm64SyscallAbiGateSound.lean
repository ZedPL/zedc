/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/BackendArm64SyscallAbiGateSound.lean

  Formalizes compile-time target-capability gating of raw Linux AArch64 `svc #0`
  syscalls (`zed/backend/arm64_full/clock_syscall.zed` and `zed/backend/abi/spec.zed`):
    1. Target-indexed capability witness (`RawSvcCap : Arm64OsTarget -> Type`)
       proving raw `svc #0` lowering is statically uncallable on macOS and Windows
       (`RawSvcCap .macos -> False`, `RawSvcCap .windows -> False`).
    2. AAPCS64 register classification (`x0..x5` syscall args, `x8` syscall nr,
       `x9..x15` caller-saved staging pool, `x19..x28` callee-saved, `x18`/`x29`/`x30`
       platform/frame/link) with pairwise disjointness proofs.
    3. Pigeonhole sufficiency theorem proving the 7-register caller-saved pool
       `x9..x15` always supplies enough conflict-free staging registers for any
       valid syscall with `<= 6` arguments without touching `x18` or `x19..x28`.
    4. Concrete AArch64 operational machine (`execProg`) with fail-closed runtime
       traps on non-Linux targets, misaligned `sp`, or invalid syscall numbers.
    5. End-to-end soundness theorem (`lower_linux_syscall_sound`): fault-free
       execution, exact `x8` syscall number, exact `x0..x5` argument delivery
       (including cyclic permutations and mixed temp/arg sources), exact kernel
       return value in `x0`, and full AAPCS64 preservation of `x19..x28`, `x18`,
       `x29`, `x30`, and `sp`.
    6. Positive witnesses and 8 fail-closed negative-control theorems proving
       every target, alignment, syscall-number, arity, register, staging, and
       callee-saved precondition is mandatory.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/BackendArm64SyscallAbiGateSound.lean
-/

namespace ZedVerify.BackendArm64SyscallAbiGateSound

/-! ## Section 1: Cross-OS AArch64 Targets and Static Capability Gate -/

inductive Arm64OsTarget where
  | linux
  | macos
  | windows
  deriving DecidableEq, Repr

def supportsRawSvc : Arm64OsTarget → Bool
  | .linux   => true
  | .macos   => false
  | .windows => false

/-- Target-indexed compile-time capability witness permitting raw `svc #0` lowering. -/
inductive RawSvcCap : Arm64OsTarget → Type where
  | linuxCap : RawSvcCap .linux

theorem macos_raw_svc_uncallable : RawSvcCap .macos → False :=
  fun c => nomatch c

theorem windows_raw_svc_uncallable : RawSvcCap .windows → False :=
  fun c => nomatch c

theorem raw_svc_cap_only_linux {t : Arm64OsTarget} (c : RawSvcCap t) : t = .linux := by
  cases c; rfl

theorem raw_svc_cap_iff_supports (t : Arm64OsTarget) :
    Nonempty (RawSvcCap t) ↔ supportsRawSvc t = true := by
  cases t with
  | linux => exact ⟨fun _ => rfl, fun _ => ⟨RawSvcCap.linuxCap⟩⟩
  | macos => exact ⟨(fun ⟨c⟩ => nomatch c), (fun h => by cases h)⟩
  | windows => exact ⟨(fun ⟨c⟩ => nomatch c), (fun h => by cases h)⟩

/-- Cross-OS dispatch extracting a Linux raw-syscall capability witness when legal. -/
def asLinuxRawSvcCap : (t : Arm64OsTarget) → Option (RawSvcCap t)
  | .linux   => some RawSvcCap.linuxCap
  | .macos   => none
  | .windows => none

theorem asLinuxRawSvcCap_none_of_non_linux {t : Arm64OsTarget} (h : t ≠ .linux) :
    asLinuxRawSvcCap t = none := by
  cases t with
  | linux => exact absurd rfl h
  | macos => rfl
  | windows => rfl

/-! ## Section 2: AAPCS64 Register Classes and Linux Syscall Table -/

def isGpr (r : Nat) : Bool := decide (r ≤ 30)
def isSyscallArgReg (r : Nat) : Bool := decide (r < 6)
def isSyscallNrReg (r : Nat) : Bool := decide (r = 8)
def isTempReg (r : Nat) : Bool := decide (9 ≤ r ∧ r ≤ 15)
def isCalleeSaved (r : Nat) : Bool := decide (19 ≤ r ∧ r ≤ 28)
def isPlatformOrFrame (r : Nat) : Bool := decide (r = 18 ∨ r = 29 ∨ r = 30)

def tempPool : List Nat := [9, 10, 11, 12, 13, 14, 15]

theorem tempPool_mem_iff (r : Nat) : r ∈ tempPool ↔ isTempReg r = true := by
  simp only [tempPool, isTempReg, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor <;> intro h <;> omega

theorem calleeSaved_disjoint_arg_nr_temp {r : Nat} (h : isCalleeSaved r = true) :
    isSyscallArgReg r = false ∧ isSyscallNrReg r = false ∧ isTempReg r = false := by
  simp only [isCalleeSaved, isSyscallArgReg, isSyscallNrReg, isTempReg,
    decide_eq_true_eq, decide_eq_false_iff_not] at *
  exact ⟨by omega, by omega, by omega⟩

theorem platformOrFrame_disjoint_arg_nr_temp {r : Nat} (h : isPlatformOrFrame r = true) :
    isSyscallArgReg r = false ∧ isSyscallNrReg r = false ∧ isTempReg r = false := by
  simp only [isPlatformOrFrame, isSyscallArgReg, isSyscallNrReg, isTempReg,
    decide_eq_true_eq, decide_eq_false_iff_not] at *
  exact ⟨by omega, by omega, by omega⟩

/-- Valid Linux AArch64 (`asm-generic/unistd.h`) syscall numbers matching `A64_LINUX_SYS`. -/
def validLinuxSyscalls : List Nat := [56, 57, 63, 64, 93, 94, 113, 172, 214, 222]

def isValidLinuxSyscall (nr : Nat) : Bool := validLinuxSyscalls.contains nr

theorem validLinuxSyscall_le_imm16 {nr : Nat} (h : isValidLinuxSyscall nr = true) :
    nr ≤ 65535 := by
  simp only [isValidLinuxSyscall, validLinuxSyscalls, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-! ## Section 3: Pigeonhole Sufficiency of the `x9..x15` Staging Pool -/

def freeTemps (srcs : List Nat) : List Nat :=
  tempPool.filter (fun r => !(srcs.contains r))

def countLow (srcs : List Nat) : Nat := (srcs.filter isSyscallArgReg).length
def countTemp (srcs : List Nat) : Nat := (srcs.filter isTempReg).length

private theorem filter_disjoint_sum (p q : Nat → Bool) (xs : List Nat)
    (hdisj : ∀ r, p r = true → q r = false) :
    (xs.filter p).length + (xs.filter q).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hp : p x with
    | false =>
      cases hq : q x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    | true =>
      rw [hdisj x hp]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

theorem countLow_add_countTemp_le (srcs : List Nat) :
    countLow srcs + countTemp srcs ≤ srcs.length := by
  apply filter_disjoint_sum isSyscallArgReg isTempReg srcs
  intro r h
  simp only [isSyscallArgReg, isTempReg, decide_eq_true_eq, decide_eq_false_iff_not] at *
  omega

private theorem filter_contains_mono (a : Nat) (ps xs : List Nat) :
    (xs.filter (fun r => ps.contains r)).length ≤
    (xs.filter (fun r => (a :: ps).contains r)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases h1 : ps.contains x with
    | true =>
      have h2 : (a :: ps).contains x = true :=
        List.contains_iff_mem.mpr (List.mem_cons_of_mem a (List.contains_iff_mem.mp h1))
      rw [h2]; simp only [↓reduceIte, List.length_cons]; omega
    | false =>
      cases (a :: ps).contains x <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem filter_contains_strict (a : Nat) (ps xs : List Nat)
    (ha_not : a ∉ ps) (ha_in : a ∈ xs) :
    (xs.filter (fun r => ps.contains r)).length + 1 ≤
    (xs.filter (fun r => (a :: ps).contains r)).length := by
  induction xs with
  | nil => cases ha_in
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      have h1 : ps.contains x = false :=
        Bool.eq_false_iff.mpr (fun ht => ha_not (List.contains_iff_mem.mp ht))
      have h2 : (x :: ps).contains x = true :=
        List.contains_iff_mem.mpr (List.mem_cons_self ..)
      rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hmono := filter_contains_mono x ps xs; omega
    · have ha_xs : a ∈ xs := by
        cases ha_in with | head => exact absurd rfl hxa | tail _ hm => exact hm
      have hih := ih ha_xs
      have heq : (a :: ps).contains x = ps.contains x := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, List.mem_cons]
        exact ⟨fun h => h.resolve_left hxa, Or.inr⟩
      rw [heq]
      cases ps.contains x <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem filter_not_contains_len_ge (pool srcs : List Nat) (hnd : pool.Nodup) :
    pool.length ≤ (pool.filter (fun r => !(srcs.contains r))).length +
      (srcs.filter (fun r => pool.contains r)).length := by
  induction pool generalizing srcs with
  | nil => simp
  | cons a ps ih =>
    have hnd_ps : ps.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not_ps : a ∉ ps := (List.nodup_cons.mp hnd).1
    simp only [List.length_cons, List.filter_cons]
    by_cases hmem : a ∈ srcs
    · have hc : srcs.contains a = true := List.contains_iff_mem.mpr hmem
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsub := filter_contains_strict a ps srcs ha_not_ps hmem
      have hih := ih srcs hnd_ps; omega
    · have hc : srcs.contains a = false :=
        Bool.eq_false_iff.mpr (fun ht => hmem (List.contains_iff_mem.mp ht))
      simp only [hc, Bool.not_false, ↓reduceIte, List.length_cons]
      have hle := filter_contains_mono a ps srcs
      have hih := ih srcs hnd_ps; omega

theorem tempPool_nodup : tempPool.Nodup := by decide

theorem freeTemps_sufficient {srcs : List Nat} (hlen : srcs.length ≤ 6) :
    countLow srcs ≤ (freeTemps srcs).length := by
  have h1 := countLow_add_countTemp_le srcs
  have h2 := filter_not_contains_len_ge tempPool srcs tempPool_nodup
  have hpool : tempPool.length = 7 := rfl
  have hfilt : srcs.filter (fun r => tempPool.contains r) = srcs.filter isTempReg := by
    congr 1; funext r
    exact Bool.eq_iff_iff.mpr ((List.contains_iff_mem).trans (tempPool_mem_iff r))
  rw [hpool, hfilt] at h2
  change countLow srcs ≤ (tempPool.filter (fun r => !(srcs.contains r))).length
  unfold countTemp at h1; omega

theorem freeTemps_nodup (srcs : List Nat) : (freeTemps srcs).Nodup :=
  List.Pairwise.filter _ tempPool_nodup

theorem freeTemps_mem_temp {srcs : List Nat} {r : Nat} (h : r ∈ freeTemps srcs) :
    isTempReg r = true ∧ r ∉ srcs := by
  simp only [freeTemps, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff] at h
  exact ⟨(tempPool_mem_iff r).mp h.1, fun hm => h.2 (List.contains_iff_mem.mpr hm)⟩

/-! ## Section 4: AArch64 Operational Machine Model -/

inductive A64Inst where
  | movReg (dst src : Nat)
  | movzImm (dst : Nat) (imm : Nat)
  | svc0
  deriving DecidableEq, Repr

structure KernelModel where
  handle : Nat → (Fin 6 → Int) → Int

structure A64State where
  target : Arm64OsTarget
  regs   : Nat → Int
  sp     : Nat
  fault  : Bool
  svcLog : List (Nat × (Fin 6 → Int))

def setReg (regs : Nat → Int) (r : Nat) (v : Int) : Nat → Int :=
  fun x => if x = r then v else regs x

theorem setReg_self (regs : Nat → Int) (r : Nat) (v : Int) : setReg regs r v r = v := by
  simp [setReg]

theorem setReg_other (regs : Nat → Int) {r x : Nat} (h : x ≠ r) (v : Int) :
    setReg regs r v x = regs x := by simp [setReg, h]

def stepInst (km : KernelModel) (st : A64State) (inst : A64Inst) : A64State :=
  if st.fault then st
  else match inst with
  | .movReg dst src =>
    if isGpr dst && isGpr src then { st with regs := setReg st.regs dst (st.regs src) }
    else { st with fault := true }
  | .movzImm dst imm =>
    if isGpr dst && decide (imm ≤ 65535) then { st with regs := setReg st.regs dst (Int.ofNat imm) }
    else { st with fault := true }
  | .svc0 =>
    let nrInt := st.regs 8
    if supportsRawSvc st.target && decide (st.sp % 16 = 0) &&
       decide (0 ≤ nrInt) && isValidLinuxSyscall nrInt.toNat then
      let nr := nrInt.toNat
      let args : Fin 6 → Int := fun i => st.regs i.val
      { st with regs := setReg st.regs 0 (km.handle nr args)
                svcLog := st.svcLog ++ [(nr, args)] }
    else
      { st with fault := true }

def execProg (km : KernelModel) (st : A64State) : List A64Inst → A64State
  | [] => st
  | i :: is => execProg km (stepInst km st i) is

theorem execProg_append (km : KernelModel) (st : A64State) (p1 p2 : List A64Inst) :
    execProg km st (p1 ++ p2) = execProg km (execProg km st p1) p2 := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i is ih => exact ih (stepInst km st i)

/-! ## Section 5: Statically Gated Linux AArch64 Syscall Lowering -/

structure SyscallReq where
  sysNr      : Nat
  argSrcRegs : List Nat
  spOffset   : Nat
  deriving DecidableEq, Repr

inductive LowerErr where
  | unsupportedTarget
  | misalignedStack
  | badSyscallNr
  | badSyscallArgCount
  | badReg
  deriving DecidableEq, Repr

/-- Two-phase conflict-free argument move planner:
    Phase 1 stages any `s < 6` into a fresh `x9..x15` temp;
    Phase 2 moves every argument (from its staged temp or direct `s >= 6`) into `x0..x(k-1)`. -/
def buildStagePlan : Nat → List Nat → List Nat → List (Nat × Nat) × List (Nat × Nat)
  | _, [], _ => ([], [])
  | i, s :: rest, avail =>
    if isSyscallArgReg s then
      match avail with
      | t :: avail' =>
        let (p1, p2) := buildStagePlan (i + 1) rest avail'
        ((t, s) :: p1, (i, t) :: p2)
      | [] => ([], [])
    else
      let (p1, p2) := buildStagePlan (i + 1) rest avail
      (p1, (i, s) :: p2)

def emitMoves (pairs : List (Nat × Nat)) : List A64Inst :=
  pairs.map (fun p => A64Inst.movReg p.1 p.2)

/-- Compile-time capability-gated Linux AArch64 raw `svc #0` syscall lowering.
    Uncallable on macOS or Windows because `RawSvcCap .macos` and `RawSvcCap .windows` are empty. -/
def lowerGatedSyscall {t : Arm64OsTarget} (_cap : RawSvcCap t) (req : SyscallReq) :
    Except LowerErr (List A64Inst) :=
  if req.spOffset % 16 ≠ 0 then .error .misalignedStack
  else if !isValidLinuxSyscall req.sysNr then .error .badSyscallNr
  else if req.argSrcRegs.length > 6 then .error .badSyscallArgCount
  else if !(req.argSrcRegs.all isGpr) then .error .badReg
  else
    let (p1, p2) := buildStagePlan 0 req.argSrcRegs (freeTemps req.argSrcRegs)
    .ok (emitMoves p1 ++ emitMoves p2 ++ [.movzImm 8 req.sysNr, .svc0])

/-- Cross-OS dispatch wrapper failing closed with `.unsupportedTarget` on macOS and Windows. -/
def lowerSyscallForTarget (t : Arm64OsTarget) (req : SyscallReq) :
    Except LowerErr (List A64Inst) :=
  match asLinuxRawSvcCap t with
  | some cap => lowerGatedSyscall cap req
  | none => .error .unsupportedTarget

theorem dispatch_non_linux_rejects {t : Arm64OsTarget} (h : t ≠ .linux) (req : SyscallReq) :
    lowerSyscallForTarget t req = .error .unsupportedTarget := by
  unfold lowerSyscallForTarget; rw [asLinuxRawSvcCap_none_of_non_linux h]

/-! ## Section 6: Phase-1 & Phase-2 Move Simulation Proofs -/

private theorem execMoves_preserve (km : KernelModel) (st : A64State) (pairs : List (Nat × Nat))
    (hf : st.fault = false)
    (hgpr : ∀ p ∈ pairs, isGpr p.1 = true ∧ isGpr p.2 = true) :
    let st' := execProg km st (emitMoves pairs)
    st'.target = st.target ∧ st'.sp = st.sp ∧ st'.fault = false ∧ st'.svcLog = st.svcLog ∧
    (∀ r, (∀ p ∈ pairs, p.1 ≠ r) → st'.regs r = st.regs r) := by
  induction pairs generalizing st with
  | nil => exact ⟨rfl, rfl, hf, rfl, fun _ _ => rfl⟩
  | cons p ps ih =>
    have hp := hgpr p (List.mem_cons_self ..)
    have hstep : stepInst km st (.movReg p.1 p.2) =
        { st with regs := setReg st.regs p.1 (st.regs p.2) } := by
      simp [stepInst, hf, hp.1, hp.2]
    have hcons : execProg km st (emitMoves (p :: ps)) =
        execProg km (stepInst km st (.movReg p.1 p.2)) (emitMoves ps) := rfl
    have hih := ih (stepInst km st (.movReg p.1 p.2)) (by rw [hstep]; exact hf)
      (fun q hq => hgpr q (List.mem_cons_of_mem p hq))
    dsimp only at hih ⊢
    rw [hcons]; rw [hstep] at hih ⊢
    refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, ?_⟩
    intro r hr
    rw [hih.2.2.2.2 r (fun q hq => hr q (List.mem_cons_of_mem p hq))]
    exact setReg_other st.regs (Ne.symm (hr p (List.mem_cons_self ..))) _

private theorem execMoves_read_disjoint_write (km : KernelModel) (st : A64State)
    (pairs : List (Nat × Nat))
    (hf : st.fault = false)
    (hgpr : ∀ p ∈ pairs, isGpr p.1 = true ∧ isGpr p.2 = true)
    (hnd : (pairs.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2) :
    ∀ p ∈ pairs, (execProg km st (emitMoves pairs)).regs p.1 = st.regs p.2 := by
  induction pairs generalizing st with
  | nil => intro _ h; cases h
  | cons a ps ih =>
    have ha := hgpr a (List.mem_cons_self ..)
    have hstep : stepInst km st (.movReg a.1 a.2) =
        { st with regs := setReg st.regs a.1 (st.regs a.2) } := by
      simp [stepInst, hf, ha.1, ha.2]
    have hcons : execProg km st (emitMoves (a :: ps)) =
        execProg km (stepInst km st (.movReg a.1 a.2)) (emitMoves ps) := rfl
    have hnd_cons := List.nodup_cons.mp hnd
    intro p hp
    rw [hcons]
    cases hp with
    | head =>
      have hpres := execMoves_preserve km (stepInst km st (.movReg a.1 a.2)) ps
        (by rw [hstep]; exact hf) (fun q hq => hgpr q (List.mem_cons_of_mem a hq))
      have hnotw : ∀ q ∈ ps, q.1 ≠ a.1 := fun q hq heq =>
        hnd_cons.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) hq)
      rw [hpres.2.2.2.2 a.1 hnotw, hstep]; exact setReg_self st.regs a.1 (st.regs a.2)
    | tail _ hmem =>
      have hih := ih (stepInst km st (.movReg a.1 a.2)) (by rw [hstep]; exact hf)
        (fun q hq => hgpr q (List.mem_cons_of_mem a hq)) hnd_cons.2
        (fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
        p hmem
      rw [hih, hstep]
      exact setReg_other st.regs
        (Ne.symm (hdisj a (List.mem_cons_self ..) p (List.mem_cons_of_mem a hmem))) _

private theorem buildStagePlan_invariants (i : Nat) (srcs avail : List Nat)
    (hlen : countLow srcs ≤ avail.length)
    (hnd : avail.Nodup)
    (htemp : ∀ r ∈ avail, isTempReg r = true)
    (hdisj_avail : ∀ r ∈ avail, r ∉ srcs)
    (hgpr : ∀ s ∈ srcs, isGpr s = true)
    (hib : i + srcs.length ≤ 6) :
    let (p1, p2) := buildStagePlan i srcs avail
    (∀ p ∈ p1, p.1 ∈ avail ∧ p.2 ∈ srcs ∧ isGpr p.1 = true ∧ isGpr p.2 = true) ∧
    (p1.map Prod.fst).Nodup ∧
    (∀ p ∈ p2, i ≤ p.1 ∧ p.1 < i + srcs.length ∧ isGpr p.1 = true ∧ isGpr p.2 = true ∧
      ¬(p.2 < 6)) ∧
    (p2.map Prod.fst).Nodup ∧
    (∀ j (hj : j < srcs.length),
      let s := srcs[j]
      (∃ t ∈ avail, (t, s) ∈ p1 ∧ (i + j, t) ∈ p2) ∨
      (¬(s < 6) ∧ (i + j, s) ∈ p2)) := by
  induction srcs generalizing i avail with
  | nil =>
    exact ⟨(fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h),
      List.nodup_nil, (fun _ hj => nomatch hj)⟩
  | cons s rest ih =>
    have hs_gpr : isGpr s = true := hgpr s (List.mem_cons_self ..)
    have hrest_gpr : ∀ x ∈ rest, isGpr x = true := fun x hx => hgpr x (List.mem_cons_of_mem s hx)
    have hlen_cons : (s :: rest).length = rest.length + 1 := List.length_cons
    have hib' : (i + 1) + rest.length ≤ 6 := by omega
    have hi_gpr : isGpr i = true := by simp only [isGpr, decide_eq_true_eq]; omega
    cases hlow : isSyscallArgReg s with
    | true =>
      have hcl : countLow (s :: rest) = countLow rest + 1 := by simp [countLow, hlow]
      cases avail with
      | nil => simp [hcl] at hlen
      | cons t avail' =>
        have hlen_a : (t :: avail').length = avail'.length + 1 := List.length_cons
        have hnd_a := List.nodup_cons.mp hnd
        have ht_temp : isTempReg t = true := htemp t (List.mem_cons_self ..)
        have ht_gpr : isGpr t = true := by
          simp only [isTempReg, isGpr, decide_eq_true_eq] at *; omega
        have ht_ge6 : ¬(t < 6) := by
          simp only [isTempReg, decide_eq_true_eq] at ht_temp; omega
        have hih := ih (i + 1) avail' (by omega) hnd_a.2
          (fun r hr => htemp r (List.mem_cons_of_mem t hr))
          (fun r hr hm => hdisj_avail r (List.mem_cons_of_mem t hr) (List.mem_cons_of_mem s hm))
          hrest_gpr hib'
        simp only [buildStagePlan, hlow, ↓reduceIte]
        rcases hih with ⟨hp1_mem, hp1_nd, hp2_mem, hp2_nd, hmap⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro p hp; cases hp with
          | head => exact ⟨List.mem_cons_self .., List.mem_cons_self .., ht_gpr, hs_gpr⟩
          | tail _ hm =>
            have h := hp1_mem p hm
            exact ⟨List.mem_cons_of_mem t h.1, List.mem_cons_of_mem s h.2.1, h.2.2.1, h.2.2.2⟩
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, hp1_nd⟩
          rcases List.mem_map.mp hm with ⟨q, hq, hqt⟩
          exact hnd_a.1 (hqt ▸ (hp1_mem q hq).1)
        · intro p hp; cases hp with
          | head => exact ⟨Nat.le_refl i, by omega, hi_gpr, ht_gpr, ht_ge6⟩
          | tail _ hm =>
            have h := hp2_mem p hm
            exact ⟨by omega, by omega, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, hp2_nd⟩
          rcases List.mem_map.mp hm with ⟨q, hq, hqi⟩
          have := (hp2_mem q hq).1; omega
        · intro j hj; cases j with
          | zero => left; exact ⟨t, List.mem_cons_self .., List.mem_cons_self .., List.mem_cons_self ..⟩
          | succ j' =>
            have hj' : j' < rest.length := by omega
            have hidx : i + (j' + 1) = (i + 1) + j' := by omega
            rw [hidx]
            cases hmap j' hj' with
            | inl hl =>
              rcases hl with ⟨t', ht', hm1, hm2⟩
              left; exact ⟨t', List.mem_cons_of_mem t ht',
                List.mem_cons_of_mem _ hm1, List.mem_cons_of_mem _ hm2⟩
            | inr hr => right; exact ⟨hr.1, List.mem_cons_of_mem _ hr.2⟩
    | false =>
      have hcl : countLow (s :: rest) = countLow rest := by simp [countLow, hlow]
      have hs_ge6 : ¬(s < 6) := by
        simp only [isSyscallArgReg, decide_eq_false_iff_not] at hlow; exact hlow
      have hih := ih (i + 1) avail (by omega) hnd htemp
        (fun r hr hm => hdisj_avail r hr (List.mem_cons_of_mem s hm))
        hrest_gpr hib'
      simp only [buildStagePlan, hlow, Bool.false_eq_true, ↓reduceIte]
      rcases hih with ⟨hp1_mem, hp1_nd, hp2_mem, hp2_nd, hmap⟩
      refine ⟨?_, hp1_nd, ?_, ?_, ?_⟩
      · intro p hp
        have h := hp1_mem p hp
        exact ⟨h.1, List.mem_cons_of_mem s h.2.1, h.2.2.1, h.2.2.2⟩
      · intro p hp; cases hp with
        | head => exact ⟨Nat.le_refl i, by omega, hi_gpr, hs_gpr, hs_ge6⟩
        | tail _ hm =>
          have h := hp2_mem p hm
          exact ⟨by omega, by omega, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hp2_nd⟩
        rcases List.mem_map.mp hm with ⟨q, hq, hqi⟩
        have := (hp2_mem q hq).1; omega
      · intro j hj; cases j with
        | zero => right; exact ⟨hs_ge6, List.mem_cons_self ..⟩
        | succ j' =>
          have hj' : j' < rest.length := by omega
          have hidx : i + (j' + 1) = (i + 1) + j' := by omega
          rw [hidx]
          cases hmap j' hj' with
          | inl hl =>
            rcases hl with ⟨t', ht', hm1, hm2⟩
            left; exact ⟨t', ht', hm1, List.mem_cons_of_mem _ hm2⟩
          | inr hr => right; exact ⟨hr.1, List.mem_cons_of_mem _ hr.2⟩

/-! ## Section 7: End-to-End Linux AArch64 Syscall ABI Soundness Theorem -/

/-- Expected 6-tuple of `x0..x5` arguments seen by the Linux kernel at `svc #0`. -/
def expectedSyscallArgs (st : A64State) (srcs : List Nat) : Fin 6 → Int :=
  fun i => if h : i.val < srcs.length then st.regs (srcs[i.val]) else st.regs i.val

theorem lower_linux_syscall_sound
    {t : Arm64OsTarget} (cap : RawSvcCap t)
    (km : KernelModel) (st : A64State) (req : SyscallReq) (code : List A64Inst)
    (htarget : st.target = t)
    (hfault : st.fault = false)
    (hsp : st.sp % 16 = 0)
    (hlower : lowerGatedSyscall cap req = .ok code) :
    let st' := execProg km st code
    let args := expectedSyscallArgs st req.argSrcRegs
    st.target = .linux ∧
    st'.fault = false ∧
    st'.regs 8 = Int.ofNat req.sysNr ∧
    st'.regs 0 = km.handle req.sysNr args ∧
    (∀ j (hj : j < req.argSrcRegs.length), 1 ≤ j →
      st'.regs j = st.regs (req.argSrcRegs[j])) ∧
    (∀ r, isCalleeSaved r = true → st'.regs r = st.regs r) ∧
    (∀ r, isPlatformOrFrame r = true → st'.regs r = st.regs r) ∧
    st'.sp = st.sp ∧
    st'.svcLog = st.svcLog ++ [(req.sysNr, args)] := by
  have ht_linux : t = .linux := raw_svc_cap_only_linux cap
  subst ht_linux
  unfold lowerGatedSyscall at hlower
  split at hlower
  · cases hlower
  · split at hlower
    · cases hlower
    · split at hlower
      · cases hlower
      · split at hlower
        · cases hlower
        · rename_i hsp_off hvalid_neg hlen_neg hgpr_neg
          have hvalid : isValidLinuxSyscall req.sysNr = true := by
            cases h : isValidLinuxSyscall req.sysNr with
            | true => rfl | false => simp [h] at hvalid_neg
          have hlen : req.argSrcRegs.length ≤ 6 := by omega
          have hgpr_all : ∀ s ∈ req.argSrcRegs, isGpr s = true := by
            have hall : req.argSrcRegs.all isGpr = true := by
              cases h : req.argSrcRegs.all isGpr with
              | true => rfl | false => simp [h] at hgpr_neg
            exact List.all_eq_true.mp hall
          injection hlower with hcode; subst hcode
          let avail := freeTemps req.argSrcRegs
          let plan := buildStagePlan 0 req.argSrcRegs avail
          let p1 := plan.1
          let p2 := plan.2
          have hinv := buildStagePlan_invariants 0 req.argSrcRegs avail
            (freeTemps_sufficient hlen) (freeTemps_nodup req.argSrcRegs)
            (fun r hr => (freeTemps_mem_temp hr).1) (fun r hr => (freeTemps_mem_temp hr).2)
            hgpr_all (by omega)
          rcases hinv with ⟨hp1_mem, hp1_nd, hp2_mem, hp2_nd, hmap⟩
          let st1 := execProg km st (emitMoves p1)
          let st2 := execProg km st1 (emitMoves p2)
          have hpres1 := execMoves_preserve km st p1 hfault
            (fun p hp => ⟨(hp1_mem p hp).2.2.1, (hp1_mem p hp).2.2.2⟩)
          rcases hpres1 with ⟨ht1, hsp1, hf1, hlog1, hreg1⟩
          have hdisj1 : ∀ p ∈ p1, ∀ q ∈ p1, p.1 ≠ q.2 := fun p hp q hq heq =>
            (freeTemps_mem_temp (hp1_mem p hp).1).2 (heq ▸ (hp1_mem q hq).2.1)
          have hread1 := execMoves_read_disjoint_write km st p1 hfault
            (fun p hp => ⟨(hp1_mem p hp).2.2.1, (hp1_mem p hp).2.2.2⟩) hp1_nd hdisj1
          have hpres2 := execMoves_preserve km st1 p2 hf1
            (fun p hp => ⟨(hp2_mem p hp).2.2.1, (hp2_mem p hp).2.2.2.1⟩)
          rcases hpres2 with ⟨ht2, hsp2, hf2, hlog2, hreg2⟩
          have hdisj2 : ∀ p ∈ p2, ∀ q ∈ p2, p.1 ≠ q.2 := by
            intro p hp q hq heq
            have hp_lt : p.1 < 6 := by have := (hp2_mem p hp).2.1; omega
            exact (hp2_mem q hq).2.2.2.2 (heq ▸ hp_lt)
          have hread2 := execMoves_read_disjoint_write km st1 p2 hf1
            (fun p hp => ⟨(hp2_mem p hp).2.2.1, (hp2_mem p hp).2.2.2.1⟩) hp2_nd hdisj2
          have hst2_args : ∀ (i : Fin 6), st2.regs i.val = expectedSyscallArgs st req.argSrcRegs i := by
            intro i; unfold expectedSyscallArgs
            by_cases hi : i.val < req.argSrcRegs.length
            · simp only [hi, ↓reduceDIte]
              have hm := hmap i.val hi; simp only [Nat.zero_add] at hm
              cases hm with
              | inl hl =>
                rcases hl with ⟨t', _, hm1, hm2⟩
                rw [hread2 (i.val, t') hm2, hread1 (t', req.argSrcRegs[i.val]) hm1]
              | inr hr =>
                rw [hread2 (i.val, req.argSrcRegs[i.val]) hr.2]
                exact hreg1 _ (fun p hp heq =>
                  (freeTemps_mem_temp (hp1_mem p hp).1).2 (heq ▸ List.getElem_mem hi))
            · simp only [hi, ↓reduceDIte]
              have hnot2 : ∀ p ∈ p2, p.1 ≠ i.val := fun p hp heq => by
                have := (hp2_mem p hp).2.1; omega
              have hnot1 : ∀ p ∈ p1, p.1 ≠ i.val := fun p hp heq => by
                have htmp := (freeTemps_mem_temp (hp1_mem p hp).1).1
                simp only [isTempReg, decide_eq_true_eq] at htmp; omega
              rw [hreg2 i.val hnot2, hreg1 i.val hnot1]
          have hst2_outside : ∀ r, ¬(r < 6) → isTempReg r = false → st2.regs r = st.regs r := by
            intro r hr6 hrt
            have hnot2 : ∀ p ∈ p2, p.1 ≠ r := fun p hp heq => by
              have := (hp2_mem p hp).2.1; omega
            have hnot1 : ∀ p ∈ p1, p.1 ≠ r := fun p hp heq => by
              have htmp := (freeTemps_mem_temp (hp1_mem p hp).1).1
              rw [heq, hrt] at htmp; cases htmp
            rw [hreg2 r hnot2, hreg1 r hnot1]
          have hf2' : st2.fault = false := hf2
          have ht2' : st2.target = .linux := ht2.trans (ht1.trans htarget)
          have hsp2' : st2.sp = st.sp := hsp2.trans hsp1
          have hlog2' : st2.svcLog = st.svcLog := hlog2.trans hlog1
          have himm : req.sysNr ≤ 65535 := validLinuxSyscall_le_imm16 hvalid
          have hmov8 : stepInst km st2 (.movzImm 8 req.sysNr) =
              { st2 with regs := setReg st2.regs 8 (Int.ofNat req.sysNr) } := by
            simp [stepInst, hf2', isGpr, himm]
          let st3 := stepInst km st2 (.movzImm 8 req.sysNr)
          have hst3_eq : st3 = { st2 with regs := setReg st2.regs 8 (Int.ofNat req.sysNr) } := hmov8
          have hst3_nr : st3.regs 8 = Int.ofNat req.sysNr := by
            rw [hst3_eq]; exact setReg_self st2.regs 8 (Int.ofNat req.sysNr)
          have hst3_args : (fun i : Fin 6 => st3.regs i.val) = expectedSyscallArgs st req.argSrcRegs := by
            funext i; rw [hst3_eq]; dsimp only
            rw [setReg_other st2.regs (by omega : i.val ≠ 8)]
            exact hst2_args i
          have hsvc : stepInst km st3 .svc0 =
              { st3 with
                regs := setReg st3.regs 0 (km.handle req.sysNr (expectedSyscallArgs st req.argSrcRegs))
                svcLog := st3.svcLog ++ [(req.sysNr, expectedSyscallArgs st req.argSrcRegs)] } := by
            have hf3 : st3.fault = false := by rw [hst3_eq]; exact hf2'
            have ht3 : st3.target = .linux := by rw [hst3_eq]; exact ht2'
            have hsp3 : st3.sp % 16 = 0 := by rw [hst3_eq]; dsimp only; rw [hsp2']; exact hsp
            have hnonneg : (0 : Int) ≤ Int.ofNat req.sysNr := Int.natCast_nonneg req.sysNr
            have htonat : (Int.ofNat req.sysNr).toNat = req.sysNr := rfl
            unfold stepInst
            simp only [hf3, Bool.false_eq_true, ↓reduceIte, ht3, supportsRawSvc, hsp3,
              hst3_nr, hnonneg, htonat, hvalid, decide_true, Bool.and_self]
            rw [hst3_args]
          have hexec : execProg km st (emitMoves p1 ++ emitMoves p2 ++ [.movzImm 8 req.sysNr, .svc0]) =
              stepInst km st3 .svc0 := by
            rw [execProg_append, execProg_append]; rfl
          dsimp only
          change st.target = .linux ∧ _
          rw [hexec, hsvc]
          refine ⟨htarget, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only; rw [hst3_eq]; exact hf2'
          · dsimp only; rw [setReg_other st3.regs (by decide : (8 : Nat) ≠ 0), hst3_nr]
          · dsimp only; exact setReg_self st3.regs 0 _
          · intro j hj hj1; dsimp only
            rw [setReg_other st3.regs (by omega : j ≠ 0), hst3_eq]; dsimp only
            rw [setReg_other st2.regs (by omega : j ≠ 8)]
            have h := hst2_args ⟨j, by omega⟩
            simpa [expectedSyscallArgs, hj] using h
          · intro r hr; dsimp only
            have hdisj := calleeSaved_disjoint_arg_nr_temp hr
            simp only [isCalleeSaved, decide_eq_true_eq] at hr
            rw [setReg_other st3.regs (by omega : r ≠ 0), hst3_eq]; dsimp only
            rw [setReg_other st2.regs (by omega : r ≠ 8)]
            exact hst2_outside r (by omega) hdisj.2.2
          · intro r hr; dsimp only
            have hdisj := platformOrFrame_disjoint_arg_nr_temp hr
            simp only [isPlatformOrFrame, decide_eq_true_eq] at hr
            rw [setReg_other st3.regs (by omega : r ≠ 0), hst3_eq]; dsimp only
            rw [setReg_other st2.regs (by omega : r ≠ 8)]
            exact hst2_outside r (by omega) hdisj.2.2
          · dsimp only; rw [hst3_eq]; exact hsp2'
          · dsimp only; rw [hst3_eq]; dsimp only; rw [hlog2']

/-! ## Section 8: Positive Witnesses and Fail-Closed Negative Controls -/

private def sampleKernel : KernelModel :=
  ⟨fun nr args => Int.ofNat nr * 1000 + args ⟨0, by decide⟩ * 10 + args ⟨1, by decide⟩⟩

private def sampleState (t : Arm64OsTarget) (spVal : Nat) : A64State :=
  { target := t, regs := fun r => Int.ofNat (r * 100 + 7), sp := spVal, fault := false, svcLog := [] }

/-- Positive Witness 1: Linux `write` (`64`) with cyclic swap `[1, 0, 2]` delivers swapped args
    and preserves `x19..x28` and `sp`. -/
theorem witness_pos1_linux_cyclic_swap :
    let req : SyscallReq := ⟨64, [1, 0, 2], 16⟩
    match lowerGatedSyscall RawSvcCap.linuxCap req with
    | .ok code =>
      let st' := execProg sampleKernel (sampleState .linux 4096) code
      st'.fault = false ∧ st'.regs 8 = 64 ∧ st'.regs 0 = 64000 + 107 * 10 + 7 ∧
      st'.regs 1 = 7 ∧ st'.regs 2 = 207 ∧ st'.regs 19 = 1907 ∧ st'.regs 28 = 2807 ∧ st'.sp = 4096
    | .error _ => False := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Positive Witness 2: Linux `mmap` (`222`) with 6 args mixing `x0..x5` cycle and `x9..x12`
    temporaries succeeds with zero clobbering and full callee-saved preservation. -/
theorem witness_pos2_linux_6arg_mixed_temps :
    let req : SyscallReq := ⟨222, [1, 0, 9, 10, 11, 12], 32⟩
    match lowerGatedSyscall RawSvcCap.linuxCap req with
    | .ok code =>
      let st' := execProg sampleKernel (sampleState .linux 8192) code
      st'.fault = false ∧ st'.regs 8 = 222 ∧ st'.regs 1 = 7 ∧
      st'.regs 2 = 907 ∧ st'.regs 5 = 1207 ∧ st'.regs 19 = 1907 ∧ st'.regs 28 = 2807
    | .error _ => False := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative Control 1: macOS target is rejected by cross-OS dispatch and traps on raw `svc #0`. -/
theorem control_neg1_macos_rejected_and_traps :
    lowerSyscallForTarget .macos ⟨64, [0, 1, 2], 16⟩ = .error .unsupportedTarget ∧
    (execProg sampleKernel (sampleState .macos 4096) [.movzImm 8 64, .svc0]).fault = true :=
  ⟨rfl, rfl⟩

/-- Negative Control 2: Windows target is rejected by cross-OS dispatch and traps on raw `svc #0`. -/
theorem control_neg2_windows_rejected_and_traps :
    lowerSyscallForTarget .windows ⟨64, [0, 1, 2], 16⟩ = .error .unsupportedTarget ∧
    (execProg sampleKernel (sampleState .windows 4096) [.movzImm 8 64, .svc0]).fault = true :=
  ⟨rfl, rfl⟩

/-- Negative Control 3: Misaligned stack (`spOffset = 8`) is rejected and traps at `svc #0`. -/
theorem control_neg3_misaligned_stack_rejected_and_traps :
    lowerGatedSyscall RawSvcCap.linuxCap ⟨64, [0, 1, 2], 8⟩ = .error .misalignedStack ∧
    (execProg sampleKernel (sampleState .linux 4088) [.movzImm 8 64, .svc0]).fault = true :=
  ⟨rfl, rfl⟩

/-- Negative Control 4: Unknown Linux syscall number (`999`) is rejected and traps at `svc #0`. -/
theorem control_neg4_bad_syscall_nr_rejected_and_traps :
    lowerGatedSyscall RawSvcCap.linuxCap ⟨999, [0], 16⟩ = .error .badSyscallNr ∧
    (execProg sampleKernel (sampleState .linux 4096) [.movzImm 8 999, .svc0]).fault = true :=
  ⟨rfl, rfl⟩

/-- Negative Control 5: More than 6 syscall arguments (`7`) is rejected fail-closed. -/
theorem control_neg5_too_many_args_rejected :
    lowerGatedSyscall RawSvcCap.linuxCap ⟨64, [0, 1, 2, 3, 4, 5, 6], 16⟩ =
      .error .badSyscallArgCount := rfl

/-- Negative Control 6: Invalid source register (`31` = `xzr`/`sp`) is rejected fail-closed. -/
theorem control_neg6_invalid_reg_rejected :
    lowerGatedSyscall RawSvcCap.linuxCap ⟨64, [31], 16⟩ = .error .badReg := rfl

/-- Negative Control 7: Unstaged naive moves on cyclic `[1, 0]` clobber `x0` and deliver `(x1, x1)`. -/
theorem control_neg7_naive_moves_clobber_cycle :
    let st := sampleState .linux 4096
    let stNaive := execProg sampleKernel st [.movReg 0 1, .movReg 1 0]
    stNaive.regs 0 = 107 ∧ stNaive.regs 1 = 107 ∧ stNaive.regs 1 ≠ st.regs 0 := by decide

/-- Negative Control 8: Using callee-saved `x19` as a scratch register violates AAPCS64 preservation. -/
theorem control_neg8_callee_saved_scratch_clobbers_x19 :
    let st := sampleState .linux 4096
    let stBad := execProg sampleKernel st [.movReg 19 0, .movReg 0 1, .movReg 1 19]
    stBad.regs 19 = 7 ∧ stBad.regs 19 ≠ st.regs 19 := by decide

end ZedVerify.BackendArm64SyscallAbiGateSound
