/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (#350):
  `v22` S16 Fail-Closed Dynamic-Call Arity Bounds (`n ≤ 3`) &
  Codex P0 B11 ARM64 Load-Bitcast Fusion Soundness

  Mirrors:
    - `zed/selfhost/stage1_driver/lower_builtins_rt.zed` (`emit_dyn_call_any`, audit S16)
    - `zed/backend/arm64_full/arm64_direct_regs_ext.zed` (`p1_no_mem_write_between`, `B11`)
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/V22S16FailClosedAndB11Arm64Sound.lean
-/

namespace ZedVerify.V22S16FailClosedAndB11Arm64Sound

/-! ## Part A: `S16` Fail-Closed Dynamic-Call Arity Bounds (`n ≤ 3`) -/

/-- Runtime dynamic-call trampolines in `rt_shim.c` (`s1_dyn_call0..3`). -/
inductive DynCallSym where
  | s1_dyn_call0
  | s1_dyn_call1
  | s1_dyn_call2
  | s1_dyn_call3
  deriving Repr, DecidableEq

def DynCallSym.arity : DynCallSym → Nat
  | .s1_dyn_call0 => 0
  | .s1_dyn_call1 => 1
  | .s1_dyn_call2 => 2
  | .s1_dyn_call3 => 3

/-- Lowering outcome: explicit `CompileErr` on fail-closed rejection. -/
inductive LowerOutcome (α : Type) where
  | ok (v : α)
  | compileErr (msg : String)
  deriving Repr, DecidableEq

/-- Exact fail-closed dynamic-call lowering mirroring `emit_dyn_call_any` (`lower_builtins_rt.zed`):
    rejects arity `> 3` with `compileErr` (NEVER silently truncates or drops args 4+!). -/
def emitDynCallAny (callee : Nat) (args : List Int) :
    LowerOutcome (DynCallSym × Nat × List Int) :=
  match args with
  | [] => .ok (.s1_dyn_call0, callee, [])
  | [a0] => .ok (.s1_dyn_call1, callee, [a0])
  | [a0, a1] => .ok (.s1_dyn_call2, callee, [a0, a1])
  | [a0, a1, a2] => .ok (.s1_dyn_call3, callee, [a0, a1, a2])
  | _ => .compileErr "emit_dyn_call_any: dynamic `#any` call exceeds arity limit of 3"

/-- Legacy buggy lowering that clamped `n ≥ 4` to `s1_dyn_call3` (silently dropping args 4+!). -/
def emitDynCallAnyBuggy (callee : Nat) (args : List Int) : DynCallSym × Nat × List Int :=
  match args with
  | [] => (.s1_dyn_call0, callee, [])
  | [a0] => (.s1_dyn_call1, callee, [a0])
  | [a0, a1] => (.s1_dyn_call2, callee, [a0, a1])
  | a0 :: a1 :: a2 :: _ => (.s1_dyn_call3, callee, [a0, a1, a2])

/-- Dynamic closure semantics: executes closure `fnSem` with its exact argument list. -/
def evalDynCall (fnSem : List Int → Int) (sym : DynCallSym) (emittedArgs : List Int) : Option Int :=
  if emittedArgs.length == sym.arity then some (fnSem emittedArgs) else none

/-- **S16 Fail-Closed Theorem**: Any call with `args.length > 3` ALWAYS returns `compileErr`
    (zero silent argument truncation!). -/
theorem s16_fail_closed_gt3 (callee : Nat) (args : List Int) (hgt : args.length > 3) :
    ∃ msg, emitDynCallAny callee args = .compileErr msg := by
  match args with
  | [] | [_] | [_, _] | [_, _, _] => simp at hgt
  | _ :: _ :: _ :: _ :: _ => exact ⟨_, rfl⟩

/-- **S16 Exact Arity & Semantics Preservation (`n ≤ 3`)**:
    Whenever `emitDynCallAny` accepts, `args.length ≤ 3`, the chosen runtime symbol matches
    `args.length` exactly, ZERO arguments are dropped (`emitted = args`), and runtime evaluation
    matches `fnSem args` verbatim! -/
theorem s16_exact_arity_and_eval_sound (fnSem : List Int → Int) (callee : Nat) (args : List Int)
    {sym : DynCallSym} {cOut : Nat} {emitted : List Int}
    (hok : emitDynCallAny callee args = .ok (sym, cOut, emitted)) :
    args.length ≤ 3 ∧
    sym.arity = args.length ∧
    cOut = callee ∧
    emitted = args ∧
    evalDynCall fnSem sym emitted = some (fnSem args) := by
  match args with
  | [] | [_] | [_, _] | [_, _, _] =>
      simp only [emitDynCallAny, LowerOutcome.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl, rfl⟩
      simp [DynCallSym.arity, evalDynCall]
  | _ :: _ :: _ :: _ :: _ => simp [emitDynCallAny] at hok

/-- **Mechanized S16 Counterexample**: On 4-arg closure `sum(a,b,c,d)` with `[1,2,3,100]`,
    legacy arity-clamping silently drops `100` (`6 ≠ 106`), while fail-closed `emitDynCallAny`
    rejects with `compileErr`! -/
theorem counterexample_s16_buggy_drops_arg4 :
    let sumFn : List Int → Int := fun xs => xs.foldl (· + ·) 0
    let args4 : List Int := [1, 2, 3, 100]
    let (bsym, _, bargs) := emitDynCallAnyBuggy 0 args4
    sumFn args4 = 106 ∧
    evalDynCall sumFn bsym bargs = some 6 ∧
    (6 : Int) ≠ 106 ∧
    emitDynCallAny 0 args4 =
      .compileErr "emit_dyn_call_any: dynamic `#any` call exceeds arity limit of 3" := by
  decide

/-! ## Part B: Codex P0 `B11` ARM64 Load-Bitcast Fusion Soundness -/

abbrev A64Reg := Fin 32
abbrev Word64 := BitVec 64

/-- Architectural ARM64 machine state (`X0..X31`, `D0..D31`, 64-bit word memory, trap, trace). -/
structure Arm64State where
  gpr : A64Reg → Word64
  fpr : A64Reg → Word64
  mem : Nat → Word64
  trapped : Bool
  trace : List Nat

def setGpr (s : Arm64State) (r : A64Reg) (w : Word64) : Arm64State :=
  { s with gpr := fun r' => if r' == r then w else s.gpr r' }

def setFpr (s : Arm64State) (d : A64Reg) (w : Word64) : Arm64State :=
  { s with fpr := fun d' => if d' == d then w else s.fpr d' }

def setMem (s : Arm64State) (addr : Nat) (w : Word64) : Arm64State :=
  { s with mem := fun a => if a == addr then w else s.mem a }

/-- Intervening instructions between `load_off(p, off)` and `bitcast_i2f` in the same block. -/
inductive MidInst where
  | addGpr (dst a b : A64Reg)
  | subGpr (dst a b : A64Reg)
  | constI64 (dst : A64Reg) (imm : Word64)
  | faddFpr (dst a b : A64Reg)
  | loadOff (dst base : A64Reg) (off : Nat)
  | storeOff (base valReg : A64Reg) (off : Nat)
  | callExt (tag : Nat) (targetAddr : Nat) (writeVal : Word64)
  | memBarrier (tag : Nat)
  | rcOp (tag : Nat) (targetAddr : Nat) (writeVal : Word64)
  | wipe (dst : A64Reg)
  | sdivTrap (dst a b : A64Reg)
  deriving Repr, DecidableEq

/-- Exact `B11` memory-safety guard mirroring `p1_no_mem_write_between`
    (`zed/backend/arm64_full/arm64_direct_regs_ext.zed`):
    rejects `storeOff`, calls (`callExt`), `memBarrier`, `rcOp`, `wipe`, and trapping `sdivTrap`! -/
def noMemWriteOrBarrier : MidInst → Bool
  | .addGpr _ _ _ | .subGpr _ _ _ | .constI64 _ _ | .faddFpr _ _ _ | .loadOff _ _ _ => true
  | .storeOff _ _ _ | .callExt _ _ _ | .memBarrier _ | .rcOp _ _ _
  | .wipe _ | .sdivTrap _ _ _ => false

def noMemWriteBetween (mid : List MidInst) : Bool :=
  mid.all noMemWriteOrBarrier

/-- Base register `p` is not overwritten by any instruction in `mid` (`p1_val_avail`). -/
def instWritesGpr (r : A64Reg) : MidInst → Bool
  | .addGpr dst _ _ | .subGpr dst _ _ | .constI64 dst _ | .loadOff dst _ _
  | .wipe dst | .sdivTrap dst _ _ => dst == r
  | _ => false

def basePreserved (p : A64Reg) (mid : List MidInst) : Bool :=
  mid.all (fun i => !instWritesGpr p i)

/-- Single-use dead temporary `rTmp` (`uses[u0] == 1`) is neither read nor written by `mid`. -/
def instReadsGpr (r : A64Reg) : MidInst → Bool
  | .addGpr _ a b | .subGpr _ a b | .sdivTrap _ a b => a == r || b == r
  | .loadOff _ base _ => base == r
  | .storeOff base valReg _ => base == r || valReg == r
  | _ => false

def tmpUnused (rTmp : A64Reg) (mid : List MidInst) : Bool :=
  mid.all (fun i => !instReadsGpr rTmp i && !instWritesGpr rTmp i)

/-- Single-instruction ARM64 operational semantics. -/
def execMidInst (s : Arm64State) (inst : MidInst) : Arm64State :=
  if s.trapped then s
  else
    match inst with
    | .addGpr dst a b => setGpr s dst (s.gpr a + s.gpr b)
    | .subGpr dst a b => setGpr s dst (s.gpr a - s.gpr b)
    | .constI64 dst imm => setGpr s dst imm
    | .faddFpr dst a b => setFpr s dst (s.fpr a + s.fpr b)
    | .loadOff dst base off => setGpr s dst (s.mem ((s.gpr base).toNat + off))
    | .storeOff base valReg off => setMem s ((s.gpr base).toNat + off) (s.gpr valReg)
    | .callExt tag addr w =>
        { setMem s addr w with trace := s.trace ++ [tag] }
    | .memBarrier tag => { s with trace := s.trace ++ [tag] }
    | .rcOp tag addr w =>
        { setMem s addr w with trace := s.trace ++ [tag] }
    | .wipe dst => setGpr s dst 0#64
    | .sdivTrap dst a b =>
        if s.gpr b == 0#64 then { s with trapped := true }
        else setGpr s dst (s.gpr a / s.gpr b)

def execMid (s : Arm64State) : List MidInst → Arm64State
  | [] => s
  | i :: is => execMid (execMidInst s i) is

/-- Original ARM64 sequence: `rTmp := load(p, off); execMid mid; dDst := bitcast_i2f(rTmp)`. -/
def execOrigLoadBitcast (p rTmp dDst : A64Reg) (off : Nat) (mid : List MidInst)
    (s : Arm64State) : Arm64State :=
  let s1 := if s.trapped then s else setGpr s rTmp (s.mem ((s.gpr p).toNat + off))
  let s2 := execMid s1 mid
  if s2.trapped then s2 else setFpr s2 dDst (s2.gpr rTmp)

/-- B11 fused/sunk ARM64 sequence: `execMid mid; LDR dDst, [p, #off]` (skips dead `load_off`). -/
def execFusedLdrF64 (p dDst : A64Reg) (off : Nat) (mid : List MidInst)
    (s : Arm64State) : Arm64State :=
  let s1 := execMid s mid
  if s1.trapped then s1 else setFpr s1 dDst (s1.mem ((s1.gpr p).toNat + off))

/-- Agreement on all architectural state except dead single-use `rTmp`. -/
def AgreeExceptTmp (rTmp : A64Reg) (s1 s2 : Arm64State) : Prop :=
  (∀ r, r ≠ rTmp → s1.gpr r = s2.gpr r) ∧
  s1.fpr = s2.fpr ∧
  s1.mem = s2.mem ∧
  s1.trapped = s2.trapped ∧
  s1.trace = s2.trace

theorem execMidInst_preserves_b11_inv (p rTmp : A64Reg) (inst : MidInst)
    (hnom : noMemWriteOrBarrier inst = true)
    (hbp : instWritesGpr p inst = false)
    (htr : instReadsGpr rTmp inst = false) (htw : instWritesGpr rTmp inst = false)
    {s1 s2 : Arm64State} (hag : AgreeExceptTmp rTmp s1 s2)
    (hsave : s1.gpr rTmp = s2.mem ((s2.gpr p).toNat + off)) :
    AgreeExceptTmp rTmp (execMidInst s1 inst) (execMidInst s2 inst) ∧
    (execMidInst s1 inst).gpr rTmp =
      (execMidInst s2 inst).mem (((execMidInst s2 inst).gpr p).toNat + off) := by
  rcases hag with ⟨hgpr, hfpr, hmem, htrap, htrc⟩
  unfold execMidInst
  rw [htrap]
  cases htrp : s2.trapped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases inst with
    | addGpr dst a b =>
        simp only [instWritesGpr, beq_eq_false_iff_ne] at hbp htw
        simp only [instReadsGpr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at htr
        have ha : s1.gpr a = s2.gpr a := hgpr a htr.1
        have hb : s1.gpr b = s2.gpr b := hgpr b htr.2
        refine ⟨⟨fun r hr => ?_, hfpr, hmem, htrap, htrc⟩, ?_⟩
        · simp only [setGpr]; by_cases hrd : r = dst
          · subst hrd; simp [ha, hb]
          · simp [beq_false_of_ne hrd, hgpr r hr]
        · simp only [setGpr, beq_false_of_ne (Ne.symm htw), beq_false_of_ne (Ne.symm hbp),
            Bool.false_eq_true, ↓reduceIte]; exact hsave
    | subGpr dst a b =>
        simp only [instWritesGpr, beq_eq_false_iff_ne] at hbp htw
        simp only [instReadsGpr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at htr
        have ha : s1.gpr a = s2.gpr a := hgpr a htr.1
        have hb : s1.gpr b = s2.gpr b := hgpr b htr.2
        refine ⟨⟨fun r hr => ?_, hfpr, hmem, htrap, htrc⟩, ?_⟩
        · simp only [setGpr]; by_cases hrd : r = dst
          · subst hrd; simp [ha, hb]
          · simp [beq_false_of_ne hrd, hgpr r hr]
        · simp only [setGpr, beq_false_of_ne (Ne.symm htw), beq_false_of_ne (Ne.symm hbp),
            Bool.false_eq_true, ↓reduceIte]; exact hsave
    | constI64 dst imm =>
        simp only [instWritesGpr, beq_eq_false_iff_ne] at hbp htw
        refine ⟨⟨fun r hr => ?_, hfpr, hmem, htrap, htrc⟩, ?_⟩
        · simp only [setGpr]; by_cases hrd : r = dst
          · subst hrd; simp
          · simp [beq_false_of_ne hrd, hgpr r hr]
        · simp only [setGpr, beq_false_of_ne (Ne.symm htw), beq_false_of_ne (Ne.symm hbp),
            Bool.false_eq_true, ↓reduceIte]; exact hsave
    | faddFpr dst a b =>
        refine ⟨⟨hgpr, by simp [setFpr, hfpr], hmem, htrap, htrc⟩, hsave⟩
    | loadOff dst base loff =>
        simp only [instWritesGpr, beq_eq_false_iff_ne] at hbp htw
        simp only [instReadsGpr, beq_eq_false_iff_ne] at htr
        have hbase : s1.gpr base = s2.gpr base := hgpr base htr
        refine ⟨⟨fun r hr => ?_, hfpr, hmem, htrap, htrc⟩, ?_⟩
        · simp only [setGpr]; by_cases hrd : r = dst
          · subst hrd; simp [hbase, hmem]
          · simp [beq_false_of_ne hrd, hgpr r hr]
        · simp only [setGpr, beq_false_of_ne (Ne.symm htw), beq_false_of_ne (Ne.symm hbp),
            Bool.false_eq_true, ↓reduceIte]; exact hsave
    | storeOff _ _ _ | callExt _ _ _ | memBarrier _ | rcOp _ _ _
    | wipe _ | sdivTrap _ _ _ => simp [noMemWriteOrBarrier] at hnom
  · simp only [↓reduceIte]
    exact ⟨⟨hgpr, hfpr, hmem, htrap, htrc⟩, hsave⟩

theorem execMid_preserves_b11_inv (p rTmp : A64Reg) (off : Nat) (mid : List MidInst)
    (hnom : noMemWriteBetween mid = true)
    (hbp : basePreserved p mid = true)
    (htu : tmpUnused rTmp mid = true) :
    ∀ s1 s2, AgreeExceptTmp rTmp s1 s2 →
      s1.gpr rTmp = s2.mem ((s2.gpr p).toNat + off) →
      AgreeExceptTmp rTmp (execMid s1 mid) (execMid s2 mid) ∧
      (execMid s1 mid).gpr rTmp =
        (execMid s2 mid).mem (((execMid s2 mid).gpr p).toNat + off) := by
  induction mid with
  | nil => intro s1 s2 hag hsave; exact ⟨hag, hsave⟩
  | cons inst rest ih =>
      intro s1 s2 hag hsave
      simp only [noMemWriteBetween, List.all_cons, Bool.and_eq_true] at hnom
      simp only [basePreserved, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hbp
      simp only [tmpUnused, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at htu
      have ⟨hag1, hsave1⟩ :=
        execMidInst_preserves_b11_inv p rTmp inst hnom.1 hbp.1 htu.1.1 htu.1.2 hag hsave
      exact ih hnom.2 hbp.2 htu.2 (execMidInst s1 inst) (execMidInst s2 inst) hag1 hsave1

/-- **B11 ARM64 Load-Bitcast Fusion Soundness Theorem**:
    When `noMemWriteBetween mid = true` (no aliasing store, external call, barrier, RC, wipe,
    or trapping div), `basePreserved p mid = true`, and dead single-use `rTmp` is unused by `mid`,
    sinking `load(p, off)` past `mid` into fused `LDR dDst, [p, #off]` preserves
    exact IEEE-754 `fpr`, memory, trace, trap status, and every live GPR! -/
theorem b11_load_bitcast_fusion_sound (p rTmp dDst : A64Reg) (off : Nat) (mid : List MidInst)
    (hnom : noMemWriteBetween mid = true) (hbp : basePreserved p mid = true)
    (htu : tmpUnused rTmp mid = true) (s : Arm64State) :
    AgreeExceptTmp rTmp (execOrigLoadBitcast p rTmp dDst off mid s)
                        (execFusedLdrF64 p dDst off mid s) := by
  unfold execOrigLoadBitcast execFusedLdrF64
  cases htrp : s.trapped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hag0 : AgreeExceptTmp rTmp (setGpr s rTmp (s.mem ((s.gpr p).toNat + off))) s := by
      refine ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩
      simp [setGpr, hr]
    have hsave0 : (setGpr s rTmp (s.mem ((s.gpr p).toNat + off))).gpr rTmp =
        s.mem ((s.gpr p).toNat + off) := by simp [setGpr]
    obtain ⟨⟨hgpr, hfpr, hmem, htrap, htrc⟩, hsave⟩ :=
      execMid_preserves_b11_inv p rTmp off mid hnom hbp htu _ s hag0 hsave0
    rw [htrap]
    cases (execMid s mid).trapped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hgpr, ?_, hmem, htrap, htrc⟩
      funext d
      simp only [setFpr, hfpr, hsave]
    · simp only [↓reduceIte]
      exact ⟨hgpr, hfpr, hmem, htrap, htrc⟩
  · simp only [↓reduceIte]
    have hst : ∀ m, (execMid s m).trapped = true ∧ execMid s m = s := by
      intro m; induction m with
      | nil => exact ⟨htrp, rfl⟩
      | cons i rs ih => simp [execMid, execMidInst, htrp, ih]
    have ⟨_, heq⟩ := hst mid
    rw [heq]
    simp only [htrp, ↓reduceIte]
    exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-- Exact IEEE-754 `f64` bit patterns for `1.0` and `2.0`. -/
def F64_ONE : Word64 := 0x3FF0000000000000#64
def F64_TWO : Word64 := 0x4000000000000000#64

def R_P    : A64Reg := ⟨0, by decide⟩
def R_VAL2 : A64Reg := ⟨1, by decide⟩
def R_TMP  : A64Reg := ⟨2, by decide⟩
def D_OUT  : A64Reg := ⟨0, by decide⟩

/-- **Mechanized Codex P0 `B11` Counterexample (Store Aliasing)**:
    `load(p, 16); store(p, 2.0, 16); bitcast_i2f` yields `1.0` (`0x3FF0000000000000`),
    whereas unsafely sinking `load(p, 16)` past `store(p, 2.0, 16)` yields `2.0`
    (`0x4000000000000000 ≠ 0x3FF0000000000000`), and `noMemWriteBetween` rejects it! -/
theorem counterexample_b11_sink_past_store_corrupts_f64 :
    let s0 : Arm64State := {
      gpr := fun r => if r == R_P then 100#64 else if r == R_VAL2 then F64_TWO else 0#64
      fpr := fun _ => 0#64
      mem := fun a => if a == 116 then F64_ONE else 0#64
      trapped := false
      trace := []
    }
    let mid : List MidInst := [.storeOff R_P R_VAL2 16]
    (execOrigLoadBitcast R_P R_TMP D_OUT 16 mid s0).fpr D_OUT = F64_ONE ∧
    (execFusedLdrF64 R_P D_OUT 16 mid s0).fpr D_OUT = F64_TWO ∧
    F64_TWO ≠ F64_ONE ∧
    noMemWriteBetween mid = false := by
  decide

/-- **Mechanized Codex P0 `B11` Counterexample (External Call / Barrier)**:
    Sinking `load(p, 16)` past an external call that writes `2.0` to `p + 16` likewise
    corrupts `1.0` into `2.0`, and `noMemWriteBetween` rejects both calls and barriers! -/
theorem counterexample_b11_sink_past_call_corrupts_f64 :
    let s0 : Arm64State := {
      gpr := fun r => if r == R_P then 100#64 else 0#64
      fpr := fun _ => 0#64
      mem := fun a => if a == 116 then F64_ONE else 0#64
      trapped := false
      trace := []
    }
    let mid : List MidInst := [.callExt 1 116 F64_TWO]
    (execOrigLoadBitcast R_P R_TMP D_OUT 16 mid s0).fpr D_OUT = F64_ONE ∧
    (execFusedLdrF64 R_P D_OUT 16 mid s0).fpr D_OUT = F64_TWO ∧
    noMemWriteBetween mid = false ∧
    noMemWriteBetween [.memBarrier 7] = false := by
  decide

/-- `@cryptosafe` disables B11 fusion verbatim (`arm64_match_p1_val`). -/
def allowB11Fusion (isCryptoSafe : Bool) (p rTmp : A64Reg) (mid : List MidInst) : Bool :=
  !isCryptoSafe && decide (p ≠ rTmp) && noMemWriteBetween mid &&
  basePreserved p mid && tmpUnused rTmp mid

theorem b11_cryptosafe_skipped (p rTmp : A64Reg) (mid : List MidInst) :
    allowB11Fusion true p rTmp mid = false := rfl

end ZedVerify.V22S16FailClosedAndB11Arm64Sound

#print axioms ZedVerify.V22S16FailClosedAndB11Arm64Sound.s16_fail_closed_gt3
#print axioms ZedVerify.V22S16FailClosedAndB11Arm64Sound.s16_exact_arity_and_eval_sound
#print axioms ZedVerify.V22S16FailClosedAndB11Arm64Sound.counterexample_s16_buggy_drops_arg4
#print axioms ZedVerify.V22S16FailClosedAndB11Arm64Sound.b11_load_bitcast_fusion_sound
#print axioms ZedVerify.V22S16FailClosedAndB11Arm64Sound.counterexample_b11_sink_past_store_corrupts_f64
#print axioms ZedVerify.V22S16FailClosedAndB11Arm64Sound.counterexample_b11_sink_past_call_corrupts_f64
#print axioms ZedVerify.V22S16FailClosedAndB11Arm64Sound.b11_cryptosafe_skipped
