/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (`w34_lean_thread_one_side_effect_sound`):
  Audit #21 F-01 — Soundness & Completeness of `thread_one` Continuation-Block (`jb`)
  Bypass in `zed/selfhost/stage1_driver/ir_opt_licm_arr.zed`

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ThreadOneSideEffectSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `opaque`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Low-ZIR Instruction Model, Purity Flags (`{phi, const, cmp, br_if}`) & SSA WF
      - `Instr` covering pure (`phi`, `constI64`, `cmp`, `brIf`) and side-effecting
        (`rcDrop` / `s1_rc_drop`, `stdoutWrite` / `s1_stdout_write`, `store`, `call`) ops
      - `Instr.isPure`, `Instr.hasSideEffect`, `Instr.defVReg?`, `allPure`, `noExtUses`
      - `SsaWf` (unique SSA definitions inside `jb`, predecessor-defined `phi` sources)

    Part 2 — Operational Semantics (`ExecState`, `Observable`, `execOrig`, `execBypass`)
      - Exact observable I/O trace (`List IoEvent`), heap RC live-object count (`rcLive`),
        heap memory (`mem`), and continuation return value (`retVal`)
      - Structural lemmas: `execInstrs_append`, `execInstrs_rcLive_eq`,
        `execInstrs_ioTrace_len`, `execInstrs_pure_preserves_state`,
        `execInstrs_env_outside_defs`, and value-bound invariant for `store` necessity

    Part 3 — Exact `tag == 0` Branch Resolution (`thread_one` Guard)
      - `z0_implies_tag_zero`: `const_i64 0` and `and(0, x)` / `and(x, 0)` evaluate to `0`
      - `tag_zero_selects_ob`: `cmp(p0, nz)` with `p0 = 0`, `nz ≠ 0` under `CC[#e]` or
        `CC[#ne]` (either operand order) deterministically selects `ob` over `el`
      - `full_cfg_bypass_when_tag_zero`: 4-block CFG `b → jb → ob → ab` vs. bypassed `b → ab`

    Part 4 — Main IFF Soundness & Completeness Theorem
      - `thread_one_bypass_sound` (sufficiency): `allPure jb ∧ noExtUses jb extUses` implies
        exact preservation of `(ioTrace, rcLive, retVal)` for all states and continuations
      - `thread_one_bypass_necessary` (necessity): preservation for all valid states and
        continuations implies `allPure jb ∧ noExtUses jb extUses`
      - `thread_one_bypass_equiv_iff`: exact `↔` characterization
      - `thread_one_guarded_sound`: adding the F-01 guard `allPure jb && noExtUses jb extUses`
        makes `thread_one` unconditionally sound

    Part 5 — Constructive Counterexample Theorems (Audit #21 F-01)
      - `counterexample_single_rc_drop_violates_rc`: bypassing `jb` with a single
        `s1_rc_drop` leaks 1 live heap object (`rcLive`: `0` vs `1`)
      - `counterexample_single_stdout_write_violates_trace`: bypassing `jb` with a single
        `s1_stdout_write` drops observable stdout output (`[.stdoutWrite 42]` vs `[]`)
      - `counterexample_rc_drop_or_stdout_violates_equiv`: combined F-01 counterexample
      - `counterexample_single_store_violates_ret`, `counterexample_single_call_violates_trace`,
        `counterexample_pure_with_ext_use_violates_ret`

    Part 6 — Executable Kernel-Checked Witnesses (`decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ThreadOneSideEffectSound.lean
-/

namespace ZedVerify.ThreadOneSideEffectSound

/-! ============================================================================
    Part 1: Low-ZIR Instruction Model, Purity Flags & SSA Well-Formedness
    ============================================================================ -/

/-- Virtual register (SSA instruction index in `IrFunc.ops`). -/
abbrev VReg := Nat

/-- Basic block index in `IrFunc`. -/
abbrev BlockId := Nat

/-- Heap memory address for `store_i64` / `store_f64`. -/
abbrev Addr := Nat

/-- 64-bit integer word value. -/
-- 64-bit integer word value modeled as `Int`.
abbrev Val := Int

/-- Comparison condition codes matched by `thread_one` (`CC[#e]`, `CC[#ne]`). -/
inductive CmpCond where
  | eq  -- CC[#e]
  | ne  -- CC[#ne]
  deriving DecidableEq, Repr

/-- Observable external I/O events emitted during block execution. -/
inductive IoEvent where
  | stdoutWrite (val : Val)
  | extCall     (fnId : Nat) (arg : Val)
  deriving DecidableEq, Repr

/-- Low-ZIR instructions appearing in continuation block `jb` of `thread_one`.
    Pure instructions are `{phi, constI64, cmp, brIf}`.
    Side-effecting instructions are `{rcDrop, stdoutWrite, store, call}`. -/
inductive Instr where
  | phi         (dst src : VReg)
  | constI64    (dst : VReg) (imm : Val)
  | cmp         (dst : VReg) (cc : CmpCond) (lhs rhs : VReg)
  | brIf        (cond : VReg) (trueBlk falseBlk : BlockId)
  | rcDrop      (obj : VReg)
  | stdoutWrite (val : VReg)
  | store       (addr : Addr) (val : VReg)
  | call        (dst : VReg) (fnId : Nat) (arg : VReg)
  deriving DecidableEq, Repr

/-- Exact purity predicate for `thread_one`: `true` iff `ins ∈ {phi, const, cmp, br_if}`. -/
def Instr.isPure : Instr → Bool
  | .phi _ _        => true
  | .constI64 _ _   => true
  | .cmp _ _ _ _    => true
  | .brIf _ _ _     => true
  | .rcDrop _       => false
  | .stdoutWrite _  => false
  | .store _ _      => false
  | .call _ _ _     => false

/-- Side-effect flag: negation of `isPure`. -/
def Instr.hasSideEffect (ins : Instr) : Bool := !ins.isPure

theorem instr_hasSideEffect_iff (ins : Instr) :
    ins.hasSideEffect = true ↔ ins.isPure = false := by
  cases ins <;> simp [Instr.hasSideEffect, Instr.isPure]

/-- SSA virtual register defined by an instruction, if any. -/
def Instr.defVReg? : Instr → Option VReg
  | .phi dst _       => some dst
  | .constI64 dst _  => some dst
  | .cmp dst _ _ _   => some dst
  | .brIf _ _ _      => none
  | .rcDrop _        => none
  | .stdoutWrite _   => none
  | .store _ _       => none
  | .call dst _ _    => some dst

/-- Boolean check that every instruction in `jb` is pure (`{phi, const, cmp, br_if}`). -/
def allPureB (jb : List Instr) : Bool :=
  jb.all Instr.isPure

/-- Propositional purity predicate for continuation block `jb`. -/
def AllPure (jb : List Instr) : Prop :=
  ∀ ins ∈ jb, ins.isPure = true

theorem allPureB_eq_true_iff (jb : List Instr) :
    allPureB jb = true ↔ AllPure jb := by
  unfold allPureB AllPure
  induction jb with
  | nil => simp
  | cons x xs ih =>
    simp [List.all_cons, ih]

/-- List of all SSA virtual registers defined in `jb`. -/
def definedVRegs : List Instr → List VReg
  | [] => []
  | ins :: rest =>
    match ins.defVReg? with
    | some d => d :: definedVRegs rest
    | none   => definedVRegs rest

theorem mem_definedVRegs_iff (jb : List Instr) (r : VReg) :
    r ∈ definedVRegs jb ↔ ∃ ins ∈ jb, ins.defVReg? = some r := by
  induction jb with
  | nil => simp [definedVRegs]
  | cons ins rest ih =>
    cases h : ins.defVReg? with
    | none =>
      simp [definedVRegs, h, ih]
    | some d =>
      simp only [definedVRegs, h, List.mem_cons, ih]
      constructor
      · intro hmem
        cases hmem with
        | inl heq => exact ⟨ins, Or.inl rfl, by rw [h, heq]⟩
        | inr hex =>
          rcases hex with ⟨ins', hmem', hdef'⟩
          exact ⟨ins', Or.inr hmem', hdef'⟩
      · intro hex
        rcases hex with ⟨ins', hmem', hdef'⟩
        cases hmem' with
        | inl heq =>
          subst heq
          rw [h] at hdef'
          left
          exact (Option.some.inj hdef').symm
        | inr hmem'' =>
          right
          exact ⟨ins', hmem'', hdef'⟩

theorem definedVRegs_append (xs ys : List Instr) :
    definedVRegs (xs ++ ys) = definedVRegs xs ++ definedVRegs ys := by
  induction xs with
  | nil => rfl
  | cons ins rest ih =>
    cases h : ins.defVReg? <;> simp [definedVRegs, h, ih]

/-- Decidable boolean membership test for virtual register lists. -/
def memVReg (r : VReg) : List VReg → Bool
  | [] => false
  | x :: xs => (r == x) || memVReg r xs

theorem memVReg_eq_false_iff (r : VReg) (xs : List VReg) :
    memVReg r xs = false ↔ r ∉ xs := by
  induction xs with
  | nil => simp [memVReg]
  | cons x rest ih =>
    simp only [memVReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, not_or, ih]

/-- Boolean check that no instruction in `jb` defines a register in `extUses`. -/
def noExtUsesB (jb : List Instr) (extUses : List VReg) : Bool :=
  jb.all fun ins =>
    match ins.defVReg? with
    | some d => !(memVReg d extUses)
    | none   => true

/-- Propositional zero-external-uses predicate for `jb` against `extUses`. -/
def NoExtUses (jb : List Instr) (extUses : List VReg) : Prop :=
  ∀ ins ∈ jb, ∀ d, ins.defVReg? = some d → d ∉ extUses

theorem noExtUsesB_eq_true_iff (jb : List Instr) (extUses : List VReg) :
    noExtUsesB jb extUses = true ↔ NoExtUses jb extUses := by
  unfold noExtUsesB NoExtUses
  induction jb with
  | nil => simp
  | cons ins rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, ih, List.mem_cons]
    cases h : ins.defVReg? with
    | none =>
      simp only [true_and]
      constructor
      · intro hrest ins' hmem d hdef
        cases hmem with
        | inl heq => subst heq; rw [h] at hdef; cases hdef
        | inr hm => exact hrest ins' hm d hdef
      · intro hall ins' hm d hdef
        exact hall ins' (Or.inr hm) d hdef
    | some d0 =>
      simp only [Bool.not_eq_true', memVReg_eq_false_iff]
      constructor
      · intro ⟨hnot, hrest⟩ ins' hmem d hdef
        cases hmem with
        | inl heq =>
          subst heq
          rw [h] at hdef
          have hd : d0 = d := Option.some.inj hdef
          rw [← hd]
          exact hnot
        | inr hm => exact hrest ins' hm d hdef
      · intro hall
        refine ⟨hall ins (Or.inl rfl) d0 h, ?_⟩
        intro ins' hm d hdef
        exact hall ins' (Or.inr hm) d hdef

theorem noExtUses_iff_disjoint_defs (jb : List Instr) (extUses : List VReg) :
    NoExtUses jb extUses ↔ ∀ r, r ∈ extUses → r ∉ definedVRegs jb := by
  constructor
  · intro hno r hr hdef
    rw [mem_definedVRegs_iff] at hdef
    rcases hdef with ⟨ins, hmem, hdef⟩
    exact hno ins hmem r hdef hr
  · intro hdisj ins hmem d hdef hd
    exact hdisj d hd ((mem_definedVRegs_iff jb d).mpr ⟨ins, hmem, hdef⟩)

/-- Pairwise distinctness of elements in a list (zero-import `NoDup`). -/
inductive NoDup {α : Type} : List α → Prop where
  | nil  : NoDup []
  | cons : ∀ {x : α} {xs : List α}, x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem noDup_append_left {α : Type} {xs ys : List α} (h : NoDup (xs ++ ys)) : NoDup xs := by
  induction xs with
  | nil => exact .nil
  | cons x rest ih =>
    cases h with
    | cons hnot hrest =>
      refine .cons ?_ (ih hrest)
      intro hmem
      exact hnot (List.mem_append_left ys hmem)

theorem noDup_append_right {α : Type} {xs ys : List α} (h : NoDup (xs ++ ys)) : NoDup ys := by
  induction xs with
  | nil => exact h
  | cons x rest ih =>
    cases h with
    | cons _ hrest => exact ih hrest

theorem noDup_append_disjoint {α : Type} {xs ys : List α} (h : NoDup (xs ++ ys)) :
    ∀ x, x ∈ xs → x ∉ ys := by
  induction xs with
  | nil => intro _ hmem; cases hmem
  | cons a rest ih =>
    cases h with
    | cons hnot hrest =>
      intro x hmem hy
      cases hmem with
      | head => exact hnot (List.mem_append_right rest hy)
      | tail _ hm => exact ih hrest x hm hy

/-- SSA well-formedness of continuation block `jb`:
    1. Every SSA definition in `jb` is unique (`NoDup (definedVRegs jb)`).
    2. Every `phi dst src` binds a block parameter `dst` from a predecessor-defined
       source `src` (`dst ≠ src` and `src ∉ definedVRegs jb`). -/
structure SsaWf (jb : List Instr) : Prop where
  unique_defs : NoDup (definedVRegs jb)
  phi_src_pred :
    ∀ dst src, Instr.phi dst src ∈ jb → dst ≠ src ∧ src ∉ definedVRegs jb

/-- Count of `s1_rc_drop` instructions in `jb`. -/
def countRcDrops : List Instr → Nat
  | [] => 0
  | .rcDrop _ :: rest => 1 + countRcDrops rest
  | _ :: rest => countRcDrops rest

theorem countRcDrops_append (xs ys : List Instr) :
    countRcDrops (xs ++ ys) = countRcDrops xs + countRcDrops ys := by
  induction xs with
  | nil => simp [countRcDrops]
  | cons ins rest ih =>
    cases ins <;> simp [countRcDrops, ih] <;> omega

theorem countRcDrops_pos_of_mem {jb : List Instr} {obj : VReg}
    (h : Instr.rcDrop obj ∈ jb) : 1 ≤ countRcDrops jb := by
  induction jb with
  | nil => cases h
  | cons ins rest ih =>
    cases h with
    | head => simp [countRcDrops]
    | tail _ hm =>
      have h1 := ih hm
      cases ins <;> simp [countRcDrops] <;> omega

/-- Count of I/O-emitting instructions (`s1_stdout_write` and `call`) in `jb`. -/
def countIoEvents : List Instr → Nat
  | [] => 0
  | .stdoutWrite _ :: rest => 1 + countIoEvents rest
  | .call _ _ _ :: rest => 1 + countIoEvents rest
  | _ :: rest => countIoEvents rest

theorem countIoEvents_append (xs ys : List Instr) :
    countIoEvents (xs ++ ys) = countIoEvents xs + countIoEvents ys := by
  induction xs with
  | nil => simp [countIoEvents]
  | cons ins rest ih =>
    cases ins <;> simp [countIoEvents, ih] <;> omega

theorem countIoEvents_pos_of_stdout {jb : List Instr} {v : VReg}
    (h : Instr.stdoutWrite v ∈ jb) : 1 ≤ countIoEvents jb := by
  induction jb with
  | nil => cases h
  | cons ins rest ih =>
    cases h with
    | head => simp [countIoEvents]
    | tail _ hm =>
      have h1 := ih hm
      cases ins <;> simp [countIoEvents] <;> omega

theorem countIoEvents_pos_of_call {jb : List Instr} {d : VReg} {fnId : Nat} {arg : VReg}
    (h : Instr.call d fnId arg ∈ jb) : 1 ≤ countIoEvents jb := by
  induction jb with
  | nil => cases h
  | cons ins rest ih =>
    cases h with
    | head => simp [countIoEvents]
    | tail _ hm =>
      have h1 := ih hm
      cases ins <;> simp [countIoEvents] <;> omega

/-! ============================================================================
    Part 2: Operational Semantics (`ExecState`, `Observable`, `execOrig`, `execBypass`)
    ============================================================================ -/

/-- Machine execution state at block boundaries. -/
structure ExecState where
  env     : VReg → Val
  ioTrace : List IoEvent
  rcLive  : Nat
  mem     : Addr → Val

/-- Externally observable outcome of executing from block `b` through continuation `ab`:
    exact I/O event trace, heap RC live-object count, and return value. -/
structure Observable where
  ioTrace : List IoEvent
  rcLive  : Nat
  retVal  : Val
  deriving DecidableEq, Repr

/-- Update a single virtual register in `env`. -/
def updateEnv (env : VReg → Val) (r : VReg) (v : Val) : VReg → Val :=
  fun x => if x = r then v else env x

/-- Update a single heap memory address in `mem`. -/
def updateMem (mem : Addr → Val) (a : Addr) (v : Val) : Addr → Val :=
  fun x => if x = a then v else mem x

/-- Evaluate a comparison condition (`CC[#e]` or `CC[#ne]`) to 0 or 1. -/
def evalCmp (cc : CmpCond) (v0 v1 : Val) : Val :=
  match cc with
  | .eq => if v0 = v1 then 1 else 0
  | .ne => if v0 ≠ v1 then 1 else 0

/-- Deterministic return value of an opaque external call (modeled as a pure function of
    `fnId` and `arg`; its observable side effect is recorded in `ioTrace`). -/
def callResult (fnId : Nat) (arg : Val) : Val :=
  (fnId : Int) + arg

/-- Single-instruction operational semantics in `jb`. -/
def execInstr (ins : Instr) (st : ExecState) : ExecState :=
  match ins with
  | .phi dst src =>
    { st with env := updateEnv st.env dst (st.env src) }
  | .constI64 dst imm =>
    { st with env := updateEnv st.env dst imm }
  | .cmp dst cc lhs rhs =>
    { st with env := updateEnv st.env dst (evalCmp cc (st.env lhs) (st.env rhs)) }
  | .brIf _ _ _ =>
    st
  | .rcDrop _ =>
    { st with rcLive := st.rcLive - 1 }
  | .stdoutWrite val =>
    { st with ioTrace := st.ioTrace ++ [.stdoutWrite (st.env val)] }
  | .store addr val =>
    { st with mem := updateMem st.mem addr (st.env val) }
  | .call dst fnId arg =>
    { st with
      env     := updateEnv st.env dst (callResult fnId (st.env arg))
      ioTrace := st.ioTrace ++ [.extCall fnId (st.env arg)] }

/-- Sequential execution of all instructions in block `jb`. -/
def execInstrs : List Instr → ExecState → ExecState
  | [], st => st
  | ins :: rest, st => execInstrs rest (execInstr ins st)

theorem execInstrs_append (xs ys : List Instr) (st : ExecState) :
    execInstrs (xs ++ ys) st = execInstrs ys (execInstrs xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    simp [execInstrs, ih]

/-- Continuation `ab` reached after `ob` (or directly via `thread_one` bypass):
    either returns a virtual register `r` or loads and returns heap memory at `a`. -/
inductive Cont where
  | retVal  (r : VReg)
  | readMem (a : Addr)
  deriving DecidableEq, Repr

/-- Validity of continuation `cont` with respect to `jb` and its external-use set `extUses`:
    a register read `r` is valid iff `r` is either live-through (`r ∉ definedVRegs jb`)
    or declared in `extUses`; heap memory reads are always valid. -/
def ContValid (jb : List Instr) (extUses : List VReg) : Cont → Prop
  | .retVal r  => r ∉ definedVRegs jb ∨ r ∈ extUses
  | .readMem _ => True

/-- Evaluate continuation `cont` in state `st` to obtain the return value. -/
def evalCont (cont : Cont) (st : ExecState) : Val :=
  match cont with
  | .retVal r  => st.env r
  | .readMem a => st.mem a

/-- Observable outcome of the original (unbypassed) path `b → jb → ob → ab` when `tag == 0`. -/
def execOrig (jb : List Instr) (cont : Cont) (st : ExecState) : Observable :=
  let st' := execInstrs jb st
  { ioTrace := st'.ioTrace
    rcLive  := st'.rcLive
    retVal  := evalCont cont st' }

/-- Observable outcome of the `thread_one`-bypassed path `b → ab` when `tag == 0`. -/
def execBypass (cont : Cont) (st : ExecState) : Observable :=
  { ioTrace := st.ioTrace
    rcLive  := st.rcLive
    retVal  := evalCont cont st }

/-! ### Structural Lemmas on `execInstr` and `execInstrs` -/

theorem execInstr_rcLive_eq (ins : Instr) (st : ExecState) :
    (execInstr ins st).rcLive = st.rcLive - countRcDrops [ins] := by
  cases ins <;> simp [execInstr, countRcDrops]

theorem execInstrs_rcLive_eq (jb : List Instr) (st : ExecState) :
    (execInstrs jb st).rcLive = st.rcLive - countRcDrops jb := by
  induction jb generalizing st with
  | nil => simp [execInstrs, countRcDrops]
  | cons ins rest ih =>
    simp only [execInstrs]
    rw [ih (execInstr ins st)]
    cases ins <;> simp [execInstr, countRcDrops] <;> omega

theorem execInstrs_ioTrace_len (jb : List Instr) (st : ExecState) :
    (execInstrs jb st).ioTrace.length = st.ioTrace.length + countIoEvents jb := by
  induction jb generalizing st with
  | nil => simp [execInstrs, countIoEvents]
  | cons ins rest ih =>
    simp only [execInstrs]
    rw [ih (execInstr ins st)]
    cases ins <;> simp [execInstr, countIoEvents, List.length_append] <;> omega

theorem execInstr_pure_preserves (ins : Instr) (hp : ins.isPure = true) (st : ExecState) :
    (execInstr ins st).ioTrace = st.ioTrace ∧
    (execInstr ins st).rcLive = st.rcLive ∧
    (execInstr ins st).mem = st.mem := by
  cases ins <;> simp [Instr.isPure, execInstr] at hp ⊢

theorem execInstrs_pure_preserves (jb : List Instr) (hp : AllPure jb) (st : ExecState) :
    (execInstrs jb st).ioTrace = st.ioTrace ∧
    (execInstrs jb st).rcLive = st.rcLive ∧
    (execInstrs jb st).mem = st.mem := by
  induction jb generalizing st with
  | nil => simp [execInstrs]
  | cons ins rest ih =>
    have hins : ins.isPure = true := hp ins (.head rest)
    have hrest : AllPure rest := fun x hx => hp x (.tail ins hx)
    have h1 := execInstr_pure_preserves ins hins st
    have h2 := ih hrest (execInstr ins st)
    refine ⟨?_, ?_, ?_⟩
    · simp only [execInstrs]; rw [h2.1, h1.1]
    · simp only [execInstrs]; rw [h2.2.1, h1.2.1]
    · simp only [execInstrs]; rw [h2.2.2, h1.2.2]

theorem execInstr_env_outside_def (ins : Instr) (st : ExecState) (r : VReg)
    (hnot : ins.defVReg? ≠ some r) :
    (execInstr ins st).env r = st.env r := by
  cases ins with
  | phi dst src =>
    have hne : r ≠ dst := fun heq => hnot (by simp [Instr.defVReg?, heq])
    simp [execInstr, updateEnv, hne]
  | constI64 dst imm =>
    have hne : r ≠ dst := fun heq => hnot (by simp [Instr.defVReg?, heq])
    simp [execInstr, updateEnv, hne]
  | cmp dst cc lhs rhs =>
    have hne : r ≠ dst := fun heq => hnot (by simp [Instr.defVReg?, heq])
    simp [execInstr, updateEnv, hne]
  | brIf _ _ _ => rfl
  | rcDrop _ => rfl
  | stdoutWrite _ => rfl
  | store _ _ => rfl
  | call dst fnId arg =>
    have hne : r ≠ dst := fun heq => hnot (by simp [Instr.defVReg?, heq])
    simp [execInstr, updateEnv, hne]

theorem execInstrs_env_outside_defs (jb : List Instr) (st : ExecState) (r : VReg)
    (hnot : r ∉ definedVRegs jb) :
    (execInstrs jb st).env r = st.env r := by
  induction jb generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    have hdef : ins.defVReg? ≠ some r := by
      intro heq
      exact hnot ((mem_definedVRegs_iff (ins :: rest) r).mpr ⟨ins, .head rest, heq⟩)
    have hnot_rest : r ∉ definedVRegs rest := by
      intro hmem
      rw [mem_definedVRegs_iff] at hmem
      rcases hmem with ⟨ins', hm', hd'⟩
      exact hnot ((mem_definedVRegs_iff (ins :: rest) r).mpr ⟨ins', .tail ins hm', hd'⟩)
    simp only [execInstrs]
    rw [ih (execInstr ins st) hnot_rest]
    exact execInstr_env_outside_def ins st r hdef

/-! ### Value-Bound Invariant (Used for `store` Necessity in the IFF Theorem) -/

/-- Upper bound on the absolute value of every `constI64` immediate in `jb` (at least `1`). -/
def valBound : List Instr → Int
  | [] => 1
  | .constI64 _ imm :: rest =>
    if valBound rest ≤ imm then imm else valBound rest
  | _ :: rest => valBound rest

theorem valBound_ge_one (jb : List Instr) : 1 ≤ valBound jb := by
  induction jb with
  | nil => simp [valBound]
  | cons ins rest ih =>
    cases ins with
    | constI64 _ imm =>
      simp only [valBound]
      by_cases hle : valBound rest ≤ imm
      · simp only [hle, ite_true]; exact Int.le_trans ih hle
      · simp only [hle, ite_false]; exact ih
    | _ => exact ih

theorem valBound_const_le {jb : List Instr} {d : VReg} {imm : Int}
    (h : Instr.constI64 d imm ∈ jb) : imm ≤ valBound jb := by
  induction jb with
  | nil => cases h
  | cons ins rest ih =>
    cases h with
    | head =>
      simp only [valBound]
      by_cases hle : valBound rest ≤ imm
      · simp only [hle, ite_true]; exact Int.le_refl _
      · simp only [hle, ite_false]
        have hlt : imm < valBound rest := Int.lt_of_not_ge hle
        exact Int.le_of_lt hlt
    | tail _ hm =>
      have h1 := ih hm
      cases ins with
      | constI64 _ imm' =>
        simp only [valBound]
        by_cases hle : valBound rest ≤ imm'
        · simp only [hle, ite_true]; exact Int.le_trans h1 hle
        · simp only [hle, ite_false]; exact h1
      | _ => exact h1

/-- No `call` instructions appear in `jb`. -/
def NoCalls (jb : List Instr) : Prop :=
  ∀ d fnId arg, Instr.call d fnId arg ∉ jb

theorem execInstr_env_le_bound (ins : Instr) (B : Int) (st : ExecState)
    (hB1 : 1 ≤ B)
    (hnoCall : ∀ d fnId arg, ins ≠ Instr.call d fnId arg)
    (hconst : ∀ d imm, ins = Instr.constI64 d imm → imm ≤ B)
    (henv : ∀ r, st.env r ≤ B) :
    ∀ r, (execInstr ins st).env r ≤ B := by
  intro r
  cases ins with
  | phi dst src =>
    simp only [execInstr, updateEnv]
    split
    · exact henv src
    · exact henv r
  | constI64 dst imm =>
    simp only [execInstr, updateEnv]
    split
    · exact hconst dst imm rfl
    · exact henv r
  | cmp dst cc lhs rhs =>
    simp only [execInstr, updateEnv]
    split
    · cases cc <;> simp only [evalCmp] <;> split
      · exact hB1
      · exact Int.le_trans (by decide : (0 : Int) ≤ 1) hB1
      · exact hB1
      · exact Int.le_trans (by decide : (0 : Int) ≤ 1) hB1
    · exact henv r
  | brIf _ _ _ => exact henv r
  | rcDrop _ => exact henv r
  | stdoutWrite _ => exact henv r
  | store _ _ => exact henv r
  | call dst fnId arg =>
    exact False.elim (hnoCall dst fnId arg rfl)

theorem execInstrs_env_le_bound (jb : List Instr) (B : Int) (st : ExecState)
    (hB1 : 1 ≤ B)
    (hnoCall : NoCalls jb)
    (hconst : ∀ d imm, Instr.constI64 d imm ∈ jb → imm ≤ B)
    (henv : ∀ r, st.env r ≤ B) :
    ∀ r, (execInstrs jb st).env r ≤ B := by
  induction jb generalizing st with
  | nil => exact henv
  | cons ins rest ih =>
    simp only [execInstrs]
    apply ih (execInstr ins st)
    · intro d fnId arg hm
      exact hnoCall d fnId arg (.tail ins hm)
    · intro d imm hm
      exact hconst d imm (.tail ins hm)
    · apply execInstr_env_le_bound ins B st hB1
      · intro d fnId arg heq
        subst heq
        exact hnoCall d fnId arg (.head rest)
      · intro d imm heq
        subst heq
        exact hconst d imm (.head rest)
      · exact henv

theorem execInstr_mem_le_bound_preserved (ins : Instr) (B : Int) (addr : Addr) (st : ExecState)
    (henv : ∀ r, st.env r ≤ B)
    (hmem : st.mem addr ≤ B) :
    (execInstr ins st).mem addr ≤ B := by
  cases ins with
  | store a v =>
    simp only [execInstr, updateMem]
    split
    · exact henv v
    · exact hmem
  | _ => exact hmem

theorem execInstrs_mem_le_bound_preserved (jb : List Instr) (B : Int) (addr : Addr) (st : ExecState)
    (hB1 : 1 ≤ B)
    (hnoCall : NoCalls jb)
    (hconst : ∀ d imm, Instr.constI64 d imm ∈ jb → imm ≤ B)
    (henv : ∀ r, st.env r ≤ B)
    (hmem : st.mem addr ≤ B) :
    (execInstrs jb st).mem addr ≤ B := by
  induction jb generalizing st with
  | nil => exact hmem
  | cons ins rest ih =>
    simp only [execInstrs]
    have hnoCall_ins : ∀ d fnId arg, ins ≠ Instr.call d fnId arg := by
      intro d fnId arg heq
      subst heq
      exact hnoCall d fnId arg (.head rest)
    have hconst_ins : ∀ d imm, ins = Instr.constI64 d imm → imm ≤ B := by
      intro d imm heq
      subst heq
      exact hconst d imm (.head rest)
    apply ih (execInstr ins st)
    · intro d fnId arg hm
      exact hnoCall d fnId arg (.tail ins hm)
    · intro d imm hm
      exact hconst d imm (.tail ins hm)
    · exact execInstr_env_le_bound ins B st hB1 hnoCall_ins hconst_ins henv
    · exact execInstr_mem_le_bound_preserved ins B addr st henv hmem

theorem execInstrs_store_writes_le_bound (jb : List Instr) (addr : Addr) (val : VReg)
    (hstore : Instr.store addr val ∈ jb)
    (hnoCall : NoCalls jb)
    (st : ExecState)
    (henv : ∀ r, st.env r ≤ valBound jb) :
    (execInstrs jb st).mem addr ≤ valBound jb := by
  rcases List.append_of_mem hstore with ⟨pre, post, rfl⟩
  rw [execInstrs_append]
  have hB1 : 1 ≤ valBound (pre ++ Instr.store addr val :: post) := valBound_ge_one _
  have hnoCall_pre : NoCalls pre := by
    intro d fnId arg hm
    exact hnoCall d fnId arg (List.mem_append_left _ hm)
  have hconst_pre : ∀ d imm, Instr.constI64 d imm ∈ pre →
      imm ≤ valBound (pre ++ Instr.store addr val :: post) := by
    intro d imm hm
    exact valBound_const_le (List.mem_append_left _ hm)
  have henv_pre : ∀ r, (execInstrs pre st).env r ≤ valBound (pre ++ Instr.store addr val :: post) :=
    execInstrs_env_le_bound pre _ st hB1 hnoCall_pre hconst_pre henv
  simp only [execInstrs]
  have hmem_after :
      (execInstr (Instr.store addr val) (execInstrs pre st)).mem addr ≤
        valBound (pre ++ Instr.store addr val :: post) := by
    simp only [execInstr, updateMem, ite_true]
    exact henv_pre val
  have henv_after :
      ∀ r, (execInstr (Instr.store addr val) (execInstrs pre st)).env r ≤
        valBound (pre ++ Instr.store addr val :: post) := henv_pre
  have hnoCall_post : NoCalls post := by
    intro d fnId arg hm
    exact hnoCall d fnId arg (List.mem_append_right pre (.tail _ hm))
  have hconst_post : ∀ d imm, Instr.constI64 d imm ∈ post →
      imm ≤ valBound (pre ++ Instr.store addr val :: post) := by
    intro d imm hm
    exact valBound_const_le (List.mem_append_right pre (.tail _ hm))
  exact execInstrs_mem_le_bound_preserved post _ addr _ hB1 hnoCall_post hconst_post
    henv_after hmem_after

/-! ============================================================================
    Part 3: Exact `tag == 0` Branch Resolution (`thread_one` Guard)
    ============================================================================ -/

/-- Models `z0` in `ir_opt_licm_arr.zed` line 164:
    `s0` is either `const_i64 0` or `and(0, x)` / `and(x, 0)`. -/
inductive ZeroTagProof (tagVal : Val) : Prop where
  | constZero (h : tagVal = 0)
  | andLeftZero (x : BitVec 64) (h : tagVal = ((0#64 &&& x).toInt))
  | andRightZero (x : BitVec 64) (h : tagVal = ((x &&& 0#64).toInt))

theorem z0_implies_tag_zero {tagVal : Val} (hz : ZeroTagProof tagVal) : tagVal = 0 := by
  cases hz with
  | constZero h => exact h
  | andLeftZero x h =>
    simpa using h
  | andRightZero x h =>
    simpa using h

/-- Branch target selected by `br_if cv, jt1, jt2`: `jt1` if `cv ≠ 0`, else `jt2`. -/
def brIfTarget (cvVal : Val) (jt1 jt2 : BlockId) : BlockId :=
  if cvVal ≠ 0 then jt1 else jt2

/-- Target selection in `ir_opt_licm_arr.zed` line 170:
    `(ob, el) = if cc == CC[#e] then (jt2, jt1) else (jt1, jt2)`. -/
def threadOneObTarget (cc : CmpCond) (jt1 jt2 : BlockId) : BlockId :=
  match cc with
  | .eq => jt2
  | .ne => jt1

/-- When `tag = 0` and `nz ≠ 0`, `cmp(tag, nz)` and `cmp(nz, tag)` under either `CC[#e]`
    or `CC[#ne]` always route `br_if` to `threadOneObTarget cc jt1 jt2` (`ob`). -/
theorem tag_zero_selects_ob_lhs (cc : CmpCond) (nz : Val) (hnz : nz ≠ 0)
    (jt1 jt2 : BlockId) :
    brIfTarget (evalCmp cc 0 nz) jt1 jt2 = threadOneObTarget cc jt1 jt2 := by
  cases cc with
  | eq =>
    have h0 : ¬ ((0 : Val) = nz) := fun h => hnz h.symm
    simp [evalCmp, h0, brIfTarget, threadOneObTarget]
  | ne =>
    have h0 : (0 : Val) ≠ nz := fun h => hnz h.symm
    simp [evalCmp, h0, brIfTarget, threadOneObTarget]

theorem tag_zero_selects_ob_rhs (cc : CmpCond) (nz : Val) (hnz : nz ≠ 0)
    (jt1 jt2 : BlockId) :
    brIfTarget (evalCmp cc nz 0) jt1 jt2 = threadOneObTarget cc jt1 jt2 := by
  cases cc with
  | eq =>
    simp [evalCmp, hnz, brIfTarget, threadOneObTarget]
  | ne =>
    simp [evalCmp, hnz, brIfTarget, threadOneObTarget]

/-- Full 4-block CFG model (`b → jb → ob / el → ab`) for `thread_one`. -/
structure ThreadOneCfg where
  jb       : List Instr
  cc       : CmpCond
  nz       : Val
  hnz      : nz ≠ 0
  jt1      : BlockId
  jt2      : BlockId
  obCont   : Cont
  elCont   : Cont

/-- Execute the 4-block CFG starting from `b` with incoming tag `tagVal`:
    executes `jb`, evaluates `cmp(tagVal, nz)` and branches to `ob` or `el`. -/
def execCfgOrig (cfg : ThreadOneCfg) (tagVal : Val) (st : ExecState) : Observable :=
  let st' := execInstrs cfg.jb st
  let target := brIfTarget (evalCmp cfg.cc tagVal cfg.nz) cfg.jt1 cfg.jt2
  let chosenCont :=
    if target = threadOneObTarget cfg.cc cfg.jt1 cfg.jt2 then cfg.obCont else cfg.elCont
  { ioTrace := st'.ioTrace
    rcLive  := st'.rcLive
    retVal  := evalCont chosenCont st' }

/-- When `tagVal = 0` (`ZeroTagProof tagVal`), full 4-block CFG execution `b → jb → ob → ab`
    collapses identically to `execOrig cfg.jb cfg.obCont st`. -/
theorem full_cfg_collapses_when_tag_zero (cfg : ThreadOneCfg) {tagVal : Val}
    (hz : ZeroTagProof tagVal) (st : ExecState) :
    execCfgOrig cfg tagVal st = execOrig cfg.jb cfg.obCont st := by
  have htag : tagVal = 0 := z0_implies_tag_zero hz
  subst htag
  simp [execCfgOrig, execOrig, tag_zero_selects_ob_lhs cfg.cc cfg.nz cfg.hnz cfg.jt1 cfg.jt2]

/-! ============================================================================
    Part 4: Main IFF Soundness & Completeness Theorem (Audit #21 F-01)
    ============================================================================ -/

/-- **Sufficiency (`←` direction)**:
    If every instruction in `jb` is pure (`{phi, const, cmp, br_if}`) and has zero
    external uses (`NoExtUses jb extUses`), then bypassing `jb` when `tag == 0`
    preserves exact observable I/O trace, heap RC live-object count, and return value
    for every execution state `st` and every valid continuation `cont`. -/
theorem thread_one_bypass_sound
    (jb : List Instr) (extUses : List VReg)
    (hpure : AllPure jb)
    (hnoext : NoExtUses jb extUses)
    (st : ExecState) (cont : Cont)
    (hvalid : ContValid jb extUses cont) :
    execOrig jb cont st = execBypass cont st := by
  have hpres := execInstrs_pure_preserves jb hpure st
  unfold execOrig execBypass
  have hret : evalCont cont (execInstrs jb st) = evalCont cont st := by
    cases cont with
    | readMem a =>
      simp only [evalCont]
      rw [hpres.2.2]
    | retVal r =>
      simp only [evalCont]
      have hnotdef : r ∉ definedVRegs jb := by
        cases hvalid with
        | inl hnot => exact hnot
        | inr hmem => exact (noExtUses_iff_disjoint_defs jb extUses).mp hnoext r hmem
      exact execInstrs_env_outside_defs jb st r hnotdef
  simp [hpres.1, hpres.2.1, hret]

/-- **Necessity (`→` direction, Part A — Purity)**:
    If bypassing `jb` preserves `(ioTrace, rcLive, retVal)` for all valid states and
    continuations, then every instruction in `jb` MUST be pure (`AllPure jb`). -/
theorem thread_one_bypass_implies_allPure
    (jb : List Instr) (extUses : List VReg)
    (hequiv : ∀ (st : ExecState) (cont : Cont),
      ContValid jb extUses cont →
      st.rcLive ≥ countRcDrops jb →
      execOrig jb cont st = execBypass cont st) :
    AllPure jb := by
  -- First establish that `jb` contains no `call` instructions (via `ioTrace` length).
  have hnoCall : NoCalls jb := by
    intro d fnId arg hcall
    let st0 : ExecState :=
      { env := fun _ => 0, ioTrace := [], rcLive := countRcDrops jb, mem := fun _ => 0 }
    have h := hequiv st0 (.readMem 0) trivial (Nat.le_refl _)
    have htrace : (execInstrs jb st0).ioTrace = st0.ioTrace := congrArg Observable.ioTrace h
    have hlen : (execInstrs jb st0).ioTrace.length = st0.ioTrace.length :=
      congrArg List.length htrace
    rw [execInstrs_ioTrace_len] at hlen
    have hpos : 1 ≤ countIoEvents jb := countIoEvents_pos_of_call hcall
    omega
  intro ins hmem
  cases ins with
  | phi _ _ => rfl
  | constI64 _ _ => rfl
  | cmp _ _ _ _ => rfl
  | brIf _ _ _ => rfl
  | rcDrop obj =>
    let st0 : ExecState :=
      { env := fun _ => 0, ioTrace := [], rcLive := countRcDrops jb, mem := fun _ => 0 }
    have h := hequiv st0 (.readMem 0) trivial (Nat.le_refl _)
    have hrc : (execInstrs jb st0).rcLive = st0.rcLive := congrArg Observable.rcLive h
    rw [execInstrs_rcLive_eq] at hrc
    have hpos : 1 ≤ countRcDrops jb := countRcDrops_pos_of_mem hmem
    have : st0.rcLive = countRcDrops jb := rfl
    omega
  | stdoutWrite val =>
    let st0 : ExecState :=
      { env := fun _ => 0, ioTrace := [], rcLive := countRcDrops jb, mem := fun _ => 0 }
    have h := hequiv st0 (.readMem 0) trivial (Nat.le_refl _)
    have htrace : (execInstrs jb st0).ioTrace = st0.ioTrace := congrArg Observable.ioTrace h
    have hlen : (execInstrs jb st0).ioTrace.length = st0.ioTrace.length :=
      congrArg List.length htrace
    rw [execInstrs_ioTrace_len] at hlen
    have hpos : 1 ≤ countIoEvents jb := countIoEvents_pos_of_stdout hmem
    omega
  | store addr val =>
    let B := valBound jb
    let st0 : ExecState :=
      { env := fun _ => 0, ioTrace := [], rcLive := countRcDrops jb, mem := fun _ => B + 1 }
    have h := hequiv st0 (.readMem addr) trivial (Nat.le_refl _)
    have hret : (execInstrs jb st0).mem addr = st0.mem addr := congrArg Observable.retVal h
    have henv0 : ∀ r, st0.env r ≤ valBound jb := by
      intro r
      have h1 := valBound_ge_one jb
      show (0 : Int) ≤ valBound jb
      omega
    have hle : (execInstrs jb st0).mem addr ≤ valBound jb :=
      execInstrs_store_writes_le_bound jb addr val hmem hnoCall st0 henv0
    have hst0 : st0.mem addr = valBound jb + 1 := rfl
    rw [hst0] at hret
    rw [hret] at hle
    have hlt : valBound jb < valBound jb + 1 := Int.lt_add_one_iff.mpr (Int.le_refl _)
    exact False.elim (Int.not_le_of_gt hlt hle)
  | call dst fnId arg =>
    exact False.elim (hnoCall dst fnId arg hmem)

/-- **Necessity (`→` direction, Part B — Zero External Uses)**:
    Under SSA well-formedness, if bypassing `jb` preserves `(ioTrace, rcLive, retVal)`
    for all valid states and continuations, then every instruction in `jb` MUST have
    zero external uses (`NoExtUses jb extUses`). -/
theorem thread_one_bypass_implies_noExtUses
    (jb : List Instr) (extUses : List VReg)
    (hwf : SsaWf jb)
    (hpure : AllPure jb)
    (hequiv : ∀ (st : ExecState) (cont : Cont),
      ContValid jb extUses cont →
      st.rcLive ≥ countRcDrops jb →
      execOrig jb cont st = execBypass cont st) :
    NoExtUses jb extUses := by
  intro ins hmem d hdef hdExt
  rcases List.append_of_mem hmem with ⟨pre, post, hsplit⟩
  have hnodup : NoDup (definedVRegs pre ++ definedVRegs (ins :: post)) := by
    rw [← definedVRegs_append, ← hsplit]
    exact hwf.unique_defs
  have hdef_cons : definedVRegs (ins :: post) = d :: definedVRegs post := by
    simp [definedVRegs, hdef]
  rw [hdef_cons] at hnodup
  have hd_not_pre : d ∉ definedVRegs pre := by
    intro hpre
    exact noDup_append_disjoint hnodup d hpre (.head _)
  have hd_not_post : d ∉ definedVRegs post := by
    have hright := noDup_append_right hnodup
    cases hright with
    | cons hnot _ => exact hnot
  have heval_d : ∀ st : ExecState,
      (execInstrs jb st).env d = (execInstr ins (execInstrs pre st)).env d := by
    intro st
    rw [hsplit, execInstrs_append]
    simp only [execInstrs]
    exact execInstrs_env_outside_defs post (execInstr ins (execInstrs pre st)) d hd_not_post
  have hcontValid : ContValid jb extUses (.retVal d) := Or.inr hdExt
  have hins_pure : ins.isPure = true := hpure ins hmem
  cases ins with
  | phi dst src =>
    have hdst : dst = d := Option.some.inj hdef
    subst hdst
    have hphi := hwf.phi_src_pred dst src hmem
    have hne : dst ≠ src := hphi.1
    have hsrc_not_pre : src ∉ definedVRegs pre := by
      intro hpre
      apply hphi.2
      rw [hsplit, definedVRegs_append]
      exact List.mem_append_left _ hpre
    let st0 : ExecState :=
      { env := fun r => if r = dst then 0 else 1
        ioTrace := []
        rcLive := countRcDrops jb
        mem := fun _ => 0 }
    have h := hequiv st0 (.retVal dst) hcontValid (Nat.le_refl _)
    have hret : (execInstrs jb st0).env dst = st0.env dst := congrArg Observable.retVal h
    rw [heval_d st0] at hret
    simp only [execInstr, updateEnv, ite_true] at hret
    rw [execInstrs_env_outside_defs pre st0 src hsrc_not_pre] at hret
    have hsrc_ne : src ≠ dst := fun heq => hne heq.symm
    simp [st0, hsrc_ne] at hret
  | constI64 dst imm =>
    have hdst : dst = d := Option.some.inj hdef
    subst hdst
    let st0 : ExecState :=
      { env := fun _ => imm + 1
        ioTrace := []
        rcLive := countRcDrops jb
        mem := fun _ => 0 }
    have h := hequiv st0 (.retVal dst) hcontValid (Nat.le_refl _)
    have hret : (execInstrs jb st0).env dst = st0.env dst := congrArg Observable.retVal h
    rw [heval_d st0] at hret
    simp only [execInstr, updateEnv, ite_true] at hret
    have hst0 : st0.env dst = imm + 1 := rfl
    rw [hst0] at hret
    have hne : (imm : Int) ≠ imm + 1 := Int.ne_of_lt (Int.lt_add_one_iff.mpr (Int.le_refl _))
    exact hne hret
  | cmp dst cc lhs rhs =>
    have hdst : dst = d := Option.some.inj hdef
    subst hdst
    let st0 : ExecState :=
      { env := fun _ => 2
        ioTrace := []
        rcLive := countRcDrops jb
        mem := fun _ => 0 }
    have h := hequiv st0 (.retVal dst) hcontValid (Nat.le_refl _)
    have hret : (execInstrs jb st0).env dst = st0.env dst := congrArg Observable.retVal h
    rw [heval_d st0] at hret
    simp only [execInstr, updateEnv, ite_true] at hret
    have hst0 : st0.env dst = 2 := rfl
    rw [hst0] at hret
    cases cc <;> simp only [evalCmp] at hret <;> split at hret <;> cases hret
  | brIf _ _ _ =>
    simp [Instr.defVReg?] at hdef
  | rcDrop _ =>
    simp [Instr.isPure] at hins_pure
  | stdoutWrite _ =>
    simp [Instr.isPure] at hins_pure
  | store _ _ =>
    simp [Instr.isPure] at hins_pure
  | call _ _ _ =>
    simp [Instr.isPure] at hins_pure

/-- **MAIN THEOREM 1 (Audit #21 F-01 — Exact IFF Characterization)**:
    For any SSA well-formed continuation block `jb` reached with `tag == 0`, bypassing
    `jb` preserves exact observable I/O trace, heap RC live-object count, and return
    value across all valid states and continuations **IF AND ONLY IF** every instruction
    in `jb` is pure (`{phi, const, cmp, br_if}`) with zero external uses. -/
theorem thread_one_bypass_equiv_iff
    (jb : List Instr) (extUses : List VReg)
    (hwf : SsaWf jb) :
    (∀ (st : ExecState) (cont : Cont),
      ContValid jb extUses cont →
      st.rcLive ≥ countRcDrops jb →
      execOrig jb cont st = execBypass cont st)
    ↔
    (AllPure jb ∧ NoExtUses jb extUses) := by
  constructor
  · intro hequiv
    have hpure := thread_one_bypass_implies_allPure jb extUses hequiv
    have hnoext := thread_one_bypass_implies_noExtUses jb extUses hwf hpure hequiv
    exact ⟨hpure, hnoext⟩
  · intro ⟨hpure, hnoext⟩ st cont hvalid _
    exact thread_one_bypass_sound jb extUses hpure hnoext st cont hvalid

/-- **Guarded `thread_one` Transformation (Audit #21 F-01 Fix)**:
    Only bypass `jb` when `allPureB jb && noExtUsesB jb extUses = true`; otherwise keep
    the original `jb` block intact. -/
def execThreadOneGuarded
    (jb : List Instr) (extUses : List VReg) (cont : Cont) (st : ExecState) : Observable :=
  if allPureB jb && noExtUsesB jb extUses then
    execBypass cont st
  else
    execOrig jb cont st

/-- **Unconditional Soundness of the Guarded `thread_one` Fix**:
    For ALL continuation blocks `jb` (pure or side-effecting), all states `st`, and all
    valid continuations `cont`, the guarded transformation preserves exact observable
    `(ioTrace, rcLive, retVal)`. -/
theorem thread_one_guarded_sound
    (jb : List Instr) (extUses : List VReg) (cont : Cont) (st : ExecState)
    (hvalid : ContValid jb extUses cont) :
    execThreadOneGuarded jb extUses cont st = execOrig jb cont st := by
  unfold execThreadOneGuarded
  split
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    have hpure : AllPure jb := (allPureB_eq_true_iff jb).mp hcond.1
    have hnoext : NoExtUses jb extUses := (noExtUsesB_eq_true_iff jb extUses).mp hcond.2
    exact (thread_one_bypass_sound jb extUses hpure hnoext st cont hvalid).symm
  · rfl

/-- **Full 4-Block CFG Soundness with `tag == 0`**:
    Combines `full_cfg_collapses_when_tag_zero` and `thread_one_bypass_sound`. -/
theorem full_cfg_thread_one_sound
    (cfg : ThreadOneCfg) (extUses : List VReg) {tagVal : Val}
    (hz : ZeroTagProof tagVal)
    (hpure : AllPure cfg.jb)
    (hnoext : NoExtUses cfg.jb extUses)
    (st : ExecState)
    (hvalid : ContValid cfg.jb extUses cfg.obCont) :
    execCfgOrig cfg tagVal st = execBypass cfg.obCont st := by
  rw [full_cfg_collapses_when_tag_zero cfg hz st]
  exact thread_one_bypass_sound cfg.jb extUses hpure hnoext st cfg.obCont hvalid

/-! ============================================================================
    Part 5: Constructive Counterexample Theorems (Audit #21 F-01)
    ============================================================================ -/

/-- Canonical tag-0 `thread_one` continuation block `jb` with a single `s1_rc_drop`:
    - `v10 = phi v0` (tag `p0`, incoming `s0 = v0` with `tag = 0`)
    - `v11 = phi v1` (payload `p1`, incoming `s1 = v1`)
    - `v12 = const_i64 1` (non-zero tag constant)
    - `v13 = cmp eq v10, v12`
    - `s1_rc_drop v2` (side-effecting Perceus RC drop of a live heap object!)
    - `br_if v13, blk_el(3), blk_ob(2)` -/
def jbWithSingleRcDrop : List Instr :=
  [ .phi 10 0
  , .phi 11 1
  , .constI64 12 1
  , .cmp 13 .eq 10 12
  , .rcDrop 2
  , .brIf 13 3 2
  ]

/-- Canonical tag-0 `thread_one` continuation block `jb` with a single `s1_stdout_write`:
    same `thread_one` tag-0 structure, plus `s1_stdout_write v2`. -/
def jbWithSingleStdoutWrite : List Instr :=
  [ .phi 10 0
  , .phi 11 1
  , .constI64 12 1
  , .cmp 13 .eq 10 12
  , .stdoutWrite 2
  , .brIf 13 3 2
  ]

/-- Initial execution state for the F-01 counterexamples:
    `v0 = 0` (`tag == 0`), `v1 = 7` (payload), `v2 = 42` (value/object), `rcLive = 1`. -/
def counterexampleState : ExecState :=
  { env     := fun r => if r = 0 then 0 else if r = 1 then 7 else if r = 2 then 42 else 0
    ioTrace := []
    rcLive  := 1
    mem     := fun _ => 0 }

/-- Continuation `ab` returning the live-through payload `v1` (zero external uses of `jb`). -/
def counterexampleCont : Cont := .retVal 1

/-- **MAIN THEOREM 2a (Constructive Counterexample — Single `s1_rc_drop`)**:
    Bypassing `jbWithSingleRcDrop` when `tag == 0` and `extUses = []` violates
    heap RC live-object count equivalence: the original path drops the live object
    to `rcLive = 0`, whereas the bypassed path leaks it at `rcLive = 1`. -/
theorem counterexample_single_rc_drop_violates_rc :
    NoExtUses jbWithSingleRcDrop [] ∧
    ¬ AllPure jbWithSingleRcDrop ∧
    (execOrig jbWithSingleRcDrop counterexampleCont counterexampleState).rcLive = 0 ∧
    (execBypass counterexampleCont counterexampleState).rcLive = 1 ∧
    execOrig jbWithSingleRcDrop counterexampleCont counterexampleState ≠
      execBypass counterexampleCont counterexampleState := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · intro ins _ d _ hmem
    cases hmem
  · intro hpure
    have hdrop : (Instr.rcDrop 2).isPure = true := hpure (.rcDrop 2) (by decide)
    cases hdrop
  · intro heq
    have hrc : (0 : Nat) = 1 := congrArg Observable.rcLive heq
    cases hrc

/-- **MAIN THEOREM 2b (Constructive Counterexample — Single `s1_stdout_write`)**:
    Bypassing `jbWithSingleStdoutWrite` when `tag == 0` and `extUses = []` violates
    observable I/O trace equivalence: the original path emits `[.stdoutWrite 42]`,
    whereas the bypassed path emits `[]`. -/
theorem counterexample_single_stdout_write_violates_trace :
    NoExtUses jbWithSingleStdoutWrite [] ∧
    ¬ AllPure jbWithSingleStdoutWrite ∧
    (execOrig jbWithSingleStdoutWrite counterexampleCont counterexampleState).ioTrace =
      [.stdoutWrite 42] ∧
    (execBypass counterexampleCont counterexampleState).ioTrace = [] ∧
    execOrig jbWithSingleStdoutWrite counterexampleCont counterexampleState ≠
      execBypass counterexampleCont counterexampleState := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · intro ins _ d _ hmem
    cases hmem
  · intro hpure
    have hio : (Instr.stdoutWrite 2).isPure = true := hpure (.stdoutWrite 2) (by decide)
    cases hio
  · intro heq
    have htrace : [IoEvent.stdoutWrite 42] = [] := congrArg Observable.ioTrace heq
    cases htrace

/-- **Combined F-01 Counterexample Theorem**:
    Exists concrete `jb` with a single `s1_rc_drop` and concrete `jb'` with a single
    `s1_stdout_write` (both with `tag == 0` and zero external uses) such that unguarded
    `thread_one` bypass breaks RC equivalence on `jb` and I/O trace equivalence on `jb'`. -/
theorem counterexample_rc_drop_or_stdout_violates_equiv :
    (∃ jb st cont,
      Instr.rcDrop 2 ∈ jb ∧
      st.env 0 = 0 ∧
      ContValid jb [] cont ∧
      (execOrig jb cont st).rcLive ≠ (execBypass cont st).rcLive ∧
      execOrig jb cont st ≠ execBypass cont st)
    ∧
    (∃ jb st cont,
      Instr.stdoutWrite 2 ∈ jb ∧
      st.env 0 = 0 ∧
      ContValid jb [] cont ∧
      (execOrig jb cont st).ioTrace ≠ (execBypass cont st).ioTrace ∧
      execOrig jb cont st ≠ execBypass cont st) := by
  constructor
  · refine ⟨jbWithSingleRcDrop, counterexampleState, counterexampleCont, ?_, rfl, ?_, ?_, ?_⟩
    · decide
    · left; decide
    · decide
    · exact counterexample_single_rc_drop_violates_rc.2.2.2.2
  · refine ⟨jbWithSingleStdoutWrite, counterexampleState, counterexampleCont, ?_, rfl, ?_, ?_, ?_⟩
    · decide
    · left; decide
    · decide
    · exact counterexample_single_stdout_write_violates_trace.2.2.2.2

/-- Additional negative control: single `store` in `jb` violates return-value equivalence
    when `ab` loads from the stored address. -/
def jbWithSingleStore : List Instr :=
  [ .phi 10 0
  , .constI64 12 1
  , .cmp 13 .eq 10 12
  , .store 64 2
  , .brIf 13 3 2
  ]

theorem counterexample_single_store_violates_ret :
    (execOrig jbWithSingleStore (.readMem 64) counterexampleState).retVal = 42 ∧
    (execBypass (.readMem 64) counterexampleState).retVal = 0 ∧
    execOrig jbWithSingleStore (.readMem 64) counterexampleState ≠
      execBypass (.readMem 64) counterexampleState := by
  refine ⟨rfl, rfl, ?_⟩
  intro heq
  have hret : (42 : Int) = 0 := congrArg Observable.retVal heq
  omega

/-- Additional negative control: single `call` in `jb` violates I/O trace equivalence. -/
def jbWithSingleCall : List Instr :=
  [ .phi 10 0
  , .constI64 12 1
  , .cmp 13 .eq 10 12
  , .call 14 99 2
  , .brIf 13 3 2
  ]

theorem counterexample_single_call_violates_trace :
    (execOrig jbWithSingleCall counterexampleCont counterexampleState).ioTrace =
      [.extCall 99 42] ∧
    (execBypass counterexampleCont counterexampleState).ioTrace = [] ∧
    execOrig jbWithSingleCall counterexampleCont counterexampleState ≠
      execBypass counterexampleCont counterexampleState := by
  refine ⟨rfl, rfl, ?_⟩
  intro heq
  have htrace : [IoEvent.extCall 99 42] = [] := congrArg Observable.ioTrace heq
  cases htrace

/-- Additional negative control: pure `jb` whose defined vreg `v12` has an external use
    in `ab` (`extUses = [12]`) violates return-value equivalence when bypassed. -/
def jbPureCanonical : List Instr :=
  [ .phi 10 0
  , .phi 11 1
  , .constI64 12 1
  , .cmp 13 .eq 10 12
  , .brIf 13 3 2
  ]

theorem counterexample_pure_with_ext_use_violates_ret :
    AllPure jbPureCanonical ∧
    ¬ NoExtUses jbPureCanonical [12] ∧
    (execOrig jbPureCanonical (.retVal 12) counterexampleState).retVal = 1 ∧
    (execBypass (.retVal 12) counterexampleState).retVal = 0 ∧
    execOrig jbPureCanonical (.retVal 12) counterexampleState ≠
      execBypass (.retVal 12) counterexampleState := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · exact (allPureB_eq_true_iff jbPureCanonical).mp (by decide)
  · intro hnoext
    exact hnoext (.constI64 12 1) (by decide) 12 rfl (by decide)
  · intro heq
    have hret : (1 : Int) = 0 := congrArg Observable.retVal heq
    omega

/-! ============================================================================
    Part 6: Executable Kernel-Checked Witnesses (`decide`)
    ============================================================================ -/

/-- Witness 1: Pure `jb` with zero external uses is accepted by the F-01 guard and
    produces identical observable `(ioTrace, rcLive, retVal)` under bypass. -/
theorem witness_pure_jb_bypass_exact :
    allPureB jbPureCanonical = true ∧
    noExtUsesB jbPureCanonical [] = true ∧
    execOrig jbPureCanonical counterexampleCont counterexampleState =
      execBypass counterexampleCont counterexampleState := by
  decide

/-- Witness 2: F-01 guard rejects `jbWithSingleRcDrop` (`allPureB = false`),
    preventing the 1-object Perceus RC leak. -/
theorem witness_guard_rejects_rc_drop :
    allPureB jbWithSingleRcDrop = false ∧
    execThreadOneGuarded jbWithSingleRcDrop [] counterexampleCont counterexampleState =
      execOrig jbWithSingleRcDrop counterexampleCont counterexampleState := by
  decide

/-- Witness 3: F-01 guard rejects `jbWithSingleStdoutWrite` (`allPureB = false`),
    preventing the dropped stdout output. -/
theorem witness_guard_rejects_stdout_write :
    allPureB jbWithSingleStdoutWrite = false ∧
    execThreadOneGuarded jbWithSingleStdoutWrite [] counterexampleCont counterexampleState =
      execOrig jbWithSingleStdoutWrite counterexampleCont counterexampleState := by
  decide

/-- Witness 4: F-01 guard rejects `jbWithSingleStore` and `jbWithSingleCall`. -/
theorem witness_guard_rejects_store_and_call :
    allPureB jbWithSingleStore = false ∧
    allPureB jbWithSingleCall = false := by
  decide

/-- Witness 5: F-01 guard rejects pure `jbPureCanonical` when `v12 ∈ extUses`. -/
theorem witness_guard_rejects_ext_use :
    allPureB jbPureCanonical = true ∧
    noExtUsesB jbPureCanonical [12] = false ∧
    execThreadOneGuarded jbPureCanonical [12] (.retVal 12) counterexampleState =
      execOrig jbPureCanonical (.retVal 12) counterexampleState := by
  decide

end ZedVerify.ThreadOneSideEffectSound
