/-
  Zero-Trust Lean 4 Proofs: ARM64 Load/Store Aliasing & BitcastI2F Fusion Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Arm64LoadStoreAliasSound.lean

  Standalone, pure-`Init` (zero Mathlib imports), zero-trust machine-checked formalization
  of ARM64 basic-block load/store aliasing and `Load(p, off)` → `BitcastI2F` fusion
  (cf. `zed/backend/arm64_full/arm64_direct_regs_ext.zed`, `match_p1_f64_mem`):

    Part 1 — Basic-Block Memory State, Addressing & Static Non-Aliasing
      - `Ptr`, `Off`, `Addr`, `IReg`, `FReg`, `Word`, `F64Bits`
      - `bitcastI2F` (exact 64-bit integer-to-float bit reinterpretation, injective)
      - `Mem`, `IRegFile`, `FRegFile`, `ObsEvent`, `State`, `ExecEnv`
      - `AliasResult` (`.noAlias | .mayAlias | .mustAlias`), `checkAlias`, `checkAlias_sound_noAlias`
      - `addrIdx` (`[Xn, Xm, LSL #3]` scaled 8-byte addressing) and `addrIdx_disjoint_of_ne_idx`

    Part 2 — Basic-Block IR & Operational Semantics
      - `Inst`: `load`, `store`, `call`, `barrier`, `bitcastI2F`, `fusedLoadF64`, `aluImm`
      - `execInst`, `execBlock`, `execBlock_append`
      - `ObsEquivExcept` (observable equivalence: `mem`, `fregs`, `trace`, and live `iregs`)

    Part 3 — Intervening Hazard Predicate, Commutation Lemmas & Main IFF Theorems
      - `SafeInterveningInst`: no `Call`, no `Barrier`, and every `Store` provably disjoint (`≠ addr`)
      - `NoInterveningHazard`: `∀ inst ∈ mid, SafeInterveningInst addr inst`
      - `sink_load_to_bitcast_sound` (sufficiency: `NoInterveningHazard` ⇒ sinking `Load` to `BitcastI2F` preserves semantics)
      - `hoist_load_past_mid_sound` (sufficiency: `NoInterveningHazard` ⇒ hoisting `Load` before `mid` preserves semantics)
      - `single_inst_sink_iff` (exact `↔` for sinking `Load(p, off)` past any single instruction `inst`)
      - `sink_load_to_bitcast_iff` (exact `↔` for sinking `Load(p, off)` across any basic-block slice `mid`)
      - `hoist_load_past_mid_iff` (exact `↔` for hoisting `Load(p, off)` across any basic-block slice `mid`)

    Part 4 — Concrete B11 Counterexample & Positive/Negative Witnesses
      - `b11_counterexample_unsound`: concrete proof that `Load(p, 16); Store(p, v, 16); BitcastI2F`
        violates observable equivalence when reordered (with IEEE-754 `1.0` vs `2.0` bit patterns)
      - `b11_counterexample_unfused_unsound`: same violation for unfused `Store; Load; BitcastI2F`
      - `intervening_call_unsound`: concrete witness for intervening `Call`
      - `intervening_barrier_unsound`: concrete witness for intervening `Barrier`
      - `disjoint_offset_sink_sound`: positive witness for `Load(p, 16); Store(p, v, 24); BitcastI2F`
      - `disjoint_base_sink_sound`: positive witness for `Load(p, 16); Store(q, v, 16); BitcastI2F` (`p ≠ q`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Arm64LoadStoreAliasSound.lean
-/

namespace ZedVerify.Arm64LoadStoreAliasSound

/-! ============================================================================
    Part 1: Basic-Block Memory State, Addressing & Static Non-Aliasing
    ============================================================================ -/

/-- Base pointer / allocation identifier. -/
abbrev Ptr := Nat

/-- Signed byte offset from base pointer. -/
abbrev Off := Int

/-- Integer virtual/physical register identifier. -/
abbrev IReg := Nat

/-- Floating-point virtual/physical register identifier. -/
abbrev FReg := Nat

/-- Raw 64-bit scalar machine word. -/
abbrev Word := Int

/-- Exact 64-bit IEEE-754 float bit pattern produced by `BitcastI2F` (`FMOV Dd, Xn` / `LDR Dd, [...]`). -/
structure F64Bits where
  bits : Word
  deriving DecidableEq, Repr

/-- Exact 64-bit integer-to-float bitcast (`IR_OP[#bitcast_i2f]`). -/
def bitcastI2F (w : Word) : F64Bits := ⟨w⟩

theorem bitcastI2F_injective {w1 w2 : Word} (h : bitcastI2F w1 = bitcastI2F w2) :
    w1 = w2 := by
  cases h
  rfl

/-- Memory address modeled as `(base, off)` corresponding to ARM64 `[base, #off]`. -/
structure Addr where
  base : Ptr
  off  : Off
  deriving DecidableEq, Repr

/-- Scaled 8-byte `f64` indexed address `[base, idx, LSL #3]`. -/
def addrIdx (base : Ptr) (idx : Int) : Addr :=
  ⟨base, idx * 8⟩

theorem addrIdx_disjoint_of_ne_idx (base : Ptr) {i j : Int} (hne : i ≠ j) :
    addrIdx base i ≠ addrIdx base j := by
  intro heq
  have hoff : i * 8 = j * 8 := congrArg Addr.off heq
  exact hne (by omega)

/-- Static alias analysis result. -/
inductive AliasResult where
  | noAlias
  | mayAlias
  | mustAlias
  deriving DecidableEq, Repr

/-- Static alias query between two concrete `(base, off)` addresses. -/
def checkAlias (a1 a2 : Addr) : AliasResult :=
  if a1.base ≠ a2.base then .noAlias
  else if a1.off ≠ a2.off then .noAlias
  else .mustAlias

theorem checkAlias_sound_noAlias {a1 a2 : Addr} (h : checkAlias a1 a2 = .noAlias) :
    a1 ≠ a2 := by
  intro heq
  subst heq
  simp [checkAlias] at h

theorem checkAlias_sound_mustAlias {a1 a2 : Addr} (h : checkAlias a1 a2 = .mustAlias) :
    a1 = a2 := by
  unfold checkAlias at h
  by_cases hb : a1.base = a2.base
  · by_cases ho : a1.off = a2.off
    · cases a1
      cases a2
      simp only at hb ho
      subst hb
      subst ho
      rfl
    · simp [hb, ho] at h
  · simp [hb] at h

/-- Memory map from `(base, off)` addresses to 64-bit words. -/
abbrev Mem := Addr → Word

/-- Integer register file. -/
abbrev IRegFile := IReg → Word

/-- Floating-point register file. -/
abbrev FRegFile := FReg → F64Bits

/-- Functional update on memory. -/
def updateMem (m : Mem) (a : Addr) (v : Word) : Mem :=
  fun a' => if a' = a then v else m a'

/-- Functional update on integer registers. -/
def updateIReg (rf : IRegFile) (r : IReg) (v : Word) : IRegFile :=
  fun r' => if r' = r then v else rf r'

/-- Functional update on floating-point registers. -/
def updateFReg (rf : FRegFile) (r : FReg) (v : F64Bits) : FRegFile :=
  fun r' => if r' = r then v else rf r'

theorem updateMem_same (m : Mem) (a : Addr) (v : Word) :
    updateMem m a v a = v := by
  simp [updateMem]

theorem updateMem_other (m : Mem) {a a' : Addr} (v : Word) (hne : a' ≠ a) :
    updateMem m a v a' = m a' := by
  simp [updateMem, hne]

theorem updateIReg_same (rf : IRegFile) (r : IReg) (v : Word) :
    updateIReg rf r v r = v := by
  simp [updateIReg]

theorem updateIReg_other (rf : IRegFile) {r r' : IReg} (v : Word) (hne : r' ≠ r) :
    updateIReg rf r v r' = rf r' := by
  simp [updateIReg, hne]

theorem updateIReg_comm (rf : IRegFile) {r1 r2 : IReg} (v1 v2 : Word) (hne : r1 ≠ r2) :
    updateIReg (updateIReg rf r1 v1) r2 v2 = updateIReg (updateIReg rf r2 v2) r1 v1 := by
  funext r
  by_cases h1 : r = r1
  · subst h1
    simp [updateIReg, hne]
  · by_cases h2 : r = r2
    · subst h2
      simp [updateIReg, h1]
    · simp [updateIReg, h1, h2]

theorem updateFReg_same (rf : FRegFile) (r : FReg) (v : F64Bits) :
    updateFReg rf r v r = v := by
  simp [updateFReg]

theorem updateFReg_other (rf : FRegFile) {r r' : FReg} (v : F64Bits) (hne : r' ≠ r) :
    updateFReg rf r v r' = rf r' := by
  simp [updateFReg, hne]

/-- Observable side-effect events emitted by calls and memory barriers. -/
inductive ObsEvent where
  | call (fid : Nat)
  | barrier
  deriving DecidableEq, Repr

/-- Basic-block execution state. -/
structure State where
  iregs : IRegFile
  fregs : FRegFile
  mem   : Mem
  trace : List ObsEvent

/-- External environment semantics for opaque `Call` and `Barrier` memory effects. -/
structure ExecEnv where
  callMem    : Nat → Mem → Mem
  barrierMem : Mem → Mem

/-- Identity environment where calls and barriers leave memory unchanged. -/
def ExecEnv.noop : ExecEnv :=
  { callMem := fun _ m => m, barrierMem := fun m => m }

/-! ============================================================================
    Part 2: Basic-Block IR & Operational Semantics
    ============================================================================ -/

/-- Basic-block instructions covering ARM64 load/store, calls, barriers, bitcasts, and ALU ops. -/
inductive Inst where
  /-- `Load(dst, p, off)`: loads 64-bit word from `(p, off)` into integer register `dst`. -/
  | load (dst : IReg) (p : Ptr) (off : Off)
  /-- `Store(p, off, valReg)`: stores 64-bit word from `valReg` into `(p, off)`. -/
  | store (p : Ptr) (off : Off) (valReg : IReg)
  /-- `Call(fid)`: opaque function call with arbitrary memory effect and observable event. -/
  | call (fid : Nat)
  /-- `Barrier`: memory barrier (`DMB`/`DSB`) with arbitrary concurrent memory effect and event. -/
  | barrier
  /-- `BitcastI2F(fdst, src)`: reinterprets integer register `src` as 64-bit float in `fdst`. -/
  | bitcastI2F (fdst : FReg) (src : IReg)
  /-- `FusedLoadF64(fdst, p, off)`: fused ARM64 `LDR Dd, [p, #off]` directly into `fdst`. -/
  | fusedLoadF64 (fdst : FReg) (p : Ptr) (off : Off)
  /-- Pure integer ALU immediate instruction `dst := src + imm` (models non-memory intervening ops). -/
  | aluImm (dst : IReg) (src : IReg) (imm : Word)
  deriving DecidableEq, Repr

/-- Single-instruction operational semantics. -/
def execInst (env : ExecEnv) (s : State) : Inst → State
  | .load dst p off =>
      { s with iregs := updateIReg s.iregs dst (s.mem ⟨p, off⟩) }
  | .store p off valReg =>
      { s with mem := updateMem s.mem ⟨p, off⟩ (s.iregs valReg) }
  | .call fid =>
      { s with mem := env.callMem fid s.mem, trace := s.trace ++ [.call fid] }
  | .barrier =>
      { s with mem := env.barrierMem s.mem, trace := s.trace ++ [.barrier] }
  | .bitcastI2F fdst src =>
      { s with fregs := updateFReg s.fregs fdst (bitcastI2F (s.iregs src)) }
  | .fusedLoadF64 fdst p off =>
      { s with fregs := updateFReg s.fregs fdst (bitcastI2F (s.mem ⟨p, off⟩)) }
  | .aluImm dst src imm =>
      { s with iregs := updateIReg s.iregs dst (s.iregs src + imm) }

/-- Basic-block operational semantics (sequential left-to-right execution). -/
def execBlock (env : ExecEnv) (s : State) : List Inst → State
  | [] => s
  | i :: rest => execBlock env (execInst env s i) rest

theorem execBlock_nil (env : ExecEnv) (s : State) :
    execBlock env s [] = s := rfl

theorem execBlock_cons (env : ExecEnv) (s : State) (i : Inst) (rest : List Inst) :
    execBlock env s (i :: rest) = execBlock env (execInst env s i) rest := rfl

theorem execBlock_append (env : ExecEnv) (s : State) (b1 b2 : List Inst) :
    execBlock env s (b1 ++ b2) = execBlock env (execBlock env s b1) b2 := by
  induction b1 generalizing s with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, execBlock]
      exact ih (execInst env s i)

/-- Observable equivalence up to a dead single-use integer temporary `deadReg`
    (models `gi(uses, u0, 0) == 1` in `arm64_direct_regs_ext.zed`, where the integer load
    register `u0` is consumed exclusively by `BitcastI2F` and skipped by reverse-DCE). -/
def ObsEquivExcept (deadReg : IReg) (s1 s2 : State) : Prop :=
  s1.mem = s2.mem ∧
  s1.fregs = s2.fregs ∧
  s1.trace = s2.trace ∧
  ∀ r, r ≠ deadReg → s1.iregs r = s2.iregs r

theorem obsEquivExcept_refl (deadReg : IReg) (s : State) :
    ObsEquivExcept deadReg s s :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem obsEquivExcept_symm {deadReg : IReg} {s1 s2 : State}
    (h : ObsEquivExcept deadReg s1 s2) : ObsEquivExcept deadReg s2 s1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun r hr => (h.2.2.2 r hr).symm⟩

theorem obsEquivExcept_trans {deadReg : IReg} {s1 s2 s3 : State}
    (h12 : ObsEquivExcept deadReg s1 s2) (h23 : ObsEquivExcept deadReg s2 s3) :
    ObsEquivExcept deadReg s1 s3 :=
  ⟨h12.1.trans h23.1,
   h12.2.1.trans h23.2.1,
   h12.2.2.1.trans h23.2.2.1,
   fun r hr => (h12.2.2.2 r hr).trans (h23.2.2.2 r hr)⟩

/-! ============================================================================
    Part 3: Alias & Hazard Predicates, Commutation Lemmas & IFF Theorems
    ============================================================================ -/

/-- An instruction `inst` is memory-safe to reorder across `Load(_, addr)` iff it is
    neither a `Call`, nor a `Barrier`, nor a `Store` to an aliasing address. -/
def SafeInterveningInst (addr : Addr) : Inst → Prop
  | .load _ _ _         => True
  | .store p off _      => ⟨p, off⟩ ≠ addr
  | .call _             => False
  | .barrier            => False
  | .bitcastI2F _ _     => True
  | .fusedLoadF64 _ _ _ => True
  | .aluImm _ _ _       => True

instance instDecidableSafeInterveningInst (addr : Addr) (inst : Inst) :
    Decidable (SafeInterveningInst addr inst) := by
  cases inst with
  | load _ _ _ => exact isTrue trivial
  | store p off _ => exact inferInstanceAs (Decidable (⟨p, off⟩ ≠ addr))
  | call _ => exact isFalse id
  | barrier => exact isFalse id
  | bitcastI2F _ _ => exact isTrue trivial
  | fusedLoadF64 _ _ _ => exact isTrue trivial
  | aluImm _ _ _ => exact isTrue trivial

/-- A basic-block slice `mid` has no intervening aliasing `Store`, `Call`, or `Barrier`. -/
def NoInterveningHazard (addr : Addr) (mid : List Inst) : Prop :=
  ∀ inst ∈ mid, SafeInterveningInst addr inst

instance instDecidableNoInterveningHazard (addr : Addr) (mid : List Inst) :
    Decidable (NoInterveningHazard addr mid) :=
  inferInstanceAs (Decidable (∀ inst ∈ mid, SafeInterveningInst addr inst))

/-- Static non-aliasing check implies `SafeInterveningInst` for `Store`. -/
theorem safeIntervening_store_of_noAlias {addr : Addr} {p : Ptr} {off : Off} {valReg : IReg}
    (h : checkAlias ⟨p, off⟩ addr = .noAlias) :
    SafeInterveningInst addr (.store p off valReg) :=
  checkAlias_sound_noAlias h

/-- Register non-interference: `inst` neither reads nor writes the integer register `dst`. -/
def InstDisjointIReg (dst : IReg) : Inst → Prop
  | .load d _ _         => d ≠ dst
  | .store _ _ v        => v ≠ dst
  | .call _             => True
  | .barrier            => True
  | .bitcastI2F _ src   => src ≠ dst
  | .fusedLoadF64 _ _ _ => True
  | .aluImm d src _     => d ≠ dst ∧ src ≠ dst

/-- Basic-block slice `mid` neither reads nor writes `dst` (single-use of `Load`'s result). -/
def BlockDisjointIReg (dst : IReg) (mid : List Inst) : Prop :=
  ∀ inst ∈ mid, InstDisjointIReg dst inst

/-- An instruction does not read memory at `addr` into a register (rules out self-copy no-ops
    like `Load t, addr; Store addr, t` when proving the necessity direction for arbitrary blocks). -/
def InstNoLoadAddr (addr : Addr) : Inst → Prop
  | .load _ p off => ⟨p, off⟩ ≠ addr
  | _             => True

instance instDecidableInstNoLoadAddr (addr : Addr) (inst : Inst) :
    Decidable (InstNoLoadAddr addr inst) := by
  cases inst with
  | load _ p off => exact inferInstanceAs (Decidable (⟨p, off⟩ ≠ addr))
  | store _ _ _ => exact isTrue trivial
  | call _ => exact isTrue trivial
  | barrier => exact isTrue trivial
  | bitcastI2F _ _ => exact isTrue trivial
  | fusedLoadF64 _ _ _ => exact isTrue trivial
  | aluImm _ _ _ => exact isTrue trivial

/-- Basic-block slice `mid` does not load from `addr` into an integer register. -/
def BlockNoLoadAddr (addr : Addr) (mid : List Inst) : Prop :=
  ∀ inst ∈ mid, InstNoLoadAddr addr inst

/-- A safe instruction preserves `mem addr`. -/
theorem execInst_preserves_mem_of_safe (env : ExecEnv) (s : State) (addr : Addr) (inst : Inst)
    (hsafe : SafeInterveningInst addr inst) :
    (execInst env s inst).mem addr = s.mem addr := by
  cases inst with
  | load d p off => rfl
  | store p off v =>
      simp only [SafeInterveningInst] at hsafe
      simp only [execInst]
      exact updateMem_other s.mem (s.iregs v) (Ne.symm hsafe)
  | call fid => cases hsafe
  | barrier => cases hsafe
  | bitcastI2F f src => rfl
  | fusedLoadF64 f p off => rfl
  | aluImm d src imm => rfl

/-- A hazard-free basic-block slice preserves `mem addr`. -/
theorem execBlock_preserves_mem_of_noHazard (env : ExecEnv) (s : State) (addr : Addr)
    (mid : List Inst) (hsafe : NoInterveningHazard addr mid) :
    (execBlock env s mid).mem addr = s.mem addr := by
  induction mid generalizing s with
  | nil => rfl
  | cons inst rest ih =>
      have h1 : SafeInterveningInst addr inst := hsafe inst (List.mem_cons_self ..)
      have hrest : NoInterveningHazard addr rest :=
        fun x hx => hsafe x (List.mem_cons_of_mem inst hx)
      rw [execBlock_cons, ih (execInst env s inst) hrest]
      exact execInst_preserves_mem_of_safe env s addr inst h1

/-- Single-step commutation: `Load(dst, p, off)` commutes past any safe, register-disjoint instruction. -/
theorem execInst_commute_load (env : ExecEnv) (s : State) (dst : IReg) (p : Ptr) (off : Off)
    (inst : Inst)
    (hsafe : SafeInterveningInst ⟨p, off⟩ inst)
    (hreg : InstDisjointIReg dst inst) :
    execInst env (execInst env s (.load dst p off)) inst =
    execInst env (execInst env s inst) (.load dst p off) := by
  cases inst with
  | load d p' off' =>
      simp only [InstDisjointIReg] at hreg
      simp only [execInst]
      congr 1
      exact updateIReg_comm s.iregs (s.mem ⟨p, off⟩) (s.mem ⟨p', off'⟩) (Ne.symm hreg)
  | store p' off' v =>
      simp only [SafeInterveningInst] at hsafe
      simp only [InstDisjointIReg] at hreg
      simp only [execInst]
      rw [updateIReg_other s.iregs (s.mem ⟨p, off⟩) hreg]
      rw [updateMem_other s.mem (s.iregs v) (Ne.symm hsafe)]
  | call fid => cases hsafe
  | barrier => cases hsafe
  | bitcastI2F f src =>
      simp only [InstDisjointIReg] at hreg
      simp only [execInst]
      rw [updateIReg_other s.iregs (s.mem ⟨p, off⟩) hreg]
  | fusedLoadF64 f p' off' =>
      simp only [execInst]
  | aluImm d src imm =>
      simp only [InstDisjointIReg] at hreg
      simp only [execInst]
      rw [updateIReg_other s.iregs (s.mem ⟨p, off⟩) hreg.2]
      congr 1
      exact updateIReg_comm s.iregs (s.mem ⟨p, off⟩) (s.iregs src + imm) (Ne.symm hreg.1)

/-- Multi-step commutation: `Load(dst, p, off)` commutes across any hazard-free, register-disjoint block. -/
theorem execBlock_commute_load (env : ExecEnv) (s : State) (dst : IReg) (p : Ptr) (off : Off)
    (mid : List Inst)
    (hsafe : NoInterveningHazard ⟨p, off⟩ mid)
    (hreg : BlockDisjointIReg dst mid) :
    execBlock env (execInst env s (.load dst p off)) mid =
    execInst env (execBlock env s mid) (.load dst p off) := by
  induction mid generalizing s with
  | nil => rfl
  | cons inst rest ih =>
      have h1 : SafeInterveningInst ⟨p, off⟩ inst := hsafe inst (List.mem_cons_self ..)
      have hrest : NoInterveningHazard ⟨p, off⟩ rest :=
        fun x hx => hsafe x (List.mem_cons_of_mem inst hx)
      have hr1 : InstDisjointIReg dst inst := hreg inst (List.mem_cons_self ..)
      have hrrest : BlockDisjointIReg dst rest :=
        fun x hx => hreg x (List.mem_cons_of_mem inst hx)
      rw [execBlock_cons, execInst_commute_load env s dst p off inst h1 hr1]
      exact ih (execInst env s inst) hrest hrrest

/-- Adjacent `Load(dst, p, off); BitcastI2F(fdst, dst)` is observably equivalent (modulo dead `dst`)
    to fused `FusedLoadF64(fdst, p, off)`. -/
theorem load_bitcast_fuse_obsEquiv (env : ExecEnv) (s : State)
    (dst : IReg) (fdst : FReg) (p : Ptr) (off : Off) :
    ObsEquivExcept dst
      (execBlock env s [.load dst p off, .bitcastI2F fdst dst])
      (execBlock env s [.fusedLoadF64 fdst p off]) := by
  simp only [execBlock, execInst, updateIReg_same, ObsEquivExcept, true_and]
  intro r hr
  exact updateIReg_other s.iregs (s.mem ⟨p, off⟩) hr

/-- Soundness (sufficiency): Sinking `Load(p, off)` across `mid` and fusing into `BitcastI2F`
    preserves observable semantics whenever `NoInterveningHazard ⟨p, off⟩ mid` and `dst` is single-use. -/
theorem sink_load_to_bitcast_sound (env : ExecEnv) (s : State)
    (dst : IReg) (fdst : FReg) (p : Ptr) (off : Off) (mid : List Inst)
    (hsafe : NoInterveningHazard ⟨p, off⟩ mid)
    (hreg : BlockDisjointIReg dst mid) :
    ObsEquivExcept dst
      (execBlock env s (.load dst p off :: mid ++ [.bitcastI2F fdst dst]))
      (execBlock env s (mid ++ [.fusedLoadF64 fdst p off])) := by
  have hL : execBlock env s (.load dst p off :: mid ++ [.bitcastI2F fdst dst]) =
      execBlock env (execBlock env s mid) [.load dst p off, .bitcastI2F fdst dst] := by
    rw [List.cons_append, execBlock_cons, execBlock_append]
    rw [execBlock_commute_load env s dst p off mid hsafe hreg]
    rfl
  have hR : execBlock env s (mid ++ [.fusedLoadF64 fdst p off]) =
      execBlock env (execBlock env s mid) [.fusedLoadF64 fdst p off] :=
    execBlock_append env s mid [.fusedLoadF64 fdst p off]
  rw [hL, hR]
  exact load_bitcast_fuse_obsEquiv env (execBlock env s mid) dst fdst p off

/-- Soundness (unfused): Sinking `Load(p, off)` across `mid` right before `BitcastI2F` preserves
    the exact full `State` (including `dst`) whenever `NoInterveningHazard ⟨p, off⟩ mid`. -/
theorem sink_load_unfused_sound (env : ExecEnv) (s : State)
    (dst : IReg) (fdst : FReg) (p : Ptr) (off : Off) (mid : List Inst)
    (hsafe : NoInterveningHazard ⟨p, off⟩ mid)
    (hreg : BlockDisjointIReg dst mid) :
    execBlock env s (.load dst p off :: mid ++ [.bitcastI2F fdst dst]) =
    execBlock env s (mid ++ [.load dst p off, .bitcastI2F fdst dst]) := by
  rw [List.cons_append, execBlock_cons, execBlock_append]
  rw [execBlock_commute_load env s dst p off mid hsafe hreg]
  rw [execBlock_append]
  rfl

/-- Soundness (hoisting): Hoisting `Load(p, off)` before `mid` preserves the exact full `State`
    whenever `NoInterveningHazard ⟨p, off⟩ mid` and `dst` is not referenced in `mid`. -/
theorem hoist_load_past_mid_sound (env : ExecEnv) (s : State)
    (dst : IReg) (fdst : FReg) (p : Ptr) (off : Off) (mid : List Inst)
    (hsafe : NoInterveningHazard ⟨p, off⟩ mid)
    (hreg : BlockDisjointIReg dst mid) :
    execBlock env s (mid ++ [.load dst p off, .bitcastI2F fdst dst]) =
    execBlock env s (.load dst p off :: mid ++ [.bitcastI2F fdst dst]) :=
  (sink_load_unfused_sound env s dst fdst p off mid hsafe hreg).symm

/-! ### Necessity Lemmas (Completeness for the IF AND ONLY IF Characterization) -/

/-- Helper: if a block does not load from `addr`, changing only `s.mem addr` does not change
    the final integer registers produced by `execBlock env s b` (provided `env` is `ExecEnv.noop`). -/
theorem execInst_noop_iregs_indep_of_mem_at (s1 s2 : State) (addr : Addr) (inst : Inst)
    (hnoload : InstNoLoadAddr addr inst)
    (hiregs : s1.iregs = s2.iregs)
    (hmem : ∀ a, a ≠ addr → s1.mem a = s2.mem a) :
    (execInst ExecEnv.noop s1 inst).iregs = (execInst ExecEnv.noop s2 inst).iregs ∧
    (∀ a, a ≠ addr → (execInst ExecEnv.noop s1 inst).mem a = (execInst ExecEnv.noop s2 inst).mem a) := by
  cases inst with
  | load d p off =>
      simp only [InstNoLoadAddr] at hnoload
      simp only [execInst]
      refine ⟨?_, hmem⟩
      rw [hiregs, hmem ⟨p, off⟩ hnoload]
  | store p off v =>
      simp only [execInst]
      refine ⟨hiregs, ?_⟩
      intro a ha
      by_cases hEq : a = ⟨p, off⟩
      · subst hEq
        simp [updateMem, hiregs]
      · simp [updateMem, hEq, hmem a ha]
  | call fid =>
      simp only [execInst, ExecEnv.noop]
      exact ⟨hiregs, hmem⟩
  | barrier =>
      simp only [execInst, ExecEnv.noop]
      exact ⟨hiregs, hmem⟩
  | bitcastI2F f src =>
      simp only [execInst]
      exact ⟨hiregs, hmem⟩
  | fusedLoadF64 f p off =>
      simp only [execInst]
      exact ⟨hiregs, hmem⟩
  | aluImm d src imm =>
      simp only [execInst]
      refine ⟨?_, hmem⟩
      rw [hiregs]

theorem execBlock_noop_iregs_indep_of_mem_at (s1 s2 : State) (addr : Addr) (b : List Inst)
    (hnoload : BlockNoLoadAddr addr b)
    (hiregs : s1.iregs = s2.iregs)
    (hmem : ∀ a, a ≠ addr → s1.mem a = s2.mem a) :
    (execBlock ExecEnv.noop s1 b).iregs = (execBlock ExecEnv.noop s2 b).iregs := by
  induction b generalizing s1 s2 with
  | nil => exact hiregs
  | cons inst rest ih =>
      have h1 : InstNoLoadAddr addr inst := hnoload inst (List.mem_cons_self ..)
      have hrest : BlockNoLoadAddr addr rest :=
        fun x hx => hnoload x (List.mem_cons_of_mem inst hx)
      have ⟨hir', hmem'⟩ := execInst_noop_iregs_indep_of_mem_at s1 s2 addr inst h1 hiregs hmem
      exact ih (execInst ExecEnv.noop s1 inst) (execInst ExecEnv.noop s2 inst) hrest hir' hmem'

/-- Helper: `execInst` on a register-disjoint instruction preserves `iregs dst`. -/
theorem execInst_preserves_ireg_of_disjoint (env : ExecEnv) (s : State) (dst : IReg) (inst : Inst)
    (hreg : InstDisjointIReg dst inst) :
    (execInst env s inst).iregs dst = s.iregs dst := by
  cases inst with
  | load d p off =>
      simp only [InstDisjointIReg] at hreg
      simp only [execInst]
      exact updateIReg_other s.iregs (s.mem ⟨p, off⟩) (Ne.symm hreg)
  | store p off v => rfl
  | call fid => rfl
  | barrier => rfl
  | bitcastI2F f src => rfl
  | fusedLoadF64 f p off => rfl
  | aluImm d src imm =>
      simp only [InstDisjointIReg] at hreg
      simp only [execInst]
      exact updateIReg_other s.iregs (s.iregs src + imm) (Ne.symm hreg.1)

/-- Helper: `execBlock` on a register-disjoint block preserves `iregs dst`. -/
theorem execBlock_preserves_ireg_of_disjoint (env : ExecEnv) (s : State) (dst : IReg)
    (mid : List Inst) (hreg : BlockDisjointIReg dst mid) :
    (execBlock env s mid).iregs dst = s.iregs dst := by
  induction mid generalizing s with
  | nil => rfl
  | cons inst rest ih =>
      have hr1 : InstDisjointIReg dst inst := hreg inst (List.mem_cons_self ..)
      have hrrest : BlockDisjointIReg dst rest :=
        fun x hx => hreg x (List.mem_cons_of_mem inst hx)
      rw [execBlock_cons, ih (execInst env s inst) hrrest]
      exact execInst_preserves_ireg_of_disjoint env s dst inst hr1

/-- Helper: if `mid` contains a hazardous instruction, we can split `mid = pre ++ [u] ++ post`
    where `u` is hazardous (`¬ SafeInterveningInst addr u`) and `post` is hazard-free. -/
theorem split_last_hazard (addr : Addr) (mid : List Inst)
    (hnot : ¬ NoInterveningHazard addr mid) :
    ∃ pre u post,
      mid = pre ++ u :: post ∧
      ¬ SafeInterveningInst addr u ∧
      NoInterveningHazard addr post := by
  induction mid with
  | nil =>
      exfalso
      apply hnot
      intro inst hmem
      cases hmem
  | cons inst rest ih =>
      by_cases hrest : NoInterveningHazard addr rest
      · refine ⟨[], inst, rest, rfl, ?_, hrest⟩
        intro hsafe
        apply hnot
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxrest
        · exact hsafe
        · exact hrest x hxrest
      · obtain ⟨pre, u, post, hEq, hu, hpost⟩ := ih hrest
        exact ⟨inst :: pre, u, post, by rw [hEq]; rfl, hu, hpost⟩

/-- Helper: evaluating the original block `Load(dst, p, off) :: mid ++ [BitcastI2F(fdst, dst)]`
    always sets `fregs fdst = bitcastI2F (s.mem ⟨p, off⟩)` when `dst` is disjoint from `mid`. -/
theorem orig_block_freg_eq (env : ExecEnv) (s : State)
    (dst : IReg) (fdst : FReg) (p : Ptr) (off : Off) (mid : List Inst)
    (hreg : BlockDisjointIReg dst mid) :
    (execBlock env s (.load dst p off :: mid ++ [.bitcastI2F fdst dst])).fregs fdst =
    bitcastI2F (s.mem ⟨p, off⟩) := by
  rw [List.cons_append, execBlock_cons, execBlock_append]
  have hstep :
      (execBlock env (execBlock env (execInst env s (.load dst p off)) mid) [.bitcastI2F fdst dst]).fregs fdst =
      bitcastI2F ((execBlock env (execInst env s (.load dst p off)) mid).iregs dst) := by
    simp only [execBlock, execInst, updateFReg_same]
  rw [hstep, execBlock_preserves_ireg_of_disjoint env (execInst env s (.load dst p off)) dst mid hreg]
  simp only [execInst, updateIReg_same]

/-- Helper: evaluating the reordered block `mid ++ [FusedLoadF64(fdst, p, off)]`
    sets `fregs fdst = bitcastI2F ((execBlock env s mid).mem ⟨p, off⟩)`. -/
theorem sunk_block_freg_eq (env : ExecEnv) (s : State)
    (fdst : FReg) (p : Ptr) (off : Off) (mid : List Inst) :
    (execBlock env s (mid ++ [.fusedLoadF64 fdst p off])).fregs fdst =
    bitcastI2F ((execBlock env s mid).mem ⟨p, off⟩) := by
  rw [execBlock_append]
  simp only [execBlock, execInst, updateFReg_same]

/-- Helper: evaluating the unfused reordered block `mid ++ [Load(dst, p, off), BitcastI2F(fdst, dst)]`
    also sets `fregs fdst = bitcastI2F ((execBlock env s mid).mem ⟨p, off⟩)`. -/
theorem sunk_unfused_freg_eq (env : ExecEnv) (s : State)
    (dst : IReg) (fdst : FReg) (p : Ptr) (off : Off) (mid : List Inst) :
    (execBlock env s (mid ++ [.load dst p off, .bitcastI2F fdst dst])).fregs fdst =
    bitcastI2F ((execBlock env s mid).mem ⟨p, off⟩) := by
  rw [execBlock_append]
  simp only [execBlock, execInst, updateFReg_same, updateIReg_same]

/-- Zero initial state with all registers and memory initialized to 0. -/
def State.zero : State :=
  { iregs := fun _ => 0, fregs := fun _ => ⟨0⟩, mem := fun _ => 0, trace := [] }

/-- Necessity (completeness): If `mid` has an intervening hazard (`Call`, `Barrier`, or aliasing
    `Store`) and does not load from `(p, off)` to self-copy it back, then there exist `env` and `s`
    where sinking `Load(p, off)` to `BitcastI2F` violates observable equivalence. -/
theorem sink_load_to_bitcast_necessary
    (dst : IReg) (fdst : FReg) (p : Ptr) (off : Off) (mid : List Inst)
    (hreg : BlockDisjointIReg dst mid)
    (hnoload : BlockNoLoadAddr ⟨p, off⟩ mid)
    (hequiv : ∀ env s, ObsEquivExcept dst
      (execBlock env s (.load dst p off :: mid ++ [.bitcastI2F fdst dst]))
      (execBlock env s (mid ++ [.fusedLoadF64 fdst p off]))) :
    NoInterveningHazard ⟨p, off⟩ mid := by
  by_cases hok : NoInterveningHazard ⟨p, off⟩ mid
  · exact hok
  · exfalso
    obtain ⟨pre, u, post, hmid, hu, hpost⟩ := split_last_hazard ⟨p, off⟩ mid hok
    cases u with
    | load _ _ _ => exact hu trivial
    | bitcastI2F _ _ => exact hu trivial
    | fusedLoadF64 _ _ _ => exact hu trivial
    | aluImm _ _ _ => exact hu trivial
    | call fid =>
        -- Construct an environment where `Call fid` writes `1` to `⟨p, off⟩` while initial mem is `0`.
        let env : ExecEnv :=
          { callMem := fun f m => if f = fid then updateMem m ⟨p, off⟩ 1 else m
            barrierMem := fun m => m }
        let s := State.zero
        have hf := congrFun (hequiv env s).2.1 fdst
        rw [orig_block_freg_eq env s dst fdst p off mid hreg,
            sunk_block_freg_eq env s fdst p off mid] at hf
        have hw := bitcastI2F_injective hf
        have hsunk : (execBlock env s mid).mem ⟨p, off⟩ = 1 := by
          rw [hmid, execBlock_append, execBlock_cons]
          rw [execBlock_preserves_mem_of_noHazard env _ ⟨p, off⟩ post hpost]
          simp only [execInst, env, ite_true, updateMem_same]
        have horig : s.mem ⟨p, off⟩ = 0 := rfl
        rw [horig, hsunk] at hw
        dsimp only [Word] at hw
        omega
    | barrier =>
        -- Construct an environment where `Barrier` updates `⟨p, off⟩` to `1` while initial mem is `0`.
        let env : ExecEnv :=
          { callMem := fun _ m => m
            barrierMem := fun m => updateMem m ⟨p, off⟩ 1 }
        let s := State.zero
        have hf := congrFun (hequiv env s).2.1 fdst
        rw [orig_block_freg_eq env s dst fdst p off mid hreg,
            sunk_block_freg_eq env s fdst p off mid] at hf
        have hw := bitcastI2F_injective hf
        have hsunk : (execBlock env s mid).mem ⟨p, off⟩ = 1 := by
          rw [hmid, execBlock_append, execBlock_cons]
          rw [execBlock_preserves_mem_of_noHazard env _ ⟨p, off⟩ post hpost]
          simp only [execInst, env, updateMem_same]
        have horig : s.mem ⟨p, off⟩ = 0 := rfl
        rw [horig, hsunk] at hw
        dsimp only [Word] at hw
        omega
    | store p' off' valReg =>
        -- Since `u` is hazardous, `⟨p', off'⟩ = ⟨p, off⟩`.
        simp only [SafeInterveningInst] at hu
        have haddr : (⟨p', off'⟩ : Addr) = ⟨p, off⟩ := by
          by_cases hEq : (⟨p', off'⟩ : Addr) = ⟨p, off⟩
          · exact hEq
          · exact absurd hEq hu
        -- Compute the value `w` written by `store p' off' valReg` from `State.zero`.
        let w : Word := (execBlock ExecEnv.noop State.zero pre).iregs valReg
        -- Pick initial state `s` identical to `State.zero` except `s.mem ⟨p, off⟩ = w + 1`.
        let s : State := { State.zero with mem := updateMem State.zero.mem ⟨p, off⟩ (w + 1) }
        have hpre_noload : BlockNoLoadAddr ⟨p, off⟩ pre := by
          intro inst hmem
          apply hnoload inst
          rw [hmid]
          exact List.mem_append_left _ hmem
        have hiregs_eq :
            (execBlock ExecEnv.noop s pre).iregs = (execBlock ExecEnv.noop State.zero pre).iregs := by
          apply execBlock_noop_iregs_indep_of_mem_at s State.zero ⟨p, off⟩ pre hpre_noload rfl
          intro a ha
          exact updateMem_other State.zero.mem (w + 1) ha
        have hf := congrFun (hequiv ExecEnv.noop s).2.1 fdst
        rw [orig_block_freg_eq ExecEnv.noop s dst fdst p off mid hreg,
            sunk_block_freg_eq ExecEnv.noop s fdst p off mid] at hf
        have hw := bitcastI2F_injective hf
        have hsunk : (execBlock ExecEnv.noop s mid).mem ⟨p, off⟩ = w := by
          rw [hmid, execBlock_append, execBlock_cons]
          rw [execBlock_preserves_mem_of_noHazard ExecEnv.noop _ ⟨p, off⟩ post hpost]
          simp only [execInst, haddr, updateMem_same]
          exact congrFun hiregs_eq valReg
        have horig : s.mem ⟨p, off⟩ = w + 1 := updateMem_same State.zero.mem ⟨p, off⟩ (w + 1)
        rw [horig, hsunk] at hw
        dsimp only [Word] at hw
        omega

/-- **Main Theorem 1 (IF AND ONLY IF — Sinking `Load` to `BitcastI2F`)**:
    For any basic-block slice `mid` (with single-use `dst` and no self-copying load of `(p, off)`),
    sinking `Load(dst, p, off)` across `mid` and fusing it into `BitcastI2F(fdst, dst)` preserves
    observable semantics for all environments and states IF AND ONLY IF no intervening `Call`,
    `Barrier`, or aliasing `Store` occurs in `mid`. -/
theorem sink_load_to_bitcast_iff
    (dst : IReg) (fdst : FReg) (p : Ptr) (off : Off) (mid : List Inst)
    (hreg : BlockDisjointIReg dst mid)
    (hnoload : BlockNoLoadAddr ⟨p, off⟩ mid) :
    (∀ env s, ObsEquivExcept dst
      (execBlock env s (.load dst p off :: mid ++ [.bitcastI2F fdst dst]))
      (execBlock env s (mid ++ [.fusedLoadF64 fdst p off]))) ↔
    NoInterveningHazard ⟨p, off⟩ mid :=
  ⟨sink_load_to_bitcast_necessary dst fdst p off mid hreg hnoload,
   fun hsafe env s => sink_load_to_bitcast_sound env s dst fdst p off mid hsafe hreg⟩

/-- **Main Theorem 2 (IF AND ONLY IF — Hoisting `Load` across `mid`)**:
    Hoisting `Load(dst, p, off)` before `mid` (leaving `BitcastI2F(fdst, dst)` after `mid`)
    preserves full semantics for all environments and states IF AND ONLY IF no intervening
    `Call`, `Barrier`, or aliasing `Store` occurs in `mid`. -/
theorem hoist_load_past_mid_iff
    (dst : IReg) (fdst : FReg) (p : Ptr) (off : Off) (mid : List Inst)
    (hreg : BlockDisjointIReg dst mid)
    (hnoload : BlockNoLoadAddr ⟨p, off⟩ mid) :
    (∀ env s,
      execBlock env s (mid ++ [.load dst p off, .bitcastI2F fdst dst]) =
      execBlock env s (.load dst p off :: mid ++ [.bitcastI2F fdst dst])) ↔
    NoInterveningHazard ⟨p, off⟩ mid := by
  constructor
  · intro heq
    apply sink_load_to_bitcast_necessary dst fdst p off mid hreg hnoload
    intro env s
    rw [← heq env s]
    rw [execBlock_append, execBlock_append]
    exact load_bitcast_fuse_obsEquiv env (execBlock env s mid) dst fdst p off
  · intro hsafe env s
    exact hoist_load_past_mid_sound env s dst fdst p off mid hsafe hreg

/-- **Main Theorem 3 (IF AND ONLY IF — Single Intervening Instruction, Unconditional)**:
    For ANY single instruction `inst` not touching `dst`, sinking `Load(dst, p, off)` past `inst`
    to `BitcastI2F(fdst, dst)` preserves observable semantics for all `(env, s)` IF AND ONLY IF
    `inst` is not a `Call`, not a `Barrier`, and not a `Store` aliasing `(p, off)`.
    (No `BlockNoLoadAddr` side condition is needed for a single instruction!) -/
theorem single_inst_sink_iff
    (dst : IReg) (fdst : FReg) (p : Ptr) (off : Off) (inst : Inst)
    (hreg : InstDisjointIReg dst inst) :
    (∀ env s, ObsEquivExcept dst
      (execBlock env s [.load dst p off, inst, .bitcastI2F fdst dst])
      (execBlock env s [inst, .fusedLoadF64 fdst p off])) ↔
    SafeInterveningInst ⟨p, off⟩ inst := by
  constructor
  · intro hequiv
    by_cases hld : InstNoLoadAddr ⟨p, off⟩ inst
    · have hblock : NoInterveningHazard ⟨p, off⟩ [inst] := by
        apply sink_load_to_bitcast_necessary dst fdst p off [inst]
        · intro x hx
          rcases List.mem_singleton.mp hx with rfl
          exact hreg
        · intro x hx
          rcases List.mem_singleton.mp hx with rfl
          exact hld
        · exact hequiv
      exact hblock inst (List.mem_singleton_self inst)
    · -- Only `.load d p' off'` can fail `InstNoLoadAddr`, and `.load` is always `SafeInterveningInst`.
      cases inst with
      | load _ _ _ => trivial
      | store _ _ _ => exact absurd trivial hld
      | call _ => exact absurd trivial hld
      | barrier => exact absurd trivial hld
      | bitcastI2F _ _ => exact absurd trivial hld
      | fusedLoadF64 _ _ _ => exact absurd trivial hld
      | aluImm _ _ _ => exact absurd trivial hld
  · intro hsafe env s
    exact sink_load_to_bitcast_sound env s dst fdst p off [inst]
      (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hsafe)
      (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hreg)

/-! ============================================================================
    Part 4: Concrete B11 Counterexample & Positive/Negative Witnesses
    ============================================================================ -/

/-- Concrete B11 parameters: pointer `p = 1`, offset `16`, load dst `r0 = 0`, store val `r1 = 1`,
    float dst `f0 = 0`. -/
def b11Ptr : Ptr := 1
def b11Off : Off := 16
def b11Dst : IReg := 0
def b11ValReg : IReg := 1
def b11FDst : FReg := 0

/-- IEEE-754 bit patterns: `1.0` (`0x3FF0000000000000`) and `2.0` (`0x4000000000000000`). -/
def f64BitsOne : Word := 0x3FF0000000000000
def f64BitsTwo : Word := 0x4000000000000000

/-- Original B11 instruction sequence: `Load(r0, p, 16); Store(p, 16, r1); BitcastI2F(f0, r0)`. -/
def b11Orig : List Inst :=
  [ .load b11Dst b11Ptr b11Off
  , .store b11Ptr b11Off b11ValReg
  , .bitcastI2F b11FDst b11Dst ]

/-- Reordered B11 sequence (fused sunk load): `Store(p, 16, r1); FusedLoadF64(f0, p, 16)`. -/
def b11ReorderedFused : List Inst :=
  [ .store b11Ptr b11Off b11ValReg
  , .fusedLoadF64 b11FDst b11Ptr b11Off ]

/-- Reordered B11 sequence (unfused sunk load): `Store(p, 16, r1); Load(r0, p, 16); BitcastI2F(f0, r0)`. -/
def b11ReorderedUnfused : List Inst :=
  [ .store b11Ptr b11Off b11ValReg
  , .load b11Dst b11Ptr b11Off
  , .bitcastI2F b11FDst b11Dst ]

/-- Concrete B11 initial state: `mem[(p, 16)] = 1.0`, `r1 = 2.0`. -/
def b11InitState : State :=
  { iregs := updateIReg (fun _ => 0) b11ValReg f64BitsTwo
  , fregs := fun _ => ⟨0⟩
  , mem   := updateMem (fun _ => 0) ⟨b11Ptr, b11Off⟩ f64BitsOne
  , trace := [] }

/-- **Concrete B11 Counterexample Theorem (Fused)**:
    Reordering `Load(p, 16); Store(p, v, 16); BitcastI2F` into `Store(p, v, 16); FusedLoadF64(p, 16)`
    reads `2.0` instead of `1.0`, violating observable equivalence. -/
theorem b11_counterexample_unsound :
    ¬ ObsEquivExcept b11Dst
        (execBlock ExecEnv.noop b11InitState b11Orig)
        (execBlock ExecEnv.noop b11InitState b11ReorderedFused) := by
  intro heq
  have hf := congrFun heq.2.1 b11FDst
  have horig : (execBlock ExecEnv.noop b11InitState b11Orig).fregs b11FDst = ⟨f64BitsOne⟩ := by
    rfl
  have hreord :
      (execBlock ExecEnv.noop b11InitState b11ReorderedFused).fregs b11FDst = ⟨f64BitsTwo⟩ := by
    rfl
  rw [horig, hreord] at hf
  have hbits : f64BitsOne = f64BitsTwo := congrArg F64Bits.bits hf
  simp [f64BitsOne, f64BitsTwo] at hbits

/-- **Concrete B11 Counterexample Theorem (Unfused)**:
    Even without fusing `Load` + `BitcastI2F`, sinking `Load(p, 16)` past `Store(p, v, 16)`
    violates observable equivalence. -/
theorem b11_counterexample_unfused_unsound :
    ¬ ObsEquivExcept b11Dst
        (execBlock ExecEnv.noop b11InitState b11Orig)
        (execBlock ExecEnv.noop b11InitState b11ReorderedUnfused) := by
  intro heq
  have hf := congrFun heq.2.1 b11FDst
  have horig : (execBlock ExecEnv.noop b11InitState b11Orig).fregs b11FDst = ⟨f64BitsOne⟩ := by
    rfl
  have hreord :
      (execBlock ExecEnv.noop b11InitState b11ReorderedUnfused).fregs b11FDst = ⟨f64BitsTwo⟩ := by
    rfl
  rw [horig, hreord] at hf
  have hbits : f64BitsOne = f64BitsTwo := congrArg F64Bits.bits hf
  simp [f64BitsOne, f64BitsTwo] at hbits

/-- **Negative Witness (Intervening `Call`)**:
    `Load(p, 16); Call(fid); BitcastI2F` violates observable equivalence when reordered. -/
theorem intervening_call_unsound (fid : Nat) :
    ∃ env s, ¬ ObsEquivExcept b11Dst
      (execBlock env s [.load b11Dst b11Ptr b11Off, .call fid, .bitcastI2F b11FDst b11Dst])
      (execBlock env s [.call fid, .fusedLoadF64 b11FDst b11Ptr b11Off]) := by
  let env : ExecEnv :=
    { callMem := fun f m => if f = fid then updateMem m ⟨b11Ptr, b11Off⟩ f64BitsTwo else m
      barrierMem := fun m => m }
  refine ⟨env, b11InitState, ?_⟩
  intro heq
  have hf := congrFun heq.2.1 b11FDst
  simp only [execBlock, execInst, env, b11InitState, ite_true,
    updateFReg_same, updateIReg_same, updateMem_same] at hf
  have hbits : f64BitsOne = f64BitsTwo := congrArg F64Bits.bits hf
  simp [f64BitsOne, f64BitsTwo] at hbits

/-- **Negative Witness (Intervening `Barrier`)**:
    `Load(p, 16); Barrier; BitcastI2F` violates observable equivalence when reordered. -/
theorem intervening_barrier_unsound :
    ∃ env s, ¬ ObsEquivExcept b11Dst
      (execBlock env s [.load b11Dst b11Ptr b11Off, .barrier, .bitcastI2F b11FDst b11Dst])
      (execBlock env s [.barrier, .fusedLoadF64 b11FDst b11Ptr b11Off]) := by
  let env : ExecEnv :=
    { callMem := fun _ m => m
      barrierMem := fun m => updateMem m ⟨b11Ptr, b11Off⟩ f64BitsTwo }
  refine ⟨env, b11InitState, ?_⟩
  intro heq
  have hf := congrFun heq.2.1 b11FDst
  simp only [execBlock, execInst, env, b11InitState,
    updateFReg_same, updateIReg_same, updateMem_same] at hf
  have hbits : f64BitsOne = f64BitsTwo := congrArg F64Bits.bits hf
  simp [f64BitsOne, f64BitsTwo] at hbits

/-- **Positive Witness (Disjoint Offset)**:
    `Load(p, 16); Store(p, 24, v); BitcastI2F` IS sound to sink & fuse because `16 ≠ 24`. -/
theorem disjoint_offset_sink_sound (env : ExecEnv) (s : State) :
    ObsEquivExcept b11Dst
      (execBlock env s [.load b11Dst b11Ptr 16, .store b11Ptr 24 b11ValReg, .bitcastI2F b11FDst b11Dst])
      (execBlock env s [.store b11Ptr 24 b11ValReg, .fusedLoadF64 b11FDst b11Ptr 16]) := by
  apply (single_inst_sink_iff b11Dst b11FDst b11Ptr 16 (.store b11Ptr 24 b11ValReg)
    (by simp [InstDisjointIReg, b11Dst, b11ValReg])).mpr
  exact safeIntervening_store_of_noAlias (by decide)

/-- **Positive Witness (Disjoint Base Pointer)**:
    `Load(p, 16); Store(q, 16, v); BitcastI2F` IS sound to sink & fuse whenever `p ≠ q`. -/
theorem disjoint_base_sink_sound (env : ExecEnv) (s : State) (p q : Ptr) (hne : p ≠ q) :
    ObsEquivExcept b11Dst
      (execBlock env s [.load b11Dst p 16, .store q 16 b11ValReg, .bitcastI2F b11FDst b11Dst])
      (execBlock env s [.store q 16 b11ValReg, .fusedLoadF64 b11FDst p 16]) := by
  apply (single_inst_sink_iff b11Dst b11FDst p 16 (.store q 16 b11ValReg)
    (by simp [InstDisjointIReg, b11Dst, b11ValReg])).mpr
  intro heq
  exact hne (congrArg Addr.base heq).symm

end ZedVerify.Arm64LoadStoreAliasSound
