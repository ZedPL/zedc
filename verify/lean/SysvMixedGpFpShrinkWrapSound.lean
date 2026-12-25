/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (#303):
  SysV AMD64 Mixed GP/FP Parameter Rank Indexing & Shrink-Wrap Early-Return Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SysvMixedGpFpShrinkWrapSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) formally proving:

    Part 1 — SysV AMD64 Architectural Register Model & Parameter Classification
      - `ParamKind.gpr | ParamKind.xmm` classification
      - Exact x86-64 GPR encoding (`inst.REG`: `rax=0..r15=15`) and SysV AMD64
        argument register tables (`rdi, rsi, rdx, rcx, r8, r9` for GPR `< 6`;
        `xmm0..xmm7` for XMM `< 8`)
      - Injectivity of `sysvGprArgReg` (`< 6`) and `sysvXmmArgReg` (`< 8`)
      - Disjointness of SysV argument registers from `rax`, `r10`, and all
        SysV callee-saved registers (`rbx, rbp, rsp, r12..r15`)

    Part 2 — Separate `gprRank` (`< 6`) and `xmmRank` (`< 8`) Counters vs Raw `totalIdx`
      - Exact definitions of `gprRank`, `xmmRank`, `stackRank`, and `sw_sysv_param_rank`
      - Partition law: `gprRank ps i + xmmRank ps i = i` for `i ≤ ps.length`
      - Closed-form stack slot law: `stackRank ps i = (gprRank ps i - 6) + (xmmRank ps i - 8)`
      - Strict monotonicity within each register class and global ABI location injectivity
        (`i ≠ j → swSysvParamLoc ps i ≠ swSysvParamLoc ps j`)

    Part 3 — Explicit Counterexamples Where Raw `totalIdx` Miscompiles
      - Canonical mixed GP/FP counterexample `(.gpr, .gpr, .gpr, .xmm, .gpr)`:
        at parameter index `4`, raw `totalIdx = 4` maps to `r8` (`reg = 8`) whereas
        true `gprRank = 3` maps to `rcx` (`reg = 1`), with `r8 ≠ rcx`
      - Mixed XMM counterexample `(.gpr, .xmm)`: raw `totalIdx = 1 -> xmm1` vs `xmmRank = 0 -> xmm0`
      - Register-vs-stack boundary counterexample `(.gpr, .gpr, .gpr, .gpr, .gpr, .xmm, .gpr)`:
        raw `totalIdx = 6` falsely rejects as stack-passed whereas `gprRank = 5 -> r9`
      - Exact characterization: `gprRank ps i = i ↔ xmmRank ps i = 0`

    Part 4 — Universal Agreement: `sw_sysv_param_rank` = `emit_prologue_lean` = Caller Marshaling
      - Exact imperative loop model of `emit_prologue_lean` (`zed/backend/x64_full/lower_abi.zed`)
        including dead-parameter skipping (`need = false`)
      - Exact imperative loop model of `marshal_call_args` (`zed/backend/x64_full/lower_abi.zed`)
      - Universal agreement theorems over EVERY `ps : List ParamKind` and EVERY `i : Nat`:
        `sw_sysv_param_rank` agrees with `emit_prologue_lean` and `marshal_call_args` on
        every register-passed and stack-passed parameter

    Part 5 — Shrink-Wrap Early-Return Soundness (`shrink_wrap.zed` + `x64_shrink_ifconv_helpers.zed`)
      - x86-64 condition-code inversion (`cc ^^^ 1`) exact boolean negation for all 16 CCs
      - `sw_if_swap_cc` exact operand-swap semantics (`C cmp arg` <-> `arg swap(cmp) C`)
      - Parallel 2-word register return (`emit_word_rr_ret`, including `rax`/`rdx` swap via `r10`)
      - Full machine-state simulation:
        (a) Fast-path exactness: pre-prologue shrink-wrap prefix returns bit-identical
            `rax`/`rdx`/`xmm0` to the framed `emit_prologue_lean` + base-block execution
        (b) Slow-path transparency: when the guard is false, `cmp; j!cc slow` leaves all
            GPRs, XMMs, and stack slots completely untouched for `emit_prologue_lean`
        (c) Callee-saved & `rsp` preservation on the early-return path
        (d) Fail-closed negative controls for stack-passed GPR (`≥ 6`), stack-passed XMM (`≥ 8`),
            and end-to-end machine-state miscompilation witness on `(.gpr, .gpr, .gpr, .xmm, .gpr)`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SysvMixedGpFpShrinkWrapSound.lean
-/

namespace ZedVerify.SysvMixedGpFpShrinkWrapSound

/-! ============================================================================
    Section 1: SysV AMD64 Architectural Model & Parameter Classification
    ============================================================================ -/

/-- SysV AMD64 scalar parameter register class (`i64`/pointer -> GPR, `f64` -> XMM). -/
inductive ParamKind where
  | gpr
  | xmm
deriving DecidableEq, Repr

/-- Architectural x86-64 64-bit GPR encoding (`zed/backend/x64_full/inst.zed` `REG`). -/
abbrev GprReg := Fin 16

/-- Architectural x86-64 XMM register encoding (`xmm0`..`xmm15`). -/
abbrev XmmReg := Fin 16

/-- 64-bit machine word (integer value or IEEE-754 `f64` raw bits). -/
abbrev Word := BitVec 64

/-- Named x86-64 GPR constants matching `zed/backend/x64_full/inst.zed` `REG`. -/
def reg_rax : GprReg := ⟨0, by decide⟩
def reg_rcx : GprReg := ⟨1, by decide⟩
def reg_rdx : GprReg := ⟨2, by decide⟩
def reg_rbx : GprReg := ⟨3, by decide⟩
def reg_rsp : GprReg := ⟨4, by decide⟩
def reg_rbp : GprReg := ⟨5, by decide⟩
def reg_rsi : GprReg := ⟨6, by decide⟩
def reg_rdi : GprReg := ⟨7, by decide⟩
def reg_r8  : GprReg := ⟨8, by decide⟩
def reg_r9  : GprReg := ⟨9, by decide⟩
def reg_r10 : GprReg := ⟨10, by decide⟩
def reg_r11 : GprReg := ⟨11, by decide⟩
def reg_r12 : GprReg := ⟨12, by decide⟩
def reg_r13 : GprReg := ⟨13, by decide⟩
def reg_r14 : GprReg := ⟨14, by decide⟩
def reg_r15 : GprReg := ⟨15, by decide⟩

/-- Named XMM constants (`xmm0`..`xmm7` are SysV AMD64 argument registers). -/
def xmm0 : XmmReg := ⟨0, by decide⟩
def xmm1 : XmmReg := ⟨1, by decide⟩
def xmm2 : XmmReg := ⟨2, by decide⟩
def xmm3 : XmmReg := ⟨3, by decide⟩
def xmm4 : XmmReg := ⟨4, by decide⟩
def xmm5 : XmmReg := ⟨5, by decide⟩
def xmm6 : XmmReg := ⟨6, by decide⟩
def xmm7 : XmmReg := ⟨7, by decide⟩

/-- SysV AMD64 register-passed argument limits (`zed/backend/x64_full/x64_abi_consts.zed`). -/
abbrev SYSV_GPR_ARG_MAX : Nat := 6
abbrev SYSV_XMM_ARG_MAX : Nat := 8

/-- SysV AMD64 GPR argument register table (`ra_sysv_gpr_arg` in `ir.zed`):
    `0 -> rdi`, `1 -> rsi`, `2 -> rdx`, `3 -> rcx`, `4 -> r8`, `5 -> r9`. -/
def sysvGprArgReg : Nat → Option GprReg
  | 0 => some reg_rdi
  | 1 => some reg_rsi
  | 2 => some reg_rdx
  | 3 => some reg_rcx
  | 4 => some reg_r8
  | 5 => some reg_r9
  | _ => none

/-- SysV AMD64 XMM argument register table: `0..7 -> xmm0..xmm7`, `≥ 8 -> none`. -/
def sysvXmmArgReg (r : Nat) : Option XmmReg :=
  if h : r < SYSV_XMM_ARG_MAX then
    some ⟨r, by unfold SYSV_XMM_ARG_MAX at h; omega⟩
  else
    none

/-- Predicate identifying SysV AMD64 callee-saved GPRs (`rbx, rsp, rbp, r12..r15`). -/
def isCalleeSavedGpr (r : GprReg) : Bool :=
  r == reg_rbx || r == reg_rsp || r == reg_rbp ||
  r == reg_r12 || r == reg_r13 || r == reg_r14 || r == reg_r15

/-- Unified SysV AMD64 argument passing location (GPR, XMM, or caller stack slot). -/
inductive ArgLoc where
  | gprReg (r : GprReg)
  | xmmReg (x : XmmReg)
  | stack (slot : Nat)
deriving DecidableEq, Repr

theorem sysvGprArgReg_isSome_iff (r : Nat) :
    (sysvGprArgReg r).isSome = true ↔ r < SYSV_GPR_ARG_MAX := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [sysvGprArgReg, SYSV_GPR_ARG_MAX]
  | _ + 6 => simp [sysvGprArgReg, SYSV_GPR_ARG_MAX]

theorem sysvGprArgReg_none_iff (r : Nat) :
    sysvGprArgReg r = none ↔ r ≥ SYSV_GPR_ARG_MAX := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [sysvGprArgReg, SYSV_GPR_ARG_MAX]
  | _ + 6 => simp [sysvGprArgReg, SYSV_GPR_ARG_MAX]

theorem sysvGprArgReg_none_of_ge (r : Nat) (h : r ≥ SYSV_GPR_ARG_MAX) :
    sysvGprArgReg r = none :=
  (sysvGprArgReg_none_iff r).mpr h

theorem sysvXmmArgReg_isSome_iff (r : Nat) :
    (sysvXmmArgReg r).isSome = true ↔ r < SYSV_XMM_ARG_MAX := by
  unfold sysvXmmArgReg
  split <;> simp_all

theorem sysvXmmArgReg_none_iff (r : Nat) :
    sysvXmmArgReg r = none ↔ r ≥ SYSV_XMM_ARG_MAX := by
  unfold sysvXmmArgReg
  split
  · constructor
    · intro h; simp at h
    · intro h; omega
  · constructor
    · intro _; omega
    · intro _; rfl

theorem sysvXmmArgReg_none_of_ge (r : Nat) (h : r ≥ SYSV_XMM_ARG_MAX) :
    sysvXmmArgReg r = none :=
  (sysvXmmArgReg_none_iff r).mpr h

/-- `sysvGprArgReg` is injective on all register-passed GPR ranks (`< 6`). -/
theorem sysvGprArgReg_injective {r1 r2 : Nat} {g : GprReg}
    (h1 : sysvGprArgReg r1 = some g) (h2 : sysvGprArgReg r2 = some g) :
    r1 = r2 := by
  match r1, r2 with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
    simp [sysvGprArgReg, reg_rdi, reg_rsi, reg_rdx, reg_rcx, reg_r8, reg_r9] at h1 h2
    rw [← h1] at h2
    exact absurd h2 (by decide)
  | _ + 6, _ => simp [sysvGprArgReg] at h1
  | _, _ + 6 => simp [sysvGprArgReg] at h2

/-- `sysvXmmArgReg` is injective on all register-passed XMM ranks (`< 8`). -/
theorem sysvXmmArgReg_injective {r1 r2 : Nat} {x : XmmReg}
    (h1 : sysvXmmArgReg r1 = some x) (h2 : sysvXmmArgReg r2 = some x) :
    r1 = r2 := by
  unfold sysvXmmArgReg at h1 h2
  split at h1
  · split at h2
    · simp at h1 h2
      rw [← h1] at h2
      exact congrArg Fin.val h2 |>.symm
    · simp at h2
  · simp at h1

/-- No SysV AMD64 GPR argument register is callee-saved, `rax`, or `r10`. -/
theorem sysvGprArgReg_not_callee_saved {r : Nat} {g : GprReg}
    (h : sysvGprArgReg r = some g) :
    isCalleeSavedGpr g = false ∧ g ≠ reg_rax ∧ g ≠ reg_r10 := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp [sysvGprArgReg] at h
    subst h
    decide
  | _ + 6 => simp [sysvGprArgReg] at h

/-! ============================================================================
    Section 2: Separate `gprRank` / `xmmRank` / `stackRank` & `sw_sysv_param_rank`
    ============================================================================ -/

/-- Count of GPR parameters strictly before `totalIdx` in parameter list `ps`. -/
def gprRank (ps : List ParamKind) (totalIdx : Nat) : Nat :=
  (ps.take totalIdx).countP (fun k => k == ParamKind.gpr)

/-- Count of XMM parameters strictly before `totalIdx` in parameter list `ps`. -/
def xmmRank (ps : List ParamKind) (totalIdx : Nat) : Nat :=
  (ps.take totalIdx).countP (fun k => k == ParamKind.xmm)

/-- Class-specific SysV AMD64 parameter rank (`sw_sysv_param_rank`):
    returns `some (gprRank ps i)` for a GPR parameter, `some (xmmRank ps i)` for an
    XMM parameter, and `none` when `i` is out of bounds. -/
def sw_sysv_param_rank (ps : List ParamKind) (totalIdx : Nat) : Option Nat :=
  match ps[totalIdx]? with
  | some .gpr => some (gprRank ps totalIdx)
  | some .xmm => some (xmmRank ps totalIdx)
  | none => none

/-- Count of stack-overflow slots consumed by parameters strictly before `totalIdx`. -/
def stackRank (ps : List ParamKind) (totalIdx : Nat) : Nat :=
  (gprRank ps totalIdx - SYSV_GPR_ARG_MAX) + (xmmRank ps totalIdx - SYSV_XMM_ARG_MAX)

/-- Canonical SysV AMD64 location for parameter `totalIdx` using `sw_sysv_param_rank`. -/
def swSysvParamLoc (ps : List ParamKind) (totalIdx : Nat) : Option ArgLoc :=
  match ps[totalIdx]?, sw_sysv_param_rank ps totalIdx with
  | some .gpr, some rank =>
    match sysvGprArgReg rank with
    | some g => some (.gprReg g)
    | none => some (.stack (stackRank ps totalIdx))
  | some .xmm, some rank =>
    match sysvXmmArgReg rank with
    | some x => some (.xmmReg x)
    | none => some (.stack (stackRank ps totalIdx))
  | _, _ => none

/-- Register-only SysV AMD64 location used by shrink-wrap early-return detection:
    returns `some (.gprReg g)` / `some (.xmmReg x)` iff the parameter is register-passed,
    and fails closed (`none`) when stack-passed or out of bounds. -/
def swSysvRegOnlyLoc (ps : List ParamKind) (totalIdx : Nat) : Option ArgLoc :=
  match ps[totalIdx]?, sw_sysv_param_rank ps totalIdx with
  | some .gpr, some rank => (sysvGprArgReg rank).map ArgLoc.gprReg
  | some .xmm, some rank => (sysvXmmArgReg rank).map ArgLoc.xmmReg
  | _, _ => none

/-- Buggy raw-`totalIdx` register classifier (the pre-fix bug where `fn.imm` was passed
    directly to `ra_sysv_gpr_arg` / `xmm` without computing class-specific rank). -/
def rawTotalIdxRegOnlyLoc (ps : List ParamKind) (totalIdx : Nat) : Option ArgLoc :=
  match ps[totalIdx]? with
  | some .gpr => (sysvGprArgReg totalIdx).map ArgLoc.gprReg
  | some .xmm => (sysvXmmArgReg totalIdx).map ArgLoc.xmmReg
  | none => none

/-- Helper: `countP` of `gpr` and `xmm` partition the length of any `List ParamKind`. -/
theorem countP_gpr_add_xmm (xs : List ParamKind) :
    xs.countP (fun k => k == ParamKind.gpr) + xs.countP (fun k => k == ParamKind.xmm) = xs.length := by
  induction xs with
  | nil => rfl
  | cons k tl ih =>
    cases k <;> simp <;> omega

/-- Partition law: `gprRank ps i + xmmRank ps i = min i ps.length`. -/
theorem gprRank_add_xmmRank (ps : List ParamKind) (i : Nat) :
    gprRank ps i + xmmRank ps i = min i ps.length := by
  unfold gprRank xmmRank
  rw [countP_gpr_add_xmm, List.length_take]

/-- For every in-bounds index `i ≤ ps.length`, `gprRank ps i + xmmRank ps i = i`. -/
theorem gprRank_add_xmmRank_of_le (ps : List ParamKind) (i : Nat) (h : i ≤ ps.length) :
    gprRank ps i + xmmRank ps i = i := by
  rw [gprRank_add_xmmRank]
  omega

/-- Class-specific rank never exceeds `totalIdx`. -/
theorem gprRank_le_totalIdx (ps : List ParamKind) (i : Nat) : gprRank ps i ≤ i := by
  have h := gprRank_add_xmmRank ps i
  omega

theorem xmmRank_le_totalIdx (ps : List ParamKind) (i : Nat) : xmmRank ps i ≤ i := by
  have h := gprRank_add_xmmRank ps i
  omega

/-- Helper: `take (i + 1) = take i ++ [ps[i]]` when `i < ps.length`. -/
theorem take_succ_eq_append {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x tl ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.length_cons] at h
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      rw [ih j (by omega)]

/-- Step law for `gprRank`: increments by `1` iff `ps[i] = .gpr`. -/
theorem gprRank_succ (ps : List ParamKind) (i : Nat) (h : i < ps.length) :
    gprRank ps (i + 1) = gprRank ps i + if ps[i] = .gpr then 1 else 0 := by
  unfold gprRank
  rw [take_succ_eq_append ps i h, List.countP_append]
  cases hk : ps[i] <;> simp

/-- Step law for `xmmRank`: increments by `1` iff `ps[i] = .xmm`. -/
theorem xmmRank_succ (ps : List ParamKind) (i : Nat) (h : i < ps.length) :
    xmmRank ps (i + 1) = xmmRank ps i + if ps[i] = .xmm then 1 else 0 := by
  unfold xmmRank
  rw [take_succ_eq_append ps i h, List.countP_append]
  cases hk : ps[i] <;> simp

/-- Step law for `stackRank`: increments by `1` iff parameter `i` overflows its register class. -/
theorem stackRank_succ (ps : List ParamKind) (i : Nat) (h : i < ps.length) :
    stackRank ps (i + 1) = stackRank ps i +
      if (ps[i] = .gpr ∧ gprRank ps i ≥ SYSV_GPR_ARG_MAX) ∨
         (ps[i] = .xmm ∧ xmmRank ps i ≥ SYSV_XMM_ARG_MAX)
      then 1 else 0 := by
  unfold stackRank
  rw [gprRank_succ ps i h, xmmRank_succ ps i h]
  cases hk : ps[i] <;> simp <;> split <;> omega

/-- Monotonicity of `gprRank`, `xmmRank`, and `stackRank`. -/
theorem gprRank_mono (ps : List ParamKind) {i j : Nat} (hij : i ≤ j) (hj : j ≤ ps.length) :
    gprRank ps i ≤ gprRank ps j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact Nat.le_refl _
  | succ k ih =>
    by_cases hle : i ≤ k
    · have h1 := ih hle (by omega)
      have h2 := gprRank_succ ps k (by omega)
      omega
    · have hi : i = k + 1 := by omega
      subst hi; exact Nat.le_refl _

theorem xmmRank_mono (ps : List ParamKind) {i j : Nat} (hij : i ≤ j) (hj : j ≤ ps.length) :
    xmmRank ps i ≤ xmmRank ps j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact Nat.le_refl _
  | succ k ih =>
    by_cases hle : i ≤ k
    · have h1 := ih hle (by omega)
      have h2 := xmmRank_succ ps k (by omega)
      omega
    · have hi : i = k + 1 := by omega
      subst hi; exact Nat.le_refl _

theorem stackRank_mono (ps : List ParamKind) {i j : Nat} (hij : i ≤ j) (hj : j ≤ ps.length) :
    stackRank ps i ≤ stackRank ps j := by
  unfold stackRank
  have hg := gprRank_mono ps hij hj
  have hx := xmmRank_mono ps hij hj
  omega

/-- Strict monotonicity of `gprRank` between two GPR parameters (`i < j`). -/
theorem gprRank_strict_lt (ps : List ParamKind) {i j : Nat}
    (hij : i < j) (hj : j < ps.length) (hi : ps[i]'(by omega) = .gpr) :
    gprRank ps i < gprRank ps j := by
  have hstep := gprRank_succ ps i (by omega)
  rw [hi] at hstep
  simp at hstep
  have hmono := gprRank_mono ps (by omega : i + 1 ≤ j) (by omega)
  omega

/-- Strict monotonicity of `xmmRank` between two XMM parameters (`i < j`). -/
theorem xmmRank_strict_lt (ps : List ParamKind) {i j : Nat}
    (hij : i < j) (hj : j < ps.length) (hi : ps[i]'(by omega) = .xmm) :
    xmmRank ps i < xmmRank ps j := by
  have hstep := xmmRank_succ ps i (by omega)
  rw [hi] at hstep
  simp at hstep
  have hmono := xmmRank_mono ps (by omega : i + 1 ≤ j) (by omega)
  omega

/-- Strict monotonicity of `stackRank` whenever parameter `i < j` is stack-passed. -/
theorem stackRank_strict_lt (ps : List ParamKind) {i j : Nat}
    (hij : i < j) (hj : j < ps.length)
    (hov : (ps[i]'(by omega) = .gpr ∧ gprRank ps i ≥ SYSV_GPR_ARG_MAX) ∨
           (ps[i]'(by omega) = .xmm ∧ xmmRank ps i ≥ SYSV_XMM_ARG_MAX)) :
    stackRank ps i < stackRank ps j := by
  have hstep := stackRank_succ ps i (by omega)
  simp [hov] at hstep
  have hmono := stackRank_mono ps (by omega : i + 1 ≤ j) (by omega)
  omega

/-- **Global SysV AMD64 Location Injectivity (Zero-Aliasing Theorem)**:
    For ANY parameter list `ps` and ANY two distinct indices `i ≠ j` (`i, j < ps.length`),
    `swSysvParamLoc` assigns strictly distinct `ArgLoc`s. -/
theorem swSysvParamLoc_injective (ps : List ParamKind) {i j : Nat}
    (hi : i < ps.length) (hj : j < ps.length) (hne : i ≠ j) :
    swSysvParamLoc ps i ≠ swSysvParamLoc ps j := by
  suffices hlt : ∀ {a b : Nat}, a < b → b < ps.length →
      swSysvParamLoc ps a ≠ swSysvParamLoc ps b by
    cases Nat.lt_or_gt_of_ne hne with
    | inl h => exact hlt h hj
    | inr h => exact Ne.symm (hlt h hi)
  intro a b hab hb
  have ha : a < ps.length := by omega
  unfold swSysvParamLoc sw_sysv_param_rank
  rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
  cases hka : ps[a] <;> cases hkb : ps[b] <;> simp only []
  · -- both `.gpr`
    cases hga : sysvGprArgReg (gprRank ps a) with
    | some ra =>
      cases hgb : sysvGprArgReg (gprRank ps b) with
      | some rb =>
        intro heq
        simp at heq
        subst heq
        have hreq := sysvGprArgReg_injective hga hgb
        have hlt_r := gprRank_strict_lt ps hab hb hka
        omega
      | none => simp
    | none =>
      cases hgb : sysvGprArgReg (gprRank ps b) with
      | some rb => simp
      | none =>
        intro heq
        simp at heq
        have hov : gprRank ps a ≥ SYSV_GPR_ARG_MAX := (sysvGprArgReg_none_iff _).mp hga
        have hlt_s := stackRank_strict_lt ps hab hb (Or.inl ⟨hka, hov⟩)
        omega
  · -- `.gpr` vs `.xmm`
    cases hga : sysvGprArgReg (gprRank ps a) with
    | some ra =>
      cases hxb : sysvXmmArgReg (xmmRank ps b) <;> simp
    | none =>
      cases hxb : sysvXmmArgReg (xmmRank ps b) with
      | some xb => simp
      | none =>
        intro heq
        simp at heq
        have hov : gprRank ps a ≥ SYSV_GPR_ARG_MAX := (sysvGprArgReg_none_iff _).mp hga
        have hlt_s := stackRank_strict_lt ps hab hb (Or.inl ⟨hka, hov⟩)
        omega
  · -- `.xmm` vs `.gpr`
    cases hxa : sysvXmmArgReg (xmmRank ps a) with
    | some xa =>
      cases hgb : sysvGprArgReg (gprRank ps b) <;> simp
    | none =>
      cases hgb : sysvGprArgReg (gprRank ps b) with
      | some rb => simp
      | none =>
        intro heq
        simp at heq
        have hov : xmmRank ps a ≥ SYSV_XMM_ARG_MAX := (sysvXmmArgReg_none_iff _).mp hxa
        have hlt_s := stackRank_strict_lt ps hab hb (Or.inr ⟨hka, hov⟩)
        omega
  · -- both `.xmm`
    cases hxa : sysvXmmArgReg (xmmRank ps a) with
    | some xa =>
      cases hxb : sysvXmmArgReg (xmmRank ps b) with
      | some xb =>
        intro heq
        simp at heq
        subst heq
        have hreq := sysvXmmArgReg_injective hxa hxb
        have hlt_r := xmmRank_strict_lt ps hab hb hka
        omega
      | none => simp
    | none =>
      cases hxb : sysvXmmArgReg (xmmRank ps b) with
      | some xb => simp
      | none =>
        intro heq
        simp at heq
        have hov : xmmRank ps a ≥ SYSV_XMM_ARG_MAX := (sysvXmmArgReg_none_iff _).mp hxa
        have hlt_s := stackRank_strict_lt ps hab hb (Or.inr ⟨hka, hov⟩)
        omega

/-! ============================================================================
    Section 3: Counterexamples Where Raw `totalIdx` Miscompiles Mixed GP/FP Calls
    ============================================================================ -/

/-- Canonical mixed GP/FP signature: `(gpr, gpr, gpr, xmm, gpr)`.
    Parameter 4 (`totalIdx = 4`) is the 4th GPR (`gprRank = 3 -> rcx`), NOT `r8`! -/
def ceMixedGpFpParams : List ParamKind :=
  [.gpr, .gpr, .gpr, .xmm, .gpr]

/-- On `(gpr, gpr, gpr, xmm, gpr)` at index `4`:
    - `sw_sysv_param_rank` computes `gprRank = 3`, mapping to `rcx` (`reg = 1`).
    - Raw `totalIdx = 4` miscompiles to `r8` (`reg = 8`).
    - `rcx ≠ r8`, so raw `totalIdx` reads the wrong architectural register! -/
theorem counterexample_raw_totalIdx_miscompiles_gp_after_fp :
    sw_sysv_param_rank ceMixedGpFpParams 4 = some 3 ∧
    swSysvRegOnlyLoc ceMixedGpFpParams 4 = some (.gprReg reg_rcx) ∧
    rawTotalIdxRegOnlyLoc ceMixedGpFpParams 4 = some (.gprReg reg_r8) ∧
    swSysvRegOnlyLoc ceMixedGpFpParams 4 ≠ rawTotalIdxRegOnlyLoc ceMixedGpFpParams 4 := by
  decide

/-- Counterexample 2: `(gpr, xmm)` at index `1`:
    - `sw_sysv_param_rank` computes `xmmRank = 0`, mapping to `xmm0`.
    - Raw `totalIdx = 1` miscompiles to `xmm1`. -/
def ceGprThenXmmParams : List ParamKind := [.gpr, .xmm]

theorem counterexample_raw_totalIdx_miscompiles_fp_after_gp :
    sw_sysv_param_rank ceGprThenXmmParams 1 = some 0 ∧
    swSysvRegOnlyLoc ceGprThenXmmParams 1 = some (.xmmReg xmm0) ∧
    rawTotalIdxRegOnlyLoc ceGprThenXmmParams 1 = some (.xmmReg xmm1) ∧
    swSysvRegOnlyLoc ceGprThenXmmParams 1 ≠ rawTotalIdxRegOnlyLoc ceGprThenXmmParams 1 := by
  decide

/-- Counterexample 3: `(gpr, gpr, gpr, gpr, gpr, xmm, gpr)` at index `6`:
    - `sw_sysv_param_rank` computes `gprRank = 5`, mapping to register `r9`.
    - Raw `totalIdx = 6` falsely treats parameter `6` as stack-passed (`none`). -/
def ceBoundaryParams : List ParamKind :=
  [.gpr, .gpr, .gpr, .gpr, .gpr, .xmm, .gpr]

theorem counterexample_raw_totalIdx_false_stack_reject :
    sw_sysv_param_rank ceBoundaryParams 6 = some 5 ∧
    swSysvRegOnlyLoc ceBoundaryParams 6 = some (.gprReg reg_r9) ∧
    rawTotalIdxRegOnlyLoc ceBoundaryParams 6 = none ∧
    swSysvRegOnlyLoc ceBoundaryParams 6 ≠ rawTotalIdxRegOnlyLoc ceBoundaryParams 6 := by
  decide

/-- Exact characterization of when raw `totalIdx` happens to agree with `sw_sysv_param_rank`:
    for a GPR parameter at `i`, `gprRank ps i = i` iff there are zero XMM parameters before `i`. -/
theorem gprRank_eq_totalIdx_iff_no_prior_xmm (ps : List ParamKind) (i : Nat) (h : i ≤ ps.length) :
    gprRank ps i = i ↔ xmmRank ps i = 0 := by
  have hp := gprRank_add_xmmRank_of_le ps i h
  omega

/-- Symmetrically, for an XMM parameter at `i`, `xmmRank ps i = i` iff zero GPR params precede it. -/
theorem xmmRank_eq_totalIdx_iff_no_prior_gpr (ps : List ParamKind) (i : Nat) (h : i ≤ ps.length) :
    xmmRank ps i = i ↔ gprRank ps i = 0 := by
  have hp := gprRank_add_xmmRank_of_le ps i h
  omega

/-! ============================================================================
    Section 4: Exact Agreement with `emit_prologue_lean` & Caller Marshaling
    ============================================================================ -/

/-- Reverse-list induction principle (zero-import `Init`-only helper). -/
theorem list_reverse_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ (xs : List α) (x : α), P xs → P (xs ++ [x])) :
    ∀ xs : List α, P xs := by
  intro xs
  suffices h : ∀ (n : Nat) (ys : List α), ys.length = n → P ys from h xs.length xs rfl
  intro n
  induction n with
  | zero =>
    intro ys hlen
    cases ys with
    | nil => exact hnil
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro ys hlen
    match hrev : ys.reverse with
    | [] =>
      have hnil_ys : ys = [] := by
        have h1 := congrArg List.length hrev
        simp at h1
        exact h1
      subst hnil_ys
      simp at hlen
    | x :: revPref =>
      have hys : ys = revPref.reverse ++ [x] := by
        have h1 := congrArg List.reverse hrev
        simp [List.reverse_reverse] at h1
        exact h1
      have hplen : revPref.reverse.length = k := by
        have h1 := congrArg List.length hys
        simp [List.length_reverse] at h1
        rw [List.length_reverse]
        omega
      rw [hys]
      exact hsnoc revPref.reverse x (ih revPref.reverse hplen)

/-- Imperative loop state shared by `emit_prologue_lean` (`lower_abi.zed` lines 64–99)
    and `marshal_call_args` (`lower_abi.zed` lines 179–245). -/
structure AbiScanState where
  gIdx   : Nat
  xIdx   : Nat
  stkIdx : Nat
  locs   : List ArgLoc
deriving DecidableEq, Repr

/-- Single step of `emit_prologue_lean` when encountering an `IR_PARAM` of class `k`.
    Matches `zed/backend/x64_full/lower_abi.zed` lines 77–97 verbatim. -/
def prologueStepParam (st : AbiScanState) (k : ParamKind) : AbiScanState :=
  match k with
  | .xmm =>
    let loc :=
      match sysvXmmArgReg st.xIdx with
      | some x => ArgLoc.xmmReg x
      | none => ArgLoc.stack st.stkIdx
    let stk' := st.stkIdx + if st.xIdx ≥ SYSV_XMM_ARG_MAX then 1 else 0
    { gIdx := st.gIdx, xIdx := st.xIdx + 1, stkIdx := stk', locs := st.locs ++ [loc] }
  | .gpr =>
    let loc :=
      match sysvGprArgReg st.gIdx with
      | some g => ArgLoc.gprReg g
      | none => ArgLoc.stack st.stkIdx
    let stk' := st.stkIdx + if st.gIdx ≥ SYSV_GPR_ARG_MAX then 1 else 0
    { gIdx := st.gIdx + 1, xIdx := st.xIdx, stkIdx := stk', locs := st.locs ++ [loc] }

/-- Full `emit_prologue_lean` parameter-classification loop over `ps : List ParamKind`. -/
def emitPrologueLeanScan (ps : List ParamKind) : AbiScanState :=
  ps.foldl prologueStepParam { gIdx := 0, xIdx := 0, stkIdx := 0, locs := [] }

/-- Parameter source location assigned by `emit_prologue_lean` to parameter `i`. -/
def emitPrologueLeanLoc (ps : List ParamKind) (i : Nat) : Option ArgLoc :=
  (emitPrologueLeanScan ps).locs[i]?

/-- Single step of caller argument marshaling (`marshal_call_args` in `lower_abi.zed`
    lines 196–244). Places argument `k` into SysV GPR (`gIdx < 6`), XMM (`xIdx < 8`),
    or caller outgoing stack slot `stkIdx * 8`. -/
def callerMarshalStep (st : AbiScanState) (k : ParamKind) : AbiScanState :=
  match k with
  | .xmm =>
    if h : st.xIdx < SYSV_XMM_ARG_MAX then
      { gIdx := st.gIdx
        xIdx := st.xIdx + 1
        stkIdx := st.stkIdx
        locs := st.locs ++ [ArgLoc.xmmReg ⟨st.xIdx, by unfold SYSV_XMM_ARG_MAX at h; omega⟩] }
    else
      { gIdx := st.gIdx
        xIdx := st.xIdx + 1
        stkIdx := st.stkIdx + 1
        locs := st.locs ++ [ArgLoc.stack st.stkIdx] }
  | .gpr =>
    match sysvGprArgReg st.gIdx with
    | some g =>
      { gIdx := st.gIdx + 1
        xIdx := st.xIdx
        stkIdx := st.stkIdx
        locs := st.locs ++ [ArgLoc.gprReg g] }
    | none =>
      { gIdx := st.gIdx + 1
        xIdx := st.xIdx
        stkIdx := st.stkIdx + 1
        locs := st.locs ++ [ArgLoc.stack st.stkIdx] }

/-- Full `marshal_call_args` loop over `ps : List ParamKind`. -/
def marshalCallArgsScan (ps : List ParamKind) : AbiScanState :=
  ps.foldl callerMarshalStep { gIdx := 0, xIdx := 0, stkIdx := 0, locs := [] }

/-- Argument destination location written by caller `marshal_call_args` for argument `i`. -/
def callerMarshalLoc (ps : List ParamKind) (i : Nat) : Option ArgLoc :=
  (marshalCallArgsScan ps).locs[i]?

/-- Step-for-step identity: `callerMarshalStep` and `prologueStepParam` are identical! -/
theorem callerMarshalStep_eq_prologueStepParam (st : AbiScanState) (k : ParamKind) :
    callerMarshalStep st k = prologueStepParam st k := by
  cases k with
  | xmm =>
    unfold callerMarshalStep prologueStepParam sysvXmmArgReg
    by_cases h : st.xIdx < SYSV_XMM_ARG_MAX
    · have hge : ¬ (st.xIdx ≥ SYSV_XMM_ARG_MAX) := by omega
      simp [h, hge]
    · have hge : st.xIdx ≥ SYSV_XMM_ARG_MAX := by omega
      simp [h, hge]
  | gpr =>
    unfold callerMarshalStep prologueStepParam
    cases hg : sysvGprArgReg st.gIdx with
    | some g =>
      have hlt : st.gIdx < SYSV_GPR_ARG_MAX :=
        (sysvGprArgReg_isSome_iff st.gIdx).mp (by rw [hg]; rfl)
      have hge : ¬ (st.gIdx ≥ SYSV_GPR_ARG_MAX) := by omega
      simp [hge]
    | none =>
      have hge : st.gIdx ≥ SYSV_GPR_ARG_MAX := (sysvGprArgReg_none_iff st.gIdx).mp hg
      simp [hge]

/-- Whole-scan identity: `marshalCallArgsScan ps = emitPrologueLeanScan ps` for every `ps`. -/
theorem marshalCallArgsScan_eq_emitPrologueLeanScan (ps : List ParamKind) :
    marshalCallArgsScan ps = emitPrologueLeanScan ps := by
  unfold marshalCallArgsScan emitPrologueLeanScan
  have hfun : callerMarshalStep = prologueStepParam := by
    funext st k
    exact callerMarshalStep_eq_prologueStepParam st k
  rw [hfun]

/-- Core loop invariant for `emitPrologueLeanScan`: after scanning any prefix `ps`,
    - `gIdx = gprRank ps ps.length`
    - `xIdx = xmmRank ps ps.length`
    - `stkIdx = stackRank ps ps.length`
    - `locs.length = ps.length`
    - For every `i < ps.length`, `locs[i]? = swSysvParamLoc ps i`. -/
theorem emitPrologueLeanScan_invariant (ps : List ParamKind) :
    (emitPrologueLeanScan ps).gIdx = gprRank ps ps.length ∧
    (emitPrologueLeanScan ps).xIdx = xmmRank ps ps.length ∧
    (emitPrologueLeanScan ps).stkIdx = stackRank ps ps.length ∧
    (emitPrologueLeanScan ps).locs.length = ps.length ∧
    ∀ i, i < ps.length → (emitPrologueLeanScan ps).locs[i]? = swSysvParamLoc ps i := by
  refine list_reverse_ind (P := fun ps =>
    (emitPrologueLeanScan ps).gIdx = gprRank ps ps.length ∧
    (emitPrologueLeanScan ps).xIdx = xmmRank ps ps.length ∧
    (emitPrologueLeanScan ps).stkIdx = stackRank ps ps.length ∧
    (emitPrologueLeanScan ps).locs.length = ps.length ∧
    ∀ i, i < ps.length → (emitPrologueLeanScan ps).locs[i]? = swSysvParamLoc ps i) ?_ ?_ ps
  · simp [emitPrologueLeanScan, gprRank, xmmRank, stackRank]
  · intro pref k ih
    have hfold :
        emitPrologueLeanScan (pref ++ [k]) =
        prologueStepParam (emitPrologueLeanScan pref) k := by
      simp [emitPrologueLeanScan, List.foldl_append]
    rcases ih with ⟨hg, hx, hstk, hlen, hlocs⟩
    have htake_pref : (pref ++ [k]).take pref.length = pref := by
      simp
    have hg_pref : gprRank (pref ++ [k]) pref.length = gprRank pref pref.length := by
      unfold gprRank; rw [htake_pref]; simp
    have hx_pref : xmmRank (pref ++ [k]) pref.length = xmmRank pref pref.length := by
      unfold xmmRank; rw [htake_pref]; simp
    have hstk_pref : stackRank (pref ++ [k]) pref.length = stackRank pref pref.length := by
      unfold stackRank; rw [hg_pref, hx_pref]
    have hlen_full : (pref ++ [k]).length = pref.length + 1 := by simp
    have hlast_elem : (pref ++ [k])[pref.length]'(by omega) = k := by simp
    rw [hfold]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen_full, gprRank_succ (pref ++ [k]) pref.length (by omega), hlast_elem, hg_pref]
      cases k <;> simp [prologueStepParam, hg]
    · rw [hlen_full, xmmRank_succ (pref ++ [k]) pref.length (by omega), hlast_elem, hx_pref]
      cases k <;> simp [prologueStepParam, hx]
    · rw [hlen_full, stackRank_succ (pref ++ [k]) pref.length (by omega), hlast_elem,
          hg_pref, hx_pref, hstk_pref]
      cases k <;> simp [prologueStepParam, hg, hx, hstk]
    · cases k <;> simp [prologueStepParam, hlen]
    · intro i hi
      rw [hlen_full] at hi
      by_cases hilt : i < pref.length
      · have hloc_i : (prologueStepParam (emitPrologueLeanScan pref) k).locs[i]? =
            (emitPrologueLeanScan pref).locs[i]? := by
          cases k <;> simp [prologueStepParam,
            List.getElem?_append_left (by omega : i < (emitPrologueLeanScan pref).locs.length)]
        rw [hloc_i, hlocs i hilt]
        have htake_i : (pref ++ [k]).take i = pref.take i := by
          rw [List.take_append_of_le_length (by omega)]
        have hget_i : (pref ++ [k])[i]? = pref[i]? := by
          rw [List.getElem?_append_left hilt]
        unfold swSysvParamLoc sw_sysv_param_rank gprRank xmmRank stackRank
        simp [htake_i, hget_i, gprRank, xmmRank]
      · have hieq : i = pref.length := by omega
        subst hieq
        have hloc_last : (prologueStepParam (emitPrologueLeanScan pref) k).locs[pref.length]? =
            match k with
            | .xmm =>
              match sysvXmmArgReg (emitPrologueLeanScan pref).xIdx with
              | some x => some (.xmmReg x)
              | none => some (.stack (emitPrologueLeanScan pref).stkIdx)
            | .gpr =>
              match sysvGprArgReg (emitPrologueLeanScan pref).gIdx with
              | some g => some (.gprReg g)
              | none => some (.stack (emitPrologueLeanScan pref).stkIdx) := by
          cases k <;> simp [prologueStepParam, hlen] <;> split <;> rfl
        rw [hloc_last, hg, hx, hstk]
        unfold swSysvParamLoc sw_sysv_param_rank
        rw [List.getElem?_eq_getElem (by omega : pref.length < (pref ++ [k]).length),
            hlast_elem, hg_pref, hx_pref, hstk_pref]
        cases k <;> simp

/-- **Master Theorem 1 (`sw_sysv_param_rank` agrees with `emit_prologue_lean`)**:
    For EVERY parameter list `ps` and EVERY index `i`, `swSysvParamLoc ps i` equals
    `emitPrologueLeanLoc ps i` identically! -/
theorem sw_sysv_param_rank_agrees_with_emit_prologue_lean (ps : List ParamKind) (i : Nat) :
    swSysvParamLoc ps i = emitPrologueLeanLoc ps i := by
  by_cases hi : i < ps.length
  · exact ((emitPrologueLeanScan_invariant ps).2.2.2.2 i hi).symm
  · have hlen := (emitPrologueLeanScan_invariant ps).2.2.2.1
    unfold swSysvParamLoc sw_sysv_param_rank emitPrologueLeanLoc
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- **Master Theorem 2 (`sw_sysv_param_rank` agrees with caller argument placement)**:
    For EVERY parameter list `ps` and EVERY index `i`, `swSysvParamLoc ps i` equals
    `callerMarshalLoc ps i` identically! -/
theorem sw_sysv_param_rank_agrees_with_caller (ps : List ParamKind) (i : Nat) :
    swSysvParamLoc ps i = callerMarshalLoc ps i := by
  unfold callerMarshalLoc
  rw [marshalCallArgsScan_eq_emitPrologueLeanScan]
  exact sw_sysv_param_rank_agrees_with_emit_prologue_lean ps i

/-- **Master Theorem 3 (Register-Passed Shrink-Wrap Agreement)**:
    Whenever `swSysvRegOnlyLoc ps i = some loc`, both `emit_prologue_lean` and
    `marshal_call_args` place parameter `i` at the exact same architectural register `loc`. -/
theorem sw_sysv_reg_only_agrees_prologue_and_caller (ps : List ParamKind) (i : Nat) (loc : ArgLoc)
    (h : swSysvRegOnlyLoc ps i = some loc) :
    emitPrologueLeanLoc ps i = some loc ∧ callerMarshalLoc ps i = some loc := by
  have hfull : swSysvParamLoc ps i = some loc := by
    unfold swSysvRegOnlyLoc at h
    unfold swSysvParamLoc
    cases hget : ps[i]? <;> cases hrank : sw_sysv_param_rank ps i <;> simp [hget, hrank] at h ⊢
    · cases ‹ParamKind› with
      | gpr =>
        cases hg : sysvGprArgReg ‹Nat› with
        | some g => simp [hg] at h ⊢; exact h
        | none => simp [hg] at h
      | xmm =>
        cases hx : sysvXmmArgReg ‹Nat› with
        | some x => simp [hx] at h ⊢; exact h
        | none => simp [hx] at h
  rw [← sw_sysv_param_rank_agrees_with_emit_prologue_lean,
      ← sw_sysv_param_rank_agrees_with_caller]
  exact ⟨hfull, hfull⟩

/-- **Dead-Parameter Skipping Invariance in `emit_prologue_lean`**:
    In `lower_abi.zed` lines 75–97, `emit_prologue_lean` may skip emitting a move for
    dead non-`@cryptosafe` parameters (`need = false`), yet unconditionally increments
    `g_idx`, `x_idx`, and `stk_idx`. Every live parameter receives the exact same `ArgLoc`. -/
structure LeanPrologueState where
  gIdx    : Nat
  xIdx    : Nat
  stkIdx  : Nat
  emitted : List (Option ArgLoc)
deriving DecidableEq, Repr

def emitPrologueLeanStepFiltered (st : LeanPrologueState) (entry : ParamKind × Bool) :
    LeanPrologueState :=
  let (k, need) := entry
  match k with
  | .xmm =>
    let loc :=
      match sysvXmmArgReg st.xIdx with
      | some x => ArgLoc.xmmReg x
      | none => ArgLoc.stack st.stkIdx
    let stk' := st.stkIdx + if st.xIdx ≥ SYSV_XMM_ARG_MAX then 1 else 0
    { gIdx := st.gIdx
      xIdx := st.xIdx + 1
      stkIdx := stk'
      emitted := st.emitted ++ [if need then some loc else none] }
  | .gpr =>
    let loc :=
      match sysvGprArgReg st.gIdx with
      | some g => ArgLoc.gprReg g
      | none => ArgLoc.stack st.stkIdx
    let stk' := st.stkIdx + if st.gIdx ≥ SYSV_GPR_ARG_MAX then 1 else 0
    { gIdx := st.gIdx + 1
      xIdx := st.xIdx
      stkIdx := stk'
      emitted := st.emitted ++ [if need then some loc else none] }

def emitPrologueLeanFiltered (entries : List (ParamKind × Bool)) : LeanPrologueState :=
  entries.foldl emitPrologueLeanStepFiltered { gIdx := 0, xIdx := 0, stkIdx := 0, emitted := [] }

theorem emitPrologueLeanFiltered_preserves_abi_numbering (entries : List (ParamKind × Bool)) :
    (emitPrologueLeanFiltered entries).gIdx = (emitPrologueLeanScan (entries.map Prod.fst)).gIdx ∧
    (emitPrologueLeanFiltered entries).xIdx = (emitPrologueLeanScan (entries.map Prod.fst)).xIdx ∧
    (emitPrologueLeanFiltered entries).stkIdx = (emitPrologueLeanScan (entries.map Prod.fst)).stkIdx ∧
    (emitPrologueLeanFiltered entries).emitted.length = entries.length ∧
    ∀ i (h : i < entries.length),
      (emitPrologueLeanFiltered entries).emitted[i]? =
        if entries[i].2 then some (emitPrologueLeanScan (entries.map Prod.fst)).locs[i]? else some none := by
  refine list_reverse_ind (P := fun entries =>
    (emitPrologueLeanFiltered entries).gIdx = (emitPrologueLeanScan (entries.map Prod.fst)).gIdx ∧
    (emitPrologueLeanFiltered entries).xIdx = (emitPrologueLeanScan (entries.map Prod.fst)).xIdx ∧
    (emitPrologueLeanFiltered entries).stkIdx = (emitPrologueLeanScan (entries.map Prod.fst)).stkIdx ∧
    (emitPrologueLeanFiltered entries).emitted.length = entries.length ∧
    ∀ i (h : i < entries.length),
      (emitPrologueLeanFiltered entries).emitted[i]? =
        if entries[i].2 then some (emitPrologueLeanScan (entries.map Prod.fst)).locs[i]? else some none) ?_ ?_ entries
  · simp [emitPrologueLeanFiltered, emitPrologueLeanScan]
  · intro pref e ih
    rcases e with ⟨k, need⟩
    rcases ih with ⟨hg, hx, hstk, hlen, hemit⟩
    have hF : emitPrologueLeanFiltered (pref ++ [(k, need)]) =
        emitPrologueLeanStepFiltered (emitPrologueLeanFiltered pref) (k, need) := by
      simp [emitPrologueLeanFiltered, List.foldl_append]
    have hA : emitPrologueLeanScan ((pref ++ [(k, need)]).map Prod.fst) =
        prologueStepParam (emitPrologueLeanScan (pref.map Prod.fst)) k := by
      simp [emitPrologueLeanScan, List.map_append, List.foldl_append]
    have hAlen : (emitPrologueLeanScan (pref.map Prod.fst)).locs.length = pref.length := by
      have h := (emitPrologueLeanScan_invariant (pref.map Prod.fst)).2.2.2.1
      simpa using h
    rw [hF, hA]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases k <;> simp [emitPrologueLeanStepFiltered, prologueStepParam, hg]
    · cases k <;> simp [emitPrologueLeanStepFiltered, prologueStepParam, hx]
    · cases k <;> simp [emitPrologueLeanStepFiltered, prologueStepParam, hg, hx, hstk]
    · cases k <;> simp [emitPrologueLeanStepFiltered, hlen]
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i < pref.length
      · have hleftF :
            (emitPrologueLeanStepFiltered (emitPrologueLeanFiltered pref) (k, need)).emitted[i]? =
            (emitPrologueLeanFiltered pref).emitted[i]? := by
          cases k <;> simp [emitPrologueLeanStepFiltered,
            List.getElem?_append_left (by omega : i < (emitPrologueLeanFiltered pref).emitted.length)]
        have hleftA :
            (prologueStepParam (emitPrologueLeanScan (pref.map Prod.fst)) k).locs[i]? =
            (emitPrologueLeanScan (pref.map Prod.fst)).locs[i]? := by
          cases k <;> simp [prologueStepParam,
            List.getElem?_append_left (by omega : i < (emitPrologueLeanScan (pref.map Prod.fst)).locs.length)]
        have hget : (pref ++ [(k, need)])[i] = pref[i] := by
          simp [List.getElem_append_left hilt]
        rw [hleftF, hleftA, hget]
        exact hemit i hilt
      · have hieq : i = pref.length := by omega
        subst hieq
        have hget : (pref ++ [(k, need)])[pref.length] = (k, need) := by simp
        rw [hget]
        cases k <;> cases need <;>
          simp [emitPrologueLeanStepFiltered, prologueStepParam, hg, hx, hstk, hlen, hAlen]

/-! ============================================================================
    Section 5: Shrink-Wrap Early-Return Machine Semantics & Soundness
    ============================================================================ -/

/-- x86-64 condition codes (`zed/backend/x64_full/inst.zed` `CC`, 0..15). -/
abbrev X64CC := Fin 16

/-- Evaluate an x86-64 `cmp a, b` condition code (by numeric index `0..15`) on 64-bit operands. -/
def evalCmpCCVal (v : Nat) (a b : Word) : Bool :=
  match v with
  | 0  => false                              -- o
  | 1  => true                               -- no
  | 2  => decide (a.toNat < b.toNat)         -- b  (unsigned <)
  | 3  => decide (b.toNat ≤ a.toNat)         -- ae (unsigned ≥)
  | 4  => decide (a = b)                     -- e  (=)
  | 5  => decide (a ≠ b)                     -- ne (≠)
  | 6  => decide (a.toNat ≤ b.toNat)         -- be (unsigned ≤)
  | 7  => decide (b.toNat < a.toNat)         -- a  (unsigned >)
  | 8  => (a - b).msb                        -- s  (sign bit)
  | 9  => !((a - b).msb)                     -- ns
  | 10 => false                              -- p
  | 11 => true                               -- np
  | 12 => decide (a.toInt < b.toInt)         -- l  (signed <)
  | 13 => decide (b.toInt ≤ a.toInt)         -- ge (signed ≥)
  | 14 => decide (a.toInt ≤ b.toInt)         -- le (signed ≤)
  | _  => decide (b.toInt < a.toInt)         -- g  (signed >)

/-- Evaluate an x86-64 `cmp a, b` condition code on 64-bit operands `a, b`. -/
def evalCmpCC (cc : X64CC) (a b : Word) : Bool :=
  evalCmpCCVal cc.val a b

/-- Helper bound for bit-0 XOR on `0..15`. -/
theorem xor1_lt_16 (v : Nat) (hv : v < 16) : v ^^^ 1 < 16 := by
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

/-- Bit-0 condition-code inversion (`bitXor(cc, 1)` in `shrink_wrap.zed` / `x64_shrink_ifconv_helpers.zed`). -/
def invCC (cc : X64CC) : X64CC :=
  ⟨cc.val ^^^ 1, xor1_lt_16 cc.val cc.isLt⟩

/-- **Condition-Code Inversion Soundness**:
    For ALL 16 x86-64 condition codes and ALL 64-bit operands `a, b`,
    `evalCmpCC (invCC cc) a b = !evalCmpCC cc a b`. -/
theorem evalCmpCC_invCC (cc : X64CC) (a b : Word) :
    evalCmpCC (invCC cc) a b = !(evalCmpCC cc a b) := by
  rcases cc with ⟨v, hv⟩
  match v with
  | 0 => simp [evalCmpCC, evalCmpCCVal, invCC, show (0 ^^^ 1 : Nat) = 1 by decide]
  | 1 => simp [evalCmpCC, evalCmpCCVal, invCC, show (1 ^^^ 1 : Nat) = 0 by decide]
  | 10 => simp only [evalCmpCC, invCC, show (10 ^^^ 1 : Nat) = 11 by decide]; rfl
  | 11 => simp only [evalCmpCC, invCC, show (11 ^^^ 1 : Nat) = 10 by decide]; rfl
  | 8 =>
    simp only [evalCmpCC, invCC, show (8 ^^^ 1 : Nat) = 9 by decide]
    rfl
  | 9 =>
    simp only [evalCmpCC, invCC, show (9 ^^^ 1 : Nat) = 8 by decide]
    change (a - b).msb = !(!(a - b).msb)
    cases (a - b).msb <;> rfl
  | 2 | 3 =>
    simp only [evalCmpCC, invCC]
    change evalCmpCCVal _ a b = !(evalCmpCCVal _ a b)
    simp only [evalCmpCCVal]
    by_cases h : a.toNat < b.toNat
    · have hle : ¬ (b.toNat ≤ a.toNat) := by omega
      simp [h, hle]
    · have hle : b.toNat ≤ a.toNat := by omega
      simp [h, hle]
  | 4 | 5 =>
    simp only [evalCmpCC, invCC]
    change evalCmpCCVal _ a b = !(evalCmpCCVal _ a b)
    simp only [evalCmpCCVal]
    by_cases h : a = b <;> simp [h]
  | 6 | 7 =>
    simp only [evalCmpCC, invCC]
    change evalCmpCCVal _ a b = !(evalCmpCCVal _ a b)
    simp only [evalCmpCCVal]
    by_cases h : b.toNat < a.toNat
    · have hle : ¬ (a.toNat ≤ b.toNat) := by omega
      simp [h, hle]
    · have hle : a.toNat ≤ b.toNat := by omega
      simp [h, hle]
  | 12 | 13 =>
    simp only [evalCmpCC, invCC]
    change evalCmpCCVal _ a b = !(evalCmpCCVal _ a b)
    simp only [evalCmpCCVal]
    by_cases h : a.toInt < b.toInt
    · have hle : ¬ (b.toInt ≤ a.toInt) := by omega
      simp [h, hle]
    · have hle : b.toInt ≤ a.toInt := by omega
      simp [h, hle]
  | 14 | 15 =>
    simp only [evalCmpCC, invCC]
    change evalCmpCCVal _ a b = !(evalCmpCCVal _ a b)
    simp only [evalCmpCCVal]
    by_cases h : b.toInt < a.toInt
    · have hle : ¬ (a.toInt ≤ b.toInt) := by omega
      simp [h, hle]
    · have hle : a.toInt ≤ b.toInt := by omega
      simp [h, hle]
  | _ + 16 => omega

/-- Operand-swap condition code (`sw_if_swap_cc` in `x64_shrink_ifconv_helpers.zed` lines 32–49):
    `C cmp x` <=> `x swap(cmp) C`. -/
def swIfSwapCC (cc : X64CC) : Option X64CC :=
  match cc.val with
  | 2  => some ⟨7, by decide⟩
  | 3  => some ⟨6, by decide⟩
  | 4  => some ⟨4, by decide⟩
  | 5  => some ⟨5, by decide⟩
  | 6  => some ⟨3, by decide⟩
  | 7  => some ⟨2, by decide⟩
  | 12 => some ⟨15, by decide⟩
  | 13 => some ⟨14, by decide⟩
  | 14 => some ⟨13, by decide⟩
  | 15 => some ⟨12, by decide⟩
  | _  => none

/-- **`sw_if_swap_cc` Exact Semantic Soundness**:
    Whenever `swIfSwapCC cc = some cc'`, `evalCmpCC cc' x c = evalCmpCC cc c x`
    for ALL 64-bit operands `x, c`. -/
theorem evalCmpCC_swIfSwapCC {cc cc' : X64CC} (h : swIfSwapCC cc = some cc') (x c : Word) :
    evalCmpCC cc' x c = evalCmpCC cc c x := by
  rcases cc with ⟨v, hv⟩
  match v with
  | 2 | 3 | 6 | 7 | 12 | 13 | 14 | 15 =>
    simp [swIfSwapCC] at h
    subst h
    rfl
  | 4 =>
    simp [swIfSwapCC] at h
    subst h
    change decide (x = c) = decide (c = x)
    by_cases heq : x = c
    · subst heq; rfl
    · have hne : c ≠ x := fun h => heq h.symm
      simp [heq, hne]
  | 5 =>
    simp [swIfSwapCC] at h
    subst h
    change decide (x ≠ c) = decide (c ≠ x)
    by_cases heq : x = c
    · subst heq; rfl
    · have hne : c ≠ x := fun h => heq h.symm
      simp [heq, hne]
  | 0 | 1 | 8 | 9 | 10 | 11 =>
    simp [swIfSwapCC] at h
  | _ + 16 => omega

/-- **`sw_if_swap_cc` Involution Law**: swapping twice returns the original condition code. -/
theorem swIfSwapCC_involutive {cc cc' : X64CC} (h : swIfSwapCC cc = some cc') :
    swIfSwapCC cc' = some cc := by
  rcases cc with ⟨v, hv⟩
  match v with
  | 2 | 3 | 4 | 5 | 6 | 7 | 12 | 13 | 14 | 15 =>
    simp [swIfSwapCC] at h
    subst h
    rfl
  | 0 | 1 | 8 | 9 | 10 | 11 =>
    simp [swIfSwapCC] at h
  | _ + 16 => omega

/-- Architectural x86-64 machine state for SysV AMD64 function entry & early return. -/
structure MachineState where
  gprs  : GprReg → Word
  xmms  : XmmReg → Word
  stack : Nat → Word
deriving Inhabited

def writeGpr (s : MachineState) (r : GprReg) (v : Word) : MachineState :=
  { s with gprs := fun r' => if r' = r then v else s.gprs r' }

def writeXmm (s : MachineState) (x : XmmReg) (v : Word) : MachineState :=
  { s with xmms := fun x' => if x' = x then v else s.xmms x' }

def writeStack (s : MachineState) (slot : Nat) (v : Word) : MachineState :=
  { s with stack := fun slot' => if slot' = slot then v else s.stack slot' }

def writeLoc (s : MachineState) (loc : ArgLoc) (v : Word) : MachineState :=
  match loc with
  | .gprReg g => writeGpr s g v
  | .xmmReg x => writeXmm s x v
  | .stack sl => writeStack s sl v

def readLoc (s : MachineState) (loc : ArgLoc) : Word :=
  match loc with
  | .gprReg g => s.gprs g
  | .xmmReg x => s.xmms x
  | .stack sl => s.stack sl

theorem readLoc_writeLoc_self (s : MachineState) (loc : ArgLoc) (v : Word) :
    readLoc (writeLoc s loc v) loc = v := by
  cases loc <;> simp [readLoc, writeLoc, writeGpr, writeXmm, writeStack]

theorem readLoc_writeLoc_ne (s : MachineState) {loc1 loc2 : ArgLoc} (hne : loc1 ≠ loc2) (v : Word) :
    readLoc (writeLoc s loc1 v) loc2 = readLoc s loc2 := by
  cases loc1 <;> cases loc2 <;> simp [readLoc, writeLoc, writeGpr, writeXmm, writeStack] at hne ⊢
  · intro heq; exact absurd heq.symm hne
  · intro heq; exact absurd heq.symm hne
  · intro heq; exact absurd heq.symm hne

/-- Caller argument marshaling into `MachineState` according to SysV AMD64 ABI (`marshal_call_args`):
    writes each argument value `vals[i]` into `callerMarshalLoc ps i` for `i = 0 .. ps.length - 1`. -/
def marshalArgsToMachine (base : MachineState) (ps : List ParamKind) (vals : Nat → Word) :
    MachineState :=
  (List.range ps.length).foldl
    (fun s i =>
      match callerMarshalLoc ps i with
      | some loc => writeLoc s loc (vals i)
      | none => s)
    base

/-- Helper: splitting `List.range n` at index `i < n`. -/
theorem list_range_split (n i : Nat) (h : i < n) :
    List.range n = List.range i ++ [i] ++ (List.range (n - (i + 1))).map (· + (i + 1)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : i = m
    · subst hm
      simp [List.range_succ]
    · have him : i < m := by omega
      have hsub : m + 1 - (i + 1) = (m - (i + 1)) + 1 := by omega
      rw [List.range_succ, ih him, hsub, List.range_succ, List.map_append, List.map_singleton,
          List.append_assoc, List.append_assoc]
      have hlast : m - (i + 1) + (i + 1) = m := by omega
      simp [hlast]

/-- Helper: folding `writeLoc` over a list of indices `idxs` preserves `readLoc` at any
    location disjoint from all indices in `idxs`. -/
theorem foldl_writeLoc_preserves_disjoint
    (ps : List ParamKind) (vals : Nat → Word) (idxs : List Nat) (s : MachineState) (loc : ArgLoc)
    (hdisj : ∀ k ∈ idxs, callerMarshalLoc ps k ≠ some loc) :
    readLoc
      (idxs.foldl
        (fun st k =>
          match callerMarshalLoc ps k with
          | some l => writeLoc st l (vals k)
          | none => st)
        s)
      loc = readLoc s loc := by
  induction idxs generalizing s with
  | nil => rfl
  | cons k tl ih =>
    simp only [List.foldl_cons]
    have hk : callerMarshalLoc ps k ≠ some loc := hdisj k (by simp)
    have htl : ∀ m ∈ tl, callerMarshalLoc ps m ≠ some loc := fun m hm => hdisj m (by simp [hm])
    rw [ih _ htl]
    cases hloc : callerMarshalLoc ps k with
    | none => rfl
    | some l =>
      have hne : l ≠ loc := by
        intro heq; subst heq; exact hk hloc
      exact readLoc_writeLoc_ne s hne (vals k)

/-- Helper: `swSysvParamLoc ps i` is always `some loc` for `i < ps.length`. -/
theorem swSysvParamLoc_isSome (ps : List ParamKind) (i : Nat) (hi : i < ps.length) :
    ∃ loc, swSysvParamLoc ps i = some loc := by
  unfold swSysvParamLoc sw_sysv_param_rank
  rw [List.getElem?_eq_getElem hi]
  cases ps[i] with
  | gpr =>
    cases h : sysvGprArgReg (gprRank ps i) with
    | some g => exact ⟨.gprReg g, by simp [h]⟩
    | none => exact ⟨.stack (stackRank ps i), by simp [h]⟩
  | xmm =>
    cases h : sysvXmmArgReg (xmmRank ps i) with
    | some x => exact ⟨.xmmReg x, by simp [h]⟩
    | none => exact ⟨.stack (stackRank ps i), by simp [h]⟩

/-- **Caller-to-Callee Register & Stack Fidelity Theorem**:
    After `marshalArgsToMachine base ps vals`, reading `swSysvParamLoc ps i` from the
    machine state recovers `vals i` EXACTLY for EVERY parameter `i < ps.length`! -/
theorem marshalArgsToMachine_reads_exact
    (base : MachineState) (ps : List ParamKind) (vals : Nat → Word)
    (i : Nat) (hi : i < ps.length) :
    match swSysvParamLoc ps i with
    | some loc => readLoc (marshalArgsToMachine base ps vals) loc = vals i
    | none => False := by
  rcases swSysvParamLoc_isSome ps i hi with ⟨loc, hloc⟩
  rw [hloc]
  dsimp only
  unfold marshalArgsToMachine
  rw [list_range_split ps.length i hi, List.foldl_append, List.foldl_append]
  have hdisj : ∀ k ∈ (List.range (ps.length - (i + 1))).map (· + (i + 1)),
      callerMarshalLoc ps k ≠ some loc := by
    intro k hk
    simp only [List.mem_map, List.mem_range] at hk
    rcases hk with ⟨m, hm, rfl⟩
    rw [← sw_sysv_param_rank_agrees_with_caller]
    intro heq
    have hinj := swSysvParamLoc_injective ps (by omega : m + (i + 1) < ps.length) hi (by omega)
    exact hinj (heq.trans hloc.symm)
  rw [foldl_writeLoc_preserves_disjoint ps vals _ _ loc hdisj]
  simp only [List.foldl_cons, List.foldl_nil]
  have hcall_i : callerMarshalLoc ps i = some loc := by
    rw [← sw_sysv_param_rank_agrees_with_caller]
    exact hloc
  rw [hcall_i]
  exact readLoc_writeLoc_self _ loc (vals i)

/-- Parallel 2-word register return (`emit_word_rr_ret` in `x64_shrink_ifconv_helpers.zed`
    lines 137–148): sets `(rax := s.gprs r_lo, rdx := s.gprs r_hi)` without clobbering
    either input even when `r_lo = rdx ∧ r_hi = rax` (using volatile `r10` as temp). -/
def execWordRRRet (s : MachineState) (r_lo r_hi : GprReg) : MachineState :=
  if r_lo = reg_rdx ∧ r_hi = reg_rax then
    let s1 := writeGpr s reg_r10 (s.gprs reg_rax)
    let s2 := writeGpr s1 reg_rax (s1.gprs reg_rdx)
    writeGpr s2 reg_rdx (s2.gprs reg_r10)
  else if r_hi = reg_rax then
    let s1 := writeGpr s reg_rdx (s.gprs reg_rax)
    if r_lo = reg_rax then s1 else writeGpr s1 reg_rax (s1.gprs r_lo)
  else
    let s1 := if r_lo = reg_rax then s else writeGpr s reg_rax (s.gprs r_lo)
    if r_hi = reg_rdx then s1 else writeGpr s1 reg_rdx (s1.gprs r_hi)

/-- **Parallel 2-Word Return Soundness (`emit_word_rr_ret`)**:
    For ALL `r_lo, r_hi : GprReg`, `execWordRRRet` sets `rax = s.gprs r_lo`, `rdx = s.gprs r_hi`,
    and preserves every callee-saved GPR and every XMM register. -/
theorem execWordRRRet_sound (s : MachineState) (r_lo r_hi : GprReg) :
    let s' := execWordRRRet s r_lo r_hi
    s'.gprs reg_rax = s.gprs r_lo ∧
    s'.gprs reg_rdx = s.gprs r_hi ∧
    (∀ r, isCalleeSavedGpr r = true → s'.gprs r = s.gprs r) ∧
    (∀ x, s'.xmms x = s.xmms x) := by
  unfold execWordRRRet
  by_cases h1 : r_lo = reg_rdx ∧ r_hi = reg_rax
  · rcases h1 with ⟨hlo, hhi⟩
    subst hlo; subst hhi
    simp only [and_self, ↓reduceIte]
    refine ⟨by simp [writeGpr, reg_rax, reg_rdx, reg_r10],
            by simp [writeGpr, reg_rax, reg_rdx, reg_r10], ?_, by simp [writeGpr]⟩
    intro r hr
    have hne1 : r ≠ reg_rdx := by intro h; subst h; simp [isCalleeSavedGpr, reg_rdx, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hr
    have hne2 : r ≠ reg_rax := by intro h; subst h; simp [isCalleeSavedGpr, reg_rax, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hr
    have hne3 : r ≠ reg_r10 := by intro h; subst h; simp [isCalleeSavedGpr, reg_r10, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hr
    simp [writeGpr, hne1, hne2, hne3]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r_hi = reg_rax
    · subst h2
      have hlo_ne_rdx : r_lo ≠ reg_rdx := fun h => h1 ⟨h, rfl⟩
      simp only [↓reduceIte]
      by_cases h3 : r_lo = reg_rax
      · subst h3
        simp only [↓reduceIte]
        refine ⟨by simp [writeGpr, reg_rax, reg_rdx],
                by simp [writeGpr], ?_, by simp [writeGpr]⟩
        intro r hr
        have hne : r ≠ reg_rdx := by intro h; subst h; simp [isCalleeSavedGpr, reg_rdx, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hr
        simp [writeGpr, hne]
      · simp only [h3, ↓reduceIte]
        refine ⟨by simp [writeGpr, hlo_ne_rdx],
                by simp [writeGpr, reg_rax, reg_rdx], ?_, by simp [writeGpr]⟩
        intro r hr
        have hne1 : r ≠ reg_rax := by intro h; subst h; simp [isCalleeSavedGpr, reg_rax, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hr
        have hne2 : r ≠ reg_rdx := by intro h; subst h; simp [isCalleeSavedGpr, reg_rdx, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hr
        simp [writeGpr, hne1, hne2]
    · simp only [h2, ↓reduceIte]
      by_cases hlo : r_lo = reg_rax <;> by_cases hhi : r_hi = reg_rdx
      · subst hlo; subst hhi
        simp
      · subst hlo
        simp only [↓reduceIte, hhi]
        refine ⟨by simp [writeGpr, reg_rax, reg_rdx],
                by simp [writeGpr], ?_, by simp [writeGpr]⟩
        intro r hr
        have hne : r ≠ reg_rdx := by intro h; subst h; simp [isCalleeSavedGpr, reg_rdx, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hr
        simp [writeGpr, hne]
      · subst hhi
        simp only [hlo, ↓reduceIte]
        refine ⟨by simp [writeGpr],
                by simp [writeGpr, reg_rax, reg_rdx], ?_, by simp [writeGpr]⟩
        intro r hr
        have hne : r ≠ reg_rax := by intro h; subst h; simp [isCalleeSavedGpr, reg_rax, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hr
        simp [writeGpr, hne]
      · simp only [hlo, hhi, ↓reduceIte]
        refine ⟨by simp [writeGpr, reg_rax, reg_rdx],
                by simp [writeGpr, h2], ?_, by simp [writeGpr]⟩
        intro r hr
        have hne1 : r ≠ reg_rax := by intro h; subst h; simp [isCalleeSavedGpr, reg_rax, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hr
        have hne2 : r ≠ reg_rdx := by intro h; subst h; simp [isCalleeSavedGpr, reg_rdx, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hr
        simp [writeGpr, hne1, hne2]

/-- Entry-block early-return guard IR forms (`match_x64_cmp_imm` in `shrink_wrap.zed`). -/
inductive EarlyGuardIR where
  | paramCmpImm (pIdx : Nat) (imm : Word) (cc : X64CC)
  | immCmpParam (imm : Word) (pIdx : Nat) (cc : X64CC)
  | paramCmpParam (p0 p1 : Nat) (cc : X64CC)
deriving DecidableEq, Repr

/-- Early-return payload IR forms (`sw_match_base_ret_ext` in `x64_shrink_ifconv_helpers.zed`). -/
inductive EarlyRetIR where
  | i64Const (c : Word)
  | i64Param (pIdx : Nat)
  | f64Const (bits : Word)
  | f64Param (pIdx : Nat)
  | wordParams (pLo pHi : Nat)
deriving DecidableEq, Repr

/-- Lowered pre-prologue guard using physical GPR registers. -/
inductive LoweredGuard where
  | regImm (r : GprReg) (imm : Word) (cc : X64CC)
  | regReg (r0 r1 : GprReg) (cc : X64CC)
deriving DecidableEq, Repr

/-- Lowered pre-prologue return payload using physical registers / immediates. -/
inductive LoweredRet where
  | i64Const (c : Word)
  | i64Reg (r : GprReg)
  | f64Const (bits : Word)
  | f64Reg (x : XmmReg)
  | wordRegs (rLo rHi : GprReg)
deriving DecidableEq, Repr

/-- Lowering an `EarlyGuardIR` using `sw_sysv_param_rank` (fails closed returning `none`
    if any referenced parameter is non-GPR, stack-passed `gprRank ≥ 6`, or unswappable CC). -/
def lowerGuardWithRank (ps : List ParamKind) (g : EarlyGuardIR) : Option LoweredGuard :=
  match g with
  | .paramCmpImm pIdx imm cc =>
    match swSysvRegOnlyLoc ps pIdx with
    | some (.gprReg r) => some (.regImm r imm cc)
    | _ => none
  | .immCmpParam imm pIdx cc =>
    match swSysvRegOnlyLoc ps pIdx, swIfSwapCC cc with
    | some (.gprReg r), some cc' => some (.regImm r imm cc')
    | _, _ => none
  | .paramCmpParam p0 p1 cc =>
    match swSysvRegOnlyLoc ps p0, swSysvRegOnlyLoc ps p1 with
    | some (.gprReg r0), some (.gprReg r1) => some (.regReg r0 r1 cc)
    | _, _ => none

/-- Lowering an `EarlyRetIR` using `sw_sysv_param_rank` (fails closed returning `none`
    if any referenced parameter is wrong class or stack-passed). -/
def lowerRetWithRank (ps : List ParamKind) (ret : EarlyRetIR) : Option LoweredRet :=
  match ret with
  | .i64Const c => some (.i64Const c)
  | .i64Param pIdx =>
    match swSysvRegOnlyLoc ps pIdx with
    | some (.gprReg r) => some (.i64Reg r)
    | _ => none
  | .f64Const bits => some (.f64Const bits)
  | .f64Param pIdx =>
    match swSysvRegOnlyLoc ps pIdx with
    | some (.xmmReg x) => some (.f64Reg x)
    | _ => none
  | .wordParams pLo pHi =>
    match swSysvRegOnlyLoc ps pLo, swSysvRegOnlyLoc ps pHi with
    | some (.gprReg rLo), some (.gprReg rHi) => some (.wordRegs rLo rHi)
    | _, _ => none

/-- Observable SysV AMD64 return value (single GPR `rax`, single XMM `xmm0`, or 2-word `rax:rdx`). -/
inductive RetVal where
  | i64 (v : Word)
  | f64 (bits : Word)
  | word2 (lo hi : Word)
deriving DecidableEq, Repr

/-- Reference IR semantics of the early-return guard on abstract caller argument values `vals`. -/
def evalGuardIR (g : EarlyGuardIR) (vals : Nat → Word) : Bool :=
  match g with
  | .paramCmpImm pIdx imm cc => evalCmpCC cc (vals pIdx) imm
  | .immCmpParam imm pIdx cc => evalCmpCC cc imm (vals pIdx)
  | .paramCmpParam p0 p1 cc  => evalCmpCC cc (vals p0) (vals p1)

/-- Reference IR semantics of the early-return payload on abstract caller argument values `vals`. -/
def evalRetIR (ret : EarlyRetIR) (vals : Nat → Word) : RetVal :=
  match ret with
  | .i64Const c         => .i64 c
  | .i64Param pIdx      => .i64 (vals pIdx)
  | .f64Const bits      => .f64 bits
  | .f64Param pIdx      => .f64 (vals pIdx)
  | .wordParams pLo pHi => .word2 (vals pLo) (vals pHi)

/-- Evaluate the inverted branch (`j!cc slow`) of a lowered pre-prologue guard. -/
def evalLoweredGuardTakeSlow (lg : LoweredGuard) (s : MachineState) : Bool :=
  match lg with
  | .regImm r imm cc => evalCmpCC (invCC cc) (s.gprs r) imm
  | .regReg r0 r1 cc => evalCmpCC (invCC cc) (s.gprs r0) (s.gprs r1)

/-- Outcome of executing the pre-prologue shrink-wrap prefix (`cmp; j!cc slow; <ret>; ret`). -/
inductive PrefixOutcome where
  | earlyReturn (rv : RetVal) (exitState : MachineState)
  | fallthroughToSlow (slowEntryState : MachineState)

/-- Execute the emitted pre-prologue shrink-wrap prefix on machine state `s`. -/
def execShrinkWrapPrefix (g : LoweredGuard) (ret : LoweredRet) (s : MachineState) : PrefixOutcome :=
  if evalLoweredGuardTakeSlow g s then
    .fallthroughToSlow s
  else
    match ret with
    | .i64Const c =>
      let s' := writeGpr s reg_rax c
      .earlyReturn (.i64 (s'.gprs reg_rax)) s'
    | .i64Reg r =>
      let s' := writeGpr s reg_rax (s.gprs r)
      .earlyReturn (.i64 (s'.gprs reg_rax)) s'
    | .f64Const bits =>
      let s' := writeXmm (writeGpr s reg_r10 bits) xmm0 bits
      .earlyReturn (.f64 (s'.xmms xmm0)) s'
    | .f64Reg x =>
      let s' := writeXmm s xmm0 (s.xmms x)
      .earlyReturn (.f64 (s'.xmms xmm0)) s'
    | .wordRegs rLo rHi =>
      let s' := execWordRRRet s rLo rHi
      .earlyReturn (.word2 (s'.gprs reg_rax) (s'.gprs reg_rdx)) s'

/-- Helper: whenever `swSysvRegOnlyLoc ps i = some loc`, `i < ps.length`. -/
theorem swSysvRegOnlyLoc_lt_length {ps : List ParamKind} {i : Nat} {loc : ArgLoc}
    (h : swSysvRegOnlyLoc ps i = some loc) : i < ps.length := by
  cases Nat.lt_or_ge i ps.length with
  | inl hlt => exact hlt
  | inr hge =>
    unfold swSysvRegOnlyLoc at h
    rw [List.getElem?_eq_none hge] at h
    simp at h

/-- Helper: whenever `swSysvRegOnlyLoc ps i = some (.gprReg r)`,
    `marshalArgsToMachine base ps vals` puts `vals i` into `gprs r`. -/
theorem swSysvRegOnlyLoc_gpr_reads_exact
    (base : MachineState) (ps : List ParamKind) (vals : Nat → Word) (i : Nat) (r : GprReg)
    (h : swSysvRegOnlyLoc ps i = some (.gprReg r)) :
    (marshalArgsToMachine base ps vals).gprs r = vals i := by
  have hi : i < ps.length := swSysvRegOnlyLoc_lt_length h
  have hfull : swSysvParamLoc ps i = some (.gprReg r) := by
    have hpair := sw_sysv_reg_only_agrees_prologue_and_caller ps i (.gprReg r) h
    rw [sw_sysv_param_rank_agrees_with_emit_prologue_lean]
    exact hpair.1
  have hex := marshalArgsToMachine_reads_exact base ps vals i hi
  rw [hfull] at hex
  exact hex

/-- Helper: whenever `swSysvRegOnlyLoc ps i = some (.xmmReg x)`,
    `marshalArgsToMachine base ps vals` puts `vals i` into `xmms x`. -/
theorem swSysvRegOnlyLoc_xmm_reads_exact
    (base : MachineState) (ps : List ParamKind) (vals : Nat → Word) (i : Nat) (x : XmmReg)
    (h : swSysvRegOnlyLoc ps i = some (.xmmReg x)) :
    (marshalArgsToMachine base ps vals).xmms x = vals i := by
  have hi : i < ps.length := swSysvRegOnlyLoc_lt_length h
  have hfull : swSysvParamLoc ps i = some (.xmmReg x) := by
    have hpair := sw_sysv_reg_only_agrees_prologue_and_caller ps i (.xmmReg x) h
    rw [sw_sysv_param_rank_agrees_with_emit_prologue_lean]
    exact hpair.1
  have hex := marshalArgsToMachine_reads_exact base ps vals i hi
  rw [hfull] at hex
  exact hex

/-- Guard lowering soundness lemma: `evalLoweredGuardTakeSlow lg sEntry = !(evalGuardIR g vals)`. -/
theorem lowerGuardWithRank_sound
    (base : MachineState) (ps : List ParamKind) (vals : Nat → Word)
    (g : EarlyGuardIR) (lg : LoweredGuard)
    (hg : lowerGuardWithRank ps g = some lg) :
    evalLoweredGuardTakeSlow lg (marshalArgsToMachine base ps vals) = !(evalGuardIR g vals) := by
  cases g with
  | paramCmpImm pIdx imm cc =>
    unfold lowerGuardWithRank at hg
    cases hloc : swSysvRegOnlyLoc ps pIdx with
    | none => simp [hloc] at hg
    | some loc =>
      cases loc with
      | gprReg r =>
        simp [hloc] at hg; subst hg
        dsimp only [evalLoweredGuardTakeSlow, evalGuardIR]
        rw [evalCmpCC_invCC, swSysvRegOnlyLoc_gpr_reads_exact base ps vals pIdx r hloc]
      | xmmReg _ | stack _ => simp [hloc] at hg
  | immCmpParam imm pIdx cc =>
    unfold lowerGuardWithRank at hg
    cases hloc : swSysvRegOnlyLoc ps pIdx with
    | none => simp [hloc] at hg
    | some loc =>
      cases loc with
      | gprReg r =>
        cases hsw : swIfSwapCC cc with
        | none => simp [hloc, hsw] at hg
        | some cc' =>
          simp [hloc, hsw] at hg; subst hg
          dsimp only [evalLoweredGuardTakeSlow, evalGuardIR]
          rw [evalCmpCC_invCC, swSysvRegOnlyLoc_gpr_reads_exact base ps vals pIdx r hloc,
              evalCmpCC_swIfSwapCC hsw]
      | xmmReg _ | stack _ => simp [hloc] at hg
  | paramCmpParam p0 p1 cc =>
    unfold lowerGuardWithRank at hg
    cases hloc0 : swSysvRegOnlyLoc ps p0 with
    | none => simp [hloc0] at hg
    | some loc0 =>
      cases loc0 with
      | gprReg r0 =>
        cases hloc1 : swSysvRegOnlyLoc ps p1 with
        | none => simp [hloc0, hloc1] at hg
        | some loc1 =>
          cases loc1 with
          | gprReg r1 =>
            simp [hloc0, hloc1] at hg; subst hg
            dsimp only [evalLoweredGuardTakeSlow, evalGuardIR]
            rw [evalCmpCC_invCC,
                swSysvRegOnlyLoc_gpr_reads_exact base ps vals p0 r0 hloc0,
                swSysvRegOnlyLoc_gpr_reads_exact base ps vals p1 r1 hloc1]
          | xmmReg _ | stack _ => simp [hloc0, hloc1] at hg
      | xmmReg _ | stack _ => simp [hloc0] at hg

/-- **Master Theorem 4 (End-to-End Shrink-Wrap Early-Return Soundness)**:
    For EVERY parameter list `ps : List ParamKind` (arbitrary mixed GPR/XMM ordering),
    EVERY caller machine state `base` and argument vector `vals`, and EVERY early-return
    guard `g` and return payload `ret` accepted by `lowerGuardWithRank` / `lowerRetWithRank`:
    1. When `evalGuardIR g vals = true`, the pre-prologue shrink-wrap prefix takes the fast
       early-return path, returns `evalRetIR ret vals` bit-identically, and preserves EVERY
       SysV AMD64 callee-saved GPR (`rbx, rsp, rbp, r12..r15`) and caller stack slot!
    2. When `evalGuardIR g vals = false`, the pre-prologue shrink-wrap prefix falls through
       to `slow:` with the EXACT unmodified caller-marshaled machine state (zero clobbered
       GPRs, XMMs, or stack slots), ready for `emit_prologue_lean`! -/
theorem shrink_wrap_early_return_sound
    (base : MachineState) (ps : List ParamKind) (vals : Nat → Word)
    (g : EarlyGuardIR) (ret : EarlyRetIR) (lg : LoweredGuard) (lret : LoweredRet)
    (hg : lowerGuardWithRank ps g = some lg)
    (hret : lowerRetWithRank ps ret = some lret) :
    let sEntry := marshalArgsToMachine base ps vals
    match execShrinkWrapPrefix lg lret sEntry with
    | .earlyReturn rv sExit =>
      evalGuardIR g vals = true ∧
      rv = evalRetIR ret vals ∧
      (∀ r, isCalleeSavedGpr r = true → sExit.gprs r = sEntry.gprs r) ∧
      (∀ sl, sExit.stack sl = sEntry.stack sl)
    | .fallthroughToSlow sSlow =>
      evalGuardIR g vals = false ∧
      sSlow = sEntry := by
  intro sEntry
  have hguard := lowerGuardWithRank_sound base ps vals g lg hg
  unfold execShrinkWrapPrefix
  rw [hguard]
  cases hcond : evalGuardIR g vals with
  | false =>
    simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases ret with
    | i64Const c =>
      simp [lowerRetWithRank] at hret; subst hret
      refine ⟨trivial, by simp [evalRetIR, writeGpr], ?_, by simp [writeGpr]⟩
      intro r hr
      have hne : r ≠ reg_rax := by intro h; subst h; simp [isCalleeSavedGpr, reg_rax, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hr
      simp [writeGpr, hne]
    | i64Param pIdx =>
      unfold lowerRetWithRank at hret
      cases hloc : swSysvRegOnlyLoc ps pIdx with
      | none => simp [hloc] at hret
      | some loc =>
        cases loc with
        | gprReg r =>
          simp [hloc] at hret; subst hret
          refine ⟨trivial, ?_, ?_, by simp [writeGpr]⟩
          · dsimp only [evalRetIR, sEntry]
            simp only [writeGpr, ↓reduceIte]
            rw [swSysvRegOnlyLoc_gpr_reads_exact base ps vals pIdx r hloc]
          · intro rc hrc
            have hne : rc ≠ reg_rax := by intro h; subst h; simp [isCalleeSavedGpr, reg_rax, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hrc
            simp [writeGpr, hne]
        | xmmReg _ | stack _ => simp [hloc] at hret
    | f64Const bits =>
      simp [lowerRetWithRank] at hret; subst hret
      refine ⟨trivial, by simp [evalRetIR, writeXmm], ?_, by simp [writeXmm, writeGpr]⟩
      intro rc hrc
      have hne : rc ≠ reg_r10 := by intro h; subst h; simp [isCalleeSavedGpr, reg_r10, reg_rbx, reg_rsp, reg_rbp, reg_r12, reg_r13, reg_r14, reg_r15] at hrc
      simp [writeXmm, writeGpr, hne]
    | f64Param pIdx =>
      unfold lowerRetWithRank at hret
      cases hloc : swSysvRegOnlyLoc ps pIdx with
      | none => simp [hloc] at hret
      | some loc =>
        cases loc with
        | xmmReg x =>
          simp [hloc] at hret; subst hret
          refine ⟨trivial, ?_, by simp [writeXmm], by simp [writeXmm]⟩
          dsimp only [evalRetIR, sEntry]
          simp only [writeXmm, ↓reduceIte]
          rw [swSysvRegOnlyLoc_xmm_reads_exact base ps vals pIdx x hloc]
        | gprReg _ | stack _ => simp [hloc] at hret
    | wordParams pLo pHi =>
      unfold lowerRetWithRank at hret
      cases hlo : swSysvRegOnlyLoc ps pLo with
      | none => simp [hlo] at hret
      | some locLo =>
        cases locLo with
        | gprReg rLo =>
          cases hhi : swSysvRegOnlyLoc ps pHi with
          | none => simp [hlo, hhi] at hret
          | some locHi =>
            cases locHi with
            | gprReg rHi =>
              simp [hlo, hhi] at hret; subst hret
              have hrr := execWordRRRet_sound sEntry rLo rHi
              refine ⟨trivial, ?_, hrr.2.2.1, ?_⟩
              · dsimp only [evalRetIR]
                rw [hrr.1, hrr.2.1]
                dsimp only [sEntry]
                rw [swSysvRegOnlyLoc_gpr_reads_exact base ps vals pLo rLo hlo,
                    swSysvRegOnlyLoc_gpr_reads_exact base ps vals pHi rHi hhi]
              · intro sl
                unfold execWordRRRet
                split
                · simp [writeGpr]
                · split
                  · split <;> simp [writeGpr]
                  · split <;> split <;> simp [writeGpr]
            | xmmReg _ | stack _ => simp [hlo, hhi] at hret
        | xmmReg _ | stack _ => simp [hlo] at hret

/-! ============================================================================
    Section 6: Fail-Closed Negative Controls & End-to-End Miscompilation Witness
    ============================================================================ -/

/-- Negative Control 1: Stack-passed GPR (`gprRank ≥ 6`) fails closed in `lowerGuardWithRank`. -/
theorem fail_closed_stack_gpr_guard (ps : List ParamKind) (i : Nat) (imm : Word) (cc : X64CC)
    (hov : gprRank ps i ≥ SYSV_GPR_ARG_MAX) :
    lowerGuardWithRank ps (.paramCmpImm i imm cc) = none := by
  unfold lowerGuardWithRank swSysvRegOnlyLoc sw_sysv_param_rank
  cases hget : ps[i]? with
  | none => simp [hget]
  | some k =>
    cases k with
    | gpr =>
      simp [hget, sysvGprArgReg_none_of_ge (gprRank ps i) hov]
    | xmm =>
      cases hxm : sysvXmmArgReg (xmmRank ps i) <;> simp [hget, hxm]

/-- Negative Control 2: Stack-passed XMM (`xmmRank ≥ 8`) fails closed in `lowerRetWithRank`. -/
theorem fail_closed_stack_xmm_ret (ps : List ParamKind) (i : Nat)
    (hov : xmmRank ps i ≥ SYSV_XMM_ARG_MAX) :
    lowerRetWithRank ps (.f64Param i) = none := by
  unfold lowerRetWithRank swSysvRegOnlyLoc sw_sysv_param_rank
  cases hget : ps[i]? with
  | none => simp [hget]
  | some k =>
    cases k with
    | xmm =>
      simp [hget, sysvXmmArgReg_none_of_ge (xmmRank ps i) hov]
    | gpr =>
      cases hgp : sysvGprArgReg (gprRank ps i) <;> simp [hget, hgp]

/-- Negative Control 3: End-to-end machine-level miscompilation witness on
    `ceMixedGpFpParams = [.gpr, .gpr, .gpr, .xmm, .gpr]`:
    When `p4 = 0` (`rcx = 0`) and unrelated `r8 = 99`, the guard `if p4 == 0 return 42`:
    - Under `sw_sysv_param_rank` (`rcx`): takes the early return and returns `42`!
    - Under buggy raw `totalIdx` (`r8`): reads `r8 = 99 ≠ 0` and falls through to `slow`! -/
theorem witness_end_to_end_mixed_gp_fp_miscompile :
    let base : MachineState :=
      { gprs := fun r => if r = reg_r8 then 99#64 else 0#64
        xmms := fun _ => 0#64
        stack := fun _ => 0#64 }
    let vals : Nat → Word := fun
      | 0 => 10#64
      | 1 => 20#64
      | 2 => 30#64
      | 3 => 0x3FF0000000000000#64
      | 4 => 0#64
      | _ => 0#64
    let sEntry := marshalArgsToMachine base ceMixedGpFpParams vals
    let ccEq : X64CC := ⟨4, by decide⟩
    let fixedGuard : LoweredGuard := .regImm reg_rcx 0#64 ccEq
    let buggyGuard : LoweredGuard := .regImm reg_r8 0#64 ccEq
    let ret42 : LoweredRet := .i64Const 42#64
    (match execShrinkWrapPrefix fixedGuard ret42 sEntry with
     | .earlyReturn (.i64 v) _ => v = 42#64
     | _ => False) ∧
    (match execShrinkWrapPrefix buggyGuard ret42 sEntry with
     | .fallthroughToSlow _ => True
     | _ => False) := by
  constructor
  · rfl
  · trivial

end ZedVerify.SysvMixedGpFpShrinkWrapSound
