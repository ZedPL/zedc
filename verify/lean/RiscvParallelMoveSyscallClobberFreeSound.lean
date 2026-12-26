/-
  Wave 90 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/RiscvParallelMoveSyscallClobberFreeSound.lean

  Formalizes RISC-V 64 parallel register-move ordering for Linux `ecall` syscall
  arguments `a0..a5` (CLAUDE_AUDIT G18; `zed/backend/mcu_full/rv64_linux_abi.zed`):
    1. RV64 ABI register classification (`x0` hardwired zero, `a0..a5` syscall args,
       `a7` syscall number, `t0..t6` 7-register caller-saved scratch pool, `s0..s11`
       callee-saved, `ra`/`sp`/`gp`/`tp`) with pairwise disjointness proofs.
    2. Finite-list pigeonhole theorem (`exists_not_mem_of_nodup_lt`) proving that
       `pickScratch` over the 7-register pool `t0..t6` always selects a live-source-
       disjoint, arg-disjoint, nonzero, callee-preserved scratch register for any
       valid syscall with `<= 6` arguments.
    3. Concrete RV64 register-move and `ecall`-lowering operational semantics
       respecting hardwired `x0 = 0`, with frame/preservation lemmas.
    4. Exact executable cycle-breaking topological parallel-move scheduler
       (`scheduleLoop`, `planSyscallMoves`) mirroring `rv64_plan_syscall_moves`,
       with a strict termination measure (`2 * tasks.length + readyBit`) proving
       complete task exhaustion within `<= 13 < 24` steps and `<= 2 * k + 1` moves.
    5. Key pigeonhole-on-pending-tasks lemma (`scratch_not_live_on_cycle`):
       whenever no pending move is ready, every pending source is a pending
       destination, so the disjoint scratch register `tmp` is guaranteed free
       before every cycle-breaking spill `(tmp, d0)`.
    6. End-to-end soundness theorems (`planSyscallMoves_sound`,
       `lowerLinuxEcall_sound`): exact delivery of all `argSrcs` into `a0..a{k-1}`
       with zero clobbering (including swaps, k-cycles, disjoint cycles, fan-out
       duplicates, live `t0..t5`, and `a7`-as-source), exact `a7 = sysNr`, and full
       preservation of `x0`, unused `a_j`, `s0..s11`, `sp`, `ra`, `gp`, and `tp`.
    7. Six concrete negative-control refutation theorems (`¬ ...`) proving buggy
       variants (naive sequential copy on swap/chain, non-disjoint scratch register,
       no-cycle-break stall, insufficient fuel, and premature `a7` write) fail.
    8. Eight executable `rfl`/`decide` witnesses covering the exact `CLAUDE_AUDIT`
       G18 `#write` reproducer, 6-cycle, three 2-cycles, full `t0..t5` saturation,
       live `t0` + swap, fan-out duplicates, `a7` as source, and reverse chains.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/RiscvParallelMoveSyscallClobberFreeSound.lean
-/

namespace ZedVerify.RiscvParallelMoveSyscallClobberFreeSound

/-! ## Section 1: RV64 Architectural Registers and ABI Classification -/

abbrev Reg := Nat
abbrev RegState := Reg → Int
abbrev Move := Reg × Reg

abbrev regZero : Nat := 0
abbrev regRa   : Nat := 1
abbrev regSp   : Nat := 2
abbrev regGp   : Nat := 3
abbrev regTp   : Nat := 4

abbrev regT0   : Nat := 5
abbrev regT1   : Nat := 6
abbrev regT2   : Nat := 7
abbrev regT3   : Nat := 28
abbrev regT4   : Nat := 29
abbrev regT5   : Nat := 30
abbrev regT6   : Nat := 31

abbrev regA0   : Nat := 10
abbrev regA1   : Nat := 11
abbrev regA2   : Nat := 12
abbrev regA3   : Nat := 13
abbrev regA4   : Nat := 14
abbrev regA5   : Nat := 15
abbrev regA7   : Nat := 17

abbrev maxSysArgs : Nat := 6

/-- Architectural RV64 integer register predicate (`x0..x31`). -/
def isValidReg (r : Reg) : Bool :=
  r < 32

/-- Syscall argument register `a_i` for `i < 6` (`x10..x15`). -/
abbrev argReg (i : Nat) : Nat :=
  regA0 + i

/-- Predicate identifying syscall argument registers `a0..a5` (`x10..x15`). -/
def isArgReg (r : Reg) : Bool :=
  regA0 ≤ r && r < regA0 + maxSysArgs

/-- Caller-saved scratch register pool `t0..t6` (`x5..x7`, `x28..x31`), 7 registers. -/
def tempPool : List Reg :=
  [regT0, regT1, regT2, regT3, regT4, regT5, regT6]

/-- Callee-saved integer registers `s0..s11` (`x8..x9`, `x18..x27`) per RV64 LP64D ABI. -/
def isCalleeSaved (r : Reg) : Bool :=
  (8 ≤ r && r ≤ 9) || (18 ≤ r && r ≤ 27)

/-- Special ABI-preserved registers (`x0`, `ra`, `sp`, `gp`, `tp`). -/
def isSpecialPreserved (r : Reg) : Bool :=
  r ≤ 4

theorem argReg_injective {i j : Nat} (h : argReg i = argReg j) : i = j := by
  dsimp only [argReg, regA0] at h
  omega

theorem argReg_valid {i : Nat} (hi : i < maxSysArgs) : isValidReg (argReg i) = true := by
  dsimp only [isValidReg, argReg, regA0, maxSysArgs, Reg] at *
  simp only [decide_eq_true_eq]
  omega

theorem argReg_ne_zero {i : Nat} : argReg i ≠ regZero := by
  dsimp only [argReg, regA0, regZero]
  omega

theorem argReg_ne_a7 {i : Nat} (hi : i < maxSysArgs) : argReg i ≠ regA7 := by
  dsimp only [argReg, regA0, regA7, maxSysArgs] at *
  omega

theorem argReg_not_calleeSaved {i : Nat} (hi : i < maxSysArgs) :
    isCalleeSaved (argReg i) = false := by
  dsimp only [isCalleeSaved, argReg, regA0, maxSysArgs, Reg] at *
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem argReg_not_specialPreserved {i : Nat} :
    isSpecialPreserved (argReg i) = false := by
  dsimp only [isSpecialPreserved, argReg, regA0, Reg]
  simp only [decide_eq_false_iff_not]
  omega

theorem tempPool_length : tempPool.length = 7 := rfl

theorem tempPool_nodup : tempPool.Nodup := by
  decide

theorem tempPool_valid {t : Reg} (ht : t ∈ tempPool) : isValidReg t = true := by
  simp only [tempPool, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem tempPool_ne_zero {t : Reg} (ht : t ∈ tempPool) : t ≠ regZero := by
  simp only [tempPool, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tempPool_disjoint_argReg {t : Reg} (ht : t ∈ tempPool) {i : Nat} (hi : i < maxSysArgs) :
    t ≠ argReg i := by
  dsimp only [argReg, regA0, maxSysArgs, Reg] at *
  simp only [tempPool, regT0, regT1, regT2, regT3, regT4, regT5, regT6,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem tempPool_ne_a7 {t : Reg} (ht : t ∈ tempPool) : t ≠ regA7 := by
  simp only [tempPool, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tempPool_not_calleeSaved {t : Reg} (ht : t ∈ tempPool) : isCalleeSaved t = false := by
  simp only [tempPool, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem tempPool_not_specialPreserved {t : Reg} (ht : t ∈ tempPool) :
    isSpecialPreserved t = false := by
  simp only [tempPool, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## Section 2: Finite-List Pigeonhole and Scratch Register Selection -/

/-- General finite-list pigeonhole principle: a duplicate-free list strictly longer than
    `used` contains at least one element not in `used`. -/
theorem exists_not_mem_of_nodup_lt {α : Type} [DecidableEq α] :
    ∀ (pool used : List α), pool.Nodup → used.length < pool.length →
      ∃ x ∈ pool, x ∉ used
  | [], _, _, hlt => by simp at hlt
  | a :: rest, used, hnd, hlt => by
    have hnd_pair := List.nodup_cons.mp hnd
    by_cases ha : a ∈ used
    · have hlen_erase : (used.erase a).length < rest.length := by
        have hlen := List.length_erase_of_mem ha
        have hpos := List.length_pos_of_mem ha
        simp only [List.length_cons] at hlt
        omega
      obtain ⟨x, hx_rest, hx_not_erase⟩ :=
        exists_not_mem_of_nodup_lt rest (used.erase a) hnd_pair.2 hlen_erase
      refine ⟨x, List.mem_cons_of_mem a hx_rest, ?_⟩
      intro hx_used
      have hxa : x ≠ a := fun h => hnd_pair.1 (h ▸ hx_rest)
      have hx_in_erase : x ∈ used.erase a := (List.mem_erase_of_ne hxa).mpr hx_used
      exact hx_not_erase hx_in_erase
    · exact ⟨a, List.mem_cons_self, ha⟩

/-- Corollary used for cycle-breaking: if `ds` is duplicate-free, `ds.length = ss.length`,
    and every element of `ds` appears in `ss`, then every element of `ss` appears in `ds`. -/
theorem mem_of_nodup_eq_len_subset {α : Type} [DecidableEq α] :
    ∀ (ds ss : List α), ds.Nodup → ds.length = ss.length →
      (∀ d ∈ ds, d ∈ ss) → (∀ s ∈ ss, s ∈ ds)
  | [], ss, _, hlen, _ => by
    cases ss with
    | nil => intro _ hs; cases hs
    | cons _ _ => simp at hlen
  | d :: ds', ss, hnd, hlen, hsub => by
    have hnd_pair := List.nodup_cons.mp hnd
    have hd_ss : d ∈ ss := hsub d List.mem_cons_self
    have hlen_er : ds'.length = (ss.erase d).length := by
      have her := List.length_erase_of_mem hd_ss
      have hpos := List.length_pos_of_mem hd_ss
      simp only [List.length_cons] at hlen
      omega
    have hsub_er : ∀ x ∈ ds', x ∈ ss.erase d := by
      intro x hx
      have hxd : x ≠ d := fun h => hnd_pair.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxd).mpr (hsub x (List.mem_cons_of_mem d hx))
    have ih := mem_of_nodup_eq_len_subset ds' (ss.erase d) hnd_pair.2 hlen_er hsub_er
    intro s hs
    by_cases hsd : s = d
    · exact hsd ▸ List.mem_cons_self
    · have hs_er : s ∈ ss.erase d := (List.mem_erase_of_ne hsd).mpr hs
      exact List.mem_cons_of_mem d (ih s hs_er)

/-- Picks the first caller-saved temp register in `tempPool` (`t0..t6`) not used as any
    source in `argSrcs` (exact mirror of `rv64_pick_scratch` in `rv64_linux_abi.zed`). -/
def pickScratch (argSrcs : List Reg) : Reg :=
  match tempPool.find? (fun t => !(argSrcs.contains t)) with
  | some t => t
  | none   => regT6

theorem pickScratch_mem_tempPool (argSrcs : List Reg) :
    pickScratch argSrcs ∈ tempPool := by
  unfold pickScratch
  cases h : tempPool.find? (fun t => !(argSrcs.contains t)) with
  | none =>
    simp [tempPool]
  | some t =>
    exact List.mem_of_find?_eq_some h

theorem pickScratch_not_mem {argSrcs : List Reg} (hlen : argSrcs.length ≤ maxSysArgs) :
    pickScratch argSrcs ∉ argSrcs := by
  have hlt : argSrcs.length < tempPool.length := by
    rw [tempPool_length]
    dsimp only [maxSysArgs] at hlen
    omega
  obtain ⟨t0, ht0_pool, ht0_not_mem⟩ :=
    exists_not_mem_of_nodup_lt tempPool argSrcs tempPool_nodup hlt
  unfold pickScratch
  cases h : tempPool.find? (fun t => !(argSrcs.contains t)) with
  | none =>
    have hfalse := List.find?_eq_none.mp h t0 ht0_pool
    simp at hfalse
    exact absurd hfalse ht0_not_mem
  | some t =>
    have hpred := List.find?_some h
    simp only [Bool.not_eq_true'] at hpred
    intro hmem
    have hcont : argSrcs.contains t = true := List.contains_iff_mem.mpr hmem
    rw [hcont] at hpred
    cases hpred

theorem pickScratch_disjoint_argReg (argSrcs : List Reg) {i : Nat} (hi : i < maxSysArgs) :
    pickScratch argSrcs ≠ argReg i :=
  tempPool_disjoint_argReg (pickScratch_mem_tempPool argSrcs) hi

theorem pickScratch_ne_zero (argSrcs : List Reg) :
    pickScratch argSrcs ≠ regZero :=
  tempPool_ne_zero (pickScratch_mem_tempPool argSrcs)

theorem pickScratch_ne_a7 (argSrcs : List Reg) :
    pickScratch argSrcs ≠ regA7 :=
  tempPool_ne_a7 (pickScratch_mem_tempPool argSrcs)

theorem pickScratch_not_calleeSaved (argSrcs : List Reg) :
    isCalleeSaved (pickScratch argSrcs) = false :=
  tempPool_not_calleeSaved (pickScratch_mem_tempPool argSrcs)

/-! ## Section 3: RV64 Move and `ecall` Operational Semantics -/

/-- Executes a single RV64 register move `addi dst, src, 0`, honoring hardwired `x0 = 0`. -/
def execMove (st : RegState) (m : Move) : RegState :=
  fun r =>
    if m.1 == regZero then st r
    else if r == m.1 then st m.2
    else st r

/-- Executes a sequence of RV64 register moves in order. -/
def execMoves (st : RegState) (ms : List Move) : RegState :=
  ms.foldl execMove st

theorem execMove_dst {st : RegState} {d s : Reg} (hd : d ≠ regZero) :
    execMove st (d, s) d = st s := by
  unfold execMove
  have h1 : (d == regZero) = false := beq_false_of_ne hd
  simp [h1]

theorem execMove_other {st : RegState} {d s r : Reg} (hr : r ≠ d) :
    execMove st (d, s) r = st r := by
  unfold execMove
  have h2 : (r == d) = false := beq_false_of_ne hr
  by_cases h1 : (d == regZero) = true <;> simp [h1, h2]

theorem execMove_zero_dst (st : RegState) (s r : Reg) :
    execMove st (regZero, s) r = st r := by
  unfold execMove
  simp

theorem execMoves_nil (st : RegState) : execMoves st [] = st := rfl

theorem execMoves_cons (st : RegState) (m : Move) (ms : List Move) :
    execMoves st (m :: ms) = execMoves (execMove st m) ms := rfl

theorem execMoves_append (st : RegState) (ms1 ms2 : List Move) :
    execMoves st (ms1 ++ ms2) = execMoves (execMoves st ms1) ms2 := by
  unfold execMoves
  exact List.foldl_append

/-- Frame lemma: any register never written as a destination in `ms` is preserved. -/
theorem execMoves_untouched (st : RegState) (ms : List Move) {r : Reg}
    (h : ∀ m ∈ ms, m.1 ≠ r) :
    execMoves st ms r = st r := by
  induction ms generalizing st with
  | nil => rfl
  | cons m rest ih =>
    rw [execMoves_cons]
    have hm : r ≠ m.1 := Ne.symm (h m List.mem_cons_self)
    have hrest : ∀ q ∈ rest, q.1 ≠ r := fun q hq => h q (List.mem_cons_of_mem m hq)
    rw [ih (execMove st m) hrest, execMove_other hm]

/-- Architectural RV64 `ecall` lowering instruction stream. -/
inductive Rv64SyscallInst where
  | mv    (dst src : Reg)
  | liA7  (sysNr : Int)
  | ecall
  deriving DecidableEq, Repr

/-- Executes a single lowered RV64 syscall instruction on `RegState`. -/
def execInst (st : RegState) : Rv64SyscallInst → RegState
  | .mv dst src => execMove st (dst, src)
  | .liA7 sysNr => fun r => if r == regA7 then sysNr else st r
  | .ecall      => st

/-- Executes a lowered RV64 syscall instruction sequence. -/
def execProg (st : RegState) (prog : List Rv64SyscallInst) : RegState :=
  prog.foldl execInst st

theorem execProg_append (st : RegState) (p1 p2 : List Rv64SyscallInst) :
    execProg st (p1 ++ p2) = execProg (execProg st p1) p2 := by
  unfold execProg
  exact List.foldl_append

theorem execProg_map_mv (st : RegState) (ms : List Move) :
    execProg st (ms.map (fun m => Rv64SyscallInst.mv m.1 m.2)) = execMoves st ms := by
  induction ms generalizing st with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.map_cons, execProg, List.foldl_cons, execInst, execMoves_cons]
    exact ih (execMove st m)

/-! ## Section 4: Cycle-Breaking Topological Parallel-Move Scheduler -/

/-- Builds the initial list of non-trivial `(dst, src)` pending moves for `argSrcs`
    targeting `a0..a{k-1}`, eliding identity self-moves `src == dst`. -/
def initTasksAux : Nat → List Reg → List Move
  | _, []        => []
  | i, s :: rest =>
    let d := argReg i
    if s == d then initTasksAux (i + 1) rest
    else (d, s) :: initTasksAux (i + 1) rest

def initTasks (argSrcs : List Reg) : List Move :=
  initTasksAux 0 argSrcs

/-- Predicate: `d` is currently needed as a live source by some pending move in `tasks`. -/
def isLiveSrc (tasks : List Move) (d : Reg) : Bool :=
  tasks.any (fun p => p.2 == d)

/-- Predicate: move `p` is ready to emit without clobbering any live source in `tasks`. -/
def isReadyMove (tasks : List Move) (p : Move) : Bool :=
  !(isLiveSrc tasks p.1)

/-- Splits `tasks` at the first ready move, returning `some (readyMove, remainingTasks)`. -/
def extractReady (allTasks : List Move) : List Move → Option (Move × List Move)
  | []      => none
  | p :: ps =>
    if isReadyMove allTasks p then some (p, ps)
    else
      match extractReady allTasks ps with
      | none          => none
      | some (q, ps') => some (q, p :: ps')

/-- Rewrites every pending source equal to `saved` to point to the scratch register `tmp`. -/
def rewriteSrc (saved tmp : Reg) (tasks : List Move) : List Move :=
  tasks.map (fun p => if p.2 == saved then (p.1, tmp) else p)

/-- Cycle-breaking topological scheduling loop (mirrors `rv64_plan_syscall_moves` in
    `zed/backend/mcu_full/rv64_linux_abi.zed`). Returns `(emittedMoves, remainingTasks)`. -/
def scheduleLoop (tmp : Reg) : Nat → List Move → List Move × List Move
  | 0, tasks          => ([], tasks)
  | _, []             => ([], [])
  | fuel + 1, tasks   =>
    match extractReady tasks tasks with
    | some (m, rest) =>
      let (more, rem) := scheduleLoop tmp fuel rest
      (m :: more, rem)
    | none =>
      match tasks with
      | [] => ([], [])
      | (d0, _) :: _ =>
        let tasks' := rewriteSrc d0 tmp tasks
        let (more, rem) := scheduleLoop tmp fuel tasks'
        ((tmp, d0) :: more, rem)

/-- Default fuel matching `step < 24` in `rv64_linux_abi.zed`. -/
abbrev defaultFuel : Nat := 24

/-- Plans cycle-safe sequential `(dst, src)` moves for `argSrcs` into `a0..a{k-1}`. -/
def planSyscallMoves (argSrcs : List Reg) : List Move :=
  let tmp := pickScratch argSrcs
  (scheduleLoop tmp defaultFuel (initTasks argSrcs)).1

/-- Lowers a Linux RV64 `ecall` syscall (`a0..a{k-1}`, `a7 = sysNr`, `ecall`). -/
def lowerLinuxEcall (sysNr : Int) (argSrcs : List Reg) : Option (List Rv64SyscallInst) :=
  if argSrcs.length ≤ maxSysArgs && argSrcs.all isValidReg then
    let moves := planSyscallMoves argSrcs
    some (moves.map (fun m => Rv64SyscallInst.mv m.1 m.2) ++
          [Rv64SyscallInst.liA7 sysNr, Rv64SyscallInst.ecall])
  else
    none

/-! ## Section 5: Structural Lemmas for `isLiveSrc`, `extractReady`, and `rewriteSrc` -/

theorem isLiveSrc_iff (tasks : List Move) (d : Reg) :
    isLiveSrc tasks d = true ↔ ∃ p ∈ tasks, p.2 = d := by
  unfold isLiveSrc
  simp [List.any_eq_true]

theorem isLiveSrc_false_iff (tasks : List Move) (d : Reg) :
    isLiveSrc tasks d = false ↔ ∀ p ∈ tasks, p.2 ≠ d := by
  constructor
  · intro h p hp heq
    have ht : isLiveSrc tasks d = true := (isLiveSrc_iff tasks d).mpr ⟨p, hp, heq⟩
    rw [h] at ht
    cases ht
  · intro h
    cases hc : isLiveSrc tasks d with
    | false => rfl
    | true =>
      obtain ⟨p, hp, heq⟩ := (isLiveSrc_iff tasks d).mp hc
      exact absurd heq (h p hp)

theorem extractReady_some_spec {allTasks xs : List Move} {m : Move} {rest : List Move}
    (h : extractReady allTasks xs = some (m, rest)) :
    isReadyMove allTasks m = true ∧
    m ∈ xs ∧
    (∀ q ∈ rest, q ∈ xs) ∧
    (∀ q ∈ xs, q = m ∨ q ∈ rest) ∧
    rest.length + 1 = xs.length := by
  induction xs generalizing rest with
  | nil => simp [extractReady] at h
  | cons p ps ih =>
    unfold extractReady at h
    by_cases hp : isReadyMove allTasks p = true
    · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨hp, List.mem_cons_self, fun q hq => List.mem_cons_of_mem p hq, ?_, rfl⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl rfl
      · exact Or.inr hq'
    · have hpf : isReadyMove allTasks p = false := by
        cases hc : isReadyMove allTasks p <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : extractReady allTasks ps with
      | none => rw [hrec] at h; cases h
      | some pair =>
        rcases pair with ⟨q, ps'⟩
        rw [hrec] at h
        injection h with hpair
        injection hpair with hqm hrest
        subst hqm hrest
        obtain ⟨hq_ready, hq_mem, hsub, hcov, hlen⟩ := ih hrec
        refine ⟨hq_ready, List.mem_cons_of_mem p hq_mem, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem p (hsub x hx')
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inr List.mem_cons_self
          · rcases hcov x hx' with rfl | hx''
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem p hx'')
        · simp only [List.length_cons]
          omega

theorem extractReady_nodup_dsts {allTasks xs : List Move} {m : Move} {rest : List Move}
    (h : extractReady allTasks xs = some (m, rest))
    (hnd : (xs.map Prod.fst).Nodup) :
    (rest.map Prod.fst).Nodup ∧ m.1 ∉ rest.map Prod.fst := by
  induction xs generalizing rest with
  | nil => simp [extractReady] at h
  | cons p ps ih =>
    unfold extractReady at h
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hp : isReadyMove allTasks p = true
    · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hnd.2, hnd.1⟩
    · have hpf : isReadyMove allTasks p = false := by
        cases hc : isReadyMove allTasks p <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : extractReady allTasks ps with
      | none => rw [hrec] at h; cases h
      | some pair =>
        rcases pair with ⟨q, ps'⟩
        rw [hrec] at h
        injection h with hpair
        injection hpair with hqm hrest
        subst hqm hrest
        obtain ⟨hnd_ps', hq_not_ps'⟩ := ih hrec hnd.2
        obtain ⟨_, hq_mem, hsub, _, _⟩ := extractReady_some_spec hrec
        have hp_not_ps' : p.1 ∉ ps'.map Prod.fst := by
          intro hmem
          obtain ⟨x, hx_ps', hx_eq⟩ := List.mem_map.mp hmem
          exact hnd.1 (List.mem_map.mpr ⟨x, hsub x hx_ps', hx_eq⟩)
        have hq_ne_p : q.1 ≠ p.1 := by
          intro heq
          exact hnd.1 (List.mem_map.mpr ⟨q, hq_mem, heq⟩)
        constructor
        · simp only [List.map_cons]
          exact List.nodup_cons.mpr ⟨hp_not_ps', hnd_ps'⟩
        · simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨hq_ne_p, hq_not_ps'⟩

theorem extractReady_none_iff {allTasks xs : List Move} :
    extractReady allTasks xs = none ↔ ∀ p ∈ xs, isReadyMove allTasks p = false := by
  induction xs with
  | nil => simp [extractReady]
  | cons p ps ih =>
    unfold extractReady
    by_cases hp : isReadyMove allTasks p = true
    · simp only [hp, ↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      have hcontra := hall p List.mem_cons_self
      rw [hp] at hcontra
      cases hcontra
    · have hpf : isReadyMove allTasks p = false := by
        cases hc : isReadyMove allTasks p <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      cases hrec : extractReady allTasks ps with
      | none =>
        have hall := ih.mp hrec
        simp only [true_iff]
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hpf
        · exact hall q hq'
      | some pair =>
        simp only [reduceCtorEq, false_iff]
        intro hall
        have hnone := ih.mpr (fun q hq => hall q (List.mem_cons_of_mem p hq))
        rw [hnone] at hrec
        cases hrec

theorem rewriteSrc_length (saved tmp : Reg) (tasks : List Move) :
    (rewriteSrc saved tmp tasks).length = tasks.length := by
  unfold rewriteSrc
  exact List.length_map _

theorem rewriteSrc_map_fst (saved tmp : Reg) (tasks : List Move) :
    (rewriteSrc saved tmp tasks).map Prod.fst = tasks.map Prod.fst := by
  induction tasks with
  | nil => rfl
  | cons p ps ih =>
    unfold rewriteSrc at ih ⊢
    rw [List.map_cons, List.map_cons, List.map_cons, ih]
    by_cases h : (p.2 == saved) = true
    · simp [h]
    · have hf : (p.2 == saved) = false := by
        cases hc : (p.2 == saved) <;> simp_all
      simp [hf]

theorem rewriteSrc_eliminates_src {saved tmp : Reg} (hne : tmp ≠ saved) (tasks : List Move) :
    isLiveSrc (rewriteSrc saved tmp tasks) saved = false := by
  apply (isLiveSrc_false_iff _ _).mpr
  intro q hq
  unfold rewriteSrc at hq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  by_cases h : (p.2 == saved) = true
  · simp [h, hne]
  · have hf : (p.2 == saved) = false := by
      cases hc : (p.2 == saved) <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    intro heq
    have ht : (p.2 == saved) = true := beq_iff_eq.mpr heq
    rw [hf] at ht
    cases ht

/-- Crucial cycle-breaking pigeonhole theorem: when `extractReady tasks tasks = none` and
    `tasks` has distinct destinations, EVERY pending source is a pending destination.
    Hence any scratch register `tmp ∉ tasks.map Prod.fst` is guaranteed NOT to be a live
    source in `tasks`! -/
theorem scratch_not_live_on_cycle {tasks : List Move} {tmp : Reg}
    (hnd : (tasks.map Prod.fst).Nodup)
    (htmp_not_dst : tmp ∉ tasks.map Prod.fst)
    (hnone : extractReady tasks tasks = none) :
    isLiveSrc tasks tmp = false := by
  have hall_not_ready := extractReady_none_iff.mp hnone
  have hsub : ∀ d ∈ tasks.map Prod.fst, d ∈ tasks.map Prod.snd := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    have hnr := hall_not_ready p hp
    unfold isReadyMove at hnr
    have hlive : isLiveSrc tasks p.1 = true := by
      cases hl : isLiveSrc tasks p.1 <;> simp_all
    obtain ⟨q, hq, hq_eq⟩ := (isLiveSrc_iff tasks p.1).mp hlive
    exact List.mem_map.mpr ⟨q, hq, hq_eq⟩
  have hlen : (tasks.map Prod.fst).length = (tasks.map Prod.snd).length := by
    simp
  have hrev := mem_of_nodup_eq_len_subset (tasks.map Prod.fst) (tasks.map Prod.snd) hnd hlen hsub
  apply (isLiveSrc_false_iff tasks tmp).mpr
  intro q hq heq
  have hmem_snd : tmp ∈ tasks.map Prod.snd := List.mem_map.mpr ⟨q, hq, heq⟩
  exact htmp_not_dst (hrev tmp hmem_snd)

/-! ## Section 6: Strict Termination Measure and Complete Exhaustion -/

/-- Exact termination measure: `2 * tasks.length + (0 if ready else 1)`.
    Strictly decreases by at least 1 on every ready-emit or cycle-break step! -/
def schedMeasure (tasks : List Move) : Nat :=
  2 * tasks.length + match extractReady tasks tasks with | some _ => 0 | none => 1

theorem schedMeasure_le (tasks : List Move) : schedMeasure tasks ≤ 2 * tasks.length + 1 := by
  unfold schedMeasure
  cases h : extractReady tasks tasks with
  | none => simp only []; omega
  | some _ => simp only []; omega

/-- Helper: rewriting `p.1 → tmp` in `p :: ps` guarantees at least one ready move exists. -/
theorem extractReady_some_after_rewriteSrc {p : Move} {ps : List Move} {tmp : Reg}
    (htmp_ne : tmp ≠ p.1) :
    ∃ pair, extractReady (rewriteSrc p.1 tmp (p :: ps)) (rewriteSrc p.1 tmp (p :: ps)) = some pair := by
  let tasks' := rewriteSrc p.1 tmp (p :: ps)
  have hd0_not_live : isLiveSrc tasks' p.1 = false :=
    rewriteSrc_eliminates_src htmp_ne (p :: ps)
  cases he : extractReady tasks' tasks' with
  | some pair => exact ⟨pair, rfl⟩
  | none =>
    have hall := extractReady_none_iff.mp he
    have hp'_mem : (if p.2 == p.1 then (p.1, tmp) else p) ∈ tasks' :=
      List.mem_map.mpr ⟨p, List.mem_cons_self, rfl⟩
    have hnr := hall _ hp'_mem
    unfold isReadyMove at hnr
    have hfst : (if p.2 == p.1 then (p.1, tmp) else p).1 = p.1 := by
      cases hc : (p.2 == p.1) <;> simp
    rw [hfst, hd0_not_live] at hnr
    simp at hnr

/-- When `fuel ≥ schedMeasure tasks`, `scheduleLoop` completely exhausts all pending tasks
    (returns `rem = []`), provided `tmp` is disjoint from pending destinations. -/
theorem scheduleLoop_terminates (tmp : Reg) :
    ∀ (fuel : Nat) (tasks : List Move),
      (tasks.map Prod.fst).Nodup →
      tmp ∉ tasks.map Prod.fst →
      schedMeasure tasks ≤ fuel →
      (scheduleLoop tmp fuel tasks).2 = []
  | 0, [], _, _, _ => rfl
  | 0, _ :: _, _, _, hle => by
    unfold schedMeasure at hle
    simp only [List.length_cons] at hle
    omega
  | _ + 1, [], _, _, _ => rfl
  | fuel + 1, p :: ps, hnd, htmp, hle => by
    unfold scheduleLoop
    cases hrec : extractReady (p :: ps) (p :: ps) with
    | some pair =>
      rcases pair with ⟨m, rest⟩
      simp only []
      obtain ⟨_, _, hsub, _, hlen_rest⟩ := extractReady_some_spec hrec
      obtain ⟨hnd_rest, _⟩ := extractReady_nodup_dsts hrec hnd
      have htmp_rest : tmp ∉ rest.map Prod.fst := by
        intro hmem
        obtain ⟨q, hq_rest, hq_eq⟩ := List.mem_map.mp hmem
        exact htmp (List.mem_map.mpr ⟨q, hsub q hq_rest, hq_eq⟩)
      have hmeas_rest : schedMeasure rest ≤ fuel := by
        have h1 := schedMeasure_le rest
        unfold schedMeasure at hle
        rw [hrec] at hle
        simp only [List.length_cons] at hlen_rest hle
        omega
      exact scheduleLoop_terminates tmp fuel rest hnd_rest htmp_rest hmeas_rest
    | none =>
      simp only []
      have htmp_ne_d0 : tmp ≠ p.1 := by
        intro heq
        exact htmp (List.mem_map.mpr ⟨p, List.mem_cons_self, heq.symm⟩)
      have hnd' : ((rewriteSrc p.1 tmp (p :: ps)).map Prod.fst).Nodup := by
        rw [rewriteSrc_map_fst]; exact hnd
      have htmp' : tmp ∉ (rewriteSrc p.1 tmp (p :: ps)).map Prod.fst := by
        rw [rewriteSrc_map_fst]; exact htmp
      obtain ⟨pair, hpair⟩ := extractReady_some_after_rewriteSrc (ps := ps) htmp_ne_d0
      have hmeas' : schedMeasure (rewriteSrc p.1 tmp (p :: ps)) ≤ fuel := by
        unfold schedMeasure at hle ⊢
        rw [hrec] at hle
        rw [hpair, rewriteSrc_length]
        simp only [] at hle ⊢
        omega
      exact scheduleLoop_terminates tmp fuel (rewriteSrc p.1 tmp (p :: ps)) hnd' htmp' hmeas'

/-- Move-count upper bound: `scheduleLoop` emits at most `schedMeasure tasks` moves. -/
theorem scheduleLoop_moves_le (tmp : Reg) :
    ∀ (fuel : Nat) (tasks : List Move),
      (tasks.map Prod.fst).Nodup →
      tmp ∉ tasks.map Prod.fst →
      (scheduleLoop tmp fuel tasks).1.length ≤ schedMeasure tasks
  | 0, _, _, _ => by simp [scheduleLoop]
  | _ + 1, [], _, _ => by simp [scheduleLoop]
  | fuel + 1, p :: ps, hnd, htmp => by
    unfold scheduleLoop
    cases hrec : extractReady (p :: ps) (p :: ps) with
    | some pair =>
      rcases pair with ⟨m, rest⟩
      simp only [List.length_cons]
      obtain ⟨_, _, hsub, _, hlen_rest⟩ := extractReady_some_spec hrec
      obtain ⟨hnd_rest, _⟩ := extractReady_nodup_dsts hrec hnd
      have htmp_rest : tmp ∉ rest.map Prod.fst := by
        intro hmem
        obtain ⟨q, hq_rest, hq_eq⟩ := List.mem_map.mp hmem
        exact htmp (List.mem_map.mpr ⟨q, hsub q hq_rest, hq_eq⟩)
      have ih := scheduleLoop_moves_le tmp fuel rest hnd_rest htmp_rest
      have h1 := schedMeasure_le rest
      unfold schedMeasure
      rw [hrec]
      simp only [List.length_cons] at hlen_rest ⊢
      omega
    | none =>
      simp only [List.length_cons]
      have htmp_ne_d0 : tmp ≠ p.1 := by
        intro heq
        exact htmp (List.mem_map.mpr ⟨p, List.mem_cons_self, heq.symm⟩)
      have hnd' : ((rewriteSrc p.1 tmp (p :: ps)).map Prod.fst).Nodup := by
        rw [rewriteSrc_map_fst]; exact hnd
      have htmp' : tmp ∉ (rewriteSrc p.1 tmp (p :: ps)).map Prod.fst := by
        rw [rewriteSrc_map_fst]; exact htmp
      have ih := scheduleLoop_moves_le tmp fuel (rewriteSrc p.1 tmp (p :: ps)) hnd' htmp'
      obtain ⟨pair, hpair⟩ := extractReady_some_after_rewriteSrc (ps := ps) htmp_ne_d0
      unfold schedMeasure at ih ⊢
      rw [hrec]
      rw [hpair, rewriteSrc_length] at ih
      simp only [] at ih ⊢
      omega

/-! ## Section 7: Core Semantic Invariant and Clobber-Free Soundness Proof -/

/-- Every emitted move writes ONLY to a pending destination or to `tmp`. -/
theorem scheduleLoop_writes_subset (tmp : Reg) :
    ∀ (fuel : Nat) (tasks : List Move) (m : Move),
      m ∈ (scheduleLoop tmp fuel tasks).1 →
      m.1 = tmp ∨ m.1 ∈ tasks.map Prod.fst
  | 0, _, _, hm => by simp [scheduleLoop] at hm
  | _ + 1, [], _, hm => by simp [scheduleLoop] at hm
  | fuel + 1, p :: ps, m, hm => by
    unfold scheduleLoop at hm
    cases hrec : extractReady (p :: ps) (p :: ps) with
    | some pair =>
      rcases pair with ⟨r, rest⟩
      rw [hrec] at hm
      simp only [List.mem_cons] at hm
      obtain ⟨_, hr_mem, hsub, _, _⟩ := extractReady_some_spec hrec
      rcases hm with hmr | hm'
      · rw [hmr]
        exact Or.inr (List.mem_map.mpr ⟨r, hr_mem, rfl⟩)
      · rcases scheduleLoop_writes_subset tmp fuel rest m hm' with htmp | hrest
        · exact Or.inl htmp
        · obtain ⟨q, hq_rest, hq_eq⟩ := List.mem_map.mp hrest
          exact Or.inr (List.mem_map.mpr ⟨q, hsub q hq_rest, hq_eq⟩)
    | none =>
      rw [hrec] at hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact Or.inl rfl
      · rcases scheduleLoop_writes_subset tmp fuel (rewriteSrc p.1 tmp (p :: ps)) m hm' with
          htmp | hrew
        · exact Or.inl htmp
        · rw [rewriteSrc_map_fst] at hrew
          exact Or.inr hrew

/-- Master Loop Soundness Theorem:
    Starting from any register state `st` and any pending task list `tasks` whose
    destinations are duplicate-free, nonzero, and disjoint from `tmp ≠ 0`, executing
    the planned moves from `scheduleLoop tmp fuel tasks` (with `schedMeasure tasks ≤ fuel`):
      1. Sets every destination `d` with `(d, s) ∈ tasks` to its exact pre-loop source
         value `st s` (zero clobbering!).
      2. Preserves every register `r` that is neither `tmp` nor a pending destination. -/
theorem scheduleLoop_sound (tmp : Reg) (htmp_nz : tmp ≠ regZero) :
    ∀ (fuel : Nat) (tasks : List Move) (st : RegState),
      (tasks.map Prod.fst).Nodup →
      tmp ∉ tasks.map Prod.fst →
      (∀ p ∈ tasks, p.1 ≠ regZero) →
      schedMeasure tasks ≤ fuel →
      (∀ p ∈ tasks, execMoves st (scheduleLoop tmp fuel tasks).1 p.1 = st p.2) ∧
      (∀ r, r ≠ tmp → r ∉ tasks.map Prod.fst →
        execMoves st (scheduleLoop tmp fuel tasks).1 r = st r)
  | 0, [], _, _, _, _, _ => ⟨(fun _ hp => nomatch hp), (fun _ _ _ => rfl)⟩
  | 0, _ :: _, _, _, _, _, hle => by
    unfold schedMeasure at hle
    simp only [List.length_cons] at hle
    omega
  | _ + 1, [], _, _, _, _, _ => ⟨(fun _ hp => nomatch hp), (fun _ _ _ => rfl)⟩
  | fuel + 1, p :: ps, st, hnd, htmp, hnz, hle => by
    unfold scheduleLoop
    cases hrec : extractReady (p :: ps) (p :: ps) with
    | some pair =>
      rcases pair with ⟨m, rest⟩
      simp only [execMoves_cons]
      obtain ⟨hm_ready, hm_mem, hsub, hcov, hlen_rest⟩ := extractReady_some_spec hrec
      obtain ⟨hnd_rest, hm_not_rest⟩ := extractReady_nodup_dsts hrec hnd
      have htmp_rest : tmp ∉ rest.map Prod.fst := by
        intro hmem
        obtain ⟨q, hq_rest, hq_eq⟩ := List.mem_map.mp hmem
        exact htmp (List.mem_map.mpr ⟨q, hsub q hq_rest, hq_eq⟩)
      have hnz_rest : ∀ q ∈ rest, q.1 ≠ regZero :=
        fun q hq => hnz q (hsub q hq)
      have hmeas_rest : schedMeasure rest ≤ fuel := by
        have h1 := schedMeasure_le rest
        unfold schedMeasure at hle
        rw [hrec] at hle
        simp only [List.length_cons] at hlen_rest hle
        omega
      obtain ⟨ih_tasks, ih_frame⟩ :=
        scheduleLoop_sound tmp htmp_nz fuel rest (execMove st m) hnd_rest htmp_rest hnz_rest hmeas_rest
      have hm_not_live : ∀ q ∈ p :: ps, q.2 ≠ m.1 := by
        unfold isReadyMove at hm_ready
        have hlf : isLiveSrc (p :: ps) m.1 = false := by
          cases hl : isLiveSrc (p :: ps) m.1 <;> simp_all
        exact (isLiveSrc_false_iff (p :: ps) m.1).mp hlf
      have hm_ne_tmp : m.1 ≠ tmp := by
        intro heq
        exact htmp (List.mem_map.mpr ⟨m, hm_mem, heq⟩)
      constructor
      · intro q hq
        rcases hcov q hq with hqm | hq_rest
        · subst hqm
          rw [ih_frame q.1 hm_ne_tmp hm_not_rest]
          exact execMove_dst (hnz q hm_mem)
        · rw [ih_tasks q hq_rest]
          exact execMove_other (hm_not_live q (hsub q hq_rest))
      · intro r hr_tmp hr_not_dst
        have hr_ne_m : r ≠ m.1 := by
          intro heq
          exact hr_not_dst (List.mem_map.mpr ⟨m, hm_mem, heq.symm⟩)
        have hr_not_rest : r ∉ rest.map Prod.fst := by
          intro hmem
          obtain ⟨q, hq_rest, hq_eq⟩ := List.mem_map.mp hmem
          exact hr_not_dst (List.mem_map.mpr ⟨q, hsub q hq_rest, hq_eq⟩)
        rw [ih_frame r hr_tmp hr_not_rest, execMove_other hr_ne_m]
    | none =>
      simp only [execMoves_cons]
      have htmp_ne_d0 : tmp ≠ p.1 := by
        intro heq
        exact htmp (List.mem_map.mpr ⟨p, List.mem_cons_self, heq.symm⟩)
      have hnd' : ((rewriteSrc p.1 tmp (p :: ps)).map Prod.fst).Nodup := by
        rw [rewriteSrc_map_fst]; exact hnd
      have htmp' : tmp ∉ (rewriteSrc p.1 tmp (p :: ps)).map Prod.fst := by
        rw [rewriteSrc_map_fst]; exact htmp
      have hnz' : ∀ q ∈ rewriteSrc p.1 tmp (p :: ps), q.1 ≠ regZero := by
        intro q hq
        obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hq
        cases hc : (orig.2 == p.1) <;> simp [hnz orig horig]
      obtain ⟨pair, hpair⟩ := extractReady_some_after_rewriteSrc (ps := ps) htmp_ne_d0
      have hmeas' : schedMeasure (rewriteSrc p.1 tmp (p :: ps)) ≤ fuel := by
        unfold schedMeasure at hle ⊢
        rw [hrec] at hle
        rw [hpair, rewriteSrc_length]
        simp only [] at hle ⊢
        omega
      have htmp_not_live : ∀ q ∈ p :: ps, q.2 ≠ tmp :=
        (isLiveSrc_false_iff (p :: ps) tmp).mp (scratch_not_live_on_cycle hnd htmp hrec)
      obtain ⟨ih_tasks, ih_frame⟩ :=
        scheduleLoop_sound tmp htmp_nz fuel (rewriteSrc p.1 tmp (p :: ps))
          (execMove st (tmp, p.1)) hnd' htmp' hnz' hmeas'
      constructor
      · intro q hq
        have hq'_mem : (if q.2 == p.1 then (q.1, tmp) else q) ∈ rewriteSrc p.1 tmp (p :: ps) :=
          List.mem_map.mpr ⟨q, hq, rfl⟩
        have hq'_res := ih_tasks _ hq'_mem
        cases hc : (q.2 == p.1) with
        | true =>
          have hq2 : q.2 = p.1 := beq_iff_eq.mp hc
          simp only [hc, ↓reduceIte] at hq'_res
          rw [hq'_res, execMove_dst htmp_nz, hq2]
        | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hq'_res
          rw [hq'_res, execMove_other (htmp_not_live q hq)]
      · intro r hr_tmp hr_not_dst
        have hr_not_dst' : r ∉ (rewriteSrc p.1 tmp (p :: ps)).map Prod.fst := by
          rw [rewriteSrc_map_fst]; exact hr_not_dst
        rw [ih_frame r hr_tmp hr_not_dst', execMove_other hr_tmp]

/-! ## Section 8: Connecting `initTasks` to `argSrcs` and End-to-End `ecall` Soundness -/

theorem initTasksAux_length_le (base : Nat) (xs : List Reg) :
    (initTasksAux base xs).length ≤ xs.length := by
  induction xs generalizing base with
  | nil => simp [initTasksAux]
  | cons s rest ih =>
    unfold initTasksAux
    cases h : (s == argReg base) with
    | true =>
      simp only [h, ↓reduceIte, List.length_cons]
      have := ih (base + 1)
      omega
    | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih (base + 1)
      omega

theorem initTasksAux_dst_range (base : Nat) (xs : List Reg) :
    ∀ p ∈ initTasksAux base xs, ∃ k < xs.length, p.1 = argReg (base + k) := by
  induction xs generalizing base with
  | nil => intro _ hp; cases hp
  | cons s rest ih =>
    intro p hp
    unfold initTasksAux at hp
    cases h : (s == argReg base) with
    | true =>
      simp only [h, ↓reduceIte] at hp
      obtain ⟨k, hk, heq⟩ := ih (base + 1) p hp
      refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_⟩
      dsimp only [argReg, regA0, Reg] at heq ⊢
      omega
    | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · refine ⟨0, by simp, ?_⟩
        dsimp only [argReg, regA0, Reg]
        omega
      · obtain ⟨k, hk, heq⟩ := ih (base + 1) p hp'
        refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_⟩
        dsimp only [argReg, regA0, Reg] at heq ⊢
        omega

theorem initTasksAux_nodup_dsts (base : Nat) (xs : List Reg) :
    ((initTasksAux base xs).map Prod.fst).Nodup := by
  induction xs generalizing base with
  | nil => simp [initTasksAux]
  | cons s rest ih =>
    unfold initTasksAux
    cases h : (s == argReg base) with
    | true =>
      simp only [h, ↓reduceIte]
      exact ih (base + 1)
    | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      apply List.nodup_cons.mpr
      refine ⟨?_, ih (base + 1)⟩
      intro hmem
      obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hmem
      obtain ⟨k, _, hk_eq⟩ := initTasksAux_dst_range (base + 1) rest p hp
      dsimp only [argReg, regA0, Reg] at hp_eq hk_eq
      omega

theorem initTasksAux_getElem (base : Nat) (xs : List Reg) (i : Nat) (hi : i < xs.length) :
    (xs[i] = argReg (base + i) ∧ argReg (base + i) ∉ (initTasksAux base xs).map Prod.fst) ∨
    (argReg (base + i), xs[i]) ∈ initTasksAux base xs := by
  induction xs generalizing base i with
  | nil => simp at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      unfold initTasksAux
      cases h : (s == argReg base) with
      | true =>
        left
        refine ⟨beq_iff_eq.mp h, ?_⟩
        simp only [h, ↓reduceIte]
        intro hmem
        obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hmem
        obtain ⟨k, _, hk_eq⟩ := initTasksAux_dst_range (base + 1) rest p hp
        dsimp only [argReg, regA0, Reg] at hp_eq hk_eq
        omega
      | false =>
        right
        simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, true_or]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have hi' : i' < rest.length := by simp only [List.length_cons] at hi; omega
      have harg_eq : argReg (base + (i' + 1)) = argReg (base + 1 + i') := by
        dsimp only [argReg, regA0]; omega
      rw [harg_eq]
      rcases ih (base + 1) i' hi' with ⟨hself, hnot⟩ | hmem
      · left
        refine ⟨hself, ?_⟩
        unfold initTasksAux
        cases h : (s == argReg base) with
        | true =>
          simp only [h, ↓reduceIte]
          exact hnot
        | false =>
          simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, not_or]
          refine ⟨?_, hnot⟩
          dsimp only [argReg, regA0]
          omega
      · right
        unfold initTasksAux
        cases h : (s == argReg base) with
        | true =>
          simp only [h, ↓reduceIte]
          exact hmem
        | false =>
          simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          exact Or.inr hmem

theorem initTasks_length_le (argSrcs : List Reg) :
    (initTasks argSrcs).length ≤ argSrcs.length :=
  initTasksAux_length_le 0 argSrcs

theorem initTasks_nodup_dsts (argSrcs : List Reg) :
    ((initTasks argSrcs).map Prod.fst).Nodup :=
  initTasksAux_nodup_dsts 0 argSrcs

theorem initTasks_dst_in_args (argSrcs : List Reg) :
    ∀ p ∈ initTasks argSrcs, ∃ i < argSrcs.length, p.1 = argReg i := by
  intro p hp
  obtain ⟨k, hk, heq⟩ := initTasksAux_dst_range 0 argSrcs p hp
  exact ⟨k, hk, by simpa using heq⟩

theorem initTasks_dst_ne_zero (argSrcs : List Reg) :
    ∀ p ∈ initTasks argSrcs, p.1 ≠ regZero := by
  intro p hp
  obtain ⟨_, _, heq⟩ := initTasks_dst_in_args argSrcs p hp
  rw [heq]
  exact argReg_ne_zero

theorem initTasks_measure_le_defaultFuel {argSrcs : List Reg} (hlen : argSrcs.length ≤ maxSysArgs) :
    schedMeasure (initTasks argSrcs) ≤ defaultFuel := by
  have h1 := schedMeasure_le (initTasks argSrcs)
  have h2 := initTasks_length_le argSrcs
  dsimp only [maxSysArgs, defaultFuel] at *
  omega

/-- Main Parallel-Move Soundness Theorem (`planSyscallMoves_sound`):
    For ANY `argSrcs` with `argSrcs.length ≤ 6` and ANY initial register state `st`:
      1. Every syscall argument register `a_i` (`i < argSrcs.length`) holds the exact
         initial value `st (argSrcs[i])` after executing `planSyscallMoves argSrcs`.
      2. Every register `r` outside `{a_0..a_{k-1}, pickScratch argSrcs}` is untouched
         (including `x0`, `a7`, unused `a_j`, `s0..s11`, `sp`, `ra`, `gp`, `tp`).
      3. The planned sequence has length at most `2 * argSrcs.length + 1` (at most `13`). -/
theorem planSyscallMoves_sound {argSrcs : List Reg} (hlen : argSrcs.length ≤ maxSysArgs)
    (st : RegState) :
    (∀ (i : Nat) (hi : i < argSrcs.length),
      execMoves st (planSyscallMoves argSrcs) (argReg i) = st (argSrcs[i])) ∧
    (∀ r, r ≠ pickScratch argSrcs → (∀ i < argSrcs.length, r ≠ argReg i) →
      execMoves st (planSyscallMoves argSrcs) r = st r) ∧
    (planSyscallMoves argSrcs).length ≤ 2 * argSrcs.length + 1 := by
  let tmp := pickScratch argSrcs
  let tasks := initTasks argSrcs
  have htmp_nz : tmp ≠ regZero := pickScratch_ne_zero argSrcs
  have hnd : (tasks.map Prod.fst).Nodup := initTasks_nodup_dsts argSrcs
  have htmp_not_dst : tmp ∉ tasks.map Prod.fst := by
    intro hmem
    obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hmem
    obtain ⟨i, hi, hi_eq⟩ := initTasks_dst_in_args argSrcs p hp
    have hi6 : i < maxSysArgs := Nat.lt_of_lt_of_le hi hlen
    exact pickScratch_disjoint_argReg argSrcs hi6 (hp_eq.symm.trans hi_eq)
  have hnz : ∀ p ∈ tasks, p.1 ≠ regZero := initTasks_dst_ne_zero argSrcs
  have hfuel : schedMeasure tasks ≤ defaultFuel := initTasks_measure_le_defaultFuel hlen
  obtain ⟨h_tasks, h_frame⟩ :=
    scheduleLoop_sound tmp htmp_nz defaultFuel tasks st hnd htmp_not_dst hnz hfuel
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold planSyscallMoves
    have hge := initTasksAux_getElem 0 argSrcs i hi
    simp only [Nat.zero_add] at hge
    rcases hge with ⟨hself, hnot_dst⟩ | hmem
    · have hi6 : i < maxSysArgs := Nat.lt_of_lt_of_le hi hlen
      have hne_tmp : argReg i ≠ tmp := Ne.symm (pickScratch_disjoint_argReg argSrcs hi6)
      rw [h_frame (argReg i) hne_tmp hnot_dst, hself]
    · exact h_tasks (argReg i, argSrcs[i]) hmem
  · intro r hr_tmp hr_not_arg
    unfold planSyscallMoves
    have hr_not_dst : r ∉ tasks.map Prod.fst := by
      intro hmem
      obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hmem
      obtain ⟨i, hi, hi_eq⟩ := initTasks_dst_in_args argSrcs p hp
      exact hr_not_arg i hi (hp_eq.symm.trans hi_eq)
    exact h_frame r hr_tmp hr_not_dst
  · change (scheduleLoop tmp defaultFuel tasks).1.length ≤ 2 * argSrcs.length + 1
    have h1 := scheduleLoop_moves_le tmp defaultFuel tasks hnd htmp_not_dst
    have h2 := schedMeasure_le tasks
    have h3 : tasks.length ≤ argSrcs.length := initTasks_length_le argSrcs
    omega

/-- Helper unfolding `execProg` over the lowered `moves ++ [liA7 sysNr, ecall]` stream. -/
theorem execProg_lowered_stream (st : RegState) (moves : List Move) (sysNr : Int) :
    execProg st (moves.map (fun m => Rv64SyscallInst.mv m.1 m.2) ++
                 [Rv64SyscallInst.liA7 sysNr, Rv64SyscallInst.ecall]) =
    execInst (execInst (execMoves st moves) (.liA7 sysNr)) .ecall := by
  rw [execProg_append, execProg_map_mv]
  rfl

/-- End-to-End RV64 Linux `ecall` Lowering Soundness Theorem (`lowerLinuxEcall_sound`):
    For any syscall number `sysNr`, valid argument source list `argSrcs` (`length ≤ 6`),
    and initial register state `st`:
      - `lowerLinuxEcall sysNr argSrcs` succeeds with `some prog`.
      - At `ecall`, every `a_i` (`i < argSrcs.length`) holds `st (argSrcs[i])`.
      - At `ecall`, `a7` holds `sysNr`.
      - Every callee-saved register (`s0..s11`), special register (`x0`, `ra`, `sp`, `gp`, `tp`),
        and unused argument register `a_j` (`argSrcs.length ≤ j < 6`) is preserved unchanged. -/
theorem lowerLinuxEcall_sound {sysNr : Int} {argSrcs : List Reg}
    (hlen : argSrcs.length ≤ maxSysArgs)
    (hvalid : ∀ r ∈ argSrcs, isValidReg r = true)
    (st : RegState) :
    ∃ prog, lowerLinuxEcall sysNr argSrcs = some prog ∧
      (∀ (i : Nat) (hi : i < argSrcs.length),
        execProg st prog (argReg i) = st (argSrcs[i])) ∧
      execProg st prog regA7 = sysNr ∧
      (∀ r, isCalleeSaved r = true → execProg st prog r = st r) ∧
      (∀ r, isSpecialPreserved r = true → execProg st prog r = st r) ∧
      (∀ j, argSrcs.length ≤ j → j < maxSysArgs →
        execProg st prog (argReg j) = st (argReg j)) := by
  have hall : argSrcs.all isValidReg = true := List.all_eq_true.mpr hvalid
  have hcond : (argSrcs.length ≤ maxSysArgs && argSrcs.all isValidReg) = true := by
    simp [hlen, hall]
  let moves := planSyscallMoves argSrcs
  let prog := moves.map (fun m => Rv64SyscallInst.mv m.1 m.2) ++
              [Rv64SyscallInst.liA7 sysNr, Rv64SyscallInst.ecall]
  refine ⟨prog, by unfold lowerLinuxEcall; simp [hcond, prog, moves], ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [execProg_lowered_stream]
    have hne : argReg i ≠ regA7 := argReg_ne_a7 (Nat.lt_of_lt_of_le hi hlen)
    simp only [execInst, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact (planSyscallMoves_sound hlen st).1 i hi
  · rw [execProg_lowered_stream]
    simp [execInst]
  · intro r hcs
    rw [execProg_lowered_stream]
    have hne_a7 : r ≠ regA7 := by
      intro heq; rw [heq] at hcs; cases hcs
    have hne_tmp : r ≠ pickScratch argSrcs := by
      intro heq
      have hcf := pickScratch_not_calleeSaved argSrcs
      rw [← heq, hcs] at hcf; cases hcf
    have hne_arg : ∀ i < argSrcs.length, r ≠ argReg i := by
      intro i hi heq
      have hcf := argReg_not_calleeSaved (Nat.lt_of_lt_of_le hi hlen)
      rw [← heq, hcs] at hcf; cases hcf
    simp only [execInst, beq_false_of_ne hne_a7, Bool.false_eq_true, ↓reduceIte]
    exact (planSyscallMoves_sound hlen st).2.1 r hne_tmp hne_arg
  · intro r hsp
    rw [execProg_lowered_stream]
    have hne_a7 : r ≠ regA7 := by
      intro heq; rw [heq] at hsp; cases hsp
    have hne_tmp : r ≠ pickScratch argSrcs := by
      intro heq
      have hspf := tempPool_not_specialPreserved (pickScratch_mem_tempPool argSrcs)
      rw [← heq, hsp] at hspf; cases hspf
    have hne_arg : ∀ i < argSrcs.length, r ≠ argReg i := by
      intro i _ heq
      have hspf := argReg_not_specialPreserved (i := i)
      rw [← heq, hsp] at hspf; cases hspf
    simp only [execInst, beq_false_of_ne hne_a7, Bool.false_eq_true, ↓reduceIte]
    exact (planSyscallMoves_sound hlen st).2.1 r hne_tmp hne_arg
  · intro j hge hlt
    rw [execProg_lowered_stream]
    have hne_a7 : argReg j ≠ regA7 := argReg_ne_a7 hlt
    have hne_tmp : argReg j ≠ pickScratch argSrcs :=
      Ne.symm (pickScratch_disjoint_argReg argSrcs hlt)
    have hne_arg : ∀ i < argSrcs.length, argReg j ≠ argReg i := by
      intro i hi heq
      have := argReg_injective heq
      omega
    simp only [execInst, beq_false_of_ne hne_a7, Bool.false_eq_true, ↓reduceIte]
    exact (planSyscallMoves_sound hlen st).2.1 (argReg j) hne_tmp hne_arg

/-- Arity fail-closed theorem: syscalls with `> 6` arguments are rejected. -/
theorem lowerLinuxEcall_rejects_too_many_args {sysNr : Int} {argSrcs : List Reg}
    (hgt : maxSysArgs < argSrcs.length) :
    lowerLinuxEcall sysNr argSrcs = none := by
  unfold lowerLinuxEcall
  have hf : decide (argSrcs.length ≤ maxSysArgs) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp [hf]

/-- Invalid-register fail-closed theorem: any source register `≥ 32` is rejected. -/
theorem lowerLinuxEcall_rejects_invalid_reg {sysNr : Int} {argSrcs : List Reg} {r : Reg}
    (hr : r ∈ argSrcs) (hinv : isValidReg r = false) :
    lowerLinuxEcall sysNr argSrcs = none := by
  unfold lowerLinuxEcall
  have hall : argSrcs.all isValidReg = false := by
    cases hc : argSrcs.all isValidReg with
    | false => rfl
    | true =>
      have := List.all_eq_true.mp hc r hr
      rw [hinv] at this
      cases this
  simp [hall]

/-! ## Section 9: Concrete Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Buggy variant 1: naive sequential `a0 := argSrcs[0]; a1 := argSrcs[1]; ...` lowering. -/
def buggyNaiveSeqMoves (argSrcs : List Reg) : List Move :=
  initTasks argSrcs

/-- Negative Control 1 (CLAUDE_AUDIT G18 exact `#write` reproducer):
    Naive sequential lowering clobbers `a0` on `[a1, a0, a2]`, so `a1` receives old `a1`
    instead of old `a0`. -/
theorem neg_naive_seq_clobbers_g18_swap :
    ¬ (∀ (argSrcs : List Reg) (st : RegState),
        argSrcs.length ≤ maxSysArgs →
        ∀ (i : Nat) (hi : i < argSrcs.length),
          execMoves st (buggyNaiveSeqMoves argSrcs) (argReg i) = st (argSrcs[i])) := by
  intro h
  let argSrcs : List Reg := [regA1, regA0, regA2]
  let st : RegState := fun r => if r == regA0 then 110 else if r == regA1 then 111 else 112
  have h1 := h argSrcs st (by decide) 1 (by decide)
  have hbad : execMoves st (buggyNaiveSeqMoves argSrcs) (argReg 1) = 111 := by decide
  have hexp : st (argSrcs[1]'(by decide)) = 110 := by decide
  omega

/-- Negative Control 2: Naive forward sequential lowering also clobbers overlapping
    non-cyclic chains such as `[s0, a0, a1]`. -/
theorem neg_naive_seq_clobbers_chain :
    ¬ (∀ (argSrcs : List Reg) (st : RegState),
        argSrcs.length ≤ maxSysArgs →
        ∀ (i : Nat) (hi : i < argSrcs.length),
          execMoves st (buggyNaiveSeqMoves argSrcs) (argReg i) = st (argSrcs[i])) := by
  intro h
  let argSrcs : List Reg := [8, regA0, regA1]
  let st : RegState := fun r => (r : Int) * 10
  have h1 := h argSrcs st (by decide) 1 (by decide)
  have hbad : execMoves st (buggyNaiveSeqMoves argSrcs) (argReg 1) = 80 := by decide
  have hexp : st (argSrcs[1]'(by decide)) = 100 := by decide
  omega

/-- Buggy variant 2: using a non-disjoint argument register (`a2`) as the cycle-breaking
    scratch instead of selecting a disjoint `t0..t6` register via `pickScratch`. -/
def buggyNonDisjointScratchMoves (argSrcs : List Reg) : List Move :=
  (scheduleLoop regA2 defaultFuel (initTasks argSrcs)).1

/-- Negative Control 3: Using a scratch register (`a2`) that overlaps `a0..a5` clobbers
    `a2`'s delivered value on `[a1, a0, s0]`. -/
theorem neg_non_disjoint_scratch_clobbers_arg :
    ¬ (∀ (argSrcs : List Reg) (st : RegState),
        argSrcs.length ≤ maxSysArgs →
        ∀ (i : Nat) (hi : i < argSrcs.length),
          execMoves st (buggyNonDisjointScratchMoves argSrcs) (argReg i) = st (argSrcs[i])) := by
  intro h
  let argSrcs : List Reg := [regA1, regA0, 8]
  let st : RegState := fun r =>
    if r == regA0 then 100 else if r == regA1 then 200 else if r == 8 then 300 else 0
  have h2 := h argSrcs st (by decide) 2 (by decide)
  have hbad : execMoves st (buggyNonDisjointScratchMoves argSrcs) (argReg 2) = 100 := by decide
  have hexp : st (argSrcs[2]'(by decide)) = 300 := by decide
  omega

/-- Buggy variant 3: topological-only scheduler without cycle-breaking. -/
def buggyNoCycleBreakLoop : Nat → List Move → List Move × List Move
  | 0, tasks        => ([], tasks)
  | _, []           => ([], [])
  | fuel + 1, tasks =>
    match extractReady tasks tasks with
    | some (m, rest) =>
      let (more, rem) := buggyNoCycleBreakLoop fuel rest
      (m :: more, rem)
    | none => ([], tasks)

/-- Negative Control 4: Without cycle-breaking, the topological scheduler stalls on a
    2-cycle `[a1, a0]` and leaves pending moves unfinished. -/
theorem neg_no_cycle_break_stalls_on_swap :
    ¬ (∀ (argSrcs : List Reg),
        argSrcs.length ≤ maxSysArgs →
        (buggyNoCycleBreakLoop defaultFuel (initTasks argSrcs)).2 = []) := by
  intro h
  have hstall := h [regA1, regA0] (by decide)
  have hne : (buggyNoCycleBreakLoop defaultFuel (initTasks [regA1, regA0])).2 ≠ [] := by decide
  exact hne hstall

/-- Negative Control 5: Fuel `= 6` is insufficient for three disjoint 2-cycles
    `[a1, a0, a3, a2, a5, a4]`, which require 9 moves (3 cycle breaks + 6 arg writes). -/
theorem neg_fuel_six_insufficient_for_three_swaps :
    ¬ (∀ (argSrcs : List Reg),
        argSrcs.length ≤ maxSysArgs →
        (scheduleLoop (pickScratch argSrcs) 6 (initTasks argSrcs)).2 = []) := by
  intro h
  let argSrcs : List Reg := [regA1, regA0, regA3, regA2, regA5, regA4]
  have hdone := h argSrcs (by decide)
  have hne : (scheduleLoop (pickScratch argSrcs) 6 (initTasks argSrcs)).2 ≠ [] := by decide
  exact hne hdone

/-- Buggy variant 4: emitting `li a7, sysNr` BEFORE executing the parallel argument moves. -/
def buggyA7BeforeMoves (sysNr : Int) (argSrcs : List Reg) : List Rv64SyscallInst :=
  [Rv64SyscallInst.liA7 sysNr] ++
  (planSyscallMoves argSrcs).map (fun m => Rv64SyscallInst.mv m.1 m.2) ++
  [Rv64SyscallInst.ecall]

/-- Negative Control 6: Setting `a7 := sysNr` before the parallel moves clobbers `a7`
    when `a7` is passed as a syscall argument source (`argSrcs = [a7]`). -/
theorem neg_a7_before_moves_clobbers_a7_source :
    ¬ (∀ (sysNr : Int) (argSrcs : List Reg) (st : RegState),
        argSrcs.length ≤ maxSysArgs →
        ∀ (i : Nat) (hi : i < argSrcs.length),
          execProg st (buggyA7BeforeMoves sysNr argSrcs) (argReg i) = st (argSrcs[i])) := by
  intro h
  let st : RegState := fun r => if r == regA7 then 999 else 0
  have h0 := h 64 [regA7] st (by decide) 0 (by decide)
  have hbad : execProg st (buggyA7BeforeMoves 64 [regA7]) (argReg 0) = 64 := by decide
  have hexp : st ([regA7][0]'(by decide)) = 999 := by decide
  omega

/-! ## Section 10: Executable `rfl` / `decide` Witnesses -/

/-- Helper reading `[a0..a5, a7]` from a `RegState` for concrete witness checks. -/
def readSyscallRegs (st : RegState) : List Int :=
  [st regA0, st regA1, st regA2, st regA3, st regA4, st regA5, st regA7]

/-- Helper running `lowerLinuxEcall` and projecting selected registers. -/
def evalLowered (sysNr : Int) (argSrcs : List Reg) (st0 : RegState) (probe : List Reg) :
    Option (List Int) :=
  (lowerLinuxEcall sysNr argSrcs).map (fun prog =>
    let st1 := execProg st0 prog
    probe.map st1)

/-- Witness 1: Exact `CLAUDE_AUDIT.md` G18 `#write` (syscall 64) reproducer `[a1, a0, a2]`. -/
theorem witness_g18_write_swap :
    evalLowered 64 [regA1, regA0, regA2]
      (fun r => if r == regA0 then 110 else if r == regA1 then 111 else if r == regA2 then 112 else 0)
      [regA0, regA1, regA2, regA7] = some [111, 110, 112, 64] := by
  rfl

/-- Witness 2: Full 6-register cyclic permutation `[a1, a2, a3, a4, a5, a0]`. -/
theorem witness_six_cycle :
    evalLowered 222 [regA1, regA2, regA3, regA4, regA5, regA0]
      (fun r => (r : Int) * 100)
      [regA0, regA1, regA2, regA3, regA4, regA5, regA7] =
    some [1100, 1200, 1300, 1400, 1500, 1000, 222] := by
  rfl

/-- Witness 3: Three disjoint 2-cycles `[a1, a0, a3, a2, a5, a4]` (worst-case 9 moves). -/
theorem witness_three_disjoint_swaps :
    (planSyscallMoves [regA1, regA0, regA3, regA2, regA5, regA4]).length = 9 ∧
    evalLowered 56 [regA1, regA0, regA3, regA2, regA5, regA4]
      (fun r => (r : Int) + 1000)
      [regA0, regA1, regA2, regA3, regA4, regA5, regA7] =
    some [1011, 1010, 1013, 1012, 1015, 1014, 56] := by
  decide

/-- Witness 4: All `t0..t5` occupied as live sources; `pickScratch` selects `t6 = 31`. -/
theorem witness_all_t0_t5_live_picks_t6 :
    pickScratch [regT0, regT1, regT2, regT3, regT4, regT5] = regT6 := by
  rfl

/-- Witness 5: Swap plus live `t0` (`[a1, a0, t0]`); `pickScratch` picks `t1 = 6` and
    preserves all three live values without clobbering `t0`. -/
theorem witness_swap_with_live_t0 :
    pickScratch [regA1, regA0, regT0] = regT1 ∧
    evalLowered 63 [regA1, regA0, regT0]
      (fun r => if r == regA0 then 100 else if r == regA1 then 200 else if r == regT0 then 300 else 0)
      [regA0, regA1, regA2, regA7] = some [200, 100, 300, 63] := by
  decide

/-- Witness 6: Duplicate fan-out sources combined with a swap (`[a1, a0, a0, a1]`). -/
theorem witness_fanout_with_swap :
    evalLowered 64 [regA1, regA0, regA0, regA1]
      (fun r => if r == regA0 then 42 else if r == regA1 then 99 else 0)
      [regA0, regA1, regA2, regA3, regA7] = some [99, 42, 42, 99, 64] := by
  rfl

/-- Witness 7: `a7` used as an argument source alongside a shift (`[a7, a0]`). -/
theorem witness_a7_as_source :
    evalLowered 93 [regA7, regA0]
      (fun r => if r == regA7 then 777 else if r == regA0 then 888 else 0)
      [regA0, regA1, regA7] = some [777, 888, 93] := by
  rfl

/-- Witness 8: Overlapping reverse chain `[s0, a0, a1, a2, a3, a4]` emits exactly 6 moves
    in topological order (zero cycle-breaks needed). -/
theorem witness_reverse_chain_six_moves :
    (planSyscallMoves [8, regA0, regA1, regA2, regA3, regA4]).length = 6 ∧
    evalLowered 222 [8, regA0, regA1, regA2, regA3, regA4]
      (fun r => (r : Int) * 10)
      [regA0, regA1, regA2, regA3, regA4, regA5, regA7] =
    some [80, 100, 110, 120, 130, 140, 222] := by
  decide

end ZedVerify.RiscvParallelMoveSyscallClobberFreeSound
