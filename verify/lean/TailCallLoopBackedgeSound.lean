/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Self-Tail-Call to Loop Back-Edge Conversion & Sibling Tail-Call `jmp` Lowering
  (Parallel Parameter Reassignment Equivalence, O(1) Stack-Frame Space Preservation,
   and Exact Pre-Jump Perceus RC Cleanup)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/TailCallLoopBackedgeSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_loop_tco.zed (`optimize_loop_tco_fn`, `IR_TAIL_CALL` -> back-edge)
    - zed/selfhost/codegen/tail_lower.zed (`tail_lower`, parallel param reassignment & Perceus cleanup)
    - zed/backend/x64_full/tailcall_opt.zed (`tailcall_opt`, sibling tail-call `jmp` & `@cryptosafe` gate)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `noncomputable`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Values, Perceus RC Heap Accounting & Exact Pre-Jump Cleanup Algebra
      - `Val`, `Heap`, `listCount`, `rcInc`, `rcDec`, `rcDupList`, `rcDropList`, `rcDropListChecked`
      - Exact multiset reference-count accounting (`rcDropList_exact`, `rcDupList_exact`,
        `rcDropList_append`, `rcDropList_eq_of_count_eq`, `rcDropListChecked_ok_iff`)
      - `SafeDrops` (no underflow / no UAF), `AllLive`, `liveObjCount`, `totalRc`
      - `preJumpCleanup` (duplicate shared outgoing args, then drop dead caller-owned locals)
      - `preJumpCleanup_exact`, `preJumpCleanup_preserves_live_args`,
        `preJumpCleanup_totalRc_conservation`, `rcDropList_comm_rcInc_of_safe`,
        `rcDropList_comm_rcDupList_of_safe`, `rcDropListChecked_comm_rcDropList`

    Part 2 — Parallel Parameter Reassignment & Cycle-Safe Sequential Move Lowering
      - `Env`, `parAssign` (simultaneous parameter update), `naiveSeqAssign` (unsound baseline)
      - `MoveOp`, `execMoves`, `compileParMoves` (two-phase snapshot/commit lowering using
        fresh temporaries above `tmpBase`)
      - `parAssign_eq_bindFresh`: parallel reassignment matches fresh callee parameter binding
      - `compileParMoves_sound`: exact equivalence between `compileParMoves` and `parAssign`
        for arbitrary aliasing and cyclic permutations (`(a, b) := (b, a)`, 3-cycles, etc.)
      - `compileParMoves_preserves_outside_params`: untouched locals below `tmpBase` preserved

    Part 3 — Low-ZIR CFG Operational Semantics: Standard Call-Stack vs. Lowered TCO/Back-Edge
      - Expressions (`Expr`), CFG instructions (`Instr`), terminators (`Term`), basic blocks,
        functions (`FnDef`), and programs (`Prog`)
      - Eligibility gate (`fnEligibleForTco`, `siteEligibleForSiblingJmp`,
        `@cryptosafe` fail-closed exclusion, SysV 6-GPR ABI register limit)
      - Compiler pass `lowerTailCallsProg`:
          * Self-tail-call -> `Term.loopBackedge` (parallel reassignment + pre-jump Perceus cleanup)
          * Sibling tail-call -> `Term.siblingJmp` (in-place frame reuse + pre-jump Perceus cleanup)
          * `@cryptosafe` functions preserved verbatim
      - Reference semantics `evalStd` (pushes stack frame on every tail call, defers caller
        Perceus cleanup until callee returns, checks RC underflow, tracks peak `maxDepth`)
      - Lowered semantics `evalTco` (executes `loopBackedge` and `siblingJmp` in-place with
        pre-jump Perceus cleanup and zero stack growth)

    Part 4 — End-to-End Bisimulation, O(1) Stack-Frame Space Bound & Perceus RC Conservation
      - `SourceProg`, `AllTailCallsLowered`, `EligibleProg`
      - `evalStd_depth_indep` (return value & heap are invariant under stack depth offset)
      - `evalStd_comm_rcDropList` (deferred-cleanup commutation over arbitrary call-stack runs)
      - `lowerTailCallsProg_sound`: exact return-value & Perceus-heap equivalence for ALL fuels
      - `tco_stack_depth_O1`: peak stack depth under `evalTco` is constant (`= initDepth`)
      - `lowerTailCallsProg_eliminates_all_tailcalls` & `lowerTailCallsProg_sound_and_O1_stack`
      - `cryptosafe_fn_untouched_by_pass`: `@cryptosafe` functions are never rewritten

    Part 5 — Concrete Executable Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 concrete counterexample theorems proving that violating ANY precondition breaks soundness:
        1. `neg_ctrl_naive_seq_assign_breaks_swap` (`(a, b) := (b, a)` fails sequentially)
        2. `neg_ctrl_naive_seq_assign_breaks_dep_arg` (`(a, b) := (a + 1, a)` clobbers `a`)
        3. `neg_ctrl_missing_pre_jump_cleanup_leaks_rc` (omitting cleanup leaks live object)
        4. `neg_ctrl_premature_drop_live_arg_causes_uaf` (dropping live outgoing arg causes `.rcFault`)
        5. `neg_ctrl_missing_dup_aliased_arg_underflows_rc` (aliased `f(x, x)` without dup faults)
        6. `neg_ctrl_std_call_violates_O1_stack_bound` (standard call stack grows linearly)
        7. `neg_ctrl_cryptosafe_tco_rejected` (`@cryptosafe` function rejected by eligibility gate)
        8. `neg_ctrl_gt6_gpr_args_sibling_jmp_rejected` (`> 6` GPR args rejected for sibling `jmp`)

    Part 6 — Executable Kernel-Checked Positive Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)
      - Self-tail-recursive GCD with swap parameter reassignment (`evalStd = evalTco`, O(1) stack)
      - Mutually-tail-recursive `even`/`odd` with Perceus heap allocations & exact cleanup
      - `#guard_msgs in #print axioms` verifying zero `sorryAx`, zero custom axioms, zero `ofReduceBool`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/TailCallLoopBackedgeSound.lean
-/

namespace ZedVerify.TailCallLoopBackedgeSound

/-! ============================================================================
    Part 1: Values, Perceus RC Heap Accounting & Exact Pre-Jump Cleanup Algebra
    ============================================================================ -/

/-- Perceus heap object identifier. -/
abbrev ObjId := Nat

/-- Local / parameter variable identifier in Low-ZIR. -/
abbrev VarId := Nat

/-- Function identifier in a Low-ZIR program. -/
abbrev FnId := Nat

/-- Basic block identifier within a function CFG. -/
abbrev BlockId := Nat

/-- Maximum SysV AMD64 GPR argument count for register-only sibling tail-call `jmp`. -/
def SYSV_MAX_GPR_ARGS : Nat := 6

/-- Runtime values in Low-ZIR. -/
inductive Val where
  | vInt  : Int → Val
  | vBool : Bool → Val
  | vObj  : ObjId → Val
  | vNull : Val
  deriving DecidableEq, Repr

/-- Extract the heap object ID if `v` is a Perceus-managed heap reference. -/
def Val.objId? : Val → Option ObjId
  | .vObj o => some o
  | _       => none

/-- Perceus reference-counted heap mapping each `ObjId` to its current reference count.
    `h o = 0` denotes a freed / unallocated slot; `h o > 0` denotes a live heap object. -/
abbrev Heap := ObjId → Nat

/-- Empty Perceus heap where all slots have reference count `0`. -/
def emptyHeap : Heap := fun _ => 0

/-- Increment the reference count of object `o` (Perceus `dup`). -/
def rcInc (h : Heap) (o : ObjId) : Heap :=
  fun x => if x == o then h x + 1 else h x

/-- Decrement the reference count of object `o` (Perceus `drop`). -/
def rcDec (h : Heap) (o : ObjId) : Heap :=
  fun x => if x == o then h x - 1 else h x

/-- Count occurrences of `o` in a list of object IDs. -/
def listCount (o : ObjId) : List ObjId → Nat
  | [] => 0
  | x :: xs => (if x == o then 1 else 0) + listCount o xs

theorem listCount_nil (o : ObjId) : listCount o [] = 0 := rfl

theorem listCount_cons_eq (o : ObjId) (xs : List ObjId) :
    listCount o (o :: xs) = listCount o xs + 1 := by
  simp [listCount, Nat.add_comm]

theorem listCount_cons_ne {o x : ObjId} (hne : x ≠ o) (xs : List ObjId) :
    listCount o (x :: xs) = listCount o xs := by
  have hbeq : (x == o) = false := beq_false_of_ne hne
  simp [listCount, hbeq]

theorem listCount_append (o : ObjId) (xs ys : List ObjId) :
    listCount o (xs ++ ys) = listCount o xs + listCount o ys := by
  induction xs with
  | nil => simp [listCount]
  | cons x xs ih =>
    simp [listCount, ih, Nat.add_assoc]

theorem listCount_pos_iff_mem (o : ObjId) (xs : List ObjId) :
    listCount o xs > 0 ↔ o ∈ xs := by
  induction xs with
  | nil => simp [listCount]
  | cons x xs ih =>
    by_cases h : x = o
    · subst h
      simp [listCount_cons_eq]
    · simp [listCount_cons_ne h, ih, Ne.symm h]

/-- Duplicate a list of Perceus heap object references sequentially. -/
def rcDupList (h : Heap) : List ObjId → Heap
  | [] => h
  | o :: os => rcDupList (rcInc h o) os

/-- Drop a list of Perceus heap object references sequentially (saturating). -/
def rcDropList (h : Heap) : List ObjId → Heap
  | [] => h
  | o :: os => rcDropList (rcDec h o) os

/-- Checked Perceus drop of a list of object references: returns `Except.error o` on
    use-after-free / RC-underflow (`h o = 0`), or `Except.ok h'` when all drops are safe. -/
def rcDropListChecked (h : Heap) : List ObjId → Except ObjId Heap
  | [] => .ok h
  | o :: os =>
    if h o == 0 then .error o
    else rcDropListChecked (rcDec h o) os

theorem rcInc_apply (h : Heap) (o x : ObjId) :
    rcInc h o x = if x == o then h x + 1 else h x := rfl

theorem rcDec_apply (h : Heap) (o x : ObjId) :
    rcDec h o x = if x == o then h x - 1 else h x := rfl

theorem rcInc_comm (h : Heap) (a b : ObjId) :
    rcInc (rcInc h a) b = rcInc (rcInc h b) a := by
  funext x
  by_cases hxa : x = a <;> by_cases hxb : x = b
  · subst hxa; subst hxb; simp [rcInc]
  · subst hxa; have h1 : (x == b) = false := beq_false_of_ne hxb; simp [rcInc, h1]
  · subst hxb; have h1 : (x == a) = false := beq_false_of_ne hxa; simp [rcInc, h1]
  · have h1 : (x == a) = false := beq_false_of_ne hxa
    have h2 : (x == b) = false := beq_false_of_ne hxb
    simp [rcInc, h1, h2]

theorem rcDec_comm (h : Heap) (a b : ObjId) :
    rcDec (rcDec h a) b = rcDec (rcDec h b) a := by
  funext x
  by_cases hxa : x = a <;> by_cases hxb : x = b
  · subst hxa; subst hxb; simp [rcDec]
  · subst hxa; have h1 : (x == b) = false := beq_false_of_ne hxb; simp [rcDec, h1]
  · subst hxb; have h1 : (x == a) = false := beq_false_of_ne hxa; simp [rcDec, h1]
  · have h1 : (x == a) = false := beq_false_of_ne hxa
    have h2 : (x == b) = false := beq_false_of_ne hxb
    simp [rcDec, h1, h2]

theorem rcDupList_append (h : Heap) (xs ys : List ObjId) :
    rcDupList h (xs ++ ys) = rcDupList (rcDupList h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => exact ih (rcInc h x)

theorem rcDropList_append (h : Heap) (xs ys : List ObjId) :
    rcDropList h (xs ++ ys) = rcDropList (rcDropList h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => exact ih (rcDec h x)

/-- Exact closed form for `rcDupList`: adds `listCount o os` to `h o`. -/
theorem rcDupList_exact (h : Heap) (os : List ObjId) (o : ObjId) :
    rcDupList h os o = h o + listCount o os := by
  induction os generalizing h with
  | nil => simp [rcDupList, listCount]
  | cons x xs ih =>
    rw [rcDupList, ih]
    by_cases hox : o = x
    · subst hox
      simp [rcInc, listCount]
      omega
    · have h1 : (o == x) = false := beq_false_of_ne hox
      have h2 : (x == o) = false := beq_false_of_ne (Ne.symm hox)
      simp [rcInc, listCount, h1, h2]

/-- Exact closed form for `rcDropList`: subtracts `listCount o os` from `h o`. -/
theorem rcDropList_exact (h : Heap) (os : List ObjId) (o : ObjId) :
    rcDropList h os o = h o - listCount o os := by
  induction os generalizing h with
  | nil => simp [rcDropList, listCount]
  | cons x xs ih =>
    rw [rcDropList, ih]
    by_cases hox : o = x
    · subst hox
      simp [rcDec, listCount]
      omega
    · have h1 : (o == x) = false := beq_false_of_ne hox
      have h2 : (x == o) = false := beq_false_of_ne (Ne.symm hox)
      simp [rcDec, listCount, h1, h2]

/-- Dropping a list is invariant under reordering (any two lists with the same multiplicities
    produce identical Perceus heaps). -/
theorem rcDropList_eq_of_count_eq (h : Heap) (xs ys : List ObjId)
    (hcnt : ∀ o, listCount o xs = listCount o ys) :
    rcDropList h xs = rcDropList h ys := by
  funext o
  rw [rcDropList_exact, rcDropList_exact, hcnt o]

/-- Duplicating a list is invariant under reordering. -/
theorem rcDupList_eq_of_count_eq (h : Heap) (xs ys : List ObjId)
    (hcnt : ∀ o, listCount o xs = listCount o ys) :
    rcDupList h xs = rcDupList h ys := by
  funext o
  rw [rcDupList_exact, rcDupList_exact, hcnt o]

/-- A drop list is safe (no underflow / no double-free) on heap `h` when every object
    is dropped at most as many times as its current reference count. -/
def SafeDrops (h : Heap) (drops : List ObjId) : Prop :=
  ∀ o, listCount o drops ≤ h o

theorem safeDrops_rcInc (h : Heap) (drops : List ObjId) (a : ObjId)
    (hsafe : SafeDrops h drops) :
    SafeDrops (rcInc h a) drops := by
  intro o
  have hle := hsafe o
  by_cases hoa : o = a
  · subst hoa; simp [rcInc]; omega
  · have hbeq : (o == a) = false := beq_false_of_ne hoa
    simp [rcInc, hbeq]; exact hle

theorem safeDrops_rcDupList (h : Heap) (drops dups : List ObjId)
    (hsafe : SafeDrops h drops) :
    SafeDrops (rcDupList h dups) drops := by
  intro o
  rw [rcDupList_exact]
  have hle := hsafe o
  omega

/-- Exact characterization of `rcDropListChecked`: it returns `.ok h'` if and only if
    `SafeDrops h os` holds and `h' = rcDropList h os`. -/
theorem rcDropListChecked_ok_iff (h : Heap) (os : List ObjId) (h' : Heap) :
    rcDropListChecked h os = .ok h' ↔ SafeDrops h os ∧ h' = rcDropList h os := by
  induction os generalizing h with
  | nil =>
    constructor
    · intro hok
      simp only [rcDropListChecked, Except.ok.injEq] at hok
      exact ⟨fun o => by simp [listCount], hok.symm⟩
    · rintro ⟨_, rfl⟩
      rfl
  | cons x xs ih =>
    constructor
    · intro hok
      unfold rcDropListChecked at hok
      by_cases hx0 : h x = 0
      · simp [hx0] at hok
      · have hbeq : (h x == 0) = false := beq_false_of_ne hx0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hok
        obtain ⟨hsafe', heq⟩ := (ih (rcDec h x)).mp hok
        refine ⟨?_, heq⟩
        intro o
        have hle := hsafe' o
        by_cases hox : o = x
        · subst hox
          rw [listCount_cons_eq]
          simp [rcDec] at hle
          omega
        · rw [listCount_cons_ne (Ne.symm hox)]
          have hne : (o == x) = false := beq_false_of_ne hox
          simp [rcDec, hne] at hle
          exact hle
    · rintro ⟨hsafe, rfl⟩
      unfold rcDropListChecked
      have hxpos : h x > 0 := by
        have hle := hsafe x
        rw [listCount_cons_eq] at hle
        omega
      have hbeq : (h x == 0) = false := beq_false_of_ne (Nat.ne_of_gt hxpos)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      apply (ih (rcDec h x)).mpr
      refine ⟨?_, rfl⟩
      intro o
      have hle := hsafe o
      by_cases hox : o = x
      · subst hox
        rw [listCount_cons_eq] at hle
        simp [rcDec]
        omega
      · rw [listCount_cons_ne (Ne.symm hox)] at hle
        have hne : (o == x) = false := beq_false_of_ne hox
        simp [rcDec, hne]
        exact hle

/-- A list of object IDs is strictly live on heap `h` when every element has `h o > 0`. -/
def AllLive (h : Heap) (os : List ObjId) : Prop :=
  ∀ o ∈ os, h o > 0

/-- Exact pre-jump Perceus cleanup: first duplicate any aliased outgoing arguments (`dups`),
    then drop all dead caller-owned local references (`drops`). -/
def preJumpCleanup (h : Heap) (dups drops : List ObjId) : Heap :=
  rcDropList (rcDupList h dups) drops

/-- Exact closed form for `preJumpCleanup`. -/
theorem preJumpCleanup_exact (h : Heap) (dups drops : List ObjId) (o : ObjId) :
    preJumpCleanup h dups drops o = h o + listCount o dups - listCount o drops := by
  unfold preJumpCleanup
  rw [rcDropList_exact, rcDupList_exact]

/-- If every live outgoing argument has strictly more references (including `dups`)
    than `drops`, then `preJumpCleanup` keeps all outgoing arguments strictly live
    (`h' o > 0`, preventing use-after-free). -/
theorem preJumpCleanup_preserves_live_args (h : Heap) (dups drops liveArgs : List ObjId)
    (hlive : ∀ o ∈ liveArgs, listCount o drops < h o + listCount o dups) :
    AllLive (preJumpCleanup h dups drops) liveArgs := by
  intro o ho
  rw [preJumpCleanup_exact]
  have hlt := hlive o ho
  omega

/-- Safe drops commute with increments (`rcInc`): dropping before vs. after an increment
    yields the identical heap whenever `SafeDrops h drops` holds. -/
theorem rcDropList_comm_rcInc_of_safe (h : Heap) (drops : List ObjId) (a : ObjId)
    (hsafe : SafeDrops h drops) :
    rcInc (rcDropList h drops) a = rcDropList (rcInc h a) drops := by
  funext x
  rw [rcInc_apply, rcDropList_exact, rcDropList_exact, rcInc_apply]
  have hle := hsafe x
  by_cases hxa : x = a
  · subst hxa
    simp
    omega
  · have hbeq : (x == a) = false := beq_false_of_ne hxa
    simp [hbeq]

/-- Safe drops commute with arbitrary `rcDupList` operations. -/
theorem rcDropList_comm_rcDupList_of_safe (h : Heap) (drops dups : List ObjId)
    (hsafe : SafeDrops h drops) :
    rcDupList (rcDropList h drops) dups = rcDropList (rcDupList h dups) drops := by
  funext x
  rw [rcDupList_exact, rcDropList_exact, rcDropList_exact, rcDupList_exact]
  have hle := hsafe x
  omega

/-- Drops commute unconditionally with single `rcDec` steps. -/
theorem rcDropList_comm_rcDec (h : Heap) (drops : List ObjId) (a : ObjId) :
    rcDec (rcDropList h drops) a = rcDropList (rcDec h a) drops := by
  funext x
  rw [rcDec_apply, rcDropList_exact, rcDropList_exact, rcDec_apply]
  by_cases hxa : x = a
  · subst hxa
    simp
    omega
  · have hbeq : (x == a) = false := beq_false_of_ne hxa
    simp [hbeq]

/-- Checked drop commutation: if `rcDropListChecked` succeeds on the pre-dropped heap
    `rcDropList h drops`, then it also succeeds on `h`, commutes with `drops`, and
    preserves `SafeDrops _ drops`. -/
theorem rcDropListChecked_comm_rcDropList (h : Heap) (drops os : List ObjId) (h' : Heap)
    (hsafe : SafeDrops h drops)
    (hok : rcDropListChecked (rcDropList h drops) os = .ok h') :
    ∃ h2, rcDropListChecked h os = .ok h2 ∧ h' = rcDropList h2 drops ∧ SafeDrops h2 drops := by
  obtain ⟨hsafeOs, rfl⟩ := (rcDropListChecked_ok_iff (rcDropList h drops) os h').mp hok
  have hsafeH : SafeDrops h os := by
    intro o
    have h1 := hsafeOs o
    rw [rcDropList_exact] at h1
    omega
  refine ⟨rcDropList h os, (rcDropListChecked_ok_iff h os (rcDropList h os)).mpr ⟨hsafeH, rfl⟩, ?_, ?_⟩
  · funext o
    rw [rcDropList_exact, rcDropList_exact, rcDropList_exact, rcDropList_exact]
    omega
  · intro o
    have h1 := hsafeOs o
    have h2 := hsafe o
    rw [rcDropList_exact] at h1 ⊢
    omega

/-- Total reference count across all object IDs in `[0, bound)`. -/
def totalRc (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => totalRc h n + h n

/-- Number of live objects (`h o > 0`) with ID in `[0, bound)`. -/
def liveObjCount (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => liveObjCount h n + (if h n > 0 then 1 else 0)

theorem totalRc_congr (h1 h2 : Heap) (bound : Nat)
    (heq : ∀ x < bound, h1 x = h2 x) :
    totalRc h1 bound = totalRc h2 bound := by
  induction bound with
  | zero => rfl
  | succ n ih =>
    unfold totalRc
    rw [ih (fun x hx => heq x (Nat.lt_succ_of_lt hx)), heq n (Nat.lt_succ_self n)]

theorem liveObjCount_congr (h1 h2 : Heap) (bound : Nat)
    (heq : ∀ x < bound, h1 x = h2 x) :
    liveObjCount h1 bound = liveObjCount h2 bound := by
  induction bound with
  | zero => rfl
  | succ n ih =>
    unfold liveObjCount
    rw [ih (fun x hx => heq x (Nat.lt_succ_of_lt hx)), heq n (Nat.lt_succ_self n)]

theorem totalRc_rcInc (h : Heap) (o bound : Nat) (hbound : o < bound) :
    totalRc (rcInc h o) bound = totalRc h bound + 1 := by
  induction bound with
  | zero => omega
  | succ n ih =>
    unfold totalRc
    by_cases hEq : o = n
    · subst hEq
      have hRest : totalRc (rcInc h o) o = totalRc h o :=
        totalRc_congr (rcInc h o) h o (fun x hx => by
          have hne : (x == o) = false := beq_false_of_ne (Nat.ne_of_lt hx)
          simp [rcInc, hne])
      rw [hRest]
      simp [rcInc]
      omega
    · have hlt : o < n := by omega
      have hne : (n == o) = false := beq_false_of_ne (Ne.symm hEq)
      rw [ih hlt]
      simp [rcInc, hne]
      omega

theorem totalRc_rcDec (h : Heap) (o bound : Nat) (hbound : o < bound) (hlive : h o > 0) :
    totalRc (rcDec h o) bound + 1 = totalRc h bound := by
  induction bound with
  | zero => omega
  | succ n ih =>
    unfold totalRc
    by_cases hEq : o = n
    · subst hEq
      have hRest : totalRc (rcDec h o) o = totalRc h o :=
        totalRc_congr (rcDec h o) h o (fun x hx => by
          have hne : (x == o) = false := beq_false_of_ne (Nat.ne_of_lt hx)
          simp [rcDec, hne])
      rw [hRest]
      simp [rcDec]
      omega
    · have hlt : o < n := by omega
      have hne : (n == o) = false := beq_false_of_ne (Ne.symm hEq)
      have hih := ih hlt
      simp [rcDec, hne]
      omega

theorem totalRc_rcDupList (h : Heap) (os : List ObjId) (bound : Nat)
    (hbound : ∀ o ∈ os, o < bound) :
    totalRc (rcDupList h os) bound = totalRc h bound + os.length := by
  induction os generalizing h with
  | nil => simp [rcDupList]
  | cons x xs ih =>
    simp only [rcDupList, List.length_cons]
    have hx : x < bound := hbound x (List.mem_cons_self)
    have hxs : ∀ o ∈ xs, o < bound := fun o ho => hbound o (List.mem_cons_of_mem x ho)
    rw [ih (rcInc h x) hxs, totalRc_rcInc h x bound hx]
    omega

theorem totalRc_rcDropList (h : Heap) (os : List ObjId) (bound : Nat)
    (hbound : ∀ o ∈ os, o < bound) (hsafe : SafeDrops h os) :
    totalRc (rcDropList h os) bound + os.length = totalRc h bound := by
  induction os generalizing h with
  | nil => simp [rcDropList]
  | cons x xs ih =>
    simp only [rcDropList, List.length_cons]
    have hx : x < bound := hbound x (List.mem_cons_self)
    have hxs : ∀ o ∈ xs, o < bound := fun o ho => hbound o (List.mem_cons_of_mem x ho)
    have hlive : h x > 0 := by
      have hle := hsafe x
      rw [listCount_cons_eq] at hle
      omega
    have hsafe' : SafeDrops (rcDec h x) xs := by
      intro o
      have hle := hsafe o
      by_cases hox : o = x
      · subst hox
        rw [listCount_cons_eq] at hle
        simp [rcDec]
        omega
      · rw [listCount_cons_ne (Ne.symm hox)] at hle
        have hbeq : (o == x) = false := beq_false_of_ne hox
        simp [rcDec, hbeq]
        exact hle
    have h1 := ih (rcDec h x) hxs hsafe'
    have h2 := totalRc_rcDec h x bound hx hlive
    omega

/-- Conservation of total Perceus reference count across `preJumpCleanup`:
    `totalRc (preJumpCleanup h dups drops) bound + drops.length = totalRc h bound + dups.length`. -/
theorem preJumpCleanup_totalRc_conservation (h : Heap) (dups drops : List ObjId) (bound : Nat)
    (hdups : ∀ o ∈ dups, o < bound)
    (hdrops : ∀ o ∈ drops, o < bound)
    (hsafe : SafeDrops (rcDupList h dups) drops) :
    totalRc (preJumpCleanup h dups drops) bound + drops.length =
      totalRc h bound + dups.length := by
  unfold preJumpCleanup
  have h1 := totalRc_rcDropList (rcDupList h dups) drops bound hdrops hsafe
  have h2 := totalRc_rcDupList h dups bound hdups
  omega

/-! ============================================================================
    Part 2: Parallel Parameter Reassignment & Cycle-Safe Sequential Move Lowering
    ============================================================================ -/

/-- Variable environment mapping local/parameter `VarId`s to runtime values. -/
abbrev Env := VarId → Val

/-- Empty environment mapping every variable to `Val.vNull`. -/
def emptyEnv : Env := fun _ => .vNull

/-- Single-variable update in an environment. -/
def envSet (env : Env) (x : VarId) (v : Val) : Env :=
  fun y => if y == x then v else env y

theorem envSet_eq (env : Env) (x : VarId) (v : Val) :
    envSet env x v x = v := by
  simp [envSet]

theorem envSet_ne (env : Env) {x y : VarId} (hne : y ≠ x) (v : Val) :
    envSet env x v y = env y := by
  have hbeq : (y == x) = false := beq_false_of_ne hne
  simp [envSet, hbeq]

/-- Extract the list of heap object IDs currently held in variables `vs`. -/
def envObjs (env : Env) : List VarId → List ObjId
  | [] => []
  | v :: vs =>
    match (env v).objId? with
    | some o => o :: envObjs env vs
    | none   => envObjs env vs

/-- Bind a list of parameters to a list of already-evaluated values in an environment. -/
def bindParams (env : Env) : List VarId → List Val → Env
  | [], _ => env
  | _, [] => env
  | p :: ps, v :: vs => bindParams (envSet env p v) ps vs

/-- Parallel parameter reassignment: evaluates all argument expressions simultaneously in
    the caller environment `env` (passing the pre-evaluated value list `vals`) and installs
    them into `params`. Equivalent to `bindParams env params vals` when `params` is duplicate-free. -/
def parAssign (env : Env) (params : List VarId) (vals : List Val) : Env :=
  bindParams env params vals

/-- Naive sequential assignment of `(dst, src)` variable pairs directly in-place:
    UNSOUND when `params` and `srcs` overlap or form cycles (proven in Part 5). -/
def naiveSeqAssign (env : Env) : List (VarId × VarId) → Env
  | [] => env
  | (dst, src) :: rest => naiveSeqAssign (envSet env dst (env src)) rest

/-- Atomic register-to-register move instruction emitted by parallel-move lowering. -/
structure MoveOp where
  dst : VarId
  src : VarId
  deriving DecidableEq, Repr

/-- Execute a sequence of register moves sequentially on `env`. -/
def execMoves (env : Env) : List MoveOp → Env
  | [] => env
  | m :: ms => execMoves (envSet env m.dst (env m.src)) ms

theorem execMoves_append (env : Env) (ms1 ms2 : List MoveOp) :
    execMoves env (ms1 ++ ms2) = execMoves (execMoves env ms1) ms2 := by
  induction ms1 generalizing env with
  | nil => rfl
  | cons m ms ih => exact ih (envSet env m.dst (env m.src))

/-- Phase A of two-phase parallel-move lowering: snapshot `srcs[i]` into `tmpBase + i`. -/
def snapshotMoves (tmpBase : VarId) : List VarId → List MoveOp
  | [] => []
  | s :: ss => { dst := tmpBase, src := s } :: snapshotMoves (tmpBase + 1) ss

/-- Phase B of two-phase parallel-move lowering: commit `tmpBase + i` into `params[i]`. -/
def commitMoves (tmpBase : VarId) : List VarId → List MoveOp
  | [] => []
  | p :: ps => { dst := p, src := tmpBase } :: commitMoves (tmpBase + 1) ps

/-- Complete cycle-safe two-phase parallel-move lowering for `params := srcs`
    using fresh temporary slots `[tmpBase, tmpBase + params.length)`. -/
def compileParMoves (tmpBase : VarId) (params srcs : List VarId) : List MoveOp :=
  snapshotMoves tmpBase srcs ++ commitMoves tmpBase params

theorem bindParams_preserves_not_mem (env : Env) (params : List VarId) (vals : List Val)
    (x : VarId) (hnot : x ∉ params) :
    bindParams env params vals x = env x := by
  induction params generalizing env vals with
  | nil => rfl
  | cons p ps ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      have hne : x ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot' : x ∉ ps := fun h => hnot (List.mem_cons_of_mem p h)
      rw [bindParams, ih (envSet env p v) vs hnot', envSet_ne env hne v]

theorem bindParams_lookup_nodup (env : Env) (params : List VarId) (vals : List Val)
    (hlen : params.length = vals.length) (hnodup : params.Nodup)
    (i : Nat) (hi : i < params.length) :
    bindParams env params vals (params[i]'hi) = vals[i]'(hlen ▸ hi) := by
  induction params generalizing env vals i with
  | nil => cases hi
  | cons p ps ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnodup
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, bindParams]
        rw [bindParams_preserves_not_mem (envSet env p v) ps vs p hnodup.1, envSet_eq]
      | succ j =>
        simp only [List.getElem_cons_succ, bindParams]
        have hj : j < ps.length := Nat.lt_of_succ_lt_succ hi
        exact ih (envSet env p v) vs hlen hnodup.2 j hj

/-- Parallel reassignment agrees with fresh callee-frame binding (`bindParams emptyEnv`)
    on every parameter `p ∈ params`. -/
theorem parAssign_eq_bindFresh (env : Env) (params : List VarId) (vals : List Val)
    (hlen : params.length = vals.length) (hnodup : params.Nodup)
    (i : Nat) (hi : i < params.length) :
    parAssign env params vals (params[i]'hi) =
      bindParams emptyEnv params vals (params[i]'hi) := by
  unfold parAssign
  rw [bindParams_lookup_nodup env params vals hlen hnodup i hi]
  rw [bindParams_lookup_nodup emptyEnv params vals hlen hnodup i hi]

theorem execMoves_snapshot_preserves_lt (env : Env) (tmpBase : VarId) (srcs : List VarId)
    (x : VarId) (hlt : x < tmpBase) :
    execMoves env (snapshotMoves tmpBase srcs) x = env x := by
  induction srcs generalizing env tmpBase with
  | nil => rfl
  | cons s ss ih =>
    simp only [snapshotMoves, execMoves]
    rw [ih (envSet env tmpBase (env s)) (tmpBase + 1) (Nat.lt_succ_of_lt hlt)]
    exact envSet_ne env (Nat.ne_of_lt hlt) (env s)

theorem execMoves_snapshot_captures (env : Env) (tmpBase : VarId) (srcs : List VarId)
    (hsrcs : ∀ s ∈ srcs, s < tmpBase) (i : Nat) (hi : i < srcs.length) :
    execMoves env (snapshotMoves tmpBase srcs) (tmpBase + i) = env (srcs[i]'hi) := by
  induction srcs generalizing env tmpBase i with
  | nil => cases hi
  | cons s ss ih =>
    cases i with
    | zero =>
      simp only [snapshotMoves, execMoves, Nat.add_zero, List.getElem_cons_zero]
      rw [execMoves_snapshot_preserves_lt (envSet env tmpBase (env s)) (tmpBase + 1) ss tmpBase (Nat.lt_succ_self tmpBase)]
      exact envSet_eq env tmpBase (env s)
    | succ j =>
      simp only [snapshotMoves, execMoves, List.getElem_cons_succ]
      have hj : j < ss.length := Nat.lt_of_succ_lt_succ hi
      have hss : ∀ y ∈ ss, y < tmpBase + 1 := fun y hy =>
        Nat.lt_succ_of_lt (hsrcs y (List.mem_cons_of_mem s hy))
      have hidx : tmpBase + (j + 1) = (tmpBase + 1) + j := Nat.add_right_comm tmpBase j 1
      rw [hidx, ih (envSet env tmpBase (env s)) (tmpBase + 1) hss j hj]
      have hne : ss[j]'hj ≠ tmpBase :=
        Nat.ne_of_lt (hsrcs (ss[j]'hj) (List.mem_cons_of_mem s (List.getElem_mem hj)))
      exact envSet_ne env hne (env s)

theorem execMoves_commit_preserves_not_mem (env : Env) (tmpBase : VarId) (params : List VarId)
    (x : VarId) (hnot : x ∉ params) :
    execMoves env (commitMoves tmpBase params) x = env x := by
  induction params generalizing env tmpBase with
  | nil => rfl
  | cons p ps ih =>
    simp only [commitMoves, execMoves]
    have hne : x ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : x ∉ ps := fun h => hnot (List.mem_cons_of_mem p h)
    rw [ih (envSet env p (env tmpBase)) (tmpBase + 1) hnot', envSet_ne env hne (env tmpBase)]

theorem execMoves_commit_writes (env : Env) (tmpBase : VarId) (params : List VarId)
    (hparams : ∀ p ∈ params, p < tmpBase) (hnodup : params.Nodup)
    (i : Nat) (hi : i < params.length) :
    execMoves env (commitMoves tmpBase params) (params[i]'hi) = env (tmpBase + i) := by
  induction params generalizing env tmpBase i with
  | nil => cases hi
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    cases i with
    | zero =>
      simp only [commitMoves, execMoves, List.getElem_cons_zero, Nat.add_zero]
      rw [execMoves_commit_preserves_not_mem (envSet env p (env tmpBase)) (tmpBase + 1) ps p hnodup.1]
      exact envSet_eq env p (env tmpBase)
    | succ j =>
      simp only [commitMoves, execMoves, List.getElem_cons_succ]
      have hj : j < ps.length := Nat.lt_of_succ_lt_succ hi
      have hps : ∀ y ∈ ps, y < tmpBase + 1 := fun y hy =>
        Nat.lt_succ_of_lt (hparams y (List.mem_cons_of_mem p hy))
      have hidx : tmpBase + (j + 1) = (tmpBase + 1) + j := Nat.add_right_comm tmpBase j 1
      rw [hidx, ih (envSet env p (env tmpBase)) (tmpBase + 1) hps hnodup.2 j hj]
      have hp_lt : p < tmpBase := hparams p List.mem_cons_self
      have hgt : p < (tmpBase + 1) + j :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hp_lt) (Nat.le_add_right (tmpBase + 1) j)
      exact envSet_ne env (Nat.ne_of_gt hgt) (env tmpBase)

/-- Main Parallel-Move Lowering Soundness Theorem:
    For any duplicate-free parameter list `params` and arbitrary (possibly aliasing or cyclic)
    source list `srcs` of equal length, with `tmpBase` strictly above all `params` and `srcs`,
    executing `compileParMoves tmpBase params srcs` produces an environment agreeing with
    simultaneous `parAssign env params (srcs.map env)` on EVERY variable `x < tmpBase`. -/
theorem compileParMoves_sound (env : Env) (tmpBase : VarId) (params srcs : List VarId)
    (hlen : params.length = srcs.length)
    (hnodup : params.Nodup)
    (hparams : ∀ p ∈ params, p < tmpBase)
    (hsrcs : ∀ s ∈ srcs, s < tmpBase) :
    ∀ x < tmpBase,
      execMoves env (compileParMoves tmpBase params srcs) x =
        parAssign env params (srcs.map env) x := by
  intro x hx
  unfold compileParMoves parAssign
  rw [execMoves_append]
  by_cases hmem : x ∈ params
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hlen' : params.length = (srcs.map env).length := by simp [hlen]
    rw [bindParams_lookup_nodup env params (srcs.map env) hlen' hnodup i hi]
    rw [execMoves_commit_writes (execMoves env (snapshotMoves tmpBase srcs)) tmpBase params hparams hnodup i hi]
    have his : i < srcs.length := hlen ▸ hi
    rw [execMoves_snapshot_captures env tmpBase srcs hsrcs i his]
    simp
  · rw [execMoves_commit_preserves_not_mem _ tmpBase params x hmem]
    rw [execMoves_snapshot_preserves_lt env tmpBase srcs x hx]
    rw [bindParams_preserves_not_mem env params (srcs.map env) x hmem]

/-- Corollary: `compileParMoves` preserves every non-parameter local variable `< tmpBase`. -/
theorem compileParMoves_preserves_outside_params (env : Env) (tmpBase : VarId)
    (params srcs : List VarId) (x : VarId) (hx : x < tmpBase) (hnot : x ∉ params) :
    execMoves env (compileParMoves tmpBase params srcs) x = env x := by
  unfold compileParMoves
  rw [execMoves_append]
  rw [execMoves_commit_preserves_not_mem _ tmpBase params x hnot]
  exact execMoves_snapshot_preserves_lt env tmpBase srcs x hx

/-! ============================================================================
    Part 3: Low-ZIR CFG Operational Semantics & Tail-Call Lowering Compiler Pass
    ============================================================================ -/

/-- Pure side-effect-free expressions in Low-ZIR. -/
inductive Expr where
  | eInt  : Int → Expr
  | eBool : Bool → Expr
  | eNull : Expr
  | eVar  : VarId → Expr
  | eAdd  : Expr → Expr → Expr
  | eSub  : Expr → Expr → Expr
  | eMod  : Expr → Expr → Expr
  | eEq   : Expr → Expr → Expr
  | eLt   : Expr → Expr → Expr
  deriving DecidableEq, Repr

/-- Pure expression evaluator (independent of Perceus heap and stack depth). -/
def evalExpr (env : Env) : Expr → Val
  | .eInt n => .vInt n
  | .eBool b => .vBool b
  | .eNull => .vNull
  | .eVar x => env x
  | .eAdd e1 e2 =>
    match evalExpr env e1, evalExpr env e2 with
    | .vInt a, .vInt b => .vInt (a + b)
    | _, _ => .vNull
  | .eSub e1 e2 =>
    match evalExpr env e1, evalExpr env e2 with
    | .vInt a, .vInt b => .vInt (a - b)
    | _, _ => .vNull
  | .eMod e1 e2 =>
    match evalExpr env e1, evalExpr env e2 with
    | .vInt a, .vInt b => if b == 0 then .vNull else .vInt (a % b)
    | _, _ => .vNull
  | .eEq e1 e2 =>
    .vBool (evalExpr env e1 == evalExpr env e2)
  | .eLt e1 e2 =>
    match evalExpr env e1, evalExpr env e2 with
    | .vInt a, .vInt b => .vBool (a < b)
    | _, _ => .vBool false

/-- Straight-line Low-ZIR CFG instructions with explicit Perceus RC operations. -/
inductive Instr where
  | assign (dst : VarId) (e : Expr)
  | alloc  (dst : VarId) (obj : ObjId)
  | dup    (v : VarId)
  | drop   (v : VarId)
  deriving DecidableEq, Repr

/-- Low-ZIR CFG block terminators covering returns, branches, unlowered tail calls,
    self-tail-call loop back-edges, and sibling tail-call `jmp`s. -/
inductive Term where
  | ret          (e : Expr) (cleanup : List VarId)
  | jump         (target : BlockId)
  | branch       (cond : Expr) (tBlk fBlk : BlockId)
  | tailCall     (callee : FnId) (args : List Expr) (dups : List VarId) (cleanup : List VarId)
  | loopBackedge (params : List VarId) (args : List Expr) (dups : List VarId) (cleanup : List VarId) (hdr : BlockId)
  | siblingJmp   (callee : FnId) (args : List Expr) (dups : List VarId) (cleanup : List VarId)
  deriving DecidableEq, Repr

/-- Basic block in a Low-ZIR function CFG. -/
structure Block where
  id     : BlockId
  instrs : List Instr
  term   : Term
  deriving DecidableEq, Repr

/-- Low-ZIR function definition. -/
structure FnDef where
  id           : FnId
  params       : List VarId
  entry        : BlockId
  isCryptoSafe : Bool
  blocks       : List Block
  deriving DecidableEq, Repr

/-- A Low-ZIR program is a list of function definitions. -/
abbrev Prog := List FnDef

/-- Look up a function by `FnId` in a program. -/
def lookupFn (prog : Prog) (fid : FnId) : Option FnDef :=
  prog.find? (fun f => f.id == fid)

/-- Look up a basic block by `BlockId` in a function. -/
def lookupBlock (fn : FnDef) (bid : BlockId) : Option Block :=
  fn.blocks.find? (fun b => b.id == bid)

/-- Eligibility gate for TCO on a function (fail-closed on `@cryptosafe`). -/
def fnEligibleForTco (fn : FnDef) : Bool :=
  !fn.isCryptoSafe

/-- Eligibility gate for sibling tail-call `jmp` lowering (both caller and callee must be
    non-`@cryptosafe`, register-only ABI arg count `≤ SYSV_MAX_GPR_ARGS`, and exact arity match). -/
def siteEligibleForSiblingJmp (caller callee : FnDef) (argCount : Nat) : Bool :=
  !caller.isCryptoSafe &&
  !callee.isCryptoSafe &&
  argCount ≤ SYSV_MAX_GPR_ARGS &&
  argCount == callee.params.length

/-- Lower a single terminator inside function `fn` of program `prog`:
    - Self-tail-call (`callee == fn.id`, exact arity) -> `Term.loopBackedge`
    - Sibling tail-call (`callee != fn.id`, passing `siteEligibleForSiblingJmp`) -> `Term.siblingJmp`
    - All other terminators (and all `@cryptosafe` sites) remain unchanged. -/
def lowerTerm (prog : Prog) (fn : FnDef) (t : Term) : Term :=
  if !fnEligibleForTco fn then t
  else
    match t with
    | .tailCall callee args dups cleanup =>
      if callee == fn.id then
        if args.length == fn.params.length then
          .loopBackedge fn.params args dups cleanup fn.entry
        else
          t
      else
        match lookupFn prog callee with
        | some calleeFn =>
          if siteEligibleForSiblingJmp fn calleeFn args.length then
            .siblingJmp callee args dups cleanup
          else
            t
        | none => t
    | other => other

/-- Lower all blocks in function `fn`. -/
def lowerFn (prog : Prog) (fn : FnDef) : FnDef :=
  if !fnEligibleForTco fn then fn
  else
    { fn with blocks := fn.blocks.map (fun b => { b with term := lowerTerm prog fn b.term }) }

/-- Full compiler pass: lowers eligible self-tail-calls to loop back-edges and eligible
    sibling tail-calls to in-place `siblingJmp`s across `prog`. -/
def lowerTailCallsProg (prog : Prog) : Prog :=
  prog.map (lowerFn prog)

/-- Helper: `lookupFn` commutes with `lowerTailCallsProg`. -/
theorem lookupFn_lowerTailCallsProg (prog : Prog) (fid : FnId) :
    lookupFn (lowerTailCallsProg prog) fid = (lookupFn prog fid).map (lowerFn prog) := by
  unfold lookupFn lowerTailCallsProg
  have hgen : ∀ (fs : Prog),
      (fs.map (lowerFn prog)).find? (fun f => f.id == fid) =
        (fs.find? (fun f => f.id == fid)).map (lowerFn prog) := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      have hid : (lowerFn prog f).id = f.id := by
        unfold lowerFn
        split <;> rfl
      simp only [List.map_cons, List.find?_cons, hid]
      cases h : (f.id == fid) <;> simp [ih]
  exact hgen prog

/-- Helper: `lookupBlock` commutes with `lowerFn`. -/
theorem lookupBlock_lowerFn (prog : Prog) (fn : FnDef) (bid : BlockId) :
    lookupBlock (lowerFn prog fn) bid =
      (lookupBlock fn bid).map (fun b => { b with term := lowerTerm prog fn b.term }) := by
  unfold lowerFn lookupBlock
  by_cases helig : fnEligibleForTco fn = true
  · simp only [helig, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hgen : ∀ (bs : List Block),
        (bs.map (fun b => { b with term := lowerTerm prog fn b.term })).find? (fun b => b.id == bid) =
          (bs.find? (fun b => b.id == bid)).map (fun b => { b with term := lowerTerm prog fn b.term }) := by
      intro bs
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.map_cons, List.find?_cons]
        cases h : (b.id == bid) <;> simp [ih]
    exact hgen fn.blocks
  · have hfalse : fnEligibleForTco fn = false := Bool.eq_false_iff.mpr helig
    simp only [hfalse, Bool.not_false, ↓reduceIte]
    cases hfind : fn.blocks.find? (fun b => b.id == bid) with
    | none => rfl
    | some blk =>
      simp only [Option.map_some, Option.some.injEq]
      unfold lowerTerm
      simp [hfalse]

/-- `@cryptosafe` functions are preserved identically by `lowerTailCallsProg`. -/
theorem cryptosafe_fn_untouched_by_pass (prog : Prog) (fn : FnDef)
    (hcs : fn.isCryptoSafe = true) :
    lowerFn prog fn = fn := by
  unfold lowerFn fnEligibleForTco
  simp [hcs]

/-- A source (pre-lowering) program contains no pre-lowered `loopBackedge` or `siblingJmp`. -/
def SourceProg (prog : Prog) : Prop :=
  ∀ fn ∈ prog, ∀ blk ∈ fn.blocks,
    match blk.term with
    | .loopBackedge _ _ _ _ _ => False
    | .siblingJmp _ _ _ _     => False
    | _                       => True

/-- A fully lowered program has no remaining unlowered `Term.tailCall` terminators. -/
def AllTailCallsLowered (prog : Prog) : Prop :=
  ∀ fn ∈ prog, ∀ blk ∈ fn.blocks,
    match blk.term with
    | .tailCall _ _ _ _ => False
    | _                 => True

/-- A program where every function is TCO-eligible (`!isCryptoSafe`) and every `tailCall`
    site meets either the self-tail-call arity condition or `siteEligibleForSiblingJmp`. -/
def EligibleProg (prog : Prog) : Prop :=
  ∀ fn ∈ prog,
    fnEligibleForTco fn = true ∧
    ∀ blk ∈ fn.blocks,
      match blk.term with
      | .tailCall callee args _ _ =>
        if callee = fn.id then
          args.length = fn.params.length
        else
          ∃ calleeFn, lookupFn prog callee = some calleeFn ∧
            siteEligibleForSiblingJmp fn calleeFn args.length = true
      | _ => True

/-- Every `EligibleProg` is completely lowered by `lowerTailCallsProg` (zero remaining
    unlowered `Term.tailCall` sites). -/
theorem lowerTailCallsProg_eliminates_all_tailcalls (prog : Prog) (helig : EligibleProg prog) :
    AllTailCallsLowered (lowerTailCallsProg prog) := by
  intro fn' hfn' blk' hblk'
  unfold lowerTailCallsProg at hfn'
  obtain ⟨fn, hfnMem, rfl⟩ := List.mem_map.mp hfn'
  obtain ⟨hfnElig, hfnBlks⟩ := helig fn hfnMem
  unfold lowerFn at hblk'
  simp only [hfnElig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hblk'
  obtain ⟨blk, hblkMem, rfl⟩ := List.mem_map.mp hblk'
  have hblkCond := hfnBlks blk hblkMem
  cases hterm : blk.term with
  | ret e cl =>
    unfold lowerTerm; simp [hfnElig]
  | jump t =>
    unfold lowerTerm; simp [hfnElig]
  | branch c t f =>
    unfold lowerTerm; simp [hfnElig]
  | loopBackedge p a d cl h =>
    unfold lowerTerm; simp [hfnElig]
  | siblingJmp c a d cl =>
    unfold lowerTerm; simp [hfnElig]
  | tailCall callee args dups cleanup =>
    simp only [hterm] at hblkCond
    unfold lowerTerm
    simp only [hfnElig, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hself : callee = fn.id
    · simp only [hself, ↓reduceIte] at hblkCond
      have hbeq : (callee == fn.id) = true := beq_iff_eq.mpr hself
      have hbeqA : (args.length == fn.params.length) = true := beq_iff_eq.mpr hblkCond
      simp [hbeq, hbeqA]
    · simp only [hself, ↓reduceIte] at hblkCond
      obtain ⟨calleeFn, hcal, hsib⟩ := hblkCond
      have hbeq : (callee == fn.id) = false := beq_false_of_ne hself
      simp [hbeq, hcal, hsib]

/-- Evaluation outcome for both standard (`evalStd`) and lowered (`evalTco`) semantics. -/
inductive EvalRes where
  | ok      (val : Val) (heap : Heap) (maxDepth : Nat)
  | rcFault (obj : ObjId)
  | err     (code : Nat)

/-- Decidable summary of an `EvalRes` over object IDs `[0, bound)`:
    returns `some (val, totalRc, liveObjCount, maxDepth)` on `.ok`. -/
def evalSummary (res : EvalRes) (bound : Nat) : Option (Val × Nat × Nat × Nat) :=
  match res with
  | .ok v h d => some (v, totalRc h bound, liveObjCount h bound, d)
  | _ => none

/-- Decidable extractor for RC underflow / UAF faults. -/
def evalRcFault? : EvalRes → Option ObjId
  | .rcFault o => some o
  | _ => none

/-- Execute a single straight-line instruction with checked Perceus RC underflow detection. -/
def evalInstr (env : Env) (h : Heap) : Instr → Except ObjId (Env × Heap)
  | .assign dst e => .ok (envSet env dst (evalExpr env e), h)
  | .alloc dst obj => .ok (envSet env dst (.vObj obj), rcInc h obj)
  | .dup v =>
    match (env v).objId? with
    | some o => .ok (env, rcInc h o)
    | none   => .ok (env, h)
  | .drop v =>
    match (env v).objId? with
    | some o =>
      if h o == 0 then .error o
      else .ok (env, rcDec h o)
    | none => .ok (env, h)

/-- Execute a list of straight-line instructions in order. -/
def evalInstrs (env : Env) (h : Heap) : List Instr → Except ObjId (Env × Heap)
  | [] => .ok (env, h)
  | i :: is =>
    match evalInstr env h i with
    | .error o => .error o
    | .ok (env1, h1) => evalInstrs env1 h1 is

/-- Reference Standard Call-Stack Semantics (`evalStd`):
    Every `Term.tailCall` pushes a new stack frame (`depth + 1`) and DEFERS caller Perceus
    cleanup (`cleanup`) until AFTER the callee returns. -/
def evalStd (prog : Prog) : Nat → FnId → BlockId → Env → Heap → Nat → EvalRes
  | 0, _, _, _, _, _ => .err 0
  | fuel + 1, fid, bid, env, h, depth =>
    match lookupFn prog fid with
    | none => .err 1
    | some fn =>
      match lookupBlock fn bid with
      | none => .err 2
      | some blk =>
        match evalInstrs env h blk.instrs with
        | .error o => .rcFault o
        | .ok (env1, h1) =>
          match blk.term with
          | .ret e cleanup =>
            let rv := evalExpr env1 e
            match rcDropListChecked h1 (envObjs env1 cleanup) with
            | .error o => .rcFault o
            | .ok h2   => .ok rv h2 depth
          | .jump target =>
            evalStd prog fuel fid target env1 h1 depth
          | .branch cond tBlk fBlk =>
            match evalExpr env1 cond with
            | .vBool true => evalStd prog fuel fid tBlk env1 h1 depth
            | _           => evalStd prog fuel fid fBlk env1 h1 depth
          | .tailCall callee args dups cleanup =>
            let argVals := args.map (evalExpr env1)
            let hDup := rcDupList h1 (envObjs env1 dups)
            let dropObjs := envObjs env1 cleanup
            match lookupFn prog callee with
            | none => .err 3
            | some calleeFn =>
              let calleeEnv := bindParams emptyEnv calleeFn.params argVals
              match evalStd prog fuel callee calleeFn.entry calleeEnv hDup (depth + 1) with
              | .ok rv hCallee subMax =>
                match rcDropListChecked hCallee dropObjs with
                | .error o => .rcFault o
                | .ok hFin => .ok rv hFin (max depth subMax)
              | .rcFault o => .rcFault o
              | .err c => .err c
          | .loopBackedge _ _ _ _ _ => .err 4
          | .siblingJmp _ _ _ _ => .err 5

/-- Lowered TCO / Loop Back-Edge Semantics (`evalTco`):
    - `Term.loopBackedge` runs exact Perceus cleanup BEFORE jumping, reassigns parameters
      in parallel (`bindParams emptyEnv params argVals`), and branches to `hdr` IN-PLACE (`depth` unchanged!).
    - `Term.siblingJmp` runs exact Perceus cleanup BEFORE jumping, marshals arguments into
      `callee.params`, and jumps directly to `callee.entry` IN-PLACE (`depth` unchanged!).
    - Unlowered `Term.tailCall` (e.g. inside `@cryptosafe` functions) uses standard call-stack push. -/
def evalTco (prog : Prog) : Nat → FnId → BlockId → Env → Heap → Nat → EvalRes
  | 0, _, _, _, _, _ => .err 0
  | fuel + 1, fid, bid, env, h, depth =>
    match lookupFn prog fid with
    | none => .err 1
    | some fn =>
      match lookupBlock fn bid with
      | none => .err 2
      | some blk =>
        match evalInstrs env h blk.instrs with
        | .error o => .rcFault o
        | .ok (env1, h1) =>
          match blk.term with
          | .ret e cleanup =>
            let rv := evalExpr env1 e
            match rcDropListChecked h1 (envObjs env1 cleanup) with
            | .error o => .rcFault o
            | .ok h2   => .ok rv h2 depth
          | .jump target =>
            evalTco prog fuel fid target env1 h1 depth
          | .branch cond tBlk fBlk =>
            match evalExpr env1 cond with
            | .vBool true => evalTco prog fuel fid tBlk env1 h1 depth
            | _           => evalTco prog fuel fid fBlk env1 h1 depth
          | .loopBackedge params args dups cleanup hdr =>
            let argVals := args.map (evalExpr env1)
            let hDup := rcDupList h1 (envObjs env1 dups)
            match rcDropListChecked hDup (envObjs env1 cleanup) with
            | .error o => .rcFault o
            | .ok hClean =>
              let nextEnv := bindParams emptyEnv params argVals
              evalTco prog fuel fid hdr nextEnv hClean depth
          | .siblingJmp callee args dups cleanup =>
            let argVals := args.map (evalExpr env1)
            let hDup := rcDupList h1 (envObjs env1 dups)
            match rcDropListChecked hDup (envObjs env1 cleanup) with
            | .error o => .rcFault o
            | .ok hClean =>
              match lookupFn prog callee with
              | none => .err 3
              | some calleeFn =>
                let calleeEnv := bindParams emptyEnv calleeFn.params argVals
                evalTco prog fuel callee calleeFn.entry calleeEnv hClean depth
          | .tailCall callee args dups cleanup =>
            let argVals := args.map (evalExpr env1)
            let hDup := rcDupList h1 (envObjs env1 dups)
            let dropObjs := envObjs env1 cleanup
            match lookupFn prog callee with
            | none => .err 3
            | some calleeFn =>
              let calleeEnv := bindParams emptyEnv calleeFn.params argVals
              match evalTco prog fuel callee calleeFn.entry calleeEnv hDup (depth + 1) with
              | .ok rv hCallee subMax =>
                match rcDropListChecked hCallee dropObjs with
                | .error o => .rcFault o
                | .ok hFin => .ok rv hFin (max depth subMax)
              | .rcFault o => .rcFault o
              | .err c => .err c

/-! ============================================================================
    Part 4: End-to-End Bisimulation, O(1) Stack-Frame Space & Perceus Conservation
    ============================================================================ -/

/-- Return value and final Perceus heap of `evalStd` are completely independent of the
    current stack depth counter `depth` (only `maxDepth` depends on `depth`). -/
theorem evalStd_depth_indep (prog : Prog) (fuel : Nat) (fid : FnId) (bid : BlockId)
    (env : Env) (h : Heap) (d1 d2 : Nat) (v : Val) (h' : Heap) (m1 : Nat)
    (heval : evalStd prog fuel fid bid env h d1 = .ok v h' m1) :
    ∃ m2, evalStd prog fuel fid bid env h d2 = .ok v h' m2 := by
  induction fuel generalizing fid bid env h d1 d2 v h' m1 with
  | zero => simp [evalStd] at heval
  | succ k ih =>
    unfold evalStd at heval ⊢
    cases hfn : lookupFn prog fid with
    | none => simp [hfn] at heval
    | some fn =>
      simp only [hfn] at heval ⊢
      cases hblk : lookupBlock fn bid with
      | none => simp [hblk] at heval
      | some blk =>
        simp only [hblk] at heval ⊢
        cases hins : evalInstrs env h blk.instrs with
        | error o => simp [hins] at heval
        | ok st =>
          rcases st with ⟨env1, h1⟩
          simp only [hins] at heval ⊢
          cases hterm : blk.term with
          | ret e cleanup =>
            simp only [hterm] at heval ⊢
            cases hdrop : rcDropListChecked h1 (envObjs env1 cleanup) with
            | error o => simp [hdrop] at heval
            | ok h2 =>
              simp only [hdrop, EvalRes.ok.injEq] at heval
              rcases heval with ⟨rfl, rfl, rfl⟩
              exact ⟨d2, rfl⟩
          | jump target =>
            simp only [hterm] at heval ⊢
            exact ih fid target env1 h1 d1 d2 v h' m1 heval
          | branch cond tBlk fBlk =>
            simp only [hterm] at heval ⊢
            cases hcond : evalExpr env1 cond with
            | vBool b =>
              cases b
              · simp only [hcond] at heval ⊢
                exact ih fid fBlk env1 h1 d1 d2 v h' m1 heval
              · simp only [hcond] at heval ⊢
                exact ih fid tBlk env1 h1 d1 d2 v h' m1 heval
            | vInt _ | vObj _ | vNull =>
              simp only [hcond] at heval ⊢
              exact ih fid fBlk env1 h1 d1 d2 v h' m1 heval
          | tailCall callee args dups cleanup =>
            simp only [hterm] at heval ⊢
            cases hcal : lookupFn prog callee with
            | none => simp [hcal] at heval
            | some calleeFn =>
              simp only [hcal] at heval ⊢
              cases hsub : evalStd prog k callee calleeFn.entry
                  (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                  (rcDupList h1 (envObjs env1 dups)) (d1 + 1) with
              | err c => simp [hsub] at heval
              | rcFault o => simp [hsub] at heval
              | ok rv hCal subMax =>
                simp only [hsub] at heval
                obtain ⟨subMax2, hsub2⟩ := ih callee calleeFn.entry
                  (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                  (rcDupList h1 (envObjs env1 dups)) (d1 + 1) (d2 + 1) rv hCal subMax hsub
                rw [hsub2]
                dsimp only
                cases hdrop : rcDropListChecked hCal (envObjs env1 cleanup) with
                | error o => simp [hdrop] at heval
                | ok hFin =>
                  simp only [hdrop, EvalRes.ok.injEq] at heval
                  rcases heval with ⟨rfl, rfl, rfl⟩
                  exact ⟨max d2 subMax2, rfl⟩
          | loopBackedge _ _ _ _ _ => simp [hterm] at heval
          | siblingJmp _ _ _ _ => simp [hterm] at heval

/-- Straight-line instruction commutation with pre-dropped heap `rcDropList h drops`. -/
theorem evalInstr_comm_rcDropList (env : Env) (h : Heap) (instr : Instr) (drops : List ObjId)
    (env' : Env) (h' : Heap)
    (hsafe : SafeDrops h drops)
    (hok : evalInstr env (rcDropList h drops) instr = .ok (env', h')) :
    ∃ h1, evalInstr env h instr = .ok (env', h1) ∧
          h' = rcDropList h1 drops ∧ SafeDrops h1 drops := by
  cases instr with
  | assign dst e =>
    simp only [evalInstr, Except.ok.injEq, Prod.mk.injEq] at hok ⊢
    rcases hok with ⟨rfl, rfl⟩
    exact ⟨h, ⟨rfl, rfl⟩, rfl, hsafe⟩
  | alloc dst obj =>
    simp only [evalInstr, Except.ok.injEq, Prod.mk.injEq] at hok ⊢
    rcases hok with ⟨rfl, rfl⟩
    exact ⟨rcInc h obj, ⟨rfl, rfl⟩,
      rcDropList_comm_rcInc_of_safe h drops obj hsafe,
      safeDrops_rcInc h drops obj hsafe⟩
  | dup v =>
    unfold evalInstr at hok ⊢
    cases hobj : (env v).objId? with
    | none =>
      simp only [hobj, Except.ok.injEq, Prod.mk.injEq] at hok ⊢
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨h, ⟨rfl, rfl⟩, rfl, hsafe⟩
    | some o =>
      simp only [hobj, Except.ok.injEq, Prod.mk.injEq] at hok ⊢
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨rcInc h o, ⟨rfl, rfl⟩,
        rcDropList_comm_rcInc_of_safe h drops o hsafe,
        safeDrops_rcInc h drops o hsafe⟩
  | drop v =>
    unfold evalInstr at hok ⊢
    cases hobj : (env v).objId? with
    | none =>
      simp only [hobj, Except.ok.injEq, Prod.mk.injEq] at hok ⊢
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨h, ⟨rfl, rfl⟩, rfl, hsafe⟩
    | some o =>
      simp only [hobj] at hok ⊢
      by_cases hzero : rcDropList h drops o = 0
      · simp [hzero] at hok
      · have hbeq : (rcDropList h drops o == 0) = false := beq_false_of_ne hzero
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        have hpos : h o - listCount o drops > 0 := by
          rw [rcDropList_exact] at hzero
          omega
        have hposH : h o > 0 := by omega
        have hbeqH : (h o == 0) = false := beq_false_of_ne (Nat.ne_of_gt hposH)
        refine ⟨rcDec h o, ?_, rcDropList_comm_rcDec h drops o, ?_⟩
        · simp [hbeqH]
        · intro x
          have hle := hsafe x
          by_cases hxo : x = o
          · subst hxo; simp [rcDec]; omega
          · have hne : (x == o) = false := beq_false_of_ne hxo
            simp [rcDec, hne]; exact hle

/-- Block-level instruction list commutation with pre-dropped heap `rcDropList h drops`. -/
theorem evalInstrs_comm_rcDropList (env : Env) (h : Heap) (instrs : List Instr) (drops : List ObjId)
    (env' : Env) (h' : Heap)
    (hsafe : SafeDrops h drops)
    (hok : evalInstrs env (rcDropList h drops) instrs = .ok (env', h')) :
    ∃ h1, evalInstrs env h instrs = .ok (env', h1) ∧
          h' = rcDropList h1 drops ∧ SafeDrops h1 drops := by
  induction instrs generalizing env h with
  | nil =>
    simp only [evalInstrs, Except.ok.injEq, Prod.mk.injEq] at hok ⊢
    rcases hok with ⟨rfl, rfl⟩
    exact ⟨h, ⟨rfl, rfl⟩, rfl, hsafe⟩
  | cons i is ih =>
    unfold evalInstrs at hok ⊢
    cases hi : evalInstr env (rcDropList h drops) i with
    | error o => simp [hi] at hok
    | ok st =>
      rcases st with ⟨env1, h1d⟩
      simp only [hi] at hok
      obtain ⟨h1, hiStd, rfl, hsafe1⟩ :=
        evalInstr_comm_rcDropList env h i drops env1 h1d hsafe hi
      rw [hiStd]
      exact ih env1 h1 hsafe1 hok

/-- Core Deferred-Cleanup Commutation Theorem:
    Executing `evalStd` on a pre-cleaned heap `rcDropList h drops` (with `SafeDrops h drops`)
    commutes with executing `evalStd` on `h` and deferring `drops` until after return! -/
theorem evalStd_comm_rcDropList (prog : Prog) (fuel : Nat) (fid : FnId) (bid : BlockId)
    (env : Env) (h : Heap) (depth : Nat) (drops : List ObjId)
    (hsafe : SafeDrops h drops)
    (v : Val) (h' : Heap) (maxD : Nat)
    (heval : evalStd prog fuel fid bid env (rcDropList h drops) depth = .ok v h' maxD) :
    ∃ hStd, evalStd prog fuel fid bid env h depth = .ok v hStd maxD ∧
            h' = rcDropList hStd drops ∧ SafeDrops hStd drops := by
  induction fuel generalizing fid bid env h depth v h' maxD with
  | zero => simp [evalStd] at heval
  | succ k ih =>
    unfold evalStd at heval ⊢
    cases hfn : lookupFn prog fid with
    | none => simp [hfn] at heval
    | some fn =>
      simp only [hfn] at heval ⊢
      cases hblk : lookupBlock fn bid with
      | none => simp [hblk] at heval
      | some blk =>
        simp only [hblk] at heval ⊢
        cases hins : evalInstrs env (rcDropList h drops) blk.instrs with
        | error o => simp [hins] at heval
        | ok st =>
          rcases st with ⟨env1, h1d⟩
          simp only [hins] at heval
          obtain ⟨h1, hinsStd, rfl, hsafe1⟩ :=
            evalInstrs_comm_rcDropList env h blk.instrs drops env1 h1d hsafe hins
          rw [hinsStd]
          cases hterm : blk.term with
          | ret e cleanup =>
            simp only [hterm] at heval ⊢
            cases hdrop : rcDropListChecked (rcDropList h1 drops) (envObjs env1 cleanup) with
            | error o => simp [hdrop] at heval
            | ok h2d =>
              simp only [hdrop, EvalRes.ok.injEq] at heval
              rcases heval with ⟨rfl, rfl, rfl⟩
              obtain ⟨h2, hdropStd, rfl, hsafe2⟩ :=
                rcDropListChecked_comm_rcDropList h1 drops (envObjs env1 cleanup) h2d hsafe1 hdrop
              rw [hdropStd]
              exact ⟨h2, rfl, rfl, hsafe2⟩
          | jump target =>
            simp only [hterm] at heval ⊢
            exact ih fid target env1 h1 depth hsafe1 v h' maxD heval
          | branch cond tBlk fBlk =>
            simp only [hterm] at heval ⊢
            cases hcond : evalExpr env1 cond with
            | vBool b =>
              cases b
              · simp only [hcond] at heval ⊢
                exact ih fid fBlk env1 h1 depth hsafe1 v h' maxD heval
              · simp only [hcond] at heval ⊢
                exact ih fid tBlk env1 h1 depth hsafe1 v h' maxD heval
            | vInt _ | vObj _ | vNull =>
              simp only [hcond] at heval ⊢
              exact ih fid fBlk env1 h1 depth hsafe1 v h' maxD heval
          | tailCall callee args dups cleanup =>
            simp only [hterm] at heval ⊢
            cases hcal : lookupFn prog callee with
            | none => simp [hcal] at heval
            | some calleeFn =>
              simp only [hcal] at heval ⊢
              have hdupComm :
                  rcDupList (rcDropList h1 drops) (envObjs env1 dups) =
                    rcDropList (rcDupList h1 (envObjs env1 dups)) drops :=
                rcDropList_comm_rcDupList_of_safe h1 drops (envObjs env1 dups) hsafe1
              rw [hdupComm] at heval
              have hsafeDup : SafeDrops (rcDupList h1 (envObjs env1 dups)) drops :=
                safeDrops_rcDupList h1 drops (envObjs env1 dups) hsafe1
              cases hsub : evalStd prog k callee calleeFn.entry
                  (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                  (rcDropList (rcDupList h1 (envObjs env1 dups)) drops) (depth + 1) with
              | err c => simp [hsub] at heval
              | rcFault o => simp [hsub] at heval
              | ok rv hCald subMax =>
                simp only [hsub] at heval
                obtain ⟨hCal, hsubStd, rfl, hsafeCal⟩ :=
                  ih callee calleeFn.entry
                    (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                    (rcDupList h1 (envObjs env1 dups)) (depth + 1) hsafeDup rv hCald subMax hsub
                rw [hsubStd]
                dsimp only
                cases hdrop : rcDropListChecked (rcDropList hCal drops) (envObjs env1 cleanup) with
                | error o => simp [hdrop] at heval
                | ok hFind =>
                  simp only [hdrop, EvalRes.ok.injEq] at heval
                  rcases heval with ⟨rfl, rfl, rfl⟩
                  obtain ⟨hFin, hdropStd, rfl, hsafeFin⟩ :=
                    rcDropListChecked_comm_rcDropList hCal drops (envObjs env1 cleanup) hFind hsafeCal hdrop
                  rw [hdropStd]
                  exact ⟨hFin, rfl, rfl, hsafeFin⟩
          | loopBackedge _ _ _ _ _ => simp [hterm] at heval
          | siblingJmp _ _ _ _ => simp [hterm] at heval

/-- Master End-to-End Soundness Theorem (`lowerTailCallsProg_sound`):
    For ANY source Low-ZIR program `prog` (with self-tail-calls, sibling tail-calls, Perceus
    heap allocations/dups/drops, and `@cryptosafe` functions), if executing the lowered
    program `lowerTailCallsProg prog` under `evalTco` succeeds with return value `v` and
    final Perceus heap `h'`, then executing the original `prog` under standard call-stack
    semantics `evalStd` succeeds with the EXACT SAME return value `v` and EXACT SAME final
    Perceus heap `h'`! -/
theorem lowerTailCallsProg_sound (prog : Prog) (hsrc : SourceProg prog)
    (fuel : Nat) (fid : FnId) (bid : BlockId)
    (env : Env) (h : Heap) (depth : Nat) (v : Val) (h' : Heap) (maxD_tco : Nat)
    (htco : evalTco (lowerTailCallsProg prog) fuel fid bid env h depth = .ok v h' maxD_tco) :
    ∃ maxD_std, evalStd prog fuel fid bid env h depth = .ok v h' maxD_std := by
  induction fuel generalizing fid bid env h depth v h' maxD_tco with
  | zero => simp [evalTco] at htco
  | succ k ih =>
    unfold evalTco at htco
    unfold evalStd
    rw [lookupFn_lowerTailCallsProg] at htco
    cases hfn : lookupFn prog fid with
    | none => simp [hfn] at htco
    | some fn =>
      simp only [hfn, Option.map_some] at htco ⊢
      rw [lookupBlock_lowerFn] at htco
      cases hblk : lookupBlock fn bid with
      | none => simp [hblk] at htco
      | some blk =>
        simp only [hblk, Option.map_some] at htco ⊢
        cases hins : evalInstrs env h blk.instrs with
        | error o => simp [hins] at htco
        | ok st =>
          rcases st with ⟨env1, h1⟩
          simp only [hins] at htco ⊢
          have hfnMem : fn ∈ prog := List.mem_of_find?_eq_some hfn
          have hblkMem : blk ∈ fn.blocks := List.mem_of_find?_eq_some hblk
          have hsrcBlk := hsrc fn hfnMem blk hblkMem
          cases hterm : blk.term with
          | ret e cleanup =>
            have hlt : lowerTerm prog fn (.ret e cleanup) = .ret e cleanup := by
              unfold lowerTerm; split <;> rfl
            simp only [hterm, hlt] at htco ⊢
            cases hdrop : rcDropListChecked h1 (envObjs env1 cleanup) with
            | error o => simp [hdrop] at htco
            | ok h2 =>
              simp only [hdrop, EvalRes.ok.injEq] at htco
              rcases htco with ⟨rfl, rfl, rfl⟩
              exact ⟨depth, rfl⟩
          | jump target =>
            have hlt : lowerTerm prog fn (.jump target) = .jump target := by
              unfold lowerTerm; split <;> rfl
            simp only [hterm, hlt] at htco ⊢
            exact ih fid target env1 h1 depth v h' maxD_tco htco
          | branch cond tBlk fBlk =>
            have hlt : lowerTerm prog fn (.branch cond tBlk fBlk) = .branch cond tBlk fBlk := by
              unfold lowerTerm; split <;> rfl
            simp only [hterm, hlt] at htco ⊢
            cases hcond : evalExpr env1 cond with
            | vBool b =>
              cases b
              · simp only [hcond] at htco ⊢
                exact ih fid fBlk env1 h1 depth v h' maxD_tco htco
              · simp only [hcond] at htco ⊢
                exact ih fid tBlk env1 h1 depth v h' maxD_tco htco
            | vInt _ | vObj _ | vNull =>
              simp only [hcond] at htco ⊢
              exact ih fid fBlk env1 h1 depth v h' maxD_tco htco
          | loopBackedge _ _ _ _ _ =>
            simp [hterm] at hsrcBlk
          | siblingJmp _ _ _ _ =>
            simp [hterm] at hsrcBlk
          | tailCall callee args dups cleanup =>
            simp only [hterm] at htco ⊢
            unfold lowerTerm at htco
            by_cases helig : fnEligibleForTco fn = true
            · simp only [helig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htco
              by_cases hself : callee = fn.id
              · have hbeq : (callee == fn.id) = true := beq_iff_eq.mpr hself
                simp only [hbeq, ↓reduceIte] at htco
                by_cases harity : args.length = fn.params.length
                · have hbeqA : (args.length == fn.params.length) = true := beq_iff_eq.mpr harity
                  simp only [hbeqA, ↓reduceIte] at htco
                  -- Self-tail-call lowered to `Term.loopBackedge`
                  cases hdrop : rcDropListChecked (rcDupList h1 (envObjs env1 dups)) (envObjs env1 cleanup) with
                  | error o => simp [hdrop] at htco
                  | ok hClean =>
                    simp only [hdrop] at htco
                    obtain ⟨hsafeClean, rfl⟩ :=
                      (rcDropListChecked_ok_iff (rcDupList h1 (envObjs env1 dups)) (envObjs env1 cleanup) hClean).mp hdrop
                    obtain ⟨subMax1, hsubStd1⟩ := ih fid fn.entry
                      (bindParams emptyEnv fn.params (args.map (evalExpr env1)))
                      (rcDropList (rcDupList h1 (envObjs env1 dups)) (envObjs env1 cleanup))
                      depth v h' maxD_tco htco
                    have hfidEq : fn.id = fid :=
                      beq_iff_eq.mp (List.find?_some (p := fun (f : FnDef) => f.id == fid) hfn)
                    have hcalEq : callee = fid := hself.trans hfidEq
                    rw [hcalEq, hfn]
                    dsimp only
                    obtain ⟨subMax2, hsubStd2⟩ := evalStd_depth_indep prog k fid fn.entry
                      (bindParams emptyEnv fn.params (args.map (evalExpr env1)))
                      (rcDropList (rcDupList h1 (envObjs env1 dups)) (envObjs env1 cleanup))
                      depth (depth + 1) v h' subMax1 hsubStd1
                    obtain ⟨hStdCal, hsubStd3, rfl, hsafeFin⟩ :=
                      evalStd_comm_rcDropList prog k fid fn.entry
                        (bindParams emptyEnv fn.params (args.map (evalExpr env1)))
                        (rcDupList h1 (envObjs env1 dups)) (depth + 1) (envObjs env1 cleanup)
                        hsafeClean v h' subMax2 hsubStd2
                    rw [hsubStd3]
                    dsimp only
                    have hdropFin : rcDropListChecked hStdCal (envObjs env1 cleanup) =
                        .ok (rcDropList hStdCal (envObjs env1 cleanup)) :=
                      (rcDropListChecked_ok_iff hStdCal (envObjs env1 cleanup)
                        (rcDropList hStdCal (envObjs env1 cleanup))).mpr ⟨hsafeFin, rfl⟩
                    rw [hdropFin]
                    exact ⟨max depth subMax2, rfl⟩
                · -- Arity mismatch: left as unlowered `tailCall`
                  have hbeqA : (args.length == fn.params.length) = false := beq_false_of_ne harity
                  simp only [hbeqA, Bool.false_eq_true, ↓reduceIte] at htco
                  rw [lookupFn_lowerTailCallsProg] at htco
                  cases hcal : lookupFn prog callee with
                  | none => simp [hcal] at htco
                  | some calleeFn =>
                    simp only [hcal, Option.map_some] at htco ⊢
                    have hpeq : (lowerFn prog calleeFn).params = calleeFn.params := by
                      unfold lowerFn; split <;> rfl
                    have heeq : (lowerFn prog calleeFn).entry = calleeFn.entry := by
                      unfold lowerFn; split <;> rfl
                    rw [hpeq, heeq] at htco
                    cases hsub : evalTco (lowerTailCallsProg prog) k callee calleeFn.entry
                        (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                        (rcDupList h1 (envObjs env1 dups)) (depth + 1) with
                    | err c => simp [hsub] at htco
                    | rcFault o => simp [hsub] at htco
                    | ok rv hCal subMax =>
                      simp only [hsub] at htco
                      obtain ⟨subMaxStd, hsubStd⟩ := ih callee calleeFn.entry
                        (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                        (rcDupList h1 (envObjs env1 dups)) (depth + 1) rv hCal subMax hsub
                      rw [hsubStd]
                      dsimp only
                      cases hdrop : rcDropListChecked hCal (envObjs env1 cleanup) with
                      | error o => simp [hdrop] at htco
                      | ok hFin =>
                        simp only [hdrop, EvalRes.ok.injEq] at htco
                        rcases htco with ⟨rfl, rfl, rfl⟩
                        exact ⟨max depth subMaxStd, rfl⟩
              · -- Sibling tail-call (`callee ≠ fn.id`)
                have hbeq : (callee == fn.id) = false := beq_false_of_ne hself
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at htco
                cases hcal : lookupFn prog callee with
                | none =>
                  simp only [hcal] at htco ⊢
                  rw [lookupFn_lowerTailCallsProg, hcal] at htco
                  simp at htco
                | some calleeFn =>
                  simp only [hcal] at htco ⊢
                  by_cases hsib : siteEligibleForSiblingJmp fn calleeFn args.length = true
                  · -- Eligible sibling tail-call lowered to `Term.siblingJmp`
                    simp only [hsib, ↓reduceIte] at htco
                    cases hdrop : rcDropListChecked (rcDupList h1 (envObjs env1 dups)) (envObjs env1 cleanup) with
                    | error o => simp [hdrop] at htco
                    | ok hClean =>
                      simp only [hdrop] at htco
                      rw [lookupFn_lowerTailCallsProg, hcal] at htco
                      simp only [Option.map_some] at htco
                      have hpeq : (lowerFn prog calleeFn).params = calleeFn.params := by
                        unfold lowerFn; split <;> rfl
                      have heeq : (lowerFn prog calleeFn).entry = calleeFn.entry := by
                        unfold lowerFn; split <;> rfl
                      rw [hpeq, heeq] at htco
                      obtain ⟨hsafeClean, rfl⟩ :=
                        (rcDropListChecked_ok_iff (rcDupList h1 (envObjs env1 dups)) (envObjs env1 cleanup) hClean).mp hdrop
                      obtain ⟨subMax1, hsubStd1⟩ := ih callee calleeFn.entry
                        (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                        (rcDropList (rcDupList h1 (envObjs env1 dups)) (envObjs env1 cleanup))
                        depth v h' maxD_tco htco
                      obtain ⟨subMax2, hsubStd2⟩ := evalStd_depth_indep prog k callee calleeFn.entry
                        (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                        (rcDropList (rcDupList h1 (envObjs env1 dups)) (envObjs env1 cleanup))
                        depth (depth + 1) v h' subMax1 hsubStd1
                      obtain ⟨hStdCal, hsubStd3, rfl, hsafeFin⟩ :=
                        evalStd_comm_rcDropList prog k callee calleeFn.entry
                          (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                          (rcDupList h1 (envObjs env1 dups)) (depth + 1) (envObjs env1 cleanup)
                          hsafeClean v h' subMax2 hsubStd2
                      rw [hsubStd3]
                      dsimp only
                      have hdropFin : rcDropListChecked hStdCal (envObjs env1 cleanup) =
                          .ok (rcDropList hStdCal (envObjs env1 cleanup)) :=
                        (rcDropListChecked_ok_iff hStdCal (envObjs env1 cleanup)
                          (rcDropList hStdCal (envObjs env1 cleanup))).mpr ⟨hsafeFin, rfl⟩
                      rw [hdropFin]
                      exact ⟨max depth subMax2, rfl⟩
                  · -- Ineligible sibling tail-call: left as unlowered `tailCall`
                    have hsibF : siteEligibleForSiblingJmp fn calleeFn args.length = false :=
                      Bool.eq_false_iff.mpr hsib
                    simp only [hsibF, Bool.false_eq_true, ↓reduceIte] at htco
                    rw [lookupFn_lowerTailCallsProg, hcal] at htco
                    simp only [Option.map_some] at htco
                    have hpeq : (lowerFn prog calleeFn).params = calleeFn.params := by
                      unfold lowerFn; split <;> rfl
                    have heeq : (lowerFn prog calleeFn).entry = calleeFn.entry := by
                      unfold lowerFn; split <;> rfl
                    rw [hpeq, heeq] at htco
                    cases hsub : evalTco (lowerTailCallsProg prog) k callee calleeFn.entry
                        (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                        (rcDupList h1 (envObjs env1 dups)) (depth + 1) with
                    | err c => simp [hsub] at htco
                    | rcFault o => simp [hsub] at htco
                    | ok rv hCal subMax =>
                      simp only [hsub] at htco
                      obtain ⟨subMaxStd, hsubStd⟩ := ih callee calleeFn.entry
                        (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                        (rcDupList h1 (envObjs env1 dups)) (depth + 1) rv hCal subMax hsub
                      rw [hsubStd]
                      dsimp only
                      cases hdrop : rcDropListChecked hCal (envObjs env1 cleanup) with
                      | error o => simp [hdrop] at htco
                      | ok hFin =>
                        simp only [hdrop, EvalRes.ok.injEq] at htco
                        rcases htco with ⟨rfl, rfl, rfl⟩
                        exact ⟨max depth subMaxStd, rfl⟩
            · -- Function not eligible (`@cryptosafe`): left untouched as `tailCall`
              have heligF : fnEligibleForTco fn = false := Bool.eq_false_iff.mpr helig
              simp only [heligF, Bool.not_false, ↓reduceIte] at htco
              rw [lookupFn_lowerTailCallsProg] at htco
              cases hcal : lookupFn prog callee with
              | none => simp [hcal] at htco
              | some calleeFn =>
                simp only [hcal, Option.map_some] at htco ⊢
                have hpeq : (lowerFn prog calleeFn).params = calleeFn.params := by
                  unfold lowerFn; split <;> rfl
                have heeq : (lowerFn prog calleeFn).entry = calleeFn.entry := by
                  unfold lowerFn; split <;> rfl
                rw [hpeq, heeq] at htco
                cases hsub : evalTco (lowerTailCallsProg prog) k callee calleeFn.entry
                    (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                    (rcDupList h1 (envObjs env1 dups)) (depth + 1) with
                | err c => simp [hsub] at htco
                | rcFault o => simp [hsub] at htco
                | ok rv hCal subMax =>
                  simp only [hsub] at htco
                  obtain ⟨subMaxStd, hsubStd⟩ := ih callee calleeFn.entry
                    (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                    (rcDupList h1 (envObjs env1 dups)) (depth + 1) rv hCal subMax hsub
                  rw [hsubStd]
                  dsimp only
                  cases hdrop : rcDropListChecked hCal (envObjs env1 cleanup) with
                  | error o => simp [hdrop] at htco
                  | ok hFin =>
                    simp only [hdrop, EvalRes.ok.injEq] at htco
                    rcases htco with ⟨rfl, rfl, rfl⟩
                    exact ⟨max depth subMaxStd, rfl⟩

/-- O(1) Stack-Frame Space Preservation Theorem (`tco_stack_depth_O1`):
    On any fully lowered program (`AllTailCallsLowered prog`), `evalTco` NEVER increases
    the call-stack depth across ANY number of self-tail-call loop back-edges or sibling
    tail-call `jmp` transitions: `maxDepth = initDepth` identically! -/
theorem tco_stack_depth_O1 (prog : Prog) (hlow : AllTailCallsLowered prog)
    (fuel : Nat) (fid : FnId) (bid : BlockId)
    (env : Env) (h : Heap) (depth : Nat) (v : Val) (h' : Heap) (maxD : Nat)
    (heval : evalTco prog fuel fid bid env h depth = .ok v h' maxD) :
    maxD = depth := by
  induction fuel generalizing fid bid env h depth v h' maxD with
  | zero => simp [evalTco] at heval
  | succ k ih =>
    unfold evalTco at heval
    cases hfn : lookupFn prog fid with
    | none => simp [hfn] at heval
    | some fn =>
      simp only [hfn] at heval
      cases hblk : lookupBlock fn bid with
      | none => simp [hblk] at heval
      | some blk =>
        simp only [hblk] at heval
        cases hins : evalInstrs env h blk.instrs with
        | error o => simp [hins] at heval
        | ok st =>
          rcases st with ⟨env1, h1⟩
          simp only [hins] at heval
          have hfnMem : fn ∈ prog := List.mem_of_find?_eq_some hfn
          have hblkMem : blk ∈ fn.blocks := List.mem_of_find?_eq_some hblk
          have hlowBlk := hlow fn hfnMem blk hblkMem
          cases hterm : blk.term with
          | ret e cleanup =>
            simp only [hterm] at heval
            cases hdrop : rcDropListChecked h1 (envObjs env1 cleanup) with
            | error o => simp [hdrop] at heval
            | ok h2 =>
              simp only [hdrop, EvalRes.ok.injEq] at heval
              exact heval.2.2.symm
          | jump target =>
            simp only [hterm] at heval
            exact ih fid target env1 h1 depth v h' maxD heval
          | branch cond tBlk fBlk =>
            simp only [hterm] at heval
            cases hcond : evalExpr env1 cond with
            | vBool b =>
              cases b
              · simp only [hcond] at heval
                exact ih fid fBlk env1 h1 depth v h' maxD heval
              · simp only [hcond] at heval
                exact ih fid tBlk env1 h1 depth v h' maxD heval
            | vInt _ | vObj _ | vNull =>
              simp only [hcond] at heval
              exact ih fid fBlk env1 h1 depth v h' maxD heval
          | loopBackedge params args dups cleanup hdr =>
            simp only [hterm] at heval
            cases hdrop : rcDropListChecked (rcDupList h1 (envObjs env1 dups)) (envObjs env1 cleanup) with
            | error o => simp [hdrop] at heval
            | ok hClean =>
              simp only [hdrop] at heval
              exact ih fid hdr (bindParams emptyEnv params (args.map (evalExpr env1))) hClean depth v h' maxD heval
          | siblingJmp callee args dups cleanup =>
            simp only [hterm] at heval
            cases hdrop : rcDropListChecked (rcDupList h1 (envObjs env1 dups)) (envObjs env1 cleanup) with
            | error o => simp [hdrop] at heval
            | ok hClean =>
              simp only [hdrop] at heval
              cases hcal : lookupFn prog callee with
              | none => simp [hcal] at heval
              | some calleeFn =>
                simp only [hcal] at heval
                exact ih callee calleeFn.entry
                  (bindParams emptyEnv calleeFn.params (args.map (evalExpr env1)))
                  hClean depth v h' maxD heval
          | tailCall _ _ _ _ =>
            simp [hterm] at hlowBlk

/-- Combined End-to-End Theorem: for any eligible source program, `lowerTailCallsProg`
    simultaneously preserves exact return value, exact final Perceus heap, AND exact
    `O(1)` constant stack depth (`maxD_tco = depth`)! -/
theorem lowerTailCallsProg_sound_and_O1_stack (prog : Prog)
    (hsrc : SourceProg prog) (helig : EligibleProg prog)
    (fuel : Nat) (fid : FnId) (bid : BlockId)
    (env : Env) (h : Heap) (depth : Nat) (v : Val) (h' : Heap) (maxD_tco : Nat)
    (htco : evalTco (lowerTailCallsProg prog) fuel fid bid env h depth = .ok v h' maxD_tco) :
    (∃ maxD_std, evalStd prog fuel fid bid env h depth = .ok v h' maxD_std) ∧
    maxD_tco = depth :=
  ⟨lowerTailCallsProg_sound prog hsrc fuel fid bid env h depth v h' maxD_tco htco,
   tco_stack_depth_O1 (lowerTailCallsProg prog)
     (lowerTailCallsProg_eliminates_all_tailcalls prog helig)
     fuel fid bid env h depth v h' maxD_tco htco⟩

/-! ============================================================================
    Part 5: Concrete Executable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Counterexample 1: Naive sequential assignment `(0, 1) := (1, 0)` (swap) corrupts
    variable `1` (`20` instead of `10`), violating parallel reassignment semantics! -/
theorem neg_ctrl_naive_seq_assign_breaks_swap :
    let env0 : Env := envSet (envSet emptyEnv 0 (.vInt 10)) 1 (.vInt 20)
    naiveSeqAssign env0 [(0, 1), (1, 0)] 1 ≠ parAssign env0 [0, 1] [env0 1, env0 0] 1 ∧
    execMoves env0 (compileParMoves 10 [0, 1] [1, 0]) 0 = .vInt 20 ∧
    execMoves env0 (compileParMoves 10 [0, 1] [1, 0]) 1 = .vInt 10 := by
  decide

/-- Counterexample 2: Naive sequential assignment on a dependent argument `(0, 1) := (tmp, 0)`
    where `0` is overwritten before `1` reads it clobbers `1` (gives `11` instead of `10`),
    whereas `compileParMoves` preserves exact parallel semantics. -/
theorem neg_ctrl_naive_seq_assign_breaks_dep_arg :
    let env0 : Env := envSet (envSet (envSet emptyEnv 0 (.vInt 10)) 1 (.vInt 99)) 2 (.vInt 11)
    naiveSeqAssign env0 [(0, 2), (1, 0)] 1 ≠ parAssign env0 [0, 1] [env0 2, env0 0] 1 ∧
    execMoves env0 (compileParMoves 10 [0, 1] [2, 0]) 0 = .vInt 11 ∧
    execMoves env0 (compileParMoves 10 [0, 1] [2, 0]) 1 = .vInt 10 := by
  decide

/-- Counterexample 3: Omitting Perceus pre-jump cleanup of a dead caller-owned object `0`
    leaks it (`liveObjCount = 1 ≠ 0`), whereas `preJumpCleanup` releases it cleanly. -/
theorem neg_ctrl_missing_pre_jump_cleanup_leaks_rc :
    let h0 : Heap := rcInc emptyHeap 0
    liveObjCount (preJumpCleanup h0 [] []) 1 ≠ 0 ∧
    liveObjCount (preJumpCleanup h0 [] [0]) 1 = 0 := by
  decide

/-- Broken callee program that drops its own parameter `0` and returns `0`. -/
def dropParamCallee : FnDef :=
  { id := 1
    params := [0]
    entry := 0
    isCryptoSafe := false
    blocks := [{ id := 0, instrs := [.drop 0], term := .ret (.eInt 0) [] }] }

/-- Counterexample 4: Prematurely dropping a live outgoing argument `0` before a sibling
    tail-call `jmp` causes a use-after-free `.rcFault 0` inside the callee! -/
theorem neg_ctrl_premature_drop_live_arg_causes_uaf :
    let brokenCaller : FnDef :=
      { id := 0
        params := []
        entry := 0
        isCryptoSafe := false
        blocks :=
          [{ id := 0
             instrs := [.alloc 0 0]
             -- BUG: drops live outgoing arg `0` in `cleanup` without duplicating it!
             term := .siblingJmp 1 [.eVar 0] [] [0] }] }
    evalRcFault? (evalTco [brokenCaller, dropParamCallee] 10 0 0 emptyEnv emptyHeap 1) = some 0 := by
  decide

/-- Callee that takes two owned object parameters `0, 1` and drops both before returning. -/
def dropTwoParamsCallee : FnDef :=
  { id := 1
    params := [0, 1]
    entry := 0
    isCryptoSafe := false
    blocks := [{ id := 0, instrs := [.drop 0, .drop 1], term := .ret (.eInt 0) [] }] }

/-- Counterexample 5: Passing an aliased Perceus-owned object `f(x, x)` without duplicating
    its reference count (`dups = []`) causes an RC underflow / double-free `.rcFault 0`,
    whereas adding `dups = [0]` succeeds with zero leaked objects! -/
theorem neg_ctrl_missing_dup_aliased_arg_underflows_rc :
    let brokenCaller : FnDef :=
      { id := 0, params := [], entry := 0, isCryptoSafe := false
        blocks := [{ id := 0, instrs := [.alloc 0 0],
                     term := .siblingJmp 1 [.eVar 0, .eVar 0] [] [] }] }
    let fixedCaller : FnDef :=
      { id := 0, params := [], entry := 0, isCryptoSafe := false
        blocks := [{ id := 0, instrs := [.alloc 0 0],
                     term := .siblingJmp 1 [.eVar 0, .eVar 0] [0] [] }] }
    evalRcFault? (evalTco [brokenCaller, dropTwoParamsCallee] 10 0 0 emptyEnv emptyHeap 1) = some 0 ∧
    evalSummary (evalTco [fixedCaller, dropTwoParamsCallee] 10 0 0 emptyEnv emptyHeap 1) 2 =
      some (.vInt 0, 0, 0, 1) := by
  decide

/-- Self-tail-recursive countdown function `countdown(n)` (params: `[0]`). -/
def countdownProg : Prog :=
  [{ id := 0
     params := [0]
     entry := 0
     isCryptoSafe := false
     blocks :=
       [{ id := 0
          instrs := []
          term := .branch (.eEq (.eVar 0) (.eInt 0)) 1 2 },
        { id := 1
          instrs := []
          term := .ret (.eInt 0) [] },
        { id := 2
          instrs := []
          term := .tailCall 0 [.eSub (.eVar 0) (.eInt 1)] [] [] }] }]

/-- Counterexample 6: Without TCO lowering, `evalStd` on `countdown(5)` grows the call stack
    linearly to `maxDepth = 6 ≠ 1`, violating `O(1)` stack space, whereas `evalTco` on
    `lowerTailCallsProg countdownProg` stays at exact `maxDepth = 1`! -/
theorem neg_ctrl_std_call_violates_O1_stack_bound :
    let initEnv := bindParams emptyEnv [0] [.vInt 5]
    evalSummary (evalStd countdownProg 30 0 0 initEnv emptyHeap 1) 1 = some (.vInt 0, 0, 0, 6) ∧
    evalSummary (evalTco (lowerTailCallsProg countdownProg) 30 0 0 initEnv emptyHeap 1) 1 =
      some (.vInt 0, 0, 0, 1) := by
  decide

/-- Counterexample 7: `@cryptosafe` functions are strictly rejected by `fnEligibleForTco`
    and left unlowered by `lowerTailCallsProg`. -/
theorem neg_ctrl_cryptosafe_tco_rejected :
    let csFn : FnDef :=
      { id := 0, params := [0], entry := 0, isCryptoSafe := true
        blocks := [{ id := 0, instrs := [], term := .tailCall 0 [.eVar 0] [] [] }] }
    fnEligibleForTco csFn = false ∧
    lowerFn [csFn] csFn = csFn := by
  decide

/-- Counterexample 8: A sibling tail-call with `7 > SYSV_MAX_GPR_ARGS` arguments is rejected
    by `siteEligibleForSiblingJmp` and left as `Term.tailCall` (not lowered to `siblingJmp`). -/
theorem neg_ctrl_gt6_gpr_args_sibling_jmp_rejected :
    let caller : FnDef :=
      { id := 0, params := [0], entry := 0, isCryptoSafe := false, blocks := [] }
    let callee7 : FnDef :=
      { id := 1, params := [0, 1, 2, 3, 4, 5, 6], entry := 0, isCryptoSafe := false, blocks := [] }
    let call7 : Term :=
      .tailCall 1 [.eInt 1, .eInt 2, .eInt 3, .eInt 4, .eInt 5, .eInt 6, .eInt 7] [] []
    siteEligibleForSiblingJmp caller callee7 7 = false ∧
    lowerTerm [caller, callee7] caller call7 = call7 := by
  decide

/-! ============================================================================
    Part 6: Executable Kernel-Checked Positive Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Positive Witness 1: Self-tail-recursive Euclidean `gcd(a, b)` with cyclic parameter swap
    `gcd(b, a % b)`: `evalStd` and `evalTco (lowerTailCallsProg gcdProg)` agree identically
    on `gcd(48, 18) = 6`, with `evalStd` using stack depth `4` and `evalTco` using exact `O(1)`
    stack depth `1`! -/
def gcdProg : Prog :=
  [{ id := 0
     params := [0, 1]
     entry := 0
     isCryptoSafe := false
     blocks :=
       [{ id := 0
          instrs := []
          term := .branch (.eEq (.eVar 1) (.eInt 0)) 1 2 },
        { id := 1
          instrs := []
          term := .ret (.eVar 0) [] },
        { id := 2
          instrs := []
          term := .tailCall 0 [.eVar 1, .eMod (.eVar 0) (.eVar 1)] [] [] }] }]

theorem witness_gcd_swap_backedge_sound_and_O1 :
    let initEnv := bindParams emptyEnv [0, 1] [.vInt 48, .vInt 18]
    evalSummary (evalStd gcdProg 30 0 0 initEnv emptyHeap 1) 1 = some (.vInt 6, 0, 0, 4) ∧
    evalSummary (evalTco (lowerTailCallsProg gcdProg) 30 0 0 initEnv emptyHeap 1) 1 =
      some (.vInt 6, 0, 0, 1) := by
  decide

/-- Positive Witness 2: Mutually-tail-recursive sibling functions `even(n)` (id 0) and
    `odd(n)` (id 1), each allocating a Perceus-managed scratch heap object (`obj = 0` in `even`,
    `obj = 1` in `odd`) and releasing it via `cleanup` before every sibling `jmp`:
    - `even(4) = true` with zero leaked objects (`totalRc = 0`, `liveObjCount = 0`),
      stack depth `5` under `evalStd` vs. exact `O(1)` stack depth `1` under `evalTco`!
    - `even(5) = false` with zero leaked objects and exact `O(1)` stack depth `1`! -/
def evenOddPerceusProg : Prog :=
  [{ id := 0
     params := [0]
     entry := 0
     isCryptoSafe := false
     blocks :=
       [{ id := 0
          instrs := [.alloc 1 0]
          term := .branch (.eEq (.eVar 0) (.eInt 0)) 1 2 },
        { id := 1
          instrs := []
          term := .ret (.eBool true) [1] },
        { id := 2
          instrs := []
          term := .tailCall 1 [.eSub (.eVar 0) (.eInt 1)] [] [1] }] },
   { id := 1
     params := [0]
     entry := 0
     isCryptoSafe := false
     blocks :=
       [{ id := 0
          instrs := [.alloc 1 1]
          term := .branch (.eEq (.eVar 0) (.eInt 0)) 1 2 },
        { id := 1
          instrs := []
          term := .ret (.eBool false) [1] },
        { id := 2
          instrs := []
          term := .tailCall 0 [.eSub (.eVar 0) (.eInt 1)] [] [1] }] }]

theorem witness_mutual_even_odd_perceus_sound_and_O1 :
    let env4 := bindParams emptyEnv [0] [.vInt 4]
    let env5 := bindParams emptyEnv [0] [.vInt 5]
    evalSummary (evalStd evenOddPerceusProg 40 0 0 env4 emptyHeap 1) 4 =
      some (.vBool true, 0, 0, 5) ∧
    evalSummary (evalTco (lowerTailCallsProg evenOddPerceusProg) 40 0 0 env4 emptyHeap 1) 4 =
      some (.vBool true, 0, 0, 1) ∧
    evalSummary (evalStd evenOddPerceusProg 40 0 0 env5 emptyHeap 1) 4 =
      some (.vBool false, 0, 0, 6) ∧
    evalSummary (evalTco (lowerTailCallsProg evenOddPerceusProg) 40 0 0 env5 emptyHeap 1) 4 =
      some (.vBool false, 0, 0, 1) := by
  decide

/-! ### Zero-Trust Kernel Axiom Audit (`#guard_msgs`) -/

/--
info: 'ZedVerify.TailCallLoopBackedgeSound.preJumpCleanup_totalRc_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TailCallLoopBackedgeSound.preJumpCleanup_totalRc_conservation

/--
info: 'ZedVerify.TailCallLoopBackedgeSound.compileParMoves_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TailCallLoopBackedgeSound.compileParMoves_sound

/--
info: 'ZedVerify.TailCallLoopBackedgeSound.evalStd_comm_rcDropList' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TailCallLoopBackedgeSound.evalStd_comm_rcDropList

/--
info: 'ZedVerify.TailCallLoopBackedgeSound.lowerTailCallsProg_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TailCallLoopBackedgeSound.lowerTailCallsProg_sound

/--
info: 'ZedVerify.TailCallLoopBackedgeSound.tco_stack_depth_O1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TailCallLoopBackedgeSound.tco_stack_depth_O1

/--
info: 'ZedVerify.TailCallLoopBackedgeSound.lowerTailCallsProg_sound_and_O1_stack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TailCallLoopBackedgeSound.lowerTailCallsProg_sound_and_O1_stack

/--
info: 'ZedVerify.TailCallLoopBackedgeSound.cryptosafe_fn_untouched_by_pass' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TailCallLoopBackedgeSound.cryptosafe_fn_untouched_by_pass

/--
info: 'ZedVerify.TailCallLoopBackedgeSound.neg_ctrl_naive_seq_assign_breaks_swap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.TailCallLoopBackedgeSound.neg_ctrl_naive_seq_assign_breaks_swap

/--
info: 'ZedVerify.TailCallLoopBackedgeSound.neg_ctrl_premature_drop_live_arg_causes_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TailCallLoopBackedgeSound.neg_ctrl_premature_drop_live_arg_causes_uaf

/--
info: 'ZedVerify.TailCallLoopBackedgeSound.witness_mutual_even_odd_perceus_sound_and_O1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TailCallLoopBackedgeSound.witness_mutual_even_odd_perceus_sound_and_O1

end ZedVerify.TailCallLoopBackedgeSound
