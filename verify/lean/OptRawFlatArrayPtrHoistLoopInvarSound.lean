/-
  Wave 68b — Zero-Trust Soundness of LICM Raw Flat-Array Data-Pointer & Length Hoisting.
  Proves soundness of Loop-Invariant Code Motion (LICM) hoisting of raw flat-array `(dataPtr, len)`
  headers out of non-mutating counted loops with proved index bounds:
    - Flat-array heap model (`FlatArrHeader`: `dataPtr`, `len`, `cap`, `live`) and 8-byte strided
      linear memory (`elemAddr base idx = base + idx * 8`).
    - Loop IR with affine/constant index expressions (`iv`, `iv + k`, `iv * s + k`, `const`),
      checked `arrLoad`/`arrLen`, scalar ALU ops, and mutating ops (`arrStore`, `arrPushResize`,
      `arrFree`, `extCall`).
    - Fail-closed LICM gate (`step > 0`, `isNonMutatingBody`, live header, executable O(1)
      `checkBodyBounds` proved sound w.r.t. semantic `IdxBoundsProved`).
    - Dual executable semantics (Checked Reference vs. LICM Hoisted Raw) with exact header-load
      and bounds-check accounting, N-iteration bisimulation, trap-freedom with zero per-iteration
      checks, composable two-array LICM hoisting, counterexamples CE1–CE4 (`decide`), concrete
      witnesses (`decide`), and `#guard_msgs in #print axioms` zero-trust kernel audit.
  Pure Lean 4 `Init`; zero `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`.
-/
namespace LicmFlatArrPtr

/-! ## 1. Flat-Array Heap Layout, Linear Memory & Register File -/
abbrev ArrId := Nat
abbrev RegId := Nat
abbrev ByteAddr := Nat
abbrev RegFile := RegId → Int
abbrev FlatMem := ByteAddr → Int
def elemStride : Nat := 8
def elemAddr (dataPtr idx : Nat) : ByteAddr := dataPtr + idx * elemStride
structure FlatArrHeader where
  dataPtr : ByteAddr
  len : Nat
  cap : Nat
  live : Bool
  deriving DecidableEq, Repr
structure Heap where
  hdrs : ArrId → Option FlatArrHeader
  mem : FlatMem
def setReg (r : RegFile) (dst : RegId) (v : Int) : RegFile := fun x => if x == dst then v else r x
def writeMem (m : FlatMem) (addr : ByteAddr) (v : Int) : FlatMem := fun a => if a == addr then v else m a
def setHdr (hs : ArrId → Option FlatArrHeader) (id : ArrId) (h : Option FlatArrHeader) :
    ArrId → Option FlatArrHeader := fun x => if x == id then h else hs x

/-! ## 2. Counted Loop IR, Index Expressions & Checked Reference Semantics -/
inductive IdxExpr where
  | iv | ivOff (off : Int) | ivScale (scale : Nat) (off : Int) | const (c : Int)
  deriving DecidableEq, Repr
def evalIdx (iv : Nat) : IdxExpr → Int
  | .iv => (iv : Int)
  | .ivOff k => (iv : Int) + k
  | .ivScale s k => ((iv * s : Nat) : Int) + k
  | .const c => c
inductive LoopStmt where
  | arrLoad (dst : RegId) (arr : ArrId) (idx : IdxExpr)
  | arrLen (dst : RegId) (arr : ArrId)
  | aluAdd (dst lhs rhs : RegId)
  | aluMul (dst lhs rhs : RegId)
  | aluConst (dst : RegId) (v : Int)
  | arrStore (arr : ArrId) (idx : IdxExpr) (src : RegId)
  | arrPushResize (arr : ArrId) (newPtr newLen newCap : Nat)
  | arrFree (arr : ArrId)
  | extCall (arr : ArrId)
  deriving DecidableEq, Repr
structure LoopSpec where
  start : Nat
  limit : Nat
  step : Nat
  body : List LoopStmt
  deriving DecidableEq, Repr
inductive HoistedStmt where
  | orig (s : LoopStmt)
  | rawLoad (dst : RegId) (dataPtr : ByteAddr) (idx : IdxExpr)
  | constLen (dst : RegId) (len : Nat)
  deriving DecidableEq, Repr
inductive TrapReason where
  | missingOrDeadHeader | oobIndex | extCallTrap
  deriving DecidableEq, Repr
structure MachState where
  regs : RegFile
  heap : Heap
  hdrLoads : Nat
  boundsChecks : Nat
inductive ExecResult where
  | ok (st : MachState) | trap (reason : TrapReason)
def execStmtChecked (iv : Nat) (s : LoopStmt) (st : MachState) : ExecResult :=
  match s with
  | .arrLoad dst arr idx =>
      let st1 := { st with hdrLoads := st.hdrLoads + 1 }
      match st.heap.hdrs arr with
      | none => .trap .missingOrDeadHeader
      | some hdr =>
          if hdr.live then
            let idxVal := evalIdx iv idx; let st2 := { st1 with boundsChecks := st1.boundsChecks + 1 }
            if 0 ≤ idxVal ∧ idxVal.toNat < hdr.len then
              .ok { st2 with regs := setReg st2.regs dst (st.heap.mem (elemAddr hdr.dataPtr idxVal.toNat)) }
            else .trap .oobIndex
          else .trap .missingOrDeadHeader
  | .arrLen dst arr =>
      let st1 := { st with hdrLoads := st.hdrLoads + 1 }
      match st.heap.hdrs arr with
      | some hdr => if hdr.live then .ok { st1 with regs := setReg st1.regs dst (hdr.len : Int) } else .trap .missingOrDeadHeader
      | none => .trap .missingOrDeadHeader
  | .aluAdd dst lhs rhs => .ok { st with regs := setReg st.regs dst (st.regs lhs + st.regs rhs) }
  | .aluMul dst lhs rhs => .ok { st with regs := setReg st.regs dst (st.regs lhs * st.regs rhs) }
  | .aluConst dst v => .ok { st with regs := setReg st.regs dst v }
  | .arrStore arr idx src =>
      let st1 := { st with hdrLoads := st.hdrLoads + 1 }
      match st.heap.hdrs arr with
      | none => .trap .missingOrDeadHeader
      | some hdr =>
          if hdr.live then
            let idxVal := evalIdx iv idx; let st2 := { st1 with boundsChecks := st1.boundsChecks + 1 }
            if 0 ≤ idxVal ∧ idxVal.toNat < hdr.len then
              .ok { st2 with heap := { st.heap with mem := writeMem st.heap.mem (elemAddr hdr.dataPtr idxVal.toNat) (st.regs src) } }
            else .trap .oobIndex
          else .trap .missingOrDeadHeader
  | .arrPushResize arr newPtr newLen newCap =>
      match st.heap.hdrs arr with
      | some hdr => if hdr.live then .ok { st with heap := { st.heap with hdrs := setHdr st.heap.hdrs arr (some ⟨newPtr, newLen, newCap, true⟩) } } else .trap .missingOrDeadHeader
      | none => .trap .missingOrDeadHeader
  | .arrFree arr =>
      match st.heap.hdrs arr with
      | some hdr => if hdr.live then .ok { st with heap := { st.heap with hdrs := setHdr st.heap.hdrs arr (some { hdr with live := false }) } } else .trap .missingOrDeadHeader
      | none => .trap .missingOrDeadHeader
  | .extCall _ => .trap .extCallTrap
def execBodyChecked (iv : Nat) : List LoopStmt → MachState → ExecResult
  | [], st => .ok st
  | s :: rest, st => match execStmtChecked iv s st with | .ok st' => execBodyChecked iv rest st' | .trap r => .trap r
def execLoopChecked (fuel iv limit step : Nat) (body : List LoopStmt) (st : MachState) : ExecResult :=
  match fuel with
  | 0 => .ok st
  | fuel' + 1 => if iv < limit then match execBodyChecked iv body st with | .ok st' => execLoopChecked fuel' (iv + step) limit step body st' | .trap r => .trap r else .ok st

/-! ## 3. LICM Non-Mutation Gate, Static Bounds Verifier & Hoisted Semantics -/
def isNonMutatingStmt : LoopStmt → Bool
  | .arrLoad _ _ _ | .arrLen _ _ | .aluAdd _ _ _ | .aluMul _ _ _ | .aluConst _ _ => true
  | .arrStore _ _ _ | .arrPushResize _ _ _ _ | .arrFree _ | .extCall _ => false
def isNonMutatingBody : List LoopStmt → Bool
  | [] => true
  | s :: rest => isNonMutatingStmt s && isNonMutatingBody rest
def IdxBoundsProved (start limit : Nat) (body : List LoopStmt) (target : ArrId) (arrLen : Nat) : Prop :=
  ∀ iv, start ≤ iv → iv < limit → ∀ dst idx, LoopStmt.arrLoad dst target idx ∈ body →
    0 ≤ evalIdx iv idx ∧ (evalIdx iv idx).toNat < arrLen
def checkIdxExprBounds (start limit arrLen : Nat) (idx : IdxExpr) : Bool :=
  if limit ≤ start then true
  else match idx with
    | .iv => decide (limit ≤ arrLen)
    | .ivOff k => decide (0 ≤ (start : Int) + k) && decide (((limit - 1 : Nat) : Int) + k < (arrLen : Int))
    | .ivScale s k => decide (0 ≤ ((start * s : Nat) : Int) + k) && decide ((((limit - 1) * s : Nat) : Int) + k < (arrLen : Int))
    | .const c => decide (0 ≤ c) && decide (c < (arrLen : Int))
def checkBodyBounds (start limit arrLen : Nat) (target : ArrId) : List LoopStmt → Bool
  | [] => true
  | .arrLoad _ arr idx :: rest => (if arr == target then checkIdxExprBounds start limit arrLen idx else true) && checkBodyBounds start limit arrLen target rest
  | _ :: rest => checkBodyBounds start limit arrLen target rest
def hoistStmt (target : ArrId) (dataPtr len : Nat) : LoopStmt → HoistedStmt
  | .arrLoad dst arr idx => if arr == target then .rawLoad dst dataPtr idx else .orig (.arrLoad dst arr idx)
  | .arrLen dst arr => if arr == target then .constLen dst len else .orig (.arrLen dst arr)
  | s => .orig s
def hoistBody (target : ArrId) (dataPtr len : Nat) (body : List LoopStmt) : List HoistedStmt := body.map (hoistStmt target dataPtr len)
def hoistMoreStmt (target : ArrId) (dataPtr len : Nat) : HoistedStmt → HoistedStmt
  | .orig s => hoistStmt target dataPtr len s
  | hs => hs
def hoistMoreBody (target : ArrId) (dataPtr len : Nat) (hbody : List HoistedStmt) : List HoistedStmt := hbody.map (hoistMoreStmt target dataPtr len)
def execStmtHoisted (iv : Nat) (hs : HoistedStmt) (st : MachState) : ExecResult :=
  match hs with
  | .orig s => execStmtChecked iv s st
  | .rawLoad dst dataPtr idx => .ok { st with regs := setReg st.regs dst (st.heap.mem (elemAddr dataPtr (evalIdx iv idx).toNat)) }
  | .constLen dst len => .ok { st with regs := setReg st.regs dst (len : Int) }
def execBodyHoisted (iv : Nat) : List HoistedStmt → MachState → ExecResult
  | [], st => .ok st
  | hs :: rest, st => match execStmtHoisted iv hs st with | .ok st' => execBodyHoisted iv rest st' | .trap r => .trap r
def execLoopHoisted (fuel iv limit step : Nat) (hbody : List HoistedStmt) (st : MachState) : ExecResult :=
  match fuel with
  | 0 => .ok st
  | fuel' + 1 => if iv < limit then match execBodyHoisted iv hbody st with | .ok st' => execLoopHoisted fuel' (iv + step) limit step hbody st' | .trap r => .trap r else .ok st
def runLicmHoisted (fuel : Nat) (spec : LoopSpec) (target : ArrId) (st : MachState) : ExecResult :=
  if spec.step > 0 && isNonMutatingBody spec.body then
    let stPre := { st with hdrLoads := st.hdrLoads + 1 }
    match st.heap.hdrs target with
    | some hdr =>
        if hdr.live && checkBodyBounds spec.start spec.limit hdr.len target spec.body then
          execLoopHoisted fuel spec.start spec.limit spec.step (hoistBody target hdr.dataPtr hdr.len spec.body) stPre
        else execLoopChecked fuel spec.start spec.limit spec.step spec.body st
    | none => execLoopChecked fuel spec.start spec.limit spec.step spec.body st
  else execLoopChecked fuel spec.start spec.limit spec.step spec.body st
def allAccessesTarget (target : ArrId) : List LoopStmt → Bool
  | [] => true
  | .arrLoad _ arr _ :: rest | .arrLen _ arr :: rest => (arr == target) && allAccessesTarget target rest
  | s :: rest => isNonMutatingStmt s && allAccessesTarget target rest

/-! ## 4. Machine-Checked Soundness Theorems -/
def StateEq (s1 s2 : MachState) : Prop := s1.regs = s2.regs ∧ s1.heap = s2.heap
def ResultEq : ExecResult → ExecResult → Prop
  | .ok s1, .ok s2 => StateEq s1 s2
  | .trap r1, .trap r2 => r1 = r2
  | _, _ => False
theorem nonMutating_stmt_preserves_heap (iv : Nat) (s : LoopStmt) (st st' : MachState)
    (hnm : isNonMutatingStmt s = true) (hex : execStmtChecked iv s st = .ok st') : st'.heap = st.heap := by
  cases s with
  | arrLoad _ arr _ =>
      simp only [execStmtChecked] at hex
      cases hhdr : st.heap.hdrs arr with
      | none => simp [hhdr] at hex
      | some hdr =>
          simp only [hhdr] at hex
          split at hex
          · split at hex <;> cases hex <;> rfl
          · cases hex
  | arrLen _ arr =>
      simp only [execStmtChecked] at hex
      cases hhdr : st.heap.hdrs arr with
      | none => simp [hhdr] at hex
      | some hdr => simp only [hhdr] at hex; split at hex <;> cases hex <;> rfl
  | aluAdd _ _ _ | aluMul _ _ _ | aluConst _ _ => simp [execStmtChecked] at hex; cases hex; rfl
  | arrStore _ _ _ | arrPushResize _ _ _ _ | arrFree _ | extCall _ => simp [isNonMutatingStmt] at hnm
theorem nonMutating_body_preserves_heap (iv : Nat) (body : List LoopStmt) (st st' : MachState)
    (hnm : isNonMutatingBody body = true) (hex : execBodyChecked iv body st = .ok st') : st'.heap = st.heap := by
  induction body generalizing st with
  | nil => simp [execBodyChecked] at hex; cases hex; rfl
  | cons s rest ih =>
      simp only [isNonMutatingBody, Bool.and_eq_true] at hnm; simp only [execBodyChecked] at hex
      cases hs : execStmtChecked iv s st with
      | trap _ => simp [hs] at hex
      | ok st1 => simp only [hs] at hex; rw [ih st1 hnm.2 hex, nonMutating_stmt_preserves_heap iv s st st1 hnm.1 hs]
theorem checkIdxExprBounds_sound (start limit arrLen iv : Nat) (idx : IdxExpr)
    (hge : start ≤ iv) (hlt : iv < limit) (hchk : checkIdxExprBounds start limit arrLen idx = true) :
    0 ≤ evalIdx iv idx ∧ (evalIdx iv idx).toNat < arrLen := by
  have hnotle : ¬ (limit ≤ start) := by omega
  simp only [checkIdxExprBounds, hnotle, ↓reduceIte] at hchk
  cases idx with
  | iv => simp only [decide_eq_true_eq] at hchk; simp only [evalIdx]; omega
  | ivOff k => simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; simp only [evalIdx]; omega
  | ivScale s k =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      have h1 : start * s ≤ iv * s := Nat.mul_le_mul_right s hge
      have h2 : iv * s ≤ (limit - 1) * s := Nat.mul_le_mul_right s (by omega)
      simp only [evalIdx]; omega
  | const c => simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; simp only [evalIdx]; omega
theorem checkBodyBounds_sound (start limit arrLen : Nat) (target : ArrId) (body : List LoopStmt)
    (hchk : checkBodyBounds start limit arrLen target body = true) : IdxBoundsProved start limit body target arrLen := by
  intro iv hge hlt dst idx hmem
  induction body with
  | nil => cases hmem
  | cons s rest ih =>
      cases hmem with
      | head => simp only [checkBodyBounds, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk; exact checkIdxExprBounds_sound start limit arrLen iv idx hge hlt hchk.1
      | tail _ hmem' =>
          cases s with
          | arrLoad _ _ _ => simp only [checkBodyBounds, Bool.and_eq_true] at hchk; exact ih hchk.2 hmem'
          | arrLen _ _ | aluAdd _ _ _ | aluMul _ _ _ | aluConst _ _ | arrStore _ _ _ | arrPushResize _ _ _ _ | arrFree _ | extCall _ => exact ih hchk hmem'
theorem hoistStmt_simulates_checked (iv : Nat) (target : ArrId) (hdr : FlatArrHeader)
    (s : LoopStmt) (stH stC : MachState) (heq : StateEq stH stC) (hnm : isNonMutatingStmt s = true)
    (hhdr : stC.heap.hdrs target = some hdr) (hlive : hdr.live = true)
    (hbnd : ∀ dst idx, s = .arrLoad dst target idx → 0 ≤ evalIdx iv idx ∧ (evalIdx iv idx).toNat < hdr.len) :
    ResultEq (execStmtHoisted iv (hoistStmt target hdr.dataPtr hdr.len s) stH) (execStmtChecked iv s stC) := by
  rcases heq with ⟨hregs, hheap⟩
  cases s with
  | arrLoad dst arr idx =>
      by_cases hEq : arr = target
      · subst hEq; have hb := hbnd dst idx rfl
        simp [hoistStmt, execStmtHoisted, execStmtChecked, hhdr, hlive, hb.1, hb.2, ResultEq, StateEq, hregs, hheap]
      · have hne : (arr == target) = false := beq_eq_false_iff_ne.mpr hEq
        simp only [hoistStmt, hne, Bool.false_eq_true, ↓reduceIte, execStmtHoisted, execStmtChecked, hheap, hregs]
        cases stC.heap.hdrs arr with
        | none => simp [ResultEq]
        | some h2 =>
            by_cases hl2 : h2.live
            · by_cases hb2 : 0 ≤ evalIdx iv idx ∧ (evalIdx iv idx).toNat < h2.len <;> simp [hl2, hb2, ResultEq, StateEq]
            · simp [hl2, ResultEq]
  | arrLen dst arr =>
      by_cases hEq : arr = target
      · subst hEq; simp [hoistStmt, execStmtHoisted, execStmtChecked, hhdr, hlive, ResultEq, StateEq, hregs, hheap]
      · have hne : (arr == target) = false := beq_eq_false_iff_ne.mpr hEq
        simp only [hoistStmt, hne, Bool.false_eq_true, ↓reduceIte, execStmtHoisted, execStmtChecked, hheap, hregs]
        cases stC.heap.hdrs arr with | none => simp [ResultEq] | some h2 => by_cases hl2 : h2.live <;> simp [hl2, ResultEq, StateEq]
  | aluAdd _ _ _ | aluMul _ _ _ | aluConst _ _ => simp [hoistStmt, execStmtHoisted, execStmtChecked, ResultEq, StateEq, hregs, hheap]
  | arrStore _ _ _ | arrPushResize _ _ _ _ | arrFree _ | extCall _ => simp [isNonMutatingStmt] at hnm
theorem hoistBody_simulates_checked (iv : Nat) (target : ArrId) (hdr : FlatArrHeader)
    (body : List LoopStmt) (stH stC : MachState) (heq : StateEq stH stC)
    (hnm : isNonMutatingBody body = true) (hhdr : stC.heap.hdrs target = some hdr) (hlive : hdr.live = true)
    (hbnd : ∀ dst idx, LoopStmt.arrLoad dst target idx ∈ body → 0 ≤ evalIdx iv idx ∧ (evalIdx iv idx).toNat < hdr.len) :
    ResultEq (execBodyHoisted iv (hoistBody target hdr.dataPtr hdr.len body) stH) (execBodyChecked iv body stC) := by
  induction body generalizing stH stC with
  | nil => simp [hoistBody, execBodyHoisted, execBodyChecked, ResultEq]; exact heq
  | cons s rest ih =>
      simp only [isNonMutatingBody, Bool.and_eq_true] at hnm; simp only [hoistBody, List.map, execBodyHoisted, execBodyChecked]
      have hstep := hoistStmt_simulates_checked iv target hdr s stH stC heq hnm.1 hhdr hlive (fun d i hs => hbnd d i (hs ▸ List.Mem.head _))
      cases hH : execStmtHoisted iv (hoistStmt target hdr.dataPtr hdr.len s) stH with
      | trap _ => cases hC : execStmtChecked iv s stC <;> simp_all [ResultEq]
      | ok stH1 =>
          cases hC : execStmtChecked iv s stC with
          | trap _ => simp [hH, hC, ResultEq] at hstep
          | ok stC1 =>
              simp only [hH, hC, ResultEq] at hstep
              exact ih stH1 stC1 hstep hnm.2 (by rw [nonMutating_stmt_preserves_heap iv s stC stC1 hnm.1 hC]; exact hhdr) (fun d i hm => hbnd d i (List.Mem.tail _ hm))
theorem execLoopHoisted_simulates_checked (fuel start iv limit step : Nat)
    (target : ArrId) (hdr : FlatArrHeader) (body : List LoopStmt) (stH stC : MachState)
    (hge : start ≤ iv) (heq : StateEq stH stC) (hnm : isNonMutatingBody body = true)
    (hhdr : stC.heap.hdrs target = some hdr) (hlive : hdr.live = true) (hbnd : IdxBoundsProved start limit body target hdr.len) :
    ResultEq (execLoopHoisted fuel iv limit step (hoistBody target hdr.dataPtr hdr.len body) stH) (execLoopChecked fuel iv limit step body stC) := by
  induction fuel generalizing iv stH stC with
  | zero => simp [execLoopHoisted, execLoopChecked, ResultEq]; exact heq
  | succ fuel' ih =>
      simp only [execLoopHoisted, execLoopChecked]
      by_cases hlt : iv < limit
      · simp only [hlt, ↓reduceIte]
        have hbody := hoistBody_simulates_checked iv target hdr body stH stC heq hnm hhdr hlive (fun d i hm => hbnd iv hge hlt d i hm)
        cases hH : execBodyHoisted iv (hoistBody target hdr.dataPtr hdr.len body) stH with
        | trap _ => cases hC : execBodyChecked iv body stC <;> simp_all [ResultEq]
        | ok stH1 =>
            cases hC : execBodyChecked iv body stC with
            | trap _ => simp [hH, hC, ResultEq] at hbody
            | ok stC1 =>
                simp only [hH, hC, ResultEq] at hbody
                exact ih (iv + step) stH1 stC1 (by omega) hbody (by rw [nonMutating_body_preserves_heap iv body stC stC1 hnm hC]; exact hhdr)
      · simp only [hlt, ↓reduceIte, ResultEq]; exact heq
/-- End-to-end LICM soundness: `runLicmHoisted` is observationally identical to `execLoopChecked`. -/
theorem licm_raw_flat_array_ptr_hoist_sound (fuel : Nat) (spec : LoopSpec) (target : ArrId) (st : MachState) :
    ResultEq (runLicmHoisted fuel spec target st) (execLoopChecked fuel spec.start spec.limit spec.step spec.body st) := by
  unfold runLicmHoisted
  by_cases hgate : spec.step > 0 ∧ isNonMutatingBody spec.body = true
  · have hcond : (decide (spec.step > 0) && isNonMutatingBody spec.body) = true := by simp [hgate.1, hgate.2]
    simp only [hcond, ↓reduceIte]
    cases hhdr : st.heap.hdrs target with
    | none => cases execLoopChecked fuel spec.start spec.limit spec.step spec.body st <;> simp [ResultEq, StateEq]
    | some hdr =>
        by_cases hok : hdr.live = true ∧ checkBodyBounds spec.start spec.limit hdr.len target spec.body = true
        · have hc2 : (hdr.live && checkBodyBounds spec.start spec.limit hdr.len target spec.body) = true := by simp [hok.1, hok.2]
          simp only [hc2, ↓reduceIte]
          exact execLoopHoisted_simulates_checked fuel spec.start spec.start spec.limit spec.step target hdr spec.body
            { st with hdrLoads := st.hdrLoads + 1 } st (Nat.le_refl _) ⟨rfl, rfl⟩ hgate.2 hhdr hok.1
            (checkBodyBounds_sound spec.start spec.limit hdr.len target spec.body hok.2)
        · have hc2 : (hdr.live && checkBodyBounds spec.start spec.limit hdr.len target spec.body) = false := by
            cases hl : hdr.live <;> cases hb : checkBodyBounds spec.start spec.limit hdr.len target spec.body <;> simp_all
          simp only [hc2, Bool.false_eq_true, ↓reduceIte]; cases execLoopChecked fuel spec.start spec.limit spec.step spec.body st <;> simp [ResultEq, StateEq]
  · have hcond : (decide (spec.step > 0) && isNonMutatingBody spec.body) = false := by
      cases hs : decide (spec.step > 0) <;> cases hn : isNonMutatingBody spec.body <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]; cases execLoopChecked fuel spec.start spec.limit spec.step spec.body st <;> simp [ResultEq, StateEq]
/-- Trap-freedom & zero per-iteration header/bounds overhead when all accesses target `target`. -/
theorem hoistBody_all_target_zero_overhead (iv : Nat) (target : ArrId) (hdr : FlatArrHeader)
    (body : List LoopStmt) (st : MachState) (hall : allAccessesTarget target body = true) :
    ∃ st', execBodyHoisted iv (hoistBody target hdr.dataPtr hdr.len body) st = .ok st' ∧
           st'.heap = st.heap ∧ st'.hdrLoads = st.hdrLoads ∧ st'.boundsChecks = st.boundsChecks := by
  induction body generalizing st with
  | nil => exact ⟨st, rfl, rfl, rfl, rfl⟩
  | cons s rest ih =>
      cases s with
      | arrLoad _ arr _ | arrLen _ arr =>
          simp only [allAccessesTarget, Bool.and_eq_true, beq_iff_eq] at hall; rcases hall with ⟨rfl, hrest⟩
          simp only [hoistBody, List.map, hoistStmt, beq_self_eq_true, ↓reduceIte, execBodyHoisted, execStmtHoisted]; exact ih _ hrest
      | aluAdd _ _ _ | aluMul _ _ _ | aluConst _ _ =>
          simp only [allAccessesTarget, isNonMutatingStmt, Bool.true_and] at hall
          simp only [hoistBody, List.map, hoistStmt, execBodyHoisted, execStmtHoisted, execStmtChecked]; exact ih _ hall
      | arrStore _ _ _ | arrPushResize _ _ _ _ | arrFree _ | extCall _ => simp [allAccessesTarget, isNonMutatingStmt] at hall
theorem execLoopHoisted_zero_checks (fuel iv limit step : Nat)
    (target : ArrId) (hdr : FlatArrHeader) (body : List LoopStmt) (st : MachState) (hall : allAccessesTarget target body = true) :
    ∃ st', execLoopHoisted fuel iv limit step (hoistBody target hdr.dataPtr hdr.len body) st = .ok st' ∧
           st'.heap = st.heap ∧ st'.hdrLoads = st.hdrLoads ∧ st'.boundsChecks = st.boundsChecks := by
  induction fuel generalizing iv st with
  | zero => exact ⟨st, rfl, rfl, rfl, rfl⟩
  | succ fuel' ih =>
      simp only [execLoopHoisted]
      by_cases hlt : iv < limit
      · simp only [hlt, ↓reduceIte]; obtain ⟨st1, h1, hh1, hl1, hb1⟩ := hoistBody_all_target_zero_overhead iv target hdr body st hall
        rw [h1]; obtain ⟨st2, h2, hh2, hl2, hb2⟩ := ih (iv + step) st1; exact ⟨st2, h2, by rw [hh2, hh1], by rw [hl2, hl1], by rw [hb2, hb1]⟩
      · simp only [hlt, ↓reduceIte]; exact ⟨st, rfl, rfl, rfl, rfl⟩
/-- Composable two-array LICM hoisting: hoisting `arrA` then `arrB` simulates checked execution. -/
theorem hoistMoreBody_sim_checked (iv : Nat) (arrA arrB : ArrId) (hA hB : FlatArrHeader)
    (body : List LoopStmt) (stH stC : MachState) (heq : StateEq stH stC) (hnm : isNonMutatingBody body = true)
    (h1 : stC.heap.hdrs arrA = some hA) (hl1 : hA.live = true) (h2 : stC.heap.hdrs arrB = some hB) (hl2 : hB.live = true)
    (hbA : ∀ dst idx, LoopStmt.arrLoad dst arrA idx ∈ body → 0 ≤ evalIdx iv idx ∧ (evalIdx iv idx).toNat < hA.len)
    (hbB : ∀ dst idx, LoopStmt.arrLoad dst arrB idx ∈ body → 0 ≤ evalIdx iv idx ∧ (evalIdx iv idx).toNat < hB.len) :
    ResultEq (execBodyHoisted iv (hoistMoreBody arrB hB.dataPtr hB.len (hoistBody arrA hA.dataPtr hA.len body)) stH) (execBodyChecked iv body stC) := by
  induction body generalizing stH stC with
  | nil => simp [hoistMoreBody, hoistBody, execBodyHoisted, execBodyChecked, ResultEq]; exact heq
  | cons s rest ih =>
      simp only [isNonMutatingBody, Bool.and_eq_true] at hnm; simp only [hoistMoreBody, hoistBody, List.map, execBodyHoisted, execBodyChecked]
      have hstep : ResultEq (execStmtHoisted iv (hoistMoreStmt arrB hB.dataPtr hB.len (hoistStmt arrA hA.dataPtr hA.len s)) stH) (execStmtChecked iv s stC) := by
        cases s with
        | arrLoad dst arr idx =>
            by_cases hEqA : arr = arrA
            · subst hEqA; have hb := hbA dst idx (List.Mem.head _)
              simp [hoistStmt, hoistMoreStmt, execStmtHoisted, execStmtChecked, h1, hl1, hb.1, hb.2, ResultEq, StateEq, heq.1, heq.2]
            · have hneA : (arr == arrA) = false := beq_eq_false_iff_ne.mpr hEqA
              simp only [hoistStmt, hneA, Bool.false_eq_true, ↓reduceIte, hoistMoreStmt]
              exact hoistStmt_simulates_checked iv arrB hB (.arrLoad dst arr idx) stH stC heq rfl h2 hl2 (fun _ _ hs => by cases hs; exact hbB dst idx (List.Mem.head _))
        | arrLen dst arr =>
            by_cases hEqA : arr = arrA
            · subst hEqA; simp [hoistStmt, hoistMoreStmt, execStmtHoisted, execStmtChecked, h1, hl1, ResultEq, StateEq, heq.1, heq.2]
            · have hneA : (arr == arrA) = false := beq_eq_false_iff_ne.mpr hEqA
              simp only [hoistStmt, hneA, Bool.false_eq_true, ↓reduceIte, hoistMoreStmt]
              exact hoistStmt_simulates_checked iv arrB hB (.arrLen dst arr) stH stC heq rfl h2 hl2 (fun _ _ hs => by cases hs)
        | aluAdd _ _ _ | aluMul _ _ _ | aluConst _ _ => simp [hoistStmt, hoistMoreStmt, execStmtHoisted, execStmtChecked, ResultEq, StateEq, heq.1, heq.2]
        | arrStore _ _ _ | arrPushResize _ _ _ _ | arrFree _ | extCall _ => simp [isNonMutatingStmt] at hnm
      cases hH : execStmtHoisted iv (hoistMoreStmt arrB hB.dataPtr hB.len (hoistStmt arrA hA.dataPtr hA.len s)) stH with
      | trap _ => cases hC : execStmtChecked iv s stC <;> simp_all [ResultEq]
      | ok stH1 =>
          cases hC : execStmtChecked iv s stC with
          | trap _ => simp [hH, hC, ResultEq] at hstep
          | ok stC1 =>
              simp only [hH, hC, ResultEq] at hstep; have hh := nonMutating_stmt_preserves_heap iv s stC stC1 hnm.1 hC
              exact ih stH1 stC1 hstep hnm.2 (by rw [hh]; exact h1) (by rw [hh]; exact h2) (fun d i hm => hbA d i (List.Mem.tail _ hm)) (fun d i hm => hbB d i (List.Mem.tail _ hm))

/-! ## 5. Executable Counterexample Refutations (CE1–CE4) & Concrete Witnesses (`decide`) -/
private def sampleMem : FlatMem := fun a =>
  if a == 100 then 10 else if a == 108 then 20 else if a == 116 then 30 else if a == 124 then 40 else
  if a == 200 then 2 else if a == 208 then 3 else if a == 216 then 4 else if a == 224 then 5 else 777
private def mkState (hdrs : ArrId → Option FlatArrHeader) : MachState := ⟨fun _ => 0, ⟨hdrs, sampleMem⟩, 0, 0⟩
private def getReg0 : ExecResult → Option Int | .ok st => some (st.regs 0) | .trap _ => none
private def getCounters : ExecResult → Option (Nat × Nat) | .ok st => some (st.hdrLoads, st.boundsChecks) | .trap _ => none
theorem ce1_resize_invalidates_hoisted_ptr :
    let body : List LoopStmt := [.arrLoad 1 0 .iv, .aluAdd 0 0 1, .arrPushResize 0 200 4 8]
    let st0 := mkState (fun id => if id == 0 then some ⟨100, 4, 4, true⟩ else none)
    isNonMutatingBody body = false ∧ getReg0 (execLoopHoisted 2 0 2 1 (hoistBody 0 100 4 body) st0) ≠ getReg0 (execLoopChecked 2 0 2 1 body st0) := by decide
theorem ce2_free_invalidates_hoisted_ptr :
    let body : List LoopStmt := [.arrFree 0, .arrLoad 1 0 .iv, .aluAdd 0 0 1]
    let st0 := mkState (fun id => if id == 0 then some ⟨100, 4, 4, true⟩ else none)
    isNonMutatingBody body = false ∧ getReg0 (execLoopHoisted 1 0 1 1 (hoistBody 0 100 4 body) st0) ≠ getReg0 (execLoopChecked 1 0 1 1 body st0) := by decide
theorem ce3_oob_index_breaks_unchecked_hoist :
    let body : List LoopStmt := [.arrLoad 1 0 .iv, .aluAdd 0 0 1]
    let st0 := mkState (fun id => if id == 0 then some ⟨100, 4, 4, true⟩ else none)
    checkBodyBounds 0 5 4 0 body = false ∧ getReg0 (execLoopHoisted 5 0 5 1 (hoistBody 0 100 4 body) st0) ≠ getReg0 (execLoopChecked 5 0 5 1 body st0) := by decide
theorem ce4_negative_offset_rejected :
    let body : List LoopStmt := [.arrLoad 1 0 (.ivOff (-1)), .aluAdd 0 0 1]
    let st0 := mkState (fun id => if id == 0 then some ⟨100, 4, 4, true⟩ else none)
    checkBodyBounds 0 4 4 0 body = false ∧ getReg0 (execLoopHoisted 4 0 4 1 (hoistBody 0 100 4 body) st0) ≠ getReg0 (execLoopChecked 4 0 4 1 body st0) := by decide
theorem witness1_sum_reduction_exact_and_zero_checks :
    let spec : LoopSpec := ⟨0, 4, 1, [.arrLoad 1 0 .iv, .aluAdd 0 0 1]⟩
    let st0 := mkState (fun id => if id == 0 then some ⟨100, 4, 4, true⟩ else none)
    getReg0 (runLicmHoisted 4 spec 0 st0) = some 100 ∧ getReg0 (execLoopChecked 4 0 4 1 spec.body st0) = some 100 ∧
    getCounters (runLicmHoisted 4 spec 0 st0) = some (1, 0) ∧ getCounters (execLoopChecked 4 0 4 1 spec.body st0) = some (4, 4) := by decide
theorem witness2_strided_stencil_and_len_hoist :
    let spec : LoopSpec := ⟨0, 2, 1, [.arrLoad 1 0 (.ivScale 2 1), .arrLen 2 0, .aluAdd 1 1 2, .aluAdd 0 0 1]⟩
    let st0 := mkState (fun id => if id == 0 then some ⟨100, 4, 4, true⟩ else none)
    getReg0 (runLicmHoisted 2 spec 0 st0) = some 68 ∧ getReg0 (execLoopChecked 2 0 2 1 spec.body st0) = some 68 ∧
    getCounters (runLicmHoisted 2 spec 0 st0) = some (1, 0) ∧ getCounters (execLoopChecked 2 0 2 1 spec.body st0) = some (4, 2) := by decide
theorem witness3_dot_product_two_arrays_hoist :
    let body : List LoopStmt := [.arrLoad 1 0 .iv, .arrLoad 2 1 .iv, .aluMul 3 1 2, .aluAdd 0 0 3]
    let st0 := mkState (fun id => if id == 0 then some ⟨100, 4, 4, true⟩ else if id == 1 then some ⟨200, 4, 4, true⟩ else none)
    let hbody := hoistMoreBody 1 200 4 (hoistBody 0 100 4 body)
    getReg0 (execLoopHoisted 4 0 4 1 hbody st0) = some 400 ∧ getReg0 (execLoopChecked 4 0 4 1 body st0) = some 400 ∧
    getCounters (execLoopHoisted 4 0 4 1 hbody st0) = some (0, 0) ∧ getCounters (execLoopChecked 4 0 4 1 body st0) = some (8, 8) := by decide

/-! ## 6. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/
/-- info: 'LicmFlatArrPtr.nonMutating_body_preserves_heap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nonMutating_body_preserves_heap
/-- info: 'LicmFlatArrPtr.checkBodyBounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkBodyBounds_sound
/-- info: 'LicmFlatArrPtr.hoistBody_simulates_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hoistBody_simulates_checked
/-- info: 'LicmFlatArrPtr.licm_raw_flat_array_ptr_hoist_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms licm_raw_flat_array_ptr_hoist_sound
/-- info: 'LicmFlatArrPtr.execLoopHoisted_zero_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms execLoopHoisted_zero_checks
/-- info: 'LicmFlatArrPtr.hoistMoreBody_sim_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hoistMoreBody_sim_checked

end LicmFlatArrPtr
