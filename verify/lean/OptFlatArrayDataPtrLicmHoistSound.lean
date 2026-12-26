/-
  Wave 75 — Zero-Trust Soundness of Beyond-Perceus Loop-Invariant Flat-Array Data-Pointer
  and Length Hoisting under Zed's Zero-Aliasing Immutability.

  Formalizes and proves that hoisting `S1Arr` `data_ptr` (offset +16) and `len` (offset +0)
  header loads out of any loop (including conditional / early-exit loops and loops that mutate
  other disjoint arrays) containing no mutating stores or mutating calls targeting that array
  preserves:
    1. Exact `arr[i]` read-value traces across all iterations (`readLog` equality),
    2. Exact register-file, heap, and trap-outcome equivalence between unoptimized per-iteration
       reloads and LICM-hoisted loops,
    3. Exact per-element memory invariance (`arr[i]` unchanged from loop entry to loop exit),
    4. Header-load elimination (at most 1 preheader load for the hoisted array vs. per-iteration
       header loads in the unoptimized loop), and
    5. Compositional multi-array hoisting (hoisting multiple read-only arrays while mutating
       a disjoint destination array).

  Models exact `rt_shim.c` `S1Arr` ABI offsets (`meta:-8`, `len:+0`, `cap:+8`, `data:+16`,
  stride 8 bytes, `(meta & 16392) == 16384` flat no-RC tag), `@cryptosafe` secret-taint
  rejection, zero-aliasing buffer disjointness, and negative-control counterexamples (CE1-CE6)
  proving that dropping any precondition breaks soundness.
-/

namespace OptFlatArrayDataPtrLicmHoistSound

/-! ## 1. Beyond-Perceus `S1Arr` ABI Layout, Zero-Aliasing Heap & Flat Memory -/

abbrev ArrId := Nat
abbrev RegId := Nat
abbrev ByteAddr := Nat
abbrev WordVal := Int
abbrev CalleeId := Nat

def s1ArrMetaOffset : Int := -8
def s1ArrLenOffset : Nat := 0
def s1ArrCapOffset : Nat := 8
def s1ArrDataOffset : Nat := 16
def s1ArrElemStride : Nat := 8

/-- Bitmask `0x4008` (`16392`): bit 14 = flat-array tag, bit 3 = `elem_rc != 0`. -/
def s1ArrFlatMask : Nat := 16392

/-- Expected masked value `0x4000` (`16384`): flat array with `elem_rc == 0`. -/
def s1ArrFlatNoRcTag : Nat := 16384

def isFlatNoRcMeta (metaWord : Nat) : Bool :=
  (metaWord &&& s1ArrFlatMask) == s1ArrFlatNoRcTag

def elemAddr (dataPtr idx : Nat) : ByteAddr :=
  dataPtr + idx * s1ArrElemStride

structure S1ArrHeader where
  metaWord : Nat
  len : Nat
  cap : Nat
  dataPtr : ByteAddr
  live : Bool
  isSecret : Bool
  deriving DecidableEq, Repr

/-- Fail-closed preheader eligibility check matching `ir_opt_flat_arr_hoist.zed`. -/
def S1ArrHeader.isHoistable (h : S1ArrHeader) : Bool :=
  h.live && isFlatNoRcMeta h.metaWord && !h.isSecret && decide (h.len ≤ h.cap)

abbrev RegFile := RegId → WordVal
abbrev FlatMem := ByteAddr → WordVal

structure Heap where
  hdrs : ArrId → Option S1ArrHeader
  mem : FlatMem

def setReg (r : RegFile) (dst : RegId) (v : WordVal) : RegFile :=
  fun x => if x == dst then v else r x

def writeMem (m : FlatMem) (addr : ByteAddr) (v : WordVal) : FlatMem :=
  fun a => if a == addr then v else m a

def setHdr (hs : ArrId → Option S1ArrHeader) (id : ArrId) (h : Option S1ArrHeader) :
    ArrId → Option S1ArrHeader :=
  fun x => if x == id then h else hs x

/-- Two byte intervals `[p1, p1 + c1 * 8)` and `[p2, p2 + c2 * 8)` are non-overlapping. -/
def DisjointRanges (p1 c1 p2 c2 : Nat) : Prop :=
  p1 + c1 * s1ArrElemStride ≤ p2 ∨ p2 + c2 * s1ArrElemStride ≤ p1

theorem disjointRanges_symm {p1 c1 p2 c2 : Nat}
    (h : DisjointRanges p1 c1 p2 c2) : DisjointRanges p2 c2 p1 c1 := by
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

theorem disjointRanges_elemAddr_ne {p1 c1 p2 c2 i j : Nat}
    (hdisj : DisjointRanges p1 c1 p2 c2)
    (hi : i < c1) (hj : j < c2) :
    elemAddr p1 i ≠ elemAddr p2 j := by
  intro heq
  unfold DisjointRanges s1ArrElemStride at hdisj
  change p1 + i * 8 = p2 + j * 8 at heq
  cases hdisj with
  | inl h1 => omega
  | inr h2 => omega

/-- Global Zed zero-aliasing heap invariant: every live array has `len ≤ cap`, and distinct
    live arrays have pairwise disjoint backing buffers. -/
def ZeroAliasHeap (hp : Heap) : Prop :=
  (∀ (a : ArrId) (ha : S1ArrHeader), hp.hdrs a = some ha → ha.live = true → ha.len ≤ ha.cap) ∧
  (∀ (a b : ArrId) (ha hb : S1ArrHeader),
    a ≠ b →
    hp.hdrs a = some ha →
    hp.hdrs b = some hb →
    ha.live = true →
    hb.live = true →
    DisjointRanges ha.dataPtr ha.cap hb.dataPtr hb.cap)

/-- Target-scoped zero-aliasing invariant: `target` is live, hoistable, and every other live
    array `b ≠ target` has `hb.len ≤ hb.cap` and a backing buffer disjoint from `target`. -/
def TargetZeroAlias (target : ArrId) (h0 : S1ArrHeader) (hp : Heap) : Prop :=
  hp.hdrs target = some h0 ∧
  h0.isHoistable = true ∧
  (∀ (b : ArrId) (hb : S1ArrHeader),
    b ≠ target →
    hp.hdrs b = some hb →
    hb.live = true →
    hb.len ≤ hb.cap ∧ DisjointRanges h0.dataPtr h0.cap hb.dataPtr hb.cap)

theorem isHoistable_len_le_cap {h : S1ArrHeader} (hh : h.isHoistable = true) :
    h.len ≤ h.cap := by
  simp only [S1ArrHeader.isHoistable, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact hh.2

theorem isHoistable_live {h : S1ArrHeader} (hh : h.isHoistable = true) :
    h.live = true := by
  simp only [S1ArrHeader.isHoistable, Bool.and_eq_true] at hh
  exact hh.1.1.1

theorem zeroAliasHeap_implies_targetZeroAlias
    {hp : Heap} {target : ArrId} {h0 : S1ArrHeader}
    (hza : ZeroAliasHeap hp)
    (hhdr : hp.hdrs target = some h0)
    (hhoist : h0.isHoistable = true) :
    TargetZeroAlias target h0 hp := by
  refine ⟨hhdr, hhoist, ?_⟩
  intro b hb hne hbh hblive
  exact ⟨hza.1 b hb hbh hblive,
         hza.2 target b h0 hb hne.symm hhdr hbh (isHoistable_live hhoist) hblive⟩

/-! ## 2. Loop IR, Read-Value Trace & Dual Operational Semantics -/

/-- A single observed `arr[idx] -> val` read event recorded during execution. -/
structure ReadEvent where
  arr : ArrId
  idx : Nat
  val : WordVal
  deriving DecidableEq, Repr

/-- Loop body IR capturing flat-array reads/length queries, mutating stores/resizes/frees,
    read-only helpers, mutating calls with explicit array arguments, opaque indirect calls,
    and scalar ALU operations. -/
inductive IrOp where
  | arrRead (dst : RegId) (arr : ArrId) (idxReg : RegId)
  | arrLen (dst : RegId) (arr : ArrId)
  | arrStore (arr : ArrId) (idxReg : RegId) (valReg : RegId)
  | arrResize (arr : ArrId) (newPtr : ByteAddr) (newLen newCap : Nat)
  | arrFree (arr : ArrId)
  | roCall (dst : RegId) (callee : CalleeId) (args : List ArrId)
  | mutCall (callee : CalleeId) (args : List ArrId) (targetArg : ArrId)
      (newPtr : ByteAddr) (newLen newCap : Nat) (writeIdx : Nat) (writeVal : WordVal)
  | indirectCall (mutArr : ArrId) (newPtr : ByteAddr) (newLen newCap : Nat)
  | aluAdd (dst lhs rhs : RegId)
  | aluSub (dst lhs rhs : RegId)
  | aluMul (dst lhs rhs : RegId)
  | aluConst (dst : RegId) (imm : WordVal)
  deriving DecidableEq, Repr

/-- Hoisted IR instruction: replaces `arrRead`/`arrLen` of a hoisted array with direct
    `hoistedDataPtr`/`hoistedLen` accesses without reloading the array header. -/
inductive HoistedOp where
  | orig (op : IrOp)
  | hoistedArrRead (dst : RegId) (arr : ArrId) (dataPtr : ByteAddr) (len : Nat) (idxReg : RegId)
  | hoistedArrLen (dst : RegId) (len : Nat)
  deriving DecidableEq, Repr

inductive TrapReason where
  | missingOrDeadHeader
  | oobIndex
  | invalidResize
  deriving DecidableEq, Repr

structure MachState where
  regs : RegFile
  heap : Heap
  readLog : List ReadEvent
  targetHdrLoads : Nat

inductive ExecResult where
  | ok (st : MachState)
  | trap (reason : TrapReason)

/-- Deterministic pure summary value for read-only helper calls (`s1_arr_len`, `s1_rc_dup`, etc.). -/
def evalRoCall (callee : CalleeId) (args : List ArrId) (hp : Heap) : WordVal :=
  match args with
  | [] => (callee : WordVal)
  | a :: _ =>
      match hp.hdrs a with
      | some h => if h.live then (h.len : WordVal) + (callee : WordVal) else (callee : WordVal)
      | none => (callee : WordVal)

/-- Unoptimized per-iteration semantics: every `arrRead` and `arrLen` reloads the header
    from `st.heap.hdrs arr` (incrementing `targetHdrLoads` when `arr == tracked`). -/
def execOpOrig (tracked : ArrId) (op : IrOp) (st : MachState) : ExecResult :=
  match op with
  | .arrRead dst arr idxReg =>
      let loads := if arr == tracked then st.targetHdrLoads + 1 else st.targetHdrLoads
      match st.heap.hdrs arr with
      | none => .trap .missingOrDeadHeader
      | some h =>
          if h.live then
            let idxVal := st.regs idxReg
            if 0 ≤ idxVal ∧ idxVal.toNat < h.len then
              let i := idxVal.toNat
              let v := st.heap.mem (elemAddr h.dataPtr i)
              .ok { st with
                regs := setReg st.regs dst v
                readLog := st.readLog ++ [⟨arr, i, v⟩]
                targetHdrLoads := loads }
            else
              .trap .oobIndex
          else
            .trap .missingOrDeadHeader
  | .arrLen dst arr =>
      let loads := if arr == tracked then st.targetHdrLoads + 1 else st.targetHdrLoads
      match st.heap.hdrs arr with
      | none => .trap .missingOrDeadHeader
      | some h =>
          if h.live then
            .ok { st with
              regs := setReg st.regs dst (h.len : WordVal)
              targetHdrLoads := loads }
          else
            .trap .missingOrDeadHeader
  | .arrStore arr idxReg valReg =>
      match st.heap.hdrs arr with
      | none => .trap .missingOrDeadHeader
      | some h =>
          if h.live then
            let idxVal := st.regs idxReg
            if 0 ≤ idxVal ∧ idxVal.toNat < h.len then
              let addr := elemAddr h.dataPtr idxVal.toNat
              .ok { st with
                heap := { st.heap with mem := writeMem st.heap.mem addr (st.regs valReg) } }
            else
              .trap .oobIndex
          else
            .trap .missingOrDeadHeader
  | .arrResize arr newPtr newLen newCap =>
      match st.heap.hdrs arr with
      | none => .trap .missingOrDeadHeader
      | some h =>
          if h.live then
            if newLen ≤ newCap then
              let h' : S1ArrHeader := { h with dataPtr := newPtr, len := newLen, cap := newCap }
              .ok { st with heap := { st.heap with hdrs := setHdr st.heap.hdrs arr (some h') } }
            else
              .trap .invalidResize
          else
            .trap .missingOrDeadHeader
  | .arrFree arr =>
      match st.heap.hdrs arr with
      | none => .trap .missingOrDeadHeader
      | some h =>
          if h.live then
            let h' : S1ArrHeader := { h with live := false }
            .ok { st with heap := { st.heap with hdrs := setHdr st.heap.hdrs arr (some h') } }
          else
            .trap .missingOrDeadHeader
  | .roCall dst callee args =>
      let v := evalRoCall callee args st.heap
      .ok { st with regs := setReg st.regs dst v }
  | .mutCall _callee args targetArg newPtr newLen newCap writeIdx writeVal =>
      if args.contains targetArg then
        match st.heap.hdrs targetArg with
        | none => .trap .missingOrDeadHeader
        | some h =>
            if h.live then
              if newLen ≤ newCap then
                let h' : S1ArrHeader := { h with dataPtr := newPtr, len := newLen, cap := newCap }
                let m' :=
                  if writeIdx < newLen then
                    writeMem st.heap.mem (elemAddr newPtr writeIdx) writeVal
                  else
                    st.heap.mem
                .ok { st with
                  heap := { hdrs := setHdr st.heap.hdrs targetArg (some h'), mem := m' } }
              else
                .trap .invalidResize
            else
              .trap .missingOrDeadHeader
      else
        .ok st
  | .indirectCall mutArr newPtr newLen newCap =>
      match st.heap.hdrs mutArr with
      | none => .ok st
      | some h =>
          if h.live && decide (newLen ≤ newCap) then
            let h' : S1ArrHeader := { h with dataPtr := newPtr, len := newLen, cap := newCap }
            .ok { st with heap := { st.heap with hdrs := setHdr st.heap.hdrs mutArr (some h') } }
          else
            .ok st
  | .aluAdd dst lhs rhs =>
      .ok { st with regs := setReg st.regs dst (st.regs lhs + st.regs rhs) }
  | .aluSub dst lhs rhs =>
      .ok { st with regs := setReg st.regs dst (st.regs lhs - st.regs rhs) }
  | .aluMul dst lhs rhs =>
      .ok { st with regs := setReg st.regs dst (st.regs lhs * st.regs rhs) }
  | .aluConst dst imm =>
      .ok { st with regs := setReg st.regs dst imm }

/-- Hoisted execution semantics: `hoistedArrRead` and `hoistedArrLen` use the preheader-loaded
    `(dataPtr, len)` directly with ZERO additional header loads. -/
def execOpHoisted (tracked : ArrId) (op : HoistedOp) (st : MachState) : ExecResult :=
  match op with
  | .orig inner => execOpOrig tracked inner st
  | .hoistedArrRead dst arr dataPtr len idxReg =>
      let idxVal := st.regs idxReg
      if 0 ≤ idxVal ∧ idxVal.toNat < len then
        let i := idxVal.toNat
        let v := st.heap.mem (elemAddr dataPtr i)
        .ok { st with
          regs := setReg st.regs dst v
          readLog := st.readLog ++ [⟨arr, i, v⟩] }
      else
        .trap .oobIndex
  | .hoistedArrLen dst len =>
      .ok { st with regs := setReg st.regs dst (len : WordVal) }

def execBodyOrig (tracked : ArrId) : List IrOp → MachState → ExecResult
  | [], st => .ok st
  | op :: rest, st =>
      match execOpOrig tracked op st with
      | .ok st' => execBodyOrig tracked rest st'
      | .trap r => .trap r

def execBodyHoisted (tracked : ArrId) : List HoistedOp → MachState → ExecResult
  | [], st => .ok st
  | op :: rest, st =>
      match execOpHoisted tracked op st with
      | .ok st' => execBodyHoisted tracked rest st'
      | .trap r => .trap r

/-- General conditional loop execution (bounded by `fuel` iterations) supporting arbitrary
    loop exit conditions `cond : RegFile → Bool` (counted loops, while loops, early exits). -/
def execLoopOrig (tracked : ArrId) (cond : RegFile → Bool) (body : List IrOp) :
    Nat → MachState → ExecResult
  | 0, st => .ok st
  | fuel + 1, st =>
      if cond st.regs then
        match execBodyOrig tracked body st with
        | .ok st' => execLoopOrig tracked cond body fuel st'
        | .trap r => .trap r
      else
        .ok st

def execLoopHoisted (tracked : ArrId) (cond : RegFile → Bool) (body : List HoistedOp) :
    Nat → MachState → ExecResult
  | 0, st => .ok st
  | fuel + 1, st =>
      if cond st.regs then
        match execBodyHoisted tracked body st with
        | .ok st' => execLoopHoisted tracked cond body fuel st'
        | .trap r => .trap r
      else
        .ok st

/-! ## 3. LICM Gate, Hoisting Transform & Allocator Disjointness Precondition -/

/-- Decidable LICM read-only gate for `target` matching `arr_ro_lp` in `ir_opt_flat_arr_hoist.zed`:
    forbids any mutating store, resize, free, mutating call receiving `target`, or opaque
    indirect call, while allowing reads/length queries on `target` and mutations to other
    disjoint arrays. -/
def opPreservesTarget (target : ArrId) : IrOp → Bool
  | .arrRead _ _ _ => true
  | .arrLen _ _ => true
  | .arrStore arr _ _ => arr != target
  | .arrResize arr _ _ _ => arr != target
  | .arrFree arr => arr != target
  | .roCall _ _ _ => true
  | .mutCall _ args _ _ _ _ _ _ => !(args.contains target)
  | .indirectCall _ _ _ _ => false
  | .aluAdd _ _ _ => true
  | .aluSub _ _ _ => true
  | .aluMul _ _ _ => true
  | .aluConst _ _ => true

def bodyPreservesTarget (target : ArrId) (body : List IrOp) : Bool :=
  body.all (opPreservesTarget target)

/-- Allocator freshness invariant: any reallocation of another array inside the loop allocates
    a buffer disjoint from `target`'s live backing buffer. -/
def OpFreshDisjoint (h0 : S1ArrHeader) : IrOp → Prop
  | .arrResize _ newPtr _ newCap => DisjointRanges h0.dataPtr h0.cap newPtr newCap
  | .mutCall _ _ _ newPtr _ newCap _ _ => DisjointRanges h0.dataPtr h0.cap newPtr newCap
  | _ => True

def BodyFreshDisjoint (h0 : S1ArrHeader) (body : List IrOp) : Prop :=
  ∀ op, op ∈ body → OpFreshDisjoint h0 op

/-- Rewrites every `arrRead`/`arrLen` of `target` in `body` to use the hoisted `(dataPtr, len)`. -/
def hoistOp (target : ArrId) (dataPtr : ByteAddr) (len : Nat) : IrOp → HoistedOp
  | .arrRead dst arr idxReg =>
      if arr == target then .hoistedArrRead dst arr dataPtr len idxReg
      else .orig (.arrRead dst arr idxReg)
  | .arrLen dst arr =>
      if arr == target then .hoistedArrLen dst len
      else .orig (.arrLen dst arr)
  | other => .orig other

def hoistBody (target : ArrId) (dataPtr : ByteAddr) (len : Nat) (body : List IrOp) :
    List HoistedOp :=
  body.map (hoistOp target dataPtr len)

/-- Compositional hoisting: hoist an additional target array from an already-hoisted body. -/
def hoistMoreOp (target : ArrId) (dataPtr : ByteAddr) (len : Nat) : HoistedOp → HoistedOp
  | .orig inner => hoistOp target dataPtr len inner
  | alreadyHoisted => alreadyHoisted

def hoistMoreBody (target : ArrId) (dataPtr : ByteAddr) (len : Nat) (body : List HoistedOp) :
    List HoistedOp :=
  body.map (hoistMoreOp target dataPtr len)

/-- Complete LICM pass execution: checks `bodyPreservesTarget` and preheader header
    `isHoistable`; if eligible, loads `(dataPtr, len)` ONCE in the preheader (counting 1
    header load) and executes the hoisted loop; otherwise falls back to `execLoopOrig`. -/
def runLoopLicmHoisted (target : ArrId) (cond : RegFile → Bool) (body : List IrOp)
    (fuel : Nat) (st0 : MachState) : ExecResult :=
  if bodyPreservesTarget target body then
    match st0.heap.hdrs target with
    | some h0 =>
        if h0.isHoistable then
          let stPre := { st0 with targetHdrLoads := st0.targetHdrLoads + 1 }
          execLoopHoisted target cond (hoistBody target h0.dataPtr h0.len body) fuel stPre
        else
          execLoopOrig target cond body fuel st0
    | none => execLoopOrig target cond body fuel st0
  else
    execLoopOrig target cond body fuel st0

/-! ## 4. Core Equivalence, Invariance & Header-Load Elimination Proofs -/

/-- Observable state equivalence ignoring header-load accounting (`targetHdrLoads`). -/
def StateEquiv (s1 s2 : MachState) : Prop :=
  s1.regs = s2.regs ∧ s1.heap = s2.heap ∧ s1.readLog = s2.readLog

def ResultEquiv : ExecResult → ExecResult → Prop
  | .ok s1, .ok s2 => StateEquiv s1 s2
  | .trap r1, .trap r2 => r1 = r2
  | _, _ => False

theorem stateEquiv_refl (s : MachState) : StateEquiv s s := ⟨rfl, rfl, rfl⟩

theorem stateEquiv_symm {s1 s2 : MachState} (h : StateEquiv s1 s2) : StateEquiv s2 s1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem stateEquiv_trans {s1 s2 s3 : MachState}
    (h12 : StateEquiv s1 s2) (h23 : StateEquiv s2 s3) : StateEquiv s1 s3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h12.2.2.trans h23.2.2⟩

theorem resultEquiv_refl (r : ExecResult) : ResultEquiv r r := by
  cases r with
  | ok s => exact stateEquiv_refl s
  | trap t => rfl

/-- Element-wise memory agreement on all valid indices `i < h0.len` of `target`. -/
def TargetElemsEq (h0 : S1ArrHeader) (m1 m2 : FlatMem) : Prop :=
  ∀ i : Nat, i < h0.len → m1 (elemAddr h0.dataPtr i) = m2 (elemAddr h0.dataPtr i)

theorem targetElemsEq_refl (h0 : S1ArrHeader) (m : FlatMem) : TargetElemsEq h0 m m :=
  fun _ _ => rfl

theorem targetElemsEq_trans {h0 : S1ArrHeader} {m1 m2 m3 : FlatMem}
    (h12 : TargetElemsEq h0 m1 m2) (h23 : TargetElemsEq h0 m2 m3) :
    TargetElemsEq h0 m1 m3 :=
  fun i hi => (h12 i hi).trans (h23 i hi)

private theorem setHdr_ne {hs : ArrId → Option S1ArrHeader} {a b : ArrId} {v : Option S1ArrHeader}
    (hne : a ≠ b) : setHdr hs b v a = hs a := by
  unfold setHdr
  have hbeq : (a == b) = false := beq_false_of_ne hne
  simp [hbeq]

private theorem setHdr_eq {hs : ArrId → Option S1ArrHeader} {a : ArrId} {v : Option S1ArrHeader} :
    setHdr hs a v a = v := by
  unfold setHdr
  simp

private theorem writeMem_ne {m : FlatMem} {a b : ByteAddr} {v : WordVal}
    (hne : a ≠ b) : writeMem m b v a = m a := by
  unfold writeMem
  have hbeq : (a == b) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Every instruction passing `opPreservesTarget target op = true` and `OpFreshDisjoint h0 op`
    preserves `TargetZeroAlias` (including `target`'s exact `data_ptr` and `len`) AND every
    `target[i]` element (`i < h0.len`) in memory. -/
theorem op_preserves_target_and_elems
    (tracked target : ArrId) (h0 : S1ArrHeader) (op : IrOp) (st st' : MachState)
    (hpres : opPreservesTarget target op = true)
    (hfresh : OpFreshDisjoint h0 op)
    (hza : TargetZeroAlias target h0 st.heap)
    (hexec : execOpOrig tracked op st = .ok st') :
    TargetZeroAlias target h0 st'.heap ∧ TargetElemsEq h0 st'.heap.mem st.heap.mem := by
  rcases hza with ⟨hhdr, hhoist, hdisj⟩
  have hlenCap : h0.len ≤ h0.cap := isHoistable_len_le_cap hhoist
  cases op with
  | arrRead dst arr idxReg =>
      simp only [execOpOrig] at hexec
      cases hget : st.heap.hdrs arr with
      | none => simp [hget] at hexec
      | some h =>
          simp only [hget] at hexec
          split at hexec
          · split at hexec
            · cases hexec
              exact ⟨⟨hhdr, hhoist, hdisj⟩, targetElemsEq_refl h0 st.heap.mem⟩
            · cases hexec
          · cases hexec
  | arrLen dst arr =>
      simp only [execOpOrig] at hexec
      cases hget : st.heap.hdrs arr with
      | none => simp [hget] at hexec
      | some h =>
          simp only [hget] at hexec
          split at hexec
          · cases hexec
            exact ⟨⟨hhdr, hhoist, hdisj⟩, targetElemsEq_refl h0 st.heap.mem⟩
          · cases hexec
  | arrStore arr idxReg valReg =>
      simp only [opPreservesTarget, bne_iff_ne, ne_eq] at hpres
      simp only [execOpOrig] at hexec
      cases hget : st.heap.hdrs arr with
      | none => simp [hget] at hexec
      | some h =>
          simp only [hget] at hexec
          split at hexec
          · rename_i hlive
            split at hexec
            · rename_i hbounds
              cases hexec
              refine ⟨⟨hhdr, hhoist, hdisj⟩, ?_⟩
              intro i hi
              have ⟨hlenH, hd⟩ := hdisj arr h hpres hget hlive
              have hiCap : i < h0.cap := Nat.lt_of_lt_of_le hi hlenCap
              have hjCap : (st.regs idxReg).toNat < h.cap := Nat.lt_of_lt_of_le hbounds.2 hlenH
              have hne : elemAddr h0.dataPtr i ≠ elemAddr h.dataPtr (st.regs idxReg).toNat :=
                disjointRanges_elemAddr_ne hd hiCap hjCap
              exact writeMem_ne hne
            · cases hexec
          · cases hexec
  | arrResize arr newPtr newLen newCap =>
      simp only [opPreservesTarget, bne_iff_ne, ne_eq] at hpres
      simp only [OpFreshDisjoint] at hfresh
      simp only [execOpOrig] at hexec
      cases hget : st.heap.hdrs arr with
      | none => simp [hget] at hexec
      | some h =>
          simp only [hget] at hexec
          split at hexec
          · split at hexec
            · rename_i hlive hnewLe
              cases hexec
              refine ⟨⟨?_, hhoist, ?_⟩, targetElemsEq_refl h0 st.heap.mem⟩
              · dsimp only; rw [setHdr_ne (Ne.symm hpres)]; exact hhdr
              · intro b hb hne hbh hblive
                dsimp only at hbh
                by_cases hba : b = arr
                · subst hba
                  rw [setHdr_eq] at hbh
                  injection hbh with hbeq
                  subst hbeq
                  exact ⟨hnewLe, hfresh⟩
                · rw [setHdr_ne hba] at hbh
                  exact hdisj b hb hne hbh hblive
            · cases hexec
          · cases hexec
  | arrFree arr =>
      simp only [opPreservesTarget, bne_iff_ne, ne_eq] at hpres
      simp only [execOpOrig] at hexec
      cases hget : st.heap.hdrs arr with
      | none => simp [hget] at hexec
      | some h =>
          simp only [hget] at hexec
          split at hexec
          · cases hexec
            refine ⟨⟨?_, hhoist, ?_⟩, targetElemsEq_refl h0 st.heap.mem⟩
            · dsimp only; rw [setHdr_ne (Ne.symm hpres)]; exact hhdr
            · intro b hb hne hbh hblive
              dsimp only at hbh
              by_cases hba : b = arr
              · subst hba
                rw [setHdr_eq] at hbh
                injection hbh with hbeq
                subst hbeq
                simp at hblive
              · rw [setHdr_ne hba] at hbh
                exact hdisj b hb hne hbh hblive
          · cases hexec
  | roCall dst callee args =>
      simp only [execOpOrig] at hexec
      cases hexec
      exact ⟨⟨hhdr, hhoist, hdisj⟩, targetElemsEq_refl h0 st.heap.mem⟩
  | mutCall callee args targetArg newPtr newLen newCap writeIdx writeVal =>
      simp only [opPreservesTarget, Bool.not_eq_true'] at hpres
      simp only [OpFreshDisjoint] at hfresh
      simp only [execOpOrig] at hexec
      split at hexec
      · rename_i hcont
        have hargNe : targetArg ≠ target := by
          intro heq
          subst heq
          rw [hpres] at hcont
          cases hcont
        cases hget : st.heap.hdrs targetArg with
        | none => simp [hget] at hexec
        | some h =>
            simp only [hget] at hexec
            split at hexec
            · split at hexec
              · rename_i hlive hnewLe
                cases hexec
                refine ⟨⟨?_, hhoist, ?_⟩, ?_⟩
                · dsimp only; rw [setHdr_ne (Ne.symm hargNe)]; exact hhdr
                · intro b hb hne hbh hblive
                  dsimp only at hbh
                  by_cases hba : b = targetArg
                  · subst hba
                    rw [setHdr_eq] at hbh
                    injection hbh with hbeq
                    subst hbeq
                    exact ⟨hnewLe, hfresh⟩
                  · rw [setHdr_ne hba] at hbh
                    exact hdisj b hb hne hbh hblive
                · intro i hi
                  dsimp only
                  split
                  · rename_i hwi
                    have hiCap : i < h0.cap := Nat.lt_of_lt_of_le hi hlenCap
                    have hjCap : writeIdx < newCap := Nat.lt_of_lt_of_le hwi hnewLe
                    have hne : elemAddr h0.dataPtr i ≠ elemAddr newPtr writeIdx :=
                      disjointRanges_elemAddr_ne hfresh hiCap hjCap
                    exact writeMem_ne hne
                  · rfl
              · cases hexec
            · cases hexec
      · cases hexec
        exact ⟨⟨hhdr, hhoist, hdisj⟩, targetElemsEq_refl h0 st.heap.mem⟩
  | indirectCall _ _ _ _ =>
      simp [opPreservesTarget] at hpres
  | aluAdd _ _ _ =>
      simp only [execOpOrig] at hexec
      cases hexec
      exact ⟨⟨hhdr, hhoist, hdisj⟩, targetElemsEq_refl h0 st.heap.mem⟩
  | aluSub _ _ _ =>
      simp only [execOpOrig] at hexec
      cases hexec
      exact ⟨⟨hhdr, hhoist, hdisj⟩, targetElemsEq_refl h0 st.heap.mem⟩
  | aluMul _ _ _ =>
      simp only [execOpOrig] at hexec
      cases hexec
      exact ⟨⟨hhdr, hhoist, hdisj⟩, targetElemsEq_refl h0 st.heap.mem⟩
  | aluConst _ _ =>
      simp only [execOpOrig] at hexec
      cases hexec
      exact ⟨⟨hhdr, hhoist, hdisj⟩, targetElemsEq_refl h0 st.heap.mem⟩

/-- Executing `execOpOrig` on two `StateEquiv` states yields `ResultEquiv` outcomes. -/
theorem execOpOrig_congr (tracked : ArrId) (op : IrOp) {s1 s2 : MachState}
    (heq : StateEquiv s1 s2) :
    ResultEquiv (execOpOrig tracked op s1) (execOpOrig tracked op s2) := by
  cases s1 with
  | mk r1 h1 l1 n1 =>
    cases s2 with
    | mk r2 h2 l2 n2 =>
      rcases heq with ⟨rfl, rfl, rfl⟩
      cases op with
      | arrRead dst arr idxReg =>
          simp only [execOpOrig]
          cases hget : h1.hdrs arr with
          | none => rfl
          | some h =>
              by_cases hlive : h.live = true
              · simp only [hlive, ↓reduceIte]
                by_cases hb : 0 ≤ r1 idxReg ∧ (r1 idxReg).toNat < h.len
                · simp only [hb, and_self, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩
                · simp only [hb, ↓reduceIte]; rfl
              · simp only [hlive]; rfl
      | arrLen dst arr =>
          simp only [execOpOrig]
          cases hget : h1.hdrs arr with
          | none => rfl
          | some h =>
              by_cases hlive : h.live = true
              · simp only [hlive, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩
              · simp only [hlive]; rfl
      | arrStore arr idxReg valReg =>
          simp only [execOpOrig]
          cases hget : h1.hdrs arr with
          | none => rfl
          | some h =>
              by_cases hlive : h.live = true
              · simp only [hlive, ↓reduceIte]
                by_cases hb : 0 ≤ r1 idxReg ∧ (r1 idxReg).toNat < h.len
                · simp only [hb, and_self, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩
                · simp only [hb, ↓reduceIte]; rfl
              · simp only [hlive]; rfl
      | arrResize arr newPtr newLen newCap =>
          simp only [execOpOrig]
          cases hget : h1.hdrs arr with
          | none => rfl
          | some h =>
              by_cases hlive : h.live = true
              · simp only [hlive, ↓reduceIte]
                by_cases hle : newLen ≤ newCap
                · simp only [hle, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩
                · simp only [hle, ↓reduceIte]; rfl
              · simp only [hlive]; rfl
      | arrFree arr =>
          simp only [execOpOrig]
          cases hget : h1.hdrs arr with
          | none => rfl
          | some h =>
              by_cases hlive : h.live = true
              · simp only [hlive, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩
              · simp only [hlive]; rfl
      | roCall dst callee args =>
          simp only [execOpOrig]; exact ⟨rfl, rfl, rfl⟩
      | mutCall callee args targetArg newPtr newLen newCap writeIdx writeVal =>
          simp only [execOpOrig]
          by_cases hc : args.contains targetArg = true
          · simp only [hc, ↓reduceIte]
            cases hget : h1.hdrs targetArg with
            | none => rfl
            | some h =>
                by_cases hlive : h.live = true
                · simp only [hlive, ↓reduceIte]
                  by_cases hle : newLen ≤ newCap
                  · simp only [hle, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩
                  · simp only [hle, ↓reduceIte]; rfl
                · simp only [hlive]; rfl
          · simp only [hc]; exact ⟨rfl, rfl, rfl⟩
      | indirectCall mutArr newPtr newLen newCap =>
          simp only [execOpOrig]
          cases hget : h1.hdrs mutArr with
          | none => exact ⟨rfl, rfl, rfl⟩
          | some h =>
              by_cases hc : (h.live && decide (newLen ≤ newCap)) = true
              · simp only [hc]; exact ⟨rfl, rfl, rfl⟩
              · simp only [hc]; exact ⟨rfl, rfl, rfl⟩
      | aluAdd dst lhs rhs =>
          simp only [execOpOrig]; exact ⟨rfl, rfl, rfl⟩
      | aluSub dst lhs rhs =>
          simp only [execOpOrig]; exact ⟨rfl, rfl, rfl⟩
      | aluMul dst lhs rhs =>
          simp only [execOpOrig]; exact ⟨rfl, rfl, rfl⟩
      | aluConst dst imm =>
          simp only [execOpOrig]; exact ⟨rfl, rfl, rfl⟩

/-- Single-instruction simulation: `hoistOp target h0.dataPtr h0.len op` produces an
    observably identical result (`regs`, `heap`, `readLog`, and trap reason) to `op`. -/
theorem hoistOp_simulates_orig
    (tracked target : ArrId) (h0 : S1ArrHeader) (op : IrOp) (stH stU : MachState)
    (heq : StateEquiv stH stU)
    (hza : TargetZeroAlias target h0 stU.heap) :
    ResultEquiv (execOpHoisted tracked (hoistOp target h0.dataPtr h0.len op) stH)
                (execOpOrig tracked op stU) := by
  rcases hza with ⟨hhdr, hhoist, _⟩
  have hlive : h0.live = true := isHoistable_live hhoist
  cases op with
  | arrRead dst arr idxReg =>
      by_cases hat : arr = target
      · subst hat
        rcases heq with ⟨hregs, hheap, hlog⟩
        simp only [hoistOp, beq_self_eq_true, ↓reduceIte, execOpHoisted, execOpOrig,
                   hhdr, hlive, hregs, hheap, hlog]
        split
        · exact ⟨rfl, rfl, rfl⟩
        · rfl
      · have hbeq : (arr == target) = false := beq_false_of_ne hat
        simp only [hoistOp, hbeq, Bool.false_eq_true, ↓reduceIte, execOpHoisted]
        exact execOpOrig_congr tracked (.arrRead dst arr idxReg) heq
  | arrLen dst arr =>
      by_cases hat : arr = target
      · subst hat
        rcases heq with ⟨hregs, hheap, hlog⟩
        simp only [hoistOp, beq_self_eq_true, ↓reduceIte, execOpHoisted, execOpOrig,
                   hhdr, hlive, hregs, hheap, hlog]
        exact ⟨rfl, rfl, rfl⟩
      · have hbeq : (arr == target) = false := beq_false_of_ne hat
        simp only [hoistOp, hbeq, Bool.false_eq_true, ↓reduceIte, execOpHoisted]
        exact execOpOrig_congr tracked (.arrLen dst arr) heq
  | arrStore arr idxReg valReg =>
      simp only [hoistOp, execOpHoisted]
      exact execOpOrig_congr tracked (.arrStore arr idxReg valReg) heq
  | arrResize arr newPtr newLen newCap =>
      simp only [hoistOp, execOpHoisted]
      exact execOpOrig_congr tracked (.arrResize arr newPtr newLen newCap) heq
  | arrFree arr =>
      simp only [hoistOp, execOpHoisted]
      exact execOpOrig_congr tracked (.arrFree arr) heq
  | roCall dst callee args =>
      simp only [hoistOp, execOpHoisted]
      exact execOpOrig_congr tracked (.roCall dst callee args) heq
  | mutCall callee args targetArg newPtr newLen newCap writeIdx writeVal =>
      simp only [hoistOp, execOpHoisted]
      exact execOpOrig_congr tracked
        (.mutCall callee args targetArg newPtr newLen newCap writeIdx writeVal) heq
  | indirectCall mutArr newPtr newLen newCap =>
      simp only [hoistOp, execOpHoisted]
      exact execOpOrig_congr tracked (.indirectCall mutArr newPtr newLen newCap) heq
  | aluAdd dst lhs rhs =>
      simp only [hoistOp, execOpHoisted]
      exact execOpOrig_congr tracked (.aluAdd dst lhs rhs) heq
  | aluSub dst lhs rhs =>
      simp only [hoistOp, execOpHoisted]
      exact execOpOrig_congr tracked (.aluSub dst lhs rhs) heq
  | aluMul dst lhs rhs =>
      simp only [hoistOp, execOpHoisted]
      exact execOpOrig_congr tracked (.aluMul dst lhs rhs) heq
  | aluConst dst imm =>
      simp only [hoistOp, execOpHoisted]
      exact execOpOrig_congr tracked (.aluConst dst imm) heq

/-- Full loop-body simulation + preservation of `TargetZeroAlias` and `TargetElemsEq`. -/
theorem hoistBody_simulates_orig
    (tracked target : ArrId) (h0 : S1ArrHeader) (body : List IrOp)
    (stH stU : MachState)
    (heq : StateEquiv stH stU)
    (hpres : bodyPreservesTarget target body = true)
    (hfresh : BodyFreshDisjoint h0 body)
    (hza : TargetZeroAlias target h0 stU.heap) :
    ResultEquiv (execBodyHoisted tracked (hoistBody target h0.dataPtr h0.len body) stH)
                (execBodyOrig tracked body stU) ∧
    (∀ stU', execBodyOrig tracked body stU = .ok stU' →
      TargetZeroAlias target h0 stU'.heap ∧ TargetElemsEq h0 stU'.heap.mem stU.heap.mem) := by
  induction body generalizing stH stU with
  | nil =>
      refine ⟨heq, ?_⟩
      intro stU' hok
      simp only [execBodyOrig] at hok
      cases hok
      exact ⟨hza, targetElemsEq_refl h0 stU.heap.mem⟩
  | cons op rest ih =>
      simp only [bodyPreservesTarget, List.all_cons, Bool.and_eq_true] at hpres
      have hpresOp : opPreservesTarget target op = true := hpres.1
      have hpresRest : bodyPreservesTarget target rest = true := hpres.2
      have hfreshOp : OpFreshDisjoint h0 op := hfresh op List.mem_cons_self
      have hfreshRest : BodyFreshDisjoint h0 rest :=
        fun o hm => hfresh o (List.mem_cons_of_mem op hm)
      have hstep := hoistOp_simulates_orig tracked target h0 op stH stU heq hza
      simp only [hoistBody, List.map_cons, execBodyHoisted, execBodyOrig]
      cases hH : execOpHoisted tracked (hoistOp target h0.dataPtr h0.len op) stH with
      | trap rH =>
          cases hU : execOpOrig tracked op stU with
          | ok _ => simp [hH, hU, ResultEquiv] at hstep
          | trap rU =>
              simp only [hH, hU, ResultEquiv] at hstep
              refine ⟨hstep, ?_⟩
              intro stU' hok
              cases hok
      | ok stH1 =>
          cases hU : execOpOrig tracked op stU with
          | trap _ => simp [hH, hU, ResultEquiv] at hstep
          | ok stU1 =>
              simp only [hH, hU, ResultEquiv] at hstep
              have ⟨hza1, helems1⟩ :=
                op_preserves_target_and_elems tracked target h0 op stU stU1 hpresOp hfreshOp hza hU
              have ⟨hsimRest, hpresRestExec⟩ := ih stH1 stU1 hstep hpresRest hfreshRest hza1
              refine ⟨hsimRest, ?_⟩
              intro stU' hok
              have ⟨hza2, helems2⟩ := hpresRestExec stU' hok
              exact ⟨hza2, targetElemsEq_trans helems2 helems1⟩

/-- N-iteration loop simulation theorem for arbitrary conditional loops `cond : RegFile → Bool`:
    hoisting `(data_ptr, len)` out of the loop preserves exact register state, exact heap,
    exact `arr[i]` read-value trace (`readLog`) across all iterations, and exact per-element
    invariance of `target[i]` for every `i < h0.len`. -/
theorem hoistLoop_simulates_orig
    (tracked target : ArrId) (h0 : S1ArrHeader)
    (cond : RegFile → Bool) (body : List IrOp)
    (fuel : Nat) (stH stU : MachState)
    (heq : StateEquiv stH stU)
    (hpres : bodyPreservesTarget target body = true)
    (hfresh : BodyFreshDisjoint h0 body)
    (hza : TargetZeroAlias target h0 stU.heap) :
    ResultEquiv (execLoopHoisted tracked cond (hoistBody target h0.dataPtr h0.len body) fuel stH)
                (execLoopOrig tracked cond body fuel stU) ∧
    (∀ stU', execLoopOrig tracked cond body fuel stU = .ok stU' →
      TargetZeroAlias target h0 stU'.heap ∧ TargetElemsEq h0 stU'.heap.mem stU.heap.mem) := by
  induction fuel generalizing stH stU with
  | zero =>
      refine ⟨heq, ?_⟩
      intro stU' hok
      simp only [execLoopOrig] at hok
      cases hok
      exact ⟨hza, targetElemsEq_refl h0 stU.heap.mem⟩
  | succ k ih =>
      simp only [execLoopHoisted, execLoopOrig]
      rw [heq.1]
      cases hcond : cond stU.regs with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨heq, ?_⟩
          intro stU' hok
          cases hok
          exact ⟨hza, targetElemsEq_refl h0 stU.heap.mem⟩
      | true =>
          simp only [↓reduceIte]
          have ⟨hbodySim, hbodyPres⟩ :=
            hoistBody_simulates_orig tracked target h0 body stH stU heq hpres hfresh hza
          cases hH : execBodyHoisted tracked (hoistBody target h0.dataPtr h0.len body) stH with
          | trap rH =>
              cases hU : execBodyOrig tracked body stU with
              | ok _ => simp [hH, hU, ResultEquiv] at hbodySim
              | trap rU =>
                  simp only [hH, hU, ResultEquiv] at hbodySim
                  refine ⟨hbodySim, ?_⟩
                  intro stU' hok
                  cases hok
          | ok stH1 =>
              cases hU : execBodyOrig tracked body stU with
              | trap _ => simp [hH, hU, ResultEquiv] at hbodySim
              | ok stU1 =>
                  simp only [hH, hU, ResultEquiv] at hbodySim
                  have ⟨hza1, helems1⟩ := hbodyPres stU1 hU
                  have ⟨hloopSim, hloopPres⟩ := ih stH1 stU1 hbodySim hza1
                  refine ⟨hloopSim, ?_⟩
                  intro stU' hok
                  have ⟨hza2, helems2⟩ := hloopPres stU' hok
                  exact ⟨hza2, targetElemsEq_trans helems2 helems1⟩

/-- Main End-to-End Soundness Theorem:
    Under Zed's `ZeroAliasHeap` invariant and `BodyFreshDisjoint`, `runLoopLicmHoisted`
    is unconditionally observably equivalent to `execLoopOrig` (both when the LICM gate fires
    and when it fails closed). In particular, every `arr[i]` read event recorded across all
    iterations is identical (`stH.readLog = stU.readLog`) and every `target[i]` element is
    unchanged at loop exit. -/
theorem licm_flat_array_data_ptr_hoist_sound
    (target : ArrId) (cond : RegFile → Bool) (body : List IrOp)
    (fuel : Nat) (st0 : MachState)
    (hzaGlobal : ZeroAliasHeap st0.heap)
    (hfresh : ∀ h0, st0.heap.hdrs target = some h0 → h0.isHoistable = true → BodyFreshDisjoint h0 body) :
    ResultEquiv (runLoopLicmHoisted target cond body fuel st0)
                (execLoopOrig target cond body fuel st0) := by
  unfold runLoopLicmHoisted
  cases hpres : bodyPreservesTarget target body with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact resultEquiv_refl _
  | true =>
      simp only [↓reduceIte]
      cases hhdr : st0.heap.hdrs target with
      | none => exact resultEquiv_refl _
      | some h0 =>
          cases hhoist : h0.isHoistable with
          | false =>
              simp only [hhoist, Bool.false_eq_true, ↓reduceIte]
              exact resultEquiv_refl _
          | true =>
              simp only [hhoist, ↓reduceIte]
              have hzaT : TargetZeroAlias target h0 st0.heap :=
                zeroAliasHeap_implies_targetZeroAlias hzaGlobal hhdr hhoist
              have hpreEq : StateEquiv { st0 with targetHdrLoads := st0.targetHdrLoads + 1 } st0 :=
                ⟨rfl, rfl, rfl⟩
              exact (hoistLoop_simulates_orig target target h0 cond body fuel
                { st0 with targetHdrLoads := st0.targetHdrLoads + 1 } st0
                hpreEq hpres (hfresh h0 hhdr hhoist) hzaT).1

/-- Corollary: Every `arr[i]` read value across all iterations is preserved verbatim
    (`stH.readLog = stU.readLog`), and every `target[i]` element (`i < h0.len`) in memory
    equals its pre-loop value. -/
theorem licm_preserves_every_arr_read_and_elem
    (target : ArrId) (h0 : S1ArrHeader) (cond : RegFile → Bool) (body : List IrOp)
    (fuel : Nat) (st0 stH stU : MachState)
    (hzaGlobal : ZeroAliasHeap st0.heap)
    (hhdr : st0.heap.hdrs target = some h0)
    (hhoist : h0.isHoistable = true)
    (hpres : bodyPreservesTarget target body = true)
    (hfresh : BodyFreshDisjoint h0 body)
    (hH : runLoopLicmHoisted target cond body fuel st0 = .ok stH)
    (hU : execLoopOrig target cond body fuel st0 = .ok stU) :
    stH.readLog = stU.readLog ∧
    stH.regs = stU.regs ∧
    stH.heap.hdrs target = some h0 ∧
    TargetElemsEq h0 stH.heap.mem st0.heap.mem := by
  have hzaT : TargetZeroAlias target h0 st0.heap :=
    zeroAliasHeap_implies_targetZeroAlias hzaGlobal hhdr hhoist
  have hrunEq :
      runLoopLicmHoisted target cond body fuel st0 =
      execLoopHoisted target cond (hoistBody target h0.dataPtr h0.len body) fuel
        { st0 with targetHdrLoads := st0.targetHdrLoads + 1 } := by
    simp [runLoopLicmHoisted, hpres, hhdr, hhoist]
  rw [hrunEq] at hH
  have hpair := hoistLoop_simulates_orig target target h0 cond body fuel
    { st0 with targetHdrLoads := st0.targetHdrLoads + 1 } st0
    ⟨rfl, rfl, rfl⟩ hpres hfresh hzaT
  have hresEq := hpair.1
  rw [hH, hU] at hresEq
  simp only [ResultEquiv, StateEquiv] at hresEq
  have ⟨hzaEnd, helemsEnd⟩ := hpair.2 stU hU
  refine ⟨hresEq.2.2, hresEq.1, ?_, ?_⟩
  · rw [hresEq.2.1]; exact hzaEnd.1
  · rw [hresEq.2.1]; exact helemsEnd

/-! ## 5. Header-Load Elimination Accounting (Zero Per-Iteration Target Header Loads) -/

theorem hoistOp_zero_target_hdr_loads
    (target : ArrId) (dataPtr : ByteAddr) (len : Nat) (op : IrOp) (st st' : MachState)
    (hexec : execOpHoisted target (hoistOp target dataPtr len op) st = .ok st') :
    st'.targetHdrLoads = st.targetHdrLoads := by
  cases op with
  | arrRead dst arr idxReg =>
      by_cases hat : arr = target
      · subst hat
        simp only [hoistOp, beq_self_eq_true, ↓reduceIte, execOpHoisted] at hexec
        split at hexec
        · cases hexec; rfl
        · cases hexec
      · have hbeq : (arr == target) = false := beq_false_of_ne hat
        simp only [hoistOp, hbeq, Bool.false_eq_true, ↓reduceIte, execOpHoisted, execOpOrig] at hexec
        cases hget : st.heap.hdrs arr with
        | none => simp [hget] at hexec
        | some h =>
            simp only [hget] at hexec
            split at hexec
            · split at hexec
              · cases hexec; rfl
              · cases hexec
            · cases hexec
  | arrLen dst arr =>
      by_cases hat : arr = target
      · subst hat
        simp only [hoistOp, beq_self_eq_true, ↓reduceIte, execOpHoisted] at hexec
        cases hexec; rfl
      · have hbeq : (arr == target) = false := beq_false_of_ne hat
        simp only [hoistOp, hbeq, Bool.false_eq_true, ↓reduceIte, execOpHoisted, execOpOrig] at hexec
        cases hget : st.heap.hdrs arr with
        | none => simp [hget] at hexec
        | some h =>
            simp only [hget] at hexec
            split at hexec
            · cases hexec; rfl
            · cases hexec
  | arrStore arr idxReg valReg =>
      simp only [hoistOp, execOpHoisted, execOpOrig] at hexec
      cases hget : st.heap.hdrs arr with
      | none => simp [hget] at hexec
      | some h =>
          simp only [hget] at hexec
          split at hexec
          · split at hexec
            · cases hexec; rfl
            · cases hexec
          · cases hexec
  | arrResize arr newPtr newLen newCap =>
      simp only [hoistOp, execOpHoisted, execOpOrig] at hexec
      cases hget : st.heap.hdrs arr with
      | none => simp [hget] at hexec
      | some h =>
          simp only [hget] at hexec
          split at hexec
          · split at hexec
            · cases hexec; rfl
            · cases hexec
          · cases hexec
  | arrFree arr =>
      simp only [hoistOp, execOpHoisted, execOpOrig] at hexec
      cases hget : st.heap.hdrs arr with
      | none => simp [hget] at hexec
      | some h =>
          simp only [hget] at hexec
          split at hexec
          · cases hexec; rfl
          · cases hexec
  | roCall _ _ _ =>
      simp only [hoistOp, execOpHoisted, execOpOrig] at hexec
      cases hexec; rfl
  | mutCall _ _ targetArg _ _ _ _ _ =>
      simp only [hoistOp, execOpHoisted, execOpOrig] at hexec
      split at hexec
      · cases hget : st.heap.hdrs targetArg with
        | none => simp [hget] at hexec
        | some h =>
            simp only [hget] at hexec
            split at hexec
            · split at hexec
              · cases hexec; rfl
              · cases hexec
            · cases hexec
      · cases hexec; rfl
  | indirectCall mutArr _ _ _ =>
      simp only [hoistOp, execOpHoisted, execOpOrig] at hexec
      cases hget : st.heap.hdrs mutArr with
      | none => simp [hget] at hexec; cases hexec; rfl
      | some h =>
          simp only [hget] at hexec
          split at hexec
          · cases hexec; rfl
          · cases hexec; rfl
  | aluAdd _ _ _ =>
      simp only [hoistOp, execOpHoisted, execOpOrig] at hexec; cases hexec; rfl
  | aluSub _ _ _ =>
      simp only [hoistOp, execOpHoisted, execOpOrig] at hexec; cases hexec; rfl
  | aluMul _ _ _ =>
      simp only [hoistOp, execOpHoisted, execOpOrig] at hexec; cases hexec; rfl
  | aluConst _ _ =>
      simp only [hoistOp, execOpHoisted, execOpOrig] at hexec; cases hexec; rfl

theorem hoistBody_zero_target_hdr_loads
    (target : ArrId) (dataPtr : ByteAddr) (len : Nat) (body : List IrOp) (st st' : MachState)
    (hexec : execBodyHoisted target (hoistBody target dataPtr len body) st = .ok st') :
    st'.targetHdrLoads = st.targetHdrLoads := by
  induction body generalizing st with
  | nil =>
      simp only [hoistBody, List.map_nil, execBodyHoisted] at hexec
      cases hexec; rfl
  | cons op rest ih =>
      simp only [hoistBody, List.map_cons, execBodyHoisted] at hexec
      cases hstep : execOpHoisted target (hoistOp target dataPtr len op) st with
      | trap _ => simp [hstep] at hexec
      | ok st1 =>
          simp only [hstep] at hexec
          have h1 := hoistOp_zero_target_hdr_loads target dataPtr len op st st1 hstep
          have h2 := ih st1 hexec
          exact h2.trans h1

theorem hoistLoop_zero_target_hdr_loads
    (target : ArrId) (dataPtr : ByteAddr) (len : Nat)
    (cond : RegFile → Bool) (body : List IrOp) (fuel : Nat) (st st' : MachState)
    (hexec : execLoopHoisted target cond (hoistBody target dataPtr len body) fuel st = .ok st') :
    st'.targetHdrLoads = st.targetHdrLoads := by
  induction fuel generalizing st with
  | zero =>
      simp only [execLoopHoisted] at hexec
      cases hexec; rfl
  | succ k ih =>
      simp only [execLoopHoisted] at hexec
      split at hexec
      · cases hbody : execBodyHoisted target (hoistBody target dataPtr len body) st with
        | trap _ => simp [hbody] at hexec
        | ok st1 =>
            simp only [hbody] at hexec
            have h1 := hoistBody_zero_target_hdr_loads target dataPtr len body st st1 hbody
            have h2 := ih st1 hexec
            exact h2.trans h1
      · cases hexec; rfl

/-- When the LICM gate fires, the entire loop executes with EXACTLY 1 `target` header load
    (the preheader load), regardless of how many iterations or reads occur. -/
theorem runLoopLicmHoisted_exact_one_hdr_load
    (target : ArrId) (h0 : S1ArrHeader) (cond : RegFile → Bool) (body : List IrOp)
    (fuel : Nat) (st0 stH : MachState)
    (hpres : bodyPreservesTarget target body = true)
    (hhdr : st0.heap.hdrs target = some h0)
    (hhoist : h0.isHoistable = true)
    (hH : runLoopLicmHoisted target cond body fuel st0 = .ok stH) :
    stH.targetHdrLoads = st0.targetHdrLoads + 1 := by
  have hrunEq :
      runLoopLicmHoisted target cond body fuel st0 =
      execLoopHoisted target cond (hoistBody target h0.dataPtr h0.len body) fuel
        { st0 with targetHdrLoads := st0.targetHdrLoads + 1 } := by
    simp [runLoopLicmHoisted, hpres, hhdr, hhoist]
  rw [hrunEq] at hH
  exact hoistLoop_zero_target_hdr_loads target h0.dataPtr h0.len cond body fuel
    { st0 with targetHdrLoads := st0.targetHdrLoads + 1 } stH hH

/-! ## 6. Compositional Multi-Array Hoisting (`t1 ≠ t2`) -/

theorem hoistMoreOp_simulates_orig
    (tracked t1 t2 : ArrId) (h1 h2 : S1ArrHeader) (op : IrOp) (stH stU : MachState)
    (heq : StateEquiv stH stU)
    (hza1 : TargetZeroAlias t1 h1 stU.heap)
    (hza2 : TargetZeroAlias t2 h2 stU.heap) :
    ResultEquiv
      (execOpHoisted tracked
        (hoistMoreOp t2 h2.dataPtr h2.len (hoistOp t1 h1.dataPtr h1.len op)) stH)
      (execOpOrig tracked op stU) := by
  cases op with
  | arrRead dst arr idxReg =>
      by_cases ha1 : arr = t1
      · subst ha1
        simp only [hoistOp, beq_self_eq_true, ↓reduceIte, hoistMoreOp]
        have h := hoistOp_simulates_orig tracked arr h1 (.arrRead dst arr idxReg) stH stU heq hza1
        simpa [hoistOp] using h
      · have hbeq1 : (arr == t1) = false := beq_false_of_ne ha1
        simp only [hoistOp, hbeq1, Bool.false_eq_true, ↓reduceIte, hoistMoreOp]
        exact hoistOp_simulates_orig tracked t2 h2 (.arrRead dst arr idxReg) stH stU heq hza2
  | arrLen dst arr =>
      by_cases ha1 : arr = t1
      · subst ha1
        simp only [hoistOp, beq_self_eq_true, ↓reduceIte, hoistMoreOp]
        have h := hoistOp_simulates_orig tracked arr h1 (.arrLen dst arr) stH stU heq hza1
        simpa [hoistOp] using h
      · have hbeq1 : (arr == t1) = false := beq_false_of_ne ha1
        simp only [hoistOp, hbeq1, Bool.false_eq_true, ↓reduceIte, hoistMoreOp]
        exact hoistOp_simulates_orig tracked t2 h2 (.arrLen dst arr) stH stU heq hza2
  | arrStore arr idxReg valReg =>
      simp only [hoistOp, hoistMoreOp, execOpHoisted]
      exact execOpOrig_congr tracked (.arrStore arr idxReg valReg) heq
  | arrResize arr newPtr newLen newCap =>
      simp only [hoistOp, hoistMoreOp, execOpHoisted]
      exact execOpOrig_congr tracked (.arrResize arr newPtr newLen newCap) heq
  | arrFree arr =>
      simp only [hoistOp, hoistMoreOp, execOpHoisted]
      exact execOpOrig_congr tracked (.arrFree arr) heq
  | roCall dst callee args =>
      simp only [hoistOp, hoistMoreOp, execOpHoisted]
      exact execOpOrig_congr tracked (.roCall dst callee args) heq
  | mutCall callee args targetArg newPtr newLen newCap writeIdx writeVal =>
      simp only [hoistOp, hoistMoreOp, execOpHoisted]
      exact execOpOrig_congr tracked
        (.mutCall callee args targetArg newPtr newLen newCap writeIdx writeVal) heq
  | indirectCall mutArr newPtr newLen newCap =>
      simp only [hoistOp, hoistMoreOp, execOpHoisted]
      exact execOpOrig_congr tracked (.indirectCall mutArr newPtr newLen newCap) heq
  | aluAdd dst lhs rhs =>
      simp only [hoistOp, hoistMoreOp, execOpHoisted]
      exact execOpOrig_congr tracked (.aluAdd dst lhs rhs) heq
  | aluSub dst lhs rhs =>
      simp only [hoistOp, hoistMoreOp, execOpHoisted]
      exact execOpOrig_congr tracked (.aluSub dst lhs rhs) heq
  | aluMul dst lhs rhs =>
      simp only [hoistOp, hoistMoreOp, execOpHoisted]
      exact execOpOrig_congr tracked (.aluMul dst lhs rhs) heq
  | aluConst dst imm =>
      simp only [hoistOp, hoistMoreOp, execOpHoisted]
      exact execOpOrig_congr tracked (.aluConst dst imm) heq

theorem hoistMoreBody_simulates_orig
    (tracked t1 t2 : ArrId) (h1 h2 : S1ArrHeader) (body : List IrOp)
    (stH stU : MachState)
    (heq : StateEquiv stH stU)
    (hpres1 : bodyPreservesTarget t1 body = true)
    (hpres2 : bodyPreservesTarget t2 body = true)
    (hfresh1 : BodyFreshDisjoint h1 body)
    (hfresh2 : BodyFreshDisjoint h2 body)
    (hza1 : TargetZeroAlias t1 h1 stU.heap)
    (hza2 : TargetZeroAlias t2 h2 stU.heap) :
    ResultEquiv
      (execBodyHoisted tracked
        (hoistMoreBody t2 h2.dataPtr h2.len (hoistBody t1 h1.dataPtr h1.len body)) stH)
      (execBodyOrig tracked body stU) ∧
    (∀ stU', execBodyOrig tracked body stU = .ok stU' →
      TargetZeroAlias t1 h1 stU'.heap ∧ TargetZeroAlias t2 h2 stU'.heap) := by
  induction body generalizing stH stU with
  | nil =>
      refine ⟨heq, ?_⟩
      intro stU' hok
      simp only [execBodyOrig] at hok
      cases hok
      exact ⟨hza1, hza2⟩
  | cons op rest ih =>
      simp only [bodyPreservesTarget, List.all_cons, Bool.and_eq_true] at hpres1 hpres2
      have hstep := hoistMoreOp_simulates_orig tracked t1 t2 h1 h2 op stH stU heq hza1 hza2
      simp only [hoistBody, hoistMoreBody, List.map_cons, execBodyHoisted, execBodyOrig]
      cases hH : execOpHoisted tracked
          (hoistMoreOp t2 h2.dataPtr h2.len (hoistOp t1 h1.dataPtr h1.len op)) stH with
      | trap rH =>
          cases hU : execOpOrig tracked op stU with
          | ok _ => simp [hH, hU, ResultEquiv] at hstep
          | trap rU =>
              simp only [hH, hU, ResultEquiv] at hstep
              refine ⟨hstep, ?_⟩
              intro stU' hok; cases hok
      | ok stH1 =>
          cases hU : execOpOrig tracked op stU with
          | trap _ => simp [hH, hU, ResultEquiv] at hstep
          | ok stU1 =>
              simp only [hH, hU, ResultEquiv] at hstep
              have hza1' := (op_preserves_target_and_elems tracked t1 h1 op stU stU1
                hpres1.1 (hfresh1 op List.mem_cons_self) hza1 hU).1
              have hza2' := (op_preserves_target_and_elems tracked t2 h2 op stU stU1
                hpres2.1 (hfresh2 op List.mem_cons_self) hza2 hU).1
              exact ih stH1 stU1 hstep hpres1.2 hpres2.2
                (fun o hm => hfresh1 o (List.mem_cons_of_mem op hm))
                (fun o hm => hfresh2 o (List.mem_cons_of_mem op hm))
                hza1' hza2'

/-! ## 7. Executable Decidable Witnesses (W1-W4) & Negative-Control Counterexamples (CE1-CE6) -/

private def flatNoRcMeta : Nat := 16384
private def flatWithRcMeta : Nat := 16392

private def sampleMem : FlatMem := fun a =>
  if a == 100 then 10
  else if a == 108 then 20
  else if a == 116 then 30
  else if a == 124 then 40
  else if a == 200 then 2
  else if a == 208 then 3
  else if a == 216 then 4
  else if a == 224 then 5
  else if a == 400 then 1000
  else if a == 408 then 2000
  else if a == 416 then 3000
  else if a == 424 then 4000
  else 0

private def hdr0 : S1ArrHeader := ⟨flatNoRcMeta, 4, 4, 100, true, false⟩
private def hdr1 : S1ArrHeader := ⟨flatNoRcMeta, 4, 4, 200, true, false⟩
private def hdr2 : S1ArrHeader := ⟨flatNoRcMeta, 4, 4, 300, true, false⟩

private def mkSt (hdrs : ArrId → Option S1ArrHeader) (regs : RegFile := fun _ => 0) : MachState :=
  ⟨regs, ⟨hdrs, sampleMem⟩, [], 0⟩

private def defaultHdrs : ArrId → Option S1ArrHeader
  | 0 => some hdr0
  | 1 => some hdr1
  | 2 => some hdr2
  | _ => none

private def getReg (r : RegId) : ExecResult → Option WordVal
  | .ok st => some (st.regs r)
  | .trap _ => none

private def getReadLog : ExecResult → Option (List ReadEvent)
  | .ok st => some st.readLog
  | .trap _ => none

private def getHdrLoads : ExecResult → Option Nat
  | .ok st => some st.targetHdrLoads
  | .trap _ => none

private def getMemAt (addr : ByteAddr) : ExecResult → Option WordVal
  | .ok st => some (st.heap.mem addr)
  | .trap _ => none

/-- W1: Sum reduction loop (`r0 += arr0[r1]; r2 = arr0.len; r1 += 1` while `r1 < 4`)
    produces identical sum `100`, identical `readLog` across all 4 iterations, and reduces
    `arr0` header loads from `8` (4 reads + 4 lens) down to `1` preheader load. -/
theorem witness1_sum_loop_exact_read_trace_and_single_hdr_load :
    let cond : RegFile → Bool := fun r => decide (r 1 < 4)
    let body : List IrOp :=
      [.arrRead 3 0 1, .arrLen 2 0, .aluAdd 0 0 3, .aluConst 4 1, .aluAdd 1 1 4]
    let st0 := mkSt defaultHdrs
    let resH := runLoopLicmHoisted 0 cond body 4 st0
    let resU := execLoopOrig 0 cond body 4 st0
    bodyPreservesTarget 0 body = true ∧
    getReg 0 resH = some 100 ∧
    getReg 0 resU = some 100 ∧
    getReadLog resH = getReadLog resU ∧
    getReadLog resH = some [⟨0, 0, 10⟩, ⟨0, 1, 20⟩, ⟨0, 2, 30⟩, ⟨0, 3, 40⟩] ∧
    getHdrLoads resH = some 1 ∧
    getHdrLoads resU = some 8 := by
  decide

/-- W2: Loop reading `arr0` while mutating a distinct disjoint output array `arr1`
    (`arr1[i] = arr0[i] + arr0[i]`) is permitted under Zed's zero-aliasing immutability,
    preserving exact `readLog`, identical written output buffer, and 1 preheader header load. -/
theorem witness2_mutate_disjoint_array_preserves_target :
    let cond : RegFile → Bool := fun r => decide (r 1 < 4)
    let body : List IrOp :=
      [.arrRead 3 0 1, .aluAdd 4 3 3, .arrStore 1 1 4, .aluConst 5 1, .aluAdd 1 1 5]
    let st0 := mkSt defaultHdrs
    let resH := runLoopLicmHoisted 0 cond body 4 st0
    let resU := execLoopOrig 0 cond body 4 st0
    bodyPreservesTarget 0 body = true ∧
    getReadLog resH = getReadLog resU ∧
    getMemAt 200 resH = some 20 ∧
    getMemAt 208 resH = some 40 ∧
    getMemAt 216 resH = some 60 ∧
    getMemAt 224 resH = some 80 ∧
    getMemAt 100 resH = some 10 ∧
    getHdrLoads resH = some 1 ∧
    getHdrLoads resU = some 4 := by
  decide

/-- W3: Early-exit conditional while-loop (stops as soon as `arr0[i] == 30`) preserves exact
    `readLog` (`[10, 20, 30]`) and final induction variable `r1 = 3` with 1 header load. -/
theorem witness3_early_exit_while_loop_preserves_reads :
    let cond : RegFile → Bool := fun r => decide (r 1 < 4 ∧ r 3 ≠ 30)
    let body : List IrOp :=
      [.arrRead 3 0 1, .aluAdd 0 0 3, .aluConst 4 1, .aluAdd 1 1 4]
    let st0 := mkSt defaultHdrs
    let resH := runLoopLicmHoisted 0 cond body 10 st0
    let resU := execLoopOrig 0 cond body 10 st0
    getReg 0 resH = some 60 ∧
    getReg 1 resH = some 3 ∧
    getReadLog resH = getReadLog resU ∧
    getReadLog resH = some [⟨0, 0, 10⟩, ⟨0, 1, 20⟩, ⟨0, 2, 30⟩] ∧
    getHdrLoads resH = some 1 ∧
    getHdrLoads resU = some 3 := by
  decide

/-- W4: Compositional two-array hoisting (`arr0` and `arr1` both hoisted while writing
    products into disjoint `arr2`) preserves exact `readLog` and accumulator `400`. -/
theorem witness4_two_array_dot_product_hoist :
    let cond : RegFile → Bool := fun r => decide (r 1 < 4)
    let body : List IrOp :=
      [.arrRead 2 0 1, .arrRead 3 1 1, .aluMul 4 2 3, .arrStore 2 1 4,
       .aluAdd 0 0 4, .aluConst 5 1, .aluAdd 1 1 5]
    let hbody := hoistMoreBody 1 200 4 (hoistBody 0 100 4 body)
    let st0 := mkSt defaultHdrs
    let resH := execLoopHoisted 0 cond hbody 4 st0
    let resU := execLoopOrig 0 cond body 4 st0
    bodyPreservesTarget 0 body = true ∧
    bodyPreservesTarget 1 body = true ∧
    getReg 0 resH = some 400 ∧
    getReg 0 resU = some 400 ∧
    getReadLog resH = getReadLog resU ∧
    getMemAt 300 resH = some 20 ∧
    getMemAt 324 resH = some 200 := by
  decide

/-- CE1 (Negative Control — Resize Target): Dropping the `arrResize` exclusion allows the
    loop to relocate `arr0`'s `data_ptr` from `100` to `400`. An unguarded hoist reads stale
    elements `[10, 20]` while unoptimized reads `[10, 2000]`. The gate rejects it. -/
theorem ce1_resize_target_breaks_hoist :
    let cond : RegFile → Bool := fun r => decide (r 1 < 2)
    let body : List IrOp :=
      [.arrRead 3 0 1, .aluAdd 0 0 3, .arrResize 0 400 4 4, .aluConst 4 1, .aluAdd 1 1 4]
    let st0 := mkSt defaultHdrs
    let resBadHoist := execLoopHoisted 0 cond (hoistBody 0 100 4 body) 2 st0
    let resOrig := execLoopOrig 0 cond body 2 st0
    bodyPreservesTarget 0 body = false ∧
    getReadLog resBadHoist = some [⟨0, 0, 10⟩, ⟨0, 1, 20⟩] ∧
    getReadLog resOrig = some [⟨0, 0, 10⟩, ⟨0, 1, 2000⟩] ∧
    getReadLog resBadHoist ≠ getReadLog resOrig := by
  decide

/-- CE2 (Negative Control — Mutating Call with Target Arg): Passing `arr0` to `mutCall`
    reallocates/writes `arr0`. An unguarded hoist reads stale `10` instead of `999`.
    `bodyPreservesTarget` rejects the loop. -/
theorem ce2_mutating_call_on_target_breaks_hoist :
    let cond : RegFile → Bool := fun r => decide (r 1 < 2)
    let body : List IrOp :=
      [.mutCall 7 [0] 0 400 4 4 1 999, .arrRead 3 0 1, .aluAdd 0 0 3,
       .aluConst 4 1, .aluAdd 1 1 4]
    let st0 := mkSt defaultHdrs
    let resBadHoist := execLoopHoisted 0 cond (hoistBody 0 100 4 body) 2 st0
    let resOrig := execLoopOrig 0 cond body 2 st0
    bodyPreservesTarget 0 body = false ∧
    getReadLog resBadHoist ≠ getReadLog resOrig ∧
    getReg 0 resBadHoist = some 30 ∧
    getReg 0 resOrig = some 1999 := by
  decide

/-- CE3 (Negative Control — Free Target): Freeing `arr0` inside the loop causes the
    unoptimized execution to trap on `missingOrDeadHeader`, whereas an unguarded hoist
    silently reads dangling memory. The gate rejects it. -/
theorem ce3_free_target_breaks_hoist :
    let cond : RegFile → Bool := fun r => decide (r 1 < 1)
    let body : List IrOp := [.arrFree 0, .arrRead 3 0 1, .aluAdd 0 0 3]
    let st0 := mkSt defaultHdrs
    let resBadHoist := execLoopHoisted 0 cond (hoistBody 0 100 4 body) 1 st0
    let resOrig := execLoopOrig 0 cond body 1 st0
    bodyPreservesTarget 0 body = false ∧
    getReadLog resBadHoist = some [⟨0, 0, 10⟩] ∧
    getReadLog resOrig = none := by
  decide

/-- CE4 (Negative Control — Indirect Call): Opaque `indirectCall` can reallocate `arr0`
    without naming it in static call arguments; an unguarded hoist diverges from unoptimized.
    `bodyPreservesTarget` fails closed (`false`). -/
theorem ce4_indirect_call_breaks_hoist :
    let cond : RegFile → Bool := fun r => decide (r 1 < 2)
    let body : List IrOp :=
      [.indirectCall 0 400 4 4, .arrRead 3 0 1, .aluAdd 0 0 3, .aluConst 4 1, .aluAdd 1 1 4]
    let st0 := mkSt defaultHdrs
    let resBadHoist := execLoopHoisted 0 cond (hoistBody 0 100 4 body) 2 st0
    let resOrig := execLoopOrig 0 cond body 2 st0
    bodyPreservesTarget 0 body = false ∧
    getReadLog resBadHoist = some [⟨0, 0, 10⟩, ⟨0, 1, 20⟩] ∧
    getReadLog resOrig = some [⟨0, 0, 1000⟩, ⟨0, 1, 2000⟩] ∧
    getReadLog resBadHoist ≠ getReadLog resOrig := by
  decide

/-- CE5 (Negative Control — Violated Zero-Aliasing): If `arr1` illegally aliases `arr0`'s
    backing buffer (`dataPtr = 100`), a store to `arr1[0]` overwrites `arr0[0]` from `10`
    to `777`, breaking per-element invariance of `arr0` across iterations. -/
theorem ce5_aliased_other_array_breaks_elem_invariance :
    let aliasedHdrs : ArrId → Option S1ArrHeader
      | 0 => some ⟨flatNoRcMeta, 4, 4, 100, true, false⟩
      | 1 => some ⟨flatNoRcMeta, 4, 4, 100, true, false⟩
      | _ => none
    let cond : RegFile → Bool := fun r => decide (r 1 < 1)
    let body : List IrOp := [.aluConst 2 777, .arrStore 1 1 2, .arrRead 3 0 1]
    let st0 := mkSt aliasedHdrs
    let res := execLoopOrig 0 cond body 1 st0
    getMemAt 100 res = some 777 ∧
    st0.heap.mem 100 = 10 ∧
    getReadLog res = some [⟨0, 0, 777⟩] := by
  decide

/-- CE6 (Negative Control — Secret / `@cryptosafe` & `elem_rc != 0` Metadata Gate):
    Both `@cryptosafe` secret-tainted arrays (`isSecret = true`) and RC-element arrays
    (`metaWord = 16392`, where `elem_rc != 0`) are rejected by `isHoistable`, causing
    `runLoopLicmHoisted` to fail closed without hoisting. -/
theorem ce6_secret_and_rc_elem_meta_rejected :
    let secretHdr : S1ArrHeader := ⟨flatNoRcMeta, 4, 4, 100, true, true⟩
    let rcElemHdr : S1ArrHeader := ⟨flatWithRcMeta, 4, 4, 100, true, false⟩
    secretHdr.isHoistable = false ∧
    rcElemHdr.isHoistable = false ∧
    hdr0.isHoistable = true := by
  decide

end OptFlatArrayDataPtrLicmHoistSound
