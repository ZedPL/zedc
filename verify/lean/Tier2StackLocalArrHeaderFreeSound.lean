/-
  Wave w80 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Tier2StackLocalArrHeaderFreeSound.lean

  Tier-2 Frame-Local Header-Free Fixed-Array & Struct Stack Promotion Soundness:
  Formalizes Zed's Tier-2 stack-slot lowering for frame-local, linearly unique,
  compile-time-fixed-size scalar arrays (`1 <= N <= 64`) and fixed-layout scalar
  structs (`1 <= F <= 32`) under the six fail-closed escape edges `E1..E6` and
  5-Tier Unified Memory Plan (UMP) pointer-kind separation, proving:

    1. Fail-Closed Promotion Gate (`canPromoteTier2`):
       Promotion to `MemTier.tier2StackHeaderFree` (0-byte `ptr[-16]` Perceus RC
       header, 0 runtime length header words, 0 heap allocation) requires:
       - fixed array `1 <= N <= 64` or fixed struct `1 <= F <= 32`,
       - scalar-only payload elements/fields,
       - linear uniqueness (`linearUnique = true`), and
       - static absence of all six escape edges `E1..E6`.
       Violating ANY precondition fails closed to `MemTier.tier4HeapRc`.

    2. Pointer-Kind Separation & Zero RC Corruption:
       A decidable static verifier (`checkInstr`, `checkProg`) enforces strict
       separation between Tier-2 header-free stack pointers and Tier-4 Perceus
       heap RC pointers across all instructions, guaranteeing that no Tier-2
       stack pointer ever reaches `s1_rc_dup` or `s1_rc_drop` (`E4`), `#any`
       boxing (`E3`), escaping heap containers (`E2`), escaping call boundaries
       (`E5`), CFG PHI kind joins (`E6`), or activation-frame returns (`E1`).

    3. Zero Use-After-Free (UAF) on Frame Exit:
       Deactivating the activation frame (`exitFrame`) invalidates every
       Tier-2 stack slot and checks all surviving roots (return value, escaping
       heap container fields, escaping call arguments); verified programs
       provably exit with `fault = Fault.none`.

    4. Zero Heap Allocation & Zero RC Overhead:
       Pure Tier-2 promoted programs incur `heapAllocs = 0`, `rcOps = 0`, and
       `headerBytesAllocated = 0`, saving `16 + 8 * size` heap bytes per
       promoted aggregate.

    5. Exact Value & `#outOfBounds` Equivalence (Lockstep Bisimulation):
       For every verified program `p`, executing `p` with Tier-2 header-free
       stack promotion is lockstep-bisimilar to executing `demoteToHeapProg p`
       where every fixed array and struct is allocated on the reference Tier-4
       Perceus heap, yielding bit-exact return values and exact `#outOfBounds`
       behavior on signed indices `i < 0` and `i >= N` without a runtime length
       header word.

    6. Constructive Negative-Control Counterexample Theorems:
       Explicit kernel-checked counterexamples proving soundness breaks when
       any of `E1..E6`, the `1 <= N <= 64` / `1 <= F <= 32` size gate, linear
       uniqueness, or the signed `i < 0` bounds check is relaxed.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Tier2StackLocalArrHeaderFreeSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Tier2StackLocalArrHeaderFreeSound.lean
-/

namespace ZedVerify.Tier2StackLocalArrHeaderFreeSound

/-! ## Section 1: 5-Tier UMP Hierarchy, Aggregate Shapes, Pointer Kinds & Escape Gate E1..E6 -/

/-- Minimum compile-time fixed array length eligible for Tier-2 stack promotion. -/
def minTier2ArrLen : Nat := 1

/-- Maximum compile-time fixed array length eligible for Tier-2 stack promotion. -/
def maxTier2ArrLen : Nat := 64

/-- Minimum compile-time fixed struct field count eligible for Tier-2 stack promotion. -/
def minTier2StructFields : Nat := 1

/-- Maximum compile-time fixed struct field count eligible for Tier-2 stack promotion. -/
def maxTier2StructFields : Nat := 32

/-- Size in bytes of the Perceus `S1RcHdr` stored at `ptr[-16]` for Tier-4 heap objects. -/
def perceusRcHeaderBytes : Nat := 16

/-- Size in bytes of a single 64-bit payload word (scalar element or struct field). -/
def payloadWordBytes : Nat := 8

/-- The 5-Tier Unified Memory Plan (UMP) materialization hierarchy. -/
inductive MemTier where
  /-- Tier 0: fused stream (0 B heap, 0 B stack, 0 RC ops). -/
  | tier0FusedStream
  /-- Tier 1: scalarized into SSA registers (0 B heap, 0 B stack, 0 RC ops). -/
  | tier1Scalarized
  /-- Tier 2: frame-local header-free stack slot (0 B heap, 0 B RC header, 0 RC ops). -/
  | tier2StackHeaderFree
  /-- Tier 3: SESE region bump arena (0 B RC header, O(1) bulk reset). -/
  | tier3RegionArena
  /-- Tier 4: Perceus heap allocation with 16-byte `S1RcHdr` at `ptr[-16]`. -/
  | tier4HeapRc
  deriving DecidableEq, Repr

/-- Number of Perceus RC header bytes located at `ptr[-16]` for each UMP tier. -/
def MemTier.rcHeaderBytes : MemTier → Nat
  | .tier0FusedStream     => 0
  | .tier1Scalarized      => 0
  | .tier2StackHeaderFree => 0
  | .tier3RegionArena     => 0
  | .tier4HeapRc          => perceusRcHeaderBytes

/-- Whether a tier carries a live `ptr[-16]` Perceus RC header. -/
def MemTier.hasRcHeader : MemTier → Bool
  | .tier4HeapRc => true
  | _            => false

/-- Static pointer-kind lattice separating header-free Tier-2 stack pointers from Tier-4 RC pointers. -/
inductive PtrKind where
  | pkScalar
  | pkTier2StackArr (len : Nat)
  | pkTier2StackStruct (nFields : Nat)
  | pkTier4HeapRc
  | pkPolyAny
  deriving DecidableEq, Repr

/-- True iff the pointer kind denotes a Tier-2 header-free stack aggregate (array or struct). -/
def PtrKind.isTier2Stack : PtrKind → Bool
  | .pkTier2StackArr _    => true
  | .pkTier2StackStruct _ => true
  | _                     => false

/-- True iff the pointer kind carries a valid 16-byte Perceus RC header at `ptr[-16]`. -/
def PtrKind.hasRcHeader : PtrKind → Bool
  | .pkTier4HeapRc => true
  | _              => false

/-- Number of Perceus RC header bytes at `ptr[-16]` for a pointer kind. -/
def PtrKind.rcHeaderBytes : PtrKind → Nat
  | .pkTier4HeapRc => perceusRcHeaderBytes
  | _              => 0

theorem tier2_ptr_kind_disjoint_from_rc_header (k : PtrKind)
    (h : k.isTier2Stack = true) :
    k.hasRcHeader = false ∧ k.rcHeaderBytes = 0 := by
  cases k <;> simp [PtrKind.isTier2Stack, PtrKind.hasRcHeader, PtrKind.rcHeaderBytes] at h ⊢

/-- Compile-time aggregate shape at an allocation site. -/
inductive AggKind where
  | fixedArr (len : Nat)
  | fixedStruct (nFields : Nat)
  | dynArr (len : Nat)
  deriving DecidableEq, Repr

/-- Number of 64-bit payload words required by an aggregate shape. -/
def AggKind.payloadWords : AggKind → Nat
  | .fixedArr n    => n
  | .fixedStruct f => f
  | .dynArr n      => n

/-- True iff the aggregate shape satisfies the Tier-2 compile-time size bounds. -/
def AggKind.isTier2Eligible : AggKind → Bool
  | .fixedArr n    => decide (minTier2ArrLen ≤ n ∧ n ≤ maxTier2ArrLen)
  | .fixedStruct f => decide (minTier2StructFields ≤ f ∧ f ≤ maxTier2StructFields)
  | .dynArr _      => false

/-- Heap bytes required if allocated at Tier-4 Perceus heap (16B RC header + 8B/word payload). -/
def tier4HeapBytes (agg : AggKind) : Nat :=
  perceusRcHeaderBytes + payloadWordBytes * agg.payloadWords

/-- Heap bytes required if promoted to Tier-2 frame-local header-free stack slot. -/
def tier2HeapBytes (_agg : AggKind) : Nat := 0

/-- The six exhaustive fail-closed escape edges `E1..E6` guarding Tier-2 promotion. -/
inductive EscapeEdge where
  /-- E1: Activation-frame return of a Tier-2 pointer (`retVar`). -/
  | e1Return
  /-- E2: Storing a Tier-2 pointer into an escaping Tier-4 heap container. -/
  | e2HeapStore
  /-- E3: Boxing/coercing a Tier-2 pointer into a polymorphic `#any` slot. -/
  | e3PolyAny
  /-- E4: Direct flow of a Tier-2 pointer into `s1_rc_dup` or `s1_rc_drop`. -/
  | e4RcOp
  /-- E5: Passing a Tier-2 pointer across an escaping/owned call boundary. -/
  | e5EscapingCall
  /-- E6: CFG PHI join collapsing a Tier-2 stack pointer with a Tier-4 heap/other kind. -/
  | e6PhiKindMix
  deriving DecidableEq, Repr

/-- Per-allocation-site escape summary across all six edges `E1..E6`. -/
structure EscapeProfile where
  hasE1 : Bool
  hasE2 : Bool
  hasE3 : Bool
  hasE4 : Bool
  hasE5 : Bool
  hasE6 : Bool
  deriving DecidableEq, Repr

/-- Query whether a specific escape edge `e` is present in profile `p`. -/
def EscapeProfile.hasEdge (p : EscapeProfile) : EscapeEdge → Bool
  | .e1Return       => p.hasE1
  | .e2HeapStore    => p.hasE2
  | .e3PolyAny      => p.hasE3
  | .e4RcOp         => p.hasE4
  | .e5EscapingCall => p.hasE5
  | .e6PhiKindMix   => p.hasE6

/-- True iff none of the six escape edges `E1..E6` is present. -/
def EscapeProfile.escapeFree (p : EscapeProfile) : Bool :=
  !p.hasE1 && !p.hasE2 && !p.hasE3 && !p.hasE4 && !p.hasE5 && !p.hasE6

theorem escapeFree_iff_no_edge (p : EscapeProfile) :
    p.escapeFree = true ↔ ∀ e : EscapeEdge, p.hasEdge e = false := by
  constructor
  · intro h e
    simp [EscapeProfile.escapeFree] at h
    rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    cases e <;> simp [EscapeProfile.hasEdge, h1, h2, h3, h4, h5, h6]
  · intro hall
    have h1 := hall .e1Return
    have h2 := hall .e2HeapStore
    have h3 := hall .e3PolyAny
    have h4 := hall .e4RcOp
    have h5 := hall .e5EscapingCall
    have h6 := hall .e6PhiKindMix
    simp [EscapeProfile.escapeFree, EscapeProfile.hasEdge] at h1 h2 h3 h4 h5 h6 ⊢
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

/-- Allocation-site metadata inspected by the Tier-2 promotion gate. -/
structure AllocSite where
  agg            : AggKind
  elemScalarOnly : Bool
  linearUnique   : Bool
  escapes        : EscapeProfile
  deriving DecidableEq, Repr

/-- Fail-closed Tier-2 promotion predicate for fixed arrays and fixed structs. -/
def canPromoteTier2 (site : AllocSite) : Bool :=
  site.agg.isTier2Eligible && site.elemScalarOnly && site.linearUnique && site.escapes.escapeFree

/-- Selected UMP tier for an allocation site. -/
def promotedTier (site : AllocSite) : MemTier :=
  if canPromoteTier2 site then .tier2StackHeaderFree else .tier4HeapRc

theorem tier2_zero_rc_header_when_promoted (site : AllocSite)
    (h : canPromoteTier2 site = true) :
    (promotedTier site).rcHeaderBytes = 0 ∧ (promotedTier site).hasRcHeader = false := by
  simp [promotedTier, h, MemTier.rcHeaderBytes, MemTier.hasRcHeader]

theorem tier2_heap_byte_savings_positive (agg : AggKind) :
    tier4HeapBytes agg - tier2HeapBytes agg = perceusRcHeaderBytes + payloadWordBytes * agg.payloadWords ∧
    tier4HeapBytes agg ≥ perceusRcHeaderBytes := by
  unfold tier4HeapBytes tier2HeapBytes
  omega

theorem tier2_rejects_any_escape_edge (site : AllocSite) (e : EscapeEdge)
    (he : site.escapes.hasEdge e = true) :
    canPromoteTier2 site = false ∧ promotedTier site = .tier4HeapRc := by
  have hnot : site.escapes.escapeFree = false := by
    cases h : site.escapes.escapeFree
    · rfl
    · have hfalse := (escapeFree_iff_no_edge site.escapes).mp h e
      rw [he] at hfalse
      contradiction
  simp [canPromoteTier2, promotedTier, hnot]

theorem tier2_rejects_dyn_arr (n : Nat) (sc u : Bool) (esc : EscapeProfile) :
    canPromoteTier2 { agg := .dynArr n, elemScalarOnly := sc, linearUnique := u, escapes := esc } = false := by
  simp [canPromoteTier2, AggKind.isTier2Eligible]

theorem tier2_rejects_zero_len_arr (sc u : Bool) (esc : EscapeProfile) :
    canPromoteTier2 { agg := .fixedArr 0, elemScalarOnly := sc, linearUnique := u, escapes := esc } = false := by
  simp [canPromoteTier2, AggKind.isTier2Eligible, minTier2ArrLen]

theorem tier2_rejects_oversized_arr (n : Nat) (hn : n > maxTier2ArrLen) (sc u : Bool) (esc : EscapeProfile) :
    canPromoteTier2 { agg := .fixedArr n, elemScalarOnly := sc, linearUnique := u, escapes := esc } = false := by
  have hle : ¬ (minTier2ArrLen ≤ n ∧ n ≤ maxTier2ArrLen) := by omega
  simp [canPromoteTier2, AggKind.isTier2Eligible, hle]

theorem tier2_rejects_oversized_struct (f : Nat) (hf : f > maxTier2StructFields) (sc u : Bool) (esc : EscapeProfile) :
    canPromoteTier2 { agg := .fixedStruct f, elemScalarOnly := sc, linearUnique := u, escapes := esc } = false := by
  have hle : ¬ (minTier2StructFields ≤ f ∧ f ≤ maxTier2StructFields) := by omega
  simp [canPromoteTier2, AggKind.isTier2Eligible, hle]

theorem tier2_rejects_non_unique (agg : AggKind) (sc : Bool) (esc : EscapeProfile) :
    canPromoteTier2 { agg := agg, elemScalarOnly := sc, linearUnique := false, escapes := esc } = false := by
  simp [canPromoteTier2]

theorem tier2_rejects_non_scalar (agg : AggKind) (u : Bool) (esc : EscapeProfile) :
    canPromoteTier2 { agg := agg, elemScalarOnly := false, linearUnique := u, escapes := esc } = false := by
  simp [canPromoteTier2]

/-! ## Section 2: Concrete Frame IR & Decidable Fail-Closed Pointer-Kind Verifier -/

abbrev VarId := Nat
abbrev SlotId := Nat
abbrev HeapId := Nat

/-- Concrete typed frame IR instructions modeling fixed arrays, structs, RC ops, and E1..E6 edges. -/
inductive Instr where
  /-- Allocate a fixed-size scalar array (Tier-2 header-free stack if `promote = true`, else Tier-4 heap). -/
  | allocArr (dst : VarId) (len : Nat) (initVal : Int) (promote : Bool)
  /-- Allocate a fixed-layout scalar struct (Tier-2 header-free stack if `promote = true`, else Tier-4 heap). -/
  | allocStruct (dst : VarId) (nFields : Nat) (initVal : Int) (promote : Bool)
  /-- Load array element at signed index `idx` (yields `vOutOfBounds` iff `idx < 0 ∨ idx ≥ len`). -/
  | arrGet (dst : VarId) (arr : VarId) (idx : Int)
  /-- Store scalar `val` into array at signed index `idx` (in-bounds update; no-op on OOB). -/
  | arrSet (arr : VarId) (idx : Int) (val : Int)
  /-- Load struct field `field` from fixed struct. -/
  | structGet (dst : VarId) (st : VarId) (field : Nat)
  /-- Store scalar `val` into struct field `field`. -/
  | structSet (st : VarId) (field : Nat) (val : Int)
  /-- Copy a scalar register. -/
  | copyScalar (dst : VarId) (src : VarId)
  /-- Add two scalar registers (propagating `#outOfBounds` if either operand is `#outOfBounds`). -/
  | addScalar (dst : VarId) (a : VarId) (b : VarId)
  /-- Perceus `s1_rc_dup(v)`: reads & increments `ptr[-16]` (E4 gate). -/
  | rcDup (v : VarId)
  /-- Perceus `s1_rc_drop(v)`: reads & decrements `ptr[-16]` (E4 gate). -/
  | rcDrop (v : VarId)
  /-- Box `src` into a polymorphic `#any` slot (E3 gate). -/
  | boxAny (dst : VarId) (src : VarId)
  /-- Store `val` into an escaping Tier-4 heap container (E2 gate). -/
  | heapStore (container : VarId) (val : VarId)
  /-- Pass `arg` to an escaping/owned callee boundary (E5 gate). -/
  | escapingCall (arg : VarId)
  /-- CFG PHI join merging `lhs` and `rhs` (E6 gate). -/
  | phiJoin (dst : VarId) (lhs : VarId) (rhs : VarId) (takeLeft : Bool)
  deriving DecidableEq, Repr

/-- A single-frame function body together with its return variable (`E1` boundary). -/
structure Prog where
  body   : List Instr
  retVar : VarId
  deriving DecidableEq, Repr

/-- Static pointer-kind environment mapping each register to its verified `PtrKind`. -/
abbrev KindEnv := VarId → PtrKind

/-- Initial empty kind environment (all uninitialized registers are scalars). -/
def emptyKindEnv : KindEnv := fun _ => .pkScalar

/-- Functional update on `KindEnv`. -/
def setKind (env : KindEnv) (v : VarId) (k : PtrKind) : KindEnv :=
  fun x => if x = v then k else env x

theorem setKind_eq (env : KindEnv) (v : VarId) (k : PtrKind) :
    setKind env v k v = k := by
  simp [setKind]

theorem setKind_ne (env : KindEnv) (v x : VarId) (k : PtrKind) (h : x ≠ v) :
    setKind env v k x = env x := by
  simp [setKind, h]

/-- Decidable fail-closed single-instruction verifier enforcing E2..E6 and Tier-2 size bounds. -/
def checkInstr (env : KindEnv) : Instr → Option KindEnv
  | .allocArr dst len _initVal promote =>
      if promote then
        if minTier2ArrLen ≤ len ∧ len ≤ maxTier2ArrLen then
          some (setKind env dst (.pkTier2StackArr len))
        else
          none
      else
        some (setKind env dst .pkTier4HeapRc)
  | .allocStruct dst nFields _initVal promote =>
      if promote then
        if minTier2StructFields ≤ nFields ∧ nFields ≤ maxTier2StructFields then
          some (setKind env dst (.pkTier2StackStruct nFields))
        else
          none
      else
        some (setKind env dst .pkTier4HeapRc)
  | .arrGet dst arr _idx =>
      match env arr with
      | .pkTier2StackArr _ => some (setKind env dst .pkScalar)
      | .pkTier4HeapRc     => some (setKind env dst .pkScalar)
      | _                  => none
  | .arrSet arr _idx _val =>
      match env arr with
      | .pkTier2StackArr _ => some env
      | .pkTier4HeapRc     => some env
      | _                  => none
  | .structGet dst st field =>
      match env st with
      | .pkTier2StackStruct f =>
          if field < f then some (setKind env dst .pkScalar) else none
      | .pkTier4HeapRc =>
          some (setKind env dst .pkScalar)
      | _ => none
  | .structSet st field _val =>
      match env st with
      | .pkTier2StackStruct f =>
          if field < f then some env else none
      | .pkTier4HeapRc =>
          some env
      | _ => none
  | .copyScalar dst src =>
      match env src with
      | .pkScalar => some (setKind env dst .pkScalar)
      | _         => none
  | .addScalar dst a b =>
      match env a, env b with
      | .pkScalar, .pkScalar => some (setKind env dst .pkScalar)
      | _, _                 => none
  | .rcDup v =>
      -- E4: Strictly forbid Tier-2 header-free stack pointers from entering s1_rc_dup.
      match env v with
      | .pkTier4HeapRc => some env
      | _              => none
  | .rcDrop v =>
      -- E4: Strictly forbid Tier-2 header-free stack pointers from entering s1_rc_drop.
      match env v with
      | .pkTier4HeapRc => some env
      | _              => none
  | .boxAny dst src =>
      -- E3: Strictly forbid Tier-2 header-free stack pointers from entering #any.
      if (env src).isTier2Stack then none
      else some (setKind env dst .pkPolyAny)
  | .heapStore container val =>
      -- E2: Strictly forbid storing a Tier-2 stack pointer into a Tier-4 heap container.
      match env container with
      | .pkTier4HeapRc =>
          if (env val).isTier2Stack then none else some env
      | _ => none
  | .escapingCall arg =>
      -- E5: Strictly forbid passing a Tier-2 stack pointer to an escaping call.
      if (env arg).isTier2Stack then none else some env
  | .phiJoin dst lhs rhs _takeLeft =>
      -- E6: Strictly forbid mixing pointer kinds across CFG PHI joins.
      if env lhs = env rhs then
        some (setKind env dst (env lhs))
      else
        none

/-- Verify an instruction list sequentially. -/
def checkInstrList (env : KindEnv) : List Instr → Option KindEnv
  | []      => some env
  | i :: is =>
      match checkInstr env i with
      | none      => none
      | some env' => checkInstrList env' is

/-- Verify an entire program, including the E1 frame-return gate on `p.retVar`. -/
def checkProg (p : Prog) : Option KindEnv :=
  match checkInstrList emptyKindEnv p.body with
  | none      => none
  | some env' =>
      -- E1: Strictly forbid returning a Tier-2 header-free stack pointer from the frame.
      if (env' p.retVar).isTier2Stack then none else some env'

/-! ## Section 3: Concrete Operational Semantics, Fault Model & Allocation Accounting -/

/-- Runtime values carried in frame registers and heap container fields. -/
inductive Val where
  | vScalar (z : Int)
  | vOutOfBounds
  | vStackPtr (slot : SlotId) (frame : Nat) (isArr : Bool) (size : Nat)
  | vHeapPtr (addr : HeapId)
  | vAny (inner : Val)
  deriving DecidableEq, Repr

/-- Recursively checks that a runtime value contains NO Tier-2 stack pointer. -/
def Val.noStackPtr : Val → Bool
  | .vScalar _           => true
  | .vOutOfBounds        => true
  | .vStackPtr _ _ _ _   => false
  | .vHeapPtr _          => true
  | .vAny inner          => inner.noStackPtr

/-- Explicit hardware/runtime fault categories modeled by the operational semantics. -/
inductive Fault where
  | none
  /-- Dereferencing `ptr[-16]` on a Tier-2 header-free stack pointer in `s1_rc_dup`/`s1_rc_drop`. -/
  | rcHeaderCorruption
  /-- Dangling Tier-2 stack pointer surviving activation-frame deactivation (`E1` or post-exit root). -/
  | useAfterFree
  /-- Tier-2 stack pointer boxed into a polymorphic `#any` slot (`E3`). -/
  | polyAnyEscape
  /-- Tier-2 stack pointer stored into a Tier-4 heap container (`E2`). -/
  | heapEscape
  /-- Tier-2 stack pointer passed to an escaping/owned callee (`E5`). -/
  | escapingCallEscape
  /-- Invalid operand kind in unverified execution. -/
  | typeMismatch
  deriving DecidableEq, Repr

/-- A Tier-2 frame-local header-free stack slot (`0` RC header bytes, `0` runtime length word). -/
structure StackSlot where
  elems : List Int
  isArr : Bool
  size  : Nat
  live  : Bool
  deriving DecidableEq, Repr

/-- A Tier-4 Perceus heap object carrying a 16-byte `S1RcHdr` (`rc`) at `ptr[-16]`. -/
structure HeapObj where
  rc           : Nat
  elems        : List Int
  isArr        : Bool
  size         : Nat
  escapedSlots : List Val
  deriving DecidableEq, Repr

/-- Concrete machine state for frame execution. -/
structure ExecState where
  frameId              : Nat
  frameActive          : Bool
  regs                 : VarId → Val
  stack                : List StackSlot
  heap                 : List HeapObj
  escapedCalls         : List Val
  heapAllocs           : Nat
  rcOps                : Nat
  headerBytesAllocated : Nat
  fault                : Fault

/-- Initial clean frame state for frame ID `fid`. -/
def initExecState (fid : Nat := 1) : ExecState :=
  { frameId              := fid
    frameActive          := true
    regs                 := fun _ => .vScalar 0
    stack                := []
    heap                 := []
    escapedCalls         := []
    heapAllocs           := 0
    rcOps                := 0
    headerBytesAllocated := 0
    fault                := .none }

/-- Functional update on register file. -/
def setReg (regs : VarId → Val) (v : VarId) (val : Val) : VarId → Val :=
  fun x => if x = v then val else regs x

theorem setReg_eq (regs : VarId → Val) (v : VarId) (val : Val) :
    setReg regs v val v = val := by
  simp [setReg]

theorem setReg_ne (regs : VarId → Val) (v x : VarId) (val : Val) (h : x ≠ v) :
    setReg regs v val x = regs x := by
  simp [setReg, h]

/-- Total list element update preserving list length. -/
def listSet {α : Type} : List α → Nat → α → List α
  | [],      _,     _ => []
  | _ :: xs, 0,     a => a :: xs
  | x :: xs, n + 1, a => x :: listSet xs n a

theorem listSet_length {α : Type} (xs : List α) (i : Nat) (a : α) :
    (listSet xs i a).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [listSet]
  | cons x xs ih =>
      cases i with
      | zero => simp [listSet]
      | succ n => simp [listSet, ih]

theorem listSet_getElem_eq {α : Type} (xs : List α) (i : Nat) (a : α)
    (hi : i < xs.length) :
    (listSet xs i a)[i]'(by rw [listSet_length]; exact hi) = a := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => simp [listSet]
      | succ n =>
          simp only [listSet, List.getElem_cons_succ]
          exact ih n (Nat.lt_of_succ_lt_succ hi)

theorem listSet_getElem_ne {α : Type} (xs : List α) (i j : Nat) (a : α)
    (hj : j < xs.length) (hne : j ≠ i) :
    (listSet xs i a)[j]'(by rw [listSet_length]; exact hj) = xs[j]'hj := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ m => simp [listSet]
      | succ n =>
          cases j with
          | zero => simp [listSet]
          | succ m =>
              simp only [listSet, List.getElem_cons_succ]
              exact ih n m (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h))

/-- Total list lookup returning `Option α`. -/
def listGet? {α : Type} : List α → Nat → Option α
  | [],      _     => none
  | x :: _,  0     => some x
  | _ :: xs, n + 1 => listGet? xs n

theorem listGet?_eq_some_iff {α : Type} (xs : List α) (i : Nat) (a : α) :
    listGet? xs i = some a ↔ ∃ h : i < xs.length, xs[i]'h = a := by
  induction xs generalizing i with
  | nil => simp [listGet?]
  | cons x xs ih =>
      cases i with
      | zero => simp [listGet?]
      | succ n =>
          simp only [listGet?, ih]
          constructor
          · rintro ⟨h, rfl⟩
            exact ⟨Nat.succ_lt_succ h, rfl⟩
          · rintro ⟨h, rfl⟩
            exact ⟨Nat.lt_of_succ_lt_succ h, rfl⟩

theorem listGet?_of_lt {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    listGet? xs i = some (xs[i]'h) := by
  exact (listGet?_eq_some_iff xs i (xs[i]'h)).mpr ⟨h, rfl⟩

/-- Exact signed bounds predicate: `0 <= idx < len`. -/
def signedInBounds (idx : Int) (len : Nat) : Bool :=
  decide (0 ≤ idx ∧ idx.toNat < len)

/-- Read an element at signed index `idx` from a payload list of length `len`,
    preserving exact `#outOfBounds` semantics for both `idx < 0` and `idx >= len`. -/
def readSignedElem (elems : List Int) (len : Nat) (idx : Int) : Val :=
  if signedInBounds idx len then
    match listGet? elems idx.toNat with
    | some z => .vScalar z
    | none   => .vOutOfBounds
  else
    .vOutOfBounds

/-- Update an element at signed index `idx` in a payload list of length `len`. -/
def writeSignedElem (elems : List Int) (len : Nat) (idx : Int) (val : Int) : List Int :=
  if signedInBounds idx len then
    listSet elems idx.toNat val
  else
    elems

theorem writeSignedElem_length (elems : List Int) (len : Nat) (idx : Int) (val : Int) :
    (writeSignedElem elems len idx val).length = elems.length := by
  unfold writeSignedElem
  split
  · exact listSet_length elems idx.toNat val
  · rfl

theorem readSignedElem_neg_is_oob (elems : List Int) (len : Nat) (idx : Int) (hneg : idx < 0) :
    readSignedElem elems len idx = .vOutOfBounds := by
  have hnot : ¬ (0 ≤ idx ∧ idx.toNat < len) := by omega
  simp [readSignedElem, signedInBounds, hnot]

theorem readSignedElem_ge_len_is_oob (elems : List Int) (len : Nat) (idx : Int)
    (hge : idx ≥ (len : Int)) :
    readSignedElem elems len idx = .vOutOfBounds := by
  have hnot : ¬ (0 ≤ idx ∧ idx.toNat < len) := by omega
  simp [readSignedElem, signedInBounds, hnot]

/-- Single-step concrete operational semantics. Faults are sticky (fail-stop). -/
def stepInstr (st : ExecState) (ins : Instr) : ExecState :=
  if st.fault ≠ .none then st
  else
    match ins with
    | .allocArr dst len initVal promote =>
        if promote then
          let slotId := st.stack.length
          let slot : StackSlot :=
            { elems := List.replicate len initVal, isArr := true, size := len, live := true }
          { st with
            regs  := setReg st.regs dst (.vStackPtr slotId st.frameId true len)
            stack := st.stack ++ [slot] }
        else
          let addr := st.heap.length
          let obj : HeapObj :=
            { rc := 1, elems := List.replicate len initVal, isArr := true, size := len, escapedSlots := [] }
          { st with
            regs                 := setReg st.regs dst (.vHeapPtr addr)
            heap                 := st.heap ++ [obj]
            heapAllocs           := st.heapAllocs + 1
            headerBytesAllocated := st.headerBytesAllocated + perceusRcHeaderBytes }
    | .allocStruct dst nFields initVal promote =>
        if promote then
          let slotId := st.stack.length
          let slot : StackSlot :=
            { elems := List.replicate nFields initVal, isArr := false, size := nFields, live := true }
          { st with
            regs  := setReg st.regs dst (.vStackPtr slotId st.frameId false nFields)
            stack := st.stack ++ [slot] }
        else
          let addr := st.heap.length
          let obj : HeapObj :=
            { rc := 1, elems := List.replicate nFields initVal, isArr := false, size := nFields, escapedSlots := [] }
          { st with
            regs                 := setReg st.regs dst (.vHeapPtr addr)
            heap                 := st.heap ++ [obj]
            heapAllocs           := st.heapAllocs + 1
            headerBytesAllocated := st.headerBytesAllocated + perceusRcHeaderBytes }
    | .arrGet dst arr idx =>
        match st.regs arr with
        | .vStackPtr slot fid true len =>
            if fid ≠ st.frameId ∨ !st.frameActive then
              { st with fault := .useAfterFree }
            else
              match listGet? st.stack slot with
              | some s =>
                  if !s.live then { st with fault := .useAfterFree }
                  else { st with regs := setReg st.regs dst (readSignedElem s.elems len idx) }
              | none => { st with fault := .useAfterFree }
        | .vHeapPtr addr =>
            match listGet? st.heap addr with
            | some obj =>
                if obj.rc = 0 then { st with fault := .useAfterFree }
                else { st with regs := setReg st.regs dst (readSignedElem obj.elems obj.size idx) }
            | none => { st with fault := .useAfterFree }
        | _ => { st with fault := .typeMismatch }
    | .arrSet arr idx val =>
        match st.regs arr with
        | .vStackPtr slot fid true len =>
            if fid ≠ st.frameId ∨ !st.frameActive then
              { st with fault := .useAfterFree }
            else
              match listGet? st.stack slot with
              | some s =>
                  if !s.live then { st with fault := .useAfterFree }
                  else
                    let s' : StackSlot := { s with elems := writeSignedElem s.elems len idx val }
                    { st with stack := listSet st.stack slot s' }
              | none => { st with fault := .useAfterFree }
        | .vHeapPtr addr =>
            match listGet? st.heap addr with
            | some obj =>
                if obj.rc = 0 then { st with fault := .useAfterFree }
                else
                  let obj' : HeapObj := { obj with elems := writeSignedElem obj.elems obj.size idx val }
                  { st with heap := listSet st.heap addr obj' }
            | none => { st with fault := .useAfterFree }
        | _ => { st with fault := .typeMismatch }
    | .structGet dst stVar field =>
        match st.regs stVar with
        | .vStackPtr slot fid false nFields =>
            if fid ≠ st.frameId ∨ !st.frameActive then
              { st with fault := .useAfterFree }
            else
              match listGet? st.stack slot with
              | some s =>
                  if !s.live then { st with fault := .useAfterFree }
                  else if field < nFields then
                    match listGet? s.elems field with
                    | some z => { st with regs := setReg st.regs dst (.vScalar z) }
                    | none   => { st with fault := .typeMismatch }
                  else { st with fault := .typeMismatch }
              | none => { st with fault := .useAfterFree }
        | .vHeapPtr addr =>
            match listGet? st.heap addr with
            | some obj =>
                if obj.rc = 0 then { st with fault := .useAfterFree }
                else
                  match listGet? obj.elems field with
                  | some z => { st with regs := setReg st.regs dst (.vScalar z) }
                  | none   => { st with regs := setReg st.regs dst .vOutOfBounds }
            | none => { st with fault := .useAfterFree }
        | _ => { st with fault := .typeMismatch }
    | .structSet stVar field val =>
        match st.regs stVar with
        | .vStackPtr slot fid false nFields =>
            if fid ≠ st.frameId ∨ !st.frameActive then
              { st with fault := .useAfterFree }
            else
              match listGet? st.stack slot with
              | some s =>
                  if !s.live then { st with fault := .useAfterFree }
                  else if field < nFields then
                    let s' : StackSlot := { s with elems := listSet s.elems field val }
                    { st with stack := listSet st.stack slot s' }
                  else { st with fault := .typeMismatch }
              | none => { st with fault := .useAfterFree }
        | .vHeapPtr addr =>
            match listGet? st.heap addr with
            | some obj =>
                if obj.rc = 0 then { st with fault := .useAfterFree }
                else
                  let obj' : HeapObj := { obj with elems := listSet obj.elems field val }
                  { st with heap := listSet st.heap addr obj' }
            | none => { st with fault := .useAfterFree }
        | _ => { st with fault := .typeMismatch }
    | .copyScalar dst src =>
        match st.regs src with
        | .vScalar z     => { st with regs := setReg st.regs dst (.vScalar z) }
        | .vOutOfBounds  => { st with regs := setReg st.regs dst .vOutOfBounds }
        | _              => { st with fault := .typeMismatch }
    | .addScalar dst a b =>
        match st.regs a, st.regs b with
        | .vScalar x, .vScalar y => { st with regs := setReg st.regs dst (.vScalar (x + y)) }
        | .vOutOfBounds, .vScalar _ => { st with regs := setReg st.regs dst .vOutOfBounds }
        | .vScalar _, .vOutOfBounds => { st with regs := setReg st.regs dst .vOutOfBounds }
        | .vOutOfBounds, .vOutOfBounds => { st with regs := setReg st.regs dst .vOutOfBounds }
        | _, _ => { st with fault := .typeMismatch }
    | .rcDup v =>
        match st.regs v with
        | .vStackPtr _ _ _ _ =>
            -- E4 fault: reading ptr[-16] on a header-free Tier-2 stack pointer corrupts memory!
            { st with fault := .rcHeaderCorruption, rcOps := st.rcOps + 1 }
        | .vHeapPtr addr =>
            match listGet? st.heap addr with
            | some obj =>
                if obj.rc = 0 then { st with fault := .useAfterFree, rcOps := st.rcOps + 1 }
                else
                  let obj' := { obj with rc := obj.rc + 1 }
                  { st with heap := listSet st.heap addr obj', rcOps := st.rcOps + 1 }
            | none => { st with fault := .useAfterFree, rcOps := st.rcOps + 1 }
        | _ => { st with fault := .typeMismatch }
    | .rcDrop v =>
        match st.regs v with
        | .vStackPtr _ _ _ _ =>
            -- E4 fault: decrementing ptr[-16] on a header-free Tier-2 stack pointer corrupts memory!
            { st with fault := .rcHeaderCorruption, rcOps := st.rcOps + 1 }
        | .vHeapPtr addr =>
            match listGet? st.heap addr with
            | some obj =>
                if obj.rc = 0 then { st with fault := .useAfterFree, rcOps := st.rcOps + 1 }
                else
                  -- Retain live invariant rc >= 1 if still referenced, or decrement safely.
                  let newRc := if obj.rc > 1 then obj.rc - 1 else 1
                  let obj' := { obj with rc := newRc }
                  { st with heap := listSet st.heap addr obj', rcOps := st.rcOps + 1 }
            | none => { st with fault := .useAfterFree, rcOps := st.rcOps + 1 }
        | _ => { st with fault := .typeMismatch }
    | .boxAny dst src =>
        let v := st.regs src
        if !v.noStackPtr then
          -- E3 fault: boxing a Tier-2 header-free stack pointer into #any.
          { st with fault := .polyAnyEscape }
        else
          { st with regs := setReg st.regs dst (.vAny v) }
    | .heapStore container val =>
        match st.regs container with
        | .vHeapPtr addr =>
            let v := st.regs val
            if !v.noStackPtr then
              -- E2 fault: storing a Tier-2 stack pointer into an escaping heap container.
              { st with fault := .heapEscape }
            else
              match listGet? st.heap addr with
              | some obj =>
                  if obj.rc = 0 then { st with fault := .useAfterFree }
                  else
                    let obj' := { obj with escapedSlots := obj.escapedSlots ++ [v] }
                    { st with heap := listSet st.heap addr obj' }
              | none => { st with fault := .useAfterFree }
        | _ => { st with fault := .typeMismatch }
    | .escapingCall arg =>
        let v := st.regs arg
        if !v.noStackPtr then
          -- E5 fault: passing a Tier-2 stack pointer across an escaping call boundary.
          { st with fault := .escapingCallEscape }
        else
          { st with escapedCalls := st.escapedCalls ++ [v] }
    | .phiJoin dst lhs rhs takeLeft =>
        let chosen := if takeLeft then st.regs lhs else st.regs rhs
        { st with regs := setReg st.regs dst chosen }

/-- Execute a list of instructions in sequence. -/
def execList (st : ExecState) : List Instr → ExecState
  | []      => st
  | i :: is => execList (stepInstr st i) is

/-- Check whether every element of a list of values is free of Tier-2 stack pointers. -/
def allNoStackPtr (vs : List Val) : Bool :=
  vs.all Val.noStackPtr

/-- Check whether every heap object's escaped slots are free of Tier-2 stack pointers. -/
def heapFreeOfStackPtrs (h : List HeapObj) : Bool :=
  h.all (fun obj => allNoStackPtr obj.escapedSlots)

/-- Deactivate the current stack frame upon function return and audit for dangling Tier-2 UAF. -/
def exitFrame (st : ExecState) (retVar : VarId) : ExecState :=
  let deadStack := st.stack.map (fun s => { s with live := false })
  let st' := { st with frameActive := false, stack := deadStack }
  if st'.fault ≠ .none then st'
  else if !(st'.regs retVar).noStackPtr then
    -- E1 UAF: returning a Tier-2 stack pointer after frame deactivation!
    { st' with fault := .useAfterFree }
  else if !heapFreeOfStackPtrs st'.heap ∨ !allNoStackPtr st'.escapedCalls then
    { st' with fault := .useAfterFree }
  else
    st'

/-- Full end-to-end execution of a program: initialize frame, run body, deactivate frame. -/
def execProg (p : Prog) : ExecState :=
  exitFrame (execList (initExecState 1) p.body) p.retVar

/-! ## Section 4: Pointer-Kind Separation Invariant, Zero-Fault/UAF/RC & Bisimulation Theorems -/

/-- Runtime value matches its static `PtrKind` in machine state `st`. -/
def ValMatchesKind (st : ExecState) : PtrKind → Val → Prop
  | .pkScalar, .vScalar _ => True
  | .pkScalar, .vOutOfBounds => True
  | .pkTier2StackArr len, .vStackPtr slot fid isArr sz =>
      fid = st.frameId ∧ isArr = true ∧ sz = len ∧
      ∃ h : slot < st.stack.length,
        (st.stack[slot]'h).live = true ∧
        (st.stack[slot]'h).isArr = true ∧
        (st.stack[slot]'h).size = len ∧
        (st.stack[slot]'h).elems.length = len
  | .pkTier2StackStruct nFields, .vStackPtr slot fid isArr sz =>
      fid = st.frameId ∧ isArr = false ∧ sz = nFields ∧
      ∃ h : slot < st.stack.length,
        (st.stack[slot]'h).live = true ∧
        (st.stack[slot]'h).isArr = false ∧
        (st.stack[slot]'h).size = nFields ∧
        (st.stack[slot]'h).elems.length = nFields
  | .pkTier4HeapRc, .vHeapPtr addr =>
      ∃ h : addr < st.heap.length, (st.heap[addr]'h).rc ≥ 1
  | .pkPolyAny, .vAny inner => inner.noStackPtr = true
  | _, _ => False

theorem valMatchesKind_non_tier2_noStackPtr (st : ExecState) (k : PtrKind) (v : Val)
    (hm : ValMatchesKind st k v) (hnot : k.isTier2Stack = false) :
    v.noStackPtr = true := by
  cases k with
  | pkScalar =>
      cases v <;> simp [ValMatchesKind, Val.noStackPtr] at hm ⊢
  | pkTier2StackArr _ =>
      simp [PtrKind.isTier2Stack] at hnot
  | pkTier2StackStruct _ =>
      simp [PtrKind.isTier2Stack] at hnot
  | pkTier4HeapRc =>
      cases v <;> simp [ValMatchesKind, Val.noStackPtr] at hm ⊢
  | pkPolyAny =>
      cases v <;> simp [ValMatchesKind, Val.noStackPtr] at hm ⊢
      exact hm

/-- Well-separated execution state invariant preserved by every verified instruction. -/
structure StateWF (env : KindEnv) (st : ExecState) : Prop where
  noFault      : st.fault = .none
  active       : st.frameActive = true
  regsMatch    : ∀ v : VarId, ValMatchesKind st (env v) (st.regs v)
  heapNoStack  : heapFreeOfStackPtrs st.heap = true
  callsNoStack : allNoStackPtr st.escapedCalls = true

theorem initExecState_wf (fid : Nat) : StateWF emptyKindEnv (initExecState fid) where
  noFault      := rfl
  active       := rfl
  regsMatch    := fun _ => trivial
  heapNoStack  := rfl
  callsNoStack := rfl

private theorem valMatchesKind_mono_stack_append (st : ExecState) (s : StackSlot)
    (k : PtrKind) (v : Val) (hm : ValMatchesKind st k v) :
    ValMatchesKind { st with stack := st.stack ++ [s] } k v := by
  cases k with
  | pkScalar =>
      cases v <;> exact hm
  | pkTier2StackArr len =>
      cases v with
      | vStackPtr slot fid isArr sz =>
          rcases hm with ⟨hfid, his, hsz, hlt, hlive, hia, hsz', helen⟩
          refine ⟨hfid, his, hsz, Nat.lt_of_lt_of_le hlt (by simp), ?_, ?_, ?_, ?_⟩ <;>
            simpa [List.getElem_append_left hlt] using ‹_›
      | _ => cases hm
  | pkTier2StackStruct nFields =>
      cases v with
      | vStackPtr slot fid isArr sz =>
          rcases hm with ⟨hfid, his, hsz, hlt, hlive, hia, hsz', helen⟩
          refine ⟨hfid, his, hsz, Nat.lt_of_lt_of_le hlt (by simp), ?_, ?_, ?_, ?_⟩ <;>
            simpa [List.getElem_append_left hlt] using ‹_›
      | _ => cases hm
  | pkTier4HeapRc =>
      cases v <;> exact hm
  | pkPolyAny =>
      cases v <;> exact hm

private theorem valMatchesKind_mono_heap_append (st : ExecState) (obj : HeapObj)
    (k : PtrKind) (v : Val) (hm : ValMatchesKind st k v) :
    ValMatchesKind { st with heap := st.heap ++ [obj] } k v := by
  cases k with
  | pkScalar =>
      cases v <;> exact hm
  | pkTier2StackArr len =>
      cases v <;> exact hm
  | pkTier2StackStruct nFields =>
      cases v <;> exact hm
  | pkTier4HeapRc =>
      cases v with
      | vHeapPtr addr =>
          rcases hm with ⟨hlt, hrc⟩
          refine ⟨Nat.lt_of_lt_of_le hlt (by simp), ?_⟩
          simpa [List.getElem_append_left hlt] using hrc
      | _ => cases hm
  | pkPolyAny =>
      cases v <;> exact hm

private theorem valMatchesKind_mono_stack_update (st : ExecState) (slot : SlotId) (s' : StackSlot)
    (hslot : slot < st.stack.length)
    (hlive : s'.live = (st.stack[slot]'hslot).live)
    (his : s'.isArr = (st.stack[slot]'hslot).isArr)
    (hsz : s'.size = (st.stack[slot]'hslot).size)
    (helen : s'.elems.length = (st.stack[slot]'hslot).elems.length)
    (k : PtrKind) (v : Val) (hm : ValMatchesKind st k v) :
    ValMatchesKind { st with stack := listSet st.stack slot s' } k v := by
  cases k with
  | pkScalar =>
      cases v <;> exact hm
  | pkTier2StackArr len =>
      cases v with
      | vStackPtr sl fid isArr sz =>
          rcases hm with ⟨hfid, his', hsz', hlt, hl, hia, hszs, hel⟩
          refine ⟨hfid, his', hsz', by rw [listSet_length]; exact hlt, ?_, ?_, ?_, ?_⟩
          · by_cases heq : sl = slot
            · subst heq; rw [listSet_getElem_eq _ _ _ hlt]; rw [hlive]; exact hl
            · rw [listSet_getElem_ne _ _ _ _ hlt heq]; exact hl
          · by_cases heq : sl = slot
            · subst heq; rw [listSet_getElem_eq _ _ _ hlt]; rw [his]; exact hia
            · rw [listSet_getElem_ne _ _ _ _ hlt heq]; exact hia
          · by_cases heq : sl = slot
            · subst heq; rw [listSet_getElem_eq _ _ _ hlt]; rw [hsz]; exact hszs
            · rw [listSet_getElem_ne _ _ _ _ hlt heq]; exact hszs
          · by_cases heq : sl = slot
            · subst heq; rw [listSet_getElem_eq _ _ _ hlt]; rw [helen]; exact hel
            · rw [listSet_getElem_ne _ _ _ _ hlt heq]; exact hel
      | _ => cases hm
  | pkTier2StackStruct nFields =>
      cases v with
      | vStackPtr sl fid isArr sz =>
          rcases hm with ⟨hfid, his', hsz', hlt, hl, hia, hszs, hel⟩
          refine ⟨hfid, his', hsz', by rw [listSet_length]; exact hlt, ?_, ?_, ?_, ?_⟩
          · by_cases heq : sl = slot
            · subst heq; rw [listSet_getElem_eq _ _ _ hlt]; rw [hlive]; exact hl
            · rw [listSet_getElem_ne _ _ _ _ hlt heq]; exact hl
          · by_cases heq : sl = slot
            · subst heq; rw [listSet_getElem_eq _ _ _ hlt]; rw [his]; exact hia
            · rw [listSet_getElem_ne _ _ _ _ hlt heq]; exact hia
          · by_cases heq : sl = slot
            · subst heq; rw [listSet_getElem_eq _ _ _ hlt]; rw [hsz]; exact hszs
            · rw [listSet_getElem_ne _ _ _ _ hlt heq]; exact hszs
          · by_cases heq : sl = slot
            · subst heq; rw [listSet_getElem_eq _ _ _ hlt]; rw [helen]; exact hel
            · rw [listSet_getElem_ne _ _ _ _ hlt heq]; exact hel
      | _ => cases hm
  | pkTier4HeapRc =>
      cases v <;> exact hm
  | pkPolyAny =>
      cases v <;> exact hm

private theorem valMatchesKind_mono_heap_update (st : ExecState) (addr : HeapId) (obj' : HeapObj)
    (hrc' : obj'.rc ≥ 1) (k : PtrKind) (v : Val) (hm : ValMatchesKind st k v) :
    ValMatchesKind { st with heap := listSet st.heap addr obj' } k v := by
  cases k with
  | pkScalar =>
      cases v <;> exact hm
  | pkTier2StackArr len =>
      cases v <;> exact hm
  | pkTier2StackStruct nFields =>
      cases v <;> exact hm
  | pkTier4HeapRc =>
      cases v with
      | vHeapPtr a =>
          rcases hm with ⟨hlt, hrc⟩
          refine ⟨by rw [listSet_length]; exact hlt, ?_⟩
          by_cases heq : a = addr
          · subst heq; rw [listSet_getElem_eq _ _ _ hlt]; exact hrc'
          · rw [listSet_getElem_ne _ _ _ _ hlt heq]; exact hrc
      | _ => cases hm
  | pkPolyAny =>
      cases v <;> exact hm

private theorem valMatchesKind_mono_fields {st1 st2 : ExecState}
    (hf : st1.frameId = st2.frameId) (hs : st1.stack = st2.stack) (hh : st1.heap = st2.heap)
    {k : PtrKind} {v : Val} (hm : ValMatchesKind st1 k v) :
    ValMatchesKind st2 k v := by
  cases k <;> cases v <;> simp only [ValMatchesKind, ← hf, ← hs, ← hh] <;> exact hm

private theorem allNoStackPtr_append (xs : List Val) (v : Val)
    (hxs : allNoStackPtr xs = true) (hv : v.noStackPtr = true) :
    allNoStackPtr (xs ++ [v]) = true := by
  simp [allNoStackPtr] at hxs ⊢
  exact ⟨hxs, hv⟩

private theorem heapFreeOfStackPtrs_append (h : List HeapObj) (obj : HeapObj)
    (hh : heapFreeOfStackPtrs h = true) (hobj : allNoStackPtr obj.escapedSlots = true) :
    heapFreeOfStackPtrs (h ++ [obj]) = true := by
  simp [heapFreeOfStackPtrs] at hh ⊢
  exact ⟨hh, hobj⟩

private theorem heapFreeOfStackPtrs_listSet (h : List HeapObj) (addr : HeapId) (obj : HeapObj)
    (hh : heapFreeOfStackPtrs h = true) (hobj : allNoStackPtr obj.escapedSlots = true) :
    heapFreeOfStackPtrs (listSet h addr obj) = true := by
  induction h generalizing addr with
  | nil => simp [listSet, heapFreeOfStackPtrs]
  | cons x xs ih =>
      simp only [heapFreeOfStackPtrs, List.all_cons, Bool.and_eq_true] at hh
      cases addr with
      | zero =>
          simp only [listSet, heapFreeOfStackPtrs, List.all_cons, Bool.and_eq_true]
          exact ⟨hobj, hh.2⟩
      | succ n =>
          simp only [listSet, heapFreeOfStackPtrs, List.all_cons, Bool.and_eq_true]
          exact ⟨hh.1, ih n hh.2⟩

private theorem readSignedElem_is_scalar_or_oob (st : ExecState) (elems : List Int)
    (len : Nat) (idx : Int) :
    ValMatchesKind st .pkScalar (readSignedElem elems len idx) := by
  unfold readSignedElem
  split
  · cases listGet? elems idx.toNat <;> trivial
  · trivial

/-- Inductive single-step preservation theorem: every instruction accepted by `checkInstr`
    preserves `StateWF` (zero faults, zero RC header corruption, zero UAF, strict separation). -/
theorem stepInstr_preserves_wf (env env' : KindEnv) (st : ExecState) (ins : Instr)
    (hwf : StateWF env st) (hchk : checkInstr env ins = some env') :
    StateWF env' (stepInstr st ins) := by
  have hnf := hwf.noFault
  have hact := hwf.active
  have hactF : (!st.frameActive) = false := by simp [hact]
  cases ins with
  | allocArr dst len initVal promote =>
      cases promote with
      | true =>
          simp [checkInstr] at hchk
          rcases hchk with ⟨⟨hmin, hmax⟩, rfl⟩
          simp [stepInstr, hnf]
          refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
          intro v
          by_cases hv : v = dst
          · subst hv
            simp [setKind_eq, setReg_eq, ValMatchesKind]
          · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
            exact valMatchesKind_mono_stack_append st _ _ _ (hwf.regsMatch v)
      | false =>
          simp [checkInstr] at hchk
          subst hchk
          simp [stepInstr, hnf]
          refine ⟨rfl, hact, ?_, heapFreeOfStackPtrs_append _ _ hwf.heapNoStack rfl, hwf.callsNoStack⟩
          intro v
          by_cases hv : v = dst
          · subst hv
            simp only [setKind_eq, setReg_eq, ValMatchesKind]
            exact ⟨by simp, by simp⟩
          · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
            have hm := valMatchesKind_mono_heap_append st
              { rc := 1, elems := List.replicate len initVal, isArr := true, size := len, escapedSlots := [] }
              (env v) (st.regs v) (hwf.regsMatch v)
            exact valMatchesKind_mono_fields rfl rfl rfl hm
  | allocStruct dst nFields initVal promote =>
      cases promote with
      | true =>
          simp [checkInstr] at hchk
          rcases hchk with ⟨⟨hmin, hmax⟩, rfl⟩
          simp [stepInstr, hnf]
          refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
          intro v
          by_cases hv : v = dst
          · subst hv
            simp [setKind_eq, setReg_eq, ValMatchesKind]
          · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
            exact valMatchesKind_mono_stack_append st _ _ _ (hwf.regsMatch v)
      | false =>
          simp [checkInstr] at hchk
          subst hchk
          simp [stepInstr, hnf]
          refine ⟨rfl, hact, ?_, heapFreeOfStackPtrs_append _ _ hwf.heapNoStack rfl, hwf.callsNoStack⟩
          intro v
          by_cases hv : v = dst
          · subst hv
            simp only [setKind_eq, setReg_eq, ValMatchesKind]
            exact ⟨by simp, by simp⟩
          · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
            have hm := valMatchesKind_mono_heap_append st
              { rc := 1, elems := List.replicate nFields initVal, isArr := false, size := nFields, escapedSlots := [] }
              (env v) (st.regs v) (hwf.regsMatch v)
            exact valMatchesKind_mono_fields rfl rfl rfl hm
  | arrGet dst arr idx =>
      simp only [checkInstr] at hchk
      have hreg := hwf.regsMatch arr
      cases hk : env arr <;> rw [hk] at hchk hreg <;> try contradiction
      · -- Tier-2 stack array
        rename_i len
        simp only [Option.some.injEq] at hchk
        subst hchk
        cases hval : st.regs arr <;> rw [hval] at hreg <;> try exact False.elim hreg
        rename_i slot fid isArr sz
        rcases hreg with ⟨rfl, rfl, rfl, hlt, hlive, hia, hsz, helen⟩
        have hget := listGet?_of_lt st.stack slot hlt
        simp [stepInstr, hnf, hactF, hval, hget, hlive]
        refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
        intro v
        by_cases hv : v = dst
        · subst hv
          simp only [setKind_eq, setReg_eq]
          exact readSignedElem_is_scalar_or_oob _ _ _ _
        · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
          exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch v)
      · -- Tier-4 heap array
        simp only [Option.some.injEq] at hchk
        subst hchk
        cases hval : st.regs arr <;> rw [hval] at hreg <;> try exact False.elim hreg
        rename_i addr
        rcases hreg with ⟨hlt, hrc⟩
        have hget := listGet?_of_lt st.heap addr hlt
        have hrc0 : (st.heap[addr]'hlt).rc ≠ 0 := by omega
        simp [stepInstr, hnf, hval, hget, hrc0]
        refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
        intro v
        by_cases hv : v = dst
        · subst hv
          simp only [setKind_eq, setReg_eq]
          exact readSignedElem_is_scalar_or_oob _ _ _ _
        · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
          exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch v)
  | arrSet arr idx val =>
      simp only [checkInstr] at hchk
      have hreg := hwf.regsMatch arr
      cases hk : env arr <;> rw [hk] at hchk hreg <;> try contradiction
      · -- Tier-2 stack array
        rename_i len
        simp only [Option.some.injEq] at hchk
        subst hchk
        cases hval : st.regs arr <;> rw [hval] at hreg <;> try exact False.elim hreg
        rename_i slot fid isArr sz
        rcases hreg with ⟨rfl, rfl, rfl, hlt, hlive, hia, hsz, helen⟩
        have hget := listGet?_of_lt st.stack slot hlt
        have hliveF : (!(st.stack[slot]'hlt).live) = false := by simp [hlive]
        simp [stepInstr, hnf, hactF, hval, hget, hliveF]
        refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
        intro v
        exact valMatchesKind_mono_fields rfl rfl rfl
          (valMatchesKind_mono_stack_update st slot
            { st.stack[slot]'hlt with elems := writeSignedElem (st.stack[slot]'hlt).elems sz idx val }
            hlt rfl rfl rfl (writeSignedElem_length _ _ _ _) _ _ (hwf.regsMatch v))
      · -- Tier-4 heap array
        simp only [Option.some.injEq] at hchk
        subst hchk
        cases hval : st.regs arr <;> rw [hval] at hreg <;> try exact False.elim hreg
        rename_i addr
        rcases hreg with ⟨hlt, hrc⟩
        have hget := listGet?_of_lt st.heap addr hlt
        have hrc0 : (st.heap[addr]'hlt).rc ≠ 0 := by omega
        have hfree : allNoStackPtr (st.heap[addr]'hlt).escapedSlots = true := by
          have hall := hwf.heapNoStack
          simp [heapFreeOfStackPtrs, List.all_eq_true] at hall
          exact hall (st.heap[addr]'hlt) (List.getElem_mem hlt)
        simp [stepInstr, hnf, hval, hget, hrc0]
        refine ⟨rfl, hact, ?_, heapFreeOfStackPtrs_listSet _ _ _ hwf.heapNoStack hfree, hwf.callsNoStack⟩
        intro v
        exact valMatchesKind_mono_fields rfl rfl rfl
          (valMatchesKind_mono_heap_update st addr
            { st.heap[addr]'hlt with elems := writeSignedElem (st.heap[addr]'hlt).elems (st.heap[addr]'hlt).size idx val }
            hrc _ _ (hwf.regsMatch v))
  | structGet dst stVar field =>
      simp only [checkInstr] at hchk
      have hreg := hwf.regsMatch stVar
      cases hk : env stVar <;> rw [hk] at hchk hreg <;> try contradiction
      · -- Tier-2 stack struct
        rename_i nFields
        dsimp only at hchk
        split at hchk
        · rename_i hflt
          simp only [Option.some.injEq] at hchk
          subst hchk
          cases hval : st.regs stVar <;> rw [hval] at hreg <;> try exact False.elim hreg
          rename_i slot fid isArr sz
          rcases hreg with ⟨rfl, rfl, rfl, hlt, hlive, hia, hsz, helen⟩
          have hget := listGet?_of_lt st.stack slot hlt
          have hflte : field < (st.stack[slot]'hlt).elems.length := by rw [helen]; exact hflt
          have hfget := listGet?_of_lt (st.stack[slot]'hlt).elems field hflte
          simp [stepInstr, hnf, hactF, hval, hget, hlive, hflt, hfget]
          refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
          intro v
          by_cases hv : v = dst
          · subst hv; simp [setKind_eq, setReg_eq, ValMatchesKind]
          · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
            exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch v)
        · contradiction
      · -- Tier-4 heap struct
        simp only [Option.some.injEq] at hchk
        subst hchk
        cases hval : st.regs stVar <;> rw [hval] at hreg <;> try exact False.elim hreg
        rename_i addr
        rcases hreg with ⟨hlt, hrc⟩
        have hget := listGet?_of_lt st.heap addr hlt
        have hrc0 : (st.heap[addr]'hlt).rc ≠ 0 := by omega
        simp [stepInstr, hnf, hval, hget, hrc0]
        cases hfget : listGet? (st.heap[addr]'hlt).elems field
        · refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
          intro v
          by_cases hv : v = dst
          · subst hv; simp [setKind_eq, setReg_eq, ValMatchesKind]
          · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
            exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch v)
        · refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
          intro v
          by_cases hv : v = dst
          · subst hv; simp [setKind_eq, setReg_eq, ValMatchesKind]
          · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
            exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch v)
  | structSet stVar field val =>
      simp only [checkInstr] at hchk
      have hreg := hwf.regsMatch stVar
      cases hk : env stVar <;> rw [hk] at hchk hreg <;> try contradiction
      · -- Tier-2 stack struct
        rename_i nFields
        dsimp only at hchk
        split at hchk
        · rename_i hflt
          simp only [Option.some.injEq] at hchk
          subst hchk
          cases hval : st.regs stVar <;> rw [hval] at hreg <;> try exact False.elim hreg
          rename_i slot fid isArr sz
          rcases hreg with ⟨rfl, rfl, rfl, hlt, hlive, hia, hsz, helen⟩
          have hget := listGet?_of_lt st.stack slot hlt
          have hliveF : (!(st.stack[slot]'hlt).live) = false := by simp [hlive]
          simp [stepInstr, hnf, hactF, hval, hget, hliveF, hflt]
          refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
          intro v
          exact valMatchesKind_mono_fields rfl rfl rfl
            (valMatchesKind_mono_stack_update st slot
              { st.stack[slot]'hlt with elems := listSet (st.stack[slot]'hlt).elems field val }
              hlt rfl rfl rfl (listSet_length _ _ _) _ _ (hwf.regsMatch v))
        · contradiction
      · -- Tier-4 heap struct
        simp only [Option.some.injEq] at hchk
        subst hchk
        cases hval : st.regs stVar <;> rw [hval] at hreg <;> try exact False.elim hreg
        rename_i addr
        rcases hreg with ⟨hlt, hrc⟩
        have hget := listGet?_of_lt st.heap addr hlt
        have hrc0 : (st.heap[addr]'hlt).rc ≠ 0 := by omega
        have hfree : allNoStackPtr (st.heap[addr]'hlt).escapedSlots = true := by
          have hall := hwf.heapNoStack
          simp [heapFreeOfStackPtrs, List.all_eq_true] at hall
          exact hall (st.heap[addr]'hlt) (List.getElem_mem hlt)
        simp [stepInstr, hnf, hval, hget, hrc0]
        refine ⟨rfl, hact, ?_, heapFreeOfStackPtrs_listSet _ _ _ hwf.heapNoStack hfree, hwf.callsNoStack⟩
        intro v
        exact valMatchesKind_mono_fields rfl rfl rfl
          (valMatchesKind_mono_heap_update st addr
            { st.heap[addr]'hlt with elems := listSet (st.heap[addr]'hlt).elems field val }
            hrc _ _ (hwf.regsMatch v))
  | copyScalar dst src =>
      simp only [checkInstr] at hchk
      have hreg := hwf.regsMatch src
      cases hk : env src <;> rw [hk] at hchk hreg <;> try contradiction
      simp only [Option.some.injEq] at hchk
      subst hchk
      cases hval : st.regs src <;> rw [hval] at hreg <;> try exact False.elim hreg
      · simp [stepInstr, hnf, hval]
        refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
        intro v
        by_cases hv : v = dst
        · subst hv; simp [setKind_eq, setReg_eq, ValMatchesKind]
        · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
          exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch v)
      · simp [stepInstr, hnf, hval]
        refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
        intro v
        by_cases hv : v = dst
        · subst hv; simp [setKind_eq, setReg_eq, ValMatchesKind]
        · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
          exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch v)
  | addScalar dst a b =>
      simp only [checkInstr] at hchk
      have hra := hwf.regsMatch a
      have hrb := hwf.regsMatch b
      cases hka : env a <;> rw [hka] at hchk hra <;> try contradiction
      cases hkb : env b <;> rw [hkb] at hchk hrb <;> try contradiction
      simp only [Option.some.injEq] at hchk
      subst hchk
      cases hva : st.regs a <;> rw [hva] at hra <;> try exact False.elim hra
      all_goals (cases hvb : st.regs b <;> rw [hvb] at hrb <;> try exact False.elim hrb)
      all_goals
        simp [stepInstr, hnf, hva, hvb]
        refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
        intro v
        by_cases hv : v = dst
        · subst hv; simp [setKind_eq, setReg_eq, ValMatchesKind]
        · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
          exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch v)
  | rcDup v =>
      simp only [checkInstr] at hchk
      have hreg := hwf.regsMatch v
      cases hk : env v <;> rw [hk] at hchk hreg <;> try contradiction
      simp only [Option.some.injEq] at hchk
      subst hchk
      cases hval : st.regs v <;> rw [hval] at hreg <;> try exact False.elim hreg
      rename_i addr
      rcases hreg with ⟨hlt, hrc⟩
      have hget := listGet?_of_lt st.heap addr hlt
      have hrc0 : (st.heap[addr]'hlt).rc ≠ 0 := by omega
      have hfree : allNoStackPtr (st.heap[addr]'hlt).escapedSlots = true := by
        have hall := hwf.heapNoStack
        simp [heapFreeOfStackPtrs, List.all_eq_true] at hall
        exact hall (st.heap[addr]'hlt) (List.getElem_mem hlt)
      simp [stepInstr, hnf, hval, hget, hrc0]
      refine ⟨rfl, hact, ?_, heapFreeOfStackPtrs_listSet _ _ _ hwf.heapNoStack hfree, hwf.callsNoStack⟩
      intro x
      have hm := valMatchesKind_mono_heap_update st addr
        { st.heap[addr]'hlt with rc := (st.heap[addr]'hlt).rc + 1 }
        (Nat.succ_le_succ (Nat.zero_le _)) (env x) (st.regs x) (hwf.regsMatch x)
      exact valMatchesKind_mono_fields rfl rfl rfl hm
  | rcDrop v =>
      simp only [checkInstr] at hchk
      have hreg := hwf.regsMatch v
      cases hk : env v <;> rw [hk] at hchk hreg <;> try contradiction
      simp only [Option.some.injEq] at hchk
      subst hchk
      cases hval : st.regs v <;> rw [hval] at hreg <;> try exact False.elim hreg
      rename_i addr
      rcases hreg with ⟨hlt, hrc⟩
      have hget := listGet?_of_lt st.heap addr hlt
      have hrc0 : (st.heap[addr]'hlt).rc ≠ 0 := by omega
      have hnewRc : (if (st.heap[addr]'hlt).rc > 1 then (st.heap[addr]'hlt).rc - 1 else 1) ≥ 1 := by
        split <;> (try rename_i hgt; simp only [gt_iff_lt] at hgt) <;> omega
      have hfree : allNoStackPtr (st.heap[addr]'hlt).escapedSlots = true := by
        have hall := hwf.heapNoStack
        simp [heapFreeOfStackPtrs, List.all_eq_true] at hall
        exact hall (st.heap[addr]'hlt) (List.getElem_mem hlt)
      simp [stepInstr, hnf, hval, hget, hrc0]
      refine ⟨rfl, hact, ?_, heapFreeOfStackPtrs_listSet _ _ _ hwf.heapNoStack hfree, hwf.callsNoStack⟩
      intro x
      have hm := valMatchesKind_mono_heap_update st addr
        { st.heap[addr]'hlt with rc := if (st.heap[addr]'hlt).rc > 1 then (st.heap[addr]'hlt).rc - 1 else 1 }
        hnewRc (env x) (st.regs x) (hwf.regsMatch x)
      exact valMatchesKind_mono_fields rfl rfl rfl hm
  | boxAny dst src =>
      simp only [checkInstr] at hchk
      cases ht2 : (env src).isTier2Stack
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk
        subst hchk
        have hno := valMatchesKind_non_tier2_noStackPtr st (env src) (st.regs src) (hwf.regsMatch src) ht2
        simp [stepInstr, hnf, hno]
        refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
        intro v
        by_cases hv : v = dst
        · subst hv; simp [setKind_eq, setReg_eq, ValMatchesKind, hno]
        · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
          exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch v)
      · simp [ht2] at hchk
  | heapStore container val =>
      simp only [checkInstr] at hchk
      have hregc := hwf.regsMatch container
      cases hk : env container <;> rw [hk] at hchk hregc <;> try contradiction
      cases ht2 : (env val).isTier2Stack
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk
        subst hchk
        have hno := valMatchesKind_non_tier2_noStackPtr st (env val) (st.regs val) (hwf.regsMatch val) ht2
        cases hvalc : st.regs container <;> rw [hvalc] at hregc <;> try exact False.elim hregc
        rename_i addr
        rcases hregc with ⟨hlt, hrc⟩
        have hget := listGet?_of_lt st.heap addr hlt
        have hrc0 : (st.heap[addr]'hlt).rc ≠ 0 := by omega
        have hfree : allNoStackPtr (st.heap[addr]'hlt).escapedSlots = true := by
          have hall := hwf.heapNoStack
          simp [heapFreeOfStackPtrs, List.all_eq_true] at hall
          exact hall (st.heap[addr]'hlt) (List.getElem_mem hlt)
        have hfree' := allNoStackPtr_append _ _ hfree hno
        simp [stepInstr, hnf, hvalc, hno, hget, hrc0]
        refine ⟨rfl, hact, ?_, heapFreeOfStackPtrs_listSet _ _ _ hwf.heapNoStack hfree', hwf.callsNoStack⟩
        intro x
        exact valMatchesKind_mono_fields rfl rfl rfl
          (valMatchesKind_mono_heap_update st addr
            { st.heap[addr]'hlt with escapedSlots := (st.heap[addr]'hlt).escapedSlots ++ [st.regs val] }
            hrc _ _ (hwf.regsMatch x))
      · simp [ht2] at hchk
  | escapingCall arg =>
      simp only [checkInstr] at hchk
      cases ht2 : (env arg).isTier2Stack
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk
        subst hchk
        have hno := valMatchesKind_non_tier2_noStackPtr st (env arg) (st.regs arg) (hwf.regsMatch arg) ht2
        simp [stepInstr, hnf, hno]
        refine ⟨rfl, hact, ?_, hwf.heapNoStack, allNoStackPtr_append _ _ hwf.callsNoStack hno⟩
        intro v
        exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch v)
      · simp [ht2] at hchk
  | phiJoin dst lhs rhs takeLeft =>
      simp only [checkInstr] at hchk
      split at hchk
      · rename_i heq
        simp only [Option.some.injEq] at hchk
        subst hchk
        simp [stepInstr, hnf]
        refine ⟨rfl, hact, ?_, hwf.heapNoStack, hwf.callsNoStack⟩
        intro v
        by_cases hv : v = dst
        · subst hv
          simp only [setKind_eq, setReg_eq]
          cases takeLeft
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [heq]
            exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch rhs)
          · simp only [↓reduceIte]
            exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch lhs)
        · simp only [setKind_ne _ _ _ _ hv, setReg_ne _ _ _ _ hv]
          exact valMatchesKind_mono_fields rfl rfl rfl (hwf.regsMatch v)
      · contradiction

/-- Inductive multi-step preservation theorem over arbitrary instruction lists. -/
theorem execList_preserves_wf (body : List Instr) (env env' : KindEnv) (st : ExecState)
    (hwf : StateWF env st) (hchk : checkInstrList env body = some env') :
    StateWF env' (execList st body) := by
  induction body generalizing env st with
  | nil =>
      simp [checkInstrList] at hchk
      subst hchk
      exact hwf
  | cons i is ih =>
      simp only [checkInstrList] at hchk
      cases hi : checkInstr env i with
      | none => simp [hi] at hchk
      | some env1 =>
          simp only [hi] at hchk
          exact ih env1 (stepInstr st i) (stepInstr_preserves_wf env env1 st i hwf hi) hchk

/-- Frame-exit zero-UAF theorem: deactivating the stack frame never leaves a dangling
    Tier-2 pointer in the return value, heap containers, or escaping calls. -/
theorem exitFrame_no_uaf (env : KindEnv) (st : ExecState) (retVar : VarId)
    (hwf : StateWF env st) (he1 : (env retVar).isTier2Stack = false) :
    (exitFrame st retVar).fault = .none := by
  have hret := valMatchesKind_non_tier2_noStackPtr st (env retVar) (st.regs retVar) (hwf.regsMatch retVar) he1
  simp [exitFrame, hwf.noFault, hret, hwf.heapNoStack, hwf.callsNoStack]

/-- Master End-to-End Soundness Theorem:
    Every program accepted by `checkProg` executes with ZERO faults — simultaneously
    guaranteeing zero `ptr[-16]` RC header corruption (`E4`), zero UAF on frame exit (`E1`),
    zero heap container escapes (`E2`), zero `#any` escapes (`E3`), zero escaping-call
    escapes (`E5`), and zero PHI pointer-kind mixing (`E6`). -/
theorem verified_prog_sound (p : Prog) (env' : KindEnv)
    (hchk : checkProg p = some env') :
    (execProg p).fault = .none := by
  unfold checkProg at hchk
  cases hbody : checkInstrList emptyKindEnv p.body with
  | none => simp [hbody] at hchk
  | some env1 =>
      simp only [hbody] at hchk
      cases he1 : (env1 p.retVar).isTier2Stack with
      | true => simp [he1] at hchk
      | false =>
          simp only [he1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk
          subst hchk
          have hwf := execList_preserves_wf p.body emptyKindEnv env1 (initExecState 1)
            (initExecState_wf 1) hbody
          exact exitFrame_no_uaf env1 _ p.retVar hwf he1

/-! ### Zero Heap Allocation & Zero RC Overhead for Pure Tier-2 Promoted Programs -/

/-- True iff an instruction performs no Tier-4 heap allocation and no Perceus RC operations. -/
def Instr.isPureTier2 : Instr → Bool
  | .allocArr _ _ _ promote    => promote
  | .allocStruct _ _ _ promote => promote
  | .rcDup _                   => false
  | .rcDrop _                  => false
  | _                          => true

/-- True iff every instruction in a program body is pure Tier-2 (no heap allocs, no RC ops). -/
def isPureTier2Body (body : List Instr) : Bool :=
  body.all Instr.isPureTier2

theorem stepInstr_pure_tier2_preserves_zero_overhead (st : ExecState) (ins : Instr)
    (hp : ins.isPureTier2 = true)
    (hha : st.heapAllocs = 0) (hrc : st.rcOps = 0) (hhdr : st.headerBytesAllocated = 0) :
    (stepInstr st ins).heapAllocs = 0 ∧
    (stepInstr st ins).rcOps = 0 ∧
    (stepInstr st ins).headerBytesAllocated = 0 := by
  by_cases hnf : st.fault = .none
  · cases ins <;> simp only [Instr.isPureTier2] at hp
    all_goals try contradiction
    all_goals simp only [stepInstr, hnf, ne_eq, not_true_eq_false, ↓reduceIte, hp]
    all_goals repeat (first | exact ⟨hha, hrc, hhdr⟩ | split)
  · simp [stepInstr, hnf, hha, hrc, hhdr]

theorem execList_pure_tier2_zero_overhead (body : List Instr) (st : ExecState)
    (hp : isPureTier2Body body = true)
    (hha : st.heapAllocs = 0) (hrc : st.rcOps = 0) (hhdr : st.headerBytesAllocated = 0) :
    (execList st body).heapAllocs = 0 ∧
    (execList st body).rcOps = 0 ∧
    (execList st body).headerBytesAllocated = 0 := by
  induction body generalizing st with
  | nil => exact ⟨hha, hrc, hhdr⟩
  | cons i is ih =>
      simp only [isPureTier2Body, List.all_cons, Bool.and_eq_true] at hp
      have h1 := stepInstr_pure_tier2_preserves_zero_overhead st i hp.1 hha hrc hhdr
      exact ih (stepInstr st i) hp.2 h1.1 h1.2.1 h1.2.2

/-- Pure Tier-2 Zero-Heap / Zero-RC Theorem:
    Every pure Tier-2 program incurs strictly 0 heap allocations, 0 RC operations,
    and 0 Perceus RC header bytes. -/
theorem pure_tier2_prog_zero_heap_and_rc (p : Prog) (hp : isPureTier2Body p.body = true) :
    (execProg p).heapAllocs = 0 ∧
    (execProg p).rcOps = 0 ∧
    (execProg p).headerBytesAllocated = 0 := by
  have h := execList_pure_tier2_zero_overhead p.body (initExecState 1) hp rfl rfl rfl
  dsimp only [execProg, exitFrame]
  rcases h with ⟨hha, hrc, hhdr⟩
  split
  · exact ⟨hha, hrc, hhdr⟩
  · split
    · exact ⟨hha, hrc, hhdr⟩
    · split <;> exact ⟨hha, hrc, hhdr⟩

/-! ### Exact Value & `#outOfBounds` Equivalence (Lockstep Bisimulation vs. Tier-4 Heap) -/

/-- Demote a single instruction so that every Tier-2 stack array/struct becomes a Tier-4 heap object. -/
def demoteToHeapInstr : Instr → Instr
  | .allocArr dst len initVal _    => .allocArr dst len initVal false
  | .allocStruct dst nFields initVal _ => .allocStruct dst nFields initVal false
  | other                          => other

/-- Demote an entire program to reference Tier-4 Perceus heap allocation. -/
def demoteToHeapProg (p : Prog) : Prog :=
  { body := p.body.map demoteToHeapInstr, retVar := p.retVar }

/-- Value-level bisimulation relation connecting a Tier-2 stack-promoted value to its
    reference Tier-4 heap value via injective, range-disjoint maps `slotMap` and `heapMap`. -/
def ValBisim (slotMap : SlotId → HeapId) (heapMap : HeapId → HeapId) : Val → Val → Prop
  | .vScalar z1, .vScalar z2 => z1 = z2
  | .vOutOfBounds, .vOutOfBounds => True
  | .vStackPtr slot _ _ _, .vHeapPtr addr => addr = slotMap slot
  | .vHeapPtr h1, .vHeapPtr h2 => h2 = heapMap h1
  | .vAny i1, .vAny i2 => ValBisim slotMap heapMap i1 i2
  | _, _ => False

theorem valBisim_noStackPtr (slotMap : SlotId → HeapId) (heapMap : HeapId → HeapId)
    (v1 v2 : Val) (hb : ValBisim slotMap heapMap v1 v2) (hno : v1.noStackPtr = true) :
    v2.noStackPtr = true := by
  induction v1 generalizing v2 with
  | vScalar z =>
      cases v2 <;> simp [ValBisim, Val.noStackPtr] at hb ⊢
  | vOutOfBounds =>
      cases v2 <;> simp [ValBisim, Val.noStackPtr] at hb ⊢
  | vStackPtr _ _ _ _ =>
      simp [Val.noStackPtr] at hno
  | vHeapPtr h1 =>
      cases v2 <;> simp [ValBisim, Val.noStackPtr] at hb ⊢
  | vAny i1 ih =>
      cases v2 <;> simp [ValBisim, Val.noStackPtr] at hb hno ⊢
      exact ih _ hb hno

/-- Lockstep state bisimulation between a Tier-2 stack-promoted execution `stS` and
    the reference Tier-4 Perceus heap execution `stH`. -/
structure StatesBisim (env : KindEnv) (stS stH : ExecState)
    (slotMap : SlotId → HeapId) (heapMap : HeapId → HeapId) : Prop where
  wfS           : StateWF env stS
  noFaultH      : stH.fault = .none
  activeH       : stH.frameActive = true
  slotMapBound  : ∀ s, s < stS.stack.length → slotMap s < stH.heap.length
  heapMapBound  : ∀ h, h < stS.heap.length → heapMap h < stH.heap.length
  slotMapInj    : ∀ s1 s2, s1 < stS.stack.length → s2 < stS.stack.length →
                    slotMap s1 = slotMap s2 → s1 = s2
  heapMapInj    : ∀ h1 h2, h1 < stS.heap.length → h2 < stS.heap.length →
                    heapMap h1 = heapMap h2 → h1 = h2
  mapsDisjoint  : ∀ s h, s < stS.stack.length → h < stS.heap.length →
                    slotMap s ≠ heapMap h
  stackDataEq   : ∀ (s : SlotId) (hs : s < stS.stack.length),
                    let hh := slotMapBound s hs
                    (stH.heap[slotMap s]'hh).rc ≥ 1 ∧
                    (stH.heap[slotMap s]'hh).elems = (stS.stack[s]'hs).elems ∧
                    (stH.heap[slotMap s]'hh).isArr = (stS.stack[s]'hs).isArr ∧
                    (stH.heap[slotMap s]'hh).size = (stS.stack[s]'hs).size
  heapDataEq    : ∀ (h : HeapId) (hh1 : h < stS.heap.length),
                    let hh2 := heapMapBound h hh1
                    (stH.heap[heapMap h]'hh2).rc ≥ 1 ∧
                    (stH.heap[heapMap h]'hh2).elems = (stS.heap[h]'hh1).elems ∧
                    (stH.heap[heapMap h]'hh2).isArr = (stS.heap[h]'hh1).isArr ∧
                    (stH.heap[heapMap h]'hh2).size = (stS.heap[h]'hh1).size
  regsBisim     : ∀ v : VarId, ValBisim slotMap heapMap (stS.regs v) (stH.regs v)

theorem initStatesBisim (fid : Nat) :
    StatesBisim emptyKindEnv (initExecState fid) (initExecState fid) id id where
  wfS          := initExecState_wf fid
  noFaultH     := rfl
  activeH      := rfl
  slotMapBound := fun _ h => by simp [initExecState] at h
  heapMapBound := fun _ h => by simp [initExecState] at h
  slotMapInj   := fun _ _ h => by simp [initExecState] at h
  heapMapInj   := fun _ _ h => by simp [initExecState] at h
  mapsDisjoint := fun _ _ h => by simp [initExecState] at h
  stackDataEq  := fun _ h => by simp [initExecState] at h
  heapDataEq   := fun _ h => by simp [initExecState] at h
  regsBisim    := fun _ => rfl

private theorem valBisim_extend_slotMap (slotMap : SlotId → HeapId) (heapMap : HeapId → HeapId)
    (stS : ExecState) (k : PtrKind) (v1 v2 : Val)
    (hm : ValMatchesKind stS k v1) (hb : ValBisim slotMap heapMap v1 v2)
    (newAddr : HeapId) :
    ValBisim (fun s => if s = stS.stack.length then newAddr else slotMap s) heapMap v1 v2 := by
  cases k with
  | pkScalar =>
      cases v1 <;> first | exact False.elim hm | (cases v2 <;> exact hb)
  | pkTier2StackArr len =>
      cases v1 with
      | vStackPtr slot fid isArr sz =>
          rcases hm with ⟨_, _, _, hlt, _⟩
          have hne : slot ≠ stS.stack.length := Nat.ne_of_lt hlt
          cases v2 with
          | vHeapPtr addr => simpa [ValBisim, hne] using hb
          | _ => exact False.elim hb
      | _ => exact False.elim hm
  | pkTier2StackStruct nFields =>
      cases v1 with
      | vStackPtr slot fid isArr sz =>
          rcases hm with ⟨_, _, _, hlt, _⟩
          have hne : slot ≠ stS.stack.length := Nat.ne_of_lt hlt
          cases v2 with
          | vHeapPtr addr => simpa [ValBisim, hne] using hb
          | _ => exact False.elim hb
      | _ => exact False.elim hm
  | pkTier4HeapRc =>
      cases v1 <;> first | exact False.elim hm | (cases v2 <;> exact hb)
  | pkPolyAny =>
      have hno : v1.noStackPtr = true := by
        cases v1 <;> first | exact False.elim hm | exact hm
      clear hm
      induction v1 generalizing v2 with
      | vScalar _ => cases v2 <;> exact hb
      | vOutOfBounds => cases v2 <;> exact hb
      | vStackPtr _ _ _ _ => simp [Val.noStackPtr] at hno
      | vHeapPtr _ => cases v2 <;> exact hb
      | vAny i1 ih =>
          cases v2 with
          | vAny i2 => exact ih i2 hb hno
          | _ => cases hb

/-- Recursive bound predicate: every `vHeapPtr h` inside `v` satisfies `h < bound`. -/
def Val.heapPtrsLt (bound : Nat) : Val → Prop
  | .vScalar _         => True
  | .vOutOfBounds      => True
  | .vStackPtr _ _ _ _ => True
  | .vHeapPtr h        => h < bound
  | .vAny inner        => inner.heapPtrsLt bound

private theorem valBisim_update_heapMap_of_lt (slotMap : SlotId → HeapId) (heapMap : HeapId → HeapId)
    (bound : Nat) (newAddr : HeapId) (v1 v2 : Val)
    (hb : ValBisim slotMap heapMap v1 v2) (hlt : v1.heapPtrsLt bound) :
    ValBisim slotMap (fun h => if h = bound then newAddr else heapMap h) v1 v2 := by
  induction v1 generalizing v2 with
  | vScalar _ => cases v2 <;> exact hb
  | vOutOfBounds => cases v2 <;> exact hb
  | vStackPtr _ _ _ _ => cases v2 <;> exact hb
  | vHeapPtr h1 =>
      have hne : h1 ≠ bound := Nat.ne_of_lt hlt
      cases v2 with
      | vHeapPtr h2 => simpa [ValBisim, hne] using hb
      | _ => cases hb
  | vAny i1 ih =>
      cases v2 with
      | vAny i2 => exact ih i2 hb hlt
      | _ => cases hb

/-- Strengthened bisimulation also tracking `Val.heapPtrsLt stS.heap.length` for every register
    (needed only for nested `vAny (vHeapPtr h)` values when extending `heapMap`). -/
structure StatesBisimFull (env : KindEnv) (stS stH : ExecState)
    (slotMap : SlotId → HeapId) (heapMap : HeapId → HeapId) : Prop extends
    StatesBisim env stS stH slotMap heapMap where
  regsHeapLt : ∀ v : VarId, (stS.regs v).heapPtrsLt stS.heap.length

theorem initStatesBisimFull (fid : Nat) :
    StatesBisimFull emptyKindEnv (initExecState fid) (initExecState fid) id id where
  toStatesBisim := initStatesBisim fid
  regsHeapLt    := fun _ => trivial

private theorem val_heapPtrsLt_mono {n m : Nat} (hnm : n ≤ m) (v : Val)
    (h : v.heapPtrsLt n) : v.heapPtrsLt m := by
  induction v with
  | vScalar _ => trivial
  | vOutOfBounds => trivial
  | vStackPtr _ _ _ _ => trivial
  | vHeapPtr a => exact Nat.lt_of_lt_of_le h hnm
  | vAny inner ih => exact ih h

private theorem readSignedElem_bisim (slotMap : SlotId → HeapId) (heapMap : HeapId → HeapId)
    (elems : List Int) (len : Nat) (idx : Int) :
    ValBisim slotMap heapMap (readSignedElem elems len idx) (readSignedElem elems len idx) := by
  unfold readSignedElem
  split
  · cases listGet? elems idx.toNat <;> simp [ValBisim]
  · trivial

private theorem readSignedElem_heapPtrsLt (bound : Nat) (elems : List Int) (len : Nat) (idx : Int) :
    (readSignedElem elems len idx).heapPtrsLt bound := by
  unfold readSignedElem
  split
  · cases listGet? elems idx.toNat <;> trivial
  · trivial

/-- Inductive single-step lockstep bisimulation theorem:
    Executing any verified instruction `ins` on the Tier-2 stack-promoted state `stS`
    and executing `demoteToHeapInstr ins` on the reference Tier-4 heap state `stH`
    preserves `StatesBisimFull` (exact payload, bounds, and value equivalence). -/
theorem stepInstr_bisim (env env' : KindEnv) (stS stH : ExecState)
    (slotMap : SlotId → HeapId) (heapMap : HeapId → HeapId) (ins : Instr)
    (hb : StatesBisimFull env stS stH slotMap heapMap)
    (hchk : checkInstr env ins = some env') :
    ∃ slotMap' heapMap',
      StatesBisimFull env' (stepInstr stS ins) (stepInstr stH (demoteToHeapInstr ins))
        slotMap' heapMap' := by
  have hwf' := stepInstr_preserves_wf env env' stS ins hb.wfS hchk
  have hnfS := hb.wfS.noFault
  have hactS := hb.wfS.active
  have hnfH := hb.noFaultH
  have hactH := hb.activeH
  have hnfS' : ¬(stS.fault ≠ .none) := by simp [hnfS]
  have hnfH' : ¬(stH.fault ≠ .none) := by simp [hnfH]
  have hactSF : (!stS.frameActive) = false := by simp [hactS]
  have hfidF : (stS.frameId ≠ stS.frameId ∨ (!stS.frameActive) = true) ↔ False := by simp [hactS]
  cases ins with
  | allocArr dst len initVal promote =>
      cases promote with
      | true =>
          let slotMap' : SlotId → HeapId :=
            fun s => if s = stS.stack.length then stH.heap.length else slotMap s
          refine ⟨slotMap', heapMap, ?_⟩
          simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', ↓reduceIte, Bool.false_eq_true]
          refine
            { wfS := by simpa [stepInstr, hnfS'] using hwf'
              noFaultH := hnfH
              activeH := hactH
              slotMapBound := ?_
              heapMapBound := ?_
              slotMapInj := ?_
              heapMapInj := ?_
              mapsDisjoint := ?_
              stackDataEq := ?_
              heapDataEq := ?_
              regsBisim := ?_
              regsHeapLt := ?_ }
          · intro s hs
            simp only [List.length_append, List.length_singleton] at hs ⊢
            by_cases heq : s = stS.stack.length
            · simp [slotMap', heq]
            · have hlt : s < stS.stack.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hs) heq
              simp only [slotMap', heq, ↓reduceIte]
              exact Nat.lt_succ_of_lt (hb.slotMapBound s hlt)
          · intro h hh
            simp only [List.length_append, List.length_singleton]
            exact Nat.lt_succ_of_lt (hb.heapMapBound h hh)
          · intro s1 s2 hs1 hs2 heq
            simp only [List.length_append, List.length_singleton] at hs1 hs2
            by_cases h1 : s1 = stS.stack.length <;> by_cases h2 : s2 = stS.stack.length
            · omega
            · have hlt2 : s2 < stS.stack.length := by omega
              have hltH := hb.slotMapBound s2 hlt2
              simp only [slotMap', h1, h2, ↓reduceIte] at heq
              exact absurd heq (Nat.ne_of_gt hltH)
            · have hlt1 : s1 < stS.stack.length := by omega
              have hltH := hb.slotMapBound s1 hlt1
              simp only [slotMap', h1, h2, ↓reduceIte] at heq
              exact absurd heq (Nat.ne_of_lt hltH)
            · simp [slotMap', h1, h2] at heq
              exact hb.slotMapInj s1 s2 (by omega) (by omega) heq
          · exact hb.heapMapInj
          · intro s h hs hh
            simp only [List.length_append, List.length_singleton] at hs
            by_cases heq : s = stS.stack.length
            · have hltH := hb.heapMapBound h hh
              simp only [slotMap', heq, ↓reduceIte]
              exact Nat.ne_of_gt hltH
            · simp only [slotMap', heq, ↓reduceIte]
              exact hb.mapsDisjoint s h (by omega) hh
          · intro s hs
            simp only [List.length_append, List.length_singleton] at hs
            by_cases heq : s = stS.stack.length
            · subst heq
              simp [slotMap']
            · have hlt : s < stS.stack.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hs) heq
              have hltH := hb.slotMapBound s hlt
              simp only [slotMap', heq, ↓reduceIte]
              simpa [List.getElem_append_left hlt, List.getElem_append_left hltH] using hb.stackDataEq s hlt
          · intro h hh
            have hltH := hb.heapMapBound h hh
            simpa [List.getElem_append_left hltH] using hb.heapDataEq h hh
          · intro v
            by_cases hv : v = dst
            · subst hv
              simp [setReg_eq, ValBisim, slotMap']
            · simp only [setReg_ne _ _ _ _ hv]
              exact valBisim_extend_slotMap slotMap heapMap stS (env v) (stS.regs v) (stH.regs v)
                (hb.wfS.regsMatch v) (hb.regsBisim v) stH.heap.length
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, Val.heapPtrsLt]
            · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v
      | false =>
          let heapMap' : HeapId → HeapId :=
            fun h => if h = stS.heap.length then stH.heap.length else heapMap h
          refine ⟨slotMap, heapMap', ?_⟩
          simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', ↓reduceIte, Bool.false_eq_true]
          refine
            { wfS := by simpa [stepInstr, hnfS'] using hwf'
              noFaultH := hnfH
              activeH := hactH
              slotMapBound := ?_
              heapMapBound := ?_
              slotMapInj := hb.slotMapInj
              heapMapInj := ?_
              mapsDisjoint := ?_
              stackDataEq := ?_
              heapDataEq := ?_
              regsBisim := ?_
              regsHeapLt := ?_ }
          · intro s hs
            simp only [List.length_append, List.length_singleton]
            exact Nat.lt_succ_of_lt (hb.slotMapBound s hs)
          · intro h hh
            simp only [List.length_append, List.length_singleton] at hh ⊢
            by_cases heq : h = stS.heap.length
            · simp [heapMap', heq]
            · simp only [heapMap', heq, ↓reduceIte]
              exact Nat.lt_succ_of_lt (hb.heapMapBound h (by omega))
          · intro h1 h2 hh1 hh2 heq
            simp only [List.length_append, List.length_singleton] at hh1 hh2
            by_cases e1 : h1 = stS.heap.length <;> by_cases e2 : h2 = stS.heap.length
            · omega
            · have hlt2 := hb.heapMapBound h2 (by omega)
              simp only [heapMap', e1, e2, ↓reduceIte] at heq
              exact absurd heq (Nat.ne_of_gt hlt2)
            · have hlt1 := hb.heapMapBound h1 (by omega)
              simp only [heapMap', e1, e2, ↓reduceIte] at heq
              exact absurd heq (Nat.ne_of_lt hlt1)
            · simp [heapMap', e1, e2] at heq
              exact hb.heapMapInj h1 h2 (by omega) (by omega) heq
          · intro s h hs hh
            simp only [List.length_append, List.length_singleton] at hh
            by_cases heq : h = stS.heap.length
            · have hltH := hb.slotMapBound s hs
              simp only [heapMap', heq, ↓reduceIte]
              exact Nat.ne_of_lt hltH
            · simp only [heapMap', heq, ↓reduceIte]
              exact hb.mapsDisjoint s h hs (by omega)
          · intro s hs
            have hltH := hb.slotMapBound s hs
            simpa [List.getElem_append_left hltH] using hb.stackDataEq s hs
          · intro h hh
            simp only [List.length_append, List.length_singleton] at hh
            by_cases heq : h = stS.heap.length
            · subst heq; simp [heapMap']
            · have hlt : h < stS.heap.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hh) heq
              have hltH := hb.heapMapBound h hlt
              simp only [heapMap', heq, ↓reduceIte]
              simpa [List.getElem_append_left hlt, List.getElem_append_left hltH] using hb.heapDataEq h hlt
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, ValBisim, heapMap']
            · simp only [setReg_ne _ _ _ _ hv]
              exact valBisim_update_heapMap_of_lt slotMap heapMap stS.heap.length stH.heap.length
                (stS.regs v) (stH.regs v) (hb.regsBisim v) (hb.regsHeapLt v)
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, Val.heapPtrsLt]
            · simp only [setReg_ne _ _ _ _ hv]
              exact val_heapPtrsLt_mono (by simp) _ (hb.regsHeapLt v)
  | allocStruct dst nFields initVal promote =>
      cases promote with
      | true =>
          let slotMap' : SlotId → HeapId :=
            fun s => if s = stS.stack.length then stH.heap.length else slotMap s
          refine ⟨slotMap', heapMap, ?_⟩
          simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', ↓reduceIte, Bool.false_eq_true]
          refine
            { wfS := by simpa [stepInstr, hnfS'] using hwf'
              noFaultH := hnfH
              activeH := hactH
              slotMapBound := ?_
              heapMapBound := ?_
              slotMapInj := ?_
              heapMapInj := hb.heapMapInj
              mapsDisjoint := ?_
              stackDataEq := ?_
              heapDataEq := ?_
              regsBisim := ?_
              regsHeapLt := ?_ }
          · intro s hs
            simp only [List.length_append, List.length_singleton] at hs ⊢
            by_cases heq : s = stS.stack.length
            · simp [slotMap', heq]
            · simp only [slotMap', heq, ↓reduceIte]
              exact Nat.lt_succ_of_lt (hb.slotMapBound s (by omega))
          · intro h hh
            simp only [List.length_append, List.length_singleton]
            exact Nat.lt_succ_of_lt (hb.heapMapBound h hh)
          · intro s1 s2 hs1 hs2 heq
            simp only [List.length_append, List.length_singleton] at hs1 hs2
            by_cases h1 : s1 = stS.stack.length <;> by_cases h2 : s2 = stS.stack.length
            · omega
            · have hltH := hb.slotMapBound s2 (by omega)
              simp only [slotMap', h1, h2, ↓reduceIte] at heq
              exact absurd heq (Nat.ne_of_gt hltH)
            · have hltH := hb.slotMapBound s1 (by omega)
              simp only [slotMap', h1, h2, ↓reduceIte] at heq
              exact absurd heq (Nat.ne_of_lt hltH)
            · simp [slotMap', h1, h2] at heq
              exact hb.slotMapInj s1 s2 (by omega) (by omega) heq
          · intro s h hs hh
            simp only [List.length_append, List.length_singleton] at hs
            by_cases heq : s = stS.stack.length
            · have hltH := hb.heapMapBound h hh
              simp only [slotMap', heq, ↓reduceIte]
              exact Nat.ne_of_gt hltH
            · simp only [slotMap', heq, ↓reduceIte]
              exact hb.mapsDisjoint s h (by omega) hh
          · intro s hs
            simp only [List.length_append, List.length_singleton] at hs
            by_cases heq : s = stS.stack.length
            · subst heq; simp [slotMap']
            · have hlt : s < stS.stack.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hs) heq
              have hltH := hb.slotMapBound s hlt
              simp only [slotMap', heq, ↓reduceIte]
              simpa [List.getElem_append_left hlt, List.getElem_append_left hltH] using hb.stackDataEq s hlt
          · intro h hh
            have hltH := hb.heapMapBound h hh
            simpa [List.getElem_append_left hltH] using hb.heapDataEq h hh
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, ValBisim, slotMap']
            · simp only [setReg_ne _ _ _ _ hv]
              exact valBisim_extend_slotMap slotMap heapMap stS (env v) (stS.regs v) (stH.regs v)
                (hb.wfS.regsMatch v) (hb.regsBisim v) stH.heap.length
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, Val.heapPtrsLt]
            · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v
      | false =>
          let heapMap' : HeapId → HeapId :=
            fun h => if h = stS.heap.length then stH.heap.length else heapMap h
          refine ⟨slotMap, heapMap', ?_⟩
          simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', ↓reduceIte, Bool.false_eq_true]
          refine
            { wfS := by simpa [stepInstr, hnfS'] using hwf'
              noFaultH := hnfH
              activeH := hactH
              slotMapBound := ?_
              heapMapBound := ?_
              slotMapInj := hb.slotMapInj
              heapMapInj := ?_
              mapsDisjoint := ?_
              stackDataEq := ?_
              heapDataEq := ?_
              regsBisim := ?_
              regsHeapLt := ?_ }
          · intro s hs
            simp only [List.length_append, List.length_singleton]
            exact Nat.lt_succ_of_lt (hb.slotMapBound s hs)
          · intro h hh
            simp only [List.length_append, List.length_singleton] at hh ⊢
            by_cases heq : h = stS.heap.length
            · simp [heapMap', heq]
            · simp only [heapMap', heq, ↓reduceIte]
              exact Nat.lt_succ_of_lt (hb.heapMapBound h (by omega))
          · intro h1 h2 hh1 hh2 heq
            simp only [List.length_append, List.length_singleton] at hh1 hh2
            by_cases e1 : h1 = stS.heap.length <;> by_cases e2 : h2 = stS.heap.length
            · omega
            · have hlt2 := hb.heapMapBound h2 (by omega)
              simp only [heapMap', e1, e2, ↓reduceIte] at heq
              exact absurd heq (Nat.ne_of_gt hlt2)
            · have hlt1 := hb.heapMapBound h1 (by omega)
              simp only [heapMap', e1, e2, ↓reduceIte] at heq
              exact absurd heq (Nat.ne_of_lt hlt1)
            · simp [heapMap', e1, e2] at heq
              exact hb.heapMapInj h1 h2 (by omega) (by omega) heq
          · intro s h hs hh
            simp only [List.length_append, List.length_singleton] at hh
            by_cases heq : h = stS.heap.length
            · have hltH := hb.slotMapBound s hs
              simp only [heapMap', heq, ↓reduceIte]
              exact Nat.ne_of_lt hltH
            · simp only [heapMap', heq, ↓reduceIte]
              exact hb.mapsDisjoint s h hs (by omega)
          · intro s hs
            have hltH := hb.slotMapBound s hs
            simpa [List.getElem_append_left hltH] using hb.stackDataEq s hs
          · intro h hh
            simp only [List.length_append, List.length_singleton] at hh
            by_cases heq : h = stS.heap.length
            · subst heq; simp [heapMap']
            · have hlt : h < stS.heap.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hh) heq
              have hltH := hb.heapMapBound h hlt
              simp only [heapMap', heq, ↓reduceIte]
              simpa [List.getElem_append_left hlt, List.getElem_append_left hltH] using hb.heapDataEq h hlt
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, ValBisim, heapMap']
            · simp only [setReg_ne _ _ _ _ hv]
              exact valBisim_update_heapMap_of_lt slotMap heapMap stS.heap.length stH.heap.length
                (stS.regs v) (stH.regs v) (hb.regsBisim v) (hb.regsHeapLt v)
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, Val.heapPtrsLt]
            · simp only [setReg_ne _ _ _ _ hv]
              exact val_heapPtrsLt_mono (by simp) _ (hb.regsHeapLt v)
  | arrGet dst arr idx =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [checkInstr] at hchk
      have hreg := hb.wfS.regsMatch arr
      have hrb := hb.regsBisim arr
      cases hk : env arr <;> rw [hk] at hchk hreg <;> try contradiction
      · -- Tier-2 stack array in stS vs Tier-4 heap array in stH
        rename_i len
        cases hvalS : stS.regs arr <;> rw [hvalS] at hreg hrb <;> try exact False.elim hreg
        rename_i slot fid isArr sz
        rcases hreg with ⟨rfl, rfl, rfl, hlt, hlive, hia, hsz, helen⟩
        cases hvalH : stH.regs arr <;> rw [hvalH] at hrb <;> try exact False.elim hrb
        rename_i addr
        simp only [ValBisim] at hrb
        subst hrb
        have hltH := hb.slotMapBound slot hlt
        rcases hb.stackDataEq slot hlt with ⟨hrcH, helemsEq, _, hszEq⟩
        have hgetS := listGet?_of_lt stS.stack slot hlt
        have hgetH := listGet?_of_lt stH.heap (slotMap slot) hltH
        have hrc0 : ¬((stH.heap[slotMap slot]'hltH).rc = 0) := by omega
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hfidF, hvalS, hvalH, hgetS, hgetH,
          hlive, hrc0, ↓reduceIte, Bool.false_eq_true, Bool.not_true]
        refine
          { wfS := by simpa [stepInstr, hnfS', hactS, hvalS, hgetS, hlive] using hwf'
            noFaultH := hnfH
            activeH := hactH
            slotMapBound := hb.slotMapBound
            heapMapBound := hb.heapMapBound
            slotMapInj := hb.slotMapInj
            heapMapInj := hb.heapMapInj
            mapsDisjoint := hb.mapsDisjoint
            stackDataEq := hb.stackDataEq
            heapDataEq := hb.heapDataEq
            regsBisim := ?_
            regsHeapLt := ?_ }
        · intro v
          by_cases hv : v = dst
          · subst hv
            simp only [setReg_eq, helemsEq, hszEq, hsz]
            exact readSignedElem_bisim slotMap heapMap _ _ _
          · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsBisim v
        · intro v
          by_cases hv : v = dst
          · subst hv; simp only [setReg_eq]; exact readSignedElem_heapPtrsLt _ _ _ _
          · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v
      · -- Tier-4 heap array in both stS and stH
        cases hvalS : stS.regs arr <;> rw [hvalS] at hreg hrb <;> try exact False.elim hreg
        rename_i a1
        rcases hreg with ⟨hlt, hrc1⟩
        cases hvalH : stH.regs arr <;> rw [hvalH] at hrb <;> try exact False.elim hrb
        rename_i a2
        simp only [ValBisim] at hrb
        subst hrb
        have hltH := hb.heapMapBound a1 hlt
        rcases hb.heapDataEq a1 hlt with ⟨hrcH, helemsEq, _, hszEq⟩
        have hgetS := listGet?_of_lt stS.heap a1 hlt
        have hgetH := listGet?_of_lt stH.heap (heapMap a1) hltH
        have hrc0S : ¬((stS.heap[a1]'hlt).rc = 0) := by omega
        have hrc0H : ¬((stH.heap[heapMap a1]'hltH).rc = 0) := by omega
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hvalS, hvalH, hgetS, hgetH,
          hrc0S, hrc0H, ↓reduceIte]
        refine
          { wfS := by simpa [stepInstr, hnfS', hvalS, hgetS, hrc0S] using hwf'
            noFaultH := hnfH
            activeH := hactH
            slotMapBound := hb.slotMapBound
            heapMapBound := hb.heapMapBound
            slotMapInj := hb.slotMapInj
            heapMapInj := hb.heapMapInj
            mapsDisjoint := hb.mapsDisjoint
            stackDataEq := hb.stackDataEq
            heapDataEq := hb.heapDataEq
            regsBisim := ?_
            regsHeapLt := ?_ }
        · intro v
          by_cases hv : v = dst
          · subst hv
            simp only [setReg_eq, helemsEq, hszEq]
            exact readSignedElem_bisim slotMap heapMap _ _ _
          · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsBisim v
        · intro v
          by_cases hv : v = dst
          · subst hv; simp only [setReg_eq]; exact readSignedElem_heapPtrsLt _ _ _ _
          · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v
  | arrSet arr idx val =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [checkInstr] at hchk
      have hreg := hb.wfS.regsMatch arr
      have hrb := hb.regsBisim arr
      cases hk : env arr <;> rw [hk] at hchk hreg <;> try contradiction
      · -- Tier-2 stack array in stS vs Tier-4 heap array in stH
        rename_i len
        cases hvalS : stS.regs arr <;> rw [hvalS] at hreg hrb <;> try exact False.elim hreg
        rename_i slot fid isArr sz
        rcases hreg with ⟨rfl, rfl, rfl, hlt, hlive, hia, hsz, helen⟩
        cases hvalH : stH.regs arr <;> rw [hvalH] at hrb <;> try exact False.elim hrb
        rename_i addr
        simp only [ValBisim] at hrb
        subst hrb
        have hltH := hb.slotMapBound slot hlt
        rcases hb.stackDataEq slot hlt with ⟨hrcH, helemsEq, hisEq, hszEq⟩
        have hgetS := listGet?_of_lt stS.stack slot hlt
        have hgetH := listGet?_of_lt stH.heap (slotMap slot) hltH
        have hrc0 : ¬((stH.heap[slotMap slot]'hltH).rc = 0) := by omega
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hfidF, hvalS, hvalH, hgetS, hgetH,
          hlive, hrc0, ↓reduceIte, Bool.false_eq_true, Bool.not_true]
        refine
          { wfS := by simpa [stepInstr, hnfS', hactS, hvalS, hgetS, hlive] using hwf'
            noFaultH := hnfH
            activeH := hactH
            slotMapBound := by intro s hs; rw [listSet_length] at hs ⊢; exact hb.slotMapBound s hs
            heapMapBound := by intro h hh; rw [listSet_length]; exact hb.heapMapBound h hh
            slotMapInj := by intro s1 s2 h1 h2; rw [listSet_length] at h1 h2; exact hb.slotMapInj s1 s2 h1 h2
            heapMapInj := hb.heapMapInj
            mapsDisjoint := by intro s h hs hh; rw [listSet_length] at hs; exact hb.mapsDisjoint s h hs hh
            stackDataEq := ?_
            heapDataEq := ?_
            regsBisim := hb.regsBisim
            regsHeapLt := hb.regsHeapLt }
        · intro s hs
          have hs' : s < stS.stack.length := by rw [listSet_length] at hs; exact hs
          by_cases heq : s = slot
          · subst heq
            simp only [listSet_getElem_eq _ _ _ hlt, listSet_getElem_eq _ _ _ hltH]
            exact ⟨hrcH, by rw [helemsEq, hszEq, hsz], hisEq, hszEq⟩
          · have hneH : slotMap s ≠ slotMap slot := fun h => heq (hb.slotMapInj s slot hs' hlt h)
            simp only [listSet_getElem_ne _ _ _ _ (hb.slotMapBound s hs') hneH,
              listSet_getElem_ne _ _ _ _ hs' heq]
            exact hb.stackDataEq s hs'
        · intro h hh
          have hneH : heapMap h ≠ slotMap slot := Ne.symm (hb.mapsDisjoint slot h hlt hh)
          simp only [listSet_getElem_ne _ _ _ _ (hb.heapMapBound h hh) hneH]
          exact hb.heapDataEq h hh
      · -- Tier-4 heap array in both stS and stH
        cases hvalS : stS.regs arr <;> rw [hvalS] at hreg hrb <;> try exact False.elim hreg
        rename_i a1
        rcases hreg with ⟨hlt, hrc1⟩
        cases hvalH : stH.regs arr <;> rw [hvalH] at hrb <;> try exact False.elim hrb
        rename_i a2
        simp only [ValBisim] at hrb
        subst hrb
        have hltH := hb.heapMapBound a1 hlt
        rcases hb.heapDataEq a1 hlt with ⟨hrcH, helemsEq, hisEq, hszEq⟩
        have hgetS := listGet?_of_lt stS.heap a1 hlt
        have hgetH := listGet?_of_lt stH.heap (heapMap a1) hltH
        have hrc0S : ¬((stS.heap[a1]'hlt).rc = 0) := by omega
        have hrc0H : ¬((stH.heap[heapMap a1]'hltH).rc = 0) := by omega
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hvalS, hvalH, hgetS, hgetH,
          hrc0S, hrc0H, ↓reduceIte]
        refine
          { wfS := by simpa [stepInstr, hnfS', hvalS, hgetS, hrc0S] using hwf'
            noFaultH := hnfH
            activeH := hactH
            slotMapBound := by intro s hs; rw [listSet_length]; exact hb.slotMapBound s hs
            heapMapBound := by intro h hh; rw [listSet_length] at hh ⊢; exact hb.heapMapBound h hh
            slotMapInj := hb.slotMapInj
            heapMapInj := by intro h1 h2 e1 e2; rw [listSet_length] at e1 e2; exact hb.heapMapInj h1 h2 e1 e2
            mapsDisjoint := by intro s h hs hh; rw [listSet_length] at hh; exact hb.mapsDisjoint s h hs hh
            stackDataEq := ?_
            heapDataEq := ?_
            regsBisim := hb.regsBisim
            regsHeapLt := by intro v; rw [listSet_length]; exact hb.regsHeapLt v }
        · intro s hs
          have hneH : slotMap s ≠ heapMap a1 := hb.mapsDisjoint s a1 hs hlt
          simp only [listSet_getElem_ne _ _ _ _ (hb.slotMapBound s hs) hneH]
          exact hb.stackDataEq s hs
        · intro h hh
          have hh' : h < stS.heap.length := by rw [listSet_length] at hh; exact hh
          by_cases heq : h = a1
          · subst heq
            simp only [listSet_getElem_eq _ _ _ hlt, listSet_getElem_eq _ _ _ hltH]
            exact ⟨hrcH, by rw [helemsEq, hszEq], hisEq, hszEq⟩
          · have hneH : heapMap h ≠ heapMap a1 := fun e => heq (hb.heapMapInj h a1 hh' hlt e)
            simp only [listSet_getElem_ne _ _ _ _ (hb.heapMapBound h hh') hneH,
              listSet_getElem_ne _ _ _ _ hh' heq]
            exact hb.heapDataEq h hh'
  | structGet dst stVar field =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [checkInstr] at hchk
      have hreg := hb.wfS.regsMatch stVar
      have hrb := hb.regsBisim stVar
      cases hk : env stVar <;> rw [hk] at hchk hreg <;> try contradiction
      · -- Tier-2 stack struct in stS vs Tier-4 heap struct in stH
        rename_i nFields
        dsimp only at hchk
        split at hchk
        · rename_i hflt
          cases hvalS : stS.regs stVar <;> rw [hvalS] at hreg hrb <;> try exact False.elim hreg
          rename_i slot fid isArr sz
          rcases hreg with ⟨rfl, rfl, rfl, hlt, hlive, hia, hsz, helen⟩
          cases hvalH : stH.regs stVar <;> rw [hvalH] at hrb <;> try exact False.elim hrb
          rename_i addr
          simp only [ValBisim] at hrb
          subst hrb
          have hltH := hb.slotMapBound slot hlt
          rcases hb.stackDataEq slot hlt with ⟨hrcH, helemsEq, _, _⟩
          have hgetS := listGet?_of_lt stS.stack slot hlt
          have hgetH := listGet?_of_lt stH.heap (slotMap slot) hltH
          have hrc0 : ¬((stH.heap[slotMap slot]'hltH).rc = 0) := by omega
          have hflte : field < (stS.stack[slot]'hlt).elems.length := by rw [helen]; exact hflt
          have hfgetS := listGet?_of_lt (stS.stack[slot]'hlt).elems field hflte
          have hfgetH : listGet? (stH.heap[slotMap slot]'hltH).elems field =
              some ((stS.stack[slot]'hlt).elems[field]'hflte) := by rw [helemsEq]; exact hfgetS
          simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hfidF, hvalS, hvalH, hgetS, hgetH,
            hlive, hrc0, hflt, hfgetS, hfgetH, ↓reduceIte, Bool.false_eq_true, Bool.not_true]
          refine
            { wfS := by simpa [stepInstr, hnfS', hactS, hvalS, hgetS, hlive, hflt, hfgetS] using hwf'
              noFaultH := hnfH
              activeH := hactH
              slotMapBound := hb.slotMapBound
              heapMapBound := hb.heapMapBound
              slotMapInj := hb.slotMapInj
              heapMapInj := hb.heapMapInj
              mapsDisjoint := hb.mapsDisjoint
              stackDataEq := hb.stackDataEq
              heapDataEq := hb.heapDataEq
              regsBisim := ?_
              regsHeapLt := ?_ }
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, ValBisim]
            · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsBisim v
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, Val.heapPtrsLt]
            · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v
        · contradiction
      · -- Tier-4 heap struct in both
        cases hvalS : stS.regs stVar <;> rw [hvalS] at hreg hrb <;> try exact False.elim hreg
        rename_i a1
        rcases hreg with ⟨hlt, hrc1⟩
        cases hvalH : stH.regs stVar <;> rw [hvalH] at hrb <;> try exact False.elim hrb
        rename_i a2
        simp only [ValBisim] at hrb
        subst hrb
        have hltH := hb.heapMapBound a1 hlt
        rcases hb.heapDataEq a1 hlt with ⟨hrcH, helemsEq, _, _⟩
        have hgetS := listGet?_of_lt stS.heap a1 hlt
        have hgetH := listGet?_of_lt stH.heap (heapMap a1) hltH
        have hrc0S : ¬((stS.heap[a1]'hlt).rc = 0) := by omega
        have hrc0H : ¬((stH.heap[heapMap a1]'hltH).rc = 0) := by omega
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hvalS, hvalH, hgetS, hgetH,
          hrc0S, hrc0H, helemsEq, ↓reduceIte]
        cases hfget : listGet? (stS.heap[a1]'hlt).elems field
        · refine
            { wfS := by simpa [stepInstr, hnfS', hvalS, hgetS, hrc0S, hfget] using hwf'
              noFaultH := hnfH
              activeH := hactH
              slotMapBound := hb.slotMapBound
              heapMapBound := hb.heapMapBound
              slotMapInj := hb.slotMapInj
              heapMapInj := hb.heapMapInj
              mapsDisjoint := hb.mapsDisjoint
              stackDataEq := hb.stackDataEq
              heapDataEq := hb.heapDataEq
              regsBisim := ?_
              regsHeapLt := ?_ }
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, ValBisim]
            · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsBisim v
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, Val.heapPtrsLt]
            · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v
        · refine
            { wfS := by simpa [stepInstr, hnfS', hvalS, hgetS, hrc0S, hfget] using hwf'
              noFaultH := hnfH
              activeH := hactH
              slotMapBound := hb.slotMapBound
              heapMapBound := hb.heapMapBound
              slotMapInj := hb.slotMapInj
              heapMapInj := hb.heapMapInj
              mapsDisjoint := hb.mapsDisjoint
              stackDataEq := hb.stackDataEq
              heapDataEq := hb.heapDataEq
              regsBisim := ?_
              regsHeapLt := ?_ }
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, ValBisim]
            · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsBisim v
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [setReg_eq, Val.heapPtrsLt]
            · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v
  | structSet stVar field val =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [checkInstr] at hchk
      have hreg := hb.wfS.regsMatch stVar
      have hrb := hb.regsBisim stVar
      cases hk : env stVar <;> rw [hk] at hchk hreg <;> try contradiction
      · -- Tier-2 stack struct in stS vs Tier-4 heap struct in stH
        rename_i nFields
        dsimp only at hchk
        split at hchk
        · rename_i hflt
          cases hvalS : stS.regs stVar <;> rw [hvalS] at hreg hrb <;> try exact False.elim hreg
          rename_i slot fid isArr sz
          rcases hreg with ⟨rfl, rfl, rfl, hlt, hlive, hia, hsz, helen⟩
          cases hvalH : stH.regs stVar <;> rw [hvalH] at hrb <;> try exact False.elim hrb
          rename_i addr
          simp only [ValBisim] at hrb
          subst hrb
          have hltH := hb.slotMapBound slot hlt
          rcases hb.stackDataEq slot hlt with ⟨hrcH, helemsEq, hisEq, hszEq⟩
          have hgetS := listGet?_of_lt stS.stack slot hlt
          have hgetH := listGet?_of_lt stH.heap (slotMap slot) hltH
          have hrc0 : ¬((stH.heap[slotMap slot]'hltH).rc = 0) := by omega
          simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hfidF, hvalS, hvalH, hgetS, hgetH,
            hlive, hrc0, hflt, ↓reduceIte, Bool.false_eq_true, Bool.not_true]
          refine
            { wfS := by simpa [stepInstr, hnfS', hactS, hvalS, hgetS, hlive, hflt] using hwf'
              noFaultH := hnfH
              activeH := hactH
              slotMapBound := by intro s hs; rw [listSet_length] at hs ⊢; exact hb.slotMapBound s hs
              heapMapBound := by intro h hh; rw [listSet_length]; exact hb.heapMapBound h hh
              slotMapInj := by intro s1 s2 h1 h2; rw [listSet_length] at h1 h2; exact hb.slotMapInj s1 s2 h1 h2
              heapMapInj := hb.heapMapInj
              mapsDisjoint := by intro s h hs hh; rw [listSet_length] at hs; exact hb.mapsDisjoint s h hs hh
              stackDataEq := ?_
              heapDataEq := ?_
              regsBisim := hb.regsBisim
              regsHeapLt := hb.regsHeapLt }
          · intro s hs
            have hs' : s < stS.stack.length := by rw [listSet_length] at hs; exact hs
            by_cases heq : s = slot
            · subst heq
              simp only [listSet_getElem_eq _ _ _ hlt, listSet_getElem_eq _ _ _ hltH]
              exact ⟨hrcH, by rw [helemsEq], hisEq, hszEq⟩
            · have hneH : slotMap s ≠ slotMap slot := fun h => heq (hb.slotMapInj s slot hs' hlt h)
              simp only [listSet_getElem_ne _ _ _ _ (hb.slotMapBound s hs') hneH,
                listSet_getElem_ne _ _ _ _ hs' heq]
              exact hb.stackDataEq s hs'
          · intro h hh
            have hneH : heapMap h ≠ slotMap slot := Ne.symm (hb.mapsDisjoint slot h hlt hh)
            simp only [listSet_getElem_ne _ _ _ _ (hb.heapMapBound h hh) hneH]
            exact hb.heapDataEq h hh
        · contradiction
      · -- Tier-4 heap struct in both
        cases hvalS : stS.regs stVar <;> rw [hvalS] at hreg hrb <;> try exact False.elim hreg
        rename_i a1
        rcases hreg with ⟨hlt, hrc1⟩
        cases hvalH : stH.regs stVar <;> rw [hvalH] at hrb <;> try exact False.elim hrb
        rename_i a2
        simp only [ValBisim] at hrb
        subst hrb
        have hltH := hb.heapMapBound a1 hlt
        rcases hb.heapDataEq a1 hlt with ⟨hrcH, helemsEq, hisEq, hszEq⟩
        have hgetS := listGet?_of_lt stS.heap a1 hlt
        have hgetH := listGet?_of_lt stH.heap (heapMap a1) hltH
        have hrc0S : ¬((stS.heap[a1]'hlt).rc = 0) := by omega
        have hrc0H : ¬((stH.heap[heapMap a1]'hltH).rc = 0) := by omega
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hvalS, hvalH, hgetS, hgetH,
          hrc0S, hrc0H, ↓reduceIte]
        refine
          { wfS := by simpa [stepInstr, hnfS', hvalS, hgetS, hrc0S] using hwf'
            noFaultH := hnfH
            activeH := hactH
            slotMapBound := by intro s hs; rw [listSet_length]; exact hb.slotMapBound s hs
            heapMapBound := by intro h hh; rw [listSet_length] at hh ⊢; exact hb.heapMapBound h hh
            slotMapInj := hb.slotMapInj
            heapMapInj := by intro h1 h2 e1 e2; rw [listSet_length] at e1 e2; exact hb.heapMapInj h1 h2 e1 e2
            mapsDisjoint := by intro s h hs hh; rw [listSet_length] at hh; exact hb.mapsDisjoint s h hs hh
            stackDataEq := ?_
            heapDataEq := ?_
            regsBisim := hb.regsBisim
            regsHeapLt := by intro v; rw [listSet_length]; exact hb.regsHeapLt v }
        · intro s hs
          have hneH : slotMap s ≠ heapMap a1 := hb.mapsDisjoint s a1 hs hlt
          simp only [listSet_getElem_ne _ _ _ _ (hb.slotMapBound s hs) hneH]
          exact hb.stackDataEq s hs
        · intro h hh
          have hh' : h < stS.heap.length := by rw [listSet_length] at hh; exact hh
          by_cases heq : h = a1
          · subst heq
            simp only [listSet_getElem_eq _ _ _ hlt, listSet_getElem_eq _ _ _ hltH]
            exact ⟨hrcH, by rw [helemsEq], hisEq, hszEq⟩
          · have hneH : heapMap h ≠ heapMap a1 := fun e => heq (hb.heapMapInj h a1 hh' hlt e)
            simp only [listSet_getElem_ne _ _ _ _ (hb.heapMapBound h hh') hneH,
              listSet_getElem_ne _ _ _ _ hh' heq]
            exact hb.heapDataEq h hh'
  | copyScalar dst src =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [checkInstr] at hchk
      have hreg := hb.wfS.regsMatch src
      have hrb := hb.regsBisim src
      cases hk : env src <;> rw [hk] at hchk hreg <;> try contradiction
      cases hvalS : stS.regs src <;> rw [hvalS] at hreg hrb <;> try exact False.elim hreg
      · cases hvalH : stH.regs src <;> rw [hvalH] at hrb <;> try exact False.elim hrb
        simp only [ValBisim] at hrb; subst hrb
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hvalS, hvalH, ↓reduceIte]
        refine
          { wfS := by simpa [stepInstr, hnfS', hvalS] using hwf'
            noFaultH := hnfH, activeH := hactH
            slotMapBound := hb.slotMapBound, heapMapBound := hb.heapMapBound
            slotMapInj := hb.slotMapInj, heapMapInj := hb.heapMapInj
            mapsDisjoint := hb.mapsDisjoint, stackDataEq := hb.stackDataEq, heapDataEq := hb.heapDataEq
            regsBisim := fun v => by
              by_cases hv : v = dst
              · subst hv; simp [setReg_eq, ValBisim]
              · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsBisim v
            regsHeapLt := fun v => by
              by_cases hv : v = dst
              · subst hv; simp [setReg_eq, Val.heapPtrsLt]
              · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v }
      · cases hvalH : stH.regs src <;> rw [hvalH] at hrb <;> try exact False.elim hrb
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hvalS, hvalH, ↓reduceIte]
        refine
          { wfS := by simpa [stepInstr, hnfS', hvalS] using hwf'
            noFaultH := hnfH, activeH := hactH
            slotMapBound := hb.slotMapBound, heapMapBound := hb.heapMapBound
            slotMapInj := hb.slotMapInj, heapMapInj := hb.heapMapInj
            mapsDisjoint := hb.mapsDisjoint, stackDataEq := hb.stackDataEq, heapDataEq := hb.heapDataEq
            regsBisim := fun v => by
              by_cases hv : v = dst
              · subst hv; simp [setReg_eq, ValBisim]
              · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsBisim v
            regsHeapLt := fun v => by
              by_cases hv : v = dst
              · subst hv; simp [setReg_eq, Val.heapPtrsLt]
              · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v }
  | addScalar dst a b =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [checkInstr] at hchk
      have hra := hb.wfS.regsMatch a
      have hrb := hb.wfS.regsMatch b
      have hba := hb.regsBisim a
      have hbb := hb.regsBisim b
      cases hka : env a <;> rw [hka] at hchk hra <;> try contradiction
      cases hkb : env b <;> rw [hkb] at hchk hrb <;> try contradiction
      cases hvaS : stS.regs a <;> rw [hvaS] at hra hba <;> try exact False.elim hra
      all_goals (cases hvbS : stS.regs b <;> rw [hvbS] at hrb hbb <;> try exact False.elim hrb)
      all_goals (cases hvaH : stH.regs a <;> rw [hvaH] at hba <;> try exact False.elim hba)
      all_goals (cases hvbH : stH.regs b <;> rw [hvbH] at hbb <;> try exact False.elim hbb)
      all_goals
        simp only [ValBisim] at *
        try subst_vars
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hvaS, hvbS, hvaH, hvbH,
          ↓reduceIte]
        refine
          { wfS := by simpa [stepInstr, hnfS', hvaS, hvbS] using hwf'
            noFaultH := hnfH, activeH := hactH
            slotMapBound := hb.slotMapBound, heapMapBound := hb.heapMapBound
            slotMapInj := hb.slotMapInj, heapMapInj := hb.heapMapInj
            mapsDisjoint := hb.mapsDisjoint, stackDataEq := hb.stackDataEq, heapDataEq := hb.heapDataEq
            regsBisim := fun v => by
              by_cases hv : v = dst
              · subst hv; simp [setReg_eq, ValBisim]
              · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsBisim v
            regsHeapLt := fun v => by
              by_cases hv : v = dst
              · subst hv; simp [setReg_eq, Val.heapPtrsLt]
              · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v }
  | rcDup v =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [checkInstr] at hchk
      have hreg := hb.wfS.regsMatch v
      have hrb := hb.regsBisim v
      cases hk : env v <;> rw [hk] at hchk hreg <;> try contradiction
      cases hvalS : stS.regs v <;> rw [hvalS] at hreg hrb <;> try exact False.elim hreg
      rename_i a1
      rcases hreg with ⟨hlt, hrc1⟩
      cases hvalH : stH.regs v <;> rw [hvalH] at hrb <;> try exact False.elim hrb
      rename_i a2
      simp only [ValBisim] at hrb; subst hrb
      have hltH := hb.heapMapBound a1 hlt
      rcases hb.heapDataEq a1 hlt with ⟨hrcH, helemsEq, hisEq, hszEq⟩
      have hgetS := listGet?_of_lt stS.heap a1 hlt
      have hgetH := listGet?_of_lt stH.heap (heapMap a1) hltH
      have hrc0S : ¬((stS.heap[a1]'hlt).rc = 0) := by omega
      have hrc0H : ¬((stH.heap[heapMap a1]'hltH).rc = 0) := by omega
      simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hvalS, hvalH, hgetS, hgetH,
        hrc0S, hrc0H, ↓reduceIte]
      refine
        { wfS := by simpa [stepInstr, hnfS', hvalS, hgetS, hrc0S] using hwf'
          noFaultH := hnfH, activeH := hactH
          slotMapBound := by intro s hs; rw [listSet_length]; exact hb.slotMapBound s hs
          heapMapBound := by intro h hh; rw [listSet_length] at hh ⊢; exact hb.heapMapBound h hh
          slotMapInj := hb.slotMapInj
          heapMapInj := by intro h1 h2 e1 e2; rw [listSet_length] at e1 e2; exact hb.heapMapInj h1 h2 e1 e2
          mapsDisjoint := by intro s h hs hh; rw [listSet_length] at hh; exact hb.mapsDisjoint s h hs hh
          stackDataEq := ?_
          heapDataEq := ?_
          regsBisim := hb.regsBisim
          regsHeapLt := by intro x; rw [listSet_length]; exact hb.regsHeapLt x }
      · intro s hs
        have hneH : slotMap s ≠ heapMap a1 := hb.mapsDisjoint s a1 hs hlt
        simp only [listSet_getElem_ne _ _ _ _ (hb.slotMapBound s hs) hneH]
        exact hb.stackDataEq s hs
      · intro h hh
        have hh' : h < stS.heap.length := by rw [listSet_length] at hh; exact hh
        by_cases heq : h = a1
        · subst heq; simp only [listSet_getElem_eq _ _ _ hlt, listSet_getElem_eq _ _ _ hltH]; exact ⟨Nat.succ_le_succ (Nat.zero_le _), helemsEq, hisEq, hszEq⟩
        · have hneH : heapMap h ≠ heapMap a1 := fun e => heq (hb.heapMapInj h a1 hh' hlt e)
          simp only [listSet_getElem_ne _ _ _ _ (hb.heapMapBound h hh') hneH,
            listSet_getElem_ne _ _ _ _ hh' heq]
          exact hb.heapDataEq h hh'
  | rcDrop v =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [checkInstr] at hchk
      have hreg := hb.wfS.regsMatch v
      have hrb := hb.regsBisim v
      cases hk : env v <;> rw [hk] at hchk hreg <;> try contradiction
      cases hvalS : stS.regs v <;> rw [hvalS] at hreg hrb <;> try exact False.elim hreg
      rename_i a1
      rcases hreg with ⟨hlt, hrc1⟩
      cases hvalH : stH.regs v <;> rw [hvalH] at hrb <;> try exact False.elim hrb
      rename_i a2
      simp only [ValBisim] at hrb; subst hrb
      have hltH := hb.heapMapBound a1 hlt
      rcases hb.heapDataEq a1 hlt with ⟨hrcH, helemsEq, hisEq, hszEq⟩
      have hgetS := listGet?_of_lt stS.heap a1 hlt
      have hgetH := listGet?_of_lt stH.heap (heapMap a1) hltH
      have hrc0S : ¬((stS.heap[a1]'hlt).rc = 0) := by omega
      have hrc0H : ¬((stH.heap[heapMap a1]'hltH).rc = 0) := by omega
      have hnewRcH : (if (stH.heap[heapMap a1]'hltH).rc > 1 then (stH.heap[heapMap a1]'hltH).rc - 1 else 1) ≥ 1 := by
        split <;> (try rename_i hgt; simp only [gt_iff_lt] at hgt) <;> omega
      simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hvalS, hvalH, hgetS, hgetH,
        hrc0S, hrc0H, ↓reduceIte]
      refine
        { wfS := by simpa [stepInstr, hnfS', hvalS, hgetS, hrc0S] using hwf'
          noFaultH := hnfH, activeH := hactH
          slotMapBound := by intro s hs; rw [listSet_length]; exact hb.slotMapBound s hs
          heapMapBound := by intro h hh; rw [listSet_length] at hh ⊢; exact hb.heapMapBound h hh
          slotMapInj := hb.slotMapInj
          heapMapInj := by intro h1 h2 e1 e2; rw [listSet_length] at e1 e2; exact hb.heapMapInj h1 h2 e1 e2
          mapsDisjoint := by intro s h hs hh; rw [listSet_length] at hh; exact hb.mapsDisjoint s h hs hh
          stackDataEq := ?_
          heapDataEq := ?_
          regsBisim := hb.regsBisim
          regsHeapLt := by intro x; rw [listSet_length]; exact hb.regsHeapLt x }
      · intro s hs
        have hneH : slotMap s ≠ heapMap a1 := hb.mapsDisjoint s a1 hs hlt
        simp only [listSet_getElem_ne _ _ _ _ (hb.slotMapBound s hs) hneH]
        exact hb.stackDataEq s hs
      · intro h hh
        have hh' : h < stS.heap.length := by rw [listSet_length] at hh; exact hh
        by_cases heq : h = a1
        · subst heq; simp only [listSet_getElem_eq _ _ _ hlt, listSet_getElem_eq _ _ _ hltH]; exact ⟨hnewRcH, helemsEq, hisEq, hszEq⟩
        · have hneH : heapMap h ≠ heapMap a1 := fun e => heq (hb.heapMapInj h a1 hh' hlt e)
          simp only [listSet_getElem_ne _ _ _ _ (hb.heapMapBound h hh') hneH,
            listSet_getElem_ne _ _ _ _ hh' heq]
          exact hb.heapDataEq h hh'
  | boxAny dst src =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [checkInstr] at hchk
      cases ht2 : (env src).isTier2Stack
      · have hnoS := valMatchesKind_non_tier2_noStackPtr stS (env src) (stS.regs src) (hb.wfS.regsMatch src) ht2
        have hnoH := valBisim_noStackPtr slotMap heapMap _ _ (hb.regsBisim src) hnoS
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hnoS, hnoH,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true]
        refine
          { wfS := by simpa [stepInstr, hnfS', hnoS] using hwf'
            noFaultH := hnfH, activeH := hactH
            slotMapBound := hb.slotMapBound, heapMapBound := hb.heapMapBound
            slotMapInj := hb.slotMapInj, heapMapInj := hb.heapMapInj
            mapsDisjoint := hb.mapsDisjoint, stackDataEq := hb.stackDataEq, heapDataEq := hb.heapDataEq
            regsBisim := fun v => by
              by_cases hv : v = dst
              · subst hv; simp only [setReg_eq, ValBisim]; exact hb.regsBisim src
              · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsBisim v
            regsHeapLt := fun v => by
              by_cases hv : v = dst
              · subst hv; simp only [setReg_eq, Val.heapPtrsLt]; exact hb.regsHeapLt src
              · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v }
      · simp [ht2] at hchk
  | heapStore container val =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [checkInstr] at hchk
      have hregc := hb.wfS.regsMatch container
      have hrbc := hb.regsBisim container
      cases hk : env container <;> rw [hk] at hchk hregc <;> try contradiction
      cases ht2 : (env val).isTier2Stack
      · have hnoS := valMatchesKind_non_tier2_noStackPtr stS (env val) (stS.regs val) (hb.wfS.regsMatch val) ht2
        have hnoH := valBisim_noStackPtr slotMap heapMap _ _ (hb.regsBisim val) hnoS
        cases hvalS : stS.regs container <;> rw [hvalS] at hregc hrbc <;> try exact False.elim hregc
        rename_i a1
        rcases hregc with ⟨hlt, hrc1⟩
        cases hvalH : stH.regs container <;> rw [hvalH] at hrbc <;> try exact False.elim hrbc
        rename_i a2
        simp only [ValBisim] at hrbc; subst hrbc
        have hltH := hb.heapMapBound a1 hlt
        rcases hb.heapDataEq a1 hlt with ⟨hrcH, helemsEq, hisEq, hszEq⟩
        have hgetS := listGet?_of_lt stS.heap a1 hlt
        have hgetH := listGet?_of_lt stH.heap (heapMap a1) hltH
        have hrc0S : ¬((stS.heap[a1]'hlt).rc = 0) := by omega
        have hrc0H : ¬((stH.heap[heapMap a1]'hltH).rc = 0) := by omega
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hvalS, hvalH, hnoS, hnoH, hgetS, hgetH,
          hrc0S, hrc0H, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true]
        refine
          { wfS := by simpa [stepInstr, hnfS', hvalS, hnoS, hgetS, hrc0S] using hwf'
            noFaultH := hnfH, activeH := hactH
            slotMapBound := by intro s hs; rw [listSet_length]; exact hb.slotMapBound s hs
            heapMapBound := by intro h hh; rw [listSet_length] at hh ⊢; exact hb.heapMapBound h hh
            slotMapInj := hb.slotMapInj
            heapMapInj := by intro h1 h2 e1 e2; rw [listSet_length] at e1 e2; exact hb.heapMapInj h1 h2 e1 e2
            mapsDisjoint := by intro s h hs hh; rw [listSet_length] at hh; exact hb.mapsDisjoint s h hs hh
            stackDataEq := ?_
            heapDataEq := ?_
            regsBisim := hb.regsBisim
            regsHeapLt := by intro x; rw [listSet_length]; exact hb.regsHeapLt x }
        · intro s hs
          have hneH : slotMap s ≠ heapMap a1 := hb.mapsDisjoint s a1 hs hlt
          simp only [listSet_getElem_ne _ _ _ _ (hb.slotMapBound s hs) hneH]
          exact hb.stackDataEq s hs
        · intro h hh
          have hh' : h < stS.heap.length := by rw [listSet_length] at hh; exact hh
          by_cases heq : h = a1
          · subst heq; simp only [listSet_getElem_eq _ _ _ hlt, listSet_getElem_eq _ _ _ hltH]; exact ⟨hrcH, helemsEq, hisEq, hszEq⟩
          · have hneH : heapMap h ≠ heapMap a1 := fun e => heq (hb.heapMapInj h a1 hh' hlt e)
            simp only [listSet_getElem_ne _ _ _ _ (hb.heapMapBound h hh') hneH,
              listSet_getElem_ne _ _ _ _ hh' heq]
            exact hb.heapDataEq h hh'
      · simp [ht2] at hchk
  | escapingCall arg =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [checkInstr] at hchk
      cases ht2 : (env arg).isTier2Stack
      · have hnoS := valMatchesKind_non_tier2_noStackPtr stS (env arg) (stS.regs arg) (hb.wfS.regsMatch arg) ht2
        have hnoH := valBisim_noStackPtr slotMap heapMap _ _ (hb.regsBisim arg) hnoS
        simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', hnoS, hnoH,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true]
        refine
          { wfS := by simpa [stepInstr, hnfS', hnoS] using hwf'
            noFaultH := hnfH, activeH := hactH
            slotMapBound := hb.slotMapBound, heapMapBound := hb.heapMapBound
            slotMapInj := hb.slotMapInj, heapMapInj := hb.heapMapInj
            mapsDisjoint := hb.mapsDisjoint, stackDataEq := hb.stackDataEq, heapDataEq := hb.heapDataEq
            regsBisim := hb.regsBisim
            regsHeapLt := hb.regsHeapLt }
      · simp [ht2] at hchk
  | phiJoin dst lhs rhs takeLeft =>
      refine ⟨slotMap, heapMap, ?_⟩
      simp only [demoteToHeapInstr, stepInstr, hnfS', hnfH', ↓reduceIte]
      refine
        { wfS := by simpa [stepInstr, hnfS'] using hwf'
          noFaultH := hnfH, activeH := hactH
          slotMapBound := hb.slotMapBound, heapMapBound := hb.heapMapBound
          slotMapInj := hb.slotMapInj, heapMapInj := hb.heapMapInj
          mapsDisjoint := hb.mapsDisjoint, stackDataEq := hb.stackDataEq, heapDataEq := hb.heapDataEq
          regsBisim := fun v => by
            by_cases hv : v = dst
            · subst hv
              simp only [setReg_eq]
              cases takeLeft
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hb.regsBisim rhs
              · simp only [↓reduceIte]; exact hb.regsBisim lhs
            · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsBisim v
          regsHeapLt := fun v => by
            by_cases hv : v = dst
            · subst hv
              simp only [setReg_eq]
              cases takeLeft
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hb.regsHeapLt rhs
              · simp only [↓reduceIte]; exact hb.regsHeapLt lhs
            · simp only [setReg_ne _ _ _ _ hv]; exact hb.regsHeapLt v }

/-- Multi-step lockstep bisimulation over arbitrary verified instruction sequences. -/
theorem execList_bisim (body : List Instr) (env env' : KindEnv) (stS stH : ExecState)
    (slotMap : SlotId → HeapId) (heapMap : HeapId → HeapId)
    (hb : StatesBisimFull env stS stH slotMap heapMap)
    (hchk : checkInstrList env body = some env') :
    ∃ slotMap' heapMap',
      StatesBisimFull env' (execList stS body) (execList stH (body.map demoteToHeapInstr))
        slotMap' heapMap' := by
  induction body generalizing env stS stH slotMap heapMap with
  | nil =>
      simp [checkInstrList] at hchk
      subst hchk
      exact ⟨slotMap, heapMap, hb⟩
  | cons i is ih =>
      simp only [checkInstrList] at hchk
      cases hi : checkInstr env i with
      | none => simp [hi] at hchk
      | some env1 =>
          simp only [hi] at hchk
          rcases stepInstr_bisim env env1 stS stH slotMap heapMap i hb hi with ⟨sm1, hm1, hb1⟩
          exact ih env1 (stepInstr stS i) (stepInstr stH (demoteToHeapInstr i)) sm1 hm1 hb1 hchk

private theorem exitFrame_preserves_regs (st : ExecState) (retVar : VarId) :
    (exitFrame st retVar).regs = st.regs := by
  dsimp only [exitFrame]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- Master Exact Value Equivalence Theorem:
    For EVERY verified program `p` returning a scalar (or `#outOfBounds`) result,
    Tier-2 header-free stack promotion produces the EXACT same return value as
    reference Tier-4 Perceus heap allocation! -/
theorem tier2_exact_value_equivalence (p : Prog) (env' : KindEnv)
    (hchk : checkProg p = some env')
    (hretScalar : env' p.retVar = .pkScalar) :
    (execProg p).regs p.retVar = (execProg (demoteToHeapProg p)).regs p.retVar := by
  unfold checkProg at hchk
  cases hbody : checkInstrList emptyKindEnv p.body with
  | none => simp [hbody] at hchk
  | some env1 =>
      simp only [hbody] at hchk
      cases he1 : (env1 p.retVar).isTier2Stack with
      | true => simp [he1] at hchk
      | false =>
          simp only [he1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk
          subst hchk
          rcases execList_bisim p.body emptyKindEnv env1 (initExecState 1) (initExecState 1) id id
            (initStatesBisimFull 1) hbody with ⟨sm, hm, hbf⟩
          unfold execProg demoteToHeapProg
          rw [exitFrame_preserves_regs, exitFrame_preserves_regs]
          have hrm := hbf.wfS.regsMatch p.retVar
          have hrb := hbf.regsBisim p.retVar
          rw [hretScalar] at hrm
          cases hv1 : (execList (initExecState 1) p.body).regs p.retVar <;>
            rw [hv1] at hrm hrb <;> try cases hrm
          · cases hv2 : (execList (initExecState 1) (p.body.map demoteToHeapInstr)).regs p.retVar <;>
              rw [hv2] at hrb <;> try exact False.elim hrb
            simp only [ValBisim] at hrb
            rw [hrb]
          · cases hv2 : (execList (initExecState 1) (p.body.map demoteToHeapInstr)).regs p.retVar <;>
              rw [hv2] at hrb <;> try exact False.elim hrb

/-! ## Section 5: Positive End-to-End Witnesses & Constructive Negative-Control Counterexamples -/

/-- Positive Witness 1: Tier-2 header-free fixed array (`len = 4`) with writes, reads, and sum. -/
def posArrProg : Prog :=
  { body :=
      [ .allocArr 0 4 10 true
      , .arrSet 0 1 25
      , .arrSet 0 3 7
      , .arrGet 1 0 1
      , .arrGet 2 0 3
      , .addScalar 3 1 2
      ]
    retVar := 3 }

theorem posArrProg_verified_and_exact :
    (checkProg posArrProg).isSome = true ∧
    (execProg posArrProg).fault = .none ∧
    (execProg posArrProg).heapAllocs = 0 ∧
    (execProg posArrProg).rcOps = 0 ∧
    (execProg posArrProg).headerBytesAllocated = 0 ∧
    (execProg posArrProg).regs posArrProg.retVar = .vScalar 32 ∧
    (execProg posArrProg).regs posArrProg.retVar =
      (execProg (demoteToHeapProg posArrProg)).regs posArrProg.retVar := by
  decide

/-- Positive Witness 2: Tier-2 header-free fixed struct (`nFields = 3`) with field updates & reads. -/
def posStructProg : Prog :=
  { body :=
      [ .allocStruct 0 3 0 true
      , .structSet 0 0 100
      , .structSet 0 2 42
      , .structGet 1 0 0
      , .structGet 2 0 2
      , .addScalar 3 1 2
      ]
    retVar := 3 }

theorem posStructProg_verified_and_exact :
    (checkProg posStructProg).isSome = true ∧
    (execProg posStructProg).fault = .none ∧
    (execProg posStructProg).heapAllocs = 0 ∧
    (execProg posStructProg).rcOps = 0 ∧
    (execProg posStructProg).headerBytesAllocated = 0 ∧
    (execProg posStructProg).regs posStructProg.retVar = .vScalar 142 ∧
    (execProg posStructProg).regs posStructProg.retVar =
      (execProg (demoteToHeapProg posStructProg)).regs posStructProg.retVar := by
  decide

/-- Positive Witness 3: Exact `#outOfBounds` parity on negative index `-1` and upper bound `4`. -/
def posOobNegProg : Prog :=
  { body :=
      [ .allocArr 0 4 99 true
      , .arrGet 1 0 (-1)
      ]
    retVar := 1 }

def posOobHiProg : Prog :=
  { body :=
      [ .allocArr 0 4 99 true
      , .arrGet 1 0 4
      ]
    retVar := 1 }

theorem posOob_exact_parity :
    (checkProg posOobNegProg).isSome = true ∧
    (execProg posOobNegProg).fault = .none ∧
    (execProg posOobNegProg).regs 1 = .vOutOfBounds ∧
    (execProg posOobNegProg).regs 1 = (execProg (demoteToHeapProg posOobNegProg)).regs 1 ∧
    (checkProg posOobHiProg).isSome = true ∧
    (execProg posOobHiProg).fault = .none ∧
    (execProg posOobHiProg).regs 1 = .vOutOfBounds ∧
    (execProg posOobHiProg).regs 1 = (execProg (demoteToHeapProg posOobHiProg)).regs 1 := by
  decide

/-! ### Constructive Negative-Control Counterexample Theorems (Preconditions Violated => Soundness Breaks) -/

/-- Negative Control NC1 (E1 Return Escape):
    Returning a Tier-2 stack-promoted array pointer from the frame is rejected by `checkProg`,
    and executing it unguarded causes a concrete `Fault.useAfterFree` on frame deactivation! -/
def ncE1ReturnProg : Prog :=
  { body := [ .allocArr 0 4 7 true ]
    retVar := 0 }

theorem neg_control_E1_return_escape_causes_uaf :
    checkProg ncE1ReturnProg = none ∧
    (execProg ncE1ReturnProg).fault = .useAfterFree := by
  decide

/-- Negative Control NC2 (E2 Heap Store Escape):
    Storing a Tier-2 stack-promoted struct pointer into an escaping Tier-4 heap container
    is rejected by `checkProg`, and executing it unguarded triggers `Fault.heapEscape`! -/
def ncE2HeapStoreProg : Prog :=
  { body :=
      [ .allocArr 0 2 0 false
      , .allocStruct 1 2 5 true
      , .heapStore 0 1
      ]
    retVar := 2 }

theorem neg_control_E2_heap_store_escape_faults :
    checkProg ncE2HeapStoreProg = none ∧
    (execProg ncE2HeapStoreProg).fault = .heapEscape := by
  decide

/-- Negative Control NC3 (E3 Polymorphic `#any` Boxing Escape):
    Boxing a Tier-2 stack-promoted array pointer into `#any` is rejected by `checkProg`,
    and executing it unguarded triggers `Fault.polyAnyEscape`! -/
def ncE3PolyAnyProg : Prog :=
  { body :=
      [ .allocArr 0 4 1 true
      , .boxAny 1 0
      ]
    retVar := 2 }

theorem neg_control_E3_poly_any_escape_faults :
    checkProg ncE3PolyAnyProg = none ∧
    (execProg ncE3PolyAnyProg).fault = .polyAnyEscape := by
  decide

/-- Negative Control NC4 (E4 Direct Perceus RC Op `s1_rc_dup` / `s1_rc_drop`):
    Passing a Tier-2 header-free stack pointer (which has 0 `ptr[-16]` header bytes)
    to `rcDup` or `rcDrop` is rejected by `checkProg`, and executing it unguarded
    triggers `Fault.rcHeaderCorruption`! -/
def ncE4RcDupProg : Prog :=
  { body :=
      [ .allocArr 0 4 1 true
      , .rcDup 0
      ]
    retVar := 1 }

def ncE4RcDropStructProg : Prog :=
  { body :=
      [ .allocStruct 0 3 1 true
      , .rcDrop 0
      ]
    retVar := 1 }

theorem neg_control_E4_rc_ops_corrupt_header :
    checkProg ncE4RcDupProg = none ∧
    (execProg ncE4RcDupProg).fault = .rcHeaderCorruption ∧
    checkProg ncE4RcDropStructProg = none ∧
    (execProg ncE4RcDropStructProg).fault = .rcHeaderCorruption := by
  decide

/-- Negative Control NC5 (E5 Escaping Call Boundary):
    Passing a Tier-2 stack-promoted pointer to an escaping/owned call is rejected by `checkProg`,
    and executing it unguarded triggers `Fault.escapingCallEscape`! -/
def ncE5EscapingCallProg : Prog :=
  { body :=
      [ .allocStruct 0 2 9 true
      , .escapingCall 0
      ]
    retVar := 1 }

theorem neg_control_E5_escaping_call_faults :
    checkProg ncE5EscapingCallProg = none ∧
    (execProg ncE5EscapingCallProg).fault = .escapingCallEscape := by
  decide

/-- Negative Control NC6 (E6 CFG PHI Pointer-Kind Mixing):
    Joining a Tier-2 header-free stack pointer with a Tier-4 Perceus heap RC pointer at a PHI
    node is rejected by `checkProg`; bypassing the E6 gate and subsequently invoking `rcDrop`
    on the joined register triggers `Fault.rcHeaderCorruption` when the Tier-2 branch is taken! -/
def ncE6PhiMixProg : Prog :=
  { body :=
      [ .allocArr 0 4 1 true
      , .allocArr 1 4 1 false
      , .phiJoin 2 0 1 true
      , .rcDrop 2
      ]
    retVar := 3 }

theorem neg_control_E6_phi_kind_mix_causes_rc_corruption :
    checkProg ncE6PhiMixProg = none ∧
    (execProg ncE6PhiMixProg).fault = .rcHeaderCorruption := by
  decide

/-- Negative Control NC7 (Size Gate Violations: `N = 0`, `N = 65`, `F = 0`, `F = 33`):
    Promoting out-of-range array lengths or struct field counts is rejected fail-closed. -/
def ncZeroArrProg : Prog :=
  { body := [ .allocArr 0 0 0 true ], retVar := 1 }

def ncOversizedArrProg : Prog :=
  { body := [ .allocArr 0 65 0 true ], retVar := 1 }

def ncZeroStructProg : Prog :=
  { body := [ .allocStruct 0 0 0 true ], retVar := 1 }

def ncOversizedStructProg : Prog :=
  { body := [ .allocStruct 0 33 0 true ], retVar := 1 }

theorem neg_control_size_gate_rejects_out_of_range :
    checkProg ncZeroArrProg = none ∧
    checkProg ncOversizedArrProg = none ∧
    checkProg ncZeroStructProg = none ∧
    checkProg ncOversizedStructProg = none := by
  decide

/-- Negative Control NC8 (Broken Unsigned Bounds Check Omitting `i < 0`):
    If a lowering omits the signed `i < 0` check and naively uses `Int.toNat` (which maps `-1`
    to `0`), reading index `-1` silently returns element `0` instead of `#outOfBounds`,
    violating exact semantic equivalence with reference Tier-4 heap arrays! -/
def buggyUnsignedRead (elems : List Int) (len : Nat) (idx : Int) : Val :=
  if idx.toNat < len then
    match listGet? elems idx.toNat with
    | some z => .vScalar z
    | none   => .vOutOfBounds
  else
    .vOutOfBounds

theorem neg_control_omitting_signed_neg_check_breaks_oob_equiv :
    buggyUnsignedRead [42, 7, 9, 11] 4 (-1) = .vScalar 42 ∧
    readSignedElem [42, 7, 9, 11] 4 (-1) = .vOutOfBounds ∧
    buggyUnsignedRead [42, 7, 9, 11] 4 (-1) ≠ readSignedElem [42, 7, 9, 11] 4 (-1) := by
  decide

end ZedVerify.Tier2StackLocalArrHeaderFreeSound
