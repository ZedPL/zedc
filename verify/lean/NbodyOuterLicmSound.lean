/-
  Wave O27c Zero-Trust Lean 4.36.0 Formal Soundness Proofs
  (`w27c_lean_nbodyouterlicmsound`):
  Outer-Body `i` Coordinate Load Hoisting & Inner-Loop Force Accumulator Sinking
  for Pairwise O(N^2) N-Body Loops Under Zero-Aliasing

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/NbodyOuterLicmSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero holes, zero custom postulates,
  zero trust-bypassing primitives, zero warnings) establishing that:

    Part 1 — Bit-Exact IEEE-754 `F64Bits`, Pairwise Force Kernel & SoA Ownership Heap
      - 64-bit IEEE-754 bit patterns (`F64Bits := BitVec 64`) preserving `+0.0`, `-0.0`,
        subnormals, `±∞`, signaling/quiet NaNs, and arbitrary NaN payloads
      - Parameterized `F64Ops` (arbitrary deterministic `fadd`, no commutativity or
        associativity assumed) and deterministic `PairKernel`
      - `BufObj` with Perceus reference count `rc : Nat`, liveness `freed : Bool`,
        logical length `len : Nat`, and total backing function `data : Nat → F64Bits`
      - `SoaHeap` with explicit fault states (`EvalRes`: `.ok`, `.oob`, `.uaf`,
        `.missingHandle`, `.sharedWrite`)
      - Fundamental read-after-write, frame-invariance, and well-formedness lemmas

    Part 2 — N-Body SoA Handle Layout, Zero-Aliasing & Disjointness Contracts
      - `NbodyHandles` (`hx`, `hy`, `hz`, `hm`, `hax`, `hay`, `haz`)
      - `ZeroAliasNbody` enforcing pairwise distinctness of output force handles and
        complete disjointness from read-only coordinate/mass handles
      - `NbodyHeapWf` enforcing liveness, length bounds (`≥ n`), and unique ownership
        (`rc = 1`) for all output force buffers
      - Heap-write preservation lemmas across all three force components

    Part 3 — Inner-Loop Operational Semantics (Unoptimized vs. Hoisted & Sunk)
      - Zero-initialized pairwise inner loop (`evalInnerZeroUnopt` vs. `evalInnerZeroOpt`),
        mirroring `compute_accel_direct` in `benchmarks/c_vs_zed/nbody/nbody.{zed,c}`
      - Accumulate-onto-existing pairwise inner loop (`evalInnerAccumUnopt` vs.
        `evalInnerAccumOpt`) for general RMW force accumulation
      - Arbitrary inner index list `js : List Nat` covering full `[0, N)`, self-excluded
        `j ≠ i`, upper-triangular `[i+1, N)`, and 0-trip `js = []`
      - Exact memory-access cost model (`MemStats`) quantifying O(N^2) -> O(N) reduction

    Part 4 — Inner-Loop Soundness Theorems & Frame Preservation
      - Inductive lockstep simulation (`innerLoop_rmw_sim`)
      - Master zero-init inner-loop soundness (`innerLoop_zeroInit_hoist_sink_sound`)
      - Master accumulate-in-place inner-loop soundness (`innerLoop_accum_hoist_sink_sound`)
      - Cross-body frame invariance (`innerLoop_preserves_other_bodies`,
        `innerLoop_preserves_inputs`)
      - Exact inner-loop memory traffic reduction theorem

    Part 5 — Full Pairwise O(N^2) Outer-Loop Soundness & Traffic Theorems
      - Generalized outer-loop soundness over arbitrary outer index lists `is` and
        per-body inner schedules `jSched : Nat → List Nat`
      - Flagship full O(N^2) `compute_accel_direct` soundness
        (`nbody_pairwise_o_n2_zeroInit_sound`)
      - Flagship full O(N^2) accumulate-in-place soundness
        (`nbody_pairwise_o_n2_accum_sound`)
      - Flagship upper-triangular pairwise soundness (`nbody_upper_triangular_sound`)
        including the 0-trip inner loop at `i = n - 1`
      - Exact O(N^2) -> O(N) outer-load and accumulator-store traffic theorem

    Part 6 — Guarded Compiler Pass Driver & `@cryptosafe` Preservation
      - `OptConfig` with `@cryptosafe` short-circuit and explicit `SideConds`
      - Trace-preserving `@cryptosafe` identity theorem (`optPass_cryptosafe_identity`)
      - End-to-end guarded pass soundness (`optPass_nbody_sound`)

    Part 7 — Negative Counterexamples & Boundary Necessity Theorems
      - `neg_coord_alias_accel_unsound`: `hax = hx` breaks outer-body `x[i]` hoisting
      - `neg_accel_cross_alias_unsound`: `hax = hay` breaks multi-component sinking
      - `neg_zero_trip_unguarded_hoist_oob_unsound`: 0-trip unguarded hoist traps `.oob`
      - `neg_zero_trip_unguarded_sink_oob_unsound`: 0-trip unguarded sink traps `.oob`
      - `neg_inner_mutates_coord_unsound`: inner write to `x[i]` breaks load hoisting
      - `neg_non_invariant_target_idx_unsound`: `j`-dependent store target breaks sinking
      - `neg_shared_rc_store_traps`: `rc > 1` breaks unique in-place accumulator writes
      - `neg_fp_reassoc_not_bit_exact`: non-associative `F64Ops` witness proving order
        preservation is mandatory for bit-exact IEEE-754
-/

namespace NbodyOuterLicmSound

/-! ============================================================================
    PART 1 — BIT-EXACT IEEE-754 `F64Bits`, PAIRWISE KERNEL & SOA OWNERSHIP HEAP
    ============================================================================ -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern (preserves `±0.0`, subnormals, `±∞`, NaNs). -/
abbrev F64Bits := BitVec 64

/-- Array handle identifier in the SoA heap. -/
abbrev Handle := Nat

/-- Parameterized deterministic IEEE-754 `f64` addition and zero constant.
    Crucially, NO commutativity or associativity is assumed on `fadd`. -/
structure F64Ops where
  fzero : F64Bits
  fadd  : F64Bits → F64Bits → F64Bits

/-- 3D body coordinates `(x, y, z)`. -/
structure Coord3 where
  x : F64Bits
  y : F64Bits
  z : F64Bits
  deriving DecidableEq, Repr

/-- 3D force / acceleration accumulator triple `(fx, fy, fz)`. -/
structure Force3 where
  fx : F64Bits
  fy : F64Bits
  fz : F64Bits
  deriving DecidableEq, Repr

/-- Component-wise IEEE-754 addition on 3D forces. -/
def Force3.add (ops : F64Ops) (a b : Force3) : Force3 :=
  { fx := ops.fadd a.fx b.fx
    fy := ops.fadd a.fy b.fy
    fz := ops.fadd a.fz b.fz }

/-- Zero 3D force vector `(fzero, fzero, fzero)`. -/
def Force3.zero (ops : F64Ops) : Force3 :=
  { fx := ops.fzero, fy := ops.fzero, fz := ops.fzero }

/-- Deterministic pairwise force kernel `kernel(i, j, pos_i, pos_j, mass_j) -> Force3`.
    Covers `if j == i then (0,0,0) else ...`, Plummer softening, arbitrary IEEE-754 ops. -/
structure PairKernel where
  evalPair : Nat → Nat → Coord3 → Coord3 → F64Bits → Force3

/-- Flat `f64` array buffer object with Perceus reference count and liveness flag. -/
structure BufObj where
  len   : Nat
  rc    : Nat
  freed : Bool
  data  : Nat → F64Bits

/-- Structure-of-Arrays (SoA) heap mapping handles to optional flat `f64` buffers. -/
abbrev SoaHeap := Handle → Option BufObj

/-- Explicit operational evaluation result with trap states. -/
inductive EvalRes (α : Type) where
  | ok            : α → SoaHeap → EvalRes α
  | oob           : EvalRes α
  | uaf           : EvalRes α
  | missingHandle : EvalRes α
  | sharedWrite   : EvalRes α

/-- Update a single handle in `SoaHeap`. -/
def heapSet (hp : SoaHeap) (hid : Handle) (obj : BufObj) : SoaHeap :=
  fun k => if k = hid then some obj else hp k

/-- Update a single element in a buffer object. -/
def bufSetElem (b : BufObj) (idx : Nat) (v : F64Bits) : BufObj :=
  { b with data := fun k => if k = idx then v else b.data k }

/-- Checked flat-array load `arr[idx]`. -/
def evalLoad (hp : SoaHeap) (hid : Handle) (idx : Nat) : EvalRes F64Bits :=
  match hp hid with
  | none => .missingHandle
  | some b =>
    if b.freed then .uaf
    else if idx < b.len then .ok (b.data idx) hp
    else .oob

/-- Checked unique in-place flat-array store `arr[idx] := v` (requires `rc = 1`). -/
def evalStoreUnique (hp : SoaHeap) (hid : Handle) (idx : Nat) (v : F64Bits) : EvalRes Unit :=
  match hp hid with
  | none => .missingHandle
  | some b =>
    if b.freed then .uaf
    else if b.rc != 1 then .sharedWrite
    else if idx < b.len then .ok () (heapSet hp hid (bufSetElem b idx v))
    else .oob

/-- Pure heap update helper used in semantic specifications when preconditions hold. -/
def heapWriteElem (hp : SoaHeap) (hid : Handle) (idx : Nat) (v : F64Bits) : SoaHeap :=
  match hp hid with
  | none => hp
  | some b => heapSet hp hid (bufSetElem b idx v)

/-! ### Fundamental Heap Read-After-Write and Frame Lemmas -/

theorem heapSet_same (hp : SoaHeap) (hid : Handle) (obj : BufObj) :
    heapSet hp hid obj hid = some obj := by
  simp [heapSet]

theorem heapSet_other (hp : SoaHeap) (h1 h2 : Handle) (obj : BufObj) (hne : h2 ≠ h1) :
    heapSet hp h1 obj h2 = hp h2 := by
  simp [heapSet, hne]

theorem bufSetElem_same (b : BufObj) (idx : Nat) (v : F64Bits) :
    (bufSetElem b idx v).data idx = v := by
  simp [bufSetElem]

theorem bufSetElem_other (b : BufObj) (i j : Nat) (v : F64Bits) (hne : j ≠ i) :
    (bufSetElem b i v).data j = b.data j := by
  simp [bufSetElem, hne]

theorem evalLoad_eq_ok {hp : SoaHeap} {hid : Handle} {b : BufObj} {idx : Nat}
    (hget : hp hid = some b) (hlive : b.freed = false) (hlt : idx < b.len) :
    evalLoad hp hid idx = .ok (b.data idx) hp := by
  simp [evalLoad, hget, hlive, hlt]

theorem evalStoreUnique_eq_ok {hp : SoaHeap} {hid : Handle} {b : BufObj} {idx : Nat} {v : F64Bits}
    (hget : hp hid = some b) (hlive : b.freed = false) (hrc : b.rc = 1) (hlt : idx < b.len) :
    evalStoreUnique hp hid idx v = .ok () (heapSet hp hid (bufSetElem b idx v)) := by
  simp [evalStoreUnique, hget, hlive, hrc, hlt]

theorem evalLoad_after_heapSet_same {hp : SoaHeap} {hid : Handle} {b : BufObj} {idx : Nat} {v : F64Bits}
    (hlive : b.freed = false) (hlt : idx < b.len) :
    evalLoad (heapSet hp hid (bufSetElem b idx v)) hid idx =
      .ok v (heapSet hp hid (bufSetElem b idx v)) := by
  simp [evalLoad, heapSet, bufSetElem, hlive, hlt]

theorem evalLoad_after_heapSet_other_handle {hp : SoaHeap} {h1 h2 : Handle} {obj : BufObj} {idx : Nat}
    (hne : h2 ≠ h1) :
    match evalLoad hp h2 idx with
    | .ok v _ => evalLoad (heapSet hp h1 obj) h2 idx = .ok v (heapSet hp h1 obj)
    | .oob => evalLoad (heapSet hp h1 obj) h2 idx = .oob
    | .uaf => evalLoad (heapSet hp h1 obj) h2 idx = .uaf
    | .missingHandle => evalLoad (heapSet hp h1 obj) h2 idx = .missingHandle
    | .sharedWrite => evalLoad (heapSet hp h1 obj) h2 idx = .sharedWrite := by
  simp only [evalLoad, heapSet, hne, ↓reduceIte]
  cases hp h2 with
  | none => rfl
  | some b =>
    by_cases hf : b.freed = true
    · simp [hf]
    · by_cases hlt : idx < b.len
      · simp [hf, hlt]
      · simp [hf, hlt]

theorem heapWriteElem_eq_heapSet {hp : SoaHeap} {hid : Handle} {b : BufObj} {idx : Nat} {v : F64Bits}
    (hget : hp hid = some b) :
    heapWriteElem hp hid idx v = heapSet hp hid (bufSetElem b idx v) := by
  simp [heapWriteElem, hget]

theorem heapWriteElem_other_handle {hp : SoaHeap} {h1 h2 : Handle} {idx : Nat} {v : F64Bits}
    (hne : h2 ≠ h1) :
    heapWriteElem hp h1 idx v h2 = hp h2 := by
  unfold heapWriteElem
  cases hp h1 with
  | none => rfl
  | some b => simp [heapSet, hne]

theorem heapWriteElem_overwrite_same {hp : SoaHeap} {hid : Handle} {b : BufObj} {idx : Nat}
    {v1 v2 : F64Bits} (hget : hp hid = some b) :
    heapWriteElem (heapWriteElem hp hid idx v1) hid idx v2 =
      heapWriteElem hp hid idx v2 := by
  funext k
  by_cases hk : k = hid
  · subst hk
    simp only [heapWriteElem, hget, heapSet, ↓reduceIte, bufSetElem]
    congr 1
    congr 1
    funext j
    by_cases hj : j = idx <;> simp [hj]
  · simp [heapWriteElem, hget, heapSet, hk]

theorem heapWriteElem_comm_handles {hp : SoaHeap} {h1 h2 : Handle} {i1 i2 : Nat}
    {v1 v2 : F64Bits} (hne : h1 ≠ h2) :
    heapWriteElem (heapWriteElem hp h1 i1 v1) h2 i2 v2 =
      heapWriteElem (heapWriteElem hp h2 i2 v2) h1 i1 v1 := by
  funext k
  have hne' : h2 ≠ h1 := Ne.symm hne
  by_cases hk1 : k = h1
  · subst k
    rw [heapWriteElem_other_handle hne]
    cases hg1 : hp h1 with
    | none =>
      have hg1' : heapWriteElem hp h2 i2 v2 h1 = none := by
        rw [heapWriteElem_other_handle hne]; exact hg1
      rw [heapWriteElem_eq_heapSet_none hg1, heapWriteElem_eq_heapSet_none hg1']
      exact (heapWriteElem_other_handle hne).symm
    | some b1 =>
      have hg1' : heapWriteElem hp h2 i2 v2 h1 = some b1 := by
        rw [heapWriteElem_other_handle hne]; exact hg1
      rw [heapWriteElem_eq_heapSet hg1, heapWriteElem_eq_heapSet hg1']
      simp [heapSet]
  · by_cases hk2 : k = h2
    · subst k
      rw [heapWriteElem_other_handle hne']
      cases hg2 : hp h2 with
      | none =>
        have hg2' : heapWriteElem hp h1 i1 v1 h2 = none := by
          rw [heapWriteElem_other_handle hne']; exact hg2
        rw [heapWriteElem_eq_heapSet_none hg2', heapWriteElem_eq_heapSet_none hg2]
        exact heapWriteElem_other_handle hne'
      | some b2 =>
        have hg2' : heapWriteElem hp h1 i1 v1 h2 = some b2 := by
          rw [heapWriteElem_other_handle hne']; exact hg2
        rw [heapWriteElem_eq_heapSet hg2', heapWriteElem_eq_heapSet hg2]
        simp [heapSet]
    · rw [heapWriteElem_other_handle hk2, heapWriteElem_other_handle hk1]
      rw [heapWriteElem_other_handle hk1, heapWriteElem_other_handle hk2]
where
  heapWriteElem_eq_heapSet_none {hp' : SoaHeap} {hid' : Handle} {idx' : Nat} {v' : F64Bits}
      (hnone : hp' hid' = none) : heapWriteElem hp' hid' idx' v' = hp' := by
    simp [heapWriteElem, hnone]

/-! ============================================================================
    PART 2 — N-BODY SOA LAYOUT, ZERO-ALIASING & DISJOINTNESS CONTRACTS
    ============================================================================ -/

/-- The 7 SoA array handles of an N-body system:
    4 read-only input arrays (`x, y, z, m`) and 3 output force/accel arrays (`ax, ay, az`). -/
structure NbodyHandles where
  hx  : Handle
  hy  : Handle
  hz  : Handle
  hm  : Handle
  hax : Handle
  hay : Handle
  haz : Handle
  deriving DecidableEq, Repr

/-- Predicate stating that an output handle does not alias any of the 4 input handles. -/
def DisjointFromInputs (hd : NbodyHandles) (outH : Handle) : Prop :=
  outH ≠ hd.hx ∧ outH ≠ hd.hy ∧ outH ≠ hd.hz ∧ outH ≠ hd.hm

/-- Zero-aliasing contract for N-body outer LICM & accumulator sinking:
    1. Output force buffers `(hax, hay, haz)` are pairwise distinct.
    2. Every output force buffer is disjoint from all read-only input buffers `(hx, hy, hz, hm)`. -/
structure ZeroAliasNbody (hd : NbodyHandles) : Prop where
  ax_ne_ay : hd.hax ≠ hd.hay
  ax_ne_az : hd.hax ≠ hd.haz
  ay_ne_az : hd.hay ≠ hd.haz
  ax_disj  : DisjointFromInputs hd hd.hax
  ay_disj  : DisjointFromInputs hd hd.hay
  az_disj  : DisjointFromInputs hd hd.haz

/-- Read-only buffer well-formedness: present, live (`freed = false`), and length `≥ n`. -/
def BufReadable (hp : SoaHeap) (hid : Handle) (n : Nat) : Prop :=
  ∃ b, hp hid = some b ∧ b.freed = false ∧ n ≤ b.len

/-- Unique writable buffer well-formedness: present, live, `rc = 1`, and length `≥ n`. -/
def BufUniqueWritable (hp : SoaHeap) (hid : Handle) (n : Nat) : Prop :=
  ∃ b, hp hid = some b ∧ b.freed = false ∧ b.rc = 1 ∧ n ≤ b.len

/-- Full well-formedness of an N-body SoA heap for `n` bodies. -/
structure NbodyHeapWf (hp : SoaHeap) (hd : NbodyHandles) (n : Nat) : Prop where
  wf_x  : BufReadable hp hd.hx n
  wf_y  : BufReadable hp hd.hy n
  wf_z  : BufReadable hp hd.hz n
  wf_m  : BufReadable hp hd.hm n
  wf_ax : BufUniqueWritable hp hd.hax n
  wf_ay : BufUniqueWritable hp hd.hay n
  wf_az : BufUniqueWritable hp hd.haz n

/-- Pure read of a buffer element (defaulting to `0#64` if missing). -/
def readElem (hp : SoaHeap) (hid : Handle) (idx : Nat) : F64Bits :=
  match hp hid with
  | none => 0#64
  | some b => b.data idx

/-- Pure read of body `k`'s 3D coordinates `(x[k], y[k], z[k])`. -/
def readCoord (hp : SoaHeap) (hd : NbodyHandles) (k : Nat) : Coord3 :=
  { x := readElem hp hd.hx k
    y := readElem hp hd.hy k
    z := readElem hp hd.hz k }

/-- Pure read of body `k`'s 3D force accumulator `(ax[k], ay[k], az[k])`. -/
def readForce (hp : SoaHeap) (hd : NbodyHandles) (k : Nat) : Force3 :=
  { fx := readElem hp hd.hax k
    fy := readElem hp hd.hay k
    fz := readElem hp hd.haz k }

/-- Pure 3-component force write `ax[i] := f.fx; ay[i] := f.fy; az[i] := f.fz`. -/
def writeForce (hp : SoaHeap) (hd : NbodyHandles) (i : Nat) (f : Force3) : SoaHeap :=
  heapWriteElem (heapWriteElem (heapWriteElem hp hd.hax i f.fx) hd.hay i f.fy) hd.haz i f.fz

theorem readElem_of_some {hp : SoaHeap} {hid : Handle} {b : BufObj} {idx : Nat}
    (hget : hp hid = some b) :
    readElem hp hid idx = b.data idx := by
  simp [readElem, hget]

theorem evalLoad_of_readable {hp : SoaHeap} {hid : Handle} {n idx : Nat}
    (hbuf : BufReadable hp hid n) (hlt : idx < n) :
    evalLoad hp hid idx = .ok (readElem hp hid idx) hp := by
  rcases hbuf with ⟨b, hget, hlive, hlen⟩
  rw [readElem_of_some hget]
  exact evalLoad_eq_ok hget hlive (Nat.lt_of_lt_of_le hlt hlen)

theorem evalLoad_of_writable {hp : SoaHeap} {hid : Handle} {n idx : Nat}
    (hbuf : BufUniqueWritable hp hid n) (hlt : idx < n) :
    evalLoad hp hid idx = .ok (readElem hp hid idx) hp := by
  rcases hbuf with ⟨b, hget, hlive, _, hlen⟩
  rw [readElem_of_some hget]
  exact evalLoad_eq_ok hget hlive (Nat.lt_of_lt_of_le hlt hlen)

theorem evalStoreUnique_of_writable {hp : SoaHeap} {hid : Handle} {n idx : Nat} {v : F64Bits}
    (hbuf : BufUniqueWritable hp hid n) (hlt : idx < n) :
    evalStoreUnique hp hid idx v = .ok () (heapWriteElem hp hid idx v) := by
  rcases hbuf with ⟨b, hget, hlive, hrc, hlen⟩
  rw [heapWriteElem_eq_heapSet hget]
  exact evalStoreUnique_eq_ok hget hlive hrc (Nat.lt_of_lt_of_le hlt hlen)

theorem bufReadable_preserved_by_write {hp : SoaHeap} {h1 h2 : Handle} {n idx : Nat} {v : F64Bits}
    (hbuf : BufReadable hp h2 n) :
    BufReadable (heapWriteElem hp h1 idx v) h2 n := by
  rcases hbuf with ⟨b, hget, hlive, hlen⟩
  by_cases heq : h2 = h1
  · subst heq
    refine ⟨bufSetElem b idx v, ?_, hlive, hlen⟩
    simp [heapWriteElem, hget, heapSet]
  · refine ⟨b, ?_, hlive, hlen⟩
    rw [heapWriteElem_other_handle heq]
    exact hget

theorem bufWritable_preserved_by_write {hp : SoaHeap} {h1 h2 : Handle} {n idx : Nat} {v : F64Bits}
    (hbuf : BufUniqueWritable hp h2 n) :
    BufUniqueWritable (heapWriteElem hp h1 idx v) h2 n := by
  rcases hbuf with ⟨b, hget, hlive, hrc, hlen⟩
  by_cases heq : h2 = h1
  · subst heq
    refine ⟨bufSetElem b idx v, ?_, hlive, hrc, hlen⟩
    simp [heapWriteElem, hget, heapSet]
  · refine ⟨b, ?_, hlive, hrc, hlen⟩
    rw [heapWriteElem_other_handle heq]
    exact hget

theorem nbodyHeapWf_preserved_by_write {hp : SoaHeap} {hd : NbodyHandles} {n : Nat}
    {hid : Handle} {idx : Nat} {v : F64Bits}
    (hwf : NbodyHeapWf hp hd n) :
    NbodyHeapWf (heapWriteElem hp hid idx v) hd n where
  wf_x  := bufReadable_preserved_by_write hwf.wf_x
  wf_y  := bufReadable_preserved_by_write hwf.wf_y
  wf_z  := bufReadable_preserved_by_write hwf.wf_z
  wf_m  := bufReadable_preserved_by_write hwf.wf_m
  wf_ax := bufWritable_preserved_by_write hwf.wf_ax
  wf_ay := bufWritable_preserved_by_write hwf.wf_ay
  wf_az := bufWritable_preserved_by_write hwf.wf_az

theorem nbodyHeapWf_preserved_by_writeForce {hp : SoaHeap} {hd : NbodyHandles} {n i : Nat}
    {f : Force3} (hwf : NbodyHeapWf hp hd n) :
    NbodyHeapWf (writeForce hp hd i f) hd n :=
  nbodyHeapWf_preserved_by_write
    (nbodyHeapWf_preserved_by_write
      (nbodyHeapWf_preserved_by_write hwf))

theorem readElem_after_write_same {hp : SoaHeap} {hid : Handle} {n idx : Nat} {v : F64Bits}
    (hbuf : BufUniqueWritable hp hid n) :
    readElem (heapWriteElem hp hid idx v) hid idx = v := by
  rcases hbuf with ⟨b, hget, _, _, _⟩
  simp [readElem, heapWriteElem, hget, heapSet, bufSetElem]

theorem readElem_after_write_other_handle {hp : SoaHeap} {h1 h2 : Handle} {idx k : Nat} {v : F64Bits}
    (hne : h2 ≠ h1) :
    readElem (heapWriteElem hp h1 idx v) h2 k = readElem hp h2 k := by
  simp [readElem, heapWriteElem_other_handle hne]

theorem readElem_after_write_other_idx {hp : SoaHeap} {hid : Handle} {i k : Nat} {v : F64Bits}
    (hne : k ≠ i) :
    readElem (heapWriteElem hp hid i v) hid k = readElem hp hid k := by
  unfold readElem heapWriteElem
  cases hget : hp hid with
  | none => simp [hget]
  | some b => simp [heapSet, bufSetElem, hne]

theorem readCoord_preserved_by_writeForce {hp : SoaHeap} {hd : NbodyHandles} {i k : Nat}
    {f : Force3} (hza : ZeroAliasNbody hd) :
    readCoord (writeForce hp hd i f) hd k = readCoord hp hd k := by
  unfold readCoord writeForce
  have h1x : hd.hx ≠ hd.haz := Ne.symm hza.az_disj.1
  have h2x : hd.hx ≠ hd.hay := Ne.symm hza.ay_disj.1
  have h3x : hd.hx ≠ hd.hax := Ne.symm hza.ax_disj.1
  have h1y : hd.hy ≠ hd.haz := Ne.symm hza.az_disj.2.1
  have h2y : hd.hy ≠ hd.hay := Ne.symm hza.ay_disj.2.1
  have h3y : hd.hy ≠ hd.hax := Ne.symm hza.ax_disj.2.1
  have h1z : hd.hz ≠ hd.haz := Ne.symm hza.az_disj.2.2.1
  have h2z : hd.hz ≠ hd.hay := Ne.symm hza.ay_disj.2.2.1
  have h3z : hd.hz ≠ hd.hax := Ne.symm hza.ax_disj.2.2.1
  simp [readElem_after_write_other_handle, h1x, h2x, h3x, h1y, h2y, h3y, h1z, h2z, h3z]

theorem readMass_preserved_by_writeForce {hp : SoaHeap} {hd : NbodyHandles} {i k : Nat}
    {f : Force3} (hza : ZeroAliasNbody hd) :
    readElem (writeForce hp hd i f) hd.hm k = readElem hp hd.hm k := by
  unfold writeForce
  have h1m : hd.hm ≠ hd.haz := Ne.symm hza.az_disj.2.2.2
  have h2m : hd.hm ≠ hd.hay := Ne.symm hza.ay_disj.2.2.2
  have h3m : hd.hm ≠ hd.hax := Ne.symm hza.ax_disj.2.2.2
  simp [readElem_after_write_other_handle, h1m, h2m, h3m]

theorem readForce_after_writeForce_same {hp : SoaHeap} {hd : NbodyHandles} {n i : Nat}
    {f : Force3} (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n) :
    readForce (writeForce hp hd i f) hd i = f := by
  unfold readForce writeForce
  have hax_ne_az : hd.hax ≠ hd.haz := hza.ax_ne_az
  have hax_ne_ay : hd.hax ≠ hd.hay := hza.ax_ne_ay
  have hay_ne_az : hd.hay ≠ hd.haz := hza.ay_ne_az
  have hwf_ay1 : BufUniqueWritable (heapWriteElem hp hd.hax i f.fx) hd.hay n :=
    bufWritable_preserved_by_write hwf.wf_ay
  have hwf_az2 : BufUniqueWritable (heapWriteElem (heapWriteElem hp hd.hax i f.fx) hd.hay i f.fy) hd.haz n :=
    bufWritable_preserved_by_write (bufWritable_preserved_by_write hwf.wf_az)
  cases f with
  | mk fx fy fz =>
    simp only [Force3.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [readElem_after_write_other_handle hax_ne_az]
      rw [readElem_after_write_other_handle hax_ne_ay]
      exact readElem_after_write_same hwf.wf_ax
    · rw [readElem_after_write_other_handle hay_ne_az]
      exact readElem_after_write_same hwf_ay1
    · exact readElem_after_write_same hwf_az2

theorem readForce_after_writeForce_other {hp : SoaHeap} {hd : NbodyHandles} {i k : Nat}
    {f : Force3} (hza : ZeroAliasNbody hd) (hne : k ≠ i) :
    readForce (writeForce hp hd i f) hd k = readForce hp hd k := by
  unfold readForce writeForce
  have hax_ne_az : hd.hax ≠ hd.haz := hza.ax_ne_az
  have hax_ne_ay : hd.hax ≠ hd.hay := hza.ax_ne_ay
  have hay_ne_az : hd.hay ≠ hd.haz := hza.ay_ne_az
  have hay_ne_ax : hd.hay ≠ hd.hax := Ne.symm hza.ax_ne_ay
  have haz_ne_ay : hd.haz ≠ hd.hay := Ne.symm hza.ay_ne_az
  have haz_ne_ax : hd.haz ≠ hd.hax := Ne.symm hza.ax_ne_az
  simp [readElem_after_write_other_handle, readElem_after_write_other_idx,
        hax_ne_az, hax_ne_ay, hay_ne_az, hay_ne_ax, haz_ne_ay, haz_ne_ax, hne]

theorem writeForce_overwrite_same {hp : SoaHeap} {hd : NbodyHandles} {n i : Nat}
    {f1 f2 : Force3} (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n) :
    writeForce (writeForce hp hd i f1) hd i f2 = writeForce hp hd i f2 := by
  rcases hwf.wf_ax with ⟨bx, hgx, _, _, _⟩
  rcases hwf.wf_ay with ⟨by_, hgy, _, _, _⟩
  rcases hwf.wf_az with ⟨bz, hgz, _, _, _⟩
  unfold writeForce
  have hax_ne_ay : hd.hax ≠ hd.hay := hza.ax_ne_ay
  have hax_ne_az : hd.hax ≠ hd.haz := hza.ax_ne_az
  have hay_ne_az : hd.hay ≠ hd.haz := hza.ay_ne_az
  -- Commute the inner `hax` write past `hay` and `haz`, then collapse duplicates
  rw [heapWriteElem_comm_handles (Ne.symm hax_ne_az)]
  rw [heapWriteElem_comm_handles (Ne.symm hax_ne_ay)]
  rw [heapWriteElem_overwrite_same hgx]
  -- Now commute `hay` write past `haz` and collapse
  rw [heapWriteElem_comm_handles (Ne.symm hay_ne_az)]
  have hgy' : heapWriteElem hp hd.hax i f2.fx hd.hay = some by_ := by
    rw [heapWriteElem_other_handle (Ne.symm hax_ne_ay)]; exact hgy
  rw [heapWriteElem_overwrite_same hgy']
  -- Finally collapse `haz`
  have hgz' : heapWriteElem (heapWriteElem hp hd.hax i f2.fx) hd.hay i f2.fy hd.haz = some bz := by
    rw [heapWriteElem_other_handle (Ne.symm hay_ne_az)]
    rw [heapWriteElem_other_handle (Ne.symm hax_ne_az)]
    exact hgz
  rw [heapWriteElem_overwrite_same hgz']

theorem writeForce_readForce_id {hp : SoaHeap} {hd : NbodyHandles} {n i : Nat}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n) :
    writeForce hp hd i (readForce hp hd i) = hp := by
  rcases hwf.wf_ax with ⟨bx, hgx, _, _, _⟩
  rcases hwf.wf_ay with ⟨by_, hgy, _, _, _⟩
  rcases hwf.wf_az with ⟨bz, hgz, _, _, _⟩
  funext k
  unfold writeForce readForce
  have hax_ne_ay : hd.hax ≠ hd.hay := hza.ax_ne_ay
  have hax_ne_az : hd.hax ≠ hd.haz := hza.ax_ne_az
  have hay_ne_az : hd.hay ≠ hd.haz := hza.ay_ne_az
  by_cases hkz : k = hd.haz
  · subst hkz
    have hgz' : heapWriteElem (heapWriteElem hp hd.hax i (readElem hp hd.hax i))
        hd.hay i (readElem hp hd.hay i) hd.haz = some bz := by
      rw [heapWriteElem_other_handle (Ne.symm hay_ne_az)]
      rw [heapWriteElem_other_handle (Ne.symm hax_ne_az)]
      exact hgz
    rw [heapWriteElem_eq_heapSet hgz', heapSet_same, hgz]
    congr 1
    cases bz with
    | mk len rc freed data =>
      simp only [bufSetElem, BufObj.mk.injEq, true_and]
      funext idx
      by_cases hi : idx = i
      · subst hi; simp [readElem, hgz]
      · simp [hi]
  · rw [heapWriteElem_other_handle hkz]
    by_cases hky : k = hd.hay
    · subst hky
      have hgy' : heapWriteElem hp hd.hax i (readElem hp hd.hax i) hd.hay = some by_ := by
        rw [heapWriteElem_other_handle (Ne.symm hax_ne_ay)]
        exact hgy
      rw [heapWriteElem_eq_heapSet hgy', heapSet_same, hgy]
      congr 1
      cases by_ with
      | mk len rc freed data =>
        simp only [bufSetElem, BufObj.mk.injEq, true_and]
        funext idx
        by_cases hi : idx = i
        · subst hi; simp [readElem, hgy]
        · simp [hi]
    · rw [heapWriteElem_other_handle hky]
      by_cases hkx : k = hd.hax
      · subst hkx
        rw [heapWriteElem_eq_heapSet hgx, heapSet_same, hgx]
        congr 1
        cases bx with
        | mk len rc freed data =>
          simp only [bufSetElem, BufObj.mk.injEq, true_and]
          funext idx
          by_cases hi : idx = i
          · subst hi; simp [readElem, hgx]
          · simp [hi]
      · rw [heapWriteElem_other_handle hkx]

/-! ============================================================================
    PART 3 — INNER-LOOP OPERATIONAL SEMANTICS (UNOPTIMIZED VS. HOISTED & SUNK)
    ============================================================================ -/

/-- Checked load of body `k`'s 3D coordinates `(x[k], y[k], z[k])`. -/
def evalLoadCoord (hp : SoaHeap) (hd : NbodyHandles) (k : Nat) : EvalRes Coord3 :=
  match evalLoad hp hd.hx k with
  | .ok xv hp1 =>
    match evalLoad hp1 hd.hy k with
    | .ok yv hp2 =>
      match evalLoad hp2 hd.hz k with
      | .ok zv hp3 => .ok { x := xv, y := yv, z := zv } hp3
      | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
    | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
  | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

/-- Checked load of body `k`'s 3D force `(ax[k], ay[k], az[k])`. -/
def evalLoadForce (hp : SoaHeap) (hd : NbodyHandles) (k : Nat) : EvalRes Force3 :=
  match evalLoad hp hd.hax k with
  | .ok fxv hp1 =>
    match evalLoad hp1 hd.hay k with
    | .ok fyv hp2 =>
      match evalLoad hp2 hd.haz k with
      | .ok fzv hp3 => .ok { fx := fxv, fy := fyv, fz := fzv } hp3
      | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
    | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
  | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

/-- Checked unique in-place store of body `i`'s 3D force `(ax[i], ay[i], az[i]) := f`. -/
def evalStoreForce (hp : SoaHeap) (hd : NbodyHandles) (i : Nat) (f : Force3) : EvalRes Unit :=
  match evalStoreUnique hp hd.hax i f.fx with
  | .ok () hp1 =>
    match evalStoreUnique hp1 hd.hay i f.fy with
    | .ok () hp2 => evalStoreUnique hp2 hd.haz i f.fz
    | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
  | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

theorem evalLoadCoord_of_wf {hp : SoaHeap} {hd : NbodyHandles} {n k : Nat}
    (hwf : NbodyHeapWf hp hd n) (hlt : k < n) :
    evalLoadCoord hp hd k = .ok (readCoord hp hd k) hp := by
  simp [evalLoadCoord, readCoord,
        evalLoad_of_readable hwf.wf_x hlt,
        evalLoad_of_readable hwf.wf_y hlt,
        evalLoad_of_readable hwf.wf_z hlt]

theorem evalLoadForce_of_wf {hp : SoaHeap} {hd : NbodyHandles} {n k : Nat}
    (hwf : NbodyHeapWf hp hd n) (hlt : k < n) :
    evalLoadForce hp hd k = .ok (readForce hp hd k) hp := by
  simp [evalLoadForce, readForce,
        evalLoad_of_writable hwf.wf_ax hlt,
        evalLoad_of_writable hwf.wf_ay hlt,
        evalLoad_of_writable hwf.wf_az hlt]

theorem evalStoreForce_of_wf {hp : SoaHeap} {hd : NbodyHandles} {n i : Nat} {f : Force3}
    (hwf : NbodyHeapWf hp hd n) (hlt : i < n) :
    evalStoreForce hp hd i f = .ok () (writeForce hp hd i f) := by
  have h1 := evalStoreUnique_of_writable hwf.wf_ax hlt (v := f.fx)
  have hwf1 : NbodyHeapWf (heapWriteElem hp hd.hax i f.fx) hd n :=
    nbodyHeapWf_preserved_by_write hwf
  have h2 := evalStoreUnique_of_writable hwf1.wf_ay hlt (v := f.fy)
  have hwf2 : NbodyHeapWf (heapWriteElem (heapWriteElem hp hd.hax i f.fx) hd.hay i f.fy) hd n :=
    nbodyHeapWf_preserved_by_write hwf1
  have h3 := evalStoreUnique_of_writable hwf2.wf_az hlt (v := f.fz)
  simp [evalStoreForce, writeForce, h1, h2, h3]

/-- Checked single-component read-modify-write `arr[idx] := fadd(arr[idx], delta)`. -/
def evalRmwUnique (ops : F64Ops) (hp : SoaHeap) (hid : Handle) (idx : Nat) (delta : F64Bits) :
    EvalRes Unit :=
  match evalLoad hp hid idx with
  | .ok cur hp1 => evalStoreUnique hp1 hid idx (ops.fadd cur delta)
  | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

theorem evalRmwUnique_of_writable {ops : F64Ops} {hp : SoaHeap} {hid : Handle} {n idx : Nat}
    {delta : F64Bits} (hbuf : BufUniqueWritable hp hid n) (hlt : idx < n) :
    evalRmwUnique ops hp hid idx delta =
      .ok () (heapWriteElem hp hid idx (ops.fadd (readElem hp hid idx) delta)) := by
  simp only [evalRmwUnique, evalLoad_of_writable hbuf hlt, evalStoreUnique_of_writable hbuf hlt]

/-- One unoptimized inner-loop iteration `j` for outer body `i`:
    1. Reloads outer body `i` coordinates `(x[i], y[i], z[i])` from memory.
    2. Loads inner body `j` coordinates `(x[j], y[j], z[j])` and mass `m[j]`.
    3. Computes pairwise force contribution `df := kernel(i, j, pos_i, pos_j, m_j)`.
    4. Performs sequential in-memory RMW: `ax[i] += df.fx; ay[i] += df.fy; az[i] += df.fz`. -/
def evalInnerStepUnopt (ops : F64Ops) (kern : PairKernel) (hd : NbodyHandles)
    (i j : Nat) (hp : SoaHeap) : EvalRes Unit :=
  match evalLoadCoord hp hd i with
  | .ok ci hp1 =>
    match evalLoadCoord hp1 hd j with
    | .ok cj hp2 =>
      match evalLoad hp2 hd.hm j with
      | .ok mj hp3 =>
        let df := kern.evalPair i j ci cj mj
        match evalRmwUnique ops hp3 hd.hax i df.fx with
        | .ok () hp4 =>
          match evalRmwUnique ops hp4 hd.hay i df.fy with
          | .ok () hp5 => evalRmwUnique ops hp5 hd.haz i df.fz
          | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
        | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
      | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
    | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
  | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

/-- Unoptimized RMW inner loop over `js : List Nat`. -/
def evalInnerLoopUnopt (ops : F64Ops) (kern : PairKernel) (hd : NbodyHandles)
    (i : Nat) (js : List Nat) (hp : SoaHeap) : EvalRes Unit :=
  match js with
  | [] => .ok () hp
  | j :: rest =>
    match evalInnerStepUnopt ops kern hd i j hp with
    | .ok () hp' => evalInnerLoopUnopt ops kern hd i rest hp'
    | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

/-- Optimized register-only inner loop over `js : List Nat`:
    Uses pre-hoisted `ci = (xi, yi, zi)` and scalar accumulator register `acc = (fx, fy, fz)`.
    Performs ZERO loads of `(x[i], y[i], z[i])` and ZERO loads/stores of `(ax[i], ay[i], az[i])`. -/
def evalInnerLoopReg (ops : F64Ops) (kern : PairKernel) (hd : NbodyHandles)
    (i : Nat) (ci : Coord3) (js : List Nat) (acc : Force3) (hp : SoaHeap) : EvalRes Force3 :=
  match js with
  | [] => .ok acc hp
  | j :: rest =>
    match evalLoadCoord hp hd j with
    | .ok cj hp1 =>
      match evalLoad hp1 hd.hm j with
      | .ok mj hp2 =>
        let df := kern.evalPair i j ci cj mj
        evalInnerLoopReg ops kern hd i ci rest (Force3.add ops acc df) hp2
      | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
    | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

/-- Zero-initialized unoptimized inner loop (stores `0.0` into `ax[i], ay[i], az[i]`
    then runs the unoptimized RMW inner loop). Mirrors naive `compute_accel_direct`. -/
def evalInnerZeroUnopt (ops : F64Ops) (kern : PairKernel) (hd : NbodyHandles)
    (i : Nat) (js : List Nat) (hp : SoaHeap) : EvalRes Unit :=
  match evalStoreForce hp hd i (Force3.zero ops) with
  | .ok () hp0 => evalInnerLoopUnopt ops kern hd i js hp0
  | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

/-- Zero-initialized optimized inner loop:
    1. Preheader hoist: load `ci := (x[i], y[i], z[i])` ONCE.
    2. Register-only inner loop starting from `acc := (0.0, 0.0, 0.0)`.
    3. Exit sink: store `(ax[i], ay[i], az[i]) := acc'` ONCE. -/
def evalInnerZeroOpt (ops : F64Ops) (kern : PairKernel) (hd : NbodyHandles)
    (i : Nat) (js : List Nat) (hp : SoaHeap) : EvalRes Unit :=
  match evalLoadCoord hp hd i with
  | .ok ci hp1 =>
    match evalInnerLoopReg ops kern hd i ci js (Force3.zero ops) hp1 with
    | .ok acc' hp2 => evalStoreForce hp2 hd i acc'
    | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
  | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

/-- Accumulate-onto-existing optimized inner loop:
    1. Preheader hoist: load `ci := (x[i], y[i], z[i])` ONCE and `acc0 := (ax[i], ay[i], az[i])` ONCE.
    2. Register-only inner loop starting from `acc0`.
    3. Exit sink: store `(ax[i], ay[i], az[i]) := acc'` ONCE. -/
def evalInnerAccumOpt (ops : F64Ops) (kern : PairKernel) (hd : NbodyHandles)
    (i : Nat) (js : List Nat) (hp : SoaHeap) : EvalRes Unit :=
  match evalLoadCoord hp hd i with
  | .ok ci hp1 =>
    match evalLoadForce hp1 hd i with
    | .ok acc0 hp2 =>
      match evalInnerLoopReg ops kern hd i ci js acc0 hp2 with
      | .ok acc' hp3 => evalStoreForce hp3 hd i acc'
      | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
    | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
  | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

/-- Pure mathematical specification of the register-only force reduction over `js`. -/
def foldForce (ops : F64Ops) (kern : PairKernel) (hp : SoaHeap) (hd : NbodyHandles)
    (i : Nat) (ci : Coord3) (js : List Nat) (acc : Force3) : Force3 :=
  match js with
  | [] => acc
  | j :: rest =>
    let cj := readCoord hp hd j
    let mj := readElem hp hd.hm j
    let df := kern.evalPair i j ci cj mj
    foldForce ops kern hp hd i ci rest (Force3.add ops acc df)

/-- Exact memory traffic accounting for outer-body loads and accumulator accesses. -/
structure MemStats where
  outerCoordLoads : Nat
  accLoads        : Nat
  accStores       : Nat
  deriving DecidableEq, Repr

/-- Unoptimized zero-init inner loop memory traffic for `m` inner iterations. -/
def memStatsInnerZeroUnopt (m : Nat) : MemStats :=
  { outerCoordLoads := 3 * m
    accLoads        := 3 * m
    accStores       := 3 + 3 * m }

/-- Optimized zero-init inner loop memory traffic for `m` inner iterations. -/
def memStatsInnerZeroOpt (_m : Nat) : MemStats :=
  { outerCoordLoads := 3
    accLoads        := 0
    accStores       := 3 }

/-! ============================================================================
    PART 4 — INNER-LOOP SOUNDNESS THEOREMS & FRAME PRESERVATION
    ============================================================================ -/

theorem evalInnerLoopReg_eq_foldForce {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n i : Nat} {ci : Coord3} {js : List Nat} {acc : Force3} {hp : SoaHeap}
    (hwf : NbodyHeapWf hp hd n) (hjs : ∀ j ∈ js, j < n) :
    evalInnerLoopReg ops kern hd i ci js acc hp =
      .ok (foldForce ops kern hp hd i ci js acc) hp := by
  induction js generalizing acc with
  | nil => rfl
  | cons j rest ih =>
    have hj : j < n := hjs j (by simp)
    have hrest : ∀ k ∈ rest, k < n := fun k hk => hjs k (by simp [hk])
    simp only [evalInnerLoopReg, foldForce,
               evalLoadCoord_of_wf hwf hj,
               evalLoad_of_readable hwf.wf_m hj]
    exact ih hrest

theorem foldForce_invariant_under_writeForce {ops : F64Ops} {kern : PairKernel}
    {hd : NbodyHandles} {hp : SoaHeap} {i i' : Nat} {ci : Coord3}
    {js : List Nat} {acc f : Force3} (hza : ZeroAliasNbody hd) :
    foldForce ops kern (writeForce hp hd i' f) hd i ci js acc =
      foldForce ops kern hp hd i ci js acc := by
  induction js generalizing acc with
  | nil => rfl
  | cons j rest ih =>
    simp only [foldForce,
               readCoord_preserved_by_writeForce hza,
               readMass_preserved_by_writeForce hza]
    exact ih

/-- Core lockstep simulation theorem for the unoptimized RMW inner loop:
    Starting from any well-formed heap `hp` where `ax[i], ay[i], az[i]` currently hold `acc`,
    running `evalInnerLoopUnopt` over any in-bounds `js` produces the exact heap
    `writeForce hp hd i (foldForce ops kern hp hd i (readCoord hp hd i) js acc)`
    (or `hp` unchanged when `js = []`). -/
theorem evalInnerLoopUnopt_eq_writeForce {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n i : Nat} {js : List Nat} {hp : SoaHeap}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n)
    (hi : i < n) (hjs : ∀ j ∈ js, j < n) :
    evalInnerLoopUnopt ops kern hd i js hp =
      .ok () (writeForce hp hd i
        (foldForce ops kern hp hd i (readCoord hp hd i) js (readForce hp hd i))) := by
  induction js generalizing hp with
  | nil =>
    simp only [evalInnerLoopUnopt, foldForce]
    rw [writeForce_readForce_id hza hwf]
  | cons j rest ih =>
    have hj : j < n := hjs j (by simp)
    have hrest : ∀ k ∈ rest, k < n := fun k hk => hjs k (by simp [hk])
    let ci := readCoord hp hd i
    let cj := readCoord hp hd j
    let mj := readElem hp hd.hm j
    let df := kern.evalPair i j ci cj mj
    let nextF := Force3.add ops (readForce hp hd i) df
    let hp1 := writeForce hp hd i nextF
    have hstep : evalInnerStepUnopt ops kern hd i j hp = .ok () hp1 := by
      unfold evalInnerStepUnopt
      rw [evalLoadCoord_of_wf hwf hi]; dsimp only
      rw [evalLoadCoord_of_wf hwf hj]; dsimp only
      rw [evalLoad_of_readable hwf.wf_m hj]; dsimp only
      rw [evalRmwUnique_of_writable hwf.wf_ax hi]
      have hwf_a : NbodyHeapWf (heapWriteElem hp hd.hax i (ops.fadd (readElem hp hd.hax i) df.fx)) hd n :=
        nbodyHeapWf_preserved_by_write hwf
      dsimp only
      rw [evalRmwUnique_of_writable hwf_a.wf_ay hi]
      have hry : readElem (heapWriteElem hp hd.hax i (ops.fadd (readElem hp hd.hax i) df.fx)) hd.hay i =
          readElem hp hd.hay i :=
        readElem_after_write_other_handle (Ne.symm hza.ax_ne_ay)
      rw [hry]
      have hwf_ab : NbodyHeapWf
          (heapWriteElem (heapWriteElem hp hd.hax i (ops.fadd (readElem hp hd.hax i) df.fx))
            hd.hay i (ops.fadd (readElem hp hd.hay i) df.fy)) hd n :=
        nbodyHeapWf_preserved_by_write hwf_a
      dsimp only
      rw [evalRmwUnique_of_writable hwf_ab.wf_az hi]
      have hrz : readElem
          (heapWriteElem (heapWriteElem hp hd.hax i (ops.fadd (readElem hp hd.hax i) df.fx))
            hd.hay i (ops.fadd (readElem hp hd.hay i) df.fy)) hd.haz i =
          readElem hp hd.haz i := by
        rw [readElem_after_write_other_handle (Ne.symm hza.ay_ne_az)]
        rw [readElem_after_write_other_handle (Ne.symm hza.ax_ne_az)]
      rw [hrz]
      rfl
    simp only [evalInnerLoopUnopt, hstep]
    have hwf1 : NbodyHeapWf hp1 hd n := nbodyHeapWf_preserved_by_writeForce hwf
    rw [ih hwf1 hrest]
    have hci1 : readCoord hp1 hd i = ci := readCoord_preserved_by_writeForce hza
    have hf1 : readForce hp1 hd i = nextF := readForce_after_writeForce_same hza hwf
    rw [hci1, hf1]
    rw [foldForce_invariant_under_writeForce hza]
    rw [writeForce_overwrite_same hza hwf]
    rfl

/-- Master Inner-Loop Soundness Theorem (Zero-Initialized Force Accumulation):
    Under `ZeroAliasNbody`, `NbodyHeapWf`, `i < n`, and `∀ j ∈ js, j < n`,
    hoisting `(x[i], y[i], z[i])` to the inner-loop preheader and sinking
    `(ax[i], ay[i], az[i])` stores to the inner-loop exit produces the exact
    bit-identical heap as the unoptimized inner loop (for ALL `js`, including `js = []`). -/
theorem innerLoop_zeroInit_hoist_sink_sound {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n i : Nat} {js : List Nat} {hp : SoaHeap}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n)
    (hi : i < n) (hjs : ∀ j ∈ js, j < n) :
    evalInnerZeroOpt ops kern hd i js hp = evalInnerZeroUnopt ops kern hd i js hp := by
  -- Evaluate optimized side
  have hopt : evalInnerZeroOpt ops kern hd i js hp =
      .ok () (writeForce hp hd i
        (foldForce ops kern hp hd i (readCoord hp hd i) js (Force3.zero ops))) := by
    simp only [evalInnerZeroOpt,
               evalLoadCoord_of_wf hwf hi,
               evalInnerLoopReg_eq_foldForce hwf hjs,
               evalStoreForce_of_wf hwf hi]
  -- Evaluate unoptimized side
  have hwf0 : NbodyHeapWf (writeForce hp hd i (Force3.zero ops)) hd n :=
    nbodyHeapWf_preserved_by_writeForce hwf
  have hunopt : evalInnerZeroUnopt ops kern hd i js hp =
      .ok () (writeForce hp hd i
        (foldForce ops kern hp hd i (readCoord hp hd i) js (Force3.zero ops))) := by
    simp only [evalInnerZeroUnopt, evalStoreForce_of_wf hwf hi]
    rw [evalInnerLoopUnopt_eq_writeForce hza hwf0 hi hjs]
    rw [readCoord_preserved_by_writeForce hza]
    rw [readForce_after_writeForce_same hza hwf]
    rw [foldForce_invariant_under_writeForce hza]
    rw [writeForce_overwrite_same hza hwf]
  rw [hopt, hunopt]

/-- Master Inner-Loop Soundness Theorem (Accumulate-Onto-Existing Force Accumulation):
    Under `ZeroAliasNbody`, `NbodyHeapWf`, `i < n`, and `∀ j ∈ js, j < n`,
    hoisting `(x[i], y[i], z[i])` and pre-loading `(ax[i], ay[i], az[i])` into scalar
    registers before the inner loop, then sinking the store at exit, is bit-exact
    identical to the unoptimized RMW inner loop (including 0-trip `js = []`). -/
theorem innerLoop_accum_hoist_sink_sound {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n i : Nat} {js : List Nat} {hp : SoaHeap}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n)
    (hi : i < n) (hjs : ∀ j ∈ js, j < n) :
    evalInnerAccumOpt ops kern hd i js hp = evalInnerLoopUnopt ops kern hd i js hp := by
  have hopt : evalInnerAccumOpt ops kern hd i js hp =
      .ok () (writeForce hp hd i
        (foldForce ops kern hp hd i (readCoord hp hd i) js (readForce hp hd i))) := by
    simp only [evalInnerAccumOpt,
               evalLoadCoord_of_wf hwf hi,
               evalLoadForce_of_wf hwf hi,
               evalInnerLoopReg_eq_foldForce hwf hjs,
               evalStoreForce_of_wf hwf hi]
  rw [hopt, evalInnerLoopUnopt_eq_writeForce hza hwf hi hjs]

/-- Frame Preservation Theorem: Inner loop for body `i` never modifies coordinates or masses. -/
theorem innerLoop_preserves_inputs {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n i k : Nat} {js : List Nat} {hp hp' : SoaHeap}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n)
    (hi : i < n) (hjs : ∀ j ∈ js, j < n)
    (heval : evalInnerZeroOpt ops kern hd i js hp = .ok () hp') :
    readCoord hp' hd k = readCoord hp hd k ∧ readElem hp' hd.hm k = readElem hp hd.hm k := by
  have hopt : evalInnerZeroOpt ops kern hd i js hp =
      .ok () (writeForce hp hd i
        (foldForce ops kern hp hd i (readCoord hp hd i) js (Force3.zero ops))) := by
    simp only [evalInnerZeroOpt,
               evalLoadCoord_of_wf hwf hi,
               evalInnerLoopReg_eq_foldForce hwf hjs,
               evalStoreForce_of_wf hwf hi]
  rw [hopt] at heval
  cases heval
  exact ⟨readCoord_preserved_by_writeForce hza, readMass_preserved_by_writeForce hza⟩

/-- Cross-Body Frame Preservation Theorem: Inner loop for body `i` never modifies `ax[k], ay[k], az[k]` for `k ≠ i`. -/
theorem innerLoop_preserves_other_bodies {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n i k : Nat} {js : List Nat} {hp hp' : SoaHeap}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n)
    (hi : i < n) (hjs : ∀ j ∈ js, j < n) (hne : k ≠ i)
    (heval : evalInnerZeroOpt ops kern hd i js hp = .ok () hp') :
    readForce hp' hd k = readForce hp hd k := by
  have hopt : evalInnerZeroOpt ops kern hd i js hp =
      .ok () (writeForce hp hd i
        (foldForce ops kern hp hd i (readCoord hp hd i) js (Force3.zero ops))) := by
    simp only [evalInnerZeroOpt,
               evalLoadCoord_of_wf hwf hi,
               evalInnerLoopReg_eq_foldForce hwf hjs,
               evalStoreForce_of_wf hwf hi]
  rw [hopt] at heval
  cases heval
  exact readForce_after_writeForce_other hza hne

/-- Inner-loop memory traffic reduction theorem: for any `m ≥ 1` inner iterations,
    outer-body coordinate loads drop from `3 * m` to `3`, accumulator loads drop from
    `3 * m` to `0`, and accumulator stores drop from `3 + 3 * m` to `3`. -/
theorem innerLoop_hoist_sink_traffic_reduction (m : Nat) (hm : 1 ≤ m) :
    (memStatsInnerZeroOpt m).outerCoordLoads ≤ (memStatsInnerZeroUnopt m).outerCoordLoads ∧
    (memStatsInnerZeroOpt m).accLoads ≤ (memStatsInnerZeroUnopt m).accLoads ∧
    (memStatsInnerZeroOpt m).accStores ≤ (memStatsInnerZeroUnopt m).accStores ∧
    (memStatsInnerZeroUnopt m).outerCoordLoads - (memStatsInnerZeroOpt m).outerCoordLoads = 3 * (m - 1) ∧
    (memStatsInnerZeroUnopt m).accStores - (memStatsInnerZeroOpt m).accStores = 3 * m := by
  simp only [memStatsInnerZeroOpt, memStatsInnerZeroUnopt]
  omega

/-! ============================================================================
    PART 5 — FULL PAIRWISE O(N^2) OUTER-LOOP SOUNDNESS & TRAFFIC THEOREMS
    ============================================================================ -/

/-- Execute an outer loop over an arbitrary list of outer body indices `is`,
    running `innerFn i (jSched i)` on each outer iteration. -/
def evalOuterLoop (innerFn : Nat → List Nat → SoaHeap → EvalRes Unit)
    (jSched : Nat → List Nat) (is : List Nat) (hp : SoaHeap) : EvalRes Unit :=
  match is with
  | [] => .ok () hp
  | i :: rest =>
    match innerFn i (jSched i) hp with
    | .ok () hp' => evalOuterLoop innerFn jSched rest hp'
    | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

/-- Generalized outer-loop soundness for zero-initialized pairwise loops over ANY
    outer index list `is` and ANY inner index schedule `jSched : Nat → List Nat`. -/
theorem outer_nbody_zeroInit_sound_list {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n : Nat} {is : List Nat} {jSched : Nat → List Nat} {hp : SoaHeap}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n)
    (his : ∀ i ∈ is, i < n) (hjs : ∀ i ∈ is, ∀ j ∈ jSched i, j < n) :
    evalOuterLoop (evalInnerZeroOpt ops kern hd) jSched is hp =
      evalOuterLoop (evalInnerZeroUnopt ops kern hd) jSched is hp := by
  induction is generalizing hp with
  | nil => rfl
  | cons i rest ih =>
    have hi : i < n := his i (by simp)
    have hji : ∀ j ∈ jSched i, j < n := hjs i (by simp)
    have hrest_is : ∀ k ∈ rest, k < n := fun k hk => his k (by simp [hk])
    have hrest_js : ∀ k ∈ rest, ∀ j ∈ jSched k, j < n := fun k hk => hjs k (by simp [hk])
    simp only [evalOuterLoop]
    rw [innerLoop_zeroInit_hoist_sink_sound hza hwf hi hji]
    have hstep : evalInnerZeroUnopt ops kern hd i (jSched i) hp =
        .ok () (writeForce hp hd i
          (foldForce ops kern hp hd i (readCoord hp hd i) (jSched i) (Force3.zero ops))) := by
      rw [← innerLoop_zeroInit_hoist_sink_sound hza hwf hi hji]
      simp only [evalInnerZeroOpt,
                 evalLoadCoord_of_wf hwf hi,
                 evalInnerLoopReg_eq_foldForce hwf hji,
                 evalStoreForce_of_wf hwf hi]
    rw [hstep]
    have hwf' : NbodyHeapWf (writeForce hp hd i
        (foldForce ops kern hp hd i (readCoord hp hd i) (jSched i) (Force3.zero ops))) hd n :=
      nbodyHeapWf_preserved_by_writeForce hwf
    exact ih hwf' hrest_is hrest_js

/-- Generalized outer-loop soundness for accumulate-onto-existing pairwise loops over ANY
    outer index list `is` and ANY inner index schedule `jSched : Nat → List Nat`. -/
theorem outer_nbody_accum_sound_list {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n : Nat} {is : List Nat} {jSched : Nat → List Nat} {hp : SoaHeap}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n)
    (his : ∀ i ∈ is, i < n) (hjs : ∀ i ∈ is, ∀ j ∈ jSched i, j < n) :
    evalOuterLoop (evalInnerAccumOpt ops kern hd) jSched is hp =
      evalOuterLoop (evalInnerLoopUnopt ops kern hd) jSched is hp := by
  induction is generalizing hp with
  | nil => rfl
  | cons i rest ih =>
    have hi : i < n := his i (by simp)
    have hji : ∀ j ∈ jSched i, j < n := hjs i (by simp)
    have hrest_is : ∀ k ∈ rest, k < n := fun k hk => his k (by simp [hk])
    have hrest_js : ∀ k ∈ rest, ∀ j ∈ jSched k, j < n := fun k hk => hjs k (by simp [hk])
    simp only [evalOuterLoop]
    rw [innerLoop_accum_hoist_sink_sound hza hwf hi hji]
    rw [evalInnerLoopUnopt_eq_writeForce hza hwf hi hji]
    have hwf' : NbodyHeapWf (writeForce hp hd i
        (foldForce ops kern hp hd i (readCoord hp hd i) (jSched i) (readForce hp hd i))) hd n :=
      nbodyHeapWf_preserved_by_writeForce hwf
    exact ih hwf' hrest_is hrest_js

/-- Helper: every element of `List.range n` is `< n`. -/
theorem mem_range_lt {n k : Nat} (hk : k ∈ List.range n) : k < n :=
  List.mem_range.mp hk

/-- Upper-triangular inner index schedule `j ∈ [i + 1, n)`. -/
def upperTriSched (n i : Nat) : List Nat :=
  (List.range (n - (i + 1))).map (fun d => i + 1 + d)

theorem mem_upperTriSched_lt {n i j : Nat} (hj : j ∈ upperTriSched n i) : j < n := by
  simp only [upperTriSched, List.mem_map, List.mem_range] at hj
  rcases hj with ⟨d, hd, rfl⟩
  omega

/-- Self-excluded inner index schedule `j ∈ [0, n) \ {i}`. -/
def selfExclSched (n i : Nat) : List Nat :=
  (List.range n).filter (fun j => j != i)

theorem mem_selfExclSched_lt {n i j : Nat} (hj : j ∈ selfExclSched n i) : j < n := by
  simp only [selfExclSched, List.mem_filter, List.mem_range] at hj
  exact hj.1

/-- FLAGSHIP THEOREM 1 — Full Pairwise O(N^2) N-Body Outer LICM & Accumulator Sinking
    (Zero-Initialized, matching `compute_accel_direct` for all `n ≥ 0`). -/
theorem nbody_pairwise_o_n2_zeroInit_sound {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n : Nat} {hp : SoaHeap}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n) :
    evalOuterLoop (evalInnerZeroOpt ops kern hd) (fun _ => List.range n) (List.range n) hp =
      evalOuterLoop (evalInnerZeroUnopt ops kern hd) (fun _ => List.range n) (List.range n) hp :=
  outer_nbody_zeroInit_sound_list hza hwf
    (fun _ hi => mem_range_lt hi)
    (fun _ _ _ hj => mem_range_lt hj)

/-- FLAGSHIP THEOREM 2 — Full Pairwise O(N^2) Self-Excluded (`j ≠ i`) Loop Soundness. -/
theorem nbody_pairwise_o_n2_selfExcl_sound {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n : Nat} {hp : SoaHeap}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n) :
    evalOuterLoop (evalInnerZeroOpt ops kern hd) (selfExclSched n) (List.range n) hp =
      evalOuterLoop (evalInnerZeroUnopt ops kern hd) (selfExclSched n) (List.range n) hp :=
  outer_nbody_zeroInit_sound_list hza hwf
    (fun _ hi => mem_range_lt hi)
    (fun _ _ _ hj => mem_selfExclSched_lt hj)

/-- FLAGSHIP THEOREM 3 — Full Pairwise O(N^2) Accumulate-Onto-Existing Loop Soundness. -/
theorem nbody_pairwise_o_n2_accum_sound {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n : Nat} {hp : SoaHeap}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n) :
    evalOuterLoop (evalInnerAccumOpt ops kern hd) (fun _ => List.range n) (List.range n) hp =
      evalOuterLoop (evalInnerLoopUnopt ops kern hd) (fun _ => List.range n) (List.range n) hp :=
  outer_nbody_accum_sound_list hza hwf
    (fun _ hi => mem_range_lt hi)
    (fun _ _ _ hj => mem_range_lt hj)

/-- FLAGSHIP THEOREM 4 — Upper-Triangular Pairwise Loop Soundness (`j ∈ [i+1, n)`),
    including the 0-trip inner loop at `i = n - 1` (matching `total_energy` in `nbody.zed`). -/
theorem nbody_upper_triangular_sound {ops : F64Ops} {kern : PairKernel} {hd : NbodyHandles}
    {n : Nat} {hp : SoaHeap}
    (hza : ZeroAliasNbody hd) (hwf : NbodyHeapWf hp hd n) :
    evalOuterLoop (evalInnerZeroOpt ops kern hd) (upperTriSched n) (List.range n) hp =
      evalOuterLoop (evalInnerZeroUnopt ops kern hd) (upperTriSched n) (List.range n) hp :=
  outer_nbody_zeroInit_sound_list hza hwf
    (fun _ hi => mem_range_lt hi)
    (fun _ _ _ hj => mem_upperTriSched_lt hj)

/-- Exact O(N^2) -> O(N) total memory-traffic reduction across all `N` outer iterations. -/
theorem nbody_o_n2_mem_traffic_theorem (n : Nat) :
    n * (memStatsInnerZeroUnopt n).outerCoordLoads = 3 * n * n ∧
    n * (memStatsInnerZeroOpt n).outerCoordLoads = 3 * n ∧
    n * (memStatsInnerZeroUnopt n).accLoads = 3 * n * n ∧
    n * (memStatsInnerZeroOpt n).accLoads = 0 ∧
    n * (memStatsInnerZeroUnopt n).accStores = 3 * n + 3 * n * n ∧
    n * (memStatsInnerZeroOpt n).accStores = 3 * n := by
  simp only [memStatsInnerZeroUnopt, memStatsInnerZeroOpt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_left_comm, Nat.mul_assoc]
  · rw [Nat.mul_comm]
  · rw [Nat.mul_left_comm, Nat.mul_assoc]
  · simp
  · rw [Nat.mul_add, Nat.mul_comm n 3, Nat.mul_left_comm, Nat.mul_assoc]
  · rw [Nat.mul_comm]

/-! ============================================================================
    PART 6 — GUARDED COMPILER PASS DRIVER & `@cryptosafe` PRESERVATION
    ============================================================================ -/

/-- Observable memory-access trace event for `@cryptosafe` constant-time auditing. -/
inductive MemTraceEvent where
  | loadCoord (bodyIdx : Nat)
  | loadMass  (bodyIdx : Nat)
  | loadAcc   (bodyIdx : Nat)
  | storeAcc  (bodyIdx : Nat)
  deriving DecidableEq, Repr

/-- Compiler pass configuration flag for `@cryptosafe` / `#secret` functions. -/
structure OptConfig where
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Decidable check of the zero-aliasing side condition on `NbodyHandles`. -/
def checkZeroAlias (hd : NbodyHandles) : Bool :=
  (hd.hax != hd.hay) && (hd.hax != hd.haz) && (hd.hay != hd.haz) &&
  (hd.hax != hd.hx) && (hd.hax != hd.hy) && (hd.hax != hd.hz) && (hd.hax != hd.hm) &&
  (hd.hay != hd.hx) && (hd.hay != hd.hy) && (hd.hay != hd.hz) && (hd.hay != hd.hm) &&
  (hd.haz != hd.hx) && (hd.haz != hd.hy) && (hd.haz != hd.hz) && (hd.haz != hd.hm)

theorem checkZeroAlias_sound {hd : NbodyHandles} (h : checkZeroAlias hd = true) :
    ZeroAliasNbody hd := by
  unfold checkZeroAlias at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  exact
    { ax_ne_ay := h1
      ax_ne_az := h2
      ay_ne_az := h3
      ax_disj  := ⟨h4, h5, h6, h7⟩
      ay_disj  := ⟨h8, h9, h10, h11⟩
      az_disj  := ⟨h12, h13, h14, h15⟩ }

/-- Guarded compiler pass: short-circuits to verbatim unoptimized execution when
    `cfg.cryptosafe = true` or `checkZeroAlias hd = false`. -/
def runNbodyPass (cfg : OptConfig) (ops : F64Ops) (kern : PairKernel) (hd : NbodyHandles)
    (n : Nat) (hp : SoaHeap) : EvalRes Unit :=
  if cfg.cryptosafe then
    evalOuterLoop (evalInnerZeroUnopt ops kern hd) (fun _ => List.range n) (List.range n) hp
  else if checkZeroAlias hd then
    evalOuterLoop (evalInnerZeroOpt ops kern hd) (fun _ => List.range n) (List.range n) hp
  else
    evalOuterLoop (evalInnerZeroUnopt ops kern hd) (fun _ => List.range n) (List.range n) hp

/-- `@cryptosafe` Verbatim Identity Theorem: when `cfg.cryptosafe = true`, the pass
    never alters instruction schedule or memory-access trace. -/
theorem optPass_cryptosafe_identity (ops : F64Ops) (kern : PairKernel) (hd : NbodyHandles)
    (n : Nat) (hp : SoaHeap) :
    runNbodyPass { cryptosafe := true } ops kern hd n hp =
      evalOuterLoop (evalInnerZeroUnopt ops kern hd) (fun _ => List.range n) (List.range n) hp := by
  rfl

/-- End-to-End Guarded Pass Soundness Theorem: for ANY `cfg` and ANY `hd` (even if
    aliasing handles are passed!), `runNbodyPass` is ALWAYS bit-exact equivalent to
    unoptimized execution on any well-formed N-body heap. -/
theorem optPass_nbody_sound (cfg : OptConfig) (ops : F64Ops) (kern : PairKernel)
    (hd : NbodyHandles) (n : Nat) (hp : SoaHeap) (hwf : NbodyHeapWf hp hd n) :
    runNbodyPass cfg ops kern hd n hp =
      evalOuterLoop (evalInnerZeroUnopt ops kern hd) (fun _ => List.range n) (List.range n) hp := by
  unfold runNbodyPass
  by_cases hcs : cfg.cryptosafe = true
  · simp [hcs]
  · simp only [hcs]
    by_cases hza : checkZeroAlias hd = true
    · simp only [hza, ↓reduceIte]
      exact nbody_pairwise_o_n2_zeroInit_sound (checkZeroAlias_sound hza) hwf
    · simp [hza]

/-! ============================================================================
    PART 7 — NEGATIVE COUNTEREXAMPLES & BOUNDARY NECESSITY THEOREMS
    ============================================================================ -/

/-- Simple exact-integer-bit `F64Ops` model for crisp kernel-checked counterexamples. -/
def bitAddOps : F64Ops :=
  { fzero := 0#64
    fadd  := fun a b => a + b }

/-- Helper: construct a 1-element live unique buffer holding `v`. -/
def mkBuf1 (v : F64Bits) (rc : Nat := 1) : BufObj :=
  { len := 1, rc := rc, freed := false, data := fun _ => v }

/-- Helper: construct a 2-element live unique buffer holding `(v0, v1)`. -/
def mkBuf2 (v0 v1 : F64Bits) (rc : Nat := 1) : BufObj :=
  { len := 2, rc := rc, freed := false, data := fun k => if k = 0 then v0 else v1 }

/-- Helper: construct a 0-length live unique buffer. -/
def mkBuf0 : BufObj :=
  { len := 0, rc := 1, freed := false, data := fun _ => 0#64 }

/-- NEGATIVE COUNTEREXAMPLE 1 — Aliasing `hax = hx` breaks outer-body `x[i]` load hoisting!
    When `ax` aliases `x` (both handle `0`) and the pairwise kernel returns `fx := xi + 1`,
    on `js = [0, 0]` starting from `x[0] = 0`:
    - Unoptimized: zero-init sets `x[0] = 0`; iter 1 loads `xi = 0`, writes `x[0] := 0 + (0 + 1) = 1`;
      iter 2 reloads `xi = 1`, writes `x[0] := 1 + (1 + 1) = 3`. Final `x[0] = 3`.
    - Hoisted: preheader loads `xi = 0` once; iter 1 adds `0 + 1 = 1`; iter 2 adds `0 + 1 = 1`;
      exit sinks `x[0] := 2`. Final `x[0] = 2 ≠ 3`! -/
theorem neg_coord_alias_accel_unsound :
    ∃ (hd : NbodyHandles) (kern : PairKernel) (hp : SoaHeap) (hpOpt hpUnopt : SoaHeap),
      evalInnerZeroOpt bitAddOps kern hd 0 [0, 0] hp = .ok () hpOpt ∧
      evalInnerZeroUnopt bitAddOps kern hd 0 [0, 0] hp = .ok () hpUnopt ∧
      readElem hpOpt hd.hax 0 ≠ readElem hpUnopt hd.hax 0 := by
  let hd : NbodyHandles :=
    { hx := 0, hy := 1, hz := 2, hm := 3, hax := 0, hay := 4, haz := 5 }
  let kern : PairKernel :=
    { evalPair := fun _ _ ci _ _ => { fx := ci.x + 1#64, fy := 0#64, fz := 0#64 } }
  let hp : SoaHeap := fun h => if h ≤ 5 then some (mkBuf1 0#64) else none
  have hopt : ∃ hpOpt, evalInnerZeroOpt bitAddOps kern hd 0 [0, 0] hp = .ok () hpOpt ∧
      readElem hpOpt hd.hax 0 = 2#64 := by
    refine ⟨_, rfl, ?_⟩
    decide
  have hunopt : ∃ hpUnopt, evalInnerZeroUnopt bitAddOps kern hd 0 [0, 0] hp = .ok () hpUnopt ∧
      readElem hpUnopt hd.hax 0 = 3#64 := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hopt with ⟨hpOpt, h1, hv1⟩
  rcases hunopt with ⟨hpUnopt, h2, hv2⟩
  refine ⟨hd, kern, hp, hpOpt, hpUnopt, h1, h2, ?_⟩
  rw [hv1, hv2]
  decide

/-- NEGATIVE COUNTEREXAMPLE 2 — Cross-aliasing `hax = hay` breaks multi-component accumulator sinking!
    When `ax` and `ay` share handle `4`, and `kern` returns `(fx := 1, fy := 2)` on `js = [0, 0]`:
    - Unoptimized: iter 1 adds `1` then `2` to cell `4` (resulting in `3`); iter 2 adds `1` then `2`
      to cell `4` (resulting in `6`). Final `ax[0] = 6`.
    - Sunk: maintains separate scalar registers `fx = 2` and `fy = 4`, then sinks `ax[0] := 2`
      followed by `ay[0] := 4`, overwriting cell `4` with `4 ≠ 6`! -/
theorem neg_accel_cross_alias_unsound :
    ∃ (hd : NbodyHandles) (kern : PairKernel) (hp : SoaHeap) (hpOpt hpUnopt : SoaHeap),
      evalInnerZeroOpt bitAddOps kern hd 0 [0, 0] hp = .ok () hpOpt ∧
      evalInnerZeroUnopt bitAddOps kern hd 0 [0, 0] hp = .ok () hpUnopt ∧
      readElem hpOpt hd.hax 0 ≠ readElem hpUnopt hd.hax 0 := by
  let hd : NbodyHandles :=
    { hx := 0, hy := 1, hz := 2, hm := 3, hax := 4, hay := 4, haz := 5 }
  let kern : PairKernel :=
    { evalPair := fun _ _ _ _ _ => { fx := 1#64, fy := 2#64, fz := 0#64 } }
  let hp : SoaHeap := fun h => if h ≤ 5 then some (mkBuf1 0#64) else none
  have hopt : ∃ hpOpt, evalInnerZeroOpt bitAddOps kern hd 0 [0, 0] hp = .ok () hpOpt ∧
      readElem hpOpt hd.hax 0 = 4#64 := by
    refine ⟨_, rfl, ?_⟩
    decide
  have hunopt : ∃ hpUnopt, evalInnerZeroUnopt bitAddOps kern hd 0 [0, 0] hp = .ok () hpUnopt ∧
      readElem hpUnopt hd.hax 0 = 6#64 := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hopt with ⟨hpOpt, h1, hv1⟩
  rcases hunopt with ⟨hpUnopt, h2, hv2⟩
  refine ⟨hd, kern, hp, hpOpt, hpUnopt, h1, h2, ?_⟩
  rw [hv1, hv2]
  decide

/-- NEGATIVE COUNTEREXAMPLE 3 — Unguarded 0-trip outer-body coordinate load hoisting traps `.oob`!
    When `js = []` and `x` has length `0` while `i = 0`:
    - Unoptimized accumulate-in-place inner loop executes 0 iterations and returns `.ok () hp`.
    - Optimized preheader load `evalLoadCoord hp hd 0` traps with `.oob`! -/
theorem neg_zero_trip_unguarded_hoist_oob_unsound :
    ∃ (hd : NbodyHandles) (kern : PairKernel) (hp : SoaHeap),
      ZeroAliasNbody hd ∧
      evalInnerLoopUnopt bitAddOps kern hd 0 [] hp = .ok () hp ∧
      evalInnerAccumOpt bitAddOps kern hd 0 [] hp = .oob := by
  let hd : NbodyHandles :=
    { hx := 0, hy := 1, hz := 2, hm := 3, hax := 4, hay := 5, haz := 6 }
  let kern : PairKernel :=
    { evalPair := fun _ _ _ _ _ => { fx := 0#64, fy := 0#64, fz := 0#64 } }
  let hp : SoaHeap := fun h =>
    if h = 0 then some mkBuf0
    else if h ≤ 6 then some (mkBuf1 0#64)
    else none
  refine ⟨hd, kern, hp, ?_, rfl, rfl⟩
  exact checkZeroAlias_sound (by decide)

/-- NEGATIVE COUNTEREXAMPLE 4 — Unguarded 0-trip accumulator store sinking traps `.oob`!
    When `js = []`, `x, y, z, m` have length `1`, but `ax` has length `0` and `i = 0`:
    - Unoptimized accumulate-in-place inner loop executes 0 iterations and returns `.ok () hp`.
    - Optimized pre-load/sink of `ax[0]` traps with `.oob`! -/
theorem neg_zero_trip_unguarded_sink_oob_unsound :
    ∃ (hd : NbodyHandles) (kern : PairKernel) (hp : SoaHeap),
      ZeroAliasNbody hd ∧
      evalInnerLoopUnopt bitAddOps kern hd 0 [] hp = .ok () hp ∧
      evalInnerAccumOpt bitAddOps kern hd 0 [] hp = .oob := by
  let hd : NbodyHandles :=
    { hx := 0, hy := 1, hz := 2, hm := 3, hax := 4, hay := 5, haz := 6 }
  let kern : PairKernel :=
    { evalPair := fun _ _ _ _ _ => { fx := 0#64, fy := 0#64, fz := 0#64 } }
  let hp : SoaHeap := fun h =>
    if h = 4 then some mkBuf0
    else if h ≤ 6 then some (mkBuf1 0#64)
    else none
  refine ⟨hd, kern, hp, ?_, rfl, rfl⟩
  exact checkZeroAlias_sound (by decide)

/-- Model of an impure inner loop that mutates `x[i]` during each inner iteration. -/
def evalInnerMutatingCoord (ops : F64Ops) (kern : PairKernel) (hd : NbodyHandles)
    (i : Nat) (js : List Nat) (hp : SoaHeap) : EvalRes Unit :=
  match js with
  | [] => .ok () hp
  | j :: rest =>
    match evalInnerStepUnopt ops kern hd i j hp with
    | .ok () hp1 =>
      match evalStoreUnique hp1 hd.hx i 10#64 with
      | .ok () hp2 => evalInnerMutatingCoord ops kern hd i rest hp2
      | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
    | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

/-- NEGATIVE COUNTEREXAMPLE 5 — Inner loop mutating `x[i]` breaks coordinate load hoisting!
    Even with pairwise distinct handles (`ZeroAliasNbody hd`), if the inner loop writes
    `x[0] := 10` after iteration 1, then iteration 2 in the mutating loop sees `xi = 10`,
    whereas hoisting `xi = 0` before the loop produces a different force! -/
theorem neg_inner_mutates_coord_unsound :
    ∃ (hd : NbodyHandles) (kern : PairKernel) (hp hpOpt hpMut : SoaHeap),
      ZeroAliasNbody hd ∧
      evalInnerZeroOpt bitAddOps kern hd 0 [0, 0] hp = .ok () hpOpt ∧
      (match evalStoreForce hp hd 0 (Force3.zero bitAddOps) with
       | .ok () hp0 => evalInnerMutatingCoord bitAddOps kern hd 0 [0, 0] hp0
       | _ => .oob) = .ok () hpMut ∧
      readElem hpOpt hd.hax 0 ≠ readElem hpMut hd.hax 0 := by
  let hd : NbodyHandles :=
    { hx := 0, hy := 1, hz := 2, hm := 3, hax := 4, hay := 5, haz := 6 }
  let kern : PairKernel :=
    { evalPair := fun _ _ ci _ _ => { fx := ci.x + 1#64, fy := 0#64, fz := 0#64 } }
  let hp : SoaHeap := fun h => if h ≤ 6 then some (mkBuf1 0#64) else none
  have hopt : ∃ hpOpt, evalInnerZeroOpt bitAddOps kern hd 0 [0, 0] hp = .ok () hpOpt ∧
      readElem hpOpt hd.hax 0 = 2#64 := by
    refine ⟨_, rfl, ?_⟩
    decide
  have hmut : ∃ hpMut,
      (match evalStoreForce hp hd 0 (Force3.zero bitAddOps) with
       | .ok () hp0 => evalInnerMutatingCoord bitAddOps kern hd 0 [0, 0] hp0
       | _ => .oob) = .ok () hpMut ∧
      readElem hpMut hd.hax 0 = 12#64 := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hopt with ⟨hpOpt, h1, hv1⟩
  rcases hmut with ⟨hpMut, h2, hv2⟩
  refine ⟨hd, kern, hp, hpOpt, hpMut, checkZeroAlias_sound (by decide), h1, h2, ?_⟩
  rw [hv1, hv2]
  decide

/-- Model of a non-invariant target store (e.g. Newton's 3rd-law symmetric update writing `ax[j]`). -/
def evalInnerSymStore (ops : F64Ops) (kern : PairKernel) (hd : NbodyHandles)
    (i : Nat) (js : List Nat) (hp : SoaHeap) : EvalRes Unit :=
  match js with
  | [] => .ok () hp
  | j :: rest =>
    match evalLoadCoord hp hd i with
    | .ok ci hp1 =>
      match evalLoadCoord hp1 hd j with
      | .ok cj hp2 =>
        match evalLoad hp2 hd.hm j with
        | .ok mj hp3 =>
          let df := kern.evalPair i j ci cj mj
          match evalLoadForce hp3 hd j with
          | .ok curFj hp4 =>
            match evalStoreForce hp4 hd j (Force3.add ops curFj df) with
            | .ok () hp5 => evalInnerSymStore ops kern hd i rest hp5
            | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
          | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
        | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
      | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite
    | .oob => .oob | .uaf => .uaf | .missingHandle => .missingHandle | .sharedWrite => .sharedWrite

/-- NEGATIVE COUNTEREXAMPLE 6 — Non-invariant target index (`ax[j]` instead of `ax[i]`) breaks sinking!
    When the inner loop updates `ax[j]` for `j ∈ [0, 1]`, body `1`'s force `ax[1]` is updated to `1`;
    sinking to a single scalar accumulator for `ax[0]` leaves `ax[1] = 0 ≠ 1`! -/
theorem neg_non_invariant_target_idx_unsound :
    ∃ (hd : NbodyHandles) (kern : PairKernel) (hp hpOpt hpSym : SoaHeap),
      ZeroAliasNbody hd ∧
      evalInnerAccumOpt bitAddOps kern hd 0 [0, 1] hp = .ok () hpOpt ∧
      evalInnerSymStore bitAddOps kern hd 0 [0, 1] hp = .ok () hpSym ∧
      readElem hpOpt hd.hax 1 ≠ readElem hpSym hd.hax 1 := by
  let hd : NbodyHandles :=
    { hx := 0, hy := 1, hz := 2, hm := 3, hax := 4, hay := 5, haz := 6 }
  let kern : PairKernel :=
    { evalPair := fun _ _ _ _ _ => { fx := 1#64, fy := 0#64, fz := 0#64 } }
  let hp : SoaHeap := fun h => if h ≤ 6 then some (mkBuf2 0#64 0#64) else none
  have hopt : ∃ hpOpt, evalInnerAccumOpt bitAddOps kern hd 0 [0, 1] hp = .ok () hpOpt ∧
      readElem hpOpt hd.hax 1 = 0#64 := by
    refine ⟨_, rfl, ?_⟩
    decide
  have hsym : ∃ hpSym, evalInnerSymStore bitAddOps kern hd 0 [0, 1] hp = .ok () hpSym ∧
      readElem hpSym hd.hax 1 = 1#64 := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hopt with ⟨hpOpt, h1, hv1⟩
  rcases hsym with ⟨hpSym, h2, hv2⟩
  refine ⟨hd, kern, hp, hpOpt, hpSym, checkZeroAlias_sound (by decide), h1, h2, ?_⟩
  rw [hv1, hv2]
  decide

/-- NEGATIVE COUNTEREXAMPLE 7 — Shared Perceus reference count (`rc = 2`) blocks unique in-place store! -/
theorem neg_shared_rc_store_traps :
    ∃ (hd : NbodyHandles) (kern : PairKernel) (hp : SoaHeap),
      ZeroAliasNbody hd ∧
      evalInnerZeroOpt bitAddOps kern hd 0 [0] hp = .sharedWrite := by
  let hd : NbodyHandles :=
    { hx := 0, hy := 1, hz := 2, hm := 3, hax := 4, hay := 5, haz := 6 }
  let kern : PairKernel :=
    { evalPair := fun _ _ _ _ _ => { fx := 1#64, fy := 0#64, fz := 0#64 } }
  let hp : SoaHeap := fun h =>
    if h = 4 then some (mkBuf1 0#64 2)
    else if h ≤ 6 then some (mkBuf1 0#64 1)
    else none
  exact ⟨hd, kern, hp, checkZeroAlias_sound (by decide), rfl⟩

/-- Saturating/rounding non-associative `F64Ops` witness: models IEEE-754 absorption
    where adding a small value to a large value rounds away, while adding two small
    values first survives rounding: `(100 ⊕ 1) ⊕ 1 = 100 ≠ 102 = 100 ⊕ (1 ⊕ 1)`. -/
def nonAssocFpOps : F64Ops :=
  { fzero := 0#64
    fadd := fun a b =>
      if a = 100#64 && b = 1#64 then 100#64
      else if a = 1#64 && b = 100#64 then 100#64
      else a + b }

/-- NEGATIVE COUNTEREXAMPLE 8 — Reassociating or reordering inner-loop `j` additions is
    NOT bit-exact for IEEE-754 `f64`, proving why our order-preserving left-to-right
    accumulator sinking is strictly necessary for bit-exactness. -/
theorem neg_fp_reassoc_not_bit_exact :
    ∃ (a b c : F64Bits),
      nonAssocFpOps.fadd (nonAssocFpOps.fadd a b) c ≠
      nonAssocFpOps.fadd a (nonAssocFpOps.fadd b c) := by
  refine ⟨100#64, 1#64, 1#64, ?_⟩
  decide

end NbodyOuterLicmSound
