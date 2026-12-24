/-
  Wave O10 — Formal Zero-Trust Lean 4.36.0 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ClosureEnvCaptureSound.lean

  Complete zero-trust, zero-import formal proofs (`Init` only; zero `sorry`,
  zero `admit`, zero custom `axiom`, zero `native_decide`, zero `partial def`)
  covering flat closure environment packing/unpacking, direct-call and
  tagged-switch devirtualization of known closure tags, and exact Perceus RC
  ownership transfer across captured environment words, together with explicit
  fail-closed negative-control counterexamples:

    Part 1 — Flat Closure Environment Packing & Unpacking Soundness
      - Positive:
          * `slot_offset_disjoint`
          * `pack_preserves_outside_frame`
          * `pack_unpack_slot_exact`
          * `unpack_pack_roundtrip`
          * `unpack_pack_exact_roundtrip`
      - Negative Controls:
          * `neg_unpack_wrong_count_loses_capture`
          * `neg_overlapping_pack_clobbers_capture`

    Part 2 — Direct-Call & Tagged-Switch Devirtualization of Known Closure Tags
      - Positive:
          * `devirt_direct_known_tag_sound`
          * `devirt_packed_closure_end_to_end`
          * `devirt_tagged_switch_sound`
          * `devirt_program_sound`
      - Negative Controls:
          * `neg_devirt_mismatched_tag_unsound`
          * `neg_devirt_missing_switch_tag_unsound`
          * `neg_devirt_wrong_arity_unsound`

    Part 3 — Exact Perceus RC Ownership Transfer Across Captured Environment Words
      - Positive:
          * `wellFormed_no_leaks`
          * `wellFormed_root_is_live`
          * `dup_capture_preserves_wellFormed`
          * `move_capture_zero_rc_traffic_preserves_wellFormed`
          * `alloc_closure_batch_preserves_wellFormed`
          * `unique_closure_unpack_move_preserves_wellFormed`
          * `shared_closure_drop_preserves_wellFormed`
          * `unique_closure_drop_worklist_conserves_rc`
          * `drain_drop_worklist_preserves_wellFormed`
      - Negative Controls:
          * `neg_move_capture_without_clearing_caller_violates_rc`
          * `neg_dup_capture_without_rc_inc_violates_rc`
          * `neg_unique_unpack_on_shared_closure_dangles`
          * `neg_drop_closure_without_dropping_captures_leaks`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ClosureEnvCaptureSound.lean
-/

namespace ZedVerify.ClosureEnvCaptureSound

/-! ============================================================================
    Part 1: Flat Closure Environment Packing & Unpacking Soundness
    ============================================================================ -/

/-- Runtime tagged-word discriminant matching Zed's 16-byte `[tag, payload]`
    `Word` representation (`zed/selfhost/codegen/closure_gen.zed`). -/
inductive WordTag where
  | unit
  | bool
  | i64
  | f64
  | atom
  | rcPtr
  deriving DecidableEq, Repr

/-- A 16-byte tagged runtime word stored in flat closure environment slots. -/
structure Word where
  tag : WordTag
  payload : Nat
  deriving DecidableEq, Repr

/-- Byte width of one boxed `Word` slot in `plan_pack_words_to_slot`. -/
def wordBytes : Nat := 16

/-- Byte offset of the `i`-th captured `Word` inside a flat environment slot
    starting at `baseByte`. -/
def slotByteOffset (baseByte i : Nat) : Nat :=
  baseByte + i * wordBytes

/-- **Theorem 1a (Positive Soundness — Disjoint 16-Byte Capture Slot Intervals)**:
    For any base byte address `baseByte` and distinct capture indices `i ≠ j`,
    the 16-byte intervals `[slotByteOffset baseByte i, slotByteOffset baseByte i + 16)`
    and `[slotByteOffset baseByte j, slotByteOffset baseByte j + 16)` are
    strictly disjoint. -/
theorem slot_offset_disjoint (baseByte i j : Nat) (hNe : i ≠ j) :
    slotByteOffset baseByte i + wordBytes ≤ slotByteOffset baseByte j ∨
    slotByteOffset baseByte j + wordBytes ≤ slotByteOffset baseByte i := by
  unfold slotByteOffset wordBytes
  omega

/--
info: 'ZedVerify.ClosureEnvCaptureSound.slot_offset_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.slot_offset_disjoint

/-- Word-indexed flat memory buffer storing packed environment words. -/
abbrev FlatBuf := Nat → Option Word

/-- Write a single `Word` at word index `addr` in `buf`. -/
def bufWrite (buf : FlatBuf) (addr : Nat) (w : Word) : FlatBuf :=
  fun a => if a = addr then some w else buf a

/-- Pack a list of captured environment `Word`s sequentially into `buf`
    starting at word index `base`. -/
def packCaptures (buf : FlatBuf) (base : Nat) : List Word → FlatBuf
  | [] => buf
  | w :: ws => packCaptures (bufWrite buf base w) (base + 1) ws

/-- Unpack `n` captured environment `Word`s sequentially from `buf`
    starting at word index `base`. -/
def unpackCaptures (buf : FlatBuf) (base : Nat) : Nat → List (Option Word)
  | 0 => []
  | n + 1 => buf base :: unpackCaptures buf (base + 1) n

/-- Unpack `n` captured environment `Word`s, returning `some ws` iff every
    slot in `[base, base + n)` is initialized. -/
def unpackCapturesExact (buf : FlatBuf) (base : Nat) : Nat → Option (List Word)
  | 0 => some []
  | n + 1 =>
      match buf base, unpackCapturesExact buf (base + 1) n with
      | some w, some ws => some (w :: ws)
      | _, _ => none

/-- **Theorem 1b (Positive Soundness — Frame Preservation Outside Packed Range)**:
    Packing `caps` at `[base, base + caps.length)` leaves every word address
    outside `[base, base + caps.length)` bit-for-bit unchanged. -/
theorem pack_preserves_outside_frame (buf : FlatBuf) (base : Nat) (caps : List Word)
    (a : Nat) (hOut : a < base ∨ base + caps.length ≤ a) :
    packCaptures buf base caps a = buf a := by
  induction caps generalizing buf base with
  | nil => rfl
  | cons w ws ih =>
      simp only [packCaptures, List.length_cons] at hOut ⊢
      have hOut' : a < base + 1 ∨ (base + 1) + ws.length ≤ a := by omega
      rw [ih (bufWrite buf base w) (base + 1) hOut']
      unfold bufWrite
      have hNe : a ≠ base := by omega
      simp [hNe]

/--
info: 'ZedVerify.ClosureEnvCaptureSound.pack_preserves_outside_frame' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.pack_preserves_outside_frame

/-- **Theorem 1c (Positive Soundness — Exact Per-Slot Unpack After Pack)**:
    For every capture index `i < caps.length`, reading word `base + i` from
    `packCaptures buf base caps` recovers `some caps[i]`. -/
theorem pack_unpack_slot_exact (buf : FlatBuf) (base : Nat) (caps : List Word)
    (i : Nat) (hi : i < caps.length) :
    packCaptures buf base caps (base + i) = some caps[i] := by
  induction caps generalizing buf base i with
  | nil =>
      cases hi
  | cons w ws ih =>
      cases i with
      | zero =>
          simp only [packCaptures, Nat.add_zero, List.getElem_cons_zero]
          have hOut : base < base + 1 ∨ (base + 1) + ws.length ≤ base := Or.inl (by omega)
          rw [pack_preserves_outside_frame (bufWrite buf base w) (base + 1) ws base hOut]
          simp [bufWrite]
      | succ k =>
          simp only [packCaptures, List.getElem_cons_succ]
          have hk : k < ws.length := by
            simp only [List.length_cons] at hi
            omega
          have hAddr : base + (k + 1) = (base + 1) + k := by omega
          rw [hAddr]
          exact ih (bufWrite buf base w) (base + 1) k hk

/--
info: 'ZedVerify.ClosureEnvCaptureSound.pack_unpack_slot_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.pack_unpack_slot_exact

/-- **Theorem 1d (Positive Soundness — Full Capture List Roundtrip)**:
    Unpacking `caps.length` words after packing `caps` at `base` recovers
    `caps.map some` identically for any initial buffer `buf`, base `base`,
    and capture list `caps`. -/
theorem unpack_pack_roundtrip (buf : FlatBuf) (base : Nat) (caps : List Word) :
    unpackCaptures (packCaptures buf base caps) base caps.length = caps.map some := by
  induction caps generalizing buf base with
  | nil => rfl
  | cons w ws ih =>
      simp only [packCaptures, List.length_cons, unpackCaptures, List.map_cons]
      have hHead : packCaptures (bufWrite buf base w) (base + 1) ws base = some w := by
        have hOut : base < base + 1 ∨ (base + 1) + ws.length ≤ base := Or.inl (by omega)
        rw [pack_preserves_outside_frame (bufWrite buf base w) (base + 1) ws base hOut]
        simp [bufWrite]
      rw [hHead, ih (bufWrite buf base w) (base + 1)]

/--
info: 'ZedVerify.ClosureEnvCaptureSound.unpack_pack_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.unpack_pack_roundtrip

/-- **Theorem 1e (Positive Soundness — Exact Unwrapped List Roundtrip)**:
    `unpackCapturesExact` after `packCaptures` succeeds with `some caps`. -/
theorem unpack_pack_exact_roundtrip (buf : FlatBuf) (base : Nat) (caps : List Word) :
    unpackCapturesExact (packCaptures buf base caps) base caps.length = some caps := by
  induction caps generalizing buf base with
  | nil => rfl
  | cons w ws ih =>
      simp only [packCaptures, List.length_cons, unpackCapturesExact]
      have hHead : packCaptures (bufWrite buf base w) (base + 1) ws base = some w := by
        have hOut : base < base + 1 ∨ (base + 1) + ws.length ≤ base := Or.inl (by omega)
        rw [pack_preserves_outside_frame (bufWrite buf base w) (base + 1) ws base hOut]
        simp [bufWrite]
      rw [hHead, ih (bufWrite buf base w) (base + 1)]

/--
info: 'ZedVerify.ClosureEnvCaptureSound.unpack_pack_exact_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.unpack_pack_exact_roundtrip

/-- **Negative Control 1a (`neg_unpack_wrong_count_loses_capture`)**:
    Unpacking with a truncated capture count `1 < 2` silently drops the second
    captured environment word (`some [w0] ≠ some [w0, w1]`), proving exact
    capture-count agreement is required. -/
theorem neg_unpack_wrong_count_loses_capture :
    let w0 : Word := ⟨.i64, 42⟩
    let w1 : Word := ⟨.rcPtr, 7⟩
    let buf := packCaptures (fun _ => none) 10 [w0, w1]
    unpackCapturesExact buf 10 1 = some [w0] ∧
    unpackCapturesExact buf 10 1 ≠ some [w0, w1] := by
  decide

/--
info: 'ZedVerify.ClosureEnvCaptureSound.neg_unpack_wrong_count_loses_capture' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.neg_unpack_wrong_count_loses_capture

/-- **Negative Control 1b (`neg_overlapping_pack_clobbers_capture`)**:
    Packing a second closure's captures into an overlapping base address
    (`base₂ = 11 < 10 + 2`) clobbers the first closure's second capture word,
    proving disjoint buffer allocation is required. -/
theorem neg_overlapping_pack_clobbers_capture :
    let w0 : Word := ⟨.i64, 100⟩
    let w1 : Word := ⟨.i64, 200⟩
    let wBad : Word := ⟨.i64, 999⟩
    let buf1 := packCaptures (fun _ => none) 10 [w0, w1]
    let buf2 := packCaptures buf1 11 [wBad]
    unpackCapturesExact buf2 10 2 = some [w0, wBad] ∧
    unpackCapturesExact buf2 10 2 ≠ some [w0, w1] := by
  decide

/--
info: 'ZedVerify.ClosureEnvCaptureSound.neg_overlapping_pack_clobbers_capture' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.neg_overlapping_pack_clobbers_capture


/-! ============================================================================
    Part 2: Direct-Call & Tagged-Switch Devirtualization of Known Closure Tags
    ============================================================================ -/

/-- Unique static lambda/closure code tag (`NodeId` / trampoline symbol ID). -/
abbrev ClosureTag := Nat

/-- Outcome of evaluating a closure or direct function call. -/
inductive CallOutcome where
  | ok (val : Word)
  | arityMismatch
  | missingTag
  | invalidEnv
  deriving DecidableEq, Repr

/-- Compiled lambda body entry in the module's closure dispatch table:
    records declared parameter arity, capture count, and deterministic body
    semantics `(captures, args) → Word`. -/
structure ClosureEntry where
  arity : Nat
  capCount : Nat
  body : List Word → List Word → Word

/-- Module code table mapping `ClosureTag` to compiled `ClosureEntry`. -/
abbrev CodeTable := ClosureTag → Option ClosureEntry

/-- Flat heap-allocated closure descriptor referencing a packed slice
    `[envBase, envBase + capCount)` inside `FlatBuf`. -/
structure FlatClosureObj where
  tag : ClosureTag
  envBase : Nat
  capCount : Nat
  deriving DecidableEq, Repr

/-- Direct call to a statically known closure tag `t` with already-unboxed
    captured words `caps` and call arguments `args`, preserving the trampoline's
    exact arity guard. -/
def evalDirect (tbl : CodeTable) (t : ClosureTag) (caps args : List Word) : CallOutcome :=
  match tbl t with
  | none => .missingTag
  | some entry =>
      if args.length = entry.arity then
        .ok (entry.body caps args)
      else
        .arityMismatch

/-- Indirect dispatch through a flat closure object `clo` stored in `buf`:
    looks up `clo.tag`, unpacks `clo.capCount` words from `buf`, checks arity,
    and invokes the entry body. -/
def evalIndirect (tbl : CodeTable) (buf : FlatBuf) (clo : FlatClosureObj)
    (args : List Word) : CallOutcome :=
  match unpackCapturesExact buf clo.envBase clo.capCount with
  | none => .invalidEnv
  | some caps => evalDirect tbl clo.tag caps args

/-- **Theorem 2a (Positive Soundness — Direct-Call Devirtualization of Known Tag)**:
    Whenever a flat closure object `clo` has unpacked environment `caps` in `buf`,
    indirect dispatch through `clo` is identically equal to direct-call
    devirtualization `evalDirect tbl clo.tag caps args` (including `arityMismatch`
    and `missingTag` outcomes). -/
theorem devirt_direct_known_tag_sound
    (tbl : CodeTable) (buf : FlatBuf) (clo : FlatClosureObj)
    (caps args : List Word)
    (hUnpack : unpackCapturesExact buf clo.envBase clo.capCount = some caps) :
    evalIndirect tbl buf clo args = evalDirect tbl clo.tag caps args := by
  unfold evalIndirect
  rw [hUnpack]

/--
info: 'ZedVerify.ClosureEnvCaptureSound.devirt_direct_known_tag_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.devirt_direct_known_tag_sound

/-- **Theorem 2b (Positive Soundness — End-to-End Pack + Indirect == Direct Unboxed)**:
    Allocating a flat closure by packing `caps` at `base` and invoking it
    indirectly produces the exact same `CallOutcome` as eliminating the closure
    allocation and calling `evalDirect tbl t caps args` directly. -/
theorem devirt_packed_closure_end_to_end
    (tbl : CodeTable) (buf : FlatBuf) (base : Nat)
    (t : ClosureTag) (caps args : List Word) :
    let buf' := packCaptures buf base caps
    let clo : FlatClosureObj := ⟨t, base, caps.length⟩
    evalIndirect tbl buf' clo args = evalDirect tbl t caps args := by
  dsimp only
  apply devirt_direct_known_tag_sound
  exact unpack_pack_exact_roundtrip buf base caps

/--
info: 'ZedVerify.ClosureEnvCaptureSound.devirt_packed_closure_end_to_end' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.devirt_packed_closure_end_to_end

/-- Bounded tagged-switch (`Gamma`) dispatch mirroring `closure_defunc` (§6.1):
    checks the runtime tag `clo.tag` against a finite certified candidate list
    `tags` and dispatches directly on the matching tag. -/
def evalTaggedSwitch (tbl : CodeTable) (buf : FlatBuf) (tags : List ClosureTag)
    (clo : FlatClosureObj) (args : List Word) : CallOutcome :=
  match tags with
  | [] => .missingTag
  | t :: rest =>
      if clo.tag = t then
        match unpackCapturesExact buf clo.envBase clo.capCount with
        | none => .invalidEnv
        | some caps => evalDirect tbl t caps args
      else
        evalTaggedSwitch tbl buf rest clo args

/-- **Theorem 2c (Positive Soundness — Tagged-Switch Defunctionalization)**:
    Whenever the runtime closure's tag `clo.tag` is guaranteed to belong to the
    certified tag set `tags` (`clo.tag ∈ tags`), bounded tagged-switch dispatch
    is identically equal to indirect closure dispatch. -/
theorem devirt_tagged_switch_sound
    (tbl : CodeTable) (buf : FlatBuf) (tags : List ClosureTag)
    (clo : FlatClosureObj) (args : List Word)
    (hMem : clo.tag ∈ tags) :
    evalTaggedSwitch tbl buf tags clo args = evalIndirect tbl buf clo args := by
  induction tags with
  | nil =>
      cases hMem
  | cons t rest ih =>
      simp only [evalTaggedSwitch]
      by_cases hEq : clo.tag = t
      · simp only [hEq, ↓reduceIte, evalIndirect]
      · simp only [hEq, ↓reduceIte]
        have hInRest : clo.tag ∈ rest := by
          cases hMem with
          | head => exact absurd rfl hEq
          | tail _ h => exact h
        exact ih hInRest

/--
info: 'ZedVerify.ClosureEnvCaptureSound.devirt_tagged_switch_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.devirt_tagged_switch_sound

/-- Static closure-tag analysis lattice element for a closure register `r`. -/
inductive StaticTagInfo where
  | exact (t : ClosureTag) (caps : List Word)
  | tagSet (tags : List ClosureTag)
  | unknown
  deriving DecidableEq, Repr

/-- Soundness predicate tying static tag analysis `info` to runtime closure
    register file `cregs` and packed buffer `buf`. -/
def StaticTagSound (buf : FlatBuf) (cregs : Nat → FlatClosureObj)
    (info : Nat → StaticTagInfo) : Prop :=
  ∀ r,
    match info r with
    | .exact t caps =>
        (cregs r).tag = t ∧
        unpackCapturesExact buf (cregs r).envBase (cregs r).capCount = some caps
    | .tagSet tags =>
        (cregs r).tag ∈ tags
    | .unknown => True

/-- Call-site IR instruction before and after `closure_defunc`. -/
inductive ClosureCallInst where
  | indirect (reg : Nat) (args : List Word)
  | direct (t : ClosureTag) (caps args : List Word)
  | taggedSwitch (reg : Nat) (tags : List ClosureTag) (args : List Word)
  deriving DecidableEq, Repr

/-- Single-instruction devirtualization rewrite driven by `info`. -/
def devirtInst (info : Nat → StaticTagInfo) : ClosureCallInst → ClosureCallInst
  | .indirect r args =>
      match info r with
      | .exact t caps => .direct t caps args
      | .tagSet tags => .taggedSwitch r tags args
      | .unknown => .indirect r args
  | .direct t caps args => .direct t caps args
  | .taggedSwitch r tags args => .taggedSwitch r tags args

/-- Evaluate one `ClosureCallInst`. -/
def evalInst (tbl : CodeTable) (buf : FlatBuf) (cregs : Nat → FlatClosureObj) :
    ClosureCallInst → CallOutcome
  | .indirect r args => evalIndirect tbl buf (cregs r) args
  | .direct t caps args => evalDirect tbl t caps args
  | .taggedSwitch r tags args => evalTaggedSwitch tbl buf tags (cregs r) args

/-- **Theorem 2d (Positive Soundness — Program-Level Devirtualization Pass)**:
    Under any sound static tag analysis `StaticTagSound buf cregs info`,
    devirtualizing every call site in `prog` preserves the exact outcome trace. -/
theorem devirt_program_sound
    (tbl : CodeTable) (buf : FlatBuf) (cregs : Nat → FlatClosureObj)
    (info : Nat → StaticTagInfo)
    (hSound : StaticTagSound buf cregs info)
    (prog : List ClosureCallInst) :
    (prog.map (devirtInst info)).map (evalInst tbl buf cregs) =
    prog.map (evalInst tbl buf cregs) := by
  induction prog with
  | nil => rfl
  | cons inst rest ih =>
      simp only [List.map_cons]
      have hHead :
          evalInst tbl buf cregs (devirtInst info inst) =
          evalInst tbl buf cregs inst := by
        cases inst with
        | direct t caps args => rfl
        | taggedSwitch r tags args => rfl
        | indirect r args =>
            have hR := hSound r
            simp only [devirtInst]
            cases hInfo : info r with
            | unknown => rfl
            | exact t caps =>
                rw [hInfo] at hR
                rcases hR with ⟨hTag, hUnpack⟩
                simp only [evalInst, evalIndirect, hUnpack, hTag]
            | tagSet tags =>
                rw [hInfo] at hR
                simp only [evalInst]
                exact devirt_tagged_switch_sound tbl buf tags (cregs r) args hR
      rw [hHead, ih]

/--
info: 'ZedVerify.ClosureEnvCaptureSound.devirt_program_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.devirt_program_sound

/-- **Negative Control 2a (`neg_devirt_mismatched_tag_unsound`)**:
    Devirtualizing a closure with runtime tag `2` directly to tag `1` produces
    `some (i64 11)` instead of `some (i64 20)`. -/
theorem neg_devirt_mismatched_tag_unsound :
    let tbl : CodeTable := fun t =>
      if t == 1 then some ⟨1, 0, fun _ args =>
        match args with | [w] => ⟨.i64, w.payload + 1⟩ | _ => ⟨.unit, 0⟩⟩
      else if t == 2 then some ⟨1, 0, fun _ args =>
        match args with | [w] => ⟨.i64, w.payload * 2⟩ | _ => ⟨.unit, 0⟩⟩
      else none
    let clo : FlatClosureObj := ⟨2, 0, 0⟩
    let arg : Word := ⟨.i64, 10⟩
    let orig := evalIndirect tbl (fun _ => none) clo [arg]
    let bad := evalDirect tbl 1 [] [arg]
    orig = .ok ⟨.i64, 20⟩ ∧ bad = .ok ⟨.i64, 11⟩ ∧ orig ≠ bad := by
  decide

/--
info: 'ZedVerify.ClosureEnvCaptureSound.neg_devirt_mismatched_tag_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.neg_devirt_mismatched_tag_unsound

/-- **Negative Control 2b (`neg_devirt_missing_switch_tag_unsound`)**:
    A tagged-switch devirtualization over candidate tags `[1, 3]` fails with
    `missingTag` when the runtime closure has tag `2 ∉ [1, 3]`. -/
theorem neg_devirt_missing_switch_tag_unsound :
    let tbl : CodeTable := fun t =>
      if t == 2 then some ⟨1, 0, fun _ args =>
        match args with | [w] => ⟨.i64, w.payload + 5⟩ | _ => ⟨.unit, 0⟩⟩
      else none
    let clo : FlatClosureObj := ⟨2, 0, 0⟩
    let arg : Word := ⟨.i64, 10⟩
    let orig := evalIndirect tbl (fun _ => none) clo [arg]
    let bad := evalTaggedSwitch tbl (fun _ => none) [1, 3] clo [arg]
    orig = .ok ⟨.i64, 15⟩ ∧ bad = .missingTag ∧ orig ≠ bad := by
  decide

/--
info: 'ZedVerify.ClosureEnvCaptureSound.neg_devirt_missing_switch_tag_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.neg_devirt_missing_switch_tag_unsound

/-- **Negative Control 2c (`neg_devirt_wrong_arity_unsound`)**:
    Invoking a 2-argument closure with 1 argument must trap with `arityMismatch`;
    an unguarded direct call that skips the arity check diverges from trampoline
    semantics. -/
theorem neg_devirt_wrong_arity_unsound :
    let entry : ClosureEntry := ⟨2, 0, fun _ _ => ⟨.i64, 7⟩⟩
    let tbl : CodeTable := fun t => if t == 1 then some entry else none
    let clo : FlatClosureObj := ⟨1, 0, 0⟩
    let guarded := evalIndirect tbl (fun _ => none) clo [⟨.i64, 1⟩]
    let unguarded := CallOutcome.ok (entry.body [] [⟨.i64, 1⟩])
    guarded = .arityMismatch ∧ unguarded = .ok ⟨.i64, 7⟩ ∧ guarded ≠ unguarded := by
  decide

/--
info: 'ZedVerify.ClosureEnvCaptureSound.neg_devirt_wrong_arity_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.neg_devirt_wrong_arity_unsound


/-! ============================================================================
    Part 3: Exact Perceus RC Ownership Transfer Across Captured Environment Words
    ============================================================================ -/

/-- Heap object tag distinguishing closure objects (`obj_tag_closure = 7`) from
    general RC-managed data objects. -/
inductive ObjTag where
  | data
  | closure (fnTag : ClosureTag)
  deriving DecidableEq, Repr

/-- A heap-allocated Perceus RC cell. For a closure cell, `children` is the
    exact list of RC-tracked heap pointers among its captured environment words
    (scalars are unboxed and hold no RC ownership). -/
structure RcCell where
  rc : Nat
  tag : ObjTag
  children : List Nat
  deriving DecidableEq, Repr

/-- Total map from heap address to optional live `RcCell`. -/
abbrev RcHeap := Nat → Option RcCell

/-- Finite root environment (caller/callee SSA variable slots holding optional
    owned heap pointers). -/
abbrev RootEnv := List (Option Nat)

/-- Pointwise heap update at address `p`. -/
def heapSet (h : RcHeap) (p : Nat) (v : Option RcCell) : RcHeap :=
  fun q => if q = p then v else h q

/-- Read root slot `x` from `roots`. -/
def rootGet : RootEnv → Nat → Option Nat
  | [], _ => none
  | v :: _, 0 => v
  | _ :: xs, n + 1 => rootGet xs n

/-- Update root slot `x` in `roots`. -/
def rootSet : RootEnv → Nat → Option Nat → RootEnv
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: rootSet xs n v

/-- Indicator `1` if `o = some p`, else `0`. -/
def optRef (o : Option Nat) (p : Nat) : Nat :=
  if o = some p then 1 else 0

/-- Total root references to heap address `p` in `roots`. -/
def rootRefs : RootEnv → Nat → Nat
  | [], _ => 0
  | o :: xs, p => optRef o p + rootRefs xs p

/-- Number of occurrences of pointer `p` in a pointer list `xs`. -/
def countPtr : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, p => (if x = p then 1 else 0) + countPtr xs p

/-- References to `p` held by heap cell `q`. -/
def cellRefs (h : RcHeap) (q p : Nat) : Nat :=
  match h q with
  | none => 0
  | some c => countPtr c.children p

/-- Total heap references to `p` from all cells `q < limit`. -/
def heapRefs (h : RcHeap) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, p => heapRefs h n p + cellRefs h n p

/-- Live reference count of cell `p`, or `0` if unallocated/freed. -/
def cellRc (h : RcHeap) (p : Nat) : Nat :=
  match h p with
  | none => 0
  | some c => c.rc

/-- Sum of reference counts across all cells `q < limit`. -/
def rcSum (h : RcHeap) : Nat → Nat
  | 0 => 0
  | n + 1 => rcSum h n + cellRc h n

/-- Exact Perceus RC well-formedness invariant for heap `h`, roots `roots`,
    and allocation frontier `nextId` (plus optional pending drop worklist `wl`):
      1. Bounded frontier: all live cells have address `< nextId`.
      2. Positive RC: every live cell has `rc > 0`.
      3. Acyclic DAG: every child pointer `q` of cell `p` satisfies `q < p`.
      4. Exact RC conservation: for every `p`, `cellRc h p` equals the exact
         sum of root references, heap references, and pending worklist drops. -/
structure WellFormedWL (h : RcHeap) (roots : RootEnv) (wl : List Nat) (nextId : Nat) : Prop where
  bounded : ∀ p, nextId ≤ p → h p = none
  posRc : ∀ p c, h p = some c → 0 < c.rc
  dag : ∀ p c q, h p = some c → q ∈ c.children → q < p
  rcExact : ∀ p, cellRc h p = rootRefs roots p + heapRefs h nextId p + countPtr wl p

/-- Standard quiescent Perceus well-formedness (empty drop worklist). -/
abbrev WellFormed (h : RcHeap) (roots : RootEnv) (nextId : Nat) : Prop :=
  WellFormedWL h roots [] nextId

/-! ### Helper Lemmas on `rootRefs`, `countPtr`, `heapRefs`, `heapSet` -/

private theorem rootRefs_append (xs ys : RootEnv) (p : Nat) :
    rootRefs (xs ++ ys) p = rootRefs xs p + rootRefs ys p := by
  induction xs with
  | nil => simp [rootRefs]
  | cons x rest ih =>
      simp only [List.cons_append, rootRefs, ih]
      omega

private theorem countPtr_append (xs ys : List Nat) (p : Nat) :
    countPtr (xs ++ ys) p = countPtr xs p + countPtr ys p := by
  induction xs with
  | nil => simp [countPtr]
  | cons x rest ih =>
      simp only [List.cons_append, countPtr, ih]
      omega

private theorem rootRefs_map_some (xs : List Nat) (p : Nat) :
    rootRefs (xs.map some) p = countPtr xs p := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, rootRefs, countPtr, optRef, Option.some.injEq, ih]

private theorem rootRefs_rootSet_clear (roots : RootEnv) (idx p target : Nat)
    (hGet : rootGet roots idx = some target) :
    rootRefs (rootSet roots idx none) p + (if target = p then 1 else 0) =
    rootRefs roots p := by
  induction roots generalizing idx with
  | nil =>
      simp [rootGet] at hGet
  | cons o rest ih =>
      cases idx with
      | zero =>
          simp only [rootGet] at hGet
          subst hGet
          simp only [rootSet, rootRefs, optRef, reduceCtorEq, ↓reduceIte, Nat.zero_add,
                     Option.some.injEq]
          omega
      | succ k =>
          simp only [rootGet] at hGet
          simp only [rootSet, rootRefs]
          have hSub := ih k hGet
          omega

private theorem rootGet_implies_rootRefs_pos (roots : RootEnv) (idx p : Nat)
    (hGet : rootGet roots idx = some p) :
    0 < rootRefs roots p := by
  induction roots generalizing idx with
  | nil => simp [rootGet] at hGet
  | cons o rest ih =>
      cases idx with
      | zero =>
          simp only [rootGet] at hGet
          subst hGet
          simp [rootRefs, optRef]
          omega
      | succ k =>
          simp only [rootGet] at hGet
          have hSub := ih k hGet
          simp only [rootRefs]
          omega

private theorem countPtr_pos_of_mem (xs : List Nat) (p : Nat) (hMem : p ∈ xs) :
    0 < countPtr xs p := by
  induction xs with
  | nil => cases hMem
  | cons x rest ih =>
      simp only [countPtr]
      cases hMem with
      | head => simp; omega
      | tail _ h =>
          have hSub := ih h
          omega

private theorem countPtr_eq_zero_of_not_mem (xs : List Nat) (p : Nat) (hNotMem : p ∉ xs) :
    countPtr xs p = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [countPtr]
      have hNe : x ≠ p := fun h => hNotMem (h ▸ List.Mem.head rest)
      have hRest : p ∉ rest := fun h => hNotMem (List.Mem.tail x h)
      simp [hNe, ih hRest]

private theorem heapRefs_eq_of_eq_below (h1 h2 : RcHeap) (limit p : Nat)
    (hEq : ∀ q, q < limit → h1 q = h2 q) :
    heapRefs h1 limit p = heapRefs h2 limit p := by
  induction limit with
  | zero => rfl
  | succ n ih =>
      simp only [heapRefs]
      have hRec := ih (fun q hq => hEq q (by omega))
      have hCell : cellRefs h1 n p = cellRefs h2 n p := by
        unfold cellRefs
        rw [hEq n (by omega)]
      rw [hRec, hCell]

private theorem heapRefs_heapSet_same_children (h : RcHeap) (limit addr p : Nat)
    (c1 c2 : RcCell)
    (hAt : h addr = some c1) (hCh : c1.children = c2.children) :
    heapRefs (heapSet h addr (some c2)) limit p = heapRefs h limit p := by
  induction limit with
  | zero => rfl
  | succ n ih =>
      simp only [heapRefs, ih]
      have hCell : cellRefs (heapSet h addr (some c2)) n p = cellRefs h n p := by
        unfold cellRefs heapSet
        by_cases hEq : n = addr
        · subst hEq
          simp [hAt, hCh]
        · simp [hEq]
      rw [hCell]

private theorem heapRefs_heapSet_clear (h : RcHeap) (limit addr p : Nat) (c : RcCell)
    (hLt : addr < limit) (hAt : h addr = some c) :
    heapRefs (heapSet h addr none) limit p + countPtr c.children p = heapRefs h limit p := by
  induction limit with
  | zero => omega
  | succ n ih =>
      simp only [heapRefs]
      by_cases hEq : n = addr
      · subst hEq
        have hBelow : heapRefs (heapSet h n none) n p = heapRefs h n p := by
          apply heapRefs_eq_of_eq_below
          intro q hq
          unfold heapSet
          have hNe : q ≠ n := by omega
          simp [hNe]
        have hNew : cellRefs (heapSet h n none) n p = 0 := by
          simp [cellRefs, heapSet]
        have hOld : cellRefs h n p = countPtr c.children p := by
          simp [cellRefs, hAt]
        rw [hBelow, hNew, hOld]
        omega
      · have hLt' : addr < n := by omega
        have hRec := ih hLt'
        have hCell : cellRefs (heapSet h addr none) n p = cellRefs h n p := by
          unfold cellRefs heapSet
          simp [hEq]
        rw [hCell]
        omega

private theorem heapRefs_ge_zero_when_dag (h : RcHeap) (limit p : Nat)
    (hDag : ∀ q c r, h q = some c → r ∈ c.children → r < q)
    (hGe : limit ≤ p) :
    heapRefs h limit p = 0 := by
  induction limit with
  | zero => rfl
  | succ n ih =>
      simp only [heapRefs]
      have hRec := ih (by omega)
      have hZero : cellRefs h n p = 0 := by
        unfold cellRefs
        cases hN : h n with
        | none => rfl
        | some c =>
            have hNotMem : p ∉ c.children := by
              intro hMem
              have hLt := hDag n c p hN hMem
              omega
            exact countPtr_eq_zero_of_not_mem c.children p hNotMem
      rw [hRec, hZero]

private theorem cellRc_pos_iff_live (h : RcHeap) (roots : RootEnv) (wl : List Nat) (nextId p : Nat)
    (hWF : WellFormedWL h roots wl nextId) :
    0 < cellRc h p ↔ ∃ c, h p = some c := by
  constructor
  · intro hPos
    cases hP : h p with
    | none =>
        simp [cellRc, hP] at hPos
    | some c =>
        exact ⟨c, rfl⟩
  · rintro ⟨c, hP⟩
    simp only [cellRc, hP]
    exact hWF.posRc p c hP

/-- **Theorem 3a (Positive Soundness — Zero Leaks When All Roots Are Cleared)**:
    Under `WellFormed h roots nextId`, if every root slot is `none` (no live
    program references remain), then every heap cell is freed (`h p = none` for
    all `p`). Proven by strong downward induction from `nextId` using DAG
    acyclicity. -/
theorem wellFormed_no_leaks (h : RcHeap) (roots : RootEnv) (nextId : Nat)
    (hWF : WellFormed h roots nextId)
    (hNoRoots : ∀ p, rootRefs roots p = 0) :
    ∀ p, h p = none := by
  suffices hDown : ∀ k p, nextId - k ≤ p → h p = none by
    intro p
    exact hDown nextId p (by omega)
  intro k
  induction k with
  | zero =>
      intro p hp
      exact hWF.bounded p (by omega)
  | succ k ih =>
      intro p hp
      by_cases hGe : nextId - k ≤ p
      · exact ih p hGe
      · have hP : p = nextId - (k + 1) := by omega
        have hHeapZero : heapRefs h nextId p = 0 := by
          have hEveryCell : ∀ q, q < nextId → cellRefs h q p = 0 := by
            intro q _
            unfold cellRefs
            cases hQ : h q with
            | none => rfl
            | some c =>
                by_cases hQGt : p < q
                · have hQNone : h q = none := ih q (by omega)
                  rw [hQNone] at hQ
                  cases hQ
                · have hNotMem : p ∉ c.children := by
                    intro hMem
                    have hLt := hWF.dag q c p hQ hMem
                    omega
                  exact countPtr_eq_zero_of_not_mem c.children p hNotMem
          have hSumZero : ∀ lim, lim ≤ nextId → heapRefs h lim p = 0 := by
            intro lim hLim
            induction lim with
            | zero => rfl
            | succ m ihm =>
                simp only [heapRefs, ihm (by omega), hEveryCell m (by omega)]
          exact hSumZero nextId (Nat.le_refl nextId)
        have hRcZero : cellRc h p = 0 := by
          have hEx := hWF.rcExact p
          simp only [hNoRoots p, hHeapZero, countPtr, Nat.add_zero] at hEx
          exact hEx
        cases hAt : h p with
        | none => rfl
        | some c =>
            have hPos := hWF.posRc p c hAt
            simp [cellRc, hAt] at hRcZero
            omega

/--
info: 'ZedVerify.ClosureEnvCaptureSound.wellFormed_no_leaks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.wellFormed_no_leaks

/-- **Theorem 3b (Positive Soundness — Zero Use-After-Free on Live Roots)**:
    Every pointer stored in a root slot of a well-formed Perceus state points
    to a live heap cell with `rc > 0` and address `< nextId`. -/
theorem wellFormed_root_is_live (h : RcHeap) (roots : RootEnv) (wl : List Nat) (nextId idx p : Nat)
    (hWF : WellFormedWL h roots wl nextId)
    (hGet : rootGet roots idx = some p) :
    ∃ c, h p = some c ∧ 0 < c.rc ∧ p < nextId := by
  have hRefPos := rootGet_implies_rootRefs_pos roots idx p hGet
  have hRcPos : 0 < cellRc h p := by
    have hEx := hWF.rcExact p
    omega
  obtain ⟨c, hAt⟩ := (cellRc_pos_iff_live h roots wl nextId p hWF).mp hRcPos
  have hPos := hWF.posRc p c hAt
  have hLt : p < nextId := by
    by_cases hGe : nextId ≤ p
    · have hNone := hWF.bounded p hGe
      rw [hNone] at hAt
      cases hAt
    · omega
  exact ⟨c, hAt, hPos, hLt⟩

/--
info: 'ZedVerify.ClosureEnvCaptureSound.wellFormed_root_is_live' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.wellFormed_root_is_live

/-! ### Perceus Closure Capture Modes: `dup` vs Zero-Traffic `move` -/

/-- Perceus ownership-transfer mode for one captured environment word:
    - `scalar`: unboxed value (no heap pointer, zero RC traffic)
    - `dupRoot idx`: shared capture (caller keeps root `idx`; Perceus emits `dup`)
    - `moveRoot idx`: last-use capture (caller root `idx` is cleared; zero RC traffic) -/
inductive CaptureMode where
  | scalar
  | dupRoot (idx : Nat)
  | moveRoot (idx : Nat)
  deriving DecidableEq, Repr

/-- Increment the reference count of heap cell `p` by 1 (Perceus `dup`). -/
def heapDup (h : RcHeap) (p : Nat) : RcHeap :=
  match h p with
  | none => h
  | some c => heapSet h p (some { c with rc := c.rc + 1 })

/-- Allocate a fresh closure cell at `nextId` with `rc = 1`, tag `fnTag`, and
    captured RC pointer list `capPtrs`, pushing the new closure pointer into
    the root environment. -/
def allocClosureCell (h : RcHeap) (roots : RootEnv) (nextId : Nat)
    (fnTag : ClosureTag) (capPtrs : List Nat) : RcHeap × RootEnv × Nat :=
  let cell : RcCell := ⟨1, .closure fnTag, capPtrs⟩
  (heapSet h nextId (some cell), some nextId :: roots, nextId + 1)

/-- Stage a single capture mode into `(h, roots, accPtrs)`, returning `some`
    when the referenced root is live (or `scalar`), or `none` on an empty slot.
    During staging, captured pointers are accounted for in the pending list
    `accPtrs` (invariant: `WellFormedWL h roots accPtrs nextId`). -/
def stageOneCapture (h : RcHeap) (roots : RootEnv) (acc : List Nat) :
    CaptureMode → Option (RcHeap × RootEnv × List Nat)
  | .scalar => some (h, roots, acc)
  | .dupRoot idx =>
      match rootGet roots idx with
      | none => none
      | some p => some (heapDup h p, roots, p :: acc)
  | .moveRoot idx =>
      match rootGet roots idx with
      | none => none
      | some p => some (h, rootSet roots idx none, p :: acc)

/-- Stage an arbitrary list of capture modes before committing the closure cell. -/
def stageCaptures (h : RcHeap) (roots : RootEnv) (acc : List Nat) :
    List CaptureMode → Option (RcHeap × RootEnv × List Nat)
  | [] => some (h, roots, acc)
  | m :: ms =>
      match stageOneCapture h roots acc m with
      | none => none
      | some (h', roots', acc') => stageCaptures h' roots' acc' ms

/-- Full batch flat-closure allocation: stages all `modes` (emitting `dup` on
    shared captures and zero-RC-traffic move on last-use captures) and commits
    the closure cell at `nextId`. -/
def allocClosureBatch (h : RcHeap) (roots : RootEnv) (nextId : Nat)
    (fnTag : ClosureTag) (modes : List CaptureMode) : Option (RcHeap × RootEnv × Nat) :=
  match stageCaptures h roots [] modes with
  | none => none
  | some (h', roots', capPtrs) =>
      some (allocClosureCell h' roots' nextId fnTag capPtrs)

private theorem stageOneCapture_preserves_wl
    (h : RcHeap) (roots : RootEnv) (acc : List Nat) (nextId : Nat)
    (m : CaptureMode) (h' : RcHeap) (roots' : RootEnv) (acc' : List Nat)
    (hWF : WellFormedWL h roots acc nextId)
    (hStep : stageOneCapture h roots acc m = some (h', roots', acc')) :
    WellFormedWL h' roots' acc' nextId := by
  cases m with
  | scalar =>
      simp only [stageOneCapture, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl⟩
      exact hWF
  | dupRoot idx =>
      simp only [stageOneCapture] at hStep
      cases hGet : rootGet roots idx with
      | none => rw [hGet] at hStep; cases hStep
      | some target =>
          rw [hGet] at hStep
          simp only [Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          obtain ⟨cT, hAtT, _, hLtT⟩ :=
            wellFormed_root_is_live h roots acc nextId idx target hWF hGet
          simp only [heapDup, hAtT]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro p hp
            unfold heapSet
            have hNe : p ≠ target := by omega
            simp only [hNe, ↓reduceIte]
            exact hWF.bounded p hp
          · intro p c hP
            unfold heapSet at hP
            by_cases hEq : p = target
            · simp only [hEq, ↓reduceIte, Option.some.injEq] at hP
              rw [← hP]
              dsimp only
              omega
            · simp only [hEq, ↓reduceIte] at hP
              exact hWF.posRc p c hP
          · intro p c q hP hMem
            unfold heapSet at hP
            by_cases hEq : p = target
            · simp only [hEq, ↓reduceIte, Option.some.injEq] at hP
              rw [← hP] at hMem
              rw [hEq]
              exact hWF.dag target cT q hAtT hMem
            · simp only [hEq, ↓reduceIte] at hP
              exact hWF.dag p c q hP hMem
          · intro p
            have hHeap1 :
                heapRefs (heapSet h target (some { cT with rc := cT.rc + 1 })) nextId p =
                heapRefs h nextId p :=
              heapRefs_heapSet_same_children h nextId target p cT
                { cT with rc := cT.rc + 1 } hAtT rfl
            have hEx := hWF.rcExact p
            rw [hHeap1]
            simp only [countPtr]
            by_cases hEq : p = target
            · have hRc1 :
                  cellRc (heapSet h target (some { cT with rc := cT.rc + 1 })) p = cT.rc + 1 := by
                simp [cellRc, heapSet, hEq]
              have hRc0 : cellRc h p = cT.rc := by simp [cellRc, hEq, hAtT]
              have hEqSym : target = p := hEq.symm
              rw [hRc1]
              simp only [hEqSym, ↓reduceIte]
              omega
            · have hRc1 :
                  cellRc (heapSet h target (some { cT with rc := cT.rc + 1 })) p = cellRc h p := by
                simp [cellRc, heapSet, hEq]
              have hNe : target ≠ p := fun h => hEq h.symm
              simp only [hRc1, hNe, ↓reduceIte]
              omega
  | moveRoot idx =>
      simp only [stageOneCapture] at hStep
      cases hGet : rootGet roots idx with
      | none => rw [hGet] at hStep; cases hStep
      | some target =>
          rw [hGet] at hStep
          simp only [Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          refine ⟨hWF.bounded, hWF.posRc, hWF.dag, ?_⟩
          intro p
          have hEx := hWF.rcExact p
          have hClr := rootRefs_rootSet_clear roots idx p target hGet
          simp only [countPtr]
          omega

private theorem stageCaptures_preserves_wl
    (h : RcHeap) (roots : RootEnv) (acc : List Nat) (nextId : Nat)
    (modes : List CaptureMode) (h' : RcHeap) (roots' : RootEnv) (acc' : List Nat)
    (hWF : WellFormedWL h roots acc nextId)
    (hStep : stageCaptures h roots acc modes = some (h', roots', acc')) :
    WellFormedWL h' roots' acc' nextId := by
  induction modes generalizing h roots acc with
  | nil =>
      simp only [stageCaptures, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl⟩
      exact hWF
  | cons m ms ih =>
      simp only [stageCaptures] at hStep
      cases hOne : stageOneCapture h roots acc m with
      | none => rw [hOne] at hStep; cases hStep
      | some res =>
          rw [hOne] at hStep
          rcases res with ⟨h1, roots1, acc1⟩
          have hWF1 := stageOneCapture_preserves_wl h roots acc nextId m h1 roots1 acc1 hWF hOne
          exact ih h1 roots1 acc1 hWF1 hStep

private theorem commit_closure_cell_preserves_wf
    (h1 : RcHeap) (roots1 : RootEnv) (capPtrs : List Nat) (nextId : Nat) (fnTag : ClosureTag)
    (hWF1 : WellFormedWL h1 roots1 capPtrs nextId) :
    WellFormed (heapSet h1 nextId (some ⟨1, .closure fnTag, capPtrs⟩))
      (some nextId :: roots1) (nextId + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    unfold heapSet
    have hNe : p ≠ nextId := by omega
    simp only [hNe, ↓reduceIte]
    exact hWF1.bounded p (by omega)
  · intro p c hP
    unfold heapSet at hP
    by_cases hEqN : p = nextId
    · simp only [hEqN, ↓reduceIte, Option.some.injEq] at hP
      rw [← hP]
      dsimp only
      omega
    · simp only [hEqN, ↓reduceIte] at hP
      exact hWF1.posRc p c hP
  · intro p c q hP hMem
    unfold heapSet at hP
    by_cases hEqN : p = nextId
    · simp only [hEqN, ↓reduceIte, Option.some.injEq] at hP
      rw [← hP] at hMem
      have hCntPos : 0 < countPtr capPtrs q := countPtr_pos_of_mem capPtrs q hMem
      have hRcPos : 0 < cellRc h1 q := by
        have hEx := hWF1.rcExact q
        omega
      obtain ⟨_, hAtQ⟩ := (cellRc_pos_iff_live h1 roots1 capPtrs nextId q hWF1).mp hRcPos
      by_cases hGe : nextId ≤ q
      · have hNone := hWF1.bounded q hGe
        rw [hNone] at hAtQ
        cases hAtQ
      · omega
    · simp only [hEqN, ↓reduceIte] at hP
      exact hWF1.dag p c q hP hMem
  · intro p
    have hHeap2Below :
        heapRefs (heapSet h1 nextId (some ⟨1, .closure fnTag, capPtrs⟩)) nextId p =
        heapRefs h1 nextId p := by
      apply heapRefs_eq_of_eq_below
      intro q hq
      unfold heapSet
      have hNe : q ≠ nextId := by omega
      simp [hNe]
    have hCellAtNext :
        cellRefs (heapSet h1 nextId (some ⟨1, .closure fnTag, capPtrs⟩)) nextId p =
        countPtr capPtrs p := by
      simp [cellRefs, heapSet]
    have hHeap2 :
        heapRefs (heapSet h1 nextId (some ⟨1, .closure fnTag, capPtrs⟩)) (nextId + 1) p =
        heapRefs h1 nextId p + countPtr capPtrs p := by
      simp only [heapRefs, hHeap2Below, hCellAtNext]
    have hEx := hWF1.rcExact p
    simp only [countPtr, Nat.add_zero]
    rw [hHeap2]
    by_cases hEqN : p = nextId
    · have hNone := hWF1.bounded nextId (Nat.le_refl nextId)
      have hRc0 : cellRc h1 p = 0 := by simp [cellRc, hEqN, hNone]
      have hRc2 : cellRc (heapSet h1 nextId (some ⟨1, .closure fnTag, capPtrs⟩)) p = 1 := by
        simp [cellRc, heapSet, hEqN]
      have hOpt : optRef (some nextId) p = 1 := by simp [optRef, hEqN]
      simp only [hRc2, rootRefs, hOpt]
      omega
    · have hRc2 :
          cellRc (heapSet h1 nextId (some ⟨1, .closure fnTag, capPtrs⟩)) p = cellRc h1 p := by
        simp [cellRc, heapSet, hEqN]
      have hOptN : optRef (some nextId) p = 0 := by
        have hNe : nextId ≠ p := fun h => hEqN h.symm
        simp [optRef, hNe]
      simp only [hRc2, rootRefs, hOptN, Nat.zero_add]
      omega

/-- **Theorem 3c (Positive Soundness — Arbitrary Mixed Batch Closure Allocation)**:
    Allocating a flat closure from ANY sequence of `scalar`, `dupRoot`, and
    `moveRoot` captures preserves full Perceus `WellFormed` (exact RC
    conservation, acyclicity, zero leaks, zero dangling pointers). -/
theorem alloc_closure_batch_preserves_wellFormed
    (h : RcHeap) (roots : RootEnv) (nextId : Nat) (fnTag : ClosureTag)
    (modes : List CaptureMode) (hOut : RcHeap) (rootsOut : RootEnv) (nextIdOut : Nat)
    (hWF : WellFormed h roots nextId)
    (hAlloc : allocClosureBatch h roots nextId fnTag modes = some (hOut, rootsOut, nextIdOut)) :
    WellFormed hOut rootsOut nextIdOut := by
  unfold allocClosureBatch at hAlloc
  cases hSt : stageCaptures h roots [] modes with
  | none => rw [hSt] at hAlloc; cases hAlloc
  | some res =>
      rw [hSt] at hAlloc
      rcases res with ⟨h1, roots1, capPtrs⟩
      simp only [allocClosureCell, Option.some.injEq, Prod.mk.injEq] at hAlloc
      rcases hAlloc with ⟨rfl, rfl, rfl⟩
      have hWF1 := stageCaptures_preserves_wl h roots [] nextId modes h1 roots1 capPtrs hWF hSt
      exact commit_closure_cell_preserves_wf h1 roots1 capPtrs nextId fnTag hWF1

/--
info: 'ZedVerify.ClosureEnvCaptureSound.alloc_closure_batch_preserves_wellFormed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.alloc_closure_batch_preserves_wellFormed

/-- **Theorem 3d (Positive Soundness — Shared `dup`-Capture Preserves Exact RC)**:
    Capturing a live root `idx` (pointing to `target`) by `dup` (incrementing
    `target.rc` by 1 while keeping caller root `idx` live) and allocating a
    1-capture closure at `nextId` preserves `WellFormed`. -/
theorem dup_capture_preserves_wellFormed
    (h : RcHeap) (roots : RootEnv) (nextId idx target : Nat) (fnTag : ClosureTag)
    (hWF : WellFormed h roots nextId)
    (hGet : rootGet roots idx = some target) :
    let h1 := heapDup h target
    let (h2, roots2, nextId2) := allocClosureCell h1 roots nextId fnTag [target]
    WellFormed h2 roots2 nextId2 := by
  have hAlloc :
      allocClosureBatch h roots nextId fnTag [.dupRoot idx] =
      some (allocClosureCell (heapDup h target) roots nextId fnTag [target]) := by
    simp [allocClosureBatch, stageCaptures, stageOneCapture, hGet]
  exact alloc_closure_batch_preserves_wellFormed h roots nextId fnTag [.dupRoot idx]
    _ _ _ hWF hAlloc

/--
info: 'ZedVerify.ClosureEnvCaptureSound.dup_capture_preserves_wellFormed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.dup_capture_preserves_wellFormed

/-- **Theorem 3e (Positive Soundness — Last-Use Move-Capture Has Zero RC Traffic)**:
    Transferring a live root `idx` (pointing to `target`) directly into a fresh
    closure cell at `nextId` while clearing caller root `idx` to `none` requires
    ZERO RC mutation on `target` (`cellRc h2 target = cellRc h target`) and
    preserves `WellFormed`. -/
theorem move_capture_zero_rc_traffic_preserves_wellFormed
    (h : RcHeap) (roots : RootEnv) (nextId idx target : Nat) (fnTag : ClosureTag)
    (hWF : WellFormed h roots nextId)
    (hGet : rootGet roots idx = some target) :
    let roots1 := rootSet roots idx none
    let (h2, roots2, nextId2) := allocClosureCell h roots1 nextId fnTag [target]
    WellFormed h2 roots2 nextId2 ∧ cellRc h2 target = cellRc h target := by
  obtain ⟨_, _, _, hLtT⟩ := wellFormed_root_is_live h roots [] nextId idx target hWF hGet
  have hAlloc :
      allocClosureBatch h roots nextId fnTag [.moveRoot idx] =
      some (allocClosureCell h (rootSet roots idx none) nextId fnTag [target]) := by
    simp [allocClosureBatch, stageCaptures, stageOneCapture, hGet]
  refine ⟨alloc_closure_batch_preserves_wellFormed h roots nextId fnTag [.moveRoot idx]
    _ _ _ hWF hAlloc, ?_⟩
  have hNe : target ≠ nextId := by omega
  simp [cellRc, heapSet, hNe]

/--
info: 'ZedVerify.ClosureEnvCaptureSound.move_capture_zero_rc_traffic_preserves_wellFormed' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.move_capture_zero_rc_traffic_preserves_wellFormed

/-! ### Unique-Closure Unpack-by-Move, Shared Drop, and Cascading Drop -/

/-- **Theorem 3f (Positive Soundness — Unique-Closure Unpack-by-Move Transfers
    All Captured Words With Zero RC Traffic)**:
    When a closure at `cloPtr` in root slot `idx` is uniquely owned (`c.rc = 1`),
    consuming it (clearing root `idx`, freeing cell `cloPtr`, and moving all
    captured pointers `c.children` directly into callee roots `c.children.map some`)
    preserves `WellFormed` with ZERO RC mutations on every other cell `p ≠ cloPtr`. -/
theorem unique_closure_unpack_move_preserves_wellFormed
    (h : RcHeap) (roots : RootEnv) (nextId idx cloPtr : Nat) (c : RcCell)
    (hWF : WellFormed h roots nextId)
    (hGet : rootGet roots idx = some cloPtr)
    (hAt : h cloPtr = some c)
    (hUnique : c.rc = 1) :
    let h' := heapSet h cloPtr none
    let roots' := c.children.map some ++ rootSet roots idx none
    WellFormed h' roots' nextId ∧ (∀ p, p ≠ cloPtr → cellRc h' p = cellRc h p) := by
  have hLtClo : cloPtr < nextId := by
    by_cases hGe : nextId ≤ cloPtr
    · have hNone := hWF.bounded cloPtr hGe
      rw [hNone] at hAt
      cases hAt
    · omega
  have hRcPreserved : ∀ p, p ≠ cloPtr → cellRc (heapSet h cloPtr none) p = cellRc h p := by
    intro p hp
    simp [cellRc, heapSet, hp]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hRcPreserved⟩
  · intro p hp
    unfold heapSet
    have hNe : p ≠ cloPtr := by omega
    simp only [hNe, ↓reduceIte]
    exact hWF.bounded p hp
  · intro p cell hP
    unfold heapSet at hP
    by_cases hEq : p = cloPtr
    · simp [hEq] at hP
    · simp only [hEq, ↓reduceIte] at hP
      exact hWF.posRc p cell hP
  · intro p cell q hP hMem
    unfold heapSet at hP
    by_cases hEq : p = cloPtr
    · simp [hEq] at hP
    · simp only [hEq, ↓reduceIte] at hP
      exact hWF.dag p cell q hP hMem
  · intro p
    have hHeapClr := heapRefs_heapSet_clear h nextId cloPtr p c hLtClo hAt
    have hRootClr := rootRefs_rootSet_clear roots idx p cloPtr hGet
    have hRootApp :
        rootRefs (c.children.map some ++ rootSet roots idx none) p =
        countPtr c.children p + rootRefs (rootSet roots idx none) p := by
      rw [rootRefs_append, rootRefs_map_some]
    have hEx := hWF.rcExact p
    simp only [countPtr, Nat.add_zero] at hEx ⊢
    rw [hRootApp]
    by_cases hEq : p = cloPtr
    · have hNotSelf : cloPtr ∉ c.children := by
        intro hMem
        have hLt := hWF.dag cloPtr c cloPtr hAt hMem
        omega
      have hSelfZero : countPtr c.children p = 0 := by
        rw [hEq]
        exact countPtr_eq_zero_of_not_mem c.children cloPtr hNotSelf
      have hRcOld : cellRc h p = 1 := by simp [cellRc, hEq, hAt, hUnique]
      have hRcNew : cellRc (heapSet h cloPtr none) p = 0 := by simp [cellRc, heapSet, hEq]
      have hEqSym : cloPtr = p := hEq.symm
      simp only [hEqSym, ↓reduceIte] at hRootClr
      rw [hRcNew, hSelfZero]
      omega
    · have hRcEq : cellRc (heapSet h cloPtr none) p = cellRc h p := hRcPreserved p hEq
      have hNe : cloPtr ≠ p := fun h => hEq h.symm
      simp only [hNe, ↓reduceIte, Nat.add_zero] at hRootClr
      rw [hRcEq]
      omega

/--
info: 'ZedVerify.ClosureEnvCaptureSound.unique_closure_unpack_move_preserves_wellFormed' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.unique_closure_unpack_move_preserves_wellFormed

/-- **Theorem 3g (Positive Soundness — Dropping One Reference to a Shared Closure)**:
    When a closure at `cloPtr` in root slot `idx` is shared (`c.rc ≥ 2`),
    dropping root `idx` decrements `cloPtr.rc` by 1, leaves every captured
    environment cell completely untouched, and preserves `WellFormed`. -/
theorem shared_closure_drop_preserves_wellFormed
    (h : RcHeap) (roots : RootEnv) (nextId idx cloPtr : Nat) (c : RcCell)
    (hWF : WellFormed h roots nextId)
    (hGet : rootGet roots idx = some cloPtr)
    (hAt : h cloPtr = some c)
    (hShared : 2 ≤ c.rc) :
    let h' := heapSet h cloPtr (some { c with rc := c.rc - 1 })
    let roots' := rootSet roots idx none
    WellFormed h' roots' nextId ∧ (∀ p, p ≠ cloPtr → h' p = h p) := by
  have hLtClo : cloPtr < nextId := by
    by_cases hGe : nextId ≤ cloPtr
    · have hNone := hWF.bounded cloPtr hGe
      rw [hNone] at hAt
      cases hAt
    · omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    unfold heapSet
    have hNe : p ≠ cloPtr := by omega
    simp only [hNe, ↓reduceIte]
    exact hWF.bounded p hp
  · intro p cell hP
    unfold heapSet at hP
    by_cases hEq : p = cloPtr
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hP
      rw [← hP]
      dsimp only
      omega
    · simp only [hEq, ↓reduceIte] at hP
      exact hWF.posRc p cell hP
  · intro p cell q hP hMem
    unfold heapSet at hP
    by_cases hEq : p = cloPtr
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hP
      rw [← hP] at hMem
      rw [hEq]
      exact hWF.dag cloPtr c q hAt hMem
    · simp only [hEq, ↓reduceIte] at hP
      exact hWF.dag p cell q hP hMem
  · intro p
    have hHeapEq :
        heapRefs (heapSet h cloPtr (some { c with rc := c.rc - 1 })) nextId p =
        heapRefs h nextId p :=
      heapRefs_heapSet_same_children h nextId cloPtr p c { c with rc := c.rc - 1 } hAt rfl
    have hRootClr := rootRefs_rootSet_clear roots idx p cloPtr hGet
    have hEx := hWF.rcExact p
    simp only [countPtr, Nat.add_zero] at hEx ⊢
    rw [hHeapEq]
    by_cases hEq : p = cloPtr
    · have hRcNew :
          cellRc (heapSet h cloPtr (some { c with rc := c.rc - 1 })) p = c.rc - 1 := by
        simp [cellRc, heapSet, hEq]
      have hRcOld : cellRc h p = c.rc := by simp [cellRc, hEq, hAt]
      have hEqSym : cloPtr = p := hEq.symm
      simp only [hEqSym, ↓reduceIte] at hRootClr
      rw [hRcNew]
      omega
    · have hRcEq :
          cellRc (heapSet h cloPtr (some { c with rc := c.rc - 1 })) p = cellRc h p := by
        simp [cellRc, heapSet, hEq]
      have hNe : cloPtr ≠ p := fun h => hEq h.symm
      simp only [hNe, ↓reduceIte, Nat.add_zero] at hRootClr
      rw [hRcEq]
      omega
  · intro p hp
    simp [heapSet, hp]

/--
info: 'ZedVerify.ClosureEnvCaptureSound.shared_closure_drop_preserves_wellFormed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.shared_closure_drop_preserves_wellFormed

/-- **Theorem 3h (Positive Soundness — Unique Closure Drop Transfers Captures to Drop Worklist)**:
    Dropping the sole root reference to a uniquely owned closure (`c.rc = 1`)
    frees the closure cell and places its captured pointers `c.children` onto
    the Perceus drop worklist while preserving `WellFormedWL`. -/
theorem unique_closure_drop_worklist_conserves_rc
    (h : RcHeap) (roots : RootEnv) (nextId idx cloPtr : Nat) (c : RcCell)
    (hWF : WellFormed h roots nextId)
    (hGet : rootGet roots idx = some cloPtr)
    (hAt : h cloPtr = some c)
    (hUnique : c.rc = 1) :
    WellFormedWL (heapSet h cloPtr none) (rootSet roots idx none) c.children nextId := by
  have hLtClo : cloPtr < nextId := by
    by_cases hGe : nextId ≤ cloPtr
    · have hNone := hWF.bounded cloPtr hGe
      rw [hNone] at hAt
      cases hAt
    · omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    unfold heapSet
    have hNe : p ≠ cloPtr := by omega
    simp only [hNe, ↓reduceIte]
    exact hWF.bounded p hp
  · intro p cell hP
    unfold heapSet at hP
    by_cases hEq : p = cloPtr
    · simp [hEq] at hP
    · simp only [hEq, ↓reduceIte] at hP
      exact hWF.posRc p cell hP
  · intro p cell q hP hMem
    unfold heapSet at hP
    by_cases hEq : p = cloPtr
    · simp [hEq] at hP
    · simp only [hEq, ↓reduceIte] at hP
      exact hWF.dag p cell q hP hMem
  · intro p
    have hHeapClr := heapRefs_heapSet_clear h nextId cloPtr p c hLtClo hAt
    have hRootClr := rootRefs_rootSet_clear roots idx p cloPtr hGet
    have hEx := hWF.rcExact p
    simp only [countPtr, Nat.add_zero] at hEx
    by_cases hEq : p = cloPtr
    · have hNotSelf : cloPtr ∉ c.children := by
        intro hMem
        have hLt := hWF.dag cloPtr c cloPtr hAt hMem
        omega
      have hSelfZero : countPtr c.children p = 0 := by
        rw [hEq]
        exact countPtr_eq_zero_of_not_mem c.children cloPtr hNotSelf
      have hRcOld : cellRc h p = 1 := by simp [cellRc, hEq, hAt, hUnique]
      have hRcNew : cellRc (heapSet h cloPtr none) p = 0 := by simp [cellRc, heapSet, hEq]
      have hEqSym : cloPtr = p := hEq.symm
      simp only [hEqSym, ↓reduceIte] at hRootClr
      rw [hRcNew, hSelfZero]
      omega
    · have hRcEq : cellRc (heapSet h cloPtr none) p = cellRc h p := by
        simp [cellRc, heapSet, hEq]
      have hNe : cloPtr ≠ p := fun h => hEq h.symm
      simp only [hNe, ↓reduceIte, Nat.add_zero] at hRootClr
      rw [hRcEq]
      omega

/--
info: 'ZedVerify.ClosureEnvCaptureSound.unique_closure_drop_worklist_conserves_rc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.unique_closure_drop_worklist_conserves_rc

/-- Single Perceus cascading drop step on worklist head `p :: rest`:
    - If `c.rc = 1`, free `p` and push `c.children` onto the worklist.
    - If `c.rc > 1`, decrement `c.rc` by 1 and continue with `rest`. -/
def dropStep (h : RcHeap) : List Nat → Option (RcHeap × List Nat)
  | [] => some (h, [])
  | p :: rest =>
      match h p with
      | none => none
      | some c =>
          if c.rc = 1 then
            some (heapSet h p none, c.children ++ rest)
          else
            some (heapSet h p (some { c with rc := c.rc - 1 }), rest)

/-- Fuel-bounded Perceus cascading drop loop (total, terminating, zero `partial`). -/
def drainDropWL : Nat → RcHeap → List Nat → Option RcHeap
  | _, h, [] => some h
  | 0, _, _ :: _ => none
  | fuel + 1, h, wl =>
      match dropStep h wl with
      | none => none
      | some (h', wl') => drainDropWL fuel h' wl'

private theorem rcSum_eq_of_eq_below (h1 h2 : RcHeap) (limit : Nat)
    (hEq : ∀ q, q < limit → h1 q = h2 q) :
    rcSum h1 limit = rcSum h2 limit := by
  induction limit with
  | zero => rfl
  | succ n ih =>
      simp only [rcSum, cellRc]
      rw [ih (fun q hq => hEq q (by omega)), hEq n (by omega)]

private theorem rcSum_heapSet_dec (h : RcHeap) (limit p : Nat) (c : RcCell)
    (hLt : p < limit) (hAt : h p = some c) (hPos : 0 < c.rc) :
    rcSum (heapSet h p (if c.rc = 1 then none else some { c with rc := c.rc - 1 })) limit + 1 =
    rcSum h limit := by
  induction limit with
  | zero => omega
  | succ n ih =>
      simp only [rcSum]
      by_cases hEq : n = p
      · subst hEq
        have hBelow :
            rcSum (heapSet h n (if c.rc = 1 then none else some { c with rc := c.rc - 1 })) n =
            rcSum h n := by
          apply rcSum_eq_of_eq_below
          intro q hq
          unfold heapSet
          have hNe : q ≠ n := by omega
          simp [hNe]
        rw [hBelow]
        by_cases hOne : c.rc = 1
        · simp only [hOne, ↓reduceIte, cellRc, heapSet, hAt]
        · simp only [hOne, ↓reduceIte, cellRc, heapSet, hAt]
          omega
      · have hLt' : p < n := by omega
        have hRec := ih hLt'
        have hCellEq :
            cellRc (heapSet h p (if c.rc = 1 then none else some { c with rc := c.rc - 1 })) n =
            cellRc h n := by
          simp [cellRc, heapSet, hEq]
        rw [hCellEq]
        omega

private theorem dropStep_safe_and_preserves
    (h : RcHeap) (roots : RootEnv) (p : Nat) (rest : List Nat) (nextId : Nat)
    (hWF : WellFormedWL h roots (p :: rest) nextId) :
    ∃ h' wl',
      dropStep h (p :: rest) = some (h', wl') ∧
      WellFormedWL h' roots wl' nextId ∧
      rcSum h' nextId + 1 = rcSum h nextId := by
  have hRcPos : 0 < cellRc h p := by
    have hEx := hWF.rcExact p
    simp only [countPtr, ↓reduceIte] at hEx
    omega
  obtain ⟨c, hAt⟩ := (cellRc_pos_iff_live h roots (p :: rest) nextId p hWF).mp hRcPos
  have hPos := hWF.posRc p c hAt
  have hLtP : p < nextId := by
    by_cases hGe : nextId ≤ p
    · have hNone := hWF.bounded p hGe
      rw [hNone] at hAt
      cases hAt
    · omega
  by_cases hOne : c.rc = 1
  · refine ⟨heapSet h p none, c.children ++ rest, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [dropStep, hAt, hOne]
    · intro q hq
      unfold heapSet
      have hNe : q ≠ p := by omega
      simp only [hNe, ↓reduceIte]
      exact hWF.bounded q hq
    · intro q cell hQ
      unfold heapSet at hQ
      by_cases hEq : q = p
      · simp [hEq] at hQ
      · simp only [hEq, ↓reduceIte] at hQ
        exact hWF.posRc q cell hQ
    · intro q cell r hQ hMem
      unfold heapSet at hQ
      by_cases hEq : q = p
      · simp [hEq] at hQ
      · simp only [hEq, ↓reduceIte] at hQ
        exact hWF.dag q cell r hQ hMem
    · intro q
      have hHeapClr := heapRefs_heapSet_clear h nextId p q c hLtP hAt
      have hEx := hWF.rcExact q
      have hWlApp : countPtr (c.children ++ rest) q = countPtr c.children q + countPtr rest q :=
        countPtr_append c.children rest q
      rw [hWlApp]
      by_cases hEq : q = p
      · have hNotSelf : p ∉ c.children := by
          intro hMem
          have hLt := hWF.dag p c p hAt hMem
          omega
        have hSelfZero : countPtr c.children q = 0 := by
          rw [hEq]
          exact countPtr_eq_zero_of_not_mem c.children p hNotSelf
        have hRcOld : cellRc h q = 1 := by simp [cellRc, hEq, hAt, hOne]
        have hRcNew : cellRc (heapSet h p none) q = 0 := by simp [cellRc, heapSet, hEq]
        have hEqSym : p = q := hEq.symm
        simp only [countPtr, hEqSym, ↓reduceIte] at hEx
        rw [hRcNew, hSelfZero]
        omega
      · have hRcEq : cellRc (heapSet h p none) q = cellRc h q := by
          simp [cellRc, heapSet, hEq]
        have hNe : p ≠ q := fun h => hEq h.symm
        simp only [countPtr, hNe, ↓reduceIte, Nat.zero_add] at hEx
        rw [hRcEq]
        omega
    · have hDec := rcSum_heapSet_dec h nextId p c hLtP hAt hPos
      simp only [hOne, ↓reduceIte] at hDec
      exact hDec
  · refine ⟨heapSet h p (some { c with rc := c.rc - 1 }), rest, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [dropStep, hAt, hOne]
    · intro q hq
      unfold heapSet
      have hNe : q ≠ p := by omega
      simp only [hNe, ↓reduceIte]
      exact hWF.bounded q hq
    · intro q cell hQ
      unfold heapSet at hQ
      by_cases hEq : q = p
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hQ
        rw [← hQ]
        dsimp only
        omega
      · simp only [hEq, ↓reduceIte] at hQ
        exact hWF.posRc q cell hQ
    · intro q cell r hQ hMem
      unfold heapSet at hQ
      by_cases hEq : q = p
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hQ
        rw [← hQ] at hMem
        rw [hEq]
        exact hWF.dag p c r hAt hMem
      · simp only [hEq, ↓reduceIte] at hQ
        exact hWF.dag q cell r hQ hMem
    · intro q
      have hHeapEq :
          heapRefs (heapSet h p (some { c with rc := c.rc - 1 })) nextId q =
          heapRefs h nextId q :=
        heapRefs_heapSet_same_children h nextId p q c { c with rc := c.rc - 1 } hAt rfl
      have hEx := hWF.rcExact q
      rw [hHeapEq]
      by_cases hEq : q = p
      · have hRcOld : cellRc h q = c.rc := by simp [cellRc, hEq, hAt]
        have hRcNew :
            cellRc (heapSet h p (some { c with rc := c.rc - 1 })) q = c.rc - 1 := by
          simp [cellRc, heapSet, hEq]
        have hEqSym : p = q := hEq.symm
        simp only [countPtr, hEqSym, ↓reduceIte] at hEx
        rw [hRcNew]
        omega
      · have hRcEq :
            cellRc (heapSet h p (some { c with rc := c.rc - 1 })) q = cellRc h q := by
          simp [cellRc, heapSet, hEq]
        have hNe : p ≠ q := fun h => hEq h.symm
        simp only [countPtr, hNe, ↓reduceIte, Nat.zero_add] at hEx
        rw [hRcEq]
        omega
    · have hDec := rcSum_heapSet_dec h nextId p c hLtP hAt hPos
      simp only [hOne, ↓reduceIte] at hDec
      exact hDec

/-- **Theorem 3i (Positive Soundness — Cascading Perceus Drop Completes and Preserves `WellFormed`)**:
    Starting from any `WellFormedWL h roots wl nextId` state (such as right
    after dropping a unique closure cell in Theorem 3h), draining the drop
    worklist with `fuel ≥ rcSum h nextId` is guaranteed to succeed without
    underflow or double-free and produces a quiescent `WellFormed hFinal roots nextId`
    heap. -/
theorem drain_drop_worklist_preserves_wellFormed
    (fuel : Nat) (h : RcHeap) (roots : RootEnv) (wl : List Nat) (nextId : Nat)
    (hWF : WellFormedWL h roots wl nextId)
    (hFuel : rcSum h nextId ≤ fuel) :
    ∃ hFinal, drainDropWL fuel h wl = some hFinal ∧ WellFormed hFinal roots nextId := by
  induction fuel generalizing h wl with
  | zero =>
      cases wl with
      | nil =>
          exact ⟨h, rfl, hWF⟩
      | cons p rest =>
          obtain ⟨_, _, _, _, hDec⟩ := dropStep_safe_and_preserves h roots p rest nextId hWF
          omega
  | succ k ih =>
      cases wl with
      | nil =>
          exact ⟨h, rfl, hWF⟩
      | cons p rest =>
          obtain ⟨h', wl', hStep, hWF', hDec⟩ :=
            dropStep_safe_and_preserves h roots p rest nextId hWF
          have hFuel' : rcSum h' nextId ≤ k := by omega
          obtain ⟨hFinal, hDrain, hWFFinal⟩ := ih h' wl' hWF' hFuel'
          refine ⟨hFinal, ?_, hWFFinal⟩
          simp only [drainDropWL, hStep]
          exact hDrain

/--
info: 'ZedVerify.ClosureEnvCaptureSound.drain_drop_worklist_preserves_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.drain_drop_worklist_preserves_wellFormed

/-! ### Part 3 Fail-Closed Negative Controls -/

/-- **Negative Control 3a (`neg_move_capture_without_clearing_caller_violates_rc`)**:
    Moving a captured heap pointer `0` (`rc = 1`) into a closure cell at `1`
    WITHOUT clearing the caller's root slot (and without `dup`) violates exact
    Perceus RC conservation: `cellRc h 0 = 1 ≠ 2 = rootRefs + heapRefs`. -/
theorem neg_move_capture_without_clearing_caller_violates_rc :
    let h0 : RcHeap := heapSet (fun _ => none) 0 (some ⟨1, .data, []⟩)
    let roots0 : RootEnv := [some 0]
    let (hBad, rootsBad, nextIdBad) := allocClosureCell h0 roots0 1 42 [0]
    cellRc hBad 0 = 1 ∧
    rootRefs rootsBad 0 + heapRefs hBad nextIdBad 0 = 2 ∧
    ¬ WellFormed hBad rootsBad nextIdBad := by
  dsimp only [allocClosureCell]
  refine ⟨by decide, by decide, ?_⟩
  intro hWF
  exact absurd (hWF.rcExact 0) (by decide)

/--
info: 'ZedVerify.ClosureEnvCaptureSound.neg_move_capture_without_clearing_caller_violates_rc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.neg_move_capture_without_clearing_caller_violates_rc

/-- **Negative Control 3b (`neg_dup_capture_without_rc_inc_violates_rc`)**:
    Capturing the same heap pointer `0` twice into a closure without emitting
    `dup` leaves `rc = 1` while the closure holds 2 owned references, violating
    `WellFormed`. -/
theorem neg_dup_capture_without_rc_inc_violates_rc :
    let h0 : RcHeap := heapSet (fun _ => none) 0 (some ⟨1, .data, []⟩)
    let rootsCleared : RootEnv := [none]
    let (hBad, rootsBad, nextIdBad) := allocClosureCell h0 rootsCleared 1 42 [0, 0]
    cellRc hBad 0 = 1 ∧
    rootRefs rootsBad 0 + heapRefs hBad nextIdBad 0 = 2 ∧
    ¬ WellFormed hBad rootsBad nextIdBad := by
  dsimp only [allocClosureCell]
  refine ⟨by decide, by decide, ?_⟩
  intro hWF
  exact absurd (hWF.rcExact 0) (by decide)

/--
info: 'ZedVerify.ClosureEnvCaptureSound.neg_dup_capture_without_rc_inc_violates_rc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.neg_dup_capture_without_rc_inc_violates_rc

/-- **Negative Control 3c (`neg_unique_unpack_on_shared_closure_dangles`)**:
    Applying unique-closure free-and-unpack to a shared closure (`rc = 2`,
    held by two live roots `[some 1, some 1]`) frees cell `1` while the second
    root still references `1`, causing a dangling pointer (`h' 1 = none` yet
    `rootRefs roots' 1 = 1`) and violating `WellFormed`. -/
theorem neg_unique_unpack_on_shared_closure_dangles :
    let h0 : RcHeap :=
      heapSet (heapSet (fun _ => none) 0 (some ⟨1, .data, []⟩)) 1 (some ⟨2, .closure 7, [0]⟩)
    let roots0 : RootEnv := [some 1, some 1]
    let hBad := heapSet h0 1 none
    let rootsBad := [some 0] ++ rootSet roots0 0 none
    hBad 1 = none ∧ rootRefs rootsBad 1 = 1 ∧ ¬ WellFormed hBad rootsBad 2 := by
  refine ⟨by decide, by decide, ?_⟩
  intro hWF
  have hEx := hWF.rcExact 1
  have hL : cellRc (heapSet (heapSet (heapSet (fun _ => none) 0 (some ⟨1, .data, []⟩)) 1
      (some ⟨2, .closure 7, [0]⟩)) 1 none) 1 = 0 := by decide
  have hR : rootRefs ([some 0] ++ rootSet [some 1, some 1] 0 none) 1 +
      heapRefs (heapSet (heapSet (heapSet (fun _ => none) 0 (some ⟨1, .data, []⟩)) 1
      (some ⟨2, .closure 7, [0]⟩)) 1 none) 2 1 + countPtr [] 1 = 1 := by decide
  omega

/--
info: 'ZedVerify.ClosureEnvCaptureSound.neg_unique_unpack_on_shared_closure_dangles' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.neg_unique_unpack_on_shared_closure_dangles

/-- **Negative Control 3d (`neg_drop_closure_without_dropping_captures_leaks`)**:
    Freeing a unique closure cell `1` without placing its captured pointer `0`
    onto the Perceus drop worklist leaves cell `0` leaked (`hBad 0 = some _`,
    `cellRc hBad 0 = 1`) with `0` root or heap references, violating `WellFormed`. -/
theorem neg_drop_closure_without_dropping_captures_leaks :
    let h0 : RcHeap :=
      heapSet (heapSet (fun _ => none) 0 (some ⟨1, .data, []⟩)) 1 (some ⟨1, .closure 7, [0]⟩)
    let hBad := heapSet h0 1 none
    let rootsBad : RootEnv := [none]
    cellRc hBad 0 = 1 ∧
    rootRefs rootsBad 0 + heapRefs hBad 2 0 = 0 ∧
    ¬ WellFormed hBad rootsBad 2 := by
  refine ⟨by decide, by decide, ?_⟩
  intro hWF
  have hEx := hWF.rcExact 0
  have hL : cellRc (heapSet (heapSet (heapSet (fun _ => none) 0 (some ⟨1, .data, []⟩)) 1
      (some ⟨1, .closure 7, [0]⟩)) 1 none) 0 = 1 := by decide
  have hR : rootRefs [none] 0 +
      heapRefs (heapSet (heapSet (heapSet (fun _ => none) 0 (some ⟨1, .data, []⟩)) 1
      (some ⟨1, .closure 7, [0]⟩)) 1 none) 2 0 + countPtr [] 0 = 0 := by decide
  omega

/--
info: 'ZedVerify.ClosureEnvCaptureSound.neg_drop_closure_without_dropping_captures_leaks' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureEnvCaptureSound.neg_drop_closure_without_dropping_captures_leaks

end ZedVerify.ClosureEnvCaptureSound
