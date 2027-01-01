/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Non-Escaping 2-Word Tagged Union Scalarization into SSA Register Pairs
  with Exact Tag-Conditioned Perceus RC Drop Preservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Mirrors:
    - retired C99 rt_shim.c                  (`S1_KIND_PAIR`, `S1_PAIR_*`, `s1_box_pair_rc`,
                                                             `s1_box_pair_taglist`, `s1_rc_drop_tagged`,
                                                             `s1_rc_drop_taglist`, `s1_tagged_is_rc`)
    - zed/selfhost/stage1_driver/rc_meta.zed                (`RC_KIND`, `RC_ENC`, `s1_tagged_rc_info`,
                                                             `s1_pair_enc_from_tagged`, `s1_tagged_mode_enc`)
    - zed/selfhost/stage1_driver/rc_lower.zed               (`emit_box_pair_for_ty`, `emit_load_tagged_pair`)
    - zed/selfhost/stage1_driver/ir_opt_escape_sroa.zed     (`optimize_escape_sroa_fn`, `compact_sroa`)
    - zed/selfhost/stage1_driver/ir_opt_escape_sroa_helpers.zed (`sroa_match_alloc`,
                                                                 `match_store_use`,
                                                                 `match_rd_or_rc_use`,
                                                                 `scan_box_uses_flat`)
    - zed/backend/x64_full/ir_rep_types.zed                 (`PairRcPolicy`, `pair_policy_matches_reps`)
  Module: verify/lean/TaggedUnionScalarizeSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Pair RC Policies (`PairRcPolicy`), Tag-Conditioned Predicates & Runtime Encodings
      - Exact 9-variant `S1_PAIR_*` policy algebra (`pairNone` .. `pairTagNotin`)
      - `PairRcPolicy.w0IsRc`, `PairRcPolicy.w1IsRc`, `PairRcPolicy.isTaggedUnionPolicy`
      - `encodePairRc` / `decodePairRc` bit-packing round-trip (`rt_shim.c:1658-1661`)
      - `TaggedDropMode` (`dropNone`, `dropAlways`, `dropTagZero`, `dropTagNz`, `dropTagEq`,
        `dropTagIn`, `dropTagNotin`) and `policyToTaggedDropMode`
      - `policyToTaggedDropMode_exact`: exact equivalence of `TaggedDropMode.fires` and `w1IsRc`
      - `encodeTaggedMode` / `s1TaggedIsRc` equivalence (`rt_shim.c:1346-1354`)

    Part 2 — Perceus RC Heap Model, Pointer Shifting & Exact Drop/Dup Semantics
      - `Val` (`.imm Int`, `.ptr Ptr`), `HeapObj` (`.leaf`, `.pair`), `HeapCell`, `Heap`
      - Order-preserving pointer shift `shiftUp` / `shiftDown` with injectivity & `bp`-avoidance
      - `Val.lift`, `HeapObj.lift`, `HeapCell.lift`, `asTag_lift`
      - Perceus operations: `allocLeaf`, `allocPair`, `rcDupVal`, `rcDropVal`, `rcDropTagged`

    Part 3 — Heap Bisimulation (`HeapRel`), Well-Formedness (`HeapWf`) & Commutation Lemmas
      - `HeapRel bp live pol w0 w1 hB hS` relating boxed heap (with eliminated `S1_KIND_PAIR`
        at `bp`) and scalarized heap (with zero pair allocation)
      - `allocLeaf_preserves_HeapRel`, `allocPair_preserves_HeapRel`
      - `rcDupVal_preserves_HeapRel`, `rcDropVal_preserves_HeapRel`, `rcDropTagged_preserves_HeapRel`
      - `boxPair_establishes_HeapRel` (initial establishment from well-formed state)
      - `dropBox_vs_dropTagged_preserves_HeapRel` (exact tag-conditioned drop commutation)

    Part 4 — Structured SSA IR with Tag-Dispatch Branching & Scalarization Pass
      - `Stmt` (`constImm`, `addImm`, `copyReg`, `allocLeaf`, `boxPair`, `loadTag`, `loadPay`,
        `rcDup`, `rcDrop`, `rcDropTagged`, `ifTagEq`)
      - Mutual structural operational semantics (`evalStmt` / `evalStmts`)
      - Static non-escape / no-dup / linear-liveness analyzer (`analyzeStmt` / `analyzeStmts`)
      - Scalarization rewrite (`scalarizeStmt` / `scalarizeStmts` / `scalarizeBoxPair`)

    Part 5 — End-to-End Simulation Soundness & Zero-Allocation / Exact-RC Theorems
      - `StateRel` relating register files and heaps across arbitrary programs
      - `scalarize_stmts_sound`: mutual structural induction over statements & tag-dispatch branches
      - `scalarize_box_pair_sound`: full end-to-end soundness of eliminating `s1_box_pair_rc`
      - `scalarize_box_pair_preserves_fault`: identical trap/fault behavior
      - `scalarize_box_pair_saves_exact_one_alloc`: `hB.nextPtr = hS.nextPtr + 1`
      - `scalarize_box_pair_preserves_all_live_rcs`: exact RC count preservation for every
        non-eliminated heap object (including payloads on both RC-bearing and scalar tags)

    Part 6 — Policy-Specialized Corollaries & Tag-Dispatch Match Patterns
      - Corollaries for `pairTagZero`, `pairTagNz`, `pairTagEq`, `pairTagIn`, `pairTagNotin`
      - Tag-dispatch `ifTagEq` diamond soundness with arm-specific payload extraction and drops

    Part 7 — Executable / Decidable Negative-Control Counterexamples & Positive Witnesses
      - `neg_ctrl_w0_rc_policy_leaks_w0` (dropping `isTaggedUnionPolicy` leaks `w0`)
      - `neg_ctrl_unconditional_drop_faults_on_scalar_tag` (dropping tag condition traps on scalar)
      - `neg_ctrl_elided_drop_leaks_rc_payload` (eliding drop leaks RC payload)
      - `neg_ctrl_duped_box_premature_payload_drop` (dropping no-dup causes premature free + UAF)
      - `neg_ctrl_use_after_drop_hides_uaf_fault` (dropping linear liveness hides UAF trap)
      - `neg_ctrl_escaping_box_breaks_heap_ownership` (dropping non-escape breaks outer pair drop)
      - `neg_ctrl_mismatched_tag_eq_leaks_and_faults` (wrong `pairTagEq` tag leaks & traps)
      - `witness_scalarize_tagZero_both_branches` (decidable end-to-end witness on RC & atom tags)
      - `witness_scalarize_tagEq_and_tagIn` (decidable witnesses for multi-non-atom unions)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/TaggedUnionScalarizeSound.lean
-/

namespace ZedVerify.TaggedUnionScalarizeSound

/-! ============================================================================
    Part 1: Pair RC Policies (`PairRcPolicy`), Tag Predicates & Runtime Encodings
    ============================================================================ -/

/-- SSA register identifier. -/
abbrev Reg := Nat

/-- Discriminator tag word (`0` for single non-atom payload, positive hash for atoms/multi-non-atom). -/
abbrev Tag := Int

/-- Heap pointer (`0` reserved for `NULL` / bare-atom payload). -/
abbrev Ptr := Nat

/-- Exact 9-variant `S1_KIND_PAIR` child-word RC ownership policy matching
    `rt_shim.c` (`S1_PAIR_NONE = 0` .. `S1_PAIR_TAG_NOTIN = 8`) and `ir_rep_types.zed`. -/
inductive PairRcPolicy where
  | pairNone
  | pairW0Rc
  | pairW1Rc
  | pairBothRc
  | pairTagZero
  | pairTagNz
  | pairTagEq (expectedTag : Tag)
  | pairTagIn (rcTags : List Tag)
  | pairTagNotin (nonRcTags : List Tag)
  deriving Repr, DecidableEq

/-- `true` iff word 0 (`p[0]`) is an RC pointer (`S1_PAIR_W0_RC` or `S1_PAIR_BOTH_RC`),
    matching `rt_shim.c:1042` and `rt_shim.c:1199`. -/
def PairRcPolicy.w0IsRc : PairRcPolicy → Bool
  | .pairW0Rc   => true
  | .pairBothRc => true
  | _           => false

/-- Tag membership helper matching `s1_tag_in_list` in `rt_shim.c`. -/
def tagInList (t : Tag) (ts : List Tag) : Bool :=
  ts.any (fun x => decide (x = t))

/-- `true` iff word 1 (`p[1]`) is an RC pointer given discriminator word `tag`,
    matching `rt_shim.c:244-249` verbatim. -/
def PairRcPolicy.w1IsRc (pol : PairRcPolicy) (tag : Tag) : Bool :=
  match pol with
  | .pairNone          => false
  | .pairW0Rc          => false
  | .pairW1Rc          => true
  | .pairBothRc        => true
  | .pairTagZero       => decide (tag = 0)
  | .pairTagNz         => decide (tag ≠ 0)
  | .pairTagEq t       => decide (tag = t)
  | .pairTagIn ts      => tagInList tag ts
  | .pairTagNotin ts   => !(tagInList tag ts)

/-- `true` iff `pol` is a valid 2-word tagged union policy where word 0 is a scalar
    discriminator tag (`w0IsRc = false`). -/
def PairRcPolicy.isTaggedUnionPolicy (pol : PairRcPolicy) : Bool :=
  !pol.w0IsRc

theorem isTaggedUnionPolicy_iff_w0IsRc_false (pol : PairRcPolicy) :
    pol.isTaggedUnionPolicy = true ↔ pol.w0IsRc = false := by
  cases pol <;> simp [PairRcPolicy.isTaggedUnionPolicy, PairRcPolicy.w0IsRc]

/-- Mode tag (`0..8`) stored in `S1RcHdr.aux` matching `rt_shim.c:39-47`. -/
def PairRcPolicy.modeCode : PairRcPolicy → Nat
  | .pairNone       => 0
  | .pairW0Rc       => 1
  | .pairW1Rc       => 2
  | .pairBothRc     => 3
  | .pairTagZero    => 4
  | .pairTagNz      => 5
  | .pairTagEq _    => 6
  | .pairTagIn _    => 7
  | .pairTagNotin _ => 8

theorem modeCode_le_eight (pol : PairRcPolicy) : pol.modeCode ≤ 8 := by
  cases pol <;> simp [PairRcPolicy.modeCode]

/-- Bit-packed `rc_enc` passed to `s1_box_pair_rc(a, b, rc_enc)` for inline policies
    (`0..5`, or `6 + tag * 16` for `pairTagEq`), matching `rc_meta.zed:278-284` and
    `rt_shim.c:1657-1661`. -/
def encodePairRc : PairRcPolicy → Nat
  | .pairNone      => 0
  | .pairW0Rc      => 1
  | .pairW1Rc      => 2
  | .pairBothRc    => 3
  | .pairTagZero   => 4
  | .pairTagNz     => 5
  | .pairTagEq t   => 6 + t.toNat * 16
  | .pairTagIn _   => 0
  | .pairTagNotin _ => 0

/-- Decodes `s1_box_pair_rc`'s `rc_enc` (`mode = rc_enc % 16`, `hi = rc_enc / 16`),
    matching `rt_shim.c:1659-1660`. -/
def decodePairRc (enc : Nat) : Option PairRcPolicy :=
  match enc % 16 with
  | 0 => some .pairNone
  | 1 => some .pairW0Rc
  | 2 => some .pairW1Rc
  | 3 => some .pairBothRc
  | 4 => some .pairTagZero
  | 5 => some .pairTagNz
  | 6 => some (.pairTagEq (Int.ofNat (enc / 16)))
  | _ => none

/-- Predicate for policies encoded inline via `s1_box_pair_rc` (non-taglist, non-negative `tag`). -/
def PairRcPolicy.isInlinePairRc : PairRcPolicy → Prop
  | .pairNone    => True
  | .pairW0Rc    => True
  | .pairW1Rc    => True
  | .pairBothRc  => True
  | .pairTagZero => True
  | .pairTagNz   => True
  | .pairTagEq t => 0 ≤ t
  | .pairTagIn _    => False
  | .pairTagNotin _ => False

theorem decodePairRc_encodePairRc (pol : PairRcPolicy) (hinl : pol.isInlinePairRc) :
    decodePairRc (encodePairRc pol) = some pol := by
  cases pol with
  | pairNone => rfl
  | pairW0Rc => rfl
  | pairW1Rc => rfl
  | pairBothRc => rfl
  | pairTagZero => rfl
  | pairTagNz => rfl
  | pairTagEq t =>
      simp only [PairRcPolicy.isInlinePairRc] at hinl
      simp only [encodePairRc, decodePairRc]
      have hmod : (6 + t.toNat * 16) % 16 = 6 := by omega
      have hdiv : (6 + t.toNat * 16) / 16 = t.toNat := by omega
      rw [hmod, hdiv]
      have hcast : Int.ofNat t.toNat = t := Int.toNat_of_nonneg hinl
      rw [hcast]
      rfl
  | pairTagIn _ => exact False.elim hinl
  | pairTagNotin _ => exact False.elim hinl

/-- BitVec 64 agreement between `(enc &&& 0xF)` / `(enc >>> 4)` and `enc % 16` / `enc / 16`,
    verifying C bit-masking in `rt_shim.c:1659-1660`. -/
theorem bitvec64_pair_enc_roundtrip (t : Nat) (ht : t < 2 ^ 32) :
    let enc : BitVec 64 := BitVec.ofNat 64 (6 + t * 16)
    (enc &&& BitVec.ofNat 64 0xF).toNat = 6 ∧
    (enc >>> 4).toNat = t := by
  have hlt : 6 + t * 16 < 2 ^ 64 := by omega
  constructor
  · rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt]
    have h15 : (0xF : Nat) % 2 ^ 64 = 15 := by decide
    rw [h15]
    have hpow : (15 : Nat) = 2 ^ 4 - 1 := by decide
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [Nat.shiftRight_eq_div_pow]
    omega

/-- Tag-conditioned Perceus RC drop mode emitted for scalarized `(tag, pay)` SSA pairs,
    covering `s1_rc_drop`, `s1_rc_drop_tagged`, and `s1_rc_drop_taglist`. -/
inductive TaggedDropMode where
  | dropNone
  | dropAlways
  | dropTagZero
  | dropTagNz
  | dropTagEq (expectedTag : Tag)
  | dropTagIn (rcTags : List Tag)
  | dropTagNotin (nonRcTags : List Tag)
  deriving Repr, DecidableEq

/-- Evaluates whether `TaggedDropMode` fires an `s1_rc_drop` on the payload word for `tag`. -/
def TaggedDropMode.fires (m : TaggedDropMode) (tag : Tag) : Bool :=
  match m with
  | .dropNone        => false
  | .dropAlways      => true
  | .dropTagZero     => decide (tag = 0)
  | .dropTagNz       => decide (tag ≠ 0)
  | .dropTagEq t     => decide (tag = t)
  | .dropTagIn ts    => tagInList tag ts
  | .dropTagNotin ts => !(tagInList tag ts)

/-- Maps a tagged-union `PairRcPolicy` to its exact scalarized `TaggedDropMode`. -/
def policyToTaggedDropMode : PairRcPolicy → TaggedDropMode
  | .pairNone        => .dropNone
  | .pairW0Rc        => .dropNone
  | .pairW1Rc        => .dropAlways
  | .pairBothRc      => .dropAlways
  | .pairTagZero     => .dropTagZero
  | .pairTagNz       => .dropTagNz
  | .pairTagEq t     => .dropTagEq t
  | .pairTagIn ts    => .dropTagIn ts
  | .pairTagNotin ts => .dropTagNotin ts

/-- Core Policy Equivalence Theorem: for EVERY tagged-union policy (`pol.isTaggedUnionPolicy = true`)
    and EVERY runtime discriminator tag `tag`, the scalarized `TaggedDropMode` fires iff
    `S1_KIND_PAIR`'s `w1IsRc` fires. -/
theorem policyToTaggedDropMode_exact (pol : PairRcPolicy)
    (_ht : pol.isTaggedUnionPolicy = true) (tag : Tag) :
    (policyToTaggedDropMode pol).fires tag = pol.w1IsRc tag := by
  cases pol <;> rfl

/-- Exact `s1_tagged_mode_enc` encoding (`0`, `1`, or `2 + tag * 4`) matching `rc_meta.zed:287-288`. -/
def encodeTaggedMode : TaggedDropMode → Option Nat
  | .dropTagZero => some 0
  | .dropTagNz   => some 1
  | .dropTagEq t => if 0 ≤ t then some (2 + t.toNat * 4) else none
  | _            => none

/-- Exact `s1_tagged_is_rc(tag, mode_enc)` predicate from `rt_shim.c:1346-1354`. -/
def s1TaggedIsRc (tag : Tag) (modeEnc : Nat) : Bool :=
  if modeEnc = 0 then decide (tag = 0)
  else if modeEnc = 1 then decide (tag ≠ 0)
  else decide (tag = Int.ofNat (modeEnc / 4))

/-- Exact equivalence between `TaggedDropMode.fires` and `rt_shim.c`'s `s1_tagged_is_rc`. -/
theorem s1TaggedIsRc_exact (m : TaggedDropMode) (enc : Nat) (tag : Tag)
    (henc : encodeTaggedMode m = some enc) :
    s1TaggedIsRc tag enc = m.fires tag := by
  cases m with
  | dropTagZero =>
      injection henc with h; subst h; rfl
  | dropTagNz =>
      injection henc with h; subst h; rfl
  | dropTagEq t =>
      simp only [encodeTaggedMode] at henc
      split at henc
      · rename_i hnn
        injection henc with h; subst h
        simp only [s1TaggedIsRc, TaggedDropMode.fires]
        have hne0 : ¬ (2 + t.toNat * 4 = 0) := by omega
        have hne1 : ¬ (2 + t.toNat * 4 = 1) := by omega
        have hdiv : (2 + t.toNat * 4) / 4 = t.toNat := by omega
        have hcast : Int.ofNat t.toNat = t := Int.toNat_of_nonneg hnn
        simp only [hne0, hne1, ↓reduceIte, hdiv, hcast]
      · cases henc
  | dropNone => cases henc
  | dropAlways => cases henc
  | dropTagIn _ => cases henc
  | dropTagNotin _ => cases henc

/-! ============================================================================
    Part 2: Perceus RC Heap Model, Pointer Shifting & Exact Drop/Dup Semantics
    ============================================================================ -/

/-- Runtime 64-bit word value: either an immediate scalar word or a heap pointer (`0` = `NULL`). -/
inductive Val where
  | imm (z : Int)
  | ptr (p : Ptr)
  deriving Repr, DecidableEq

/-- Extracts the integer tag from a word (`0` for non-immediate pointers). -/
def Val.asTag : Val → Tag
  | .imm z => z
  | .ptr _ => 0

/-- Heap object stored in a Perceus RC cell. -/
inductive HeapObj where
  | leaf
  | pair (pol : PairRcPolicy) (w0 w1 : Val)
  deriving Repr, DecidableEq

/-- A live heap allocation cell carrying a reference count `rc` and object payload. -/
structure HeapCell where
  rc  : Nat
  obj : HeapObj
  deriving Repr, DecidableEq

/-- Perceus RC heap state with bump allocator `nextPtr` (`≥ 1`), cell map, and
    strict-runtime fault flag (`true` on use-after-free, double-free, or invalid deref). -/
structure Heap where
  cells   : Ptr → Option HeapCell
  nextPtr : Ptr
  fault   : Bool

/-- Empty initial heap (`nextPtr = 1`, reserving `0` for `NULL`, `fault = false`). -/
def Heap.empty : Heap :=
  { cells := fun _ => none, nextPtr := 1, fault := false }

/-- Updates a single heap slot. -/
def Heap.setCell (h : Heap) (p : Ptr) (c : Option HeapCell) : Heap :=
  { h with cells := fun q => if q = p then c else h.cells q }

/-- Marks a runtime fault (use-after-free, double-free, or type/null deref trap). -/
def Heap.setFault (h : Heap) : Heap :=
  { h with fault := true }

/-- Order-preserving pointer injection skipping the eliminated pair address `bp`:
    maps `q < bp` to `q` and `q ≥ bp` to `q + 1`. -/
def shiftUp (bp : Ptr) (q : Ptr) : Ptr :=
  if q < bp then q else q + 1

/-- Left-inverse of `shiftUp bp`. -/
def shiftDown (bp : Ptr) (p : Ptr) : Ptr :=
  if p < bp then p else p - 1

theorem shiftUp_zero {bp : Ptr} (hbp : 1 ≤ bp) : shiftUp bp 0 = 0 := by
  unfold shiftUp Ptr at *
  have hlt : 0 < bp := by omega
  simp only [hlt, ↓reduceIte]

theorem shiftUp_ne_bp (bp q : Ptr) : shiftUp bp q ≠ bp := by
  unfold shiftUp Ptr at *
  split <;> omega

theorem shiftUp_eq_zero_iff {bp q : Ptr} (hbp : 1 ≤ bp) :
    shiftUp bp q = 0 ↔ q = 0 := by
  unfold shiftUp Ptr at *
  split <;> omega

theorem shiftUp_injective (bp : Ptr) {q1 q2 : Ptr}
    (h : shiftUp bp q1 = shiftUp bp q2) : q1 = q2 := by
  unfold shiftUp Ptr at *
  split at h <;> split at h <;> omega

theorem shiftUp_eq_self_of_lt {bp q : Ptr} (hlt : q < bp) : shiftUp bp q = q := by
  unfold shiftUp
  simp only [hlt, ↓reduceIte]

theorem shiftUp_eq_succ_of_le {bp q : Ptr} (hle : bp ≤ q) : shiftUp bp q = q + 1 := by
  unfold shiftUp Ptr at *
  have hnot : ¬ (q < bp) := by omega
  simp only [hnot, ↓reduceIte]

theorem shiftDown_shiftUp (bp q : Ptr) : shiftDown bp (shiftUp bp q) = q := by
  unfold shiftDown shiftUp Ptr at *
  by_cases h : q < bp
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have h2 : ¬ (q + 1 < bp) := by omega
    simp only [h2, ↓reduceIte]
    omega

theorem shiftUp_shiftDown {bp p : Ptr} (hne : p ≠ bp) :
    shiftUp bp (shiftDown bp p) = p := by
  unfold shiftUp shiftDown Ptr at *
  by_cases h : p < bp
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have h2 : ¬ (p - 1 < bp) := by omega
    simp only [h2, ↓reduceIte]
    omega

/-- Lifts a scalarized runtime value into the boxed heap's pointer space via `shiftUp bp`. -/
def Val.lift (bp : Ptr) : Val → Val
  | .imm z => .imm z
  | .ptr q => .ptr (shiftUp bp q)

/-- Lifts a heap object into the boxed heap's pointer space. -/
def HeapObj.lift (bp : Ptr) : HeapObj → HeapObj
  | .leaf          => .leaf
  | .pair pol w0 w1 => .pair pol (w0.lift bp) (w1.lift bp)

/-- Lifts a heap cell into the boxed heap's pointer space (preserving `rc` identically). -/
def HeapCell.lift (bp : Ptr) (c : HeapCell) : HeapCell :=
  { rc := c.rc, obj := c.obj.lift bp }

theorem Val.asTag_lift (bp : Ptr) (v : Val) : (v.lift bp).asTag = v.asTag := by
  cases v <;> rfl

theorem Val.lift_eq_self_of_lt {bp : Ptr} {v : Val}
    (hv : match v with | .imm _ => True | .ptr q => q < bp) :
    v.lift bp = v := by
  cases v with
  | imm _ => rfl
  | ptr q =>
      simp only [Val.lift]
      rw [shiftUp_eq_self_of_lt hv]

theorem HeapObj.lift_eq_self_of_lt {bp : Ptr} {o : HeapObj}
    (ho : match o with
          | .leaf => True
          | .pair _ w0 w1 =>
              (match w0 with | .imm _ => True | .ptr q => q < bp) ∧
              (match w1 with | .imm _ => True | .ptr q => q < bp)) :
    o.lift bp = o := by
  cases o with
  | leaf => rfl
  | pair pol w0 w1 =>
      simp only [HeapObj.lift]
      rw [Val.lift_eq_self_of_lt ho.1, Val.lift_eq_self_of_lt ho.2]

theorem HeapCell.lift_eq_self_of_lt {bp : Ptr} {c : HeapCell}
    (hc : match c.obj with
          | .leaf => True
          | .pair _ w0 w1 =>
              (match w0 with | .imm _ => True | .ptr q => q < bp) ∧
              (match w1 with | .imm _ => True | .ptr q => q < bp)) :
    c.lift bp = c := by
  cases c with
  | mk rc obj =>
      simp only [HeapCell.lift]
      rw [HeapObj.lift_eq_self_of_lt hc]

/-- Allocates a fresh Perceus leaf object with `rc = 1` at `h.nextPtr`. -/
def allocLeaf (h : Heap) : Heap × Ptr :=
  let p := h.nextPtr
  ({ cells := fun q => if q = p then some { rc := 1, obj := .leaf } else h.cells q
   , nextPtr := p + 1
   , fault := h.fault }, p)

/-- Allocates a fresh `S1_KIND_PAIR` heap object (`s1_box_pair_rc`) with `rc = 1` at `h.nextPtr`. -/
def allocPair (h : Heap) (pol : PairRcPolicy) (w0 w1 : Val) : Heap × Ptr :=
  let p := h.nextPtr
  ({ cells := fun q => if q = p then some { rc := 1, obj := .pair pol w0 w1 } else h.cells q
   , nextPtr := p + 1
   , fault := h.fault }, p)

/-- Perceus `s1_rc_dup(v)`: no-op on immediates and `NULL` (`0`), increments `rc` on live
    heap objects, traps (`fault := true`) on freed/dangling pointers. -/
def rcDupVal (h : Heap) (v : Val) : Heap :=
  match v with
  | .imm _ => h
  | .ptr p =>
      if p = 0 then h
      else
        match h.cells p with
        | none => h.setFault
        | some c =>
            if c.rc = 0 then h.setFault
            else h.setCell p (some { c with rc := c.rc + 1 })

/-- Perceus `s1_rc_drop(v)` with structural recursion depth `fuel`:
    no-op on immediates and `NULL` (`0`), decrements `rc` on live objects, frees on `rc = 1 → 0`,
    and for `S1_KIND_PAIR` recursively drops `w0` iff `pol.w0IsRc` and `w1` iff `pol.w1IsRc w0.asTag`.
    Traps (`fault := true`) on double-free / dangling pointer. -/
def rcDropVal : Nat → Heap → Val → Heap
  | 0, h, _ => h
  | fuel + 1, h, v =>
      match v with
      | .imm _ => h
      | .ptr p =>
          if p = 0 then h
          else
            match h.cells p with
            | none => h.setFault
            | some c =>
                if c.rc = 0 then h.setFault
                else if c.rc = 1 then
                  let h1 := h.setCell p none
                  match c.obj with
                  | .leaf => h1
                  | .pair pol w0 w1 =>
                      let h2 := if pol.w0IsRc then rcDropVal fuel h1 w0 else h1
                      if pol.w1IsRc w0.asTag then rcDropVal fuel h2 w1 else h2
                else
                  h.setCell p (some { c with rc := c.rc - 1 })

/-- Tag-conditioned Perceus drop (`s1_rc_drop_tagged` / `s1_rc_drop_taglist`) for a scalarized
    `(tagVal, payVal)` register pair: drops `payVal` iff `mode.fires tagVal.asTag = true`. -/
def rcDropTagged (fuel : Nat) (h : Heap) (mode : TaggedDropMode) (tagVal payVal : Val) : Heap :=
  if mode.fires tagVal.asTag then rcDropVal fuel h payVal else h

/-! ============================================================================
    Part 3: Heap Bisimulation (`HeapRel`), Well-Formedness (`HeapWf`) & Commutation
    ============================================================================ -/

/-- Well-formedness of a runtime value relative to `bound`: every pointer is `< bound`. -/
def ValBound (bound : Ptr) : Val → Prop
  | .imm _ => True
  | .ptr p => p < bound

/-- Well-formedness of a heap object relative to `bound`. -/
def HeapObjBound (bound : Ptr) : HeapObj → Prop
  | .leaf          => True
  | .pair _ w0 w1  => ValBound bound w0 ∧ ValBound bound w1

/-- Well-formedness of a heap: `nextPtr ≥ 1`, all addresses `≥ nextPtr` are empty,
    and every live cell's internal pointers are `< nextPtr`. -/
structure HeapWf (h : Heap) : Prop where
  nextPos   : 1 ≤ h.nextPtr
  freshNone : ∀ p, h.nextPtr ≤ p → h.cells p = none
  objBound  : ∀ p c, h.cells p = some c → HeapObjBound h.nextPtr c.obj

theorem HeapWf.empty : HeapWf Heap.empty :=
  { nextPos := by decide
  , freshNone := fun _ _ => rfl
  , objBound := fun _ _ h => by cases h }

theorem ValBound.mono {b1 b2 : Ptr} {v : Val} (hle : b1 ≤ b2) (hv : ValBound b1 v) :
    ValBound b2 v := by
  cases v with
  | imm _ => trivial
  | ptr p => exact Nat.lt_of_lt_of_le hv hle

theorem HeapObjBound.mono {b1 b2 : Ptr} {o : HeapObj} (hle : b1 ≤ b2) (ho : HeapObjBound b1 o) :
    HeapObjBound b2 o := by
  cases o with
  | leaf => trivial
  | pair _ w0 w1 => exact ⟨ho.1.mono hle, ho.2.mono hle⟩

/-- Core Heap Bisimulation `HeapRel bp live pol w0 w1 hB hS`:
    Relates a boxed heap `hB` (which allocated the eliminated `S1_KIND_PAIR` at `bp`) and
    a scalarized heap `hS` (which never allocated `bp`):
    - Identical fault status (`hB.fault = hS.fault`)
    - Exact 1-allocation offset (`hB.nextPtr = hS.nextPtr + 1`, with `1 ≤ bp ≤ hS.nextPtr`)
    - Exact cell-by-cell isomorphism via `shiftUp bp` for all non-eliminated addresses
    - Exact state of the eliminated slot `bp` (`rc = 1` with lifted `(w0, w1)` while `live`,
      `none` once dropped). -/
structure HeapRel (bp : Ptr) (live : Bool) (pol : PairRcPolicy) (w0 w1 : Val)
    (hB hS : Heap) : Prop where
  bpPos    : 1 ≤ bp
  bpLeNext : bp ≤ hS.nextPtr
  nextEq   : hB.nextPtr = hS.nextPtr + 1
  faultEq  : hB.fault = hS.fault
  cellsEq  : ∀ q, hB.cells (shiftUp bp q) = (hS.cells q).map (HeapCell.lift bp)
  bpCell   : hB.cells bp =
               if live then some { rc := 1, obj := .pair pol (w0.lift bp) (w1.lift bp) }
               else none

/-- Every pointer `p` in `hB` that is `≠ bp` is in the image of `shiftUp bp`. -/
theorem HeapRel.cell_other {bp : Ptr} {live : Bool} {pol : PairRcPolicy} {w0 w1 : Val}
    {hB hS : Heap} (hr : HeapRel bp live pol w0 w1 hB hS) {p : Ptr} (hne : p ≠ bp) :
    hB.cells p = (hS.cells (shiftDown bp p)).map (HeapCell.lift bp) := by
  have h := hr.cellsEq (shiftDown bp p)
  rw [shiftUp_shiftDown hne] at h
  exact h

/-- Setting `fault := true` on both heaps preserves `HeapRel`. -/
theorem HeapRel.setFault {bp : Ptr} {live : Bool} {pol : PairRcPolicy} {w0 w1 : Val}
    {hB hS : Heap} (hr : HeapRel bp live pol w0 w1 hB hS) :
    HeapRel bp live pol w0 w1 hB.setFault hS.setFault :=
  { bpPos    := hr.bpPos
  , bpLeNext := hr.bpLeNext
  , nextEq   := hr.nextEq
  , faultEq  := rfl
  , cellsEq  := hr.cellsEq
  , bpCell   := hr.bpCell }

/-- Updating a corresponding cell `(shiftUp bp p, p)` preserves `HeapRel`. -/
theorem HeapRel.setCell {bp : Ptr} {live : Bool} {pol : PairRcPolicy} {w0 w1 : Val}
    {hB hS : Heap} (hr : HeapRel bp live pol w0 w1 hB hS) (p : Ptr) (c : Option HeapCell) :
    HeapRel bp live pol w0 w1
      (hB.setCell (shiftUp bp p) (c.map (HeapCell.lift bp)))
      (hS.setCell p c) := by
  refine
    { bpPos    := hr.bpPos
    , bpLeNext := hr.bpLeNext
    , nextEq   := hr.nextEq
    , faultEq  := hr.faultEq
    , cellsEq  := ?_
    , bpCell   := ?_ }
  · intro q
    simp only [Heap.setCell]
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte]
    · have hne : shiftUp bp q ≠ shiftUp bp p := fun h => hqp (shiftUp_injective bp h)
      simp only [hqp, hne, ↓reduceIte]
      exact hr.cellsEq q
  · simp only [Heap.setCell]
    have hne : bp ≠ shiftUp bp p := (shiftUp_ne_bp bp p).symm
    simp only [hne, ↓reduceIte]
    exact hr.bpCell

/-- Allocating a fresh leaf object on both heaps preserves `HeapRel` and returns
    `shiftUp bp`-related pointers. -/
theorem allocLeaf_preserves_HeapRel {bp : Ptr} {live : Bool} {pol : PairRcPolicy} {w0 w1 : Val}
    {hB hS : Heap} (hr : HeapRel bp live pol w0 w1 hB hS) :
    let (hB', pB) := allocLeaf hB
    let (hS', pS) := allocLeaf hS
    pB = shiftUp bp pS ∧ HeapRel bp live pol w0 w1 hB' hS' := by
  simp only [allocLeaf]
  have hp : hB.nextPtr = shiftUp bp hS.nextPtr := by
    rw [hr.nextEq, shiftUp_eq_succ_of_le hr.bpLeNext]
  refine ⟨hp, ?_⟩
  refine
    { bpPos    := hr.bpPos
    , bpLeNext := Nat.le_succ_of_le hr.bpLeNext
    , nextEq   := by dsimp only; have := hr.nextEq; unfold Ptr at *; omega
    , faultEq  := hr.faultEq
    , cellsEq  := ?_
    , bpCell   := ?_ }
  · intro q
    by_cases hq : q = hS.nextPtr
    · subst hq
      rw [hp]
      simp only [↓reduceIte, Option.map_some, HeapCell.lift, HeapObj.lift]
    · have hne : shiftUp bp q ≠ hB.nextPtr := by
        rw [hp]; exact fun h => hq (shiftUp_injective bp h)
      simp only [hq, hne, ↓reduceIte]
      exact hr.cellsEq q
  · have hne : bp ≠ hB.nextPtr := by
      have h1 := hr.bpLeNext
      have h2 := hr.nextEq
      unfold Ptr at *
      omega
    simp only [hne, ↓reduceIte]
    exact hr.bpCell

/-- Allocating another (non-eliminated) `S1_KIND_PAIR` on both heaps preserves `HeapRel`
    and returns `shiftUp bp`-related pointers. -/
theorem allocPair_preserves_HeapRel {bp : Ptr} {live : Bool} {pol : PairRcPolicy} {w0 w1 : Val}
    {hB hS : Heap} (hr : HeapRel bp live pol w0 w1 hB hS)
    (pol' : PairRcPolicy) (a b : Val) :
    let (hB', pB) := allocPair hB pol' (a.lift bp) (b.lift bp)
    let (hS', pS) := allocPair hS pol' a b
    pB = shiftUp bp pS ∧ HeapRel bp live pol w0 w1 hB' hS' := by
  simp only [allocPair]
  have hp : hB.nextPtr = shiftUp bp hS.nextPtr := by
    rw [hr.nextEq, shiftUp_eq_succ_of_le hr.bpLeNext]
  refine ⟨hp, ?_⟩
  refine
    { bpPos    := hr.bpPos
    , bpLeNext := Nat.le_succ_of_le hr.bpLeNext
    , nextEq   := by dsimp only; have := hr.nextEq; unfold Ptr at *; omega
    , faultEq  := hr.faultEq
    , cellsEq  := ?_
    , bpCell   := ?_ }
  · intro q
    by_cases hq : q = hS.nextPtr
    · subst hq
      rw [hp]
      simp only [↓reduceIte, Option.map_some, HeapCell.lift, HeapObj.lift]
    · have hne : shiftUp bp q ≠ hB.nextPtr := by
        rw [hp]; exact fun h => hq (shiftUp_injective bp h)
      simp only [hq, hne, ↓reduceIte]
      exact hr.cellsEq q
  · have hne : bp ≠ hB.nextPtr := by
      have h1 := hr.bpLeNext
      have h2 := hr.nextEq
      unfold Ptr at *
      omega
    simp only [hne, ↓reduceIte]
    exact hr.bpCell

/-- `rcDupVal` on any lifted value commutes with `HeapRel`. -/
theorem rcDupVal_preserves_HeapRel {bp : Ptr} {live : Bool} {pol : PairRcPolicy} {w0 w1 : Val}
    {hB hS : Heap} (hr : HeapRel bp live pol w0 w1 hB hS) (v : Val) :
    HeapRel bp live pol w0 w1 (rcDupVal hB (v.lift bp)) (rcDupVal hS v) := by
  cases v with
  | imm _ => exact hr
  | ptr q =>
      simp only [Val.lift, rcDupVal]
      by_cases hq0 : q = 0
      · subst hq0
        rw [shiftUp_zero hr.bpPos]
        exact hr
      · have hne0 : shiftUp bp q ≠ 0 := by
          intro h; exact hq0 ((shiftUp_eq_zero_iff hr.bpPos).mp h)
        simp only [hq0, hne0, ↓reduceIte]
        rw [hr.cellsEq q]
        cases hcell : hS.cells q with
        | none =>
            simp only [Option.map_none]
            exact hr.setFault
        | some c =>
            simp only [Option.map_some, HeapCell.lift]
            by_cases hrc0 : c.rc = 0
            · simp only [hrc0, ↓reduceIte]
              exact hr.setFault
            · simp only [hrc0, ↓reduceIte]
              have hset := hr.setCell q (some { c with rc := c.rc + 1 })
              simp only [Option.map_some, HeapCell.lift] at hset
              exact hset

/-- `rcDropVal` on any lifted value commutes with `HeapRel` at every recursion depth `fuel`. -/
theorem rcDropVal_preserves_HeapRel (fuel : Nat) {bp : Ptr} {live : Bool} {pol : PairRcPolicy}
    {w0 w1 : Val} {hB hS : Heap} (hr : HeapRel bp live pol w0 w1 hB hS) (v : Val) :
    HeapRel bp live pol w0 w1 (rcDropVal fuel hB (v.lift bp)) (rcDropVal fuel hS v) := by
  induction fuel generalizing hB hS v with
  | zero => exact hr
  | succ fuel ih =>
      cases v with
      | imm _ => exact hr
      | ptr q =>
          simp only [Val.lift, rcDropVal]
          by_cases hq0 : q = 0
          · subst hq0
            rw [shiftUp_zero hr.bpPos]
            exact hr
          · have hne0 : shiftUp bp q ≠ 0 := by
              intro h; exact hq0 ((shiftUp_eq_zero_iff hr.bpPos).mp h)
            simp only [hq0, hne0, ↓reduceIte]
            rw [hr.cellsEq q]
            cases hcell : hS.cells q with
            | none =>
                simp only [Option.map_none]
                exact hr.setFault
            | some c =>
                simp only [Option.map_some, HeapCell.lift]
                by_cases hrc0 : c.rc = 0
                · simp only [hrc0, ↓reduceIte]
                  exact hr.setFault
                · simp only [hrc0, ↓reduceIte]
                  by_cases hrc1 : c.rc = 1
                  · simp only [hrc1, ↓reduceIte]
                    have hfree := hr.setCell q none
                    simp only [Option.map_none] at hfree
                    cases c.obj with
                    | leaf =>
                        simp only [HeapObj.lift]
                        exact hfree
                    | pair pol' a' b' =>
                        simp only [HeapObj.lift]
                        have hstep1 : HeapRel bp live pol w0 w1
                            (if pol'.w0IsRc then rcDropVal fuel (hB.setCell (shiftUp bp q) none) (a'.lift bp)
                             else hB.setCell (shiftUp bp q) none)
                            (if pol'.w0IsRc then rcDropVal fuel (hS.setCell q none) a'
                             else hS.setCell q none) := by
                          cases pol'.w0IsRc
                          · exact hfree
                          · exact ih hfree a'
                        rw [Val.asTag_lift]
                        cases pol'.w1IsRc a'.asTag
                        · exact hstep1
                        · exact ih hstep1 b'
                  · simp only [hrc1, ↓reduceIte]
                    have hdec := hr.setCell q (some { c with rc := c.rc - 1 })
                    simp only [Option.map_some, HeapCell.lift] at hdec
                    exact hdec

/-- `rcDropTagged` on any lifted pair `(tagV, payV)` commutes with `HeapRel`. -/
theorem rcDropTagged_preserves_HeapRel (fuel : Nat) {bp : Ptr} {live : Bool} {pol : PairRcPolicy}
    {w0 w1 : Val} {hB hS : Heap} (hr : HeapRel bp live pol w0 w1 hB hS)
    (mode : TaggedDropMode) (tagV payV : Val) :
    HeapRel bp live pol w0 w1
      (rcDropTagged fuel hB mode (tagV.lift bp) (payV.lift bp))
      (rcDropTagged fuel hS mode tagV payV) := by
  simp only [rcDropTagged, Val.asTag_lift]
  cases mode.fires tagV.asTag
  · exact hr
  · exact rcDropVal_preserves_HeapRel fuel hr payV

/-- Establishing `HeapRel` at the eliminated `s1_box_pair_rc` site:
    from any well-formed heap `h` and bounded `(w0, w1)`, allocating `S1_KIND_PAIR` on the
    boxed side while keeping `h` unchanged on the scalarized side establishes
    `HeapRel bp true pol w0 w1 hB h` with `bp = h.nextPtr`. -/
theorem boxPair_establishes_HeapRel {h : Heap} (hwf : HeapWf h)
    (pol : PairRcPolicy) {w0 w1 : Val}
    (hw0 : ValBound h.nextPtr w0) (hw1 : ValBound h.nextPtr w1) :
    let (hB, bp) := allocPair h pol w0 w1
    bp = h.nextPtr ∧ HeapRel bp true pol w0 w1 hB h := by
  refine ⟨rfl, ?_⟩
  refine
    { bpPos    := hwf.nextPos
    , bpLeNext := Nat.le_refl _
    , nextEq   := rfl
    , faultEq  := rfl
    , cellsEq  := ?_
    , bpCell   := ?_ }
  · intro q
    by_cases hlt : q < h.nextPtr
    · rw [shiftUp_eq_self_of_lt hlt]
      have hne : q ≠ h.nextPtr := Nat.ne_of_lt hlt
      simp only [hne, ↓reduceIte]
      cases hcell : h.cells q with
      | none => rfl
      | some c =>
          simp only [Option.map_some]
          have hbound := hwf.objBound q c hcell
          rw [HeapCell.lift_eq_self_of_lt hbound]
    · have hge : h.nextPtr ≤ q := by unfold Ptr at *; omega
      rw [shiftUp_eq_succ_of_le hge]
      have hne : q + 1 ≠ h.nextPtr := by unfold Ptr at *; omega
      simp only [hne, ↓reduceIte]
      rw [hwf.freshNone q hge, hwf.freshNone (q + 1) (by unfold Ptr at *; omega)]
      rfl
  · simp only [↓reduceIte]
    rw [Val.lift_eq_self_of_lt hw0, Val.lift_eq_self_of_lt hw1]

/-- Key Drop-Commutation Theorem:
    Dropping the live eliminated `S1_KIND_PAIR` box `bp` in `hB` (via `rcDropVal (fuel + 1)`)
    produces a heap bisimilar (with `live := false`) to executing `rcDropTagged fuel` with
    `policyToTaggedDropMode pol` on `(w0, w1)` in `hS`! -/
theorem dropBox_vs_dropTagged_preserves_HeapRel (fuel : Nat) {bp : Ptr} {pol : PairRcPolicy}
    {w0 w1 : Val} {hB hS : Heap}
    (htag : pol.isTaggedUnionPolicy = true)
    (hr : HeapRel bp true pol w0 w1 hB hS) :
    HeapRel bp false pol w0 w1
      (rcDropVal (fuel + 1) hB (.ptr bp))
      (rcDropTagged fuel hS (policyToTaggedDropMode pol) w0 w1) := by
  have hbp0 : bp ≠ 0 := by have := hr.bpPos; unfold Ptr at *; omega
  have hw0false : pol.w0IsRc = false := (isTaggedUnionPolicy_iff_w0IsRc_false pol).mp htag
  simp only [rcDropVal, hbp0, ↓reduceIte]
  rw [hr.bpCell]
  simp only [↓reduceIte, hw0false, Bool.false_eq_true, Val.asTag_lift]
  have hfreed : HeapRel bp false pol w0 w1 (hB.setCell bp none) hS :=
    { bpPos    := hr.bpPos
    , bpLeNext := hr.bpLeNext
    , nextEq   := hr.nextEq
    , faultEq  := hr.faultEq
    , cellsEq  := fun q => by
        simp only [Heap.setCell]
        have hne : shiftUp bp q ≠ bp := shiftUp_ne_bp bp q
        simp only [hne, ↓reduceIte]
        exact hr.cellsEq q
    , bpCell   := by simp only [Heap.setCell, ↓reduceIte, Bool.false_eq_true] }
  simp only [rcDropTagged]
  rw [policyToTaggedDropMode_exact pol htag w0.asTag]
  cases pol.w1IsRc w0.asTag
  · exact hfreed
  · exact rcDropVal_preserves_HeapRel fuel hfreed w1

/-! ============================================================================
    Part 4: Structured SSA IR with Tag-Dispatch Branching & Scalarization Pass
    ============================================================================ -/

/-- Structured Stage-1 SSA IR statements modeling scalar ops, leaf allocation,
    `s1_box_pair_rc`, field loads (`[box + 0]`, `[box + 8]`), Perceus `dup`/`drop`,
    tag-conditioned `s1_rc_drop_tagged`, and tag-dispatch conditional branches. -/
inductive Stmt where
  | constImm (dst : Reg) (z : Int)
  | addImm (dst : Reg) (a b : Reg)
  | copyReg (dst : Reg) (src : Reg)
  | allocLeaf (dst : Reg)
  | boxPair (dst : Reg) (tagR payR : Reg) (pol : PairRcPolicy)
  | loadTag (dst : Reg) (boxR : Reg)
  | loadPay (dst : Reg) (boxR : Reg)
  | rcDup (r : Reg)
  | rcDrop (r : Reg)
  | rcDropTagged (tagR payR : Reg) (mode : TaggedDropMode)
  | ifTagEq (tagR : Reg) (expected : Tag) (thenBranch elseBranch : List Stmt)

/-- Concrete execution state: SSA register file + Perceus RC heap. -/
structure State where
  regs : Reg → Val
  heap : Heap

/-- Initial empty state (`regs` zeroed to `.imm 0`, empty heap). -/
def State.empty : State :=
  { regs := fun _ => .imm 0, heap := Heap.empty }

/-- Writes `v` into register `dst`. -/
def State.setReg (st : State) (dst : Reg) (v : Val) : State :=
  { st with regs := fun r => if r = dst then v else st.regs r }

/-- Loads word 0 (`tag`) from a boxed `S1_KIND_PAIR` pointer; traps on non-pair or freed pointer. -/
def loadPairWord0 (h : Heap) (v : Val) : Heap × Val :=
  match v with
  | .imm _ => (h.setFault, .imm 0)
  | .ptr p =>
      if p = 0 then (h.setFault, .imm 0)
      else
        match h.cells p with
        | some { rc := rc, obj := .pair _ w0 _ } =>
            if rc = 0 then (h.setFault, .imm 0) else (h, w0)
        | _ => (h.setFault, .imm 0)

/-- Loads word 1 (`pay`) from a boxed `S1_KIND_PAIR` pointer; traps on non-pair or freed pointer. -/
def loadPairWord1 (h : Heap) (v : Val) : Heap × Val :=
  match v with
  | .imm _ => (h.setFault, .imm 0)
  | .ptr p =>
      if p = 0 then (h.setFault, .imm 0)
      else
        match h.cells p with
        | some { rc := rc, obj := .pair _ _ w1 } =>
            if rc = 0 then (h.setFault, .imm 0) else (h, w1)
        | _ => (h.setFault, .imm 0)

/- Mutual structural operational semantics for `Stmt` and `List Stmt`.
    `fuel` bounds nested pair RC drop depth (`rcDrop` passes `fuel + 1`, `rcDropTagged` passes `fuel`). -/
mutual
  def evalStmt (fuel : Nat) (st : State) : Stmt → State
    | .constImm dst z =>
        st.setReg dst (.imm z)
    | .addImm dst a b =>
        match st.regs a, st.regs b with
        | .imm x, .imm y => st.setReg dst (.imm (x + y))
        | _, _           => { st with heap := st.heap.setFault }
    | .copyReg dst src =>
        st.setReg dst (st.regs src)
    | .allocLeaf dst =>
        let (h', p) := allocLeaf st.heap
        { regs := fun r => if r = dst then .ptr p else st.regs r, heap := h' }
    | .boxPair dst tagR payR pol =>
        let (h', p) := allocPair st.heap pol (st.regs tagR) (st.regs payR)
        { regs := fun r => if r = dst then .ptr p else st.regs r, heap := h' }
    | .loadTag dst boxR =>
        let (h', v) := loadPairWord0 st.heap (st.regs boxR)
        { regs := fun r => if r = dst then v else st.regs r, heap := h' }
    | .loadPay dst boxR =>
        let (h', v) := loadPairWord1 st.heap (st.regs boxR)
        { regs := fun r => if r = dst then v else st.regs r, heap := h' }
    | .rcDup r =>
        { st with heap := rcDupVal st.heap (st.regs r) }
    | .rcDrop r =>
        { st with heap := rcDropVal (fuel + 1) st.heap (st.regs r) }
    | .rcDropTagged tagR payR mode =>
        { st with heap := rcDropTagged fuel st.heap mode (st.regs tagR) (st.regs payR) }
    | .ifTagEq tagR expected tb eb =>
        if (st.regs tagR).asTag = expected then
          evalStmts fuel st tb
        else
          evalStmts fuel st eb

  def evalStmts (fuel : Nat) (st : State) : List Stmt → State
    | [] => st
    | s :: rest => evalStmts fuel (evalStmt fuel st s) rest
end

/- Checks that register `r` is neither read nor written anywhere in `Stmt` / `List Stmt`
    (freshness check for scalarized SSA register pair `sTag`, `sPay`). -/
mutual
  def regUnusedInStmt (r : Reg) : Stmt → Bool
    | .constImm dst _ => decide (dst ≠ r)
    | .addImm dst a b => decide (dst ≠ r) && decide (a ≠ r) && decide (b ≠ r)
    | .copyReg dst src => decide (dst ≠ r) && decide (src ≠ r)
    | .allocLeaf dst => decide (dst ≠ r)
    | .boxPair dst tagR payR _ => decide (dst ≠ r) && decide (tagR ≠ r) && decide (payR ≠ r)
    | .loadTag dst boxR => decide (dst ≠ r) && decide (boxR ≠ r)
    | .loadPay dst boxR => decide (dst ≠ r) && decide (boxR ≠ r)
    | .rcDup x => decide (x ≠ r)
    | .rcDrop x => decide (x ≠ r)
    | .rcDropTagged tagR payR _ => decide (tagR ≠ r) && decide (payR ≠ r)
    | .ifTagEq tagR _ tb eb =>
        decide (tagR ≠ r) && regUnusedInStmts r tb && regUnusedInStmts r eb

  def regUnusedInStmts (r : Reg) : List Stmt → Bool
    | [] => true
    | s :: rest => regUnusedInStmt r s && regUnusedInStmts r rest
end

/- Fail-closed static escape, no-dup, and linear-liveness analyzer for `boxR`:
    Given incoming liveness `live : Bool` of `boxR`, returns `some live'` iff:
    - `boxR` is never overwritten (SSA discipline),
    - `boxR` never escapes into arithmetic, copies, other `boxPair`s, `rcDropTagged`, or branches,
    - `boxR` is never `rcDup`'d (uniquely owned `rc = 1`),
    - `loadTag`/`loadPay` on `boxR` occur ONLY while `live = true` (no use-after-drop),
    - `rcDrop boxR` occurs ONLY while `live = true` (no double-drop), transitioning `live` to `false`,
    - Both arms of `ifTagEq` agree on post-branch liveness (exact CFG join invariant). -/
mutual
  def analyzeStmt (boxR : Reg) (live : Bool) : Stmt → Option Bool
    | .constImm dst _ =>
        if dst = boxR then none else some live
    | .addImm dst a b =>
        if dst = boxR || a = boxR || b = boxR then none else some live
    | .copyReg dst src =>
        if dst = boxR || src = boxR then none else some live
    | .allocLeaf dst =>
        if dst = boxR then none else some live
    | .boxPair dst tagR payR _ =>
        if dst = boxR || tagR = boxR || payR = boxR then none else some live
    | .loadTag dst bR =>
        if dst = boxR then none
        else if bR = boxR then (if live then some true else none)
        else some live
    | .loadPay dst bR =>
        if dst = boxR then none
        else if bR = boxR then (if live then some true else none)
        else some live
    | .rcDup r =>
        if r = boxR then none else some live
    | .rcDrop r =>
        if r = boxR then (if live then some false else none)
        else some live
    | .rcDropTagged tagR payR _ =>
        if tagR = boxR || payR = boxR then none else some live
    | .ifTagEq tagR _ tb eb =>
        if tagR = boxR then none
        else
          match analyzeStmts boxR live tb, analyzeStmts boxR live eb with
          | some lt, some le => if lt = le then some lt else none
          | _, _ => none

  def analyzeStmts (boxR : Reg) (live : Bool) : List Stmt → Option Bool
    | [] => some live
    | s :: rest =>
        match analyzeStmt boxR live s with
        | none => none
        | some live' => analyzeStmts boxR live' rest
end

/- Scalarization rewrite over the tail following `boxPair boxR tagR payR pol`:
    replaces `loadTag dst boxR` with `copyReg dst sTag`, `loadPay dst boxR` with
    `copyReg dst sPay`, and `rcDrop boxR` with `rcDropTagged sTag sPay (policyToTaggedDropMode pol)`. -/
mutual
  def scalarizeStmt (boxR sTag sPay : Reg) (pol : PairRcPolicy) : Stmt → Stmt
    | .loadTag dst bR =>
        if bR = boxR then .copyReg dst sTag else .loadTag dst bR
    | .loadPay dst bR =>
        if bR = boxR then .copyReg dst sPay else .loadPay dst bR
    | .rcDrop r =>
        if r = boxR then .rcDropTagged sTag sPay (policyToTaggedDropMode pol)
        else .rcDrop r
    | .ifTagEq tagR expected tb eb =>
        .ifTagEq tagR expected
          (scalarizeStmts boxR sTag sPay pol tb)
          (scalarizeStmts boxR sTag sPay pol eb)
    | s => s

  def scalarizeStmts (boxR sTag sPay : Reg) (pol : PairRcPolicy) : List Stmt → List Stmt
    | [] => []
    | s :: rest => scalarizeStmt boxR sTag sPay pol s :: scalarizeStmts boxR sTag sPay pol rest
end

/-- Full guarded scalarization pass on `boxPair boxR tagR payR pol :: rest`:
    Checks all preconditions (tagged-union policy, fresh distinct `sTag`/`sPay`,
    non-escaping / no-dup / linear-liveness analysis) and emits the zero-allocation
    SSA register-pair program. Fails closed to the original program if any check fails. -/
def canScalarizeBoxPair (boxR sTag sPay : Reg) (pol : PairRcPolicy) (rest : List Stmt) : Bool :=
  pol.isTaggedUnionPolicy &&
  decide (sTag ≠ sPay) &&
  decide (sTag ≠ boxR) &&
  decide (sPay ≠ boxR) &&
  regUnusedInStmts sTag rest &&
  regUnusedInStmts sPay rest &&
  (analyzeStmts boxR true rest).isSome

def scalarizeBoxPair (boxR tagR payR sTag sPay : Reg) (pol : PairRcPolicy)
    (rest : List Stmt) : List Stmt :=
  if canScalarizeBoxPair boxR sTag sPay pol rest then
    .copyReg sTag tagR :: .copyReg sPay payR :: scalarizeStmts boxR sTag sPay pol rest
  else
    .boxPair boxR tagR payR pol :: rest

/-! ============================================================================
    Part 5: End-to-End Simulation Soundness & Zero-Allocation / Exact-RC Proofs
    ============================================================================ -/

/-- State bisimulation `StateRel bp boxR sTag sPay live pol w0 w1 stB stS`:
    - Heaps satisfy `HeapRel bp live pol w0 w1 stB.heap stS.heap`
    - Boxed register `boxR` holds `.ptr bp`
    - Scalarized registers `sTag`, `sPay` hold `w0`, `w1`
    - Every other register `r` (`r ≠ boxR`, `r ≠ sTag`, `r ≠ sPay`) satisfies
      `stB.regs r = (stS.regs r).lift bp`. -/
structure StateRel (bp : Ptr) (boxR sTag sPay : Reg) (live : Bool) (pol : PairRcPolicy)
    (w0 w1 : Val) (stB stS : State) : Prop where
  heapRel : HeapRel bp live pol w0 w1 stB.heap stS.heap
  boxReg  : stB.regs boxR = .ptr bp
  sTagReg : stS.regs sTag = w0
  sPayReg : stS.regs sPay = w1
  regsEq  : ∀ r, r ≠ boxR → r ≠ sTag → r ≠ sPay → stB.regs r = (stS.regs r).lift bp

/-- Helper: setting a non-`boxR`, non-`sTag`, non-`sPay` register to lifted values preserves `StateRel`. -/
theorem StateRel.setReg_other {bp : Ptr} {boxR sTag sPay : Reg} {live : Bool}
    {pol : PairRcPolicy} {w0 w1 : Val} {stB stS : State}
    (hsr : StateRel bp boxR sTag sPay live pol w0 w1 stB stS)
    {dst : Reg} (hdb : dst ≠ boxR) (hdt : dst ≠ sTag) (hdp : dst ≠ sPay) (v : Val) :
    StateRel bp boxR sTag sPay live pol w0 w1
      (stB.setReg dst (v.lift bp)) (stS.setReg dst v) := by
  refine
    { heapRel := hsr.heapRel
    , boxReg  := by simp only [State.setReg, Ne.symm hdb, ↓reduceIte]; exact hsr.boxReg
    , sTagReg := by simp only [State.setReg, hdt.symm, ↓reduceIte]; exact hsr.sTagReg
    , sPayReg := by simp only [State.setReg, hdp.symm, ↓reduceIte]; exact hsr.sPayReg
    , regsEq  := ?_ }
  intro r hrb hrt hrp
  simp only [State.setReg]
  by_cases hrd : r = dst
  · subst hrd; simp only [↓reduceIte]
  · simp only [hrd, ↓reduceIte]; exact hsr.regsEq r hrb hrt hrp

/-- Helper: `loadPairWord0` commutes with `HeapRel` on any lifted value `v`. -/
theorem loadPairWord0_preserves_HeapRel {bp : Ptr} {live : Bool} {pol : PairRcPolicy}
    {w0 w1 : Val} {hB hS : Heap} (hr : HeapRel bp live pol w0 w1 hB hS) (v : Val) :
    (loadPairWord0 hB (v.lift bp)).2 = (loadPairWord0 hS v).2.lift bp ∧
    HeapRel bp live pol w0 w1 (loadPairWord0 hB (v.lift bp)).1 (loadPairWord0 hS v).1 := by
  cases v with
  | imm _ =>
      exact ⟨rfl, hr.setFault⟩
  | ptr q =>
      by_cases hq0 : q = 0
      · subst hq0
        simp only [Val.lift, loadPairWord0, shiftUp_zero hr.bpPos, ↓reduceIte]
        exact ⟨trivial, hr.setFault⟩
      · have hne0 : shiftUp bp q ≠ 0 := fun h => hq0 ((shiftUp_eq_zero_iff hr.bpPos).mp h)
        simp only [Val.lift, loadPairWord0, hq0, hne0, ↓reduceIte]
        rw [hr.cellsEq q]
        cases hS.cells q with
        | none =>
            exact ⟨rfl, hr.setFault⟩
        | some c =>
            cases c with
            | mk rc obj =>
                cases obj with
                | leaf =>
                    exact ⟨rfl, hr.setFault⟩
                | pair pol' a' b' =>
                    simp only [Option.map_some, HeapCell.lift, HeapObj.lift]
                    by_cases hrc0 : rc = 0
                    · simp only [hrc0, ↓reduceIte]
                      exact ⟨trivial, hr.setFault⟩
                    · simp only [hrc0, ↓reduceIte]
                      exact ⟨rfl, hr⟩

/-- Helper: `loadPairWord1` commutes with `HeapRel` on any lifted value `v`. -/
theorem loadPairWord1_preserves_HeapRel {bp : Ptr} {live : Bool} {pol : PairRcPolicy}
    {w0 w1 : Val} {hB hS : Heap} (hr : HeapRel bp live pol w0 w1 hB hS) (v : Val) :
    (loadPairWord1 hB (v.lift bp)).2 = (loadPairWord1 hS v).2.lift bp ∧
    HeapRel bp live pol w0 w1 (loadPairWord1 hB (v.lift bp)).1 (loadPairWord1 hS v).1 := by
  cases v with
  | imm _ =>
      exact ⟨rfl, hr.setFault⟩
  | ptr q =>
      by_cases hq0 : q = 0
      · subst hq0
        simp only [Val.lift, loadPairWord1, shiftUp_zero hr.bpPos, ↓reduceIte]
        exact ⟨trivial, hr.setFault⟩
      · have hne0 : shiftUp bp q ≠ 0 := fun h => hq0 ((shiftUp_eq_zero_iff hr.bpPos).mp h)
        simp only [Val.lift, loadPairWord1, hq0, hne0, ↓reduceIte]
        rw [hr.cellsEq q]
        cases hS.cells q with
        | none =>
            exact ⟨rfl, hr.setFault⟩
        | some c =>
            cases c with
            | mk rc obj =>
                cases obj with
                | leaf =>
                    exact ⟨rfl, hr.setFault⟩
                | pair pol' a' b' =>
                    simp only [Option.map_some, HeapCell.lift, HeapObj.lift]
                    by_cases hrc0 : rc = 0
                    · simp only [hrc0, ↓reduceIte]
                      exact ⟨trivial, hr.setFault⟩
                    · simp only [hrc0, ↓reduceIte]
                      exact ⟨rfl, hr⟩

/- Mutual Structural Simulation Theorem:
    For any statement or statement list passing `analyzeStmt`/`analyzeStmts` with fresh
    `sTag`/`sPay` and a tagged-union policy `pol`, executing the scalarized code preserves
    `StateRel` with the exact analyzer-predicted post-liveness `live'`. -/
mutual
  theorem scalarize_stmt_sound (fuel : Nat) (bp : Ptr) (boxR sTag sPay : Reg)
      (pol : PairRcPolicy) (w0 w1 : Val)
      (htag : pol.isTaggedUnionPolicy = true)
      (s : Stmt) (live live' : Bool) (stB stS : State)
      (hsr : StateRel bp boxR sTag sPay live pol w0 w1 stB stS)
      (hut : regUnusedInStmt sTag s = true)
      (hup : regUnusedInStmt sPay s = true)
      (han : analyzeStmt boxR live s = some live') :
      StateRel bp boxR sTag sPay live' pol w0 w1
        (evalStmt fuel stB s)
        (evalStmt fuel stS (scalarizeStmt boxR sTag sPay pol s)) := by
    cases s with
    | constImm dst z =>
        simp only [regUnusedInStmt, decide_eq_true_eq] at hut hup
        simp only [analyzeStmt] at han
        split at han
        · cases han
        · rename_i hdb
          injection han with hl; subst hl
          simp only [scalarizeStmt, evalStmt]
          exact hsr.setReg_other hdb hut hup (.imm z)
    | addImm dst a b =>
        simp only [regUnusedInStmt, Bool.and_eq_true, decide_eq_true_eq] at hut hup
        simp only [analyzeStmt] at han
        split at han
        · cases han
        · rename_i hnb
          injection han with hl; subst hl
          have hdb : dst ≠ boxR := by intro h; apply hnb; simp [h]
          have hab : a ≠ boxR := by intro h; apply hnb; simp [h]
          have hbb : b ≠ boxR := by intro h; apply hnb; simp [h]
          simp only [scalarizeStmt, evalStmt]
          rw [hsr.regsEq a hab hut.1.2 hup.1.2, hsr.regsEq b hbb hut.2 hup.2]
          cases stS.regs a with
          | imm x =>
              cases stS.regs b with
              | imm y =>
                  simp only [Val.lift]
                  exact hsr.setReg_other hdb hut.1.1 hup.1.1 (.imm (x + y))
              | ptr _ =>
                  simp only [Val.lift]
                  exact { hsr with heapRel := hsr.heapRel.setFault }
          | ptr _ =>
              simp only [Val.lift]
              exact { hsr with heapRel := hsr.heapRel.setFault }
    | copyReg dst src =>
        simp only [regUnusedInStmt, Bool.and_eq_true, decide_eq_true_eq] at hut hup
        simp only [analyzeStmt] at han
        split at han
        · cases han
        · rename_i hnb
          injection han with hl; subst hl
          have hdb : dst ≠ boxR := by intro h; apply hnb; simp [h]
          have hsb : src ≠ boxR := by intro h; apply hnb; simp [h]
          simp only [scalarizeStmt, evalStmt]
          rw [hsr.regsEq src hsb hut.2 hup.2]
          exact hsr.setReg_other hdb hut.1 hup.1 (stS.regs src)
    | allocLeaf dst =>
        simp only [regUnusedInStmt, decide_eq_true_eq] at hut hup
        simp only [analyzeStmt] at han
        split at han
        · cases han
        · rename_i hdb
          injection han with hl; subst hl
          simp only [scalarizeStmt, evalStmt]
          have hall := allocLeaf_preserves_HeapRel hsr.heapRel
          rcases hall with ⟨hp, hhr⟩
          refine
            { heapRel := hhr
            , boxReg  := by simp only [Ne.symm hdb, ↓reduceIte]; exact hsr.boxReg
            , sTagReg := by simp only [hut.symm, ↓reduceIte]; exact hsr.sTagReg
            , sPayReg := by simp only [hup.symm, ↓reduceIte]; exact hsr.sPayReg
            , regsEq  := fun r hrb hrt hrp => by
                by_cases hrd : r = dst
                · subst hrd; simp only [↓reduceIte, Val.lift]; exact congrArg Val.ptr hp
                · simp only [hrd, ↓reduceIte]; exact hsr.regsEq r hrb hrt hrp }
    | boxPair dst tR pR pol' =>
        simp only [regUnusedInStmt, Bool.and_eq_true, decide_eq_true_eq] at hut hup
        simp only [analyzeStmt] at han
        split at han
        · cases han
        · rename_i hnb
          injection han with hl; subst hl
          have hdb : dst ≠ boxR := by intro h; apply hnb; simp [h]
          have htb : tR ≠ boxR := by intro h; apply hnb; simp [h]
          have hpb : pR ≠ boxR := by intro h; apply hnb; simp [h]
          simp only [scalarizeStmt, evalStmt]
          rw [hsr.regsEq tR htb hut.1.2 hup.1.2, hsr.regsEq pR hpb hut.2 hup.2]
          have hall := allocPair_preserves_HeapRel hsr.heapRel pol' (stS.regs tR) (stS.regs pR)
          rcases hall with ⟨hp, hhr⟩
          refine
            { heapRel := hhr
            , boxReg  := by simp only [Ne.symm hdb, ↓reduceIte]; exact hsr.boxReg
            , sTagReg := by simp only [hut.1.1.symm, ↓reduceIte]; exact hsr.sTagReg
            , sPayReg := by simp only [hup.1.1.symm, ↓reduceIte]; exact hsr.sPayReg
            , regsEq  := fun r hrb hrt hrp => by
                by_cases hrd : r = dst
                · subst hrd; simp only [↓reduceIte, Val.lift]; exact congrArg Val.ptr hp
                · simp only [hrd, ↓reduceIte]; exact hsr.regsEq r hrb hrt hrp }
    | loadTag dst bR =>
        simp only [regUnusedInStmt, Bool.and_eq_true, decide_eq_true_eq] at hut hup
        simp only [analyzeStmt] at han
        by_cases hdb : dst = boxR
        · simp only [hdb, ↓reduceIte] at han; cases han
        · simp only [hdb, ↓reduceIte] at han
          by_cases hbb : bR = boxR
          · subst hbb
            simp only [↓reduceIte] at han
            cases live
            · simp only [Bool.false_eq_true, ↓reduceIte] at han; cases han
            · simp only [↓reduceIte] at han
              injection han with hl; subst hl
              simp only [scalarizeStmt, ↓reduceIte, evalStmt]
              rw [hsr.boxReg, hsr.sTagReg]
              have hbp0 : bp ≠ 0 := by have := hsr.heapRel.bpPos; unfold Ptr at *; omega
              simp only [loadPairWord0, hbp0, ↓reduceIte]
              rw [hsr.heapRel.bpCell]
              simp only [↓reduceIte]
              exact hsr.setReg_other hdb hut.1 hup.1 w0
          · simp only [hbb, ↓reduceIte] at han
            injection han with hl; subst hl
            simp only [scalarizeStmt, hbb, ↓reduceIte, evalStmt]
            rw [hsr.regsEq bR hbb hut.2 hup.2]
            have hld := loadPairWord0_preserves_HeapRel hsr.heapRel (stS.regs bR)
            rcases hld with ⟨hv, hhr⟩
            refine
              { heapRel := hhr
              , boxReg  := by simp only [Ne.symm hdb, ↓reduceIte]; exact hsr.boxReg
              , sTagReg := by simp only [hut.1.symm, ↓reduceIte]; exact hsr.sTagReg
              , sPayReg := by simp only [hup.1.symm, ↓reduceIte]; exact hsr.sPayReg
              , regsEq  := fun r hrb hrt hrp => by
                  by_cases hrd : r = dst
                  · subst hrd; simp only [↓reduceIte]; exact hv
                  · simp only [hrd, ↓reduceIte]; exact hsr.regsEq r hrb hrt hrp }
    | loadPay dst bR =>
        simp only [regUnusedInStmt, Bool.and_eq_true, decide_eq_true_eq] at hut hup
        simp only [analyzeStmt] at han
        by_cases hdb : dst = boxR
        · simp only [hdb, ↓reduceIte] at han; cases han
        · simp only [hdb, ↓reduceIte] at han
          by_cases hbb : bR = boxR
          · subst hbb
            simp only [↓reduceIte] at han
            cases live
            · simp only [Bool.false_eq_true, ↓reduceIte] at han; cases han
            · simp only [↓reduceIte] at han
              injection han with hl; subst hl
              simp only [scalarizeStmt, ↓reduceIte, evalStmt]
              rw [hsr.boxReg, hsr.sPayReg]
              have hbp0 : bp ≠ 0 := by have := hsr.heapRel.bpPos; unfold Ptr at *; omega
              simp only [loadPairWord1, hbp0, ↓reduceIte]
              rw [hsr.heapRel.bpCell]
              simp only [↓reduceIte]
              exact hsr.setReg_other hdb hut.1 hup.1 w1
          · simp only [hbb, ↓reduceIte] at han
            injection han with hl; subst hl
            simp only [scalarizeStmt, hbb, ↓reduceIte, evalStmt]
            rw [hsr.regsEq bR hbb hut.2 hup.2]
            have hld := loadPairWord1_preserves_HeapRel hsr.heapRel (stS.regs bR)
            rcases hld with ⟨hv, hhr⟩
            refine
              { heapRel := hhr
              , boxReg  := by simp only [Ne.symm hdb, ↓reduceIte]; exact hsr.boxReg
              , sTagReg := by simp only [hut.1.symm, ↓reduceIte]; exact hsr.sTagReg
              , sPayReg := by simp only [hup.1.symm, ↓reduceIte]; exact hsr.sPayReg
              , regsEq  := fun r hrb hrt hrp => by
                  by_cases hrd : r = dst
                  · subst hrd; simp only [↓reduceIte]; exact hv
                  · simp only [hrd, ↓reduceIte]; exact hsr.regsEq r hrb hrt hrp }
    | rcDup r =>
        simp only [regUnusedInStmt, decide_eq_true_eq] at hut hup
        simp only [analyzeStmt] at han
        split at han
        · cases han
        · rename_i hrb
          injection han with hl; subst hl
          simp only [scalarizeStmt, evalStmt]
          rw [hsr.regsEq r hrb hut hup]
          exact { hsr with heapRel := rcDupVal_preserves_HeapRel hsr.heapRel (stS.regs r) }
    | rcDrop r =>
        simp only [regUnusedInStmt, decide_eq_true_eq] at hut hup
        simp only [analyzeStmt] at han
        by_cases hrb : r = boxR
        · subst hrb
          simp only [↓reduceIte] at han
          cases live
          · simp only [Bool.false_eq_true, ↓reduceIte] at han; cases han
          · simp only [↓reduceIte] at han
            injection han with hl; subst hl
            simp only [scalarizeStmt, ↓reduceIte, evalStmt]
            rw [hsr.boxReg, hsr.sTagReg, hsr.sPayReg]
            exact { hsr with heapRel := dropBox_vs_dropTagged_preserves_HeapRel fuel htag hsr.heapRel }
        · simp only [hrb, ↓reduceIte] at han
          injection han with hl; subst hl
          simp only [scalarizeStmt, hrb, ↓reduceIte, evalStmt]
          rw [hsr.regsEq r hrb hut hup]
          exact { hsr with heapRel := rcDropVal_preserves_HeapRel (fuel + 1) hsr.heapRel (stS.regs r) }
    | rcDropTagged tR pR mode =>
        simp only [regUnusedInStmt, Bool.and_eq_true, decide_eq_true_eq] at hut hup
        simp only [analyzeStmt] at han
        split at han
        · cases han
        · rename_i hnb
          injection han with hl; subst hl
          have htb : tR ≠ boxR := by intro h; apply hnb; simp [h]
          have hpb : pR ≠ boxR := by intro h; apply hnb; simp [h]
          simp only [scalarizeStmt, evalStmt]
          rw [hsr.regsEq tR htb hut.1 hup.1, hsr.regsEq pR hpb hut.2 hup.2]
          exact { hsr with
            heapRel := rcDropTagged_preserves_HeapRel fuel hsr.heapRel mode (stS.regs tR) (stS.regs pR) }
    | ifTagEq tR expected tb eb =>
        simp only [regUnusedInStmt, Bool.and_eq_true, decide_eq_true_eq] at hut hup
        simp only [analyzeStmt] at han
        by_cases htb : tR = boxR
        · simp only [htb, ↓reduceIte] at han; cases han
        · simp only [htb, ↓reduceIte] at han
          cases hant : analyzeStmts boxR live tb with
          | none => rw [hant] at han; cases han
          | some lt =>
              cases hane : analyzeStmts boxR live eb with
              | none => rw [hant, hane] at han; cases han
              | some le =>
                  rw [hant, hane] at han
                  by_cases heq : lt = le
                  · simp only [heq, ↓reduceIte] at han
                    injection han with hl; subst hl
                    subst heq
                    simp only [scalarizeStmt, evalStmt]
                    rw [hsr.regsEq tR htb hut.1.1 hup.1.1, Val.asTag_lift]
                    by_cases hcond : (stS.regs tR).asTag = expected
                    · simp only [hcond, ↓reduceIte]
                      exact scalarize_stmts_sound fuel bp boxR sTag sPay pol w0 w1 htag
                        tb live lt stB stS hsr hut.1.2 hup.1.2 hant
                    · simp only [hcond, ↓reduceIte]
                      exact scalarize_stmts_sound fuel bp boxR sTag sPay pol w0 w1 htag
                        eb live lt stB stS hsr hut.2 hup.2 hane
                  · simp only [heq, ↓reduceIte] at han; cases han

  theorem scalarize_stmts_sound (fuel : Nat) (bp : Ptr) (boxR sTag sPay : Reg)
      (pol : PairRcPolicy) (w0 w1 : Val)
      (htag : pol.isTaggedUnionPolicy = true)
      (ss : List Stmt) (live live' : Bool) (stB stS : State)
      (hsr : StateRel bp boxR sTag sPay live pol w0 w1 stB stS)
      (hut : regUnusedInStmts sTag ss = true)
      (hup : regUnusedInStmts sPay ss = true)
      (han : analyzeStmts boxR live ss = some live') :
      StateRel bp boxR sTag sPay live' pol w0 w1
        (evalStmts fuel stB ss)
        (evalStmts fuel stS (scalarizeStmts boxR sTag sPay pol ss)) := by
    cases ss with
    | nil =>
        simp only [analyzeStmts] at han
        injection han with hl; subst hl
        exact hsr
    | cons s rest =>
        simp only [regUnusedInStmts, Bool.and_eq_true] at hut hup
        simp only [analyzeStmts] at han
        cases han1 : analyzeStmt boxR live s with
        | none => rw [han1] at han; cases han
        | some l1 =>
            rw [han1] at han
            simp only [scalarizeStmts, evalStmts]
            have hsr1 := scalarize_stmt_sound fuel bp boxR sTag sPay pol w0 w1 htag
              s live l1 stB stS hsr hut.1 hup.1 han1
            exact scalarize_stmts_sound fuel bp boxR sTag sPay pol w0 w1 htag
              rest l1 live' _ _ hsr1 hut.2 hup.2 han
end

/-- Well-formedness of an entire execution state: heap is well-formed and all registers
    hold pointers `< st.heap.nextPtr`. -/
structure StateWf (st : State) : Prop where
  heapWf   : HeapWf st.heap
  regBound : ∀ r, ValBound st.heap.nextPtr (st.regs r)

theorem StateWf.empty : StateWf State.empty :=
  { heapWf := HeapWf.empty
  , regBound := fun _ => trivial }

/-- Main End-to-End Soundness Theorem for Non-Escaping Tagged Union Scalarization:
    For ANY well-formed initial state `st`, ANY `boxPair boxR tagR payR pol :: rest`
    passing `canScalarizeBoxPair` (with `tagR ≠ sTag`, `payR ≠ sTag`, `payR ≠ sPay`),
    executing the scalarized program `scalarizeBoxPair ...` produces a final state
    `stS` bisimilar (`StateRel`) to the original boxed execution `stB`! -/
theorem scalarize_box_pair_sound (fuel : Nat) (st : State) (hwf : StateWf st)
    (boxR tagR payR sTag sPay : Reg) (pol : PairRcPolicy) (rest : List Stmt)
    (hcan : canScalarizeBoxPair boxR sTag sPay pol rest = true)
    (hpt : payR ≠ sTag) :
    ∃ live',
      analyzeStmts boxR true rest = some live' ∧
      StateRel st.heap.nextPtr boxR sTag sPay live' pol (st.regs tagR) (st.regs payR)
        (evalStmts fuel st (.boxPair boxR tagR payR pol :: rest))
        (evalStmts fuel st (scalarizeBoxPair boxR tagR payR sTag sPay pol rest)) := by
  simp only [scalarizeBoxPair, hcan, ↓reduceIte]
  simp only [canScalarizeBoxPair, Bool.and_eq_true, decide_eq_true_eq] at hcan
  rcases hcan with ⟨⟨⟨⟨⟨⟨htag, htp⟩, htb⟩, hpb⟩, hut⟩, hup⟩, hsome⟩
  cases han : analyzeStmts boxR true rest with
  | none => rw [han] at hsome; cases hsome
  | some live' =>
      refine ⟨live', rfl, ?_⟩
      simp only [evalStmts, evalStmt]
      have hinit := boxPair_establishes_HeapRel hwf.heapWf pol (hwf.regBound tagR) (hwf.regBound payR)
      rcases hinit with ⟨hbpEq, hhr⟩
      have hpayRead : (st.setReg sTag (st.regs tagR)).regs payR = st.regs payR := by
        simp only [State.setReg, hpt, ↓reduceIte]
      rw [hpayRead, hbpEq]
      have hsr0 : StateRel st.heap.nextPtr boxR sTag sPay true pol (st.regs tagR) (st.regs payR)
          { regs := fun r => if r = boxR then .ptr st.heap.nextPtr else st.regs r
          , heap := (allocPair st.heap pol (st.regs tagR) (st.regs payR)).1 }
          ((st.setReg sTag (st.regs tagR)).setReg sPay (st.regs payR)) := by
        refine
          { heapRel := hhr
          , boxReg  := by simp only [↓reduceIte]
          , sTagReg := by simp only [State.setReg, htp, ↓reduceIte]
          , sPayReg := by simp only [State.setReg, ↓reduceIte]
          , regsEq  := fun r hrb hrt hrp => by
              simp only [hrb, ↓reduceIte, State.setReg, hrt, hrp]
              exact (Val.lift_eq_self_of_lt (hwf.regBound r)).symm }
      exact scalarize_stmts_sound fuel st.heap.nextPtr boxR sTag sPay pol
        (st.regs tagR) (st.regs payR) htag rest true live' _ _ hsr0 hut hup han

/-- Corollary 1 (Exact Fault / Trap Preservation):
    The scalarized execution traps iff the original boxed execution traps. -/
theorem scalarize_box_pair_preserves_fault (fuel : Nat) (st : State) (hwf : StateWf st)
    (boxR tagR payR sTag sPay : Reg) (pol : PairRcPolicy) (rest : List Stmt)
    (hcan : canScalarizeBoxPair boxR sTag sPay pol rest = true)
    (hpt : payR ≠ sTag) :
    (evalStmts fuel st (scalarizeBoxPair boxR tagR payR sTag sPay pol rest)).heap.fault =
    (evalStmts fuel st (.boxPair boxR tagR payR pol :: rest)).heap.fault := by
  obtain ⟨_, _, hsr⟩ := scalarize_box_pair_sound fuel st hwf boxR tagR payR sTag sPay pol rest hcan hpt
  exact hsr.heapRel.faultEq.symm

/-- Corollary 2 (Exact Zero-Allocation Saving):
    Scalarization eliminates strictly 1 heap allocation (`s1_box_pair_rc`):
    `hB.nextPtr = hS.nextPtr + 1`. -/
theorem scalarize_box_pair_saves_exact_one_alloc (fuel : Nat) (st : State) (hwf : StateWf st)
    (boxR tagR payR sTag sPay : Reg) (pol : PairRcPolicy) (rest : List Stmt)
    (hcan : canScalarizeBoxPair boxR sTag sPay pol rest = true)
    (hpt : payR ≠ sTag) :
    (evalStmts fuel st (.boxPair boxR tagR payR pol :: rest)).heap.nextPtr =
    (evalStmts fuel st (scalarizeBoxPair boxR tagR payR sTag sPay pol rest)).heap.nextPtr + 1 := by
  obtain ⟨_, _, hsr⟩ := scalarize_box_pair_sound fuel st hwf boxR tagR payR sTag sPay pol rest hcan hpt
  exact hsr.heapRel.nextEq

/-- Corollary 3 (Exact Perceus RC Preservation for All Heap Objects & Observable Registers):
    Every non-eliminated heap object `q` has the EXACT SAME live/freed status and RC count
    in both executions, and every observable scalar register holds the EXACT SAME integer. -/
theorem scalarize_box_pair_preserves_all_live_rcs (fuel : Nat) (st : State) (hwf : StateWf st)
    (boxR tagR payR sTag sPay : Reg) (pol : PairRcPolicy) (rest : List Stmt)
    (hcan : canScalarizeBoxPair boxR sTag sPay pol rest = true)
    (hpt : payR ≠ sTag) :
    let stB := evalStmts fuel st (.boxPair boxR tagR payR pol :: rest)
    let stS := evalStmts fuel st (scalarizeBoxPair boxR tagR payR sTag sPay pol rest)
    (∀ q, (stB.heap.cells (shiftUp st.heap.nextPtr q)).map HeapCell.rc =
          (stS.heap.cells q).map HeapCell.rc) ∧
    (∀ r, r ≠ boxR → r ≠ sTag → r ≠ sPay →
          (stB.regs r).asTag = (stS.regs r).asTag) := by
  obtain ⟨_, _, hsr⟩ := scalarize_box_pair_sound fuel st hwf boxR tagR payR sTag sPay pol rest hcan hpt
  refine ⟨fun q => ?_, fun r hrb hrt hrp => ?_⟩
  · rw [hsr.heapRel.cellsEq q]
    cases (evalStmts fuel st (scalarizeBoxPair boxR tagR payR sTag sPay pol rest)).heap.cells q with
    | none => rfl
    | some c => rfl
  · rw [hsr.regsEq r hrb hrt hrp, Val.asTag_lift]

/-- Corollary 4 (Zero-Leak Complete Drop):
    When `analyzeStmts boxR true rest = some false` (the pair is dropped on all paths),
    the eliminated box slot `bp` is freed (`none`) in `stB`, so `stB` and `stS` have
    bijectively identical live heaps! -/
theorem scalarize_box_pair_dropped_zero_leak (fuel : Nat) (st : State) (hwf : StateWf st)
    (boxR tagR payR sTag sPay : Reg) (pol : PairRcPolicy) (rest : List Stmt)
    (hcan : canScalarizeBoxPair boxR sTag sPay pol rest = true)
    (hpt : payR ≠ sTag)
    (hdropped : analyzeStmts boxR true rest = some false) :
    (evalStmts fuel st (.boxPair boxR tagR payR pol :: rest)).heap.cells st.heap.nextPtr = none := by
  obtain ⟨live', han, hsr⟩ :=
    scalarize_box_pair_sound fuel st hwf boxR tagR payR sTag sPay pol rest hcan hpt
  rw [hdropped] at han
  injection han with h; subst h
  exact hsr.heapRel.bpCell

/-! ============================================================================
    Part 6: Policy-Specialized Corollaries (`pairTagZero`, `pairTagNz`, `pairTagEq`,
            `pairTagIn`, `pairTagNotin`)
    ============================================================================ -/

/-- Exact drop behavior for `S1_PAIR_TAG_ZERO` (`T | #atom`): drops payload iff `tag = 0`. -/
theorem pairTagZero_drop_exact (fuel : Nat) (h : Heap) (tag : Tag) (pay : Val) :
    rcDropTagged fuel h (policyToTaggedDropMode .pairTagZero) (.imm tag) pay =
    if tag = 0 then rcDropVal fuel h pay else h := by
  by_cases ht : tag = 0 <;> simp [policyToTaggedDropMode, rcDropTagged, TaggedDropMode.fires, Val.asTag, ht]

/-- Exact drop behavior for `S1_PAIR_TAG_NZ` (`int | #ok(Str)`): drops payload iff `tag ≠ 0`. -/
theorem pairTagNz_drop_exact (fuel : Nat) (h : Heap) (tag : Tag) (pay : Val) :
    rcDropTagged fuel h (policyToTaggedDropMode .pairTagNz) (.imm tag) pay =
    if tag ≠ 0 then rcDropVal fuel h pay else h := by
  by_cases ht : tag = 0 <;> simp [policyToTaggedDropMode, rcDropTagged, TaggedDropMode.fires, Val.asTag, ht]

/-- Exact drop behavior for `S1_PAIR_TAG_EQ t` (multi-non-atom with 1 RC variant `t`):
    drops payload iff `tag = t`. -/
theorem pairTagEq_drop_exact (fuel : Nat) (h : Heap) (t tag : Tag) (pay : Val) :
    rcDropTagged fuel h (policyToTaggedDropMode (.pairTagEq t)) (.imm tag) pay =
    if tag = t then rcDropVal fuel h pay else h := by
  by_cases ht : tag = t <;> simp [policyToTaggedDropMode, rcDropTagged, TaggedDropMode.fires, Val.asTag, ht]

/-- Exact drop behavior for `S1_PAIR_TAG_IN ts` (`s1_box_pair_taglist` positive table):
    drops payload iff `tag ∈ ts`. -/
theorem pairTagIn_drop_exact (fuel : Nat) (h : Heap) (ts : List Tag) (tag : Tag) (pay : Val) :
    rcDropTagged fuel h (policyToTaggedDropMode (.pairTagIn ts)) (.imm tag) pay =
    if tagInList tag ts then rcDropVal fuel h pay else h := by
  rfl

/-- Exact drop behavior for `S1_PAIR_TAG_NOTIN ts` (`s1_box_pair_taglist` negated table):
    drops payload iff `tag ∉ ts`. -/
theorem pairTagNotin_drop_exact (fuel : Nat) (h : Heap) (ts : List Tag) (tag : Tag) (pay : Val) :
    rcDropTagged fuel h (policyToTaggedDropMode (.pairTagNotin ts)) (.imm tag) pay =
    if !(tagInList tag ts) then rcDropVal fuel h pay else h := by
  rfl

/-- All 7 tagged-union policies satisfy `isTaggedUnionPolicy = true`. -/
theorem all_seven_tagged_union_policies_valid (t : Tag) (ts : List Tag) :
    PairRcPolicy.pairNone.isTaggedUnionPolicy = true ∧
    PairRcPolicy.pairW1Rc.isTaggedUnionPolicy = true ∧
    PairRcPolicy.pairTagZero.isTaggedUnionPolicy = true ∧
    PairRcPolicy.pairTagNz.isTaggedUnionPolicy = true ∧
    (PairRcPolicy.pairTagEq t).isTaggedUnionPolicy = true ∧
    (PairRcPolicy.pairTagIn ts).isTaggedUnionPolicy = true ∧
    (PairRcPolicy.pairTagNotin ts).isTaggedUnionPolicy = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    Part 7: Executable / Decidable Negative-Control Counterexamples & Witnesses
    ============================================================================ -/

/-- Negative Control 1 (Dropping `pol.isTaggedUnionPolicy = true` leaks `w0`):
    If a pair has `pol = .pairW0Rc` (word 0 is an RC pointer, not a scalar tag),
    unsafely scalarizing `rcDrop box` to `rcDropTagged sTag sPay (policyToTaggedDropMode .pairW0Rc)`
    leaks the leaf object in `w0` (`rc = 1` instead of `none`), whereas the boxed drop frees it! -/
theorem neg_ctrl_w0_rc_policy_leaks_w0 :
    let progBox : List Stmt := [
      .allocLeaf 0,                       -- ptr 1 (w0 = RC leaf)
      .constImm 1 42,                     -- w1 = scalar
      .boxPair 2 0 1 .pairW0Rc,           -- ptr 2 = S1_KIND_PAIR(w0=ptr 1, w1=42)
      .rcDrop 2                           -- boxed drop frees ptr 2 AND ptr 1
    ]
    let progBadScal : List Stmt := [
      .allocLeaf 0,                       -- ptr 1 (w0 = RC leaf)
      .constImm 1 42,
      .copyReg 10 0,
      .copyReg 11 1,
      .rcDropTagged 10 11 (policyToTaggedDropMode .pairW0Rc)  -- dropNone!
    ]
    let stB := evalStmts 4 State.empty progBox
    let stS := evalStmts 4 State.empty progBadScal
    stB.heap.cells 1 = none ∧
    stS.heap.cells 1 = some { rc := 1, obj := .leaf } ∧
    stB.heap.cells 1 ≠ stS.heap.cells 1 := by
  decide

/-- Negative Control 2 (Dropping tag-conditioning: unconditional `dropAlways` traps on scalar tag):
    For `pairTagZero` (`Str | #notFound`), when `tag = 7` (`#notFound`) and `pay = .ptr 99`
    (non-RC payload bits / invalid pointer for non-zero tag, or even non-RC tag carrying a
    scalar/freed word), replacing `dropTagZero` with `dropAlways` triggers a strict-runtime
    fault (`fault = true`), while the boxed drop cleanly skips `w1` (`fault = false`)! -/
theorem neg_ctrl_unconditional_drop_faults_on_scalar_tag :
    let initSt : State := {
      regs := fun r =>
        if r = 0 then .imm 7              -- non-zero atom tag (#notFound)
        else if r = 1 then .ptr 99        -- non-RC payload word (not a live RC ptr)
        else .imm 0,
      heap := Heap.empty
    }
    let progBox : List Stmt := [
      .boxPair 2 0 1 .pairTagZero,
      .rcDrop 2
    ]
    let progBadScal : List Stmt := [
      .copyReg 10 0,
      .copyReg 11 1,
      .rcDropTagged 10 11 .dropAlways     -- BUG: unconditional drop!
    ]
    let stB := evalStmts 4 initSt progBox
    let stS := evalStmts 4 initSt progBadScal
    stB.heap.fault = false ∧
    stS.heap.fault = true ∧
    stB.heap.fault ≠ stS.heap.fault := by
  decide

/-- Negative Control 3 (Eliding the tag-conditioned drop leaks RC payload on `tag = 0`):
    For `pairTagZero` (`Str | #notFound`), when `tag = 0` and `pay` is a live RC leaf (`ptr 1`),
    omitting `rcDropTagged` leaks `ptr 1` (`rc = 1`), whereas boxed `rcDrop` frees `ptr 1` (`none`). -/
theorem neg_ctrl_elided_drop_leaks_rc_payload :
    let progBox : List Stmt := [
      .constImm 0 0,                      -- tag = 0 (RC payload variant)
      .allocLeaf 1,                       -- ptr 1 (rc = 1)
      .boxPair 2 0 1 .pairTagZero,        -- ptr 2
      .rcDrop 2                           -- frees ptr 2 AND ptr 1
    ]
    let progBadScal : List Stmt := [
      .constImm 0 0,
      .allocLeaf 1,                       -- ptr 1 (rc = 1)
      .copyReg 10 0,
      .copyReg 11 1                       -- BUG: elided rcDropTagged!
    ]
    let stB := evalStmts 4 State.empty progBox
    let stS := evalStmts 4 State.empty progBadScal
    stB.heap.cells 1 = none ∧
    stS.heap.cells 1 = some { rc := 1, obj := .leaf } ∧
    stB.heap.cells 1 ≠ stS.heap.cells 1 := by
  decide

/-- Negative Control 4 (Dropping the no-dup precondition causes premature free & UAF fault):
    If `box` is `rcDup`'d (raising `rc` to `2`), then dropped once, the boxed execution
    decrements `box.rc` to `1` and keeps `pay` (`ptr 1`) alive so a subsequent `rcDup pay`
    succeeds (`fault = false`). Unsafely scalarizing drops `pay` immediately (`ptr 1 → none`),
    causing the subsequent `rcDup` to trap with a use-after-free (`fault = true`)! -/
theorem neg_ctrl_duped_box_premature_payload_drop :
    let progBox : List Stmt := [
      .constImm 0 0,
      .allocLeaf 1,                       -- ptr 1 (rc = 1)
      .boxPair 2 0 1 .pairTagZero,        -- ptr 2 (rc = 1)
      .rcDup 2,                           -- ptr 2 (rc = 2)
      .loadPay 3 2,                       -- r3 = ptr 1
      .rcDrop 2,                          -- ptr 2 (rc = 1), ptr 1 still alive!
      .rcDup 3                            -- ptr 1 (rc = 2), NO FAULT
    ]
    let progBadScal : List Stmt := [
      .constImm 0 0,
      .allocLeaf 1,                       -- ptr 1 (rc = 1)
      .copyReg 10 0,
      .copyReg 11 1,
      -- rcDup 2 omitted because box was scalarized
      .copyReg 3 11,
      .rcDropTagged 10 11 .dropTagZero,   -- BUG: frees ptr 1 immediately!
      .rcDup 3                            -- UAF TRAP (fault = true)!
    ]
    let stB := evalStmts 4 State.empty progBox
    let stS := evalStmts 4 State.empty progBadScal
    stB.heap.fault = false ∧
    stS.heap.fault = true ∧
    stB.heap.cells 1 = some { rc := 2, obj := .leaf } ∧
    stS.heap.cells 1 = none := by
  decide

/-- Negative Control 5 (Dropping linear-liveness / no-use-after-drop hides a UAF trap):
    If the program drops `box` and then executes `loadTag 3 box`, the boxed execution traps
    (`fault = true`) on the freed pair pointer, whereas naive scalarization reading `sTag`
    silently succeeds (`fault = false`), violating fault-preservation soundness! -/
theorem neg_ctrl_use_after_drop_hides_uaf_fault :
    let progBox : List Stmt := [
      .constImm 0 5,
      .constImm 1 0,
      .boxPair 2 0 1 .pairNone,
      .rcDrop 2,
      .loadTag 3 2                        -- UAF load from freed box -> fault = true
    ]
    let progBadScal : List Stmt := [
      .constImm 0 5,
      .constImm 1 0,
      .copyReg 10 0,
      .copyReg 11 1,
      .rcDropTagged 10 11 .dropNone,
      .copyReg 3 10                       -- hides UAF -> fault = false!
    ]
    let stB := evalStmts 4 State.empty progBox
    let stS := evalStmts 4 State.empty progBadScal
    stB.heap.fault = true ∧
    stS.heap.fault = false ∧
    stB.heap.fault ≠ stS.heap.fault := by
  decide

/-- Negative Control 6 (Dropping non-escape breaks outer heap ownership):
    If `box` (`ptr 2`) escapes into an outer pair `outer` (`ptr 3`, `.pairW1Rc`), then
    dropping `outer` recursively drops `box` (`ptr 2`) AND its inner leaf (`ptr 1`),
    freeing `ptr 1`. If `box` is unsafely scalarized (leaving `r2 = .imm 0` stored in `outer`),
    dropping `outer` does NOT free `ptr 1`, leaking it! -/
theorem neg_ctrl_escaping_box_breaks_heap_ownership :
    let progBox : List Stmt := [
      .constImm 0 0,
      .allocLeaf 1,                       -- ptr 1
      .boxPair 2 0 1 .pairTagZero,        -- ptr 2 (owns ptr 1)
      .constImm 4 0,
      .boxPair 3 4 2 .pairW1Rc,           -- ptr 3 (escapes ptr 2 into outer pair!)
      .rcDrop 3                           -- frees ptr 3 -> frees ptr 2 -> frees ptr 1!
    ]
    let progBadScal : List Stmt := [
      .constImm 0 0,
      .allocLeaf 1,                       -- ptr 1
      .copyReg 10 0,
      .copyReg 11 1,
      .constImm 4 0,
      .boxPair 3 4 2 .pairW1Rc,           -- r2 was never boxed (still .imm 0)!
      .rcDrop 3                           -- frees ptr 3 only; ptr 1 LEAKED!
    ]
    let stB := evalStmts 4 State.empty progBox
    let stS := evalStmts 4 State.empty progBadScal
    stB.heap.cells 1 = none ∧
    stS.heap.cells 1 = some { rc := 1, obj := .leaf } ∧
    stB.heap.cells 1 ≠ stS.heap.cells 1 := by
  decide

/-- Negative Control 7 (Mismatched `pairTagEq` discriminator leaks on true tag & traps on false tag):
    Lowering `pairTagEq 100` as `dropTagEq 200` leaks the RC leaf when `tag = 100` and
    traps on a non-RC payload when `tag = 200`. -/
theorem neg_ctrl_mismatched_tag_eq_leaks_and_faults :
    let progLeakBox : List Stmt := [
      .constImm 0 100,
      .allocLeaf 1,
      .boxPair 2 0 1 (.pairTagEq 100),
      .rcDrop 2
    ]
    let progLeakBad : List Stmt := [
      .constImm 0 100,
      .allocLeaf 1,
      .copyReg 10 0,
      .copyReg 11 1,
      .rcDropTagged 10 11 (.dropTagEq 200)
    ]
    let initTrap : State := {
      regs := fun r => if r = 0 then .imm 200 else if r = 1 then .ptr 77 else .imm 0,
      heap := Heap.empty
    }
    let progTrapBox : List Stmt := [
      .boxPair 2 0 1 (.pairTagEq 100),
      .rcDrop 2
    ]
    let progTrapBad : List Stmt := [
      .copyReg 10 0,
      .copyReg 11 1,
      .rcDropTagged 10 11 (.dropTagEq 200)
    ]
    (evalStmts 4 State.empty progLeakBox).heap.cells 1 = none ∧
    (evalStmts 4 State.empty progLeakBad).heap.cells 1 = some { rc := 1, obj := .leaf } ∧
    (evalStmts 4 initTrap progTrapBox).heap.fault = false ∧
    (evalStmts 4 initTrap progTrapBad).heap.fault = true := by
  decide

/-- Positive Executable Witness 1 (`pairTagZero` with tag-dispatch `ifTagEq` on BOTH paths):
    Verifies that `scalarizeBoxPair` accepts a realistic `match x { #ok(s) -> ..., #err -> ... }`
    program, eliminates `s1_box_pair_rc` (`nextPtr` drops by 1), computes the exact same
    result register `r6`, and frees the RC leaf on `tag = 0` while keeping zero faults on `tag = 7`. -/
theorem witness_scalarize_tagZero_both_branches :
    let rest : List Stmt := [
      .loadTag 3 2,
      .ifTagEq 3 0
        [ .loadPay 4 2, .rcDup 4, .rcDrop 2, .rcDrop 4, .constImm 6 100 ]
        [ .rcDrop 2, .constImm 6 200 ]
    ]
    let initRc : State :=
      evalStmts 4 State.empty [.constImm 0 0, .allocLeaf 1]
    let initAtom : State :=
      evalStmts 4 State.empty [.constImm 0 7, .constImm 1 0]
    let origProg := .boxPair 2 0 1 .pairTagZero :: rest
    let scalProg := scalarizeBoxPair 2 0 1 10 11 .pairTagZero rest
    canScalarizeBoxPair 2 10 11 .pairTagZero rest = true ∧
    -- RC-bearing tag (`tag = 0`): leaf `ptr 1` freed, 1 fewer alloc, identical r6 = 100, no fault
    (evalStmts 4 initRc origProg).heap.cells 1 = none ∧
    (evalStmts 4 initRc scalProg).heap.cells 1 = none ∧
    (evalStmts 4 initRc origProg).heap.nextPtr = (evalStmts 4 initRc scalProg).heap.nextPtr + 1 ∧
    (evalStmts 4 initRc origProg).regs 6 = .imm 100 ∧
    (evalStmts 4 initRc scalProg).regs 6 = .imm 100 ∧
    (evalStmts 4 initRc scalProg).heap.fault = false ∧
    -- Bare-atom tag (`tag = 7`): 1 fewer alloc, identical r6 = 200, no fault
    (evalStmts 4 initAtom origProg).heap.nextPtr = (evalStmts 4 initAtom scalProg).heap.nextPtr + 1 ∧
    (evalStmts 4 initAtom origProg).regs 6 = .imm 200 ∧
    (evalStmts 4 initAtom scalProg).regs 6 = .imm 200 ∧
    (evalStmts 4 initAtom scalProg).heap.fault = false := by
  decide

/-- Positive Executable Witness 2 (`pairTagEq` and `pairTagIn` multi-non-atom unions):
    Verifies exact scalarization, 1-allocation saving, and tag-conditioned RC drops for
    multi-non-atom policies (`pairTagEq 42` and `pairTagIn [10, 20]`). -/
theorem witness_scalarize_tagEq_and_tagIn :
    let rest : List Stmt := [.loadTag 3 2, .loadPay 4 2, .rcDrop 2]
    let initMatch : State := evalStmts 4 State.empty [.constImm 0 42, .allocLeaf 1]
    let initOther : State := evalStmts 4 State.empty [.constImm 0 99, .constImm 1 123]
    let origEq := .boxPair 2 0 1 (.pairTagEq 42) :: rest
    let scalEq := scalarizeBoxPair 2 0 1 10 11 (.pairTagEq 42) rest
    let initIn : State := evalStmts 4 State.empty [.constImm 0 20, .allocLeaf 1]
    let origIn := .boxPair 2 0 1 (.pairTagIn [10, 20]) :: rest
    let scalIn := scalarizeBoxPair 2 0 1 10 11 (.pairTagIn [10, 20]) rest
    canScalarizeBoxPair 2 10 11 (.pairTagEq 42) rest = true ∧
    canScalarizeBoxPair 2 10 11 (.pairTagIn [10, 20]) rest = true ∧
    (evalStmts 4 initMatch origEq).heap.cells 1 = none ∧
    (evalStmts 4 initMatch scalEq).heap.cells 1 = none ∧
    (evalStmts 4 initMatch origEq).heap.nextPtr = (evalStmts 4 initMatch scalEq).heap.nextPtr + 1 ∧
    (evalStmts 4 initOther scalEq).heap.fault = false ∧
    (evalStmts 4 initOther scalEq).regs 4 = .imm 123 ∧
    (evalStmts 4 initIn origIn).heap.cells 1 = none ∧
    (evalStmts 4 initIn scalIn).heap.cells 1 = none ∧
    (evalStmts 4 initIn origIn).heap.nextPtr = (evalStmts 4 initIn scalIn).heap.nextPtr + 1 := by
  decide

/-- Positive Executable Witness 3 (Fail-closed analyzer rejects all unsafe patterns):
    Verifies `canScalarizeBoxPair` returns `false` on `pairW0Rc`, `rcDup box`,
    use-after-drop, escaping `boxPair`, and mismatched branch drop liveness. -/
theorem witness_analyzer_rejects_all_unsafe_patterns :
    canScalarizeBoxPair 2 10 11 .pairW0Rc [.rcDrop 2] = false ∧
    canScalarizeBoxPair 2 10 11 .pairTagZero [.rcDup 2, .rcDrop 2] = false ∧
    canScalarizeBoxPair 2 10 11 .pairTagZero [.rcDrop 2, .loadTag 3 2] = false ∧
    canScalarizeBoxPair 2 10 11 .pairTagZero [.boxPair 3 0 2 .pairW1Rc, .rcDrop 3] = false ∧
    canScalarizeBoxPair 2 10 11 .pairTagZero
      [.ifTagEq 0 0 [.rcDrop 2] [.constImm 5 1]] = false := by
  decide

end ZedVerify.TaggedUnionScalarizeSound
