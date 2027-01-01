/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  v19a Low-ZIR Typed Representation Verification (Scalar / RcPtr / BigInt / Tagged / StructBox),
  Euler-Tour SSA Dominance & Canonical Reducible RPO Verification, Linear Perceus Ownership
  Verification, and MOP Machine-Code Verification (`Meets` + 1-Bit `#secret` Constant-Time)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IrRepVerifyStaticSafetySound.lean
  Mirrors:
    - `zed/backend/x64_full/ir_rep_types.zed`
        (`RcKind`, `TagDomain`, `IrRep`, `RcOwnership`, `VerifyErr`, `TagGuardKind`,
         `TagGuard`, `PairRcPolicy`, `ArgOwnMode`, `RcOpKind`, `RcOp`, `OWN_CODE`,
         `rep_is_scalar`, `rep_is_rc_ptr`, `rep_is_tagged`, `rep_word_count`,
         `rep_needs_rc`, `ir_rep_eq`, `own_to_int`, `int_to_own`,
         `pair_policy_matches_reps`, `phi_rep_check`, `ir_check_typed_ops`,
         `ir_check_tag_guards`)
    - `zed/backend/x64_full/ir_dom.zed`
        (`DomTree`, `ir_dom_dominates`, `cfg_edges_rpo_reducible`, `ir_build_dom_tree`)
    - `zed/backend/x64_full/ir_validate.zed`
        (`opnd_ok`, `ir_propagate_secret`, `ir_validate_typed`)
    - `zed/backend/x64_full/ir_validate_wipe.zed`
        (`ir_dom_fast`, `ir_chk_jmp_fast`, `ir_chk_call_fast`)
        -- note: former helpers ir_check_cryptosafe and dom_use_ok were refactored (dom_use_ok inlined into opnd_ok/ir_dom_fast)
    - `zed/backend/x64_full/rc_verify.zed`
        (`apply_pair_box`, `apply_rc_op`, `merge_succ`,
         `verify_perceus_ownership`; former helper check_exit_live was removed/refactored)
    - `zed/backend/x64_full/mop_lower.zed`, `mop_checks.zed`, `mop_verify.zed`
        (`MOp`, `InstFlags`, `VerifySt`, `bit_is_set`, `bit_set`, `is_fp_reg`,
         `allow_rsp_mop`, `ct_fp_mop_ok`, `ct_inst_ok`, `step_rsp_delta`,
         `meets_inst_ok`, `verify_branch_targets`, `is_bad_frame_load`,
         `is_bad_frame_store`, `step_ct_load`, `step_ct_store`, `step_ct_set_reg`,
         `step_ct_non_mem`, `step_ct_mop`, `verify_machine_code`)
    - `zed/selfhost/stage1_driver/verify_unit.zed`
        (`compile_one_verified_unit`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Low-ZIR Typed Representation Algebra (`IrRep`: Scalar / RcPtr / BigInt /
             Tagged / StructBox / VoidRep), Iterative vs. Structural Equivalence,
             Runtime Value & Heap Typing, and `PairRcPolicy` Exactness
    Part 2 — PHI Representation & Word-Count Consistency (`phiRepCheck`) and
             Dominating Tag-Guard Soundness (`irCheckTagGuards`)
    Part 3 — Dominator Tree Euler-Tour `O(1)` Queries (`irDomDominates`), Order-Theoretic
             Laws, Ancestor Equivalence, Canonical Reducible RPO (`cfgEdgesRpoReducible`),
             and SSA Def-Before-Use Dominance (`domUseOk`)
    Part 4 — Linear Perceus RC Ownership Abstract Interpretation (`rc_verify.zed`),
             Heap Ownership Invariant, Zero-Double-Free, Zero-UAF, and Zero-Leak at Exit
    Part 5 — Low-ZIR `@cryptosafe` Taint Propagation & DOIT Constant-Time Non-Interference
    Part 6 — MOP Machine-Code Verification (`Meets` Stack/Frame/Alignment/Branch Safety,
             1-Bit `#secret` Constant-Time Non-Interference, Spill Zeroization, and
             Unified End-to-End `StaticSafetyCertified` Composition)
    Part 7 — Constructive Negative-Control Counterexamples (16 theorems proving strict
             necessity of every representation, dominance, RC, frame, and CT guard)
    Part 8 — Kernel-Checked Executable Positive Witnesses (`decide`) & Zero-Trust
             Axiom Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/IrRepVerifyStaticSafetySound.lean
-/

namespace ZedVerify.IrRepVerifyStaticSafetySound

/-! ============================================================================
    Part 1: Low-ZIR Typed Representation Algebra (`IrRep`), Iterative vs.
            Structural Equivalence, Runtime Heap Typing, and `PairRcPolicy`
    ============================================================================ -/

/-- Maximum nesting depth permitted for iterative `#tagged` representation traversal.
    Mirrors `MAX_TAG_DEPTH = 64` in `zed/backend/x64_full/ir_rep_types.zed`. -/
def MAX_TAG_DEPTH : Nat := 64

/-- Concrete Perceus heap-object kind carried by `#rcPtr(RcKind)`.
    Mirrors `type RcKind` in `zed/backend/x64_full/ir_rep_types.zed`. -/
inductive RcKind where
  | rcArr
  | rcStr
  | rcMap
  | rcSet
  | rcBox
  | rcClosure
  | rcBigInt
  | rcAnyPtr
  deriving DecidableEq, Repr

/-- Discriminator tag-domain discipline for 2-word `#tagged(TagDomain, IrRep)` union values.
    Mirrors `type TagDomain` in `zed/backend/x64_full/ir_rep_types.zed`. -/
inductive TagDomain where
  | singleNonAtom
  | multiNonAtom (fingerprint : Int)
  | atomOnly
  deriving DecidableEq, Repr

/-- Explicit Low-ZIR value representation separating scalars, RC heap pointers
    (including arbitrary-precision `rcBigInt`), tagged unions, and nominal struct boxes.
    Mirrors `type IrRep` in `zed/backend/x64_full/ir_rep_types.zed`. -/
inductive IrRep where
  | scalarI64
  | scalarF64
  | rcPtr (kind : RcKind)
  | tagged (dom : TagDomain) (inner : IrRep)
  | structBox (structId : Int)
  | voidRep
  deriving DecidableEq, Repr

/-- Fail-closed error codes returned by `ir_validate_typed` and `verify_perceus_ownership`.
    Mirrors `type VerifyErr` in `zed/backend/x64_full/ir_rep_types.zed`. -/
inductive VerifyErr where
  | phiArityMismatch
  | phiRepMismatch
  | scalarPassedAsRc
  | rcDroppedTwice
  | useAfterDrop
  | liveOwnedAtReturn
  | uncheckedUnionUnwrap
  | pairRcPolicyMismatch
  | branchOwnershipMismatch
  | outOfBoundsVreg
  | invalidIr
  | cryptoViolation
  deriving DecidableEq, Repr

/-- Unified verification outcome mirroring `#ok | VerifyErr`. -/
inductive VerifyRes (α : Type) where
  | ok (val : α)
  | err (e : VerifyErr)
  deriving DecidableEq, Repr

/-- Returns `true` iff `r` is a non-RC scalar representation (`scalarI64` or `scalarF64`).
    Mirrors `rep_is_scalar` in `ir_rep_types.zed`. -/
def repIsScalar (r : IrRep) : Bool :=
  match r with
  | .scalarI64 => true
  | .scalarF64 => true
  | _ => false

/-- Returns `true` iff `r` is a direct heap-allocated RC pointer (`rcPtr` or `structBox`).
    Mirrors `rep_is_rc_ptr` in `ir_rep_types.zed`. -/
def repIsRcPtr (r : IrRep) : Bool :=
  match r with
  | .rcPtr _ => true
  | .structBox _ => true
  | _ => false

/-- Returns `true` iff `r` is an arbitrary-precision `BigInt` heap pointer (`rcPtr .rcBigInt`). -/
def repIsBigInt (r : IrRep) : Bool :=
  match r with
  | .rcPtr .rcBigInt => true
  | _ => false

/-- Returns `true` iff `r` is a nominal `StructBox` heap pointer (`structBox _`). -/
def repIsStructBox (r : IrRep) : Bool :=
  match r with
  | .structBox _ => true
  | _ => false

/-- Returns `true` iff `r` is a 2-word `tagged` union representation.
    Mirrors `rep_is_tagged` in `ir_rep_types.zed`. -/
def repIsTagged (r : IrRep) : Bool :=
  match r with
  | .tagged _ _ => true
  | _ => false

/-- Returns the ABI word count (`0`, `1`, or `2`) occupied by representation `r`.
    Mirrors `rep_word_count` in `ir_rep_types.zed`. -/
def repWordCount (r : IrRep) : Nat :=
  match r with
  | .voidRep => 0
  | .tagged _ _ => 2
  | _ => 1

/-- Nesting depth of `#tagged` wrappers in `r`. -/
def repDepth : IrRep → Nat
  | .tagged _ inner => repDepth inner + 1
  | _ => 0

/-- Exact mathematical specification of whether `r` requires Perceus RC tracking. -/
def repNeedsRc : IrRep → Bool
  | .rcPtr _ => true
  | .structBox _ => true
  | .tagged _ inner => repNeedsRc inner
  | _ => false

/-- Bounded iterative loop mirror of `rep_needs_rc` in `ir_rep_types.zed` with step fuel. -/
def repNeedsRcLoop : Nat → IrRep → Bool
  | 0, _ => false
  | _ + 1, .rcPtr _ => true
  | _ + 1, .structBox _ => true
  | fuel + 1, .tagged _ inner => repNeedsRcLoop fuel inner
  | _ + 1, _ => false

/-- Exact mirror of `rep_needs_rc` using `MAX_TAG_DEPTH = 64`. -/
def repNeedsRcIter (r : IrRep) : Bool :=
  repNeedsRcLoop MAX_TAG_DEPTH r

/-- Structural equality of `RcKind` mirroring `rc_kind_eq`. -/
def rcKindEq (a b : RcKind) : Bool :=
  decide (a = b)

/-- Structural equality of `TagDomain` mirroring `tag_domain_eq`. -/
def tagDomainEq (a b : TagDomain) : Bool :=
  match a, b with
  | .singleNonAtom, .singleNonAtom => true
  | .atomOnly, .atomOnly => true
  | .multiNonAtom ha, .multiNonAtom hb => decide (ha = hb)
  | _, _ => false

/-- Bounded iterative loop mirror of `ir_rep_eq` in `ir_rep_types.zed` with step fuel. -/
def irRepEqLoop : Nat → IrRep → IrRep → Bool
  | 0, _, _ => false
  | _ + 1, .scalarI64, .scalarI64 => true
  | _ + 1, .scalarF64, .scalarF64 => true
  | _ + 1, .voidRep, .voidRep => true
  | _ + 1, .rcPtr ka, .rcPtr kb => rcKindEq ka kb
  | _ + 1, .structBox sa, .structBox sb => decide (sa = sb)
  | fuel + 1, .tagged da ia, .tagged db ib =>
      if tagDomainEq da db then irRepEqLoop fuel ia ib else false
  | _ + 1, _, _ => false

/-- Exact mirror of `ir_rep_eq` using `MAX_TAG_DEPTH = 64`. -/
def irRepEqIter (a b : IrRep) : Bool :=
  irRepEqLoop MAX_TAG_DEPTH a b

/-! ### Representation Algebra & Iterative-to-Structural Equivalence Theorems -/

theorem repNeedsRcLoop_eq_repNeedsRc (fuel : Nat) (r : IrRep) (h : repDepth r < fuel) :
    repNeedsRcLoop fuel r = repNeedsRc r := by
  induction r generalizing fuel with
  | scalarI64 =>
    cases fuel with
    | zero => omega
    | succ _ => rfl
  | scalarF64 =>
    cases fuel with
    | zero => omega
    | succ _ => rfl
  | rcPtr _ =>
    cases fuel with
    | zero => omega
    | succ _ => rfl
  | structBox _ =>
    cases fuel with
    | zero => omega
    | succ _ => rfl
  | voidRep =>
    cases fuel with
    | zero => omega
    | succ _ => rfl
  | tagged _ inner ih =>
    cases fuel with
    | zero => simp [repDepth] at h
    | succ f =>
      simp only [repNeedsRcLoop, repNeedsRc]
      apply ih f
      simp only [repDepth] at h
      omega

theorem repNeedsRcIter_eq_repNeedsRc (r : IrRep) (h : repDepth r < MAX_TAG_DEPTH) :
    repNeedsRcIter r = repNeedsRc r :=
  repNeedsRcLoop_eq_repNeedsRc MAX_TAG_DEPTH r h

theorem tagDomainEq_eq_true_iff (a b : TagDomain) :
    tagDomainEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [tagDomainEq]

theorem irRepEqLoop_eq_true_iff (fuel : Nat) (a b : IrRep) (h : repDepth a < fuel) :
    irRepEqLoop fuel a b = true ↔ a = b := by
  induction a generalizing fuel b with
  | scalarI64 =>
    cases fuel with
    | zero => omega
    | succ _ => cases b <;> simp [irRepEqLoop]
  | scalarF64 =>
    cases fuel with
    | zero => omega
    | succ _ => cases b <;> simp [irRepEqLoop]
  | voidRep =>
    cases fuel with
    | zero => omega
    | succ _ => cases b <;> simp [irRepEqLoop]
  | rcPtr ka =>
    cases fuel with
    | zero => omega
    | succ _ => cases b <;> simp [irRepEqLoop, rcKindEq]
  | structBox sa =>
    cases fuel with
    | zero => omega
    | succ _ => cases b <;> simp [irRepEqLoop]
  | tagged da ia ih =>
    cases fuel with
    | zero => simp [repDepth] at h
    | succ f =>
      cases b with
      | tagged db ib =>
        simp only [irRepEqLoop]
        by_cases hd : tagDomainEq da db = true
        · simp only [hd, ↓reduceIte]
          have hdeq : da = db := (tagDomainEq_eq_true_iff da db).mp hd
          have hsub : repDepth ia < f := by simp only [repDepth] at h; omega
          rw [ih f ib hsub]
          constructor
          · intro hia; rw [hdeq, hia]
          · intro heq; injection heq
        · simp only [hd]
          constructor
          · intro hfalse; cases hfalse
          · intro heq
            injection heq with hdeq _
            exact absurd ((tagDomainEq_eq_true_iff da db).mpr hdeq) hd
      | scalarI64 => simp [irRepEqLoop]
      | scalarF64 => simp [irRepEqLoop]
      | rcPtr _ => simp [irRepEqLoop]
      | structBox _ => simp [irRepEqLoop]
      | voidRep => simp [irRepEqLoop]

theorem irRepEqIter_eq_true_iff (a b : IrRep) (h : repDepth a < MAX_TAG_DEPTH) :
    irRepEqIter a b = true ↔ a = b :=
  irRepEqLoop_eq_true_iff MAX_TAG_DEPTH a b h

theorem irRepEqIter_refl (a : IrRep) (h : repDepth a < MAX_TAG_DEPTH) :
    irRepEqIter a a = true :=
  (irRepEqIter_eq_true_iff a a h).mpr rfl

theorem irRepEqIter_symm (a b : IrRep) (ha : repDepth a < MAX_TAG_DEPTH)
    (heq : irRepEqIter a b = true) : irRepEqIter b a = true := by
  have hab : a = b := (irRepEqIter_eq_true_iff a b ha).mp heq
  subst hab
  exact irRepEqIter_refl a ha

theorem irRepEqIter_trans (a b c : IrRep) (ha : repDepth a < MAX_TAG_DEPTH)
    (hab : irRepEqIter a b = true) (hbc : irRepEqIter b c = true) :
    irRepEqIter a c = true := by
  have h1 : a = b := (irRepEqIter_eq_true_iff a b ha).mp hab
  subst h1
  exact hbc

theorem repIsScalar_not_needsRc (r : IrRep) (h : repIsScalar r = true) :
    repNeedsRc r = false := by
  cases r <;> simp [repIsScalar, repNeedsRc] at h ⊢

theorem repIsScalar_not_rcPtr (r : IrRep) (h : repIsScalar r = true) :
    repIsRcPtr r = false := by
  cases r <;> simp [repIsScalar, repIsRcPtr] at h ⊢

theorem repIsScalar_not_tagged (r : IrRep) (h : repIsScalar r = true) :
    repIsTagged r = false := by
  cases r <;> simp [repIsScalar, repIsTagged] at h ⊢

theorem repIsRcPtr_implies_needsRc (r : IrRep) (h : repIsRcPtr r = true) :
    repNeedsRc r = true := by
  cases r <;> simp [repIsRcPtr, repNeedsRc] at h ⊢

theorem repIsRcPtr_wordCount (r : IrRep) (h : repIsRcPtr r = true) :
    repWordCount r = 1 := by
  cases r <;> simp [repIsRcPtr, repWordCount] at h ⊢

theorem repIsBigInt_implies_rcPtr_and_needsRc (r : IrRep) (h : repIsBigInt r = true) :
    repIsRcPtr r = true ∧ repNeedsRc r = true ∧ repIsScalar r = false ∧ repWordCount r = 1 := by
  cases r with
  | rcPtr k =>
    cases k <;> simp [repIsBigInt, repIsRcPtr, repNeedsRc, repIsScalar, repWordCount] at h ⊢
  | _ => simp [repIsBigInt] at h

theorem repIsStructBox_implies_rcPtr_and_needsRc (r : IrRep) (h : repIsStructBox r = true) :
    repIsRcPtr r = true ∧ repNeedsRc r = true ∧ repIsScalar r = false ∧ repWordCount r = 1 := by
  cases r <;> simp [repIsStructBox, repIsRcPtr, repNeedsRc, repIsScalar, repWordCount] at h ⊢

theorem repWordCount_range (r : IrRep) :
    repWordCount r = 0 ∨ repWordCount r = 1 ∨ repWordCount r = 2 := by
  cases r <;> simp [repWordCount]

/-! ### Concrete Runtime Heap & Value Typing Semantics -/

/-- Concrete heap-allocated Perceus runtime object. -/
inductive HeapObj where
  | hArr (elems : List Int)
  | hStr (bytes : List Nat)
  | hMap (size : Nat)
  | hSet (size : Nat)
  | hBox (w0 w1 : Int)
  | hClosure (fnId : Nat) (envSize : Nat)
  | hBigInt (val : Int)
  | hAnyPtr (rawTag : Nat)
  | hStructBox (structId : Int) (fields : List Int)
  deriving DecidableEq, Repr

/-- Exact compatibility predicate between a runtime `HeapObj` and a static `RcKind`. -/
def objMatchesRcKind : HeapObj → RcKind → Prop
  | .hArr _, .rcArr => True
  | .hStr _, .rcStr => True
  | .hMap _, .rcMap => True
  | .hSet _, .rcSet => True
  | .hBox _ _, .rcBox => True
  | .hClosure _ _, .rcClosure => True
  | .hBigInt _, .rcBigInt => True
  | .hAnyPtr _, .rcAnyPtr => True
  | _, .rcAnyPtr => True
  | _, _ => False

/-- Runtime heap mapping non-null object addresses to `(object, refcount)`. -/
abbrev Heap := Nat → Option (HeapObj × Nat)

/-- Concrete runtime Low-ZIR value. -/
inductive RtVal where
  | vI64 (n : Int)
  | vF64 (bits : Int)
  | vPtr (addr : Nat)
  | vTagged (tag : Int) (payload : RtVal)
  | vVoid
  deriving DecidableEq, Repr

/-- ABI word count occupied by a concrete runtime value. -/
def rtValWordCount : RtVal → Nat
  | .vVoid => 0
  | .vTagged _ _ => 2
  | _ => 1

/-- Representation typing relation `ValHasRep h v r`: runtime value `v` inhabits
    Low-ZIR representation `r` under live Perceus heap `h`. -/
inductive ValHasRep (h : Heap) : RtVal → IrRep → Prop where
  | i64 (n : Int) : ValHasRep h (.vI64 n) .scalarI64
  | f64 (b : Int) : ValHasRep h (.vF64 b) .scalarF64
  | rcPtr (a : Nat) (k : RcKind) (obj : HeapObj) (rc : Nat)
      (hlook : h a = some (obj, rc))
      (hlive : rc > 0)
      (hkind : objMatchesRcKind obj k) :
      ValHasRep h (.vPtr a) (.rcPtr k)
  | structBox (a : Nat) (sid : Int) (fields : List Int) (rc : Nat)
      (hlook : h a = some (.hStructBox sid fields, rc))
      (hlive : rc > 0) :
      ValHasRep h (.vPtr a) (.structBox sid)
  | taggedSinglePayload (inner : IrRep) (v : RtVal)
      (hinner : ValHasRep h v inner) :
      ValHasRep h (.vTagged 0 v) (.tagged .singleNonAtom inner)
  | taggedSingleAtom (inner : IrRep) (tag : Int) (htag : tag > 0) :
      ValHasRep h (.vTagged tag (.vI64 0)) (.tagged .singleNonAtom inner)
  | taggedMultiPayload (fp tag : Int) (inner : IrRep) (v : RtVal)
      (htag : tag > 0) (hinner : ValHasRep h v inner) :
      ValHasRep h (.vTagged tag v) (.tagged (.multiNonAtom fp) inner)
  | taggedMultiAtom (fp tag : Int) (inner : IrRep) (htag : tag > 0) :
      ValHasRep h (.vTagged tag (.vI64 0)) (.tagged (.multiNonAtom fp) inner)
  | taggedAtomOnly (inner : IrRep) (tag : Int) (htag : tag > 0) :
      ValHasRep h (.vTagged tag (.vI64 0)) (.tagged .atomOnly inner)
  | void : ValHasRep h .vVoid .voidRep

/-- Canonical forms: every `rcPtr` value is a live heap pointer matching its `RcKind`. -/
theorem valHasRep_rcPtr_canonical (h : Heap) (v : RtVal) (k : RcKind)
    (ht : ValHasRep h v (.rcPtr k)) :
    ∃ a obj rc, v = .vPtr a ∧ h a = some (obj, rc) ∧ rc > 0 ∧ objMatchesRcKind obj k := by
  cases ht with
  | rcPtr a _ obj rc hlook hlive hkind => exact ⟨a, obj, rc, rfl, hlook, hlive, hkind⟩

/-- Canonical forms: every `rcPtr .rcBigInt` value points to a live `hBigInt` object. -/
theorem valHasRep_bigInt_canonical (h : Heap) (v : RtVal)
    (ht : ValHasRep h v (.rcPtr .rcBigInt)) :
    ∃ a n rc, v = .vPtr a ∧ h a = some (.hBigInt n, rc) ∧ rc > 0 := by
  cases ht with
  | rcPtr a _ obj rc hlook hlive hkind =>
    cases obj with
    | hBigInt n => exact ⟨a, n, rc, rfl, hlook, hlive⟩
    | _ => simp [objMatchesRcKind] at hkind

/-- Canonical forms: every `structBox sid` value points to a live `hStructBox sid`. -/
theorem valHasRep_structBox_canonical (h : Heap) (v : RtVal) (sid : Int)
    (ht : ValHasRep h v (.structBox sid)) :
    ∃ a fields rc, v = .vPtr a ∧ h a = some (.hStructBox sid fields, rc) ∧ rc > 0 := by
  cases ht with
  | structBox a _ fields rc hlook hlive => exact ⟨a, fields, rc, rfl, hlook, hlive⟩

/-- Canonical forms: scalar-typed values are NEVER heap pointers (`vPtr`).
    Justifies fail-closed `#scalarPassedAsRc` rejection on pointer derefs and RC ops. -/
theorem valHasRep_scalar_not_ptr (h : Heap) (v : RtVal) (r : IrRep)
    (hs : repIsScalar r = true) (ht : ValHasRep h v r) :
    ∀ a, v ≠ .vPtr a := by
  cases ht <;> simp [repIsScalar] at hs ⊢

/-- Canonical forms: every typed runtime value occupies exact ABI width `repWordCount r`. -/
theorem valHasRep_wordCount (h : Heap) (v : RtVal) (r : IrRep)
    (ht : ValHasRep h v r) :
    rtValWordCount v = repWordCount r := by
  cases ht <;> rfl

/-- Single-non-atom tagged union discipline: if `tag = 0`, the payload is guaranteed to
    inhabit the inner representation `inner`. -/
theorem valHasRep_singleNonAtom_zero_tag_payload (h : Heap) (inner : IrRep) (v : RtVal)
    (ht : ValHasRep h (.vTagged 0 v) (.tagged .singleNonAtom inner)) :
    ValHasRep h v inner := by
  cases ht with
  | taggedSinglePayload _ _ hinner => exact hinner
  | taggedSingleAtom _ _ htag => omega

/-- Atom-only tagged union discipline: every tag is strictly positive (`tag > 0`). -/
theorem valHasRep_atomOnly_tag_pos (h : Heap) (inner : IrRep) (tag : Int) (v : RtVal)
    (ht : ValHasRep h (.vTagged tag v) (.tagged .atomOnly inner)) :
    tag > 0 ∧ v = .vI64 0 := by
  cases ht with
  | taggedAtomOnly _ _ htag => exact ⟨htag, rfl⟩

/-! ### `s1_box_pair_rc` Child-Word RC Policy Verification (`PairRcPolicy`) -/

/-- `s1_box_pair_rc` child-word RC ownership policy matching `rt_shim.c` / `rc_meta.zed`.
    Mirrors `type PairRcPolicy` in `zed/backend/x64_full/ir_rep_types.zed`. -/
inductive PairRcPolicy where
  | pairNone
  | pairW0Rc
  | pairW1Rc
  | pairBothRc
  | pairTagZero
  | pairTagNz
  | pairTagEq (tag : Int)
  deriving DecidableEq, Repr

/-- Validates that `s1_box_pair_rc` policy `pol` matches child word representations `(w0, w1)`.
    Mirrors `pair_policy_matches_reps` in `ir_rep_types.zed`. -/
def pairPolicyMatchesReps (pol : PairRcPolicy) (w0 w1 : IrRep) : Bool :=
  let r0 := repNeedsRc w0
  let r1 := repNeedsRc w1
  match pol with
  | .pairNone => !r0 && !r1
  | .pairW0Rc => r0 && !r1
  | .pairW1Rc => !r0 && r1
  | .pairBothRc => r0 && r1
  | .pairTagZero =>
      decide (w0 = .scalarI64) &&
      match w1 with
      | .tagged .singleNonAtom inner => repNeedsRc inner
      | .tagged _ _ => false
      | _ => r1
  | .pairTagNz =>
      decide (w0 = .scalarI64) && (repIsTagged w1 || r1)
  | .pairTagEq tag =>
      decide (w0 = .scalarI64) && decide (tag > 0) &&
      match w1 with
      | .tagged (.multiNonAtom _) inner => repNeedsRc inner
      | .tagged _ _ => false
      | _ => r1

/-- Runtime `s1_box_pair_rc` drop-child decision: returns `(dropW0, dropW1)` given
    policy `pol` and runtime word-0 tag `tagVal`. -/
def pairRuntimeDropMask (pol : PairRcPolicy) (tagVal : Int) : Bool × Bool :=
  match pol with
  | .pairNone => (false, false)
  | .pairW0Rc => (true, false)
  | .pairW1Rc => (false, true)
  | .pairBothRc => (true, true)
  | .pairTagZero => (false, decide (tagVal = 0))
  | .pairTagNz => (false, decide (tagVal ≠ 0))
  | .pairTagEq t => (false, decide (tagVal = t))

/-- Soundness of static `PairRcPolicy` modes (`pairNone`, `pairW0Rc`, `pairW1Rc`, `pairBothRc`):
    if `pairPolicyMatchesReps pol w0 w1 = true`, the runtime drop mask drops a child word
    if and only if that child word's representation requires RC. -/
theorem pairPolicy_static_exact_drop_mask (pol : PairRcPolicy) (w0 w1 : IrRep) (tagVal : Int)
    (hstatic : pol = .pairNone ∨ pol = .pairW0Rc ∨ pol = .pairW1Rc ∨ pol = .pairBothRc)
    (hm : pairPolicyMatchesReps pol w0 w1 = true) :
    pairRuntimeDropMask pol tagVal = (repNeedsRc w0, repNeedsRc w1) := by
  rcases hstatic with rfl | rfl | rfl | rfl <;>
    simp only [pairPolicyMatchesReps, pairRuntimeDropMask, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢
  · rw [hm.1, hm.2]
  · rw [hm.1, hm.2]
  · rw [hm.1, hm.2]
  · rw [hm.1, hm.2]

/-- Soundness of `#pairTagZero`: word 0 is never dropped (it is `#scalarI64`), and word 1
    is dropped iff `tagVal = 0`, in which case its representation carries an RC payload. -/
theorem pairPolicy_tagZero_safe (w0 w1 : IrRep) (tagVal : Int)
    (hm : pairPolicyMatchesReps .pairTagZero w0 w1 = true) :
    w0 = .scalarI64 ∧
    (pairRuntimeDropMask .pairTagZero tagVal).1 = false ∧
    ((pairRuntimeDropMask .pairTagZero tagVal).2 = true → tagVal = 0 ∧ repNeedsRc w1 = true) := by
  simp only [pairPolicyMatchesReps, Bool.and_eq_true, decide_eq_true_eq] at hm
  refine ⟨hm.1, rfl, ?_⟩
  intro hd
  simp only [pairRuntimeDropMask, decide_eq_true_eq] at hd
  refine ⟨hd, ?_⟩
  cases w1 with
  | tagged dom inner =>
    cases dom with
    | singleNonAtom => exact hm.2
    | multiNonAtom _ => simp at hm
    | atomOnly => simp at hm
  | scalarI64 => exact hm.2
  | scalarF64 => exact hm.2
  | rcPtr _ => exact hm.2
  | structBox _ => exact hm.2
  | voidRep => exact hm.2

/-- Soundness of `#pairTagEq tag`: `tag > 0`, word 0 is `#scalarI64` (never dropped), and
    word 1 is dropped only when `tagVal = tag`, guaranteeing `repNeedsRc w1 = true`. -/
theorem pairPolicy_tagEq_safe (tag : Int) (w0 w1 : IrRep) (tagVal : Int)
    (hm : pairPolicyMatchesReps (.pairTagEq tag) w0 w1 = true) :
    w0 = .scalarI64 ∧ tag > 0 ∧
    (pairRuntimeDropMask (.pairTagEq tag) tagVal).1 = false ∧
    ((pairRuntimeDropMask (.pairTagEq tag) tagVal).2 = true → tagVal = tag ∧ repNeedsRc w1 = true) := by
  simp only [pairPolicyMatchesReps, Bool.and_eq_true, decide_eq_true_eq] at hm
  refine ⟨hm.1.1, hm.1.2, rfl, ?_⟩
  intro hd
  simp only [pairRuntimeDropMask, decide_eq_true_eq] at hd
  refine ⟨hd, ?_⟩
  cases w1 with
  | tagged dom inner =>
    cases dom with
    | multiNonAtom _ => exact hm.2
    | singleNonAtom => simp at hm
    | atomOnly => simp at hm
  | scalarI64 => exact hm.2
  | scalarF64 => exact hm.2
  | rcPtr _ => exact hm.2
  | structBox _ => exact hm.2
  | voidRep => exact hm.2

/-! ============================================================================
    Part 2: PHI Representation Consistency (`phiRepCheck`) & Dominating
            Tag-Guard Verification (`irCheckTagGuards`)
    ============================================================================ -/

/-- Checks exact word-count arity and structural `IrRep` agreement between PHI destination
    `dst` and incoming source `src`. Mirrors `phi_rep_check` in `ir_rep_types.zed`. -/
def phiRepCheck (dst src : IrRep) : VerifyRes Unit :=
  if repWordCount dst ≠ repWordCount src then
    .err .phiArityMismatch
  else if !irRepEqIter dst src then
    .err .phiRepMismatch
  else
    .ok ()

/-- `phiRepCheck` accepts iff `dst = src` (under bounded tag depth `< MAX_TAG_DEPTH`). -/
theorem phiRepCheck_ok_iff (dst src : IrRep) (hd : repDepth dst < MAX_TAG_DEPTH) :
    phiRepCheck dst src = .ok () ↔ dst = src := by
  unfold phiRepCheck
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i _ hne
        simp only [Bool.not_eq_true'] at hne
        have heq : irRepEqIter dst src = true := by
          cases hval : irRepEqIter dst src
          · exact absurd hval hne
          · rfl
        exact (irRepEqIter_eq_true_iff dst src hd).mp heq
  · intro heq
    subst heq
    have hir : irRepEqIter dst dst = true := irRepEqIter_refl dst hd
    simp [hir]

/-- `phiRepCheck` returns `.err .phiArityMismatch` whenever ABI word counts disagree. -/
theorem phiRepCheck_arity_mismatch (dst src : IrRep)
    (hw : repWordCount dst ≠ repWordCount src) :
    phiRepCheck dst src = .err .phiArityMismatch := by
  unfold phiRepCheck
  simp [hw]

/-- `phiRepCheck` returns `.err .phiRepMismatch` whenever ABI word counts agree
    but representations differ (e.g., `rcPtr .rcBigInt` vs `rcPtr .rcStr`, or
    `scalarI64` vs `rcPtr .rcArr`). -/
theorem phiRepCheck_rep_mismatch (dst src : IrRep)
    (hd : repDepth dst < MAX_TAG_DEPTH)
    (hw : repWordCount dst = repWordCount src)
    (hne : dst ≠ src) :
    phiRepCheck dst src = .err .phiRepMismatch := by
  unfold phiRepCheck
  have hir : irRepEqIter dst src = false := by
    cases hval : irRepEqIter dst src
    · rfl
    · exact absurd ((irRepEqIter_eq_true_iff dst src hd).mp hval) hne
  simp [hw, hir]

/-- Kind of tag-guard annotation attached to an instruction in `IrFunc`.
    Mirrors `type TagGuardKind` in `ir_rep_types.zed`. -/
inductive TagGuardKind where
  | guard
  | unwrap
  deriving DecidableEq, Repr

/-- Declares either a dominating `tag(vreg) == expectedTag` guard (`guard`) or a union
    payload unwrap (`unwrap`) at `(block, instIdx)` for tagged union `vreg`.
    Mirrors `struct TagGuard` in `ir_rep_types.zed`. -/
structure TagGuard where
  kind : TagGuardKind
  block : Nat
  instIdx : Nat
  vreg : Nat
  expectedTag : Int
  deriving DecidableEq, Repr

/-- Safe indexed list read with default value. Mirrors `gi` / `rep_at` in `bytes_util.zed`. -/
def listGetD {α : Type} (xs : List α) (idx : Nat) (dflt : α) : α :=
  xs[idx]?.getD dflt

/-- Precomputed Euler-tour intervals `(tin, tout)` over the `idom` tree for `O(1)`
    dominance queries. Mirrors `struct DomTree` in `zed/backend/x64_full/ir_dom.zed`. -/
structure DomTree where
  tin : List Int
  tout : List Int
  deriving DecidableEq, Repr

/-- Returns `true` iff block `defB` dominates block `useB` in exact `O(1)` time.
    Mirrors `ir_dom_dominates` in `zed/backend/x64_full/ir_dom.zed`. -/
def irDomDominates (dom : DomTree) (defB useB : Nat) : Bool :=
  let tinDef := listGetD dom.tin defB 1
  let tinUse := listGetD dom.tin useB 0
  let toutUse := listGetD dom.tout useB 1
  let toutDef := listGetD dom.tout defB 0
  decide (tinDef ≤ tinUse) && decide (toutUse ≤ toutDef)

/-- Checks whether a single `#guard` `h` strictly dominates `#unwrap` `g` at block `ub`
    with block entry indices `blockStart`. Mirrors the inner loop of `ir_check_tag_guards`
    in `ir_rep_types.zed`. -/
def guardDominatesUnwrap (dom : DomTree) (blockStart : List Nat) (ub : Nat)
    (h g : TagGuard) : Bool :=
  let isEntryG := decide (h.instIdx = listGetD blockStart h.block 0)
  let sameBlkOk := decide (h.block = ub) &&
    (decide (h.instIdx < g.instIdx) || (isEntryG && decide (h.instIdx = g.instIdx)))
  let crossBlkOk := decide (h.block ≠ ub) && irDomDominates dom h.block ub
  decide (h.kind = .guard) &&
  decide (h.vreg = g.vreg) &&
  decide (h.expectedTag = g.expectedTag) &&
  (sameBlkOk || crossBlkOk)

/-- Checks a single `TagGuard` entry `g` against all guards `allGuards`. -/
def checkOneTagGuard (numInsts numBlocks : Nat) (vblk blockStart : List Nat)
    (dom : DomTree) (reps : List IrRep) (allGuards : List TagGuard)
    (g : TagGuard) : VerifyRes Unit :=
  if g.vreg ≥ numInsts || g.instIdx ≥ numInsts || g.block ≥ numBlocks then
    .err .outOfBoundsVreg
  else
    match g.kind with
    | .guard => .ok ()
    | .unwrap =>
      let r := listGetD reps g.vreg .voidRep
      if repIsScalar r then
        .err .scalarPassedAsRc
      else if !repIsTagged r then
        .err .uncheckedUnionUnwrap
      else
        let ub := listGetD vblk g.instIdx numBlocks
        if allGuards.any (fun h => guardDominatesUnwrap dom blockStart ub h g) then
          .ok ()
        else
          .err .uncheckedUnionUnwrap

/-- Recursive worker for `irCheckTagGuards`. -/
def irCheckTagGuardsAux (numInsts numBlocks : Nat) (vblk blockStart : List Nat)
    (dom : DomTree) (reps : List IrRep) (allGuards : List TagGuard) :
    List TagGuard → VerifyRes Unit
  | [] => .ok ()
  | g :: gs =>
    match checkOneTagGuard numInsts numBlocks vblk blockStart dom reps allGuards g with
    | .ok () => irCheckTagGuardsAux numInsts numBlocks vblk blockStart dom reps allGuards gs
    | .err e => .err e

/-- Checks every `#unwrap` in `guards` is strictly dominated by a matching `#guard`
    on `(vreg, expectedTag)`. Mirrors `ir_check_tag_guards` in `ir_rep_types.zed`. -/
def irCheckTagGuards (numInsts numBlocks : Nat) (vblk blockStart : List Nat)
    (dom : DomTree) (reps : List IrRep) (guards : List TagGuard) : VerifyRes Unit :=
  irCheckTagGuardsAux numInsts numBlocks vblk blockStart dom reps guards guards

theorem irCheckTagGuardsAux_ok_iff (numInsts numBlocks : Nat) (vblk blockStart : List Nat)
    (dom : DomTree) (reps : List IrRep) (allGuards rem : List TagGuard) :
    irCheckTagGuardsAux numInsts numBlocks vblk blockStart dom reps allGuards rem = .ok () ↔
    (∀ g ∈ rem, checkOneTagGuard numInsts numBlocks vblk blockStart dom reps allGuards g = .ok ()) := by
  induction rem with
  | nil => simp [irCheckTagGuardsAux]
  | cons g gs ih =>
    simp only [irCheckTagGuardsAux, List.mem_cons]
    cases hc : checkOneTagGuard numInsts numBlocks vblk blockStart dom reps allGuards g with
    | err e =>
      constructor
      · intro h; cases h
      · intro hall
        have := hall g (Or.inl rfl)
        rw [hc] at this
        cases this
    | ok u =>
      cases u
      constructor
      · intro h x hx
        rcases hx with rfl | hx
        · exact hc
        · exact ih.mp h x hx
      · intro hall
        exact ih.mpr (fun x hx => hall x (Or.inr hx))

/-- Soundness of `irCheckTagGuards`: if verification returns `.ok ()`, then every
    `#unwrap` `g ∈ guards` has:
    1. in-bounds `vreg`, `instIdx`, and `block`,
    2. a genuine `#tagged` representation (never scalar or raw pointer), and
    3. a matching `#guard` `h ∈ guards` on `(g.vreg, g.expectedTag)` that dominates `g`. -/
theorem irCheckTagGuards_sound (numInsts numBlocks : Nat) (vblk blockStart : List Nat)
    (dom : DomTree) (reps : List IrRep) (guards : List TagGuard)
    (hok : irCheckTagGuards numInsts numBlocks vblk blockStart dom reps guards = .ok ()) :
    ∀ g ∈ guards, g.kind = .unwrap →
      g.vreg < numInsts ∧ g.instIdx < numInsts ∧ g.block < numBlocks ∧
      repIsTagged (listGetD reps g.vreg .voidRep) = true ∧
      ∃ h ∈ guards,
        h.kind = .guard ∧ h.vreg = g.vreg ∧ h.expectedTag = g.expectedTag ∧
        guardDominatesUnwrap dom blockStart (listGetD vblk g.instIdx numBlocks) h g = true := by
  have hall := (irCheckTagGuardsAux_ok_iff numInsts numBlocks vblk blockStart dom reps guards guards).mp hok
  intro g hg hkind
  have hcg := hall g hg
  unfold checkOneTagGuard at hcg
  split at hcg
  · cases hcg
  · rename_i hoob
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoob
    rw [hkind] at hcg
    dsimp only at hcg
    split at hcg
    · cases hcg
    · split at hcg
      · cases hcg
      · rename_i _ hnt
        have htag : repIsTagged (listGetD reps g.vreg .voidRep) = true := by
          cases htv : repIsTagged (listGetD reps g.vreg .voidRep)
          · simp [htv] at hnt
          · rfl
        split at hcg
        · rename_i hany
          rw [List.any_eq_true] at hany
          rcases hany with ⟨h, hhmem, hhdom⟩
          have hparts := hhdom
          unfold guardDominatesUnwrap at hparts
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
          exact ⟨by omega, by omega, by omega, htag, h, hhmem,
            hparts.1.1.1, hparts.1.1.2, hparts.1.2, hhdom⟩
        · cases hcg

/-! ============================================================================
    Part 3: Dominator Tree Euler-Tour `O(1)` Queries (`irDomDominates`),
            Order-Theoretic Laws, Ancestor Equivalence, Canonical Reducible RPO
            (`cfgEdgesRpoReducible`), and SSA Def-Before-Use (`domUseOk`)
    ============================================================================ -/

/-- Well-formed Euler-tour interval specification for a dominator tree with `nb` basic
    blocks rooted at entry block `0` with immediate-dominator parent function `idom`. -/
structure ValidEulerTour (nb : Nat) (idom : Nat → Nat) (dom : DomTree) : Prop where
  nbPos : nb > 0
  tinLen : dom.tin.length = nb
  toutLen : dom.tout.length = nb
  rootTin : listGetD dom.tin 0 1 = 1
  rootTout : listGetD dom.tout 0 0 = nb
  bounds : ∀ b < nb, 1 ≤ listGetD dom.tin b 1 ∧
      listGetD dom.tin b 1 ≤ listGetD dom.tout b 0 ∧
      listGetD dom.tout b 0 ≤ nb
  tinConsistent : ∀ b < nb, listGetD dom.tin b 1 = listGetD dom.tin b 0
  toutConsistent : ∀ b < nb, listGetD dom.tout b 1 = listGetD dom.tout b 0
  tinInj : ∀ u < nb, ∀ v < nb, listGetD dom.tin u 1 = listGetD dom.tin v 1 → u = v
  parentInBounds : ∀ b < nb, b > 0 → idom b < nb ∧ idom b ≠ b
  parentContains : ∀ b < nb, b > 0 →
      listGetD dom.tin (idom b) 1 < listGetD dom.tin b 1 ∧
      listGetD dom.tout b 0 ≤ listGetD dom.tout (idom b) 0
  laminar : ∀ u < nb, ∀ v < nb,
      (listGetD dom.tin u 1 ≤ listGetD dom.tin v 1 ∧ listGetD dom.tout v 0 ≤ listGetD dom.tout u 0) ∨
      (listGetD dom.tin v 1 ≤ listGetD dom.tin u 1 ∧ listGetD dom.tout u 0 ≤ listGetD dom.tout v 0) ∨
      listGetD dom.tout u 0 < listGetD dom.tin v 1 ∨
      listGetD dom.tout v 0 < listGetD dom.tin u 1

/-- Reflexive-transitive ancestor closure in the immediate-dominator tree `idom`. -/
inductive DomAncestor (idom : Nat → Nat) : Nat → Nat → Prop where
  | refl (u : Nat) : DomAncestor idom u u
  | step (u v : Nat) (hv : v > 0) (hanc : DomAncestor idom u (idom v)) : DomAncestor idom u v

theorem irDomDominates_eq_true_iff_valid {nb : Nat} {idom : Nat → Nat} {dom : DomTree}
    (hv : ValidEulerTour nb idom dom) {u v : Nat} (_hu : u < nb) (hvB : v < nb) :
    irDomDominates dom u v = true ↔
      listGetD dom.tin u 1 ≤ listGetD dom.tin v 1 ∧
      listGetD dom.tout v 0 ≤ listGetD dom.tout u 0 := by
  unfold irDomDominates
  rw [← hv.tinConsistent v hvB, hv.toutConsistent v hvB]
  simp [Bool.and_eq_true]

/-- Reflexivity of `irDomDominates` on valid blocks. -/
theorem irDomDominates_refl {nb : Nat} {idom : Nat → Nat} {dom : DomTree}
    (hv : ValidEulerTour nb idom dom) {b : Nat} (hb : b < nb) :
    irDomDominates dom b b = true := by
  rw [irDomDominates_eq_true_iff_valid hv hb hb]
  exact ⟨Int.le_refl _, Int.le_refl _⟩

/-- Transitivity of `irDomDominates` on valid blocks. -/
theorem irDomDominates_trans {nb : Nat} {idom : Nat → Nat} {dom : DomTree}
    (hv : ValidEulerTour nb idom dom) {a b c : Nat} (ha : a < nb) (hb : b < nb) (hc : c < nb)
    (hab : irDomDominates dom a b = true) (hbc : irDomDominates dom b c = true) :
    irDomDominates dom a c = true := by
  rw [irDomDominates_eq_true_iff_valid hv ha hb] at hab
  rw [irDomDominates_eq_true_iff_valid hv hb hc] at hbc
  rw [irDomDominates_eq_true_iff_valid hv ha hc]
  exact ⟨Int.le_trans hab.1 hbc.1, Int.le_trans hbc.2 hab.2⟩

/-- Antisymmetry of `irDomDominates` on valid blocks (partial order). -/
theorem irDomDominates_antisymm {nb : Nat} {idom : Nat → Nat} {dom : DomTree}
    (hv : ValidEulerTour nb idom dom) {a b : Nat} (ha : a < nb) (hb : b < nb)
    (hab : irDomDominates dom a b = true) (hba : irDomDominates dom b a = true) :
    a = b := by
  rw [irDomDominates_eq_true_iff_valid hv ha hb] at hab
  rw [irDomDominates_eq_true_iff_valid hv hb ha] at hba
  exact hv.tinInj a ha b hb (Int.le_antisymm hab.1 hba.1)

/-- Entry block `0` dominates every valid block `b < nb`. -/
theorem irDomDominates_root {nb : Nat} {idom : Nat → Nat} {dom : DomTree}
    (hv : ValidEulerTour nb idom dom) {b : Nat} (hb : b < nb) :
    irDomDominates dom 0 b = true := by
  rw [irDomDominates_eq_true_iff_valid hv hv.nbPos hb]
  have hbnds := hv.bounds b hb
  rw [hv.rootTin, hv.rootTout]
  exact ⟨hbnds.1, hbnds.2.2⟩

/-- Immediate-dominator parent dominates its child in `O(1)` Euler-tour time. -/
theorem irDomDominates_idom {nb : Nat} {idom : Nat → Nat} {dom : DomTree}
    (hv : ValidEulerTour nb idom dom) {b : Nat} (hb : b < nb) (hbpos : b > 0) :
    irDomDominates dom (idom b) b = true := by
  have hp := hv.parentInBounds b hb hbpos
  have hc := hv.parentContains b hb hbpos
  rw [irDomDominates_eq_true_iff_valid hv hp.1 hb]
  exact ⟨Int.le_of_lt hc.1, hc.2⟩

/-- Strengthened `DomAncestor` preserves `< nb` bounds and implies `irDomDominates`. -/
theorem domAncestor_bounds_and_dom {nb : Nat} {idom : Nat → Nat} {dom : DomTree}
    (hv : ValidEulerTour nb idom dom) {u v : Nat} (hvB : v < nb)
    (hanc : DomAncestor idom u v) :
    u < nb ∧ irDomDominates dom u v = true := by
  induction hanc with
  | refl => exact ⟨hvB, irDomDominates_refl hv hvB⟩
  | step b hbpos _ ih =>
    have hp := hv.parentInBounds b hvB hbpos
    have ⟨haB, h1⟩ := ih hp.1
    have h2 := irDomDominates_idom hv hvB hbpos
    exact ⟨haB, irDomDominates_trans hv haB hp.1 hvB h1 h2⟩

/-- Soundness of Euler-tour dominance with respect to `idom` ancestry:
    every `DomAncestor idom u v` implies `irDomDominates dom u v = true`. -/
theorem domAncestor_implies_irDomDominates {nb : Nat} {idom : Nat → Nat} {dom : DomTree}
    (hv : ValidEulerTour nb idom dom) {u v : Nat} (hvB : v < nb)
    (hanc : DomAncestor idom u v) :
    irDomDominates dom u v = true :=
  (domAncestor_bounds_and_dom hv hvB hanc).2

/-- Tree property of dominance: if both `a` and `b` dominate `c`, then either `a`
    dominates `b` or `b` dominates `a` (dominators of any block are linearly ordered). -/
theorem irDomDominates_linear_ancestors {nb : Nat} {idom : Nat → Nat} {dom : DomTree}
    (hv : ValidEulerTour nb idom dom) {a b c : Nat}
    (ha : a < nb) (hb : b < nb) (hc : c < nb)
    (hac : irDomDominates dom a c = true) (hbc : irDomDominates dom b c = true) :
    irDomDominates dom a b = true ∨ irDomDominates dom b a = true := by
  rw [irDomDominates_eq_true_iff_valid hv ha hc] at hac
  rw [irDomDominates_eq_true_iff_valid hv hb hc] at hbc
  have hcB := hv.bounds c hc
  rcases hv.laminar a ha b hb with hab | hba | hdisj1 | hdisj2
  · left; exact (irDomDominates_eq_true_iff_valid hv ha hb).mpr hab
  · right; exact (irDomDominates_eq_true_iff_valid hv hb ha).mpr hba
  · omega
  · omega

/-! ### Canonical Reducible RPO Validation (`cfg_edges_rpo_reducible`) -/

/-- CFG successor representation `(s0, s1)` with `-1` meaning absent. -/
structure CfgGraph where
  numBlocks : Nat
  s0 : List Int
  s1 : List Int
  deriving DecidableEq, Repr

/-- Directed CFG edge relation `CfgEdge g u v`. -/
def CfgEdge (g : CfgGraph) (u v : Nat) : Prop :=
  u < g.numBlocks ∧ v < g.numBlocks ∧
  (listGetD g.s0 u (-1) = v ∨ listGetD g.s1 u (-1) = v)

/-- Checks whether a single block `u`'s outgoing edges satisfy canonical RPO reducibility:
    every outgoing edge `u → v` is either forward (`v > u`) or a dominated back-edge
    (`irDomDominates dom v u = true`). Mirrors `cfg_edges_rpo_reducible` in `ir_dom.zed`. -/
def rpoBlockEdgesOk (g : CfgGraph) (dom : DomTree) (u : Nat) : Bool :=
  let t0 := listGetD g.s0 u (-1)
  let t1 := listGetD g.s1 u (-1)
  let ok0 := decide (t0 < 0) || decide (t0 > (u : Int)) || irDomDominates dom t0.toNat u
  let ok1 := decide (t1 < 0) || decide (t1 > (u : Int)) || irDomDominates dom t1.toNat u
  ok0 && ok1

/-- Checks all blocks `0 ..< g.numBlocks` for canonical RPO reducibility. -/
def cfgEdgesRpoReducible (g : CfgGraph) (dom : DomTree) : Bool :=
  (List.range g.numBlocks).all (fun u => rpoBlockEdgesOk g dom u)

/-- Soundness of `cfgEdgesRpoReducible`: every CFG edge `u → v` is either a strictly
    forward RPO edge (`u < v`) or a back-edge (`v ≤ u`) whose target `v` dominates `u`. -/
theorem cfgEdgesRpoReducible_sound (g : CfgGraph) (dom : DomTree)
    (hok : cfgEdgesRpoReducible g dom = true) :
    ∀ u v, CfgEdge g u v → u < v ∨ (v ≤ u ∧ irDomDominates dom v u = true) := by
  unfold cfgEdgesRpoReducible at hok
  rw [List.all_eq_true] at hok
  intro u v ⟨hu, _, hedge⟩
  have hblk := hok u (List.mem_range.mpr hu)
  unfold rpoBlockEdgesOk at hblk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hblk
  rcases hedge with hs0 | hs1
  · rcases hblk.1 with (hneg | hgt) | hdom
    · omega
    · left; omega
    · by_cases hlt : u < v
      · exact Or.inl hlt
      · right
        have hnat : (listGetD g.s0 u (-1)).toNat = v := by rw [hs0]; simp
        rw [hnat] at hdom
        exact ⟨by omega, hdom⟩
  · rcases hblk.2 with (hneg | hgt) | hdom
    · omega
    · left; omega
    · by_cases hlt : u < v
      · exact Or.inl hlt
      · right
        have hnat : (listGetD g.s1 u (-1)).toNat = v := by rw [hs1]; simp
        rw [hnat] at hdom
        exact ⟨by omega, hdom⟩

/-- Every non-empty CFG cycle in an RPO-reducible graph contains a back-edge `(u, v)`
    with `v ≤ u` where `v` dominates `u` (ruling out irreducible multi-entry loops). -/
def CfgPath (g : CfgGraph) : List Nat → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => CfgEdge g u v ∧ CfgPath g (v :: rest)

/-- Helper: if every step along a path strictly increases block index, the last node is
    strictly greater than the first. -/
theorem path_strictly_increasing_end_gt (g : CfgGraph) :
    ∀ (xs : List Nat) (a b : Nat),
      CfgPath g (a :: xs) →
      (xs ≠ []) →
      (a :: xs).getLast (List.cons_ne_nil a xs) = b →
      (∀ u v, CfgEdge g u v → u < v → True) →
      (∀ p q, (p, q) ∈ (a :: xs).zip xs → p < q) →
      a < b := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons x rest ih =>
    intro a b hpath _ hlast _ hinc
    have hax : a < x := hinc a x (by simp)
    cases rest with
    | nil =>
      simp at hlast
      omega
    | cons y ys =>
      have hpath' : CfgPath g (x :: y :: ys) := hpath.2
      have hlast' : (x :: y :: ys).getLast (List.cons_ne_nil x (y :: ys)) = b := by
        simpa using hlast
      have hinc' : ∀ p q, (p, q) ∈ (x :: y :: ys).zip (y :: ys) → p < q := by
        intro p q hmem
        exact hinc p q (List.mem_cons_of_mem _ hmem)
      have hxb := ih x b hpath' (List.cons_ne_nil y ys) hlast' (fun _ _ _ _ => trivial) hinc'
      omega

/-- Fundamental Reducibility Theorem: in any RPO-reducible CFG, every cycle
    `a → ... → a` (length ≥ 1 edge) MUST contain a dominated back-edge `(u, v)`
    satisfying `v ≤ u ∧ irDomDominates dom v u = true`. -/
theorem rpo_reducible_cycle_has_dominated_backedge (g : CfgGraph) (dom : DomTree)
    (hrpo : cfgEdgesRpoReducible g dom = true)
    (a : Nat) (xs : List Nat)
    (hne : xs ≠ [])
    (hpath : CfgPath g (a :: xs))
    (hcyc : (a :: xs).getLast (List.cons_ne_nil a xs) = a) :
    ∃ u v, (u, v) ∈ (a :: xs).zip xs ∧ CfgEdge g u v ∧ v ≤ u ∧ irDomDominates dom v u = true := by
  have hsound := cfgEdgesRpoReducible_sound g dom hrpo
  -- Prove by contradiction: if no edge is a dominated back-edge, every edge is strictly increasing.
  apply Classical.byContradiction
  intro hno
  have hall_inc : ∀ p q, (p, q) ∈ (a :: xs).zip xs → p < q := by
    intro p q hmem
    -- Every adjacent pair in a valid CfgPath is a CfgEdge.
    have hedge : CfgEdge g p q := by
      clear hno hcyc hne
      induction xs generalizing a with
      | nil => simp at hmem
      | cons x rest ih =>
        simp only [List.zip_cons_cons, List.mem_cons] at hmem
        rcases hmem with heq | htail
        · injection heq with hp hq
          subst hp; subst hq
          exact hpath.1
        · exact ih x hpath.2 htail
    rcases hsound p q hedge with hlt | ⟨hle, hdom⟩
    · exact hlt
    · exfalso
      exact hno ⟨p, q, hmem, hedge, hle, hdom⟩
  have hlt := path_strictly_increasing_end_gt g xs a a hpath hne hcyc (fun _ _ _ _ => trivial) hall_inc
  omega

/-! ### SSA Def-Before-Use Dominance (`opnd_ok` / `ir_dom_fast`) -/

/-- Returns `true` iff SSA value `u` dominates and precedes its use at instruction `curI`.
    Mirrors `opnd_ok` in `zed/backend/x64_full/ir_validate.zed` and `ir_dom_fast` in
    `zed/backend/x64_full/ir_validate_wipe.zed` (formerly dom_use_ok). -/
def domUseOk (dom : DomTree) (vblk : List Nat) (numBlocks : Nat) (u curI : Nat) : Bool :=
  let ub := listGetD vblk u numBlocks
  let ib := listGetD vblk curI numBlocks
  decide (u < curI) && decide (ub < numBlocks) && decide (ib < numBlocks) &&
  (decide (ub = ib) || irDomDominates dom ub ib)

/-- Soundness of `domUseOk`: if `domUseOk dom vblk numBlocks u curI = true`, then
    either `u` is defined earlier in the same block (`ub = ib ∧ u < curI`) or `u`'s
    defining block strictly dominates `curI`'s block (`irDomDominates dom ub ib = true`). -/
theorem domUseOk_sound (dom : DomTree) (vblk : List Nat) (numBlocks u curI : Nat)
    (hok : domUseOk dom vblk numBlocks u curI = true) :
    u < curI ∧
    listGetD vblk u numBlocks < numBlocks ∧
    listGetD vblk curI numBlocks < numBlocks ∧
    (listGetD vblk u numBlocks = listGetD vblk curI numBlocks ∨
     irDomDominates dom (listGetD vblk u numBlocks) (listGetD vblk curI numBlocks) = true) := by
  unfold domUseOk at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩

/-- Transitivity of SSA dominance across def-use chains: if `u` dominates `v` and `v`
    dominates `w`, then `u` dominates `w` under a valid Euler-tour dominator tree. -/
theorem domUseOk_trans {nb : Nat} {idom : Nat → Nat} {dom : DomTree}
    (hv : ValidEulerTour nb idom dom) (vblk : List Nat) {u v w : Nat}
    (huv : domUseOk dom vblk nb u v = true)
    (hvw : domUseOk dom vblk nb v w = true) :
    domUseOk dom vblk nb u w = true := by
  have ⟨h1, hub, hvb, hdom1⟩ := domUseOk_sound dom vblk nb u v huv
  have ⟨h2, _, hwb, hdom2⟩ := domUseOk_sound dom vblk nb v w hvw
  unfold domUseOk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by omega, hub⟩, hwb⟩, ?_⟩
  rcases hdom1 with heq1 | hd1
  · rcases hdom2 with heq2 | hd2
    · left; omega
    · right; rw [heq1]; exact hd2
  · rcases hdom2 with heq2 | hd2
    · right; rw [← heq2]; exact hd1
    · right; exact irDomDominates_trans hv hub hvb hwb hd1 hd2

/-! ============================================================================
    Part 4: Linear Perceus RC Ownership Abstract Interpretation (`rc_verify.zed`),
            Heap Ownership Invariant, Zero-Double-Free, Zero-UAF, & Zero-Leak
    ============================================================================ -/

/-- Linear Perceus ownership state tracked per SSA vreg across CFG edges.
    Mirrors `type RcOwnership` in `zed/backend/x64_full/ir_rep_types.zed`. -/
inductive RcOwnership where
  | untracked
  | owned
  | borrowed
  | moved
  | dead
  deriving DecidableEq, Repr

/-- Bijective integer encoding of `RcOwnership` (`0..=4`).
    Mirrors `own_to_int` and `OWN_CODE` in `ir_rep_types.zed`. -/
def ownToInt : RcOwnership → Int
  | .untracked => 0
  | .owned => 1
  | .borrowed => 2
  | .moved => 3
  | .dead => 4

/-- Decodes integer ownership code `0..=4` back to `RcOwnership`, failing closed to `.dead`.
    Mirrors `int_to_own` in `ir_rep_types.zed`. -/
def intToOwn (code : Int) : RcOwnership :=
  if code = 0 then .untracked
  else if code = 1 then .owned
  else if code = 2 then .borrowed
  else if code = 3 then .moved
  else .dead

theorem intToOwn_ownToInt (o : RcOwnership) : intToOwn (ownToInt o) = o := by
  cases o <;> rfl

theorem intToOwn_out_of_range_fail_closed (code : Int) (h : code < 0 ∨ code > 4) :
    intToOwn code = .dead := by
  unfold intToOwn
  rcases h with hlt | hgt <;>
    (repeat' split) <;> try rfl
  all_goals omega

/-- Returns `true` iff ownership state `o` is `.dead` or `.moved` (cannot be read or dropped).
    Mirrors `is_dead_or_moved` in `rc_verify.zed`. -/
def isDeadOrMoved (o : RcOwnership) : Bool :=
  match o with
  | .dead => true
  | .moved => true
  | _ => false

/-- Call-argument or parameter ownership transfer mode.
    Mirrors `type ArgOwnMode` in `ir_rep_types.zed`. -/
inductive ArgOwnMode where
  | argBorrowed
  | argOwned
  deriving DecidableEq, Repr

/-- Explicit Perceus RC and pointer-dereference operation attached to an `IrFunc` instruction.
    Mirrors `type RcOpKind` in `ir_rep_types.zed`. -/
inductive RcOpKind where
  | rcAlloc
  | rcDup
  | rcDrop
  | rcBorrow
  | rcCallArg (mode : ArgOwnMode)
  | rcPairBox (pol : PairRcPolicy)
  | rcDeref
  | rcParam (mode : ArgOwnMode)
  deriving DecidableEq, Repr

/-- Associates an RC ownership event with `instIdx` and target vreg(s).
    Mirrors `struct RcOp` in `ir_rep_types.zed`. -/
structure RcOp where
  instIdx : Nat
  kind : RcOpKind
  vreg : Nat
  auxVreg : Option Nat
  deriving DecidableEq, Repr

/-- Functional ownership map `vreg ↦ RcOwnership`. -/
abbrev OwnState := Nat → RcOwnership

/-- Pointwise update of `OwnState`. -/
def ownSet (st : OwnState) (v : Nat) (o : RcOwnership) : OwnState :=
  fun x => if x = v then o else st x

/-- Applies one `#rcPairBox(pol)` event, validating child policies and consuming owned
    RC children. Mirrors `apply_pair_box` in `zed/backend/x64_full/rc_verify.zed`. -/
def applyPairBox (reps : Nat → IrRep) (st : OwnState) (op : RcOp)
    (pol : PairRcPolicy) : VerifyRes OwnState :=
  match op.auxVreg with
  | none => .err .outOfBoundsVreg
  | some w =>
    let v := op.vreg
    if !pairPolicyMatchesReps pol (reps v) (reps w) then
      .err .pairRcPolicyMismatch
    else
      let r0 := repNeedsRc (reps v)
      let r1 := repNeedsRc (reps w)
      let c0 := st v
      let c1 := st w
      if (r0 && isDeadOrMoved c0) || (r1 && isDeadOrMoved c1) then
        .err .useAfterDrop
      else
        let s1 := if r0 && decide (c0 = .owned) then ownSet st v .moved else st
        let s2 := if r1 && decide (c1 = .owned) then ownSet s1 w .moved else s1
        let s3 := if repNeedsRc (reps op.instIdx) then ownSet s2 op.instIdx .owned else s2
        .ok s3

/-- Applies one explicit `RcOp` transition to ownership state `st`, failing closed on
    scalar-as-RC, double-drop, use-after-drop, or pair-policy violations.
    Mirrors `apply_rc_op` in `zed/backend/x64_full/rc_verify.zed`. -/
def applyRcOp (reps : Nat → IrRep) (st : OwnState) (op : RcOp) : VerifyRes OwnState :=
  let v := op.vreg
  let rv := repNeedsRc (reps v)
  let cv := st v
  match op.kind with
  | .rcParam mode =>
    if !rv then
      match mode with
      | .argOwned => .err .scalarPassedAsRc
      | .argBorrowed => .ok st
    else
      .ok (ownSet st v (match mode with | .argOwned => .owned | .argBorrowed => .borrowed))
  | .rcAlloc =>
    if !rv then .err .scalarPassedAsRc
    else .ok (ownSet st v .owned)
  | .rcDup =>
    if !rv then .err .scalarPassedAsRc
    else if isDeadOrMoved cv then .err .useAfterDrop
    else
      match op.auxVreg with
      | some aux =>
        if !repNeedsRc (reps aux) then .err .scalarPassedAsRc
        else .ok (ownSet st aux .owned)
      | none => .ok (ownSet st v .owned)
  | .rcDrop =>
    if !rv then .err .scalarPassedAsRc
    else if cv ≠ .owned then .err .rcDroppedTwice
    else .ok (ownSet st v .dead)
  | .rcBorrow =>
    if !rv then .err .scalarPassedAsRc
    else
      match op.auxVreg with
      | some aux =>
        if isDeadOrMoved (st aux) then .err .useAfterDrop
        else .ok (ownSet st v .borrowed)
      | none => .ok (ownSet st v .borrowed)
  | .rcCallArg mode =>
    if !rv then
      match mode with
      | .argOwned => .err .scalarPassedAsRc
      | .argBorrowed => .ok st
    else if isDeadOrMoved cv then .err .useAfterDrop
    else
      match mode with
      | .argOwned =>
        if cv = .owned then .ok (ownSet st v .moved)
        else .err .useAfterDrop
      | .argBorrowed => .ok st
  | .rcPairBox pol => applyPairBox reps st op pol
  | .rcDeref =>
    if !rv then .err .scalarPassedAsRc
    else if isDeadOrMoved cv then .err .useAfterDrop
    else .ok st

/-- Verifies no unreturned `#owned` vregs remain live at a return or tail-call exit.
    Mirrors former helper check_exit_live (refactored/removed from `zed/backend/x64_full/rc_verify.zed`). -/
def checkExitLive (numInsts : Nat) (ret0 ret1 : Option Nat) (st : OwnState) : VerifyRes Unit :=
  if (List.range numInsts).all (fun v =>
      decide (some v = ret0) || decide (some v = ret1) || decide (st v ≠ .owned)) then
    .ok ()
  else
    .err .liveOwnedAtReturn

/-! ### Perceus Ownership Safety & Fail-Closed Rejection Theorems -/

/-- Rejects any `#rcAlloc`, `#rcDup`, `#rcDrop`, `#rcBorrow`, or `#rcDeref` on a non-RC scalar. -/
theorem applyRcOp_rejects_scalar (reps : Nat → IrRep) (st : OwnState) (op : RcOp)
    (hsc : repNeedsRc (reps op.vreg) = false)
    (hk : op.kind = .rcAlloc ∨ op.kind = .rcDup ∨ op.kind = .rcDrop ∨
          op.kind = .rcBorrow ∨ op.kind = .rcDeref ∨
          op.kind = .rcParam .argOwned ∨ op.kind = .rcCallArg .argOwned) :
    applyRcOp reps st op = .err .scalarPassedAsRc := by
  rcases hk with h | h | h | h | h | h | h <;> simp [applyRcOp, h, hsc]

/-- Rejects double-drop or dropping a non-owned (`.dead`, `.moved`, `.borrowed`, `.untracked`) vreg. -/
theorem applyRcOp_rejects_double_drop (reps : Nat → IrRep) (st : OwnState) (op : RcOp)
    (hrc : repNeedsRc (reps op.vreg) = true)
    (hk : op.kind = .rcDrop)
    (hno : st op.vreg ≠ .owned) :
    applyRcOp reps st op = .err .rcDroppedTwice := by
  simp [applyRcOp, hk, hrc, hno]

/-- After `#rcDrop` succeeds on `v`, `v` transitions to `.dead`, so any immediate second
    `#rcDrop` on `v` is guaranteed to return `.err .rcDroppedTwice`. -/
theorem applyRcOp_drop_then_drop_rejected (reps : Nat → IrRep) (st st' : OwnState)
    (idx1 idx2 v : Nat)
    (h1 : applyRcOp reps st ⟨idx1, .rcDrop, v, none⟩ = .ok st') :
    applyRcOp reps st' ⟨idx2, .rcDrop, v, none⟩ = .err .rcDroppedTwice := by
  unfold applyRcOp at h1
  dsimp only at h1
  split at h1
  · cases h1
  · split at h1
    · cases h1
    · injection h1 with hst
      subst hst
      rename_i hrc _
      have hrc' : repNeedsRc (reps v) = true := by
        cases hval : repNeedsRc (reps v)
        · simp [hval] at hrc
        · rfl
      apply applyRcOp_rejects_double_drop reps (ownSet st v .dead) ⟨idx2, .rcDrop, v, none⟩ hrc' rfl
      simp [ownSet]

/-- Rejects use-after-drop / use-after-move on `#rcDeref`, `#rcDup`, or `#rcCallArg`. -/
theorem applyRcOp_rejects_use_after_drop (reps : Nat → IrRep) (st : OwnState) (op : RcOp)
    (hrc : repNeedsRc (reps op.vreg) = true)
    (hdead : isDeadOrMoved (st op.vreg) = true)
    (hk : op.kind = .rcDeref ∨ op.kind = .rcDup ∨
          op.kind = .rcCallArg .argBorrowed ∨ op.kind = .rcCallArg .argOwned) :
    applyRcOp reps st op = .err .useAfterDrop := by
  rcases hk with h | h | h | h <;> simp [applyRcOp, h, hrc, hdead]

/-- After `#rcDrop` succeeds on `v`, any `#rcDeref` on `v` returns `.err .useAfterDrop`. -/
theorem applyRcOp_drop_then_deref_rejected (reps : Nat → IrRep) (st st' : OwnState)
    (idx1 idx2 v : Nat)
    (h1 : applyRcOp reps st ⟨idx1, .rcDrop, v, none⟩ = .ok st') :
    applyRcOp reps st' ⟨idx2, .rcDeref, v, none⟩ = .err .useAfterDrop := by
  unfold applyRcOp at h1
  dsimp only at h1
  split at h1
  · cases h1
  · split at h1
    · cases h1
    · injection h1 with hst
      subst hst
      rename_i hrc _
      have hrc' : repNeedsRc (reps v) = true := by
        cases hval : repNeedsRc (reps v)
        · simp [hval] at hrc
        · rfl
      apply applyRcOp_rejects_use_after_drop reps (ownSet st v .dead) ⟨idx2, .rcDeref, v, none⟩
        hrc' (by simp [ownSet, isDeadOrMoved]) (Or.inl rfl)

/-- After passing an `#owned` vreg `v` to `#rcCallArg .argOwned`, `v` becomes `.moved`,
    so any subsequent `#rcDrop` or `#rcDeref` on `v` is rejected fail-closed. -/
theorem applyRcOp_move_then_use_rejected (reps : Nat → IrRep) (st st' : OwnState)
    (idx1 idx2 v : Nat)
    (h1 : applyRcOp reps st ⟨idx1, .rcCallArg .argOwned, v, none⟩ = .ok st') :
    applyRcOp reps st' ⟨idx2, .rcDeref, v, none⟩ = .err .useAfterDrop ∧
    applyRcOp reps st' ⟨idx2, .rcDrop, v, none⟩ = .err .rcDroppedTwice := by
  unfold applyRcOp at h1
  dsimp only at h1
  split at h1
  · cases h1
  · split at h1
    · cases h1
    · split at h1
      · injection h1 with hst
        subst hst
        rename_i hrc _ _
        have hrc' : repNeedsRc (reps v) = true := by
          cases hval : repNeedsRc (reps v)
          · simp [hval] at hrc
          · rfl
        constructor
        · exact applyRcOp_rejects_use_after_drop reps (ownSet st v .moved)
            ⟨idx2, .rcDeref, v, none⟩ hrc' (by simp [ownSet, isDeadOrMoved]) (Or.inl rfl)
        · exact applyRcOp_rejects_double_drop reps (ownSet st v .moved)
            ⟨idx2, .rcDrop, v, none⟩ hrc' rfl (by simp [ownSet])
      · cases h1

/-- Zero-leak exit soundness: if `checkExitLive` returns `.ok ()`, then every vreg
    `v < numInsts` that is not returned in `ret0` or `ret1` has ownership `≠ .owned`. -/
theorem checkExitLive_zero_leaks (numInsts : Nat) (ret0 ret1 : Option Nat) (st : OwnState)
    (hok : checkExitLive numInsts ret0 ret1 st = .ok ()) :
    ∀ v < numInsts, some v ≠ ret0 → some v ≠ ret1 → st v ≠ .owned := by
  unfold checkExitLive at hok
  split at hok
  · rename_i hall
    rw [List.all_eq_true] at hall
    intro v hv hr0 hr1
    have hmem := hall v (List.mem_range.mpr hv)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
    rcases hmem with (h0 | h1) | hne
    · exact absurd h0 hr0
    · exact absurd h1 hr1
    · exact hne
  · cases hok

/-- Concrete heap-ownership invariant connecting abstract `OwnState` to live runtime
    values `env : Nat → RtVal` and heap `h : Heap`:
    1. Every `.owned` or `.borrowed` vreg `v` has `repNeedsRc (reps v) = true` and a live
       value inhabiting `reps v` in `h`.
    2. Every vreg `v` with `reps v = .rcPtr k` or `.structBox sid` in `.owned` or `.borrowed`
       points to a live heap object with `rc ≥ 1`. -/
structure HeapOwnInv (numInsts : Nat) (reps : Nat → IrRep) (h : Heap)
    (env : Nat → RtVal) (st : OwnState) : Prop where
  liveOwned : ∀ v < numInsts, st v = .owned →
      repNeedsRc (reps v) = true ∧ ValHasRep h (env v) (reps v)
  liveBorrowed : ∀ v < numInsts, st v = .borrowed →
      repNeedsRc (reps v) = true ∧ ValHasRep h (env v) (reps v)

/-- If `HeapOwnInv` holds and `applyRcOp` accepts `#rcDeref` on an in-bounds `rcPtr` vreg
    whose ownership is `.owned` or `.borrowed`, the dereferenced pointer is guaranteed live
    (`rc > 0`) in the heap (memory safety: zero use-after-free). -/
theorem heapOwnInv_deref_live {numInsts : Nat} {reps : Nat → IrRep} {h : Heap}
    {env : Nat → RtVal} {st st' : OwnState} {idx v : Nat} {k : RcKind}
    (hinv : HeapOwnInv numInsts reps h env st)
    (hv : v < numInsts)
    (hrep : reps v = .rcPtr k)
    (hactive : st v = .owned ∨ st v = .borrowed)
    (hop : applyRcOp reps st ⟨idx, .rcDeref, v, none⟩ = .ok st') :
    st' = st ∧ ∃ a obj rc, env v = .vPtr a ∧ h a = some (obj, rc) ∧ rc > 0 ∧ objMatchesRcKind obj k := by
  have hrc : repNeedsRc (reps v) = true := by rw [hrep]; rfl
  have hnd : isDeadOrMoved (st v) = false := by
    rcases hactive with ho | hb
    · simp [ho, isDeadOrMoved]
    · simp [hb, isDeadOrMoved]
  have hstEq : st' = st := by
    unfold applyRcOp at hop
    simp [hrc, hnd] at hop
    exact hop.symm
  have hval : ValHasRep h (env v) (.rcPtr k) := by
    rw [← hrep]
    rcases hactive with ho | hb
    · exact (hinv.liveOwned v hv ho).2
    · exact (hinv.liveBorrowed v hv hb).2
  exact ⟨hstEq, valHasRep_rcPtr_canonical h (env v) k hval⟩

/-- Exact CFG join discipline (`merge_succ` in `rc_verify.zed`): two incoming predecessor
    states `s1` and `s2` merge iff they agree on every vreg `0 ..< numInsts`. -/
def mergeOwnStates (numInsts : Nat) (s1 s2 : OwnState) : VerifyRes OwnState :=
  if (List.range numInsts).all (fun v => decide (s1 v = s2 v)) then
    .ok s1
  else
    .err .branchOwnershipMismatch

theorem mergeOwnStates_ok_iff (numInsts : Nat) (s1 s2 : OwnState) :
    mergeOwnStates numInsts s1 s2 = .ok s1 ↔ ∀ v < numInsts, s1 v = s2 v := by
  unfold mergeOwnStates
  constructor
  · intro h v hv
    split at h
    · rename_i hall
      rw [List.all_eq_true] at hall
      have := hall v (List.mem_range.mpr hv)
      simpa using this
    · cases h
  · intro hall
    have htrue : (List.range numInsts).all (fun v => decide (s1 v = s2 v)) = true := by
      rw [List.all_eq_true]
      intro v hv
      simp [hall v (List.mem_range.mp hv)]
    simp [htrue]


/-! ============================================================================
    Part 5: Low-ZIR `@cryptosafe` Taint Propagation & DOIT Constant-Time
            Non-Interference (`zed/backend/x64_full/ir_validate.zed`)
    ============================================================================ -/

/-- Low-ZIR instruction opcode classification relevant to `@cryptosafe` DOIT enforcement.
    Mirrors `IR` opcodes checked by `ir_check_cryptosafe` in `ir_validate.zed`. -/
inductive IrOp where
  | constI64
  | add
  | sub
  | mul
  | div
  | mod
  | andOp
  | orOp
  | xorOp
  | shl
  | sar
  | shr
  | select
  | popcnt
  | lzcnt
  | tzcnt
  | fadd
  | fmul
  | fma
  | f64ToBits
  | f64FromBits
  | loadI64
  | storeI64
  | loadF64
  | storeF64
  | rodataLutLoad
  | brIf
  | jmp
  | callDirect
  | callIndirect
  | tailCallIndirect
  | ret
  deriving DecidableEq, Repr

/-- Exact mirror of `ir_check_cryptosafe` for a single instruction with propagated
    operand taint bits `(t0, t1, t2)`. -/
def irCheckCryptosafeInst (op : IrOp) (t0 t1 t2 : Bool) : Bool :=
  let badDiv := decide (op = .div ∨ op = .mod)
  let badBit := decide (op = .popcnt ∨ op = .lzcnt ∨ op = .tzcnt)
  let badSh := decide (op = .shl ∨ op = .sar ∨ op = .shr) && t1
  let badBr := decide (op = .brIf) && t0
  let badMem := decide (op = .loadI64 ∨ op = .storeI64 ∨ op = .loadF64 ∨
                        op = .storeF64 ∨ op = .rodataLutLoad) && t0
  let badFp := decide (op = .fadd ∨ op = .fmul ∨ op = .fma ∨
                       op = .f64ToBits ∨ op = .f64FromBits) && (t0 || t1 || t2)
  let badInd := decide (op = .callIndirect ∨ op = .tailCallIndirect) && t0
  !(badDiv || badBit || badSh || badBr || badMem || badFp || badInd)

/-- Observable microarchitectural side-channel leakage of executing a Low-ZIR instruction
    with concrete operand values `(v0, v1)`. -/
inductive IrLeakage where
  | none
  | branchCond (cond : Int)
  | memAddr (addr : Int)
  | shiftCount (cnt : Int)
  | indirectTarget (target : Int)
  | varLatencyOp
  deriving DecidableEq, Repr

/-- Concrete leakage model for Low-ZIR instructions. -/
def irInstLeakage (op : IrOp) (v0 v1 : Int) : IrLeakage :=
  match op with
  | .div | .mod | .popcnt | .lzcnt | .tzcnt => .varLatencyOp
  | .shl | .sar | .shr => .shiftCount v1
  | .brIf => .branchCond v0
  | .loadI64 | .storeI64 | .loadF64 | .storeF64 | .rodataLutLoad => .memAddr v0
  | .callIndirect | .tailCallIndirect => .indirectTarget v0
  | _ => .none

theorem irCheckCryptosafeInst_bans_div_mod (t0 t1 t2 : Bool) :
    irCheckCryptosafeInst .div t0 t1 t2 = false ∧
    irCheckCryptosafeInst .mod t0 t1 t2 = false := by
  simp [irCheckCryptosafeInst]

theorem irCheckCryptosafeInst_bans_var_bitops (t0 t1 t2 : Bool) :
    irCheckCryptosafeInst .popcnt t0 t1 t2 = false ∧
    irCheckCryptosafeInst .lzcnt t0 t1 t2 = false ∧
    irCheckCryptosafeInst .tzcnt t0 t1 t2 = false := by
  simp [irCheckCryptosafeInst]

theorem irCheckCryptosafeInst_bans_secret_shift (t0 t2 : Bool) :
    irCheckCryptosafeInst .shl t0 true t2 = false ∧
    irCheckCryptosafeInst .sar t0 true t2 = false ∧
    irCheckCryptosafeInst .shr t0 true t2 = false := by
  simp [irCheckCryptosafeInst]

theorem irCheckCryptosafeInst_bans_secret_branch (t1 t2 : Bool) :
    irCheckCryptosafeInst .brIf true t1 t2 = false := by
  simp [irCheckCryptosafeInst]

theorem irCheckCryptosafeInst_bans_secret_mem (t1 t2 : Bool) :
    irCheckCryptosafeInst .loadI64 true t1 t2 = false ∧
    irCheckCryptosafeInst .storeI64 true t1 t2 = false ∧
    irCheckCryptosafeInst .loadF64 true t1 t2 = false ∧
    irCheckCryptosafeInst .storeF64 true t1 t2 = false ∧
    irCheckCryptosafeInst .rodataLutLoad true t1 t2 = false := by
  simp [irCheckCryptosafeInst]

theorem irCheckCryptosafeInst_bans_secret_indirect_call (t1 t2 : Bool) :
    irCheckCryptosafeInst .callIndirect true t1 t2 = false ∧
    irCheckCryptosafeInst .tailCallIndirect true t1 t2 = false := by
  simp [irCheckCryptosafeInst]

/-- Low-ZIR Constant-Time Non-Interference Theorem: if an instruction passes
    `irCheckCryptosafeInst`, then two executions agreeing on all public (untainted)
    operands produce bit-identical observable leakage (and never execute variable-latency
    `div`/`mod`/`popcnt`/`lzcnt`/`tzcnt`). -/
theorem irCheckCryptosafeInst_noninterference (op : IrOp) (t0 t1 t2 : Bool)
    (v0 v1 v0' v1' : Int)
    (hok : irCheckCryptosafeInst op t0 t1 t2 = true)
    (hpub0 : t0 = false → v0 = v0')
    (hpub1 : t1 = false → v1 = v1') :
    irInstLeakage op v0 v1 = irInstLeakage op v0' v1' ∧
    irInstLeakage op v0 v1 ≠ .varLatencyOp := by
  cases op
  · exact ⟨rfl, by intro h; cases h⟩
  · exact ⟨rfl, by intro h; cases h⟩
  · exact ⟨rfl, by intro h; cases h⟩
  · exact ⟨rfl, by intro h; cases h⟩
  · simp [irCheckCryptosafeInst] at hok
  · simp [irCheckCryptosafeInst] at hok
  · exact ⟨rfl, by intro h; cases h⟩
  · exact ⟨rfl, by intro h; cases h⟩
  · exact ⟨rfl, by intro h; cases h⟩
  · cases t1
    · exact ⟨by simp [irInstLeakage, hpub1 rfl], by intro h; cases h⟩
    · simp [irCheckCryptosafeInst] at hok
  · cases t1
    · exact ⟨by simp [irInstLeakage, hpub1 rfl], by intro h; cases h⟩
    · simp [irCheckCryptosafeInst] at hok
  · cases t1
    · exact ⟨by simp [irInstLeakage, hpub1 rfl], by intro h; cases h⟩
    · simp [irCheckCryptosafeInst] at hok
  · exact ⟨rfl, by intro h; cases h⟩
  · simp [irCheckCryptosafeInst] at hok
  · simp [irCheckCryptosafeInst] at hok
  · simp [irCheckCryptosafeInst] at hok
  · exact ⟨rfl, by intro h; cases h⟩
  · exact ⟨rfl, by intro h; cases h⟩
  · exact ⟨rfl, by intro h; cases h⟩
  · exact ⟨rfl, by intro h; cases h⟩
  · exact ⟨rfl, by intro h; cases h⟩
  · cases t0
    · exact ⟨by simp [irInstLeakage, hpub0 rfl], by intro h; cases h⟩
    · simp [irCheckCryptosafeInst] at hok
  · cases t0
    · exact ⟨by simp [irInstLeakage, hpub0 rfl], by intro h; cases h⟩
    · simp [irCheckCryptosafeInst] at hok
  · cases t0
    · exact ⟨by simp [irInstLeakage, hpub0 rfl], by intro h; cases h⟩
    · simp [irCheckCryptosafeInst] at hok
  · cases t0
    · exact ⟨by simp [irInstLeakage, hpub0 rfl], by intro h; cases h⟩
    · simp [irCheckCryptosafeInst] at hok
  · cases t0
    · exact ⟨by simp [irInstLeakage, hpub0 rfl], by intro h; cases h⟩
    · simp [irCheckCryptosafeInst] at hok
  · cases t0
    · exact ⟨by simp [irInstLeakage, hpub0 rfl], by intro h; cases h⟩
    · simp [irCheckCryptosafeInst] at hok
  · exact ⟨rfl, by intro h; cases h⟩
  · exact ⟨rfl, by intro h; cases h⟩
  · cases t0
    · exact ⟨by simp [irInstLeakage, hpub0 rfl], by intro h; cases h⟩
    · simp [irCheckCryptosafeInst] at hok
  · cases t0
    · exact ⟨by simp [irInstLeakage, hpub0 rfl], by intro h; cases h⟩
    · simp [irCheckCryptosafeInst] at hok
  · exact ⟨rfl, by intro h; cases h⟩

/-! ============================================================================
    Part 6: MOP Machine-Code Verification (`Meets` Stack/Frame/Alignment/Branch
            Safety, 1-Bit `#secret` CT Non-Interference, Spill Zeroization, and
            Unified End-to-End `StaticSafetyCertified` Composition)
    ============================================================================ -/

/-- SysV AMD64 GPR indices and ABI frame constants mirroring `inst.zed` & `x64_abi_consts.zed`. -/
def REG_RAX : Nat := 0
def REG_RSP : Nat := 4
def REG_RBP : Nat := 5
def REG_R10 : Nat := 10
def REG_R11 : Nat := 11
def REG_MAX : Nat := 15
def STACK_SLOT_BYTES : Int := 8
def STACK_ALIGN_BYTES : Int := 16
def FRAME_INCOMING_ARG_OFF : Int := 16

/-- Returns `true` iff GPR `r` is a stack/frame pointer (`REG_RBP` or `REG_RSP`).
    Mirrors `is_fp_reg` in `zed/backend/x64_full/mop_checks.zed`. -/
def isFpReg (r : Nat) : Bool :=
  decide (r = REG_RBP ∨ r = REG_RSP)

/-- Optional register predicate: `true` iff `r = some reg` and `isFpReg reg = true`. -/
def optIsFpReg : Option Nat → Bool
  | some r => isFpReg r
  | none => false

/-- 16-bit register taint bitmask modeled functionally (`r ↦ isSecret`). -/
abbrev RegMask := Nat → Bool

/-- Empty (all-public) register mask. -/
def regMaskEmpty : RegMask := fun _ => false

/-- Reads taint bit `r` (`0..=15`) from mask `m`, failing closed to `false` if `r > 15`. -/
def maskGet (m : RegMask) (r : Option Nat) : Bool :=
  match r with
  | some reg => decide (reg ≤ REG_MAX) && m reg
  | none => false

/-- Updates taint bit `r` (`0..=15`) in mask `m` to `on`. -/
def maskSet (m : RegMask) (r : Option Nat) (on : Bool) : RegMask :=
  match r with
  | some reg =>
    if reg ≤ REG_MAX then fun k => if k = reg then on else m k else m
  | none => m

/-- Bitwise OR of two register masks. -/
def maskOr (a b : RegMask) : RegMask :=
  fun k => a k || b k

/-- SysV caller-saved GPR mask (`rax, rcx, rdx, rsi, rdi, r8, r9, r10, r11`). -/
def sysvCallerSavedGprMask : RegMask :=
  fun r => decide (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11)

/-- All-16-register XMM mask (`xmm0..xmm15`). -/
def allRegMask : RegMask :=
  fun r => decide (r ≤ REG_MAX)

theorem maskGet_maskSet_same (m : RegMask) (r : Nat) (hr : r ≤ REG_MAX) (on : Bool) :
    maskGet (maskSet m (some r) on) (some r) = on := by
  simp [maskGet, maskSet, hr]

theorem maskGet_maskSet_other (m : RegMask) (r k : Nat) (hne : k ≠ r) (on : Bool) :
    maskGet (maskSet m (some r) on) (some k) = maskGet m (some k) := by
  unfold maskGet maskSet
  by_cases hr : r ≤ REG_MAX
  · simp [hr, hne]
  · simp [hr]

/-- ISA-generic micro-operation kind mirroring `MOP` in `zed/backend/x64_full/mop_lower.zed`.
    Note: `mOpaque` avoids the Lean keyword `opaque`. -/
inductive MOpKind where
  | mSetReg
  | mLoad
  | mStore
  | mFlags
  | mBranch
  | mGuard
  | mOpaque
  | mSys
  | mIte
  deriving DecidableEq, Repr

/-- Kind-specific micro-operation flag tag mirroring `MOP_FLAG` in `mop_lower.zed`. -/
inductive MOpFlag where
  | mfNone
  | mfConst
  | mfSetcc
  | mfGprToXmm
  | mfXmmToGpr
  | mfVarShift
  | mfCondBranch
  | mfPartialFlags
  | mfZeroWipe
  | mfSecretCtrl
  deriving DecidableEq, Repr

/-- System/control-transfer sub-kind mirroring `MOP_SYS_K` in `mop_lower.zed`. -/
inductive MOpSysKind where
  | sysNone
  | sysCallRel
  | sysCallReg
  | sysRet
  | sysJmpReg
  deriving DecidableEq, Repr

/-- ISA-generic micro-operation emitted by `isa_lower_x64_to_mops`.
    Mirrors `struct MOp` in `zed/backend/x64_full/mop_lower.zed`. -/
structure MOp where
  kind : MOpKind
  dst : Option Nat
  src1 : Option Nat
  src2 : Option Nat
  disp : Int
  isXmm : Bool
  flag : MOpFlag
  sysKind : MOpSysKind
  deriving DecidableEq, Repr

/-- Decoded x86-64 opcode subset modeled by `mop_checks.zed` and `mop_verify.zed`. -/
inductive X64Op where
  | nop
  | ud2
  | ret
  | pushR
  | popR
  | subRi
  | addRi
  | movRr
  | addRr
  | xorRr
  | xorpd
  | shlCl
  | cmpRr
  | setcc
  | cmovcc
  | loadMem
  | storeMem
  | storeZeroMem
  | leaRip
  | movsdRip
  | loadRip
  | leaMem
  | leaSib
  | jccRel32
  | jmpRel32
  | jmpReg
  | callRel32
  | callReg
  | idivR
  deriving DecidableEq, Repr

/-- Decoded x86-64 instruction mirroring `X64Inst`. -/
structure X64Inst where
  op : X64Op
  dst : Option Nat
  src : Option Nat
  src2 : Option Nat
  imm : Int
  disp : Int
  deriving DecidableEq, Repr

/-- Per-instruction control/frame classification shared by `Meets` and `@cryptosafe`.
    Mirrors `struct InstFlags` in `zed/backend/x64_full/mop_checks.zed`. -/
structure InstFlags where
  isRelJmp : Bool
  isRelCall : Bool
  isRelLea : Bool
  isTerm : Bool
  inEp : Bool
  newRsp : Int
  fDepth : Int
  fLocked : Bool
  rbpInit : Bool
  rbpPopM : Bool
  pushRbp : Bool
  deriving DecidableEq, Repr

/-- Returns `true` iff `m` is an authorized `REG_RSP` update modeled by `Meets`.
    Mirrors `allow_rsp_mop` in `zed/backend/x64_full/mop_checks.zed`. -/
def allowRspMop (op : X64Op) (instDst : Option Nat) (m : MOp) : Bool :=
  decide (op = .pushR) ||
  (decide (op = .popR) && decide (instDst ≠ some REG_RSP) && decide (m.kind = .mSetReg)) ||
  (decide (op = .subRi ∨ op = .addRi) && decide (instDst = some REG_RSP))

/-- Computes the updated tracked `rsp` delta for `inst` under authorized stack ops.
    Mirrors `step_rsp_delta` in `zed/backend/x64_full/mop_checks.zed`. -/
def stepRspDelta (curRsp : Int) (inst : X64Inst) : Int :=
  match inst.op with
  | .pushR => curRsp - STACK_SLOT_BYTES
  | .popR => curRsp + STACK_SLOT_BYTES
  | .subRi => if inst.dst = some REG_RSP then curRsp - inst.imm else curRsp
  | .addRi => if inst.dst = some REG_RSP then curRsp + inst.imm else curRsp
  | _ => curRsp

/-- Rejects stack/frame-pointer aliasing (`RBP`/`RSP`) across GPR, XMM, flags, memory, and calls.
    Mirrors `ct_fp_mop_ok` in `zed/backend/x64_full/mop_checks.zed`. -/
def ctFpMopOk (op : X64Op) (instDst : Option Nat) (m : MOp) (fl : InstFlags)
    (rbpSet rbpPopped : Bool) : Bool :=
  match m.kind with
  | .mSetReg =>
    if m.flag = .mfGprToXmm then
      !optIsFpReg m.src1
    else if !m.isXmm && m.flag ≠ .mfConst && m.flag ≠ .mfXmmToGpr then
      !(optIsFpReg m.src1 || optIsFpReg m.src2) || fl.rbpInit || allowRspMop op instDst m
    else
      true
  | .mFlags =>
    m.isXmm || !(optIsFpReg m.src1 || optIsFpReg m.src2) || allowRspMop op instDst m
  | .mIte =>
    !optIsFpReg m.dst && !optIsFpReg m.src1
  | .mOpaque =>
    m.isXmm || (!optIsFpReg m.dst && !optIsFpReg m.src1 && !optIsFpReg m.src2)
  | .mStore =>
    (decide (m.src1 ≠ some REG_RBP) || (rbpSet && !rbpPopped)) &&
    (m.isXmm || decide (m.flag = .mfZeroWipe) || !optIsFpReg m.src2 || fl.pushRbp)
  | .mLoad =>
    (decide (m.src1 ≠ some REG_RBP) || (rbpSet && !rbpPopped)) &&
    !optIsFpReg m.src2 &&
    !(optIsFpReg m.src1 && m.src2.isSome)
  | .mSys =>
    !optIsFpReg m.src1
  | _ => true

/-- Evaluates instruction-level `Meets` stack, `RBP` integrity, 16-byte alignment,
    relocation, and `idiv` guard safety. Mirrors `meets_inst_ok` in `mop_checks.zed`. -/
def meetsInstOk (frameLocked : Bool) (guardCount : Nat)
    (rbpPushed rbpSet rbpPopped : Bool) (inst : X64Inst) (nextPc : Int)
    (pcValid : Int → Bool) (fl : InstFlags) : Bool :=
  let op := inst.op
  let immRspOk := decide (op ≠ .subRi ∧ op ≠ .addRi) ||
      decide (inst.dst ≠ some REG_RSP) || decide (inst.imm > 0)
  let growOk := !frameLocked ||
      (decide (op ≠ .pushR) && !(decide (op = .subRi) && decide (inst.dst = some REG_RSP)))
  let isIntra := decide (op = .jccRel32) || (decide (op = .jmpRel32) && !fl.isRelJmp)
  let brOk := !isIntra ||
      (!fl.inEp && (fl.fLocked || (!rbpPushed && decide (fl.newRsp = 0))) &&
       decide (fl.newRsp = fl.fDepth) && pcValid (nextPc + inst.disp))
  let callOk := decide (op ≠ .callRel32 ∧ op ≠ .callReg) ||
      (!fl.inEp && decide ((fl.newRsp + STACK_SLOT_BYTES) % STACK_ALIGN_BYTES = 0) &&
       (decide (op ≠ .callRel32) || fl.isRelCall))
  let rbpSlotOk := !(rbpPushed && !rbpPopped && !fl.rbpPopM) ||
      decide (fl.newRsp ≤ -STACK_SLOT_BYTES)
  let postPushed := rbpPushed || fl.pushRbp
  let postSet := rbpSet || fl.rbpInit
  let postPopped := rbpPopped || fl.rbpPopM
  let termOk := !fl.isTerm ||
      (decide (fl.newRsp = 0) && ((!postPushed && !postSet) || postPopped))
  let ripOk := decide (op ≠ .leaRip ∧ op ≠ .movsdRip ∧ op ≠ .loadRip) || fl.isRelLea
  let idivOk := decide (op ≠ .idivR) || decide (guardCount > 0)
  decide (fl.newRsp ≤ 0) && immRspOk && growOk && brOk && callOk &&
    rbpSlotOk && termOk && ripOk && idivOk

/-- Returns `true` iff `m` is a stack-frame `mLoad` violating saved-`rbp`/return-address bounds.
    Mirrors `is_bad_frame_load` in `zed/backend/x64_full/mop_checks.zed`. -/
def isBadFrameLoad (op : X64Op) (m : MOp) (localF : Int) : Bool :=
  decide (m.kind = .mLoad) &&
  ((decide (m.src1 = some REG_RBP) &&
    (decide (m.disp < -localF) ||
     (decide (m.disp > -STACK_SLOT_BYTES) && decide (m.disp < FRAME_INCOMING_ARG_OFF)))) ||
   (decide (m.src1 = some REG_RSP) && decide (op ≠ .popR) &&
    (decide (m.disp < 0) ||
     (decide (m.disp + STACK_SLOT_BYTES > localF) &&
      decide (m.disp < localF + FRAME_INCOMING_ARG_OFF)))))

/-- Returns `true` iff `m` is a stack-frame `mStore` violating saved-`rbp`/slot-alignment bounds.
    Mirrors `is_bad_frame_store` in `zed/backend/x64_full/mop_checks.zed`. -/
def isBadFrameStore (op : X64Op) (m : MOp) (localF : Int) : Bool :=
  decide (m.kind = .mStore) &&
  ((decide (m.src1 = some REG_RBP) &&
    (decide (m.disp > -STACK_SLOT_BYTES) ||
     decide (m.disp < -localF) ||
     decide (m.disp % STACK_SLOT_BYTES ≠ 0))) ||
   (decide (m.src1 = some REG_RSP) && decide (op ≠ .pushR) &&
    (decide (m.disp < 0) ||
     decide (m.disp % STACK_SLOT_BYTES ≠ 0) ||
     decide (m.disp + STACK_SLOT_BYTES > localF))))

/-! ### `Meets` Stack, Alignment, Frame-Protection, and Guard Safety Theorems -/

theorem meetsInstOk_rsp_nonpos (frameLocked : Bool) (guardCount : Nat)
    (rbpPushed rbpSet rbpPopped : Bool) (inst : X64Inst) (nextPc : Int)
    (pcValid : Int → Bool) (fl : InstFlags)
    (hok : meetsInstOk frameLocked guardCount rbpPushed rbpSet rbpPopped inst nextPc pcValid fl = true) :
    fl.newRsp ≤ 0 := by
  unfold meetsInstOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1.1.1.1.1.1.1.1

/-- SysV AMD64 16-byte stack alignment at every `call` instruction. -/
theorem meetsInstOk_call_16byte_aligned (frameLocked : Bool) (guardCount : Nat)
    (rbpPushed rbpSet rbpPopped : Bool) (inst : X64Inst) (nextPc : Int)
    (pcValid : Int → Bool) (fl : InstFlags)
    (hcall : inst.op = .callRel32 ∨ inst.op = .callReg)
    (hok : meetsInstOk frameLocked guardCount rbpPushed rbpSet rbpPopped inst nextPc pcValid fl = true) :
    fl.inEp = false ∧
    (fl.newRsp + STACK_SLOT_BYTES) % STACK_ALIGN_BYTES = 0 ∧
    (inst.op = .callRel32 → fl.isRelCall = true) := by
  unfold meetsInstOk at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  have hco := hok.1.1.1.1.2
  rcases hco with hne | ⟨⟨hnoep, halign⟩, hrel⟩
  · rcases hcall with h1 | h2
    · exact absurd h1 hne.1
    · exact absurd h2 hne.2
  · refine ⟨hnoep, halign, ?_⟩
    intro hcr
    rcases hrel with hne' | hr
    · exact absurd hcr hne'
    · exact hr

/-- Terminator stack & frame-pointer balance: every `ret`, `jmp_reg`, or relocated `jmp_rel32`
    exits with `rsp_delta = 0` and with `rbp` popped if it was pushed or initialized. -/
theorem meetsInstOk_term_balanced (frameLocked : Bool) (guardCount : Nat)
    (rbpPushed rbpSet rbpPopped : Bool) (inst : X64Inst) (nextPc : Int)
    (pcValid : Int → Bool) (fl : InstFlags)
    (hterm : fl.isTerm = true)
    (hok : meetsInstOk frameLocked guardCount rbpPushed rbpSet rbpPopped inst nextPc pcValid fl = true) :
    fl.newRsp = 0 ∧
    ((rbpPushed = true ∨ fl.pushRbp = true ∨ rbpSet = true ∨ fl.rbpInit = true) →
     rbpPopped = true ∨ fl.rbpPopM = true) := by
  unfold meetsInstOk at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  have hto := hok.1.1.2
  rcases hto with hnf | ⟨hrsp, hrbp⟩
  · rw [hterm] at hnf; cases hnf
  · refine ⟨hrsp, ?_⟩
    intro hused
    rcases hrbp with ⟨hnp, hns⟩ | hpop
    · simp only [Bool.or_eq_false_iff] at hnp hns
      rcases hused with h1 | h2 | h3 | h4
      · rw [h1] at hnp; cases hnp.1
      · rw [h2] at hnp; cases hnp.2
      · rw [h3] at hns; cases hns.1
      · rw [h4] at hns; cases hns.2
    · exact hpop

/-- Every `idiv` instruction requires at least one preceding `ud2` guard (`guardCount > 0`). -/
theorem meetsInstOk_idiv_guarded (frameLocked : Bool) (guardCount : Nat)
    (rbpPushed rbpSet rbpPopped : Bool) (inst : X64Inst) (nextPc : Int)
    (pcValid : Int → Bool) (fl : InstFlags)
    (hidiv : inst.op = .idivR)
    (hok : meetsInstOk frameLocked guardCount rbpPushed rbpSet rbpPopped inst nextPc pcValid fl = true) :
    guardCount > 0 := by
  unfold meetsInstOk at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok.2 with hne | hgt
  · exact absurd hidiv hne
  · exact hgt

/-- Intra-function branch safety: every non-relocated `jccRel32` / `jmpRel32` executes
    outside the epilogue, at locked steady-state `frame_depth`, and targets a valid PC. -/
theorem meetsInstOk_intra_branch_safe (frameLocked : Bool) (guardCount : Nat)
    (rbpPushed rbpSet rbpPopped : Bool) (inst : X64Inst) (nextPc : Int)
    (pcValid : Int → Bool) (fl : InstFlags)
    (hintra : inst.op = .jccRel32 ∨ (inst.op = .jmpRel32 ∧ fl.isRelJmp = false))
    (hok : meetsInstOk frameLocked guardCount rbpPushed rbpSet rbpPopped inst nextPc pcValid fl = true) :
    fl.inEp = false ∧ fl.newRsp = fl.fDepth ∧ pcValid (nextPc + inst.disp) = true := by
  unfold meetsInstOk at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  have hbo := hok.1.1.1.1.1.2
  rcases hbo with hnot | ⟨⟨⟨hnoep, _⟩, hdep⟩, hpc⟩
  · simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
               decide_eq_false_iff_not] at hnot
    rcases hintra with hjcc | ⟨hjmp, hnr⟩
    · exact absurd hjcc hnot.1
    · rcases hnot.2 with hne | hr
      · exact absurd hjmp hne
      · rw [hnr] at hr; cases hr
  · exact ⟨hnoep, hdep, hpc⟩

/-- Saved-`rbp` and return-address read protection: if `isBadFrameLoad = false` for an
    `rbp`-relative load, the displacement never lands in `(-8, 16)` (which contains saved
    `rbp` at `0` and the return address at `+8`) and never underflows `-localF`. -/
theorem frame_load_protects_saved_rbp_and_retaddr (op : X64Op) (m : MOp) (localF : Int)
    (hk : m.kind = .mLoad) (hsrc : m.src1 = some REG_RBP)
    (hsafe : isBadFrameLoad op m localF = false) :
    m.disp ≥ -localF ∧ m.disp ≠ 0 ∧ m.disp ≠ 8 := by
  unfold isBadFrameLoad STACK_SLOT_BYTES FRAME_INCOMING_ARG_OFF at hsafe
  simp only [hk, hsrc, decide_true, Bool.true_and, Bool.or_eq_false_iff,
             Bool.and_eq_false_iff, decide_eq_false_iff_not] at hsafe
  have h1 := hsafe.1.1
  have h2 := hsafe.1.2
  refine ⟨by omega, ?_, ?_⟩ <;> (intro heq; rcases h2 with hlo | hhi <;> omega)

/-- Saved-`rbp` and return-address write protection: if `isBadFrameStore = false` for an
    `rbp`-relative store, the displacement lies strictly inside `[-localF, -8]` and is
    8-byte aligned — guaranteeing neither saved `rbp` (`[rbp+0]`) nor the return address
    (`[rbp+8]`) nor caller stack frames (`[rbp+16+]`) can ever be overwritten. -/
theorem frame_store_protects_saved_rbp_and_retaddr (op : X64Op) (m : MOp) (localF : Int)
    (hk : m.kind = .mStore) (hsrc : m.src1 = some REG_RBP)
    (hsafe : isBadFrameStore op m localF = false) :
    -localF ≤ m.disp ∧ m.disp ≤ -STACK_SLOT_BYTES ∧ m.disp % STACK_SLOT_BYTES = 0 ∧
    m.disp ≠ 0 ∧ m.disp ≠ 8 := by
  unfold isBadFrameStore STACK_SLOT_BYTES at hsafe
  unfold STACK_SLOT_BYTES
  simp only [hk, hsrc, decide_true, Bool.true_and, Bool.or_eq_false_iff,
             decide_eq_false_iff_not] at hsafe
  have hhi := hsafe.1.1.1
  have hlo := hsafe.1.1.2
  have halign := hsafe.1.2
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ### 1-Bit `#secret` Constant-Time MOP Abstract State & Spill Zeroization (`mop_verify.zed`) -/

/-- Abstract verifier state threaded through the `Meets` + 1-bit `#secret` CT verifier.
    Mirrors `struct VerifySt` in `zed/backend/x64_full/mop_verify.zed`. -/
structure VerifySt where
  okIsa : Bool
  okMeets : Bool
  okCt : Bool
  rspDelta : Int
  frameDepth : Int
  frameLocked : Bool
  rbpPushed : Bool
  rbpSet : Bool
  rbpPopped : Bool
  seenTerm : Bool
  inEpilogue : Bool
  gprSec : RegMask
  xmmSec : RegMask
  flagsSec : Bool
  flagsFp : Bool
  memSec : Bool
  anySlotSec : Bool
  slotSec : Int → Bool
  dirtySpills : Int → Bool
  dirtyCount : Nat

/-- Functional map update on `Int → Bool`. -/
def slotMapSet (f : Int → Bool) (k : Int) (v : Bool) : Int → Bool :=
  fun x => if x = k then v else f x

/-- Updates `#secret` taint and saved-`RBP`/return-address read guards for one `mLoad`.
    Mirrors `step_ct_load` in `zed/backend/x64_full/mop_verify.zed`. -/
def stepCtLoad (st : VerifySt) (m : MOp) (badFpLd : Bool) : VerifySt :=
  let badAddr := maskGet st.gprSec m.src1 || maskGet st.gprSec m.src2
  let isSlot := decide (m.src1 = some REG_RBP) && m.src2.isNone &&
      decide (m.disp % STACK_SLOT_BYTES = 0)
  let t :=
    if isSlot then st.slotSec m.disp || st.memSec
    else if m.src1.isNone && m.src2.isNone then false
    else st.memSec || st.anySlotSec
  let st1 := { st with okCt := st.okCt && !badAddr && !badFpLd }
  if m.isXmm then
    { st1 with xmmSec := maskSet st1.xmmSec m.dst t }
  else
    { st1 with gprSec := maskSet st1.gprSec m.dst t }

/-- Updates spill dirtiness and memory/slot `#secret` taint for one `mStore`.
    Mirrors `step_ct_store` in `zed/backend/x64_full/mop_verify.zed`. -/
def stepCtStore (st : VerifySt) (op : X64Op) (m : MOp) : VerifySt :=
  let badAddr := maskGet st.gprSec m.src1
  let isWipe := decide (m.flag = .mfZeroWipe)
  let vt := !isWipe &&
      (if m.isXmm then maskGet st.xmmSec m.src2 else maskGet st.gprSec m.src2)
  let isSlot := decide (m.src1 = some REG_RBP) && decide (m.disp % STACK_SLOT_BYTES = 0)
  let localFrame := -st.rspDelta - (if st.rbpPushed then STACK_SLOT_BYTES else 0)
  let badRbpSt := decide (m.src1 = some REG_RBP) &&
      (decide (m.disp > -STACK_SLOT_BYTES) || decide (m.disp < -localFrame) || !isSlot)
  let badRspSt := decide (m.src1 = some REG_RSP) && decide (op ≠ .pushR) &&
      (decide (m.disp < 0) || decide (m.disp % STACK_SLOT_BYTES ≠ 0) ||
       decide (m.disp + STACK_SLOT_BYTES > localFrame))
  let badStack := badRbpSt || badRspSt || (vt && decide (m.src1 = some REG_RSP))
  let st0 :=
    if isSlot then
      { st with
        slotSec := slotMapSet st.slotSec m.disp vt,
        anySlotSec := st.anySlotSec || vt }
    else
      { st with memSec := st.memSec || vt }
  let isSpill := isSlot && decide (m.disp < 0)
  let st1 := { st0 with okCt := st0.okCt && !badAddr && !badStack }
  if !isSpill then st1
  else
    let was := st1.dirtySpills m.disp
    let newDirty :=
      if isWipe then (if was then st1.dirtyCount - 1 else st1.dirtyCount)
      else (if !was then st1.dirtyCount + 1 else st1.dirtyCount)
    { st1 with
      dirtySpills := slotMapSet st1.dirtySpills m.disp (!isWipe),
      dirtyCount := newDirty }

/-- Updates register `#secret` taint and variable-shift public-count rules for one `mSetReg`.
    Mirrors former helper step_ct_set_reg (refactored/removed from `zed/backend/x64_full/mop_verify.zed`). -/
def stepCtSetReg (st : VerifySt) (m : MOp) : VerifySt :=
  if m.flag = .mfConst then
    if m.isXmm then { st with xmmSec := maskSet st.xmmSec m.dst false }
    else { st with gprSec := maskSet st.gprSec m.dst false }
  else if m.flag = .mfSetcc then
    { st with
      okCt := st.okCt && !st.flagsFp,
      gprSec := maskSet st.gprSec m.dst (st.flagsSec || maskGet st.gprSec m.src1) }
  else if m.flag = .mfVarShift then
    let badCnt := maskGet st.gprSec m.src2
    let t := maskGet st.gprSec m.src1 || badCnt
    { st with
      okCt := st.okCt && !badCnt,
      gprSec := maskSet st.gprSec m.dst t }
  else
    let t :=
      if m.flag = .mfGprToXmm then maskGet st.gprSec m.src1
      else if m.flag = .mfXmmToGpr then maskGet st.xmmSec m.src1
      else if m.isXmm then maskGet st.xmmSec m.src1 || maskGet st.xmmSec m.src2
      else maskGet st.gprSec m.src1 || maskGet st.gprSec m.src2
    if m.isXmm then { st with xmmSec := maskSet st.xmmSec m.dst t }
    else { st with gprSec := maskSet st.gprSec m.dst t }

/-- Updates 1-bit `#secret` CT taint for non-memory `MOp`s (`mBranch`, `mOpaque`,
    `mFlags`, `mIte`, `mSetReg`, `mSys`). Mirrors `step_ct_non_mem` in `mop_verify.zed`. -/
def stepCtNonMem (st : VerifySt) (m : MOp) (fl : InstFlags) : VerifySt :=
  match m.kind with
  | .mBranch =>
    if m.flag = .mfCondBranch then
      { st with okCt := false }
    else if fl.isRelJmp then
      let badT := maskGet st.gprSec (some REG_RAX) ||
          maskGet st.gprSec (some REG_R10) || maskGet st.gprSec (some REG_R11)
      { st with okCt := st.okCt && !badT && decide (st.dirtyCount = 0) }
    else st
  | .mOpaque =>
    let sm := if m.isXmm then st.xmmSec else st.gprSec
    let badCtrl := decide (m.flag = .mfSecretCtrl) && maskGet sm m.src1
    let t := maskGet sm m.dst || maskGet sm m.src1 || maskGet sm m.src2
    let st1 := { st with okCt := st.okCt && !badCtrl, flagsSec := st.flagsSec || t }
    if m.isXmm then { st1 with xmmSec := maskSet sm m.dst t }
    else { st1 with gprSec := maskSet sm m.dst t }
  | .mFlags =>
    let sm := if m.isXmm then st.xmmSec else st.gprSec
    let fpF := !m.isXmm && (optIsFpReg m.src1 || optIsFpReg m.src2)
    let fT := maskGet sm m.src1 || maskGet sm m.src2 || fpF
    let isPart := decide (m.flag = .mfPartialFlags)
    { st with
      flagsSec := if isPart then st.flagsSec || fT else fT,
      flagsFp := if isPart then st.flagsFp || fpF else fpF }
  | .mIte =>
    let t := st.flagsSec || maskGet st.gprSec m.dst || maskGet st.gprSec m.src1
    { st with
      okCt := st.okCt && !st.flagsFp,
      gprSec := maskSet st.gprSec m.dst t }
  | .mSetReg => stepCtSetReg st m
  | .mSys =>
    match m.sysKind with
    | .sysCallRel | .sysCallReg =>
      let ok1 := st.okCt &&
          (decide (m.sysKind = .sysCallRel) || !maskGet st.gprSec m.src1)
      { st with
        okCt := ok1,
        gprSec := maskOr st.gprSec sysvCallerSavedGprMask,
        xmmSec := maskOr st.xmmSec allRegMask,
        flagsSec := true,
        flagsFp := true,
        memSec := true }
    | .sysJmpReg =>
      let badT := maskGet st.gprSec m.src1 ||
          maskGet st.gprSec (some REG_RAX) || maskGet st.gprSec (some REG_R10)
      { st with okCt := st.okCt && !badT && decide (st.dirtyCount = 0) }
    | .sysRet =>
      { st with okCt := st.okCt && decide (st.dirtyCount = 0) }
    | .sysNone => st
  | _ => st

/-- Updates `Meets` `RSP`/`RBP` write checks and 1-bit `#secret` CT taint for one `MOp`.
    Mirrors `step_ct_mop` in `zed/backend/x64_full/mop_verify.zed`. -/
def stepCtMop (st : VerifySt) (op : X64Op) (instDst : Option Nat) (m : MOp)
    (fl : InstFlags) (cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped : Bool) : VerifySt :=
  let writesGpr := decide (m.kind = .mSetReg ∨ m.kind = .mLoad ∨ m.kind = .mIte ∨ m.kind = .mOpaque)
  let badRsp := writesGpr && !m.isXmm && decide (m.dst = some REG_RSP) && !allowRspMop op instDst m
  let badRbpM := writesGpr && !m.isXmm && decide (m.dst = some REG_RBP) && !(fl.rbpInit || fl.rbpPopM)
  let badRbpC := writesGpr && !m.isXmm && decide (m.dst = some REG_RBP) && !(fl.rbpInit || allowRbpPopCt)
  let localF := -st.rspDelta - (if st.rbpPushed then STACK_SLOT_BYTES else 0)
  let fpOk := ctFpMopOk op instDst m fl prevRbpSet prevRbpPopped
  let badFpLd := isBadFrameLoad op m localF
  let badFstM := !cryptosafe && (!fpOk || badFpLd || isBadFrameStore op m localF)
  let stM := if badRsp || badRbpM || badFstM then { st with okMeets := false } else st
  if !cryptosafe then stM
  else
    let stR := if badRbpC || !fpOk then { stM with okCt := false } else stM
    match m.kind with
    | .mLoad => stepCtLoad stR m badFpLd
    | .mStore => stepCtStore stR op m
    | _ => stepCtNonMem stR m fl

/-! ### MOP Constant-Time & Spill Zeroization Theorems -/

/-- `stepCtLoad` fails closed (`okCt = false`) whenever base or index register is secret. -/
theorem stepCtLoad_rejects_secret_addr (st : VerifySt) (m : MOp) (badFpLd : Bool)
    (hsec : maskGet st.gprSec m.src1 = true ∨ maskGet st.gprSec m.src2 = true) :
    (stepCtLoad st m badFpLd).okCt = false := by
  unfold stepCtLoad
  rcases hsec with h1 | h2
  · cases m.isXmm <;> simp [h1]
  · cases m.isXmm <;> simp [h2]

/-- `stepCtStore` fails closed (`okCt = false`) whenever base address register is secret. -/
theorem stepCtStore_rejects_secret_addr (st : VerifySt) (op : X64Op) (m : MOp)
    (hsec : maskGet st.gprSec m.src1 = true) :
    (stepCtStore st op m).okCt = false := by
  unfold stepCtStore
  dsimp only
  rw [hsec]
  split <;> simp

/-- `stepCtSetReg` fails closed (`okCt = false`) on variable shift with secret shift count. -/
theorem stepCtSetReg_rejects_secret_var_shift (st : VerifySt) (m : MOp)
    (hflag : m.flag = .mfVarShift) (hsec : maskGet st.gprSec m.src2 = true) :
    (stepCtSetReg st m).okCt = false := by
  unfold stepCtSetReg
  simp [hflag, hsec]

/-- `stepCtNonMem` unconditionally rejects conditional branches in `@cryptosafe` mode. -/
theorem stepCtNonMem_rejects_cond_branch (st : VerifySt) (m : MOp) (fl : InstFlags)
    (hk : m.kind = .mBranch) (hf : m.flag = .mfCondBranch) :
    (stepCtNonMem st m fl).okCt = false := by
  unfold stepCtNonMem
  simp [hk, hf]

/-- `stepCtNonMem` requires `dirtyCount = 0` at every `@cryptosafe` `ret`, `jmp_reg`,
    and relocated `jmp_rel32` (forcing complete spill-slot zeroization before exit). -/
theorem stepCtNonMem_ret_requires_zero_dirty (st : VerifySt) (m : MOp) (fl : InstFlags)
    (hk : m.kind = .mSys) (hs : m.sysKind = .sysRet)
    (hok : (stepCtNonMem st m fl).okCt = true) :
    st.dirtyCount = 0 := by
  unfold stepCtNonMem at hok
  simp only [hk, hs, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.2

/-- Explicit `#zero_wipe` to a dirty negative-offset `rbp` spill slot clears its dirty bit
    and decrements `dirtyCount` by 1. -/
theorem stepCtStore_zero_wipe_clears_dirty (st : VerifySt) (op : X64Op) (m : MOp)
    (hrbp : m.src1 = some REG_RBP) (halign : m.disp % STACK_SLOT_BYTES = 0)
    (hneg : m.disp < 0) (hwipe : m.flag = .mfZeroWipe)
    (hwas : st.dirtySpills m.disp = true) :
    (stepCtStore st op m).dirtySpills m.disp = false ∧
    (stepCtStore st op m).dirtyCount = st.dirtyCount - 1 ∧
    (stepCtStore st op m).slotSec m.disp = false := by
  unfold stepCtStore
  simp [hrbp, halign, hneg, hwipe, hwas, slotMapSet]

/-- Storing a non-wipe value to a clean negative-offset `rbp` spill slot marks it dirty
    and increments `dirtyCount` by 1. -/
theorem stepCtStore_spill_marks_dirty (st : VerifySt) (op : X64Op) (m : MOp)
    (hrbp : m.src1 = some REG_RBP) (halign : m.disp % STACK_SLOT_BYTES = 0)
    (hneg : m.disp < 0) (hnowipe : m.flag ≠ .mfZeroWipe)
    (hclean : st.dirtySpills m.disp = false) :
    (stepCtStore st op m).dirtySpills m.disp = true ∧
    (stepCtStore st op m).dirtyCount = st.dirtyCount + 1 := by
  unfold stepCtStore
  simp [hrbp, halign, hneg, hnowipe, hclean, slotMapSet]

/-! ### Concrete Machine-State Two-Execution Constant-Time Non-Interference -/

/-- Concrete x86-64 machine state for two-execution constant-time non-interference. -/
structure MachState where
  gprs : Nat → Int
  xmms : Nat → Int
  flags : Int
  slots : Int → Int
  mem : Int → Int

/-- Low-equivalence relation `MachLowEq st m1 m2`: two machine states agree on all
    non-secret (`false`) GPRs, XMMs, flags, stack slots, and heap memory. -/
structure MachLowEq (st : VerifySt) (m1 m2 : MachState) : Prop where
  gprEq : ∀ r ≤ REG_MAX, st.gprSec r = false → m1.gprs r = m2.gprs r
  xmmEq : ∀ r ≤ REG_MAX, st.xmmSec r = false → m1.xmms r = m2.xmms r
  flagsEq : st.flagsSec = false → m1.flags = m2.flags
  slotEq : ∀ off, st.slotSec off = false → st.memSec = false → m1.slots off = m2.slots off
  memEq : st.memSec = false → st.anySlotSec = false → ∀ addr, m1.mem addr = m2.mem addr

/-- Helper: reading an untainted GPR agrees on low-equivalent states. -/
theorem machLowEq_read_gpr {st : VerifySt} {m1 m2 : MachState} (hleq : MachLowEq st m1 m2)
    {r : Nat} (hpub : maskGet st.gprSec (some r) = false) (hle : r ≤ REG_MAX) :
    m1.gprs r = m2.gprs r := by
  apply hleq.gprEq r hle
  unfold maskGet at hpub
  simp only [hle, decide_true, Bool.true_and] at hpub
  exact hpub

/-- Machine-Level Constant-Time Non-Interference for `mLoad`: if `stepCtLoad` accepts
    (`okCt = true`), then base and index addresses are identical across low-equivalent
    executions (zero cache/address side-channel leakage!). -/
theorem stepCtLoad_address_noninterference (st : VerifySt) (m : MOp) (badFpLd : Bool)
    (m1 m2 : MachState) (hleq : MachLowEq st m1 m2)
    (hok : (stepCtLoad st m badFpLd).okCt = true) :
    (∀ r, m.src1 = some r → r ≤ REG_MAX → m1.gprs r = m2.gprs r) ∧
    (∀ r, m.src2 = some r → r ≤ REG_MAX → m1.gprs r = m2.gprs r) := by
  have hpub1 : maskGet st.gprSec m.src1 = false := by
    cases h : maskGet st.gprSec m.src1
    · rfl
    · have hbad := stepCtLoad_rejects_secret_addr st m badFpLd (Or.inl h)
      rw [hbad] at hok; cases hok
  have hpub2 : maskGet st.gprSec m.src2 = false := by
    cases h : maskGet st.gprSec m.src2
    · rfl
    · have hbad := stepCtLoad_rejects_secret_addr st m badFpLd (Or.inr h)
      rw [hbad] at hok; cases hok
  constructor
  · intro r hr hle
    rw [hr] at hpub1
    exact machLowEq_read_gpr hleq hpub1 hle
  · intro r hr hle
    rw [hr] at hpub2
    exact machLowEq_read_gpr hleq hpub2 hle

/-- Machine-Level Constant-Time Non-Interference for `mStore`: if `stepCtStore` accepts
    (`okCt = true`), then the store base address is identical across low-equivalent states. -/
theorem stepCtStore_address_noninterference (st : VerifySt) (op : X64Op) (m : MOp)
    (m1 m2 : MachState) (hleq : MachLowEq st m1 m2)
    (hok : (stepCtStore st op m).okCt = true) :
    ∀ r, m.src1 = some r → r ≤ REG_MAX → m1.gprs r = m2.gprs r := by
  have hpub1 : maskGet st.gprSec m.src1 = false := by
    cases h : maskGet st.gprSec m.src1
    · rfl
    · have hbad := stepCtStore_rejects_secret_addr st op m h
      rw [hbad] at hok; cases hok
  intro r hr hle
  rw [hr] at hpub1
  exact machLowEq_read_gpr hleq hpub1 hle

/-- Machine-Level Constant-Time Non-Interference for variable shifts: if `stepCtSetReg`
    accepts `.mfVarShift` (`okCt = true`), the shift count register `src2` is identical
    across low-equivalent executions. -/
theorem stepCtSetReg_varShift_noninterference (st : VerifySt) (m : MOp)
    (m1 m2 : MachState) (hleq : MachLowEq st m1 m2)
    (hflag : m.flag = .mfVarShift)
    (hok : (stepCtSetReg st m).okCt = true) :
    ∀ r, m.src2 = some r → r ≤ REG_MAX → m1.gprs r = m2.gprs r := by
  have hpub2 : maskGet st.gprSec m.src2 = false := by
    cases h : maskGet st.gprSec m.src2
    · rfl
    · have hbad := stepCtSetReg_rejects_secret_var_shift st m hflag h
      rw [hbad] at hok; cases hok
  intro r hr hle
  rw [hr] at hpub2
  exact machLowEq_read_gpr hleq hpub2 hle

/-! ### Unified End-to-End Static Safety Certification (`verify_unit.zed`) -/

/-- Master certification bundle combining all four v19a static verification layers:
    1. Low-ZIR Typed Representation & Tag-Guard Verification (`ir_validate_typed`),
    2. Euler-Tour Dominance & Canonical Reducible RPO (`ir_build_dom_tree`),
    3. Linear Perceus Ownership Verification (`verify_perceus_ownership`), and
    4. MOP Machine-Code `Meets` + `@cryptosafe` CT Verification (`verify_machine_code`). -/
structure StaticSafetyCertificate
    (numInsts nb : Nat) (idom : Nat → Nat) (g : CfgGraph) (dom : DomTree)
    (vblk blockStart : List Nat) (repsList : List IrRep) (reps : Nat → IrRep)
    (guards : List TagGuard) (exitSt : OwnState) (ret0 ret1 : Option Nat)
    (finalMachSt : VerifySt) : Prop where
  validEuler : ValidEulerTour nb idom dom
  rpoReducible : cfgEdgesRpoReducible g dom = true
  tagGuardsOk : irCheckTagGuards numInsts nb vblk blockStart dom repsList guards = .ok ()
  exitLeakFree : checkExitLive numInsts ret0 ret1 exitSt = .ok ()
  machIsaOk : finalMachSt.okIsa = true
  machMeetsOk : finalMachSt.okMeets = true
  machCtOk : finalMachSt.okCt = true
  machSpillsClean : finalMachSt.dirtyCount = 0
  repsConsistent : ∀ i < numInsts, listGetD repsList i .voidRep = reps i

/-- Unified End-to-End Static Safety Theorem (`static_safety_certified_master`):
    Any compiled function holding a `StaticSafetyCertificate` simultaneously satisfies:
    1. Entry block `0` dominates every reachable block `b < nb`;
    2. Every CFG cycle has a dominated back-edge (reducible RPO, zero irreducible loops);
    3. Every tagged union `#unwrap` is strictly dominated by a matching `#guard` on a
       genuine `#tagged` vreg (zero unchecked union unwraps, zero scalar-as-union);
    4. Zero unreturned `#owned` Perceus vregs remain live at exit (zero memory leaks);
    5. Machine-code `Meets`, ISA, and `@cryptosafe` CT invariants hold with zero dirty spills. -/
theorem static_safety_certified_master
    {numInsts nb : Nat} {idom : Nat → Nat} {g : CfgGraph} {dom : DomTree}
    {vblk blockStart : List Nat} {repsList : List IrRep} {reps : Nat → IrRep}
    {guards : List TagGuard} {exitSt : OwnState} {ret0 ret1 : Option Nat}
    {finalMachSt : VerifySt}
    (cert : StaticSafetyCertificate numInsts nb idom g dom vblk blockStart
              repsList reps guards exitSt ret0 ret1 finalMachSt) :
    (∀ b < nb, irDomDominates dom 0 b = true) ∧
    (∀ a xs, xs ≠ [] → CfgPath g (a :: xs) →
      (a :: xs).getLast (List.cons_ne_nil a xs) = a →
      ∃ u v, (u, v) ∈ (a :: xs).zip xs ∧ CfgEdge g u v ∧ v ≤ u ∧ irDomDominates dom v u = true) ∧
    (∀ tg ∈ guards, tg.kind = .unwrap →
      repIsTagged (reps tg.vreg) = true ∧
      ∃ h ∈ guards, h.kind = .guard ∧ h.vreg = tg.vreg ∧ h.expectedTag = tg.expectedTag ∧
        guardDominatesUnwrap dom blockStart (listGetD vblk tg.instIdx nb) h tg = true) ∧
    (∀ v < numInsts, some v ≠ ret0 → some v ≠ ret1 → exitSt v ≠ .owned) ∧
    (finalMachSt.okIsa = true ∧ finalMachSt.okMeets = true ∧
     finalMachSt.okCt = true ∧ finalMachSt.dirtyCount = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    exact irDomDominates_root cert.validEuler hb
  · intro a xs hne hpath hcyc
    exact rpo_reducible_cycle_has_dominated_backedge g dom cert.rpoReducible a xs hne hpath hcyc
  · intro tg htg hkind
    have hgs := irCheckTagGuards_sound numInsts nb vblk blockStart dom repsList guards
      cert.tagGuardsOk tg htg hkind
    rcases hgs with ⟨hvlt, _, _, htag, h, hhmem, hhk, hhv, hht, hhdom⟩
    rw [cert.repsConsistent tg.vreg hvlt] at htag
    exact ⟨htag, h, hhmem, hhk, hhv, hht, hhdom⟩
  · exact checkExitLive_zero_leaks numInsts ret0 ret1 exitSt cert.exitLeakFree
  · exact ⟨cert.machIsaOk, cert.machMeetsOk, cert.machCtOk, cert.machSpillsClean⟩

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexamples (16 Theorems)
            Proving Strict Necessity of Every Static Safety Guard
    ============================================================================ -/

/-- Default empty `InstFlags` for concrete MOP negative controls and witnesses. -/
def emptyInstFlags : InstFlags :=
  { isRelJmp := false, isRelCall := false, isRelLea := false, isTerm := false,
    inEp := false, newRsp := 0, fDepth := 0, fLocked := false,
    rbpInit := false, rbpPopM := false, pushRbp := false }

/-- Initial `VerifySt` seeded with caller `#secret` GPR/XMM masks.
    Mirrors former helper mk_init_st (refactored/removed from `zed/backend/x64_full/mop_verify.zed`). -/
def mkInitVerifySt (initGpr initXmm : RegMask) : VerifySt :=
  { okIsa := true, okMeets := true, okCt := true,
    rspDelta := 0, frameDepth := 0, frameLocked := false,
    rbpPushed := false, rbpSet := false, rbpPopped := false,
    seenTerm := false, inEpilogue := false,
    gprSec := initGpr, xmmSec := initXmm,
    flagsSec := true, flagsFp := true, memSec := false, anySlotSec := false,
    slotSec := fun _ => false, dirtySpills := fun _ => false, dirtyCount := 0 }

/-- NC-1: `#rcAlloc` on a `#scalarI64` vreg is rejected with `#scalarPassedAsRc`. -/
theorem neg_ctrl_1_scalar_passed_as_rc_alloc :
    applyRcOp (fun _ => .scalarI64) (fun _ => .untracked) ⟨0, .rcAlloc, 0, none⟩ =
      .err .scalarPassedAsRc := by
  rfl

/-- NC-2: PHI edge merging 1-word `#scalarI64` and 2-word `#tagged` returns `#phiArityMismatch`. -/
theorem neg_ctrl_2_phi_arity_mismatch_scalar_vs_tagged :
    phiRepCheck .scalarI64 (.tagged .singleNonAtom (.rcPtr .rcBigInt)) =
      .err .phiArityMismatch := by
  decide

/-- NC-3: PHI edge merging `#rcPtr #rcBigInt` and `#rcPtr #rcStr` returns `#phiRepMismatch`. -/
theorem neg_ctrl_3_phi_rep_mismatch_bigint_vs_str :
    phiRepCheck (.rcPtr .rcBigInt) (.rcPtr .rcStr) = .err .phiRepMismatch := by
  decide

/-- NC-4: PHI edge merging `#structBox 1` and `#structBox 2` returns `#phiRepMismatch`. -/
theorem neg_ctrl_4_phi_rep_mismatch_structbox_ids :
    phiRepCheck (.structBox 1) (.structBox 2) = .err .phiRepMismatch := by
  decide

/-- NC-5: Union `#unwrap` with no `#guard` is rejected with `#uncheckedUnionUnwrap`. -/
theorem neg_ctrl_5_unchecked_union_unwrap_no_guard :
    irCheckTagGuards 2 1 [0, 0] [0] ⟨[1], [1]⟩
      [.tagged .singleNonAtom (.rcPtr .rcBigInt), .rcPtr .rcBigInt]
      [⟨.unwrap, 0, 1, 0, 0⟩] = .err .uncheckedUnionUnwrap := by
  decide

/-- NC-6: Sibling-block `#guard` in block 1 does NOT dominate `#unwrap` in block 2. -/
theorem neg_ctrl_6_sibling_block_guard_does_not_dominate :
    irCheckTagGuards 4 3 [0, 1, 2, 2] [0, 1, 2] ⟨[1, 2, 3], [3, 2, 3]⟩
      [.tagged .singleNonAtom (.rcPtr .rcStr), .scalarI64, .scalarI64, .rcPtr .rcStr]
      [⟨.guard, 1, 1, 0, 0⟩, ⟨.unwrap, 2, 3, 0, 0⟩] = .err .uncheckedUnionUnwrap := by
  decide

/-- NC-7: `s1_box_pair_rc` policy `#pairNone` on `(#scalarI64, #rcPtr #rcBigInt)` fails
    with `#pairRcPolicyMismatch`. -/
theorem neg_ctrl_7_pair_rc_policy_mismatch_bigint :
    pairPolicyMatchesReps .pairNone .scalarI64 (.rcPtr .rcBigInt) = false ∧
    applyRcOp (fun v => if v = 0 then .scalarI64 else .rcPtr .rcBigInt)
      (fun v => if v = 1 then .owned else .untracked)
      ⟨2, .rcPairBox .pairNone, 0, some 1⟩ = .err .pairRcPolicyMismatch := by
  constructor
  · decide
  · simp [applyRcOp, applyPairBox, pairPolicyMatchesReps, repNeedsRc]

/-- NC-8: Double `#rcDrop` on an `#owned` `#rcPtr #rcBigInt` returns `#rcDroppedTwice`. -/
theorem neg_ctrl_8_rc_double_drop_rejected :
    let reps : Nat → IrRep := fun _ => .rcPtr .rcBigInt
    let st0 : OwnState := fun v => if v = 0 then .owned else .untracked
    match applyRcOp reps st0 ⟨1, .rcDrop, 0, none⟩ with
    | .ok st1 => applyRcOp reps st1 ⟨2, .rcDrop, 0, none⟩ = .err .rcDroppedTwice
    | .err _ => False := by
  simp [applyRcOp, repNeedsRc, ownSet]

/-- NC-9: `#rcDeref` after `#rcDrop` on a `#structBox 7` returns `#useAfterDrop`. -/
theorem neg_ctrl_9_rc_use_after_drop_rejected :
    let reps : Nat → IrRep := fun _ => .structBox 7
    let st0 : OwnState := fun v => if v = 0 then .owned else .untracked
    match applyRcOp reps st0 ⟨1, .rcDrop, 0, none⟩ with
    | .ok st1 => applyRcOp reps st1 ⟨2, .rcDeref, 0, none⟩ = .err .useAfterDrop
    | .err _ => False := by
  simp [applyRcOp, repNeedsRc, ownSet, isDeadOrMoved]

/-- NC-10: Leaving an unreturned `#owned` vreg live at function exit returns `#liveOwnedAtReturn`. -/
theorem neg_ctrl_10_live_owned_at_return_rejected :
    checkExitLive 2 (some 0) none (fun v => if v = 1 then .owned else .untracked) =
      .err .liveOwnedAtReturn := by
  decide

/-- NC-11: Irreducible back-edge `2 → 1` where block `1` does NOT dominate block `2`
    is rejected by `cfgEdgesRpoReducible`. -/
theorem neg_ctrl_11_irreducible_backedge_rejected_by_rpo :
    let g : CfgGraph := ⟨3, [1, 2, 1], [2, -1, -1]⟩
    let dom : DomTree := ⟨[1, 2, 3], [3, 2, 3]⟩
    cfgEdgesRpoReducible g dom = false := by
  decide

/-- NC-12: Stack-frame store to `[rbp + 0]` (clobbering saved `rbp`) is rejected by `isBadFrameStore`. -/
theorem neg_ctrl_12_frame_store_clobber_saved_rbp_rejected :
    let m : MOp := ⟨.mStore, none, some REG_RBP, some REG_RAX, 0, false, .mfNone, .sysNone⟩
    isBadFrameStore .storeMem m 32 = true := by
  decide

/-- NC-13: Stack-frame store to `[rbp + 8]` (clobbering return address) is rejected by `isBadFrameStore`. -/
theorem neg_ctrl_13_frame_store_clobber_retaddr_rejected :
    let m : MOp := ⟨.mStore, none, some REG_RBP, some REG_RAX, 8, false, .mfNone, .sysNone⟩
    isBadFrameStore .storeMem m 32 = true := by
  decide

/-- NC-14: `callRel32` with `rsp_delta = 0` (`(0 + 8) % 16 = 8 ≠ 0`) is rejected by `meetsInstOk`. -/
theorem neg_ctrl_14_unaligned_call_rejected_by_meets :
    let inst : X64Inst := ⟨.callRel32, none, none, none, 0, 0⟩
    let fl : InstFlags := { emptyInstFlags with isRelCall := true, newRsp := 0 }
    meetsInstOk true 0 false false false inst 5 (fun _ => true) fl = false := by
  decide

/-- NC-15: Variable shift with secret shift count (`rcx = reg 1` tainted) is rejected by `stepCtSetReg`. -/
theorem neg_ctrl_15_secret_var_shift_rejected_by_ct :
    let st0 := mkInitVerifySt (fun r => decide (r = 1)) regMaskEmpty
    let m : MOp := ⟨.mSetReg, some 0, some 0, some 1, 0, false, .mfVarShift, .sysNone⟩
    (stepCtSetReg st0 m).okCt = false := by
  decide

/-- NC-16: Returning with an un-wiped dirty spill slot (`dirtyCount = 1`) is rejected by `stepCtNonMem`. -/
theorem neg_ctrl_16_dirty_spill_at_ret_rejected_by_ct :
    let st0 := { mkInitVerifySt regMaskEmpty regMaskEmpty with dirtyCount := 1 }
    let m : MOp := ⟨.mSys, none, none, none, 0, false, .mfNone, .sysRet⟩
    (stepCtNonMem st0 m { emptyInstFlags with isTerm := true }).okCt = false := by
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`decide`) &
            Zero-Trust Axiom Verification Audit (`#guard_msgs`)
    ============================================================================ -/

/-- Witness 1: All five Low-ZIR representation families (`Scalar`, `RcPtr`, `BigInt`,
    `Tagged`, `StructBox`) satisfy exact word-count, RC-requirement, and `phiRepCheck` laws. -/
theorem witness_1_all_five_irrep_families :
    repIsScalar .scalarI64 = true ∧
    repIsScalar .scalarF64 = true ∧
    repIsRcPtr (.rcPtr .rcArr) = true ∧
    repIsBigInt (.rcPtr .rcBigInt) = true ∧
    repIsStructBox (.structBox 42) = true ∧
    repIsTagged (.tagged .singleNonAtom (.rcPtr .rcBigInt)) = true ∧
    repWordCount .scalarI64 = 1 ∧
    repWordCount (.rcPtr .rcBigInt) = 1 ∧
    repWordCount (.structBox 42) = 1 ∧
    repWordCount (.tagged .singleNonAtom (.rcPtr .rcBigInt)) = 2 ∧
    repWordCount .voidRep = 0 ∧
    repNeedsRcIter (.tagged .singleNonAtom (.rcPtr .rcBigInt)) = true ∧
    repNeedsRcIter (.tagged .atomOnly .scalarI64) = false ∧
    phiRepCheck (.rcPtr .rcBigInt) (.rcPtr .rcBigInt) = .ok () ∧
    phiRepCheck (.structBox 42) (.structBox 42) = .ok () ∧
    phiRepCheck (.tagged (.multiNonAtom 991) (.structBox 42))
                (.tagged (.multiNonAtom 991) (.structBox 42)) = .ok () := by
  decide

/-- Witness 2: All seven `PairRcPolicy` modes validate their exact matching child reps. -/
theorem witness_2_all_seven_pair_rc_policies :
    pairPolicyMatchesReps .pairNone .scalarI64 .scalarF64 = true ∧
    pairPolicyMatchesReps .pairW0Rc (.rcPtr .rcBigInt) .scalarI64 = true ∧
    pairPolicyMatchesReps .pairW1Rc .scalarI64 (.structBox 3) = true ∧
    pairPolicyMatchesReps .pairBothRc (.rcPtr .rcStr) (.rcPtr .rcArr) = true ∧
    pairPolicyMatchesReps .pairTagZero .scalarI64 (.tagged .singleNonAtom (.rcPtr .rcBigInt)) = true ∧
    pairPolicyMatchesReps .pairTagNz .scalarI64 (.tagged (.multiNonAtom 7) (.rcPtr .rcStr)) = true ∧
    pairPolicyMatchesReps (.pairTagEq 1337) .scalarI64
      (.tagged (.multiNonAtom 7) (.structBox 5)) = true := by
  decide

/-- Witness 3: Valid diamond CFG (`0 → {1, 2} → 3` with loop back-edge `3 → 0`) passes
    Euler-tour dominance, canonical RPO reducibility, SSA `domUseOk`, and dominating
    `#guard` → `#unwrap` tag-guard verification. -/
theorem witness_3_diamond_cfg_dom_rpo_and_tag_guard :
    let g : CfgGraph := ⟨4, [1, 3, 3, 0], [2, -1, -1, -1]⟩
    let dom : DomTree := ⟨[1, 2, 3, 4], [4, 2, 3, 4]⟩
    let vblk : List Nat := [0, 0, 1, 2, 3]
    let bstart : List Nat := [0, 2, 3, 4]
    let reps : List IrRep :=
      [.tagged .singleNonAtom (.rcPtr .rcBigInt), .scalarI64, .scalarI64, .scalarI64, .rcPtr .rcBigInt]
    let guards : List TagGuard := [⟨.guard, 0, 1, 0, 0⟩, ⟨.unwrap, 3, 4, 0, 0⟩]
    cfgEdgesRpoReducible g dom = true ∧
    irDomDominates dom 0 3 = true ∧
    irDomDominates dom 1 2 = false ∧
    domUseOk dom vblk 4 0 4 = true ∧
    irCheckTagGuards 5 4 vblk bstart dom reps guards = .ok () := by
  decide

/-- Witness 4: Complete linear Perceus lifecycle (`rcAlloc` → `rcDeref` → `rcDup` → `rcDrop`
    → `rcDrop` → clean `checkExitLive`) passes with zero leaks and zero UAF/double-drop. -/
theorem witness_4_perceus_linear_lifecycle_clean :
    let reps : Nat → IrRep := fun v => if v ≤ 1 then .rcPtr .rcBigInt else .scalarI64
    let st0 : OwnState := fun _ => .untracked
    match applyRcOp reps st0 ⟨0, .rcAlloc, 0, none⟩ with
    | .ok st1 =>
      match applyRcOp reps st1 ⟨1, .rcDeref, 0, none⟩ with
      | .ok st2 =>
        match applyRcOp reps st2 ⟨2, .rcDup, 0, some 1⟩ with
        | .ok st3 =>
          match applyRcOp reps st3 ⟨3, .rcDrop, 0, none⟩ with
          | .ok st4 =>
            match applyRcOp reps st4 ⟨4, .rcDrop, 1, none⟩ with
            | .ok st5 => checkExitLive 5 none none st5 = .ok ()
            | .err _ => False
          | .err _ => False
        | .err _ => False
      | .err _ => False
    | .err _ => False := by
  simp [applyRcOp, repNeedsRc, ownSet, isDeadOrMoved, checkExitLive]
  intro x _
  by_cases h1 : x = 1
  · simp [h1]
  · by_cases h0 : x = 0
    · simp [h0]
    · simp [h1, h0]

/-- Witness 5: Valid `@cryptosafe` Low-ZIR operations (`add`, `xor`, `select`, `shl` with
    public shift count, `loadI64` with public address) pass `irCheckCryptosafeInst`. -/
theorem witness_5_cryptosafe_ir_doit_ops :
    irCheckCryptosafeInst .add true true false = true ∧
    irCheckCryptosafeInst .xorOp true true false = true ∧
    irCheckCryptosafeInst .select true true true = true ∧
    irCheckCryptosafeInst .shl true false false = true ∧
    irCheckCryptosafeInst .loadI64 false false false = true ∧
    irCheckCryptosafeInst .brIf false false false = true := by
  decide

/-- Witness 6: Complete `@cryptosafe` MOP sequence — prologue (`push rbp; mov rbp, rsp;
    sub rsp, 16`), aligned 16-byte `call`, secret spill to `[rbp - 8]`, branchless `cmovcc`,
    explicit `#zero_wipe` of `[rbp - 8]`, and balanced epilogue (`ret` with `dirtyCount = 0`)
    passes `Meets` + CT + zero-dirty-spills! -/
theorem witness_6_cryptosafe_mop_spill_wipe_ret_clean :
    let st0 := { mkInitVerifySt (fun r => decide (r = 7)) regMaskEmpty with
                 rspDelta := -24, rbpPushed := true, rbpSet := true,
                 frameDepth := -24, frameLocked := true }
    -- 1. Aligned call at rspDelta = -24: (-24 + 8) % 16 = 0
    let callInst : X64Inst := ⟨.callRel32, none, none, none, 0, 0⟩
    let callFl : InstFlags := { emptyInstFlags with isRelCall := true, newRsp := -24, fDepth := -24, fLocked := true }
    -- 2. Spill secret rdi (reg 7) to [rbp - 8]
    let spillMop : MOp := ⟨.mStore, none, some REG_RBP, some 7, -8, false, .mfNone, .sysNone⟩
    let st1 := stepCtStore st0 .storeMem spillMop
    -- 3. Explicit zero-wipe of [rbp - 8]
    let wipeMop : MOp := ⟨.mStore, none, some REG_RBP, none, -8, false, .mfZeroWipe, .sysNone⟩
    let st2 := stepCtStore st1 .storeZeroMem wipeMop
    -- 4. Return with dirtyCount == 0 and balanced rsp == 0, rbpPopped == true
    let retMop : MOp := ⟨.mSys, none, none, none, 0, false, .mfNone, .sysRet⟩
    let retFl : InstFlags := { emptyInstFlags with isTerm := true, newRsp := 0 }
    let st3 := stepCtNonMem st2 retMop retFl
    meetsInstOk true 0 true true false callInst 10 (fun _ => true) callFl = true ∧
    isBadFrameStore .storeMem spillMop 16 = false ∧
    st1.okCt = true ∧ st1.dirtyCount = 1 ∧
    st2.okCt = true ∧ st2.dirtyCount = 0 ∧
    st3.okCt = true ∧
    meetsInstOk true 0 true true true ⟨.ret, none, none, none, 0, 0⟩ 20 (fun _ => true) retFl = true := by
  decide

/-! ### Zero-Trust Axiom Audit (`#guard_msgs`) -/

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.repNeedsRcIter_eq_repNeedsRc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.repNeedsRcIter_eq_repNeedsRc

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.irRepEqIter_eq_true_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.irRepEqIter_eq_true_iff

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.valHasRep_bigInt_canonical' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.valHasRep_bigInt_canonical

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.valHasRep_structBox_canonical' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.valHasRep_structBox_canonical

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.valHasRep_scalar_not_ptr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.valHasRep_scalar_not_ptr

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.pairPolicy_static_exact_drop_mask' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.pairPolicy_static_exact_drop_mask

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.phiRepCheck_ok_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.phiRepCheck_ok_iff

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.irCheckTagGuards_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.irCheckTagGuards_sound

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.irDomDominates_linear_ancestors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.irDomDominates_linear_ancestors

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.rpo_reducible_cycle_has_dominated_backedge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.rpo_reducible_cycle_has_dominated_backedge

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.domUseOk_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.domUseOk_trans

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.applyRcOp_drop_then_drop_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.applyRcOp_drop_then_drop_rejected

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.checkExitLive_zero_leaks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.checkExitLive_zero_leaks

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.heapOwnInv_deref_live' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.heapOwnInv_deref_live

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.irCheckCryptosafeInst_noninterference' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.irCheckCryptosafeInst_noninterference

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.meetsInstOk_call_16byte_aligned' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.meetsInstOk_call_16byte_aligned

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.frame_store_protects_saved_rbp_and_retaddr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.frame_store_protects_saved_rbp_and_retaddr

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.stepCtLoad_address_noninterference' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.stepCtLoad_address_noninterference

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.static_safety_certified_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.static_safety_certified_master

/-- info: 'ZedVerify.IrRepVerifyStaticSafetySound.witness_6_cryptosafe_mop_spill_wipe_ret_clean' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.IrRepVerifyStaticSafetySound.witness_6_cryptosafe_mop_spill_wipe_ret_clean

end ZedVerify.IrRepVerifyStaticSafetySound
