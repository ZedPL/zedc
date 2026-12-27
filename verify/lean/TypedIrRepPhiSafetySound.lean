/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Typed Low-ZIR `{Scalar, RcPtr, BigInt, Tagged, StructBox}` PHI & Edge
  Validator Soundness, Width/Tag/Family Mismatch Rejection, Parallel PHI
  Transfer Preservation, Tag-Guard Dominance Safety, and End-to-End CFG
  Execution Type Safety

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/TypedIrRepPhiSafetySound.lean
  Mirrors:
    - `zed/backend/x64_full/ir_rep_types.zed`
        (`RcKind`, `TagDomain`, `IrRep`, `VerifyErr`, `TagGuard`,
         `PairRcPolicy`, `rep_word_count`, `rep_needs_rc`, `rc_kind_eq`,
         `tag_domain_eq`, `ir_rep_eq`, `pair_policy_matches_reps`,
         `phi_rep_check`, `ir_check_typed_ops`, `ir_check_tag_guards`)
    - `zed/backend/x64_full/ir_validate.zed`
        (`ir_validate_typed`; former helper ir_check_jmp_slice was removed/refactored)
    - `zed/backend/x64_full/tests/ir_rc_verify_tests.zed`
    - `zed/selfhost/stage1_driver/ir_opt_phi_simplify.zed`

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Typed Low-ZIR Representation System (`Scalar`, `RcPtr`, `BigInt`,
             `Tagged`, `StructBox`, `VoidRep`), Bounded-Depth Iterative Equality
             & RC-Need Equivalence, and `PairRcPolicy` Soundness
    Part 2 — Runtime Value Model, Perceus Heap Semantics, Tag-Domain Discipline,
             and Representation Typing Judgment (`HasRep`)
    Part 3 — Low-ZIR CFG Syntax, Parallel PHI Edge Transfer Semantics, and
             Multi-Step Operational Semantics
    Part 4 — Fail-Closed PHI/Edge, Typed-Op, and Tag-Guard Dominance Validator
             (`phiRepCheck`, `checkPhiEdgeList`, `checkTypedInst`,
              `checkTagGuards`, `validateFunc`)
    Part 5 — Complete Width/Tag/Family/Kind/Layout Mismatch Rejection,
             Parallel PHI Preservation, Tag-Guard Unwrap Safety, PHI-Simplify
             Invariance, and End-to-End Multi-Step CFG Soundness
    Part 6 — Constructive Negative-Control Counterexamples (17 theorems
             proving strict necessity of every validator check)
    Part 7 — Kernel-Checked Executable Positive Witnesses (`decide`) &
             Zero-Trust Axiom Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/TypedIrRepPhiSafetySound.lean
-/

namespace ZedVerify.TypedIrRepPhiSafetySound

/-! ============================================================================
    Part 1: Typed Low-ZIR Representation System (`Scalar`, `RcPtr`, `BigInt`,
            `Tagged`, `StructBox`, `VoidRep`)
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Heap allocation address. -/
abbrev Addr := Nat

/-- CFG basic block identifier. -/
abbrev BlockId := Nat

/-- Instruction index within a basic block or flat IR stream. -/
abbrev InstIdx := Nat

/-- Nominal struct-box layout identifier (matching `IrRep.structBox(int)`). -/
abbrev LayoutId := Nat

/-- Positive 31-bit FNV-1a atom/union discriminator tag ID (`0` reserved for
    the unique non-atom member under `TagDomain.singleNonAtom`). -/
abbrev TagId := Nat

/-- Concrete Perceus heap-object kind carried by `IrRep.rcPtr`.
    Mirrors `RcKind` in `zed/backend/x64_full/ir_rep_types.zed`. -/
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

/-- Discriminator tag-domain discipline for 2-word `IrRep.tagged` union values.
    Mirrors `TagDomain` in `zed/backend/x64_full/ir_rep_types.zed`. -/
inductive TagDomain where
  | singleNonAtom
  | multiNonAtom (fingerprint : Nat)
  | atomOnly
  deriving DecidableEq, Repr

/-- Explicit Low-ZIR value representation separating the five core value
    families `{Scalar, RcPtr, BigInt, Tagged, StructBox}` plus `VoidRep`.
    Mirrors `IrRep` in `zed/backend/x64_full/ir_rep_types.zed` with explicit
    first-class `bigInt` alongside `rcPtr .rcBigInt` for ABI-level precision. -/
inductive IrRep where
  | scalarI64
  | scalarF64
  | rcPtr (kind : RcKind)
  | bigInt
  | tagged (dom : TagDomain) (inner : IrRep)
  | structBox (layoutId : LayoutId)
  | voidRep
  deriving DecidableEq, Repr

/-- Coarse representation family classifier for the five Low-ZIR value families
    plus void. -/
inductive RepFamily where
  | famScalar
  | famRcPtr
  | famBigInt
  | famTagged
  | famStructBox
  | famVoid
  deriving DecidableEq, Repr

/-- Maps an `IrRep` to its coarse representation family. -/
def repFamily : IrRep → RepFamily
  | .scalarI64   => .famScalar
  | .scalarF64   => .famScalar
  | .rcPtr _     => .famRcPtr
  | .bigInt      => .famBigInt
  | .tagged _ _  => .famTagged
  | .structBox _ => .famStructBox
  | .voidRep     => .famVoid

/-- ABI register/slot class separating GPR integer/pointer words, XMM floating
    point words, 2-word tagged pairs, and 0-word void. -/
inductive AbiRegClass where
  | clsVoid
  | clsGpr64
  | clsXmm64
  | clsTaggedPair128
  deriving DecidableEq, Repr

/-- Exact ABI register class for each `IrRep`. -/
def repAbiClass : IrRep → AbiRegClass
  | .voidRep     => .clsVoid
  | .scalarI64   => .clsGpr64
  | .scalarF64   => .clsXmm64
  | .rcPtr _     => .clsGpr64
  | .bigInt      => .clsGpr64
  | .structBox _ => .clsGpr64
  | .tagged _ _  => .clsTaggedPair128

/-- Returns `true` iff `r` is a non-RC scalar representation (`scalarI64` or
    `scalarF64`). Mirrors `rep_is_scalar` in `ir_rep_types.zed`. -/
def repIsScalar : IrRep → Bool
  | .scalarI64 => true
  | .scalarF64 => true
  | _          => false

/-- Returns `true` iff `r` is a direct 1-word heap-allocated RC pointer
    (`rcPtr`, `bigInt`, or `structBox`). Mirrors `rep_is_rc_ptr`. -/
def repIsRcPtr : IrRep → Bool
  | .rcPtr _     => true
  | .bigInt      => true
  | .structBox _ => true
  | _            => false

/-- Returns `true` iff `r` is a 2-word `tagged` union representation.
    Mirrors `rep_is_tagged`. -/
def repIsTagged : IrRep → Bool
  | .tagged _ _ => true
  | _           => false

/-- Returns the exact ABI word count (`0`, `1`, or `2`) occupied by `r`.
    Mirrors `rep_word_count` in `ir_rep_types.zed`. -/
def repWordCount : IrRep → Nat
  | .voidRep    => 0
  | .tagged _ _ => 2
  | _           => 1

/-- Exact ABI bit-width (`0`, `64`, or `128`) occupied by `r`. -/
def repBitWidth (r : IrRep) : Nat := repWordCount r * 64

/-- Structural nesting depth of `#tagged` wrappers in an `IrRep`. -/
def repDepth : IrRep → Nat
  | .tagged _ inner => repDepth inner + 1
  | _               => 0

/-- Maximum nesting depth permitted by the compiler's iterative representation
    queries (`MAX_TAG_DEPTH = 64` in `ir_rep_types.zed`). -/
def MAX_TAG_DEPTH : Nat := 64

/-- Structural specification of whether `r` requires Perceus RC tracking
    (direct heap RC pointer or tagged union carrying an RC payload). -/
def repNeedsRc : IrRep → Bool
  | .rcPtr _        => true
  | .bigInt         => true
  | .structBox _    => true
  | .tagged _ inner => repNeedsRc inner
  | _               => false

/-- Bounded-fuel iterative version of `repNeedsRc` mirroring the `MAX_TAG_DEPTH`
    loop in `ir_rep_types.zed`. -/
def repNeedsRcFuel : Nat → IrRep → Bool
  | 0,     _               => false
  | _ + 1, .rcPtr _        => true
  | _ + 1, .bigInt         => true
  | _ + 1, .structBox _    => true
  | k + 1, .tagged _ inner => repNeedsRcFuel k inner
  | _ + 1, _               => false

/-- Exact `RcKind` boolean equality mirroring `rc_kind_eq`. -/
def rcKindEq (a b : RcKind) : Bool := decide (a = b)

/-- Exact `TagDomain` boolean equality mirroring `tag_domain_eq`. -/
def tagDomainEq (a b : TagDomain) : Bool := decide (a = b)

/-- Bounded-fuel iterative structural equality mirroring `ir_rep_eq` in
    `ir_rep_types.zed`. Fails closed (`false`) if nesting depth exceeds `fuel`. -/
def irRepEqFuel : Nat → IrRep → IrRep → Bool
  | 0,     _,               _               => false
  | _ + 1, .scalarI64,      .scalarI64      => true
  | _ + 1, .scalarF64,      .scalarF64      => true
  | _ + 1, .bigInt,         .bigInt         => true
  | _ + 1, .voidRep,        .voidRep        => true
  | _ + 1, .rcPtr ka,       .rcPtr kb       => rcKindEq ka kb
  | _ + 1, .structBox sa,   .structBox sb   => decide (sa = sb)
  | k + 1, .tagged da ia,   .tagged db ib   =>
      if tagDomainEq da db then irRepEqFuel k ia ib else false
  | _ + 1, _,               _               => false

/-- Compiler-depth structural equality (`fuel = MAX_TAG_DEPTH`). -/
def irRepEq (a b : IrRep) : Bool := irRepEqFuel MAX_TAG_DEPTH a b

/-- Canonicalize `IrRep.bigInt` into `IrRep.rcPtr .rcBigInt` when interfacing
    with the flat 6-variant `ir_rep_types.zed` encoding. -/
def toFlatRep : IrRep → IrRep
  | .bigInt         => .rcPtr .rcBigInt
  | .tagged d inner => .tagged d (toFlatRep inner)
  | r               => r

/-! ### Part 1 Lemmas: Width, Bit-Width, Iterative Equality, and RC-Need -/

theorem repWordCount_le_two (r : IrRep) : repWordCount r ≤ 2 := by
  cases r <;> simp [repWordCount]

theorem repWordCount_eq_zero_iff (r : IrRep) :
    repWordCount r = 0 ↔ r = .voidRep := by
  cases r <;> simp [repWordCount]

theorem repWordCount_eq_two_iff (r : IrRep) :
    repWordCount r = 2 ↔ ∃ dom inner, r = .tagged dom inner := by
  cases r with
  | tagged d i =>
    exact ⟨fun _ => ⟨d, i, rfl⟩, fun _ => rfl⟩
  | scalarI64 | scalarF64 | rcPtr _ | bigInt | structBox _ | voidRep =>
    constructor
    · intro h; simp [repWordCount] at h
    · rintro ⟨_, _, h⟩; cases h

theorem repWordCount_eq_one_iff (r : IrRep) :
    repWordCount r = 1 ↔ r ≠ .voidRep ∧ ¬ repIsTagged r := by
  cases r <;> simp [repWordCount, repIsTagged]

theorem repBitWidth_eq_iff (a b : IrRep) :
    repBitWidth a = repBitWidth b ↔ repWordCount a = repWordCount b := by
  unfold repBitWidth
  omega

theorem repIsScalar_implies_wordCount_one {r : IrRep} (h : repIsScalar r = true) :
    repWordCount r = 1 := by
  cases r <;> simp [repIsScalar, repWordCount] at h ⊢

theorem repIsRcPtr_implies_wordCount_one {r : IrRep} (h : repIsRcPtr r = true) :
    repWordCount r = 1 := by
  cases r <;> simp [repIsRcPtr, repWordCount] at h ⊢

theorem repIsTagged_implies_wordCount_two {r : IrRep} (h : repIsTagged r = true) :
    repWordCount r = 2 := by
  cases r <;> simp [repIsTagged, repWordCount] at h ⊢

theorem repIsScalar_implies_not_needsRc {r : IrRep} (h : repIsScalar r = true) :
    repNeedsRc r = false := by
  cases r <;> simp [repIsScalar, repNeedsRc] at h ⊢

theorem repIsRcPtr_implies_needsRc {r : IrRep} (h : repIsRcPtr r = true) :
    repNeedsRc r = true := by
  cases r <;> simp [repIsRcPtr, repNeedsRc] at h ⊢

theorem repIsScalar_disjoint_repIsRcPtr (r : IrRep) :
    ¬ (repIsScalar r = true ∧ repIsRcPtr r = true) := by
  cases r <;> simp [repIsScalar, repIsRcPtr]

theorem repIsScalar_disjoint_repIsTagged (r : IrRep) :
    ¬ (repIsScalar r = true ∧ repIsTagged r = true) := by
  cases r <;> simp [repIsScalar, repIsTagged]

theorem repIsRcPtr_disjoint_repIsTagged (r : IrRep) :
    ¬ (repIsRcPtr r = true ∧ repIsTagged r = true) := by
  cases r <;> simp [repIsRcPtr, repIsTagged]

theorem toFlatRep_preserves_wordCount (r : IrRep) :
    repWordCount (toFlatRep r) = repWordCount r := by
  cases r <;> simp [toFlatRep, repWordCount]

theorem toFlatRep_preserves_needsRc (r : IrRep) :
    repNeedsRc (toFlatRep r) = repNeedsRc r := by
  induction r with
  | tagged d inner ih => simp [toFlatRep, repNeedsRc, ih]
  | _ => rfl

/-- Exact equivalence between bounded-fuel `repNeedsRcFuel` and structural
    `repNeedsRc` whenever `repDepth r < fuel`. -/
theorem repNeedsRcFuel_eq_repNeedsRc :
    ∀ (fuel : Nat) (r : IrRep), repDepth r < fuel → repNeedsRcFuel fuel r = repNeedsRc r
  | 0, r, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, .scalarI64, _ => rfl
  | _ + 1, .scalarF64, _ => rfl
  | _ + 1, .rcPtr _, _ => rfl
  | _ + 1, .bigInt, _ => rfl
  | _ + 1, .structBox _, _ => rfl
  | _ + 1, .voidRep, _ => rfl
  | k + 1, .tagged _ inner, h => by
    simp only [repNeedsRcFuel, repNeedsRc]
    apply repNeedsRcFuel_eq_repNeedsRc k inner
    simp only [repDepth] at h
    omega

/-- Soundness of `irRepEqFuel`: if the iterative checker returns `true`, the
    two representations are propositionally equal (zero false positives). -/
theorem irRepEqFuel_sound :
    ∀ (fuel : Nat) (a b : IrRep), irRepEqFuel fuel a b = true → a = b
  | 0, _, _, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarI64, .scalarI64, _ => rfl
  | _ + 1, .scalarF64, .scalarF64, _ => rfl
  | _ + 1, .bigInt, .bigInt, _ => rfl
  | _ + 1, .voidRep, .voidRep, _ => rfl
  | _ + 1, .rcPtr ka, .rcPtr kb, h => by
    simp [irRepEqFuel, rcKindEq] at h
    rw [h]
  | _ + 1, .structBox sa, .structBox sb, h => by
    simp [irRepEqFuel] at h
    rw [h]
  | k + 1, .tagged da ia, .tagged db ib, h => by
    simp only [irRepEqFuel, tagDomainEq] at h
    by_cases hdom : da = db
    · simp only [hdom, decide_true, ↓reduceIte] at h
      have hinner : ia = ib := irRepEqFuel_sound k ia ib h
      rw [hdom, hinner]
    · simp [hdom] at h
  | _ + 1, .scalarI64, .scalarF64, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarI64, .rcPtr _, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarI64, .bigInt, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarI64, .tagged _ _, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarI64, .structBox _, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarI64, .voidRep, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarF64, .scalarI64, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarF64, .rcPtr _, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarF64, .bigInt, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarF64, .tagged _ _, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarF64, .structBox _, h => by simp [irRepEqFuel] at h
  | _ + 1, .scalarF64, .voidRep, h => by simp [irRepEqFuel] at h
  | _ + 1, .rcPtr _, .scalarI64, h => by simp [irRepEqFuel] at h
  | _ + 1, .rcPtr _, .scalarF64, h => by simp [irRepEqFuel] at h
  | _ + 1, .rcPtr _, .bigInt, h => by simp [irRepEqFuel] at h
  | _ + 1, .rcPtr _, .tagged _ _, h => by simp [irRepEqFuel] at h
  | _ + 1, .rcPtr _, .structBox _, h => by simp [irRepEqFuel] at h
  | _ + 1, .rcPtr _, .voidRep, h => by simp [irRepEqFuel] at h
  | _ + 1, .bigInt, .scalarI64, h => by simp [irRepEqFuel] at h
  | _ + 1, .bigInt, .scalarF64, h => by simp [irRepEqFuel] at h
  | _ + 1, .bigInt, .rcPtr _, h => by simp [irRepEqFuel] at h
  | _ + 1, .bigInt, .tagged _ _, h => by simp [irRepEqFuel] at h
  | _ + 1, .bigInt, .structBox _, h => by simp [irRepEqFuel] at h
  | _ + 1, .bigInt, .voidRep, h => by simp [irRepEqFuel] at h
  | _ + 1, .tagged _ _, .scalarI64, h => by simp [irRepEqFuel] at h
  | _ + 1, .tagged _ _, .scalarF64, h => by simp [irRepEqFuel] at h
  | _ + 1, .tagged _ _, .rcPtr _, h => by simp [irRepEqFuel] at h
  | _ + 1, .tagged _ _, .bigInt, h => by simp [irRepEqFuel] at h
  | _ + 1, .tagged _ _, .structBox _, h => by simp [irRepEqFuel] at h
  | _ + 1, .tagged _ _, .voidRep, h => by simp [irRepEqFuel] at h
  | _ + 1, .structBox _, .scalarI64, h => by simp [irRepEqFuel] at h
  | _ + 1, .structBox _, .scalarF64, h => by simp [irRepEqFuel] at h
  | _ + 1, .structBox _, .rcPtr _, h => by simp [irRepEqFuel] at h
  | _ + 1, .structBox _, .bigInt, h => by simp [irRepEqFuel] at h
  | _ + 1, .structBox _, .tagged _ _, h => by simp [irRepEqFuel] at h
  | _ + 1, .structBox _, .voidRep, h => by simp [irRepEqFuel] at h
  | _ + 1, .voidRep, .scalarI64, h => by simp [irRepEqFuel] at h
  | _ + 1, .voidRep, .scalarF64, h => by simp [irRepEqFuel] at h
  | _ + 1, .voidRep, .rcPtr _, h => by simp [irRepEqFuel] at h
  | _ + 1, .voidRep, .bigInt, h => by simp [irRepEqFuel] at h
  | _ + 1, .voidRep, .tagged _ _, h => by simp [irRepEqFuel] at h
  | _ + 1, .voidRep, .structBox _, h => by simp [irRepEqFuel] at h

/-- Completeness of `irRepEqFuel` for all representations within the fuel
    depth bound. -/
theorem irRepEqFuel_complete :
    ∀ (fuel : Nat) (a : IrRep), repDepth a < fuel → irRepEqFuel fuel a a = true
  | 0, a, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, .scalarI64, _ => rfl
  | _ + 1, .scalarF64, _ => rfl
  | _ + 1, .bigInt, _ => rfl
  | _ + 1, .voidRep, _ => rfl
  | _ + 1, .rcPtr _, _ => by simp [irRepEqFuel, rcKindEq]
  | _ + 1, .structBox _, _ => by simp [irRepEqFuel]
  | k + 1, .tagged d inner, h => by
    simp only [irRepEqFuel, tagDomainEq, decide_true, ↓reduceIte]
    apply irRepEqFuel_complete k inner
    simp only [repDepth] at h
    omega

theorem irRepEq_sound {a b : IrRep} (h : irRepEq a b = true) : a = b :=
  irRepEqFuel_sound MAX_TAG_DEPTH a b h

theorem irRepEq_complete {a b : IrRep} (hDepth : repDepth a < MAX_TAG_DEPTH) (hEq : a = b) :
    irRepEq a b = true := by
  subst hEq
  exact irRepEqFuel_complete MAX_TAG_DEPTH a hDepth

theorem irRepEq_false_of_ne {a b : IrRep} (hne : a ≠ b) : irRepEq a b = false := by
  cases h : irRepEq a b with
  | false => rfl
  | true  => exact absurd (irRepEq_sound h) hne

theorem irRepEq_implies_wordCount_eq {a b : IrRep} (h : irRepEq a b = true) :
    repWordCount a = repWordCount b := by
  rw [irRepEq_sound h]

theorem irRepEq_implies_abiClass_eq {a b : IrRep} (h : irRepEq a b = true) :
    repAbiClass a = repAbiClass b := by
  rw [irRepEq_sound h]

theorem irRepEq_implies_family_eq {a b : IrRep} (h : irRepEq a b = true) :
    repFamily a = repFamily b := by
  rw [irRepEq_sound h]

/-- `s1_box_pair_rc` child-word RC ownership policy matching `PairRcPolicy`
    in `zed/backend/x64_full/ir_rep_types.zed`. -/
inductive PairRcPolicy where
  | pairNone
  | pairW0Rc
  | pairW1Rc
  | pairBothRc
  | pairTagZero
  | pairTagNz
  | pairTagEq (tag : TagId)
  deriving DecidableEq, Repr

/-- Validates that `s1_box_pair_rc` policy `pol` matches child word
    representations `(w0, w1)`. Mirrors `pair_policy_matches_reps`. -/
def pairPolicyMatchesReps (pol : PairRcPolicy) (w0 w1 : IrRep) : Bool :=
  let r0 := repNeedsRc w0
  let r1 := repNeedsRc w1
  match pol with
  | .pairNone    => !r0 && !r1
  | .pairW0Rc    => r0 && !r1
  | .pairW1Rc    => !r0 && r1
  | .pairBothRc  => r0 && r1
  | .pairTagZero =>
      decide (w0 = .scalarI64) &&
      match w1 with
      | .tagged .singleNonAtom inner => repNeedsRc inner
      | .tagged _ _                  => false
      | _                            => r1
  | .pairTagNz   =>
      decide (w0 = .scalarI64) && (repIsTagged w1 || r1)
  | .pairTagEq t =>
      decide (w0 = .scalarI64) && decide (t > 0) &&
      match w1 with
      | .tagged (.multiNonAtom _) inner => repNeedsRc inner
      | .tagged _ _                     => false
      | _                               => r1

theorem pairPolicyMatchesReps_none_iff (w0 w1 : IrRep) :
    pairPolicyMatchesReps .pairNone w0 w1 = true ↔
      repNeedsRc w0 = false ∧ repNeedsRc w1 = false := by
  simp [pairPolicyMatchesReps]

theorem pairPolicyMatchesReps_both_iff (w0 w1 : IrRep) :
    pairPolicyMatchesReps .pairBothRc w0 w1 = true ↔
      repNeedsRc w0 = true ∧ repNeedsRc w1 = true := by
  simp [pairPolicyMatchesReps]

theorem pairPolicyMatchesReps_tagZero_requires_scalar_tag (w0 w1 : IrRep)
    (h : pairPolicyMatchesReps .pairTagZero w0 w1 = true) :
    w0 = .scalarI64 ∧ repNeedsRc w1 = true := by
  simp only [pairPolicyMatchesReps, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hw0, hw1⟩
  refine ⟨hw0, ?_⟩
  cases w1 with
  | tagged dom inner =>
    cases dom with
    | singleNonAtom => simpa [repNeedsRc] using hw1
    | multiNonAtom _ => simp at hw1
    | atomOnly => simp at hw1
  | _ => exact hw1

theorem pairPolicyMatchesReps_tagEq_requires_pos_tag (t : TagId) (w0 w1 : IrRep)
    (h : pairPolicyMatchesReps (.pairTagEq t) w0 w1 = true) :
    w0 = .scalarI64 ∧ t > 0 ∧ repNeedsRc w1 = true := by
  simp only [pairPolicyMatchesReps, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hw0, ht⟩, hw1⟩
  refine ⟨hw0, ht, ?_⟩
  cases w1 with
  | tagged dom inner =>
    cases dom with
    | multiNonAtom _ => simpa [repNeedsRc] using hw1
    | singleNonAtom => simp at hw1
    | atomOnly => simp at hw1
  | _ => exact hw1

/-! ============================================================================
    Part 2: Runtime Value Model, Perceus Heap Semantics, Tag-Domain Discipline,
            and Representation Typing Judgment (`HasRep`)
    ============================================================================ -/

/-- Heap-allocated Perceus runtime object with explicit reference count. -/
inductive HeapObj where
  | hRc (kind : RcKind) (rc : Nat) (payload : Nat)
  | hBigInt (rc : Nat) (limbs : Nat)
  | hStructBox (layoutId : LayoutId) (rc : Nat) (fields : List Int)
  deriving DecidableEq, Repr

/-- Reference count of a heap object. -/
def heapObjRc : HeapObj → Nat
  | .hRc _ rc _        => rc
  | .hBigInt rc _      => rc
  | .hStructBox _ rc _ => rc

/-- Abstract heap mapping addresses to optional live heap objects. -/
abbrev Heap := Addr → Option HeapObj

/-- Empty initial heap. -/
def emptyHeap : Heap := fun _ => none

/-- Functional heap update at address `a`. -/
def heapSet (H : Heap) (a : Addr) (obj : HeapObj) : Heap :=
  fun x => if x = a then some obj else H x

/-- Low-ZIR machine runtime values spanning all five representation families
    plus void. -/
inductive RtVal where
  | vI64 (n : Int)
  | vF64 (bits : Nat)
  | vRcPtr (addr : Addr) (kind : RcKind)
  | vBigInt (addr : Addr) (limbs : Nat)
  | vTagged (tag : TagId) (payload : RtVal)
  | vStructBox (addr : Addr) (layoutId : LayoutId)
  | vVoid
  deriving DecidableEq, Repr

/-- Exact ABI word count occupied by a runtime value (`0`, `1`, or `2`). -/
def rtValWordCount : RtVal → Nat
  | .vVoid       => 0
  | .vTagged _ _ => 2
  | _            => 1

/-- Coarse family of a runtime value. -/
def rtValFamily : RtVal → RepFamily
  | .vI64 _         => .famScalar
  | .vF64 _         => .famScalar
  | .vRcPtr _ _     => .famRcPtr
  | .vBigInt _ _    => .famBigInt
  | .vTagged _ _    => .famTagged
  | .vStructBox _ _ => .famStructBox
  | .vVoid          => .famVoid

/-- ABI register class of a runtime value. -/
def rtValAbiClass : RtVal → AbiRegClass
  | .vVoid          => .clsVoid
  | .vI64 _         => .clsGpr64
  | .vF64 _         => .clsXmm64
  | .vRcPtr _ _     => .clsGpr64
  | .vBigInt _ _    => .clsGpr64
  | .vStructBox _ _ => .clsGpr64
  | .vTagged _ _    => .clsTaggedPair128

/-- Tag-domain well-formedness predicate for a 2-word tagged union value
    `(tag, payload)` under `TagDomain`.
    - `singleNonAtom`: tag `0` denotes the non-atom payload; tag `> 0` is a
      bare atom carrying neutral payload `vI64 0`.
    - `multiNonAtom _`: every discriminator tag is strictly positive (`tag > 0`).
    - `atomOnly`: discriminator tag is strictly positive and payload is neutral
      (`vI64 0`), carrying no RC pointer. -/
def TagDomainValid (dom : TagDomain) (tag : TagId) (payload : RtVal) : Prop :=
  match dom with
  | .singleNonAtom   => tag = 0 ∨ (tag > 0 ∧ payload = .vI64 0)
  | .multiNonAtom _  => tag > 0
  | .atomOnly        => tag > 0 ∧ payload = .vI64 0

/-- Predicate indicating whether `(dom, tag)` carries a live non-atom payload
    (as opposed to a bare atom tag with zeroed payload word). -/
def tagCarriesPayload (dom : TagDomain) (tag : TagId) : Prop :=
  match dom with
  | .singleNonAtom  => tag = 0
  | .multiNonAtom _ => tag > 0
  | .atomOnly       => False

/-- Inductive representation-typing judgment `HasRep H v r`: runtime value `v`
    validly inhabits Low-ZIR representation `r` under heap `H`, with live
    Perceus reference counts (`rc > 0`) for all heap-backed objects and exact
    tag-domain discipline for tagged unions. -/
inductive HasRep (H : Heap) : RtVal → IrRep → Prop where
  | scalarI64 (n : Int) :
      HasRep H (.vI64 n) .scalarI64
  | scalarF64 (bits : Nat) :
      HasRep H (.vF64 bits) .scalarF64
  | rcPtr (a : Addr) (k : RcKind) (rc pay : Nat)
      (hObj : H a = some (.hRc k rc pay)) (hLive : rc > 0) :
      HasRep H (.vRcPtr a k) (.rcPtr k)
  | bigInt (a : Addr) (rc limbs : Nat)
      (hObj : H a = some (.hBigInt rc limbs)) (hLive : rc > 0) :
      HasRep H (.vBigInt a limbs) .bigInt
  | structBox (a : Addr) (lid : LayoutId) (rc : Nat) (fields : List Int)
      (hObj : H a = some (.hStructBox lid rc fields)) (hLive : rc > 0) :
      HasRep H (.vStructBox a lid) (.structBox lid)
  | tagged (dom : TagDomain) (inner : IrRep) (tag : TagId) (pay : RtVal)
      (hDom : TagDomainValid dom tag pay)
      (hPay : tagCarriesPayload dom tag → HasRep H pay inner) :
      HasRep H (.vTagged tag pay) (.tagged dom inner)
  | voidRep :
      HasRep H .vVoid .voidRep

/-! ### Part 2 Fundamental Representation Safety Theorems -/

/-- Exact ABI word-count agreement: every well-typed runtime value occupies
    the exact ABI word width (`0`, `1`, or `2`) declared by its `IrRep`. -/
theorem hasRep_wordCount_eq {H : Heap} {v : RtVal} {r : IrRep}
    (h : HasRep H v r) : rtValWordCount v = repWordCount r := by
  cases h <;> rfl

/-- Exact ABI register-class agreement (GPR vs XMM vs 2-word Tagged vs Void). -/
theorem hasRep_abiClass_eq {H : Heap} {v : RtVal} {r : IrRep}
    (h : HasRep H v r) : rtValAbiClass v = repAbiClass r := by
  cases h <;> rfl

/-- Exact representation-family agreement across `{Scalar, RcPtr, BigInt,
    Tagged, StructBox, Void}`. -/
theorem hasRep_family_eq {H : Heap} {v : RtVal} {r : IrRep}
    (h : HasRep H v r) : rtValFamily v = repFamily r := by
  cases h <;> rfl

/-- No runtime value can inhabit two representations of different families. -/
theorem hasRep_unique_family {H : Heap} {v : RtVal} {r1 r2 : IrRep}
    (h1 : HasRep H v r1) (h2 : HasRep H v r2) :
    repFamily r1 = repFamily r2 := by
  rw [← hasRep_family_eq h1, hasRep_family_eq h2]

/-- No runtime value can inhabit two representations of different ABI widths. -/
theorem hasRep_unique_wordCount {H : Heap} {v : RtVal} {r1 r2 : IrRep}
    (h1 : HasRep H v r1) (h2 : HasRep H v r2) :
    repWordCount r1 = repWordCount r2 := by
  rw [← hasRep_wordCount_eq h1, hasRep_wordCount_eq h2]

/-- No runtime value can inhabit both `scalarI64` and `scalarF64`. -/
theorem hasRep_scalar_class_disjoint {H : Heap} {v : RtVal}
    (h1 : HasRep H v .scalarI64) (h2 : HasRep H v .scalarF64) : False := by
  cases h1
  cases h2

/-- A `scalarI64` or `scalarF64` runtime value can never inhabit any RC pointer,
    BigInt, StructBox, or Tagged representation. -/
theorem hasRep_scalar_never_rcPtr {H : Heap} {v : RtVal} {r : IrRep}
    (hSc : HasRep H v .scalarI64 ∨ HasRep H v .scalarF64)
    (hRc : repIsRcPtr r = true) : ¬ HasRep H v r := by
  intro hr
  have hf := hasRep_family_eq hr
  rcases hSc with h1 | h2
  · have hs := hasRep_family_eq h1
    rw [hs] at hf
    cases r <;> simp [repIsRcPtr] at hRc <;> simp [repFamily] at hf
  · have hs := hasRep_family_eq h2
    rw [hs] at hf
    cases r <;> simp [repIsRcPtr] at hRc <;> simp [repFamily] at hf

/-- Exact `RcKind` uniqueness: a runtime `vRcPtr` inhabits only its own `RcKind`. -/
theorem hasRep_rcPtr_kind_unique {H : Heap} {v : RtVal} {k1 k2 : RcKind}
    (h1 : HasRep H v (.rcPtr k1)) (h2 : HasRep H v (.rcPtr k2)) : k1 = k2 := by
  cases h1
  cases h2
  rfl

/-- Exact `StructBox` layout ID uniqueness: a runtime `vStructBox` inhabits
    only its own `LayoutId`. -/
theorem hasRep_structBox_layout_unique {H : Heap} {v : RtVal} {l1 l2 : LayoutId}
    (h1 : HasRep H v (.structBox l1)) (h2 : HasRep H v (.structBox l2)) : l1 = l2 := by
  cases h1
  cases h2
  rfl

/-- Monotonicity of `HasRep` under fresh heap allocation: allocating a new
    object at an unused address `a` (`H a = none`) preserves `HasRep` for all
    existing values. -/
theorem hasRep_heap_alloc_mono {H : Heap} {a : Addr} {obj : HeapObj}
    (hFresh : H a = none) :
    ∀ {v : RtVal} {r : IrRep}, HasRep H v r → HasRep (heapSet H a obj) v r := by
  intro v r h
  induction h with
  | scalarI64 n => exact .scalarI64 n
  | scalarF64 b => exact .scalarF64 b
  | rcPtr addr k rc pay hObj hLive =>
    have hne : addr ≠ a := by
      intro heq; subst heq; rw [hFresh] at hObj; cases hObj
    refine .rcPtr addr k rc pay ?_ hLive
    simp [heapSet, hne, hObj]
  | bigInt addr rc limbs hObj hLive =>
    have hne : addr ≠ a := by
      intro heq; subst heq; rw [hFresh] at hObj; cases hObj
    refine .bigInt addr rc limbs ?_ hLive
    simp [heapSet, hne, hObj]
  | structBox addr lid rc fields hObj hLive =>
    have hne : addr ≠ a := by
      intro heq; subst heq; rw [hFresh] at hObj; cases hObj
    refine .structBox addr lid rc fields ?_ hLive
    simp [heapSet, hne, hObj]
  | tagged dom inner tag pay hDom _ ih =>
    exact .tagged dom inner tag pay hDom (fun hcp => ih hcp)
  | voidRep => exact .voidRep

/-- Validating that a `vRcPtr`, `vBigInt`, or `vStructBox` always points to a
    live (`rc > 0`) heap object in `H`. -/
theorem hasRep_rcPtr_live_heap {H : Heap} {v : RtVal} {r : IrRep}
    (h : HasRep H v r) (hRc : repIsRcPtr r = true) :
    ∃ a obj, H a = some obj ∧ heapObjRc obj > 0 := by
  cases h with
  | rcPtr a k rc pay hObj hLive => exact ⟨a, .hRc k rc pay, hObj, hLive⟩
  | bigInt a rc limbs hObj hLive => exact ⟨a, .hBigInt rc limbs, hObj, hLive⟩
  | structBox a lid rc fields hObj hLive => exact ⟨a, .hStructBox lid rc fields, hObj, hLive⟩
  | scalarI64 _ | scalarF64 _ | tagged _ _ _ _ _ _ | voidRep =>
    simp [repIsRcPtr] at hRc

/-! ============================================================================
    Part 3: Low-ZIR CFG Syntax, Parallel PHI Edge Transfer Semantics, and
            Multi-Step Operational Semantics
    ============================================================================ -/

/-- A single PHI edge assignment `(dst, src)` carried on an `IR_JMP` edge
    (matching one `(phi_dsts[k], phi_srcs[k])` entry in `IrFunc`). -/
structure PhiEdge where
  dst : VReg
  src : VReg
  deriving DecidableEq, Repr

/-- Non-terminator Low-ZIR instruction covering scalar arithmetic, heap memory
    access, RC/BigInt/StructBox allocation, tagged-union construction, and
    guard-protected tagged-union payload unwrap. -/
inductive IrInst where
  | constI64 (dst : VReg) (val : Int)
  | constF64 (dst : VReg) (bits : Nat)
  | addI64 (dst : VReg) (lhs rhs : VReg)
  | subI64 (dst : VReg) (lhs rhs : VReg)
  | loadI64 (dst : VReg) (ptr : VReg) (fieldIdx : Nat)
  | storeI64 (ptr : VReg) (val : VReg) (fieldIdx : Nat)
  | allocRc (dst : VReg) (kind : RcKind) (payload : Nat)
  | allocBigInt (dst : VReg) (limbs : Nat)
  | allocStructBox (dst : VReg) (layoutId : LayoutId) (fields : List Int)
  | boxPairRc (dst : VReg) (pol : PairRcPolicy) (w0 w1 : VReg)
  | makeTagged (dst : VReg) (dom : TagDomain) (inner : IrRep) (tag : TagId) (pay : VReg)
  | makeBareAtom (dst : VReg) (dom : TagDomain) (inner : IrRep) (tag : TagId)
  | unwrapTagged (dst : VReg) (src : VReg) (expectedTag : TagId)
  | copyVReg (dst : VReg) (src : VReg)
  deriving DecidableEq, Repr

/-- CFG block terminator mirroring `IR_JMP`, `IR_BR_IF`, and `IR_RET` in
    `zed/backend/x64_full/ir_validate.zed`. -/
inductive IrTerm where
  | jmp (target : BlockId) (phis : List PhiEdge)
  | brIf (cond : VReg) (tTarget : BlockId) (fTarget : BlockId)
  | ret (val : VReg)
  deriving DecidableEq, Repr

/-- Low-ZIR CFG basic block with explicit SSA block parameters (`phiParams`),
    ordered straight-line instructions, and a single block terminator. -/
structure BasicBlock where
  id : BlockId
  phiParams : List VReg
  insts : List IrInst
  term : IrTerm
  deriving DecidableEq, Repr

/-- Low-ZIR function CFG with explicit entry block, entry parameters, block
    table, and `@cryptosafe` flag. -/
structure IrFunc where
  entryBlock : BlockId
  entryParams : List VReg
  blocks : List BasicBlock
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Lookup a basic block by `BlockId` in an `IrFunc`. -/
def findBlock (fn : IrFunc) (bid : BlockId) : Option BasicBlock :=
  fn.blocks.find? (fun b => b.id == bid)

/-- Association-list environment lookup by `VReg`. Computable and fast for
    both symbolic induction and kernel-checked `decide` witnesses. -/
def envLookup {α : Type} : List (VReg × α) → VReg → Option α
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else envLookup rest x

/-- Functional update on an association-list environment. -/
def envSet {α : Type} (m : List (VReg × α)) (k : VReg) (v : α) : List (VReg × α) :=
  (k, v) :: m

/-- Runtime SSA register file. -/
abbrev RegEnv := List (VReg × RtVal)

/-- Static representation map assigning each SSA `VReg` its declared `IrRep`. -/
abbrev RepEnv := List (VReg × IrRep)

/-- Computable heap representation for executable semantics, paired with a
    monotonically increasing fresh-address allocator `nextAddr`. -/
structure ExecHeap where
  entries : List (Addr × HeapObj)
  nextAddr : Addr
  deriving DecidableEq, Repr

/-- Lookup in an `ExecHeap`. -/
def execHeapLookup : List (Addr × HeapObj) → Addr → Option HeapObj
  | [], _ => none
  | (a, obj) :: rest, x => if a == x then some obj else execHeapLookup rest x

/-- View an `ExecHeap` as an abstract `Heap` function. -/
def ExecHeap.toHeap (eh : ExecHeap) : Heap :=
  fun a => execHeapLookup eh.entries a

/-- Empty executable heap starting at address `1` (`0` reserved as null). -/
def ExecHeap.empty : ExecHeap := { entries := [], nextAddr := 1 }

/-- Allocate a fresh heap object at `eh.nextAddr` and advance `nextAddr`. -/
def ExecHeap.alloc (eh : ExecHeap) (obj : HeapObj) : Addr × ExecHeap :=
  let a := eh.nextAddr
  (a, { entries := (a, obj) :: eh.entries, nextAddr := a + 1 })

/-- Freshness invariant for `ExecHeap`: every stored address is strictly below
    `eh.nextAddr`. -/
def ExecHeap.FreshInv (eh : ExecHeap) : Prop :=
  ∀ a obj, (a, obj) ∈ eh.entries → a < eh.nextAddr

theorem execHeapLookup_none_of_ge {entries : List (Addr × HeapObj)} {n a : Addr}
    (hInv : ∀ p ∈ entries, p.1 < n) (hGe : n ≤ a) :
    execHeapLookup entries a = none := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, obj⟩
    have hlt : k < n := hInv (k, obj) (List.Mem.head _)
    have hne : k ≠ a := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hGe)
    simp only [execHeapLookup, beq_iff_eq, hne, ↓reduceIte]
    exact ih (fun p hp => hInv p (List.Mem.tail _ hp))

theorem ExecHeap.toHeap_nextAddr_none {eh : ExecHeap} (hInv : eh.FreshInv) :
    eh.toHeap eh.nextAddr = none := by
  apply execHeapLookup_none_of_ge (n := eh.nextAddr)
  · intro p hp
    exact hInv p.1 p.2 hp
  · exact Nat.le_refl _

theorem ExecHeap.alloc_toHeap {eh : ExecHeap} {obj : HeapObj} :
    (eh.alloc obj).2.toHeap = heapSet eh.toHeap eh.nextAddr obj := by
  funext x
  simp only [ExecHeap.alloc, ExecHeap.toHeap, execHeapLookup, heapSet]
  by_cases hx : x = eh.nextAddr
  · subst hx
    simp
  · have hne : eh.nextAddr ≠ x := fun h => hx h.symm
    simp [hx, hne]

theorem ExecHeap.alloc_freshInv {eh : ExecHeap} {obj : HeapObj} (hInv : eh.FreshInv) :
    (eh.alloc obj).2.FreshInv := by
  intro a o hmem
  simp only [ExecHeap.alloc, List.mem_cons] at hmem
  rcases hmem with hhead | htail
  · cases hhead
    exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hInv a o htail)

/-! ### Environment Lookup Lemmas -/

theorem envLookup_set_same {α : Type} (m : List (VReg × α)) (k : VReg) (v : α) :
    envLookup (envSet m k v) k = some v := by
  simp [envSet, envLookup]

theorem envLookup_set_ne {α : Type} (m : List (VReg × α)) {k x : VReg} (v : α)
    (hne : k ≠ x) :
    envLookup (envSet m k v) x = envLookup m x := by
  simp [envSet, envLookup, hne]

theorem envLookup_append_left {α : Type} (m1 m2 : List (VReg × α)) {x : VReg} {v : α}
    (h : envLookup m1 x = some v) :
    envLookup (m1 ++ m2) x = some v := by
  induction m1 with
  | nil => simp [envLookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [List.cons_append, envLookup] at h ⊢
    by_cases hkx : k = x
    · subst hkx; simp at h ⊢; exact h
    · simp [hkx] at h ⊢; exact ih h

theorem envLookup_append_none {α : Type} (m1 m2 : List (VReg × α)) {x : VReg}
    (h : envLookup m1 x = none) :
    envLookup (m1 ++ m2) x = envLookup m2 x := by
  induction m1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [List.cons_append, envLookup] at h ⊢
    by_cases hkx : k = x
    · subst hkx; simp at h
    · simp [hkx] at h ⊢; exact ih h

/-! ### Parallel PHI Edge Transfer Semantics -/

/-- Phase 1 of parallel PHI transfer: evaluate all incoming edge sources
    against the *predecessor* register environment `ρ` before mutating any
    PHI destination (eliminates lost-copy / swap-cycle hazards). -/
def evalPhiSources (ρ : RegEnv) : List PhiEdge → Option (List (VReg × RtVal))
  | [] => some []
  | e :: rest =>
      match envLookup ρ e.src, evalPhiSources ρ rest with
      | some v, some tail => some ((e.dst, v) :: tail)
      | _, _ => none

/-- Phase 2 of parallel PHI transfer: atomically install all evaluated
    `(dst, val)` bindings on top of `ρ`. -/
def applyPhiEdges (ρ : RegEnv) (edges : List PhiEdge) : Option RegEnv :=
  match evalPhiSources ρ edges with
  | some bindings => some (bindings ++ ρ)
  | none          => none

/-- Environment well-typedness invariant: every live runtime value bound to
    register `v` in `ρ` inhabits the declared representation `Γ(v)` under `H`. -/
def EnvWellTyped (H : Heap) (ρ : RegEnv) (Γ : RepEnv) : Prop :=
  ∀ v val, envLookup ρ v = some val →
    ∃ r, envLookup Γ v = some r ∧ HasRep H val r

theorem envWellTyped_set {H : Heap} {ρ : RegEnv} {Γ : RepEnv}
    (hWt : EnvWellTyped H ρ Γ) {v : VReg} {val : RtVal} {r : IrRep}
    (hRep : envLookup Γ v = some r) (hHas : HasRep H val r) :
    EnvWellTyped H (envSet ρ v val) Γ := by
  intro x vx hlk
  by_cases hvx : v = x
  · subst hvx
    rw [envLookup_set_same] at hlk
    cases hlk
    exact ⟨r, hRep, hHas⟩
  · rw [envLookup_set_ne ρ val hvx] at hlk
    exact hWt x vx hlk

theorem envWellTyped_heap_alloc_mono {H : Heap} {ρ : RegEnv} {Γ : RepEnv}
    {a : Addr} {obj : HeapObj} (hFresh : H a = none)
    (hWt : EnvWellTyped H ρ Γ) :
    EnvWellTyped (heapSet H a obj) ρ Γ := by
  intro x vx hlk
  rcases hWt x vx hlk with ⟨r, hRep, hHas⟩
  exact ⟨r, hRep, hasRep_heap_alloc_mono hFresh hHas⟩

/-! ### Single-Instruction & Multi-Step CFG Operational Semantics -/

/-- Runtime machine state for Low-ZIR CFG execution. -/
structure MachineState where
  curBlock : BlockId
  env : RegEnv
  heap : ExecHeap
  deriving DecidableEq, Repr

/-- Result of executing a single Low-ZIR instruction. -/
inductive StepInstRes where
  | ok (env : RegEnv) (heap : ExecHeap)
  | trap (msg : String)
  deriving DecidableEq, Repr

/-- Result of executing a basic block terminator. -/
inductive StepTermRes where
  | nextBlock (bid : BlockId) (env : RegEnv)
  | returned (val : RtVal) (heap : ExecHeap)
  | trap (msg : String)
  deriving DecidableEq, Repr

/-- Result of bounded multi-step CFG evaluation. -/
inductive EvalRes where
  | returned (val : RtVal) (heap : ExecHeap)
  | outOfFuel (st : MachineState)
  | trap (msg : String)
  deriving DecidableEq, Repr

/-- Read field `idx` from a `StructBox` field list, defaulting to `0` if out of
    bounds (matching safe runtime access). -/
def readFieldInt (fields : List Int) (idx : Nat) : Int :=
  match fields[idx]? with
  | some n => n
  | none   => 0

/-- Execute one Low-ZIR instruction in `(ρ, eh)`.
    Crucially, `loadI64` and `storeI64` TRAP if given a non-pointer scalar or
    void value, and `unwrapTagged` TRAPS if given a non-tagged value or a tag
    mismatch — making every representation error dynamically observable! -/
def stepInst (ρ : RegEnv) (eh : ExecHeap) : IrInst → StepInstRes
  | .constI64 dst n =>
      .ok (envSet ρ dst (.vI64 n)) eh
  | .constF64 dst bits =>
      .ok (envSet ρ dst (.vF64 bits)) eh
  | .addI64 dst lhs rhs =>
      match envLookup ρ lhs, envLookup ρ rhs with
      | some (.vI64 a), some (.vI64 b) => .ok (envSet ρ dst (.vI64 (a + b))) eh
      | _, _ => .trap "addI64_non_scalar_i64"
  | .subI64 dst lhs rhs =>
      match envLookup ρ lhs, envLookup ρ rhs with
      | some (.vI64 a), some (.vI64 b) => .ok (envSet ρ dst (.vI64 (a - b))) eh
      | _, _ => .trap "subI64_non_scalar_i64"
  | .loadI64 dst ptr fidx =>
      match envLookup ρ ptr with
      | some (.vStructBox a _) =>
          match eh.toHeap a with
          | some (.hStructBox _ rc fields) =>
              if rc > 0 then .ok (envSet ρ dst (.vI64 (readFieldInt fields fidx))) eh
              else .trap "loadI64_dead_structBox"
          | _ => .trap "loadI64_dangling_structBox"
      | some (.vRcPtr a k) =>
          match eh.toHeap a with
          | some (.hRc k' rc pay) =>
              if k == k' && rc > 0 then .ok (envSet ρ dst (.vI64 (Int.ofNat pay))) eh
              else .trap "loadI64_dead_or_kind_mismatch_rcPtr"
          | _ => .trap "loadI64_dangling_rcPtr"
      | some (.vBigInt a _) =>
          match eh.toHeap a with
          | some (.hBigInt rc limbs) =>
              if rc > 0 then .ok (envSet ρ dst (.vI64 (Int.ofNat limbs))) eh
              else .trap "loadI64_dead_bigInt"
          | _ => .trap "loadI64_dangling_bigInt"
      | _ => .trap "loadI64_scalar_or_invalid_ptr"
  | .storeI64 ptr val _ =>
      match envLookup ρ ptr, envLookup ρ val with
      | some (.vStructBox a _), some _ =>
          match eh.toHeap a with
          | some (.hStructBox _ rc _) =>
              if rc > 0 then .ok ρ eh else .trap "storeI64_dead_structBox"
          | _ => .trap "storeI64_dangling_structBox"
      | some (.vRcPtr a k), some _ =>
          match eh.toHeap a with
          | some (.hRc k' rc _) =>
              if k == k' && rc > 0 then .ok ρ eh else .trap "storeI64_dead_rcPtr"
          | _ => .trap "storeI64_dangling_rcPtr"
      | some (.vBigInt a _), some _ =>
          match eh.toHeap a with
          | some (.hBigInt rc _) =>
              if rc > 0 then .ok ρ eh else .trap "storeI64_dead_bigInt"
          | _ => .trap "storeI64_dangling_bigInt"
      | _, _ => .trap "storeI64_scalar_or_invalid_ptr"
  | .allocRc dst k pay =>
      let (a, eh') := eh.alloc (.hRc k 1 pay)
      .ok (envSet ρ dst (.vRcPtr a k)) eh'
  | .allocBigInt dst limbs =>
      let (a, eh') := eh.alloc (.hBigInt 1 limbs)
      .ok (envSet ρ dst (.vBigInt a limbs)) eh'
  | .allocStructBox dst lid fields =>
      let (a, eh') := eh.alloc (.hStructBox lid 1 fields)
      .ok (envSet ρ dst (.vStructBox a lid)) eh'
  | .boxPairRc dst _ w0 w1 =>
      match envLookup ρ w0, envLookup ρ w1 with
      | some _, some _ =>
          let (a, eh') := eh.alloc (.hRc .rcBox 1 2)
          .ok (envSet ρ dst (.vRcPtr a .rcBox)) eh'
      | _, _ => .trap "boxPairRc_undef_operand"
  | .makeTagged dst dom _ tag pay =>
      match envLookup ρ pay with
      | some vPay =>
          match dom with
          | .singleNonAtom =>
              if tag == 0 then .ok (envSet ρ dst (.vTagged 0 vPay)) eh
              else .trap "makeTagged_singleNonAtom_nonzero_tag"
          | .multiNonAtom _ =>
              if tag > 0 then .ok (envSet ρ dst (.vTagged tag vPay)) eh
              else .trap "makeTagged_multiNonAtom_zero_tag"
          | .atomOnly => .trap "makeTagged_payload_in_atomOnly"
      | none => .trap "makeTagged_undef_payload"
  | .makeBareAtom dst dom _ tag =>
      match dom with
      | .singleNonAtom =>
          if tag > 0 then .ok (envSet ρ dst (.vTagged tag (.vI64 0))) eh
          else .trap "makeBareAtom_zero_tag"
      | .atomOnly =>
          if tag > 0 then .ok (envSet ρ dst (.vTagged tag (.vI64 0))) eh
          else .trap "makeBareAtom_zero_tag"
      | .multiNonAtom _ => .trap "makeBareAtom_in_multiNonAtom"
  | .unwrapTagged dst src expectedTag =>
      match envLookup ρ src with
      | some (.vTagged t pay) =>
          if t == expectedTag then .ok (envSet ρ dst pay) eh
          else .trap "unwrapTagged_tag_mismatch"
      | _ => .trap "unwrapTagged_non_tagged"
  | .copyVReg dst src =>
      match envLookup ρ src with
      | some v => .ok (envSet ρ dst v) eh
      | none   => .trap "copyVReg_undef_src"

/-- Execute a list of straight-line instructions inside a basic block. -/
def stepInstList (ρ : RegEnv) (eh : ExecHeap) : List IrInst → StepInstRes
  | [] => .ok ρ eh
  | inst :: rest =>
      match stepInst ρ eh inst with
      | .ok ρ' eh' => stepInstList ρ' eh' rest
      | .trap msg  => .trap msg

/-- Execute a block terminator in `(ρ, eh)`. -/
def stepTerm (ρ : RegEnv) (eh : ExecHeap) : IrTerm → StepTermRes
  | .jmp tgt phis =>
      match applyPhiEdges ρ phis with
      | some ρ' => .nextBlock tgt ρ'
      | none    => .trap "jmp_phi_src_undefined"
  | .brIf cond tBlk fBlk =>
      match envLookup ρ cond with
      | some (.vI64 c) =>
          if c != 0 then .nextBlock tBlk ρ else .nextBlock fBlk ρ
      | _ => .trap "brIf_non_scalar_cond"
  | .ret v =>
      match envLookup ρ v with
      | some val => .returned val eh
      | none     => .trap "ret_undef_val"

/-- Bounded multi-step CFG evaluation (total via `fuel`). -/
def evalCfg (fn : IrFunc) : Nat → MachineState → EvalRes
  | 0, st => .outOfFuel st
  | fuel + 1, st =>
      match findBlock fn st.curBlock with
      | none => .trap "block_not_found"
      | some blk =>
          match stepInstList st.env st.heap blk.insts with
          | .trap msg => .trap msg
          | .ok ρ1 eh1 =>
              match stepTerm ρ1 eh1 blk.term with
              | .trap msg => .trap msg
              | .returned v eh2 => .returned v eh2
              | .nextBlock nxt ρ2 =>
                  evalCfg fn fuel { curBlock := nxt, env := ρ2, heap := eh1 }

/-! ============================================================================
    Part 4: Fail-Closed PHI/Edge, Typed-Op, and Tag-Guard Dominance Validator
            (Mirroring `ir_rep_types.zed` & `ir_validate.zed`)
    ============================================================================ -/

/-- Fail-closed verifier error codes mirroring `VerifyErr` in
    `zed/backend/x64_full/ir_rep_types.zed` plus fine-grained PHI edge errors. -/
inductive VerifyErr where
  | phiArityMismatch
  | phiRepMismatch
  | phiDuplicateDst
  | phiDstNotBlockParam
  | scalarPassedAsRc
  | uncheckedUnionUnwrap
  | pairRcPolicyMismatch
  | outOfBoundsVreg
  | invalidIr
  | cryptoViolation
  deriving DecidableEq, Repr

/-- Decidable verification outcome (`ok` or fail-closed `err`). -/
inductive VerifyRes where
  | ok
  | err (e : VerifyErr)
  deriving DecidableEq, Repr

/-- Sequential composition of fail-closed verification checks. -/
def VerifyRes.andThen (r : VerifyRes) (k : Unit → VerifyRes) : VerifyRes :=
  match r with
  | .ok    => k ()
  | .err e => .err e

/-- Exact mirror of `phi_rep_check` in `zed/backend/x64_full/ir_rep_types.zed`:
    1. First checks exact ABI word-count width (`0`, `1`, or `2`); mismatch
       fails closed with `VerifyErr.phiArityMismatch`.
    2. Then checks exact structural `IrRep` equality (`irRepEq`, bounded by
       `MAX_TAG_DEPTH = 64`); mismatch fails closed with `VerifyErr.phiRepMismatch`. -/
def phiRepCheck (dst src : IrRep) : VerifyRes :=
  if repWordCount dst != repWordCount src then
    .err .phiArityMismatch
  else if !irRepEq dst src then
    .err .phiRepMismatch
  else
    .ok

/-- Check one incoming PHI edge against the target block's parameter list,
    already-seen destination set, and representation map `Γ`. -/
def checkPhiEdge (Γ : RepEnv) (tgtParams : List VReg) (seen : List VReg)
    (e : PhiEdge) : VerifyRes :=
  if !tgtParams.contains e.dst then
    .err .phiDstNotBlockParam
  else if seen.contains e.dst then
    .err .phiDuplicateDst
  else
    match envLookup Γ e.dst, envLookup Γ e.src with
    | some rDst, some rSrc => phiRepCheck rDst rSrc
    | _, _ => .err .outOfBoundsVreg

/-- Iterative fold checking all PHI edges in a `jmp` slice, tracking seen
    destinations to enforce duplicate-free bijection onto `tgtParams`. -/
def checkPhiEdgesAux (Γ : RepEnv) (tgtParams : List VReg) :
    List VReg → List PhiEdge → VerifyRes
  | _, [] => .ok
  | seen, e :: rest =>
      match checkPhiEdge Γ tgtParams seen e with
      | .ok    => checkPhiEdgesAux Γ tgtParams (e.dst :: seen) rest
      | .err e => .err e

/-- Full `IR_JMP` PHI edge-slice validator mirroring `ir_check_jmp_slice` and
    `ir_check_typed_ops` (`IR[#jmp]` branch):
    - Enforces exact arity `edges.length == tgtParams.length`.
    - Enforces every destination belongs to `tgtParams` and is distinct.
    - Enforces `phiRepCheck` (exact width + exact `IrRep` equality) on every edge. -/
def checkPhiEdgeList (Γ : RepEnv) (tgtParams : List VReg)
    (edges : List PhiEdge) : VerifyRes :=
  if edges.length != tgtParams.length then
    .err .phiArityMismatch
  else
    checkPhiEdgesAux Γ tgtParams [] edges

/-- Validate a single non-terminator instruction against `Γ`.
    Mirrors `ir_check_typed_ops` in `ir_rep_types.zed`:
    - `loadI64` / `storeI64` reject scalar (`scalarI64`, `scalarF64`) and
      `voidRep` base pointers with `.err .scalarPassedAsRc`.
    - `boxPairRc` enforces `pairPolicyMatchesReps` (`.err .pairRcPolicyMismatch`).
    - `makeTagged`, `makeBareAtom`, `unwrapTagged`, `addI64`, `subI64`,
      `alloc*`, and `copyVReg` enforce exact declared `IrRep` consistency. -/
def checkTypedInst (Γ : RepEnv) : IrInst → VerifyRes
  | .constI64 dst _ =>
      match envLookup Γ dst with
      | some .scalarI64 => .ok
      | some _          => .err .phiRepMismatch
      | none            => .err .outOfBoundsVreg
  | .constF64 dst _ =>
      match envLookup Γ dst with
      | some .scalarF64 => .ok
      | some _          => .err .phiRepMismatch
      | none            => .err .outOfBoundsVreg
  | .addI64 dst lhs rhs | .subI64 dst lhs rhs =>
      match envLookup Γ dst, envLookup Γ lhs, envLookup Γ rhs with
      | some .scalarI64, some .scalarI64, some .scalarI64 => .ok
      | some _, some _, some _ => .err .phiRepMismatch
      | _, _, _ => .err .outOfBoundsVreg
  | .loadI64 dst ptr _ =>
      match envLookup Γ dst, envLookup Γ ptr with
      | some .scalarI64, some rPtr =>
          if repIsScalar rPtr || decide (rPtr = .voidRep) then
            .err .scalarPassedAsRc
          else if repIsRcPtr rPtr then
            .ok
          else
            .err .scalarPassedAsRc
      | some _, some _ => .err .phiRepMismatch
      | _, _ => .err .outOfBoundsVreg
  | .storeI64 ptr val _ =>
      match envLookup Γ ptr, envLookup Γ val with
      | some rPtr, some _ =>
          if repIsScalar rPtr || decide (rPtr = .voidRep) then
            .err .scalarPassedAsRc
          else if repIsRcPtr rPtr then
            .ok
          else
            .err .scalarPassedAsRc
      | _, _ => .err .outOfBoundsVreg
  | .allocRc dst k _ =>
      match envLookup Γ dst with
      | some rDst => phiRepCheck rDst (.rcPtr k)
      | none      => .err .outOfBoundsVreg
  | .allocBigInt dst _ =>
      match envLookup Γ dst with
      | some rDst => phiRepCheck rDst .bigInt
      | none      => .err .outOfBoundsVreg
  | .allocStructBox dst lid _ =>
      match envLookup Γ dst with
      | some rDst => phiRepCheck rDst (.structBox lid)
      | none      => .err .outOfBoundsVreg
  | .boxPairRc dst pol w0 w1 =>
      match envLookup Γ dst, envLookup Γ w0, envLookup Γ w1 with
      | some rDst, some r0, some r1 =>
          if !irRepEq rDst (.rcPtr .rcBox) then
            .err .phiRepMismatch
          else if !pairPolicyMatchesReps pol r0 r1 then
            .err .pairRcPolicyMismatch
          else
            .ok
      | _, _, _ => .err .outOfBoundsVreg
  | .makeTagged dst dom inner tag pay =>
      match envLookup Γ dst, envLookup Γ pay with
      | some rDst, some rPay =>
          let tagOk :=
            match dom with
            | .singleNonAtom  => tag == 0
            | .multiNonAtom _ => tag > 0
            | .atomOnly       => false
          if !tagOk then
            .err .invalidIr
          else
            (phiRepCheck rDst (.tagged dom inner)).andThen fun () =>
              phiRepCheck inner rPay
      | _, _ => .err .outOfBoundsVreg
  | .makeBareAtom dst dom inner tag =>
      match envLookup Γ dst with
      | some rDst =>
          let tagOk :=
            match dom with
            | .singleNonAtom  => tag > 0
            | .atomOnly       => tag > 0
            | .multiNonAtom _ => false
          if !tagOk then
            .err .invalidIr
          else
            phiRepCheck rDst (.tagged dom inner)
      | none => .err .outOfBoundsVreg
  | .unwrapTagged dst src expectedTag =>
      match envLookup Γ dst, envLookup Γ src with
      | some rDst, some rSrc =>
          if repIsScalar rSrc then
            .err .scalarPassedAsRc
          else
            match rSrc with
            | .tagged dom inner =>
                let payloadTagOk :=
                  match dom with
                  | .singleNonAtom  => expectedTag == 0
                  | .multiNonAtom _ => expectedTag > 0
                  | .atomOnly       => false
                if !payloadTagOk then
                  .err .uncheckedUnionUnwrap
                else
                  phiRepCheck rDst inner
            | _ => .err .uncheckedUnionUnwrap
      | _, _ => .err .outOfBoundsVreg
  | .copyVReg dst src =>
      match envLookup Γ dst, envLookup Γ src with
      | some rDst, some rSrc => phiRepCheck rDst rSrc
      | _, _ => .err .outOfBoundsVreg

/-- Validate all instructions in a basic block. -/
def checkTypedInstList (Γ : RepEnv) : List IrInst → VerifyRes
  | [] => .ok
  | inst :: rest =>
      (checkTypedInst Γ inst).andThen fun () => checkTypedInstList Γ rest

/-- Validate a block terminator in `fn` against `Γ`.
    - `jmp tgt phis`: target must exist; `checkPhiEdgeList` must succeed.
    - `brIf cond tBlk fBlk`: `cond` must be `scalarI64`; both targets must
      exist and have `phiParams = []` (otherwise `.err .phiArityMismatch`).
    - `ret v`: `v` must be declared in `Γ`. -/
def checkTypedTerm (fn : IrFunc) (Γ : RepEnv) : IrTerm → VerifyRes
  | .jmp tgt phis =>
      match findBlock fn tgt with
      | none     => .err .invalidIr
      | some blk => checkPhiEdgeList Γ blk.phiParams phis
  | .brIf cond tBlk fBlk =>
      match envLookup Γ cond with
      | none            => .err .outOfBoundsVreg
      | some .scalarI64 =>
          match findBlock fn tBlk, findBlock fn fBlk with
          | some tb, some fb =>
              if tb.phiParams.length != 0 || fb.phiParams.length != 0 then
                .err .phiArityMismatch
              else
                .ok
          | _, _ => .err .invalidIr
      | some _ => .err .phiRepMismatch
  | .ret v =>
      match envLookup Γ v with
      | some _ => .ok
      | none   => .err .outOfBoundsVreg

/-- Validate all blocks of `fn` (entry block has no `phiParams`, every block
    passes `checkTypedInstList` and `checkTypedTerm`). -/
def checkAllBlocks (fn : IrFunc) (Γ : RepEnv) : List BasicBlock → VerifyRes
  | [] => .ok
  | blk :: rest =>
      if blk.id == fn.entryBlock && blk.phiParams.length != 0 then
        .err .invalidIr
      else
        (checkTypedInstList Γ blk.insts).andThen fun () =>
          (checkTypedTerm fn Γ blk.term).andThen fun () =>
            checkAllBlocks fn Γ rest

/-! ### Tag-Guard Dominance Validator (Mirroring `ir_check_tag_guards`) -/

/-- Kind of tag-guard annotation mirroring `TagGuardKind` in `ir_rep_types.zed`. -/
inductive TagGuardKind where
  | guard
  | unwrap
  deriving DecidableEq, Repr

/-- Tag-guard or union-unwrap annotation at `(block, instIdx)` for tagged union
    SSA register `vreg` and `expectedTag`. Mirrors `TagGuard`. -/
structure TagGuard where
  kind : TagGuardKind
  block : BlockId
  instIdx : InstIdx
  vreg : VReg
  expectedTag : TagId
  deriving DecidableEq, Repr

/-- Dominance relation oracle between CFG blocks (`dom a b = true` means block
    `a` dominates block `b`). -/
abbrev DomOracle := BlockId → BlockId → Bool

/-- Returns `true` iff guard `h` strictly dominates unwrap `g` under `dom`
    (same block with `h.instIdx < g.instIdx`, or entry-guard at `0 == 0`,
    or distinct blocks with `dom h.block g.block = true`).
    Exact mirror of `dom_ok` in `ir_check_tag_guards` in `ir_rep_types.zed`. -/
def guardDominates (dom : DomOracle) (h g : TagGuard) : Bool :=
  (h.block == g.block && (h.instIdx < g.instIdx || (h.instIdx == 0 && g.instIdx == 0))) ||
  (h.block != g.block && dom h.block g.block)

/-- Returns `true` iff some `#guard` in `allGuards` matches `(g.vreg, g.expectedTag)`
    and dominates `g`. -/
def hasDominatingGuard (dom : DomOracle) (allGuards : List TagGuard)
    (g : TagGuard) : Bool :=
  allGuards.any fun h =>
    decide (h.kind = .guard) &&
    (h.vreg == g.vreg) &&
    (h.expectedTag == g.expectedTag) &&
    guardDominates dom h g

/-- Check a single `TagGuard` entry against `Γ`, `dom`, and `allGuards`.
    Exact mirror of the loop body of `ir_check_tag_guards`. -/
def checkOneTagGuard (Γ : RepEnv) (dom : DomOracle) (allGuards : List TagGuard)
    (g : TagGuard) : VerifyRes :=
  match envLookup Γ g.vreg with
  | none => .err .outOfBoundsVreg
  | some r =>
      match g.kind with
      | .guard => .ok
      | .unwrap =>
          if repIsScalar r then
            .err .scalarPassedAsRc
          else if !repIsTagged r then
            .err .uncheckedUnionUnwrap
          else if !hasDominatingGuard dom allGuards g then
            .err .uncheckedUnionUnwrap
          else
            .ok

/-- Validate all tag-guard annotations in `guards`. -/
def checkTagGuardsAux (Γ : RepEnv) (dom : DomOracle) (allGuards : List TagGuard) :
    List TagGuard → VerifyRes
  | [] => .ok
  | g :: rest =>
      (checkOneTagGuard Γ dom allGuards g).andThen fun () =>
        checkTagGuardsAux Γ dom allGuards rest

/-- Top-level tag-guard dominance validator mirroring `ir_check_tag_guards`. -/
def checkTagGuards (Γ : RepEnv) (dom : DomOracle) (guards : List TagGuard) : VerifyRes :=
  checkTagGuardsAux Γ dom guards guards

/-- Top-level fail-closed representation-typed Low-ZIR validator mirroring
    `ir_validate_typed` in `zed/backend/x64_full/ir_validate.zed`. -/
def validateFunc (fn : IrFunc) (Γ : RepEnv) (dom : DomOracle)
    (guards : List TagGuard) : VerifyRes :=
  match findBlock fn fn.entryBlock with
  | none => .err .invalidIr
  | some _ =>
      (checkAllBlocks fn Γ fn.blocks).andThen fun () =>
        checkTagGuards Γ dom guards

/-! ============================================================================
    Part 5: Complete Width/Tag/Family/Kind/Layout Mismatch Rejection,
            Parallel PHI Preservation, Tag-Guard Unwrap Safety, PHI-Simplify
            Invariance, and End-to-End Multi-Step CFG Soundness
    ============================================================================ -/

/-! ### 5.1 `VerifyRes.andThen` Decomposition Lemmas -/

theorem andThen_eq_ok_iff (r : VerifyRes) (k : Unit → VerifyRes) :
    r.andThen k = .ok ↔ r = .ok ∧ k () = .ok := by
  cases r with
  | ok => simp [VerifyRes.andThen]
  | err e => simp [VerifyRes.andThen]

theorem andThen_left_ok {r : VerifyRes} {k : Unit → VerifyRes}
    (h : r.andThen k = .ok) : r = .ok :=
  ((andThen_eq_ok_iff r k).mp h).1

theorem andThen_right_ok {r : VerifyRes} {k : Unit → VerifyRes}
    (h : r.andThen k = .ok) : k () = .ok :=
  ((andThen_eq_ok_iff r k).mp h).2

/-! ### 5.2 `phiRepCheck` Width & Representation Mismatch Rejection Theorems -/

/-- Whenever ABI word widths differ (`0` vs `1` vs `2`), `phiRepCheck`
    rejects deterministically with `VerifyErr.phiArityMismatch`. -/
theorem phiRepCheck_rejects_width_mismatch {dst src : IrRep}
    (hNe : repWordCount dst ≠ repWordCount src) :
    phiRepCheck dst src = .err .phiArityMismatch := by
  unfold phiRepCheck
  have hBne : (repWordCount dst != repWordCount src) = true := by
    simp [bne, hNe]
  simp [hBne]

/-- Whenever ABI word widths match but the representations differ,
    `phiRepCheck` rejects deterministically with `VerifyErr.phiRepMismatch`. -/
theorem phiRepCheck_rejects_rep_mismatch {dst src : IrRep}
    (hW : repWordCount dst = repWordCount src) (hNe : dst ≠ src) :
    phiRepCheck dst src = .err .phiRepMismatch := by
  unfold phiRepCheck
  have hBne : (repWordCount dst != repWordCount src) = false := by
    simp [bne, hW]
  have hEqF : irRepEq dst src = false := irRepEq_false_of_ne hNe
  simp [hBne, hEqF]

/-- Soundness of `phiRepCheck`: returning `.ok` guarantees propositional
    equality `dst = src` (zero false positives across all widths, families,
    RC kinds, struct layout IDs, and tag domains). -/
theorem phiRepCheck_ok_implies_eq {dst src : IrRep}
    (h : phiRepCheck dst src = .ok) : dst = src := by
  unfold phiRepCheck at h
  by_cases hw : repWordCount dst = repWordCount src
  · simp only [bne, hw, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases heq : irRepEq dst src with
    | true  => exact irRepEq_sound heq
    | false => simp [heq] at h
  · have hBne : (repWordCount dst != repWordCount src) = true := by simp [bne, hw]
    simp [hBne] at h

/-- Completeness of `phiRepCheck` for all representations within
    `MAX_TAG_DEPTH`. -/
theorem phiRepCheck_complete {r : IrRep} (hDepth : repDepth r < MAX_TAG_DEPTH) :
    phiRepCheck r r = .ok := by
  unfold phiRepCheck
  have hEq : irRepEq r r = true := irRepEq_complete hDepth rfl
  simp [hEq]

/-- Contrapositive master rejection theorem: ANY mismatch (`dst ≠ src`) is
    guaranteed to be rejected (`phiRepCheck dst src ≠ .ok`). -/
theorem phiRepCheck_rejects_any_mismatch {dst src : IrRep} (hNe : dst ≠ src) :
    phiRepCheck dst src ≠ .ok := by
  intro hOk
  exact hNe (phiRepCheck_ok_implies_eq hOk)

/-! ### 5.3 Exhaustive Pairwise Rejection Across `{Scalar, RcPtr, BigInt, Tagged, StructBox}` -/

theorem phiRepCheck_rejects_tagged_vs_scalarI64 (d : TagDomain) (i : IrRep) :
    phiRepCheck (.tagged d i) .scalarI64 = .err .phiArityMismatch :=
  phiRepCheck_rejects_width_mismatch (by simp [repWordCount])

theorem phiRepCheck_rejects_scalarI64_vs_tagged (d : TagDomain) (i : IrRep) :
    phiRepCheck .scalarI64 (.tagged d i) = .err .phiArityMismatch :=
  phiRepCheck_rejects_width_mismatch (by simp [repWordCount])

theorem phiRepCheck_rejects_tagged_vs_rcPtr (d : TagDomain) (i : IrRep) (k : RcKind) :
    phiRepCheck (.tagged d i) (.rcPtr k) = .err .phiArityMismatch :=
  phiRepCheck_rejects_width_mismatch (by simp [repWordCount])

theorem phiRepCheck_rejects_tagged_vs_bigInt (d : TagDomain) (i : IrRep) :
    phiRepCheck (.tagged d i) .bigInt = .err .phiArityMismatch :=
  phiRepCheck_rejects_width_mismatch (by simp [repWordCount])

theorem phiRepCheck_rejects_tagged_vs_structBox (d : TagDomain) (i : IrRep) (lid : LayoutId) :
    phiRepCheck (.tagged d i) (.structBox lid) = .err .phiArityMismatch :=
  phiRepCheck_rejects_width_mismatch (by simp [repWordCount])

theorem phiRepCheck_rejects_void_vs_singleWord {r : IrRep} (hW : repWordCount r = 1) :
    phiRepCheck .voidRep r = .err .phiArityMismatch :=
  phiRepCheck_rejects_width_mismatch (by rw [hW]; simp [repWordCount])

theorem phiRepCheck_rejects_scalarI64_vs_scalarF64 :
    phiRepCheck .scalarI64 .scalarF64 = .err .phiRepMismatch :=
  phiRepCheck_rejects_rep_mismatch rfl (by decide)

theorem phiRepCheck_rejects_scalarI64_vs_rcPtr (k : RcKind) :
    phiRepCheck .scalarI64 (.rcPtr k) = .err .phiRepMismatch :=
  phiRepCheck_rejects_rep_mismatch rfl (by intro h; cases h)

theorem phiRepCheck_rejects_scalarI64_vs_bigInt :
    phiRepCheck .scalarI64 .bigInt = .err .phiRepMismatch :=
  phiRepCheck_rejects_rep_mismatch rfl (by decide)

theorem phiRepCheck_rejects_scalarI64_vs_structBox (lid : LayoutId) :
    phiRepCheck .scalarI64 (.structBox lid) = .err .phiRepMismatch :=
  phiRepCheck_rejects_rep_mismatch rfl (by intro h; cases h)

theorem phiRepCheck_rejects_rcPtr_vs_bigInt (k : RcKind) :
    phiRepCheck (.rcPtr k) .bigInt = .err .phiRepMismatch :=
  phiRepCheck_rejects_rep_mismatch rfl (by intro h; cases h)

theorem phiRepCheck_rejects_rcPtr_vs_structBox (k : RcKind) (lid : LayoutId) :
    phiRepCheck (.rcPtr k) (.structBox lid) = .err .phiRepMismatch :=
  phiRepCheck_rejects_rep_mismatch rfl (by intro h; cases h)

theorem phiRepCheck_rejects_bigInt_vs_structBox (lid : LayoutId) :
    phiRepCheck .bigInt (.structBox lid) = .err .phiRepMismatch :=
  phiRepCheck_rejects_rep_mismatch rfl (by intro h; cases h)

theorem phiRepCheck_rejects_rcPtr_kind_mismatch {k1 k2 : RcKind} (hne : k1 ≠ k2) :
    phiRepCheck (.rcPtr k1) (.rcPtr k2) = .err .phiRepMismatch :=
  phiRepCheck_rejects_rep_mismatch rfl (fun h => hne (by cases h; rfl))

theorem phiRepCheck_rejects_structBox_layout_mismatch {l1 l2 : LayoutId} (hne : l1 ≠ l2) :
    phiRepCheck (.structBox l1) (.structBox l2) = .err .phiRepMismatch :=
  phiRepCheck_rejects_rep_mismatch rfl (fun h => hne (by cases h; rfl))

theorem phiRepCheck_rejects_tagged_domain_mismatch {d1 d2 : TagDomain} {i1 i2 : IrRep}
    (hne : d1 ≠ d2) :
    phiRepCheck (.tagged d1 i1) (.tagged d2 i2) = .err .phiRepMismatch :=
  phiRepCheck_rejects_rep_mismatch rfl (fun h => hne (by cases h; rfl))

theorem phiRepCheck_rejects_tagged_inner_mismatch {d : TagDomain} {i1 i2 : IrRep}
    (hne : i1 ≠ i2) :
    phiRepCheck (.tagged d i1) (.tagged d i2) = .err .phiRepMismatch :=
  phiRepCheck_rejects_rep_mismatch rfl (fun h => hne (by cases h; rfl))

/-! ### 5.4 PHI Edge List Validator Properties (Arity, Distinctness, Bijection) -/

theorem checkPhiEdge_ok_elim {Γ : RepEnv} {tgtParams seen : List VReg} {e : PhiEdge}
    (h : checkPhiEdge Γ tgtParams seen e = .ok) :
    e.dst ∈ tgtParams ∧
    e.dst ∉ seen ∧
    ∃ r, envLookup Γ e.dst = some r ∧ envLookup Γ e.src = some r := by
  unfold checkPhiEdge at h
  by_cases hMem : e.dst ∈ tgtParams
  · have hMemB : tgtParams.contains e.dst = true := List.contains_iff_mem.mpr hMem
    simp only [hMemB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hSeen : e.dst ∈ seen
    · simp [hSeen] at h
    · have hSeenB : seen.contains e.dst = false := by
        cases hc : seen.contains e.dst with
        | false => rfl
        | true  => exact absurd (List.contains_iff_mem.mp hc) hSeen
      simp only [hSeenB, Bool.false_eq_true, ↓reduceIte] at h
      cases hd : envLookup Γ e.dst with
      | none => simp [hd] at h
      | some rDst =>
        cases hs : envLookup Γ e.src with
        | none => simp [hd, hs] at h
        | some rSrc =>
          simp only [hd, hs] at h
          have heq : rDst = rSrc := phiRepCheck_ok_implies_eq h
          subst heq
          exact ⟨hMem, hSeen, rDst, rfl, rfl⟩
  · simp [hMem] at h

theorem checkPhiEdgesAux_all_ok {Γ : RepEnv} {tgtParams : List VReg} :
    ∀ (seen : List VReg) (edges : List PhiEdge),
      checkPhiEdgesAux Γ tgtParams seen edges = .ok →
      (∀ e ∈ edges, e.dst ∈ tgtParams ∧
        ∃ r, envLookup Γ e.dst = some r ∧ envLookup Γ e.src = some r) ∧
      (∀ e ∈ edges, e.dst ∉ seen) ∧
      (edges.map (·.dst)).Nodup
  | seen, [], _ => by
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil⟩
  | seen, e :: rest, h => by
      unfold checkPhiEdgesAux at h
      cases hOne : checkPhiEdge Γ tgtParams seen e with
      | err errCode => simp [hOne] at h
      | ok =>
        simp only [hOne] at h
        rcases checkPhiEdge_ok_elim hOne with ⟨hInTgt, hNotSeen, r, hDst, hSrc⟩
        rcases checkPhiEdgesAux_all_ok (e.dst :: seen) rest h with ⟨hRestMem, hRestNotSeen, hRestNodup⟩
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact ⟨hInTgt, r, hDst, hSrc⟩
          · exact hRestMem x htl
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hNotSeen
          · have hns := hRestNotSeen x htl
            intro hIn
            exact hns (List.Mem.tail _ hIn)
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, hRestNodup⟩
          intro hDup
          rcases List.mem_map.mp hDup with ⟨e', he'Mem, he'Dst⟩
          have hns := hRestNotSeen e' he'Mem
          rw [he'Dst] at hns
          exact hns (List.Mem.head _)

theorem checkPhiEdgeList_arity {Γ : RepEnv} {tgtParams : List VReg} {edges : List PhiEdge}
    (h : checkPhiEdgeList Γ tgtParams edges = .ok) :
    edges.length = tgtParams.length := by
  unfold checkPhiEdgeList at h
  by_cases hLen : edges.length = tgtParams.length
  · exact hLen
  · have hBne : (edges.length != tgtParams.length) = true := by simp [bne, hLen]
    simp [hBne] at h

theorem checkPhiEdgeList_sound {Γ : RepEnv} {tgtParams : List VReg} {edges : List PhiEdge}
    (h : checkPhiEdgeList Γ tgtParams edges = .ok) :
    edges.length = tgtParams.length ∧
    (edges.map (·.dst)).Nodup ∧
    ∀ e ∈ edges, e.dst ∈ tgtParams ∧
      ∃ r, envLookup Γ e.dst = some r ∧ envLookup Γ e.src = some r := by
  have hLen := checkPhiEdgeList_arity h
  unfold checkPhiEdgeList at h
  simp only [bne, hLen, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  rcases checkPhiEdgesAux_all_ok [] edges h with ⟨hMem, _, hNodup⟩
  exact ⟨hLen, hNodup, hMem⟩

/-- Contrapositive: if any edge in a `jmp` slice carries a width mismatch or
    representation mismatch, `checkPhiEdgeList` MUST reject (cannot return `.ok`). -/
theorem checkPhiEdgeList_rejects_mismatched_edge {Γ : RepEnv} {tgtParams : List VReg}
    {edges : List PhiEdge} {e : PhiEdge} {rDst rSrc : IrRep}
    (hIn : e ∈ edges)
    (hDst : envLookup Γ e.dst = some rDst)
    (hSrc : envLookup Γ e.src = some rSrc)
    (hNe : rDst ≠ rSrc) :
    checkPhiEdgeList Γ tgtParams edges ≠ .ok := by
  intro hOk
  rcases (checkPhiEdgeList_sound hOk).2.2 e hIn with ⟨_, r, hD', hS'⟩
  rw [hDst] at hD'; cases hD'
  rw [hSrc] at hS'; cases hS'
  exact hNe rfl

/-! ### 5.5 Parallel PHI Edge Transfer Type Preservation (Including Swap Cycles!) -/

/-- Helper lemma: every `(dst, val)` binding produced by `evalPhiSources ρ edges`
    satisfies `HasRep H val r` for `Γ(dst) = some r`, provided `ρ` is well-typed
    and every edge in `edges` has matching `Γ(dst) = Γ(src)`. -/
theorem evalPhiSources_wellTyped {H : Heap} {ρ : RegEnv} {Γ : RepEnv}
    (hWt : EnvWellTyped H ρ Γ) :
    ∀ (edges : List PhiEdge) (bindings : List (VReg × RtVal)),
      (∀ e ∈ edges, ∃ r, envLookup Γ e.dst = some r ∧ envLookup Γ e.src = some r) →
      evalPhiSources ρ edges = some bindings →
      ∀ v val, envLookup bindings v = some val →
        ∃ r, envLookup Γ v = some r ∧ HasRep H val r
  | [], bindings, _, hEval, v, val, hLk => by
      simp [evalPhiSources] at hEval
      subst hEval
      simp [envLookup] at hLk
  | e :: rest, bindings, hEdges, hEval, v, val, hLk => by
      simp only [evalPhiSources] at hEval
      cases hSrcLk : envLookup ρ e.src with
      | none => simp [hSrcLk] at hEval
      | some vSrc =>
        cases hRest : evalPhiSources ρ rest with
        | none => simp [hSrcLk, hRest] at hEval
        | some tail =>
          simp only [hSrcLk, hRest] at hEval
          cases hEval
          simp only [envLookup] at hLk
          by_cases hdv : e.dst = v
          · subst hdv
            simp at hLk
            subst hLk
            rcases hEdges e (List.Mem.head _) with ⟨r, hΓd, hΓs⟩
            rcases hWt e.src vSrc hSrcLk with ⟨r', hΓs', hHas⟩
            rw [hΓs] at hΓs'
            cases hΓs'
            exact ⟨r, hΓd, hHas⟩
          · simp [hdv] at hLk
            exact evalPhiSources_wellTyped hWt rest tail
              (fun x hx => hEdges x (List.Mem.tail _ hx)) hRest v val hLk

/-- **Core Parallel PHI Transfer Preservation Theorem**:
    If `ρ` satisfies `EnvWellTyped H ρ Γ`, `checkPhiEdgeList Γ tgtParams edges = .ok`,
    and parallel PHI transfer succeeds (`applyPhiEdges ρ edges = some ρ'`), then
    the successor register file `ρ'` satisfies `EnvWellTyped H ρ' Γ`.
    Every PHI destination receives a runtime value of the exact declared width,
    family, RC kind, layout ID, and tag domain — including cyclic parallel swaps! -/
theorem applyPhiEdges_preserves_envWellTyped {H : Heap} {ρ ρ' : RegEnv} {Γ : RepEnv}
    {tgtParams : List VReg} {edges : List PhiEdge}
    (hWt : EnvWellTyped H ρ Γ)
    (hVal : checkPhiEdgeList Γ tgtParams edges = .ok)
    (hStep : applyPhiEdges ρ edges = some ρ') :
    EnvWellTyped H ρ' Γ := by
  unfold applyPhiEdges at hStep
  cases hEval : evalPhiSources ρ edges with
  | none => simp [hEval] at hStep
  | some bindings =>
    simp only [hEval] at hStep
    cases hStep
    have hEdges := (checkPhiEdgeList_sound hVal).2.2
    intro v val hLk
    cases hBind : envLookup bindings v with
    | some vb =>
      have hApp := envLookup_append_left bindings ρ hBind
      rw [hApp] at hLk
      cases hLk
      exact evalPhiSources_wellTyped hWt edges bindings
        (fun e he => (hEdges e he).2) hEval v val hBind
    | none =>
      rw [envLookup_append_none bindings ρ hBind] at hLk
      exact hWt v val hLk

/-- **Parallel PHI Swap-Cycle Soundness Theorem**:
    On a 2-register cyclic swap edge `[(p0, p1), (p1, p0)]` (`p0 ≠ p1`),
    `applyPhiEdges` atomically swaps the runtime values of `p0` and `p1`
    without lost-copy corruption and preserves `EnvWellTyped`. -/
theorem parallel_phi_swap_cycle_sound {H : Heap} {ρ : RegEnv} {Γ : RepEnv}
    {p0 p1 : VReg} {v0 v1 : RtVal}
    (hne : p0 ≠ p1)
    (hWt : EnvWellTyped H ρ Γ)
    (h0 : envLookup ρ p0 = some v0)
    (h1 : envLookup ρ p1 = some v1)
    (hVal : checkPhiEdgeList Γ [p0, p1] [{ dst := p0, src := p1 }, { dst := p1, src := p0 }] = .ok) :
    ∃ ρ',
      applyPhiEdges ρ [{ dst := p0, src := p1 }, { dst := p1, src := p0 }] = some ρ' ∧
      envLookup ρ' p0 = some v1 ∧
      envLookup ρ' p1 = some v0 ∧
      EnvWellTyped H ρ' Γ := by
  let edges : List PhiEdge := [{ dst := p0, src := p1 }, { dst := p1, src := p0 }]
  have hStep : applyPhiEdges ρ edges = some ((p0, v1) :: (p1, v0) :: ρ) := by
    simp [edges, applyPhiEdges, evalPhiSources, h0, h1]
  refine ⟨(p0, v1) :: (p1, v0) :: ρ, hStep, ?_, ?_, ?_⟩
  · simp [envLookup]
  · simp [envLookup, hne]
  · exact applyPhiEdges_preserves_envWellTyped hWt hVal hStep

/-! ### 5.6 Tag-Guard Dominance Soundness & Guarded Unwrap Safety -/

theorem checkTagGuardsAux_sound {Γ : RepEnv} {dom : DomOracle} {allGuards : List TagGuard} :
    ∀ (gs : List TagGuard),
      checkTagGuardsAux Γ dom allGuards gs = .ok →
      ∀ g ∈ gs,
        (∃ r, envLookup Γ g.vreg = some r) ∧
        (g.kind = .unwrap →
          ∃ d inner, envLookup Γ g.vreg = some (.tagged d inner) ∧
            hasDominatingGuard dom allGuards g = true)
  | [], _, _, hMem => by cases hMem
  | g :: rest, hOk, x, hMem => by
      simp only [checkTagGuardsAux] at hOk
      have hOne := andThen_left_ok hOk
      have hRest := andThen_right_ok hOk
      rcases List.mem_cons.mp hMem with rfl | hTail
      · unfold checkOneTagGuard at hOne
        cases hRep : envLookup Γ x.vreg with
        | none => simp [hRep] at hOne
        | some r =>
          simp only [hRep] at hOne
          refine ⟨⟨r, rfl⟩, ?_⟩
          intro hKind
          rw [hKind] at hOne
          by_cases hSc : repIsScalar r = true
          · simp [hSc] at hOne
          · have hScF : repIsScalar r = false := by
              cases hc : repIsScalar r with
              | false => rfl
              | true  => exact absurd hc hSc
            simp only [hScF, Bool.false_eq_true, ↓reduceIte] at hOne
            cases r with
            | tagged d inner =>
              simp only [repIsTagged, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOne
              cases hDom : hasDominatingGuard dom allGuards x with
              | true  => exact ⟨d, inner, rfl, rfl⟩
              | false => simp [hDom] at hOne
            | scalarI64 | scalarF64 | rcPtr _ | bigInt | structBox _ | voidRep =>
              simp [repIsTagged] at hOne
      · exact checkTagGuardsAux_sound rest hRest x hTail

/-- **Tag-Guard Dominance Soundness Theorem**:
    If `checkTagGuards Γ dom guards = .ok`, then every `.unwrap` annotation in
    `guards` targets a `tagged` union vreg and is dominated by a matching
    `.guard` annotation on `(vreg, expectedTag)`. -/
theorem checkTagGuards_ok_implies_dominated {Γ : RepEnv} {dom : DomOracle}
    {guards : List TagGuard}
    (hOk : checkTagGuards Γ dom guards = .ok)
    {g : TagGuard} (hIn : g ∈ guards) (hUnwrap : g.kind = .unwrap) :
    ∃ d inner h,
      envLookup Γ g.vreg = some (.tagged d inner) ∧
      h ∈ guards ∧
      h.kind = .guard ∧
      h.vreg = g.vreg ∧
      h.expectedTag = g.expectedTag ∧
      guardDominates dom h g = true := by
  rcases (checkTagGuardsAux_sound guards hOk g hIn).2 hUnwrap with ⟨d, inner, hRep, hAny⟩
  unfold hasDominatingGuard at hAny
  rcases List.any_eq_true.mp hAny with ⟨h, hMem, hPred⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hPred
  rcases hPred with ⟨⟨⟨hKind, hVreg⟩, hTag⟩, hDom⟩
  exact ⟨d, inner, h, hRep, hMem, hKind, hVreg, hTag, hDom⟩

/-- **Guarded Union Unwrap Payload Safety Theorem**:
    If a runtime value `v` inhabits `.tagged dom inner` under `H`, its tag
    matches `expectedTag`, and `(dom, expectedTag)` carries a payload (i.e.
    `expectedTag = 0` for `singleNonAtom`, `expectedTag > 0` for `multiNonAtom`),
    then unwrapping yields a payload inhabiting `inner` under `H`. -/
theorem guarded_unwrap_payload_hasRep {H : Heap} {dom : TagDomain} {inner : IrRep}
    {tag expectedTag : TagId} {pay : RtVal}
    (hHas : HasRep H (.vTagged tag pay) (.tagged dom inner))
    (hTagEq : tag = expectedTag)
    (hCarries : tagCarriesPayload dom expectedTag) :
    HasRep H pay inner := by
  cases hHas with
  | tagged _ _ _ _ _ hPay =>
    rw [hTagEq] at hPay
    exact hPay hCarries

/-! ### 5.7 Single-Instruction & Multi-Step CFG Execution Type Safety -/

/-- **Single-Instruction Preservation Theorem**:
    Every instruction accepted by `checkTypedInst Γ inst = .ok` preserves both
    `ExecHeap.FreshInv` and `EnvWellTyped eh.toHeap ρ Γ` whenever it steps
    without trapping. -/
theorem stepInst_preserves_envWellTyped {ρ ρ' : RegEnv} {eh eh' : ExecHeap}
    {Γ : RepEnv} {inst : IrInst}
    (hFresh : eh.FreshInv)
    (hWt : EnvWellTyped eh.toHeap ρ Γ)
    (hVal : checkTypedInst Γ inst = .ok)
    (hStep : stepInst ρ eh inst = .ok ρ' eh') :
    eh'.FreshInv ∧ EnvWellTyped eh'.toHeap ρ' Γ := by
  cases inst with
  | constI64 dst n =>
    simp only [stepInst] at hStep; cases hStep
    simp only [checkTypedInst] at hVal
    cases hΓ : envLookup Γ dst with
    | none => simp [hΓ] at hVal
    | some r =>
      cases r <;> simp [hΓ] at hVal
      exact ⟨hFresh, envWellTyped_set hWt hΓ (.scalarI64 n)⟩
  | constF64 dst bits =>
    simp only [stepInst] at hStep; cases hStep
    simp only [checkTypedInst] at hVal
    cases hΓ : envLookup Γ dst with
    | none => simp [hΓ] at hVal
    | some r =>
      cases r <;> simp [hΓ] at hVal
      exact ⟨hFresh, envWellTyped_set hWt hΓ (.scalarF64 bits)⟩
  | addI64 dst lhs rhs =>
    simp only [stepInst] at hStep
    cases hl : envLookup ρ lhs with
    | none => simp [hl] at hStep
    | some vl =>
      cases vl <;> simp [hl] at hStep
      cases hr : envLookup ρ rhs with
      | none => simp [hr] at hStep
      | some vr =>
        cases vr <;> simp [hr] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        simp only [checkTypedInst] at hVal
        cases hΓd : envLookup Γ dst with
        | none => simp [hΓd] at hVal
        | some rd =>
          cases hΓl : envLookup Γ lhs with
          | none => simp [hΓd, hΓl] at hVal
          | some rl =>
            cases hΓr : envLookup Γ rhs with
            | none => simp [hΓd, hΓl, hΓr] at hVal
            | some rr =>
              cases rd <;> cases rl <;> cases rr <;> simp [hΓd, hΓl, hΓr] at hVal
              exact ⟨hFresh, envWellTyped_set hWt hΓd (.scalarI64 _)⟩
  | subI64 dst lhs rhs =>
    simp only [stepInst] at hStep
    cases hl : envLookup ρ lhs with
    | none => simp [hl] at hStep
    | some vl =>
      cases vl <;> simp [hl] at hStep
      cases hr : envLookup ρ rhs with
      | none => simp [hr] at hStep
      | some vr =>
        cases vr <;> simp [hr] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        simp only [checkTypedInst] at hVal
        cases hΓd : envLookup Γ dst with
        | none => simp [hΓd] at hVal
        | some rd =>
          cases hΓl : envLookup Γ lhs with
          | none => simp [hΓd, hΓl] at hVal
          | some rl =>
            cases hΓr : envLookup Γ rhs with
            | none => simp [hΓd, hΓl, hΓr] at hVal
            | some rr =>
              cases rd <;> cases rl <;> cases rr <;> simp [hΓd, hΓl, hΓr] at hVal
              exact ⟨hFresh, envWellTyped_set hWt hΓd (.scalarI64 _)⟩
  | loadI64 dst ptr fidx =>
    simp only [checkTypedInst] at hVal
    cases hΓd : envLookup Γ dst with
    | none => simp [hΓd] at hVal
    | some rd =>
      cases hΓp : envLookup Γ ptr with
      | none => simp [hΓd, hΓp] at hVal
      | some rp =>
        cases rd <;> simp [hΓd, hΓp] at hVal
        simp only [stepInst] at hStep
        cases hp : envLookup ρ ptr with
        | none => simp [hp] at hStep
        | some vp =>
          cases vp with
          | vStructBox a lid =>
            simp only [hp] at hStep
            cases hh : eh.toHeap a with
            | none => simp [hh] at hStep
            | some obj =>
              cases obj with
              | hStructBox lid' rc fields =>
                simp only [hh] at hStep
                split at hStep
                · cases hStep
                  exact ⟨hFresh, envWellTyped_set hWt hΓd (.scalarI64 _)⟩
                · cases hStep
              | _ => simp [hh] at hStep
          | vRcPtr a k =>
            simp only [hp] at hStep
            cases hh : eh.toHeap a with
            | none => simp [hh] at hStep
            | some obj =>
              cases obj with
              | hRc k' rc pay =>
                simp only [hh] at hStep
                split at hStep
                · cases hStep
                  exact ⟨hFresh, envWellTyped_set hWt hΓd (.scalarI64 _)⟩
                · cases hStep
              | _ => simp [hh] at hStep
          | vBigInt a limbs =>
            simp only [hp] at hStep
            cases hh : eh.toHeap a with
            | none => simp [hh] at hStep
            | some obj =>
              cases obj with
              | hBigInt rc limbs' =>
                simp only [hh] at hStep
                split at hStep
                · cases hStep
                  exact ⟨hFresh, envWellTyped_set hWt hΓd (.scalarI64 _)⟩
                · cases hStep
              | _ => simp [hh] at hStep
          | _ => simp [hp] at hStep
  | storeI64 ptr val fidx =>
    simp only [stepInst] at hStep
    cases hp : envLookup ρ ptr with
    | none => simp [hp] at hStep
    | some vp =>
      cases hv : envLookup ρ val with
      | none => simp [hp, hv] at hStep
      | some vv =>
        cases vp with
        | vStructBox a lid =>
          simp only [hp, hv] at hStep
          cases hh : eh.toHeap a with
          | none => simp [hh] at hStep
          | some obj =>
            cases obj with
            | hStructBox _ rc _ =>
              simp only [hh] at hStep
              split at hStep
              · cases hStep; exact ⟨hFresh, hWt⟩
              · cases hStep
            | _ => simp [hh] at hStep
        | vRcPtr a k =>
          simp only [hp, hv] at hStep
          cases hh : eh.toHeap a with
          | none => simp [hh] at hStep
          | some obj =>
            cases obj with
            | hRc k' rc _ =>
              simp only [hh] at hStep
              split at hStep
              · cases hStep; exact ⟨hFresh, hWt⟩
              · cases hStep
            | _ => simp [hh] at hStep
        | vBigInt a limbs =>
          simp only [hp, hv] at hStep
          cases hh : eh.toHeap a with
          | none => simp [hh] at hStep
          | some obj =>
            cases obj with
            | hBigInt rc _ =>
              simp only [hh] at hStep
              split at hStep
              · cases hStep; exact ⟨hFresh, hWt⟩
              · cases hStep
            | _ => simp [hh] at hStep
        | _ => simp [hp, hv] at hStep
  | allocRc dst k pay =>
    simp only [stepInst] at hStep
    cases hStep
    simp only [checkTypedInst] at hVal
    cases hΓd : envLookup Γ dst with
    | none => simp [hΓd] at hVal
    | some rDst =>
      simp only [hΓd] at hVal
      have hEq : rDst = .rcPtr k := phiRepCheck_ok_implies_eq hVal
      subst hEq
      have hFresh' := ExecHeap.alloc_freshInv (obj := .hRc k 1 pay) hFresh
      have hNone := ExecHeap.toHeap_nextAddr_none hFresh
      refine ⟨hFresh', ?_⟩
      rw [ExecHeap.alloc_toHeap]
      have hWt' := envWellTyped_heap_alloc_mono (obj := .hRc k 1 pay) hNone hWt
      refine envWellTyped_set hWt' hΓd (.rcPtr eh.nextAddr k 1 pay ?_ (by omega))
      simp [heapSet]
  | allocBigInt dst limbs =>
    simp only [stepInst] at hStep
    cases hStep
    simp only [checkTypedInst] at hVal
    cases hΓd : envLookup Γ dst with
    | none => simp [hΓd] at hVal
    | some rDst =>
      simp only [hΓd] at hVal
      have hEq : rDst = .bigInt := phiRepCheck_ok_implies_eq hVal
      subst hEq
      have hFresh' := ExecHeap.alloc_freshInv (obj := .hBigInt 1 limbs) hFresh
      have hNone := ExecHeap.toHeap_nextAddr_none hFresh
      refine ⟨hFresh', ?_⟩
      rw [ExecHeap.alloc_toHeap]
      have hWt' := envWellTyped_heap_alloc_mono (obj := .hBigInt 1 limbs) hNone hWt
      refine envWellTyped_set hWt' hΓd (.bigInt eh.nextAddr 1 limbs ?_ (by omega))
      simp [heapSet]
  | allocStructBox dst lid fields =>
    simp only [stepInst] at hStep
    cases hStep
    simp only [checkTypedInst] at hVal
    cases hΓd : envLookup Γ dst with
    | none => simp [hΓd] at hVal
    | some rDst =>
      simp only [hΓd] at hVal
      have hEq : rDst = .structBox lid := phiRepCheck_ok_implies_eq hVal
      subst hEq
      have hFresh' := ExecHeap.alloc_freshInv (obj := .hStructBox lid 1 fields) hFresh
      have hNone := ExecHeap.toHeap_nextAddr_none hFresh
      refine ⟨hFresh', ?_⟩
      rw [ExecHeap.alloc_toHeap]
      have hWt' := envWellTyped_heap_alloc_mono (obj := .hStructBox lid 1 fields) hNone hWt
      refine envWellTyped_set hWt' hΓd (.structBox eh.nextAddr lid 1 fields ?_ (by omega))
      simp [heapSet]
  | boxPairRc dst pol w0 w1 =>
    simp only [stepInst] at hStep
    cases h0 : envLookup ρ w0 with
    | none => simp [h0] at hStep
    | some _ =>
      cases h1 : envLookup ρ w1 with
      | none => simp [h0, h1] at hStep
      | some _ =>
        simp only [h0, h1] at hStep
        cases hStep
        simp only [checkTypedInst] at hVal
        cases hΓd : envLookup Γ dst with
        | none => simp [hΓd] at hVal
        | some rDst =>
          cases hΓ0 : envLookup Γ w0 with
          | none => simp [hΓd, hΓ0] at hVal
          | some r0 =>
            cases hΓ1 : envLookup Γ w1 with
            | none => simp [hΓd, hΓ0, hΓ1] at hVal
            | some r1 =>
              simp only [hΓd, hΓ0, hΓ1] at hVal
              cases heq : irRepEq rDst (.rcPtr .rcBox) with
              | false => simp [heq] at hVal
              | true =>
                have hDstEq : rDst = .rcPtr .rcBox := irRepEq_sound heq
                subst hDstEq
                have hFresh' := ExecHeap.alloc_freshInv (obj := .hRc .rcBox 1 2) hFresh
                have hNone := ExecHeap.toHeap_nextAddr_none hFresh
                refine ⟨hFresh', ?_⟩
                rw [ExecHeap.alloc_toHeap]
                have hWt' := envWellTyped_heap_alloc_mono (obj := .hRc .rcBox 1 2) hNone hWt
                refine envWellTyped_set hWt' hΓd (.rcPtr eh.nextAddr .rcBox 1 2 ?_ (by omega))
                simp [heapSet]
  | makeTagged dst dom inner tag pay =>
    simp only [checkTypedInst] at hVal
    cases hΓd : envLookup Γ dst with
    | none => simp [hΓd] at hVal
    | some rDst =>
      cases hΓp : envLookup Γ pay with
      | none => simp [hΓd, hΓp] at hVal
      | some rPay =>
        simp only [hΓd, hΓp] at hVal
        simp only [stepInst] at hStep
        cases hp : envLookup ρ pay with
        | none => simp [hp] at hStep
        | some vPay =>
          simp only [hp] at hStep
          rcases hWt pay vPay hp with ⟨rPay', hΓp', hHasPay⟩
          rw [hΓp] at hΓp'; cases hΓp'
          cases dom with
          | singleNonAtom =>
            by_cases ht : tag = 0
            · subst ht
              simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal hStep
              cases hStep
              have hDstEq := phiRepCheck_ok_implies_eq (andThen_left_ok hVal)
              have hPayEq := phiRepCheck_ok_implies_eq (andThen_right_ok hVal)
              subst hDstEq; subst hPayEq
              refine ⟨hFresh, envWellTyped_set hWt hΓd (.tagged .singleNonAtom inner 0 vPay ?_ ?_)⟩
              · exact Or.inl rfl
              · intro _; exact hHasPay
            · simp [ht] at hStep
          | multiNonAtom fp =>
            by_cases ht : tag > 0
            · simp only [ht, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal hStep
              cases hStep
              have hDstEq := phiRepCheck_ok_implies_eq (andThen_left_ok hVal)
              have hPayEq := phiRepCheck_ok_implies_eq (andThen_right_ok hVal)
              subst hDstEq; subst hPayEq
              refine ⟨hFresh, envWellTyped_set hWt hΓd (.tagged (.multiNonAtom fp) inner tag vPay ht ?_)⟩
              intro _; exact hHasPay
            · simp [ht] at hStep
          | atomOnly =>
            simp at hStep
  | makeBareAtom dst dom inner tag =>
    simp only [checkTypedInst] at hVal
    cases hΓd : envLookup Γ dst with
    | none => simp [hΓd] at hVal
    | some rDst =>
      simp only [hΓd] at hVal
      simp only [stepInst] at hStep
      cases dom with
      | singleNonAtom =>
        by_cases ht : tag > 0
        · simp only [ht, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal hStep
          cases hStep
          have hDstEq := phiRepCheck_ok_implies_eq hVal
          subst hDstEq
          refine ⟨hFresh, envWellTyped_set hWt hΓd (.tagged .singleNonAtom inner tag (.vI64 0) ?_ ?_)⟩
          · exact Or.inr ⟨ht, rfl⟩
          · intro hcp; simp [tagCarriesPayload] at hcp; exact absurd hcp (Nat.ne_of_gt ht)
        · simp [ht] at hStep
      | atomOnly =>
        by_cases ht : tag > 0
        · simp only [ht, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal hStep
          cases hStep
          have hDstEq := phiRepCheck_ok_implies_eq hVal
          subst hDstEq
          refine ⟨hFresh, envWellTyped_set hWt hΓd (.tagged .atomOnly inner tag (.vI64 0) ⟨ht, rfl⟩ ?_)⟩
          intro hcp; simp [tagCarriesPayload] at hcp
        · simp [ht] at hStep
      | multiNonAtom _ =>
        simp at hStep
  | unwrapTagged dst src expectedTag =>
    simp only [checkTypedInst] at hVal
    cases hΓd : envLookup Γ dst with
    | none => simp [hΓd] at hVal
    | some rDst =>
      cases hΓs : envLookup Γ src with
      | none => simp [hΓd, hΓs] at hVal
      | some rSrc =>
        simp only [hΓd, hΓs] at hVal
        cases rSrc with
        | tagged dom inner =>
          simp only [repIsScalar, Bool.false_eq_true, ↓reduceIte] at hVal
          simp only [stepInst] at hStep
          cases hs : envLookup ρ src with
          | none => simp [hs] at hStep
          | some vs =>
            cases vs with
            | vTagged t pay =>
              simp only [hs] at hStep
              by_cases ht : t = expectedTag
              · subst ht
                simp only [beq_self_eq_true, ↓reduceIte] at hStep
                cases hStep
                rcases hWt src (.vTagged t pay) hs with ⟨rS', hΓs', hHas⟩
                rw [hΓs] at hΓs'; cases hΓs'
                cases dom with
                | singleNonAtom =>
                  by_cases hz : t = 0
                  · subst hz
                    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal
                    have hDstEq := phiRepCheck_ok_implies_eq hVal
                    subst hDstEq
                    have hPay := guarded_unwrap_payload_hasRep hHas rfl (by simp [tagCarriesPayload])
                    exact ⟨hFresh, envWellTyped_set hWt hΓd hPay⟩
                  · simp [hz] at hVal
                | multiNonAtom fp =>
                  by_cases hp : t > 0
                  · simp only [hp, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal
                    have hDstEq := phiRepCheck_ok_implies_eq hVal
                    subst hDstEq
                    have hPay := guarded_unwrap_payload_hasRep hHas rfl hp
                    exact ⟨hFresh, envWellTyped_set hWt hΓd hPay⟩
                  · simp [hp] at hVal
                | atomOnly =>
                  simp at hVal
              · simp [ht] at hStep
            | _ => simp [hs] at hStep
        | scalarI64 | scalarF64 =>
          simp [repIsScalar] at hVal
        | rcPtr _ | bigInt | structBox _ | voidRep =>
          simp [repIsScalar] at hVal
  | copyVReg dst src =>
    simp only [stepInst] at hStep
    cases hs : envLookup ρ src with
    | none => simp [hs] at hStep
    | some v =>
      simp only [hs] at hStep; cases hStep
      simp only [checkTypedInst] at hVal
      cases hΓd : envLookup Γ dst with
      | none => simp [hΓd] at hVal
      | some rDst =>
        cases hΓs : envLookup Γ src with
        | none => simp [hΓd, hΓs] at hVal
        | some rSrc =>
          simp only [hΓd, hΓs] at hVal
          have hEq := phiRepCheck_ok_implies_eq hVal
          subst hEq
          rcases hWt src v hs with ⟨rS', hΓs', hHas⟩
          rw [hΓs] at hΓs'; cases hΓs'
          exact ⟨hFresh, envWellTyped_set hWt hΓd hHas⟩

/-- Instruction-list preservation theorem by induction on the block body. -/
theorem stepInstList_preserves_envWellTyped {ρ ρ' : RegEnv} {eh eh' : ExecHeap}
    {Γ : RepEnv} :
    ∀ (insts : List IrInst),
      eh.FreshInv →
      EnvWellTyped eh.toHeap ρ Γ →
      checkTypedInstList Γ insts = .ok →
      stepInstList ρ eh insts = .ok ρ' eh' →
      eh'.FreshInv ∧ EnvWellTyped eh'.toHeap ρ' Γ
  | [], hFresh, hWt, _, hStep => by
      simp [stepInstList] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      exact ⟨hFresh, hWt⟩
  | inst :: rest, hFresh, hWt, hVal, hStep => by
      simp only [checkTypedInstList] at hVal
      have hOneVal := andThen_left_ok hVal
      have hRestVal := andThen_right_ok hVal
      simp only [stepInstList] at hStep
      cases hOne : stepInst ρ eh inst with
      | trap msg => simp [hOne] at hStep
      | ok ρ1 eh1 =>
        simp only [hOne] at hStep
        rcases stepInst_preserves_envWellTyped hFresh hWt hOneVal hOne with ⟨hFresh1, hWt1⟩
        exact stepInstList_preserves_envWellTyped rest hFresh1 hWt1 hRestVal hStep

/-- Terminator preservation theorem: both `jmp` (via `applyPhiEdges`) and
    `brIf` preserve `EnvWellTyped`, and `ret` returns a value inhabiting its
    declared `IrRep`. -/
theorem stepTerm_preserves_envWellTyped {fn : IrFunc} {ρ : RegEnv} {eh : ExecHeap}
    {Γ : RepEnv} {term : IrTerm}
    (hWt : EnvWellTyped eh.toHeap ρ Γ)
    (hVal : checkTypedTerm fn Γ term = .ok) :
    (∀ nxt ρ', stepTerm ρ eh term = .nextBlock nxt ρ' → EnvWellTyped eh.toHeap ρ' Γ) ∧
    (∀ v eh', stepTerm ρ eh term = .returned v eh' →
      eh' = eh ∧ ∃ r, HasRep eh.toHeap v r) := by
  cases term with
  | jmp tgt phis =>
    simp only [checkTypedTerm] at hVal
    cases hBlk : findBlock fn tgt with
    | none => simp [hBlk] at hVal
    | some blk =>
      simp only [hBlk] at hVal
      constructor
      · intro nxt ρ' hStep
        simp only [stepTerm] at hStep
        cases hPhi : applyPhiEdges ρ phis with
        | none => simp [hPhi] at hStep
        | some ρ1 =>
          simp only [hPhi] at hStep
          cases hStep
          exact applyPhiEdges_preserves_envWellTyped hWt hVal hPhi
      · intro v eh' hStep
        simp only [stepTerm] at hStep
        cases hPhi : applyPhiEdges ρ phis <;> simp [hPhi] at hStep
  | brIf cond tBlk fBlk =>
    constructor
    · intro nxt ρ' hStep
      simp only [stepTerm] at hStep
      cases hc : envLookup ρ cond with
      | none => simp [hc] at hStep
      | some vc =>
        cases vc <;> simp [hc] at hStep
        split at hStep <;> (cases hStep; exact hWt)
    · intro v eh' hStep
      simp only [stepTerm] at hStep
      cases hc : envLookup ρ cond with
      | none => simp [hc] at hStep
      | some vc =>
        cases vc <;> simp [hc] at hStep
        split at hStep <;> cases hStep
  | ret v =>
    constructor
    · intro nxt ρ' hStep
      simp only [stepTerm] at hStep
      cases hv : envLookup ρ v <;> simp [hv] at hStep
    · intro val eh' hStep
      simp only [stepTerm] at hStep
      cases hv : envLookup ρ v with
      | none => simp [hv] at hStep
      | some v0 =>
        simp only [hv] at hStep
        cases hStep
        rcases hWt v val hv with ⟨r, _, hHas⟩
        exact ⟨rfl, r, hHas⟩

/-- Helper: `findBlock fn bid = some blk` implies `blk ∈ fn.blocks`. -/
theorem findBlock_mem {fn : IrFunc} {bid : BlockId} {blk : BasicBlock}
    (h : findBlock fn bid = some blk) : blk ∈ fn.blocks :=
  List.mem_of_find?_eq_some h

/-- Helper: `checkAllBlocks fn Γ blks = .ok` implies every `blk ∈ blks` passes
    both `checkTypedInstList` and `checkTypedTerm`. -/
theorem checkAllBlocks_mem {fn : IrFunc} {Γ : RepEnv} :
    ∀ (blks : List BasicBlock),
      checkAllBlocks fn Γ blks = .ok →
      ∀ blk ∈ blks,
        checkTypedInstList Γ blk.insts = .ok ∧
        checkTypedTerm fn Γ blk.term = .ok
  | [], _, _, hMem => by cases hMem
  | blk :: rest, hOk, b, hMem => by
      simp only [checkAllBlocks] at hOk
      split at hOk
      · cases hOk
      · have hInst := andThen_left_ok hOk
        have hRest1 := andThen_right_ok hOk
        have hTerm := andThen_left_ok hRest1
        have hRest := andThen_right_ok hRest1
        rcases List.mem_cons.mp hMem with rfl | hTail
        · exact ⟨hInst, hTerm⟩
        · exact checkAllBlocks_mem rest hRest b hTail

/-- **End-to-End Multi-Step CFG Execution Type & Representation Safety Theorem**:
    For ANY Low-ZIR function `fn` accepted by `validateFunc fn Γ dom guards = .ok`
    and ANY fuel bound `fuel`:
    starting from a fresh heap and well-typed register environment `st`,
    1. If `evalCfg fn fuel st = .returned val eh'`, then `eh'` preserves
       freshness and `val` validly inhabits some `IrRep` `r` under `eh'.toHeap`
       with exact ABI width `rtValWordCount val = repWordCount r`.
    2. If `evalCfg fn fuel st = .outOfFuel st'`, then the reached state `st'`
       satisfies `st'.heap.FreshInv` and `EnvWellTyped st'.heap.toHeap st'.env Γ`!
    No validated CFG execution can ever produce a width-mismatched or
    tag/family-mismatched PHI register value. -/
theorem evalCfg_preserves_type_safety {fn : IrFunc} {Γ : RepEnv} {dom : DomOracle}
    {guards : List TagGuard}
    (hVal : validateFunc fn Γ dom guards = .ok) :
    ∀ (fuel : Nat) (st : MachineState),
      st.heap.FreshInv →
      EnvWellTyped st.heap.toHeap st.env Γ →
      (∀ val eh', evalCfg fn fuel st = .returned val eh' →
        eh'.FreshInv ∧ ∃ r, HasRep eh'.toHeap val r ∧ rtValWordCount val = repWordCount r) ∧
      (∀ st', evalCfg fn fuel st = .outOfFuel st' →
        st'.heap.FreshInv ∧ EnvWellTyped st'.heap.toHeap st'.env Γ) := by
  have hAllBlks : checkAllBlocks fn Γ fn.blocks = .ok := by
    unfold validateFunc at hVal
    cases hEntry : findBlock fn fn.entryBlock with
    | none => simp [hEntry] at hVal
    | some _ =>
      simp only [hEntry] at hVal
      exact andThen_left_ok hVal
  intro fuel
  induction fuel with
  | zero =>
    intro st hFresh hWt
    constructor
    · intro val eh' hEval; simp [evalCfg] at hEval
    · intro st' hEval; simp [evalCfg] at hEval; subst hEval; exact ⟨hFresh, hWt⟩
  | succ k ih =>
    intro st hFresh hWt
    constructor
    · intro val eh' hEval
      simp only [evalCfg] at hEval
      cases hBlk : findBlock fn st.curBlock with
      | none => simp [hBlk] at hEval
      | some blk =>
        simp only [hBlk] at hEval
        rcases checkAllBlocks_mem fn.blocks hAllBlks blk (findBlock_mem hBlk) with ⟨hInstVal, hTermVal⟩
        cases hInst : stepInstList st.env st.heap blk.insts with
        | trap msg => simp [hInst] at hEval
        | ok ρ1 eh1 =>
          simp only [hInst] at hEval
          rcases stepInstList_preserves_envWellTyped blk.insts hFresh hWt hInstVal hInst with
            ⟨hFresh1, hWt1⟩
          rcases stepTerm_preserves_envWellTyped hWt1 hTermVal with ⟨hNext, hRet⟩
          cases hTerm : stepTerm ρ1 eh1 blk.term with
          | trap msg => simp [hTerm] at hEval
          | returned v0 eh2 =>
            simp only [hTerm] at hEval
            cases hEval
            rcases hRet val eh' hTerm with ⟨rfl, r, hHas⟩
            exact ⟨hFresh1, r, hHas, hasRep_wordCount_eq hHas⟩
          | nextBlock nxt ρ2 =>
            simp only [hTerm] at hEval
            have hWt2 := hNext nxt ρ2 hTerm
            exact (ih { curBlock := nxt, env := ρ2, heap := eh1 } hFresh1 hWt2).1 val eh' hEval
    · intro st' hEval
      simp only [evalCfg] at hEval
      cases hBlk : findBlock fn st.curBlock with
      | none => simp [hBlk] at hEval
      | some blk =>
        simp only [hBlk] at hEval
        rcases checkAllBlocks_mem fn.blocks hAllBlks blk (findBlock_mem hBlk) with ⟨hInstVal, hTermVal⟩
        cases hInst : stepInstList st.env st.heap blk.insts with
        | trap msg => simp [hInst] at hEval
        | ok ρ1 eh1 =>
          simp only [hInst] at hEval
          rcases stepInstList_preserves_envWellTyped blk.insts hFresh hWt hInstVal hInst with
            ⟨hFresh1, hWt1⟩
          rcases stepTerm_preserves_envWellTyped hWt1 hTermVal with ⟨hNext, _⟩
          cases hTerm : stepTerm ρ1 eh1 blk.term with
          | trap msg => simp [hTerm] at hEval
          | returned v0 eh2 => simp [hTerm] at hEval
          | nextBlock nxt ρ2 =>
            simp only [hTerm] at hEval
            have hWt2 := hNext nxt ρ2 hTerm
            exact (ih { curBlock := nxt, env := ρ2, heap := eh1 } hFresh1 hWt2).2 st' hEval

/-! ### 5.8 PHI-Simplification Edge-Rewrite Invariance (`ir_opt_phi_simplify`) -/

/-- A single-edge self-referential PHI (`dst = p, src = p`) always passes
    `phiRepCheck` whenever `p` is declared within `MAX_TAG_DEPTH`, and dropping
    a dead PHI parameter + its edge from a valid edge list preserves
    `checkPhiEdgeList`. -/
theorem self_phi_edge_rep_ok {Γ : RepEnv} {p : VReg} {r : IrRep}
    (hRep : envLookup Γ p = some r) (hDepth : repDepth r < MAX_TAG_DEPTH) :
    checkPhiEdgeList Γ [p] [{ dst := p, src := p }] = .ok := by
  simp only [checkPhiEdgeList, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, checkPhiEdgesAux, checkPhiEdge, List.contains_cons,
    beq_self_eq_true, Bool.true_or, Bool.not_true, List.contains_nil, hRep]
  rw [phiRepCheck_complete hDepth]

/-- Replacing a PHI source `src` with an alias `src'` that shares the exact
    same `IrRep` (`Γ(src') = Γ(src)`) preserves `checkPhiEdge` verbatim.
    Models loop-invariant and duplicate-PHI collapsing in
    `zed/selfhost/stage1_driver/ir_opt_phi_simplify.zed`. -/
theorem phi_edge_alias_rewrite_preserves_check {Γ : RepEnv} {tgtParams seen : List VReg}
    {dst src src' : VReg}
    (hSameRep : envLookup Γ src' = envLookup Γ src) :
    checkPhiEdge Γ tgtParams seen { dst := dst, src := src' } =
    checkPhiEdge Γ tgtParams seen { dst := dst, src := src } := by
  simp [checkPhiEdge, hSameRep]

/-- Replacing every PHI source `e.src` via a representation-preserving
    substitution `σ : VReg → VReg` preserves `checkPhiEdgeList` verbatim! -/
theorem phi_edge_list_subst_preserves_check {Γ : RepEnv} {tgtParams : List VReg}
    (σ : VReg → VReg)
    (hSubst : ∀ v, envLookup Γ (σ v) = envLookup Γ v) :
    ∀ (seen : List VReg) (edges : List PhiEdge),
      checkPhiEdgesAux Γ tgtParams seen (edges.map fun e => { dst := e.dst, src := σ e.src }) =
      checkPhiEdgesAux Γ tgtParams seen edges
  | _, [] => rfl
  | seen, e :: rest => by
      simp only [List.map_cons, checkPhiEdgesAux]
      rw [phi_edge_alias_rewrite_preserves_check (hSubst e.src)]
      cases checkPhiEdge Γ tgtParams seen e with
      | ok    => exact phi_edge_list_subst_preserves_check σ hSubst (e.dst :: seen) rest
      | err _ => rfl

theorem checkPhiEdgeList_subst_invariant {Γ : RepEnv} {tgtParams : List VReg}
    {edges : List PhiEdge} (σ : VReg → VReg)
    (hSubst : ∀ v, envLookup Γ (σ v) = envLookup Γ v) :
    checkPhiEdgeList Γ tgtParams (edges.map fun e => { dst := e.dst, src := σ e.src }) =
    checkPhiEdgeList Γ tgtParams edges := by
  unfold checkPhiEdgeList
  simp only [List.length_map]
  split
  · rfl
  · exact phi_edge_list_subst_preserves_check σ hSubst [] edges

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexamples
            (17 Theorems Proving Strict Necessity of Every Validator Check)
    ============================================================================ -/

/-- Simple concrete dominance oracle for diamond CFG `{0 -> {1, 2} -> 3}`:
    block `0` dominates all blocks, every block dominates itself, and siblings
    `1` and `2` do NOT dominate each other or `3`. -/
def diamondDom : DomOracle
  | 0, _ => true
  | a, b => a == b

/-- Negative Control 1: Width mismatch (`2`-word `Tagged` → `1`-word `ScalarI64`)
    is rejected fail-closed with `VerifyErr.phiArityMismatch`. -/
theorem neg_ctrl_1_tagged_to_scalar_width_mismatch :
    phiRepCheck .scalarI64 (.tagged .singleNonAtom (.rcPtr .rcStr)) =
      .err .phiArityMismatch := by
  decide

/-- Negative Control 2: Width mismatch (`1`-word `RcPtr` → `2`-word `Tagged`)
    is rejected fail-closed with `VerifyErr.phiArityMismatch`. -/
theorem neg_ctrl_2_rcPtr_to_tagged_width_mismatch :
    phiRepCheck (.tagged .singleNonAtom .scalarI64) (.rcPtr .rcArr) =
      .err .phiArityMismatch := by
  decide

/-- Negative Control 3: Width mismatch (`0`-word `VoidRep` → `1`-word `BigInt`)
    is rejected fail-closed with `VerifyErr.phiArityMismatch`. -/
theorem neg_ctrl_3_void_to_bigInt_width_mismatch :
    phiRepCheck .bigInt .voidRep = .err .phiArityMismatch := by
  decide

/-- Negative Control 4: Same-width (`1`-word) family mismatch
    (`ScalarI64` → `RcPtr .rcBox`) is rejected with `VerifyErr.phiRepMismatch`. -/
theorem neg_ctrl_4_scalar_to_rcPtr_family_mismatch :
    phiRepCheck (.rcPtr .rcBox) .scalarI64 = .err .phiRepMismatch := by
  decide

/-- Negative Control 5: Same-width (`1`-word) family mismatch
    (`ScalarI64` → `BigInt`) is rejected with `VerifyErr.phiRepMismatch`. -/
theorem neg_ctrl_5_scalar_to_bigInt_family_mismatch :
    phiRepCheck .bigInt .scalarI64 = .err .phiRepMismatch := by
  decide

/-- Negative Control 6: Same-width (`1`-word) family mismatch
    (`ScalarI64` → `StructBox 7`) is rejected with `VerifyErr.phiRepMismatch`. -/
theorem neg_ctrl_6_scalar_to_structBox_family_mismatch :
    phiRepCheck (.structBox 7) .scalarI64 = .err .phiRepMismatch := by
  decide

/-- Negative Control 7: Same-width GPR vs XMM scalar class mismatch
    (`ScalarI64` → `ScalarF64`) is rejected with `VerifyErr.phiRepMismatch`. -/
theorem neg_ctrl_7_scalarI64_to_scalarF64_class_mismatch :
    phiRepCheck .scalarF64 .scalarI64 = .err .phiRepMismatch := by
  decide

/-- Negative Control 8: Same-family `RcKind` mismatch
    (`RcPtr .rcArr` → `RcPtr .rcStr`) is rejected with `VerifyErr.phiRepMismatch`. -/
theorem neg_ctrl_8_rcPtr_kind_mismatch :
    phiRepCheck (.rcPtr .rcStr) (.rcPtr .rcArr) = .err .phiRepMismatch := by
  decide

/-- Negative Control 9: Same-family `StructBox` nominal layout mismatch
    (`StructBox 1` → `StructBox 2`) is rejected with `VerifyErr.phiRepMismatch`. -/
theorem neg_ctrl_9_structBox_layout_mismatch :
    phiRepCheck (.structBox 2) (.structBox 1) = .err .phiRepMismatch := by
  decide

/-- Negative Control 10: `TagDomain` mismatch (`singleNonAtom` vs
    `multiNonAtom 42` with identical inner `IrRep`) is rejected with
    `VerifyErr.phiRepMismatch`. -/
theorem neg_ctrl_10_tagged_domain_mismatch :
    phiRepCheck (.tagged .singleNonAtom .scalarI64)
                (.tagged (.multiNonAtom 42) .scalarI64) =
      .err .phiRepMismatch := by
  decide

/-- Negative Control 11: `Tagged` inner payload mismatch (`RcPtr .rcStr` vs
    `BigInt` under identical `singleNonAtom` domain) is rejected with
    `VerifyErr.phiRepMismatch`. -/
theorem neg_ctrl_11_tagged_inner_payload_mismatch :
    phiRepCheck (.tagged .singleNonAtom (.rcPtr .rcStr))
                (.tagged .singleNonAtom .bigInt) =
      .err .phiRepMismatch := by
  decide

/-- Negative Control 12: PHI edge-count arity mismatch (target expects 2 PHI
    params `[10, 11]`, incoming `jmp` passes only 1 edge) is rejected with
    `VerifyErr.phiArityMismatch`. -/
theorem neg_ctrl_12_phi_edge_count_arity_mismatch :
    let Γ : RepEnv := [(1, .scalarI64), (10, .scalarI64), (11, .bigInt)]
    checkPhiEdgeList Γ [10, 11] [{ dst := 10, src := 1 }] =
      .err .phiArityMismatch := by
  decide

/-- Negative Control 13: Duplicate PHI destination in a `jmp` slice
    (matching arity 2, but both edges write `dst := 10`) is rejected with
    `VerifyErr.phiDuplicateDst`. -/
theorem neg_ctrl_13_phi_duplicate_dst_rejected :
    let Γ : RepEnv := [(1, .scalarI64), (2, .scalarI64), (10, .scalarI64), (11, .scalarI64)]
    checkPhiEdgeList Γ [10, 11] [{ dst := 10, src := 1 }, { dst := 10, src := 2 }] =
      .err .phiDuplicateDst := by
  decide

/-- Negative Control 14: `brIf` targeting a block with non-empty `phiParams`
    is rejected fail-closed with `VerifyErr.phiArityMismatch`. -/
theorem neg_ctrl_14_brIf_targeting_phi_block_rejected :
    let fn : IrFunc := {
      entryBlock := 0
      entryParams := [0]
      cryptosafe := false
      blocks := [
        { id := 0, phiParams := [], insts := [], term := .brIf 0 1 2 },
        { id := 1, phiParams := [10], insts := [], term := .ret 10 },
        { id := 2, phiParams := [], insts := [], term := .ret 0 }
      ]
    }
    let Γ : RepEnv := [(0, .scalarI64), (10, .scalarI64)]
    validateFunc fn Γ diamondDom [] = .err .phiArityMismatch := by
  decide

/-- Negative Control 15: Scalar pointer dereference (`loadI64` on a `scalarI64`
    vreg) is rejected fail-closed with `VerifyErr.scalarPassedAsRc`. -/
theorem neg_ctrl_15_scalar_deref_rejected :
    let Γ : RepEnv := [(0, .scalarI64), (1, .scalarI64)]
    checkTypedInst Γ (.loadI64 1 0 0) = .err .scalarPassedAsRc := by
  decide

/-- Negative Control 16: Non-dominating sibling tag-guard (`guard` in block `1`,
    `unwrap` in sibling block `2` of diamond CFG) is rejected fail-closed with
    `VerifyErr.uncheckedUnionUnwrap`. -/
theorem neg_ctrl_16_sibling_tag_guard_rejected :
    let Γ : RepEnv := [(5, .tagged .singleNonAtom (.rcPtr .rcStr))]
    let guards : List TagGuard := [
      { kind := .guard,  block := 1, instIdx := 0, vreg := 5, expectedTag := 0 },
      { kind := .unwrap, block := 2, instIdx := 0, vreg := 5, expectedTag := 0 }
    ]
    checkTagGuards Γ diamondDom guards = .err .uncheckedUnionUnwrap := by
  decide

/-- Negative Control 17: `PairRcPolicy` mismatch (`pairBothRc` given a scalar
    word `w0 = scalarI64` and an RC word `w1 = rcPtr .rcStr`) is rejected with
    `VerifyErr.pairRcPolicyMismatch`. -/
theorem neg_ctrl_17_pair_rc_policy_mismatch_rejected :
    let Γ : RepEnv := [(0, .scalarI64), (1, .rcPtr .rcStr), (2, .rcPtr .rcBox)]
    checkTypedInst Γ (.boxPairRc 2 .pairBothRc 0 1) = .err .pairRcPolicyMismatch := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`decide`) &
            Zero-Trust Axiom Verification Audit (`#guard_msgs`)
    ============================================================================ -/

/-- Witness 1: Valid multi-family diamond CFG simultaneously merging all five
    Low-ZIR representation families `{Scalar, RcPtr, BigInt, Tagged, StructBox}`
    across 5 PHI parameters `[20, 21, 22, 23, 24]` on both predecessor edges. -/
def witnessFiveFamilyDiamondFn : IrFunc := {
  entryBlock := 0
  entryParams := [0]
  cryptosafe := false
  blocks := [
    -- Block 0: branch on scalar condition v0
    { id := 0
      phiParams := []
      insts := []
      term := .brIf 0 1 2 },
    -- Block 1 (true arm): allocate all 5 families and jump to merge block 3
    { id := 1
      phiParams := []
      insts := [
        .constI64 1 100,
        .allocRc 2 .rcArr 4,
        .allocBigInt 3 2,
        .allocStructBox 4 9 [10, 20],
        .makeTagged 5 .singleNonAtom (.rcPtr .rcArr) 0 2
      ]
      term := .jmp 3 [
        { dst := 20, src := 1 },
        { dst := 21, src := 2 },
        { dst := 22, src := 3 },
        { dst := 23, src := 4 },
        { dst := 24, src := 5 }
      ] },
    -- Block 2 (false arm): allocate all 5 families with identical reps and jump to merge block 3
    { id := 2
      phiParams := []
      insts := [
        .constI64 11 200,
        .allocRc 12 .rcArr 8,
        .allocBigInt 13 3,
        .allocStructBox 14 9 [30, 40],
        .makeBareAtom 15 .singleNonAtom (.rcPtr .rcArr) 77
      ]
      term := .jmp 3 [
        { dst := 20, src := 11 },
        { dst := 21, src := 12 },
        { dst := 22, src := 13 },
        { dst := 23, src := 14 },
        { dst := 24, src := 15 }
      ] },
    -- Block 3 (merge): load field 1 from StructBox PHI v23 and add Scalar PHI v20
    { id := 3
      phiParams := [20, 21, 22, 23, 24]
      insts := [
        .loadI64 25 23 1,
        .addI64 26 20 25
      ]
      term := .ret 26 }
  ]
}

def witnessFiveFamilyRepEnv : RepEnv := [
  (0, .scalarI64),
  (1, .scalarI64), (2, .rcPtr .rcArr), (3, .bigInt), (4, .structBox 9),
  (5, .tagged .singleNonAtom (.rcPtr .rcArr)),
  (11, .scalarI64), (12, .rcPtr .rcArr), (13, .bigInt), (14, .structBox 9),
  (15, .tagged .singleNonAtom (.rcPtr .rcArr)),
  (20, .scalarI64), (21, .rcPtr .rcArr), (22, .bigInt), (23, .structBox 9),
  (24, .tagged .singleNonAtom (.rcPtr .rcArr)),
  (25, .scalarI64), (26, .scalarI64)
]

/-- Kernel-checked (`decide`): the 5-family diamond CFG passes full validation! -/
theorem witness_1_five_family_diamond_validates :
    validateFunc witnessFiveFamilyDiamondFn witnessFiveFamilyRepEnv diamondDom [] = .ok := by
  decide

/-- Decidable helper testing whether `evalCfg` returned a specific `RtVal`. -/
def evalReturnedEq (res : EvalRes) (expected : RtVal) : Bool :=
  match res with
  | .returned v _ => decide (v = expected)
  | _             => false

/-- Kernel-checked (`decide`): executing the true arm (`v0 = 1`) returns `100 + 20 = 120`,
    and executing the false arm (`v0 = 0`) returns `200 + 40 = 240`! -/
theorem witness_2_five_family_diamond_executes_both_arms :
    evalReturnedEq
      (evalCfg witnessFiveFamilyDiamondFn 8
        { curBlock := 0, env := [(0, .vI64 1)], heap := ExecHeap.empty })
      (.vI64 120) = true ∧
    evalReturnedEq
      (evalCfg witnessFiveFamilyDiamondFn 8
        { curBlock := 0, env := [(0, .vI64 0)], heap := ExecHeap.empty })
      (.vI64 240) = true := by
  decide

/-- Witness 3: Valid loop CFG performing a parallel PHI swap `(p0, p1) ← (p1, p0)`
    while decrementing counter `cnt` from `3` to `0` (odd count swaps initial
    values `10` and `99` cleanly without lost-copy corruption). -/
def witnessSwapLoopFn : IrFunc := {
  entryBlock := 0
  entryParams := []
  cryptosafe := false
  blocks := [
    -- Block 0: initialize cnt=3, a=10, b=99 and jump to loop header 1
    { id := 0
      phiParams := []
      insts := [
        .constI64 0 3,
        .constI64 1 10,
        .constI64 2 99,
        .constI64 3 1
      ]
      term := .jmp 1 [
        { dst := 10, src := 0 },
        { dst := 11, src := 1 },
        { dst := 12, src := 2 }
      ] },
    -- Block 1: loop header with 3 PHIs (cnt=10, a=11, b=12)
    { id := 1
      phiParams := [10, 11, 12]
      insts := []
      term := .brIf 10 2 3 },
    -- Block 2: loop body decrements cnt and swaps (11, 12) in parallel!
    { id := 2
      phiParams := []
      insts := [
        .subI64 13 10 3
      ]
      term := .jmp 1 [
        { dst := 10, src := 13 },
        { dst := 11, src := 12 },
        { dst := 12, src := 11 }
      ] },
    -- Block 3: exit returns final value of `a` (v11)
    { id := 3
      phiParams := []
      insts := []
      term := .ret 11 }
  ]
}

def witnessSwapLoopRepEnv : RepEnv := [
  (0, .scalarI64), (1, .scalarI64), (2, .scalarI64), (3, .scalarI64),
  (10, .scalarI64), (11, .scalarI64), (12, .scalarI64), (13, .scalarI64)
]

def loopDom : DomOracle
  | 0, _ => true
  | 1, b => b == 1 || b == 2 || b == 3
  | a, b => a == b

/-- Kernel-checked (`decide`): the parallel-swap loop validates and after 3
    iterations returns `99` (proving simultaneous PHI transfer with zero lost
    copies)! -/
theorem witness_3_parallel_phi_swap_loop_validates_and_runs :
    validateFunc witnessSwapLoopFn witnessSwapLoopRepEnv loopDom [] = .ok ∧
    evalReturnedEq
      (evalCfg witnessSwapLoopFn 20
        { curBlock := 0, env := [], heap := ExecHeap.empty })
      (.vI64 99) = true := by
  decide

/-- Witness 4: Valid tagged-union CFG with a dominating `#guard` in block `0`
    and `#unwrap` in block `1`, validating both `validateFunc` and dynamic
    unwrap execution returning the inner `StructBox` field value `42`. -/
def witnessGuardedUnwrapFn : IrFunc := {
  entryBlock := 0
  entryParams := []
  cryptosafe := false
  blocks := [
    { id := 0
      phiParams := []
      insts := [
        .allocStructBox 1 5 [42],
        .makeTagged 2 .singleNonAtom (.structBox 5) 0 1
      ]
      term := .jmp 1 [{ dst := 3, src := 2 }] },
    { id := 1
      phiParams := [3]
      insts := [
        .unwrapTagged 4 3 0,
        .loadI64 5 4 0
      ]
      term := .ret 5 }
  ]
}

def witnessGuardedUnwrapRepEnv : RepEnv := [
  (1, .structBox 5),
  (2, .tagged .singleNonAtom (.structBox 5)),
  (3, .tagged .singleNonAtom (.structBox 5)),
  (4, .structBox 5),
  (5, .scalarI64)
]

def witnessGuardedUnwrapGuards : List TagGuard := [
  { kind := .guard,  block := 0, instIdx := 1, vreg := 3, expectedTag := 0 },
  { kind := .unwrap, block := 1, instIdx := 0, vreg := 3, expectedTag := 0 }
]

theorem witness_4_guarded_union_unwrap_validates_and_runs :
    validateFunc witnessGuardedUnwrapFn witnessGuardedUnwrapRepEnv diamondDom
      witnessGuardedUnwrapGuards = .ok ∧
    evalReturnedEq
      (evalCfg witnessGuardedUnwrapFn 6
        { curBlock := 0, env := [], heap := ExecHeap.empty })
      (.vI64 42) = true := by
  decide

/-- Witness 5: Exhaustive executable check of all 7 `PairRcPolicy` modes across
    `Scalar`, `RcPtr`, `BigInt`, `Tagged (.singleNonAtom / .multiNonAtom)`, and
    `StructBox`. -/
theorem witness_5_all_seven_pair_rc_policies_verified :
    pairPolicyMatchesReps .pairNone .scalarI64 .scalarF64 = true ∧
    pairPolicyMatchesReps .pairW0Rc .bigInt .scalarI64 = true ∧
    pairPolicyMatchesReps .pairW1Rc .scalarI64 (.structBox 4) = true ∧
    pairPolicyMatchesReps .pairBothRc (.rcPtr .rcArr) .bigInt = true ∧
    pairPolicyMatchesReps .pairTagZero .scalarI64 (.tagged .singleNonAtom (.rcPtr .rcStr)) = true ∧
    pairPolicyMatchesReps .pairTagNz .scalarI64 (.tagged .singleNonAtom .bigInt) = true ∧
    pairPolicyMatchesReps (.pairTagEq 1337) .scalarI64 (.tagged (.multiNonAtom 99) (.structBox 2)) = true := by
  decide

end ZedVerify.TypedIrRepPhiSafetySound

/-! ============================================================================
    Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.irRepEqFuel_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.irRepEqFuel_sound

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.irRepEqFuel_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.irRepEqFuel_complete

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.hasRep_wordCount_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.hasRep_wordCount_eq

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.phiRepCheck_rejects_width_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.phiRepCheck_rejects_width_mismatch

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.phiRepCheck_rejects_rep_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.phiRepCheck_rejects_rep_mismatch

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.phiRepCheck_ok_implies_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.phiRepCheck_ok_implies_eq

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.checkPhiEdgeList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.checkPhiEdgeList_sound

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.checkPhiEdgeList_rejects_mismatched_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.checkPhiEdgeList_rejects_mismatched_edge

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.applyPhiEdges_preserves_envWellTyped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.applyPhiEdges_preserves_envWellTyped

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.parallel_phi_swap_cycle_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.parallel_phi_swap_cycle_sound

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.checkTagGuards_ok_implies_dominated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.checkTagGuards_ok_implies_dominated

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.stepInst_preserves_envWellTyped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.stepInst_preserves_envWellTyped

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.evalCfg_preserves_type_safety' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.evalCfg_preserves_type_safety

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.checkPhiEdgeList_subst_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.checkPhiEdgeList_subst_invariant

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.neg_ctrl_1_tagged_to_scalar_width_mismatch' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.neg_ctrl_1_tagged_to_scalar_width_mismatch

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.neg_ctrl_16_sibling_tag_guard_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.neg_ctrl_16_sibling_tag_guard_rejected

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.witness_1_five_family_diamond_validates' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.witness_1_five_family_diamond_validates

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.witness_2_five_family_diamond_executes_both_arms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.witness_2_five_family_diamond_executes_both_arms

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.witness_3_parallel_phi_swap_loop_validates_and_runs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.witness_3_parallel_phi_swap_loop_validates_and_runs

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.witness_4_guarded_union_unwrap_validates_and_runs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.witness_4_guarded_union_unwrap_validates_and_runs

/-- info: 'ZedVerify.TypedIrRepPhiSafetySound.witness_5_all_seven_pair_rc_policies_verified' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.TypedIrRepPhiSafetySound.witness_5_all_seven_pair_rc_policies_verified
