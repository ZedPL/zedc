/-
  Wave 85 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/ConstantTimeCryptoEqBranchlessSound.lean

  `@cryptosafe` Constant-Time Struct & Array Equality Non-Interference
  (Zero Secret-Dependent Branches or Memory Accesses, CLAUDE_AUDIT S80):

    Part 1 — Security Lattice, Structured Aggregate Shapes & Per-Field Taint Closure (S80)
      - Two-point security lattice (`SecLevel`: `pub ⊑ sec`) with join-semilattice laws.
      - Recursive aggregate taint shapes (`TaintShape`) for fixed-width scalars, named structs
        (arbitrarily nested), and fixed-length arrays (with explicit length sensitivity `lenSec`).
      - Recursive S80 taint closure (`anySecret`) mirroring `static_taint_s80.zed`
        (`struct_all_taint` / `facet_all_taint_tbl`) and public-layout predicate (`HasPublicLayout`).
      - Concrete values (`Val`), structural equality specification (`valEq`), well-typedness
        (`ValMatchesShape`), and per-slot low-equivalence (`LowEq`) with reflexivity, symmetry,
        and exact equality when `anySecret sh = .pub`.

    Part 2 — Branchless 64-Bit Constant-Time Primitives & Accumulator Algebra
      - Exact `UInt64` bit-twiddling primitives:
          `ctNonZeroBit x := (x ||| (0 - x)) >>> 63`
          `ctZeroBit    x := ctNonZeroBit x ^^^ 1`
      - Machine-checked bit-exact correctness proofs (`ctNonZeroBit_spec`, `ctZeroBit_spec`,
        `ctEqBit_spec`, `ctNeqBit_spec`) with zero `native_decide` or axioms.
      - XOR-OR accumulator soundness over arbitrary word lists:
          `accOrXor init pairs = 0 ↔ init = 0 ∧ ∀ p ∈ pairs, p.1 = p.2`.

    Part 3 — Flat Memory Layout, Constant-Time IR & Leakage Trace Semantics
      - Deterministic public-offset memory layout (`slotCount`, `flattenVal`, `MemStoresVal`).
      - Leakage-instrumented IR (`CTInst`) with explicit `ObsEvent` trace (`branch`, `memLoad`,
        `memStore`) and projections `branchTrace` and `memAddrTrace`.
      - Straight-line operational semantics (`evalInst`, `evalProg`).

    Part 4 — Branchless Constant-Time Struct/Array Equality Compiler (`compileCtEq`)
      - Emits a fixed-length, branch-free XOR-OR accumulation over every flattened leaf offset
        followed by `ctIsZero` (for `==`) or `ctIsNonZero` (for `!=`).
      - Functional correctness (`eval_compileCtEq`).
      - Zero-branch guarantee (`compileCtEq_zero_branches`).
      - Exact trace & memory-address non-interference (`compileCtEq_trace_noninterference`) and
        constant memory-access count (`2 * slotCount sh`).

    Part 5 — `@cryptosafe` IR Static Validator & S80 Result Taint Soundness
      - Static IR validator (`checkCTInst`, `checkCTProg`) rejecting secret-dependent branches
        and secret-dependent memory load/store addresses while propagating operand taint.
      - General IR non-interference theorem (`checkCTProg_noninterference`).
      - Proof that `compileCtEq` always passes `checkCTProg` and assigns exact S80 result taint
        `anySecret sh` to the destination register (blocking downstream secret branches/memory
        accesses while preserving `.pub` precision for all-public aggregates).

    Part 6 — Master Soundness Theorem & 5 Negative-Control Refutation Theorems
      - `cryptosafe_ct_eq_master_soundness` unifying functional correctness, zero branches,
        bit-identical observable/memory-address traces, constant access count, validator
        acceptance, and S80 result taint soundness.
      - Five concrete negative-control counterexample theorems:
          1. Short-circuiting struct equality leaks via `branchTrace` & `memAddrTrace`.
          2. Early-exit array equality leaks first mismatching index via `branchTrace` & `memAddrTrace`.
          3. Secret-length array comparison leaks length via `memAddrTrace` despite branchless body.
          4. Pre-S80 dropped nested-field taint allows downstream secret `brIf` leak (rejected by S80).
          5. Secret-dependent LUT/memory load from XOR difference leaks via `memAddrTrace` (rejected).

  Verify: lean --trust=0 -DwarningAsError=true verify/lean/ConstantTimeCryptoEqBranchlessSound.lean
-/

namespace ZedVerify.ConstantTimeCryptoEqBranchlessSound

/-! ============================================================================
    Part 1: Security Lattice, Structured Aggregate Shapes & Per-Slot LowEq
    ============================================================================ -/

/-- Two-point information-flow security lattice: `pub ⊑ sec` (`#public ⊑ #secret`). -/
inductive SecLevel where
  | pub
  | sec
  deriving DecidableEq, Repr

namespace SecLevel

def le : SecLevel → SecLevel → Prop
  | .pub, _    => True
  | .sec, .sec => True
  | .sec, .pub => False

instance : LE SecLevel := ⟨SecLevel.le⟩

def join : SecLevel → SecLevel → SecLevel
  | .pub, l => l
  | .sec, _ => .sec

theorem le_refl (l : SecLevel) : l ≤ l := by
  cases l <;> trivial

theorem le_trans {a b c : SecLevel} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all [LE.le, SecLevel.le]

theorem le_antisymm {a b : SecLevel} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  cases a <;> cases b <;> simp_all [LE.le, SecLevel.le]

theorem join_comm (a b : SecLevel) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem join_assoc (a b c : SecLevel) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem join_idem (a : SecLevel) : a.join a = a := by
  cases a <;> rfl

theorem join_pub_left (a : SecLevel) : SecLevel.pub.join a = a := rfl

theorem join_pub_right (a : SecLevel) : a.join .pub = a := by
  cases a <;> rfl

theorem join_sec_left (a : SecLevel) : SecLevel.sec.join a = .sec := rfl

theorem join_sec_right (a : SecLevel) : a.join .sec = .sec := by
  cases a <;> rfl

theorem le_join_left (a b : SecLevel) : a ≤ a.join b := by
  cases a <;> cases b <;> trivial

theorem le_join_right (a b : SecLevel) : b ≤ a.join b := by
  cases a <;> cases b <;> trivial

theorem join_lub {a b c : SecLevel} (ha : a ≤ c) (hb : b ≤ c) : a.join b ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all [LE.le, SecLevel.le, join]

theorem join_eq_pub_iff {a b : SecLevel} : a.join b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [join]

end SecLevel

/-- Recursive per-field / per-slot taint shape for `@cryptosafe` aggregate types.
    Mirrors CLAUDE_AUDIT S80 per-field secret taint tracking across scalars,
    named structs (arbitrarily nested), and fixed-length arrays. -/
inductive TaintShape where
  | scalar (l : SecLevel)
  | structShape (fields : List (String × TaintShape))
  | arrayShape (len : Nat) (lenSec : SecLevel) (elem : TaintShape)
  deriving Repr

/- S80 recursive taint closure: `.sec` iff any nested field, element, or length is `#secret`. -/
mutual
  def anySecret : TaintShape → SecLevel
    | .scalar l              => l
    | .structShape fs        => anySecretFields fs
    | .arrayShape 0 lenSec _ => lenSec
    | .arrayShape (_ + 1) lenSec e => lenSec.join (anySecret e)

  def anySecretFields : List (String × TaintShape) → SecLevel
    | []             => .pub
    | (_, sh) :: tl  => (anySecret sh).join (anySecretFields tl)
end

/- Public-layout invariant required for constant-time aggregate equality:
   every array length in the shape is statically public (`lenSec = .pub`). -/
mutual
  def HasPublicLayout : TaintShape → Prop
    | .scalar _               => True
    | .structShape fs         => HasPublicLayoutFields fs
    | .arrayShape _ lenSec e  => lenSec = .pub ∧ HasPublicLayout e

  def HasPublicLayoutFields : List (String × TaintShape) → Prop
    | []            => True
    | (_, sh) :: tl => HasPublicLayout sh ∧ HasPublicLayoutFields tl
end

/-- Concrete runtime values for scalars, structs, and arrays. -/
inductive Val where
  | word (w : UInt64)
  | structVal (fields : List (String × Val))
  | arrayVal (elems : List Val)
  deriving Repr

/- Mathematical structural equality on `Val`. -/
mutual
  def valEq : Val → Val → Bool
    | .word w1, .word w2           => w1 == w2
    | .structVal f1, .structVal f2 => valFieldsEq f1 f2
    | .arrayVal e1, .arrayVal e2   => valListEq e1 e2
    | _, _                         => false

  def valFieldsEq : List (String × Val) → List (String × Val) → Bool
    | [], []                       => true
    | (k1, v1) :: t1, (k2, v2) :: t2 => (k1 == k2) && valEq v1 v2 && valFieldsEq t1 t2
    | _, _                         => false

  def valListEq : List Val → List Val → Bool
    | [], []           => true
    | v1 :: t1, v2 :: t2 => valEq v1 v2 && valListEq t1 t2
    | _, _             => false
end

mutual
  theorem valEq_iff_eq : ∀ (v1 v2 : Val), valEq v1 v2 = true ↔ v1 = v2
    | .word w1, .word w2 => by simp [valEq]
    | .word _, .structVal _ => by simp [valEq]
    | .word _, .arrayVal _ => by simp [valEq]
    | .structVal _, .word _ => by simp [valEq]
    | .structVal f1, .structVal f2 => by
        simp only [valEq, Val.structVal.injEq]
        exact valFieldsEq_iff_eq f1 f2
    | .structVal _, .arrayVal _ => by simp [valEq]
    | .arrayVal _, .word _ => by simp [valEq]
    | .arrayVal _, .structVal _ => by simp [valEq]
    | .arrayVal e1, .arrayVal e2 => by
        simp only [valEq, Val.arrayVal.injEq]
        exact valListEq_iff_eq e1 e2

  theorem valFieldsEq_iff_eq :
      ∀ (f1 f2 : List (String × Val)), valFieldsEq f1 f2 = true ↔ f1 = f2
    | [], [] => by simp [valFieldsEq]
    | [], _ :: _ => by simp [valFieldsEq]
    | _ :: _, [] => by simp [valFieldsEq]
    | (k1, v1) :: t1, (k2, v2) :: t2 => by
        simp only [valFieldsEq, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, Prod.mk.injEq]
        rw [valEq_iff_eq v1 v2, valFieldsEq_iff_eq t1 t2]

  theorem valListEq_iff_eq :
      ∀ (e1 e2 : List Val), valListEq e1 e2 = true ↔ e1 = e2
    | [], [] => by simp [valListEq]
    | [], _ :: _ => by simp [valListEq]
    | _ :: _, [] => by simp [valListEq]
    | v1 :: t1, v2 :: t2 => by
        simp only [valListEq, Bool.and_eq_true, List.cons.injEq]
        rw [valEq_iff_eq v1 v2, valListEq_iff_eq t1 t2]
end

/- Well-typedness of a concrete `Val` against a `TaintShape`. -/
mutual
  def ValMatchesShape : Val → TaintShape → Prop
    | .word _, .scalar _ => True
    | .structVal vf, .structShape sf => FieldsMatchShape vf sf
    | .arrayVal es, .arrayShape n _ eSh => es.length = n ∧ ListMatchesShape es eSh
    | _, _ => False

  def FieldsMatchShape : List (String × Val) → List (String × TaintShape) → Prop
    | [], [] => True
    | (k1, v) :: vt, (k2, sh) :: st => k1 = k2 ∧ ValMatchesShape v sh ∧ FieldsMatchShape vt st
    | _, _ => False

  def ListMatchesShape : List Val → TaintShape → Prop
    | [], _ => True
    | v :: vt, eSh => ValMatchesShape v eSh ∧ ListMatchesShape vt eSh
end

/- Per-slot low-equivalence on concrete values:
   - Public scalars must be equal; secret scalars may differ arbitrarily.
   - Structs must match field names and be pairwise `LowEq`.
   - Arrays with `lenSec = .pub` must have equal length `n` and pairwise `LowEq` elements;
     arrays with `lenSec = .sec` may even have differing lengths (which breaks constant-time!). -/
mutual
  def LowEq : TaintShape → Val → Val → Prop
    | .scalar .pub, .word w1, .word w2 => w1 = w2
    | .scalar .sec, .word _, .word _ => True
    | .structShape sf, .structVal f1, .structVal f2 => LowEqFields sf f1 f2
    | .arrayShape n .pub eSh, .arrayVal e1, .arrayVal e2 =>
        e1.length = n ∧ e2.length = n ∧ LowEqList eSh e1 e2
    | .arrayShape _ .sec eSh, .arrayVal e1, .arrayVal e2 =>
        ListMatchesShape e1 eSh ∧ ListMatchesShape e2 eSh
    | _, _, _ => False

  def LowEqFields : List (String × TaintShape) → List (String × Val) → List (String × Val) → Prop
    | [], [], [] => True
    | (ks, sh) :: st, (k1, v1) :: t1, (k2, v2) :: t2 =>
        k1 = ks ∧ k2 = ks ∧ LowEq sh v1 v2 ∧ LowEqFields st t1 t2
    | _, _, _ => False

  def LowEqList : TaintShape → List Val → List Val → Prop
    | _, [], [] => True
    | eSh, v1 :: t1, v2 :: t2 => LowEq eSh v1 v2 ∧ LowEqList eSh t1 t2
    | _, _, _ => False
end

mutual
  theorem lowEq_refl : ∀ (sh : TaintShape) (v : Val), ValMatchesShape v sh → LowEq sh v v
    | .scalar .pub, .word _, _ => rfl
    | .scalar .sec, .word _, _ => trivial
    | .scalar _, .structVal _, h => False.elim h
    | .scalar _, .arrayVal _, h => False.elim h
    | .structShape _, .word _, h => False.elim h
    | .structShape sf, .structVal vf, h => lowEqFields_refl sf vf h
    | .structShape _, .arrayVal _, h => False.elim h
    | .arrayShape _ _ _, .word _, h => False.elim h
    | .arrayShape _ _ _, .structVal _, h => False.elim h
    | .arrayShape _ .pub eSh, .arrayVal es, ⟨hlen, hlist⟩ =>
        ⟨hlen, hlen, lowEqList_refl eSh es hlist⟩
    | .arrayShape _ .sec _, .arrayVal _, ⟨_, hlist⟩ =>
        ⟨hlist, hlist⟩

  theorem lowEqFields_refl :
      ∀ (sf : List (String × TaintShape)) (vf : List (String × Val)),
        FieldsMatchShape vf sf → LowEqFields sf vf vf
    | [], [], _ => trivial
    | [], _ :: _, h => False.elim h
    | _ :: _, [], h => False.elim h
    | (_, sh) :: st, (_, v) :: vt, ⟨hk, hv, ht⟩ =>
        ⟨hk, hk, lowEq_refl sh v hv, lowEqFields_refl st vt ht⟩

  theorem lowEqList_refl :
      ∀ (eSh : TaintShape) (es : List Val), ListMatchesShape es eSh → LowEqList eSh es es
    | _, [], _ => trivial
    | eSh, v :: vt, ⟨hv, ht⟩ => ⟨lowEq_refl eSh v hv, lowEqList_refl eSh vt ht⟩
end

mutual
  theorem lowEq_symm : ∀ (sh : TaintShape) (v1 v2 : Val), LowEq sh v1 v2 → LowEq sh v2 v1
    | .scalar .pub, .word _, .word _, h => h.symm
    | .scalar .sec, .word _, .word _, _ => trivial
    | .scalar .pub, .word _, .structVal _, h => False.elim h
    | .scalar .pub, .word _, .arrayVal _, h => False.elim h
    | .scalar .sec, .word _, .structVal _, h => False.elim h
    | .scalar .sec, .word _, .arrayVal _, h => False.elim h
    | .scalar .pub, .structVal _, _, h => False.elim h
    | .scalar .sec, .structVal _, _, h => False.elim h
    | .scalar .pub, .arrayVal _, _, h => False.elim h
    | .scalar .sec, .arrayVal _, _, h => False.elim h
    | .structShape sf, .structVal f1, .structVal f2, h => lowEqFields_symm sf f1 f2 h
    | .structShape _, .structVal _, .word _, h => False.elim h
    | .structShape _, .structVal _, .arrayVal _, h => False.elim h
    | .structShape _, .word _, _, h => False.elim h
    | .structShape _, .arrayVal _, _, h => False.elim h
    | .arrayShape _ .pub eSh, .arrayVal e1, .arrayVal e2, ⟨h1, h2, hl⟩ =>
        ⟨h2, h1, lowEqList_symm eSh e1 e2 hl⟩
    | .arrayShape _ .sec _, .arrayVal _, .arrayVal _, ⟨h1, h2⟩ => ⟨h2, h1⟩
    | .arrayShape _ .pub _, .arrayVal _, .word _, h => False.elim h
    | .arrayShape _ .pub _, .arrayVal _, .structVal _, h => False.elim h
    | .arrayShape _ .sec _, .arrayVal _, .word _, h => False.elim h
    | .arrayShape _ .sec _, .arrayVal _, .structVal _, h => False.elim h
    | .arrayShape _ .pub _, .word _, _, h => False.elim h
    | .arrayShape _ .sec _, .word _, _, h => False.elim h
    | .arrayShape _ .pub _, .structVal _, _, h => False.elim h
    | .arrayShape _ .sec _, .structVal _, _, h => False.elim h

  theorem lowEqFields_symm :
      ∀ (sf : List (String × TaintShape)) (f1 f2 : List (String × Val)),
        LowEqFields sf f1 f2 → LowEqFields sf f2 f1
    | [], [], [], _ => trivial
    | (_, sh) :: st, (_, v1) :: t1, (_, v2) :: t2, ⟨hk1, hk2, hv, ht⟩ =>
        ⟨hk2, hk1, lowEq_symm sh v1 v2 hv, lowEqFields_symm st t1 t2 ht⟩
    | [], [], _ :: _, h => False.elim h
    | [], _ :: _, _, h => False.elim h
    | _ :: _, [], _, h => False.elim h
    | _ :: _, _ :: _, [], h => False.elim h

  theorem lowEqList_symm :
      ∀ (eSh : TaintShape) (e1 e2 : List Val), LowEqList eSh e1 e2 → LowEqList eSh e2 e1
    | _, [], [], _ => trivial
    | eSh, v1 :: t1, v2 :: t2, ⟨hv, ht⟩ => ⟨lowEq_symm eSh v1 v2 hv, lowEqList_symm eSh t1 t2 ht⟩
    | _, [], _ :: _, h => False.elim h
    | _, _ :: _, [], h => False.elim h
end

mutual
  theorem lowEq_anySecret_pub_eq :
      ∀ (sh : TaintShape) (v1 v2 : Val), anySecret sh = .pub → LowEq sh v1 v2 → v1 = v2
    | .scalar .pub, .word w1, .word w2, _, h => by rw [h]
    | .scalar .sec, _, _, hsec, _ => by simp [anySecret] at hsec
    | .scalar .pub, .word _, .structVal _, _, h => False.elim h
    | .scalar .pub, .word _, .arrayVal _, _, h => False.elim h
    | .scalar .pub, .structVal _, _, _, h => False.elim h
    | .scalar .pub, .arrayVal _, _, _, h => False.elim h
    | .structShape sf, .structVal f1, .structVal f2, hpub, hlow => by
        congr 1
        exact lowEqFields_anySecret_pub_eq sf f1 f2 hpub hlow
    | .structShape _, .structVal _, .word _, _, h => False.elim h
    | .structShape _, .structVal _, .arrayVal _, _, h => False.elim h
    | .structShape _, .word _, _, _, h => False.elim h
    | .structShape _, .arrayVal _, _, _, h => False.elim h
    | .arrayShape 0 .pub _, .arrayVal e1, .arrayVal e2, _, ⟨h1, h2, _⟩ => by
        cases e1 <;> cases e2 <;> simp_all
    | .arrayShape (_ + 1) .pub eSh, .arrayVal e1, .arrayVal e2, hpub, ⟨_, _, hl⟩ => by
        simp [anySecret, SecLevel.join] at hpub
        congr 1
        exact lowEqList_anySecret_pub_eq eSh e1 e2 hpub hl
    | .arrayShape 0 .sec _, _, _, hsec, _ => by simp [anySecret] at hsec
    | .arrayShape (_ + 1) .sec _, _, _, hsec, _ => by simp [anySecret, SecLevel.join] at hsec
    | .arrayShape 0 .pub _, .arrayVal _, .word _, _, h => False.elim h
    | .arrayShape 0 .pub _, .arrayVal _, .structVal _, _, h => False.elim h
    | .arrayShape (_ + 1) .pub _, .arrayVal _, .word _, _, h => False.elim h
    | .arrayShape (_ + 1) .pub _, .arrayVal _, .structVal _, _, h => False.elim h
    | .arrayShape _ .pub _, .word _, _, _, h => False.elim h
    | .arrayShape _ .pub _, .structVal _, _, _, h => False.elim h

  theorem lowEqFields_anySecret_pub_eq :
      ∀ (sf : List (String × TaintShape)) (f1 f2 : List (String × Val)),
        anySecretFields sf = .pub → LowEqFields sf f1 f2 → f1 = f2
    | [], [], [], _, _ => rfl
    | (_, sh) :: st, (k1, v1) :: t1, (k2, v2) :: t2, hpub, ⟨hk1, hk2, hv, ht⟩ => by
        simp only [anySecretFields] at hpub
        have ⟨hsh, hst⟩ := SecLevel.join_eq_pub_iff.mp hpub
        have hv' := lowEq_anySecret_pub_eq sh v1 v2 hsh hv
        have ht' := lowEqFields_anySecret_pub_eq st t1 t2 hst ht
        subst hk1; subst hk2; subst hv'; subst ht'; rfl
    | [], [], _ :: _, _, h => False.elim h
    | [], _ :: _, _, _, h => False.elim h
    | _ :: _, [], _, _, h => False.elim h
    | _ :: _, _ :: _, [], _, h => False.elim h

  theorem lowEqList_anySecret_pub_eq :
      ∀ (eSh : TaintShape) (e1 e2 : List Val),
        anySecret eSh = .pub → LowEqList eSh e1 e2 → e1 = e2
    | _, [], [], _, _ => rfl
    | eSh, v1 :: t1, v2 :: t2, hpub, ⟨hv, ht⟩ => by
        rw [lowEq_anySecret_pub_eq eSh v1 v2 hpub hv,
            lowEqList_anySecret_pub_eq eSh t1 t2 hpub ht]
    | _, [], _ :: _, _, h => False.elim h
    | _, _ :: _, [], _, h => False.elim h
end

/-! ============================================================================
    Part 2: Branchless 64-Bit Constant-Time Primitives & Accumulator Algebra
    ============================================================================ -/

/-- Branchless constant-time non-zero predicate on `UInt64`:
    `((x ||| (0 - x)) >>> 63)` equals `0` iff `x = 0`, and `1` iff `x ≠ 0`. -/
def ctNonZeroBit (x : UInt64) : UInt64 :=
  (x ||| (0 - x)) >>> 63

/-- Branchless constant-time zero predicate on `UInt64`:
    `ctNonZeroBit x ^^^ 1` equals `1` iff `x = 0`, and `0` iff `x ≠ 0`. -/
def ctZeroBit (x : UInt64) : UInt64 :=
  ctNonZeroBit x ^^^ 1

/-- Helper on `BitVec 64`: for any non-zero `b : BitVec 64`, the MSB of `b ||| (0 - b)` is `true`. -/
theorem bv64_or_neg_msb_of_ne_zero (b : BitVec 64) (h : b ≠ 0) :
    (b ||| (0 - b)).msb = true := by
  have hlt : b.toNat < 2 ^ 64 := b.isLt
  have hpos : 0 < b.toNat := by
    cases Nat.eq_zero_or_pos b.toNat with
    | inl hz =>
      exfalso
      apply h
      apply BitVec.eq_of_toNat_eq
      exact hz
    | inr hp => exact hp
  by_cases hmsb : b.msb = true
  · simp [BitVec.msb_or, hmsb]
  · have hmsbF : b.msb = false := Bool.eq_false_iff.mpr hmsb
    have hle : b.toNat < 2 ^ 63 := by
      have hm := BitVec.msb_eq_decide b
      rw [hmsbF] at hm
      have : ¬ (2 ^ 63 ≤ b.toNat) := by
        intro hge
        have : decide (2 ^ 63 ≤ b.toNat) = true := decide_eq_true hge
        rw [this] at hm
        exact Bool.noConfusion hm
      omega
    have hneg_toNat : (0 - b).toNat = 2 ^ 64 - b.toNat := by
      rw [BitVec.toNat_sub]
      have hz0 : (0 : BitVec 64).toNat = 0 := rfl
      rw [hz0]
      omega
    have hneg_msb : (0 - b).msb = true := by
      rw [BitVec.msb_eq_decide]
      apply decide_eq_true
      rw [hneg_toNat]
      omega
    rw [BitVec.msb_or, hneg_msb]; exact Bool.or_true _

/-- Shifting a `BitVec 64` right by 63 yields `1` if its MSB is `true`, else `0`. -/
theorem bv64_ushiftRight_63 (v : BitVec 64) :
    v >>> 63 = if v.msb then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight]
  have hlt : v.toNat < 2 ^ 64 := v.isLt
  rw [BitVec.msb_eq_decide]
  by_cases h : 2 ^ 63 ≤ v.toNat
  · simp [h]
    omega
  · simp [h]
    omega

/-- Bit-exact specification of `ctNonZeroBit`: `0` when `x = 0`, `1` when `x ≠ 0`. -/
theorem ctNonZeroBit_spec (x : UInt64) :
    ctNonZeroBit x = if x == 0 then 0 else 1 := by
  by_cases hx : x = 0
  · subst hx
    decide
  · have hne : x.toBitVec ≠ 0 := by
      intro hbv
      apply hx
      exact UInt64.eq_of_toBitVec_eq hbv
    have hmsb : (x.toBitVec ||| (0 - x.toBitVec)).msb = true :=
      bv64_or_neg_msb_of_ne_zero x.toBitVec hne
    have hbeq : (x == 0) = false := beq_false_of_ne hx
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply UInt64.eq_of_toBitVec_eq
    change (x.toBitVec ||| (0 - x.toBitVec)) >>> 63 = 1#64
    rw [bv64_ushiftRight_63, hmsb]
    rfl

/-- Bit-exact specification of `ctZeroBit`: `1` when `x = 0`, `0` when `x ≠ 0`. -/
theorem ctZeroBit_spec (x : UInt64) :
    ctZeroBit x = if x == 0 then 1 else 0 := by
  unfold ctZeroBit
  rw [ctNonZeroBit_spec]
  by_cases hx : x = 0
  · subst hx; decide
  · have hbeq : (x == 0) = false := beq_false_of_ne hx
    rw [hbeq]
    decide

theorem uint64_xor_eq_zero_iff (a b : UInt64) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    have hbv : a.toBitVec ^^^ b.toBitVec = 0#64 := congrArg UInt64.toBitVec h
    have h1 : (a.toBitVec ^^^ b.toBitVec) ^^^ b.toBitVec = 0#64 ^^^ b.toBitVec :=
      congrArg (· ^^^ b.toBitVec) hbv
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using h1
  · intro h
    subst h
    apply UInt64.eq_of_toBitVec_eq
    exact BitVec.xor_self

theorem uint64_or_eq_zero_iff (a b : UInt64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hbv : a.toBitVec ||| b.toBitVec = 0#64 := congrArg UInt64.toBitVec h
    constructor
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have := congrArg (fun v => v.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      simpa using this.1
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have := congrArg (fun v => v.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      simpa using this.2
  · rintro ⟨ha, hb⟩
    subst ha; subst hb
    decide

/-- Branchless constant-time word equality bit: `1` iff `a = b`, else `0`. -/
theorem ctEqBit_spec (a b : UInt64) :
    ctZeroBit (a ^^^ b) = if a == b then 1 else 0 := by
  rw [ctZeroBit_spec]
  by_cases h : a = b
  · subst h
    have hxor : a ^^^ a = 0 := (uint64_xor_eq_zero_iff a a).mpr rfl
    simp [hxor]
  · have hxor : a ^^^ b ≠ 0 := mt (uint64_xor_eq_zero_iff a b).mp h
    have h1 : (a ^^^ b == 0) = false := beq_false_of_ne hxor
    have h2 : (a == b) = false := beq_false_of_ne h
    simp [h1, h2]

/-- Branchless constant-time word inequality bit: `1` iff `a ≠ b`, else `0`. -/
theorem ctNeqBit_spec (a b : UInt64) :
    ctNonZeroBit (a ^^^ b) = if a != b then 1 else 0 := by
  rw [ctNonZeroBit_spec]
  by_cases h : a = b
  · subst h
    have hxor : a ^^^ a = 0 := (uint64_xor_eq_zero_iff a a).mpr rfl
    simp [hxor]
  · have hxor : a ^^^ b ≠ 0 := mt (uint64_xor_eq_zero_iff a b).mp h
    have h1 : (a ^^^ b == 0) = false := beq_false_of_ne hxor
    have h2 : (a == b) = false := beq_false_of_ne h
    simp [h1, h2, bne]

/-- XOR-OR accumulator over two equal-length word lists. -/
def accOrXor (init : UInt64) : List UInt64 → List UInt64 → UInt64
  | a :: ta, b :: tb => accOrXor (init ||| (a ^^^ b)) ta tb
  | _, _             => init

/-- Exact algebraic soundness of branchless XOR-OR accumulation:
    the final accumulator is `0` iff `init = 0` and the two word lists are identical. -/
theorem accOrXor_eq_zero_iff :
    ∀ (init : UInt64) (xs ys : List UInt64),
      xs.length = ys.length → (accOrXor init xs ys = 0 ↔ init = 0 ∧ xs = ys)
  | init, [], [], _ => by simp [accOrXor]
  | init, a :: ta, b :: tb, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [accOrXor]
      rw [accOrXor_eq_zero_iff (init ||| (a ^^^ b)) ta tb hlen]
      rw [uint64_or_eq_zero_iff, uint64_xor_eq_zero_iff]
      constructor
      · rintro ⟨⟨hi, hab⟩, ht⟩
        exact ⟨hi, by subst hab; subst ht; rfl⟩
      · rintro ⟨hi, hcons⟩
        injection hcons with hab ht
        exact ⟨⟨hi, hab⟩, ht⟩
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

/-- Helper: list append injectivity when prefixes have equal length. -/
theorem list_append_eq_iff_of_len_eq {α : Type} :
    ∀ (l1 l2 r1 r2 : List α), l1.length = l2.length →
      (l1 ++ r1 = l2 ++ r2 ↔ l1 = l2 ∧ r1 = r2)
  | [], [], r1, r2, _ => by simp
  | a :: t1, b :: t2, r1, r2, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, List.cons.injEq]
      rw [list_append_eq_iff_of_len_eq t1 t2 r1 r2 hlen]
      constructor
      · rintro ⟨hab, ht, hr⟩; exact ⟨⟨hab, ht⟩, hr⟩
      · rintro ⟨⟨hab, ht⟩, hr⟩; exact ⟨hab, ht, hr⟩
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen

/-! ============================================================================
    Part 3: Flat Memory Layout, Constant-Time IR & Leakage Trace Semantics
    ============================================================================ -/

abbrev Addr := Nat
abbrev Reg  := Nat
abbrev Word := UInt64
abbrev PC   := Nat

/- Static number of 64-bit word slots occupied by a `TaintShape` in flat memory. -/
mutual
  def slotCount : TaintShape → Nat
    | .scalar _            => 1
    | .structShape fs      => slotCountFields fs
    | .arrayShape n _ eSh  => n * slotCount eSh

  def slotCountFields : List (String × TaintShape) → Nat
    | []            => 0
    | (_, sh) :: tl => slotCount sh + slotCountFields tl
end

/- Flat list of per-slot security labels for a `TaintShape` in layout order. -/
mutual
  def shapeSlotLabels : TaintShape → List SecLevel
    | .scalar l           => [l]
    | .structShape fs     => shapeSlotLabelsFields fs
    | .arrayShape 0 _ _   => []
    | .arrayShape (n + 1) l eSh => shapeSlotLabels eSh ++ shapeSlotLabels (.arrayShape n l eSh)

  def shapeSlotLabelsFields : List (String × TaintShape) → List SecLevel
    | []            => []
    | (_, sh) :: tl => shapeSlotLabels sh ++ shapeSlotLabelsFields tl
end

/-- Helper: folding `SecLevel.join` over a list of security labels. -/
def joinList : List SecLevel → SecLevel
  | []      => .pub
  | l :: tl => l.join (joinList tl)

theorem joinList_append (xs ys : List SecLevel) :
    joinList (xs ++ ys) = (joinList xs).join (joinList ys) := by
  induction xs with
  | nil => simp [joinList, SecLevel.join_pub_left]
  | cons x tl ih => simp [joinList, ih, SecLevel.join_assoc]

theorem joinList_repeat_shape (n : Nat) (eSh : TaintShape) :
    joinList (shapeSlotLabels (.arrayShape n .pub eSh)) =
      if n = 0 then .pub else joinList (shapeSlotLabels eSh) := by
  induction n with
  | zero => simp [shapeSlotLabels, joinList]
  | succ k ih =>
      simp only [shapeSlotLabels, joinList_append, ih, Nat.succ_ne_zero, ↓reduceIte]
      cases k with
      | zero => simp [SecLevel.join_pub_right]
      | succ _ => simp [SecLevel.join_idem]

/- Exact equivalence between `joinList (shapeSlotLabels sh)` and S80 `anySecret sh`
   for any public-layout shape! -/
mutual
  theorem joinList_shapeSlotLabels_eq_anySecret :
      ∀ (sh : TaintShape), HasPublicLayout sh →
        joinList (shapeSlotLabels sh) = anySecret sh
    | .scalar l, _ => by simp [shapeSlotLabels, joinList, anySecret, SecLevel.join_pub_right]
    | .structShape fs, hpub => by
        simp only [shapeSlotLabels, anySecret]
        exact joinList_shapeSlotLabelsFields_eq_anySecret fs hpub
    | .arrayShape n lenSec eSh, ⟨hlen, he⟩ => by
        subst hlen
        rw [joinList_repeat_shape]
        cases n with
        | zero => simp [anySecret]
        | succ _ =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, anySecret, SecLevel.join_pub_left]
            exact joinList_shapeSlotLabels_eq_anySecret eSh he

  theorem joinList_shapeSlotLabelsFields_eq_anySecret :
      ∀ (fs : List (String × TaintShape)), HasPublicLayoutFields fs →
        joinList (shapeSlotLabelsFields fs) = anySecretFields fs
    | [], _ => by simp [shapeSlotLabelsFields, joinList, anySecretFields]
    | (_, sh) :: tl, ⟨hsh, htl⟩ => by
        simp only [shapeSlotLabelsFields, joinList_append, anySecretFields]
        rw [joinList_shapeSlotLabels_eq_anySecret sh hsh,
            joinList_shapeSlotLabelsFields_eq_anySecret tl htl]
end

mutual
  theorem shapeSlotLabels_length :
      ∀ (sh : TaintShape), (shapeSlotLabels sh).length = slotCount sh
    | .scalar _ => by simp [shapeSlotLabels, slotCount]
    | .structShape fs => by
        simp only [shapeSlotLabels, slotCount]
        exact shapeSlotLabelsFields_length fs
    | .arrayShape 0 _ _ => by simp [shapeSlotLabels, slotCount]
    | .arrayShape (n + 1) l eSh => by
        simp only [shapeSlotLabels, List.length_append, slotCount]
        rw [shapeSlotLabels_length eSh, shapeSlotLabels_length (.arrayShape n l eSh)]
        simp only [slotCount, Nat.succ_mul, Nat.add_comm]

  theorem shapeSlotLabelsFields_length :
      ∀ (fs : List (String × TaintShape)),
        (shapeSlotLabelsFields fs).length = slotCountFields fs
    | [] => by simp [shapeSlotLabelsFields, slotCountFields]
    | (_, sh) :: tl => by
        simp only [shapeSlotLabelsFields, List.length_append, slotCountFields]
        rw [shapeSlotLabels_length sh, shapeSlotLabelsFields_length tl]
end

/- Flattens a concrete `Val` into its contiguous sequence of 64-bit memory words. -/
mutual
  def flattenVal : Val → List Word
    | .word w       => [w]
    | .structVal fs => flattenFields fs
    | .arrayVal es  => flattenList es

  def flattenFields : List (String × Val) → List Word
    | []           => []
    | (_, v) :: tl => flattenVal v ++ flattenFields tl

  def flattenList : List Val → List Word
    | []      => []
    | v :: tl => flattenVal v ++ flattenList tl
end

mutual
  theorem flattenVal_length :
      ∀ (v : Val) (sh : TaintShape), ValMatchesShape v sh →
        (flattenVal v).length = slotCount sh
    | .word _, .scalar _, _ => by simp [flattenVal, slotCount]
    | .word _, .structShape _, h => False.elim h
    | .word _, .arrayShape _ _ _, h => False.elim h
    | .structVal _, .scalar _, h => False.elim h
    | .structVal vf, .structShape sf, h => by
        simp only [flattenVal, slotCount]
        exact flattenFields_length vf sf h
    | .structVal _, .arrayShape _ _ _, h => False.elim h
    | .arrayVal _, .scalar _, h => False.elim h
    | .arrayVal _, .structShape _, h => False.elim h
    | .arrayVal es, .arrayShape n _ eSh, ⟨hlen, hlist⟩ => by
        subst hlen
        simp only [flattenVal, slotCount]
        exact flattenList_length es eSh hlist

  theorem flattenFields_length :
      ∀ (vf : List (String × Val)) (sf : List (String × TaintShape)),
        FieldsMatchShape vf sf → (flattenFields vf).length = slotCountFields sf
    | [], [], _ => by simp [flattenFields, slotCountFields]
    | [], _ :: _, h => False.elim h
    | _ :: _, [], h => False.elim h
    | (_, v) :: vt, (_, sh) :: st, ⟨_, hv, ht⟩ => by
        simp only [flattenFields, List.length_append, slotCountFields]
        rw [flattenVal_length v sh hv, flattenFields_length vt st ht]

  theorem flattenList_length :
      ∀ (es : List Val) (eSh : TaintShape),
        ListMatchesShape es eSh → (flattenList es).length = es.length * slotCount eSh
    | [], _, _ => by simp [flattenList]
    | v :: vt, eSh, ⟨hv, ht⟩ => by
        simp only [flattenList, List.length_append, List.length_cons]
        rw [flattenVal_length v eSh hv, flattenList_length vt eSh ht]
        simp only [Nat.succ_mul, Nat.add_comm]
end

/- Injectivity of `flattenVal` on values matching the same `TaintShape`:
   two values of the same shape are structurally equal iff their flat word representations match! -/
mutual
  theorem flattenVal_eq_iff :
      ∀ (sh : TaintShape) (v1 v2 : Val),
        ValMatchesShape v1 sh → ValMatchesShape v2 sh →
        (flattenVal v1 = flattenVal v2 ↔ v1 = v2)
    | .scalar _, .word w1, .word w2, _, _ => by simp [flattenVal]
    | .scalar _, .word _, .structVal _, _, h => False.elim h
    | .scalar _, .word _, .arrayVal _, _, h => False.elim h
    | .scalar _, .structVal _, _, h, _ => False.elim h
    | .scalar _, .arrayVal _, _, h, _ => False.elim h
    | .structShape sf, .structVal f1, .structVal f2, h1, h2 => by
        simp only [flattenVal, Val.structVal.injEq]
        exact flattenFields_eq_iff sf f1 f2 h1 h2
    | .structShape _, .structVal _, .word _, _, h => False.elim h
    | .structShape _, .structVal _, .arrayVal _, _, h => False.elim h
    | .structShape _, .word _, _, h, _ => False.elim h
    | .structShape _, .arrayVal _, _, h, _ => False.elim h
    | .arrayShape _ _ eSh, .arrayVal e1, .arrayVal e2, ⟨hl1, hm1⟩, ⟨hl2, hm2⟩ => by
        simp only [flattenVal, Val.arrayVal.injEq]
        exact flattenList_eq_iff eSh e1 e2 (hl1.trans hl2.symm) hm1 hm2
    | .arrayShape _ _ _, .arrayVal _, .word _, _, h => False.elim h
    | .arrayShape _ _ _, .arrayVal _, .structVal _, _, h => False.elim h
    | .arrayShape _ _ _, .word _, _, h, _ => False.elim h
    | .arrayShape _ _ _, .structVal _, _, h, _ => False.elim h

  theorem flattenFields_eq_iff :
      ∀ (sf : List (String × TaintShape)) (f1 f2 : List (String × Val)),
        FieldsMatchShape f1 sf → FieldsMatchShape f2 sf →
        (flattenFields f1 = flattenFields f2 ↔ f1 = f2)
    | [], [], [], _, _ => by simp [flattenFields]
    | (_, sh) :: st, (k1, v1) :: t1, (k2, v2) :: t2,
      ⟨hk1, hv1, ht1⟩, ⟨hk2, hv2, ht2⟩ => by
        simp only [flattenFields, List.cons.injEq, Prod.mk.injEq]
        have hlen : (flattenVal v1).length = (flattenVal v2).length := by
          rw [flattenVal_length v1 sh hv1, flattenVal_length v2 sh hv2]
        rw [list_append_eq_iff_of_len_eq _ _ _ _ hlen]
        rw [flattenVal_eq_iff sh v1 v2 hv1 hv2, flattenFields_eq_iff st t1 t2 ht1 ht2]
        subst hk1; subst hk2
        simp
    | [], [], _ :: _, _, h => False.elim h
    | [], _ :: _, _, h, _ => False.elim h
    | _ :: _, [], _, h, _ => False.elim h
    | _ :: _, _ :: _, [], _, h => False.elim h

  theorem flattenList_eq_iff :
      ∀ (eSh : TaintShape) (e1 e2 : List Val),
        e1.length = e2.length → ListMatchesShape e1 eSh → ListMatchesShape e2 eSh →
        (flattenList e1 = flattenList e2 ↔ e1 = e2)
    | _, [], [], _, _, _ => by simp [flattenList]
    | eSh, v1 :: t1, v2 :: t2, hlen, ⟨hv1, ht1⟩, ⟨hv2, ht2⟩ => by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [flattenList, List.cons.injEq]
        have hlv : (flattenVal v1).length = (flattenVal v2).length := by
          rw [flattenVal_length v1 eSh hv1, flattenVal_length v2 eSh hv2]
        rw [list_append_eq_iff_of_len_eq _ _ _ _ hlv]
        rw [flattenVal_eq_iff eSh v1 v2 hv1 hv2, flattenList_eq_iff eSh t1 t2 hlen ht1 ht2]
    | _, [], _ :: _, hlen, _, _ => by simp at hlen
    | _, _ :: _, [], hlen, _, _ => by simp at hlen
end

/-- Flat memory model and predicate asserting that `v` is stored contiguously at `base`. -/
abbrev Mem := Addr → Word

def MemStoresWords (mem : Mem) (base : Addr) (ws : List Word) : Prop :=
  ∀ (i : Nat) (h : i < ws.length), mem (base + i) = ws[i]

def MemStoresVal (mem : Mem) (base : Addr) (v : Val) (sh : TaintShape) : Prop :=
  ValMatchesShape v sh ∧ MemStoresWords mem base (flattenVal v)

/-- Observable microarchitectural leakage events in the constant-time model:
    - conditional branches (`branch pc taken`)
    - memory load addresses (`memLoad pc addr`)
    - memory store addresses (`memStore pc addr`) -/
inductive ObsEvent where
  | branch   (pc : PC) (taken : Bool)
  | memLoad  (pc : PC) (addr : Addr)
  | memStore (pc : PC) (addr : Addr)
  deriving DecidableEq, Repr

abbrev Trace := List ObsEvent

/-- Projection of a trace onto conditional branch events only. -/
def branchTrace : Trace → List (PC × Bool)
  | [] => []
  | .branch pc b :: tl => (pc, b) :: branchTrace tl
  | _ :: tl => branchTrace tl

/-- Projection of a trace onto memory access addresses (loads and stores). -/
def memAddrTrace : Trace → List (PC × Addr)
  | [] => []
  | .memLoad pc a :: tl => (pc, a) :: memAddrTrace tl
  | .memStore pc a :: tl => (pc, a) :: memAddrTrace tl
  | _ :: tl => memAddrTrace tl

theorem branchTrace_append (t1 t2 : Trace) :
    branchTrace (t1 ++ t2) = branchTrace t1 ++ branchTrace t2 := by
  induction t1 with
  | nil => rfl
  | cons e tl ih => cases e <;> simp [branchTrace, ih]

theorem memAddrTrace_append (t1 t2 : Trace) :
    memAddrTrace (t1 ++ t2) = memAddrTrace t1 ++ memAddrTrace t2 := by
  induction t1 with
  | nil => rfl
  | cons e tl ih => cases e <;> simp [memAddrTrace, ih]

/-- Constant-time IR instruction set (with explicit `brIf` included so we can both
    prove branchless code emits zero `brIf` and formalize negative controls!). -/
inductive CTInst where
  | loadConst   (dst : Reg) (imm : Word)
  | loadMem     (dst : Reg) (addrReg : Reg) (offset : Nat)
  | storeMem    (addrReg : Reg) (offset : Nat) (src : Reg)
  | xorReg      (dst r1 r2 : Reg)
  | orReg       (dst r1 r2 : Reg)
  | ctIsZero    (dst src : Reg)
  | ctIsNonZero (dst src : Reg)
  | cmov        (dst cond tReg fReg : Reg)
  | brIf        (cond : Reg) (takenTarget : PC)
  deriving DecidableEq, Repr

/-- Concrete machine state for IR execution. -/
structure MachState where
  regs : Reg → Word
  mem  : Mem

def MachState.setReg (st : MachState) (r : Reg) (w : Word) : MachState :=
  { st with regs := fun r' => if r' = r then w else st.regs r' }

def MachState.setMem (st : MachState) (a : Addr) (w : Word) : MachState :=
  { st with mem := fun a' => if a' = a then w else st.mem a' }

@[simp] theorem MachState.setReg_same (st : MachState) (r : Reg) (w : Word) :
    (st.setReg r w).regs r = w := by simp [MachState.setReg]

@[simp] theorem MachState.setReg_other (st : MachState) {r r' : Reg} (h : r' ≠ r) (w : Word) :
    (st.setReg r w).regs r' = st.regs r' := by simp [MachState.setReg, h]

@[simp] theorem MachState.setReg_mem (st : MachState) (r : Reg) (w : Word) :
    (st.setReg r w).mem = st.mem := rfl

/-- Single-instruction operational semantics returning `(nextState, emittedObsEvents)`. -/
def evalInst (pc : PC) (st : MachState) : CTInst → MachState × Trace
  | .loadConst dst imm =>
      (st.setReg dst imm, [])
  | .loadMem dst addrReg off =>
      let effAddr := (st.regs addrReg).toNat + off
      (st.setReg dst (st.mem effAddr), [.memLoad pc effAddr])
  | .storeMem addrReg off src =>
      let effAddr := (st.regs addrReg).toNat + off
      (st.setMem effAddr (st.regs src), [.memStore pc effAddr])
  | .xorReg dst r1 r2 =>
      (st.setReg dst (st.regs r1 ^^^ st.regs r2), [])
  | .orReg dst r1 r2 =>
      (st.setReg dst (st.regs r1 ||| st.regs r2), [])
  | .ctIsZero dst src =>
      (st.setReg dst (ctZeroBit (st.regs src)), [])
  | .ctIsNonZero dst src =>
      (st.setReg dst (ctNonZeroBit (st.regs src)), [])
  | .cmov dst cond tReg fReg =>
      let v := if st.regs cond == 0 then st.regs fReg else st.regs tReg
      (st.setReg dst v, [])
  | .brIf cond _ =>
      (st, [.branch pc (st.regs cond != 0)])

/-- Sequential execution of a straight-line instruction list starting at `pc`. -/
def evalProg (pc : PC) (st : MachState) : List CTInst → MachState × Trace
  | [] => (st, [])
  | inst :: rest =>
      let (st1, tr1) := evalInst pc st inst
      let (st2, tr2) := evalProg (pc + 1) st1 rest
      (st2, tr1 ++ tr2)

theorem evalProg_append (pc : PC) (st : MachState) (p1 p2 : List CTInst) :
    evalProg pc st (p1 ++ p2) =
      let r1 := evalProg pc st p1
      let r2 := evalProg (pc + p1.length) r1.1 p2
      (r2.1, r1.2 ++ r2.2) := by
  induction p1 generalizing pc st with
  | nil => simp [evalProg]
  | cons inst rest ih =>
      simp only [List.cons_append, evalProg, List.length_cons]
      have h := ih (pc + 1) (evalInst pc st inst).1
      rw [h]
      have hpc : pc + 1 + rest.length = pc + (rest.length + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
      rw [hpc, List.append_assoc]

/-! ============================================================================
    Part 4: Branchless Constant-Time Struct/Array Equality Compiler
    ============================================================================ -/

/-- Fixed register allocation for branchless constant-time aggregate equality.
    All 7 registers are pairwise distinct. -/
structure CtEqRegs where
  rBaseA : Reg := 0
  rBaseB : Reg := 1
  rAcc   : Reg := 2
  rTmpA  : Reg := 3
  rTmpB  : Reg := 4
  rDiff  : Reg := 5
  rDst   : Reg := 6
  deriving DecidableEq, Repr

/-- Standard pairwise-distinct register allocation. -/
def stdCtEqRegs : CtEqRegs := {}

/-- Equality mode: `eq` (`==`) vs `neq` (`!=`). -/
inductive EqMode where
  | eq
  | neq
  deriving DecidableEq, Repr

/-- Emits the 4 branchless instructions comparing slot `off` of `rBaseA` and `rBaseB`
    and folding the XOR difference into `rAcc`. -/
def emitSlotCompare (off : Nat) : List CTInst :=
  [ .loadMem stdCtEqRegs.rTmpA stdCtEqRegs.rBaseA off
  , .loadMem stdCtEqRegs.rTmpB stdCtEqRegs.rBaseB off
  , .xorReg  stdCtEqRegs.rDiff stdCtEqRegs.rTmpA stdCtEqRegs.rTmpB
  , .orReg   stdCtEqRegs.rAcc  stdCtEqRegs.rAcc  stdCtEqRegs.rDiff
  ]

/-- Emits slot comparisons for offsets `start, start+1, ..., start+count-1`. -/
def emitSlotLoop (start : Nat) : Nat → List CTInst
  | 0     => []
  | n + 1 => emitSlotCompare start ++ emitSlotLoop (start + 1) n

/-- Compiles constant-time struct/array equality (`==`) or inequality (`!=`) for `sh`
    into a completely branchless IR instruction sequence. -/
def compileCtEq (mode : EqMode) (sh : TaintShape) : List CTInst :=
  [.loadConst stdCtEqRegs.rAcc 0]
    ++ emitSlotLoop 0 (slotCount sh)
    ++ [match mode with
        | .eq  => .ctIsZero stdCtEqRegs.rDst stdCtEqRegs.rAcc
        | .neq => .ctIsNonZero stdCtEqRegs.rDst stdCtEqRegs.rAcc]

/-- Evaluating one `emitSlotCompare off` step:
    - preserves `rBaseA`, `rBaseB`, and `mem`
    - updates `rAcc` to `rAcc ||| (mem (baseA + off) ^^^ mem (baseB + off))`
    - emits exactly `[.memLoad pc (baseA + off), .memLoad (pc + 1) (baseB + off)]` (zero branches!). -/
theorem eval_emitSlotCompare (pc : PC) (st : MachState) (off : Nat) :
    let baseA := (st.regs stdCtEqRegs.rBaseA).toNat
    let baseB := (st.regs stdCtEqRegs.rBaseB).toNat
    let res := evalProg pc st (emitSlotCompare off)
    res.1.regs stdCtEqRegs.rBaseA = st.regs stdCtEqRegs.rBaseA ∧
    res.1.regs stdCtEqRegs.rBaseB = st.regs stdCtEqRegs.rBaseB ∧
    res.1.mem = st.mem ∧
    res.1.regs stdCtEqRegs.rAcc =
      st.regs stdCtEqRegs.rAcc ||| (st.mem (baseA + off) ^^^ st.mem (baseB + off)) ∧
    res.2 = [.memLoad pc (baseA + off), .memLoad (pc + 1) (baseB + off)] := by
  simp [emitSlotCompare, stdCtEqRegs, evalProg, evalInst, MachState.setReg]

/-- Expected deterministic memory-load trace for `emitSlotLoop start count`. -/
def expectedLoopTrace (pc : PC) (baseA baseB start : Addr) : Nat → Trace
  | 0     => []
  | n + 1 =>
      [.memLoad pc (baseA + start), .memLoad (pc + 1) (baseB + start)]
        ++ expectedLoopTrace (pc + 4) baseA baseB (start + 1) n

theorem expectedLoopTrace_length (pc baseA baseB start n : Nat) :
    (expectedLoopTrace pc baseA baseB start n).length = 2 * n := by
  induction n generalizing pc start with
  | zero => simp [expectedLoopTrace]
  | succ k ih =>
      simp only [expectedLoopTrace, List.length_append, List.length_cons, List.length_nil]
      rw [ih]
      omega

theorem expectedLoopTrace_branchTrace (pc baseA baseB start n : Nat) :
    branchTrace (expectedLoopTrace pc baseA baseB start n) = [] := by
  induction n generalizing pc start with
  | zero => rfl
  | succ k ih =>
      simp [expectedLoopTrace, branchTrace, ih]

/-- Reads `n` consecutive words starting at `base + start` from memory. -/
def readMemSlice (mem : Mem) (base start : Addr) : Nat → List Word
  | 0     => []
  | n + 1 => mem (base + start) :: readMemSlice mem base (start + 1) n

theorem readMemSlice_length (mem : Mem) (base start n : Nat) :
    (readMemSlice mem base start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ k ih => simp [readMemSlice, ih]

theorem readMemSlice_eq_of_memStoresWords (mem : Mem) (base : Addr) (ws : List Word)
    (h : MemStoresWords mem base ws) :
    readMemSlice mem base 0 ws.length = ws := by
  suffices ∀ (start : Nat) (sub : List Word),
      (∀ (i : Nat) (hi : i < sub.length), mem (base + (start + i)) = sub[i]) →
      readMemSlice mem base start sub.length = sub by
    exact this 0 ws (by intro i hi; simpa using h i hi)
  intro start sub
  induction sub generalizing start with
  | nil => intro _; rfl
  | cons w tl ih =>
      intro hsub
      simp only [List.length_cons, readMemSlice]
      have h0 : mem (base + start) = w := by
        simpa using hsub 0 (Nat.zero_lt_succ tl.length)
      rw [h0]
      congr 1
      apply ih (start + 1)
      intro i hi
      have := hsub (i + 1) (Nat.succ_lt_succ hi)
      have hadd : start + (i + 1) = start + 1 + i := by omega
      rw [← hadd]
      exact this

/-- Inductive invariant for `emitSlotLoop`:
    computes exact `accOrXor` over `readMemSlice` and emits exact `expectedLoopTrace`! -/
theorem eval_emitSlotLoop (pc : PC) (st : MachState) (start n : Nat) :
    let baseA := (st.regs stdCtEqRegs.rBaseA).toNat
    let baseB := (st.regs stdCtEqRegs.rBaseB).toNat
    let res := evalProg pc st (emitSlotLoop start n)
    res.1.regs stdCtEqRegs.rBaseA = st.regs stdCtEqRegs.rBaseA ∧
    res.1.regs stdCtEqRegs.rBaseB = st.regs stdCtEqRegs.rBaseB ∧
    res.1.mem = st.mem ∧
    res.1.regs stdCtEqRegs.rAcc =
      accOrXor (st.regs stdCtEqRegs.rAcc)
        (readMemSlice st.mem baseA start n)
        (readMemSlice st.mem baseB start n) ∧
    res.2 = expectedLoopTrace pc baseA baseB start n := by
  induction n generalizing pc st start with
  | zero =>
      simp [emitSlotLoop, evalProg, accOrXor, readMemSlice, expectedLoopTrace]
  | succ k ih =>
      simp only [emitSlotLoop]
      rw [evalProg_append]
      have hstep := eval_emitSlotCompare pc st start
      rcases hstep with ⟨hba, hbb, hmem, hacc, htr⟩
      have hlen4 : (emitSlotCompare start).length = 4 := rfl
      rw [hlen4]
      have hih := ih (pc + 4) (evalProg pc st (emitSlotCompare start)).1 (start + 1)
      rcases hih with ⟨hba2, hbb2, hmem2, hacc2, htr2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact hba2.trans hba
      · exact hbb2.trans hbb
      · exact hmem2.trans hmem
      · simp only
        rw [hacc2, hba, hbb, hmem, hacc]
        rfl
      · simp only [htr, htr2, hba, hbb, expectedLoopTrace]

/-- Exact characterization of executing `compileCtEq mode sh`:
    returns the exact boolean comparison bit (`1` or `0`) in `rDst` and emits
    the deterministic `expectedLoopTrace` (completely independent of memory contents!). -/
theorem eval_compileCtEq (pc : PC) (mode : EqMode) (sh : TaintShape)
    (st : MachState) (v1 v2 : Val)
    (h1 : MemStoresVal st.mem (st.regs stdCtEqRegs.rBaseA).toNat v1 sh)
    (h2 : MemStoresVal st.mem (st.regs stdCtEqRegs.rBaseB).toNat v2 sh) :
    let res := evalProg pc st (compileCtEq mode sh)
    let want := match mode with
      | .eq  => if valEq v1 v2 then (1 : Word) else 0
      | .neq => if !valEq v1 v2 then (1 : Word) else 0
    res.1.regs stdCtEqRegs.rDst = want ∧
    res.2 = expectedLoopTrace (pc + 1)
              (st.regs stdCtEqRegs.rBaseA).toNat
              (st.regs stdCtEqRegs.rBaseB).toNat
              0 (slotCount sh) := by
  unfold compileCtEq
  rw [evalProg_append, evalProg_append]
  have hst0_eq : (evalProg pc st [.loadConst stdCtEqRegs.rAcc 0]).1 =
      st.setReg stdCtEqRegs.rAcc 0 := by
    simp [evalProg, evalInst]
  have htr0 : (evalProg pc st [.loadConst stdCtEqRegs.rAcc 0]).2 = [] := by
    simp [evalProg, evalInst]
  have hba0 : (st.setReg stdCtEqRegs.rAcc 0).regs stdCtEqRegs.rBaseA = st.regs stdCtEqRegs.rBaseA := by
    simp [stdCtEqRegs, MachState.setReg]
  have hbb0 : (st.setReg stdCtEqRegs.rAcc 0).regs stdCtEqRegs.rBaseB = st.regs stdCtEqRegs.rBaseB := by
    simp [stdCtEqRegs, MachState.setReg]
  have hacc0 : (st.setReg stdCtEqRegs.rAcc 0).regs stdCtEqRegs.rAcc = 0 := by
    simp [stdCtEqRegs, MachState.setReg]
  have hloop := eval_emitSlotLoop (pc + 1) (st.setReg stdCtEqRegs.rAcc 0) 0 (slotCount sh)
  rcases hloop with ⟨_, _, _, haccLoop, htrLoop⟩
  have hslice1 : readMemSlice st.mem (st.regs stdCtEqRegs.rBaseA).toNat 0 (slotCount sh) =
      flattenVal v1 := by
    have hlen1 : (flattenVal v1).length = slotCount sh := flattenVal_length v1 sh h1.1
    rw [← hlen1]
    exact readMemSlice_eq_of_memStoresWords st.mem _ (flattenVal v1) h1.2
  have hslice2 : readMemSlice st.mem (st.regs stdCtEqRegs.rBaseB).toNat 0 (slotCount sh) =
      flattenVal v2 := by
    have hlen2 : (flattenVal v2).length = slotCount sh := flattenVal_length v2 sh h2.1
    rw [← hlen2]
    exact readMemSlice_eq_of_memStoresWords st.mem _ (flattenVal v2) h2.2
  have hacc_val :
      (evalProg (pc + 1) (st.setReg stdCtEqRegs.rAcc 0) (emitSlotLoop 0 (slotCount sh))).1.regs
        stdCtEqRegs.rAcc = accOrXor 0 (flattenVal v1) (flattenVal v2) := by
    rw [haccLoop, hacc0, hba0, hbb0, MachState.setReg_mem, hslice1, hslice2]
  have hlen_eq : (flattenVal v1).length = (flattenVal v2).length := by
    rw [flattenVal_length v1 sh h1.1, flattenVal_length v2 sh h2.1]
  have hzero_iff : accOrXor 0 (flattenVal v1) (flattenVal v2) = 0 ↔ valEq v1 v2 = true := by
    rw [accOrXor_eq_zero_iff 0 (flattenVal v1) (flattenVal v2) hlen_eq]
    simp only [true_and]
    rw [flattenVal_eq_iff sh v1 v2 h1.1 h2.1, valEq_iff_eq]
  cases mode with
  | eq =>
      simp only [List.length_singleton, hst0_eq, htr0, List.nil_append]
      constructor
      · simp only [evalProg, evalInst, MachState.setReg_same]
        rw [hacc_val, ctZeroBit_spec]
        by_cases heq : valEq v1 v2 = true
        · have hz : accOrXor 0 (flattenVal v1) (flattenVal v2) = 0 := hzero_iff.mpr heq
          simp [hz, heq]
        · have hnz : accOrXor 0 (flattenVal v1) (flattenVal v2) ≠ 0 := mt hzero_iff.mp heq
          have hbeq : (accOrXor 0 (flattenVal v1) (flattenVal v2) == 0) = false :=
            beq_false_of_ne hnz
          simp [hbeq, heq]
      · simp only [evalProg, evalInst, List.append_nil]
        rw [htrLoop, hba0, hbb0]
  | neq =>
      simp only [List.length_singleton, hst0_eq, htr0, List.nil_append]
      constructor
      · simp only [evalProg, evalInst, MachState.setReg_same]
        rw [hacc_val, ctNonZeroBit_spec]
        by_cases heq : valEq v1 v2 = true
        · have hz : accOrXor 0 (flattenVal v1) (flattenVal v2) = 0 := hzero_iff.mpr heq
          simp [hz, heq]
        · have hnz : accOrXor 0 (flattenVal v1) (flattenVal v2) ≠ 0 := mt hzero_iff.mp heq
          have hbeq : (accOrXor 0 (flattenVal v1) (flattenVal v2) == 0) = false :=
            beq_false_of_ne hnz
          simp [hbeq, heq]
      · simp only [evalProg, evalInst, List.append_nil]
        rw [htrLoop, hba0, hbb0]

/-- Zero-branch theorem: `compileCtEq` NEVER emits any conditional branch event. -/
theorem compileCtEq_zero_branches (pc : PC) (mode : EqMode) (sh : TaintShape)
    (st : MachState) (v1 v2 : Val)
    (h1 : MemStoresVal st.mem (st.regs stdCtEqRegs.rBaseA).toNat v1 sh)
    (h2 : MemStoresVal st.mem (st.regs stdCtEqRegs.rBaseB).toNat v2 sh) :
    branchTrace (evalProg pc st (compileCtEq mode sh)).2 = [] := by
  have htr := (eval_compileCtEq pc mode sh st v1 v2 h1 h2).2
  rw [htr]
  exact expectedLoopTrace_branchTrace _ _ _ _ _

/-- Constant-time trace & memory-address non-interference theorem:
    For ANY two pairs of inputs `(v1, v2)` and `(v1', v2')` matching `sh`, stored at
    the same public base addresses `baseA, baseB`, the emitted observable trace,
    memory-address trace, and branch trace are bit-for-bit identical, with constant
    length `2 * slotCount sh`. -/
theorem compileCtEq_trace_noninterference (pc : PC) (mode : EqMode) (sh : TaintShape)
    (st1 st2 : MachState) (v1 v2 v1' v2' : Val)
    (hBaseA : st1.regs stdCtEqRegs.rBaseA = st2.regs stdCtEqRegs.rBaseA)
    (hBaseB : st1.regs stdCtEqRegs.rBaseB = st2.regs stdCtEqRegs.rBaseB)
    (h1  : MemStoresVal st1.mem (st1.regs stdCtEqRegs.rBaseA).toNat v1  sh)
    (h2  : MemStoresVal st1.mem (st1.regs stdCtEqRegs.rBaseB).toNat v2  sh)
    (h1' : MemStoresVal st2.mem (st2.regs stdCtEqRegs.rBaseA).toNat v1' sh)
    (h2' : MemStoresVal st2.mem (st2.regs stdCtEqRegs.rBaseB).toNat v2' sh) :
    let tr1 := (evalProg pc st1 (compileCtEq mode sh)).2
    let tr2 := (evalProg pc st2 (compileCtEq mode sh)).2
    tr1 = tr2 ∧
    memAddrTrace tr1 = memAddrTrace tr2 ∧
    branchTrace tr1 = [] ∧
    branchTrace tr2 = [] ∧
    tr1.length = 2 * slotCount sh := by
  have ht1 := (eval_compileCtEq pc mode sh st1 v1 v2 h1 h2).2
  have ht2 := (eval_compileCtEq pc mode sh st2 v1' v2' h1' h2').2
  have heq : (evalProg pc st1 (compileCtEq mode sh)).2 =
             (evalProg pc st2 (compileCtEq mode sh)).2 := by
    rw [ht1, ht2, hBaseA, hBaseB]
  refine ⟨heq, congrArg memAddrTrace heq, ?_, ?_, ?_⟩
  · rw [ht1]; exact expectedLoopTrace_branchTrace _ _ _ _ _
  · rw [ht2]; exact expectedLoopTrace_branchTrace _ _ _ _ _
  · rw [ht1]; exact expectedLoopTrace_length _ _ _ _ _

/-! ============================================================================
    Part 5: `@cryptosafe` IR Static Validator & S80 Result Taint Soundness
    ============================================================================ -/

/-- Abstract security state for `@cryptosafe` IR validation:
    tracks per-register taint `regSec` and per-address memory taint `memSec`. -/
structure IRSecState where
  regSec : Reg → SecLevel
  memSec : Addr → SecLevel

def IRSecState.setReg (s : IRSecState) (r : Reg) (l : SecLevel) : IRSecState :=
  { s with regSec := fun r' => if r' = r then l else s.regSec r' }

def IRSecState.setMem (s : IRSecState) (a : Addr) (l : SecLevel) : IRSecState :=
  { s with memSec := fun a' => if a' = a then l else s.memSec a' }

/-- Machine-level low-equivalence under an `IRSecState`:
    all `.pub`-labeled registers and memory addresses hold identical words. -/
def MachLowEq (sec : IRSecState) (st1 st2 : MachState) : Prop :=
  (∀ r, sec.regSec r = .pub → st1.regs r = st2.regs r) ∧
  (∀ a, sec.memSec a = .pub → st1.mem a = st2.mem a)

/-- Abstract `@cryptosafe` validator step for a single `CTInst` given a known
    abstract address-base mapping for public pointer registers (`pubBase : Reg → Option Addr`).
    - Rejects any `loadMem`/`storeMem` whose address register is `.sec`!
    - Rejects any `brIf` whose condition register is `.sec`!
    - Propagates exact per-address taint on `loadMem` when `pubBase` resolves the static
      region address, and fail-closed `.sec` otherwise. -/
def checkCTInst (pubBase : Reg → Option Addr) (sec : IRSecState) : CTInst → Option IRSecState
  | .loadConst dst _ =>
      some (sec.setReg dst .pub)
  | .loadMem dst addrReg off =>
      match sec.regSec addrReg with
      | .sec => none
      | .pub =>
          let loadLvl := match pubBase addrReg with
            | some base => sec.memSec (base + off)
            | none      => .sec
          some (sec.setReg dst loadLvl)
  | .storeMem addrReg off src =>
      match sec.regSec addrReg with
      | .sec => none
      | .pub =>
          match pubBase addrReg with
          | some base => some (sec.setMem (base + off) (sec.regSec src))
          | none      => none
  | .xorReg dst r1 r2 =>
      some (sec.setReg dst ((sec.regSec r1).join (sec.regSec r2)))
  | .orReg dst r1 r2 =>
      some (sec.setReg dst ((sec.regSec r1).join (sec.regSec r2)))
  | .ctIsZero dst src =>
      some (sec.setReg dst (sec.regSec src))
  | .ctIsNonZero dst src =>
      some (sec.setReg dst (sec.regSec src))
  | .cmov dst cond tReg fReg =>
      some (sec.setReg dst (((sec.regSec cond).join (sec.regSec tReg)).join (sec.regSec fReg)))
  | .brIf cond _ =>
      match sec.regSec cond with
      | .sec => none
      | .pub => some sec

/-- Sequential `@cryptosafe` validator over a list of `CTInst`. -/
def checkCTProg (pubBase : Reg → Option Addr) (sec : IRSecState) : List CTInst → Option IRSecState
  | [] => some sec
  | inst :: rest =>
      match checkCTInst pubBase sec inst with
      | none      => none
      | some sec1 => checkCTProg pubBase sec1 rest

theorem checkCTProg_append (pubBase : Reg → Option Addr) (sec : IRSecState)
    (p1 p2 : List CTInst) :
    checkCTProg pubBase sec (p1 ++ p2) =
      match checkCTProg pubBase sec p1 with
      | none      => none
      | some sec1 => checkCTProg pubBase sec1 p2 := by
  induction p1 generalizing sec with
  | nil => simp [checkCTProg]
  | cons inst rest ih =>
      simp only [List.cons_append, checkCTProg]
      cases checkCTInst pubBase sec inst with
      | none => rfl
      | some sec1 => exact ih sec1

/-- Soundness assumption tying `pubBase` to concrete machine state:
    whenever `pubBase r = some base`, register `r` holds `base` (as `toNat`). -/
def PubBaseMatches (pubBase : Reg → Option Addr) (st : MachState) : Prop :=
  ∀ r base, pubBase r = some base → (st.regs r).toNat = base

/-- Single-instruction non-interference for `checkCTInst`:
    any accepted instruction maps low-equivalent machine states to low-equivalent
    output states with bit-identical observable traces! -/
theorem checkCTInst_noninterference (pc : PC) (pubBase : Reg → Option Addr)
    (sec sec' : IRSecState) (inst : CTInst) (st1 st2 : MachState)
    (hchk : checkCTInst pubBase sec inst = some sec')
    (hlow : MachLowEq sec st1 st2)
    (hb1 : PubBaseMatches pubBase st1)
    (hb2 : PubBaseMatches pubBase st2) :
    MachLowEq sec' (evalInst pc st1 inst).1 (evalInst pc st2 inst).1 ∧
    (evalInst pc st1 inst).2 = (evalInst pc st2 inst).2 := by
  cases inst with
  | loadConst dst imm =>
      simp only [checkCTInst, Option.some.injEq] at hchk
      subst hchk
      refine ⟨⟨?_, hlow.2⟩, rfl⟩
      intro r hr
      by_cases heq : r = dst
      · subst heq; simp [evalInst, MachState.setReg]
      · simp only [IRSecState.setReg, heq, ↓reduceIte] at hr
        simp [evalInst, MachState.setReg, heq, hlow.1 r hr]
  | loadMem dst addrReg off =>
      simp only [checkCTInst] at hchk
      cases haddr : sec.regSec addrReg with
      | sec => rw [haddr] at hchk; simp at hchk
      | pub =>
          rw [haddr] at hchk
          have hregEq : st1.regs addrReg = st2.regs addrReg := hlow.1 addrReg haddr
          simp only [Option.some.injEq] at hchk
          subst hchk
          refine ⟨⟨?_, hlow.2⟩, by simp [evalInst, hregEq]⟩
          intro r hr
          by_cases heq : r = dst
          · subst heq
            simp only [IRSecState.setReg, ↓reduceIte] at hr
            simp only [evalInst, MachState.setReg, ↓reduceIte]
            cases hpb : pubBase addrReg with
            | none => rw [hpb] at hr; exact SecLevel.noConfusion hr
            | some base =>
                rw [hpb] at hr
                have h1 := hb1 addrReg base hpb
                have h2 := hb2 addrReg base hpb
                rw [h1, h2]
                exact hlow.2 (base + off) hr
          · simp only [IRSecState.setReg, heq, ↓reduceIte] at hr
            simp [evalInst, MachState.setReg, heq, hlow.1 r hr]
  | storeMem addrReg off src =>
      simp only [checkCTInst] at hchk
      cases haddr : sec.regSec addrReg with
      | sec => rw [haddr] at hchk; simp at hchk
      | pub =>
          rw [haddr] at hchk
          have hregEq : st1.regs addrReg = st2.regs addrReg := hlow.1 addrReg haddr
          cases hpb : pubBase addrReg with
          | none => rw [hpb] at hchk; simp at hchk
          | some base =>
              rw [hpb] at hchk
              simp only [Option.some.injEq] at hchk
              subst hchk
              have h1 := hb1 addrReg base hpb
              have h2 := hb2 addrReg base hpb
              refine ⟨⟨hlow.1, ?_⟩, by simp [evalInst, hregEq]⟩
              intro a ha
              simp only [evalInst, h1, h2]
              by_cases heq : a = base + off
              · subst heq
                simp only [IRSecState.setMem, ↓reduceIte] at ha
                simp only [MachState.setMem, ↓reduceIte]
                exact hlow.1 src ha
              · simp only [IRSecState.setMem, heq, ↓reduceIte] at ha
                simp [MachState.setMem, heq, hlow.2 a ha]
  | xorReg dst r1 r2 =>
      simp only [checkCTInst, Option.some.injEq] at hchk
      subst hchk
      refine ⟨⟨?_, hlow.2⟩, rfl⟩
      intro r hr
      by_cases heq : r = dst
      · subst heq
        simp only [IRSecState.setReg, ↓reduceIte] at hr
        have ⟨h1, h2⟩ := SecLevel.join_eq_pub_iff.mp hr
        simp [evalInst, MachState.setReg, hlow.1 r1 h1, hlow.1 r2 h2]
      · simp only [IRSecState.setReg, heq, ↓reduceIte] at hr
        simp [evalInst, MachState.setReg, heq, hlow.1 r hr]
  | orReg dst r1 r2 =>
      simp only [checkCTInst, Option.some.injEq] at hchk
      subst hchk
      refine ⟨⟨?_, hlow.2⟩, rfl⟩
      intro r hr
      by_cases heq : r = dst
      · subst heq
        simp only [IRSecState.setReg, ↓reduceIte] at hr
        have ⟨h1, h2⟩ := SecLevel.join_eq_pub_iff.mp hr
        simp [evalInst, MachState.setReg, hlow.1 r1 h1, hlow.1 r2 h2]
      · simp only [IRSecState.setReg, heq, ↓reduceIte] at hr
        simp [evalInst, MachState.setReg, heq, hlow.1 r hr]
  | ctIsZero dst src =>
      simp only [checkCTInst, Option.some.injEq] at hchk
      subst hchk
      refine ⟨⟨?_, hlow.2⟩, rfl⟩
      intro r hr
      by_cases heq : r = dst
      · subst heq
        simp only [IRSecState.setReg, ↓reduceIte] at hr
        simp [evalInst, MachState.setReg, hlow.1 src hr]
      · simp only [IRSecState.setReg, heq, ↓reduceIte] at hr
        simp [evalInst, MachState.setReg, heq, hlow.1 r hr]
  | ctIsNonZero dst src =>
      simp only [checkCTInst, Option.some.injEq] at hchk
      subst hchk
      refine ⟨⟨?_, hlow.2⟩, rfl⟩
      intro r hr
      by_cases heq : r = dst
      · subst heq
        simp only [IRSecState.setReg, ↓reduceIte] at hr
        simp [evalInst, MachState.setReg, hlow.1 src hr]
      · simp only [IRSecState.setReg, heq, ↓reduceIte] at hr
        simp [evalInst, MachState.setReg, heq, hlow.1 r hr]
  | cmov dst cond tReg fReg =>
      simp only [checkCTInst, Option.some.injEq] at hchk
      subst hchk
      refine ⟨⟨?_, hlow.2⟩, rfl⟩
      intro r hr
      by_cases heq : r = dst
      · subst heq
        simp only [IRSecState.setReg, ↓reduceIte] at hr
        have ⟨hct, hf⟩ := SecLevel.join_eq_pub_iff.mp hr
        have ⟨hc, ht⟩ := SecLevel.join_eq_pub_iff.mp hct
        simp [evalInst, MachState.setReg, hlow.1 cond hc, hlow.1 tReg ht, hlow.1 fReg hf]
      · simp only [IRSecState.setReg, heq, ↓reduceIte] at hr
        simp [evalInst, MachState.setReg, heq, hlow.1 r hr]
  | brIf cond target =>
      simp only [checkCTInst] at hchk
      cases hcond : sec.regSec cond with
      | sec => rw [hcond] at hchk; simp at hchk
      | pub =>
          rw [hcond] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          exact ⟨hlow, by simp [evalInst, hlow.1 cond hcond]⟩

/-- Predicate: `inst` does not overwrite any register tracked by `pubBase`. -/
def PreservesPubBase (pubBase : Reg → Option Addr) : CTInst → Prop
  | .loadConst dst _      => pubBase dst = none
  | .loadMem dst _ _      => pubBase dst = none
  | .storeMem _ _ _       => True
  | .xorReg dst _ _       => pubBase dst = none
  | .orReg dst _ _        => pubBase dst = none
  | .ctIsZero dst _       => pubBase dst = none
  | .ctIsNonZero dst _    => pubBase dst = none
  | .cmov dst _ _ _       => pubBase dst = none
  | .brIf _ _             => True

theorem evalInst_preserves_pubBase (pc : PC) (pubBase : Reg → Option Addr)
    (st : MachState) (inst : CTInst)
    (hb : PubBaseMatches pubBase st) (hp : PreservesPubBase pubBase inst) :
    PubBaseMatches pubBase (evalInst pc st inst).1 := by
  intro r base hr
  cases inst with
  | loadConst dst imm =>
      have hne : r ≠ dst := by intro heq; subst heq; simp [PreservesPubBase] at hp; rw [hp] at hr; simp at hr
      simpa [evalInst, MachState.setReg, hne] using hb r base hr
  | loadMem dst addrReg off =>
      have hne : r ≠ dst := by intro heq; subst heq; simp [PreservesPubBase] at hp; rw [hp] at hr; simp at hr
      simpa [evalInst, MachState.setReg, hne] using hb r base hr
  | storeMem addrReg off src =>
      simpa [evalInst, MachState.setMem] using hb r base hr
  | xorReg dst r1 r2 =>
      have hne : r ≠ dst := by intro heq; subst heq; simp [PreservesPubBase] at hp; rw [hp] at hr; simp at hr
      simpa [evalInst, MachState.setReg, hne] using hb r base hr
  | orReg dst r1 r2 =>
      have hne : r ≠ dst := by intro heq; subst heq; simp [PreservesPubBase] at hp; rw [hp] at hr; simp at hr
      simpa [evalInst, MachState.setReg, hne] using hb r base hr
  | ctIsZero dst src =>
      have hne : r ≠ dst := by intro heq; subst heq; simp [PreservesPubBase] at hp; rw [hp] at hr; simp at hr
      simpa [evalInst, MachState.setReg, hne] using hb r base hr
  | ctIsNonZero dst src =>
      have hne : r ≠ dst := by intro heq; subst heq; simp [PreservesPubBase] at hp; rw [hp] at hr; simp at hr
      simpa [evalInst, MachState.setReg, hne] using hb r base hr
  | cmov dst cond tReg fReg =>
      have hne : r ≠ dst := by intro heq; subst heq; simp [PreservesPubBase] at hp; rw [hp] at hr; simp at hr
      simpa [evalInst, MachState.setReg, hne] using hb r base hr
  | brIf cond target =>
      simpa [evalInst] using hb r base hr

/-- General IR Non-Interference Theorem:
    Any program accepted by `checkCTProg` (preserving `pubBase`) maps low-equivalent
    states to low-equivalent states with bit-identical observable traces, branch traces,
    and memory-address traces. -/
theorem checkCTProg_noninterference (pc : PC) (pubBase : Reg → Option Addr)
    (sec sec' : IRSecState) (prog : List CTInst) (st1 st2 : MachState)
    (hchk : checkCTProg pubBase sec prog = some sec')
    (hpres : ∀ inst ∈ prog, PreservesPubBase pubBase inst)
    (hlow : MachLowEq sec st1 st2)
    (hb1 : PubBaseMatches pubBase st1)
    (hb2 : PubBaseMatches pubBase st2) :
    MachLowEq sec' (evalProg pc st1 prog).1 (evalProg pc st2 prog).1 ∧
    (evalProg pc st1 prog).2 = (evalProg pc st2 prog).2 ∧
    branchTrace (evalProg pc st1 prog).2 = branchTrace (evalProg pc st2 prog).2 ∧
    memAddrTrace (evalProg pc st1 prog).2 = memAddrTrace (evalProg pc st2 prog).2 := by
  induction prog generalizing pc sec st1 st2 with
  | nil =>
      simp only [checkCTProg, Option.some.injEq] at hchk
      subst hchk
      simp [evalProg, hlow]
  | cons inst rest ih =>
      simp only [checkCTProg] at hchk
      cases h1 : checkCTInst pubBase sec inst with
      | none => rw [h1] at hchk; simp at hchk
      | some sec1 =>
          rw [h1] at hchk
          have hp_inst : PreservesPubBase pubBase inst := hpres inst (List.Mem.head _)
          have hp_rest : ∀ i ∈ rest, PreservesPubBase pubBase i :=
            fun i hi => hpres i (List.Mem.tail _ hi)
          have hstep := checkCTInst_noninterference pc pubBase sec sec1 inst st1 st2 h1 hlow hb1 hb2
          have hb1' := evalInst_preserves_pubBase pc pubBase st1 inst hb1 hp_inst
          have hb2' := evalInst_preserves_pubBase pc pubBase st2 inst hb2 hp_inst
          have hrest := ih (pc + 1) sec1 (evalInst pc st1 inst).1 (evalInst pc st2 inst).1
                          hchk hp_rest hstep.1 hb1' hb2'
          simp only [evalProg]
          have htr : (evalInst pc st1 inst).2 ++ (evalProg (pc + 1) (evalInst pc st1 inst).1 rest).2 =
                     (evalInst pc st2 inst).2 ++ (evalProg (pc + 1) (evalInst pc st2 inst).1 rest).2 := by
            rw [hstep.2, hrest.2.1]
          exact ⟨hrest.1, htr, congrArg branchTrace htr, congrArg memAddrTrace htr⟩

/-- Static `pubBase` map for `compileCtEq`: maps `rBaseA ↦ some baseA` and `rBaseB ↦ some baseB`. -/
def ctEqPubBase (baseA baseB : Addr) : Reg → Option Addr :=
  fun r =>
    if r = stdCtEqRegs.rBaseA then some baseA
    else if r = stdCtEqRegs.rBaseB then some baseB
    else none

/-- Predicate asserting that memory security labels at `base .. base + slotCount sh`
    match `shapeSlotLabels sh`. -/
def MemHasShapeLabels (memSec : Addr → SecLevel) (base : Addr) (sh : TaintShape) : Prop :=
  ∀ (i : Nat) (hi : i < (shapeSlotLabels sh).length),
    memSec (base + i) = (shapeSlotLabels sh)[i]

/-- Reads `n` consecutive memory security labels starting at `base + start`. -/
def readMemSecSlice (memSec : Addr → SecLevel) (base start : Addr) : Nat → List SecLevel
  | 0     => []
  | n + 1 => memSec (base + start) :: readMemSecSlice memSec base (start + 1) n

theorem readMemSecSlice_eq_of_memHasShapeLabels (memSec : Addr → SecLevel) (base : Addr)
    (sh : TaintShape) (h : MemHasShapeLabels memSec base sh) :
    readMemSecSlice memSec base 0 (slotCount sh) = shapeSlotLabels sh := by
  rw [← shapeSlotLabels_length sh]
  suffices ∀ (start : Nat) (ls : List SecLevel),
      (∀ (i : Nat) (hi : i < ls.length), memSec (base + (start + i)) = ls[i]) →
      readMemSecSlice memSec base start ls.length = ls by
    exact this 0 (shapeSlotLabels sh) (by intro i hi; simpa using h i hi)
  intro start ls
  induction ls generalizing start with
  | nil => intro _; rfl
  | cons l tl ih =>
      intro hsub
      simp only [List.length_cons, readMemSecSlice]
      have h0 : memSec (base + start) = l := by
        simpa using hsub 0 (Nat.zero_lt_succ tl.length)
      rw [h0]
      congr 1
      apply ih (start + 1)
      intro i hi
      have := hsub (i + 1) (Nat.succ_lt_succ hi)
      have hadd : start + (i + 1) = start + 1 + i := by omega
      rw [← hadd]
      exact this

/-- Validator step for one `emitSlotCompare off` block. -/
theorem check_emitSlotCompare (baseA baseB : Addr) (sec : IRSecState) (off : Nat)
    (hA : sec.regSec stdCtEqRegs.rBaseA = .pub)
    (hB : sec.regSec stdCtEqRegs.rBaseB = .pub) :
    ∃ sec',
      checkCTProg (ctEqPubBase baseA baseB) sec (emitSlotCompare off) = some sec' ∧
      sec'.regSec stdCtEqRegs.rBaseA = .pub ∧
      sec'.regSec stdCtEqRegs.rBaseB = .pub ∧
      sec'.memSec = sec.memSec ∧
      sec'.regSec stdCtEqRegs.rAcc =
        (sec.regSec stdCtEqRegs.rAcc).join
          ((sec.memSec (baseA + off)).join (sec.memSec (baseB + off))) := by
  have hA0 : sec.regSec 0 = .pub := hA
  have hB1 : sec.regSec 1 = .pub := hB
  unfold emitSlotCompare
  simp only [checkCTProg, checkCTInst, ctEqPubBase, stdCtEqRegs, IRSecState.setReg, hA0, hB1,
             ↓reduceIte]
  refine ⟨_, rfl, ?_, ?_, rfl, ?_⟩
  · simp [hA0]
  · simp [hB1]
  · simp

/-- Helper: joining pairwise elements of two security-label lists. -/
def joinPairList (init : SecLevel) : List SecLevel → List SecLevel → SecLevel
  | a :: ta, b :: tb => joinPairList (init.join (a.join b)) ta tb
  | _, _             => init

theorem joinPairList_same (init : SecLevel) (ls : List SecLevel) :
    joinPairList init ls ls = init.join (joinList ls) := by
  induction ls generalizing init with
  | nil => simp [joinPairList, joinList, SecLevel.join_pub_right]
  | cons l tl ih =>
      simp only [joinPairList, joinList, SecLevel.join_idem]
      rw [ih, SecLevel.join_assoc]

/-- Inductive validator proof for `emitSlotLoop`:
    always succeeds and accumulates the exact join of every accessed slot's security label! -/
theorem check_emitSlotLoop (baseA baseB : Addr) (sec : IRSecState) (start n : Nat)
    (hA : sec.regSec stdCtEqRegs.rBaseA = .pub)
    (hB : sec.regSec stdCtEqRegs.rBaseB = .pub) :
    ∃ sec',
      checkCTProg (ctEqPubBase baseA baseB) sec (emitSlotLoop start n) = some sec' ∧
      sec'.regSec stdCtEqRegs.rBaseA = .pub ∧
      sec'.regSec stdCtEqRegs.rBaseB = .pub ∧
      sec'.memSec = sec.memSec ∧
      sec'.regSec stdCtEqRegs.rAcc =
        joinPairList (sec.regSec stdCtEqRegs.rAcc)
          (readMemSecSlice sec.memSec baseA start n)
          (readMemSecSlice sec.memSec baseB start n) := by
  induction n generalizing sec start with
  | zero =>
      exact ⟨sec, rfl, hA, hB, rfl, rfl⟩
  | succ k ih =>
      simp only [emitSlotLoop, checkCTProg_append]
      obtain ⟨sec1, hchk1, hA1, hB1, hmem1, hacc1⟩ :=
        check_emitSlotCompare baseA baseB sec start hA hB
      rw [hchk1]
      obtain ⟨sec2, hchk2, hA2, hB2, hmem2, hacc2⟩ :=
        ih sec1 (start + 1) hA1 hB1
      refine ⟨sec2, hchk2, hA2, hB2, hmem2.trans hmem1, ?_⟩
      rw [hacc2, hmem1, hacc1]
      rfl

/-- Validator acceptance & CLAUDE_AUDIT S80 result taint soundness theorem:
    `compileCtEq mode sh` ALWAYS passes `checkCTProg` and assigns exact S80 taint
    `anySecret sh` to `rDst`!
    - If any nested struct field or array element is `.sec`, `rDst` is tainted `.sec`,
      so any downstream `brIf rDst` or `loadMem _ rDst _` is statically rejected.
    - If every field/element is `.pub`, `rDst` remains `.pub` (exact precision!). -/
theorem compileCtEq_passes_validator_with_s80_taint
    (mode : EqMode) (sh : TaintShape) (baseA baseB : Addr) (sec : IRSecState)
    (hPubLayout : HasPublicLayout sh)
    (hA : sec.regSec stdCtEqRegs.rBaseA = .pub)
    (hB : sec.regSec stdCtEqRegs.rBaseB = .pub)
    (hMemA : MemHasShapeLabels sec.memSec baseA sh)
    (hMemB : MemHasShapeLabels sec.memSec baseB sh) :
    ∃ sec',
      checkCTProg (ctEqPubBase baseA baseB) sec (compileCtEq mode sh) = some sec' ∧
      sec'.regSec stdCtEqRegs.rDst = anySecret sh := by
  unfold compileCtEq
  rw [checkCTProg_append, checkCTProg_append]
  have hinit : checkCTProg (ctEqPubBase baseA baseB) sec [.loadConst stdCtEqRegs.rAcc 0] =
      some (sec.setReg stdCtEqRegs.rAcc .pub) := rfl
  simp only [hinit]
  have hA0 : (sec.setReg stdCtEqRegs.rAcc .pub).regSec stdCtEqRegs.rBaseA = .pub := by
    simp only [IRSecState.setReg, stdCtEqRegs]; simp only [show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
    exact hA
  have hB0 : (sec.setReg stdCtEqRegs.rAcc .pub).regSec stdCtEqRegs.rBaseB = .pub := by
    simp only [IRSecState.setReg, stdCtEqRegs]; simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
    exact hB
  obtain ⟨sec1, hloop, _, _, _, hacc1⟩ :=
    check_emitSlotLoop baseA baseB (sec.setReg stdCtEqRegs.rAcc .pub) 0 (slotCount sh) hA0 hB0
  simp only [hloop]
  have hsec0_acc : (sec.setReg stdCtEqRegs.rAcc .pub).regSec stdCtEqRegs.rAcc = .pub := by
    simp [IRSecState.setReg, stdCtEqRegs]
  have hsec0_mem : (sec.setReg stdCtEqRegs.rAcc .pub).memSec = sec.memSec := rfl
  have hacc_exact : sec1.regSec stdCtEqRegs.rAcc = anySecret sh := by
    rw [hacc1, hsec0_acc, hsec0_mem,
        readMemSecSlice_eq_of_memHasShapeLabels sec.memSec baseA sh hMemA,
        readMemSecSlice_eq_of_memHasShapeLabels sec.memSec baseB sh hMemB,
        joinPairList_same, SecLevel.join_pub_left,
        joinList_shapeSlotLabels_eq_anySecret sh hPubLayout]
  cases mode with
  | eq =>
      refine ⟨sec1.setReg stdCtEqRegs.rDst (sec1.regSec stdCtEqRegs.rAcc), rfl, ?_⟩
      simp [IRSecState.setReg, hacc_exact]
  | neq =>
      refine ⟨sec1.setReg stdCtEqRegs.rDst (sec1.regSec stdCtEqRegs.rAcc), rfl, ?_⟩
      simp [IRSecState.setReg, hacc_exact]

/-- Corollary: if any nested field/element of `sh` is `#secret`, appending a branch
    on the equality result (`brIf rDst target`) is statically rejected by `@cryptosafe`. -/
theorem compileCtEq_secret_result_blocks_branch
    (mode : EqMode) (sh : TaintShape) (baseA baseB : Addr) (sec : IRSecState) (target : PC)
    (hPubLayout : HasPublicLayout sh)
    (hHasSecret : anySecret sh = .sec)
    (hA : sec.regSec stdCtEqRegs.rBaseA = .pub)
    (hB : sec.regSec stdCtEqRegs.rBaseB = .pub)
    (hMemA : MemHasShapeLabels sec.memSec baseA sh)
    (hMemB : MemHasShapeLabels sec.memSec baseB sh) :
    checkCTProg (ctEqPubBase baseA baseB) sec
      (compileCtEq mode sh ++ [.brIf stdCtEqRegs.rDst target]) = none := by
  rw [checkCTProg_append]
  obtain ⟨sec', hchk, hdst⟩ :=
    compileCtEq_passes_validator_with_s80_taint mode sh baseA baseB sec hPubLayout hA hB hMemA hMemB
  rw [hchk, hHasSecret] at *
  simp [checkCTProg, checkCTInst, hdst]

/-! ============================================================================
    Part 6: Master Soundness Theorem & Negative-Control Refutation Theorems
    ============================================================================ -/

/-- **Master Soundness Theorem (`cryptosafe_ct_eq_master_soundness`)**:
    For any `@cryptosafe` aggregate shape `sh` with `HasPublicLayout sh` (arbitrarily nested
    structs and fixed-length arrays), any equality mode (`==` or `!=`), and any two pairs of
    inputs `(v1, v2)` and `(v1', v2')` matching `sh` stored at public base addresses `baseA, baseB`:
      1. Exact functional correctness on both runs (`rDst = 1` iff `valEq` / `!valEq`).
      2. Zero conditional branches in both runs (`branchTrace = []`).
      3. Exact bit-for-bit observable trace non-interference (`tr1 = tr2`) and memory-address
         trace non-interference (`memAddrTrace tr1 = memAddrTrace tr2`).
      4. Constant memory-access count (`tr1.length = 2 * slotCount sh`).
      5. Static `@cryptosafe` validator acceptance with exact S80 result taint `anySecret sh`. -/
theorem cryptosafe_ct_eq_master_soundness
    (pc : PC) (mode : EqMode) (sh : TaintShape)
    (baseA baseB : Addr) (sec : IRSecState)
    (st1 st2 : MachState) (v1 v2 v1' v2' : Val)
    (hPubLayout : HasPublicLayout sh)
    (hBaseA1 : (st1.regs stdCtEqRegs.rBaseA).toNat = baseA)
    (hBaseB1 : (st1.regs stdCtEqRegs.rBaseB).toNat = baseB)
    (hBaseA2 : st1.regs stdCtEqRegs.rBaseA = st2.regs stdCtEqRegs.rBaseA)
    (hBaseB2 : st1.regs stdCtEqRegs.rBaseB = st2.regs stdCtEqRegs.rBaseB)
    (h1  : MemStoresVal st1.mem baseA v1  sh)
    (h2  : MemStoresVal st1.mem baseB v2  sh)
    (h1' : MemStoresVal st2.mem baseA v1' sh)
    (h2' : MemStoresVal st2.mem baseB v2' sh)
    (hSecA : sec.regSec stdCtEqRegs.rBaseA = .pub)
    (hSecB : sec.regSec stdCtEqRegs.rBaseB = .pub)
    (hMemA : MemHasShapeLabels sec.memSec baseA sh)
    (hMemB : MemHasShapeLabels sec.memSec baseB sh) :
    let res1 := evalProg pc st1 (compileCtEq mode sh)
    let res2 := evalProg pc st2 (compileCtEq mode sh)
    let want1 := match mode with
      | .eq  => if valEq v1 v2 then (1 : Word) else 0
      | .neq => if !valEq v1 v2 then (1 : Word) else 0
    let want2 := match mode with
      | .eq  => if valEq v1' v2' then (1 : Word) else 0
      | .neq => if !valEq v1' v2' then (1 : Word) else 0
    res1.1.regs stdCtEqRegs.rDst = want1 ∧
    res2.1.regs stdCtEqRegs.rDst = want2 ∧
    res1.2 = res2.2 ∧
    memAddrTrace res1.2 = memAddrTrace res2.2 ∧
    branchTrace res1.2 = [] ∧
    branchTrace res2.2 = [] ∧
    res1.2.length = 2 * slotCount sh ∧
    (∃ sec',
      checkCTProg (ctEqPubBase baseA baseB) sec (compileCtEq mode sh) = some sec' ∧
      sec'.regSec stdCtEqRegs.rDst = anySecret sh) := by
  have h1m : MemStoresVal st1.mem (st1.regs stdCtEqRegs.rBaseA).toNat v1 sh := by
    rwa [hBaseA1]
  have h2m : MemStoresVal st1.mem (st1.regs stdCtEqRegs.rBaseB).toNat v2 sh := by
    rwa [hBaseB1]
  have h1'm : MemStoresVal st2.mem (st2.regs stdCtEqRegs.rBaseA).toNat v1' sh := by
    rw [← hBaseA2, hBaseA1]; exact h1'
  have h2'm : MemStoresVal st2.mem (st2.regs stdCtEqRegs.rBaseB).toNat v2' sh := by
    rw [← hBaseB2, hBaseB1]; exact h2'
  have hev1 := eval_compileCtEq pc mode sh st1 v1 v2 h1m h2m
  have hev2 := eval_compileCtEq pc mode sh st2 v1' v2' h1'm h2'm
  have hni  := compileCtEq_trace_noninterference pc mode sh st1 st2 v1 v2 v1' v2'
                  hBaseA2 hBaseB2 h1m h2m h1'm h2'm
  have hval := compileCtEq_passes_validator_with_s80_taint mode sh baseA baseB sec
                  hPubLayout hSecA hSecB hMemA hMemB
  exact ⟨hev1.1, hev2.1, hni.1, hni.2.1, hni.2.2.1, hni.2.2.2.1, hni.2.2.2.2, hval⟩

/-! ### Negative-Control Counterexample / Refutation Theorems -/

/-- Short-circuiting struct equality evaluator on 2-field structs `{ f0, f1 }`:
    loads `f0` of both structs, branches on `a.f0 != b.f0`, and only loads `f1` if `a.f0 == b.f0`. -/
def evalShortCircuitStruct2 (baseA baseB : Addr) (mem : Mem) : Bool × Trace :=
  let a0 := mem baseA
  let b0 := mem baseB
  let eq0 := a0 == b0
  let tr0 : Trace := [.memLoad 0 baseA, .memLoad 1 baseB, .branch 2 (!eq0)]
  if !eq0 then
    (false, tr0)
  else
    let a1 := mem (baseA + 1)
    let b1 := mem (baseB + 1)
    (a1 == b1, tr0 ++ [.memLoad 3 (baseA + 1), .memLoad 4 (baseB + 1)])

/-- **Negative Control 1**: Short-circuiting struct equality on a 2-field secret struct
    leaks secret field equality via BOTH `branchTrace` AND `memAddrTrace` (and trace length). -/
theorem neg_ctrl_short_circuit_struct_eq_leaks_branch_and_mem :
    let sh  := TaintShape.structShape [("k0", .scalar .sec), ("k1", .scalar .sec)]
    let vB1 := Val.structVal [("k0", .word 99), ("k1", .word 20)]
    let vB2 := Val.structVal [("k0", .word 10), ("k1", .word 99)]
    let mem1 : Mem := fun a => if a = 0 then 10 else if a = 1 then 20 else if a = 10 then 99 else if a = 11 then 20 else 0
    let mem2 : Mem := fun a => if a = 0 then 10 else if a = 1 then 20 else if a = 10 then 10 else if a = 11 then 99 else 0
    LowEq sh vB1 vB2 ∧
    (evalShortCircuitStruct2 0 10 mem1).2 ≠ (evalShortCircuitStruct2 0 10 mem2).2 ∧
    branchTrace (evalShortCircuitStruct2 0 10 mem1).2 ≠ branchTrace (evalShortCircuitStruct2 0 10 mem2).2 ∧
    memAddrTrace (evalShortCircuitStruct2 0 10 mem1).2 ≠ memAddrTrace (evalShortCircuitStruct2 0 10 mem2).2 := by
  refine ⟨⟨rfl, rfl, trivial, rfl, rfl, trivial, trivial⟩, ?_, ?_, ?_⟩ <;> decide

/-- Early-exit array equality loop over `n` elements starting at offset `i`:
    exits immediately on the first mismatching element. -/
def evalEarlyExitArray (baseA baseB : Addr) (mem : Mem) (i : Nat) : Nat → Bool × Trace
  | 0 => (true, [])
  | k + 1 =>
      let a := mem (baseA + i)
      let b := mem (baseB + i)
      let neq := a != b
      let trHere : Trace := [.memLoad (3 * i) (baseA + i), .memLoad (3 * i + 1) (baseB + i), .branch (3 * i + 2) neq]
      if neq then
        (false, trHere)
      else
        let (ok, trRest) := evalEarlyExitArray baseA baseB mem (i + 1) k
        (ok, trHere ++ trRest)

/-- **Negative Control 2**: Early-exit array equality on `[secret_u64; 4]` leaks the exact
    first mismatching index via both `branchTrace` and `memAddrTrace` length. -/
theorem neg_ctrl_early_exit_array_eq_leaks_mismatch_index :
    let sh := TaintShape.arrayShape 4 .pub (.scalar .sec)
    let vB1 := Val.arrayVal [.word 99, .word 2, .word 3, .word 4]  -- mismatch at index 0
    let vB2 := Val.arrayVal [.word 1,  .word 2, .word 99, .word 4] -- mismatch at index 2
    let mem1 : Mem := fun a =>
      if a = 0 then 1 else if a = 1 then 2 else if a = 2 then 3 else if a = 3 then 4
      else if a = 10 then 99 else if a = 11 then 2 else if a = 12 then 3 else if a = 13 then 4 else 0
    let mem2 : Mem := fun a =>
      if a = 0 then 1 else if a = 1 then 2 else if a = 2 then 3 else if a = 3 then 4
      else if a = 10 then 1 else if a = 11 then 2 else if a = 12 then 99 else if a = 13 then 4 else 0
    LowEq sh vB1 vB2 ∧
    (evalEarlyExitArray 0 10 mem1 0 4).2 ≠ (evalEarlyExitArray 0 10 mem2 0 4).2 ∧
    branchTrace (evalEarlyExitArray 0 10 mem1 0 4).2 ≠ branchTrace (evalEarlyExitArray 0 10 mem2 0 4).2 ∧
    (memAddrTrace (evalEarlyExitArray 0 10 mem1 0 4).2).length ≠
      (memAddrTrace (evalEarlyExitArray 0 10 mem2 0 4).2).length := by
  refine ⟨⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩, ?_, ?_, ?_⟩ <;> decide

/-- **Negative Control 3**: Comparing arrays with `#secret` length (`lenSec = .sec`, violating
    `HasPublicLayout`) leaks the secret length via `memAddrTrace.length` even when the comparison
    loop itself is completely branchless! -/
theorem neg_ctrl_secret_array_length_leaks_trace_length :
    let shSecLen := TaintShape.arrayShape 0 .sec (.scalar .sec)
    let shLen1   := TaintShape.arrayShape 1 .pub (.scalar .sec)
    let shLen3   := TaintShape.arrayShape 3 .pub (.scalar .sec)
    let v1 := Val.arrayVal [.word 7]
    let v3 := Val.arrayVal [.word 7, .word 8, .word 9]
    let st : MachState := {
      regs := fun r => if r = stdCtEqRegs.rBaseA then 0 else if r = stdCtEqRegs.rBaseB then 10 else 0
      mem  := fun _ => 7
    }
    ¬ HasPublicLayout shSecLen ∧
    LowEq shSecLen v1 v3 ∧
    (memAddrTrace (evalProg 0 st (compileCtEq .eq shLen1)).2).length ≠
      (memAddrTrace (evalProg 0 st (compileCtEq .eq shLen3)).2).length := by
  refine ⟨?_, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩⟩, ?_⟩
  · intro h
    exact SecLevel.noConfusion h.1
  · decide

/-- **Negative Control 4 (CLAUDE_AUDIT S80)**: A buggy pre-S80 taint summary that only inspects
    the first field (dropping nested/second field `#secret` taint) wrongly marks the equality
    result `.pub`, allowing a downstream `brIf rDst` to pass validation and leak the secret
    field via `branchTrace` — whereas our S80 validator rejects it (`= none`). -/
def buggyShallowTaint : TaintShape → SecLevel
  | .scalar l => l
  | .structShape ((_, .scalar l) :: _) => l
  | _ => .pub

theorem neg_ctrl_s80_dropped_nested_field_taint_breaks_downstream_ni :
    let sh := TaintShape.structShape [("pub_tag", .scalar .pub), ("secret_key", .scalar .sec)]
    let sec : IRSecState := {
      regSec := fun _ => .pub
      memSec := fun a => if a = 1 || a = 11 then .sec else .pub
    }
    let st1 : MachState := {
      regs := fun r => if r = stdCtEqRegs.rBaseA then 0 else if r = stdCtEqRegs.rBaseB then 10 else 0
      mem  := fun a => if a = 0 then 1 else if a = 1 then 42 else if a = 10 then 1 else if a = 11 then 42 else 0
    }
    let st2 : MachState := {
      regs := fun r => if r = stdCtEqRegs.rBaseA then 0 else if r = stdCtEqRegs.rBaseB then 10 else 0
      mem  := fun a => if a = 0 then 1 else if a = 1 then 42 else if a = 10 then 1 else if a = 11 then 99 else 0
    }
    let progWithBranch := compileCtEq .eq sh ++ [.brIf stdCtEqRegs.rDst 99]
    MachLowEq sec st1 st2 ∧
    buggyShallowTaint sh = .pub ∧
    anySecret sh = .sec ∧
    checkCTProg (ctEqPubBase 0 10) sec progWithBranch = none ∧
    branchTrace (evalProg 0 st1 progWithBranch).2 ≠ branchTrace (evalProg 0 st2 progWithBranch).2 := by
  refine ⟨⟨fun _ _ => rfl, ?_⟩, rfl, rfl, ?_, ?_⟩
  · intro a ha
    have h1 : a ≠ 1 := by intro h; subst h; simp at ha
    have h11 : a ≠ 11 := by intro h; subst h; simp at ha
    simp [h1, h11]
  · decide
  · decide

/-- **Negative Control 5**: Using the XOR difference of a secret field as a memory/LUT index
    (`loadMem rDst rDiff 0`) leaks via `memAddrTrace` and is statically rejected by `checkCTProg`. -/
theorem neg_ctrl_secret_lut_index_from_eq_diff_rejected :
    let sec : IRSecState := {
      regSec := fun r => if r = 0 then .sec else if r = 1 then .sec else .pub
      memSec := fun _ => .pub
    }
    let st1 : MachState := { regs := fun r => if r = 0 then 5 else if r = 1 then 5 else 0, mem := fun _ => 0 }
    let st2 : MachState := { regs := fun r => if r = 0 then 5 else if r = 1 then 9 else 0, mem := fun _ => 0 }
    let lutProg : List CTInst := [.xorReg 5 0 1, .loadMem 6 5 0]
    MachLowEq sec st1 st2 ∧
    checkCTProg (fun _ => none) sec lutProg = none ∧
    memAddrTrace (evalProg 0 st1 lutProg).2 ≠ memAddrTrace (evalProg 0 st2 lutProg).2 := by
  refine ⟨⟨?_, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro r hr
    have h0 : r ≠ 0 := by intro h; subst h; simp at hr
    have h1 : r ≠ 1 := by intro h; subst h; simp at hr
    simp [h0, h1]
  · decide
  · decide

end ZedVerify.ConstantTimeCryptoEqBranchlessSound

/-! ============================================================================
    Zero-Trust Axiom Verification
    ============================================================================ -/

#print axioms ZedVerify.ConstantTimeCryptoEqBranchlessSound.cryptosafe_ct_eq_master_soundness
#print axioms ZedVerify.ConstantTimeCryptoEqBranchlessSound.compileCtEq_trace_noninterference
#print axioms ZedVerify.ConstantTimeCryptoEqBranchlessSound.compileCtEq_passes_validator_with_s80_taint
#print axioms ZedVerify.ConstantTimeCryptoEqBranchlessSound.compileCtEq_secret_result_blocks_branch
#print axioms ZedVerify.ConstantTimeCryptoEqBranchlessSound.checkCTProg_noninterference
#print axioms ZedVerify.ConstantTimeCryptoEqBranchlessSound.neg_ctrl_short_circuit_struct_eq_leaks_branch_and_mem
#print axioms ZedVerify.ConstantTimeCryptoEqBranchlessSound.neg_ctrl_early_exit_array_eq_leaks_mismatch_index
#print axioms ZedVerify.ConstantTimeCryptoEqBranchlessSound.neg_ctrl_secret_array_length_leaks_trace_length
#print axioms ZedVerify.ConstantTimeCryptoEqBranchlessSound.neg_ctrl_s80_dropped_nested_field_taint_breaks_downstream_ni
#print axioms ZedVerify.ConstantTimeCryptoEqBranchlessSound.neg_ctrl_secret_lut_index_from_eq_diff_rejected
